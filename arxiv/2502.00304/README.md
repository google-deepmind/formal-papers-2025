# HoP: Homeomorphic Polar Learning for Hard Constrained Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory and constraint reformulations of
**HoP: Homeomorphic Polar Learning for Hard Constrained Optimization** (`arXiv:2502.00304v1`).

## Formalization Notes

The following mathematical discrepancies in the compiled source `arXiv:2502.00304v1` (`main.tex`)
were identified during formalization. Each item is accompanied by a compiling counterexample on
Euclidean carriers satisfying the paper's assumptions, together with the amended statement proved
under standard Lean axioms.

### 1. Proposition 3.3 and Appendix A (`\label{proposition_redundant}`, `main.tex:263-265, 954-962`)

- **Source statement and proof step**: Proposition 3.3 considers $C = \bigcap_{i=1}^N C_i \subseteq
  \mathbb{R}^n$ star-convex with $\mathbf{y}_0 \in \mathrm{int}(C)$, and Appendix A defines
  $t^* = \sup \{t \ge 0 : \mathbf{y}_0 + t\mathbf{v} \in \mathrm{int}(C)\}$ and $\mathbf{y}_1 =
  \mathbf{y}_0 + t^*\mathbf{v}$, asserting in step (2) (`main.tex:961`) that for every $t > t^*$,
  $\mathbf{y}_0 + t\mathbf{v} \notin C$, and concluding without explicit closedness or ray
  boundedness hypotheses that $\mathbf{y}_1 \in C \cap \partial C$.
- **Note**: Because $t^*$ is the supremum of parameters in the *interior* $\mathrm{int}(C)$,
  a closed, bounded star-convex set can contain a boundary ray segment extending past $t^*$ with
  empty interior: on $C = \overline{B}(0, 1) \cup ([1, 2] \times \{0\}) \subset \mathbb{R}^2$ with
  $\mathbf{y}_0 = 0 \in \mathrm{int}(C)$ and $\mathbf{v} = (1, 0)$, one has $t^* = 1$, yet
  $t = 3/2 > t^*$ still satisfies $\mathbf{y}_0 + t\mathbf{v} = (3/2, 0) \in C$. In addition,
  $\mathbf{y}_1 \in C$ requires $C$ to be closed (as noted in the penultimate sentence of
  Appendix A, `main.tex:961`, though omitted from Proposition 3.3), and $\mathbf{y}_1 \in
  \partial C$ requires the ray to be bounded in $\mathrm{int}(C)$ (which motivates the
  semi-unbounded spherical extension in Section 3.2).
- **Counterexamples**:
  - `Papers.arxiv_2502_00304.proofStep2_counterexample` (`StarConvexGeometry.lean`)
  - `Papers.arxiv_2502_00304.proposition_redundant_hypotheses_necessary` (`StarConvexGeometry.lean`)
- **Amended statements**: By supremality of $t^*$, every $t > t^*$ satisfies
  $\mathbf{y}_0 + t\mathbf{v} \notin \mathrm{int}(C)$
  (`Papers.arxiv_2502_00304.not_mem_interior_of_rayExitDist_lt`), which suffices together with
  the ray-interior contraction `Papers.arxiv_2502_00304.ray_mem_interior_of_le` to establish
  $\mathbf{y}_1 \in \partial C$ whenever the ray is bounded above in $\mathrm{int}(C)$
  (`Papers.arxiv_2502_00304.rayExitPoint_mem_frontier`) and $\mathbf{y}_1 \in C \cap \partial C$
  for closed $C$ or intersections of closed sets
  (`Papers.arxiv_2502_00304.rayExitPoint_mem_of_isClosed`,
  `Papers.arxiv_2502_00304.rayExitPoint_mem_iInter_of_isClosed`).

### 2. Open-Interval Domain and Radial Continuity in the 2-D and Spherical HoP Maps (`\label{2D_hop}`, `main.tex:241-261, 291-306`)

- **Source statement**: Section 3.2 (`main.tex:241-245`) states that for a star-convex constraint
  region $\mathcal{Y}_{\mathbf{x}}$ with $\mathbf{y}_0 \in \mathrm{int}(\mathcal{Y}_{\mathbf{x}})$,
  Eq. (4), $\hat{\mathbf{y}} = \mathbf{y}_0 + r \mathcal{R}(\mathbf{v}_\theta, \mathcal{Y}_{\mathbf{x}})
  \mathbf{v}_\theta$ with $r \in (0, 1)$ and $\theta \in (0, 2\pi)$, defines a homeomorphic mapping
  onto $\mathcal{Y}_{\mathbf{x}}$, and Eqs. (8)–(9) (`main.tex:291-306`) extend this homeomorphism
  to semi-unbounded star-convex regions via $\hat{\mathbf{y}} = \mathbf{y}_0 + \tan(\bar{z}_r \phi)
  \mathbf{v}_\theta$ with boundary angle $\phi \in (0, \pi/2]$.
- **Note**:
  1. Because $r \in (0, 1)$ excludes $r = 0$ and $r = 1$, and $\theta \in (0, 2\pi)$ excludes
     $\theta = 0$, the image of $(0, 1) \times (0, 2\pi)$ omits the polar center $\mathbf{y}_0$,
     the boundary $\partial \mathcal{Y}_{\mathbf{x}}$, and the positive horizontal ray
     $\{\mathbf{y}_0 + t(1, 0) \mid t \ge 0\}$ (reflecting the angular boundary disconnection
     subsequently discussed in Section 3.3).
  2. Continuity of $\hat{\mathbf{y}}$ on $S^{d-1}$ requires continuity of the ray-exit distance
     $t^*(\mathbf{u})$ / boundary angle $\phi(\mathbf{u})$ across unit directions $\mathbf{u} \in
     S^{d-1}$. On a general compact closed star-convex set with $\mathbf{y}_0 \in \mathrm{int}(C)$
     — such as $C = \overline{B}(0, 1) \cup (\overline{B}(0, 2) \cap \{x \in \mathbb{R}^2 \mid
     x_2 \le 0\})$ with $\mathbf{y}_0 = 0 \in \mathrm{int}(C)$ — the ray-exit distance jumps from
     $t^*(1, 0) = 1$ ($\phi = \pi/4$) to $t^*(\cos\theta, \sin\theta) = 2$ ($\phi = \arctan 2$)
     for every $\theta \in (-\pi, 0)$, so neither $t^*$ nor $\phi$ is continuous on $S^1$.
- **Counterexamples**:
  - `Papers.arxiv_2502_00304.hopMap2D_omits_center_and_positiveRay` (`PolarHomeomorphisms.lean`)
  - `Papers.arxiv_2502_00304.not_continuous_rayExitDist_and_boundaryAngle_starConvex`
    (`PolarHomeomorphisms.lean`)
- **Amended statements**:
  - Strict interior feasibility (`Papers.arxiv_2502_00304.hopMap2D_mem_interior`,
    `Papers.arxiv_2502_00304.sphericalHopMap_mem_interior`) holds unconditionally for every
    star-convex set $C$ with $\mathbf{y}_0 \in \mathrm{int}(C)$.
  - For star bodies (`Convex.IsStarBody ((-y₀) +ᵥ C)`), `Papers.arxiv_2502_00304.hopSlitHomeomorph2D`
    establishes $(0, 1) \times (0, 2\pi) \simeq_t \{ \mathbf{y} \in \mathrm{int}(C) \mid \neg
    \exists t \ge 0,\, \mathbf{y} = \mathbf{y}_0 + t(1, 0) \}$, and
    `Papers.arxiv_2502_00304.puncturedStarInteriorHomeomorph` /
    `Papers.arxiv_2502_00304.continuous_boundaryAngle_of_isStarBody` establish
    $(0, 1) \times S^{d-1} \simeq_t \mathrm{int}(C) \setminus \{\mathbf{y}_0\}$ (instantiated on
    the non-convex star-convex $\ell_p$ benchmark in
    `Papers.arxiv_2502_00304.isStarBody_lpConstraintSet`,
    `Papers.arxiv_2502_00304.lpSlitHomeomorph2D`, and
    `Papers.arxiv_2502_00304.lpSphericalHopHomeomorph` in `BenchmarksAndMISO.lean`).
  - For arbitrary convex sets $C \subseteq E$ (bounded, semi-unbounded, or $E$) with
    $\mathbf{y}_0 \in \mathrm{int}(C)$, `Papers.arxiv_2502_00304.boundaryAngle_eq_pi_div_two_sub_arctan_gauge`
    expresses $\phi(\mathbf{u}) = \pi/2 - \arctan(\mathrm{gauge}(\mathrm{int}(C) - \mathbf{y}_0,
    \mathbf{u}))$, proving unconditional continuity across bounded and unbounded rays
    (`Papers.arxiv_2502_00304.continuous_boundaryAngle_of_convex`) and yielding the callback-free
    homeomorphism `Papers.arxiv_2502_00304.sphericalHopHomeomorphOfConvex` (instantiated on
    polyhedral and semi-unbounded linear benchmarks in
    `Papers.arxiv_2502_00304.linearSphericalHopHomeomorph` and
    `Papers.arxiv_2502_00304.semiUnbounded_unitUpperOrthant_homeomorph` in
    `BenchmarksAndMISO.lean`).

### 3. Degeneracy at $\psi = 0$ and Frame Orientation Sign in the Spherical Jacobian (`\label{sec:phi_v_mapping}`, `main.tex:976-979, 1088-1114`)

- **Source statement**: Appendix B (`main.tex:976-979`) describes $\hat{\mathbf{y}}(\psi,
  \mathbf{v}_\theta) = \mathbf{y}_0 + \tan(\psi)\mathbf{v}_\theta$ as a diffeomorphic embedding of
  $\mathcal{P} = [0, \pi/2) \times S^{d-1}$ into $\mathbb{R}^d$, and Appendix B.1
  (`main.tex:1088-1114`) writes $\det(\mathrm{D}\hat{\mathbf{y}}(\psi, \mathbf{v}_\theta)) =
  \tan(\psi)^{d-1}\sec^2(\psi)$ for any orthonormal tangent basis $\{\mathbf{w}_1, \dots,
  \mathbf{w}_{d-1}\}$ of $T_{\mathbf{v}_\theta} S^{d-1}$.
- **Note**:
  1. For $d \ge 2$ and $\psi = 0$, $\hat{\mathbf{y}}(0, \mathbf{v}_\theta) = \mathbf{y}_0$ is
     constant on $S^{d-1}$, so the map is not injective on $[0, \pi/2) \times S^{d-1}$ and its
     Jacobian determinant vanishes at $\psi = 0$.
  2. An arbitrary orthonormal frame $\{\mathbf{v}_\theta, \mathbf{w}_1, \dots, \mathbf{w}_{d-1}\}$
     has determinant $\pm 1$; when the frame is negatively oriented, $\det(\mathrm{D}\hat{\mathbf{y}})$
     equals $-\tan(\psi)^{d-1}\sec^2(\psi)$ rather than $+\tan(\psi)^{d-1}\sec^2(\psi)$ (for
     instance, $-2 \ne 2$ in $\mathbb{R}^2$ at $\psi = \pi/4$ with $\mathbf{v} = (1, 0)$ and
     $\mathbf{w}_1 = (0, -1)$).
- **Counterexamples**:
  - `Papers.arxiv_2502_00304.jacobian_zero_at_psi_zero` (`SphereJacobian.lean`)
  - `Papers.arxiv_2502_00304.jacobian_negative_orientation_counterexample` (`SphereJacobian.lean`)
- **Amended statements**:
  - On $(0, \pi/2) \times S^{d-1}$, $\hat{\mathbf{y}}$ is a homeomorphism onto
     $\mathbb{R}^d \setminus \{\mathbf{y}_0\}$ with strictly positive distortion factor
     (`Papers.arxiv_2502_00304.puncturedSpaceHomeomorphSpherical`,
     `Papers.arxiv_2502_00304.injOn_sphericalHopChart_Ioo_sphere`,
     `Papers.arxiv_2502_00304.jacobianDistortionFactor_pos`).
  - `Papers.arxiv_2502_00304.det_sphericalJacobianMatrix` expresses $\det(\mathrm{D}\hat{\mathbf{y}})$
    with the explicit frame-orientation factor, giving $\det(\mathrm{D}\hat{\mathbf{y}}) =
    \tan(\psi)^{d-1}\sec^2(\psi)$ for positively oriented frames
    (`Papers.arxiv_2502_00304.det_sphericalJacobianMatrix_of_pos_orientation`) and
    $|\det(\mathrm{D}\hat{\mathbf{y}})| = \tan(\psi)^{d-1}\sec^2(\psi)$ for every orthonormal
    tangent basis when $\psi \in [0, \pi/2)$
    (`Papers.arxiv_2502_00304.abs_det_sphericalJacobianMatrix_of_mem_Ico`).

### 4. Lower Endpoint $-\pi/2$ in Theorem *Regularization of Jacobian Divergence* (Appendix B.2, `main.tex:1133-1152`)

- **Source statement**: In Appendix B.2 (`main.tex:1143-1150`), item 1 states that for $\epsilon > 0$,
  $\hat{\mathbf{y}}$ is well-defined and smooth on $\psi \in (-\pi/2, \pi/2 - \epsilon]$, and item 2
  states the uniform upper bound $\det(\mathrm{D}\hat{\mathbf{y}}(\psi, \mathbf{v}_\theta)) \le
  C / \epsilon^{d+1}$ for a constant $C$ depending only on $d$.
- **Note**: While smoothness holds on all of $(-\pi/2, \pi/2 - \epsilon]$ (provided
  $\epsilon < \pi$ so the interval is nonempty), the lower endpoint $-\pi/2$ is unregularized in
  $(-\pi/2, \pi/2 - \epsilon]$: as $\psi \to (-\pi/2)^+$, $\sec^2(\psi) \to +\infty$ and
  $\tan(\psi)^2 \to +\infty$, so in odd dimensions such as $d = 3$ ($S^2 \subset \mathbb{R}^3$),
  $\tan(\psi)^{d-1}\sec^2(\psi) = \tan(\psi)^2 \sec^2(\psi) \to +\infty$ and cannot be uniformly
  bounded on $(-\pi/2, \pi/2 - \epsilon]$. (Note that in the HoP mapping itself,
  `main.tex:976, 1134`, the inclination angle satisfies $\psi \ge 0$, so only $[0, \pi/2 - \epsilon]$
  is used.)
- **Counterexamples**:
  - `Papers.arxiv_2502_00304.jacobian_unbounded_near_neg_pi_div_two` (`JacobianDivergence.lean`)
  - `Papers.arxiv_2502_00304.not_exists_uniform_bound_on_asymmetric_Ioc` (`JacobianDivergence.lean`)
- **Amended statements**: Smoothness on $(-\pi/2, \pi/2 - \epsilon] \times \mathbb{R}^d$ is proved
  in `Papers.arxiv_2502_00304.contDiffOn_sphericalHopChart_Ioc_sub`, and the uniform polynomial
  bound $\tan(\psi)^{d-1}\sec^2(\psi) \le (\pi/2)^{d+1} / \epsilon^{d+1}$ (with $C(d) =
  (\pi/2)^{d+1}$) is proved on the HoP domain $[0, \pi/2 - \epsilon]$ as well as on the
  symmetrically regularized interval $[-\pi/2 + \epsilon, \pi/2 - \epsilon]$ in
  `Papers.arxiv_2502_00304.jacobianDistortionFactor_le_regularized_bound`,
  `Papers.arxiv_2502_00304.abs_jacobianDistortionFactor_le_symmetric_Icc`, and
  `Papers.arxiv_2502_00304.regularization_of_jacobian_divergence`.

## Source & Attribution

- **Title**: *HoP: Homeomorphic Polar Learning for Hard Constrained Optimization*
- **Author(s)**: Ke Deng, Hanwen Zhang, Jin Lu, Haijian Sun
- **Copyright**: Copyright © 2025 Ke Deng, Hanwen Zhang, Jin Lu, Haijian Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.00304 (`arXiv:2502.00304v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, proposition, lemma, theorem, analytical remark,
coordinate homeomorphism, Jacobian identity, and optimization constraint reformulation in
`arXiv:2502.00304v1` is formalized inside `namespace Papers.arxiv_2502_00304` and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms,
zero external megatheorems, and zero open-conjecture hypotheses:

- **Section 3.1–3.2 & Appendix A (Star-convexity and ray-boundary exit)**: star-convex constraint
  sets in real vector spaces (`IsStarConvexSet`), equivalence with the ray-segment condition,
  ray-exit distance $t^* = \sup \{t \ge 0 \mid \mathbf{y}_0 + t\mathbf{v} \in \mathrm{int}(C)\}$,
  frontier and closed-set membership of $\mathbf{y}_0 + t^*\mathbf{v}$ (Proposition 3.3),
  pointwise minimum of ray-exit distances across finite intersections with redundant constraints,
  and equivalence with `Convex.radialFun` on compact convex sets and star bodies.
- **Section 3.2–3.3 (1-D, 2-D, reconnection, and spherical HoP mappings)**: topological
  homeomorphism characterization (Definition 3.2), the 1-D sigmoid scaling homeomorphism
  $\mathbb{R} \simeq_t (a, b)$, 2-D polar feasibility and slit-interior homeomorphism,
  punctured star-body interior homeomorphism $(0, 1) \times S^{d-1} \simeq_t \mathrm{int}(C)
  \setminus \{\mathbf{y}_0\}$, 2-D polar sign reconnection $(r, \theta) \mapsto (|r|, \theta + \pi)$
  and $d$-dimensional neural-network reconnection $(\mathbf{z}_\theta, z_r) \mapsto
  (\mathbf{v}_\theta, \bar{z}_r)$, extended boundary angle $\phi \in (0, \pi/2]$ for bounded and
  semi-unbounded rays, Minkowski-gauge continuity $\phi(\mathbf{u}) = \pi/2 -
  \arctan(\mathrm{gauge}(\mathrm{int}(C) - \mathbf{y}_0, \mathbf{u}))$ across bounded and
  unbounded rays on convex regions, and feasibility and homeomorphism theorems for the spherical
  HoP map $\hat{\mathbf{y}} = \mathbf{y}_0 + \tan(\bar{z}_r \phi)\mathbf{v}_\theta$.
- **Appendix B (Sphere tangent space, Jacobian determinant, and measure distortion)**:
  differentiation of unit-sphere trajectories into $T_{\mathbf{v}_\theta} S^{d-1} =
  (\mathbb{R}\mathbf{v}_\theta)^\perp$ of dimension $d - 1$ (Lemma B.1), linear independence and
  orthonormality of $\{\mathbf{v}_\theta, \mathbf{w}_1, \dots, \mathbf{w}_{d-1}\}$ (Lemma B.2),
  joint Fréchet derivative of `sphericalHopChart` bridged column-by-column to
  `sphericalJacobianMatrix`, exact signed and unsigned Jacobian determinant formulas
  $\tan(\psi)^{d-1}\sec^2(\psi)$, asymptotic equivalence $\tan(\psi)^{d-1}\sec^2(\psi) \sim
  (\pi/2 - \psi)^{-(d+1)}$ as $\psi \to (\pi/2)^-$, smoothness on $(-\pi/2, \pi/2 - \epsilon]$,
  and explicit Jordan-inequality polynomial bound $(\pi/2)^{d+1} \epsilon^{-(d+1)}$ on
  $[0, \pi/2 - \epsilon]$ and $[-\pi/2 + \epsilon, \pi/2 - \epsilon]$ (Theorem B.3).
- **Section 3.3 & Appendix C (Polar coordinate gradient dynamics and stagnation)**:
  exact polar-Cartesian chain rule on `polarCoord2D`, radial truncation and angular freezing at
  $r_{t+1} = 0$ including permanent stagnation on a strongly convex shifted quadratic (Remark C.1),
  exact step-size threshold $\eta = r_t / B$ under $\|\nabla f\| \le B$ and momentum overshoot at
  critical points (Remark C.2), and all-time positivity $r_t \ge (1 - \alpha B)^t r_0 > 0$ under
  dynamic learning rates $\eta_t = \alpha r_t$ with $0 \le \alpha < 1 / B$ (Remark C.3).
- **Sections 4.1–4.2 & Appendices D–E (Synthetic benchmarks and QoS-MISO WSR reformulation)**:
  closedness, compactness, origin interiority, `Convex.IsStarBody` structure for $p > 0, b > 0$,
  HoP homeomorphism instantiations, and non-convexity at $p = 1/2$ of the $\ell_p$-quasinorm
  constraint set $\{ \mathbf{y} \in \mathbb{R}^d \mid \sum_i |y_i|^p \le b \}$; positive
  definiteness of $\mathbf{A}^\top \mathbf{A} + \mathbf{I}$, callback-free spherical HoP
  homeomorphism for bounded and semi-unbounded polyhedra `linearConstraintSet A b`, and
  semi-unbounded polyhedral constraint witnesses; complex-to-real spliced block-quadratic
  equivalence of the multi-user QoS-MISO weighted sum-rate (WSR) feasible set together with a
  concrete two-user feasible witness; and exactness of the Appendix E fractional programming
  quadratic transform at $s_k^* = \sqrt{\mathbf{h}_k^H \mathbf{W}_k \mathbf{h}_k} / (\sigma_k^2 +
  \sum_{j \ne k} \mathbf{h}_k^H \mathbf{W}_j \mathbf{h}_k)$.

Empirical neural-network training experiments, hyperparameter sweeps, and wall-clock runtime
comparisons in Section 4 (Tables 1–4) and Algorithm pseudocode blocks (Algorithms 1–2) are
experimental evaluations rather than theorem statements; their underlying mathematical mappings,
feasibility invariants, and objective/constraint equivalences are formalized in the modules below.
Statement and proof discrepancies encountered during formalization are documented with compiling
counterexamples and amended theorems in `## Formalization Notes`.

## Module Structure

| Paper section | Lean module | Main formalized content |
|:--- |:--- |:--- |
| §3.1, §3.2 (Prop. 3.3), App. A | `Papers/arxiv_2502_00304/StarConvexGeometry.lean` | `IsStarConvexSet`, `rayExitDist`, `rayExitPoint_mem_frontier`, `rayExitPoint_mem_of_isClosed`, `rayExitDist_iInter`, `rayExitDist_eq_radialFun_of_convex`, Appendix A counterexamples |
| §3.2 (Def. 3.2, Eqs. 3–9), §3.3 | `Papers/arxiv_2502_00304/PolarHomeomorphisms.lean` | `hopHomeomorph1D`, `hopMap2D_mem_interior`, `hopSlitHomeomorph2D`, `puncturedStarInteriorHomeomorph`, `reconnectDir`, `reconnectScale`, `puncturedSpaceHomeomorphSpherical`, `boundaryAngle`, `continuous_boundaryAngle_of_convex`, `sphericalHopMap_mem_interior`, `sphericalHopHomeomorph`, `sphericalHopHomeomorphOfConvex` |
| App. B.1 (Lemmas B.1, B.2, Jacobian) | `Papers/arxiv_2502_00304/SphereJacobian.lean` | `sphereTangentSubspace`, `mem_sphereTangentSubspace_of_hasDerivAt_eventually_mem_sphere`, `finrank_sphereTangentSubspace`, `orthonormal_augmentedSphereFrame`, `linearIndependent_augmentedSphereFrame`, `hasFDerivAt_sphericalHopChart`, `sphericalJacobianMatrix_col_eq_fderiv`, `det_sphericalJacobianMatrix_of_pos_orientation`, `abs_det_sphericalJacobianMatrix_of_mem_Ico` |
| App. B.2 (Thm. B.3) | `Papers/arxiv_2502_00304/JacobianDivergence.lean` | `jacobianDistortionFactor`, `isEquivalent_jacobianDistortionFactor`, `contDiffOn_sphericalHopChart_Ioc_sub`, `jacobianDistortionFactor_le_regularized_bound`, `regularization_of_jacobian_divergence` |
| §3.3 (Eq. 10), App. C (Remarks C.1–C.3) | `Papers/arxiv_2502_00304/PolarGradientDynamics.lean` | `hasDerivAt_polar_radial`, `hasDerivAt_polar_angular`, `polarAngularStep_freeze_of_radial_zero`, `shiftedQuadratic_polar_stagnation`, `polarRadialStep_pos_of_lt_div`, `exists_grad_norm_eq_polarRadialStep_zero`, `dynamicLR_trajectory_pos` |
| §4.1–4.2, App. D, App. E | `Papers/arxiv_2502_00304/BenchmarksAndMISO.lean` | `lpConstraintSet`, `isStarBody_lpConstraintSet`, `lpSlitHomeomorph2D`, `lpSphericalHopHomeomorph`, `not_convex_lpConstraintSet_half`, `linearConstraintSet`, `linearSphericalHopHomeomorph`, `misoFeasible_iff_blockQuadratic`, `fpWSRSurrogateObj_optimal_eq` |
| Top-level export | `Papers/arxiv_2502_00304.lean` | Re-exports all modules of `Papers.arxiv_2502_00304` |
