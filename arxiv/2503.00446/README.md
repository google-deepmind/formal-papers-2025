# Formalization of arXiv:2503.00446 — *On uniqueness of the equivariant smooth structure on a real moment-angle manifold*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nikolai Erokhovets and Elena Erokhovets, *On uniqueness of the equivariant
smooth structure on a real moment-angle manifold*, `arXiv:2503.00446v1`
(`https://arxiv.org/abs/2503.00446`, `math.GT`, 2025).

## Formalization Notes

Source paper: Nikolai Erokhovets and Elena Erokhovets, *On uniqueness of the equivariant smooth
structure on a real moment-angle manifold*, `arXiv:2503.00446v1`
(`https://arxiv.org/abs/2503.00446`, `main.tex`).

### 1. Simple-Connectedness / Star-Convexity Condition for Real-Valued Phase Lifts in Lemma 4.5(1)

- **Source location**: Section 4, Lemma 4.5(1) (`main.tex:608–612`). All numbered environments in
  `main.tex` share a section-scoped counter (`Theorem 1.1`; `Example 2.1`–`Example 2.5`;
  `Definition 3.1`–`Proposition 3.7`; `Theorem 4.1`, `Corollary 4.2`, `Remark 4.3`, `Lemma 4.4`,
  `Lemma 4.5`).
- **Literal statement in `main.tex`**: Let $A, B \subseteq \mathbb{C}^n$ be open $(S^1)^n$-invariant
  neighborhoods of $0$, and let $f \colon A \to B$ be an $(S^1)^n$-equivariant $C^1$-diffeomorphism.
  Part (1) states that for each coordinate $k \in \{1,\dots,n\}$ there exist continuous real-valued
  functions $g_k \colon A \cap \mathbb{R}^n_{\ge} \to \mathbb{R}_{\ge}$ and
  $\psi_k \colon A \cap \mathbb{R}^n_{\ge} \to \mathbb{R}$ such that
  $f_k(R_1 e^{i\varphi_1},\dots,R_n e^{i\varphi_n}) = R_k' e^{i(\varphi_k + \psi_k(R_1,\dots,R_n))}$
  with $R_k' = g_k(R_1,\dots,R_n)$.
- **Note**: The unit-circle-valued phase factor
  $\omega_k(R) = e^{i\psi_k(R)} \in S^1$ is uniquely determined and continuous on
  $A \cap \mathbb{R}^n_{\ge}$ for *every* open $(S^1)^n$-invariant neighborhood $A$ of $0$
  (extending continuously across $R_k = 0$ by $\frac{\partial f_k}{\partial u_k}(R) /
  \lvert \frac{\partial f_k}{\partial u_k}(R) \rvert$). However, lifting the continuous map
  $\omega_k \colon A \cap \mathbb{R}^n_{\ge} \to S^1$ to a global continuous real-valued angle
  $\psi_k \colon A \cap \mathbb{R}^n_{\ge} \to \mathbb{R}$ requires vanishing of the winding-number
  obstruction in $H^1(A \cap \mathbb{R}^n_{\ge}; \mathbb{Z})$ (for instance when
  $A \cap \mathbb{R}^n_{\ge}$ is star-convex at $0$ or contractible). When $n \ge 2$, open
  $(S^1)^n$-invariant neighborhoods $A$ of $0$ need not have simply connected nonnegative slice
  $A \cap \mathbb{R}^n_{\ge}$: for $A = \{z \in \mathbb{C}^2 \mid (\lvert z_1 \rvert, \lvert z_2
  \rvert) \ne (2, 2)\}$, the slice $A \cap \mathbb{R}^2_{\ge} = \mathbb{R}^2_{\ge} \setminus
  \{(2, 2)\}$ is punctured, and the smooth $(S^1)^2$-equivariant self-diffeomorphism
  $$f(z_1, z_2) = \left(\frac{(\lvert z_1 \rvert^2 - 4) + i(\lvert z_2 \rvert^2 - 4)}
  {\sqrt{(\lvert z_1 \rvert^2 - 4)^2 + (\lvert z_2 \rvert^2 - 4)^2}}\, z_1,\; z_2\right)$$
  has winding number $1$ around $(2, 2)$, obstructing any continuous lift
  $\psi_1 \colon A \cap \mathbb{R}^2_{\ge} \to \mathbb{R}$.
- **Formalized counterexample and non-vacuity witness (standard Lean axioms)**:
  - Standing-hypothesis witness: `Papers.arxiv_2503_00446.puncturedTwistDiffeo` in
    `Papers/arxiv_2503_00446/PhaseLiftCounterexample.lean` constructs the above $(S^1)^2$-equivariant
    diffeomorphism on `puncturedTorusDomain` satisfying all hypotheses of `TorusEquivC1Diffeo 2`.
  - Compiling disproof of the unguarded real-lift claim:
    `Papers.arxiv_2503_00446.not_exists_continuous_realPhase_puncturedTwist` in
    `Papers/arxiv_2503_00446/PhaseLiftCounterexample.lean` proves under standard Lean axioms that no
    continuous function $\psi_0 \colon A \cap \mathbb{R}^2_{\ge} \to \mathbb{R}$ satisfies
    $f_0(R) = g_0(R) e^{i \psi_0(R)}$ on `nonnegSlice puncturedTwistDiffeo.A`.
- **Adjusted formulation and downstream impact**:
  - Unconditional `Circle`-valued phase continuity on arbitrary open $(S^1)^n$-invariant $A \ni 0$:
    `Papers.arxiv_2503_00446.TorusEquivC1Diffeo.continuousOn_phaseUnit` and
    `Papers.arxiv_2503_00446.TorusEquivC1Diffeo.polar_representation_circle` in
    `Papers/arxiv_2503_00446/EquivariantPolar.lean`.
  - Repaired real-valued phase lift under `StarConvex ℝ 0 (nonnegSlice D.A)`:
    `Papers.arxiv_2503_00446.TorusEquivC1Diffeo.exists_continuous_realPhase_of_starConvex` in
    `Papers/arxiv_2503_00446/EquivariantPolar.lean`.
  - **Zero impact on downstream theorems**: Lemma 4.5(2)–(3) depend only on $\omega_k(R) \in S^1$
    (which is locally liftable near every point and globally continuous into $S^1$), so
    `TorusEquivC1Diffeo.contDiffOn_radiusMap` and
    `TorusEquivC1Diffeo.signedRadiusMap_c1_equivariant_diffeo` hold unconditionally without
    star-convexity. Moreover, in the proof of Theorem 4.1(1) (`main.tex:660–669`), Lemma 4.5(1) is
    applied to vertex slices $A = S_v^P$ (whose nonnegative slice $S_v^P \cap \mathbb{R}^n_{\ge}$ is
    star-convex at $0$ by `starConvex_vertexComplexSlice_nonnegSlice`), and the resulting global
    `Circle`-valued phase map on the convex (hence contractible) polytope $P$ lifts globally to
    continuous real-valued functions $\psi_j \colon P \to \mathbb{R}$. Consequently, Theorem 4.1(1)–(3)
    (`exists_polar_form_of_complexDiffeo`, `equivariant_polar_and_real_diffeomorph_of_complex`),
    Corollary 4.2 (`exists_linearPolytopeCorners_diffeomorph_of_geomNerve_equiv`), and Theorem 1.1
    (`exists_equivariant_diffeomorph_quadricReal_of_geomNerve_equiv`) all hold literally as stated in
    `main.tex` without any extra hypotheses.

### 2. External Published Megatheorem Dependency (Bosio–Meersseman)

- **Scope of dependency**: Theorem 1.1
  (`exists_equivariant_diffeomorph_quadricReal_of_geomNerve_equiv`,
  `exists_weakEquivariantDiffeomorph_quadricReal_of_geomNerve_equiv`,
  `exists_weakEquivariantDiffeomorph_quadricReal_of_isCombEquiv`) and Corollary 4.2
  (`exists_linearPolytopeCorners_diffeomorph_of_geomNerve_equiv`,
  `nonempty_linearPolytopeCorners_diffeomorph_of_isCombEquiv`) in
  `Papers/arxiv_2503_00446/RealMomentAngleUniqueness.lean` invoke the published external `PaperLib`
  megatheorem `PaperLib.GeomHPolytope.bosio_meersseman_equivariant_diffeomorph`
  (`PaperLib.AlgebraicTopology.ToricTopology.BosioMeersseman`; F. Bosio and L. Meersseman,
  *Acta Math.* 197 (2006), 53–127, Theorem 4.1 and Corollary 4.7), mirroring how `main.tex` invokes
  Bosio–Meersseman as an external theorem to obtain a $(S^1)^m$-equivariant diffeomorphism
  $\mathcal{Z}_P \to \mathcal{Z}_Q$.
- **Standard-axiom core**: All remaining results in the paper—Theorem 2.4, Example 2.5,
  Proposition 3.5, Proposition 3.7, Theorem 4.1 (`equivariant_polar_and_real_diffeomorph_of_complex`),
  Lemmas 4.4–4.5, the odd-sphere antipodal counterexample (`oddSphere_antipodal_counterexample`),
  the punctured-torus phase-lift counterexample (`not_exists_continuous_realPhase_puncturedTwist`),
  and the concrete anisotropic-triangle non-vacuity witness
  (`witness_anisotropic_triangle_all_hypotheses`)—depend exclusively on standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On uniqueness of the equivariant smooth structure on a real moment-angle manifold*
- **Author(s)**: Nikolai Erokhovets, Elena Erokhovets
- **Copyright**: Copyright © 2025 Nikolai Erokhovets, Elena Erokhovets (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.00446 (`arXiv:2503.00446`, version `arXiv:2503.00446v1`); arXiv math.GT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Lean modules**: 15 modules under `Papers/arxiv_2503_00446/` (`namespace Papers.arxiv_2503_00446`)
- **Source TeX**: `main.tex` (section-based shared numbering: Theorem 1.1; Examples 2.1, 2.3, 2.5,
  Definition 2.2, Theorem 2.4; Definition 3.1, Examples 3.2–3.3, Remark 3.4, Proposition 3.5,
  Definition 3.6, Proposition 3.7; Theorem 4.1, Corollary 4.2, Remark 4.3, Lemmas 4.4–4.5).
- **Coverage**: Formalizes every definition, construction, lemma, proposition, theorem, and
  corollary in Sections 1–4, combining Theorem 4.1 and Proposition 3.5 with the published
  Bosio–Meersseman equivariant diffeomorphism megatheorem
  (`PaperLib.GeomHPolytope.bosio_meersseman_equivariant_diffeomorph` in
  `PaperLib.AlgebraicTopology.ToricTopology.BosioMeersseman`; F. Bosio and L. Meersseman,
  *Acta Math.* 197 (2006), 53–127, Theorem 4.1 and Corollary 4.7) to deduce Theorem 1.1 and
  Corollary 4.2.
- **Smoothness upgrade ($C^1 \to C^\infty$)**: In `main.tex:676–677`, the authors deduce $C^\infty$
  smoothness of the signed radial map $\widehat{f}$ on real vertex slices when the complex slice
  diffeomorphism $f$ is $C^\infty$. In `RealMomentAngleUniqueness.lean`
  (`TorusEquivC1Diffeo.contDiffOn_signedRadiusMap_top` and
  `TorusEquivC1Diffeo.contDiffOn_radiusMap_top`), this upgrade is proved explicitly via Hadamard's
  lemma ($F_k(u) = u_k \int_0^1 \frac{\partial f_k}{\partial u_k}(u_1,\dots,s u_k,\dots,u_n)\,ds$)
  and parametric differentiation under the integral sign, yielding full $C^\infty$ diffeomorphisms
  in Theorem 4.1(2)–(3), Theorem 1.1, and Corollary 4.2 alongside the $C^1$ versions.
- **Statement note (`## Formalization Notes`)**: In Lemma 4.5(1) (`main.tex:608–612`), lifting
  the continuous `Circle`-valued phase function $\omega_k \colon A \cap \mathbb{R}^n_{\ge} \to S^1$
  to a global continuous real-valued angle $\psi_k \colon A \cap \mathbb{R}^n_{\ge} \to \mathbb{R}$
  requires simple connectedness (such as star-convexity at $0$) of $A \cap \mathbb{R}^n_{\ge}$,
  which holds automatically on every vertex slice $S_v^P \cap \mathbb{R}^n_{\ge}$ used in
  Theorem 4.1. The unconditional `Circle`-valued phase continuity, the star-convex real lift, and
  an explicit punctured-torus counterexample on $A \subseteq \mathbb{C}^2$ are all formalized; all
  downstream results (Lemma 4.5(2)–(3), Theorem 4.1, Corollary 4.2, and Theorem 1.1) hold in full
  without additional hypotheses. See `## Formalization Notes`.

## Shared Toric-Topology Modules (`PaperLib`)

- `PaperLib.AlgebraicTopology.ToricTopology.QuadricMomentAngle`: facet slack maps, quadric
  complex and real moment-angle carriers (`QuadricComplexMomentAngle`, `QuadricRealMomentAngle`),
  coordinatewise $(S^1)^F$- and $(\mathbb{Z}^\times)^F$-actions and stabilizers, orbit projections
  and orbit-space homeomorphisms onto `P.carrier`, canonical real section, and vertex affine slack
  coordinates.
- `PaperLib.AlgebraicTopology.ToricTopology.QuadricManifold`: embedded $C^\infty$ submanifold
  structures (`𝓡 (Fintype.card F + n)` on `QuadricComplexMomentAngle` and `𝓡 n` on
  `QuadricRealMomentAngle`), smooth action instances, and compact manifold properties.
- `PaperLib.AlgebraicTopology.ToricTopology.PolytopeCorners`: linear and quadratic
  manifold-with-corners smooth structures (`LinearPolytopeCorners`, `QuadraticPolytopeCorners`) on a
  compact simple $H$-polytope modeled on `𝓡c n` (`EuclideanQuadrant n`), vertex charts, and smooth
  descent of the real orbit projection onto `QuadraticPolytopeCorners`.
- `PaperLib.AlgebraicTopology.ToricTopology.BosioMeersseman`: the published external
  Bosio–Meersseman equivariant diffeomorphism `megatheorem`
  (`PaperLib.GeomHPolytope.bosio_meersseman_equivariant_diffeomorph`), bundled weakly equivariant corollaries,
  unconditional rescaling and ambient affine-equivalence base cases, and the $\Delta^2 \times
  \Delta^2$ vs. $\Delta^1 \times \Delta^3$ sharpness counterexample under standard Lean axioms.

## Source-to-Lean Map (`Papers/arxiv_2503_00446/`)

| Source Section & Item (`main.tex`) | Module | Key Lean Declarations |
|:--- |:--- |:--- |
| §2 (Ex. 2.1, Def. 2.2, Ex. 2.3): Gale matrices, radial maps, sphere diffeomorphisms | `MomentAngleQuadrics.lean` | `jPolytope`, `IsGaleMatrix`, `exists_galeMatrix`, `diagram_complex_comm`, `diagram_real_comm`, `diagram_realToComplex_rho`, `stdSimplexQuadricComplexDiffeomorph`, `stdSimplexQuadricRealDiffeomorph` |
| §2 (Thm. 2.4, `[BP15, Thm. 6.1.5]`): quadric zero locus, gradient independence, normal-bundle trivialisations | `MomentAngleNormalBundle.lean` | `quadricComplexMomentAngleSet_eq_zeroLocus`, `quadricRealMomentAngleSet_eq_zeroLocus`, `linearIndependent_fderiv_quadricComplexPoly`, `quadricComplexNormalBundleTriv`, `quadricRealNormalBundleTriv` |
| §2 (Ex. 2.5): complex & real vertex slices $S_v^P$, open charts $U_v$, $W_{v,\varepsilon}$, transitions | `VertexChartAtlas.lean` | `vertexComplexSlice`, `starConvex_vertexComplexSlice_nonnegSlice`, `complexVertexOpen_diffeomorph`, `complexVertexOpen_transition`, `realSignedChart_diffeomorph`, `nonempty_realSignedChart_inter_iff`, `realSignedChart_transition` |
| §3 (Def. 3.6): facet collars, consistent collar systems, multi-collar permutation invariance | `FacetCollarDefs.lean` | `IsFacetCollar`, `IsConsistentCollarPair`, `IsConsistentCollarSystem`, `multiCollar`, `multiCollar_perm_invariant_of_system` |
| §3 (Prop. 3.7): downward-induction vector fields & smooth transition blending | `PolytopeCollarFields.lean`, `PolytopeCollarInduction.lean`, `PolytopeCollars.lean` | `IsCoherentDualSlackSystem`, `exists_coherentDualSlackSystem`, `multiCollar_formula`, `exists_consistentCollarSystem_with_fields`, `exists_consistentCollarSystem` |
| §3 (Def. 3.1, Ex. 3.2–3.3, Rem. 3.4, Prop. 3.5): vertex-chart transitions & Gaifullin rescaling diffeomorphism $P_{\mathrm{lin}} \simeq_{\mathrm{diff}}^\infty P_{\mathrm{quad}}$ | `GaifullinRescaling.lean`, `CornersCollar.lean` | `collarSqrtMap`, `quadraticVertexChart_transition_eq`, `linearVertexChart_transition_eq`, `gaifullinForward`, `gaifullinInverse`, `linearToQuadraticDiffeomorph`, `linearToQuadraticDiffeomorph_activeFacets`, `exists_linearToQuadraticDiffeomorph` |
| §4: Odd-sphere antipodal obstruction to Bosio–Meersseman isotopy (`main.tex:495–501`) | `OddSphereAntipodal.lean` | `sphereAntipodalDiffeomorph`, `sphereDegree_sphereAntipodal_odd`, `not_homotopic_sphereAntipodal_id_odd`, `oddSphere_antipodal_counterexample` |
| §4 (Lemma 4.5): polar decomposition, phase continuity, star-convex real lift, and $C^1$ real extension | `EquivariantPolar.lean`, `PhaseLiftCounterexample.lean`, `EquivariantCalculus.lean` | `TorusEquivC1Diffeo`, `TorusEquivC1Diffeo.continuousOn_phaseUnit`, `TorusEquivC1Diffeo.exists_continuous_realPhase_of_starConvex`, `not_exists_continuous_realPhase_puncturedTwist`, `TorusEquivC1Diffeo.contDiffOn_radiusMap`, `TorusEquivC1Diffeo.signedRadiusMap_c1_equivariant_diffeo` |
| §4 (Lemma 4.4 & Thm. 4.1(1)–(2)): slice descent, global polar phases, and $C^1$ quadratic-corners diffeomorphism | `ComplexToCorners.lean` | `orbitHomeomorphOfComplexDiffeo`, `complexVertexOpen_active_indep_of_inactive`, `vertexSliceDiffeomorph`, `sliceDiffeoOfComplex`, `exists_polar_form_of_complexDiffeo`, `quadraticCornersDiffeomorphOfComplex`, `quadraticCornersDiffeomorphOfComplex_boundary_deriv` |
| §1 & §4 (Thm. 4.1(3), Thm. 1.1, Cor. 4.2): Hadamard $C^\infty$ upgrade, real moment-angle uniqueness, and standard-axiom non-vacuity witness | `RealMomentAngleUniqueness.lean` | `TorusEquivC1Diffeo.contDiffOn_signedRadiusMap_top`, `quadraticCornersSmoothDiffeomorphOfComplex`, `realMomentAngleSmoothDiffeomorphOfComplex`, `equivariant_polar_and_real_diffeomorph_of_complex`, `exists_equivariant_diffeomorph_quadricReal_of_geomNerve_equiv`, `exists_weakEquivariantDiffeomorph_quadricReal_of_isCombEquiv`, `exists_linearPolytopeCorners_diffeomorph_of_geomNerve_equiv`, `witness_anisotropic_triangle_all_hypotheses` |
