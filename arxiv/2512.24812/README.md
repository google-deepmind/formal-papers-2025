# Formalization of `arXiv:2512.24812v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Four collapsing one-dimensional particles: a dynamical
system approach of the spherical billiard reduction** by Roberto Castorrini and Théophile Dolmaire
(`arXiv:2512.24812v2`), proving the paper's analytical theorems, propositions, lemmas, and
constructive counterexamples **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Four collapsing one-dimensional particles: a dynamical system approach of the spherical billiard reduction*
- **Author(s)**: Roberto Castorrini, Théophile Dolmaire
- **Copyright**: Copyright © 2026 Roberto Castorrini, Théophile Dolmaire (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.24812 (`arXiv:2512.24812v2`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized results**:
  - **Model & spherical reduction** (Sections 2.1, 2.3, 3.1): binary inelastic scattering
    (`scatterVel`), four-particle relative collision matrices $A, B, C, J$, angular initial
    parameterization, and the geometric $\mathfrak{b}$-to-$\mathfrak{b}$ algorithm (`algoStep`,
    `algoBToB`, `algoSphericalBToB`).
  - **Piecewise projective equivalence** (Section 3, Theorem 3.3): closed-form
    reduction of `algoBToB` to branch matrices $P_1, P_2, P_3, P_4$ across all four collision
    blocks ($\mathfrak{ab}, \mathfrak{acb}, \mathfrak{cb}, \mathfrak{cab}$) on
    `strictRegularBilliardLocus`, together with the $y = 0$ simultaneous $\mathfrak{a}$-$\mathfrak{c}$
    counterexample and smooth extension via $A C = C A$.
  - **Quadrant invariance, switching discontinuities & global contraction** (Sections 3 & 8):
    forward invariance of $X_+$ and $X$, non-existence of continuous extensions across the
    switching planes $\alpha y - x = 0$ and $\alpha y - z = 0$, Euclidean norm-expansion
    counterexamples, and global contraction of $\mathfrak{P}_r$ in the four-particle inverse-mass
    quadratic form `invMassNormSq` giving exponential Euclidean convergence to $0$.
  - **Stability windows** (Section 4 & Appendix B): trace polynomials $P_n(r)$, reciprocal
    lower-bound window polynomials $Q_n(r)$ with exact factorizations and roots for $n = 1, 2, 3$,
    and Chebyshev upper-bound critical thresholds $r_{\mathrm{crit},2}(n)$ with monotonic limit
    $7 - 4\sqrt{3}$.
  - **Spectral analysis & branch-cone dynamics** (Sections 5.1–5.2, Propositions 5.1 & 5.3):
    real/complex eigenvalues, eigenspaces, invariant planes, $2 \times 2$ similarity matrices,
    $J$-conjugacy $P_3 = J P_1 J$, finite-time exit from the $P_1/P_3$ cones for $r > 7 - 4\sqrt{3}$,
    hyperbolic escape vs. stable-manifold trajectories for $P_2$ on $(0, 3 - 2\sqrt{2})$.
  - **Invariant ellipses & quasi-periodic foliation** (Sections 5.2, 6.1–6.2, 8.1):
    $\mathrm{SL}_2(\mathbb{R})$ planar strip action of $P_2$, conjugacy to Euclidean rotations on
    $(3 - 2\sqrt{2}, 1]$, positive 2D Lebesgue measure foliation by invariant ellipses, resonant
    periodic orbit families, and uncountably many irrational parameters yielding dense orbits.
  - **Periodic patterns `132312` & `13223122`** (Sections 7.1–7.2, Theorems 7.1 & 7.3, Remarks 7.2
    & 7.4): palindromic reduction, general 3D projective-linear stability sufficiency/necessity,
    existence/uniqueness/local stability of `132312` on $(r_{\mathrm{crit},132^J}, 1)$ and
    non-stability on $(0, r_{\mathrm{crit},132^J}]$, global non-stability of `13223122` on $(0, 1)$,
    and an explicit unstable periodic orbit witness for `13223122` at $r = 1/10$.
- **Non-theorem computational & heuristic material**: Every analytical theorem, proposition,
  definition, lemma, remark, and counterexample in the paper is formalized. The remaining parts of
  the source consist of empirical simulation plots (Sections 4, 6, and 7), MATLAB simulation
  listings (Appendices A.1–A.2), numerical/tabulated outputs (Table 6.1 of detected orbits,
  Table B.1 of 12-decimal bounds for $1 \le n \le 100$, and Table B.2's expanded $Q_4$–$Q_{10}$
  polynomials, whereas `StabilityWindows.lean` defines $P_n$, $Q_n$, and $r_{\mathrm{crit},2}(n)$
  for all $n$ and proves exact closed/factorized forms for $n = 1, 2, 3$), and informal open
  questions or heuristic perspectives on higher-order pattern families (Section 6.2), physical
  collapse realizations (Section 7.3), empirical measure/Lyapunov recipes (Section 8.1), and
  period-adding/border-collision cascades (Section 8.2). The feasibility inequalities checked only
  graphically in Sections 7.1–7.2 are proved purely analytically in
  [`Pattern132312.lean`](Papers/arxiv_2512_24812/Pattern132312.lean) and [`Pattern13223122.lean`](Papers/arxiv_2512_24812/Pattern13223122.lean).

## Module Inventory

| Module | Paper Section(s) | Key Formalized Results |
| :--- | :--- | :--- |
| [`Papers/arxiv_2512_24812.lean`](Papers/arxiv_2512_24812/) | All | Root umbrella exporting all 11 leaf modules |
| [`Defs.lean`](Papers/arxiv_2512_24812/Defs.lean) | Sec. 2.1, 2.3, 3.1, 4, 6.2 | `scatterVel`, `collMatrixA`–`C`, `revMatrixJ`, `algoBToB`, `billiardDomainX`, `strictRegularBilliardLocus` |
| [`BilliardMap.lean`](Papers/arxiv_2512_24812/BilliardMap.lean) | Sec. 3.2, 6.2, 8, App. A.2 | `bToBMatrix1`–`4`, `branchCone`, `orientVec`, `piecewiseBToB`, `sphericalBToB`, `projBToB`, `FollowsWord`, `stripCoord` |
| [`PiecewiseLinear.lean`](Papers/arxiv_2512_24812/PiecewiseLinear.lean) | Sec. 3 (Thm. 3.3) | `algoSphericalBToB_eq_sphericalBToB`, `algoBToB_projBToB_eq_of_mem_strictRegularBilliardLocus`, `exists_mem_regularBilliardLocus_algoSphericalBToB_eq_none` |
| [`Contraction.lean`](Papers/arxiv_2512_24812/Contraction.lean) | Sec. 3 (Rmk. 3.5–3.6), Sec. 8 | `not_exists_continuousOn_posBilliardDomainX_eqOn_sphericalBToB`, `not_forall_norm_piecewiseBToB_le`, `invMassNormSq_piecewiseBToB_le`, `tendsto_iterate_piecewiseBToB_zero` |
| [`StabilityWindows.lean`](Papers/arxiv_2512_24812/StabilityWindows.lean) | Sec. 4, App. B | `stabilityTracePoly`, `lowerWindowPoly`, `upperWindowCrit`, `revMatrixJ_mul_collMatrixBA_pow_upperWindowCrit`, `tendsto_upperWindowCrit_atTop` |
| [`Spectral.lean`](Papers/arxiv_2512_24812/Spectral.lean) | Sec. 5.1–5.2 (Prop. 5.1, 5.3) | `charpoly_bToBMatrix1`–`3`, `eigvalP1_endpoint_jordan`, `eigvalP2_endpoint_eq`, `bToBMatrix1_finite_time_escape`, `bToBMatrix2_hyperbolic_escape_of_dom_ne_zero`, `bToBMatrix2_stable_manifold_counterexample` |
| [`QuasiPeriodic.lean`](Papers/arxiv_2512_24812/QuasiPeriodic.lean) | Sec. 5.2, 6.1–6.2, 8.1 | `ellipseChart_stripMapP2`, `volume_ellipticRegion_pos`, `sphericalBToB_iterate_eq_self_of_thinStripeRestitution`, `closure_range_sphericalBToB_iterate_eq_of_irrational`, `uncountable_irrational_rotAngleBeta` |
| [`Palindromic.lean`](Papers/arxiv_2512_24812/Palindromic.lean) | Sec. 7 | `IsPeriodicWordPoint`, `IsLocallyStableWordPoint`, `followsWord_palindromic_of_neg_eig`, `det_kalman_eq_zero_of_eig_orth`, `quadratic_roots_norm_lt_iff` |
| [`ProjectiveStability.lean`](Papers/arxiv_2512_24812/ProjectiveStability.lean) | Sec. 7 | `isLocallyStableWordPoint_of_dominant_eig`, `IsLocallyStableWordPoint.dominant_eigenvalue`, `IsLocallyStableWordPoint.palindromic_neg_dominant_eig` |
| [`Pattern132312.lean`](Papers/arxiv_2512_24812/Pattern132312.lean) | Sec. 7.1 (Thm. 7.1, Rmk. 7.2) | `domEig132J`, `critR132J_mem_Ioo_decimal`, `isLocallyStableWordPoint_pat132`, `existsUnique_isPeriodicWordPoint_pat132`, `not_exists_isLocallyStableWordPoint_pat132_of_le_critR132J` |
| [`Pattern13223122.lean`](Papers/arxiv_2512_24812/Pattern13223122.lean) | Sec. 7.2 (Thm. 7.3, Rmk. 7.4) | `existsUnique_critR1322J_1`, `existsUnique_critR1322J_2`, `not_exists_isLocallyStableWordPoint_pat1322`, `exists_isPeriodicWordPoint_pat1322_one_tenth` |

## Verification

All checks can be run from the repository root via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2512_24812
lake exe axioms --module Papers.arxiv_2512_24812
```

## Formalization Notes

This section records discrepancies identified between the compiled LaTeX source of Roberto
Castorrini and Théophile Dolmaire, *Four collapsing one-dimensional particles: a dynamical system
approach of the spherical billiard reduction* (`arXiv:2512.24812v2`,
`Dynamical_System_Study_Spherical_Reduction_v_5_04.02.2026.tex`) and the formal statements
verified in Lean 4. Every entry below is backed by a compiling Lean counterexample on the paper's
actual carriers and a sharp repaired theorem.

### 1. Domain of Theorem 3.3 and the Simultaneous $\mathfrak{a}$-$\mathfrak{c}$ Hyperplane $\{y = 0\}$ (`arXiv:2512.24812v2`, Section 3)

- **Source location**: Section 3, Theorem 3.3, displayed piecewise definition (3.5) and the
  accompanying equivalence display (3.7).
- **Discrepancy**: The domain condition in (3.7) states that
  $\widehat{\mathfrak{P}}(u) = \mathfrak{P}(u)/|\mathfrak{P}(u)|$ holds for all
  $u = (x,y,z) \in X$ satisfying $x \neq 0$, $z \neq 0$, $\alpha y - x \neq 0$, and
  $\alpha y - z \neq 0$, omitting the condition $y \neq 0$. The piecewise formula (3.5) specifies
  strict inequalities $y > 0$ (branches $P_1, P_2$) and $y < 0$ (branches $P_3, P_4$), leaving
  $y = 0$ unassigned; furthermore, on $\{y = 0\}$ the geometric algorithm of Definition 2.1
  evaluates $q(0) \cdot v(0) = -y(x^2 + z^2) = 0$, corresponding to simultaneous $\mathfrak{a}$ and
  $\mathfrak{c}$ first collisions, so `algoStep` and `algoBToB` terminate with `none`. In addition,
  Theorem 3.3 states the opposite-quadrant extension as $\mathfrak{P}(u) = -\mathfrak{P}(-u)$,
  whereas Step 1 of Definition 2.1 replaces $u$ by $-u$ when $u \cdot e_x < 0$ (even symmetry on
  $\mathbb{S}^2$, agreeing projectively in $\mathbb{P}_2(\mathbb{R})$).
- **Lean witness**: `exists_mem_regularBilliardLocus_algoSphericalBToB_eq_none` (along with
  `algoBToB_eq_none_of_coord_one_eq_zero`) in
  [`PiecewiseLinear.lean`](Papers/arxiv_2512_24812/PiecewiseLinear.lean).
- **Repaired statement**: Adding $y \neq 0$ (`strictRegularBilliardLocus r`) and orienting via
  `orientVec` (`piecewiseBToB r (-u) = piecewiseBToB r u`, matching Step 1 of Definition 2.1
  literally on $\mathbb{S}^2$ as well as projectively in $\mathbb{P}_2(\mathbb{R})$) yields the
  exact equivalence `algoSphericalBToB_eq_sphericalBToB` and
  `algoBToB_projBToB_eq_of_mem_strictRegularBilliardLocus`. Algebraically, $A C = C A$ implies
  $P_2 = P_4$, so `sphericalBToB` extends across
  $\{y = 0\} \cap \mathrm{openQuadrantCone} \subseteq \mathrm{branchCone}(r, 2)$
  (`mem_branchCone_two_of_coord_one_eq_zero`, `sphericalBToB_eq_of_mem_regularBilliardLocus`).

### 2. Endpoint Eigenvalue Equalities in Proposition 5.1 (`arXiv:2512.24812v2`, Section 5.1)

- **Source location**: Section 5.1, Proposition 5.1 (and its proof).
- **Discrepancies**:
  1. **Right endpoint $r = 7 - 4\sqrt{3}$ of the real regime**: For $r \in (0, 7 - 4\sqrt{3}]$,
     Proposition 5.1 asserts the strict ordering
     $0 < \lambda_{P_1,1} < \lambda_{P_1,2} < \lambda_{P_1,3}$. At the right endpoint
     $r = 7 - 4\sqrt{3}$, the quadratic discriminant $r^2 - 14r + 1$ vanishes, so
     $\lambda_{P_1,2} = \lambda_{P_1,3} = r$ with a single one-dimensional eigenspace
     $\mathrm{Span}\{(2r, \alpha, 0)\}$.
  2. **Right endpoint $r = 1$ of the complex regime**: For $r \in (7 - 4\sqrt{3}, 1]$,
     Proposition 5.1 asserts the strict modulus ordering
     $0 < \lambda_{P_1,1} < |\lambda_{P_1,2}| = |\lambda_{P_1,3}|$. At the elastic endpoint
     $r = 1$, $\lambda_{P_1,1}(1) = |\lambda_{P_1,2}(1)| = |\lambda_{P_1,3}(1)| = 1$, so the
     strict inequality becomes an equality.
- **Lean witnesses**: `eigvalP1_endpoint_jordan` and `eigvalP1_modulus_eq_at_one` in
  [`Spectral.lean`](Papers/arxiv_2512_24812/Spectral.lean).
- **Repaired statements**: `eigvalP1_ordering_Ioc` proves the weak inequality
  $\lambda_{P_1,2} \le \lambda_{P_1,3}$ on $(0, 7 - 4\sqrt{3}]$, `eigvalP1_ordering_Ioo` proves
  strict ordering on the open interval $(0, 7 - 4\sqrt{3})$, and `eigvalP1_modulus_ordering_Ioo`
  proves strict modulus ordering on the open interval $(7 - 4\sqrt{3}, 1)$ alongside the endpoint
  equality `eigvalP1_modulus_eq_at_one` at $r = 1$.

### 3. Endpoint Inequalities and Stable Manifold for $P_2$ (`arXiv:2512.24812v2`, Sections 5.1–5.2)

- **Source location**: Section 5.1, Proposition 5.3 (and its proof), and Section 5.2.
- **Discrepancies**:
  1. **Endpoint equalities and sign inequality**: For $r \in (0, 3 - 2\sqrt{2}]$, Proposition 5.3
     states strict inequalities $\lambda_{P_2,3} < \lambda_{P_2,2} < 0$ and
     $|\lambda_{P_2,2}| < \lambda_{P_2,1} < |\lambda_{P_2,3}|$. At the upper endpoint
     $r = 3 - 2\sqrt{2}$, $\alpha^2 - 2r = 0$, giving $\lambda_{P_2,3} = \lambda_{P_2,2} = -r$ and
     $|\lambda_{P_2,2}| = \lambda_{P_2,1} = |\lambda_{P_2,3}| = r$. Additionally, the proof of
     Proposition 5.3 writes $|\lambda_{P_2,2}| \le \lambda_{P_2,2} \le |\lambda_{P_2,3}|$, whereas
     $\lambda_{P_2,2} < 0 < |\lambda_{P_2,2}|$.
  2. **Non-escaping stable-manifold orbits**: Section 5.2 states that for
     $r < 3 - 2\sqrt{2}$, every orbit starting in the $P_2$-domain exits the domain after finitely
     many iterations except the fixed point $\mathrm{Vect}\{(1,0,-1)\} \cap \mathbb{S}^2$. However,
     nontrivial points in the intersection of `branchCone r .two` with the two-dimensional stable
     manifold $\mathrm{Span}\{(1,0,-1), (r, \alpha - \sqrt{\alpha^2 - 2r}, r)\}$ remain inside
     `branchCone r .two` for all iterates $n \ge 0$ and converge to
     $\|(1,0,-1)\|^{-1}(1,0,-1)$.
- **Lean witnesses**: `eigvalP2_endpoint_eq`, `eigvalP2_ordering_Ioo`, and
  `bToBMatrix2_stable_manifold_counterexample` in [`Spectral.lean`](Papers/arxiv_2512_24812/Spectral.lean).
- **Repaired statements**: `eigvalP2_ordering_Ioo` gives the sharp strict ordering on the open
  interval $(0, 3 - 2\sqrt{2})$ together with $\lambda_{P_2,2} < 0$, and
  `bToBMatrix2_hyperbolic_escape_of_dom_ne_zero` proves finite-time exit from `quadrantCone` under
  the nondegeneracy condition $c_3 \neq 0$ (nonzero unstable-mode component).

### 4. Metric of Global Contraction for $\mathfrak{P}_r$ (`arXiv:2512.24812v2`, Section 8)

- **Source location**: Section 8.
- **Discrepancy**: Section 8 states that for every fixed $r \in (0, 1)$, the unnormalized piecewise
  linear map $\mathfrak{P}_r : \mathbb{R}^3 \to \mathbb{R}^3$ is a strict contraction in the
  Euclidean metric. In fact, regular vectors in both `branchCone r .two` and `branchCone r .one`
  (as well as unit vectors in `strictRegularBilliardLocus r`) can strictly expand in the standard
  Euclidean norm $\|\cdot\|_2$ under a single step of $\mathfrak{P}_r$.
- **Lean witnesses**: `lt_norm_piecewiseBToB_counterexample` ($r = 4/5$, $u = (1, 1, -5)$),
  `lt_norm_piecewiseBToB_branchOne_counterexample` ($r = 9/10$, $u = (1, 10, -20)$), and
  `not_forall_norm_piecewiseBToB_le` in [`Contraction.lean`](Papers/arxiv_2512_24812/Contraction.lean).
- **Repaired statement**: Each branch matrix $P_s(r)$ and the piecewise map $\mathfrak{P}_r$ is
  a strict contraction of ratio $(1+r)/2 < 1$ in the equivalent four-particle inverse-mass
  quadratic form `invMassNormSq u = u 0 ^ 2 + (u 0 - u 1) ^ 2 + (u 1 - u 2) ^ 2 + u 2 ^ 2`
  (`invMassNormSq_piecewiseBToB_le`), which yields exponential Euclidean decay
  $\|\mathfrak{P}_r^n(u)\|_2 \le (1 + \sqrt{2})\big(\frac{1+r}{2}\big)^{n/2}\|u\|_2 \to 0$
  (`norm_iterate_piecewiseBToB_le`, `tendsto_iterate_piecewiseBToB_zero`) and uniqueness of the
  origin fixed point (`piecewiseBToB_eq_self_iff`).
