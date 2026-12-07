# Family of Riemannian Problems on the Heisenberg Group (`arXiv:2511.20491v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Yu. Sachkov, *"Family of Riemannian problems on the Heisenberg group"* (*Семейство римановых задач на группе Гейзенберга*), `arXiv:2511.20491v1`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Discrepancies identified between compiled statements or proofs in `riem_heis.tex` (`arXiv:2511.20491v1`, Yu. Sachkov, *"Family of Riemannian problems on the Heisenberg group"*) and the verified Lean 4 theorems:

1. **Section 3, eq. (8) — angle interval typo**
   - **Printed text**: Writes $\theta \in \left[\frac{\pi}{2}, \frac{\pi}{2}\right]$.
   - **Mathematical correction**: As used throughout Sections 4, 6, 7, and 9 (Proposition 1 / *Предложение 1*, Theorem 1 / *Теорема 1*, Theorem 2 / *Теорема 2*, and $r_i$), the ellipsoid parameterization interval is $\theta \in \left[-\frac{\pi}{2}, \frac{\pi}{2}\right]$ (`ConjugatePoints.lean`, `CutAndOptimality.lean`).

2. **Section 4, spherical Jacobian determinant — power of $\varepsilon$**
   - **Printed text**: Displays $J = \frac{\partial(x, y, z)}{\partial(\theta, \varphi, t)} = \frac{\varepsilon^4 \cos\theta}{\sin^4\theta} f(\theta, \tau)$.
   - **Mathematical correction**: Differentiating eqs. (5)–(7) with $\varepsilon h_3 = \sin\theta$ yields $\frac{\varepsilon^3 \cos\theta}{\sin^4\theta} f(\theta, \tau)$.
   - **Lean proof & counterexample** (`Papers/arxiv_2511_20491/ConjugatePoints.lean`): `det_fderiv_expEps` proves the $\varepsilon^3$ formula, and `spherical_jacobian_ne_eps_pow_four` verifies that at $(\varepsilon, \theta, \varphi, t) = (2, \pi/6, 0, \pi)$ the Jacobian differs from the $\varepsilon^4$ expression.

3. **Section 4, Proposition 1 (*Предложение 1*) — missing sign on conjugate $z$-coordinate**
   - **Printed text**: For $\theta \in (-\frac{\pi}{2}, 0) \cup (0, \frac{\pi}{2})$, states the conjugate point as $\left(0, 0, \pi\varepsilon^2 \frac{1 + \sin^2\theta}{\sin^2\theta}\right)$, omitting the sign of $\sin\theta$.
   - **Mathematical correction**: When $\tau = h_3 t = \operatorname{sgn}(\sin\theta) \cdot 2\pi$, eq. (7) gives $z = \operatorname{sgn}(\sin\theta)\,\pi\varepsilon^2 \frac{1 + \sin^2\theta}{\sin^2\theta}$. (Compare Theorem 2 (*Теорема 2*)(2), which correctly has $|z| \geq 2\pi\varepsilon^2$.)
   - **Lean proof & counterexample** (`Papers/arxiv_2511_20491/ConjugatePoints.lean`): `expEpsCircle_conjTime` proves the signed formula (`expEpsCircle_conjTime_of_mem_Ioo` recovers the positive case for $\theta \in (0, \pi/2)$), and `expEpsCircle_conjTime_ne_unsigned_of_neg` refutes the unsigned expression at $\varepsilon = 1$, $\theta = -\pi/4$, $\varphi = 0$.

4. **Section 6, Theorem 1 (*Теорема 1*)(2) and proof — endpoint inclusion and $\varepsilon$ typos**
   - **Printed text**: States that for $\theta \neq 0$, $\operatorname{Exp}(\theta, \varphi, t)$, $t \in [0, t_1]$, is optimal if and only if $t_1 \in \left(0, \frac{2\pi\varepsilon}{|\sin\theta|}\right)$ (open at the right endpoint). In addition, the proof prints $\frac{2\pi}{\sin\theta}$, $\frac{2\pi}{\varepsilon}$, and $\frac{2\pi}{\varepsilon \sin\theta}$ / $\frac{2\pi}{\varepsilon |\sin\theta|}$ instead of $\frac{2\pi\varepsilon}{\sin\theta}$, $2\pi\varepsilon$, and $\frac{2\pi\varepsilon}{|\sin\theta|}$.
   - **Mathematical correction**: By continuity of Riemannian distance (and as stated with $\leq$ in the proof and used in Section 7's $t_{\mathrm{cut}}$ and Section 9's $r_i$), trajectories remain optimal up to and including the cut time: $t_1 \in \left(0, \frac{2\pi\varepsilon}{|\sin\theta|}\right]$.
   - **Lean proof & counterexample** (`Papers/arxiv_2511_20491/CutAndOptimality.lean`): `isTimeOptimalTrajectory_expEpsCircle_iff` establishes the half-open interval `Ioc 0 (2 * π * ε / |sin θ|)`, and `isTimeOptimalTrajectory_endpoint_counterexample` proves that at $\varepsilon = 1$, $\theta = \pi/2$, $\varphi = 0$, $t_1 = 2\pi$, the trajectory is time-optimal even though $2\pi \notin (0, 2\pi)$.

5. **Section 8, Proposition 3 (*Предложение 3*)(2) — printed critical sphere radius $2\pi\varepsilon^2$**
   - **Printed text**: States the three sphere smoothness regimes around $r = 2\pi\varepsilon^2$ ($r \in (0, 2\pi\varepsilon^2)$, $r = 2\pi\varepsilon^2$, $r > 2\pi\varepsilon^2$).
   - **Mathematical correction**: Whereas $2\pi\varepsilon^2$ is the vertical coordinate $|z|$ of the cut-locus endpoints $(0, 0, \pm 2\pi\varepsilon^2)$, their Riemannian distance from the origin—and hence the critical radius where $S_\varepsilon(r)$ first hits $\operatorname{Cut}_\varepsilon$—is $r = 2\pi\varepsilon$ (matching Remark 1 / *Замечание 1* and the injectivity radius $r_i = 2\pi\varepsilon$ in Corollary 1 / *Следствие 1*).
   - **Lean proofs & counterexamples** (`Papers/arxiv_2511_20491/Smoothness.lean`):
     - `isEmbeddedSubmanifold_sphere_heisenbergSpace_of_lt`, `isEmbeddedSubmanifold_sphere_heisenbergSpace_away_axis`, and `not_isEmbeddedSubmanifold_sphere_heisenbergSpace_of_gt` prove the corrected threshold $2\pi\varepsilon$.
     - `sphere_nonsmooth_counterexample_lt_two_pi_eps_sq` shows that for $\varepsilon = 2$ and $r = 6\pi < 2\pi \cdot 2^2 = 8\pi$, the sphere `Metric.sphere (toHeisenberg 2 _ 0) (6π)` fails to be a smooth embedded submanifold (since $6\pi > 2\pi \cdot 2 = 4\pi$).
     - `sphere_smooth_counterexample_gt_two_pi_eps_sq` shows that for $\varepsilon = 1/2$ and $r = 3\pi/4 > 2\pi \cdot (1/2)^2 = \pi/2$, the sphere `Metric.sphere (toHeisenberg (1/2) _ 0) (3π/4)` is globally a $C^\infty$ embedded submanifold (since $3\pi/4 < 2\pi \cdot (1/2) = \pi$).

6. **Section 10.1, Proposition 4 (*Предложение 4*) — $\varepsilon$-dependent parameter on RHS**
   - **Printed text**: Writes $\lim_{\varepsilon \to 0} \operatorname{Exp}_{\varepsilon}(\theta, \varphi, t) = \left.\operatorname{Exp}_0(c, \psi, t)\right|_{c = \sin\theta/\varepsilon,\, \psi = \varphi}$ for fixed $\theta \in (-\frac{\pi}{2}, \frac{\pi}{2})$.
   - **Mathematical clarification**: Since $c(\theta) = \sin\theta/\varepsilon$ depends on $\varepsilon$, the limit relation holds either as difference convergence at fixed $\theta$ ($\operatorname{Exp}_\varepsilon(\theta, \varphi, t) - \operatorname{Exp}_0(\sin\theta/\varepsilon, \varphi, t) \to 0$) or as convergence at fixed $(c, \psi)$ under $\theta = \arcsin(\varepsilon c)$ ($\operatorname{Exp}_\varepsilon(\arcsin(\varepsilon c), \psi, t) \to \operatorname{Exp}_0(c, \psi, t)$), whereas evaluating the right-hand side at a fixed positive $\varepsilon_0$ fails for $\theta \neq 0$. (In the displayed proof, the trigonometric factors for $x - x_0$ and $y - y_0$ also contain misprints; the exact coordinate identities $x_\varepsilon = \cos\theta \cdot x_0$ and $y_\varepsilon = \cos\theta \cdot y_0$ yield convergence directly.)
   - **Lean proofs & counterexample** (`Papers/arxiv_2511_20491/SubRiemannianLimit.lean` & `SubRiemannianExp.lean`): `tendsto_expEpsCircle_sub_expZeroCircle` and `tendsto_expEpsCircle_riemannianAngle` formalize both valid statements, while `tendsto_expEps_pi_div_four_eq_zero_and_ne_expZero` proves that for $\theta = \pi/4$, $\varphi = 0$, $t = \pi$, $\lim_{\varepsilon \to 0^+} \operatorname{Exp}_\varepsilon(\pi/4, 0, \pi) = 0$ whereas at $\varepsilon_0 = 1/\sqrt{2}$ the right-hand side equals $(0, 2, \pi/2) \neq 0$.

7. **Section 10.2, Proposition 5 (*Предложение 5*)(2) proof — typographical negation in third case**
   - **Printed text**: Reads «Наконец, пусть $x^2 + y^2 \neq 0$ и $z \neq 0$» (when the first case already treated $x^2 + y^2 \neq 0$ and the second treated $x^2 + y^2 = z = 0$).
   - **Mathematical correction**: The third case in the proof is $x^2 + y^2 = 0$ and $z \neq 0$; the statement of Proposition 5 (*Предложение 5*)(2) itself is true and proved in `tendsto_indicator_cutSetFamily` (`SubRiemannianLimit.lean`) and `tendsto_indicator_cutLocusCoordFamily` (`MetricConvergence.lean`).

## Source & Attribution

- **Title**: *Family of Riemannian problems on the Heisenberg group*
- **Author(s)**: Yu. Sachkov
- **Copyright**: Copyright © 2025 Yu. Sachkov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.20491 (`arXiv:2511.20491v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source file formalized**: `riem_heis.tex` (`arXiv:2511.20491v1`).
- **Coverage**: All compiled mathematical definitions, theorems, propositions, corollaries, and proofs (Theorems 1–2 / *Теоремы 1–2*, Propositions 1–7 / *Предложения 1–7*, Corollary 1 / *Следствие 1*, Remark 1 / *Замечание 1*, and the Section 10.3 Kuratowski continuity conjecture) are formalized inside `namespace Papers.arxiv_2511_20491` using canonical Riemannian, manifold, and sub-Riemannian carriers from `Mathlib`, `TauCeti` (`TauCeti.Nil`, `TauCeti.Manifold.firstConjugateTime`, `TauCeti.Manifold.cutLocus`, `TauCeti.Manifold.injectivityRadius`), and `PaperLib` (`Heisenberg.WithCCMetric`, `Heisenberg.ccDist`, `Manifold.IsEmbeddedSubmanifold`).
- **Scope notes**:
  - Several typographical or boundary discrepancies in `riem_heis.tex` (notably the radius threshold `2π ε` vs. printed `2π ε²` in Proposition 3(2), endpoint inclusion in Theorem 1(2), the sign factor in Proposition 1, and parameter coupling in Proposition 4) are documented alongside compiling counterexamples and proved repairs in `## Formalization Notes`.
  - As noted in Remark 1 (*Замечание 1*) of the paper, smoothness of the critical sphere `S_ε(2π ε)` at the two vertical poles `(0, 0, ±2π ε²)` remains open; `SlabDiffeomorph.lean` and `Smoothness.lean` formalize the smooth hemisphere parameterizations on the open unit disk `{h₁² + h₂² < 1}` and prove that all `2 × 2` Jacobian minors vanish at `(0, 0)` (while `S_ε(2π ε) ∩ {x² + y² ≠ 0}` is proved to be a `2`-dimensional `C^∞` embedded submanifold).
  - Figures 1–8 in `riem_heis.tex` are illustrative plots of optimal trajectories and sphere cross-sections; the mathematical properties highlighted around them (rotational invariance around the `z`-axis and full Kuratowski continuity of metric spheres as `ε → 0⁺`) are proved in `SubRiemannianLimit.lean` and `MetricConvergence.lean`.

## Module Map

- [`Manifold.lean`](Papers/arxiv_2511_20491/Manifold.lean) (Section 2) — Left-invariant frame `{X₁, X₂, X₃}`, contact 1-form, Riemannian metric carrier `HeisenbergSpace ε hε`, isometry `toNilIsometry` with `TauCeti.Nil`, completeness, and homothety distance scaling.
- [`ExponentialMap.lean`](Papers/arxiv_2511_20491/ExponentialMap.lean) (Section 3) — Smooth real-analytic geodesic exponential map `cartExpEps` / `expEps` / `expEpsCircle` and Levi-Civita identification with `TauCeti.Manifold.riemannianExp`.
- [`Extremals.lean`](Papers/arxiv_2511_20491/Extremals.lean) (Section 3) — Pontryagin normal Hamiltonian system, conservation of `H = 1/2`, absence of nontrivial abnormal extremals, and classification of normal extremals.
- [`OptimalControl.lean`](Papers/arxiv_2511_20491/OptimalControl.lean) (Section 2) — Time-optimal control problem `P_ε` over Lipschitz trajectories with measurable `L^∞` controls (`IsAdmissibleTrajectory`), global controllability (`exists_isAdmissibleTrajectory`), and identification of time-optimal trajectories with unit-speed minimizing geodesics.
- [`ConjugatePoints.lean`](Papers/arxiv_2511_20491/ConjugatePoints.lean) (Section 4) — Cartesian and spherical Jacobians, slab non-degeneracy, **Proposition 1** (*Предложение 1*: `firstConjugateTime_prop_conj`, `expEpsCircle_conjTime`), and formalization notes counterexamples.
- [`ExpDiffeomorph.lean`](Papers/arxiv_2511_20491/ExpDiffeomorph.lean) (Section 5) — **Proposition 2** (*Предложение 2*: `expNDiffeomorph`) establishing the global diffeomorphism `N ≃ₘ^∞ D` via proper covering theory and `τ = π` loop winding, plus slab injectivity and image.
- [`SubRiemannianExp.lean`](Papers/arxiv_2511_20491/SubRiemannianExp.lean) (Section 10) — Sub-Riemannian problem `P_0` over Lipschitz horizontal trajectories with measurable `L^∞` controls (`IsSubRiemannianAdmissible`), metric monotonicity `dist_heisenbergSpace_anti`, comparison `dist_heisenbergSpace_le_ccDist`, real-analytic `expZero`, frequency/angle bridge (eq. (17)), and uniform `O(ε²)` error bound.
- [`SubRiemannianLimit.lean`](Papers/arxiv_2511_20491/SubRiemannianLimit.lean) (Subsections 10.1–10.3) — **Proposition 4** (*Предложение 4*: `tendsto_expEpsCircle_riemannianAngle`, `tendsto_expEpsCircle_sub_expZeroCircle`) + fixed-`ε` counterexample, **Proposition 5** (*Предложение 5*) on `cutSetFamily`, **Propositions 6–7** (*Предложения 6–7*), rotational invariance, and full Kuratowski continuity `isKuratowskiContinuousAtZero_sphereFamilyParam`.
- [`SlabDiffeomorph.lean`](Papers/arxiv_2511_20491/SlabDiffeomorph.lean) (Section 8) — Global `C^∞` slab diffeomorphism `cartSlabDiffeomorph`, totalized smooth logarithm `cartLogTotal`, conical tangent rays at conjugate angles, and **Remark 1** (*Замечание 1*) pole parameterizations with vanishing `2 × 2` minors.
- [`CutAndOptimality.lean`](Papers/arxiv_2511_20491/CutAndOptimality.lean) (Sections 6, 7, 9) — **Theorem 1** (*Теорема 1*: `isTimeOptimalTrajectory_expEpsCircle_iff` + endpoint counterexample), **Theorem 2** (*Теорема 2*: `cutLocus_heisenbergSpace_zero`, intrinsic first caustic `firstCaustic` via `TauCeti.Manifold.firstConjugateTime`, `firstCaustic_eq_cutSetFamily`, `firstCaustic_eq_image_ofHeisenberg_cutLocus_zero`), **Corollary 1** (*Следствие 1*: `injectivityRadius_heisenbergSpace`), and metric sphere parameterization `riemannianSphereSet_eq_sphereParamEps`.
- [`DistSmoothness.lean`](Papers/arxiv_2511_20491/DistSmoothness.lean) (Section 8) — **Proposition 3(1)** (*Предложение 3(1)*) coordinate and intrinsic characterizations (`contDiffAt_distFromOrigin_iff`, `contMDiffAt_dist_heisenbergSpace_zero_iff`) of `C^∞` distance regularity off `Cut_ε ∪ {0}`.
- [`Smoothness.lean`](Papers/arxiv_2511_20491/Smoothness.lean) (Section 8) — **Proposition 3(2)** (*Предложение 3(2)*) embedded-submanifold smoothness and vertical-axis singularities of `Metric.sphere` (`isEmbeddedSubmanifold_sphere_heisenbergSpace_of_lt`, `isEmbeddedSubmanifold_sphere_heisenbergSpace_away_axis`, `not_isEmbeddedSubmanifold_sphere_heisenbergSpace_of_gt`), counterexamples to the printed `2π ε²` radius threshold, and **Remark 1** (*Замечание 1*) hemisphere surjectivity.
- [`MetricConvergence.lean`](Papers/arxiv_2511_20491/MetricConvergence.lean) (Section 10) — Metric-carrier synthesis: pointwise convergence `d_ε → Heisenberg.ccDist`, `ccSphereSet_eq_sphereParamZero`, `P_0` global controllability and cut-set dichotomy, and Propositions 5 and 7 (*Предложения 5 и 7*, plus full Kuratowski continuity) on `TauCeti.Manifold.cutLocus` and `metricSphereFamily`.
