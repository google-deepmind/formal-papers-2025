# Dynamic Off-the-Grid Untangling of Curves by Riemannian Metric (`arXiv:2507.10359`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Théo Bertrand and Bastien Laville, *Dynamic off-the-grid untangling of
curves by Riemannian metric* (TeX title: *Dynamic off-the-grid untangling of curves with
Reeds-Shepp metric*), `arXiv:2507.10359` (submitted 2025-07-14).

All definitions, lemmas, claims, and theorems in this formalization are proved completely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no
external axioms or megatheorems.

## Scope & Verification Notes

- **Sections 2–4 and Appendices A–D**: Every compiled mathematical definition, lemma, claim, and
  theorem—including the finite-dimensional and cone representer theorems, balanced-recovery
  existence and sparsity, the relaxed Reeds–Shepp Riemannian metric tensor, its contravariant
  inverse, all 27 Levi-Civita Christoffel symbols, the geodesic Euler–Lagrange equation, the Sasaki
  metric and penalized piecewise-geodesic energy, Euclidean and Riemannian metric derivatives,
  lower semicontinuity of the $L^1$ and $L^2$ curve weights, closedness and extreme points of the
  unit regularization ball, polygonal/Bézier/piecewise-geodesic energy contractions and uniform
  convergence, and the $\Gamma$-convergence theorem with all three discretisation instantiations—is
  formalized on canonical `Mathlib` and `TauCeti` carriers.
- **Section 5 (Algorithm and Numerical Illustrations)**: The mathematical definitions underlying
  the Unravelling Frank–Wolfe (UFW) algorithm (feasible curve set, dual certificate, linear oracle
  objective, stopping-criterion bound, and unbalanced amplitude regularizer) are formalized in
  `GammaConvergence.lean`. The PyTorch / `torchdiffeq` numerical experiments, timing benchmarks,
  and synthetic phantom plots in Sections 5.2–5.3 are empirical illustrations carrying no theorem
  statements.
- **Formalization Notes**: Four local discrepancies observed in the compiled LaTeX source (each
  accompanied by a formal counterexample and repaired statement proved under standard Lean axioms)
  together with three standard domain/hypothesis clarifications are documented in
  `## Formalization Notes` below.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2507_10359.Defs` | Curve space `C([0,1], X)`, evaluation maps, `AC^p`, `lengthWeight` & `actionWeight`, `diracFM`, weak-star embedding `toWeakDualBC`, dynamic energy `dynamicEnergy` & `constrainedEnergy`, `RotoTrans d`, `RotoTransTrajectory d`, and `reedsSheppMatrix` / `reedsSheppInvMatrix`. |
| `Papers.arxiv_2507_10359.ReedsShepp` | Symmetry, positive definiteness, norm equivalence, periodicity, and inverse of the relaxed Reeds–Shepp tensor; rotation-matrix orientation counterexample & transpose repair; analytic `ContMDiffRiemannianMetric` both directly on the quotient `RotoTrans 2 = ℝ² × S¹` (`reedsSheppRotoTransMetric`) and on its universal cover `ℝ³` (`reedsSheppRiemannianMetric`) linked by the local Riemannian isometry `rotoTransCover`; formal identification of `TauCeti.Manifold.christoffelMap` with all 27 Levi-Civita Christoffel symbols; geodesic Euler–Lagrange characterization; Riemannian gradient, Riemannian GD step, genuine `TangentBundle` Sasaki metric (`RiemannianGeometry.sasakiRiemannianMetric` from `PaperLib.Geometry.Riemannian.SasakiMetric`), and penalized piecewise-geodesic energy (Section 3, Appendices C–D). |
| `Papers.arxiv_2507_10359.MetricDerivAndExtremal` | Metric derivative optimality, Euclidean and Riemannian metric-derivative identities (Appendix A), geodesic-distance formula note & counterexample, lower semicontinuity of `lengthWeight` and `actionWeight` (Appendix B Lemma 1) with partition-supremum counterexample, and closedness and extreme-point characterization of `unitWeightBall` (Appendix B Lemma 2). |
| `Papers.arxiv_2507_10359.DiscretisationBounds` | Grid sampling `sampleCurve`, polygonal, Bézier, and piecewise-geodesic discretisations (`def:discretisation`), Bernstein derivative and Beta integral identities, energy-contraction inequalities (Section 4.2 Claim), uniform convergence, Riemannian exponential/logarithm specialization, and position-dependent metric counterexample. |
| `Papers.arxiv_2507_10359.RepresenterAndRecovery` | General locally-convex Representer Theorem (`th:rpz`), positive-cone Representer Theorem, Arzelà–Ascoli + Prokhorov compactness of the Benamou–Brenier unit ball, existence of global minimizers for `dynamicEnergy`, and sparse solutions of balanced recovery (Section 2). |
| `Papers.arxiv_2507_10359.GammaConvergence` | Lower semicontinuity of `dynamicEnergy`, pushforward weak-star convergence, the main $\Gamma$-convergence theorem (`gamma_convergence_discretisation`), minimizer convergence, projection idempotence, full instantiations for polygonal and Bézier discretisations in arbitrary real normed spaces and piecewise-geodesic discretisations in metric spaces (including `tendstoGamma_piecewiseGeodesic_of_continuous`), UFW mathematical definitions, and concrete crossing-curve untangling & non-vacuity witnesses (Sections 4–5). |

## Formalization Notes

The following four local discrepancies and three hypothesis/convention clarifications were noted
relative to the compiled LaTeX source of `arXiv:2507.10359` (submitted 2025-07-14). Every
formalization note below is backed by proved results under standard Lean axioms in
`Papers/arxiv_2507_10359/`.

1. **Rotation-matrix orientation in the relaxed Reeds–Shepp quadratic form**
   (`sections/riemann_RS_lift.tex:297-310`, `arXiv:2507.10359`):
   - In Definition (Relaxed Reeds–Shepp metric), after defining
     $g_{(x,\theta)}((\dot x,\dot\theta),(\dot x,\dot\theta)) = |\dot x \cdot e_\theta|^2 + \varepsilon^{-2}|\dot x \wedge e_\theta|^2 + \xi^2|\dot\theta|^2$
     with $e_\theta = (\cos\theta, \sin\theta)$, lines 297–310 equate this quadratic form to
     $\langle R_\theta(\dot x, \dot\theta), \mathrm{diag}(1, \varepsilon^{-2}, \xi^2) R_\theta(\dot x, \dot\theta)\rangle$
     where $R_\theta = \begin{pmatrix}\cos\theta & -\sin\theta \\ \sin\theta & \cos\theta\end{pmatrix}$.
   - With $R_\theta$ as written, the off-diagonal cross term is
     $-2(1 - \varepsilon^{-2})\cos\theta\sin\theta\,\dot x_1 \dot x_2$, which has the opposite sign
     from both the defining formula (lines 294–296) and the explicit metric tensor $g_{ij}$ in
     Appendix C (`main.tex:244-252`). At $\varepsilon = 1/2$, $\xi = 1$, $\theta = \pi/4$, and
     $v = (1, 1, 0)$ (parallel to $e_{\pi/4}$), the defining formula and $g_{ij}$ evaluate to $2$,
     whereas the un-transposed $R_\theta$ expression evaluates to $8$.
   - Counterexample: `Papers.arxiv_2507_10359.erratum_reedsShepp_rotation_sign`
     (`Papers/arxiv_2507_10359/ReedsShepp.lean`).
   - Repair (using $R_\theta^\top = R_{-\theta}$):
     `Papers.arxiv_2507_10359.reedsSheppMatrix_eq_rotMatrix_mul_diag_mul_transpose` and
     `Papers.arxiv_2507_10359.reedsSheppQuad_eq_rotMatrix_transpose`.

2. **Geodesic distance formula** (`sections/riemann_RS_lift.tex:172-175`, Eq. `eq:geodesic-distance`,
   `arXiv:2507.10359`):
   - Equation `eq:geodesic-distance` writes
     $d_g(p, q) \coloneqq \inf_{\gamma \in \mathrm{AC}([0,1], X),\, \gamma(0)=p,\, \gamma(1)=q} \int_0^1 \|\gamma(t)\|_g^2 \, \mathrm{d}t$.
   - The integrand omits the curve derivative $\gamma'(t)$ and squares the speed without taking a
     square root. Even after restoring the derivative, the infimum of the $L^2$ action
     $\int_0^1 \|\gamma'(t)\|_g^2 \, \mathrm{d}t$ equals $d_g(p, q)^2$ rather than $d_g(p, q)$
     (for example, on $\mathbb{R}$ with $p = 0, q = 2$, $\inf \int_0^1 |\gamma'(t)|^2 \, \mathrm{d}t = 4 \neq 2$).
     In Section 4 (`sections/theoretical_results.tex:263-267`), the paper uses the standard
     Riemannian geodesic distance $d_g(p, q) = \inf \int_0^1 \|\gamma'(t)\|_g \, \mathrm{d}t$.
   - Counterexample: `Papers.arxiv_2507_10359.erratum_geodesic_distance_sq`
     (`Papers/arxiv_2507_10359/MetricDerivAndExtremal.lean`).
   - Downstream results use the canonical Riemannian distance (`TauCeti.Manifold.riemannianEDist` /
     `IsRiemannianManifold`).

3. **Partition-supremum formula in the proof of Appendix B, Lemma 1** (`main.tex:184-186`,
   `arXiv:2507.10359`):
   - To prove lower semicontinuity of
     $w(\gamma) = \int_0^1 (\alpha + \beta \|\gamma'(t)\|_g) \, \mathrm{d}t$, the proof writes
     $w(\gamma) = \sup_{t_0 = 0 < t_1 < \dots < t_n = 1} \bigl(\alpha + \beta \sum_{k=0}^{n-1} \frac{d_g(\gamma(t_k), \gamma(t_{k+1}))}{t_{k+1} - t_k}\bigr)$.
   - Dividing the unsquared distance $d_g(\gamma(t_k), \gamma(t_{k+1}))$ by $t_{k+1} - t_k$ causes
     the supremum over partitions to diverge to $+\infty$ for every non-constant curve. For
     $\gamma(t) = t$ on $[0, 1]$ in $\mathbb{R}$ with $\alpha = \beta = 1$, the uniform partition
     of size $n$ yields $\sum_{k=0}^{n-1} \frac{|(k+1)/n - k/n|}{1/n} = n$, so the supremum is
     $+\infty$, whereas $w(\gamma) = 2$.
   - The lemma statement itself holds as written: for the $L^1$ length functional, the partition
     supremum omits the denominator $t_{k+1} - t_k$ (total variation
     $\sup \sum_k d_g(\gamma(t_k), \gamma(t_{k+1}))$); for the $L^2$ kinetic energy
     $\int_0^1 (\alpha + \beta \|\gamma'(t)\|_g^2) \, \mathrm{d}t$, the numerator is squared
     ($\sup \sum_k d_g(\gamma(t_k), \gamma(t_{k+1}))^2 / (t_{k+1} - t_k)$). Both functionals are
     lower semicontinuous.
   - Counterexample: `Papers.arxiv_2507_10359.erratum_lsc_proof_partition_sup_diverges`
     (`Papers/arxiv_2507_10359/MetricDerivAndExtremal.lean`).
   - Repaired proofs of lower semicontinuity:
     `Papers.arxiv_2507_10359.lowerSemicontinuous_lengthWeight` and
     `Papers.arxiv_2507_10359.lowerSemicontinuous_actionWeight`.

4. **Metric-norm scope of the polygonal and Bézier energy-contraction claims**
   (`sections/theoretical_results.tex:197-248`, `arXiv:2507.10359`):
   - In the Claim of Section 4.2, the proofs for polygonal lines (lines 211–226) and Bézier curves
     (lines 227–248) write the norm as $\|\cdot\|_g$ while using the affine ambient-space identity
     $\gamma(\tilde t_{k+1}) - \gamma(\tilde t_k) = \int_{\tilde t_k}^{\tilde t_{k+1}} \gamma'(s) \, \mathrm{d}s$
     and pulling the norm out of the integral.
   - Pulling $\|\cdot\|_g$ across the integral requires the norm to be independent of the base
     point (as in a Euclidean/flat space, matching the paper's Remark at
     `sections/theoretical_results.tex:297-304` and the ambient-space discussion in
     `sections/numerics.tex:385-389`). For the position-dependent relaxed Reeds–Shepp metric
     $g_{\varepsilon,\xi}$ with $\varepsilon = 1/10$ and $\xi = 1$, the horizontal semicircle
     $\gamma(t) = (\sin(\pi t), 1 - \cos(\pi t), \pi t)$ has kinetic energy $2\pi^2$, whereas its
     $k = 1$ polygonal interpolation (which coincides with its degree-$1$ Bézier curve)
     $L(t) = (0, 2t, \pi t)$ has strictly larger Reeds–Shepp kinetic energy $202 + \pi^2$.
   - For any constant metric on an arbitrary real normed space, polygonal and Bézier
     discretisations both satisfy $w(P^n(S_n(\gamma))) \le w(\gamma)$ for all $n \ge 1$ and full
     $\Gamma$-convergence (`tendstoGamma_polygonal`, `tendstoGamma_bezier`); for an arbitrary
     geodesic metric space or complete Riemannian manifold (including $(\mathbb{M}_2, g_{\varepsilon,\xi})$),
     the piecewise-geodesic discretisation satisfies $w(P^n(S_n(\gamma))) \le w(\gamma)$ for all
     $n \ge 1$ (`actionWeight_piecewiseGeodesic_le`, `tendstoGamma_piecewiseGeodesic`).
   - Counterexample: `Papers.arxiv_2507_10359.erratum_reedsShepp_polygonal_bezier_increases_energy`
     (`Papers/arxiv_2507_10359/DiscretisationBounds.lean`).
   - Repaired bounds and $\Gamma$-convergence instantiations:
     `Papers.arxiv_2507_10359.actionWeight_polygonal_le`,
     `Papers.arxiv_2507_10359.actionWeight_bezier_le`,
     `Papers.arxiv_2507_10359.actionWeight_piecewiseGeodesic_le`,
     `Papers.arxiv_2507_10359.tendstoGamma_polygonal`,
     `Papers.arxiv_2507_10359.tendstoGamma_bezier`, and
     `Papers.arxiv_2507_10359.tendstoGamma_piecewiseGeodesic`.

5. **Topological and compactness hypotheses in the Representer Theorem (`representer_theorem`)**
   (`sections/state_of_the_art.tex:175-188`):
   - The source text explicitly notes *"up to some hypotheses"* (`state_of_the_art.tex:175`) and
     writes $F$ as a *"semi-norm"*. For a general seminorm with nontrivial kernel $\ker F \neq \{0\}$,
     the unit ball $\{u \mid F(u) \le 1\}$ contains entire subspaces and therefore has no extreme
     points ($\operatorname{Ext}(\{F \le 1\}) = \emptyset$).
   - `representer_theorem` explicitly assumes a locally convex Hausdorff real TVS $\Omega$, compact
     unit ball $\{u \mid F(u) \le 1\}$ (which forces $\ker F = \{0\}$, matching the paper's
     subsequent Radon-measure and curve-action norm applications), and existence of a minimizer
     $u_0$.

6. **Balanced recovery domain, positive cone, and sparsity bound (`solutions_of_balanced_recovery`)**
   (`sections/Introduction_and_contributions.tex:154-155`, `sections/state_of_the_art.tex:38,342-349`):
   - Matching the paper's standing hypothesis ($\mathcal{X} \subset \mathbb{R}^d$ closed and
     bounded) and positive-measure setting $\mathcal{M}^+$, `solutions_of_balanced_recovery` assumes
     `[CompactSpace X]` and works over `FiniteMeasure` (required since the linear regularizer
     $\int w\,\mathrm{d}\sigma$ is unbounded below on signed measures).
   - For finite-dimensional vector-valued observations $A_i : \mathcal{M}^+(X) \to H$,
     Carathéodory's theorem in $\prod_{i=1}^m H$ yields the sharp sparsity bound
     $p \le m \cdot \dim_{\mathbb{R}} H$ (generalizing the paper's bound $T$ in `state_of_the_art.tex:347`,
     which corresponds to scalar measurements $\dim_{\mathbb{R}} \mathcal{H} = 1$).

7. **Measurability and continuity hypotheses in $\Gamma$-convergence (`gamma_convergence_discretisation`,
   `tendstoGamma_piecewiseGeodesic`)** (`sections/theoretical_results.tex:86-96,156-194`):
   - `gamma_convergence_discretisation` explicitly supplies continuity of $A_i$, measurability of
     $P_n$ and $T_n$, and closedness/measurability of the discretisation ranges.
   - Because an arbitrary choice-selected minimizing geodesic selector `seg` on spaces without
     unique geodesics (such as antipodal pairs on $S^1$) need not be measurable,
     `tendstoGamma_piecewiseGeodesic` explicitly takes `hT_meas`, while
     `tendstoGamma_piecewiseGeodesic_of_continuous` discharges `hT_meas` automatically whenever
     `seg x y t` varies jointly continuously in `(x, y, t)`.

## Source & Attribution

- **Title**: *Dynamic off-the-grid untangling of curves by Riemannian metric*
- **Author(s)**: Bastien Laville, Théo Bertrand
- **Copyright**: Copyright © 2025 Bastien Laville, Théo Bertrand (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.10359 (`arXiv:2507.10359v1`); arXiv math.DG
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
