# Formalization of *Geometry-preserving Numerical Scheme for Riemannian Stochastic Differential Equations*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Geometry-preserving Numerical Scheme for Riemannian Stochastic Differential Equations*
- **Author(s)**: Xi Wang, Victor Solo
- **Copyright**: Copyright © 2025 Xi Wang, Victor Solo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.12631 (`arXiv:2504.12631v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2504_12631` are proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s, no extra axioms, and no assumed
open conjectures.

The formalization covers all analytical mathematical definitions, geometric constructions,
numerical-scheme definitions, and proofs across Sections 2–6.2 and Appendices A–C of the compiled
LaTeX source (`main.tex`, `arXiv:2504.12631v1`), including:
embedded submanifolds as regular constraint zero loci (plus the bridge to
`Manifold.IsEmbeddedSubmanifold`), the second fundamental form, global geodesic existence and
uniqueness, the exponential map `geoExp`, Lemma 1, geodesic Lemma 4, Theorem 1, the Exponential
Euler--Maruyama (`Exp-EM`) scheme (both Algorithm 1's right-endpoint interpolation `expEMPathAlg1`
and Appendix C's adapted left-endpoint interpolation `expEMPath`), Brownian grid-oscillation
estimates, Lemma 2, Lemma 3, Theorem 2 (strong convergence order $(1 - \varepsilon)/2$ for both
`expEMPath` and `expEMPathAlg1`), codimension-$1$ and compact-manifold corollaries,
the spherical Brownian motion Stratonovich-to-Itô SDE (`eq:BW-ISDE`), the multidimensional $C^2$
manifold Itô formula (`eq:def_ST`), the Section 6.2 benchmark observable
$f(x) = \frac{1}{2}x_{n+1}^2$, the closed-form spherical exponential map, and simultaneous
joint-hypothesis witnesses for both interpolations on the curved sphere $\mathcal{S}^{n+1}$ over
canonical Wiener space `MultiWienerSpace (Fin 1)`. Numerical Monte Carlo / baseline execution plots
in Section 6.2–6.3 (Figs. 1–3) lie outside the analytical theorem scope. Mathematical discrepancies
and minor display-convention adjustments identified in the compiled source are documented with
compiling counterexamples and repaired theorems in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Coverage | Summary |
| :--- | :--- | :--- |
| [`Papers.arxiv_2504_12631`](Papers/arxiv_2504_12631/) | Package root | Fourteen leaf modules under `Papers.arxiv_2504_12631` |
| [`EmbeddedManifold`](Papers/arxiv_2504_12631/EmbeddedManifold.lean) | Sections 2.1–2.2, 4 (Assumptions 3–4) | Regular zero loci, normal/tangent projections, second fundamental form, `HasGradLowerBound`, `HasNormalCoercivity`, `HasHigherDerivBounds` |
| [`GeodesicExp`](Papers/arxiv_2504_12631/GeodesicExp.lean) | Section 2.2 | Geodesic ODE characterization, manifold invariance, global existence/uniqueness, `geoCurve` and `geoExp` |
| [`ExpApproximation`](Papers/arxiv_2504_12631/ExpApproximation.lean) | Section 4 (Lemma 1, Theorem 1), Appendices A–B (Lemma 4) | Second fundamental form bound, geodesic Lemma 4 with `repairedApproxConstC3`, third-order `geoExp` Taylor bound |
| [`Errata`](Papers/arxiv_2504_12631/Errata.lean) | Sections 4, Appendices A–B | Compiling counterexamples for codimension $m \ge 2$, omitted geodesic hypothesis in Lemma 4, and factor $3$ in `eq:lem4-nor` |
| [`BrownianGridModulus`](Papers/arxiv_2504_12631/BrownianGridModulus.lean) | Section 5, Appendix C ($\Delta_f$) | Uniform grid oscillation functional `gridOsc` and $\mathcal{O}(\delta^{1-\varepsilon})$ $L^2$ tail/moment bound |
| [`SdeAndScheme`](Papers/arxiv_2504_12631/SdeAndScheme.lean) | Sections 3.1, 4, 5 | Stratonovich-to-Itô SDE `IsManifoldSDESolution`, `geoExp` Borel measurability, `Exp-EM` schemes `expEMPathAlg1` and `expEMPath`, auxiliary process `auxProcess` |
| [`StepErrorDecomposition`](Papers/arxiv_2504_12631/StepErrorDecomposition.lean) | Appendix C | Four-term stepwise decomposition `E^a_k`--`E^d_k`, grid telescoping identity, continuous `[0, T]` supremum bound |
| [`StepErrorMartingale`](Papers/arxiv_2504_12631/StepErrorMartingale.lean) | Appendix C (`eq:c1`--`eq:c2`) | Discrete filtration `gridFiltration`, Gaussian moments, Doob maximal $L^2$ bounds for `E^b_k`, `E^c_k`, `E^d_k` |
| [`StepDiscretizationError`](Papers/arxiv_2504_12631/StepDiscretizationError.lean) | Section 5, Appendix C (Lemma 2, `eq:c3`) | Sixth-moment `stepErrA` bound and Lemma 2 ($\mathcal{O}(\delta^{1-\varepsilon})$ bound for `expEMPath - auxProcess`) |
| [`SphereGeometry`](Papers/arxiv_2504_12631/SphereGeometry.lean) | Sections 2.1, 4, 6.1–6.2 | `Manifold.IsEmbeddedSubmanifold` bridge, compactness sufficiency, closed-form geometry, geodesics, `geoExp`, and SDE coefficients on $\mathcal{S}^n$ |
| [`Convergence`](Papers/arxiv_2504_12631/Convergence.lean) | Sections 3.2, 5 (Lemma 3, Theorem 2) | Grönwall stability (Lemma 3), Theorem 2 (`thm:cov-rate`, strong order $(1 - \varepsilon)/2$) for both `expEMPath` and `expEMPathAlg1`, codimension-$1$ and compact-manifold corollaries |
| [`ManifoldItoApprox`](Papers/arxiv_2504_12631/ManifoldItoApprox.lean) | Section 6.1 support | Dyadic $C^2$ Taylor bound, quadratic-variation martingale difference bound, and $L^1$ Riemann-sum convergence |
| [`ManifoldItoFormula`](Papers/arxiv_2504_12631/ManifoldItoFormula.lean) | Section 6.1 | Gradient-diffusion `BrownianIntegrable` tangent pairings and multidimensional $C^2$ manifold Itô formula (via Mathlib `gradient` and `ProbabilityTheory.hessianMatrix`) |
| [`SphereBrownian`](Papers/arxiv_2504_12631/SphereBrownian.lean) | Sections 6.1–6.2 | Spherical Brownian Itô formula (`eq:def_ST`), observable $\frac{1}{2}x_{n+1}^2$, and curved-sphere $\mathcal{S}^{n+1}$ joint-hypothesis witnesses |

## Shared Upstream Foundations

General mathematical infrastructure is imported from `Mathlib`, `TauCeti`, and `PaperLib`
(`PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic`,
`PaperLib.Probability.BrownianMotion.{BesselProcess,EuclideanStayBall}`,
`PaperLib.Probability.HypoellipticDiffusion.{WienerSpace,PowerSeriesIto}`,
`PaperLib.Probability.StochasticApproximation.MartingaleDifference`,
`PaperLib.Probability.StochasticCalculus.{MultiItoExpectation,PathwiseStieltjes}`,
`PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.{Basic,LocalizedFormula}`,
`PaperLib.Probability.StochasticCalculus.MultidimItoFormula.{Approx,FourthMoment}`,
`PaperLib.Probability.StochasticCalculus.ItoIntegral.{Basic,DoobMaximal,Elementary}`,
`PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization`,
`PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket`,
`PaperLib.Probability.StochasticIntegration.Elementary`,
`TauCeti.Analysis.Calculus.SecondDerivative`,
`TauCeti.Analysis.ODE.Gronwall`,
`TauCeti.Geometry.Manifold.IsManifold.Pi`,
`TauCeti.MeasureTheory.Measure.NNReal`, and
`TauCeti.Probability.*`).

## Formalization Notes

The following statement discrepancies were identified while formalizing the compiled source
`main.tex` (`arXiv:2504.12631v1`). Each item is accompanied by a
compiling Lean counterexample in [`Errata.lean`](Papers/arxiv_2504_12631/Errata.lean) satisfying all stated assumptions
together with the repaired formulation.

### 1. Normal singular-value coercivity in codimension $m \ge 2$ (Section 4, Assumption 3, Lemma 1, Theorem 1, Appendix A)

- **Compiled source**: Assumption 3 (`asm:middle`, lines 223–225) assumes a componentwise lower
  bound $\|\nabla h^l(x)\| \ge L_1 > 0$ for every $x \in \mathcal{M}$ and $l \in [m]$. Appendix A
  (lines 488–493) sets $\mathbf{n}^l = \nabla h^l / \|\nabla h^l\|$, treats $\{\mathbf{n}^l\}_{l=1}^m$
  as an orthonormal basis of $N_x\mathcal{M}$, and concludes Lemma 1 (`lem:sec-fun`),
  $\|\Pi(\mathbf{u}, \mathbf{v})\| \le \sqrt{m}\,(L_2/L_1)\,\|\mathbf{u}\|\|\mathbf{v}\|$, and
  Theorem 1 (`thm:exp`),
  $\|\exp_x(\mathbf{v}) - x - \mathbf{v} - \frac{1}{2}\Pi(\mathbf{v}, \mathbf{v})\| \le C_3 \|\mathbf{v}\|^3$.
- **Discrepancy and repair**: For codimension $m \ge 2$, the normalized gradients $\{\mathbf{n}^l\}$
  span $N_x\mathcal{M}$ but need not be mutually orthogonal, so componentwise norms
  $\|\nabla h^l(x)\| \ge L_1$ do not bound $(N_x^\top N_x)^{-1}$ when constraint gradients become
  nearly collinear. In codimension $m = 1$, componentwise gradient bounds coincide with normal
  coercivity (`HasGradLowerBound.hasNormalCoercivity_of_one` in
  [`EmbeddedManifold.lean`](Papers/arxiv_2504_12631/EmbeddedManifold.lean)), preserving the literal statements
  (`norm_secondFundamentalForm_le_of_one`, `norm_geoExp_sub_taylor_le_of_one`, and
  `strongOrder_expEMPath_sub_sol_le_of_one`). For general $m \ge 1$, Lemma 1, Theorem 1, Lemma 2,
  Lemma 3, and Theorem 2 hold under normal singular-value coercivity `HasNormalCoercivity h L₁`
  ($L_1 \|c\|_2 \le \|\sum_{l=1}^m c_l \nabla h^l(x)\|$), which also holds automatically on any
  compact regular zero locus (`IsRegularZeroLocus.exists_hasNormalCoercivity_of_isCompact` in
  [`SphereGeometry.lean`](Papers/arxiv_2504_12631/SphereGeometry.lean)).
- **Counterexamples**: `counterexampleH2` ($n = 1, m = 2$,
  $h(x) = (x_0 - x_2^2/2,\; x_0 + x_1/20)$ on $\mathbb{R}^3$) satisfies
  `isRegularZeroLocus_counterexampleH2`, `hasGradLowerBound_counterexampleH2` ($L_1 = 1$), and
  `hasHigherDerivBounds_counterexampleH2` ($L_2 = L_3 = 1$), yet at $x_0 = 0$ and tangent vector
  $u_0 = (0, 0, 1)$ gives $\|\Pi_0(u_0, u_0)\| = \sqrt{401} > \sqrt{2} = C_2$
  (`not_lem_sec_fun_codim_two`) and at $v_0 = \frac{1}{100} u_0$ violates Theorem 1
  (`not_thm_exp_codim_two`).

### 2. Omitted geodesic hypothesis in Lemma 4 (`lemma:sec-lip`, Appendix B)

- **Compiled source**: Lemma 4 (`lemma:sec-lip`, lines 498–504) states under Assumptions 3–4 that
  "for any tangent vector fields $\mathbf{v}$, there holds
  $\|\nabla_{\mathbf{v}}\Pi(\mathbf{v}, \mathbf{v})\| \le C_3 \|\mathbf{v}\|^3$."
- **Discrepancy and repair**: For a general smooth tangent vector field $V$ on $\mathcal{M}$,
  directional differentiation yields
  $\nabla_V(\Pi(V, V)) = (\nabla_V \Pi)(V, V) + 2\,\Pi(D_V V, V)$, whose tangential-acceleration
  term depends on spatial derivatives of $V$ and cannot be bounded in terms of $L_1, L_2, L_3$ and
  $\|V(x)\|^3$ alone. Along a geodesic $\gamma(t)$ (satisfying $D_{\gamma'}\gamma' = 0$, i.e.,
  $\gamma'' = \Pi(\gamma', \gamma')$), this extra term vanishes, which suffices for the proof of
  Theorem 1 (`norm_deriv_secondFundamentalForm_along_geodesic_le` and
  `norm_deriv_secondFundamentalForm_along_geoCurve_le` in
  [`ExpApproximation.lean`](Papers/arxiv_2504_12631/ExpApproximation.lean)).
- **Counterexample**: On the unit circle `circleH1` ($h(x) = (\|x\|^2 - 1)/2$ on $\mathbb{R}^2$,
  satisfying `isRegularZeroLocus_circleH1`, `hasGradLowerBound_circleH1` with $L_1 = 1$, and
  `hasHigherDerivBounds_circleH1` with $L_2 = L_3 = 1$), the everywhere-tangent vector field
  `nonGeodField` $V(x) = (1 + 10 x_1)(-x_1, x_0)$ (`nonGeodField_mem_tangentSpace`) satisfies at
  $x_0 = (1, 0)$ ($\|V(x_0)\| = 1$) that
  $\|D(y \mapsto \Pi_y(V y, V y))(x_0)(V x_0)\| = \sqrt{401} > \sqrt{5} = C_3 \|V(x_0)\|^3$
  (`not_lemma_sec_lip_without_geodesic`).

### 3. Missing factor of $3$ in the normal derivative bound (`eq:lem4-nor`) of Lemma 4 (Appendix B)

- **Compiled source**: In the proof of Lemma 4 (`lemma:sec-lip`, lines 520–532), pairing
  $\nabla_{\mathbf{v}}\Pi_{\mathbf{v}}$ with $\mathbf{n}^l = \nabla h^l / \|\nabla h^l\|$ yields
  $\langle \nabla_{\mathbf{v}}\Pi_{\mathbf{v}}, \mathbf{n}^l \rangle = \frac{1}{\|\nabla h^l\|}(\nabla^3 h^l(\mathbf{v}) + \nabla^2 h(\Pi(\mathbf{v}, \mathbf{v}), -\mathbf{v})) \le \frac{L_3 + C_2 L_2}{L_1}\|\mathbf{v}\|^3$,
  producing `eq:lem4-nor`,
  $\|(\nabla_{\mathbf{v}}\Pi_{\mathbf{v}})^\perp\| \le \sqrt{m}\,\frac{L_3 + C_2 L_2}{L_1}\|\mathbf{v}\|^3$,
  and $C_3 = \sqrt{C_2^4 + m\bigl((L_3 + C_2 L_2)/L_1\bigr)^2}$.
- **Discrepancy and repair**: Differentiating
  $\langle \Pi_{\gamma(t)}(\gamma'(t), \gamma'(t)), \nabla h^l(\gamma(t)) \rangle = -D^2 h^l(\gamma(t))(\gamma'(t), \gamma'(t))$
  along a geodesic $\gamma$ with $\gamma'' = \Pi_{\gamma}(\gamma', \gamma')$ produces two copies
  of $-D^2 h^l(\Pi, \gamma')$ from differentiating the quadratic velocity slots in addition to the
  ambient derivative term $-D^2 h^l(\gamma', \Pi)$:
  $$\left\langle \frac{d}{dt}\Pi_{\gamma(t)}(\gamma'(t), \gamma'(t)), \nabla h^l(\gamma(t)) \right\rangle = -D^3 h^l(\gamma')^3 - 3\,D^2 h^l(\gamma', \Pi)$$
  (`inner_deriv_secondFundamentalForm_gradient_along_geodesic` in
  [`ExpApproximation.lean`](Papers/arxiv_2504_12631/ExpApproximation.lean)). The resulting normal bound carries
  $L_3 + 3 C_2 L_2$ rather than $L_3 + C_2 L_2$, defining `repairedApproxConstC3`
  ($C_3' = \sqrt{C_2^4 + m\bigl((L_3 + 3 C_2 L_2)/L_1\bigr)^2}$). Because
  $C_3' / 6 \le C_3$ (`repairedApproxConstC3_div_six_le_approxConstC3`), integrating three times in
  Theorem 1 (`thm:exp`) preserves the literal bound with `approxConstC3` as well as the sharper
  bound with `repairedApproxConstC3 / 6`
  (`norm_geoExp_sub_taylor_le_repaired_of_normalCoercivity` and
  `norm_geoExp_sub_taylor_le_of_normalCoercivity`).
- **Counterexample**: On the unit hyperbola branch `hyperbolaH1`
  ($h(x) = (x_0^2 - x_1^2 + 1)/2$ on $\mathbb{R}^2$, satisfying `isRegularZeroLocus_hyperbolaH1`,
  `hasGradLowerBound_hyperbolaH1` with $L_1 = 1$, and `hasHigherDerivBounds_hyperbolaH1` with
  $L_2 = 1, L_3 = 1/100$), at $x_0 = (5/12, 13/12)$ and $u_0 = (13/12, 5/12)$ along `geoCurve`,
  $\|(\frac{d}{dt}\Pi_{\gamma(t)}(\gamma'(t), \gamma'(t))|_{t=0})^\perp\| = \frac{1010880}{912673}\|u_0\|^3 > \frac{101}{100}\|u_0\|^3 = \sqrt{m}\frac{L_3 + C_2 L_2}{L_1}\|u_0\|^3$
  (`not_eq_lem4_nor_missing_factor_three`).

### 4. Algorithm 1 right-endpoint path vs. Appendix C adapted path (`alg:exp-eu`, line 253 vs. lines 573–577)

- **Compiled source**: Algorithm 1 (`alg:exp-eu`, `main.tex:253`) outputs the piecewise-constant
  trajectory $\hat{x}(t) = \hat{x}_m$ on $((m - 1)\delta, m\delta]$ (with $\hat{x}(0) = x_0$),
  whereas the Appendix C proof (`main.tex:573-577`) decomposes $\hat{x}(t) - x_\delta(t)$ on
  $[m\delta, (m + 1)\delta)$ using the adapted left-endpoint value $\hat{x}_m$.
- **Formalization**: Both paths are formalized in [`SdeAndScheme.lean`](Papers/arxiv_2504_12631/SdeAndScheme.lean):
  `expEMPathAlg1` matches Algorithm 1 (`main.tex:253`) literally on $((m - 1)\delta, m\delta]$, while
  `expEMPath` matches Appendix C (`main.tex:573-577`) on $[m\delta, (m + 1)\delta)$. Because adjacent
  iterates differ by at most $2 C \delta + C \sum_{j=1}^d \mathrm{gridOsc}(W_j, T, M)$
  (`norm_expEMIterate_succ_sub_le`), [`Convergence.lean`](Papers/arxiv_2504_12631/Convergence.lean) proves
  Theorem 2 (`thm:cov-rate`, strong convergence order $(1 - \varepsilon)/2$) for **both**
  `expEMPath` (`strongOrder_expEMPath_sub_sol_le`, `_of_one`, `_of_isCompact`) and `expEMPathAlg1`
  (`strongOrder_expEMPathAlg1_sub_sol_le`, `_of_one`, `_of_isCompact`), with curved-sphere
  $\mathcal{S}^{n+1}$ witnesses for both (`greatCircle_strongOrder_expEMPath_le` and
  `greatCircle_strongOrder_expEMPathAlg1_le` in [`SphereBrownian.lean`](Papers/arxiv_2504_12631/SphereBrownian.lean)).

### 5. Boundedness display typo in Assumption 2 and minor Appendix C display slips (lines 220, 556, 561, 568–570, 607, 611, 620–621)

- **Compiled source**: Assumption 2 (`main.tex:220`) states in prose that $\alpha_s, \alpha_d, \alpha_j$
  are bounded on $\mathcal{M}$ while printing $\max_{\mathcal{I} \in \{s, d, j\}} \|\alpha_s(x)\| \le C$.
  In Appendix C, several intermediate displays contain minor typographical slips: omitted
  $\hat{x}_k$ in $E_k^a$ (`main.tex:556`), omitted factor $1/2$ in the quadratic normal term
  (`main.tex:561`), index typo $\Pi(\alpha_j, \alpha_k)$ (`main.tex:568`), omitted factor $2$ in the
  cross term and spurious $\sum_j \dots \epsilon_{j,k}$ on the deterministic $\delta^2$ drift term
  (`main.tex:569-570`), reversed sign in $x_\delta(m\delta) - x_\delta(t)$ (`main.tex:576-577`),
  unscaled factor $3$ / $12 d C_2 C^2$ and $E_k^\delta$ typo in `eq:c2` (`main.tex:607, 611`), and
  $\mathbb{E}[\|E_k\|]^2$ / $C_3$ instead of $\mathbb{E}[\|E_k^a\|^2]$ / $C_3^2$ (`main.tex:620-621`).
- **Repair**: `HasCoeffBound` in [`SdeAndScheme.lean`](Papers/arxiv_2504_12631/SdeAndScheme.lean)
  uniformly bounds $\alpha_s, \alpha_d$, and all $\alpha_j$ by $C$, and
  [`StepErrorDecomposition.lean`](Papers/arxiv_2504_12631/StepErrorDecomposition.lean),
  [`StepErrorMartingale.lean`](Papers/arxiv_2504_12631/StepErrorMartingale.lean), and
  [`StepDiscretizationError.lean`](Papers/arxiv_2504_12631/StepDiscretizationError.lean) prove the
  exact algebraic identities and $L^2$ Doob/Taylor bounds (including the $d^4 (C_2 C^2)^2 T \delta$
  bound for `stepErrC` and the $C_3^2$ bound for `stepErrA`).
