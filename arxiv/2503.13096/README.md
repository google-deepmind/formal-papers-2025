# `arxiv-2503.13096`: Beyond Classical Diffusion — Fractional Derivatives in Transport and Stochastic Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Beyond Classical Diffusion: Fractional Derivatives in Transport and Stochastic Systems*
- **Author(s)**: Cypres Verbeeck, Nikolaos Sfakianakis
- **Copyright**: Copyright © 2025 Cypres Verbeeck, Nikolaos Sfakianakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.13096 (`arXiv:2503.13096v1`, 2025-03-17); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

Every mathematical definition, operator, lemma, scaling limit, PDE equivalence, renewal law,
stable/sub-Gaussian FSDE distribution theorem, and WSGD finite-difference theorem across Sections
2–4 of `ex_article.tex` (`arXiv:2503.13096v1`) is formalized under
`namespace Papers.arxiv_2503_13096`, verified with zero `sorry`s strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

- Entry module: [`Papers/arxiv-2503.13096.lean`](Papers/arxiv_2503_13096/) (`'Papers.arxiv_2503_13096'`).
- Source discrepancies and repairs: [Formalization Notes](#formalization-notes) documents six local mathematical
  discrepancies in `arXiv:2503.13096v1` together with explicit Lean 4 counterexamples and repaired
  theorems, plus three minor typographical notes (Sections 2.5 and 3.2).
- Simulation and outlook sections: Sections 4.1.1 and 4.2.3 (`ex_article.tex`, lines 1064–1133 and
  1382–1445, including Figures 1–4) present empirical `Julia` plots of Monte-Carlo particle runs and
  PDE grid runs, and Section 5 (`ex_article.tex`, lines 1463–1474) is a prose conclusion and outlook;
  the mathematical claim noted in Section 4.2.3 (line 1446) regarding periodic discrete mass
  dissipation and its recovery as $M_2 \to \infty$ is formalized in `GrunwaldScheme.lean`.

## Module Map

| Module | Lines | Source Coverage (`ex_article.tex`) | Key Formalized Results |
| :--- | ---: | :--- | :--- |
| [`MontrollWeiss.lean`](Papers/arxiv_2503_13096/MontrollWeiss.lean) | 797 | Secs 2.1–2.2 (lines 264–389) | CTRW jump epochs/counts (`ctrwEpoch`, `ctrwPosition`), survival probability $\Psi$, master & flux equations, `fourierLaplace_eq_montrollWeissTransform` |
| [`MontrollWeissWitness.lean`](Papers/arxiv_2503_13096/MontrollWeissWitness.lean) | 468 | Sec 2.2 (lines 281–389) | Explicit compound-exponential Erlang CTRW joint non-vacuity witness `exists_ctrw_montrollWeiss_witness` |
| [`RegularDiffusion.lean`](Papers/arxiv_2503_13096/RegularDiffusion.lean) | 977 | Sec 2.3 (lines 390–450) | Moments `meanWaitingTime`, `jumpVariance`, `diffusionCoeff`, parabolic limit `tendsto_parabolic_montrollWeiss`, heat-equation equivalence & Gaussian witness |
| [`FractionalDerivatives.lean`](Papers/arxiv_2503_13096/FractionalDerivatives.lean) | 790 | Secs 2.4.1–2.4.2 (lines 570–625, 663–671) | Caputo derivative `caputoTimeDeriv`, Laplace transforms, Riesz–Feller operators, hypersingular Riesz integral & Fourier multiplier |
| [`TwoSidedRiemannLiouville.lean`](Papers/arxiv_2503_13096/TwoSidedRiemannLiouville.lean) | 566 | Sec 2.4.1 (two-sided RL Riesz formula, lines 627–649) | Two-sided interval Riesz operator `rieszIntervalRL`, compact-support Weyl bridges, combined-kernel sign repair & counterexample `rieszIntervalRL_ne_pos_iteratedDeriv_two_abs_integral` |
| [`HeavyTailedAbelian.lean`](Papers/arxiv_2503_13096/HeavyTailedAbelian.lean) | 698 | Sec 2.4 (lines 463–527) | Rescaled waiting/jump PDFs, Laplace & Fourier power-law Abelian theorems (`tendsto_one_sub_oneSidedLaplace_powerLaw`, `tendsto_one_sub_angularFourier_powerLaw`) |
| [`AnomalousLimit.lean`](Papers/arxiv_2503_13096/AnomalousLimit.lean) | 528 | Secs 2.4 & 2.4.2 (lines 528–569, 651–685) | Hurst scaling limit `tendsto_hurst_montrollWeiss`, Pareto CTRW witness `tendsto_pareto_hurst_montrollWeiss`, Green Cauchy F–L equivalence `greenCauchy_fourierLaplace_iff` |
| [`SpaceTimeWeakLimit.lean`](Papers/arxiv_2503_13096/SpaceTimeWeakLimit.lean) | 453 | Sec 2.4.2 (space-time characteristic function, lines 686–700) | Infinite-mass counterexample `not_isProbabilityMeasure_undamped_spaceTime`, exponential-damping and fixed-time Lévy-continuity convergence repairs |
| [`MesoscopicReaction.lean`](Papers/arxiv_2503_13096/MesoscopicReaction.lean) | 872 | Sec 2.5 (lines 702–758) | $d$-dimensional CTRW reaction-transport equations (`mesoscopicMasterRHS`, `mesoscopicFluxRHS`), Euclidean Fourier–Laplace Montroll–Weiss equations & spatial rescaling |
| [`ReactionDiffusionLimit.lean`](Papers/arxiv_2503_13096/ReactionDiffusionLimit.lean) | 1037 | Sec 2.5 (lines 765–833) | 1D reaction-diffusion scaling limit `tendsto_hurst_mesoscopicReaction_montrollWeiss`, fractional PDE equivalence `fracReactionDiffusion_fourierLaplace_iff`, joint witnesses |
| [`RenewalAndGreen.lean`](Papers/arxiv_2503_13096/RenewalAndGreen.lean) | 715 | Secs 3.0–3.2 (lines 835–982) | Iterated CTRW series, Poisson & Mittag-Leffler renewal jump counts, space-time Green scaling, Lévy stable & Gaussian ($\beta = 1, \alpha = 2$) recovery |
| [`FractionalSDE.lean`](Papers/arxiv_2503_13096/FractionalSDE.lean) | 639 | Secs 3.3 & 4.1 (lines 988–1063) | Nolan $S_1$ laws (`s1StableCharFun_ne_exp_neg_abs` & repair), $(\alpha / 2)$-stable subordinator, sub-Gaussian factor-of-$2$ counterexamples & repaired 2D FSDE increment |
| [`WSGDOperators.lean`](Papers/arxiv_2503_13096/WSGDOperators.lean) | 504 | Sec 4.2 (lines 1154–1175) | Grünwald coefficients on $(1, 2)$, closed-disk generating series, WSGD shift operators & global $\mathcal{O}(|\theta|^{\alpha + 2})$ symbol bound |
| [`WSGDErrorBounds.lean`](Papers/arxiv_2503_13096/WSGDErrorBounds.lean) | 465 | Sec 4.2 (Lemma 4.2, lines 1168–1175) | Uniform $\mathcal{O}(h^2)$ Weyl approximation (`exists_uniform_bound_leftWSGDOp_weylLeftDeriv`) & compact-support interval RL repair |
| [`WSGDCounterexample.lean`](Papers/arxiv_2503_13096/WSGDCounterexample.lean) | 484 | Sec 4.2 (Lemma 4.2, lines 1168–1175) | Smooth compactly supported counterexample `exists_counterexample_lemgrun_without_support` without $\mathrm{supp}\,u \subseteq [a, b]$ |
| [`GrunwaldScheme.lean`](Papers/arxiv_2503_13096/GrunwaldScheme.lean) | 590 | Sec 4.2 (lines 1178–1447) | Shifted stencil weights, combined $\mathcal{O}(h^2)$ Riesz grid bound (Sec 4.2.2, second-order error bound), midpoint weight repair $1 - 2r w_1^{(\alpha)}$ (`boundedSchemeStep_midpoint_ne_printed_w0`), periodic circulant form, exact mass dissipation (`sum_midpointWeightVec_lt_one`) & $M_2 \to \infty$ limit |

## Formalization Notes

This note documents mathematical discrepancies found while formalizing Cypres Verbeeck and Nikolaos
Sfakianakis, *"Beyond Classical Diffusion: Fractional Derivatives in Transport and Stochastic
Systems"* (`ex_article.tex`, `arXiv:2503.13096v1`, 2025-03-17). All six items below are local,
repairable discrepancies: every literal source statement has a formal Lean 4 counterexample under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) alongside the repaired theorem in
`namespace Papers.arxiv_2503_13096`.

1. **Unsigned combined-kernel prefactor in two-sided Riemann–Liouville Riesz representation
   (`ex_article.tex:645`, Sec. 2.4.1)**:
   For $1 < \alpha < 2$ ($n = 2$, $(-1)^2 = 1$), combining the left and right Riemann–Liouville
   integrals in the two-sided Riesz representation (Sec. 2.4.1, line 630) leaves $-c_\alpha / \Gamma(2 - \alpha)$,
   whereas line 645 prints
   $+c_\alpha / \Gamma(n - \alpha)\,\partial_x^n \int_a^b u(y, t)\,|x - y|^{1 - \alpha}\,\mathrm{d}y$.
   - Counterexample (`Papers/arxiv-2503.13096/TwoSidedRiemannLiouville.lean`):
     `Papers.arxiv_2503_13096.rieszIntervalRL_ne_pos_iteratedDeriv_two_abs_integral` (with
     $\alpha = 3 / 2$, $[a, b] = [-1, 1]$, $u \equiv 1$, $x = 0$).
   - Repaired theorem: `Papers.arxiv_2503_13096.rieszIntervalRL_eq_neg_iteratedDeriv_two_abs_integral`.

2. **Undamped space-time normalization and Lévy continuity invocation (`ex_article.tex:691-699`,
   Sec. 2.4.2)**:
   Lines 691–699 treat a spatially normalized evolution $p(x, t)$ ($\int_{\mathbb{R}} p(x, t)\,\mathrm{d}x = 1$
   for all $t > 0$) as a joint probability density on $\mathbb{R} \times (0, \infty)$ to apply
   Lévy's Continuity Theorem at $s = -\mathrm{i}\xi_1$. Any such undamped evolution has total mass
   $\infty$ on $\mathbb{R} \times (0, \infty)$ and cannot define a probability measure.
   - Counterexamples (`Papers/arxiv-2503.13096/SpaceTimeWeakLimit.lean`):
     `Papers.arxiv_2503_13096.lintegral_undamped_spaceTime_eq_top`,
     `Papers.arxiv_2503_13096.not_isProbabilityMeasure_undamped_spaceTime`, and
     `Papers.arxiv_2503_13096.not_isProbabilityMeasure_undamped_spaceFracGreenPDF`.
   - Repaired theorems: exponential time damping on $\mathbb{R}^2$
     (`Papers.arxiv_2503_13096.isProbabilityMeasure_dampedSpaceTimeMeasure`,
     `Papers.arxiv_2503_13096.charFun_dampedSpaceTimeMeasure`,
     `Papers.arxiv_2503_13096.tendsto_dampedSpaceTimeProbMeasure`) and fixed-time spatial weak
     convergence on $\mathbb{R}$ (`Papers.arxiv_2503_13096.tendsto_rescaled_poissonCTRW_spaceFracGreen`,
     `Papers.arxiv_2503_13096.tendsto_pareto_poissonCTRW_spaceFracGreen`).

3. **Missing stability exponent $\alpha$ in symmetric $\alpha$-stable characteristic function
   (`ex_article.tex:1000`, Eq. (3.14))**:
   Equation (3.14) (Sec. 3.3.1, line 1000) prints $\varphi(k; \alpha, \beta = 0, \sigma = 1, \mu = 0) =
   \mathrm{e}^{-|k|}$ instead of $\mathrm{e}^{-|k|^\alpha}$ (cf. the elliptical characteristic function on line 1012).
   - Counterexamples (`Papers/arxiv-2503.13096/FractionalSDE.lean`):
     `Papers.arxiv_2503_13096.s1StableCharFun_ne_exp_neg_abs` and
     `Papers.arxiv_2503_13096.charFun_stableS1Measure_ne_exp_neg_abs` ($\alpha = 3 / 2$, $k = 4$).
   - Repaired theorems: `Papers.arxiv_2503_13096.s1StableCharFun_symm_std` and
     `Papers.arxiv_2503_13096.charFun_stableS1Measure_symm_std`.

4. **Gaussian covariance and sub-Gaussian factor-of-$2$ discrepancy (`ex_article.tex:1016-1048,1060`,
   Sec. 3.3.1 & Sec. 4.1)**:
   Under $\Psi(\vec{t}) = \exp(\mathrm{i}\vec{t}^T \bm{\mu} - |\vec{t}^T \bm{Q} \vec{t}|^{\alpha / 2})$
   (Sec. 3.3.1, line 1016), the text states that $\alpha = 2$ recovers $\mathcal{N}(\bm{\mu}, \bm{Q})$
   and that $\bm{Z} = \sqrt{S}\,\bm{G}$ with $S \sim \mathrm{Stable}(\alpha / 2, 1, (\cos(\pi \alpha / 4))^{2 / \alpha}, 0)$
   and $\bm{G} \sim \mathcal{N}(\bm{0}, \bm{Q})$ has characteristic function $\Psi(\vec{t})$ (likewise
   using $\Delta t^{1 / \alpha} \sqrt{S}\,\bm{G}$ at line 1060). In fact, $\mathcal{N}(\bm{\mu}, \bm{Q})$
   has characteristic function $\exp(\mathrm{i}\vec{t}^T \bm{\mu} - \frac{1}{2} \vec{t}^T \bm{Q} \vec{t})$
   and $\sqrt{S}\,\bm{G}$ has characteristic function $\exp(-(\frac{1}{2}\vec{t}^T \bm{Q} \vec{t})^{\alpha / 2})$.
   - Counterexamples (`Papers/arxiv-2503.13096/FractionalSDE.lean`):
     `Papers.arxiv_2503_13096.charFun_multivariateGaussian_one_ne_elliptic_two` ($\alpha = 2$) and
     `Papers.arxiv_2503_13096.charFun_subgaussianProductMeasure_one_ne` ($\alpha = 3 / 2$, $d = 2$).
   - Repaired theorems: `Papers.arxiv_2503_13096.charFun_multivariateGaussian_two_smul`
     ($\mathcal{N}(\bm{\mu}, 2\bm{Q})$), `Papers.arxiv_2503_13096.charFun_subgaussianProductMeasure_two`
     ($\sqrt{2 S}\,\bm{G}$), `Papers.arxiv_2503_13096.subgaussianProductMeasure_two_eq_prod_two_smul`,
     and `Papers.arxiv_2503_13096.charFun_fsdeIncrementMeasure_two_fin_two` (alongside the exact
     literal identity `Papers.arxiv_2503_13096.charFun_fsdeIncrementMeasure_one_fin_two`).

5. **Missing compact-support hypothesis $\mathrm{supp}\,u \subseteq [a, b]$ in the finite-endpoint
   WSGD accuracy lemma (`ex_article.tex:1168-1175`, Lemma 4.2)**:
   Stating a uniform $\mathcal{O}(h^2)$ bound between the whole-line WSGD operator and the
   finite-endpoint Riemann–Liouville derivatives ${}_{\mathrm{LRL}} D_{a, x}^\alpha u(x)$ and
   ${}_{\mathrm{RRL}} D_{x, b}^\alpha u(x)$ without requiring $\mathrm{supp}\,u \subseteq [a, b]$
   fails even on the interior $(a, b)$.
   - Counterexample (`Papers/arxiv-2503.13096/WSGDCounterexample.lean`):
     `Papers.arxiv_2503_13096.exists_counterexample_lemgrun_without_support` (explicit smooth
     bump function supported in $[-5 / 2, -3 / 2]$ evaluated at $x = 1 / 2 \in (0, 1)$ on
     $[a, b] = [0, 1]$).
   - Repaired theorems: whole-line Weyl operators
     (`Papers.arxiv_2503_13096.exists_uniform_bound_leftWSGDOp_weylLeftDeriv`,
     `Papers.arxiv_2503_13096.exists_uniform_bound_rightWSGDOp_weylRightDeriv`) and compactly
     supported interval operators (`Papers.arxiv_2503_13096.exists_uniform_bound_wsgd_intervalRL_of_support`
     in `WSGDErrorBounds.lean` and `Papers.arxiv_2503_13096.exists_uniform_bound_rieszIntervalRL_grid_of_support`
     in `GrunwaldScheme.lean`).

6. **Middle entry of the midpoint weight vector $\overrightarrow{w}$ (`ex_article.tex:1310,1339`,
   Sec. 4.2.2)**:
   Both the column display (line 1310) and the prose summary (line 1339) print $1 - 2 r w_0^{(\alpha)}$
   for the $(M_2 + 1)$-st entry of $\overrightarrow{w}$ in $U_{M_2}^n = \langle \overrightarrow{w},
   \overrightarrow{U^{n-1}} \rangle$, whereas summing the two stencils at $k = M_2$ yields
   $1 - 2 r w_1^{(\alpha)}$.
   - Counterexample (`Papers/arxiv-2503.13096/GrunwaldScheme.lean`):
     `Papers.arxiv_2503_13096.boundedSchemeStep_midpoint_ne_printed_w0`.
   - Repaired theorem: `Papers.arxiv_2503_13096.boundedSchemeStep_midpoint_eq_dotProduct`
     (defining `midpointWeightVec` with $1 - 2 r w_1^{(\alpha)}$ and establishing its exact
     summation and mass-dissipation laws).

Minor typographical notes (formalized under the intended mathematical definitions):
- Line 713 (Sec. 2.5, reaction-transport flux equation): prints `\int_{\R^3}` in both spatial transport integrals inside the
  $d$-dimensional reaction-transport equation; `mesoscopicFluxRHS` in `MesoscopicReaction.lean`
  integrates over $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`).
- Lines 828–829: intermediate display in the Fourier–Laplace equivalence of the fractional reaction-diffusion equation (Sec. 2.5, line 792)
  prints $\mathcal{F}[u(\cdot, t)]$ in place of $\mathcal{F}[F(\cdot, t)]$ and has mismatched
  braces; `fracReactionDiffusion_fourierLaplace_iff` in `ReactionDiffusionLimit.lean` formalizes the
  exact algebraic equivalence.
- Line 961 (Sec. 3.2, Gaussian fundamental solution): within the $\beta = 1$, $\alpha = 2$, $\theta = 0$ paragraph
  (`ex_article.tex:957-981`), prints subscript $G_{2, 0}^0$ rather than $G_{2, 1}^0$ for the
  Gaussian fundamental solution with variance $2t$; `RenewalAndGreen.lean` formalizes the intended
  $\beta = 1$, $\alpha = 2$ specialization in `Papers.arxiv_2503_13096.spaceFracGreenPDF_two` and
  `Papers.arxiv_2503_13096.integral_sq_mul_spaceFracGreenPDF_two`.
