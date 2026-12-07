# Rational Approximation (`arXiv:2501.00902`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, convergence-regime dichotomy theorems, Walsh–Gonchar–Stahl contour error formulas, and concrete domain witnesses accompanying Lloyd N. Trefethen's survey *Rational Approximation*.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero imported megatheorems.

## Source & Attribution

- **Title**: Rational Approximation
- **Author**: Lloyd N. Trefethen (School of Engineering and Applied Sciences, Harvard University)
- **Copyright**: Copyright © 2025 Lloyd N. Trefethen (retained by the author under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2501.00902](https://arxiv.org/abs/2501.00902) (`arXiv:2501.00902v1`, `p.tex`, lines 1–210)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind under Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2501_00902/` and `README.md` are an AI-generated formalization adapted from the source preprint (and licensed under Apache-2.0). No endorsement by or affiliation with the original author is implied.

## Scope

This survey presents five approximation-rate regimes on compact planar domains $K \subseteq \mathbb{C}$, the nonconvex inlet bottleneck, the AAA and Vandermonde-with-Arnoldi representations, and Walsh–Gonchar–Stahl potential theory, illustrated by six numerical figures.

- **Formalized mathematical content**:
  - **Minimax setting, AAA, and Vandermonde-with-Arnoldi**: `E_n` and `E_{n,n}` ordering, scaling, and combined-degree subadditivity; barycentric interpolation, numerator/denominator degree bounds, polynomial quotient identity, and arrowhead generalized-eigenvalue pole characterization; Loewner sample-set residual bounds, `ε`-net minimax bounds, and a concrete 2-support-point Loewner witness; Vandermonde-with-Arnoldi column orthonormality, polynomial exactness, Galerkin projection, Euclidean norm preservation, and a 2-node diagonal witness.
  - **Five convergence regimes & concrete Witnesses for Figures 1–5**:
    - *Figure 1* ($f(z) = \exp(z)$ on $\overline{B(0, 1)}$): superexponential decay of both `polyBestError` and `ratBestError`, plus the explicit Taylor factorial bound $E_n \le 2 / (n + 1)!$.
    - *Figure 2* ($f(z) = \tan(z^2)$ on $\overline{B(0, 1)}$): superexponential rational decay versus exact exponential conformal polynomial rate $\sqrt{\pi / 2}$.
    - *Figure 3* ($f(z) = \exp(\tan(z^2))$ on $\overline{B(0, 1)}$): superexponential rational decay despite essential singularities outside $K$, versus exact exponential polynomial rate $\sqrt{\pi / 2}$.
    - *Figure 4* ($f(z) = \sqrt{(3/2 - z)((3/2)i - z)}$ on $\overline{B(0, 1)}$): failure of superexponential rational decay together with separate exponential rational lower and upper bounds $c_{\mathrm{lb}} R_0^{-n} \le E_{n,n} \le C_{\mathrm{rat}} q_{\mathrm{rat}}^n$ ($R_0 > 1$, $0 < q_{\mathrm{rat}} < 1$) via a 10-disk branch-cut monodromy chain and composed Heron/Padé approximants, versus exact exponential polynomial rate $3/2$.
    - *Figure 5* ($f(z) = |z|$ on $[-1, 1]$): Newman's root-exponential rational bound $O(c^{-\sqrt{n}})$ ($c > 1$) versus the exact algebraic polynomial rate $\Theta(1 / (n + 1))$ ruling out any exponential decay $O(R^{-n})$ ($R > 1$).
  - **Nonconvex inlet domain & Figure 6**: Conformal domain monotonicity and translation invariance of exterior conformal mappings; general square-root inlet bottleneck theorem (giving both polynomial convergence $O(r^{-n})$ for $1 < r < \|\varphi(z_0)\|$, polynomial obstruction above the inlet rate threshold, and geometric Padé rational convergence $O(q^{2n})$ for any continuous square-root branch $f$); explicit nonconvex U-shaped polygonal Jordan domain `Papers.arxiv_2501_00902.inletPolygonDomain L w` ($1 < L$, $0 < w$) and $C^\infty$-smooth U-shaped Jordan domain `Papers.arxiv_2501_00902.inletSmoothDomain L w` avoiding $[0, \infty)$; geometric Padé rational rate $O(q^{2n})$, polynomial exponential convergence $O(r^{-n})$ for $1 < r < \|\varphi(0)\|$, polynomial obstruction above $\|\varphi(0)\|$, and asymptotic collapse `‖exteriorConformalMap D 0‖ → 1` as $L \to \infty$, plus superset corollaries for larger Jordan domains avoiding $0$.
  - **Walsh potential, Cauchy–Hermite integral, and $\rho^2$ squaring**: Eq. (1) `Papers.arxiv_2501_00902.walshPotential`; Eq. (2) finite-pole and degree-deficient Cauchy–Hermite contour integral formulas; absolute-value minimax upper bounds; contour orthogonality equivalence against $n$ moments via Vandermonde nonsingularity; upgrade to squared-potential integral and $\varepsilon^2$ minimax bound; concrete $n = 1$ squaring witness and $\rho^2$ Padé witness on $\overline{B(-1, 1/2)}$.
- **Survey elements outside formal theorem scope**:
  Specific numerical plots (`notices_01.eps`–`notices_06.eps` are referenced in `p.tex` without bundled `.eps` assets), empirical floating-point convergence curves, and specific numerical estimates such as degree $n = 6$ for $10^{-12}$ accuracy or $\approx 500$ degrees per digit on a rounded U-shaped domain are empirical numerical illustrations in the expository text; they are captured rigorously by the analytical dichotomy theorems and parametrized `inletSmoothDomain` / `inletPolygonDomain` / disk witnesses listed above. Post-`\end{document}` lines (211–215 of `p.tex`) are excluded.

## Module Mapping

| Source location (`p.tex`) | Module | Key declarations |
|:--- |:--- |:--- |
| Lines 16–27, 36–44, 56–73 | [`Papers.arxiv_2501_00902.BarycentricAAA`](Papers/arxiv_2501_00902/BarycentricAAA.lean) | `Papers.arxiv_2501_00902.minimax_setting_bounds`, `barycentric_aaa_representation`, `ratBestError_le_of_barycentric`, `norm_sub_barycentricEval_le_of_loewner`, `exists_exact_barycentric_on_sampleSet`, `ratBestError_le_of_sample_net`, `barycentric_loewner_two_support_witness`, `vandermonde_arnoldi_eval_and_orthonormal`, `vandermonde_arnoldi_diagonal_witness` |
| Lines 46–138 (Figures 1–5) | [`Papers.arxiv_2501_00902.Figures`](Papers/arxiv_2501_00902/Figures.lean) | `Papers.arxiv_2501_00902.entire_poly_and_rat_superexpDecay`, `polyBestError_closedBall_exp_le_factorial`, `fig1_exp_unitDisk`, `meromorphic_conformal_vs_superexp`, `fig2_tan_sq_unitDisk`, `fig3_exp_tan_sq_unitDisk`, `fig4_two_branch_points_unitDisk`, `fig5_norm_unitInterval_separation` |
| Lines 141–160 (Figure 6) | [`Papers.arxiv_2501_00902.InletDomain`](Papers/arxiv_2501_00902/InletDomain.lean) | `Papers.arxiv_2501_00902.norm_exteriorConformalMap_anti`, `isJordanDomain_image_add`, `exteriorConformalMap_image_add`, `ratBestError_sub_cpow_half_le`, `polyBestError_le_of_sqrt_branch`, `inlet_sqrt_bottleneck`, `inletPolygonDomain`, `isJordanDomain_inletPolygonDomain`, `not_convex_inletPolygonDomain`, `fig6_inlet_sqrt_neg_witness`, `fig6_inlet_rate_tendsto_one`, `inlet_superset_rate_bound`, `inlet_superset_sqrt_obstruction`, `inlet_superset_rate_tendsto_one` |
| Lines 141–160 (Figure 6, smooth domain) | [`Papers.arxiv_2501_00902.SmoothInletDomain`](Papers/arxiv_2501_00902/SmoothInletDomain.lean) | `Papers.arxiv_2501_00902.inletSmoothDomain`, `inletSmoothBoundaryCurve`, `contDiff_inletSmoothBoundaryCurve`, `deriv_inletSmoothBoundaryCurve_ne_zero`, `injOn_inletSmoothBoundaryCurve`, `inletSmoothBoundaryCurve_image_eq_frontier`, `isJordanDomain_inletSmoothDomain`, `not_convex_inletSmoothDomain`, `closure_inletSmoothDomain_subset_neg_slitPlane`, `inletPolygonDomain_subset_inletSmoothDomain`, `fig6_smooth_inlet_sqrt_neg_witness`, `fig6_smooth_inlet_rate_tendsto_one` |
| Lines 161–199 (Eqs. 1–2, $\rho^2$) | [`Papers.arxiv_2501_00902.WalshPotential`](Papers/arxiv_2501_00902/WalshPotential.lean) | `Papers.arxiv_2501_00902.walshPotential`, `walsh_hermite_contourIntegral_general_eq`, `walsh_hermite_contourIntegral_eq`, `norm_sub_rational_le_of_walsh_contourIntegral`, `ratBestError_le_of_hermite_contourIntegral`, `ratBestError_le_of_walsh_contourIntegral`, `contour_orthogonality_iff_eval_zero`, `walsh_squared_contourIntegral_of_orthogonality`, `ratBestError_le_sq_of_walsh_orthogonality`, `walsh_two_n_plus_one_squaring_witness`, `pade_sqrt_rho_squared_witness`, `pade_sqrt_rho_squared_closedBall_witness` |

## Supporting Infrastructure

General complex-analytic, conformal-potential, and numerical-linear-algebra results developed alongside this formalization live in:

- `PaperLib.Analysis.Complex.RationalMinimax.Defs`, `PaperLib.Analysis.Complex.RationalMinimax.Superexponential`, `PaperLib.Analysis.Complex.RationalMinimax.BranchPoint`, `PaperLib.Analysis.Complex.RationalMinimax.ConformalRate`, `PaperLib.Analysis.Complex.RationalMinimax.NewmanAbs`
- `PaperLib.Analysis.Complex.HermiteRationalIntegral`
- `PaperLib.Analysis.Complex.BarycentricRational`
- `PaperLib.Analysis.Complex.ExteriorConformal`
- `PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic`
