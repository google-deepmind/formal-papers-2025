# Formalization of arXiv:2506.07292v2 — *A functional inequality between Hessians in spaces with non-zero curvature*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Tomasz Cieślak, Michał Gaczkowski, and Wojciech Kryński, *A functional inequality
  between Hessians in spaces with non-zero curvature*
  ([arXiv:2506.07292v2](https://arxiv.org/abs/2506.07292), `arXiv:2506.07292v2`)
- **Source**: `CGK_0620.tex`
- **Root umbrella**: `Papers/arxiv_2506_07292.lean` (`Papers.arxiv_2506_07292`)
- **Reusable `PaperLib` foundations**:
  - `PaperLib.Geometry.Riemannian.EndomorphismNorm`
    (`RiemannianGeometry.metricDualEquiv`, `RiemannianGeometry.endomorphismSqNorm`,
    `RiemannianGeometry.endomorphismSqNorm_leviCivita_mgradient_eq_hessianSqNorm`,
    `RiemannianGeometry.metricDualEquiv_leviCivita_mgradient_apply`)
  - `PaperLib.Geometry.Riemannian.HessianBochnerIdentities`
    (pointwise/integral Bochner and Hessian calculus identities for $\sqrt{u}$ and $\log u$)
  - `PaperLib.Geometry.Riemannian.BernisComparison`
    (Riemannian Bernis-type inequality and Hessian comparison inequality)
  - `PaperLib.Geometry.Riemannian.HessianStructuralInequality`
    (`TauCeti.Manifold.infinityLaplacian`,
    `TauCeti.Manifold.infinityLaplacian_sq_le_hessianSqNorm_mul_norm_pow_four`,
    `TauCeti.Manifold.hessianSqNorm`)
  - `PaperLib.Geometry.Riemannian.SphereLaplacian`
    (`MvPolynomial.laplaceBeltrami_sphereEval_X_zero_fin_three` for the curved-$S^2$ witness)
- **`TauCeti` foundations reused**:
  - `TauCeti.Geometry.Manifold.Riemannian.{DivergenceTheorem,Laplacian,Bochner,Sphere}`
  - `TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq`
  - `TauCeti.isOpenPosMeasure_riemannianVolume`
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s.

## Source & Attribution

- **Title**: *A functional inequality between Hessians in spaces with non-zero curvature*
- **Author(s)**: Tomasz Cieślak, Michał Gaczkowski, and Wojciech Kryński
- **Source**: [https://arxiv.org/abs/2506.07292](https://arxiv.org/abs/2506.07292) (`arXiv:2506.07292v2`, 2025-06-25; DOI: [10.4064/sm250804-13-10](https://doi.org/10.4064/sm250804-13-10), *Studia Mathematica*, 2026)
- **Copyright**: Copyright © 2025 Tomasz Cieślak, Michał Gaczkowski, Wojciech Kryński (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2506_07292.lean` and `Papers/arxiv_2506_07292/**/*.lean`) and companion `README.md` (`## Formalization Notes`) are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Mathematical Overview & Highlights

1. **Intrinsic Endomorphism Norm, Regularity, and Section 2 Identities (`Preliminaries.lean`)**:
   - Recalls `Papers.arxiv_2506_07292.metricDualEquiv` ($g : V \simeq_{\mathbb{R}} V^*$) and
     `Papers.arxiv_2506_07292.endomorphismSqNorm` ($|A|^2 = \mathrm{tr}(g^{-1} \circ A^* \circ g \circ A)$)
     from `PaperLib.Geometry.Riemannian.EndomorphismNorm`, identifies it with $\mathrm{tr}(A^* A)$,
     the Hilbert–Schmidt pairing, and orthonormal frame sums, and links it to
     `TauCeti.Manifold.hessianSqNorm` and the symmetric $(0,2)$-Hessian bilinear form.
   - Recalls continuity (`continuous_hessianSqNorm`, `continuous_ricciTensor_mgradient`) and
     compact-manifold integrability / $L^2$ membership for $C^2$ functions from
     `PaperLib.Geometry.Riemannian.HessianBochnerIdentities`.
   - Formalizes `Lemma \ref{auxi}` (`inner_mgradient_norm_sq_mgradient`), the Bochner formula
     `\eqref{Bochner}` (`bochner_laplaceBeltrami_norm_sq_mgradient`), `\eqref{log}`
     (`laplaceBeltrami_log_eq`), `\eqref{sqrt}` (`laplaceBeltrami_sqrt_eq`), sign-repaired
     `\eqref{byparts}` (`integral_inner_mgradient_eq_neg_integral_mul_laplaceBeltrami`), and the
     trace-Hessian inequality `\eqref{raz}` (`laplaceBeltrami_sq_le_finrank_mul_hessianSqNorm`).
2. **Section 3 Bochner Integral Identities (`IntegralIdentities.lean`)**:
   - Recalls smoothness and compact-manifold integrability of all Section 3 expressions for
     positive smooth $u : M \to (0, \infty)$ from
     `PaperLib.Geometry.Riemannian.HessianBochnerIdentities`.
   - Formalizes `\eqref{drugie}` (`integral_norm_sq_mgradient_div_sq_mul_laplaceBeltrami`),
     `\eqref{czwarte}` (`integral_mul_hessianSqNorm_log`), the Bernis integration-by-parts identity
     (`integral_norm_mgradient_pow_four_div_cube_eq`), the identity in `\eqref{ostatnie}`
     (`integral_hessian_mgradient_div_sq_eq`), and the exact coefficient-repaired identities for
     `\eqref{pierwsze}` (`integral_hessianSqNorm_sqrt`), `\eqref{trzecie}`
     (`integral_hessianSqNorm_sqrt_simplified`), and `\eqref{piate}`
     (`integral_hessianSqNorm_sqrt_eq_comparison`).
3. **Bernis Inequality & Main Hessian Comparison Theorem (`FunctionalInequality.lean`)**:
   - Recalls from `PaperLib.Geometry.Riemannian.BernisComparison` the sharp Cauchy–Schwarz root
     estimate `sqrt_integral_norm_mgradient_pow_four_div_cube_le` and deduces
     `Proposition \ref{Bernis}` / `\eqref{szoste}` (`bernis_inequality_le` with explicit dimension
     constant $(\sqrt{n} + 2)^2$, and existential `bernis_inequality`).
   - Recalls the intermediate Hessian-gradient estimate `\eqref{ostatnie}`
     (`integral_hessian_mgradient_div_sq_le` with constant $(\sqrt{n} + 2)(\sqrt{n} + 1)$).
   - Recalls `Theorem \ref{glowne}` / `\eqref{main}` (`hessian_sqrt_le_mul_hessian_log_le` with
     explicit constant $\frac{1}{4} + \frac{(\sqrt{n} + 2)(\sqrt{n} + 1)}{4}$, and existential
     `hessian_sqrt_le_mul_hessian_log`).
4. **Discrepancy Disproofs & Curved-$S^2$ Intended-Domain Non-Vacuity (`Witnesses.lean`)**:
   - Disproves printed unsigned `\eqref{byparts}` on $S^2$
     (`erratum_byparts_sign_counterexample_sphere_two`) and printed `\eqref{pierwsze}`,
     `\eqref{trzecie}`, and `\eqref{piate}` on $S^1$
     (`erratum_pierwsze_counterexample_circle`, `erratum_trzecie_counterexample_circle`,
     `erratum_piate_counterexample_circle`).
   - Exhibits a joint non-vacuity witness on positively curved $S^2$ (`scalarCurvature = 2 > 0`,
     constant sectional curvature `1`, $u(p) = 2 + p_0 > 0$) where all three integrals
     $\int_{S^2} \frac{|\nabla u|^4}{u^3}$, $\int_{S^2} u |\nabla^2 \log u|^2$, and
     $\int_{S^2} |\nabla^2 \sqrt{u}|^2$ are strictly positive
     (`non_zero_curvature_joint_witness_sphere_two`).

## Source-to-Lean Correspondence

| Paper Item (`CGK_0620.tex`) | Lean Module | Key Declaration(s) (`Papers.arxiv_2506_07292.*`) |
| :--- | :--- | :--- |
| Sec. 1, Thm. `\label{glowne}` / `\eqref{main}` (lines 115–121, 283–286) | `FunctionalInequality.lean` | `hessian_sqrt_le_mul_hessian_log_le`, `hessian_sqrt_le_mul_hessian_log` |
| Sec. 1 & 3, Prop. `\label{Bernis}` / `\eqref{szoste}` (lines 128–133, 256–267) | `FunctionalInequality.lean` | `sqrt_integral_norm_mgradient_pow_four_div_cube_le`, `bernis_inequality_le`, `bernis_inequality` |
| Sec. 2, $\|A\|^2 = \mathrm{tr}(g^{-1} A^* g A)$ & $g \circ \nabla^2 f = \nabla^{LC}(df)$ (lines 154–156) | `Preliminaries.lean` | `metricDualEquiv`, `endomorphismSqNorm`, `endomorphismSqNorm_eq_sum_of_orthonormalBasis`, `endomorphismSqNorm_leviCivita_mgradient_eq_hessianSqNorm`, `metricDualEquiv_leviCivita_mgradient_apply` |
| Sec. 2, `Lemma \ref{auxi}` (lines 158–166) | `Preliminaries.lean` | `inner_mgradient_norm_sq_mgradient` |
| Sec. 2, Bochner formula `\eqref{Bochner}` (lines 169–171) | `Preliminaries.lean` | `bochner_laplaceBeltrami_norm_sq_mgradient` |
| Sec. 2, `\eqref{log}` (lines 173–175) | `Preliminaries.lean` | `laplaceBeltrami_log_eq` |
| Sec. 2, `\eqref{sqrt}` (lines 177–179) | `Preliminaries.lean` | `laplaceBeltrami_sqrt_eq` |
| Sec. 2, `\eqref{byparts}` (lines 180–184) | `Preliminaries.lean`, `Witnesses.lean` | `integral_inner_mgradient_eq_neg_integral_mul_laplaceBeltrami` (repaired), `erratum_byparts_sign_counterexample_sphere_two` |
| Sec. 2, unnumbered Lemma / `\eqref{raz}` (lines 187–205) | `Preliminaries.lean` | `laplaceBeltrami_sq_le_finrank_mul_hessianSqNorm` |
| Sec. 3, `\eqref{pierwsze}` (lines 216–220) | `IntegralIdentities.lean`, `Witnesses.lean` | `integral_hessianSqNorm_sqrt` (repaired), `erratum_pierwsze_counterexample_circle` |
| Sec. 3, `\eqref{drugie}` (lines 222–225) | `IntegralIdentities.lean` | `integral_norm_sq_mgradient_div_sq_mul_laplaceBeltrami` |
| Sec. 3, `\eqref{trzecie}` (lines 227–231) | `IntegralIdentities.lean`, `Witnesses.lean` | `integral_hessianSqNorm_sqrt_simplified` (repaired), `erratum_trzecie_counterexample_circle` |
| Sec. 3, `\eqref{czwarte}` (lines 245–249) | `IntegralIdentities.lean` | `integral_mul_hessianSqNorm_log` |
| Sec. 3, `\eqref{piate}` (lines 251–255) | `IntegralIdentities.lean`, `Witnesses.lean` | `integral_hessianSqNorm_sqrt_eq_comparison` (repaired), `erratum_piate_counterexample_circle` |
| Sec. 3, Bernis identity (lines 257–259) | `IntegralIdentities.lean` | `integral_norm_mgradient_pow_four_div_cube_eq` |
| Sec. 3, `\eqref{ostatnie}` (lines 269–282) | `IntegralIdentities.lean`, `FunctionalInequality.lean` | `integral_hessian_mgradient_div_sq_eq`, `integral_hessian_mgradient_div_sq_le` |
| Curved intended-domain joint witness ($S^2$) | `Witnesses.lean` | `non_zero_curvature_joint_witness_sphere_two` |

## Formalization Notes

The main functional inequality (`Theorem \ref{glowne}`, `\eqref{main}`), the Riemannian Bernis-type
inequality (`Proposition \ref{Bernis}`, `\eqref{szoste}`), `\eqref{drugie}`, `\eqref{czwarte}`,
`\eqref{ostatnie}`, `Lemma \ref{auxi}`, `\eqref{Bochner}`, `\eqref{log}`, `\eqref{sqrt}`, and
`\eqref{raz}` all hold verbatim as stated in `CGK_0620.tex`
(`arXiv:2506.07292v2`). Two minor sign/factor discrepancies in intermediate display formulas are
repaired cleanly in the formalization and accompanied by machine-checked counterexamples under
standard Lean axioms:

1. **Missing minus sign in Section 2 integration by parts (`CGK_0620.tex:180-184`, `arXiv:2506.07292v2`)**:
   Line 172 adopts the trace convention $\Delta_g f = \mathrm{tr}(\nabla^2 f)$ (matching
   `\eqref{Bochner}` on line 170 and `TauCeti.Manifold.laplaceBeltrami`), under which integration by
   parts on a compact boundaryless Riemannian manifold $(M, g)$ reads
   $\int_M g(\nabla f, \nabla u)\,\mathrm{dVol}_g = -\int_M f\,\Delta_g u\,\mathrm{dVol}_g$.
   Equation `\eqref{byparts}` on line 182 omits the minus sign (although Section 3 lines 211–213,
   236, and 259 apply the true negative sign). On the round unit $2$-sphere $S^2 \subset \mathbb{R}^3$
   with $f(p) = u(p) = p_0$, $\int_{S^2} f\,\Delta_g f\,\mathrm{dVol}_g = -\int_{S^2} |\nabla f|^2\,\mathrm{dVol}_g < 0 < \int_{S^2} |\nabla f|^2\,\mathrm{dVol}_g$,
   verified by `Papers.arxiv_2506_07292.erratum_byparts_sign_counterexample_sphere_two`
   (`Witnesses.lean`). The sharp repaired identity is
   `Papers.arxiv_2506_07292.integral_inner_mgradient_eq_neg_integral_mul_laplaceBeltrami`
   (`Preliminaries.lean`).

2. **Dropped factor of $\frac{1}{2}$ in the Section 3 Bochner expansion (`CGK_0620.tex:213, 216-220, 227-231, 251-255`, `arXiv:2506.07292v2`)**:
   Substituting $\nabla\sqrt{u} = \frac{\nabla u}{2\sqrt{u}}$ and `\eqref{sqrt}`
   ($\Delta_g \sqrt{u} = \frac{1}{2}\frac{\Delta_g u}{\sqrt{u}} - \frac{|\nabla u|^2}{4 u^{3/2}}$)
   into $-\int_M g(\nabla\sqrt{u}, \nabla\Delta_g\sqrt{u})\,\mathrm{dVol}_g$ yields coefficient
   $+\frac{1}{8}$ (not $+\frac{1}{4}$ as printed on line 213) on
   $\int_M g\!\left(\frac{\nabla u}{\sqrt{u}}, \nabla\!\left(\frac{|\nabla u|^2}{u^{3/2}}\right)\right)\mathrm{dVol}_g$.
   Propagating this factor of $\frac{1}{2}$ shifts the last two Hessian/gradient coefficients as follows:

   | Identity (`CGK_0620.tex`) | Printed coefficients | Repaired coefficients | Printed minus repaired |
   | :--- | :--- | :--- | :--- |
   | `\eqref{pierwsze}` (lines 216–220) | $+\frac{1}{2},\; -\frac{3}{8}$ | $+\frac{1}{4},\; -\frac{3}{16}$ | $+\frac{1}{4}\int \frac{\nabla^2 u(\nabla u, \nabla u)}{u^2} - \frac{3}{16}\int \frac{|\nabla u|^4}{u^3}$ |
   | `\eqref{trzecie}` (lines 227–231) | $+\frac{1}{4},\; -\frac{1}{8}$ | $0,\; +\frac{1}{16}$ | $+\frac{1}{4}\int \frac{\nabla^2 u(\nabla u, \nabla u)}{u^2} - \frac{3}{16}\int \frac{|\nabla u|^4}{u^3}$ |
   | `\eqref{piate}` (lines 251–255) | $+\frac{1}{2},\; -\frac{3}{8}$ | $+\frac{1}{4},\; -\frac{3}{16}$ | $+\frac{1}{4}\int \frac{\nabla^2 u(\nabla u, \nabla u)}{u^2} - \frac{3}{16}\int \frac{|\nabla u|^4}{u^3}$ |

   On the round circle $S^1 \subset \mathbb{R}^2$ with $u(p) = 2 + p_0 > 0$, one-dimensionality gives
   $\nabla^2 u(\nabla u, \nabla u) = |\nabla u|^2 \Delta_g u$, so `\eqref{drugie}` forces
   $3\int_{S^1} \frac{\nabla^2 u(\nabla u, \nabla u)}{u^2}\,\mathrm{dVol}_g = 2\int_{S^1} \frac{|\nabla u|^4}{u^3}\,\mathrm{dVol}_g$
   and the printed-minus-repaired difference equals $-\frac{1}{48}\int_{S^1}\frac{|\nabla u|^4}{u^3}\,\mathrm{dVol}_g < 0$.
   This refutes the printed forms of `\eqref{pierwsze}`, `\eqref{trzecie}`, and `\eqref{piate}` in
   `Papers.arxiv_2506_07292.erratum_pierwsze_counterexample_circle`,
   `Papers.arxiv_2506_07292.erratum_trzecie_counterexample_circle`, and
   `Papers.arxiv_2506_07292.erratum_piate_counterexample_circle` (`Witnesses.lean`).
   The exact repaired identities are formalized as
   `Papers.arxiv_2506_07292.integral_hessianSqNorm_sqrt`,
   `Papers.arxiv_2506_07292.integral_hessianSqNorm_sqrt_simplified`, and
   `Papers.arxiv_2506_07292.integral_hessianSqNorm_sqrt_eq_comparison` (`IntegralIdentities.lean`).
   Because the repaired coefficient $-\frac{3}{16}$ on $\int_M \frac{|\nabla u|^4}{u^3}\,\mathrm{dVol}_g$
   in `\eqref{piate}` remains strictly negative, dropping it yields the exact same proof of
   `Theorem \ref{glowne}` (`hessian_sqrt_le_mul_hessian_log_le`,
   `hessian_sqrt_le_mul_hessian_log`) with explicit constant
   $\frac{1}{4} + \frac{(\sqrt{n} + 2)(\sqrt{n} + 1)}{4}$.
