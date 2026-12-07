# Learning Beyond Euclid: Curvature-Adaptive Generalization for Neural Networks on Manifolds

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Krisanu Sarkar, *Learning Beyond Euclid: Curvature-Adaptive Generalization for Neural Networks on Manifolds* (`arXiv:2507.02999v1`, `main.tex`).

## Formalization Notes

All notes below refer strictly to the compiled text of `main.tex` (`arXiv:2507.02999v1`) by Krisanu Sarkar. Every item satisfies all standing Section 3.1 assumptions of the paper and is verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`Errata.lean`](Papers/arxiv_2507_02999/Errata.lean).

### 1. Missing Side Condition $\varepsilon \le 4 B$ in Theorem 3.2

- **Source location**: `main.tex`, Theorem 3.2 (lines 107–113) and Appendix Proof of Theorem 3.2 (lines 400–404).
- **Note**: Theorem 3.2 states $\log N(\mathcal{F}, \varepsilon, \|\cdot\|_\infty) \le N(\mathcal{M}, \varepsilon / (2L), d_g) \log(4B/\varepsilon)$ for all $\varepsilon < \mathrm{inj}(\mathcal{M}) / (2L)$ without requiring $\varepsilon \le 4B$ (though Step 2 of its Appendix proof at lines 423 and 458 assumes $\varepsilon < B$). When $4B < \varepsilon < \mathrm{inj}(\mathcal{M})/(2L)$, $\mathcal{F} = \mathrm{Lip}_L^B(\mathcal{M})$ is covered by $\{0\}$, so $\log N_\infty(\varepsilon, \mathcal{F}) = \log 1 = 0$, whereas $N(\mathcal{M}, \varepsilon / (2L), d_g) \ge 1$ and $\log(4B/\varepsilon) < 0$, making the stated upper bound strictly negative.
- **Counterexample and formalization**: `counterexample_thm_function_covering_large_eps` on the round unit 2-sphere $S^2$ (`Errata.lean`); repaired with the explicit hypothesis $\varepsilon \le 4B$ in `log_supCoveringNumber_lipschitz_le` (`CoveringNumbers.lean`).

### 2. Unexponentiated Manifold Covering Factor in Combined Display

- **Source location**: `main.tex`, Section 3.2 combined covering display (line 117).
- **Note**: Substituting Theorem 3.1 into Theorem 3.2 yields $\log N(\mathcal{F}, \varepsilon, \|\cdot\|_\infty) \le N(\mathcal{M}, \varepsilon/(2L), d_g) \log(4B/\varepsilon)$, which uses the *unlogged* manifold covering number $N(\mathcal{M}, \varepsilon/(2L), d_g) \lesssim (\mathrm{Vol}(\mathcal{M})/\omega_d)(2L/\varepsilon)^d \exp(C\sqrt{|\kappa_{\max}|}\varepsilon/L)$ (as correctly written in Appendix Step 2 of Theorem 3.3 at line 504). In contrast, the inline display at line 117 substitutes $\log N(\mathcal{M}, \varepsilon/(2L), d_g)$ without exponentiating, leaving a polylogarithmic expression in $1/\varepsilon$ that falls strictly below the $\Omega(\varepsilon^{-2})$ Kolmogorov metric entropy lower bound on a compact $2$-manifold for small $\varepsilon$.
- **Counterexample and formalization**: `counterexample_combined_covering_missing_exp` on the compact flat 2-torus $\mathbb{T}^2$ (`Errata.lean`); the corrected curvature-explicit bound is proved in `log_supCoveringNumber_lipschitz_curvature_explicit_le` and `log_supCoveringNumber_lipschitz_curvaturePenalty_le` (`CoveringNumbers.lean`).

### 3. Dimension $d = 2$ Dudley Integral Scaling at Truncation $\alpha = n^{-1/2}$

- **Source location**: `main.tex`, Theorem 3.3 (lines 124–135) and Appendix Proof of Theorem 3.3 (lines 483–561).
- **Note**: Theorem 3.3 is stated for all $d \ge 2$, and its Appendix proof chooses $\alpha = n^{-1/d}$ in Dudley's entropy integral (`dudleyObjective`). When $d = 2$, the unlogged covering bound in line 504 scales as $K(\varepsilon) \asymp \varepsilon^{-2}$, so $\sqrt{\log N_\infty(\varepsilon, \mathcal{F})} \gtrsim \varepsilon^{-1}$ for small $\varepsilon$ on the flat $2$-torus $\mathbb{T}^2$, making the truncated Dudley integral $\frac{12}{\sqrt{n}}\int_{n^{-1/2}}^1 \sqrt{\log N_\infty(\varepsilon, \mathcal{F})}\,\mathrm{d}\varepsilon$ grow at least as $\Omega(\log n / \sqrt{n})$, strictly faster than $\mathcal{O}(\sqrt{\log n / n})$ (`rademacherRateTerm 2 0 1 n`). (In the Appendix proof, line 508 drops $\varepsilon^{-d/2}$ inside $\sqrt{2K}$ before integrating over $[\alpha, 1]$, and line 545 evaluates $\varepsilon^{-d/2}$ at $\varepsilon = \alpha = n^{-1/d}$ instead of integrating $\varepsilon^{-d/2}\,\mathrm{d}\varepsilon$.) Note that the stated Theorem 3.3 rate $\mathcal{O}(n^{-1/d}\sqrt{d\log(L\sqrt{n}) + \psi(\kappa_{\max}, L)})$ itself remains valid for $d = 2$ and is proved directly without $\alpha = n^{-1/2}$ Dudley truncation.
- **Counterexample and formalization**: `counterexample_dudley_integral_dim_two_not_sqrt_log` on $\mathbb{T}^2$ (`Errata.lean`); the $d = 2$ rate is proved via a smooth partition of unity subordinate to adapted charts mapped to $\mathbb{T}^2$ and Fourier–Fejér Rademacher bounds in `populationRademacherComplexity_le_of_dim_two` and `populationRademacherComplexity_isBigO_rademacherRateTerm_of_dim_two` (`RademacherDimTwo.lean`), while Dudley integration covers $d \ge 3$ in `Rademacher.lean`.

### 4. Missing Loss-Range Scaling in Corollary 3.4 Confidence Term

- **Source location**: `main.tex`, Corollary 3.4 (lines 137–146) and Appendix Proof of Corollary 3.4 (lines 572–601).
- **Note**: Corollary 3.4 and Appendix Step 1 assume that hypotheses satisfy $|f| \le B$ and that $\ell$ is $L_\ell$-Lipschitz, yet omit the loss-range factor $M_{\mathrm{loss}}$ (or $L_\ell B$ for centered unary losses) in the McDiarmid confidence term $3 B \sqrt{\log(2/\delta)/(2n)}$. When $L_\ell$ is large compared to $1$ while $B = 1$, a linear loss $\ell(t) = L_\ell t$ has variation $2 L_\ell B$ rather than $2 B$, and the unscaled confidence bound fails with probability strictly greater than $\delta$.
- **Counterexample and formalization**: `counterexample_corollary_generalization_unscaled_confidence` on $S^2$ with $L = B = 1$, $\ell(t) = 100 t$, $n = 9$, and $\delta = 1/1024$ (`Errata.lean`); repaired with explicit $|\ell(x, f(x))| \le M_{\mathrm{loss}}$ in `generalization_error_bound_of_bounded_loss` and sharp $L_\ell B$ confidence scaling for unary $L_\ell$-Lipschitz losses in `generalization_error_bound_of_unary_lipschitz` and `generalization_error_rate_of_unary_lipschitz` (`Generalization.lean`).

### 5. Numerical Constant in Appendix Step 3 Confidence Inequality

- **Source location**: `main.tex`, Appendix Proof of Corollary 3.4, Step 3 (line 606).
- **Note**: Line 606 asserts $3 B \sqrt{\frac{\log(2/\delta)}{2n}} \le 2.12 B \sqrt{\frac{\log(1/\delta)}{n}}$. However, $3/\sqrt{2} \approx 2.12132 > 2.12$ and $\log(2/\delta) = \log 2 + \log(1/\delta) > \log(1/\delta)$, so the inequality reverses for every $B > 0$, $n \ge 1$, and $\delta \in (0, 1)$. Restricting to $\delta \in (0, 1/2]$ yields $\log(2/\delta) \le 2 \log(1/\delta)$, giving the valid bound $3 M_{\mathrm{loss}} \sqrt{\log(2/\delta)/(2n)} \le 3 M_{\mathrm{loss}} \sqrt{\log(1/\delta)/n}$.
- **Counterexample and formalization**: `counterexample_appendix_corollary_confidence_step` and `appendix_corollary_confidence_repair` (`Errata.lean`), applied in `generalization_error_rate_of_dim_ge_two` (`Generalization.lean`).

## Source & Attribution

- **Title**: *Learning Beyond Euclid: Curvature-Adaptive Generalization for Neural Networks on Manifolds*
- **Author(s)**: Krisanu Sarkar
- **Copyright**: Copyright © 2025 Krisanu Sarkar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.02999 (`arXiv:2507.02999v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Covers all theoretical definitions, constructions, theorems, corollaries, and appendix proofs of Section 3 and the Appendix of `arXiv:2507.02999v1` (Section 3.1 Setup, Theorem 3.1, Theorem 3.2, the combined curvature-explicit covering bound, Theorem 3.3 for all $d \ge 2$, Corollary 3.4 finite-sample and asymptotic generalization bounds, leading-order dominance, and Euclidean recovery at $\kappa_{\max} = 0$), together with domain-authentic counterexamples and adjusted formulations for the five statement discrepancies recorded in `## Formalization Notes`.
- **Non-mathematical sections**: Sections 4–6 (synthetic manifold validation plots, empirical MNIST/Node2Vec curvature estimation tables, curvature ablation plots, and future work discussion) are empirical/qualitative and are not formalized.

## Module Overview

All paper-specific declarations reside strictly inside `namespace Papers.arxiv_2507_02999` built on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- [`Papers/arxiv-2507.02999.lean`](Papers/arxiv_2507_02999/): top-level export module importing all submodules.
- [`Defs.lean`](Papers/arxiv_2507_02999/Defs.lean): Riemannian manifold setup (`HasSectionalCurvatureBounds`, `compact_manifold_setup_properties`), `euclideanUnitBallVolume`, `minGeodesicBallVolume`, `curvaturePenalty`, `negCurvaturePenalty`, `dudleyObjective`, `rademacherRateTerm`, and population/empirical risks.
- [`CoveringNumbers.lean`](Papers/arxiv_2507_02999/CoveringNumbers.lean): Günther geodesic ball volume lower bounds, Theorem 3.1 (`log_coveringNumber_manifold_le`, `log_coveringNumber_manifold_le_curvature_explicit`), Theorem 3.2 (`log_supCoveringNumber_lipschitz_le`), and the repaired curvature-explicit combined covering bound (`log_supCoveringNumber_lipschitz_curvaturePenalty_le`).
- [`Rademacher.lean`](Papers/arxiv_2507_02999/Rademacher.lean): pointwise separability (`hasCountablePointwiseDense_of_subset_lipschitzSet`), universal Dudley entropy integral bound (`populationRademacherComplexity_le_dudleyObjective`, `populationRademacherComplexity_le_sInf_dudleyObjective`), and the $d \ge 3$ curvature-adaptive Rademacher rate (`populationRademacherComplexity_isBigO_rademacherRateTerm_of_dim_ge_three`).
- [`RademacherDimTwo.lean`](Papers/arxiv_2507_02999/RademacherDimTwo.lean): dimension $d = 2$ smooth partition-of-unity torus reduction (`populationRademacherComplexity_le_of_dim_two`, `populationRademacherComplexity_isBigO_rademacherRateTerm_of_dim_two`) and the unified $d \ge 2$ Theorem 3.3 bounds (`populationRademacherComplexity_isBigO_rademacherRateTerm`, `populationRademacherComplexity_isBigO_negCurvaturePenalty`).
- [`Generalization.lean`](Papers/arxiv_2507_02999/Generalization.lean): sample-dependent Ledoux–Talagrand contraction, finite-sample PAC bounds (`generalization_error_bound_of_bounded_loss`, `generalization_error_bound_of_unary_lipschitz`), Corollary 3.4 generalization rates (`generalization_error_rate_of_dim_ge_two`, `generalization_error_rate_negCurvaturePenalty`, `generalization_error_rate_of_unary_lipschitz`), leading-order asymptotic dominance (`generalization_error_leading_order`), and zero-curvature Euclidean recovery (`generalization_error_rate_euclidean_recovery`).
- [`Errata.lean`](Papers/arxiv_2507_02999/Errata.lean): concrete counterexamples on the round unit 2-sphere $S^2$ and compact flat 2-torus $\mathbb{T}^2$, together with sharp confidence repairs.
- `## Formalization Notes`: detailed index of the five compiled-source discrepancies and their formalization repairs.

### Reusable `PaperLib` Prerequisites

- `PaperLib.Geometry.Riemannian.GuntherComparison` and `PaperLib.Geometry.Riemannian.GuntherWitnesses`: Günther geodesic ball volume comparison for sectional curvature $\sec \le \kappa_{\max}$ below the injectivity radius, plus witnesses on $S^2$, $\mathbb{R}^2$, and $\mathbb{T}^2$.
- `PaperLib.Geometry.Riemannian.NashChartFrame` and `PaperLib.Geometry.Riemannian.FlatTorus`: adapted Riemannian charts with uniform metric/coercivity control and flat unit-torus distance/covering estimates.
- `PaperLib.Probability.EmpiricalProcess.LipschitzCovering`, `TorusFourierRademacher`, and `Symmetrization`: metric covering bounds for bounded Lipschitz classes, $2$-torus Fourier–Fejér Rademacher bounds, and symmetrization/Ledoux–Talagrand/McDiarmid concentration.
