# Spatial modeling of forest-savanna bistability: Impacts of fire dynamics and timescale separation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records typographical and mathematical discrepancies identified in the compiled LaTeX
source `arxiv_plain_version.tex` (`arXiv:2505.01149v1`, *Spatial
modeling of forest-savanna bistability: Impacts of fire dynamics and timescale separation*, by
Kimberly Shen, Simon Levin, and Denis D. Patterson). Each item below is accompanied by a formal
counterexample on canonical carriers under all standing parameter positivity assumptions in
[Errata.lean](Papers/arxiv_2505_01149/Errata.lean) and the corrected result in the corresponding formalization module.

1. **Section 2.1 (lines 199–201): Periodic squared distance formula on `[0, L] × [0, L]`.**
   - *Source statement*: Prints
     `|r - s|^2 = \frac{L}{2\pi} \Big( \Big[\text{arg}\Big(e^{i \frac{2\pi(r_x - s_x)}{L}}\Big)\Big]^2 + \Big[\text{arg}\Big(e^{i \frac{2\pi(r_y - s_y)}{L}}\Big)\Big]^2 \Big)`
     where `\text{arg}` has range `[0, 2\pi)`.
   - *Discrepancy*: Two issues arise: (a) choosing the `[0, 2\pi)` branch instead of `(-\pi, \pi]`
     breaks symmetry under exchanging `r` and `s` (for example, `r = (L / 4, 0)` and `s = (0, 0)`
     give `L\pi / 8`, whereas swapping `r` and `s` gives `9L\pi / 8`); and (b) the prefactor
     `L / (2\pi)` instead of `(L / (2\pi))^2` disagrees with the squared Euclidean quotient metric
     on `(ℝ / Lℤ)²` and scales linearly rather than quadratically under rescaling
     `(L, r, s) \mapsto (\lambda L, \lambda r, \lambda s)`.
   - *Formal verification & repair*: Disproved in
     `paperPeriodicSqDist_not_symm` and `paperPeriodicSqDist_ne_periodicSqDist_and_scaling_failure`
     ([Errata.lean](Papers/arxiv_2505_01149/Errata.lean)); repaired via the genuine quotient torus metric `periodicSqDist`
     in [Defs.lean](Papers/arxiv_2505_01149/Defs.lean).

2. **Section 3.1, Proposition 1 (line 382): Time domain for invariance of the GBA simplex.**
   - *Source statement*: States that the grass-burning-ash simplex `{(G, B) : G \ge 0, B \ge 0, G + B \le 1}`
     is invariant for all `t \in \mathbb{R}`.
   - *Discrepancy*: For `t < 0` (backward time), trajectories leave the simplex whenever `G(0) = 0`
     and `0 < B(0) < 1` with `\gamma > 0` because `G'(0) = \gamma A(0) = \gamma (1 - B(0)) > 0`,
     forcing `G(t) < 0` for small `t < 0`. Forward-time invariance holds for all `t \ge 0`.
   - *Formal verification & repair*: Disproved for `t < 0` in
     `not_gbaTriangle_backward_invariant` and `exists_gba_sol_leaving_triangle_backward`
     ([Errata.lean](Papers/arxiv_2505_01149/Errata.lean)); forward-time invariance for `t \ge 0` proved in
     `isPositivelyInvariant_gbaTriangle` and `gba_existsUnique_sol_on_Icc`
     ([GBAAnalysis.lean](Papers/arxiv_2505_01149/GBAAnalysis.lean)).

3. **Section 3.1, Proof of Theorem 1 (line 410): Denominator exponent in `\mathcal{F}'(G)`.**
   - *Source statement*: Writes `\mathcal{F}'(G) = \frac{\gamma q}{(\gamma + q)^2}(\frac{\beta_G}{q} - \frac{1}{G^2})`.
   - *Discrepancy*: Differentiating `\mathcal{F}(G) = (1 - G)\frac{\gamma q}{\gamma + q}(\frac{1}{G} - \frac{\beta_G}{q})`
     with respect to `G` yields `\frac{\gamma q}{\gamma + q}(\frac{\beta_G}{q} - \frac{1}{G^2})`
     (first power of `\gamma + q` in the denominator, not squared). The sign conclusion
     `\mathcal{F}'(\overline{G}) < 0` for `\overline{G} < \sqrt{q / \beta_G}` remains valid since `\gamma + q > 0`.
   - *Formal verification & repair*: Verified in `hasDerivAt_gbaEquilibriumCurveF`
     ([GBAAnalysis.lean](Papers/arxiv_2505_01149/GBAAnalysis.lean)) and disproved for the squared denominator in
     `gbaEquilibriumCurveF_deriv_ne_squared_denom` ([Errata.lean](Papers/arxiv_2505_01149/Errata.lean)).

4. **Appendix A, Proof of Proposition 2 (line 674): Positivity interval of `\mathcal{F}(G)` when `q < \beta_G`.**
   - *Source statement*: States in the `q < \beta_G` case that `\mathcal{F} > 0` on
     `(0, \sqrt{q / \beta_G})` and `\mathcal{F} < 0` on `(\sqrt{q / \beta_G}, 1)`.
   - *Discrepancy*: Since `\mathcal{F}(G) = (1 - G)\frac{\gamma q}{\gamma + q}(\frac{1}{G} - \frac{\beta_G}{q})`
     and `0 < q < \beta_G` implies `q / \beta_G < \sqrt{q / \beta_G} < 1`, the sign change of
     `\mathcal{F}` on `(0, 1)` occurs at `q / \beta_G` (not at `\sqrt{q / \beta_G}`, which is the
     root of `\mathcal{F}'`). Hence `\mathcal{F}(G) > 0` on `(0, q / \beta_G)` and
     `\mathcal{F}(G) < 0` on `(q / \beta_G, 1)`, so `\mathcal{F} > 0` fails on
     `(q / \beta_G, \sqrt{q / \beta_G})`.
   - *Formal verification & repair*: Witnessed at `G = 1 / 3 \in (1 / 4, 1 / 2)` for
     `\gamma = 1, q = 1, \beta_G = 4` (`\mathcal{F}(1 / 3) = -1 / 3 < 0`) in
     `gbaEquilibriumCurveF_counterexample_sign_interval` ([Errata.lean](Papers/arxiv_2505_01149/Errata.lean)); strict
     antitone monotonicity on `(0, \sqrt{q / \beta_G})` and uniqueness of
     `\overline{G} \in (0, q / \beta_G)` proved in `strictAntiOn_gbaEquilibriumCurveF` and
     `existsUnique_gbaSteadyState` ([GBAAnalysis.lean](Papers/arxiv_2505_01149/GBAAnalysis.lean)).

5. **Section 3.2, Proposition 4 (line 491): Time domain for invariance of the FGBA tetrahedron.**
   - *Source statement*: States that the 3D simplex `\{(F, G, B) : F, G, B \ge 0, F + G + B \le 1\}`
     is invariant for all `t \in \mathbb{R}`.
   - *Discrepancy*: Along the boundary `(0, 0, B)` with `0 < B < 1` and `\gamma > 0`,
     `G'(0) = \gamma (1 - B) > 0`, so trajectories exit the simplex (`G(t) < 0`) for small `t < 0`.
     Forward-time invariance holds for all `t \ge 0`.
   - *Formal verification & repair*: Disproved for `t < 0` in
     `not_fgbaTetrahedron_backward_invariant` and `exists_fgba_sol_leaving_tetrahedron_backward`
     ([Errata.lean](Papers/arxiv_2505_01149/Errata.lean)); forward-time invariance for `t \ge 0` proved in
     `isPositivelyInvariant_fgbaTetrahedron` and `fgba_existsUnique_sol_on_Icc`
     ([FGBAStability.lean](Papers/arxiv_2505_01149/FGBAStability.lean)).

6. **Section 3.2 (line 517): Coefficient of `\delta \tilde{\mu}` in transcritical branch expansion.**
   - *Source statement*: Prints
     `[\frac{\varphi}{\varphi + \beta_F} + \overline{B}'(0)] \delta F = [\frac{\tilde{\mu} + \beta_F}{(\varphi + \beta_F)^2}] \delta \varphi = [\frac{\tilde{\mu} - \varphi}{(\varphi + \beta_F)^2}] \delta \beta_F = [\frac{-1}{(\varphi + \beta_F)^2}] \delta \tilde{\mu}`.
   - *Discrepancy*: Differentiating `\overline{B}(0) = (\varphi - \tilde{\mu}) / (\varphi + \beta_F)`
     with respect to `\tilde{\mu}` gives `\partial \overline{B}(0) / \partial \tilde{\mu} = -1 / (\varphi + \beta_F)`
     (first power in the denominator, not squared).
   - *Formal verification & repair*: Disproved in `transcritical_delta_mu_coeff_erratum`
     ([Errata.lean](Papers/arxiv_2505_01149/Errata.lean)); exact sensitivity proved in
     `transcritical_branch_sensitivity_muTilde` ([FGBAStability.lean](Papers/arxiv_2505_01149/FGBAStability.lean)).

7. **Appendix B (line 735): Coefficient of `g_0` in the second-order expansion `d_1`.**
   - *Source statement*: Lists the `g_0` coefficient in `d_1 = \overline{B}'(0)` as
     `\frac{(q - \beta_F)(\beta_F - \beta_G)}{(q - \beta_G)^3}`.
   - *Discrepancy*: Differentiating `\overline{B}'(0)` with respect to `g_0` at
     `(g_0, f_0) = (0, 0)` (assuming `\beta_G > q` and `\gamma, \varphi > 0`) yields
     `\frac{q - \beta_F}{(\beta_G - q)^2}` (with quadratic denominator and no `\beta_F - \beta_G`
     factor).
   - *Formal verification & repair*: Disproved in `d1_g0_coeff_erratum` ([Errata.lean](Papers/arxiv_2505_01149/Errata.lean));
     exact partial derivative and second-order coefficient proved in
     `hasDerivAt_burnBranchDerivAtZero_g0` and `d1Exact` ([Asymptotics.lean](Papers/arxiv_2505_01149/Asymptotics.lean)).

8. **Appendix B (lines 730, 737): Quadratic Taylor term and coefficient `d_2` at `F = 0`.**
   - *Source statement*: Line 730 prints
     `\overline{B}(F) = d_0 + d_1 F + d_2 F^3 + \mathcal{O}(F^3)` (writing `F^3` instead of `F^2`
     for the quadratic term), and line 737 prints
     `d_2 = \frac{q\varphi((\beta_F - \beta_G)(q + \varphi) + (q - \beta_G)\varphi)}{\beta_G(q + \gamma)^3} + \mathcal{O}(g_0, f_0)`.
   - *Discrepancy*: Differentiating `\overline{B}'(F)` at `F = 0` in the zero-baseline limit
     `g_0 = f_0 = 0` (under `0 < q < \beta_G`, `\beta_F < \beta_G`, `0 < \gamma`) gives
     `\frac{1}{2}\overline{B}''(0) = \frac{q\varphi((\beta_F - \beta_G)(q + \gamma) + (q - \beta_G)\varphi)}{\beta_G(q + \gamma)^3}`,
     with factor `q + \gamma` rather than `q + \varphi` in the first numerator term. At the
     Section 3.2.1 parameters `\beta_F = 10, q = 30, \beta_G = 50, \gamma = 10, \varphi = 1`,
     the printed formula gives `-189 / 16000` whereas the exact coefficient is `-243 / 16000`.
   - *Formal verification & repair*: Disproved in `d2_coeff_erratum` ([Errata.lean](Papers/arxiv_2505_01149/Errata.lean));
     repaired in `d2Zero`, `hasDerivAt_burnBranchDerivBelow_zero`, and
     `hasDerivAt_deriv_burnBranchRoot_zero` ([Asymptotics.lean](Papers/arxiv_2505_01149/Asymptotics.lean)).

9. **Appendix D (lines 826, 838, 844): Three typographical slips in the `\mu` linear-regime formulas.**
   - *Source statements*:
     (a) Line 826 writes `m = \frac{\beta_G(q + \gamma)^2}{\beta_F(\beta_F - \beta_G)\gamma(q + \gamma) + q\beta_F(\beta_G - q)\varphi}` for the slope of `F(\mu)` in the lower linear regime (`F < 0.6`);
     (b) Line 838 writes `F^* = \frac{q - \beta_G}{\beta_G - \beta_F}` for the elbow threshold forest cover;
     (c) Line 844 writes `\overline{B}'(F) = \frac{-q^2\varphi + q\beta_G(-\gamma + \varphi - 2F\varphi) + (\beta_F - \beta_G)(\gamma + F\varphi)^2 + q\beta_F(\gamma + 2\varphi)}{\beta_G(q + \gamma + F\varphi)^2}` for `F < F^*` (at `g_0 = f_0 = 0`).
   - *Discrepancy*:
     (a) Solving `\mu = \varphi(1 - F) - (\varphi + \beta_F)(d_0 + d_1 F) - f_0` for `F` yields slope `m = -\frac{1}{\varphi + (\varphi + \beta_F)d_1}` (line 826 omits the overall minus sign and the `\varphi` terms from `\varphi(1 - F)` and `(\varphi + \beta_F)d_1`);
     (b) Setting the discriminant root condition gives `F^* = \frac{\beta_G - q}{\beta_G - \beta_F}` (opposite sign in the numerator);
     (c) Differentiating `\overline{B}(F)` for `F < F^*` at `g_0 = f_0 = 0` yields `q\beta_F(\gamma + 2F\varphi)` in the final numerator term (line 844 omits the factor `F` in `2F\varphi`).
   - *Formal verification & repair*: Disproved in `lowerLinearRegime_slope_erratum`,
     `elbowForestF_sign_erratum`, and `burnBranchDerivBelow_missing_F_erratum`
     ([Errata.lean](Papers/arxiv_2505_01149/Errata.lean)); repaired in `lowerLinearRegime_forest_formula`,
     `elbowForestF`, and `hasDerivAt_burnBranchRoot_zero_lt_elbow` ([Asymptotics.lean](Papers/arxiv_2505_01149/Asymptotics.lean)).

## Source & Attribution

- **Title**: *Spatial modeling of forest-savanna bistability: Impacts of fire dynamics and timescale separation*
- **Author(s)**: Kimberly Shen, Simon Levin, Denis D. Patterson
- **Copyright**: Copyright © 2025 Kimberly Shen, Simon Levin, Denis D. Patterson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.01149 (`arXiv:2505.01149v1`); DOI: https://doi.org/10.1007/s00285-026-02363-9; Journal of Mathematical Biology, Vol. 92, No. 44 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of all mathematical propositions, theorems,
dynamical-systems analyses, and asymptotic derivations in Shen, Levin, and Patterson
(`arXiv:2505.01149v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero additional axioms.

All declarations reside inside `namespace Papers.arxiv_2505_01149` and reuse canonical carriers
from `Mathlib` and `PaperLib` (compact invariant sets and Picard-Lindelöf uniqueness on
simplices/boxes, Routh-Hurwitz stability criteria, planar asymptotic stability, local exponential
decay, Chetaev instability, scalar transcritical bifurcation normal forms, `AddCircle` torus
geometry, and continuous-time Markov jump chains).

- **Formalized mathematical content**:
  - **Section 2 (`Defs.lean`, `SpatialModel.lean`)**: Four-state land-cover space (`F, G, B, A`),
    smooth sigmoidal flammability functions `ΦG` and `ΦF`, periodic Gaussian interaction kernel on
    the 2D torus `[0, L)²`, finite-lattice continuous-time Markov jump process (`spatialGenerator`),
    exact exponential sojourn-time laws, mean-field ODE derivation under spatial homogeneity or
    uniform interaction kernels, and algebraic classification of 4D mean-field steady states.
  - **Section 3.1 & Appendix A (`GBAAnalysis.lean`)**: Forward-time invariance of the
    grass-burning-ash simplex `gbaTriangle` (Proposition 1), existence and uniqueness of the
    positive interior GBA equilibrium `(G*, B*)` for general positive non-decreasing flammability
    and smooth sigmoidal flammability (Proposition 2), monotone comparative statics of `G*` and
    `B*`, the small-flammability limit
    `(G*, B*, A*) → (q / βG, γ(1 - q / βG) / (q + γ), q(1 - q / βG) / (q + γ))`, and local
    asymptotic stability with local exponential decay within the `F = 0` subspace (Theorem 1).
  - **Section 3.1.1 & Section 3.2 (`FGBAStability.lean`)**: Full 3D linearization of the FGBA
    mean-field ODE at the boundary GBA equilibrium `(0, G*, B*)`, exact Routh-Hurwitz stability
    and Chetaev instability characterizing when `(0, G*, B*)` resists invasion by forest `F`
    (Section 3.1.1, Proposition 3), forward-time invariance of the 3D state tetrahedron
    `fgbaTetrahedron` (Section 3.2, Proposition 4), and the scalar transcritical bifurcation
    reduction `Q(F)` at `F = 0` with parameter sensitivities in `φ`, `βF`, and `\tilde{μ}`.
  - **Appendices B & D (`Asymptotics.lean`)**: Quadratic elimination of `A` and `B` along the
    quasi-equilibrium burning branch `BBar(F)`, explicit formulas and derivative characterizations
    for the asymptotic coefficients `d₀`, `d₁`, `d₂`, `\tilde{d}_0`, `\tilde{d}_1`, and exact
    piecewise-linear forest equilibrium regimes in the non-fire forest mortality bifurcation
    diagram (`μ`).
  - **Formalization notes verification (`Errata.lean`, `## Formalization Notes`)**: Formal counterexamples under all
    standing parameter hypotheses and amended theorems for nine typographical and domain
    discrepancies in `arXiv:2505.01149v1`.
- **Non-theorem computational content**: Section 4 and Appendix C present numerical bifurcation
  continuations and Gillespie / tau-leaping Monte Carlo simulations without formal theorem
  statements; the analytical transition rates, jump generator, and mean-field equations underlying
  those simulations are formalized in `SpatialModel.lean`, `FGBAStability.lean`, and
  `Asymptotics.lean`.

## Module Map

| Module | Source Correspondence (`arXiv:2505.01149v1`) | Key Formalized Results |
|:--- |:--- |:--- |
| [Papers/arxiv_2505_01149.lean](Papers/arxiv_2505_01149/) | Root umbrella | Public re-export of all six modules |
| [Defs.lean](Papers/arxiv_2505_01149/Defs.lean) | Section 2.1–2.2 | `LandCover`, `sigmoidFlammability`, `TorusSquare`, `periodicGaussianKernel`, `gbaTriangle`, `fgbaTetrahedron`, `gbaField2`, `fgbaField3`, `mfField4` |
| [SpatialModel.lean](Papers/arxiv_2505_01149/SpatialModel.lean) | Section 2.1–2.2, Fig. 1–2 | `spatialGenerator`, `exists_isMarkovJumpProcess_spatialFGBA`, `sojourn_allBurning_eq_exp`, `isMeanFieldODE_of_spatiallyHomogeneous`, `mfField4_steadyState_classification` |
| [GBAAnalysis.lean](Papers/arxiv_2505_01149/GBAAnalysis.lean) | Section 3.1, Prop. 1–2, Thm. 1, App. A | `isPositivelyInvariant_gbaTriangle`, `existsUnique_gbaSteadyState`, `gbaSteadyState_G_mono_gamma`, `tendsto_gbaSteadyState_const_flammability`, `isLocallyAsymptoticallyStable_gbaSteadyState` |
| [FGBAStability.lean](Papers/arxiv_2505_01149/FGBAStability.lean) | Section 3.1.1 (Prop. 3), Section 3.2 (Prop. 4) | `isHurwitzStable_fgbaJacobianAtGBA_iff`, `not_isLyapunovStableIn_fgbaTetrahedron_of_invasion`, `isPositivelyInvariant_fgbaTetrahedron`, `exists_fgba_transcritical_branch` |
| [Asymptotics.lean](Papers/arxiv_2505_01149/Asymptotics.lean) | Appendix B & Appendix D | `burnBranchRoot_solves_quad`, `burnBranchRoot_isBigO_g0_cubed`, `burnBranchRoot_isBigO_f0_sq_at_one`, `d1Tilde_eq_firstOrder_deriv_at_one`, `hasDerivAt_deriv_burnBranchRoot_zero`, `lowerLinearRegime_forest_formula`, `upperLinearRegime_forest_formula` |
| [Errata.lean](Papers/arxiv_2505_01149/Errata.lean) | Sections 2.1, 3.1–3.2, App. A, B, D | Compiling counterexamples for all nine items documented in [Formalization Notes](#formalization-notes) |
