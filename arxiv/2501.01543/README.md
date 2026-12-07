# Asymptotic Approximations for Convection Onset with Ekman Pumping at Low Wavenumbers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical mathematical results in Sara Tro, Ian Grooms, and Keith Julien, *"Asymptotic approximations for convection onset with Ekman pumping at low wavenumbers"* (`arXiv:2501.01543v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Intermediate Maclaurin series for $(1 + e^x)^{-1}$ in Section 3.3 (`main1223.tex`, line 429)**:
   - **Preprint statement**: In the prose following Eq. (3.15), when taking the small-wavenumber overlap limit $k_\perp \ll \varepsilon$ ($x = k_\perp/\varepsilon \to 0^+$) of
     $$\widetilde{Ra}_0 = \sqrt{\frac{2}{\varepsilon}}\left(\frac{1}{2} + \frac{1}{x}\frac{1}{1+e^x} - \frac{1}{x}\frac{1}{1+e^{-x}}\right)^{-1},$$
     the preprint writes $\frac{1}{1+e^x} \approx \frac{1}{2} + \frac{x}{2} - \frac{x^3}{48}$ and concludes $\widetilde{Ra}_0 \sim 24\sqrt{2}\varepsilon^{3/2}k_\perp^{-2}$.
   - **Discrepancy & formalization**: The Maclaurin expansion of $(1 + e^x)^{-1}$ around $x = 0$ is
     $$\frac{1}{1+e^x} = \frac{1}{2} - \frac{x}{4} + \frac{x^3}{48} + \mathcal{O}(x^5),$$
     with linear coefficient $-1/4$ (rather than $+1/2$) and cubic coefficient $+1/48$ (rather than $-1/48$). Substituting the misprinted expansion $\frac{1}{2} + \frac{x}{2} - \frac{x^3}{48}$ into the denominator bracket produces $\frac{3}{2} - \frac{x^2}{24}$ instead of $\frac{x^2}{24} + \mathcal{O}(x^4)$, whereas the true series yields $\frac{x^2}{24} + \mathcal{O}(x^4)$ and therefore confirms the preprint's stated asymptotic limit $\widetilde{Ra}_0 \sim 24\sqrt{2}\varepsilon^{3/2}k_\perp^{-2}$.
   - **Formalized theorems**: In `Papers/arxiv_2501_01543/Case3And4.lean`, `logistic_taylor_remainder_bound` establishes the fifth-order remainder bound around $\frac{1}{2} - \frac{x}{4} + \frac{x^3}{48}$, `tendsto_case3Ra₀_div_case4Ra₀_zero` proves the asymptotic matching ratio $\widetilde{Ra}_0 / (24\sqrt{2}\varepsilon^{3/2}k_\perp^{-2}) \to 1$ as $k_\perp \to 0^+$, and `errata_misprinted_logistic_series_ne` records the counterexample comparing the misprinted polynomial with $(1 + e^x)^{-1}$.
2. **Complex horizontal Fourier factor $i$ in the Appendix (`main1223.tex`, lines 505–559)**:
   - **Preprint statement**: Under the normal-mode ansatz Eq. (2.6) ($\exp(s t + i\mathbf{k}_\perp \cdot \mathbf{x}_\perp)$), horizontal derivatives act as $\partial_x \mapsto i k_x$ and $\partial_y \mapsto i k_y$, whereas Eqs. (A2a,b), (A4), (A6), (A8), and the surrounding text omit the imaginary unit $i$.
   - **Formalization**: In `Papers/arxiv_2501_01543/AsymptoticJustification.lean`, `IsINSENormalMode`, `IsRescaledINSENormalMode`, `IsAppendixAsymptoticHierarchy`, `appendix_leading_order_streamfunction`, and `appendix_first_order_solvability` formulate the complex-valued normal-mode system (`ℝ → ℂ`) retaining `Complex.I * kx` and `Complex.I * ky`, consistent with Eq. (2.2) and $\partial_x \psi = v$, $\partial_y \psi = -u$.
3. **Retention and asymptotic elimination of Case (iv) horizontal thermal diffusion (`main1223.tex`, line 517)**:
   - **Preprint statement**: When writing Eq. (A3b) for Case (iv), the preprint drops the horizontal thermal diffusion term $-(k_\perp^2/\varepsilon^2)\check{\theta}$ prior to taking the limit $k_\perp/\varepsilon \to 0$.
   - **Formalization**: `IsINSENormalMode` keeps the full anisotropic Laplacian $\Delta_{\perp Z}\theta$, `IsRescaledINSENormalMode` retains $-(k_\perp^2/\varepsilon^2)\check{\theta}$ under the exact equivalence `isINSENormalMode_iff_rescaled`, and `isAppendixAsymptoticHierarchy_of_rescaled` proves that horizontal diffusion vanishes in the Case (iv) limit $k_\perp/\varepsilon \to 0$ to yield Eq. (A10b).
4. **Unit-wavevector velocity normalization in the two-scale expansion (`main1223.tex`, lines 527–559)**:
   - **Preprint statement**: Leading-order geostrophy gives $(\check{u}_0, \check{v}_0) = (-i k_y \check{p}_0, i k_x \check{p}_0) = \mathcal{O}(k_\perp)$ as $k_\perp \to 0$ when $\check{p}_0 = \mathcal{O}(1)$, while Eqs. (A5a,b), (A6), and (A8) retain unnormalized $(k_x, k_y)$ in the $\mathcal{O}(1)$ and $\mathcal{O}(k_\perp\varepsilon^{3/2})$ expansions, and Eq. (A5c) writes $\check{p} = \check{p}_0 + k_\perp \varepsilon^{3/2} \check{p}_1 + \dots$ rather than $\mathcal{O}(\varepsilon^{3/2})$ for $\check{p}_1$.
   - **Formalization**: `IsAppendixTwoScaleExpansion` and `IsAppendixAsymptoticHierarchy` normalize horizontal velocities by $k_\perp$ ($\hat{u} = \check{u}/k_\perp$, $\hat{v} = \check{v}/k_\perp$) along the unit wavevector $(\hat{k}_x, \hat{k}_y) = (k_x, k_y)/k_\perp$, and expand $\check{p} = p_0 + \varepsilon^{3/2} p_1 + o(\varepsilon^{3/2})$, placing every leading-order and $\mathcal{O}(k_\perp\varepsilon^{3/2})$ horizontal momentum term (e.g., $-\hat{v}_1 + i\hat{k}_x p_1 = 0$ and $\hat{u}_1 + i\hat{k}_y p_1 = 0$) at exact asymptotic order.
5. **Fluctuating-temperature scaling in the linearized iNSE thermal equation (`main1223.tex`, lines 220–256, 509–518)**:
   - **Preprint statement**: Eq. (2.2b) writes $-\varepsilon w = (1/\sigma)\nabla^2\theta$ for the unscaled iNSE temperature perturbation before introducing $\theta = \overline{\Theta} + \varepsilon\theta'$ in Section 2, whereas Appendix Eq. (A3) drops the factor $\varepsilon$ on $w$ (matching $-w = (1/\sigma)\nabla^2\theta'$) while Eq. (A2c) keeps $(\widetilde{Ra}/\sigma)\theta \mapsto k_\perp^{-2}\varepsilon^{-1/2}(\widehat{Ra}/\sigma)\check{\theta}$ without an extra $\varepsilon$.
   - **Formalization**: `IsINSENormalMode` formalizes the linearized thermal balance as $-w = (1/\sigma)\Delta_{\perp Z}\theta$ together with $\partial_Z p = \Delta_{\perp Z} w + (\widetilde{Ra}/\sigma)\theta$ (consistent with `AsymptoticJustification.lean`, lines 239–241), yielding the exact rescaled equivalence `isINSENormalMode_iff_rescaled` to Eqs. (A2)–(A4).

## Source & Attribution

- **Title**: *Asymptotic approximations for convection onset with Ekman pumping at low wavenumbers*
- **Author(s)**: Sara Tro, Ian Grooms, Keith Julien
- **Copyright**: Copyright © 2025 Sara Tro, Ian Grooms, Keith Julien (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.01543 (`arXiv:2501.01543v1`); DOI: https://doi.org/10.1017/jfm.2024.1207; J. Fluid Mech. 1003 (2025) A3
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All declarations reside in `namespace Papers.arxiv_2501_01543` and are proved under standard Lean axioms:

- **Problem Formulation & Stress-Free Baseline (`Papers/arxiv_2501_01543/Formulation.lean`)**:
  - Dimensionless parameter relations $E = \varepsilon^3$ and $\widetilde{Ra} = Ra\,E^{4/3} = Ra\,\varepsilon^4$ (Section 2, Eq. (2.1)).
  - Marginal-stability ($s = 0$) normal-mode linear system for the Composite Quasi-Geostrophic (CQG) model with Ekman pumping boundary conditions (Eqs. (2.5)–(2.6)) and exact equivalence with the rescaled system under $\psi = k_\perp^{-2}\varepsilon^{-1/2}\check{\psi}$ (Section 3, Eqs. (3.1)–(3.2)).
  - Stress-free / unpumped leading-order eigenfunctions and marginal Rayleigh number $\widetilde{Ra} = (k_\perp^6 + n^2\pi^2)/k_\perp^2$ (Eqs. (2.7)–(2.8)), including both forward verification and uniqueness/completeness on $[0, 1]$.
- **Asymptotic Regimes (i) and (ii) (`Papers/arxiv_2501_01543/Case1And2.lean`)**:
  - Case (i) ($k_\perp^2 \sim \varepsilon^{1/2}$, Section 3.1, Eqs. (3.5)–(3.8)): leading-order ODE boundary-value problem, trigonometric eigenfunctions, transcendental eigenvalue dispersion relation, uniqueness on $[0, 1]$, and the small-$k_\perp$ asymptotic limit $\widetilde{Ra}_0 \to 2\sqrt{2}/\varepsilon^{1/2}$ matching Case (ii).
  - Case (ii) ($\varepsilon^{1/2} \gtrsim k_\perp^2 \gtrsim \varepsilon^2$, Section 3.2, Eqs. (3.9)–(3.11)): leading-order ODE boundary-value problem, affine streamfunction profile, critical Rayleigh number $\widetilde{Ra}_0 = 2\sqrt{2}/\varepsilon^{1/2}$, and full uniqueness characterization on $[0, 1]$.
- **Asymptotic Regimes (iii) and (iv) (`Papers/arxiv_2501_01543/Case3And4.lean`)**:
  - Case (iii) ($k_\perp^2 \sim \varepsilon^2$, Section 3.3, Eqs. (3.12)–(3.15)): leading-order ODE boundary-value problem, positivity of the dispersion denominator, exponential boundary-layer eigenfunctions, critical Rayleigh number, uniqueness on $[0, 1]$, and both high-$k_\perp/\varepsilon$ and low-$k_\perp/\varepsilon$ asymptotic matching limits to Cases (ii) and (iv) (see also `## Formalization Notes` regarding the intermediate Taylor series printed on line 429).
  - Case (iv) ($k_\perp^2 \lesssim \varepsilon^2$, Section 3.4, Eqs. (3.16)–(3.18)): leading-order ODE boundary-value problem, polynomial eigenfunctions, critical Rayleigh number $\widetilde{Ra}_0 = 24\sqrt{2}\varepsilon^{3/2}/k_\perp^2$, and full uniqueness characterization on $[0, 1]$.
- **Unstable Wavenumber Range & iNSE Asymptotic Justification (`Papers/arxiv_2501_01543/AsymptoticJustification.lean`, `Papers/arxiv_2501_01543/AppendixWitnesses.lean`)**:
  - Comparison of unstable wavenumber intervals $24\sqrt{2}\varepsilon^{3/2}/\widetilde{Ra} \le k_\perp^2 \le \widetilde{Ra}^{1/2}$ (for $\widetilde{Ra} > 2\sqrt{2}/\varepsilon^{1/2}$) and $\pi^2/\widetilde{Ra} \le k_\perp^2 \le \widetilde{Ra}^{1/2}$ (Section 4, Eqs. (4.1)–(4.2)).
  - Exact rescaling equivalence `isINSENormalMode_iff_rescaled` between the complex-valued linearized $s = 0$ incompressible Navier–Stokes normal-mode system (`IsINSENormalMode`, Eqs. (2.2), (2.6)) and its rescaled form (`IsRescaledINSENormalMode`, Appendix Eqs. (A1)–(A4)) without pre-truncating horizontal thermal diffusion; rigorous derivation of the two-scale asymptotic hierarchy (`isAppendixAsymptoticHierarchy_of_rescaled`, `isAppendixAsymptoticHierarchy_of_iNSE`, Eqs. (A5)–(A11)); and end-to-end recovery of the Case (iii) and Case (iv) interior ODE systems and real parts (`appendix_recovers_case3_ode`, `appendix_recovers_case4_ode`, `appendix_recovers_case3_real_interior_ode`, `appendix_recovers_case4_real_interior_ode`, `appendix_vertical_velocity_const_on_Icc`), together with unconditional non-vacuity witnesses (`exists_appendix_case3_witness`, `exists_appendix_case4_witness` in `Papers/arxiv_2501_01543/AppendixWitnesses.lean`, with $\widehat{Ra}_0 = 1 \ne 0$ and everywhere-nonzero interior profiles on $(0, 1)$).

Numerical figures comparing the analytical asymptotic formulas against discretized incompressible Navier–Stokes eigenvalue computations (Figures 1–5) are empirical/numerical visualizations and are outside the scope of the analytical formalization.
