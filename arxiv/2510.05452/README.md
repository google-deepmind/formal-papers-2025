# Data-Driven Filtering of the Spherical Harmonics Method (`arXiv:2510.05452v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, rotational invariance theorems, spherical harmonic flux recurrences, dimensional reductions, finite-volume/Heun space-time discretization, and discretize-then-optimize sensitivity analysis from Benjamin Plumridge, Cory Hauck, and Steffen Schotthofer, *Data-Driven Filtering of the Spherical Harmonics Method* (`arXiv:2510.05452v1`, 2025-10-06).

## Formalization Notes

The notes below record five mathematical statement discrepancies identified in the compiled LaTeX source `NN_FPN.tex` of `arXiv:2510.05452v1` (*Data-Driven Filtering of the Spherical Harmonics Method*, Benjamin Plumridge, Cory Hauck, Steffen Schotthofer, 2025-10-06). Each discrepancy is witnessed by explicit compiling counterexamples on genuine carriers in [`Errata.lean`](Papers/arxiv_2510_05452/Errata.lean) under standard Lean axioms, and the corresponding amended identities are proved and used across [`Defs.lean`](Papers/arxiv_2510_05452/Defs.lean), [`FluxAndReductions.lean`](Papers/arxiv_2510_05452/FluxAndReductions.lean), [`DimensionalReductions.lean`](Papers/arxiv_2510_05452/DimensionalReductions.lean), and [`DiscretizationAndOptimization.lean`](Papers/arxiv_2510_05452/DiscretizationAndOptimization.lean).

### 1. Section 2.1, Eq. (3) (`NN_FPN.tex`, line 198): Inflow boundary sign

- **Printed statement**:
  $$\Gamma^{-} = \left\{(\bm{x}, \bm{\Omega}) \in \partial X \times \mathbb{S}^2 : \pm \mathbf{n}(\bm{x}) \cdot \bm{\Omega} \ge 0\right\},$$
  where $\mathbf{n}(\bm{x})$ is the outward unit normal to $X$ at $\bm{x} \in \partial X$.
- **Note**: With outward normal $\mathbf{n}(\bm{x})$, the inflow boundary consists of directions pointing into $X$, i.e., $\mathbf{n}(\bm{x}) \cdot \bm{\Omega} \le 0$. Including $\pm$ (under either positive sign, disjunction, or conjunction) and $\ge 0$ either admits strictly outward directions or excludes strict inflow directions.
- **Counterexample (`erratum_eq3_inflow_boundary_counterexample`)**: On the open unit ball $X = B(0, 1) \subset \mathbb{R}^3$ with $\mathbf{n}(\bm{x}) = \bm{x}$ at $\bm{x}_0 = \mathbf{e}_0 \in \partial X$, the outward direction $\bm{\Omega}_{\mathrm{out}} = \mathbf{e}_0$ satisfies $+\mathbf{n}(\bm{x}_0)\cdot\bm{\Omega}_{\mathrm{out}} = 1 > 0$ despite not pointing inward, whereas the strict inflow direction $\bm{\Omega}_{\mathrm{in}} = -\mathbf{e}_0$ satisfies $\mathbf{n}(\bm{x}_0)\cdot\bm{\Omega}_{\mathrm{in}} = -1 < 0$ yet violates both $+\mathbf{n}\cdot\bm{\Omega} \ge 0$ and the conjunction $+\mathbf{n}\cdot\bm{\Omega} \ge 0 \land -\mathbf{n}\cdot\bm{\Omega} \ge 0$.
- **Amended condition (`SatisfiesRTEIBVP` in `Defs.lean`)**: $\langle \mathbf{n}_{\mathrm{out}}(\bm{x}), \bm{\Omega} \rangle \le 0$.

### 2. Appendix A, Eq. (72) (`NN_FPN.tex`, lines 1655–1660): Complex spherical harmonic coordinate recursion

- **Printed statement**:
  $$\bm{\Omega} \overline{Y}_\ell^m = \frac{1}{2} i \begin{bmatrix} -c_{\ell-1}^{m-1} \overline{Y}_{\ell-1}^{m-1} + d_{\ell+1}^{m-1} \overline{Y}_{\ell+1}^{m-1} + e_{\ell-1}^{m+1} \overline{Y}_{\ell-1}^{m+1} - f_{\ell+1}^{m+1} \overline{Y}_{\ell+1}^{m+1} \\ i \left( c_{\ell-1}^{m-1} Y_{\ell-1}^{m-1} - d_{\ell+1}^{m-1} Y_{\ell+1}^{m-1} + e_{\ell-1}^{m+1} Y_{\ell-1}^{m+1} - f_{\ell+1}^{m+1} Y_{\ell+1}^{m+1} \right) \\ 2 \left( a_{\ell-1}^m \overline{Y}_{\ell-1}^m + r_{\ell+1}^m \overline{Y}_{\ell+1}^m \right) \end{bmatrix}.$$
- **Discrepancies**:
  1. An overall factor $i$ appears in $\frac{1}{2}i$ outside all three rows instead of only row 2 (creating a factor $i$ in row 1, $i \cdot i = -1$ in row 2, and $i$ in row 3).
  2. Row 2 omits the complex conjugation bars on $Y_{\ell \pm 1}^{m \pm 1}$.
  3. Row 3 prints $r_{\ell+1}^m$ (the real spherical harmonic) in place of the scalar coefficient $b_{\ell+1}^m$.
- **Counterexamples (`erratum_eq43_complex_row0_counterexample`, `erratum_eq43_complex_row1_counterexample`, `erratum_eq43_complex_row1_no_outer_i_counterexample`, `erratum_eq43_complex_row2_counterexample`, `erratum_eq43_complex_row2_r_coeff_counterexample`; Lean theorem names use the `eq43` suffix corresponding to sequential Eq. (72))**: Witnessed at strictly in-bounds modes $(\ell, m) = (2, 0)$ at $\mathbf{e}_0$ and $\mathbf{e}_1$, and $(\ell, m) = (1, 0)$ at $\mathbf{e}_2$, isolating both the overall factor $i$ and the row-specific conjugation and coefficient discrepancies.
- **Amended identities (`mul_star_sphereHarmonic3D_zero`, `mul_star_sphereHarmonic3D_one`, `mul_star_sphereHarmonic3D_two` in `FluxAndReductions.lean`)**:
  - Row 1 has prefactor $\frac{1}{2}$ (without $i$).
  - Row 2 has prefactor $\frac{i}{2}$ multiplying the linear combination of $\overline{Y}_{\ell \pm 1}^{m \pm 1}$.
  - Row 3 equals $a_{\ell-1}^m \overline{Y}_{\ell-1}^m + b_{\ell+1}^m \overline{Y}_{\ell+1}^m$ (proved directly under the Condon–Shortley sign convention of Eq. (5)).

### 3. Appendix A, Eq. (75) (`NN_FPN.tex`, lines 1671–1678 and 1681–1698): Real spherical harmonic coordinate recursion

- **Printed statement**:
  $$\bm{\Omega} R_\ell^m = \frac{1}{2}\mathrm{sgn}(m) \begin{bmatrix} (1 - \delta_{\ell, 1})(\tilde{c}_{\ell-1}^{|m|-1} R_{\ell-1}^{|m|-1} - \tilde{d}_{\ell-1}^{|m|-1} R_{\ell-1}^{|m|-1}) - \tilde{e}_{\ell-1}^{|m|+1} R_{\ell-1}^{|m|+1} + \tilde{f}_{\ell-1}^{|m|+1} R_{\ell-1}^{|m|+1} \\ (1 - \delta_{\ell, 1})(-\tilde{c}_{\ell-1}^{|m|-1} R_{\ell-1}^{-|m|-1} + \tilde{d}_{\ell-1}^{|m|-1} R_{\ell-1}^{-|m|-1}) - \tilde{e}_{\ell-1}^{|m|+1} R_{\ell-1}^{-|m|-1} + \tilde{f}_{\ell-1}^{|m|+1} R_{\ell-1}^{-|m|+1} \\ 2(\tilde{a}_{\ell-1}^m R_{\ell-1}^m + \tilde{b}_{\ell+1}^m R_{\ell+1}^m) \end{bmatrix}.$$
- **Discrepancies**:
  1. Rows 1 and 2 print $(1 - \delta_{\ell, 1})$ instead of $(1 - \delta_{m, -1})$ in row 1 and $(1 - \delta_{m, 1})$ in row 2.
  2. Rows 1 and 2 print degree $\ell - 1$ instead of $\ell + 1$ on $\tilde{d}, \tilde{f}$ and the corresponding $R$ terms, and use unsigned magnetic indices ($|m| - 1$ and $|m| + 1$ in row 1; $-|m| - 1$ on the first three terms and $-|m| + 1$ on the fourth term in row 2) instead of $m^{\pm} = m \pm \mathrm{sgn}(m)$ and $-m^{\pm}$.
  3. Row 2 carries outer $\frac{1}{2}\mathrm{sgn}(m)$ instead of $\frac{1}{2}(-1)^m$.
  4. Row 3 carries outer $\mathrm{sgn}(m)$ instead of $1$ (negating the result for $m < 0$) and uses undefined tilde notation $\tilde{a}_{\ell-1}^m, \tilde{b}_{\ell+1}^m$ in place of $a_{\ell-1}^m, b_{\ell+1}^m$.
- **Counterexamples (`erratum_eq46_real_row0_deg3_counterexample`, `erratum_eq46_real_row0_deg2_counterexample`, `erratum_eq46_real_row1_deg3_counterexample`, `erratum_eq46_real_row1_deg2_counterexample`, `erratum_eq46_real_row2_neg_m_counterexample`; Lean theorem names use the `eq46` suffix corresponding to sequential Eq. (75))**: Using the unguarded printed coefficient formulas (`rawTildeCoeffC`–`rawTildeCoeffF`, so e.g. $\tilde{f}_1^3 = f_1^3 = 2$ and all radicands are non-negative with positive denominators), rows 1 and 2 are refuted at the strictly all-in-bounds mode $(\ell, m) = (3, 1)$ at $\mathbf{e}_2$ (where every coefficient and neighbor harmonic lies inside $|q| \le 2$) and at $(\ell, m) = (2, 2)$ on $\mathbf{e}_0$ and $\mathbf{e}_1$ (where row 2 evaluates to $+\sqrt{3/(4\pi)} > 0 \ne -\sqrt{15/(16\pi)}$); row 3 is refuted at $(\ell, m) = (2, -1)$ at $\mathrm{colatSpherePoint}(\pi/4, \pi/2)$.
- **Amended identities (`mul_realSphereHarmonic_zero`, `mul_realSphereHarmonic_one`, `mul_realSphereHarmonic_two` in `FluxAndReductions.lean`)**: Derived directly from the Condon–Shortley complex harmonics of Eq. (5) and Eq. (6).

### 4. Appendix B.1, body footnote 4 (`NN_FPN.tex`, line 1710): Legendre $L^2([-1, 1])$ normalization

- **Printed statement**: The footnote at `NN_FPN.tex` line 1710 (4th body `\footnote`) states $\int_{-1}^1 |P_\ell(\mu)|^2 \, d\mu = \frac{2\ell + 1}{2}$.
- **Note**: The printed fraction is the reciprocal of $\int_{-1}^1 |P_\ell(\mu)|^2 \, d\mu = \frac{2}{2\ell + 1}$ (which is stated correctly in Section 2.2, line 227).
- **Counterexample (`erratum_footnote5_legendre_norm_counterexample`; Lean theorem name uses the `footnote5` suffix corresponding to body footnote 4)**: Proves $\int_{-1}^1 |P_\ell(\mu)|^2 \, d\mu = \frac{2}{2\ell + 1} \ne \frac{2\ell + 1}{2}$ for every $\ell \in \mathbb{N}$ (for instance, $2 \ne \frac{1}{2}$ at $\ell = 0$).
- **Amended normalization (`orthonormalLegendre` in `DimensionalReductions.lean`)**: $\tilde{P}_\ell(\mu) = \sqrt{(2\ell + 1)/2} \, P_\ell(\mu)$ satisfies $\int_{-1}^1 \tilde{P}_\ell(\mu)\tilde{P}_{\ell'}(\mu)\,d\mu = \delta_{\ell,\ell'}$.

### 5. Appendix B.3, Eq. (91c) (`NN_FPN.tex`, lines 1834–1839): Heun RK2 final convex combination

- **Printed statement**:
  $$\vec{\mathbf{v}}^{k+1} = \frac{1}{2}\left(\vec{\mathbf{v}}^{(1)} + \vec{\mathbf{v}}^{(2)}\right).$$
- **Note**: Explicit Heun's method (Shu–Osher RK2 representation) averages $\vec{\mathbf{v}}^k$ with $\vec{\mathbf{v}}^{(2)}$, not $\vec{\mathbf{v}}^{(1)}$ with $\vec{\mathbf{v}}^{(2)}$. Averaging $\vec{\mathbf{v}}^{(1)}$ and $\vec{\mathbf{v}}^{(2)}$ yields an extra $\frac{1}{2}\Delta t$ contribution even on linear constant-source integration $\partial_t \vec{\mathbf{v}} = \vec{\mathbf{s}}_0$.
- **Counterexamples (`erratum_eq55c_heun_general_counterexample`, `erratum_eq55c_heun_fv_counterexample`; Lean theorem names use the `eq55c` suffix corresponding to sequential Eq. (91c))**: Proves `printedHeunEq55cStep` returns $\vec{\mathbf{v}}_k + \frac{3}{2}\Delta t\,\vec{\mathbf{s}}_0 \ne \vec{\mathbf{v}}_k + \Delta t\,\vec{\mathbf{s}}_0 = \mathrm{heunFPNStep}$ for $L_{\mathrm{op}} = 0$, $\Delta t \ne 0$, $\vec{\mathbf{s}}_0 \ne 0$, and witnesses $3/2 \ne 1$ on a concrete $1 \times 1$ `fvHeunStepHarmonic` ($N = 0$, `constBiasFilter`) evaluation.
- **Amended update (`heunFPNStep` in `DiscretizationAndOptimization.lean`)**: $\frac{1}{2}(\vec{\mathbf{v}}^k + \vec{\mathbf{v}}^{(2)})$, proved equal to `heunStep` and `heunTableau.explicitStep` in `heunFPNStep_eq_heunStep` and `heunFPNStep_eq_heunTableau_explicitStep`.

## Source & Attribution

- **Title**: *Data-Driven Filtering of the Spherical Harmonics Method*
- **Author(s)**: Benjamin Plumridge, Cory Hauck, Steffen Schotthofer
- **Copyright**: Copyright © 2025 Benjamin Plumridge, Cory Hauck, Steffen Schotthofer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.05452 (`arXiv:2510.05452`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2510.05452v1` (compiled source `NN_FPN.tex`).
- **Coverage and non-mathematical boundary**: All mathematical definitions, equations, lemmas, propositions, theorems, and appendix reductions in Sections 2.1–2.3, Sections 3.0–3.3, Section 4 (validation metrics `relL2Error`, `filterErrorRatio`, constant baseline `constBiasFilter`, and neural architecture `singleHiddenReLUNet`), and Appendices A, B.1, B.2, and B.3 are formalized inside `namespace Papers.arxiv_2510_05452` on canonical `EuclideanSpace ℝ (Fin 3)`, `Metric.sphere`, `Matrix.orthogonalGroup`, `Lp`, `MvPolynomial.sphericalHarmonicSubmodule`, `SphericalHarmonic`, `Polynomial.legendre`, `minmod`, and `heunStep` carriers. Background citations on RTE semigroup existence and convergence rates, as well as the numerical PDE simulations, trained scalar weights, plots, and empirical error tables of Sections 4.1–4.2, lie outside theorem-proving scope. Five statement discrepancies identified in `arXiv:2510.05452v1` are amended in the main modules and refuted via explicit counterexamples in `Papers/arxiv-2510.05452/Errata.lean` (see `## Formalization Notes`).

## Module Map

| Module | Mathematical Contents |
|:--- |:--- |
| [`Papers/arxiv-2510.05452.lean`](Papers/arxiv_2510_05452/) | Top-level umbrella re-exporting all seven paper modules |
| [`Defs.lean`](Papers/arxiv_2510_05452/Defs.lean) | Phase space, $\mathrm{O}(3)$ actions, real spherical harmonics $r_\ell^m$, Funk–Hecke eigenfunctions, flux/scattering/filter matrices, feature matrix $\bm{\xi}$, preprocessor $\mathbf{P}$, and RTE / $P_N$ / $FP_N$ / data-driven $FP_N$ predicates |
| [`HarmonicRotation.lean`](Papers/arxiv_2510_05452/HarmonicRotation.lean) | Exponential filter `expFilter` of order $\alpha$, concentration conservation, strict scattering eigenvalue bounds $|g_\ell| < 1$, and harmonic rotation representations $\mathbf{Z}_O^\ell, \mathbf{Z}_O, \mathcal{W}_O$ |
| [`RotationalInvariance.lean`](Papers/arxiv_2510_05452/RotationalInvariance.lean) | $\mathrm{O}(3)$ rotational invariance of RTE, $P_N$, constant-$FP_N$, and data-driven $FP_N$; unconditional invariance of $\mathbf{P}$-preprocessed neural networks (`constBiasFilter`, `singleHiddenReLUNet`), isotropic sparsity, and $N = 1$ witnesses |
| [`FluxAndReductions.lean`](Papers/arxiv_2510_05452/FluxAndReductions.lean) | Associated Legendre three-term recurrences, repaired complex and real spherical harmonic coordinate recurrences, flux-matrix symmetry, and $|\ell - \ell'| = 1$ sparsity |
| [`DiscretizationAndOptimization.lean`](Papers/arxiv_2510_05452/DiscretizationAndOptimization.lean) | $L^2$ discrepancy and Fréchet derivative, empirical batch objective and SGD chain rule, error ratios, spectral $|\tilde{\mathbf{A}}^{(m)}|$, invertible cell reconstruction $\mathcal{E}$, 2D MUSCL `minmod` FV scheme, Heun RK2 step, and recursive parameter sensitivity |
| [`DimensionalReductions.lean`](Papers/arxiv_2510_05452/DimensionalReductions.lean) | 1D slab reduction (`orthonormalLegendre`, $m \ne 0$ vanishing, reduced PDEs) and 2D planar parity reduction ($n_2 = \frac{1}{2}(N+1)(N+2)$, polar reflection parity, reduced PDEs, `fvHeunStepPlanar`) |
| [`Errata.lean`](Papers/arxiv_2510_05452/Errata.lean) | Compiling counterexamples for the five source statement discrepancies in `arXiv:2510.05452v1` |

## Verification

```bash
lake build
```
