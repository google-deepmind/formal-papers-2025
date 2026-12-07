# Analysis and Simulation of Plasmons in Graphene with Time- and Space-dependent Drude Weight

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fadil Santosa and Tong Shi, *Analysis and Simulation of Plasmons in Graphene with Time- and Space-dependent Drude Weight*, `arXiv:2506.11390v1` (2025). All theorems in this formalization are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Local Truncation Error Order of the Light-Cone Quadrature (Section 4.3, p. 17, l. 981)

- **Source location**: `paper2.tex`, Section 4.3 (*Consistency*), Equation `\label{consis error}`, p. 17, lines 964–983.
- **Compiled statement**: For a smooth solution $v(x, t)$ and uniform mesh step $\Delta t = \Delta x$, the paper asserts that the composite trapezoidal approximation $F_{l, k}$ of $\Phi[v](x_l, t_k)$ incurs a quadrature error of $O(\Delta x^2 + \Delta t^2)$ and concludes in Equation (4.19) (`l. 981`) that the local truncation error satisfies
  $$\mathcal{E}(x_l, t_k) = O(\Delta t^2) + O(\Delta x^2).$$
- **Note**: On each time slice $t' = k'\Delta t$ ($1 \le k' \le k - 1$), the inner spatial integral
  $$\frac{1}{t'^2}\int_{-t'}^{t'} (t'^2 - x'^2)^{1/2} v_{xx}(x_l - x', t_k - t')\,\mathrm{d}x' = \int_{-1}^{1} (1 - s^2)^{1/2} v_{xx}(x_l - t' s, t_k - t')\,\mathrm{d}s$$
  is approximated by the composite trapezoidal rule with $2k'$ subintervals of width $1/k'$. Because the semicircle weight $s \mapsto (1 - s^2)^{1/2}$ has an infinite derivative at the endpoints $s = \pm 1$ (it is Hölder-$1/2$ rather than $C^2$ up to the boundary), the composite trapezoidal rule on $[-1, 1]$ with $2k'$ panels has a leading endpoint-singularity error of order $k'^{-3/2}$ rather than $k'^{-2}$ whenever $v_{xx}(x_l \mp t', t_k - t') \ne 0$. Summing over $k' = 1, \dots, k - 1$ with outer step $\Delta t = \Delta x$ yields
  $$\Delta x \sum_{k'=1}^{k-1} \Theta(k'^{-3/2}) = \Theta(\Delta x),$$
  so the local truncation error is sharp $O(\Delta t + \Delta x)$ rather than $O(\Delta t^2) + O(\Delta x^2)$. Notably, this agrees with the empirical convergence order $r_i \approx 1$ reported numerically by the authors in Section 4.4 (`p. 18, l. 1026`).
- **Counterexample & adjusted formulation in Lean**:
  - **Counterexample** (`Papers.arxiv_2506_11390.bgBenchmark_truncationError_lowerBound` in `Papers/arxiv_2506_11390/TruncationCounterexample.lean`): Using the Section 4.4 lossless constant-Drude-weight benchmark solution ($\tau = \infty$, $D(x, t) \equiv D_0 = 0.675$, $\xi_0 = 4$, $\omega_0 = \mathrm{undampedOmega0}\;1\;1\;D_0\;\xi_0$, $v(x, t) = \int_0^t 2\cos(\xi_0 x - \omega_0 \tau')\,\mathrm{d}\tau'$), we prove that for every $k \ge 2$ and every mesh step $h = \Delta x = \Delta t > 0$ with $T = k h \le 1/16$,
    $$\frac{1}{10}\, T\, h \le |\mathcal{E}(0, k h)|,$$
    ruling out an $O(h^2)$ bound as $h \to 0$ at fixed $T = k h > 0$.
  - **Adjusted formulation** (`Papers.arxiv_2506_11390.exists_truncationError_firstOrder_bound` in `Papers/arxiv_2506_11390/FiniteDifference.lean`): Under $C^4$ regularity of $v$ and boundedness of $D$, we prove the sharp first-order bound $|\mathcal{E}(x_l, t_k)| \le C(\Delta t + \Delta x)$ uniformly on $[-A, A] \times [0, T]$ with $\Delta t = \Delta x$.

## Source & Attribution

- **Title**: *Analysis and Simulation of Plasmons in Graphene with Time- and Space-dependent Drude Weight*
- **Author(s)**: Fadil Santosa, Tong Shi
- **Copyright**: Copyright © 2025 Fadil Santosa, Tong Shi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.11390 (`arXiv:2506.11390v1`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the analytical derivations, partial integro-differential equation (PIDE) reduction, numerical discretization, consistency analysis, convergence metrics, and wavy Drude parameter regimes of `arXiv:2506.11390v1`:

1. **Conductive-Sheet Maxwell–Drude Model & Energy Balance (Section 2.1)**:
   - 2D transverse magnetic (TM) Maxwell equations away from $y = 0$, interface jump conditions $\llbracket H_z \rrbracket_{y=0} = j(x,t)$ and $\llbracket E_x \rrbracket_{y=0} = 0$, continuity of $\partial_y H_z$ across $y = 0$, and Drude's law $\partial_t j = -j/\tau + D(x,t) E_x(x,0,t)$.
   - Bulk electromagnetic energy plus graphene sheet energy $\mathcal{E}(t)$, exact energy balance identity, conservation when $D = D(x)$ and $\tau = \infty$, dissipation when $\tau < \infty$, and a Gaussian-localized non-vacuity witness.
2. **Constant-Drude Background Plasmon & Dispersion Asymptotics (Section 2.2)**:
   - Exact modal plasmon solution $(E_{x0}, E_{y0}, H_{z0}, j_0)$, bulk dispersion relation $\gamma_0^2 = \mu\varepsilon s_0^2 + \xi_0^2$, modal Drude condition, and quartic dispersion equation for $s_0$.
   - Complete undamped ($\tau = \infty$) root classification (conjugate imaginary plasmon frequencies vs. unphysical real roots with $\mathrm{Re}\,\gamma_0 < 0$), numerical enclosure $1.1376 < \omega_0 < 1.1377$ for $\mu = \varepsilon = 1$, $D_0 = 0.675$, $\xi_0 = 4$, and large-$\xi_0$ asymptotic expansion $s_0 = i\sqrt{\xi_0 D_0/(2\varepsilon)} + \frac{1}{2\tau} + O(\xi_0^{-1/2})$ proved via Banach contraction.
3. **Laplace–Fourier Reduction & Sheet Current-Density PIDE (Section 3)**:
   - Laplace–Fourier Helmholtz elimination, vertical Green's function integration by parts at $y = 0$, Bessel kernel $k_1(c, \xi, t)$ and its Laplace transform $\mathcal{L}_t\{k_1\}(s) = \gamma(\xi, s)/(c s) - 1/c$, modal initial-condition partial fractions, and Lerch Laplace uniqueness.
   - Backwards light-cone integral operator $\Phi_c[g]$, exact inverse spatial Fourier transform converting $k_1(c, \xi, \cdot) *_t \widetilde{j}(\xi, \cdot)$ into $-\frac{1}{\pi}\Phi_c[v]$, the governing PIDE for $v(x, t) = \int_0^t j(x, \tau')\,\mathrm{d}\tau'$, constant-Drude exact solutions, and spatial-Fourier spectral convolution identities.
4. **Nondimensionalization, Finite-Difference Scheme, Consistency & Convergence (Section 4)**:
   - Exact dimensionless rescaling equivalence ($\mu = \varepsilon = c = \eta = 1$).
   - Padded trapezoidal computational grid $l \in [-(M_1+N)+k, M_1+N-k]$, causal closure, explicit central-difference time-marching update, ghost-layer initialization for $v_{l,1}$, and composite trapezoidal light-cone quadrature $F_{l,k}$.
   - Sharp first-order $O(\Delta t + \Delta x)$ consistency bound (`exists_truncationError_firstOrder_bound`) together with an explicit lossless constant-Drude benchmark counterexample (`bgBenchmark_truncationError_lowerBound`, see `## Formalization Notes`) showing why the endpoint singularity of $(t'^2 - x'^2)^{1/2}$ prevents $O(\Delta t^2) + O(\Delta x^2)$ truncation error, matching the Section 4.4 discrete trapezoidal $L^2(-A, A)$ convergence-order recovery.
5. **Wavy Drude Weight Regimes (Section 5)**:
   - Positivity and reciprocal time derivative for $D(x, t) = D_0 + \alpha\cos(\xi_1 x - \omega_1 t)$ with $|\alpha| < D_0$, copropagating ($\xi_1 = \xi_0, \omega_1 = \omega_0$), counterpropagating ($\xi_1 = \xi_0, \omega_1 = -\omega_0$), and parametric amplification frequency $\omega_1 = \sqrt{D_0(\xi_0 + \xi_1)/(2\varepsilon)} - \omega_0$.

Numerical simulation plots in Figures 2, 5, 6, 7, and 8 depict empirical solver outputs and are outside formal theorem scope; all governing equations, discretization formulas, parameter choices, and analytical properties are formalized.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2506_11390.lean` | Top-level umbrella module exporting all project files |
| `Papers/arxiv_2506_11390/MaxwellSheet.lean` | TM Maxwell equations, jump conditions, Drude's law, energy balance & conservation (Section 2.1) |
| `Papers/arxiv_2506_11390/BackgroundPlasmon.lean` | Constant-Drude background mode, dispersion quartic, root classification & asymptotics (Section 2.2) |
| `Papers/arxiv_2506_11390/BesselKernel.lean` | Causal convolution, spatial Fourier transform, $\gamma(\xi, s)$, and Bessel kernel $k_1$ (Section 3.1) |
| `Papers/arxiv_2506_11390/LightConeOperator.lean` | Backwards light-cone operator $\Phi_c[g]$, domain of dependence, and Bessel–Fourier integrals (Section 3.2) |
| `Papers/arxiv_2506_11390/LightConeInversion.lean` | Inverse spatial Fourier transform of $k_1(c, \xi, \cdot) *_t \widetilde{j}(\xi, \cdot)$ (Section 3.2) |
| `Papers/arxiv_2506_11390/TransformReduction.lean` | Laplace–Fourier Helmholtz reduction and vertical Green's function formulas (Section 3.1) |
| `Papers/arxiv_2506_11390/CurrentDensityPIDE.lean` | Sheet PIDE, end-to-end Maxwell-to-PIDE reduction, and constant-Drude benchmark (Section 3.1–3.2) |
| `Papers/arxiv_2506_11390/WavyDrudeRegimes.lean` | Spectral convolution, nondimensionalization equivalence, and wavy Drude regimes (Sections 3.1, 4.0, 5) |
| `Papers/arxiv_2506_11390/FiniteDifferenceScheme.lean` | Padded trapezoidal grid, explicit scheme, ghost layer, and light-cone quadrature (Section 4.1–4.2) |
| `Papers/arxiv_2506_11390/FiniteDifferenceTaylor.lean` | Truncation error splitting, Taylor bounds, $v_{xx}$ replacement, and semicircle quadrature upper bounds (Section 4.3) |
| `Papers/arxiv_2506_11390/TruncationConsistency.lean` | Light-cone quadrature bound and oscillatory semicircle slice lower bound (Section 4.3) |
| `Papers/arxiv_2506_11390/TruncationCounterexample.lean` | Lossless constant-Drude benchmark counterexample proving $\Omega(T h)$ truncation error (Section 4.3) |
| `Papers/arxiv_2506_11390/FiniteDifference.lean` | Sharp $O(\Delta t + \Delta x)$ consistency theorem and discrete $L^2(-A, A)$ convergence metrics (Sections 4.3–4.4) |
