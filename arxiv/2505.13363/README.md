# Heterogeneous Diffusion in an Harmonic Potential: The Role of the Interpretation (`arXiv:2505.13363v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all mathematical definitions, analytical derivations, probability density
solutions, moment formulas, predictor–corrector numerical updates, and smooth diffusivity
regularizations in `arXiv:2505.13363v1`, verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

Source examined: Adrian Pacheco-Pozo, Igor M. Sokolov, Ralf Metzler, and Diego Krapf,
*"Heterogeneous diffusion in an harmonic potential: the role of the interpretation"*,
`arXiv:2505.13363v1` (`adrian_ou.tex`).

1. **Section 5, Eq. (28) (line 519)**: The constant-temperature
   Fokker–Planck equation prints
   $$\frac{\partial}{\partial t}p(x,t) = \frac{\partial}{\partial x}\left(\frac{kxD(x)}{k_B T}p(x,t) + D(x)\frac{\partial}{\partial x}\left[D^{1-\alpha}(x)p(x,t)\right]\right),$$
   with prefactor $D(x)$ instead of $D^\alpha(x)$ before $\partial_x[D^{1-\alpha}(x)p(x,t)]$.
   Compare Section 3, Eq. (9) (line 225) and Appendix A, Eq. (A.3)
   (line 706): for the Langevin equation Eq. (27) with multiplicative noise
   $\sqrt{2D(x)}\,\xi(t)$ under stochastic interpretation parameter $\alpha \in [0, 1]$, the
   diffusive term is $\partial_x\{D^\alpha(x)\partial_x[D^{1-\alpha}(x)p(x,t)]\}$. With prefactor
   $D(x)$, the stationary density $p_{\mathrm{st}}^{\mathrm{T}}(x) = \mathcal{M}D^{\alpha - 1}(x)\exp(-kx^2/(2k_B T))$
   derived immediately afterward in Eq. (29) (line 526) does
   not have zero flux when $\alpha \neq 1$ and $D(x) \neq 1$.
   - *Counterexample*: `Papers.arxiv_2505_13363.erratum_fp_case2_prefactor_counterexample`
     (`Papers/arxiv_2505_13363/ErrataCounterexamples.lean`) evaluates the printed expression at
     $D(x) = 2$ for $x \ge 0$ and $D(x) = 1$ for $x < 0$ with $k = 1, k_B T = 1, \alpha = 0,
     \mathcal{M} = 1$ at $x = 1$, obtaining nonzero flux, whereas
     `constTempFokkerPlanckFlux` (with prefactor $D^\alpha(x)$) vanishes identically by
     `constTempGeneralStationaryPdf_zero_flux` (`Papers/arxiv_2505_13363/ConstantTemperatureOU.lean`).

2. **Section 5, Eq. (33) (lines 581–602)**: Lines 581–595 state that the
   two-piece Gaussian distribution
   $$p^{\mathrm{T}}_{x_0=0}(x,t) = \begin{cases} \dfrac{2\eta(\alpha,t)}{\sqrt{2\pi D^*\tau^* S_-(t)}}\exp\!\left[-\dfrac{x^2}{2D^*\tau^* S_-(t)}\right], & x < 0, \\[8pt] \dfrac{2[1-\eta(\alpha,t)]}{\sqrt{2\pi D^*\tau^* S_+(t)}}\exp\!\left[-\dfrac{x^2}{2D^*\tau^* S_+(t)}\right], & x \ge 0, \end{cases}$$
   with $\eta(\alpha, t) = \{1 + (D_- / D_+)^{1-\alpha}[S_-(t)/S_+(t)]^{-1/2}\}^{-1}$ and
   $S_\pm(t) = 1 - \exp(-2D_\pm t / D^*\tau^*)$, solves the constant-temperature Fokker–Planck
   equation Eq. (28) for a piecewise-constant diffusion coefficient starting at $x_0 = 0$. On each
   open half-line $x < 0$ and $x > 0$, the normalized Gaussian factor solves the homogeneous
   Ornstein–Uhlenbeck Fokker–Planck equation with constant relaxation time $\tau_\pm = D^*\tau^* / D_\pm$,
   so differentiating the product with the time-dependent prefactor $\eta(\alpha, t)$ (or
   $1 - \eta(\alpha, t)$) leaves an uncompensated source term $(\dot{\eta}(\alpha, t)/\eta(\alpha, t))p^{\mathrm{T}}_{x_0=0}(x,t)$
   on $x < 0$ and $-(\dot{\eta}(\alpha, t)/[1 - \eta(\alpha, t)])p^{\mathrm{T}}_{x_0=0}(x,t)$ on
   $x > 0$. Moreover, $p^{\mathrm{T}}_{x_0=0}(x,t)$ satisfies the interface jump condition
   (Eq. (A.15)), unit normalization, short-time limit $\eta(\alpha, 0^+) = \beta(\alpha)$, and
   exact long-time convergence $t \to \infty$ to the stationary solution Eq. (30), making it an
   accurate analytical two-piece Gaussian approximation rather than an exact PDE solution when
   $D_- \neq D_+$.
   - *Counterexample and exact residual*:
     `Papers.arxiv_2505_13363.constTempTimePdf_fokkerPlanck_residual_neg` and
     `constTempTimePdf_fokkerPlanck_residual_pos`
     (`Papers/arxiv_2505_13363/ConstantTemperatureOU.lean`) establish the exact PDE residual
     identities on $x < 0$ and $x > 0$; `deriv_constTempTimeWeight_ne_zero` and
     `erratum_constTempTimePdf_pde_counterexample`
     (`Papers/arxiv_2505_13363/ErrataCounterexamples.lean`) prove $\dot{\eta}(\alpha, t) \neq 0$
     whenever $0 < D_- \neq D_+ > 0$ and $t > 0$ and exhibit nonzero PDE residuals at $x = \pm 1$
     for the Figure 6 benchmark parameters ($D_- = 2, D_+ = 1, D^*\tau^* = 100, t = 100$).

3. **Appendix A(i) (line 782)**: In evaluating the constant-$\tau$ two-piece Gaussian PDF Eq. (20)
   at $x = 0_+$, the right-hand limit is printed as
   $$p(0_+, t) = \frac{2[1 - \beta(\alpha)]}{\sqrt{2\pi D_- \tau S(t)}}$$
   with $D_-$ instead of $D_+$ under the square root. Substituting $D_+$ (as defined on $x \ge 0$
   in Eq. (20)) into the interface jump condition $D_+^{1-\alpha} p(0_+, t) = D_-^{1-\alpha} p(0_-, t)$
   (Eq. (A.9)) yields Eq. (A.12), $\beta(\alpha) = [1 + (D_- / D_+)^{1/2 - \alpha}]^{-1}$.
   - *Counterexample and repair*: `Papers.arxiv_2505_13363.erratum_appendixA_pos_limit_counterexample`
     (`Papers/arxiv_2505_13363/ErrataCounterexamples.lean`) verifies at the Figure 1 benchmark
     parameters ($D_- = 2, D_+ = 1, \alpha = 0, \tau = 25, t = 25$) that the printed denominator
     violates the jump condition, while `piecewiseTimePdf_interface_jump`
     (`Papers/arxiv_2505_13363/PiecewiseConstantOU.lean`) proves the jump identity with $D_+$.

4. **Appendix A(ii) (lines 792 and 796)**: In evaluating the constant-temperature PDF Eq. (33) at
   $x = 0_\pm$, the numerators print the time-independent constant-$\tau$ weight $\beta(\alpha)$
   and $1 - \beta(\alpha)$ instead of the time-dependent weight $\eta(\alpha, t)$ and
   $1 - \eta(\alpha, t)$ from Eq. (33), before solving for $\eta(\alpha, t)$ in Eq. (A.15)
   (line 800).
   - *Counterexample and repair*:
     `Papers.arxiv_2505_13363.erratum_appendixA_const_temp_weight_counterexample`
     (`Papers/arxiv_2505_13363/ErrataCounterexamples.lean`) verifies at the Figure 6 benchmark
     parameters ($D_- = 2, D_+ = 1, \alpha = 0, D^*\tau^* = 100, t = 100$) that $\beta(\alpha)$
     violates the interface jump condition, while `constTempTimePdf_interface_jump`
     (`Papers/arxiv_2505_13363/ConstantTemperatureOU.lean`) proves the jump identity with
     $\eta(\alpha, t)$.

## Source & Attribution

- **Title**: *Heterogeneous diffusion in an harmonic potential: the role of the interpretation*
- **Author(s)**: Adrian Pacheco-Pozo, Igor M. Sokolov, Ralf Metzler, Diego Krapf
- **Copyright**: Copyright © 2025 Adrian Pacheco-Pozo, Igor M. Sokolov, Ralf Metzler, Diego Krapf (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.13363 (`arXiv:2505.13363v1`); arXiv cond-mat.stat-mech (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Carriers**: Gaussian kernels, cumulative distribution functions, and pathwise Ornstein–Uhlenbeck
  processes are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
  (`ProbabilityTheory.gaussianPDFReal`, `ProbabilityTheory.gaussianReal`, `TauCeti.Probability`,
  `ProbabilityTheory.ornsteinUhlenbeckPathwise`, `ProbabilityTheory.IsBrownianReal`, and Bochner /
  interval integrals over `MeasureTheory.volume`).
- **Simulation plots**: Empirical Monte Carlo trajectory histograms plotted in Figures 1–7 are
  numerical illustrations of the analytical formulas formalized here; the underlying discrete-time
  generalised Heun predictor–corrector scheme and $n$-step trajectory map (Appendix B) as well as
  the smooth logistic diffusivity regularization (Appendix C) are formalized in
  `AlgorithmAndRegularization.lean`.
- **Formalization notes**: Four formalization notes in `arXiv:2505.13363v1` (three typographic substitutions in Eq. (28)
  and Appendix A(i)–(ii), plus the nonzero Fokker–Planck PDE residual of the constant-temperature
  two-piece Gaussian ansatz Eq. (33) when $D_- \neq D_+$) are documented in `## Formalization Notes` and
  accompanied by compiling counterexamples in `ErrataCounterexamples.lean`.

## Module Map

| Module | Source Section | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv-2505.13363.lean` | Umbrella | Re-exports all eight modules in `namespace Papers.arxiv_2505_13363`. |
| `Papers/arxiv-2505.13363/HomogeneousOU.lean` | Section 2 (Eqs. (1)–(8)) | Homogeneous OU relaxation scale $S(t)$, Gaussian propagator $p(x,t \mid x_0,0)$, Fokker–Planck PDE, covariance and MSD, Einstein–Smoluchowski relation, pathwise Wiener-integral OU theorems, and half-line Gaussian moment lemmas. |
| `Papers/arxiv-2505.13363/GeneralHeterogeneousOU.lean` | Section 3 (Eqs. (9)–(15)) & Appendix A | $\alpha$-interpreted Fokker–Planck flux $\mathcal{J}(x,t)$ and operator, noise-induced drift $(1-\alpha)D'(x)$ and effective potential $V_{\mathrm{eff}}(x)$, general zero-flux stationary density $p_{\mathrm{st}}(x)$, integral mean-value theorem, and sharp-interface jump condition $D_+^{1-\alpha} p(0_+, t) = D_-^{1-\alpha} p(0_-, t)$. |
| `Papers/arxiv-2505.13363/PiecewiseConstantOU.lean` | Section 4 (Eqs. (16)–(20), (23)) & Appendix A(i) | Piecewise-constant diffusivity $D(x)$, interface weight $\beta(\alpha)$, two-piece Gaussian stationary and time-dependent PDFs, Fokker–Planck PDE on $x < 0$ and $x > 0$, interface jump condition, long-time and zero-potential limits, and off-origin short-time Gaussian density. |
| `Papers/arxiv-2505.13363/PiecewiseConstantMoments.lean` | Sections 4.1–4.2 (Eqs. (21)–(22)) | Negative half-line probability $\int_{-\infty}^0 p_{x_0=0}(x,t)\,dx = \beta(\alpha)$, unit normalization, exact time-dependent mean $\mu(\alpha)\sqrt{\tau S(t)}$ and MSD $\sigma^2(\alpha)\tau S(t)$, and long-time limits. |
| `Papers/arxiv-2505.13363/ConstantTemperatureOU.lean` | Section 5 (Eqs. (26)–(33)) & Appendix A(ii) | Position-dependent correlation time $\tau(x) = k_B T / (k D(x))$, general and piecewise-constant stationary densities, Boltzmann Gaussian collapse at $\alpha = 1$, time-dependent two-piece Gaussian PDF $p^{\mathrm{T}}_{x_0=0}(x,t)$ and weight $\eta(\alpha, t)$, short- and long-time limits, and exact Fokker–Planck PDE residual on $x < 0$ and $x > 0$. |
| `Papers/arxiv-2505.13363/ConstantTemperatureMoments.lean` | Section 5 & Appendix D (Eqs. (D.1)–(D.2)) | Negative half-line probability $\eta(\alpha, t)$, unit normalization, exact first and second moments $\langle x(t) \rangle$ and $\langle x^2(t) \rangle$, Hänggi–Klimontovich simplification, and long-time limits. |
| `Papers/arxiv-2505.13363/AlgorithmAndRegularization.lean` | Appendices B & C | Euler predictor, standard Heun, generalised $\alpha$-Heun, and Hänggi–Klimontovich one-step updates and $n$-step trajectories; logistic regularization $\mathcal{U}(x)$ and smooth diffusivity $D(x)$, sharp-interface convergence $k \to \infty$, and global continuity of regularized stationary densities. |
| `Papers/arxiv-2505.13363/ErrataCounterexamples.lean` | Section 5 & Appendix A | Non-vanishing derivative $\dot{\eta}(\alpha, t) \neq 0$ for $D_- \neq D_+$ and concrete counterexamples for all four formalization notes recorded in `## Formalization Notes`. |
