# Structure and Asymptotic Preserving Deep Neural Surrogates for Uncertainty Quantification in Multiscale Kinetic Equations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the mathematical definitions, variance-reduction estimators, kinetic conservation and entropy dissipation theorems, structure- and asymptotic-preserving neural network (SAPNN) formulations, and benchmark initial distributions from Wei Chen, Giacomo Dimarco, and Lorenzo Pareschi, *Structure and asymptotic preserving deep neural surrogates for uncertainty quantification in multiscale kinetic equations* (`arXiv:2506.10636v2`).

## Formalization Notes

Formalization notes on minor mathematical discrepancies and simplifications observed relative to `ex_article.tex` (Wei Chen, Giacomo Dimarco, Lorenzo Pareschi, *Structure and asymptotic preserving deep neural surrogates for uncertainty quantification in multiscale kinetic equations*, `arXiv:2506.10636v2`).

### 1. Mixed-Norm Jensen Inequality Direction at $p = 1$ (`ex_article.tex`, Section 2, line 198)

- **Source statement**: After defining the two mixed norms
  $$\|Z\|_{L^p_s(\mathbb{R}^{d_x}\times\mathbb{R}^{d_v}; L^2(\Omega))} = \|\mathbb{E}[Z^2]^{1/2}\|_{L^p_s(\mathbb{R}^{d_x}\times\mathbb{R}^{d_v})}, \qquad \|Z\|_{L^2(\Omega; L^p_s(\mathbb{R}^{d_x}\times\mathbb{R}^{d_v}))} = \mathbb{E}\!\left[\|Z\|_{L^p_s(\mathbb{R}^{d_x}\times\mathbb{R}^{d_v})}^2\right]^{1/2}$$
  (`ex_article.tex`, eqs. `eq1` and `eq2`, lines 189 and 194), line 198 states
  $$\|Z\|_{L^p_s(\mathbb{R}^{d_x}\times\mathbb{R}^{d_v}; L^2(\Omega))} \le \|Z\|_{L^2(\Omega; L^p_s(\mathbb{R}^{d_x}\times\mathbb{R}^{d_v}))}$$
  and line 200 applies this to $p = 1$.
- **Discrepancy & repair**: At $p = 2$ the two norms coincide by Tonelli/Fubini's theorem (`mixedPhaseStochL2Norm_eq_mixedStochL2PhaseLpNorm_two`). For $p = 1$, Minkowski's integral inequality (equivalently, Jensen's inequality applied to the convex square map $u \mapsto u^2$) gives the **reverse** inequality:
  $$\|Z\|_{L^2(\Omega; L^1_s(\mathbb{R}^{d_x}\times\mathbb{R}^{d_v}))} \le \|Z\|_{L^1_s(\mathbb{R}^{d_x}\times\mathbb{R}^{d_v}; L^2(\Omega))}$$
  (`Papers.arxiv_2506_10636.mixedStochL2PhaseL1Norm_le_mixedPhaseStochL2Norm` in `Papers/arxiv_2506_10636/MixedNorms.lean`). The direction written on line 198 holds for $p \ge 2$, not $p = 1$.
- **Formal counterexample**: `Papers.arxiv_2506_10636.mixedNorm_paper_direction_counterexample_p1` (`Papers/arxiv_2506_10636/MixedNorms.lean`) constructs an explicit integrable field $Z(\omega, y) = \mathbf{1}_{\{\omega = y\}}$ on the two-point phase space `Bool` with counting measure and unit weight $w \equiv 1$ and symmetric Bernoulli probability measure on `Bool`, showing
  $$\|Z\|_{L^1_w; L^2(\Omega)} = \sqrt{2} > 1 = \|Z\|_{L^2(\Omega; L^1_w)}.$$

### 2. Omitted Square Root Inside the Weighted $L^1_2$ Norm in $\sigma^2_{f^{\tilde{\Gamma}}}$ and $\tau^2_{f^{\tilde{\Gamma}}}$ (`ex_article.tex`, Section 3.2, line 493)

- **Source statement**: In the multiple-control-variate mixed-norm error bound on lines 491–493,
  $$\|\mathbb{E}[f^n] - E^{\tilde{\Gamma}}_{K,L}[f^n]\|_{L^1_2(\mathbb{R}^{d_x}\times\mathbb{R}^{d_v}; L^2(\Omega))} \le C\left(\sigma_{f^{\tilde{\Gamma}}} K^{-1/2} + \tau_{f^{\tilde{\Gamma}}} L^{-1/2} + \Delta x^p + \Delta v^q\right),$$
  line 493 writes
  $$\sigma^2_{f^{\tilde{\Gamma}}} = \left\Vert \left(1 - \sum_{k=1}^I \rho_{f^{\mathrm{HF}}, g_k}^2\right)\mathrm{Var}(f^{\mathrm{HF}}) \right\Vert_{L^1_2(\mathbb{R}^{d_x}\times\mathbb{R}^{d_v})}, \qquad \tau^2_{f^{\tilde{\lambda}}} = \left\Vert \sum_{k=1}^I \rho_{f^{\mathrm{HF}}, g_k}^2 \mathrm{Var}(f^{\mathrm{HF}}) \right\Vert_{L^1_2(\mathbb{R}^{d_x}\times\mathbb{R}^{d_v})}.$$
- **Discrepancy & repair**: Comparing with the single-control-variate formula on line 355, where $\sigma_{f^{\tilde{\lambda}}} = \Vert (1 - \tilde{\rho}^2)^{1/2} \mathrm{Var}(f^{\mathrm{HF}})^{1/2} \Vert_{L^1_2}$ has the square root **inside** the $L^1_2$ norm, taking the $L^1_2$ norm of the pointwise standard deviation $\sqrt{V(y)}$ yields $\Vert \sqrt{V} \Vert_{L^1_2}^2$, whereas line 493 omits the square root inside $\Vert \cdot \Vert_{L^1_2}$ (and writes the subscript $\tau^2_{f^{\tilde{\lambda}}}$ instead of $\tau^2_{f^{\tilde{\Gamma}}}$). Because the polynomial weight $w(v) = (1 + \lVert v \rVert)^2$ has infinite Lebesgue integral on $\mathbb{R}^{d_x} \times \mathbb{R}^{d_v}$, $\Vert \sqrt{V} \Vert_{L^1_2}^2$ is not bounded by $\Vert V \Vert_{L^1_2}$ on unbounded phase space; on any domain with integrable weight $w \in L^1(\nu)$, Cauchy–Schwarz gives $\Vert \sqrt{V} \Vert_{L^1_w} \le \sqrt{\int w \, d\nu}\,\sqrt{\Vert V \Vert_{L^1_w}}$ (`Papers.arxiv_2506_10636.detWeightedLpNorm_sqrt_le_sqrt_mul_sqrt` in `Papers/arxiv_2506_10636/OrthogonalControlVariates.lean`). We formalize the sharp mixed-norm bound unconditionally in terms of the pointwise square-root $L^1_w$ norms for arbitrary weights (`Papers.arxiv_2506_10636.mmscvFiniteEstimator_mixedNorm_error`) as well as its specialization to the optimal orthogonal coefficients $\tilde{\Gamma}$ (`Papers.arxiv_2506_10636.mmscvFiniteEstimator_optimal_mixedNorm_error`).

### 3. Omitted Maxwellian Factor $M$ Under the Non-Homogeneous Exponential Map $f = \exp(g)$ (`ex_article.tex`, Section 4.2.2, lines 855, 858, and 877)

- **Source statement**: In Section 4.2.2, line 855 introduces the simplified transformation $f = \exp(g)$ for the non-homogeneous BGK equation $\partial_t f + v \cdot \nabla_x f = \frac{\mu}{\varepsilon}(M - f)$, and lines 858 and 877 write the transformed equation and kinetic residual $\mathcal{L}^\varepsilon_{r1}(\theta)$ as
  $$\partial_t g + v \cdot \nabla_x g = \frac{\mu}{\varepsilon}(\exp(-g) - 1).$$
- **Discrepancy & repair**: Substituting $f = \exp(g)$ into $\partial_t f + v \cdot \nabla_x f = \frac{\mu}{\varepsilon}(M - f)$ gives
  $$\exp(g)(\partial_t g + v \cdot \nabla_x g) = \frac{\mu}{\varepsilon}(M - \exp(g)),$$
  so dividing by $\exp(g) > 0$ produces
  $$\partial_t g + v \cdot \nabla_x g = \frac{\mu}{\varepsilon}(M\exp(-g) - 1)$$
  (`Papers.arxiv_2506_10636.nonhom_bgk_exp_iff` in `Papers/arxiv_2506_10636/StructureAsymptoticNN.lean`). The factor $M$ cancels only in the homogeneous reparametrization $f = M \exp(g)$ of Section 4.2.1 (`hasDerivAt_sapnnDensity_bgk_iff`), or when $M \equiv 1$. We propagate this corrected Maxwellian factor $M$ into `sapnnNonhomKineticResidualLoss`, `sapnnNonhomTotalLoss`, `sapnnNonhomAsymptoticLoss`, `tendsto_sapnnNonhomTotalLoss_ap`, and `sapnnNonhomAsymptoticLoss_equilibrium_eq`, so the $\varepsilon \to 0$ equilibrium relaxation penalty vanishes at $\exp(g^{NN}_\theta) = M$ ($f^{NN}_\theta = M$) rather than $f = 1$.
- **Formal counterexample**: `Papers.arxiv_2506_10636.nonhom_bgk_paper_rhs_counterexample` (`Papers/arxiv_2506_10636/StructureAsymptoticNN.lean`) proves that for every $M \ne 1$, $g \in \mathbb{R}$, $\mu > 0$, and $\varepsilon > 0$,
  $$\frac{\mu}{\varepsilon}(\exp(-g) - 1) \ne \frac{\mu}{\varepsilon}(M\exp(-g) - 1).$$

## Source & Attribution

- **Title**: *Structure and asymptotic preserving deep neural surrogates for uncertainty quantification in multiscale kinetic equations*
- **Author(s)**: Wei Chen, Giacomo Dimarco, Lorenzo Pareschi
- **Copyright**: Copyright © 2025 Wei Chen, Giacomo Dimarco, Lorenzo Pareschi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.10636 (`arXiv:2506.10636v2`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized mathematical content (Sections 1–5)**:
  - **Kinetic models, macroscopic moments, conservation & H-theorem (Section 1)**: BGK relaxation operator $Q_{\mathrm{BGK}}(f) = \mu(M[f] - f)$, Boltzmann collision operator $Q(f,f)$, macroscopic density/momentum/bulk velocity/energy/temperature/pressure/fluxes, exact 0th–3rd Gaussian velocity moments of the local Maxwellian $M[\rho, u, T]$, collision-invariant conservation of mass, momentum, and energy, general moment conservation PDEs, compressible Euler limit at local equilibrium, and Boltzmann entropy dissipation $\partial_t H(f) \le 0$ for spatially homogeneous BGK and Boltzmann evolutions.
  - **Mixed stochastic-phase norms & standard Monte Carlo (Section 2)**: Weighted $L^p_s$ functionals, mixed norms $L^p_s(\mathbb{R}^{d_x}\times\mathbb{R}^{d_v}; L^2(\Omega))$ and $L^2(\Omega; L^p_s(\mathbb{R}^{d_x}\times\mathbb{R}^{d_v}))$, coincidence at $p = 2$, sharp Minkowski/Jensen inequality at $p = 1$, and standard Monte Carlo unbiasedness, $O(L^{-1})$ variance decay, strong-law almost-sure convergence, and mixed-norm error bounds.
  - **Single, multiple & orthogonal multiscale control variates (Section 3)**: Two-level MSCV estimators $E^\lambda_{K,L}[f]$ and $E^\lambda_K[f]$, unbiasedness, $L^2$/almost-sure consistency, global variance minimization at $\tilde{\lambda} = \mathrm{Cov}(f^{\mathrm{HF}}, f^{\mathrm{LF}})/\mathrm{Var}(f^{\mathrm{LF}})$, correlation reduction $(1 - \tilde{\rho}^2)\mathrm{Var}(f^{\mathrm{HF}})$, $\varepsilon \to 0$ limit ($\tilde{\lambda} \to 1$, $\tilde{\rho} \to 1$), finite-sample optimal $\lambda_* = \frac{L}{K+L}\tilde{\lambda}$, multiple MSCV optimal weight vector $\tilde{\Lambda} = C^{-1}b$, span-zero-variance property, homogeneous $I = 2$ initial/equilibrium specialization ($t = 0$ and $t \to \infty$ limits), Gram–Schmidt orthogonalized control variates $g^{\mathrm{LF}_i}$, Bessel correlation bound $\sum_{k=1}^I \rho^2_{f^{\mathrm{HF}}, g_k} \le 1$, and finite-sample mixed-norm error bounds (both general and specialized to optimal orthogonal coefficients $\tilde{\Gamma}$).
  - **Deep neural surrogates & SAPNNs (Section 4)**: Multi-layer feed-forward network evaluation and continuity, composite PINN empirical/PDE/boundary risk, homogeneous exponential reparametrization $f = M \exp(g)$ with strict positivity, mutual inversion, ODE equivalence $\partial_t f = (\mu/\varepsilon)(M - f) \iff \partial_t g = (\mu/\varepsilon)(\exp(-g) - 1)$, vanishing log-correction limit $g \to 0$, 4-term homogeneous SAPNN loss with discrete quadrature weights $\omega^*_l$ and parametric $(g_0, t)$ architecture, non-homogeneous logarithmic BGK equivalence, softplus positivity $\log(1 + \exp(x)) > 0$, 5-term non-homogeneous SAPNN loss with quadrature weights $\omega^*_l$ and repaired Maxwellian relaxation factor $M$, and asymptotic-preserving $\varepsilon \to 0$ convergence $\mathcal{L}^\varepsilon(\theta) \to \mathcal{L}^0(\theta)$ with equilibrium reduction to the Euler conservation loss.
  - **Benchmark quadrature, entropic calibration & initial conditions (Section 5)**: Composite Gauss–Lobatto reference expectation $\mathbb{E}_{GL}[f]$, entropic calibration cost $\mathcal{J}(\mu) = \lvert H(f_B) - H(f_{\mathrm{Bolt}})\rvert$, and the four uncertain initial distributions (two-bumps relaxation, Sod shock tube, Lax Riemann problem, and double rarefaction) with strict positivity and exact velocity mass integrals.
- **Numerical simulation boundary**: Empirical SGD/Adam training trajectories, neural-network runtime benchmarks, and numerical PDE solver plots in Section 5 are computational experiments rather than mathematical theorem statements and are not part of the formalized theorems.

## Module Map

- `Papers/arxiv_2506_10636/MixedNorms.lean`: Polynomial weights, local Maxwellian and BGK collision operator, Boltzmann entropy functional, deterministic weighted $L^p$ functionals, mixed stochastic-phase norms, $p = 1$ Minkowski/Jensen inequality and counterexample, and standard Monte Carlo estimator properties (Sections 1–2).
- `Papers/arxiv_2506_10636/SingleControlVariate.lean`: Two-level multiscale control variate (MSCV) estimators, unbiasedness, $L^2$/almost-sure consistency, variance quadratic, optimal $\tilde{\lambda}$, correlation reduction, $\varepsilon \to 0$ fluid limits, and finite-sample optimal $\lambda_*$ (Section 3.1).
- `Papers/arxiv_2506_10636/MultiControlVariate.lean`: Single-CV mixed-norm error bounds and multi-control variate (MMSCV) estimators, symmetric positive-semidefinite covariance matrix $C$, optimal $\tilde{\Lambda} = C^{-1}b$, variance minimization, and zero variance in the control-variate span (Sections 3.1–3.2).
- `Papers/arxiv_2506_10636/OrthogonalControlVariates.lean`: Homogeneous $I = 2$ control variate specialization ($t = 0$ exactness and $t \to \infty$ convergence to $\mathbb{E}[M]$), Gram–Schmidt orthogonalized control variates, Bessel correlation inequality, finite-sample mixed-norm error bounds (general and optimal $\tilde{\Gamma}$), and weighted Cauchy–Schwarz bound (Section 3.2).
- `Papers/arxiv_2506_10636/MaxwellianMoments.lean`: Macroscopic velocity moments ($\rho, \rho u, u, E, T, p$), momentum/energy fluxes, kinetic-thermal energy decomposition, and exact 0th–3rd Gaussian velocity moment integrals of `bgkLocalMaxwellian` (Section 1).
- `Papers/arxiv_2506_10636/KineticConservation.lean`: Collision-invariant conservation of mass, momentum, and energy for both BGK and Boltzmann operators, homogeneous BGK invariant moments, general moment PDE conservation laws, compressible Euler limit at local equilibrium, and Boltzmann $H$-theorem entropy dissipation for homogeneous BGK and Boltzmann flows (Section 1).
- `Papers/arxiv_2506_10636/StructureAsymptoticNN.lean`: Feed-forward neural networks and PINN composite loss, homogeneous and non-homogeneous SAPNN exponential reparametrizations, PDE/ODE equivalences, softplus positivity, multi-term SAPNN losses with general quadrature weights and repaired non-homogeneous Maxwellian relaxation factor, asymptotic-preserving $\varepsilon \to 0$ limit to Euler loss, Gauss–Lobatto reference expectation, entropic calibration cost, and the four Section 5 initial distributions (Sections 4–5).

## Building & Verification

```bash
lake build
for mod in MixedNorms SingleControlVariate MultiControlVariate OrthogonalControlVariates \
           MaxwellianMoments KineticConservation StructureAsymptoticNN; do
  lake exe axioms --module "Papers.arxiv_2506_10636.$mod"
done
```
