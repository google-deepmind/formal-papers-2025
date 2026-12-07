# Separation of the Initial Conditions in the Inverse Problem for 1D Non-Linear Tsunami Wave Run-Up Theory (`arXiv:2502.07793`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Alexei Rybkin, Oleksandr Bobrovnikov, Noah Palmer, Daniel Abramowicz, and Efim Pelinovsky**, *Separation of the initial conditions in the inverse problem for 1D non-linear tsunami wave run-up theory* (`arXiv:2502.07793`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, zero `megatheorem` dependencies, and zero open-conjecture hypotheses.

## Formalization Notes

Source: Alexei Rybkin, Oleksandr Bobrovnikov, Noah Palmer, Daniel Abramowicz, and Efim Pelinovsky, *Separation of the initial conditions in the inverse problem for 1D non-linear tsunami wave run-up theory*, `arXiv:2502.07793v2` (`file_v6.tex`).

### 1. Missing Matrix Inverse in the Iterated Data-Projection Formula (Equation (6))

- **Location in compiled source**: Section 3, Equation (6) (`file_v6.tex` lines 170–210 of `arXiv:2502.07793`).
- **Printed statement**: Along the hodograph initial curve $\tau = \gamma(\sigma) = -\varphi_{\mathrm{phys}}(\sigma)$, the $n$-th order data projection onto $\tau = 0$ is written as
  $$
  \begin{pmatrix} \varphi_n(\sigma) \\ \psi_n(\sigma) \end{pmatrix}
  = \begin{pmatrix} \varphi_{\mathrm{phys}}(\sigma) \\ \psi_{\mathrm{phys}}(\sigma) \end{pmatrix}
  + \sum_{k=1}^n \frac{\varphi_{\mathrm{phys}}^k(\sigma)}{k!} \,[D \Delta]^k
  \begin{pmatrix} \varphi_{\mathrm{phys}}(\sigma) \\ \psi_{\mathrm{phys}}(\sigma) \end{pmatrix},
  $$
  where
  $$
  D = \begin{pmatrix} 1 & \varphi_{\mathrm{phys}}'(\sigma) \\ \frac{m\sigma}{m+1}\varphi_{\mathrm{phys}}'(\sigma) & 1 \end{pmatrix}, \qquad
  \Delta = -\begin{pmatrix} 0 & 1 \\ \frac{m\sigma}{m+1} & 0 \end{pmatrix}\partial_\sigma - \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}.
  $$
- **Note**: Differentiating $(\varphi_{\mathrm{phys}}(\sigma), \psi_{\mathrm{phys}}(\sigma)) = (\varphi(\sigma, -\varphi_{\mathrm{phys}}(\sigma)), \psi(\sigma, -\varphi_{\mathrm{phys}}(\sigma)))$ with respect to $\sigma$ and substituting the linear hyperbolic hodograph system (Equation (5)) yields the linear system
  $$
  D \begin{pmatrix} \partial_\tau \varphi \\ \partial_\tau \psi \end{pmatrix}\Big|_{\tau = \gamma(\sigma)}
  = \Delta \begin{pmatrix} \varphi_{\mathrm{phys}} \\ \psi_{\mathrm{phys}} \end{pmatrix}.
  $$
  Solving for the normal $\tau$-derivatives at $\tau = \gamma(\sigma)$ requires multiplying on the left by $D^{-1}$ rather than $D$ at each order, giving $[D^{-1}\Delta]^k$ (as in the cited forward-projection paper of Rybkin, Nicolsky, Pelinovsky, and Buckel, 2021). Because $\gamma(\sigma) = -\varphi_{\mathrm{phys}}(\sigma)$, the Taylor expansion of $(\varphi(\sigma, \tau), \psi(\sigma, \tau))$ centered at $\tau = \gamma(\sigma)$ and evaluated at $\tau = 0$ has increment $0 - \gamma(\sigma) = \varphi_{\mathrm{phys}}(\sigma)$ and $k$-th coefficient $\frac{1}{k!}[D^{-1}\Delta]^k(\varphi_{\mathrm{phys}}, \psi_{\mathrm{phys}})$. Notice that Equation (6) is included in Section 3 solely to illustrate the complexity of forward data projection; none of the paper's main shoreline separation or inverse-problem formulas (Propositions 1 and 2, Equations (15)–(16)) depend on it.
- **Counterexample on genuine carriers**: `Papers.arxiv_2502_07793.erratum_dataProjNthPrinted_counterexample` (`Papers/arxiv_2502_07793/DataProjection.lean`) constructs the explicit smooth polynomial hodograph solution for $m = 1$,
  $$
  \varphi(\sigma, \tau) = \frac{1}{4}\left(\sigma - \frac{1}{2}\right) + \frac{3}{16}\tau^2, \qquad
  \psi(\sigma, \tau) = -\frac{3}{8}\sigma\tau + \frac{1}{8}\tau - \frac{1}{16}\tau^3,
  $$
  along $\gamma(\sigma) = \frac{8}{3}\bigl(\sqrt{1 - \frac{3}{16}(\sigma - \frac{1}{2})} - 1\bigr)$ on $\sigma \in (0, 1)$, verifying all standing model assumptions ($m > 0$, $C^\infty$ regularity, exact satisfaction of the hodograph hyperbolic system, strictly positive forward and inverse Carrier–Greenspan Jacobians, local $C^\infty$ invertibility onto a positive-depth physical solution of the 1D non-linear shallow water equations on an open neighborhood of $(1/2, 0)$, and non-zero initial velocity $\varphi_{\mathrm{phys}}(\sigma) \neq 0$ for $\sigma \neq 1/2$). Since $(\varphi, \psi)$ has $\tau$-degree $3$, Taylor's theorem shows that the repaired projection should equal $(\varphi(\sigma, 0), \psi(\sigma, 0))$ identically on $(0, 1)$ for every $n \ge 3$; however, the printed operator `dataProjNthPrinted` (`[D \Delta]^k`) gives $\partial_\sigma(\varphi_n(\sigma))\big|_{\sigma = 1/2} = \frac{31}{128} \neq \frac{1}{4} = \partial_\sigma\varphi(1/2, 0)$ for every $n \ge 1$, so `dataProjNthPrinted` fails to recover $(\varphi(\sigma, 0), \psi(\sigma, 0))$ at points of $(0, 1)$ with $\varphi_{\mathrm{phys}}(\sigma) \neq 0$ for every truncation order $n \ge 1$.
- **Formalized statement**: `Papers.arxiv_2502_07793.dataProjIter` and `Papers.arxiv_2502_07793.dataProjNth` (`Papers/arxiv_2502_07793/DataProjection.lean`) replace $D\Delta$ by $D^{-1}\Delta$, prove the determinant identity $(1 + \partial_\tau \varphi)^2 \det D = \det \frac{\partial(x, t)}{\partial(\sigma, \tau)}$ (`one_add_deriv_tau_sq_mul_det_dataProjMatrix_eq_cgtInverseJacobian`), prove the exact jet identity $[D^{-1}\Delta]^k(\varphi_{\mathrm{phys}}, \psi_{\mathrm{phys}}) = (\partial_\tau^k \varphi, \partial_\tau^k \psi)\big|_{\tau = \gamma(\sigma)}$ (`dataProjIter_eq_iteratedDeriv_tau`), establish agreement with the degree-$n$ Taylor polynomial at $\tau = 0$ together with a Lagrange remainder bound (`dataProjNth_eq_taylor_sum`, `abs_sub_dataProjNth_le`), and verify exact recovery for all $n \ge 3$ on the cubic counterexample above.

## Source & Attribution

- **Title**: *Separation of the initial conditions in the inverse problem for 1D non-linear tsunami wave run-up theory*
- **Author(s)**: Alexei Rybkin, Oleksandr Bobrovnikov, Noah Palmer, Daniel Abramowicz, Efim Pelinovsky
- **Copyright**: Copyright © 2025 Alexei Rybkin, Oleksandr Bobrovnikov, Noah Palmer, Daniel Abramowicz, Efim Pelinovsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.07793 (`arXiv:2502.07793v2`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, derivations, propositions, inverse-recovery formulas, analytical benchmark profiles, and non-breaking wave witnesses from Sections 2–7 of `arXiv:2502.07793v2` (`file_v6.tex`) are formalized inside `namespace Papers.arxiv_2502_07793` under standard Lean axioms:

1. **Parabolic-bay shallow water model & Carrier–Greenspan transformation (Sections 2, 3 & 6)**:
   - Parabolic-bay bathymetry $z(x, y) = -x + |y|^m$, unperturbed depth $h(x) = x$, total water depth $H(x, t) = x + \eta(x, t)$, and exact dimensional-to-dimensionless equivalence (Equations (1)–(3)).
   - Forward and inverse Carrier–Greenspan hodograph transformations (Equation (4)), equivalence between the 1D non-linear Saint-Venant shallow water equations and the linear hyperbolic hodograph system (Equation (5)), reduction to the second-order hodograph wave equation (Equation (9)), and forward/inverse Jacobian invertibility formulas (Section 6, Equation (20)).
2. **Hodograph data projections (Section 3, Equations (6)–(8))**:
   - Exact normal $\tau$-jet recursion $[D^{-1}\Delta]^k(\varphi_{\mathrm{phys}}, \psi_{\mathrm{phys}}) = (\partial_\tau^k \varphi, \partial_\tau^k \psi)|_{\tau = \gamma(\sigma)}$ along $\gamma(\sigma) = -\varphi(\sigma, \gamma(\sigma))$, determinant linkage $(1 + \partial_\tau \varphi)^2 \det D = \det \frac{\partial(x, t)}{\partial(\sigma, \tau)}$, Taylor polynomial identity with Lagrange remainder bound, and a smooth $m = 1$ shallow-water counterexample documenting the missing matrix inverse in the printed expression $[D\Delta]^k$ (see `## Formalization Notes`).
3. **Fourier–Bessel forward solution & shoreline limits (Sections 3 & 4)**:
   - Pointwise 1D unitary Hankel and scale-$2$ `Real.besselJ` Hankel inversion together with the Sonine–Poisson–Abel cosine projection-slice recovery theorem in `PaperLib.Analysis.Fourier.BesselHankel.Inversion`.
   - Forward Fourier–Bessel representations `psiForward` (Equation (10)) and `phiForward` (Equation (11)), initial-line $\tau = 0$ recovery, joint $C^1$/$C^2$ regularity, satisfaction of the linear hyperbolic hodograph system and wave equation on $(0, \infty) \times \mathbb{R}$, uniform global $L^\infty$ field and derivative bounds, and shoreline $\sigma \to 0^+$ limits `psiShoreForward` (Equation (12)) and `phiShoreForward` (Equation (14)).
4. **Shoreline kinematics, Proposition 1 & Proposition 2 (Sections 3, 4 & 6)**:
   - Shoreline Carrier–Greenspan run-up equations (Equation (13)), Proposition 1 ($\varphi(0, \tau) = -\partial_\tau \psi(0, \tau)$, Equation (15)) proved in PDE, run-up, and Fourier–Bessel shoreline forms, bidirectional global real-analytic inversion between non-breaking shoreline run-up $R(t)$ and $(\psi(0, \tau), \varphi(0, \tau))$, real-analyticity of finite Gaussian-pulse sums (Section 6, Equation (21)), and even/odd temporal separation (Equation (16), Proposition 2) isolating initial pressure in $[\psi(0, \tau)]_{\mathrm{even}}$ and initial velocity in $[\psi(0, \tau)]_{\mathrm{odd}}$.
5. **Exact solution of the tsunami inverse problem & analytical benchmarks (Sections 5, 6 & 7)**:
   - Step (1): exact Abel–cosine recovery of $\widehat{\psi}_{\mathrm{proj}}(\lambda)$, $\widehat{\varphi}_{\mathrm{proj}}(\lambda)$, $\psi_{\mathrm{proj}}(\sigma)$, and $\varphi_{\mathrm{proj}}(\sigma)$ from $R(t)$ via Equations (17) and (18), including proof that forward propagation of the recovered $\tau = 0$ data reproduces $R(t)$ identically.
   - Step (2): curve-residual objective $|\tau + \varphi(\sigma, \tau)|$, global existence/uniqueness and real-analyticity of $\gamma(\sigma) = -\varphi(\sigma, \gamma(\sigma))$, exact recovery of $(x, \eta_0(x), u_0(x))$ on the physical initial domain from $R(t)$ alone without Taylor projection truncation (Equation (19)), and a joint non-vacuity witness constructing a globally non-breaking $C^1$ Gaussian shallow-water tsunami wave with $\eta_0 \neq 0$, $u_0 \neq 0$, and globally real-analytic run-up $R(t)$.
   - Analytical properties of the Section 7 verification profiles (Gaussian pulse, soliton wave, and sign-changing N-wave, Equation (22), with shoreward Riemann-invariant velocity, Equation (23)). Empirical quadrature error plots (`Figures 2–4`) and asymptotic FFT/FHT runtime remarks in Section 7 are outside theorem scope.

## Module Map

- [`Papers/arxiv_2502_07793.lean`](Papers/arxiv_2502_07793/) — top-level umbrella re-exporting all modules of the formalization.
- [`Papers/arxiv_2502_07793/Model.lean`](Papers/arxiv_2502_07793/Model.lean) — parabolic-bay bathymetry, 1D Saint-Venant shallow water equations, dimensional scaling, Carrier–Greenspan transformation, linear hyperbolic hodograph system, hodograph wave equation, and Jacobians.
- [`Papers/arxiv_2502_07793/DataProjection.lean`](Papers/arxiv_2502_07793/DataProjection.lean) — hodograph data-projection operator $[D^{-1}\Delta]^k$, determinant identity, Taylor jet recursion and remainder bound, and smooth $m = 1$ counterexample for printed $[D\Delta]^k$.
- [`Papers/arxiv_2502_07793/ShorelineKinematics.lean`](Papers/arxiv_2502_07793/ShorelineKinematics.lean) — shoreline run-up kinematics (Equation (13)), Proposition 1 in PDE and run-up forms, bidirectional real-analytic shoreline inversion, Gaussian-pulse analyticity, physical initial-condition recovery along $\gamma(\sigma) = -\varphi(\sigma, \gamma(\sigma))$, and Section 7 benchmark wave profiles.
- [`Papers/arxiv_2502_07793/BesselKernelCalculus.lean`](Papers/arxiv_2502_07793/BesselKernelCalculus.lean) — spatial Bessel kernel identities, uniform kernel bounds, and parametric $C^1$/$C^2$ differentiation of trigonometric–Bessel spectral integrals.
- [`Papers/arxiv_2502_07793/FourierBessel.lean`](Papers/arxiv_2502_07793/FourierBessel.lean) — quadratic-variable profiles, `s = r^2` Hankel bridges, forward representations `psiForward` (Equation (10)) and `phiForward` (Equation (11)), and $\tau = 0$ recovery.
- [`Papers/arxiv_2502_07793/HodographPDE.lean`](Papers/arxiv_2502_07793/HodographPDE.lean) — joint $C^1$/$C^2$ regularity, satisfaction of the linear hyperbolic hodograph system and second-order wave equation, and uniform $L^\infty$ field bounds for `(psiForward, phiForward)`.
- [`Papers/arxiv_2502_07793/ShorelineSeparation.lean`](Papers/arxiv_2502_07793/ShorelineSeparation.lean) — shoreline $\sigma \to 0^+$ limits (Equations (12) and (14)), Fourier–Bessel proof of Proposition 1 (Equation (15)), and even/odd separation (Equation (16)).
- [`Papers/arxiv_2502_07793/GaussianSpectralProfile.lean`](Papers/arxiv_2502_07793/GaussianSpectralProfile.lean) — uniform partial-derivative bounds on $(0, \infty) \times \mathbb{R}$, closed-form Gaussian Bessel–Hankel transforms, arbitrary-moment integrability, and global real-analyticity of Gaussian shoreline integrals.
- [`Papers/arxiv_2502_07793/GaussianWaveWitness.lean`](Papers/arxiv_2502_07793/GaussianWaveWitness.lean) — global non-breaking Carrier–Greenspan inversion on $(0, \infty) \times \mathbb{R}$ and classical $C^1$ Gaussian shallow-water tsunami wave witness with $\eta_0 \neq 0$ and $u_0 \neq 0$.
- [`Papers/arxiv_2502_07793/InverseProblem.lean`](Papers/arxiv_2502_07793/InverseProblem.lean) — Proposition 2, Abel–cosine hodograph recovery (Equations (17) and (18)), full end-to-end exact tsunami inverse recovery from $R(t)$ alone, and joint real-analytic non-breaking tsunami inverse witness.
- [`PaperLib/Analysis/Fourier/BesselHankel/Inversion.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Fourier/BesselHankel/Inversion.lean) — paper-independent pointwise 1D Hankel inversion, scale-$2$ `Real.besselJ` Hankel transform inversion, and Sonine–Poisson–Abel cosine projection-slice recovery.
