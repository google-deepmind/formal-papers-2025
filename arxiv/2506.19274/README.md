# Stabilizing PDE–ML Coupled Systems (`arXiv:2506.19274`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical derivations, operator identities, reduced-order
models, and viscous Burgers spectral reductions in Saad Qadeer, Panos Stinis, and Hui Wan,
*Stabilizing PDE–ML coupled systems* (`arXiv:2506.19274`, submitted `2025-10-23`), proved under
standard Lean axioms.

## Source & Attribution

- **Title**: *Stabilizing PDE--ML coupled systems*
- **Author(s)**: Saad Qadeer, Panos Stinis, Hui Wan
- **Copyright**: Copyright © 2025 Saad Qadeer, Panos Stinis, Hui Wan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.19274 (`arXiv:2506.19274v3`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Covers all mathematical definitions, derivations, operator and
  integral identities, quadrature formulas, reduced-order models, and viscous Burgers spectral
  decompositions in Sections 2–4 (`VBSurrogate_arxiv.tex`),
  together with rigorous statement-discrepancy analyses and concrete counterexamples documented in
  [Formalization Notes](#formalization-notes).
- **Computational boundaries**: Neural-network training experiments, RK2/RK4 time-stepping runs,
  and empirical error plots (Figures 1–6) are numerical experiments and are not formalized as
  theorems; the mathematical property underlying Figure 6 (`\label{MKCorr}`, best $L^2$
  approximation by the orthogonal projection $\mathcal{P}_M$ onto resolved Fourier modes) is
  formalized in [`StabilizedBurgers.lean`](Papers/arxiv_2506_19274/StabilizedBurgers.lean).

## Module Map

| Module | Source Section | Mathematical Content |
| :--- | :--- | :--- |
| [`Papers/arxiv_2506_19274.lean`](Papers/arxiv_2506_19274/) | All | Root module re-exporting all eight formalization modules |
| [`StabilizedBurgers.lean`](Papers/arxiv_2506_19274/StabilizedBurgers.lean) | Section 2, Fig. 6 | $2\pi$-periodic Fourier coefficients, trigonometric initial profiles, complex/real low-pass filters $\mathcal{P}_M$, Hilbert-space $L^2(\mathbb{T}_{2\pi})$ orthogonal projection optimality, divergence-form Burgers/ML surrogate operators, Galerkin energy dissipation, and $u_0(z) = \sin z$ benchmark |
| [`MoriZwanzig.lean`](Papers/arxiv_2506_19274/MoriZwanzig.lean) | Section 3 | Liouville differential operator, Zwanzig projections $P, Q$, smooth ODE flows, Liouville–Koopman commutativity ($e^{t\mathcal{L}}\mathcal{L} = \mathcal{L}e^{t\mathcal{L}}$), orthogonal dynamics PDE, Dyson's identity, Mori–Zwanzig equations, 2D nonlinear benchmark, and generator discrepancy counterexamples |
| [`HermiteMemory.lean`](Papers/arxiv_2506_19274/HermiteMemory.lean) | Section 3, Section 4 counts | Gaussian–Dirac Mori–Zwanzig product measure and inner product, rescaled multivariate probabilists' Hermite basis, probabilist Gauss–Hermite quadrature (exact up to degree $2N_q - 1$) and $N_q^{N_{\mathrm{rom}}}$ tensor grids, Volterra memory-kernel system, global existence/uniqueness on $[0, T]$, and trapezoidal linear systems |
| [`MoriZwanzigROM.lean`](Papers/arxiv_2506_19274/MoriZwanzigROM.lean) | Sections 3–4 | Closed-loop Mori–Zwanzig Volterra memory-kernel bridge, reduced-order integro-differential models, Hermite Liouville/Koopman formulas for the 2D benchmark, non-vacuous damped coupled oscillator benchmark, and split $2M$-mode coordinate and Liouville chain-rule identities |
| [`ViscousBurgersModes.lean`](Papers/arxiv_2506_19274/ViscousBurgersModes.lean) | Section 4 | Infinite-mode Fourier viscous Burgers ODEs, real/imaginary decomposition, reality parity preservation, zero-mode stationarity, $2\pi$-periodic Cole--Hopf classical Burgers witness, and Galilean zero-mean reduction |
| [`ViscousBurgersTrunc.lean`](Papers/arxiv_2506_19274/ViscousBurgersTrunc.lean) | Sections 2, 4 | Finite $N$-mode ($1 \le M < N$) Burgers truncation, Markovian projection `\eqref{VBMarkODEs}`, and Section 2 Galerkin equivalence with `\eqref{MLSurrLP}` |
| [`ViscousBurgersNoise.lean`](Papers/arxiv_2506_19274/ViscousBurgersNoise.lean) | Section 4 | Initial orthogonal noise, spectral/physical-space Liouville noise forcing formulas `\eqref{VBf1term}`--`\eqref{VBf2term}` under `+ \nu u_{zz}`, Koopman evolution, and $2/3$-rule bandlimited dealiasing non-vacuity witnesses |
| [`ViscousBurgersROM.lean`](Papers/arxiv_2506_19274/ViscousBurgersROM.lean) | Section 4 | Erratum 3 sign-discrepancy counterexamples (`\eqref{VBf1term}`--`\eqref{VBf2term}`), coupled $2M$-mode Mori--Zwanzig ROM assembly (`\eqref{VBROMs}`), and Section 4 parameter instantiations ($M = 3, \nu = 0.1, \sigma_k = e^{-k}, N_q = 4$) |

## Formalization Notes

All references below are to the compiled source
`VBSurrogate_arxiv.tex` (`arXiv:2506.19274`, dated `2025-10-23`).

### 1. Orthogonal Dynamics ODE (`\eqref{ODEqns}`) vs. Liouville–Zwanzig Evolution (`\eqref{MZform1}`)

- **Location**: Section 3, lines 214–223 (`\eqref{ODEqns}`, `\eqref{MZform1}`).
- **Discrepancy**: Defining $\boldsymbol{\eta}(t; x)$ as the flow of the finite-dimensional ODE
  $\eta'_l(t) = \overline{R}_l(\boldsymbol{\eta})$, $\boldsymbol{\eta}(0) = x$, evolves
  observables under the first-order vector field $\sum_{j=1}^N \overline{R}_j(x)\,\partial_{x_j}$,
  whereas the orthogonal dynamics semigroup $e^{s Q \mathcal{L}}$ is generated by $Q \mathcal{L}$
  (applying $\mathcal{L}$ first and then projecting via $Q = I - P$). Consequently, the
  identification $e^{s Q \mathcal{L}} Q \mathcal{L} x_k = \overline{R}_k(\boldsymbol{\eta}(s; x))$
  holds on the resolved slice $x = (\widehat{x}, 0)$ (where both sides vanish identically) and
  globally for continuous linear vector fields, but does not hold in general for nonlinear vector
  fields.
- **Formalization & Counterexamples** ([`MoriZwanzig.lean`](Papers/arxiv_2506_19274/MoriZwanzig.lean)):
  - **Positive regimes**: Proved identically on $x = (\widehat{x}, 0)$
    (`hasDerivAt_const_resolved_orthoField`, `orthoField_const_resolved_eq_zero`) and globally for
    any continuous linear vector field (`linear_orthoField_flow_isOrthogonalDynamicsSol`).
  - **Repair**: Formalized Dyson's identity (`dyson_identity`), the Mori–Zwanzig identity
    (`mori_zwanzig_identity`), the projected Mori–Zwanzig equation (`projected_mori_zwanzig_identity`),
    and the projected operator identity (`zwanzigP_liouvilleOp_orthogonal_eq`) using classical $C^1$
    solutions $A_k(t, x)$ of the orthogonal dynamics PDE $\partial_t A_k = Q \mathcal{L} A_k$
    (`IsOrthogonalDynamicsSol`).
  - **Counterexamples**: On the paper's two-dimensional nonlinear benchmark (`\eqref{NLexample}`,
    `nlExampleField`), the $t = 0$ time derivatives $(Q \mathcal{L} Q \mathcal{L} x_1)(1, 1)$ and
    $(\mathcal{L}_{\overline{R}} \overline{R}_1)(1, 1)$ differ by $-8$
    (`nlExample_generator_discrepancy_eq`, `nlExample_generator_discrepancy_ne`). On the smooth
    bilinear system $R(x_1, x_2) = (x_1(1 + x_2), 0)$ (`bilinearCounterexampleField`),
    `bilinearOrthogonalSol` satisfies `mori_zwanzig_identity` identically
    (`bilinear_mori_zwanzig_holds_for_orthogonalSol`), whereas substituting the flow
    `bilinearOrthoFlow` of `\eqref{ODEqns}` into `\eqref{MZform1}` at $t = 1$, $x = (1, 1)$ yields
    $e^2 + e \ne 2 e^2$ (`bilinear_mori_zwanzig_fails_for_orthoFlow`).

### 2. Prefactor and State-Argument Notation in `\eqref{LiovH_j}`

- **Location**: Section 4, line 436 (`\eqref{LiovH_j}`).
- **Discrepancy**: In `\eqref{VBROMs}` (lines 424–425), $h_j(\widehat{x}, \widehat{y})$ denotes the
  rescaled Hermite basis function evaluated directly at the physical resolved coordinates
  $(\widehat{x}, \widehat{y})$ (with standard deviations $\sigma_k$ already built into the
  arguments $\widehat{x}_k / \sigma_k$). Differentiating $h_j(\widehat{x}, \widehat{y})$ with
  respect to the physical coordinates gives
  $(\mathcal{L} h_j)(\vec{x}, \vec{y}) = \sum_{k=1}^M (\partial_{x_k} h_j)(\widehat{x}, \widehat{y})\,
  T_k(\vec{x}, \vec{y}) + \sum_{l=1}^M (\partial_{y_l} h_j)(\widehat{x}, \widehat{y})\,
  S_l(\vec{x}, \vec{y})$ without additional $1 / \sigma_k$ prefactors; the $1 / \sigma_k$ factors
  appear instead when differentiating the standardized Hermite polynomial $H_{\mathrm{std}}$ at
  $(\widehat{x}/\sigma, \widehat{y}/\sigma)$ (as in `\eqref{NLExg}`). In addition,
  $\mathcal{L} h_j$ depends on the full state $(\vec{x}, \vec{y})$ through $T_k(\vec{x}, \vec{y})$
  and $S_l(\vec{x}, \vec{y})$, rather than only on $(\widehat{x}, \widehat{y})$.
- **Formalization & Counterexamples** ([`MoriZwanzigROM.lean`](Papers/arxiv_2506_19274/MoriZwanzigROM.lean),
  [`ViscousBurgersROM.lean`](Papers/arxiv_2506_19274/ViscousBurgersROM.lean)):
  - Proved both the exact physical-coordinate chain rule (`liouvilleOp_splitMode_comp`) and the
    standardized-coordinate chain rule with $1 / \sigma_k$ factors
    (`liouvilleOp_splitMode_standardized`, `liouvilleOp_splitMode_standardized_at_scaled`).
  - Proved that multiplying the physical partial derivative by an additional $1 / \sigma_k$
    produces a distinct value whenever $\sigma_k \ne 0$, $|\sigma_k| \ne 1$, and
    $T_k(\vec{x}, \vec{y}) \ne 0$ (`liouvilleOp_splitMode_extra_inv_sigma_ne`), and instantiated
    this disequality on the Section 4 viscous Burgers system with $M = 3$, $\sigma_k = e^{-k}$
    ($1 \le k \le 3$, `vbBenchSigma k = Real.exp (-(k.1 + 1))`), and $\nu = 0.1$
    (`vbBench_liouvilleOp_extra_inv_sigma_ne`).

### 3. Sign of the Viscous Term $\nu u_{zz}$ in `\eqref{VBf1term}` and `\eqref{VBf2term}`

- **Location**: Section 4, lines 462 and 467 (`\eqref{VBf1term}`, `\eqref{VBf2term}`).
- **Discrepancy**: In `\eqref{ViscBurg}` (line 163) and `\eqref{VBODEs}` (line 405), the viscous
  Burgers spatial operator is $\partial_z(-\frac{1}{2} u^2) + \nu u_{zz} = -u u_z + \nu u_{zz}$,
  whose $p$-th Fourier mode is $R_p(\vec{v}) = -\frac{i p}{2}\sum_{m+n=p} v_m v_n - \nu p^2 v_p$.
  In `\eqref{VBf1term}` and `\eqref{VBf2term}` (lines 462 and 467), the inner factor is printed as
  `(-u u_z - \nu u_{zz})` with a minus sign before $\nu u_{zz}$, which shifts the viscous
  contribution in the complex forcing by $-2 i \nu k \sum_{|p|\text{ or }|q| > M,\, p+q=k} p^2 v_p v_q$.
- **Formalization & Counterexamples** ([`ViscousBurgersNoise.lean`](Papers/arxiv_2506_19274/ViscousBurgersNoise.lean),
  [`ViscousBurgersROM.lean`](Papers/arxiv_2506_19274/ViscousBurgersROM.lean)):
  - Proved the exact physical-space identities `vb_liouvilleOp_initial_noise_phi_eq_physical` and
    `vb_liouvilleOp_initial_noise_psi_eq_physical` using the true viscous Burgers spatial operator
    $-u u_z + \nu u_{zz}$.
  - Proved concrete counterexamples for $M = 1, N = 2, \nu = 0.1, k = 1$ showing that replacing
    $+\nu u_{zz}$ by $-\nu u_{zz}$ changes the value from $+0.5$ (`1 / 2`) to $-0.5$ (`-(1 / 2)`)
    in `\eqref{VBf2term}` at $(x_1, x_2, y_1, y_2) = (1, 1, 0, 0)$ (`vb_f2_sign_discrepancy_ne`) and
    from $-3.5$ (`-(7 / 2)`) to $-2.5$ (`-(5 / 2)`) in `\eqref{VBf1term}` at
    $(x_1, x_2, y_1, y_2) = (1, 0, 0, 1)$ (`vb_f1_sign_discrepancy_ne`).
