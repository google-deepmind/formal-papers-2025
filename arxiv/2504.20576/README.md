# Formalization of *From Klein-Gordon-Wave to Schrödinger-Wave: a Normal Form Approach* (`arXiv:2504.20576v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of `arXiv:2504.20576v2` by Gaia Marangon, Antonio
Ponno, and Lorenzo Zanelli, developing the Hamiltonian Birkhoff normal-form reduction from the
coupled Klein–Gordon–Wave (KGW) system to the Schrödinger–Wave (SW) and Schrödinger–Poisson (SP)
systems at first and second perturbative order.

## Formalization Notes

The notes below record two minor typographical discrepancies in intermediate display equations of
`main.tex` (`arXiv:2504.20576v2`, Gaia Marangon, Antonio Ponno, and
Lorenzo Zanelli, *"From Klein-Gordon-Wave to Schrödinger-Wave: a Normal Form Approach"*). Neither
discrepancy affects the paper's main Theorem 1 or the final reduced Schrödinger–Wave equations in
Sections 3.1 and 3.2.

---

### 1. Missing Overall Minus Sign in the Conjugate First-Order Hamilton Equation (`main.tex`, line 497)

- **Source location**: `main.tex`, Section 3.1, unnumbered display
  system at lines 493–504 (specifically line 497), `arXiv:2504.20576v2`.
- **Compiled source equation**: For the first-order truncated normal-form Hamiltonian
  $$\widetilde{H}_{(1)} = H_0 + \varepsilon Z_1 = \left[ \int |\psi|^2 + \int \frac{p_\phi^2}{2} \right] + \varepsilon \left[ \int \frac{|\nabla \phi|^2}{2} + \frac{|\nabla \psi|^2}{2} + \phi |\psi|^2 \right],$$
  lines 494 and 497 state the conjugate pair of $\psi$-equations as
  $$i \partial_\tau \psi = \frac{\delta \widetilde{H}_{(1)}}{\delta \psi^*} = \psi + \varepsilon \left[ -\frac{1}{2} \Delta \psi + \phi \psi \right],$$
  $$i \partial_\tau \psi^* = -\frac{\delta \widetilde{H}_{(1)}}{\delta \psi} = \psi^* + \varepsilon \left[ -\frac{1}{2} \Delta \psi^* + \phi \psi^* \right].$$
- **Note**: Because $\widetilde{H}_{(1)}$ is real-valued for real $(\phi, p_\phi)$ and
  satisfies
  $$\frac{\delta \widetilde{H}_{(1)}}{\delta \psi} = \left( \frac{\delta \widetilde{H}_{(1)}}{\delta \psi^*} \right)^* = \psi^* + \varepsilon \left[ -\frac{1}{2} \Delta \psi^* + \phi \psi^* \right],$$
  applying the minus sign in $-\frac{\delta \widetilde{H}_{(1)}}{\delta \psi}$ (equivalently, taking
  the complex conjugate of $i \partial_\tau \psi = \psi + \varepsilon [-\frac{1}{2}\Delta \psi + \phi \psi]$,
  which sends $i \partial_\tau \psi$ to $-i \partial_\tau \psi^*$, and multiplying by $-1$) gives an
  overall minus sign on the rightmost expression:
  $$i \partial_\tau \psi^* = -\frac{\delta \widetilde{H}_{(1)}}{\delta \psi} = -\left( \psi^* + \varepsilon \left[ -\frac{1}{2} \Delta \psi^* + \phi \psi^* \right] \right).$$
  Line 506 immediately notes that the conjugate equation is redundant and omits it, so all
  subsequent equations in Section 3.1 are unaffected.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2504_20576.counterexample_printed_conj_sign_space3`
  (`Papers/arxiv-2504.20576/FirstOrderDynamics.lean`) evaluates the unit-$L^2$-normalized
  three-dimensional Hermite ground state $w_0 = (\varphi_0, 0, 0)$ (`kgwH w₀ = 1`,
  $\int_{\mathbb{R}^3} |\psi|^2 = 1$) along the exact unperturbed flow
  $w(\tau) = \Phi_{H_0}^\tau(w_0)$ at $\varepsilon = 0$, $\tau = 0$, and $x = 0$, verifying that
  $w$ satisfies `IsFirstOrderKGWHamiltonEq 0 w` while
  $$i \partial_\tau \psi^*(0, 0) = -\frac{\delta \widetilde{H}_{(1)}}{\delta \psi}(w_0)(0) = -\varphi_0(0) \neq \varphi_0(0).$$
- **Amended Lean statement**:
  `Papers.arxiv_2504_20576.firstOrder_conj_eq`
  (`Papers/arxiv-2504.20576/FirstOrderDynamics.lean`).

---

### 2. Untransformed $\psi$ Instead of $\Psi$ in the Slow-Time Second-Order $\phi$-Equation (`main.tex`, line 590)

- **Source location**: `main.tex`, Section 3.2, unnumbered display
  system at lines 581–597 (specifically line 590), `arXiv:2504.20576v2`.
- **Compiled source equation**: Starting from the fast-time second-order Hamilton equation
  (lines 568–571)
  $$\partial_\tau \phi = \frac{\delta \widetilde{H}_{(2)}}{\delta p_\phi} = p_\phi + \varepsilon^2 \left[ \frac{i}{16} (\psi^* \Delta \psi - \psi \Delta \psi^*) \right],$$
  applying the gauge transformation $\psi(\tau, x) = e^{-i\tau}\Psi(T, x)$ (printed without `=` as
  `\psi e^{-i\tau} \Psi` at line 579) and slow-time rescaling $T = \varepsilon \tau$ produces at
  lines 588–591:
  $$\varepsilon \partial_T \phi = p_\phi + \varepsilon^2 \left[ \frac{i(\Psi^* \Delta \Psi - \psi \Delta \Psi^*)}{16} \right].$$
- **Note**: Under $\psi = e^{-i\tau}\Psi$ and $\psi^* = e^{i\tau}\Psi^*$, the oscillatory
  phases cancel in both products $\psi^* \Delta \psi = \Psi^* \Delta \Psi$ and
  $\psi \Delta \psi^* = \Psi \Delta \Psi^*$, so the slow-time equation is
  $$\varepsilon \partial_T \phi = p_\phi + \varepsilon^2 \left[ \frac{i(\Psi^* \Delta \Psi - \Psi \Delta \Psi^*)}{16} \right].$$
  Retaining lowercase $\psi = e^{-i\tau}\Psi$ instead of uppercase $\Psi$ in the second product
  leaves an uncancelled factor $e^{-i\tau}$ and makes the right-hand side complex-valued even when
  $\phi$, $p_\phi$, and $\Psi$ are real. Because this $O(\varepsilon^2)$ term is differentiated and
  neglected at $O(\varepsilon)$ when combining the $\phi$ and $p_\phi$ equations into second-order
  form at lines 608–610, the final reduced system of Section 3.2 is unaffected.
- **Compiling Lean counterexamples**:
  `Papers.arxiv_2504_20576.counterexample_printed_secondOrder_phi_space3` and
  `Papers.arxiv_2504_20576.counterexample_printed_secondOrder_phi_hermiteGroundState3`
  (`Papers/arxiv-2504.20576/SecondOrderDynamics.lean`) evaluate the unit-$L^2$-normalized
  three-dimensional Hermite ground state $\Psi_0 = \varphi_0$ ($\int_{\mathbb{R}^3} |\Psi_0|^2 = 1$,
  `kgwH (ψ, 0, 0) = 1`) at fast time $\tau = \pi / 2$ ($\psi = e^{-i\pi/2}\Psi_0 = -i\Psi_0$),
  proving that for every $\varepsilon \neq 0$ the gauge-invariant bracket vanishes identically while
  the printed mixed term $\varepsilon^2 \frac{i(\Psi_0^* \Delta \Psi_0 - \psi \Delta \Psi_0^*)}{16}$
  has strictly nonzero imaginary part $\frac{1}{16}\varepsilon^2 \varphi_0(0)\Delta\varphi_0(0) < 0$
  at $x = 0$.
- **Amended Lean statements**:
  `Papers.arxiv_2504_20576.IsSlowSecondOrderHamiltonSystem`,
  `Papers.arxiv_2504_20576.slowSecondOrder_phi_eq_complex`, and
  `Papers.arxiv_2504_20576.isSecondOrderKGWHamiltonEq_iff_isSlowSecondOrderHamiltonSystem`
  (`Papers/arxiv-2504.20576/SecondOrderDynamics.lean`).

## Source & Attribution

- **Title**: *From Klein-Gordon-Wave to Schrödinger-Wave: a Normal Form Approach*
- **Author(s)**: Gaia Marangon, Antonio Ponno, Lorenzo Zanelli
- **Copyright**: Copyright © 2026 Gaia Marangon, Antonio Ponno, Lorenzo Zanelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.20576 (`arXiv:2504.20576v2`); DOI: https://doi.org/10.1088/1751-8121/ae31c4; *J. Phys. A: Math. Theor.* **59** 015202 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2504_20576` and are proved **under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and
zero unproved conjecture hypotheses.

As noted in the source paper (Section 2, lines 250–255; Section 3, Remark after Theorem 1, lines
444–452; and Section 3.1, lines 534–541), the infinite-dimensional PDE normal-form transformation is
formulated at the level of Lie-series expansions of functionals because global Hamiltonian flows of
unbounded higher-derivative PDE generators need not exist on infinite-dimensional field spaces,
whereas finite-mode truncations generate smooth canonical transformations on finite-dimensional
symplectic phase spaces. Both regimes, together with all PDE reductions and integral representations
in the paper, are formalized explicitly:

1. **Infinite-dimensional Schwartz-field Lie normal form (Sections 2, 3, 4 & Appendix B)**:
   On the complex Birkhoff phase space
   `BirkhoffPhaseSpace E := 𝓢(E, ℂ) × 𝓢(E, ℝ) × 𝓢(E, ℝ)` over any finite-dimensional real inner
   product space `E` (specializing to `Space3 := EuclideanSpace ℝ (Fin 3)`), the formalization
   constructs Frechet-certified variational gradients (`HasVarGradAt`), real and complex field
   Poisson brackets (`realPoissonBracket`, `fieldPoissonBracket`) intertwined by the canonical
   Birkhoff equivalence `birkhoffCLE`, the unperturbed flows `flowH`, `flowK`, `flowH0` (including
   unbounded $L^2$ growth along `flowK`), the periodic flow-averaging and homological operators
   `flowAvg`, `flowDev`, `lieDerivHInv`, terminating Neumann series `(1 + L_h⁻¹ L_k)⁻¹` for the
   first- and second-order generators `kgwG1` and `kgwG2`, explicit Schwartz integral formulas for
   `kgwZ1`, `kgwG1`, `kgwF2`, `kgwZ2`, and `kgwG2`, all-order variational-gradient closure of local
   differential-polynomial functionals (`IsLocalPolyFunctional`), the second-order Lie-series normal
   form `kgw_normalForm_order_two` (`IsInNormalFormToOrder` with explicit $O(\varepsilon^3)$
   remainder), and exact conservation of the mass action `kgwH` ($\int |\psi|^2$) along smooth
   trajectories of the truncated normal-form Hamiltonians.
2. **Finite-dimensional smooth symplectomorphism normal form (Theorem 1 & Section 3.3)**:
   On the finite-dimensional canonical symplectic phase space `OscFreePhase V_osc V_free` equipped
   with `TauCeti.stdSymplecticForm` — modeling $N$ resonant unit-frequency harmonic oscillators
   coupled to $M$ unit-mass free particles and specializing to finite-mode orthonormal Schwartz
   Galerkin projections of the KGW Hamiltonian — the generating functions yield genuine smooth
   compact-cutoff Hamiltonian symplectomorphisms `C_inv ε = Φ_{Ĝ₁}^ε ∘ Φ_{Ĝ₂}^{ε²}` via
   `TauCeti.SymplecticForm.hamiltonianFlow` satisfying exact symplectic pullback preservation and
   $(H_0 + \varepsilon H_1) \circ C_{\mathrm{inv}}(\varepsilon) = H_0 + \varepsilon Z_1 + \varepsilon^2 Z_2 + O(\varepsilon^3)$
   under literal map composition on arbitrary bounded balls `Metric.ball 0 R`.
3. **PDE reductions, radiative decomposition & physical nondimensionalization (Sections 1, 3.1–3.3 & Appendix A)**:
   On smooth spatial fields `E → ℝ` and `E → ℂ`, the formalization proves the stationary KGW-to-SP
   equivalence, slow-time and Klein–Gordon envelope reductions, equivalence of the real KGW Hamilton
   equations with the rescaled KGW PDE system, the Ionescu–Pausader $\beta = 0$ specialization,
   gauge invariance and $L^2$-mass conservation of the Schrödinger–Wave system, the Section 3.1
   radiative decomposition $\phi = \varphi + \Delta^{-1}|\Psi|^2$ on $\mathbb{R}^3$ using the
   three-dimensional Newtonian potential (`KineticTransport.newtonianPotential 3`) and Kirchhoff
   retarded wave inverse (`TauCeti.sphericalMean`) with exact vanishing of the radiative correction
   on standing waves $\Psi(T, x) = e^{-i\omega T}\chi(x)$, the Section 3.2 second-order
   post-Schrödinger–Wave equations, the Section 3.3 three-dimensional Hermite Parseval identity
   (`tsum_hermite_parseval_kgwH0`), and the Appendix A physical nondimensionalization identities.

---

## Section-to-Module Mapping

| Paper section (`arXiv:2504.20576v2`) | Module | Principal contents |
|:--- |:--- |:--- |
| Umbrella export | [`Papers/arxiv-2504.20576.lean`](Papers/arxiv_2504_20576/) | Re-exports all modules of `Papers.arxiv_2504_20576`. |
| Sec. 2 (Schwartz field algebra & Green's identity) | [`SchwartzFieldAlgebra.lean`](Papers/arxiv_2504_20576/SchwartzFieldAlgebra.lean) | `Space3`, `RealFieldPhaseSpace`, `BirkhoffPhaseSpace`, `schwartzMul`, `gradDot`, `integral_gradDot_eq_neg_integral_mul_laplacian`. |
| Sec. 2 (Variational derivatives) | [`VariationalCalculus.lean`](Papers/arxiv_2504_20576/VariationalCalculus.lean) | `VarGrad`, `HasVarGradAt`, `HasVarGrad`, `varGradAt`, uniqueness and linearity on Schwartz space. |
| Sec. 2 & Sec. 4 (Multilinear variational calculus) | [`MultilinearVarGrad.lean`](Papers/arxiv_2504_20576/MultilinearVarGrad.lean) | `HasBirkhoffAdjoint`, variational gradients of quadratic, cubic, quartic, and gradient-dot Schwartz integrals. |
| Sec. 2 (Birkhoff coordinates & KGW Hamiltonian) | [`BirkhoffSymplectic.lean`](Papers/arxiv_2504_20576/BirkhoffSymplectic.lean) | `realPoissonBracket`, `birkhoffCLE`, `fieldPoissonBracket`, `kgwRealHam`, `kgwHam`, `{h, k} = 0`. |
| Sec. 2.1, Sec. 3 (Def. 4) & Sec. 4.5 | [`FlowAveraging.lean`](Papers/arxiv_2504_20576/FlowAveraging.lean) | `flowH`, `flowK`, `flowH0`, unbounded $L^2$ norm along `flowK`, `lieDeriv`, `lieSeries`, Lemmas 1–2 (`flowAvg`, `lieDerivHInv`, `homologicalGen`), `IsInNormalFormToOrder`. |
| Sec. 1, Sec. 2, Sec. 3.3 & Appendix A | [`PdeReductions.lean`](Papers/arxiv_2504_20576/PdeReductions.lean) | Smooth-field PDE reductions (`IsKGWSystem`, `IsRescaledKGWSystem`, `IsSWSystem`, `IsSPSystem`, `IsIonescuPausaderSystem`), physical units (`planckMass`, `kgwLengthScale`, `kgwMuParam`), 3D Hermite Parseval theorem (`tsum_hermite_parseval_kgwH0`), and 3D Newtonian potential witness. |
| Sec. 4.1–4.2 (First-order $Z_1$ & $G_1$) | [`NormalFormFirstOrder.lean`](Papers/arxiv_2504_20576/NormalFormFirstOrder.lean) | `kgwZ1`, `kgwG1`, quadratic $L_k$-nilpotency on `kgwH1`, Neumann series `hasSum_neumann_kgwG1`, `firstOrder_homological_eq`. |
| Sec. 3.1 (First-order Hamilton eqs. & SW-to-SP) | [`FirstOrderDynamics.lean`](Papers/arxiv_2504_20576/FirstOrderDynamics.lean) | `kgwTruncHam1`, `IsFirstOrderKGWHamiltonEq`, reduction to `IsSWSystem`, 3D Newtonian/Kirchhoff radiative decomposition (`spPoissonPotential`, `retardedWaveBoxInv`), vanishing on standing waves. |
| Sec. 4.3 & Appendix B ($F_2$ & $Z_2$) | [`SecondOrderCorrection.lean`](Papers/arxiv_2504_20576/SecondOrderCorrection.lean) | `kgwF2`, Appendix B calculation of `lieDeriv kgwG1 (kgwH1 + kgwZ1)`, `kgwZ2`, `{Z_2, h} = 0`, `varGradAt_kgwZ2`. |
| Sec. 4.4 (Second-order generator $G_2$) | [`SecondOrderGenerator.lean`](Papers/arxiv_2504_20576/SecondOrderGenerator.lean) | Cubic $L_k$-nilpotency on `flowDev kgwF2`, Neumann series `hasSum_neumann_kgwG2`, explicit formula `kgwG2_eq_explicit`, `secondOrder_homological_eq`. |
| Sec. 3.2 (Second-order Hamilton eqs.) | [`SecondOrderDynamics.lean`](Papers/arxiv_2504_20576/SecondOrderDynamics.lean) | `kgwTruncHam2`, `IsSecondOrderKGWHamiltonEq`, slow-time gauge reduction `IsSlowSecondOrderHamiltonSystem`, combined order-$\varepsilon$ system `IsSecondOrderSWSystem`. |
| Sec. 4 (All-order Lie-bracket regularity) | [`LocalPolyAlgebra.lean`](Papers/arxiv_2504_20576/LocalPolyAlgebra.lean) | `IsDiffFieldPoly`, `IsLocalPolyFunctional`, closure under `lieDeriv` and `HasVarGrad` to arbitrary Lie-series order. |
| Sec. 3 (Theorem 1) & Sec. 4 | [`NormalFormTheorem.lean`](Papers/arxiv_2504_20576/NormalFormTheorem.lean) | `kgwLieTransformedHam`, `kgwTransformedHam`, `kgwLieRemainder`, `kgw_normalForm_order_two`, `exists_kgw_normalForm_order_two`, joint 3D intended-domain witness `kgw_space3_intended_domain_witness`. |
| Sec. 3 (Theorem 1) & Sec. 3.3 | [`OscFreeSymplectic.lean`](Papers/arxiv_2504_20576/OscFreeSymplectic.lean) | Coordinate-free finite-dimensional canonical symplectic normal form on `OscFreePhase` via `TauCeti.stdSymplecticForm` & `hamiltonianFlow`. |
| Sec. 3 (Theorem 1) & Sec. 3.3 (Galerkin flow) | [`GalerkinSymplectomorphism.lean`](Papers/arxiv_2504_20576/GalerkinSymplectomorphism.lean) | Finite-mode orthonormal Schwartz KGW Galerkin embedding and canonical normal-form specialization (`galerkinKGW_normalForm_order_two`). |

---
