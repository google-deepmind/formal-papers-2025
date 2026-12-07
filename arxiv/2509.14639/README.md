# A generalization of the beam problem: Connection to multi-component Camassa–Holm dynamics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Richard Beals and Jacek Szmigielski, *"A generalization of the beam problem: Connection to multi-component Camassa–Holm dynamics"* (`arXiv:2509.14639v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Vector Symmetric Operator in Eq. (2.18) (`arXiv:2509.14639v1`, Section 2.1)

- **Source location**: `arXiv:2509.14639v1` (`CliffordBeamSV-September_17-2025.tex`), Section 2.1, prose following Eq. (2.18).
- **Note**: In the prose defining the vector form of the Clifford beam evolution, the operator `\mathcal{L}_{\vec{M}} u` is written with a minor typographical slip as `(\vec{M}u)_x + (\vec{M})_x u`. Matching the componentwise equations in Eq. (2.18), Eq. (2.17), and the `d = 2` examples, the intended operator is `L_{\vec{M}} u = (\vec{M} u)_x + u_x \vec{M}` (equivalently `(u \vec{M})_x + u_x \vec{M}`).
- **Amended formalization**: [`vecChSymmOp`](Papers/arxiv_2509_14639/CliffordOperators.lean) and the vector-form equivalence and `O(W)`-invariance theorems in [`CliffordBeam.lean`](Papers/arxiv_2509_14639/CliffordBeam.lean) use `L_{\vec{M}} u = (\vec{M} u)_x + u_x \vec{M}`.

### 2. Transverse Mass Evolution Rate in Remark 3.2 (`arXiv:2509.14639v1`, Section 3)

- **Source location**: `arXiv:2509.14639v1` (`CliffordBeamSV-September_17-2025.tex`, lines 714–716), Section 3, Remark 3.2 (display equation Eq. (3.12)).
- **Note**: In Remark 3.2, the time derivative of the transverse mass integral `\int_{-\infty}^{\infty} (M(x, t), e_\nu)\,dx` (`\nu \ge 2`) under the `\alpha = 1` Clifford matrix string flow Eq. (3.6) is evaluated by integrating only the last term `-(M, e_1) v` of Eq. (3.6), written without its leading minus sign as
  $$\int_{-\infty}^{\infty} \frac{u_{xx} - 4u}{2} v\,dx = \frac{1}{2} \int_{-\infty}^{\infty} u_x v_x\,dx + 2 \int_{-\infty}^{\infty} u v\,dx.$$
  Two sign and term adjustments arise from the full evolution equation Eq. (3.6):
  1. Integrating `-(M, e_1) v_\nu = -\frac{1}{2}(u_{xx} - 4u) v_\nu` by parts on `(-\infty, \infty)` with compactly supported `M` gives `\int u_{xx} v_\nu\,dx = -\int u_x v_{\nu, x}\,dx`, so
     $$-\int_{-\infty}^{\infty} \frac{u_{xx} - 4u}{2} v_\nu\,dx = \frac{1}{2} \int_{-\infty}^{\infty} u_x v_{\nu, x}\,dx + 2 \int_{-\infty}^{\infty} u v_\nu\,dx$$
     (with the opposite sign from `\int \frac{1}{2}(u_{xx} - 4u) v_\nu\,dx = -\frac{1}{2}\int u_x v_{\nu, x}\,dx - 2\int u v_\nu\,dx`).
  2. The first term `L_M u = (M u)_x + u_x M` of Eq. (3.6) also contributes to the `\nu`-th component: since `\int (m_\nu u)_x\,dx = 0` and `v_{\nu, x} = -2 m_\nu`,
     $$\int_{-\infty}^{\infty} (L_M u, e_\nu)\,dx = \varepsilon_\nu \int_{-\infty}^{\infty} u_x m_\nu\,dx = -\frac{\varepsilon_\nu}{2} \int_{-\infty}^{\infty} u_x v_{\nu, x}\,dx,$$
     which cancels the `\frac{1}{2}\int u_x v_{\nu, x}\,dx` term in `\frac{d}{dt}\int m_\nu\,dx` and leaves the exact rate
     $$\frac{d}{dt}\int_{-\infty}^{\infty} m_\nu(x, t)\,dx = 2 \int_{-\infty}^{\infty} u(x, t) v_\nu(x, t)\,dx, \qquad \frac{d}{dt}\int_{-\infty}^{\infty} (M(x, t), e_\nu)\,dx = 2\varepsilon_\nu \int_{-\infty}^{\infty} u(x, t) v_\nu(x, t)\,dx.$$
- **Formalized counterexample**: [`remark_transverse_rate_counterexample`](Papers/arxiv_2509_14639/TransverseCounterexample.lean) constructs an explicit `C^\infty`, compactly supported family `M(x, t)` in the Minkowski space `\mathbb{R}^{1,1}` (`d = 2`, `\varepsilon_1 = 1`, `\varepsilon_2 = -1`) solving Eq. (3.6) at `t = 0` for which `2\int u v_2 \neq \frac{1}{2}\int u_x v_{2,x} + 2\int u v_2`, `2\int u v_2 \neq \varepsilon_2\left(\frac{1}{2}\int u_x v_{2,x} + 2\int u v_2\right)`, and `\int \frac{1}{2}(u_{xx} - 4u) v_2 \neq \frac{1}{2}\int u_x v_{2,x} + 2\int u v_2`.
- **Amended formalization**: [`last_term_transverse_integral`](Papers/arxiv_2509_14639/TransverseCounterexample.lean), [`symmOp_transverse_integral`](Papers/arxiv_2509_14639/TransverseCounterexample.lean), and [`transverse_mass_nonconserved_deriv`](Papers/arxiv_2509_14639/TransverseCounterexample.lean) formalize both individual integral identities and the exact total rate.

### 3. Spectral Curve Equation in Section 5.2 (`arXiv:2509.14639v1`, Section 5.2)

- **Source location**: `arXiv:2509.14639v1` (`CliffordBeamSV-September_17-2025.tex`), Section 5.2, affine spectral curve `\det[z\mathbf{I} - S] = 0`.
- **Note**: For `S(\lambda) = A(\lambda) e_1` in the `N = 2, d = 2` Minkowski representation, one has `\operatorname{tr}(S(\lambda)) = \frac{\lambda}{2} I_1` and `\det(S(\lambda)) = -\det(A(\lambda))` (since `\det(e_1) = -1`). Consequently, the characteristic equation `\det(z\mathbf{I} - S(\lambda)) = 0` is `z^2 - \frac{\lambda I_1}{2} z - \det(A(\lambda)) = 0` rather than `z^2 = I_1 z + \det(A(\lambda))`, and completing the square gives `(z - \lambda I_1/4)^2 - P_4(\lambda) = 0` with `P_4(\lambda) = \frac{\lambda^2 I_1^2}{16} + \det(A(\lambda))`.
- **Amended formalization**: [`twoPeakon_spectral_curve`](Papers/arxiv_2509_14639/PeakonDynamics.lean) formalizes the exact identity `\det(z\mathbf{I} - S(\lambda)) = (z - \lambda I_1/4)^2 - P_4(\lambda)`.

## Source & Attribution

- **Title**: *A generalization of the beam problem: Connection to multi-component Camassa–Holm dynamics*
- **Author(s)**: Richard Beals, Jacek Szmigielski
- **Copyright**: Copyright © 2025 Richard Beals, Jacek Szmigielski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.14639 (`arXiv:2509.14639v1`); arXiv nlin.SI (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all five sections of `arXiv:2509.14639v1` on canonical `CliffordAlgebra B.toQuadraticMap` carriers over arbitrary real inner product spaces `(W, B)` with orthonormal frames `CliffordOrthonormalFrame B d`, together with explicit Minkowski (`Cl(ℝ^{1,1})`) and Euclidean realizations:

1. **Symmetric Zero-Curvature Representation (Sections 1 & 2.0)**:
   Reduction of the Euler–Bernoulli beam equation `D_x^2(r D_x^2 \varphi) = \lambda^2 m \varphi` to the `2 \times 2` matrix string (Eq. (2.1)), and isospectral deformation flows `\Phi_t = \frac{1}{2}(a - b_x)\Phi + b\Phi_x` (Eq. (2.4)) for the Clifford beam equation `\Phi_{xx} = \lambda M \Phi` (Lemma 2.2) and the `\alpha`-shifted matrix string equation `\Phi_{xx} = (\alpha + \lambda M)\Phi` (Lemma 2.15).
2. **Finite-Interval Clifford Beam & Orthogonal Invariance (Subsection 2.1)**:
   Compatibility conditions and existence of solutions on `[-1, 1]` (Theorem 2.5), `O(W)`-invariance of the evolution and constraints (Theorem 2.6), the `d = 2` reduction for general signs `(\epsilon_1, \epsilon_2)` and direction `C = (c_1, c_2)` together with the two-component Camassa–Holm specialization in Minkowski signature `(1, -1)` (Example 2.7), and the fixed-direction `C = e_0` specialization and existence theorem (Theorem 2.8).
3. **Discrete Clifford Matrix String & Weyl Function (Subsection 2.2)**:
   Piecewise-linear fundamental solution and polynomial recurrence for discrete measures `M = \sum_{j=1}^N M_j \delta_{x_j}`, degree formulas `\deg \Phi_j = \deg \Phi'_j = j - 1` (Proposition 2.9), large-`\lambda` invertibility of `\Phi_j(\lambda)` and `\Phi'_j(\lambda)` (Proposition 2.10), `2 \times 2` transfer-matrix product representation (Proposition 2.11), and Stieltjes continued-fraction expansion of the Weyl function `W(\lambda) = \lambda^{-1}\Phi_x(1; \lambda)\Phi(1; \lambda)^{-1}` for large `|\lambda|` (Theorem 2.12).
4. **Infinite-Interval `\alpha`-Clifford String, Conservation Laws & Lax Pair (Subsection 2.3, Sections 3 & 4)**:
   Infinite-interval zero-curvature system and global existence on `(-\infty, \infty)` (Theorem 2.16) with general-`\alpha` and `\alpha = 1` two-component Camassa–Holm reductions (Example 2.17), Green's function potentials `u(x)` and `v(x)` for `\alpha = 1` with left/right exponential and constant tails for `u, v, \frac{1}{2}(a - b_x), b`, conservation of the longitudinal mass `\int (M(x, t), e_1)\,dx` (Proposition 3.1), exact transverse mass derivative `2\epsilon_\nu \int u(x, t) v_\nu(x, t)\,dx` with a smooth compactly supported witness resolving the sign/term omission in Remark 3.2 (see `## Formalization Notes`), gauge transformation `\Omega(t)` (Lemma 4.1), and spectral Lax pair `S_t = [J_+, S]` for `S(t) = A(t) e_1` (Proposition 4.2).
5. **Peakon Sector & Two-Peakon Asymptotics (Section 5)**:
   General `N`-peakon ODEs in `Cl_1(W)` with invertibility and total `e_1`-mass conservation (Proposition 5.1), explicit algebra isomorphism `Cl(\mathbb{R}^{1,1}) \simeq M_2(\mathbb{R})`, the six-equation two-peakon system (Proposition 5.2), spectral Lax evolution `A_t = J_+ A + A J_-` and `S_t = [J_+, S]`, conserved invariants `I_1, I_2, I_3`, genus-1 spectral curve, global existence and non-collision, and the CH1 vs. CH2 two-peakon asymptotic comparison (invariance and linear separation in CH1 vs. non-decaying opposite-phase amplitude exchange in CH2).

## Section-to-Module Map

| Source Section / Item | Lean Module | Key Declarations |
| --- | --- | --- |
| Sections 1 & 2.0 (Eq. (2.1), Eq. (2.4), Lemma 2.2, Lemma 2.15) | [`ZeroCurvature.lean`](Papers/arxiv_2509_14639/ZeroCurvature.lean) | `CliffordOrthonormalFrame`, `minkowskiFrame`, `euclidFrame`, `eulerBernoulli_iff_matrixString`, `symmOp`, `deformFlow`, `zeroCurvature_of_compat`, `zeroCurvature_of_local_solutions`, `alpha_zeroCurvature_of_compat`, `alpha_zeroCurvature_of_local_solutions` |
| Subsection 2.1 (Clifford operators & commutators) | [`CliffordOperators.lean`](Papers/arxiv_2509_14639/CliffordOperators.lean) | `chSymmOp`, `vecChSymmOp`, `cliffordVec`, `cliffordBivec`, `cliffordBivec_comm_vec_eq`, `general_cliffordBeam_compat` |
| Subsection 2.1 (Theorems 2.5, 2.6, 2.8; Example 2.7) | [`CliffordBeam.lean`](Papers/arxiv_2509_14639/CliffordBeam.lean) | `beamBeta`, `cliffordBeam_evol_tfae`, `cliffordBeam_finiteInterval_zeroCurvature`, `exists_cliffordBeam_constraints`, `cliffordBeam_orthogonal_invariant`, `cliffordBeam_dim2_general`, `cliffordBeam_minkowski_example`, `exists_cliffordBeam_e0_constraints`, `cliffordBeam_e0_finiteInterval` |
| Subsection 2.2 (Propositions 2.9–2.11; Theorem 2.12) | [`DiscreteWeyl.lean`](Papers/arxiv_2509_14639/DiscreteWeyl.lean) | `discreteFundamental`, `discretePhiPoly`, `discretePhiDerivPoly`, `discretePhi_natDegree`, `discretePhi_isUnit_large`, `discretePhi_eq_prod_transfer`, `weylFunction`, `stieltjesCF`, `weylFunction_eq_stieltjesCF_large`, `clifford_weylFunction_eq_stieltjesCF`, `minkowski_two_atom_weylFunction` |
| Subsection 2.3 (Theorem 2.16, Example 2.17) | [`AlphaCliffordBeam.lean`](Papers/arxiv_2509_14639/AlphaCliffordBeam.lean) | `alphaCliffordBeam_infiniteInterval`, `alphaCliffordBeam_dim2_general`, `alphaCliffordBeam_minkowski_example`, `exists_alphaCliffordBeam_constraints` |
| Section 3 (Green's potentials & spatial tails) | [`GreenPotentials.lean`](Papers/arxiv_2509_14639/GreenPotentials.lean) | `greenPotentialU`, `greenPotentialV`, `greenPotentialU_ode`, `greenPotentialV_deriv`, `greenPotentialU_tail_left`, `greenPotentialU_tail_right`, `projOrthCompl`, `greenFieldV`, `greenFieldV_tail_left`, `greenFieldV_tail_right`, `clifford_beam_ab_tail_left`, `clifford_beam_ab_tail_right` |
| Section 3, Proposition 3.1 | [`MassConservation.lean`](Papers/arxiv_2509_14639/MassConservation.lean) | `mass_conservation_e1`, `mass_integral_e1_const` |
| Section 3, Remark 3.2 | [`TransverseCounterexample.lean`](Papers/arxiv_2509_14639/TransverseCounterexample.lean) | `last_term_transverse_integral`, `symmOp_transverse_integral`, `transverse_mass_nonconserved_deriv`, `exists_transverse_mass_nonconserved`, `remark_transverse_rate_counterexample` |
| Section 4, Lemma 4.1 & Proposition 4.2 | [`AsymptoticsLax.lean`](Papers/arxiv_2509_14639/AsymptoticsLax.lean) | `gauge_deformFlow_eq`, `gauge_deform_eq`, `gauge_omega_eq`, `clifford_gauge_omega_eq`, `laxJPlus`, `laxJMinus`, `asymptotic_AB_evol`, `spectral_lax_pair`, `clifford_spectral_lax_pair`, `spectral_lax_pair_pow` |
| Subsections 5.1 & 5.2 (Propositions 5.1, 5.2; invariants & non-collision) | [`PeakonDynamics.lean`](Papers/arxiv_2509_14639/PeakonDynamics.lean) | `clifford_peakon_ode_eq`, `peakon_total_mass_e1_conserved`, `peakon_mass_invertible_preserved`, `proposition_5_1_cliffordPeakons`, `minkowskiCliffordEquivMatrix`, `proposition_5_2_twoPeakons`, `twoPeakon_spectral_curve`, `twoPeakon_global_noncollision_and_invariants` |
| Subsections 5.2 & 5.3 (Global existence, Lax evolution & CH1/CH2 asymptotics) | [`TwoPeakonAsymptotics.lean`](Papers/arxiv_2509_14639/TwoPeakonAsymptotics.lean) | `exists_global_twoPeakonSolution`, `waveCH1`, `waveCH2`, `waveCH2_peak_bounds`, `ch1_diagonal_invariant`, `ch1_separation_linear_growth`, `twoPeakon_amplitude_exchange_eq`, `twoPeakon_nonvacuity_witness`, `twoPeakonA_hasDerivAt_lax`, `twoPeakonS_hasDerivAt_lax` |
