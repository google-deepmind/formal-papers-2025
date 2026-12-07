# A Surrogate Framework for General Cruise-Phase Optimization of Commercial Aircraft (`arXiv:2509.00972`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the analytical results, Pontryagin Maximum Principle (PMP) derivations, and aerodynamic/environmental models from *A Surrogate Framework for General Cruise-Phase Optimization of Commercial Aircraft* (`arXiv:2509.00972`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below refer to the compiled LaTeX source `Main.tex` (`arXiv:2509.00972`).

### 1. Regularized Planar Dipole Velocity vs. Potential Gradient (`Main.tex:319-333`)

- **Source location**: Section 2.1.1 (*Composite Wind-Field Construction*), `Main.tex:319-333`.
- **Note**: For the regularized dipole potential
  $$\Phi_\ell(x,y) = \frac{\boldsymbol{\mu}_\ell \cdot (x - x_{d,\ell},\, y - y_{d,\ell})}{2\pi \bigl[r_\ell^2 + (R_{0,\ell}^{(d)})^2\bigr]},$$
  the source writes $\mathbf{W}_\ell^{(d)}(x,y) = \nabla \Phi_\ell$ and expands the right-hand side with numerator
  $$\bigl(\mu_{x,\ell}[(x - x_{d,\ell})^2 - (y - y_{d,\ell})^2] + 2\mu_{y,\ell}(x - x_{d,\ell})(y - y_{d,\ell}),\; \mu_{y,\ell}[(y - y_{d,\ell})^2 - (x - x_{d,\ell})^2] + 2\mu_{x,\ell}(x - x_{d,\ell})(y - y_{d,\ell})\bigr),$$
  which has the opposite sign from $\nabla \Phi_\ell$ and omits the regularization term $(R_{0,\ell}^{(d)})^2 \boldsymbol{\mu}_\ell$ in the numerator.
- **Lean counterexample**: `Papers.arxiv_2509_00972.dipoleDisplayedVelocity_ne_grad_counterexample` (`Papers/arxiv_2509_00972/WindAndObstacles.lean`) proves that for $\boldsymbol{\mu} = (1, 0)$, center $(0, 0)$, and core radius $R_0^{(d)} = 1$, the displayed formula `dipoleDisplayedVelocity` differs from `gradient (dipolePotential d)` at both $(0, 0)$ and $(1, 0)$.
- **Formalized statement**: The exact gradient $\nabla \Phi_\ell$ (`dipoleGradVelocity`, proved in `hasGradientAt_dipolePotential` and `dipoleGradVelocity_add_displayed`) is
  $$\nabla \Phi_\ell(x,y) = \frac{1}{2\pi \bigl[r_\ell^2 + (R_{0,\ell}^{(d)})^2\bigr]^2} \begin{pmatrix} \mu_{x,\ell}\bigl[(R_{0,\ell}^{(d)})^2 + \Delta y_\ell^2 - \Delta x_\ell^2\bigr] - 2\mu_{y,\ell}\,\Delta x_\ell\,\Delta y_\ell \\ \mu_{y,\ell}\bigl[(R_{0,\ell}^{(d)})^2 + \Delta x_\ell^2 - \Delta y_\ell^2\bigr] - 2\mu_{x,\ell}\,\Delta x_\ell\,\Delta y_\ell \end{pmatrix}.$$

### 2. Nonzero Divergence of Regularized Dipoles and Point Sources/Sinks (`Main.tex:355-365`)

- **Source location**: Section 2.1.1 (*Composite Wind-Field Construction*), `Main.tex:355-365`.
- **Note**: The source states $\nabla \cdot \mathbf{W}_\ell^{(d)} = 0$, $\nabla \cdot \mathbf{W}_j^{(s)} = 0$, and $\nabla \cdot \mathbf{W}(x,y) = 0$ for nonzero regularization radii $R_{0,\ell}^{(d)}, R_{0,j}^{(s)} > 0$. While uniform flows and regularized point vortices (`planarDivergence_uniformVelocity`, `planarDivergence_vortexVelocity`) are identically divergence-free, the regularized dipole and regularized source/sink fields have nonzero divergence whenever $R_0 \neq 0$ and the strength/moment is nonzero.
- **Lean counterexamples**:
  - `Papers.arxiv_2509_00972.planarDivergence_dipoleDisplayedVelocity_ne_zero_counterexample` and `planarDivergence_dipoleGradVelocity_ne_zero_counterexample` (`Papers/arxiv_2509_00972/WindAndObstacles.lean`) prove that for $\boldsymbol{\mu} = (1, 0)$, center $(0, 0)$, and $R_0^{(d)} = 1$ at $(1, 0)$, the displayed dipole field has divergence $\frac{1}{4\pi} \neq 0$ and $\nabla \Phi$ has divergence $-\frac{1}{2\pi} \neq 0$.
  - `Papers.arxiv_2509_00972.planarDivergence_sourceVelocity_ne_zero_counterexample` proves that for $Q = 1$, center $(0, 0)$, and $R_0^{(s)} = 1$ at $(0, 0)$, the source velocity has divergence $\frac{1}{\pi} \neq 0$.
- **Formalized statement**: Exact closed-form divergences are established in `planarDivergence_dipoleDisplayedVelocity`, `planarDivergence_dipoleGradVelocity`, `planarDivergence_sourceVelocity`, and `planarDivergence_compositeWindField`:
  $$\nabla \cdot \mathbf{W}_\ell^{(d,\mathrm{disp})} = \frac{2(R_{0,\ell}^{(d)})^2\,\boldsymbol{\mu}_\ell \cdot \Delta \mathbf{x}_\ell}{\pi\bigl[r_\ell^2 + (R_{0,\ell}^{(d)})^2\bigr]^3}, \qquad \nabla \cdot \mathbf{W}_j^{(s)} = \frac{Q_j (R_{0,j}^{(s)})^2}{\pi\bigl[r_j^2 + (R_{0,j}^{(s)})^2\bigr]^2}.$$
  Consequently, $\nabla \cdot \mathbf{W} = 0$ holds identically for uniform-plus-vortex composites (`planarDivergence_compositeWindField_eq_zero_of_vortexOnly`) and away from singular centers in the unregularized limit $R_{0,\ell}^{(d)} = R_{0,j}^{(s)} = 0$ (`planarDivergence_compositeWindField_eq_zero_of_unregularized`).

### 3. Sign in the Second-Derivative Identity for the Minimum-Fuel Hamiltonian (`Main.tex:848-849`)

- **Source location**: Section 4.3.1 A, Proof of Theorem 4.1, `Main.tex:848-849`.
- **Note**: After establishing $\frac{\partial^2 \mathcal{H}}{\partial v^2}(t) = -P(t)\frac{F_{m,vv}}{F_m}$ with $F_m < 0$ and $P(t) < 0$, the proof writes $\operatorname{sgn}\!\bigl(\frac{\partial^2 \mathcal{H}}{\partial v^2}(t)\bigr) = \operatorname{sgn}(F_{m,vv})$ before invoking Assumption 5 ($F_{m,vv} < 0$) to conclude $\frac{\partial^2 \mathcal{H}}{\partial v^2}(t) > 0$. Because $-P(t) > 0$ and $F_m < 0$, the prefactor $-P(t)/F_m$ is strictly negative, so $\operatorname{sgn}(-P(t) F_{m,vv}/F_m) = -\operatorname{sgn}(F_{m,vv}) = +1$.
- **Lean counterexample**: `Papers.arxiv_2509_00972.minFuel_secondDeriv_sign_discrepancy` (`Papers/arxiv_2509_00972/MinimumFuel.lean`) proves `Real.sign (-P * Fmvv / Fm) = -Real.sign Fmvv` and `Real.sign (-P * Fmvv / Fm) ≠ Real.sign Fmvv` whenever $P < 0$, $F_m < 0$, and $F_{m,vv} < 0$.
- **Formalized statement**: The theorem conclusion $\frac{\partial^2 \mathcal{H}}{\partial v^2}(t) > 0$ (and strict convexity of $v \mapsto \mathcal{H}(X, \lambda, (v, \chi))$ on $[v_{\min}, v_{\max}]$, formalized in `minFuel_hamiltonian_strictConvexOn` and `minFuel_theorem`) holds with $\operatorname{sgn}\!\bigl(\frac{\partial^2 \mathcal{H}}{\partial v^2}(t)\bigr) = -\operatorname{sgn}(F_{m,vv}) > 0$.

### 4. Stray Additive Term in the Expanded Minimum-Time Hamiltonian Display (`Main.tex:941`)

- **Source location**: Section 4.3.1 B, Proof of Theorem 4.3, `Main.tex:941`.
- **Note**: In the expanded Hamiltonian display,
  $$\mathcal{H}(t) = \lambda_x\bigl(v\cos(\chi(t)) + W_x\bigr) + \lambda_x\tan(\chi(t)) + \lambda_x\tan(\chi(t))\bigl(v\sin(\chi(t)) + W_y\bigr) = -\mathbf{c}_t,$$
  the middle term $+\lambda_x\tan(\chi(t))$ is extraneous; it does not appear in the defining Hamiltonian (`Main.tex:930`) or in the subsequent factorization $\mathcal{H}(t) = \frac{\lambda_x}{\cos(\chi(t))} Q(t)$ (`Main.tex:959`).
- **Lean counterexample**: `Papers.arxiv_2509_00972.minTimeHamiltonian_erratum_eq60_counterexample` (`Papers/arxiv_2509_00972/MinimumTime.lean`) proves that at $\mathbf{W} = 0$, $\lambda_x = 1$, $v = 1$, and $\chi = \pi/4$, the printed expression exceeds `minTimeHamiltonian` and $(\lambda_x / \cos \chi) Q$ by $1 \neq 0$.
- **Formalized statement**: Omitting the extraneous $+\lambda_x\tan(\chi(t))$ term restores $\mathcal{H}(t) = \frac{\lambda_x}{\cos(\chi(t))} Q(t)$ (`minTimeHamiltonian_eq_mul_Q`) and yields the bang-bang minimizer $v^*(t) = v_{\max}$ (`minTimeHamiltonian_minimized_at_vmax`, `minTimeOptimalSpeed_eq_vmax`).

### Additional Domain & Notational Remarks

- **Constant-wind closed-form parameterization (`Main.tex:988-990, 1041-1044`)**: The formula $t_f^* = x_f / (v_{\max}\cos\chi_0 + \bar{W}_x)$ with $\chi_0 = -\arctan(x_f / y_f) + \arccos\!\bigl((x_f \bar{W}_y - y_f \bar{W}_x)/(v_{\max}\sqrt{x_f^2 + y_f^2})\bigr)$ assumes $y_f > 0$ (so $\sqrt{x_f^2 + y_f^2}\cos(\chi_0 + \arctan(x_f/y_f)) = y_f\cos\chi_0 - x_f\sin\chi_0$ without a sign flip; cf. `constWind_trig_identity_yf_neg_counterexample` and `constWind_negative_yf_counterexample`) and $x_f \neq 0$ (otherwise $x_f / (v_{\max}\cos\chi_0 + \bar{W}_x)$ collapses to $0$; cf. `constWind_xf_zero_collapse`). Under $x_f \neq 0$, $y_f > 0$, and $\|\bar{\mathbf{W}}\|_2 < v_{\max}$, `constWind_exact_trajectory_and_optTime` and `constWind_time_optimal` verify exact endpoint reachability and global minimum-time optimality without restricting $\chi_0$ to $[-\pi/2, \pi/2]$.
- **Central-angle solvability range and chord normalization (`Main.tex:1783, 1787, 1875, 1878`)**: For $\Theta \in (0, \pi)$, the ratio $\Theta / (2\sin(\Theta/2))$ maps $(0, \pi)$ bijectively onto $(1, \pi/2)$ (`existsUnique_arcCentralAngle_of_mem_Ioo`), so a root $\Theta^* \in (0, \pi)$ exists if and only if $0 < \overline{W}_\Omega / v_0 < (\pi - 2)/(\pi + 2)$ (`existsUnique_arcCentralAngle_of_windRatio`, `not_exists_arcCentralAngle_of_ge_pi_div_two`). In addition, `Main.tex:1739, 1787` parameterizes the circular-arc half-width by the diagonal chord length $d = L_0 = \sqrt{2}\,L$, whereas `Main.tex:1878` writes $2L$ in place of $L_0 = \sqrt{2}\,L$ (`arcBandwidth_chord_eq_sqrt_two_mul`).

## Source & Attribution

- **Title**: *A Surrogate Framework for General Cruise-Phase Optimization of Commercial Aircraft*
- **Author(s)**: Amin Jafarimoghaddam, Manuel Soler, María Cerezo-Magaña
- **Copyright**: Copyright © 2025 Amin Jafarimoghaddam, Manuel Soler, María Cerezo-Magaña (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.00972 (`arXiv:2509.00972v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized under standard Lean axioms**:
  - Composite inviscid wind-field primitives (uniform flow, regularized point vortices, regularized dipoles, and regularized point sources/sinks), exact potentials/gradients, and closed-form planar divergence formulas (Section 2.1).
  - Elliptical flight-sensitive area metrics (`SO(2)` rotation matrices, positive-definite quadratic metric tensors, soft and exponential hard penalty functions, exact gradients, and covariance-eigenvector orientation) (Section 2.2 and Supplementary Section D.1).
  - State monotonicity, stationary throttle balance, and the local exponential stability / turnpike theorem for cruise airspeed (Section 3, Theorem 3.1), instantiated on a physical cruise aircraft model.
  - Quasi-steady surrogate optimal control formulation in Mayer form via `Dynamics.pontryaginHamiltonian` and `Dynamics.bolzaCost`, optimal heading condition, Zermelo–obstacle Riccati ODE for `q = tan χ`, mass-costate elimination, compact `q`-form speed stationarity, boundary-arc exit continuity, and throttle reconstruction (Sections 4.1–4.4 and Supplementary Sections D.5–D.6).
  - Minimum-fuel mass-costate Carathéodory/classical solution and exponential bounds (Section 4.3.1 A, Theorem 4.2) and strict convexity of the minimum-fuel Hamiltonian with respect to airspeed (Theorem 4.1), instantiated on a commercial cruise trajectory.
  - Minimum-time bang-bang optimal speed `v* = v_max` (Section 4.3.1 B, Theorem 4.3) and constant-wind closed-form optimal heading `χ₀` and optimal flight time `t_f*`, together with global minimum-time optimality among admissible trajectories (Theorem 4.4).
  - Coordinated-turn bank-angle relation and fourth-order secant approximation (Appendix A), International Standard Atmosphere (ISA) relations, Cavcar–Cavcar compressible drag polar, thrust/SFC equations, Boeing 767-300ER constants (Appendix B, Table 1), and circular-arc bandwidth averaging bounds and `L∞` wind normalization (Supplementary Section E).
- **Outside analytical formalization scope**:
  - Empirical numerical simulations comparing SQP shooting (`fmincon` + RK3) against direct transcription (Section 5, Table 2, Figures 1–3) and numerical Monte Carlo PDF experiments (Supplementary Section E.2, Figures 4–5).

## Module Map

| Source Section (`Main.tex`) | Lean Module | Key Results Formalized |
|:--- |:--- |:--- |
| Sec. 2.1–2.2, Supp. Sec. D.1 | `Papers/arxiv_2509_00972/WindAndObstacles.lean` | Composite wind velocity, vortex skew-gradient & zero divergence, dipole/source gradients & divergence formulas, `SO(2)` elliptical metric `PosDef`, soft/hard penalties & gradients |
| Sec. 3, Assumptions 1–2, Thm. 3.1 | `Papers/arxiv_2509_00972/Turnpike.lean` | Monotonicity of `(x, y, m)`, stationary throttle identity, 1D ODE local exponential stability, cruise speed turnpike theorem & physical witness |
| Sec. 4.1–4.4, Supp. Sec. D.5–D.6 | `Papers/arxiv_2509_00972/SurrogateHamiltonian.lean` | Mayer surrogate dynamics & cost, pseudo-Hamiltonian, heading stationarity, Zermelo–obstacle Riccati ODE, `λ_m` elimination, compact `q`-form speed stationarity, boundary-arc exit & throttle reconstruction |
| Sec. 4.3.1 A, Assumptions 4–6, Thm. 4.1 & Thm. 4.2 | `Papers/arxiv_2509_00972/MinimumFuel.lean` | Carathéodory & classical uniqueness for `λ_m(t)`, sharp exponential bounds, sign of `P(t)`, strict convexity of minimum-fuel Hamiltonian, commercial cruise witnesses |
| Sec. 4.3.1 B, Assumption 4.1, Thm. 4.3 & Thm. 4.4 | `Papers/arxiv_2509_00972/MinimumTime.lean` | Bang-bang maximum speed `v* = v_max`, constant-wind closed-form `χ₀` and `t_f*`, global minimum-time optimality, quadrant boundary counterexamples |
| Appendix A, Appendix B (Table 1), Supp. Sec. E | `Papers/arxiv_2509_00972/AerodynamicsAndBandwidth.lean` | Bank-angle `tan μ = v² / (r g)` & fourth-order `sec μ` bound, ISA atmosphere, Cavcar–Cavcar drag polar, Boeing 767-300ER constants, existence/uniqueness of circular-arc angle `Θ* ∈ (0, π)`, bandwidth strip & `L∞` wind scaling |
| Umbrella module | `Papers/arxiv_2509_00972.lean` | Re-exports all six modules under `namespace Papers.arxiv_2509_00972` |
