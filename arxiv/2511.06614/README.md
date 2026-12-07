# Formalization of `arXiv:2511.06614v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical derivations, differentiability proofs, boundary-transition analysis, spike encodings, and analytical PDE identities from Ruyin Wan, George Em Karniadakis, and Panos Stinis, *From LIF to QIF: Toward Differentiable Spiking Neurons for Scientific Machine Learning* (`arXiv:2511.06614v1`).

## Formalization Notes

All main analytical derivations, smoothness claims, boundary-continuity arguments, and exact PDE identities in Ruyin Wan, George Em Karniadakis, and Panos Stinis, *From LIF to QIF: Toward Differentiable Spiking Neurons for Scientific Machine Learning* (`arXiv:2511.06614v1`), hold as stated. Four minor typographical, boundary-index, or first-order transition conventions in `manuscript.tex` are noted below together with their formal counterparts.

### 1. Last-Index Term in the Multi-Input Arrival-Time Sensitivity (Section 3.3.3)

- **Source location**: `manuscript.tex` (`arXiv:2511.06614v1`), Section 3.3.3, Eqs. (20) and (21), lines 386–396.
- **Note**: For $m$ ordered pre-synaptic spikes ($k \in \{1, \dots, m\}$), the source writes
  $$\frac{\partial \psi_m}{\partial t_{i_k}} = P_{k+1:m} A_k - P_{k+2:m} A_{k+1}$$
  without explicitly specifying the boundary convention for $A_{m+1}$ when $k = m$. Because there are only $m$ arriving spikes, $A_{m+1}$ is out of range; setting $A_{m+1} := 0$ gives $\partial \psi_m / \partial t_{i_m} = A_m$ and $\partial t_{\mathrm{sp}} / \partial t_{i_m} = 1 - A_m$, matching the single-input formula (Eq. 13) when $m = 1$.
- **Formalization**: `qifStepGain` extends $A_k$ by $0$ for $k \ge m + 1$, `hasDerivAt_qifPostPhase_last_time` and `hasDerivAt_multiInputSpikeTime_time` prove the unified formulas for all indices, and `multiInput_last_index_errata_counterexample` (`Papers/arxiv_2511_06614/SpikeTiming.lean`) proves that any nonzero choice $A_{m+1} \neq 0$ contradicts the true derivative at $m = 1$.

### 2. Sign Typography in the Post-Reset Value-Continuity Display (Section 3.3.5)

- **Source location**: `manuscript.tex` (`arXiv:2511.06614v1`), Section 3.3.5(i), line 471.
- **Note**: When evaluating $t_{\mathrm{ps}}$ at $k = n_{\mathrm{trial}}$ as $V(T) \to -\infty$, the intermediate expression writes
  $$T + (k - k)\phi_\Theta - H(\Phi(-\infty), u) = T + \Phi(\Phi^{-1}(0) + u) = T + \Phi(-\infty) = T,$$
  flipping the minus sign before $\Phi(\cdots)$ to a plus sign; because $\Phi(-\infty) = 0$, the resulting limit $T$ is unaffected.
- **Formalization**: `tendsto_pseudoSpikeTime_atBot` (`Papers/arxiv_2511_06614/Pseudospike.lean`) proves $\lim_{V_T \to -\infty} t_{\mathrm{ps}}(T, \tau_m, I_0, k, k, \Phi(V_T), u) = T$ directly.

### 3. First-Order Boundary Identification $t_{i_k} = T - \varepsilon$ (Section 3.3.5)

- **Source location**: `manuscript.tex` (`arXiv:2511.06614v1`), Section 3.3.5(ii), lines 507–516.
- **Note**: Substituting $t_{i_k} = T - \varepsilon$ alongside $\varepsilon = T - t_{\mathrm{ord}}$ into $t_{\mathrm{ord}} = t_{i_k} + \phi_\Theta - H(\phi_T - \varepsilon, u)$ is a first-order transition identification ($\partial t_{i_k} / \partial p = -\partial \varepsilon / \partial p = \partial t_{\mathrm{ord}} / \partial p$) rather than an exact pointwise equality for finite $V$ (where $H(\cdot, u) < \phi_\Theta$ forces $t_{i_k} < t_{\mathrm{ord}}$ strictly).
- **Formalization**: `ordinary_boundary_gradient_balance` (`Papers/arxiv_2511_06614/Pseudospike.lean`) states the exact implicit differentiation with explicit pre-spike arrival curve $t_{\mathrm{in}}(p)$ satisfying $\partial t_{\mathrm{in}} / \partial p = \partial t_{\mathrm{ord}} / \partial p$, and `ordinary_boundary_gradient_balance_witness` proves joint satisfiability on a non-constant smooth trajectory.

### 4. Boundary Condition Typography for the (2+1)D Beltrami Flow (Section 4.3.3)

- **Source location**: `manuscript.tex` (`arXiv:2511.06614v1`), Section 4.3.3, line 890.
- **Note**: For the exact (2+1)D Beltrami vortex solution $u(x, y, t) = -\cos(x)\sin(y)e^{-2t}$, $v(x, y, t) = \sin(x)\cos(y)e^{-2t}$ on $[-1, 1]^2 \times [0, 1]$, line 890 prints $v(\pm 1, y, t) = \pm \cos(1)\cos(y)e^{-2t}$ with $\cos(1)$ in place of $\sin(1)$, which disagrees with the initial condition $v(x, y, 0) = \sin(x)\cos(y)$ at $(x, y, t) = (1, 0, 0)$ since $\sin(1) \neq \cos(1)$.
- **Formalization**: `beltrami_initial_and_boundary` (`Papers/arxiv_2511_06614/RegressionEncoding.lean`) proves the exact boundary identities $v(\pm 1, y, t) = \pm \sin(1)\cos(y)e^{-2t}$, `beltrami_navier_stokes_equations` verifies the incompressible Navier–Stokes PDEs, and `beltrami_boundary_typo_counterexample` proves $v(1, 0, 0) \neq \cos(1)\cos(0)e^0$.

## Source & Attribution

- **Title**: *From LIF to QIF: Toward Differentiable Spiking Neurons for Scientific Machine Learning*
- **Author(s)**: Ruyin Wan, George Em Karniadakis, Panos Stinis
- **Copyright**: Copyright © 2025 Ruyin Wan, George Em Karniadakis, Panos Stinis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.06614 (`arXiv:2511.06614v1`); arXiv cs.NE (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems in `Papers.arxiv_2511_06614` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external axiomatized pillars.

The formalization covers all analytical definitions, derivations, smoothness theorems, gradient formulas, boundary continuity proofs, and exact PDE identities in Sections 2–4 of `arXiv:2511.06614v1`. Empirical training experiments and numerical benchmark error tables in Section 4 (such as simulated training loss curves and test RMSE/relative $L_2$ statistics) are experimental measurements rather than mathematical theorems and are therefore outside the formal scope.

## Module Map

| Module | Source Sections | Summary |
|:--- |:--- |:--- |
| [`PhaseDynamics.lean`](Papers/arxiv_2511_06614/PhaseDynamics.lean) | Sections 3.1, 3.3.1 | QIF and LIF membrane equations, equilibrium analysis, phase map $\Phi : \mathbb{R} \to (0, \phi_\Theta)$ and inverse $\Phi^{-1}$, unit phase speed $\dot{\phi}(t) = 1$, and smooth phase transition curve $H(\phi, w)$ with partial derivatives. |
| [`SpikeTiming.lean`](Papers/arxiv_2511_06614/SpikeTiming.lean) | Sections 3.3.2, 3.3.3 | Single-input and multi-input ordinary spike-time formulas, recursive pre- and post-jump phases $(\xi_k, \psi_k)$, and exact chain-rule sensitivities with respect to synaptic weights and input spike times. |
| [`Pseudospike.lean`](Papers/arxiv_2511_06614/Pseudospike.lean) | Sections 3.3.4, 3.3.5 | Post-trial pseudospike dynamics, fixed-point existence for the one-shot normalized presynaptic rate-coupling equation, value continuity ($t_{\mathrm{ps}} \to T$ as $V(T) \to \pm\infty$), and gradient continuity across the ordinary-to-pseudospike transition at $t = T$. |
| [`RegressionEncoding.lean`](Papers/arxiv_2511_06614/RegressionEncoding.lean) | Sections 2.2, 3.4, 4.3 | DeepONet branch-trunk evaluation, Gaussian receptive field (GRF) and direct affine input encodings, multi-channel chain rule, two-neuron temporal-difference output readout, and exact analytical solutions for the 1D Poisson and (2+1)D incompressible Beltrami flow benchmarks. |
