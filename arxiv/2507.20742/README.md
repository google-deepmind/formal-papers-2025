# Continuity Norm Framework for the Evolution of Nonsingular Matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Machine-checked Lean 4 formalization of **arXiv:2507.20742v1** (*"Continuity Norm Framework for the Evolution of Nonsingular Matrices"*).

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of **arXiv:2507.20742v1** (*"Continuity Norm Framework for the Evolution of Nonsingular Matrices"*, by L. Yıldız, D. Kaykı, and E. Güdekli), together with their exact Lean 4 repairs and compiling counterexamples.

---

### 1. Feedback Form in the Determinant Evolution Theorem (Section 3.3, Eqs. (10)–(11))

#### Source Statement (`arXiv:2507.20742v1`)

In Section 3.3, the **Determinant Evolution Theorem** considers a differentiable and invertible $n \times n$ matrix $M(t)$ evolving under
$$\frac{d}{dt} M(t) = A(t)M(t) + M(t)B(t) + f[M(t)] \quad \text{with } f[M(t)] = \gamma \det[M(t)] I,$$
and states that the determinant satisfies (Eq. (11), restated in Eq. (25))
$$\frac{d}{dt} \det[M(t)] = \det[M(t)] \left( \mathrm{Tr}[A(t) + B(t)] + \gamma n \det[M(t)] \right),$$
justifying this in Eq. (10) by writing $\mathrm{Tr}[M^{-1}(t) f[M(t)]] = \gamma \det[M(t)] \mathrm{Tr}[I] = \gamma n \det[M(t)]$. (Note also that Eq. (2) in Section 1.3 introduces $f[M(t)] = \gamma \det M(t) M^{-1}(t)$, which yields $\mathrm{Tr}[M^{-1}(t) f[M(t)]] = \gamma \det[M(t)] \mathrm{Tr}[M^{-2}(t)]$.)

#### Note

When $f[M(t)] = \gamma \det[M(t)] I$ (`scalarDetFeedback`), multiplying on the left by $M^{-1}(t)$ gives $M^{-1}(t) f[M(t)] = \gamma \det[M(t)] M^{-1}(t)$, whose trace is
$$\gamma \det[M(t)] \mathrm{Tr}[M^{-1}(t)]$$
rather than $\gamma n \det[M(t)]$ unless $\mathrm{Tr}[M^{-1}(t)] = n$ (for instance when $M(t) = I$). By contrast, the Bernoulli ODE
$$\frac{d}{dt} \det[M(t)] = \det[M(t)] \left( \mathrm{Tr}[A(t) + B(t)] + \gamma n \det[M(t)] \right)$$
holds identically when the intrinsic feedback is matrix-proportional,
$$f[M(t)] = \gamma \det[M(t)] M(t)$$
(`radialFeedback`), for which $M^{-1}(t) f[M(t)] = \gamma \det[M(t)] I$ and $\mathrm{Tr}[M^{-1}(t) f[M(t)]] = \gamma n \det[M(t)]$.

#### Counterexample and Lean Repair

- **Compiling counterexample**: [`counterexample_scalarDetFeedback_det_ode`](Papers/arxiv_2507_20742/Witnesses.lean) exhibits the exact analytic trajectory
  $$M(t) = \begin{bmatrix} \frac{2}{2 - e^t} & 0 \\ 0 & \frac{e^t}{2 - e^t} \end{bmatrix} \in \mathrm{GL}(2, \mathbb{R}) \quad \text{for } t \in \left(-\frac{1}{2}, \frac{1}{2}\right),$$
  which solves $M'(t) = A(t)M(t) + M(t)B(t) + \gamma \det[M(t)] I_2$ with $A(t) = B(t) = 0$ and $\gamma = 1$ on the open interval $(-1/2, 1/2)$, has $\det M(0) = 2$, and satisfies
  $$\left.\frac{d}{dt}\det M(t)\right|_{t=0} = 6 \neq 8 = \det M(0) \left( \mathrm{Tr}[A(0) + B(0)] + \gamma \cdot 2 \cdot \det M(0) \right).$$
- **Amended Lean theorems**:
  - [`det_evolution_of_radialFeedback`](Papers/arxiv_2507_20742/DeterminantDynamics.lean) and [`det_evolution_within_of_radialFeedback`](Papers/arxiv_2507_20742/DeterminantDynamics.lean) prove the exact Bernoulli ODE (Eqs. (11) and (25)) for $f[M] = \gamma \det[M] M$ (even without invertibility hypotheses).
  - [`det_evolution_of_scalarDetFeedback`](Papers/arxiv_2507_20742/DeterminantDynamics.lean) proves the exact identity $\frac{d}{dt}\det[M(t)] = \det[M(t)](\mathrm{Tr}[A(t)+B(t)] + \gamma \det[M(t)] \mathrm{Tr}[M^{-1}(t)])$ for $f[M] = \gamma \det[M] I$.
  - [`det_evolution_of_singularFeedback`](Papers/arxiv_2507_20742/DeterminantDynamics.lean) proves $\frac{d}{dt}\det[M(t)] = \det[M(t)](\mathrm{Tr}[A(t)+B(t)] + \gamma \det[M(t)] \mathrm{Tr}[M^{-2}(t)])$ for Eq. (2)'s $f[M] = \gamma \det[M] M^{-1}$.

---

### 2. Piecewise Derivative, Corners, and Sign of the Logarithmic Lyapunov Candidate (Sections 3.1 & 3.6, Remark 1)

#### Source Statement (`arXiv:2507.20742v1`)

In Sections 3.1 and 3.6 (and Remark 1), the authors define the Lyapunov candidate
$$V(t) := \left|\log \det[M(t)]\right|$$
and state that
$$\frac{dV}{dt} = \frac{1}{\det[M(t)]} \cdot \frac{d}{dt} \det[M(t)] = \mathrm{Tr}[A(t) + B(t)] + \gamma n \det[M(t)],$$
concluding in the main text and Remark 1 that under $\mathrm{Tr}[A(t) + B(t)] < 0$ and $\gamma > 0$, $\frac{dV}{dt}$ is negative-definite and ensures asymptotic decay toward $\det M = 1$.

#### Note

1. **Missing sign factor on $0 < \det[M(t)] < 1$**: The formula $\mathrm{Tr}[A(t) + B(t)] + \gamma n \det[M(t)]$ is $\frac{d}{dt} \log \det[M(t)]$, not $\frac{d}{dt} |\log \det[M(t)]|$. When $\det[M(t)] > 1$, $\log \det[M(t)] > 0$ so $\frac{dV}{dt} = +(\mathrm{Tr}[A(t)+B(t)] + \gamma n \det[M(t)])$; when $0 < \det[M(t)] < 1$, $\log \det[M(t)] < 0$ so $\frac{dV}{dt} = -(\mathrm{Tr}[A(t)+B(t)] + \gamma n \det[M(t)])$.
2. **Non-differentiability on the equilibrium hypersurface $\det[M(t)] = 1$**: Whenever a smooth trajectory crosses $\det[M(t)] = 1$ transversely ($\frac{d}{dt}\det[M(t)] \neq 0$), $t \mapsto |\log \det[M(t)]|$ has unequal one-sided derivatives $\pm \left.\frac{d}{dt}\det[M(t)]\right.$ and is not differentiable at $t$.
3. **Failure of negative-definiteness under $\mathrm{Tr}[A+B] < 0$ and $\gamma > 0$**:
   - On $\{\det M > 1\}$, when $\gamma > 0$ and $\det[M(t)] > -\frac{\mathrm{Tr}[A(t)+B(t)]}{\gamma n}$, the positive quadratic feedback $+\gamma n \det[M(t)]$ exceeds $|\mathrm{Tr}[A(t)+B(t)]|$, giving $\frac{dV}{dt} > 0$ (repelling away from $\det M = 1$).
   - On $\{0 < \det M < 1\}$, whenever $\det[M(t)] < -\frac{\mathrm{Tr}[A(t)+B(t)]}{\gamma n}$, the log-determinant derivative is negative and therefore $\frac{dV}{dt} = -(\mathrm{Tr}[A(t)+B(t)] + \gamma n \det[M(t)]) > 0$ (driving $\det M(t)$ toward $0$ rather than $1$).

#### Counterexamples and Lean Repair

- **Compiling counterexamples**:
  - [`counterexample_lyapunov_sub_unit_deriv`](Papers/arxiv_2507_20742/Witnesses.lean): $M(t) = (4 + 5 e^{t/2})^{-1/2} I_2 \in \mathrm{GL}(2, \mathbb{R})$ solves $M'(t) = A(t)M(t) + M(t)B(t) + \gamma \det[M(t)] M(t)$ globally on $\mathbb{R}$ with $A = -\frac{1}{4} I_2$ ($\mathrm{Tr}[A+B] = -\frac{1}{2} < 0$), $B = 0$, $\gamma = 1 > 0$, and $0 < \det M(0) = \frac{1}{9} < 1$; at $t = 0$, $\mathrm{Tr}[A(0)+B(0)] + \gamma n \det M(0) = -\frac{5}{18} < 0$ whereas $V'(0) = +\frac{5}{18} > 0$.
  - [`counterexample_lyapunov_super_unit_positive_deriv`](Papers/arxiv_2507_20742/Witnesses.lean): $M(t) = (4 - \frac{15}{4} e^{t/2})^{-1/2} I_2 \in \mathrm{GL}(2, \mathbb{R})$ solves the same ODE on $(-1, 1/10)$ with $\mathrm{Tr}[A+B] = -\frac{1}{2} < 0$, $\gamma = 1 > 0$, and $\det M(0) = 4 > 1$, yielding $V'(0) = +\frac{15}{2} > 0$.
  - [`counterexample_lyapunov_not_differentiable_at_one`](Papers/arxiv_2507_20742/Witnesses.lean): $M(t) = (4 - 3 e^{t/2})^{-1/2} I_2 \in \mathrm{GL}(2, \mathbb{R})$ solves the same ODE on $(-1, 1/4)$ with $\mathrm{Tr}[A+B] = -\frac{1}{2} < 0$, $\gamma = 1 > 0$, and $\det M(0) = 1$, crossing $\det M(0) = 1$ transversely and failing to be differentiable at $t = 0$.
- **Amended Lean theorems**:
  - [`hasDerivAt_lyapunovDetCandidate_of_det_gt_one`](Papers/arxiv_2507_20742/DeterminantDynamics.lean) and [`lyapunov_decay_of_det_gt_one`](Papers/arxiv_2507_20742/DeterminantDynamics.lean) establish the exact derivative and decay equivalence $V'(t) < 0 \iff \mathrm{Tr}[A(t)+B(t)] + \gamma n \det[M(t)] < 0$ on $\{\det M(t) > 1\}$.
  - [`hasDerivAt_lyapunovDetCandidate_of_det_lt_one`](Papers/arxiv_2507_20742/DeterminantDynamics.lean) and [`lyapunov_decay_of_det_lt_one`](Papers/arxiv_2507_20742/DeterminantDynamics.lean) establish the exact sign-flipped derivative and decay equivalence $V'(t) < 0 \iff \mathrm{Tr}[A(t)+B(t)] + \gamma n \det[M(t)] > 0$ on $\{0 < \det M(t) < 1\}$.
  - [`not_differentiableAt_lyapunovDetCandidate_of_det_eq_one`](Papers/arxiv_2507_20742/DeterminantDynamics.lean) proves non-differentiability of $V$ at every transverse crossing of $\det M(t) = 1$.

---

### 3. Scope of Theorem 1 (Linear vs. Nonlinear Evolution and Finite-Time Blowup; Section 1.5 & Appendix A)

#### Source Statement (`arXiv:2507.20742v1`)

In Section 1.5, Theorem 1 cites Eq. (4) ($\frac{dM}{dt} = A(t)M(t)$) while introducing matrices $A(t), B(t)$ and stating that solutions exist uniquely and continuously on $[t_0, t_f]$ provided $\|M(t)\|_c$ remains finite. Appendix A proves Theorem 1 specifically for the **linear** two-sided system $\frac{dM}{dt} = A(t)M(t) + M(t)B(t)$ without nonlinear feedback, treating $\|M(t)\|_c < \infty$ in Step 4 as a derived consequence of continuity of $A, B$ on $[t_0, t_f]$.

#### Formalization Note and Boundary Witness

- For the linear two-sided equation $\frac{dM}{dt} = A(t)M(t) + M(t)B(t)$ with $A, B$ continuous on $[t_0, t_f]$ and $|\det M_0| > 0$, existence, uniqueness, uniform determinant positivity $|\det M(t)| > \delta' > 0$, and finiteness of both $\|M(t)\|_c$ and $\|M(t)\|_C$ hold unconditionally on $[t_0, t_f]$ without requiring a prior bound on $\|M(t)\|_c$ ([`theorem_1_existence_and_uniqueness`](Papers/arxiv_2507_20742/EvolutionODE.lean)).
- Conversely, when the superlinear feedback $f[M(t)] = \gamma \det[M(t)] M(t)$ with $\gamma > 0$ and $\det M_0 > 0$ is included (even with $A = B = 0$), solutions blow up at the finite time $t_* = t_0 + \frac{1}{\gamma n \det M_0}$ ([`nonlinear_feedback_finite_time_blowup`](Papers/arxiv_2507_20742/DeterminantDynamics.lean); concrete $2 \times 2$ witness [`witness_nonlinear_blowup_fin2`](Papers/arxiv_2507_20742/Witnesses.lean)), whereas opposite-sign feedback $\gamma \det M_0 \le 0$ guarantees global nonsingularity across $[t_0, t_f]$ ([`repulsive_feedback_det_lower_bound`](Papers/arxiv_2507_20742/DeterminantDynamics.lean)).

## Source & Attribution

- **Title**: Continuity Norm Framework for the Evolution of Nonsingular Matrices
- **Authors**: L. Yıldız, D. Kaykı, and E. Güdekli (Department of Physics, Faculty of Science, Istanbul University)
- **Copyright**: Copyright © 2025 L. Yıldız, D. Kaykı, and E. Güdekli (retained under the Creative Commons Attribution 4.0 International License)
- **Source**: [https://arxiv.org/abs/2507.20742](https://arxiv.org/abs/2507.20742) — formalized version: **arXiv:2507.20742v1** (submitted 2025-07-28; latest version `v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Section 5 of the Creative Commons Attribution 4.0 International Public License ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), the original source material and this adapted formalization are provided as-is without warranties of any kind, whether express, implied, statutory, or otherwise.
- **Modifications & Adaptation Notice**: The Lean 4 source files (`Papers/arxiv_2507_20742.lean` and `Papers/arxiv_2507_20742/*.lean`) and companion notes (`Papers/arxiv_2507_20742/README.md`) are an AI-generated mathematical formalization adapted from `arXiv:2507.20742v1`, translating the paper's definitions, differential equations, analytical derivations, and quantum level-crossing applications into Lean 4 (together with sharp theorem repairs and counterexamples documented in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Axiom basis**: Verified in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.
- **Analytical & physical scope**: All formalizable definitions, inequalities, matrix differential equations, Bernoulli determinant formulas, Lyapunov candidate derivatives, and closed-form quantum evolution identities in Sections 1–5 and Appendix A of `arXiv:2507.20742v1` are formalized on genuine finite-dimensional real and complex matrices (`Matrix n n ℝ`, `Matrix n n ℂ`), unitary groups (`Matrix.unitaryGroup n ℂ`), and Hilbert spaces (`EuclideanSpace ℂ n`). The illustrative numerical plots in Section 5 (Figures 1–3) are verified through their exact underlying analytical formulas and oscillation/touching identities rather than numerical plotting routines.
- **Statement discrepancies & repairs**: Two mathematical discrepancies in `arXiv:2507.20742v1` (the feedback form in the Determinant Evolution Theorem, Eqs. (10)–(11), and the derivative sign, corners, and negative-definiteness conditions of the logarithmic Lyapunov candidate in Sections 3.1 & 3.6 and Remark 1), together with a scope note on Theorem 1 and finite-time blowup under positive superlinear feedback, are documented in `## Formalization Notes` alongside sharp repaired Lean theorems and compiling analytical counterexamples on `GL(2, ℝ)` trajectories.

## Section-to-Module Mapping

| Source Section / Item | Formalized Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| **Sec. 1.1–1.2**, Eq. (1) | Continuity functional $C[M(t)] = \lvert\det M(t)\rvert + \alpha (\frac{d}{dt}\det M(t))^2$, regularity, compact-interval bounds, and failure of homogeneity, subadditivity, and definiteness | [Defs.lean](Papers/arxiv_2507_20742/Defs.lean): `continuityFunctional`, `continuousOn_continuityFunctional`, `exists_bound_continuityFunctional`, `not_homog_continuityFunctional`, `not_subadd_continuityFunctional`, `not_definite_continuityFunctional` |
| **Sec. 1.3**, Eqs. (2)–(3) | Singular feedback $f[M] = \gamma \det(M) M^{-1}$, Tikhonov-regularized feedback $f_\epsilon[M] = \gamma \det(M)(M^\top M + \epsilon I)^{-1} M^\top$, positive definiteness of $M^\top M + \epsilon I$, $C^m$ smoothness, and $\epsilon \to 0^+$ limit | [Defs.lean](Papers/arxiv_2507_20742/Defs.lean): `singularFeedback`, `regularizedFeedback`, `posDef_transpose_mul_add_smul_one`, `isUnit_transpose_mul_add_smul_one`, `contDiff_regularizedFeedback`, `tendsto_regularizedFeedback_nhdsWithin_zero` |
| **Sec. 1.4–1.5, 3.5, App. A**, Eq. (4), Eq. (14), Thm. 1 | Time-ordered Dyson propagator solutions to $\frac{dM}{dt} = A(t)M(t)$ and $\frac{dM}{dt} = A(t)M(t) + M(t)B(t)$, compact-interval uniqueness, exact Liouville determinant formula, uniform determinant lower bound, trace-integral bound, and continuity norm finiteness | [EvolutionODE.lean](Papers/arxiv_2507_20742/EvolutionODE.lean): `leftEvolutionSol`, `twoSidedPropagatorSol`, `eqOn_twoSidedPropagatorSol_of_hasDerivWithinAt`, `existsUnique_twoSidedPropagatorSol`, `det_twoSidedPropagatorSol`, `exists_pos_abs_det_twoSidedPropagatorSol`, `exists_bound_abs_integral_trace`, `theorem_1_existence_and_uniqueness` |
| **Sec. 1.6, 4.3**, Eqs. (22)–(23) | Pauli matrices $\sigma_x, \sigma_z$, driven two-level Hamiltonian $\Delta(t)\sigma_x + \epsilon(t)\sigma_z$, level-crossing Hamiltonian, Pauli decomposition, and determinant identities | [Hamiltonians.lean](Papers/arxiv_2507_20742/Hamiltonians.lean): `pauliX`, `pauliZ`, `drivenTwoLevelHam`, `det_drivenTwoLevelHam`, `drivenTwoLevelReal`, `levelCrossingHam`, `levelCrossingReal`, `det_levelCrossingHam`, `continuityFunctional_levelCrossingReal_pos` |
| **Sec. 3.1, 3.6**, Rem. 1 | Logarithmic Lyapunov candidate $V(t) = \lvert\log \det M(t)\rvert$, piecewise derivatives on $\{\det M > 1\}$ and $\{0 < \det M < 1\}$, non-differentiability corners at $\det M = 1$, and decay criteria | [DeterminantDynamics.lean](Papers/arxiv_2507_20742/DeterminantDynamics.lean): `lyapunovDetCandidate`, `hasDerivAt_log_det_of_radialFeedback`, `hasDerivAt_lyapunovDetCandidate_of_det_gt_one`, `hasDerivAt_lyapunovDetCandidate_of_det_lt_one`, `not_differentiableAt_lyapunovDetCandidate_of_det_eq_one`, `lyapunov_decay_of_det_gt_one`, `lyapunov_decay_of_det_lt_one` |
| **Sec. 3.2**, Eq. (5) | Continuity norm $\Vert M(t)\Vert_C = \Vert M^{-1}(t)\frac{dM(t)}{dt}\Vert$ in operator and Frobenius norms, submultiplicativity, $\mathrm{GL}(n)$ left-invariance, $\mathrm{U}(n)$ right-invariance, and compact-interval bounds | [Defs.lean](Papers/arxiv_2507_20742/Defs.lean): `continuityNormOp`, `continuityNormFrob`, `continuityNormOp_const_mul`, `continuityNormFrob_mul_unitary`, `exists_bound_continuityNormOp`, `exists_bound_continuityNormFrob` |
| **Sec. 3.3–3.4, 5.1**, Eqs. (6)–(13), (25), Det. Evol. Thm. | Jacobi's formula, Bernoulli determinant ODE for $f[M] = \gamma \det(M) M$, exact trace-inverse/adjugate ODEs for $f[M] = \gamma \det(M) I$ and $f_\epsilon[M]$, closed-form Bernoulli solution, $O((\det M_0)^2)$ near-singularity linearization bound, repulsive stabilization, and finite-time blowup | [DeterminantDynamics.lean](Papers/arxiv_2507_20742/DeterminantDynamics.lean): `jacobi_formula`, `det_evolution_of_radialFeedback`, `det_evolution_of_scalarDetFeedback`, `det_evolution_of_singularFeedback`, `det_evolution_of_regularizedFeedback`, `bernoulli_det_solution`, `near_singularity_det_linearization_bound`, `repulsive_feedback_det_lower_bound`, `nonlinear_feedback_finite_time_blowup` |
| **Sec. 4.1–4.4, 5.2–5.3**, Eqs. (15)–(24), (26), Figs. 1–3 | State and operator Schrödinger equations, unitarity $U(t) \in \mathrm{U}(n)$, state-norm preservation, exact $\det U(t) = \exp(-\frac{i}{\hbar}\int_{t_0}^t \mathrm{Tr}[\hat{H}(\tau)]\,d\tau)$, level crossings $E_1(t)E_2(t) = \Delta^2$, cosine phase bounds, and stationary-point identities | [QuantumSystems.lean](Papers/arxiv_2507_20742/QuantumSystems.lean): `quantumEvolutionOp`, `schrodinger_operator_deriv_eq`, `quantumEvolutionOp_mem_unitaryGroup`, `quantumStateVec`, `schrodinger_state_deriv_eq`, `norm_quantumStateVec_eq`, `det_quantumEvolutionOp_eq_exp`, `re_det_quantumEvolutionOp_eq_cos`, `quantumEvolutionOp_levelCrossingHam_unitary_at_crossing`, `continuityFunctional_eq_abs_det_of_deriv_zero` |
| **Non-Vacuity & Discrepancy Witnesses** | Concrete $\mathrm{GL}(2, \mathbb{R})$ and $\mathrm{U}(2)$ evolutions and compiling analytical counterexamples | [Witnesses.lean](Papers/arxiv_2507_20742/Witnesses.lean): `witness_twoSidedPropagatorSol_nondegenerate`, `witness_bernoulli_and_repulsive_feedback`, `witness_levelCrossing_unitary_evolution`, `witness_regularizedFeedback_singular_and_limit`, `counterexample_scalarDetFeedback_det_ode`, `counterexample_lyapunov_sub_unit_deriv`, `counterexample_lyapunov_super_unit_positive_deriv`, `counterexample_lyapunov_not_differentiable_at_one`, `witness_nonlinear_blowup_fin2` |
