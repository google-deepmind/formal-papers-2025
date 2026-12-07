# A Fundamental Bound for Robust Quantum Gate Control (`arXiv:2507.01215v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Robert L. Kosut, Daniel A. Lidar, and Herschel Rabitz**, *"A Fundamental Bound for Robust Quantum Gate Control"*, `arXiv:2507.01215v2`.

## Source & Attribution

- **Title**: *A Fundamental Bound for Robust Quantum Gate Control*
- **Author(s)**: Robert L. Kosut, Daniel A. Lidar, Herschel Rabitz
- **Copyright**: Copyright © 2025 Robert L. Kosut, Daniel A. Lidar, Herschel Rabitz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.01215 (`arXiv:2507.01215v2`); arXiv quant-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Three minor display-equation discrepancies were noted while formalizing `final.tex` (`arXiv:2507.01215v2`). None of these affects the main Theorem 1 fidelity lower bound or any downstream results; each is accompanied in Lean by a compiling counterexample on canonical complex matrix carriers satisfying all standing assumptions, together with the exact repaired statement proved in full:

1. **Section 4.1, Equation (28) (`final.tex:1449–1455`, `arXiv:2507.01215v2`)**:
   - *Source equation*: Line 1454 writes $\max_t \|H_S^{\mathrm{coh}}(t)\| + \sum_\alpha \|S_\alpha\|\,\|B_\alpha\| \ge \max_t \|H_{\mathrm{unc}}(t)\|$, where $H_{\mathrm{unc}}(t) = H_S^{\mathrm{coh}}(t) \otimes I_B + I_S \otimes H_B + H_{SB}$ (Equation (6), `final.tex:1150`) still retains $I_S \otimes H_B$. Whenever $H_S^{\mathrm{coh}} = 0$, $S_\alpha = 0$, $B_\alpha = 0$, and $H_B \ne 0$, the left-hand side is $0$ whereas $\|H_{\mathrm{unc}}(t)\| = \|H_B\| > 0$.
   - *Counterexample & sharp repair*: `Papers.arxiv_2507_01215.exists_counterexample_uncertaintyHamiltonian_norm_bound` (`AveragingBound.lean`) exhibits Hermitian Hamiltonians on `Fin 2 × Fin 2` over `[0, 1]` violating the literal Schrödinger-picture inequality. Replacing $H_{\mathrm{unc}}(t)$ on line 1454 with the interaction-picture uncertainty Hamiltonian $\widetilde{H}(t)$ (`interactionUncertaintyHam`, matching the interaction-picture uncertainty bound in Appendix B, `final.tex:2572`, which is the inequality actually used in the proof of Theorem 1) yields `Papers.arxiv_2507_01215.interactionUncertaintyHam_norm_le` (`AveragingBound.lean`), independent of $\|H_B\|$.

2. **Appendix A.2, Equation (60) (`final.tex:2288–2310`, `arXiv:2507.01215v2`)**:
   - *Source equation*: Under $F_{\mathrm{nom}} = 1$ (equivalently $U_S(T) = \phi W_S$ with $|\phi| = 1$), line 2306 writes $\widetilde{U}(T) = (W_S \otimes U_B(T))^\dagger U(T)$, omitting the conjugate global phase $\phi^*$ from substituting $U_S(T) = \phi W_S$ into $\widetilde{U}(T) = (U_S(T) \otimes U_B(T))^\dagger U(T)$ (compare the analogous phased expression at `final.tex:3125`, which includes $\phi^*$).
   - *Counterexample & sharp repair*: `Papers.arxiv_2507_01215.exists_counterexample_fid_nomactR_unrepaired` (`FidelityDistance.lean`) gives explicit Schrödinger propagators on `Fin 2 × Fin 2` with $U_S(1) = -W_S$ where the unphased equality fails. `Papers.arxiv_2507_01215.interactionUnitary_eq_star_phase` (`FidelityDistance.lean`) proves the exact identity $\widetilde{U}(T) = \phi^* (W_S \otimes U_B(T))^\dagger U(T)$, and `Papers.arxiv_2507_01215.bipartiteStateFidelity_eq_of_nominalFidelity_eq_one` confirms phase invariance of all state, worst-case, and average fidelities.

3. **Appendix C.2, Equation (96) (`final.tex:2874–2890`, `arXiv:2507.01215v2`)**:
   - *Source equation*: In the expansion of $G_\ell(t) = \Phi_S(t)^\dagger D_\ell \Phi_S(t)$ (lines 2882–2888), the left $U_S(t)$ factors omit the adjoint ${}^\dagger$ (writing $U_S(t) L_\ell U_S(t)$ rather than $U_S(t)^\dagger L_\ell U_S(t)$), and the transpose ${}^T$ on $M = U_S(t)^\dagger (L_\ell^\dagger L_\ell) U_S(t)$ is placed on the second Kronecker factor $I_S \otimes M^T + M \otimes I_S$ rather than the first ($I_S \otimes M + M^T \otimes I_S$). Moreover, when $H_S^{\mathrm{coh}}(t) \ne 0$ (`final.tex:2832, 2896`), differentiating $\vec{\rho}_S(t) = \Phi_S(t) V(t) \vec{\rho}_0$ leaves the coherent interaction term $-i \Phi_S(t)^\dagger A_{\mathrm{coh}}(t) \Phi_S(t)$ in $\dot{V}(t)$.
   - *Counterexamples & sharp repairs*: `Papers.arxiv_2507_01215.exists_counterexample_lindblad_intDissipator_unrepaired` and `Papers.arxiv_2507_01215.exists_counterexample_lindblad_ode_nonzero_coh` (`Extensions.lean`) refute the literal expansion and the $H_S^{\mathrm{coh}} = 0$ ODE for $H_S^{\mathrm{coh}} \ne 0$. `Papers.arxiv_2507_01215.lindbladIntDissipator_eq` and `Papers.arxiv_2507_01215.hasDerivWithinAt_lindblad_interaction_vec` (together with `hasDerivWithinAt_lindblad_interaction_vec_zero_coh`) prove the exact repaired identities (`Extensions.lean`).

## Scope & Source Notes

All mathematical definitions, lemmas, propositions, the main robust performance limit theorem, corollaries, and appendix extensions in `final.tex` (`arXiv:2507.01215v2`) are formalized in `namespace Papers.arxiv_2507_01215` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture hypotheses.

- **Analytical coverage**: Sections 2–7 and Appendices A–D, including Schrödinger unitary propagators, Uhlmann and state-overlap gate fidelities (`Matrix.rootFidelity`), Haar-averaged pure-state integrals on complex unit spheres, normal/unitary convex density-matrix optimization, anti-Hermitian resolvent norm bounds and sharpness, the method-of-averaging gauge transformation, tent-window and Coddington–Levinson Bellman–Grönwall error bounds, Theorem 1 (Section 4.1), radian threshold `2 √(ln(1 + √2)) ≈ 1.8776` and logarithmic inversions, ideal minimum time-bandwidth uncertainty, Duhamel bath perturbation bounds, single-stage and two-stage robust control formulations, Roth's lemma nullspace characterization, aligned vs. unaligned multi-qubit spin baths, Lindblad superoperator vectorization, tripartite ancilla / multilevel / crosstalk extensions, and partial-trace nuclear-norm Procrustes bounds.
- **Numerical figures and tables**: Figures 1–4 and Table 1 report numerical curve plots, iterative pulse-search outputs, and random Monte Carlo sample clouds illustrating the proved analytical bounds; every underlying analytical equation, frequency-inversion formula (`infidelity_bound_le_iff_omega_le`), and spin-bath / nuclear-norm bound plotted in those figures is formalized, while empirical floating-point solver runs and random sample draws are outside theorem scope.

## Module Map

| Module | Sections in `final.tex` | Principal Formalized Content |
| :--- | :--- | :--- |
| `Papers/arxiv_2507_01215/MatrixFidelity.lean` | §1.2, §3.1 (Equation (9)) | `frobeniusNorm` alongside `Matrix.Norms.L2Operator`, `pureStateDensity`, `uhlmannFidelity`, pure-state and Stinespring CPTP reductions |
| `Papers/arxiv_2507_01215/Defs.lean` | §2, §3.2–3.4, §4.1 (Equations (2)–(30)) | `IsSchrodingerPropagator`, `constPropagator`, `bipartiteHamiltonian`, `gateStateFidelity`, `worstCaseFidelity`, `averageFidelity`, `nominalFidelity`, `interactionUnitary`, `timeAvg`, `effectiveTimeBandwidth`, `performanceLimitBound` |
| `Papers/arxiv_2507_01215/FidelityDistance.lean` | §3.4–3.5, App. A (Lemmas 1–2) | Interaction-picture ODE (`isSchrodingerPropagator_interactionUnitary`), `nominalFidelity_eq_one_iff`, operator-norm and Haar-sphere Frobenius lower bounds, eigenphase cosine formulas, convex density-matrix equivalence (`worstCaseFidelity_eq_sInf_isDensityMatrix`) |
| `Papers/arxiv_2507_01215/AveragingBound.lean` | §4.1, App. B (Lemma 3) | Anti-Hermitian `(I + K)⁻¹` norm bounds and optimality, rank-refined Frobenius product bound, averaging gauge transformation (`averagingGen`, `averagingHam`, `averagingUnitary`), tent window, Bellman–Grönwall unitary deviation bounds |
| `Papers/arxiv_2507_01215/PerformanceLimit.lean` | §4.1–4.2, §5, App. B (Theorem 1) | Headline Theorem 1 (`robust_performance_limit_fidelity_lower_bound`), `radianThreshold_bounds`, `wcCumulativeBound` vs. `avgCumulativeBound` inversions and ordering, `minimum_time_bandwidth_uncertainty`, Duhamel bath bounds, 8D spin-bath instantiation |
| `Papers/arxiv_2507_01215/RobustOptimization.lean` | §6, §7 | Bath-aware and bath-agnostic robustness measures, single-stage and two-stage objectives, single-qubit Pauli/Hadamard model, Roth's lemma nullspace equivalence (`rothAvgMatrix`), aligned vs. unaligned `q_B`-qubit spin baths, `decouplingXPropagator` |
| `Papers/arxiv_2507_01215/Extensions.lean` | App. C | Lindblad master equation, Roth superoperator vectorization, repaired interaction-picture Lindblad ODE and Grönwall bound, ancilla, multilevel (`Matrix.fromBlocks`), and crosstalk reductions |
| `Papers/arxiv_2507_01215/NuclearNormBound.lean` | App. D | General bath unitary error invariance (`relBathUnitary`), partial-trace Procrustes minimization (`nuclearNormFidelity`), SVD minimizer, and hierarchy `F_lb ≤ F_wc^low ≤ F_avg^low ≤ F_nuc` |
