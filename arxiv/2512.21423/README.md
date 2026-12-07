# Asymptotic Momentum of Dirac Particles in One Space Dimension (`arXiv:2512.21423v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Asymptotic Momentum of Dirac Particles in One Space Dimension* by Kabir Narayanan, Abigail Perryman, and A. Shadi Tahvildar-Zadeh (`arXiv:2512.21423v2`). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2512_21423` and exported from [`Papers/arxiv_2512_21423.lean`](Papers/arxiv_2512_21423/).

## Source & Attribution

- **Title**: *Asymptotic Momentum of Dirac Particles in One Space Dimension*
- **Author(s)**: Kabir Narayanan, Abigail Perryman, A. Shadi Tahvildar-Zadeh
- **Copyright**: Copyright © 2026 Kabir Narayanan, Abigail Perryman, A. Shadi Tahvildar-Zadeh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.21423 (`arXiv:2512.21423v2`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematics**: Sections 1–3, Section 4 (summary context), and Appendix A of `nptz_arxiv.tex` (up to `\end{document}` at line 898), together with the barrier-construction diagrams (`fig1a.png`, `fig1b.png`, and `fig2_nptz.tex`):
  - Nonrelativistic 1D Schrödinger Gaussian wave packet and asymptotic Bohmian velocity distribution (§1.1).
  - Massive 1D Dirac matrices, covariant Dirac adjoint currents $j^\mu = \overline{\psi}\gamma^\mu\psi$, general Cayley–Klein spinor decomposition, Bloch sphere representation, plane-wave eigenspinors, general complex Gaussian wave packets, and operator expectations (§2).
  - Dirac Cauchy problem equivalence and existence, macroscopic rescaling $L > 0$, continuity equation, finite propagation speed, uniqueness, and smooth Bessel-kernel solution (§2, §3, §3.1).
  - Transport-cancellation lemma: sharp unconditional three-term bound (`psiPlus_sub_tildePsiPlus_le`) for all $\omega t > j_0 / 2$ and single-term Lemma 3.1 estimate (`psiPlus_sub_tildePsiPlus_lt_semiclassical`, `lemma_trans_semiclassical`) under the explicit §3 semiclassical lower bounds $1 \le \omega |p_0| \sigma$ and $1 \le |p_0| \omega t$.
  - Stationary-phase reduction and uniform approximations (`\label{thm:SPA}`, Appendix A `O(\varepsilon^{-2})` threshold `spaThreshold`) for arbitrary normalized complex initial amplitudes $(a_-, a_+) \in \mathbb{C}^2$ (`|a_-|^2 + |a_+|^2 = 1`).
  - Generalized rescaled guiding-equation vector field, hyperbola barriers (including the `max 0` upper clamp matching `nptz_arxiv.tex:578`), forward invariance, Gronwall stability, Reynolds equivariance of `quantumEquilibriumMeasure`, and asymptotic straight-line convergence of Bohmian momentum, velocity, and energy (`\label{thm:main}`, §3.3).
- **Full general-spinor main theorem and physical-unit correspondence**: `thm_main` (and `thm_main_two_packet`, `thm_main_mixed`, `thm_main_chiral_pos`) proves Theorem 2.1 for all normalized complex spinor amplitudes `(aMinus, aPlus)` with `‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1`, handling both the generic two-packet splitting regime (`eigenAmpMinus ≠ 0` and `eigenAmpPlus ≠ 0`) and the degenerate single-packet eigenspinor regimes (`eigenAmpPlus = 0` or `eigenAmpMinus = 0`); `thm_main_physical` lifts the full result directly to physical-unit solutions of `IsDiracSolution hbar m ψ` under macroscopic rescaling $L > L_0$; `nonvacuity_dirac_main_witness` provides an explicit unconditional non-degenerate witness inhabiting all standing and local hypotheses; and `energyPacketPos_single_packet_asymptotics` / `energyPacketNeg_single_packet_asymptotics` verify single-packet convergence without splitting for the pure positive- and negative-energy packets.
- **Non-theorem section excluded**: Appendix B (`\section{Numerical Investigations}`, `nptz_arxiv.tex:838–894`) consists strictly of numerical simulations and plotting figures (`lotselectrontrajectories.png`, `BlochTrajectory.png`, `100Blochs.png`, `BlochPointPlots.png`, `vel_pion2.png`, `mom_pion2.png`, `ener_pion2.png`, `static_*.png`) rather than formal mathematical claims; the qualitative two-packet splitting behavior observed there for general initial Bloch angles $\Theta_0$ aligns analytically with the general stationary-phase decomposition `spaUComplex` / `spaUMixed`.

## Formalization Notes

1. **Plane-Wave Eigenspinor Angle for Negative Momentum (`\label{def:Thetak}`, `nptz_arxiv.tex:240–243`)**:
   - **Compiled location**: Eq. `\label{def:Thetak}`, `nptz_arxiv.tex:240–243`.
   - **Observation**: Defining $\Theta_{+,k} := \tan^{-1}(m / k)$ yields $\Theta_{+,k} \in (-\pi/2, 0)$ when $k < 0$ and $m > 0$, reversing the eigenvalue of $H = \begin{pmatrix} P & m \\ m & -P \end{pmatrix}$ from $+\sqrt{k^2 + m^2}$ to $-\sqrt{k^2 + m^2}$.
   - **Lean counterexample & repair**: `Papers.arxiv_2512_21423.diracHamiltonianOp_energyPlaneWavePosLiteral_of_neg`, `diracHamiltonianOp_energyPlaneWavePosLiteral_ne_of_neg`, `diracHamiltonianOp_energyPlaneWavePosLiteral_eval`, and `diracHamiltonianOp_energyPlaneWavePosLiteral_ne` ([`BlochAndPackets.lean`](Papers/arxiv_2512_21423/BlochAndPackets.lean)) verify that for $m > 0$ and $k < 0$, the literal $\tan^{-1}(m / k)$ plane wave satisfies $H \Phi = -\sqrt{k^2 + m^2}\,\Phi \ne +\sqrt{k^2 + m^2}\,\Phi$. Defining `thetaPos m k := Real.arccos (k / Real.sqrt (k ^ 2 + m ^ 2))` places $\Theta_{+,k} \in (0, \pi)$, and `Papers.arxiv_2512_21423.diracHamiltonianOp_energyPlaneWavePos` ([`BlochAndPackets.lean`](Papers/arxiv_2512_21423/BlochAndPackets.lean)) proves $H \Phi^+_k = +\sqrt{k^2 + m^2}\,\Phi^+_k$ for all $m > 0$ and $k \in \mathbb{R}$.
2. **Semiclassical Lower Bounds & Endpoint in Lemma 3.1 (`\label{lem:trans}`, `nptz_arxiv.tex:388–396, 432–433`)**:
   - **Compiled location**: Lemma 3.1, `nptz_arxiv.tex:388–396` (using `\eqref{mainass}`, `nptz_arxiv.tex:373`, and line 433).
   - **Observation**: The literal single-term bound $\lvert \psi_+ - \tilde{\psi}_+ \rvert < C (\lvert p_0 \rvert / \sqrt{\sigma}) / (\omega t)$ absorbs both $\sigma^{-3/2}$ in $M$ (via $1 \le \omega \lvert p_0 \rvert \sigma$ from `\eqref{mainass}`) and the kernel remainder $D / (\sqrt{\sigma} (\omega t)^2)$ from line 433 into the single $O(\lvert p_0 \rvert / (\sqrt{\sigma} \omega t))$ term; without $1 \le \lvert p_0 \rvert \omega t$, no universal constant $C > 0$ holds even under all §3 standing assumptions ($\omega > 1$ arbitrarily large, $p_0 \ne 0$, $\sigma \in (0, 1)$, $1 \le \omega \lvert p_0 \rvert \sigma$, $\omega t > j_0 / 2$). In addition, at $\alpha = 1$, $\beta(1) = j_0^2 / (4 (\omega t)^2)$ attains the closed right endpoint $(0, j_0^2 / (4 (\omega t)^2)]$.
   - **Lean counterexample & repair**: `Papers.arxiv_2512_21423.not_exists_literal_lemma_trans_of_missing_wpt` ([`TransportReduction.lean`](Papers/arxiv_2512_21423/TransportReduction.lean)) disproves the literal universal single-term bound without $1 \le \lvert p_0 \rvert \omega t$ under all §3 standing assumptions. Unconditionally (for all $\omega t > j_0 / 2$ and $\alpha \in (0, 1]$), `psiPlus_sub_tildePsiPlus_le` and `exists_psiPlus_sub_tildePsiPlus_le` establish the exact three-term estimate, while `psiPlus_sub_tildePsiPlus_lt_semiclassical` and `lemma_trans_semiclassical` recover the single-term Lemma 3.1 estimate under the explicit lower bounds $1 \le \omega \lvert p_0 \rvert \sigma$ and $1 \le \lvert p_0 \rvert \omega t$, and `transportBeta_mem_Ioc` / `transportBeta_mem_Ioo` record the sharp endpoint behavior.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2512_21423/Defs.lean) | Core Schrödinger, Dirac, Bloch, complex Gaussian packet, Bessel-integral, SPA, barrier, and quantum-equilibrium definitions |
| [`SchrodingerAndBloch.lean`](Papers/arxiv_2512_21423/SchrodingerAndBloch.lean) | §1.1 Schrödinger Gaussian trajectory asymptotics and §2.1–§2.2 Dirac adjoint currents and Cayley–Klein / Bloch kinematics |
| [`BlochAndPackets.lean`](Papers/arxiv_2512_21423/BlochAndPackets.lean) | §2.2–§2.4 plane-wave eigenspinors, `thetaPos` repair of `\label{def:Thetak}`, square-root packet identities (`\label{posen}`–`\label{negen}`), and Gaussian expectations |
| [`DiracCauchy.lean`](Papers/arxiv_2512_21423/DiracCauchy.lean) | Physical/macroscopic Dirac equivalence, continuity, finite propagation speed, uniqueness, and `diracBesselSmooth` |
| [`Conservation.lean`](Papers/arxiv_2512_21423/Conservation.lean) | §2.2 Bohmian momentum matching, polarized continuity, $C^2$ regularity, commutators, and all-time $L^2$/momentum/energy conservation |
| [`TransportReduction.lean`](Papers/arxiv_2512_21423/TransportReduction.lean) | Lemma 3.1 transport cancellation, sharp three-term estimate, and semiclassical single-term estimate |
| [`StationaryPhaseGeometry.lean`](Papers/arxiv_2512_21423/StationaryPhaseGeometry.lean) | Appendix A planar reduction, critical points, Hessians, signatures, and Chako phase/amplitude geometry |
| [`StationaryPhase.lean`](Papers/arxiv_2512_21423/StationaryPhase.lean) | Theorem 3.2, Corollary 3.2.1, and Appendix A `spaThreshold` uniform SPA bounds for general $(a_-, a_+) \in \mathbb{C}^2$ |
| [`Barriers.lean`](Papers/arxiv_2512_21423/Barriers.lean) | §3.3 generalized rescaled ODE field, zero locus, hyperbola barriers, and forward invariance |
| [`TrajectoryStability.lean`](Papers/arxiv_2512_21423/TrajectoryStability.lean) | Bohmian flow existence/uniqueness, Gronwall trajectory closeness, and Reynolds equivariance |
| [`Trajectories.lean`](Papers/arxiv_2512_21423/Trajectories.lean) | Annulus typicality, initial-bracket construction, hyperbola trapping branches, and ratio stability |
| [`MainTheorem.lean`](Papers/arxiv_2512_21423/MainTheorem.lean) | `TwoPacketTrajectoryAsymptoticsComplex`, `TwoPacketTrajectoryAsymptotics`, `thm_main`, `thm_main_two_packet`, `thm_main_mixed`, and `thm_main_chiral_pos` |
| [`SinglePacketAsymptotics.lean`](Papers/arxiv_2512_21423/SinglePacketAsymptotics.lean) | Global `[0, T]` single-packet asymptotic convergence without splitting (`single_packet_*`, `energyPacketPos_single_packet_asymptotics`, `energyPacketNeg_single_packet_asymptotics`) |
| [`PhysicalAsymptotics.lean`](Papers/arxiv_2512_21423/PhysicalAsymptotics.lean) | `macroRescale_physical_dirac_cor`, `exists_diracSolution_gaussianComplexPacket`, `thm_main_physical`, `thm_main_chiral_pos_physical`, and `nonvacuity_dirac_main_witness` |
