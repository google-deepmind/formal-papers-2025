# Construction of the Jaynes-Cummings Interaction over the Finite Two-Dimensional Oscillator

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Alejandro R. Urzúa, *"Construction of the
Jaynes-Cummings interaction over the finite two-dimensional oscillator"* (`arXiv:2509.07215v1`),
placed strictly inside `namespace Papers.arxiv_2509_07215` and verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Construction of the Jaynes-Cummings interaction over the finite two-dimensional oscillator*
- **Author(s)**: Alejandro R. Urzúa
- **Copyright**: Copyright © 2025 Alejandro R. Urzúa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.07215 (`arXiv:2509.07215v1`); arXiv quant-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers every mathematical definition, construction, algebraic relation,
conservation law, interaction-picture transformation, differential equation, exact analytical
solution, expectation value, coordinate-exchange symmetry theorem, and continuous two-mode bosonic
beam-splitter transformation in `arXiv:2509.07215v1` (`main.tex` and
`figures/fig_02.png`), all proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero custom axioms. Numerical simulation plots (`fig_03.pdf`–`fig_06.pdf`) and
prose computational-complexity scaling remarks (`main.tex:242, 310`) are non-theorem empirical or
expository remarks outside theorem formalization.

Two families of mathematical discrepancies in the preprint are explicitly separated, refuted with
compiling counterexamples, and paired with exact verified counterparts (detailed in
[Formalization Notes](#formalization-notes)):

1. **Three-state decomposition and ODE reduction (Sections 3–4)**: The three-state span
   Eq. (22) (`threeStateSpan d nx ny`) is proved invariant for single-excitation
   dynamics $N = 1$ (`oneExcitationSpan_invariant`), where the exact $3 \times 3$ ODE system
   `ThreeStateODESol` is equivalent to interaction-picture Schrödinger evolution and yields exact
   closed-form Rabi dynamics (`threeStateODESol_resonantRabiSol`,
   `interactionState_resonant_oneExcitation_eq`). For $n_x + n_y \ge 1$ and nonzero couplings
   $g_x, g_y \ne 0$, `threeStateSpan` is not invariant under $\hat{\mathcal{H}}_{\mathrm{2JC}}$
   (`threeStateSpan_not_invariant`), the summed three-state family overlaps across blocks
   (`threeState_ansatz_basis_overlap`), and neither a single block nor the summed ansatz satisfies
   the interaction-picture Schrödinger equation (`threeStateAnsatz_not_interactionSchrodinger`,
   `summedThreeStateAnsatz_not_interactionSchrodinger`). Full exact dynamics is proved globally
   inside the conserved excitation eigenspaces `excitationSector d N`
   (`finite2JCHam_maps_excitationSector`, `intPicture2JCHam_maps_excitationSector`,
   `hasDerivAt_schrodingerState`, `hasDerivAt_interactionState`).
2. **Local sign, normalization, detuning, and beam-splitter typos**: Repaired formulations and
   compiling counterexamples are provided for Eqs. (5), (6), (9), (11), (12), (15), (23)–(24),
   Eqs. (28)–(30), and the bosonic beam-splitter transformations Eqs. (31)–(33).

## Module Map

- [Papers/arxiv_2509_07215.lean](Papers/arxiv_2509_07215/) — root export re-exporting all seven modules.
- [Papers/arxiv_2509_07215/FiniteOscillator.lean](Papers/arxiv_2509_07215/FiniteOscillator.lean) — 1D spin-$d/2$ ($d = 2j$) finite oscillator on
  `EuclideanSpace ℂ (Fin (d + 1))` and `Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ`: $\mathfrak{su}(2)$
  commutators, Casimir spectrum, dynamical commutators, repaired Eq. (5)/(6), and $\hat{J}_y$
  unitary rotation to position eigenstates (Eq. (7)).
- [Papers/arxiv_2509_07215/CoherentStates.lean](Papers/arxiv_2509_07215/CoherentStates.lean) — shift-operator actions (Eq. (8)), repaired
  iterated raising identity (Eq. (9)), scaled bosonic operators (Eq. (11)) and their $d \to \infty$
  limit to single-mode symmetric Fock operators (`SymmetricFock.SymFock ℂ`), finite $\mathfrak{su}(2)$
  coherent states `finiteCoherentState` (Eqs. (12)–(15)), normalization (`IsNormalizedState`), and mean
  excitation number `d * sin²(α / 2)`.
- [Papers/arxiv_2509_07215/FiniteTwoDimJCM.lean](Papers/arxiv_2509_07215/FiniteTwoDimJCM.lean) — finite 2D Jaynes–Cummings space
  `EuclideanSpace ℂ ((Fin (d + 1) × Fin (d + 1)) × Fin 2)`, atomic operators (`pauliZMat`),
  $\hat{\mathcal{H}}_{\mathrm{2JC}}$ (Eq. (18)), conserved $\hat{\mathcal{N}}$,
  `excitationSector` invariance, $N = 1$ three-state invariance, general-$n$ non-invariance and
  overlap refutations, and joint standing-hypothesis non-vacuity.
- [Papers/arxiv_2509_07215/BeamSplitter.lean](Papers/arxiv_2509_07215/BeamSplitter.lean) — continuous 2D bosonic JCM on
  `SymFock (EuclideanSpace ℂ (Fin 2)) × SymFock (EuclideanSpace ℂ (Fin 2))` (Eq. (17)),
  canonical commutation relations, second-quantized beam-splitter unitary `beamSplitterUnitary`
  identified with `pvmUnitaryGroup (dGamma pauliYMat)`, Bogoliubov relations, repaired Eqs. (31)–(33),
  and $y$-JCM elimination (`exists_beamSplitterAngle_continuous2JCHam_elim_y`,
  `continuous2JCHam_symmetric_resonance`).
- [Papers/arxiv_2509_07215/InteractionPicture.lean](Papers/arxiv_2509_07215/InteractionPicture.lean) — free and full unitary propagators
  (`free2JCEvolution`, `finite2JCEvolution`), Schrödinger state evolution (`hasDerivAt_schrodingerState`),
  conservation of $\langle \hat{\mathcal{N}} \rangle$, repaired finite detuning
  `finiteDetuning` and its bosonic limit, and interaction-picture Hamiltonian and evolution
  (`intPicture2JCHam_eq_repaired`, `hasDerivAt_interactionState`).
- [Papers/arxiv_2509_07215/Dynamics.lean](Papers/arxiv_2509_07215/Dynamics.lean) — three-state ODE system `ThreeStateODESol` (Eq. (27)),
  probability conservation, $N = 1$ equivalence and closed-form resonant Rabi solution
  (`threeStateODESol_resonantRabiSol`), $n \ge 1$ dynamical ansatz refutations, generalized finite
  Rabi frequency `finiteRabiFreqSq` and its $d \to \infty$ limit, second-order resonant and
  third-order non-resonant ODEs, and general ODE solvability (`exists_threeStateODESol_init`,
  `exists_standing_hypotheses_dynamics`).
- [Papers/arxiv_2509_07215/ExpectationValues.lean](Papers/arxiv_2509_07215/ExpectationValues.lean) — mode number and atomic inversion observables,
  Schrödinger/interaction expectation equivalence for diagonal observables, closed-form $N = 1$
  expectation values, initial coherent/Fock expectation values (Eq. (30)), and coordinate
  exchange symmetry `swapXY` proving $\langle\hat{n}_x(t)\rangle = \langle\hat{n}_y(t)\rangle$
  under perfect resonance.

## Verification

Verified under Lean `v4.36.0` (`module` system) via scoped `lake build`,
`lake exe runLinter --no-build`,
`lake exe module-system Papers.arxiv_2509_07215`, and
`lake exe axioms --module Papers.arxiv_2509_07215`, confirming zero `sorry`s and dependence
strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records mathematical statement discrepancies identified while formalizing
Alejandro R. Urzúa, *"Construction of the Jaynes-Cummings interaction over the finite
two-dimensional oscillator"* (`arXiv:2509.07215v1`), referencing only the compiled LaTeX source
(`main.tex` and `figures/fig_02.png`). Each discrepancy is backed by
a compiling counterexample theorem on genuine Hilbert-space and matrix carriers under the paper's
standing assumptions, together with the verified repaired statement under standard Lean axioms.

All Lean declarations below live directly in namespace `Papers.arxiv_2509_07215`; module prefixes
such as `FiniteOscillator.`, `CoherentStates.`, `FiniteTwoDimJCM.`, `BeamSplitter.`,
`InteractionPicture.`, `Dynamics.`, and `ExpectationValues.` denote the corresponding source file
names rather than Lean sub-namespaces.

---

### 1. Structural Discrepancies in the Three-State Decomposition (Sections 3–4)

### 1.1 Non-Invariance of `threeStateSpan` for $n_x + n_y \ge 1$ (`main.tex:194-196`, Eq. (22))

- **Source statement**: Section 3 claims that for general $(n_x, n_y)$ with $n = n_x + n_y$, the
  three-state subspace
  $$\mathrm{span}\left\{\ket{j, n_x, n_y, e},\; \ket{j, n_x + 1, n_y, g},\; \ket{j, n_x, n_y + 1, g}\right\}$$
  spans the $(n + 1)$-excitation eigenbasis of $\hat{\mathcal{H}}_{\mathrm{2JC}}$.
- **Mathematical discrepancy**: For $N = 1$ ($n_x = n_y = 0$), the subspace `threeStateSpan d 0 0` is
  genuinely invariant under $\hat{\mathcal{H}}_{\mathrm{2JC}}$
  (`FiniteTwoDimJCM.oneExcitationSpan_invariant`). However, whenever $n_x + n_y \ge 1$ (with
  $n_x + 1 \le d$, $n_y + 1 \le d$, and $g_x, g_y \ne 0$), applying $\hat{\mathcal{H}}_{\mathrm{2JC}}$
  to $\ket{j, n_x + 1, n_y, g}$ (when $n_y \ge 1$) or $\ket{j, n_x, n_y + 1, g}$ (when $n_x \ge 1$)
  produces nonzero components along $\ket{j, n_x + 1, n_y - 1, e}$ or
  $\ket{j, n_x - 1, n_y + 1, e}$, which belong to the $(n_x + n_y + 1)$-excitation sector but lie
  outside `threeStateSpan d nx ny` (contrast `figures/fig_02.png`, where all degenerate states at
  oscillator level $n$ couple globally to all degenerate states at level $n + 1$).
- **Counterexample**: `FiniteTwoDimJCM.threeStateSpan_not_invariant`, with joint positive-parameter
  witnesses at $(d, n_x, n_y) = (2, 1, 0)$ and $(4, 1, 1)$ ($\omega_x = \omega_y = \Omega_a = g_x = g_y = 1$)
  in `FiniteTwoDimJCM.exists_standing_hypotheses_finite2JCM`.
- **Repaired invariant subspaces**: The full excitation eigenspaces `excitationSector d N` are
  invariant under $\hat{\mathcal{H}}_0$, $\hat{V}_{\mathrm{int}}$, $\hat{\mathcal{H}}_{\mathrm{2JC}}$,
  $\hat{U}(t)$, and $\hat{\mathcal{V}}_{\mathrm{int}}(t)$
  (`FiniteTwoDimJCM.finite2JCHam_maps_excitationSector`,
  `InteractionPicture.intPicture2JCHam_maps_excitationSector`), and `threeStateSpan d 0 0` is exact
  in the $N = 1$ sector (`FiniteTwoDimJCM.oneExcitationSpan_invariant`).

### 1.2 Overcounting and Linear Dependence in the $n$-Sector Ansatz (`main.tex:216-218`, Eq. (26))

- **Source statement**: Eq. (26) writes the general time-dependent wavefunction as a sum over
  $n_x + n_y = n$ of three-state blocks
  $\mathcal{A}_{n_x, n_y}(t)\ket{j, n_x, n_y, e} + \mathcal{B}_{n_x, n_y}(t)\ket{j, n_x + 1, n_y, g} +
  \mathcal{C}_{n_x, n_y}(t)\ket{j, n_x, n_y + 1, g}$.
- **Mathematical discrepancy**: For $n \ge 1$ and $d \ge 2$, adjacent pairs $(n_x, n_y)$ and
  $(n_x - 1, n_y + 1)$ share the same ground ket $\ket{j, n_x, n_y + 1, g}$; e.g. for $n = 1$,
  $(1, 0)$'s $\ket{j, 1, 1, g}$ coincides with $(0, 1)$'s $\ket{j, 1, 1, g}$. Thus the indexed family
  `threeStateAnsatzFamily d 1` is linearly dependent and overlaps across blocks. (Note also that
  `main.tex:220` describes the linear first-order ODE system Eq. (27) as "nonlinear".)
- **Counterexample**: `FiniteTwoDimJCM.threeState_ansatz_basis_overlap`.

### 1.3 Non-Equivalence of the Three-State ODE System to Schrödinger Evolution for $n \ge 1$ (`main.tex:216-227`, Eq. (27))

- **Source statement**: Section 4 derives the decoupled $3 \times 3$ ODE system Eq. (27)
  for $\{\mathcal{A}_{n_x, n_y}(t), \mathcal{B}_{n_x, n_y}(t), \mathcal{C}_{n_x, n_y}(t)\}$ from
  Eq. (25) $\mathrm{i}\partial_t\ket{\psi_I(t)} = \hat{\mathcal{V}}_{\mathrm{int}}(t)\ket{\psi_I(t)}$.
- **Mathematical discrepancy**: For $n_x = n_y = 0$ ($N = 1$), the three-state ODE system Eq. (27) is
  equivalent to exact interaction-picture evolution (`Dynamics.interactionState_zero_eq_threeStateAnsatzState`,
  `Dynamics.threeStateODESol_zero_of_interactionState`). For $n_x + n_y \ge 1$ and $g_x, g_y \ne 0$,
  neither a single three-state block ansatz nor the $n = 1$ sum of $(1, 0)$ and $(0, 1)$ blocks
  satisfies the interaction-picture Schrödinger equation `hasDerivAt_interactionState` (even though
  global solutions `(A, B, C)` to `ThreeStateODESol` exist for all parameters by
  `Dynamics.exists_threeStateODESol_init`).
- **Counterexamples**: `Dynamics.threeStateAnsatz_not_interactionSchrodinger`,
  `Dynamics.summedThreeStateAnsatz_not_interactionSchrodinger`, and joint positive-parameter witness
  `Dynamics.exists_standing_hypotheses_dynamics`.
- **Repaired exact dynamics**: Full interaction-picture evolution `interactionState` solves Eq. (25)
  globally inside `excitationSector` (`InteractionPicture.hasDerivAt_interactionState`,
  `InteractionPicture.interactionState_mem_excitationSector`).

---

### 2. Local Sign, Scaling, and Formula Discrepancies

### 2.1 Section 2: Finite $\mathfrak{su}(2)$ Oscillator (`main.tex:75-134`)

1. **Canonical position-momentum bracket sign (Eq. (5), `main.tex:77`)**:
   - *Source*: Writes $-\mathrm{i}[\hat{q}, \hat{p}] = \hat{H} - (j + \tfrac{1}{2})\mathbb{I}$ under
     Eq. (4) ($\hat{q} = \hat{J}_x$, $\hat{p} = -\hat{J}_y$, $\hat{H} = \hat{J}_z + (j + \tfrac{1}{2})\mathbb{I}$).
   - *Note*: Since $[\hat{J}_x, \hat{J}_y] = \mathrm{i}\hat{J}_z$, we have $[\hat{q}, \hat{p}] = -\mathrm{i}\hat{J}_z$, so $+\mathrm{i}[\hat{q}, \hat{p}] = \hat{J}_z = \hat{H} - (j + \tfrac{1}{2})\mathbb{I}$.
   - *Counterexample & repair*: `FiniteOscillator.oscPosition_comm_oscMomentum_literal_false` (for all $d \ge 1$) and `FiniteOscillator.oscPosition_comm_oscMomentum_repaired`. (Also `main.tex:75` prints $\Delta_q, \Delta_q$ instead of $\Delta_q, \Delta_p$.)

2. **Energy-mode vs. Hamiltonian eigenvalue (Eq. (6), `main.tex:83`)**:
   - *Source*: Writes $\hat{H}\ket{j, n} = n\ket{j, n}$ for $n \in \{0, \dots, 2j\}$.
   - *Note*: With Eq. (4), $\hat{H}\ket{j, n} = (n + \tfrac{1}{2})\ket{j, n}$ while $\hat{n}\ket{j, n} = n\ket{j, n}$.
   - *Counterexample & repairs*: `FiniteOscillator.oscHamiltonian_toEuclideanLin_fockKet_literal_ne`, `FiniteOscillator.oscHamiltonian_toEuclideanLin_fockKet`, and `FiniteOscillator.modeNumberOp_toEuclideanLin_fockKet`.

3. **Iterated raising-operator normalization (Eq. (9), `main.tex:99`)**:
   - *Source*: Writes $\ket{j, n} = \sqrt{2^n \binom{2j}{n}}\,(\hat{J}_+)^n \ket{j, 0}$.
   - *Note*: From Eq. (8), $(\hat{J}_+)^n \ket{j, 0} = n!\sqrt{\binom{2j}{n}}\,\ket{j, n}$, so the normalized inverse is $\ket{j, n} = (n!\sqrt{\binom{2j}{n}})^{-1} (\hat{J}_+)^n \ket{j, 0}$.
   - *Counterexample & repair*: `CoherentStates.fockKet_ne_literal_eq9` and `CoherentStates.fockKet_eq_spinPlus_pow_repaired`.

4. **Commutator order in bosonic/scaled CCR (Eq. (11), `main.tex:109`; also `main.tex:102`)**:
   - *Source*: Writes $[\hat{A}^\dagger, \hat{A}] = \hat{\mathbb{I}} - \hat{n}/j$ (and $[\hat{A}^\dagger, \hat{A}] = 1$ at `main.tex:102`).
   - *Note*: The arguments of the commutator are reversed: $[\hat{A}, \hat{A}^\dagger] = \mathbb{I} - \hat{n}/j$ ($j = d/2$).
   - *Counterexample & repair*: `CoherentStates.scaledCreate_comm_scaledAnnihil_literal_false`, `CoherentStates.scaledAnnihil_comm_scaledCreate_repaired`, and `CoherentStates.tendsto_scaledComm_atTop`.

5. **Finite coherent state rotation generator (Eq. (12), `main.tex:115`)**:
   - *Source*: Writes $\ket{j, \alpha} = e^{-\alpha\hat{J}_y}\ket{j, n}$ (omitting $\mathrm{i}$, using minus sign, and leaving general $n$ instead of $n = 0$).
   - *Note*: Without $\mathrm{i}$, $e^{-\alpha\hat{J}_y}$ is non-unitary and fails norm preservation; matching Eq. (13) (`coherentCoeff`) requires $e^{\mathrm{i}\alpha\hat{J}_y}\ket{j, 0} = \ket{j, \alpha}$.
   - *Counterexamples & repair*: `CoherentStates.exp_neg_spinY_not_normalized`, `CoherentStates.exp_neg_I_spinY_ne_finiteCoherentState`, and `CoherentStates.finiteCoherentState_eq_exp_I_spinY`.

6. **Missing $n$ factor in coherent-state mean excitation (Eq. (15), `main.tex:132`)**:
   - *Source*: Writes $\langle \hat{n} \rangle = \sum_{n=0}^{2j} p_n(\alpha)^2 \equiv 2j(\sin\tfrac{1}{2}\alpha)^2$.
   - *Note*: The summand omits the factor $n$ (for normalized states $\sum_{n=0}^{2j} p_n(\alpha)^2 = 1$).
   - *Counterexample & repair*: `CoherentStates.sum_coherentModeProb_ne_mean_literal` and `CoherentStates.expectationValue_modeNumberOp_finiteCoherentState`.

### 2.2 Section 4: Interaction Picture, ODEs, and Expectation Values (`main.tex:202-283`)

7. **Interaction-picture transformation operator (Eq. (23), `main.tex:202-204`)**:
   - *Source*: Defines $\hat{T}$ as the free Hamiltonian $\hat{\mathcal{H}}_0$ in $\hat{\mathcal{V}}_{\mathrm{int}}(t) = \hat{T}^\dagger \hat{V}_{\mathrm{int}} \hat{T}$ instead of the free unitary propagator $\hat{U}_0(t) = e^{-\mathrm{i}t\hat{\mathcal{H}}_0}$.
   - *Counterexample & repair*: `InteractionPicture.eq23_literal_freeHam_conj_ne_intPicture` and `InteractionPicture.intPicture2JCHam_eq_repaired`.

8. **Atomic frequency factor in finite detuning (Eq. (24) and `main.tex:210`)**:
   - *Source*: Writes $\Delta(\hat{n}_k) = \tfrac{\Omega_a}{2} - \omega_k(\mathbb{I} - \hat{n}_k/j)$ (and limit $\tfrac{\Omega_a}{2} - \omega_k$).
   - *Note*: Because $\hat{H}_{\mathrm{atom}} = \tfrac{\Omega_a}{2}\hat{\sigma}_z$ has eigenvalues $\pm\Omega_a/2$ (level separation $\Omega_a$), $[\hat{H}_{\mathrm{atom}}, \hat{\sigma}_\pm] = \pm\Omega_a\hat{\sigma}_\pm$, yielding $\Delta(n) = \Omega_a - \omega(1 - n/j)$ (`finiteDetuning`), matching resonance at $\omega = \Omega_a$ (`main.tex:249, 255`).
   - *Counterexample & repair*: `InteractionPicture.detuning_literal_half_Omega_ne` and `InteractionPicture.intPicture2JCHam_eq_repaired`.

9. **Missing $-\mathrm{i}$ factors in Eq. (28) prose and Eq. (29) (`main.tex:234, 239`)**:
   - *Source*: `main.tex:234` writes $\dot{\mathcal{B}}_n(t)\textrm{ or }\dot{\mathcal{C}}_n(t) = g\sqrt{(n+1)(1 - n/(2j))}\,e^{-\mathrm{i}\Delta(\hat{n})t}\mathcal{A}_n(t)$ without $-\mathrm{i}$; Eq. (29) (`main.tex:239`) writes $+\left[\sum_{k\neq l} g_k^2(n_k+1)(1 - n_k/(2j))\Delta(\hat{n}_l)\right]\mathcal{A}_{n_x,n_y}(t)$ without $-\mathrm{i}$.
   - *Counterexamples & repairs*: `Dynamics.eq28_line234_missing_I_ne`, `Dynamics.eq29_literal_missing_I_ne`, `Dynamics.ThreeStateODESol`, and `Dynamics.nonresonant_thirdOrder_ode_of_threeStateODESol`.

10. **Coherent-state mean-excitation parametrization and Fock-space dimension (`main.tex:255, 282`)**:
    - *Source*: `main.tex:255` writes $|\alpha_k|^2 = \bar{n}_k / (2j)$ for the coherent-state rotation angle, whereas the true relation from Eq. (15) is $\bar{n}_k / (2j) = \sin^2(\alpha_k / 2)$. Eq. (30) (`main.tex:282`) states $\dim(\ket{j, n}) = 2j$, whereas the spin-$j$ representation has dimension $2j + 1$.
    - *Counterexamples & repairs*: `ExpectationValues.coherentMean_alpha_sq_ne_sin_sq`, `ExpectationValues.fockKet_finrank_ne_literal_eq30`, and `ExpectationValues.expectationValue_modeNumberXOp_coupledCoherentState`.

### 2.3 Section 4.1: Continuous 2D Bosonic Beam-Splitter Frame (`main.tex:288-305`)

11. **Bogoliubov rotation $\sin\theta$ signs (Eq. (31), `main.tex:289-290`)**:
    - *Source*: For $\hat{R}(\theta) = \exp(\theta(\hat{A}_x^\dagger\hat{A}_y - \hat{A}_x\hat{A}_y^\dagger))$, Eq. (31) writes $\hat{R}(\theta)^\dagger \hat{A}_x \hat{R}(\theta) = \hat{A}_x\cos\theta - \hat{A}_y\sin\theta$ and $\hat{R}(\theta)^\dagger \hat{A}_y \hat{R}(\theta) = \hat{A}_y\cos\theta + \hat{A}_x\sin\theta$.
    - *Note*: The signs on $\sin\theta$ are reversed: $\hat{R}(\theta)^\dagger \hat{A}_x \hat{R}(\theta) = \hat{A}_x\cos\theta + \hat{A}_y\sin\theta$ and $\hat{R}(\theta)^\dagger \hat{A}_y \hat{R}(\theta) = -\hat{A}_x\sin\theta + \hat{A}_y\cos\theta$.
    - *Counterexamples & repairs*: `BeamSplitter.beamSplitterUnitary_annihilOp_modeX_literal_ne`, `BeamSplitter.beamSplitterUnitary_annihilOp_modeY_literal_ne`, `BeamSplitter.beamSplitterUnitary_symm_annihilOp_modeX`, and `BeamSplitter.beamSplitterUnitary_symm_annihilOp_modeY`.

12. **Rotated Hamiltonian coefficients (Eq. (32), `main.tex:296-297`)**:
    - *Source*: Omits $(\omega_x - \omega_y)$ in the beam-splitter coefficient $\cos\theta\sin\theta$, omits the $y$ subscript on $\hat{A}^\dagger\hat{A}$, and writes both rotated JCM couplings with plus signs $(g_x\cos\theta + g_y\sin\theta)$ and $(g_y\cos\theta + g_x\sin\theta)$.
    - *Note*: The exact beam-splitter coefficient is $(\omega_x - \omega_y)\cos\theta\sin\theta$, and the rotated couplings are $g_x\cos\theta - g_y\sin\theta$ ($x$-mode) and $g_y\cos\theta + g_x\sin\theta$ ($y$-mode).
    - *Counterexamples & repair*: `BeamSplitter.continuous2JCHam_rotated_missing_freq_diff_ne`, `BeamSplitter.continuous2JCHam_rotated_plus_sign_ne`, and `BeamSplitter.beamSplitterJCMEquiv_symm_continuous2JCHam`.

13. **Eliminated-mode rotated Hamiltonian coefficient $\bar{g}$ (Eq. (33), `main.tex:303-304`)**:
    - *Source*: Omits the $x$ subscript on $\hat{A}_x^\dagger\hat{A}$ and states $\bar{g} = -2g_x g_y (\omega_x - \omega_y) / g_x^2$.
    - *Note*: Choosing $\cos\theta = g_x/\sqrt{g_x^2 + g_y^2}$, $\sin\theta = -g_y/\sqrt{g_x^2 + g_y^2}$ eliminates the $y$-JCM coupling and yields $\bar{g} = g_x g_y (\omega_y - \omega_x) / (g_x^2 + g_y^2)$.
    - *Counterexample & repairs*: `BeamSplitter.beamSplitterCoeff_elim_y_literal_ne`, `BeamSplitter.continuous2JCHam_elim_y_of_angle`, and `BeamSplitter.exists_beamSplitterAngle_continuous2JCHam_elim_y`.
