# Arbitrary High Order Low-rank CPTP Schemes for Lindblad Equations with Time-dependent Hamiltonian

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jiuhua Hu, Daniel Appelö, and Yingda Cheng, *Arbitrary High Order
Low-rank Completely Positive and Trace Preserving (CPTP) Schemes for Lindblad Equations with
Time-dependent Hamiltonian* (`arXiv:2511.12012v1`).

## Source & Attribution

- **Title**: *Arbitrary High Order Low-rank Completely Positive and Trace Preserving (CPTP) Schemes for Lindblad Equations with Time-dependent Hamiltonian*
- **Author(s)**: Jiuhua Hu, Daniel Appelö, Yingda Cheng
- **Copyright**: Copyright © 2025 Jiuhua Hu, Daniel Appelö, Yingda Cheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.12012 (`arXiv:2511.12012v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Unconditional Stability of the First-Order Implicit Decay-Plus-Dephasing Scheme**
   (`KrausKing_NestedPicardIteration.tex:414`, `arXiv:2511.12012v1`): After deriving the exact
   first-order stability criterion $|\alpha_{i,1}| \le \sqrt{T_2 / (\Delta t + T_2)}$, the prose
   remark on line 414 states that *"the implicit scheme is no longer unconditionally stable."*
   Because $\alpha_J = -\mathrm{i}\omega - \frac{1}{2T_1} - \frac{1}{2T_2}$ and
   $\alpha_{1,1} = (1 - \Delta t\,\alpha_J)^{-1}$ satisfy
   $|1 - \Delta t\,\alpha_J|^2 = (1 + \frac{\Delta t}{2T_1} + \frac{\Delta t}{2T_2})^2 + (\omega\,\Delta t)^2 \ge 1 + \frac{\Delta t}{T_2} = \frac{\Delta t + T_2}{T_2}$
   for all $\omega \in \mathbb{R}$, $T_1, T_2 > 0$, and $\Delta t \ge 0$, the first-order implicit
   scheme ($i = 1$) remains unconditionally spectrally stable. This is proved in
   `Papers.arxiv_2511_12012.dephaseOrder1_implicit_unconditionally_stable` and
   `Papers.arxiv_2511_12012.not_exists_dephaseOrder1_implicit_unstable` alongside the sharp
   necessary and sufficient condition `Papers.arxiv_2511_12012.dephaseOrder1_stable_iff`.
   Likewise, for the second-order midpoint scheme, the fully implicit choice ($i = j = l = 1$) is
   unconditionally stable (`Papers.arxiv_2511_12012.dephaseOrder2_fullyImplicit_unconditionally_stable`),
   whereas mixed implicit-outer / explicit-inner choices such as $(i, j, l) = (1, 0, 0)$ are not
   (`Papers.arxiv_2511_12012.not_dephaseOrder2_mixed_unconditionally_stable`).

2. **Modulus-Squared Term in the Fourth-Order Decay-Plus-Dephasing Stability Condition**
   (`KrausKing_NestedPicardIteration.tex:531`, `arXiv:2511.12012v1`): The $(4,4)$ diagonal entry of
   the fourth-order amplification matrix (line 487) is
   $|\delta_{i,1}|^2 + \frac{\Delta t}{24 T_2^2} Y^{(4)} \ge 0$, whereas the displayed stability
   inequality on line 531 omits the modulus bars around $\delta_{i,1}$ and writes
   $\left|\delta_{i,1}^2 + \frac{\Delta t}{24 T_2^2} Y^{(4)}\right| \le 1$. When $\omega \ne 0$,
   $\delta_{i,1}^2$ can have negative real part and cancel against $\frac{\Delta t}{24 T_2^2} Y^{(4)}$
   while the eigenvalue $|\delta_{i,1}|^2 + \frac{\Delta t}{24 T_2^2} Y^{(4)}$ exceeds $1$.
   A concrete counterexample ($\omega = 2, T_1 = 100, T_2 = 100/199, \Delta t = 1, i = 0$) is proved
   in `Papers.arxiv_2511_12012.not_fourthOrderDephasing_unsq_implies_stable`, and the sharp
   repaired characterization $\left\||\delta_{i,1}|^2 + \frac{\Delta t}{24 T_2^2} Y^{(4)}\right| \le 1$
   is proved in `Papers.arxiv_2511_12012.dephaseOrder4_stable_iff`.

## Scope

All mathematical definitions, propositions, stability criteria, and analytical trajectories in
Sections 1 through 5.1 are formalized with zero `sorry` placeholders:

- **Included**:
  - **Section 1 & Section 2.0**: drift-control Hamiltonians $H(t) = H_d + H_c(t)$, Kraus jump maps,
    Choi's adjoint Kraus characterization, nonlinear trace renormalization, closed-system von
    Neumann reduction and rank invariance, the Steinbach effective-Hamiltonian rewrite
    $H_{\mathrm{eff}} = H + \frac{1}{2\mathrm{i}}\sum_\alpha L_\alpha^* L_\alpha$, homogeneous
    factor ODE transfer, and the exact two-time Duhamel equivalence with global existence,
    uniqueness, trace conservation, and forward density-matrix preservation.
  - **Section 2.1–2.3**: general Nested Picard Iterative (NPI) step superoperators formulated on
    canonical `Quadrature.UnitRule`, explicit Kraus-sum decompositions and complete positivity for
    arbitrary flow-operator approximations, CPTP preservation under trace renormalization,
    inductive arbitrary-order $O(\Delta t^{m+1})$ local truncation error proof (proving the
    induction argument noted in Section 2.1, line 123), polynomial exactness and complete
    positivity of the first- through fourth-order Gaussian quadrature NPI schemes (left-endpoint,
    trapezoidal, midpoint, 2-point Gauss–Radau via `Quadrature.gaussRadauUnitRule`, and 2-point
    Gauss–Legendre), and explicit/implicit approximate flow operators (Forward/Backward Euler,
    Explicit/Implicit Midpoint, Kutta RK3, Classical RK4, and 4th-order Puzynin–Magnus–Padé).
  - **Section 3.1–3.2**: exact $4 \times 4$ vectorized amplification matrices, characteristic
    polynomial factorizations, spectral stability equivalences (explicit and implicit orders 1–4),
    and unconditional A-stability theorems (including $(2,2)$-Padé modulus bounds) for first-
    through fourth-order NPI schemes on single-qubit pure-decay and decay-plus-dephasing test
    problems, together with formal proofs and counterexamples clarifying two remarks/formulas in
    Section 3.2 (lines 414 and 531; see `## Formalization Notes`).
  - **Section 4 & Section 5**: low-rank factor Gram reconstruction and homogeneous ODE factor
    existence, heterogeneous-column horizontal block concatenation of factored NPI steps, unitary
    rectangular SVD decomposition via `Matrix.exists_unitary_full_svd` and `Matrix.rectDiagMatrix`,
    Kraus complete positivity, rank, and trace truncation bounds for truncated SVD and
    hierarchical column-group SVD truncation, heterogeneous-dimension multi-transmon and cavity
    composite/rotating-frame Hamiltonians lifted from `QuantumInformation.bosonAnnihilate` and
    `QuantumInformation.transmonHamiltonian` via `Matrix.subsystemLift` (with exact two-qubit
    specialization and heterogeneous $3 \times 20$ qudit-cavity witness), and exact closed-form
    verification of the Section 5.1 two-qubit Lindblad trajectory.
- **Outside scope**: the empirical floating-point simulation tables, convergence plots, and
  MATLAB nonlinear least-squares curve-fitting plots in Sections 5.1–5.3.

## Module Structure

| Source Section | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1, Section 2.0 | `Papers/arxiv-2511.12012/LindbladDuhamel.lean` | `driftControlHamiltonian`, `krausJumpMap`, `isCompletelyPositive_iff_exists_adjointKraus`, `traceRenormalize`, `vonNeumannTrajectory`, `effectiveHamiltonian`, `gklsGenerator_eq_effectiveGenerator_add_krausJumpMap`, `hasDerivAt_gklsGenerator_iff_duhamel`, `isDensityMatrix_of_hasDerivAt_gklsGenerator` |
| Section 2.1–2.3 | `Papers/arxiv-2511.12012/NestedPicardScheme.lean` | `npiStageUpdate`, `npiStepSuperop`, `isCompletelyPositive_npiStepSuperop`, `isDensityMatrix_traceRenormalize_npiStepSuperop`, `leftEndpointQuad`, `trapezoidalQuad`, `midpointQuad`, `gaussRadau3Quad`, `gaussLegendre4Quad`, `npiOrder1Superop`–`npiOrder4GaussSuperop`, `flowForwardEuler`–`flowMagnusPade4` |
| Section 2.1 (LTE) | `Papers/arxiv-2511.12012/LocalTruncationError.lean` | `npiTower`, `posSemidef_npiTower`, `norm_npiStageUpdate_sub_exact_le`, `exists_const_norm_npiStageUpdate_sub_le`, `exists_const_norm_npiTower_sub_le`, `exists_npi_local_truncation_error_witness` |
| Section 3.1 | `Papers/arxiv-2511.12012/SingleQubitDecay.lean` | `vecMat`, `superopMatrix`, `ampMat`, `ampMat_spectral_stable_iff`, `superopMatrix_npiStepSuperop_qubit`, `gammaAux_one_eq_pade22`, `norm_gammaAux_one_le_one`, `superopMatrix_decayOrder1`–`superopMatrix_decayOrder4`, `decayOrder1_explicit_stable_iff`–`decayOrder4_explicit_stable_iff`, `decayOrder1_implicit_unconditionally_stable`–`decayOrder4_implicit_unconditionally_stable` |
| Section 3.2 | `Papers/arxiv-2511.12012/SingleQubitDephasing.lean` | `qubitDephaseOp`, `decayDephaseAlphaJ`, `superopMatrix_qubitDecayDephase_continuous`, `superopMatrix_dephaseOrder1`–`superopMatrix_dephaseOrder4`, `dephaseOrder1_stable_iff`–`dephaseOrder4_stable_iff`, `dephaseOrder1_implicit_unconditionally_stable`, `not_exists_dephaseOrder1_implicit_unstable`, `dephaseOrder2_fullyImplicit_unconditionally_stable`, `not_fourthOrderDephasing_unsq_implies_stable` |
| Section 4, Section 5 | `Papers/arxiv-2511.12012/LowRankAndExperiments.lean` | `factorGram`, `exists_factor_of_posSemidef_homogeneous`, `npiFactorConcat`, `factorGram_npiFactorConcat`, `exists_unitary_full_svd_reindex`, `svdTruncationMap`, `isCompletelyPositive_svdTruncationMap`, `svdTruncationMap_apply_factorGram`, `exists_cp_svdTruncation`, `exists_cp_npiFactor_svdTruncation`, `hierarchicalSVDTruncation`, `exists_cp_hierarchicalSVDTruncation_svdWitness`, `transmonDriftHam`, `transmonRotatingDriftHam`, `quditCavity_heterogeneous_witness`, `twoQubitExactSol`, `hasDerivAt_twoQubitExactSol`, `isDensityMatrix_twoQubitExactSol`, `rank_twoQubitExactSol_le_two` |
| Umbrella Export | `Papers/arxiv-2511.12012.lean` | Re-exports all six modules in `namespace Papers.arxiv_2511_12012` |
