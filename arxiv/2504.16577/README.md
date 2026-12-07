# Uplink Sum-Rate Maximization for Pinching Antenna-Assisted Multiuser MISO Communications

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical model, fractional programming
reformulations, block coordinate descent updates, and convergence analysis from
`arXiv:2504.16577v1`, proved under standard Lean axioms.

## Source & Attribution

- **Title**: *Uplink Sum-Rate Maximization for Pinching Antenna-Assisted Multiuser MISO Communications* (arXiv metadata title: *Uplink Sum Rate Maximization for Pinching Antenna-Assisted Multiuser MISO*)
- **Author(s)**: Jiarui Zhang, Hao Xu, Chongjun Ouyang, Qiuyun Zou, Hongwen Yang
- **Copyright**: Copyright © 2025 Jiarui Zhang, Hao Xu, Chongjun Ouyang, Qiuyun Zou, Hongwen Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.16577 (`arXiv:2504.16577v1`); arXiv eess.SP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All analytical definitions, lemmas, optimization subproblems, and convergence statements in
Sections II–IV of `arXiv:2504.16577v1` are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Section II (System Model and Problem Formulation)**: Three-dimensional Cartesian geometry in
  `EuclideanSpace ℝ (Fin 3)` for $N$ dielectric waveguides at altitude $d$, $M$ users in the
  $xy$-plane, and the access point feed at $\bm{\psi}_0 = [x_0, 0, d]^{\mathsf{T}}$; free-space
  spatial channel vectors $\mathbf{h}_m$, waveguide phase shifts $\bm{\phi}$, and effective
  channels $\mathbf{g}_m = \bm{\phi} \circ \mathbf{h}_m$; uplink received signal model Eq. (2)
  (`receivedSignal`), SIC residual received signal decomposition (`sicResidualSignal`), linear
  receive combiner SINR (`combinerSinr`), and MMSE receive combiner optimality (`mmseCombiner`,
  `combinerSinr_le_quadInvTerm`, `combinerSinr_mmseCombiner_eq`) deriving Eqs. (3)–(4); Hermitian
  positive definiteness of all interference-plus-noise covariance matrices for $\sigma > 0$ and
  $p_i \ge 0$; MMSE-SIC and MMSE-nSIC achievable sum-rates $\mathcal{R}_{\mathrm{sic}}$ and
  $\mathcal{R}_{\mathrm{nsic}}$; invariance of $\mathcal{R}_{\mathrm{sic}}$ under arbitrary user
  decoding-order permutations $\pi \in S_M$ via the matrix determinant lemma
  (`PaperLib.LinearAlgebra.Matrix.Woodbury`); feasibility compactness, continuity, and existence
  of global maximizers for $\mathcal{P}_{\mathrm{sic}}$ and $\mathcal{P}_{\mathrm{nsic}}$;
  full-power saturation ($p_m^\star = P_{\max} > 0$) of every MMSE-SIC global maximizer; and
  phase-invariance of the conventional centered uniform linear array baseline.
- **Section III-A (Fractional Programming & Block Coordinate Descent for MMSE-SIC)**:
  Sherman-Morrison-Woodbury rank-one matrix and quadratic-form update identities; Lemma 1
  (`\label{Lemma1}`, Eqs. 6–7) establishing the Lagrangian dual transform $\mathcal{F}_1$ (bridged
  to `PaperLib.Optimization.FractionalProgramming.Basic.lagrangianDualObj`), the optimal
  auxiliary multipliers $\alpha_m^\dagger = \frac{\mathcal{A}_m}{1 - \mathcal{A}_m}$, and both
  literal $\alpha_m > 0$ and $\alpha_m \ge 0$ equivalences between $\mathcal{P}_{\mathrm{sic}}$ and
  $\mathcal{P}_1$; Lemma 2 (`\label{Lemma2}`, Eqs. 8–9) establishing the quadratic transform
  $\mathcal{F}_2$, the optimal MMSE receive combiners $\bm{\beta}_m^\dagger$, and equivalences
  between $\mathcal{P}_{\mathrm{sic}}$, $\mathcal{P}_1$, and $\mathcal{P}_2$; the pinching-antenna
  position subproblem $\mathcal{P}_3$ (Eq. 10), its repaired componentwise expansion in terms of
  $C_{m,n}$ and exact partial derivative $\frac{\partial f_1}{\partial x_n^p}$ (together with
  counterexamples on `simulationPass` under strict feasibility $0 < p_m, 0 < \alpha_m$ to the
  printed expressions in Eqs. 11–13; see `## Formalization Notes`), Algorithm 1
  backtracking coordinate ascent with $\lfloor \log_3(l_0/l_{\min}) \rfloor + 1$ termination bound,
  strict ascent at non-stationary points, and projected KKT stationarity; the convex power
  allocation subproblem $f_3$ (Eqs. 14–15, proved globally optimal via
  `PaperLib.Optimization.FractionalProgramming.QuadBall.isMaxOn_boxQuadMax_of_nonneg` with
  explicit $B_m = 0$ and $\Re(a_m) < 0$ guards and exact agreement with Eq. 15 whenever $B_m > 0$
  and $\Re(a_m) \ge 0$); and Algorithm 2 (`\label{Algorithm_BCD}`, Eq. 16)
  monotone sum-rate ascent, uniform upper bound over feasible configurations, convergence, and
  intended-domain non-vacuity on `simulationPass`.
- **Section III-B & Section IV (MMSE-nSIC Reformulation & Analytical Comparisons)**:
  Complete parallel fractional programming transforms (Lemma 1 and Lemma 2 equivalences and
  $\alpha_m > 0$ supremum equalities), exact PA coordinate derivative
  $\frac{\partial f_1^{\mathrm{nsic}}}{\partial x_n^p}$, Algorithm 1, guarded power update,
  Algorithm 2 monotone convergence, and non-vacuity for $\mathcal{P}_{\mathrm{nsic}}$; the
  Section IV simulation benchmark parameters `simulationPass` ($N = 4, M = 4, f_c = 28\text{ GHz},
  D_x = 15\text{ m}, D_y = 20\text{ m}, n_{\mathrm{eff}} = 1.4, d = 5\text{ m}, \sigma^2 =
  -90\text{ dBm}, P_{\max} = 10\text{ dBm}$); Loewner-order proof that $\mathcal{R}_{\mathrm{nsic}}
  \le \mathcal{R}_{\mathrm{sic}}$ pointwise; monotonicity of optimal sum-rate in $P_{\max}$; and
  superiority of the achievable PASS sum-rate over the conventional fixed-antenna uniform linear
  array baseline. Empirical Monte Carlo averages over $10{,}000$ random channel realizations
  plotted in Figs. 2–4 are simulation benchmarks rather than analytical theorems; their deterministic
  parameter configuration and structural comparisons are formalized in `Defs.lean`, `SystemModel.lean`,
  `BlockCoordinateDescent.lean`, and `NsicOptimization.lean`.

## Formalization Notes

Two statement discrepancies in Section III-A.2 of `arXiv:2504.16577v1`
(`Uplink_Sum_Rate_Maximization_for_Pinching_Antenna_Assisted_Multiuser_MISO.tex`)
are accompanied by compiling standard-Lean-axioms counterexamples on the Section IV benchmark
`simulationPass` (under strict feasibility $x_n^p \in [-D_x, D_x]$, $0 < p_m \le P_{\max}$, and
$\alpha_m > 0$) and sharp repaired theorems in `Papers/arxiv_2504_16577/PositionOptimization.lean`:

1. **Section III-A.2, Eq. (11) (`\label{P_xn_p}`, lines 216–220 of `Uplink_Sum_Rate_Maximization_for_Pinching_Antenna_Assisted_Multiuser_MISO.tex`, `arXiv:2504.16577v1`)**:
   Since $\mathbf{g}_m = \bm{\phi} \circ \mathbf{h}_m$ with $h_{m,n} = \eta^{1/2} C_{m,n}$ in
   Eq. (1), the printed Eq. (11) expansion of $f_1(\bm{\Psi}^p)$ in Eq. (10a)
   prints prefactor $\eta$ instead of $\eta^{1/2}$ in the linear term
   $2\eta\sqrt{1+\alpha_m}\sqrt{p_m}\Re(\sum_{n=1}^N \overline{\beta_{m,n}} C_{m,n})$ and prints
   user index $m$ instead of interference index $i$ in $C_{m,n}\overline{C_{m,n'}}$ inside the
   quadratic sum $\sum_{i=m}^M$.
   - Counterexample: `Papers.arxiv_2504_16577.f2PositionPrinted_ne_f1PositionObjective_simulationPass`.
   - Sharp repair: `Papers.arxiv_2504_16577.f1PositionObjective_eq_f2PositionExpanded`, proving
     $f_1(\bm{\Psi}^p) = f_2^{\mathrm{repaired}}(\bm{\Psi}^p)$ (`f2PositionExpanded`) with linear
     prefactor $2\eta^{1/2}\sqrt{1+\alpha_m}\sqrt{p_m}$ and quadratic factors
     $C_{i,n}\overline{C_{i,n'}}$.
2. **Section III-A.2, Eqs. (12)–(13) (`\label{gradient_xnp}`, lines 222–233 of `Uplink_Sum_Rate_Maximization_for_Pinching_Antenna_Assisted_Multiuser_MISO.tex`, `arXiv:2504.16577v1`)**:
   Differentiating $C_{m,n}(x_n^p)$ with respect to $x_n^p$ gives
   $$\frac{\partial C_{m,n}}{\partial x_n^p} = C_{m,n}\left(\frac{x_m - x_n^p}{\|\mathbf{u}_m - \bm{\psi}_n^p\|^2} - j\left(\frac{2\pi}{\lambda_g} - \frac{2\pi}{\lambda}\frac{x_m - x_n^p}{\|\mathbf{u}_m - \bm{\psi}_n^p\|}\right)\right).$$
   In printed Eqs. (12)–(13), Eq. (12) omits the factor $2$, uses $\eta$ instead of $\eta^{1/2}$, and
   omits $\Re(\cdot)$; $D_m$ and $E_m$ retain only the amplitude factor of $\partial C_{m,n}/\partial x_n^p$
   (omitting the phase derivative, with $E_m$ also using index $m$ instead of $i$ and missing the
   conjugate cross term); and $F_m$ uses index $m$ instead of $i$, retains an uncancelled phase factor
   $e^{-2j\pi\|\mathbf{u}_m - \bm{\psi}_n^p\|^2/\lambda}$, and reverses the sign to $x_n^p - x_m$.
   - Counterexample: `Papers.arxiv_2504_16577.printedGradF2_ne_f1PositionCoordDeriv_simulationPass`.
   - Sharp repair: `Papers.arxiv_2504_16577.hasDerivAt_unitChannel_coord` and
     `Papers.arxiv_2504_16577.hasDerivAt_f1PositionObjective_coord`, proving the exact coordinate
     derivatives `unitChannelCoordDeriv` and `f1PositionCoordDeriv`.

Minor notation normalizations between the compiled preprint and the Lean 4 formalization: Eqs. (3)–(4)
print $\sigma^2 \mathbf{I}_L$ for $N$ waveguides (formalized as $\sigma^2 \mathbf{I}_N$); Eq. (5c)
abbreviates $[-D, D]$ for $[-D_x, D_x]$; Eq. (6a) prints $\log(1+\alpha_k)$ inside a sum over $m$
(formalized as $\log(1+\alpha_m)$); and Lemma 1/Lemma 2 equivalences are formalized both for literal
$\alpha_m > 0$ (under `AdmissiblePass`) and extended $\alpha_m \ge 0$.

## Section-to-Module Mapping

| Paper Section / Item | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section II-A & II-B definitions, Eqs. (1)–(5c) & Section IV benchmark | `Papers/arxiv_2504_16577/Defs.lean` | `UplinkPass`, `AdmissiblePass`, `simulationPass`, `admissiblePass_simulationPass`, `paPosition`, `userPosition`, `apPosition`, `spatialChannel`, `phaseShiftVec`, `unitChannel`, `effectiveChannel`, `receivedSignal`, `interferenceMatrix`, `sumRateSic`, `sumRateNsic`, `sumRateSicPerm`, `IsFeasiblePower`, `IsFeasiblePosition`, `IsFeasibleAllocation` |
| Section II-A & II-B analysis: PosDef, MMSE combiner optimality, residual signal, decoding-order invariance, maximizer existence, full-power saturation, ULA phase-invariance | `Papers/arxiv_2504_16577/SystemModel.lean` | `interferenceMatrix_posDef`, `sicResidualSignal`, `combinerSinr`, `mmseCombiner`, `combinerSinr_le_quadInvTerm`, `combinerSinr_mmseCombiner_eq`, `det_add_rankOneChannel_re`, `sumRateSic_eq_log_det`, `sumRateSicPerm_eq_sumRateSic`, `isCompact_feasibleAllocation`, `continuous_sumRateSic`, `continuous_sumRateNsic`, `exists_isMaxOn_sumRateSic`, `exists_isMaxOn_sumRateNsic`, `isMaxOn_sumRateSic_power_eq_Pmax`, `isMaxOn_sumRateSic_sicSinr_pos`, `sumRateSic_conventionalX_eq_spatial`, `sumRateNsic_conventionalX_eq_spatial` |
| Section III-A, Lemma 1 (`\label{Lemma1}`, Eqs. 6–7), Lemma 2 (`\label{Lemma2}`, Eqs. 8–9), Section III-A.1 & Loewner/rate bounds | `Papers/arxiv_2504_16577/FractionalProgramming.lean` | `inv_add_rankOneChannel_eq`, `quadInvTerm_add_rankOneChannel`, `quadInvTerm_add_posSemidef_le`, `sumRateUpperBound`, `nsicSinr_le_sicSinr`, `sumRateNsic_le_sumRateSic`, `sicMseTerm`, `optimalAlpha`, `f1Objective`, `f1Objective_eq_lagrangianDualObj`, `lemma1_problem_equivalence_pos`, `sSup_f1Objective_pos_eq_sSup_sumRateSic`, `f2Objective`, `optimalBeta`, `lemma2_problem_equivalence_pos`, `psic_p2_problem_equivalence_pos`, `sSup_f2Objective_pos_eq_sSup_sumRateSic` |
| Section III-A.2, Eqs. (10)–(13) & Algorithm 1 | `Papers/arxiv_2504_16577/PositionOptimization.lean` | `f1PositionObjective`, `p3_subproblem_equivalence`, `f2PositionExpanded`, `f1PositionObjective_eq_f2PositionExpanded`, `f2PositionPrinted`, `f2PositionPrinted_ne_f1PositionObjective_simulationPass`, `unitChannelCoordDeriv`, `hasDerivAt_unitChannel_coord`, `f1PositionCoordDeriv`, `hasDerivAt_f1PositionObjective_coord`, `printedGradF2`, `printedGradF2_ne_f1PositionCoordDeriv_simulationPass`, `gdBacktrackTrials`, `div_three_pow_gdBacktrackTrials_lt`, `gdCoordStep`, `gdPositionSweep`, `gdPositionRun`, `IsProjectedStationary`, `strict_ascent_gdCoordStep_of_not_stationary`, `isProjectedStationary_of_isMaxOn_f1PositionObjective` |
| Section III-A.3, Eqs. (14)–(16), Algorithm 2 & Section IV comparisons | `Papers/arxiv_2504_16577/BlockCoordinateDescent.lean` | `powerCoeffB`, `powerCoeffA`, `f3UserObjective`, `f3PowerObjective`, `convexOn_f3UserObjective`, `hasDerivAt_f3UserObjective`, `optimalPower`, `optimalPower_eq_eq15`, `le_f2Objective_optimalPower`, `bcdStepSic`, `bcdTrajectorySic`, `bcd_convergence_chain`, `sumRateSic_le_bcdStepSic`, `bcdTrajectorySic_sumRateSic_converges`, `conventionalSumRateSic_le_sSup_passSumRateSic`, `conventionalSumRateNsic_le_sSup_passSumRateNsic`, `sSup_passSumRateSicSet_mono_Pmax`, `simulationPass_bcd_nonvacuity` |
| Section III-B (MMSE-nSIC FP, PA derivative, Algorithm 1, power update & Algorithm 2 BCD convergence) | `Papers/arxiv_2504_16577/NsicOptimization.lean` | `nsicMseTerm`, `optimalAlphaNsic`, `f1ObjectiveNsic`, `lemma1Nsic_problem_equivalence`, `sSup_f1ObjectiveNsic_pos_eq_sSup_sumRateNsic`, `f2ObjectiveNsic`, `optimalBetaNsic`, `pnsic_p2_problem_equivalence`, `sSup_f2ObjectiveNsic_pos_eq_sSup_sumRateNsic`, `f1PositionCoordDerivNsic`, `hasDerivAt_f1PositionObjectiveNsic_coord`, `gdPositionRunNsic`, `optimalPowerNsic`, `le_f2ObjectiveNsic_optimalPowerNsic`, `bcdStepNsic`, `bcdTrajectoryNsic`, `bcd_convergence_chain_nsic`, `bcdTrajectoryNsic_sumRateNsic_converges`, `simulationPass_bcdNsic_nonvacuity` |
