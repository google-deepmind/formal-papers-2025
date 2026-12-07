# Reactive Power Flow Optimization in AC Drive Systems (`arXiv:2504.10360v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sanjay Chandrasekaran, Catalin Arghir, Pieder Jörg, Florian Dörfler, and
Silvia Mastellone, *Reactive power flow optimization in AC drive systems* (`arXiv:2504.10360v2`,
2025).

## Formalization Notes

This note records mathematical discrepancies identified in the compiled LaTeX source of
Sanjay Chandrasekaran, Catalin Arghir, Pieder Jörg, Florian Dörfler, and Silvia Mastellone,
*Reactive power flow optimization in AC drive systems* (`arXiv:2504.10360v2`,
`control.tex` and `CDC2025.tex`), together with their repairs and
formal counterexamples in `Papers/arxiv_2504_10360/WitnessesAndErrata.lean`.

1. **Modulation-norm expansion and derivative (`control.tex`, Section III, lines 170 and 176)**:
   - *Compiled text*: Writes
     `\|m_g\|^2 {v_{dc}^{\mathrm{ref}}}^2 = \|v_g\|^2 - 2 R_g P_g^\star - 2 \omega_g L_g Q_g^\star + (\|Z_g\|^2 / \|v_g\|^2)(P_g^{\star 2} + Q_g^{\star 2})`
     and `\nabla_{Q_g^\star} \|m_g\|^2 = (2 / {v_{dc}^{\mathrm{ref}}}^2)(-\omega_g L_g + (\|Z_g\|^2 / \|v_g\|^2) Q_g^\star)`,
     using the current-loop controller bandwidth `\omega_g` (Eq. (9), line 143)
     instead of the nominal grid angular frequency `\omega_0` (`Z_g = [[R_g, -\omega_0 L_g], [\omega_0 L_g, R_g]]`, line 55).
   - *Counterexample & repair*: Whenever `L_g ≠ 0`, `v_g ≠ 0`, `v_{dc}^{\mathrm{ref}} ≠ 0`, and
     `\omega_g ≠ \omega_0`, the formula with `\omega_g` fails (`erratum1_mod_norm_omega_g_counterexample`).
     Replacing `\omega_g` with `\omega_0` matches `Z_g` and yields the unique global minimizer
     `Q_g^{mm} = \omega_0 L_g \|v_g\|^2 / \|Z_g\|^2` (`norm_sq_unsatModVector_mul_sq`,
     `hasDerivAt_norm_sq_unsatModVector`, `isMinOn_norm_sq_unsatModVector_minModReactivePower`).

2. **Activation-function arguments (`control.tex`, Section III.A, lines 203–205 vs. block diagrams)**:
   - *Compiled text*: Defines `\Gamma_1(i_g^\star) = \|i_g^\star\| - \min(\|i_g^\star\|, i_{g,\mathrm{max}})`
     and `\Gamma_2(m_g) = \|m_g\| - \min(\|m_g\|, 1/\sqrt{2})` directly on the post-saturation
     signals `i_g^\star` (Eq. (8)) and `m_g` (Eq. (9b)).
   - *Counterexample & repair*: Since `\|i_g^\star\| ≤ i_{g,\mathrm{max}}` and `\|m_g\| ≤ 1/\sqrt{2}`
     hold after circular saturation, evaluating `\Gamma_1` and `\Gamma_2` on the post-saturation
     outputs makes both activations identically zero (`erratum6_post_saturation_activation_vanishes`).
     As shown in the block diagrams (`igs_block.pdf` and `mg_block.pdf`), `\Gamma_1` and `\Gamma_2`
     take the unsaturated reference vectors prior to circular limiting.

3. **Steady-state active-power balance (`control.tex`, Section IV, line 324)**:
   - *Compiled text*: States `P_g^\star = D(\omega^{\mathrm{ref}})^2 + G_{dc}(v_{dc}^{\mathrm{ref}})^2 + \omega^{\mathrm{ref}} \tau_l`
     at steady state of Eq. (1) and Eq. (8).
   - *Counterexample & repair*: From Eq. (1c), `v_{dc}^{\mathrm{ref}} m_g = v_g - Z_g i_g^\star`,
     so `v_{dc}^{\mathrm{ref}} m_g^\top i_g^\star = v_g^\top i_g^\star - R_g \|i_g^\star\|^2 = P_g^\star - R_g \|i_g^\star\|^2`.
     Along a full unsaturated closed-loop equilibrium of both Eq. (1) and the cascaded
     PI inner loop with `R_g = 1/5 > 0`, `L_g = 2/5 > 0`, and `\|m_g\| ≤ 1/\sqrt{2}`, we have
     `P_g^\star = 2 ≠ 1` (`erratum2_steady_state_active_power_resistance_counterexample`). The
     exact equilibrium active power is
     `P_g^\star = D(\omega^{\mathrm{ref}})^2 + G_{dc}(v_{dc}^{\mathrm{ref}})^2 + \omega^{\mathrm{ref}} \tau_l + R_g \|i_g^\star\|^2`
     (`closedLoop_steady_state_activePower`, `closedLoop_steady_state_activePower_of_equilibrium`).

4. **Sign in intermediate display (`CDC2025.tex`, Appendix, Eq. (21), line 137)**:
   - *Compiled text*: Prints `- \mu(k)(H(k)^\top i_g(k+1) + \bar{H}(k)^\top \bar{i}_g^\star(k))`
     when subtracting `\bar{Q}_g^\star(k) - \mu(k) \Phi(\bar{Q}_g^\star(k), \bar{i}_g^\star(k))`
     from `Q_g^\star(k) - \mu(k) \Phi(Q_g^\star(k), i_g(k+1))`.
   - *Counterexample & repair*: With the printed `+` sign, the displayed bound fails strictly
     (`3/2 > 1/2`, `erratum4_firsteqn_sign_counterexample`). Subtracting the two composite
     gradients produces `- \mu(k)(H(k)^\top i_g(k+1) - \bar{H}(k)^\top \bar{i}_g^\star(k))`,
     which immediately yields `- \mu(k) H(k)^\top (i_g^\star(k) - \bar{i}_g^\star(k))` in
     Eq. (22) (line 143).

5. **Absolute value on contraction rate `\epsilon(lm)` (`control.tex`, Theorem 1, Eq. (17), line 335)**:
   - *Compiled text*: Writes `\psi((l+1)m) \le \epsilon(lm) \psi(lm) + |\Delta \bar{Q}_g^\star(lm)| + \dots`
     for `\mu(k) \in (0, 2\|v_g(k)\|^2 / (1 + \gamma \|v_g(k)\|^2))`.
   - *Counterexample & repair*: When `\mu(k) \in (\|v_g(k)\|^2 / (1 + \gamma \|v_g(k)\|^2), 2\|v_g(k)\|^2 / (1 + \gamma \|v_g(k)\|^2))`,
     `\epsilon(lm) = 1 - \mu(lm)(\gamma + \|v_g(lm)\|^{-2}) < 0` while `\psi(lm) > 0`, making
     `\epsilon(lm) \psi(lm) < 0` (`erratum3_signed_contraction_counterexample`). Using `|\epsilon(lm)| \psi(lm)`,
     as derived in `CDC2025.tex` lines 162 and 173, holds for the entire learning-rate interval
     (`theorem1_ofo_recursive_bound`, with `theorem1_ofo_recursive_bound_nonneg` when `0 \le \epsilon(lm)`).

6. **Inter-trigger optimal trajectory variation (`control.tex`, Theorem 1, line 338, and `CDC2025.tex`, line 132)**:
   - *Compiled text*: Defines `\Delta \bar{Q}_g^\star(k) = \bar{Q}_g^\star(k) - \bar{Q}_g^\star(k+1)` while
     describing it as the change in optimal reactive power between two OFO trigger instants.
   - *Counterexample & repair*: For `m ≥ 2`, `lm + 1` lies inside the constant-disturbance period
     `[lm, lm + m - 1]` (Assumption 3), so `\bar{Q}_g^\star(lm) - \bar{Q}_g^\star(lm + 1) = 0`,
     whereas the disturbance and optimizer jump between `lm + m - 1` and `(l+1)m`
     (`erratum4_inter_trigger_opt_jump_counterexample`). Using `|\bar{Q}_g^\star(lm) - \bar{Q}_g^\star((l+1)m)|`
     (which reduces to `|\bar{Q}_g^\star(lm) - \bar{Q}_g^\star(lm+1)|` when `m = 1`) makes Theorem 1 exact
     for every `m ≥ 1` (`theorem1_ofo_recursive_bound`).

7. **Geometric ratio in transient bound (`CDC2025.tex`, Appendix, Eq. (26), lines 187 and 189)**:
   - *Compiled text*: Unrolls `\mathcal{T}_3(t) \le C_1 e^{-C_2 m} \mathcal{T}_3(t-1) + 2 i_{g,\mathrm{max}}`
     to `(C_1 e^{-C_2 m})^t \|i_g(0) - i_g^\star(0)\| + 2 i_{g,\mathrm{max}} (1 - (C_1 e^{-C_2})^t) / (1 - C_1 e^{-C_2})`
     (and line 189 prose writes `\|i_g^\star(k) - i_g^\star(m)\| \le i_{g,\mathrm{max}}` rather than
     `2 i_{g,\mathrm{max}}`).
   - *Counterexample & repair*: Each outer-loop step spans `m` inner steps, so the geometric ratio
     in both terms is `r = C_1 e^{-C_2 m}` (`innerLoop_transient_bound`), matching line 189
     (`C_1 e^{-C_2 m} < 1`) and Corollary 1 (`1 - C_1 e^{-C_2 m}`). Under `m = 2`, `C_2 = \log 2 > 0`,
     time-scale separation holds both at `C_1 = 2` (`r = 1/2 < 1`), where the printed denominator
     `1 - C_1 e^{-C_2} = 0` vanishes, and at `C_1 = 3` (`r = 3/4 < 1`), where `1 - C_1 e^{-C_2} = -1/2 ≠ 0`
     is nonzero yet the printed factor `(1 - (C_1 e^{-C_2})^t) / (1 - C_1 e^{-C_2})` diverges to
     `+\infty` (already `65/8 > 4 = (1 - r)^{-1}` at `t = 4`), whereas the repaired factor
     `(1 - r^t) / (1 - r)` converges to `(1 - r)^{-1} = 4`
     (`erratum7_transient_geom_ratio_counterexample`).

8. **Overvoltage factor `\alpha_v` in Corollary 1 (`control.tex`, Corollary 1, Eq. (18), line 357)**:
   - *Compiled text*: Substitutes `v_{g,\mathrm{max}} i_{g,\mathrm{max}} = \alpha_q P_{g,\mathrm{max}}`
     in the asymptotic bound, whereas Section II.B (lines 81 and 86) defines
     `v_{g,\mathrm{max}} = \alpha_v v_{g,\mathrm{nom}}` and `i_{g,\mathrm{max}} = \alpha_q P_{g,\mathrm{max}} / v_{g,\mathrm{nom}}`,
     so `v_{g,\mathrm{max}} i_{g,\mathrm{max}} = \alpha_v \alpha_q P_{g,\mathrm{max}}`.
   - *Counterexample & repair*: When `\alpha_v > 1` (such as `\alpha_v = 1.1` in line 81), the bound
     without `\alpha_v` is strictly smaller than the bound derived from `\|v_g(k)\| ≤ v_{g,\mathrm{max}}`
     (`erratum5_corollary1_overvoltage_factor_counterexample`). Including `\alpha_v` gives
     `corollary1_ofo_asymptotic_bound`, which specializes to Eq. (18) verbatim
     when `\alpha_v = 1` (`corollary1_ofo_asymptotic_bound_nominal`).

9. **Discrete OFO block-diagram sensitivity matrix (`results.tex`, line 46, Fig. `OFO_Block.pdf`)**:
   - *Compiled text*: Depicts the grid-voltage sensitivity block `S = [[0, 1], [1, 0]]` (`sMatrix`)
     and defines `\gamma = k_\gamma T_s / ‖v_g‖^2` on line 33.
   - *Counterexample & repair*: For a `d`-axis aligned voltage `v_g = (1, 0)` and `i_g = (0, 1)`,
     `S v_g = (0, 1) ≠ (0, -1) = -J v_g`, so `ofoBlockStep` steps to `-1` while Eq. (16) steps
     to `+1` (`erratum8_ofo_block_sensitivity_counterexample`). `ofoBlockStep` formalizes
     `OFO_Block.pdf` verbatim using `sLin`, while `ofoBlockStep_eq_pgd_of_neg_jLin` establishes
     exact agreement with Eq. (16) under `S v_g = -J v_g`, `\mu ‖v_g‖^{-2} = k_\mu T_s`, and
     `\mu \gamma = k_\gamma T_s`.

## Source & Attribution

- **Title**: *Reactive power flow optimization in AC drive systems*
- **Author(s)**: Sanjay Chandrasekaran, Catalin Arghir, Pieder Jörg, Florian Dörfler, Silvia Mastellone
- **Copyright**: Copyright © 2025 Sanjay Chandrasekaran, Catalin Arghir, Pieder Jörg, Florian Dörfler, Silvia Mastellone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.10360 (`arXiv:2504.10360v2`); arXiv eess.SY (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope & Structure

All mathematical definitions, optimization formulations, convergence theorems, non-vacuity
witnesses, and formalization notes counterexamples from the source archive (`CDC2025.tex`,
`intro.tex`, `control.tex`, and the controller block diagrams in `results.tex` plus `figures/*.pdf`)
are formalized inside `namespace Papers.arxiv_2504_10360` and proved under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- `Papers/arxiv_2504_10360.lean` — Umbrella module importing and re-exporting all submodules.
- `Papers/arxiv_2504_10360/DriveModel.lean` — Section II.A–B: power-invariant
  Clarke (`clarkeMatrix`), Park (`parkMatrix`), and `dq0` (`dq0Matrix`, `dq0Transform`)
  orthogonal transformations on `EuclideanSpace ℝ (Fin 3)`, planar `90°` rotation (`jMatrix`,
  `jLin`), grid impedance (`impedanceMatrix`, `impedanceLin`, `impedanceCLM`), instantaneous active
  and reactive power (`activePower`, `reactivePower`), drive rating relations (`rating_product_eq`,
  Eq. (5)), average-switch drive ODEs (`IsDriveSolution`, Eq. (1)), and
  instantaneous power balance (`drive_energy_balance`).
- `Papers/arxiv_2504_10360/InnerLoopAndModulation.lean` — Section II.C & III.A: scalar and circular
  saturations (`scalarSat`, `circSat`, `circSat_eq_min_div_norm_smul` via `Optimization.metricProj`
  and `TauCeti.projClosedBall`), cascaded inner-loop PI controllers (`speedTorqueRef`, `dcPowerRef`,
  `currentRefSat`, `modVectorCtrl`, `IsInnerClosedLoopSolution`), closed-loop steady-state active
  power balance (`closedLoop_steady_state_activePower`,
  `closedLoop_steady_state_activePower_of_equilibrium`), unsaturated steady-state current map,
  current-magnitude minimization (`isMinOn_norm_sq_steadyStateCurrent_zero`), and sensitivity
  (`steadyStateCurrent`, `steadyStateSensitivity`, Appendix Remark 4),
  minimum-modulation coordinates and modulation disk (`minModReactivePower`, `minModActivePower`,
  `norm_sq_v_sub_impedanceLin_eq_disk`, `isMinOn_norm_sq_unsatModVector_minModReactivePower`,
  `PQ_map6.pdf`), and activation-function dynamics (`currentActivation`, `modActivation`,
  `modActivation_eq_norm_sub_circSat`, `IsActivationFlow`, `activationFlow_endpoint_drift`).
- `Papers/arxiv_2504_10360/OfoFormulation.lean` — Section III.B–C & discrete controller diagrams:
  OFO objective and partial derivatives (`ofoObjective`, `hasDerivAt_ofoObjective_Q`,
  `hasFDerivAt_ofoObjective_i`, `ofoReducedObjective`), closed compact convex feasible set and
  current limit (`ofoConstraintSet`, `norm_steadyStateCurrent_le_of_mem_ofoConstraintSet`,
  Eq. (15)), strong convexity (`strongConvexOn_ofoReducedObjective`,
  Remark 3), composite gradient (`ofoCompositeGrad`,
  `hasDerivAt_ofoReducedObjective`), pointwise and finite-horizon constrained minimizer existence,
  uniqueness, variational inequality, and projected-gradient fixed-point characterization
  (`existsUnique_ofoMinimizer`, `existsUnique_ofoOptimalTrajectory`,
  `ofoMinimizer_eq_metricProj_sub_smul_compositeGrad`), periodic trigger (`ofoTrigger`), projected
  gradient descent trajectories (`IsOfoTrajectory`, Eq. (16)), and discrete-time controller
  steps (`afDiscreteStep`, `ofoBlockStep`, `ofoBlockStep_eq_pgd_of_neg_jLin`).
- `Papers/arxiv_2504_10360/Convergence.lean` — Section IV & Appendix A: contraction rate
  (`ofoContractionRate`, `abs_ofoContractionRate_lt_one`, `abs_ofoContractionRate_le`), tracking
  error (`ofoError`), inner-loop exponential stability (`IsInnerLoopExpStable`), piecewise-constant
  disturbance assumption (`IsPiecewiseConstantDisturbance`), derived inter-trigger optimizer
  constancy and monotonicity (`ofoMinimizer_piecewiseConstant`, `ofoError_le_of_not_trigger`),
  **Theorem 1** (`theorem1_ofo_recursive_bound_general_mu`, `theorem1_ofo_recursive_bound`,
  `theorem1_ofo_recursive_bound_contractive`, and `theorem1_ofo_recursive_bound_nonneg`,
  Eq. (17)), recursive unrolling (`ofoError_unroll`, Eq. (25)),
  inner-loop transient geometric bound (`innerLoop_transient_bound`, Eq. (26)), and
  **Corollary 1** (`corollary1_ofo_asymptotic_bound`, `corollary1_ofo_asymptotic_bound_of_feasible`,
  `corollary1_ofo_asymptotic_bound_nominal`, and `corollary1_ofo_asymptotic_bound_of_step_bound`,
  Eq. (18)) via `Filter.limsup`.
- `Papers/arxiv_2504_10360/WitnessesAndErrata.lean` — Joint intended-domain non-vacuity witness
  (`nonvacuity_drive_and_ofo_witness`) and totalization-free formal counterexamples for all
  discrepancies catalogued in `## Formalization Notes`.

Section V (`results.tex`) reports numerical software-in-the-loop
time-domain simulation experiments on a 7 MVA / 5 kV three-level ANPC pumped-hydro drive setup and
contains no mathematical theorems; its discrete-time Forward-Euler activation controller and OFO
block-diagram implementations (`AF_Block`, `OFO_Block`) are formalized in `OfoFormulation.lean`.
