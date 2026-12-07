# Analysis and Experiments of the Dissipative Twistcar (`arXiv:2506.19112v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, Euler–Lagrange derivations, nonholonomic reduction, nondimensionalization, symmetric and asymmetric perturbation expansions, direction-reversal thresholds, and skidding/uphill extensions from Rom Levy, Ari Dantus, Zitao Yu, and Yizhar Or, *"Analysis and experiments of the dissipative Twistcar: direction reversal and asymptotic approximations"* (`arXiv:2506.19112v3`).

## Source & Attribution

- **Title**: *Analysis and experiments of the dissipative Twistcar: direction reversal and asymptotic approximations*
- **Author(s)**: Rom Levy, Ari Dantus, Zitao Yu, Yizhar Or
- **Copyright**: Copyright © 2026 Rom Levy, Ari Dantus, Zitao Yu, Yizhar Or (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.19112 (`arXiv:2506.19112v3`); arXiv cs.RO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Empirical Notes

- **Mathematical scope covered**: All mathematical derivations, block DAE formulations, reduced equations, nondimensionalization, asymptotic expansions (`O(1)`, `O(ε)`, `O(ε²)`, and mixed `O(ε φ₀)`), closed-form linear ODE solutions and uniqueness, period averages, mean path curvature, direction-reversal thresholds, and Section VI extensions from `bare_jrnl_new_sample4.tex` (`arXiv:2506.19112v3`).
- **Simulation and experimental visualizations**: Numerical `ode45` time-series plots (Figs. 2–5, 7–8, 10, 12) and physical VICON tracking measurements (Section V, Figs. 6–9) are empirical/numerical visualizations rather than closed-form theorems; the formalization verifies the exact governing `6 × 6` and `4 × 4` block systems, analytical ODE solutions, and parameter configurations (Eqs. (14)–(15), Eq. (38), Eqs. (39)–(43), Table I).

## Formalization Notes

All references below refer to `bare_jrnl_new_sample4.tex` (`arXiv:2506.19112v3`). Items 1–3 document mathematical discrepancies identified during formalization, each paired with a compiling counterexample and a repaired formalization with all downstream theorems proved; item 4 documents the exact asymptotic sign and inertia threshold for Table I's `Forward Configuration`. (Additionally, in Section IV, Eq. (22), `bare_jrnl_new_sample4.tex:275` prints `S^T M Ṡ v_b` where the reduced velocity vector `v_r = [v_∥, φ̇]ᵀ` is dimensionally required; `Papers.arxiv_2506_19112.reduced_equations_of_motion` uses `v_r`.)

1. **Section IV, Eq. (24) (`bare_jrnl_new_sample4.tex:285`) — Composite-body center of mass and parallel-axis inertia**:
   - *Printed statement*: Eq. (24) incorporates point-mass `m₀` at distance `b₀` from `P₁` into link 1 via `m₁ = m₁* + m₀` and `J₁ = J₁* + m₀ (b₀ - b₁)²`, leaving `b₁ = b₁*` unchanged.
   - *Counterexample & repair*: By Steiner's theorem for two rigidly attached planar bodies `(m₁*, b₁*, J₁*)` and `(m₀, b₀, 0)` on link 1, the composite center of mass shifts to `b₁ = (m₁* b₁* + m₀ b₀) / (m₁* + m₀)` (`TwistcarParams.mergedB1Exact`) and the centroidal inertia is `J₁ = J₁* + (m₁* m₀ / (m₁* + m₀)) (b₀ - b₁*)²` (`TwistcarParams.mergedJ1Exact`). On the Section III / Fig. 3 configuration `p = simParamsWithMass 2` (`m₁* = 1, m₀ = 2, b₁* = 3/20, b₀ = 1/20, l₁ = 3/10, l₂ = 1/5, b₂ = 1/10, m₂ = 3/10, J₁* = 3/400, J₂ = 1/1000, d = 1/20, c = 1/2`, `bare_jrnl_new_sample4.tex:218`), `Papers.arxiv_2506_19112.kineticEnergy_composite_printed_counterexample` (`Nondim.lean`) proves that at `q = 0, q̇ = [0, 0, 1, 0]ᵀ`, the exact kinetic energy is `21 / 500` whereas the printed rule gives `9 / 125`; `Papers.arxiv_2506_19112.simParamsWithMass_two_printed_reversal_neg` (`DirectionReversal.lean`) shows the printed merge yields `ξ = -5 / 27 < 0` instead of `ξ = 1 / 9 > 0`. Using the exact Steiner merge, `Papers.arxiv_2506_19112.kineticEnergy_composite_exact`, `Papers.arxiv_2506_19112.forwardAccDim_composite_exact`, and `Papers.arxiv_2506_19112.forwardAccDim_eq_nondim_composite` (`Nondim.lean`) establish exact invariance for general `p.Valid`, and `DirectionReversal.lean` uses `TwistcarParams.toNondimExact`.

2. **Appendix A (Table, `bare_jrnl_new_sample4.tex:575`) — Coefficient `a₃` in Eq. (29) (`bare_jrnl_new_sample4.tex:313`)**:
   - *Printed statement*: Appendix A prints `a₃ = α ω (σ² + 2 α + 2) Δ₁ a₂ / 2` (`Papers.arxiv_2506_19112.symOdeA3Printed`).
   - *Counterexample & repair*: Expanding `forwardAccNondim` through `O(ε²)` along `φ(t) = ε cos(ω t)` and differentiating `v₂(t)` in Eq. (30) both yield `a₃ = α ω (2 σ² + α + 1) Δ₁ a₂` (`Papers.arxiv_2506_19112.symOdeA3Exact`), differing by `3 α σ² ω / (4 (α + 1)² (κ + 1))` (`Papers.arxiv_2506_19112.symOdeA3Printed_sub_exact`, `Papers.arxiv_2506_19112.symOdeA3Printed_ne_exact`). At `α = σ = κ = ω = 1`, `Papers.arxiv_2506_19112.symOdeA3_counterexample` gives `a₃_printed = -5 / 32` versus `a₃_exact = -1 / 4`, and `Papers.arxiv_2506_19112.not_symVelSecondOrder_ode_printed` (`SymmetricAsymptotics.lean`) proves `v₂(t)` does not solve the printed Eq. (29) ODE. All downstream proofs (`Papers.arxiv_2506_19112.forwardAccNondim_sym_order_two`, `Papers.arxiv_2506_19112.symVelSecondOrder_hasDerivAt`, `Papers.arxiv_2506_19112.symVelSecondOrder_unique`) use `symOdeA3Exact`, matching Appendix A's closed-form coefficients `b₁..b₄` in Eq. (30).

3. **Section IV-B, Eq. (35) (`bare_jrnl_new_sample4.tex:360`) — Swapped `sin(ω t)` and `cos(ω t)` in `v₁₀(t)`**:
   - *Printed statement*: Eq. (35) prints `v_{10}(t) = c₂ (sin(ω t) - e^{-3 t / (1 + κ)}) + c₃ cos(ω t)` (`Papers.arxiv_2506_19112.asymVelPrinted`), giving `v_{10,printed}(0) = c₃ - c₂` (`Papers.arxiv_2506_19112.asymVelPrinted_at_zero`).
   - *Counterexample & repair*: Satisfying `v₁₀(0) = 0` and the `O(ε φ₀)` linear ODE `v₁₀'(t) = a₂ v₁₀(t) + f_S sin(ω t) + f_C cos(ω t)` requires pairing `c₂` with `cos(ω t) - e^{-3 t / (1 + κ)}` and `c₃` with `sin(ω t)` (`Papers.arxiv_2506_19112.asymVelExact`). On uniform slender-rod parameters (`α = σ = κ = ω = 1`), `Papers.arxiv_2506_19112.asymVelPrinted_counterexample` (`AsymmetricAsymptotics.lean`) gives `v_{10,printed}(0) = -9 / 26 ≠ 0` and refutes the `O(ε φ₀)` ODE. The repaired `asymVelExact` satisfies `v₁₀(0) = 0` (`Papers.arxiv_2506_19112.asymVelExact_zero`), the `O(ε φ₀)` ODE (`Papers.arxiv_2506_19112.asymVelExact_hasDerivAt`), uniqueness (`Papers.arxiv_2506_19112.asymVelExact_unique`), transient decay (`Papers.arxiv_2506_19112.asymVelExact_sub_steady_tendsto`), and zero period mean (`Papers.arxiv_2506_19112.asymVelSteady_period_avg`), matching Appendix A's `c₂, c₃` and `d₀..d₃`.

4. **Section V, Table I (`bare_jrnl_new_sample4.tex:380`) — `Forward Configuration` CAD inertia**:
   - Under the verbatim CAD inertia `J₁ = 0.07757` printed in Table I (`forwardConfigParams`), adding the mass block strictly increases `ξ` over `Backward Configuration` (`Papers.arxiv_2506_19112.forwardConfig_reversal_gt_backward`), while the small-amplitude asymptotic criteria remain negative (`ξ ≈ -5.634 < 0` and `b₁ < 0` for `ω ≠ 0`, proved in `Papers.arxiv_2506_19112.forwardConfig_table_printed_reversal_neg` and `Papers.arxiv_2506_19112.forwardConfig_table_printed_meanSpeed_neg`). Exact necessary-and-sufficient `J₁` thresholds for positive small-amplitude propulsion are proved in `Papers.arxiv_2506_19112.forwardConfig_reversal_pos_iff` (`J₁ < 40619727 / 1625000000`) and `Papers.arxiv_2506_19112.forwardConfig_meanSpeed_pos_iff` (`J₁ < 81601389 / 3250000000`).

## Module Map

| Module | Contents & Key Theorems | Source Coverage |
| :--- | :--- | :--- |
| [`Papers.arxiv_2506_19112`](Papers/arxiv_2506_19112/) | Top-level umbrella re-exporting all 9 modules | Complete formalization |
| [`Defs.lean`](Papers/arxiv_2506_19112/Defs.lean) | `TwistcarParams`, `NondimParams`, `SteeringInput`, kinematics, `W`, `R`, `T`, `M`, `B`, `D`, simulation & Table I parameters | Secs. II–V, Table I, Eqs. (1)–(10), (14)–(15), (24)–(25), (38) |
| [`Mechanics.lean`](Papers/arxiv_2506_19112/Mechanics.lean) | Wheel Jacobians, `C_diss`/`M` symmetry & positivity, workless constraints, `energy_balance_constrained`, `simBlockSystem_iff`, `simBlockMatrix_det_ne_zero` | Secs. II–III, Eqs. (3)–(13) |
| [`EulerLagrange.lean`](Papers/arxiv_2506_19112/EulerLagrange.lean) | CoM/wheel `HasDerivAt` projections, differentiated constraints, `∂R/∂q̇`, `∂T/∂q̇`, `∂²T/∂q̇²`, `∂T/∂q`, `coriolisVector_eq_mixed_partial_sub_posGrad`, `satisfiesConstrainedDyn_iff_euler_lagrange`, `simBlockMatrix_unique_solution`, `simParamsBaseline_joint_constrained_witness` | Secs. II–III, Fig. 1(a), Eqs. (2)–(13) |
| [`Reduction.lean`](Papers/arxiv_2506_19112/Reduction.lean) | `bodyRotMatrix`, `bodyRotMatrix_orthog`, `constraintMatrix_mul_bodyRotMatrix`, `constraintMatrix_mulVec_eq_zero_iff`, `reducedFullMap_hasDerivAt`, `reduced_acc_of_hasDerivAt`, `reduced_equations_of_motion` | Sec. IV, Eqs. (16)–(22) |
| [`Nondim.lean`](Papers/arxiv_2506_19112/Nondim.lean) | `forwardAccDim`, `reducedMassMatrix_zero_zero_pos`, `forwardAccNondim`, `forwardAccDim_eq_nondim`, `forwardAccDim_eq_nondim_composite`, `kineticEnergy_composite_exact` | Sec. IV, Eqs. (23)–(27) |
| [`DirectionReversal.lean`](Papers/arxiv_2506_19112/DirectionReversal.lean) | `steadyMeanSpeedCoeff`, `directionReversalParam`, `steadyMeanSpeedCoeff_pos_iff`, `directionReversalParam_indep_dissipation`, `steadyMeanSpeedCoeff_indep_wheelSpacing`, `steadyMeanSpeedCoeff_dissipation_scaling`, simulation & Table I sign theorems, `forwardConfig_{reversal,meanSpeed}_pos_iff`, `simParamsBaseline_nondim_joint_witness` | Sec. III–V, Fig. 3, Table I, Eqs. (14)–(15), (29)–(31) |
| [`SymmetricAsymptotics.lean`](Papers/arxiv_2506_19112/SymmetricAsymptotics.lean) | Appendix A `Δ₁..Δ₄`, `a₁..a₄`, `b₂..b₄`, `symVelZeroOrder_eq_zero`, `symVelFirstOrder_eq_zero`, `forwardAccNondim_sym_order_two`, `symVelSecondOrder_{hasDerivAt,unique}`, `symVelSteady_period_avg`, `angVelNondim_sym_isBigO`, `symThetaApprox_period_avg` | Sec. IV-A, App. A, Eqs. (27)–(33) |
| [`AsymmetricAsymptotics.lean`](Papers/arxiv_2506_19112/AsymmetricAsymptotics.lean) | Appendix A `c₂, c₃`, `d₀..d₃`, `forwardAccNondim_asym_order_eps_phi0`, `asymVelExact_{hasDerivAt,unique}`, `asymVelSteady_period_avg`, `angVelNondim_asym_expansion`, `asymThetaDotSteady_period_avg`, `approxMeanCurvature_eq_avg_ratio` | Sec. IV-B, App. A, Eqs. (34)–(37) |
| [`Extensions.lean`](Papers/arxiv_2506_19112/Extensions.lean) | Wheel skidding (`rayleighDissipationSkid`, `skidSimBlockSystem_iff`, `skidSimBlockMatrix_det_ne_zero`, `skidSimBlockMatrix_unique_solution`, `energy_balance_skid`, `nominalRobotParams_skid_joint_witness`) and uphill slope (`uphillPotential`, `uphillGravityGrad`, `energy_balance_uphill`, `uphillSimBlockSystem_iff`, `uphillSimBlockMatrix_unique_solution`, `nominalRobotParams_uphill_joint_witness`) | Sec. VI-A & VI-B, Fig. 11, Eqs. (39)–(43) |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
```
