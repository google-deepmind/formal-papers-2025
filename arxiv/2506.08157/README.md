# Lean 4 Formalization of `arXiv:2506.08157`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, under standard Lean axioms `propext`, `Classical.choice`,
and `Quot.sound`) of:

> Ryan DeBoskey, Parham Oveissi, Venkat Narayanaswamy, and Ankit Goel,
> *An In-situ Solid Fuel Ramjet Thrust Monitoring and Regulation Framework Using Neural Networks and
> Adaptive Control*, `arXiv:2506.08157` (submitted 2025-06-09).

## Formalization Notes

The notes below record statement discrepancies identified between the compiled LaTeX source
(`main_2025_01_29.tex`, `arXiv:2506.08157`, submitted 2025-06-09)
and standard mathematical or physical consistency requirements under the paper's own stated
definitions.

---

### 1. Section 2.1, Equation (3): Sign of the Port-Radius Update (`main_2025_01_29.tex:138`)

- **Source location**: `main_2025_01_29.tex`, Section 2.1, lines 136–140, `arXiv:2506.08157`.
- **Compiled statement**: The prose states that *"Due to the solid fuel regression, the solid
  fuel port radius, $r_3$, is constantly increasing during SFRJ operation and is updated based on
  \cite{Hadar1992,evans2023performance} as"* followed by Equation `(3)`:
  $$r_3(t_{i+1}) = r_3(t_i) - \dot{r}(t_i)(t_{i+1} - t_i),$$
  together with Table 2 (`\label{nominalgeo}`, line 148) specifying $r_3 \in [59.2, 68.6]\text{ mm}$
  until $r_{3,\mathrm{max}} = 68.6\text{ mm}$.
- **Note**: For any positive solid-fuel regression rate $\dot{r}(t_i) > 0$ (Eq. `(1)` with
  $\alpha, G_a, P_4, T_{t2} > 0$) and positive forward time step $t_{i+1} - t_i > 0$, subtracting
  $\dot{r}(t_i)(t_{i+1} - t_i)$ causes $r_3(t_{i+1}) < r_3(t_i)$, moving strictly downward from the
  initial port radius $r_{3,\mathrm{min}} = 59.2\text{ mm}$ and never approaching
  $r_{3,\mathrm{max}} = 68.6\text{ mm}$.
- **Counterexample and formalization**:
  Formalized in `Papers.arxiv_2506_08157.SFRJModel` (`namespace Papers.arxiv_2506_08157`):
  - `literalEq3PortRadiusStep_lt_of_pos`: proves
    $r_3 - \dot{r}\Delta t < r_3$ whenever $\dot{r} > 0$ and $\Delta t > 0$.
  - `literalEq3_nominal_counterexample`: exhibits an explicit Table 2 operating step
    ($r_3 = 59.2\text{ mm}$, $\dot{r} = 1$, $\Delta t = 0.5$) for which the literal `-` update
    yields $r_3(t_{i+1}) < 59.2\text{ mm}$ outside `[59.2, 68.6]`, whereas the repaired update
    `portRadiusStep` ($r_3 + \dot{r}\Delta t$) strictly increases $r_3$ inside `[59.2, 68.6]`.
  - `portRadiusStep_gt_of_pos` and `portRadiusTrajectory_strictMono`: establish $r_3 < r_3 +
    \dot{r}\Delta t$ and strict monotonicity across multi-step trajectories for $\dot{r}, \Delta t > 0$.

## Source & Attribution

- **Title**: *An In-situ Solid Fuel Ramjet Thrust Monitoring and Regulation Framework Using Neural Networks and Adaptive Control*
- **Author(s)**: Ryan DeBoskey, Parham Oveissi, Venkat Narayanaswamy, Ankit Goel
- **Copyright**: Copyright © 2025 Ryan DeBoskey, Parham Oveissi, Venkat Narayanaswamy, Ankit Goel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.08157 (`arXiv:2506.08157v1`); arXiv math.OC (2025), compiled source `main_2025_01_29.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification Boundary

No `megatheorem`s or open-conjecture axioms are used; all Lean declarations reside in
`namespace Papers.arxiv_2506_08157` and depend solely on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

- **Formalized in Lean 4**:
  - Quasi-one-dimensional SFRJ thermodynamic stations (Figure 1), geometry and cruise conditions
    (Tables 1–2), regression rate, Darcy friction pressure drop, repaired port-radius evolution
    (single-step and multi-step trajectories), fuel mass flow rate, equivalence ratio, aft-mixing
    static temperature, isentropic nozzle exhaust velocity, thrust monotonicity and positive-thrust
    criterion (Eqs. `(1)–(8)`), and a counterexample and repair for the Eq. `(3)` sign discrepancy.
  - The `4-20-1` artificial neural network architecture (`NN_diagram`) built on
    `NeuralNetwork.ANN.singleHiddenLayer`, Eq. `(9)` mean-squared error loss bridged to
    `NeuralNetwork.dataLoss`, Eq. `(10)` logistic sigmoid properties (`Real.sigmoid`) including
    normalized `(0, 1) ⊆ [0, 1]` output range (`evalThrustANN_mem_Ioo`, `evalThrustANN_mem_Icc`),
    compact in-situ operating-box Cybenko universal approximation for both affine-readout
    (`exists_thrustANN_approx_compact`) and all-layer sigmoid networks
    (`exists_allLayerSigmoidANN_approx_compact`), the $50^3 = 125{,}000$ dataset `80% / 20%`
    split, and Table 3's hyperparameter sensitivity grid.
  - Adaptive PID control law and regressor factorization (Eqs. `(11)–(13)`), causal FIR filtering
    (`firFilter`) and affine retrospective performance decomposition (Eqs. `(14)–(15)`),
    retrospective cost `retrospectiveCost` (Eq. `(16)`), and **Proposition 1**
    (Eqs. `(17)–(19)`) proved from reusable recursive least squares (`Matrix.rlsCost`,
    `Matrix.rlsCovSeq`, `Matrix.rlsThetaSeq` in `PaperLib.Optimization.Control.RecursiveLeastSquares`)
    with positive definiteness for all $k \ge 0$, plus Eq. `(20)` and a 3-parameter PID witness.
  - Variable-cowl actuation Eq. `(21)` ($r_0 = \overline{r}_0 + 0.001 u_k$), closed-loop feedback
    rollout `closedLoopRollout` via `Dynamics.stateRollout` with exact multi-step equivalence to
    `rcacCov`, `rcacTheta`, `pidControl`, and `rcacControlUpdate` for all $k \in \mathbb{N}$
    (`closedLoopRollout_eq_rcac`), ANN-evaluated thrust readout `closedLoopMeasThrust`, strict
    causality, positive definiteness and port-radius monotonicity invariants along trajectories,
    all four command waveforms (step, doublet, ramp, harmonic), and the $3 \times 4 = 12$
    hyperparameter sensitivity grid with Loewner monotonicity in $p$.
- **External numerical runs outside formal verification**:
  - 2D axisymmetric RANS CFD simulations and curve fits (`DeBoskey et al.`), the Cantera
    1,3-butadiene Gibbs chemical-equilibrium solver, the TensorFlow ADAM optimization run over the
    $125{,}000$-sample grid, and the numerical closed-loop simulation plots in Figures 1 and 3–8.

## Module and Section Mapping

All declarations live in `namespace Papers.arxiv_2506_08157`:

| Paper section / items | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 & 2.1 (Fig. 1, Tables 1–2, Eqs. `(1)–(8)`) | [`SFRJModel.lean`](Papers/arxiv_2506_08157/SFRJModel.lean) | `ThermodynamicStation`, `nominalCruiseCondition`, `nominalGeometry`, `regressionRate`, `frictionPressureDrop`, `portRadiusStep`, `portRadiusTrajectory`, `literalEq3_nominal_counterexample`, `fuelMassFlowRate`, `equivalenceRatio`, `aftStaticTemp`, `theoreticalExhaustVel`, `thrust` |
| Section 2.2 (`NN_diagram`, Table 3, Eqs. `(9)–(10)`) | [`ThrustANN.lean`](Papers/arxiv_2506_08157/ThrustANN.lean) | `thrustInputVec`, `thrustANN`, `evalThrustANN`, `evalThrustANN_mem_Ioo`, `mseLoss_eq_dataLoss`, `sigmoid_eq_paper`, `exists_thrustANN_approx_compact`, `exists_allLayerSigmoidANN_approx_compact`, `dataset_split_count`, `selectedANNConfig`, `thrustANN_witness` |
| Section 3 (Eqs. `(11)–(20)`, Proposition 1) | [`AdaptiveRCAC.lean`](Papers/arxiv_2506_08157/AdaptiveRCAC.lean) | `pidRegressor`, `pidControl_eq_regressor`, `firFilter`, `retrospectiveVar_eq_filtered`, `retrospectiveCost_eq_rlsCost`, `rcacCov_posDef`, `rcac_unique_minimizer`, `rcacControlUpdate`, `rcac_pid_finThree_witness` |
| Section 4 (Fig. `\label{fig:BSL}`, Eq. `(21)`, Sections 4.1–4.2) | [`ClosedLoopSimulations.lean`](Papers/arxiv_2506_08157/ClosedLoopSimulations.lean) | `captureRadiusOfControl`, `ClosedLoopState`, `closedLoopRollout`, `closedLoopMeasThrust`, `closedLoopRollout_causal`, `closedLoopRollout_invariant`, `closedLoopRollout_eq_rcac`, `stepCommand`, `doubletCommand`, `rampCommand`, `harmonicCommand`, `rcacSensitivityGrid_posDef`, `closedLoop_nominal_witness` |
| Paper umbrella | [`../arxiv-2506.08157.lean`](Papers/arxiv_2506_08157/) | Re-exports all four paper modules |
