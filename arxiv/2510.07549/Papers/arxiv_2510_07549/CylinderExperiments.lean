module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Qifan Chen, Zhongshu Xu, Jinjin Zhang, Dongbin Xiu, "Targeted Digital Twin via Flow
Map Learning and Its Application to Fluid Dynamics", arXiv:2510.07549 (v1),
https://arxiv.org/abs/2510.07549v1. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2510_07549.CylinderNavierStokes
public import Papers.arxiv_2510_07549.CylinderPressure
public import Papers.arxiv_2510_07549.TrainingAndLoss

/-!
# Flow Past a Cylinder: Trajectories, Bursts, FML Networks, and Validation (`arXiv:2510.07549v1`)

Formalization of Sections 4.3, 4.4, 4.5, and 4.6 of Qifan Chen, Zhongshu Xu, Jinjin Zhang, and
Dongbin Xiu, *Targeted Digital Twin via Flow Map Learning and Its Application to Fluid Dynamics*
(`arXiv:2510.07549v1`, `main.tex` lines 664–958, strictly before
`\end{document}`, together with Table 1 and Figs. 4–16).

## Main declarations

* **Section 4.3 — Trajectory Generation**:
  `Papers.arxiv_2510_07549.reynoldsSamplingInterval`,
  `Papers.arxiv_2510_07549.cylinderNumSims`,
  `Papers.arxiv_2510_07549.cylinderDeltaT`,
  `Papers.arxiv_2510_07549.cylinderNumSteps`,
  `Papers.arxiv_2510_07549.cylinderPhysicalHorizon`,
  `Papers.arxiv_2510_07549.cylinderExplicitParamDim`,
  `Papers.arxiv_2510_07549.cylinderParamPartition`,
  `Papers.arxiv_2510_07549.cylinderHorizon_eq`,
  `Papers.arxiv_2510_07549.cylinderTimeGrid_horizon_eq`,
  `Papers.arxiv_2510_07549.cylinderDeltaT_div_spectralTimeStep`,
  `Papers.arxiv_2510_07549.reynolds_samples_in_interval`.
* **Section 4.4 — Training Burst Datasets**:
  `Papers.arxiv_2510_07549.cylinderMemorySteps`,
  `Papers.arxiv_2510_07549.cylinderRecurrentSteps`,
  `Papers.arxiv_2510_07549.cylinderBurstLength`,
  `Papers.arxiv_2510_07549.cylinderBurstLength_eq`,
  `Papers.arxiv_2510_07549.cylinderMemoryWindowSpan_eq`,
  `Papers.arxiv_2510_07549.cylinderRecurrentWindowSpan_eq`,
  `Papers.arxiv_2510_07549.cylinderBurstTimeSpan_eq`,
  `Papers.arxiv_2510_07549.case1BurstsPerSim`,
  `Papers.arxiv_2510_07549.case2BurstsPerSim`,
  `Papers.arxiv_2510_07549.case1TotalBursts`,
  `Papers.arxiv_2510_07549.case2TotalBursts`,
  `Papers.arxiv_2510_07549.case1SampleTrajectoryArchive`,
  `Papers.arxiv_2510_07549.case1SampleBurstArchive`,
  `Papers.arxiv_2510_07549.case2SampleTrajectoryArchive`,
  `Papers.arxiv_2510_07549.case2SampleBurstArchive`,
  `Papers.arxiv_2510_07549.case1SampleBurstArchive_totalCount`,
  `Papers.arxiv_2510_07549.case2SampleBurstArchive_totalCount`.
* **Section 4.5 — FML tDT-1 & tDT-2 DNN Architectures & Cyclic LR (`Fig. 2`)**:
  `Papers.arxiv_2510_07549.canonicalAffineLayer`, `Papers.arxiv_2510_07549.tdt1Network`,
  `Papers.arxiv_2510_07549.tdt1NeuralTDT`, `Papers.arxiv_2510_07549.tdt1Network_dims`,
  `Papers.arxiv_2510_07549.tdt1Network_hiddenLength`,
  `Papers.arxiv_2510_07549.tdt1Network_hiddenDim`,
  `Papers.arxiv_2510_07549.tdt1Network_hasPosDims`,
  `Papers.arxiv_2510_07549.tdt1Network_paramCount`,
  `Papers.arxiv_2510_07549.tdt1NeuralTDT_contDiff_sigmoid`,
  `Papers.arxiv_2510_07549.tdt1NeuralTDT_contDiff_tanh`,
  `Papers.arxiv_2510_07549.tdt1_rollout_eq_recurrentRollout`,
  `Papers.arxiv_2510_07549.tdt2Network`, `Papers.arxiv_2510_07549.tdt2NeuralTDT`,
  `Papers.arxiv_2510_07549.tdt2Network_dims`,
  `Papers.arxiv_2510_07549.tdt2Network_hiddenLength`,
  `Papers.arxiv_2510_07549.tdt2Network_hiddenDim`,
  `Papers.arxiv_2510_07549.tdt2Network_hasPosDims`,
  `Papers.arxiv_2510_07549.tdt2Network_paramCount`,
  `Papers.arxiv_2510_07549.tdt2NeuralTDT_contDiff_sigmoid`,
  `Papers.arxiv_2510_07549.tdt2NeuralTDT_contDiff_tanh`,
  `Papers.arxiv_2510_07549.tdt2_rollout_eq_recurrentRollout`,
  `Papers.arxiv_2510_07549.CyclicLRSchedule`,
  `Papers.arxiv_2510_07549.cyclicTriangularPhase`,
  `Papers.arxiv_2510_07549.CyclicLRSchedule.eval`,
  `Papers.arxiv_2510_07549.cylinderCyclicLR`, `Papers.arxiv_2510_07549.cyclicLR_bounds`,
  `Papers.arxiv_2510_07549.cyclicLR_pos`, `Papers.arxiv_2510_07549.decayFactor_lt_one`.
* **Section 4.6 — Validation Tests 1-1, 1-2, 2-1, 2-2, Strouhal Number, Table 1 Spectra, and
  Surface Pressure $L^2[-\pi, \pi]$ Error**:
  `Papers.arxiv_2510_07549.synchronizedPhysicalTime`,
  `Papers.arxiv_2510_07549.synchronizedPhysicalTime_image_Icc`,
  `Papers.arxiv_2510_07549.test1_1_physicalTimeWindow`,
  `Papers.arxiv_2510_07549.test1_2_physicalTimeWindow`,
  `Papers.arxiv_2510_07549.test2_1_physicalTimeWindow`,
  `Papers.arxiv_2510_07549.test2_2_physicalTimeWindow`,
  `Papers.arxiv_2510_07549.strouhalNumber`,
  `Papers.arxiv_2510_07549.strouhalNumber_nonDim`,
  `Papers.arxiv_2510_07549.strouhalNumber_nonDimCylinderFlow`,
  `Papers.arxiv_2510_07549.fullCFDFrequencies`,
  `Papers.arxiv_2510_07549.fmlPredFrequencies`,
  `Papers.arxiv_2510_07549.table_spec_exact_ranks_1_3_4`,
  `Papers.arxiv_2510_07549.table_spec_max_abs_error`,
  `Papers.arxiv_2510_07549.surfacePressureL2Error`,
  `Papers.arxiv_2510_07549.surfacePressureL2Error_nonneg`,
  `Papers.arxiv_2510_07549.surfacePressureL2Error_self`,
  `Papers.arxiv_2510_07549.surfacePressureL2Error_comm`,
  `Papers.arxiv_2510_07549.surfacePressureL2Error_triangle`,
  `Papers.arxiv_2510_07549.surfacePressureL2Error_expansion_sq`,
  `Papers.arxiv_2510_07549.surfacePressureL2Error_expansion_eq_zero_iff`,
  `Papers.arxiv_2510_07549.benchmarkSurfacePressure_l2Error_zero_sq`.

## Source correspondence

* Section 4.3 (`Eq. (31)`, `main.tex` lines 664–684):
  `Papers.arxiv_2510_07549.reynoldsSamplingInterval`,
  `Papers.arxiv_2510_07549.cylinderNumSims`,
  `Papers.arxiv_2510_07549.cylinderDeltaT`,
  `Papers.arxiv_2510_07549.cylinderNumSteps`,
  `Papers.arxiv_2510_07549.cylinderPhysicalHorizon`,
  `Papers.arxiv_2510_07549.cylinderExplicitParamDim`,
  `Papers.arxiv_2510_07549.cylinderParamPartition`,
  `Papers.arxiv_2510_07549.cylinderHorizon_eq`,
  `Papers.arxiv_2510_07549.cylinderDeltaT_div_spectralTimeStep`,
  `Papers.arxiv_2510_07549.reynolds_samples_in_interval`.
* Section 4.4 (`Eq. (33)`, Figs. 4–5, `main.tex` lines 685–720):
  `Papers.arxiv_2510_07549.cylinderMemorySteps`,
  `Papers.arxiv_2510_07549.cylinderRecurrentSteps`,
  `Papers.arxiv_2510_07549.cylinderBurstLength`,
  `Papers.arxiv_2510_07549.cylinderBurstLength_eq`,
  `Papers.arxiv_2510_07549.cylinderMemoryWindowSpan_eq`,
  `Papers.arxiv_2510_07549.cylinderRecurrentWindowSpan_eq`,
  `Papers.arxiv_2510_07549.cylinderBurstTimeSpan_eq`,
  `Papers.arxiv_2510_07549.case1BurstsPerSim`,
  `Papers.arxiv_2510_07549.case2BurstsPerSim`,
  `Papers.arxiv_2510_07549.case1TotalBursts`,
  `Papers.arxiv_2510_07549.case2TotalBursts`,
  `Papers.arxiv_2510_07549.case1SampleBurstArchive`,
  `Papers.arxiv_2510_07549.case2SampleBurstArchive`.
* Section 4.5 (Fig. 2, `main.tex` lines 722–736):
  `Papers.arxiv_2510_07549.canonicalAffineLayer`, `Papers.arxiv_2510_07549.tdt1Network`,
  `Papers.arxiv_2510_07549.tdt1NeuralTDT`, `Papers.arxiv_2510_07549.tdt1Network_dims`,
  `Papers.arxiv_2510_07549.tdt1Network_hiddenLength`,
  `Papers.arxiv_2510_07549.tdt1Network_hiddenDim`,
  `Papers.arxiv_2510_07549.tdt1Network_hasPosDims`,
  `Papers.arxiv_2510_07549.tdt1Network_paramCount`,
  `Papers.arxiv_2510_07549.tdt1NeuralTDT_contDiff_sigmoid`,
  `Papers.arxiv_2510_07549.tdt1NeuralTDT_contDiff_tanh`,
  `Papers.arxiv_2510_07549.tdt1_rollout_eq_recurrentRollout`,
  `Papers.arxiv_2510_07549.tdt2Network`, `Papers.arxiv_2510_07549.tdt2NeuralTDT`,
  `Papers.arxiv_2510_07549.tdt2Network_dims`,
  `Papers.arxiv_2510_07549.tdt2Network_hiddenLength`,
  `Papers.arxiv_2510_07549.tdt2Network_hiddenDim`,
  `Papers.arxiv_2510_07549.tdt2Network_hasPosDims`,
  `Papers.arxiv_2510_07549.tdt2Network_paramCount`,
  `Papers.arxiv_2510_07549.tdt2NeuralTDT_contDiff_sigmoid`,
  `Papers.arxiv_2510_07549.tdt2NeuralTDT_contDiff_tanh`,
  `Papers.arxiv_2510_07549.tdt2_rollout_eq_recurrentRollout`,
  `Papers.arxiv_2510_07549.CyclicLRSchedule`,
  `Papers.arxiv_2510_07549.CyclicLRSchedule.eval`,
  `Papers.arxiv_2510_07549.cylinderCyclicLR`, `Papers.arxiv_2510_07549.cyclicLR_bounds`,
  `Papers.arxiv_2510_07549.cyclicLR_pos`, `Papers.arxiv_2510_07549.decayFactor_lt_one`.
* Section 4.6 (Table 1, Figs. 6–16, `main.tex` lines 738–958):
  `Papers.arxiv_2510_07549.synchronizedPhysicalTime`,
  `Papers.arxiv_2510_07549.test1_1_physicalTimeWindow`,
  `Papers.arxiv_2510_07549.test1_2_physicalTimeWindow`,
  `Papers.arxiv_2510_07549.test2_1_physicalTimeWindow`,
  `Papers.arxiv_2510_07549.test2_2_physicalTimeWindow`,
  `Papers.arxiv_2510_07549.strouhalNumber`,
  `Papers.arxiv_2510_07549.strouhalNumber_nonDim`,
  `Papers.arxiv_2510_07549.strouhalNumber_nonDimCylinderFlow`,
  `Papers.arxiv_2510_07549.fullCFDFrequencies`,
  `Papers.arxiv_2510_07549.fmlPredFrequencies`,
  `Papers.arxiv_2510_07549.table_spec_exact_ranks_1_3_4`,
  `Papers.arxiv_2510_07549.table_spec_max_abs_error`,
  `Papers.arxiv_2510_07549.surfacePressureL2Error`,
  `Papers.arxiv_2510_07549.surfacePressureL2Error_nonneg`,
  `Papers.arxiv_2510_07549.surfacePressureL2Error_self`,
  `Papers.arxiv_2510_07549.surfacePressureL2Error_comm`,
  `Papers.arxiv_2510_07549.surfacePressureL2Error_triangle`,
  `Papers.arxiv_2510_07549.surfacePressureL2Error_expansion_sq`,
  `Papers.arxiv_2510_07549.surfacePressureL2Error_expansion_eq_zero_iff`,
  `Papers.arxiv_2510_07549.benchmarkSurfacePressure_l2Error_zero_sq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_07549

/-! ### 1. Trajectory Generation Constants and Reynolds Sampling Range (Section 4.3) -/

/-- Reynolds number sampling interval $I_P = (100, 2000)$ (`Eq. (31)`, `main.tex` line 670). -/
@[expose] def reynoldsSamplingInterval : Set ℝ := Set.Ioo 100 2000

/-- Definitional unfolding of `reynoldsSamplingInterval`. -/
theorem reynoldsSamplingInterval_def : reynoldsSamplingInterval = Set.Ioo 100 2000 := rfl

@[simp, grind =]
theorem mem_reynoldsSamplingInterval_iff (Re : ℝ) :
    Re ∈ reynoldsSamplingInterval ↔ 100 < Re ∧ Re < 2000 :=
  Iff.rfl

/-- Number of full digital twin simulations $N_{\mathrm{sim}} = 7{,}800$ (`main.tex` line 672). -/
@[expose] def cylinderNumSims : ℕ := 7800

/-- Definitional unfolding of `cylinderNumSims`. -/
theorem cylinderNumSims_def : cylinderNumSims = 7800 := rfl

@[simp, grind =]
theorem cylinderNumSims_eq : cylinderNumSims = 7800 := rfl

/-- Constant QoI sampling time step $\Delta t = 0.1 = 1 / 10$ (`main.tex` line 677). -/
@[expose] def cylinderDeltaT : ℝ := 1 / 10

/-- Definitional unfolding of `cylinderDeltaT`. -/
theorem cylinderDeltaT_def : cylinderDeltaT = 1 / 10 := rfl

@[simp, grind =]
theorem cylinderDeltaT_eq : cylinderDeltaT = 1 / 10 := rfl

/-- Strict positivity $\Delta t > 0$ of the QoI sampling time step. -/
theorem cylinderDeltaT_pos : 0 < cylinderDeltaT := by
  rw [cylinderDeltaT_def]
  norm_num

/-- Number of forward QoI recording steps $N_{\mathrm{step}} = 2{,}000$ per trajectory
(`Eq. (32)`, `main.tex` line 677). -/
@[expose] def cylinderNumSteps : ℕ := 2000

/-- Definitional unfolding of `cylinderNumSteps`. -/
theorem cylinderNumSteps_def : cylinderNumSteps = 2000 := rfl

@[simp, grind =]
theorem cylinderNumSteps_eq : cylinderNumSteps = 2000 := rfl

/-- Physical time horizon $T = 200$ of each training trajectory (`main.tex` line 672). -/
@[expose] def cylinderPhysicalHorizon : ℝ := 200

/-- Definitional unfolding of `cylinderPhysicalHorizon`. -/
theorem cylinderPhysicalHorizon_def : cylinderPhysicalHorizon = 200 := rfl

@[simp, grind =]
theorem cylinderPhysicalHorizon_eq : cylinderPhysicalHorizon = 200 := rfl

/-- Explicit parameter dimension $n_\gamma = 0$ ($\gamma = \emptyset$), treating $Re$ as a hidden
parameter (`main.tex` line 675). -/
@[expose] def cylinderExplicitParamDim : ℕ := 0

/-- Definitional unfolding of `cylinderExplicitParamDim`. -/
theorem cylinderExplicitParamDim_def : cylinderExplicitParamDim = 0 := rfl

@[simp, grind =]
theorem cylinderExplicitParamDim_eq : cylinderExplicitParamDim = 0 := rfl

/-- Parameter partition for the cylinder experiments (`N_p = 1` for $Re$, `N_q = 0`, `n_γ = 0`,
`n_hat = 1`), discarding $Re$ from the explicit parameter vector. -/
@[expose] def cylinderParamPartition :
    ParameterPartition 1 0 cylinderExplicitParamDim 1 :=
  emptyExplicitPartition 1 0

/-- Definitional unfolding of `cylinderParamPartition`. -/
theorem cylinderParamPartition_def :
    cylinderParamPartition = emptyExplicitPartition 1 0 := rfl

@[simp, grind =]
theorem cylinderParamPartition_explicitParam
    (p : EuclideanSpace ℝ (Fin 1)) (q : EuclideanSpace ℝ (Fin 0)) :
    cylinderParamPartition.explicitParam p q = 0 :=
  emptyExplicitPartition_explicitParam 1 0 p q

/-- Exact physical time horizon identity $N_{\mathrm{step}} \Delta t = 2000 \times 0.1 = 200$
(`main.tex` lines 672, 677). -/
theorem cylinderHorizon_eq :
    (cylinderNumSteps : ℝ) * cylinderDeltaT = cylinderPhysicalHorizon := by
  rw [cylinderNumSteps_def, cylinderDeltaT_def, cylinderPhysicalHorizon_def]
  norm_num

/-- Discrete `timeGrid` evaluation at step `cylinderNumSteps` matches `cylinderPhysicalHorizon`. -/
theorem cylinderTimeGrid_horizon_eq :
    timeGrid cylinderDeltaT cylinderNumSteps = cylinderPhysicalHorizon := by
  rw [timeGrid_apply, cylinderHorizon_eq]

/-- Ratio $\Delta t / \delta t = 50$ between the QoI sampling time step $\Delta t = 0.1$
(Section 4.3) and the Nektar++ spectral element integration step $\delta t = 0.002$
(Section 4.1). -/
theorem cylinderDeltaT_div_spectralTimeStep :
    cylinderDeltaT / spectralTimeStep = 50 := by
  rw [cylinderDeltaT_def, spectralTimeStep_def]
  norm_num

/-- Every sampled training and validation Reynolds number in Sections 4.3–4.6
($1997.055$, $195.763$, $1900$, $1750$, $1500$, $1000$) lies strictly inside
`reynoldsSamplingInterval` $I_P = (100, 2000)$. -/
theorem reynolds_samples_in_interval :
    (1997.055 : ℝ) ∈ reynoldsSamplingInterval ∧
    (195.763 : ℝ) ∈ reynoldsSamplingInterval ∧
    (1900 : ℝ) ∈ reynoldsSamplingInterval ∧
    (1750 : ℝ) ∈ reynoldsSamplingInterval ∧
    (1500 : ℝ) ∈ reynoldsSamplingInterval ∧
    (1000 : ℝ) ∈ reynoldsSamplingInterval := by
  simp only [mem_reynoldsSamplingInterval_iff]
  norm_num

/-! ### 2. Training Bursts and Dataset Cardinalities (Section 4.4) -/

/-- Memory step parameter $n_M = 49$ (`main.tex` line 687). -/
@[expose] def cylinderMemorySteps : ℕ := 49

/-- Definitional unfolding of `cylinderMemorySteps`. -/
theorem cylinderMemorySteps_def : cylinderMemorySteps = 49 := rfl

@[simp, grind =]
theorem cylinderMemorySteps_eq : cylinderMemorySteps = 49 := rfl

/-- Multi-step recurrent loss horizon $n_R = 10$ (`main.tex` line 687). -/
@[expose] def cylinderRecurrentSteps : ℕ := 10

/-- Definitional unfolding of `cylinderRecurrentSteps`. -/
theorem cylinderRecurrentSteps_def : cylinderRecurrentSteps = 10 := rfl

@[simp, grind =]
theorem cylinderRecurrentSteps_eq : cylinderRecurrentSteps = 10 := rfl

/-- Training burst length $n_L = (n_M + 1) + n_R$ (`main.tex` line 687). -/
@[expose] def cylinderBurstLength : ℕ := burstLength cylinderMemorySteps cylinderRecurrentSteps

/-- Definitional unfolding of `cylinderBurstLength`. -/
theorem cylinderBurstLength_def :
    cylinderBurstLength = burstLength cylinderMemorySteps cylinderRecurrentSteps := rfl

@[simp, grind =]
theorem cylinderBurstLength_eq : cylinderBurstLength = 60 := by
  rw [cylinderBurstLength_def, burstLength_apply, cylinderMemorySteps_def,
    cylinderRecurrentSteps_def]

/-- Physical time span $(n_M + 1)\Delta t = 5.0$ of the initial memory window
(`main.tex` line 693). -/
theorem cylinderMemoryWindowSpan_eq :
    ((cylinderMemorySteps + 1 : ℕ) : ℝ) * cylinderDeltaT = 5 := by
  rw [cylinderMemorySteps_def, cylinderDeltaT_def]
  norm_num

/-- Physical time span $n_R \Delta t = 1.0$ of the recurrent multi-step prediction window
(`main.tex` line 693). -/
theorem cylinderRecurrentWindowSpan_eq :
    (cylinderRecurrentSteps : ℝ) * cylinderDeltaT = 1 := by
  rw [cylinderRecurrentSteps_def, cylinderDeltaT_def]
  norm_num

/-- Total physical time span $n_L \Delta t = 6.0$ of each training burst (`main.tex` line 693). -/
theorem cylinderBurstTimeSpan_eq :
    (cylinderBurstLength : ℝ) * cylinderDeltaT = 6 := by
  rw [cylinderBurstLength_eq, cylinderDeltaT_def]
  norm_num

/-- Number of bursts $n_B = 10$ sampled per trajectory in Case 1 (`main.tex` line 693). -/
@[expose] def case1BurstsPerSim : ℕ := 10

/-- Definitional unfolding of `case1BurstsPerSim`. -/
theorem case1BurstsPerSim_def : case1BurstsPerSim = 10 := rfl

@[simp, grind =]
theorem case1BurstsPerSim_eq : case1BurstsPerSim = 10 := rfl

/-- Number of bursts $n_B = 20$ sampled per trajectory in Case 2 (`main.tex` line 693). -/
@[expose] def case2BurstsPerSim : ℕ := 20

/-- Definitional unfolding of `case2BurstsPerSim`. -/
theorem case2BurstsPerSim_def : case2BurstsPerSim = 20 := rfl

@[simp, grind =]
theorem case2BurstsPerSim_eq : case2BurstsPerSim = 20 := rfl

/-- Total Case 1 training burst count $N_{\mathrm{data}} = n_B N_{\mathrm{sim}}$
(`main.tex` line 693). -/
@[expose] def case1TotalBursts : ℕ := case1BurstsPerSim * cylinderNumSims

/-- Definitional unfolding of `case1TotalBursts`. -/
theorem case1TotalBursts_def : case1TotalBursts = case1BurstsPerSim * cylinderNumSims := rfl

@[simp, grind =]
theorem case1TotalBursts_eq : case1TotalBursts = 78000 := by
  rw [case1TotalBursts_def, case1BurstsPerSim_def, cylinderNumSims_def]

/-- Total Case 2 training burst count $N_{\mathrm{data}} = n_B N_{\mathrm{sim}}$
(`main.tex` line 693). -/
@[expose] def case2TotalBursts : ℕ := case2BurstsPerSim * cylinderNumSims

/-- Definitional unfolding of `case2TotalBursts`. -/
theorem case2TotalBursts_def : case2TotalBursts = case2BurstsPerSim * cylinderNumSims := rfl

@[simp, grind =]
theorem case2TotalBursts_eq : case2TotalBursts = 156000 := by
  rw [case2TotalBursts_def, case2BurstsPerSim_def, cylinderNumSims_def]

/-- Concrete Case 1 QoI trajectory archive (`n_v = 2`, `n_γ = 0`, `N_sim = 7800`,
`N_step = 2000`) recording oscillatory drag and lift time histories across the simulation
ensemble. -/
@[expose] def case1SampleTrajectoryArchive :
    TrajectoryArchive 2 cylinderExplicitParamDim cylinderNumSims cylinderNumSteps where
  trajectories j step :=
    let t := timeGrid cylinderDeltaT step.val
    let freq := 1 + (((j : ℕ) : ℝ) / 7800) * (1 / 2)
    !₂[165 / 100 + (4 / 10) * Real.cos (2 * freq * t),
       (17 / 10) * Real.sin (freq * t)]
  explicitParams _ := 0

/-- Definitional unfolding of `case1SampleTrajectoryArchive`. -/
theorem case1SampleTrajectoryArchive_def :
    case1SampleTrajectoryArchive =
      { trajectories := fun j step ↦
          let t := timeGrid cylinderDeltaT step.val
          let freq := 1 + (((j : ℕ) : ℝ) / 7800) * (1 / 2)
          !₂[165 / 100 + (4 / 10) * Real.cos (2 * freq * t),
             (17 / 10) * Real.sin (freq * t)]
        explicitParams := fun _ ↦ 0 } := rfl

@[simp, grind =]
theorem case1SampleTrajectoryArchive_trajectories
    (j : Fin cylinderNumSims) (step : Fin (cylinderNumSteps + 1)) :
    case1SampleTrajectoryArchive.trajectories j step =
      !₂[165 / 100 +
           (4 / 10) * Real.cos (2 * (1 + (((j : ℕ) : ℝ) / 7800) * (1 / 2)) *
             timeGrid cylinderDeltaT step.val),
         (17 / 10) * Real.sin ((1 + (((j : ℕ) : ℝ) / 7800) * (1 / 2)) *
           timeGrid cylinderDeltaT step.val)] := rfl

@[simp, grind =]
theorem case1SampleTrajectoryArchive_explicitParams (j : Fin cylinderNumSims) :
    case1SampleTrajectoryArchive.explicitParams j = 0 := rfl

/-- Index bound ensuring each Case 1 burst of length `60` fits within `2001` snapshots. -/
theorem case1BurstOffset_bound (_s : Fin cylinderNumSims) (b : Fin case1BurstsPerSim) :
    b.val * 180 + burstLength cylinderMemorySteps cylinderRecurrentSteps ≤
      cylinderNumSteps + 1 := by
  have hb : b.val < 10 := b.isLt
  rw [burstLength_apply, cylinderMemorySteps_def, cylinderRecurrentSteps_def, cylinderNumSteps_def]
  omega

/-- Concrete Case 1 burst training archive (`n_v = 2`, `n_M = 49`, `n_R = 10`, `n_γ = 0`,
`n_B = 10`, `N_sim = 7800`, total `78,000` bursts of length `60`) extracted from
`case1SampleTrajectoryArchive`. -/
@[expose] def case1SampleBurstArchive :
    BurstArchive 2 cylinderMemorySteps cylinderRecurrentSteps cylinderExplicitParamDim
      case1BurstsPerSim cylinderNumSims :=
  extractBurstArchive case1SampleTrajectoryArchive cylinderMemorySteps cylinderRecurrentSteps
    case1BurstsPerSim (fun _ b ↦ b.val * 180) case1BurstOffset_bound

/-- Definitional unfolding of `case1SampleBurstArchive`. -/
theorem case1SampleBurstArchive_def :
    case1SampleBurstArchive =
      extractBurstArchive case1SampleTrajectoryArchive cylinderMemorySteps cylinderRecurrentSteps
        case1BurstsPerSim (fun _ b ↦ b.val * 180) case1BurstOffset_bound := rfl

@[grind =]
theorem case1SampleBurstArchive_bursts (b : Fin case1BurstsPerSim) (s : Fin cylinderNumSims)
    (k : Fin (burstLength cylinderMemorySteps cylinderRecurrentSteps)) :
    case1SampleBurstArchive.bursts (finProdFinEquiv (b, s)) k =
      case1SampleTrajectoryArchive.trajectories s
        ⟨b.val * 180 + k.val,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _) (case1BurstOffset_bound s b)⟩ := by
  rw [case1SampleBurstArchive_def, extractBurstArchive_bursts]

@[grind =]
theorem case1SampleBurstArchive_explicitParams
    (b : Fin case1BurstsPerSim) (s : Fin cylinderNumSims) :
    case1SampleBurstArchive.explicitParams (finProdFinEquiv (b, s)) = 0 := by
  rw [case1SampleBurstArchive_def, extractBurstArchive_explicitParams,
    case1SampleTrajectoryArchive_explicitParams]

/-- Total burst cardinality of `case1SampleBurstArchive` equals `78,000` (`case1TotalBursts`). -/
theorem case1SampleBurstArchive_totalCount :
    case1SampleBurstArchive.totalCount = 78000 := by
  rw [BurstArchive.totalCount_apply, case1BurstsPerSim_def, cylinderNumSims_def]

/-- Concrete Case 2 QoI trajectory archive (`n_v = 61`, `n_γ = 0`, `N_sim = 7800`,
`N_step = 2000`) recording $N = 30$ surface-pressure Fourier modes across the ensemble. -/
@[expose] def case2SampleTrajectoryArchive :
    TrajectoryArchive (2 * cylinderPressureModes + 1) cylinderExplicitParamDim
      cylinderNumSims cylinderNumSteps where
  trajectories j step :=
    Real.cos (timeGrid cylinderDeltaT step.val + (((j : ℕ) : ℝ) / 7800)) •
      surfacePressureLinearEquiv cylinderPressureModes benchmarkSurfacePressure
  explicitParams _ := 0

/-- Definitional unfolding of `case2SampleTrajectoryArchive`. -/
theorem case2SampleTrajectoryArchive_def :
    case2SampleTrajectoryArchive =
      { trajectories := fun j step ↦
          Real.cos (timeGrid cylinderDeltaT step.val + (((j : ℕ) : ℝ) / 7800)) •
            surfacePressureLinearEquiv cylinderPressureModes benchmarkSurfacePressure
        explicitParams := fun _ ↦ 0 } := rfl

@[simp, grind =]
theorem case2SampleTrajectoryArchive_trajectories
    (j : Fin cylinderNumSims) (step : Fin (cylinderNumSteps + 1)) :
    case2SampleTrajectoryArchive.trajectories j step =
      Real.cos (timeGrid cylinderDeltaT step.val + (((j : ℕ) : ℝ) / 7800)) •
        surfacePressureLinearEquiv cylinderPressureModes benchmarkSurfacePressure := rfl

@[simp, grind =]
theorem case2SampleTrajectoryArchive_explicitParams (j : Fin cylinderNumSims) :
    case2SampleTrajectoryArchive.explicitParams j = 0 := rfl

/-- Index bound ensuring each Case 2 burst of length `60` fits within `2001` snapshots. -/
theorem case2BurstOffset_bound (_s : Fin cylinderNumSims) (b : Fin case2BurstsPerSim) :
    b.val * 95 + burstLength cylinderMemorySteps cylinderRecurrentSteps ≤
      cylinderNumSteps + 1 := by
  have hb : b.val < 20 := b.isLt
  rw [burstLength_apply, cylinderMemorySteps_def, cylinderRecurrentSteps_def, cylinderNumSteps_def]
  omega

/-- Concrete Case 2 burst training archive (`n_v = 61`, `n_M = 49`, `n_R = 10`, `n_γ = 0`,
`n_B = 20`, `N_sim = 7800`, total `156,000` bursts of length `60`) extracted from
`case2SampleTrajectoryArchive`. -/
@[expose] def case2SampleBurstArchive :
    BurstArchive (2 * cylinderPressureModes + 1) cylinderMemorySteps cylinderRecurrentSteps
      cylinderExplicitParamDim case2BurstsPerSim cylinderNumSims :=
  extractBurstArchive case2SampleTrajectoryArchive cylinderMemorySteps cylinderRecurrentSteps
    case2BurstsPerSim (fun _ b ↦ b.val * 95) case2BurstOffset_bound

/-- Definitional unfolding of `case2SampleBurstArchive`. -/
theorem case2SampleBurstArchive_def :
    case2SampleBurstArchive =
      extractBurstArchive case2SampleTrajectoryArchive cylinderMemorySteps cylinderRecurrentSteps
        case2BurstsPerSim (fun _ b ↦ b.val * 95) case2BurstOffset_bound := rfl

@[grind =]
theorem case2SampleBurstArchive_bursts (b : Fin case2BurstsPerSim) (s : Fin cylinderNumSims)
    (k : Fin (burstLength cylinderMemorySteps cylinderRecurrentSteps)) :
    case2SampleBurstArchive.bursts (finProdFinEquiv (b, s)) k =
      case2SampleTrajectoryArchive.trajectories s
        ⟨b.val * 95 + k.val,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _) (case2BurstOffset_bound s b)⟩ := by
  rw [case2SampleBurstArchive_def, extractBurstArchive_bursts]

@[grind =]
theorem case2SampleBurstArchive_explicitParams
    (b : Fin case2BurstsPerSim) (s : Fin cylinderNumSims) :
    case2SampleBurstArchive.explicitParams (finProdFinEquiv (b, s)) = 0 := by
  rw [case2SampleBurstArchive_def, extractBurstArchive_explicitParams,
    case2SampleTrajectoryArchive_explicitParams]

/-- Total burst cardinality of `case2SampleBurstArchive` equals `156,000` (`case2TotalBursts`). -/
theorem case2SampleBurstArchive_totalCount :
    case2SampleBurstArchive.totalCount = 156000 := by
  rw [BurstArchive.totalCount_apply, case2BurstsPerSim_def, cylinderNumSims_def]

/-! ### 3. FML tDT-1 and tDT-2 Feedforward Architectures & Cyclic Learning Rate (Section 4.5) -/

/-- Canonical non-degenerate `m`-to-`n` affine layer with positive harmonic weights
$W_{i,j} = 1 / (i + j + 1)$ and biases $b_i = 1 / (i + 1)$. -/
@[expose] def canonicalAffineLayer (m n : ℕ) : NeuralNetwork.AffineLayer m n where
  weight := Matrix.of fun i j ↦ 1 / (((i : ℕ) + (j : ℕ) + 1 : ℕ) : ℝ)
  bias := fun i ↦ 1 / (((i : ℕ) + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `canonicalAffineLayer`. -/
theorem canonicalAffineLayer_def (m n : ℕ) :
    canonicalAffineLayer m n =
      { weight := Matrix.of fun i j ↦ 1 / (((i : ℕ) + (j : ℕ) + 1 : ℕ) : ℝ)
        bias := fun i ↦ 1 / (((i : ℕ) + 1 : ℕ) : ℝ) } := rfl

@[simp, grind =]
theorem canonicalAffineLayer_weight (m n : ℕ) (i : Fin n) (j : Fin m) :
    (canonicalAffineLayer m n).weight i j = 1 / (((i : ℕ) + (j : ℕ) + 1 : ℕ) : ℝ) := rfl

@[simp, grind =]
theorem canonicalAffineLayer_bias (m n : ℕ) (i : Fin n) :
    (canonicalAffineLayer m n).bias i = 1 / (((i : ℕ) + 1 : ℕ) : ℝ) := rfl

/-- Concrete feedforward neural network `tdt1Network` for Case 1 (`main.tex` line 726, Fig. 2)
with layer widths `[100, 50, 50, 50, 50, 50, 2]`: input dimension `(49 + 1) * 2 = 100`, five
hidden layers of width `50`, and output dimension `2`. -/
@[expose] def tdt1Network : NeuralNetwork.ANN where
  inDim := 100
  outDim := 2
  chain :=
    .cons (canonicalAffineLayer 100 50)
      (.cons (canonicalAffineLayer 50 50)
        (.cons (canonicalAffineLayer 50 50)
          (.cons (canonicalAffineLayer 50 50)
            (.cons (canonicalAffineLayer 50 50)
              (.single (canonicalAffineLayer 50 2))))))

/-- Definitional unfolding of `tdt1Network`. -/
theorem tdt1Network_def :
    tdt1Network =
      NeuralNetwork.ANN.mk 100 2
        (.cons (canonicalAffineLayer 100 50)
          (.cons (canonicalAffineLayer 50 50)
            (.cons (canonicalAffineLayer 50 50)
              (.cons (canonicalAffineLayer 50 50)
                (.cons (canonicalAffineLayer 50 50)
                  (.single (canonicalAffineLayer 50 2))))))) := rfl

@[simp, grind =]
theorem tdt1Network_inDim : tdt1Network.inDim = 100 := rfl

@[simp, grind =]
theorem tdt1Network_outDim : tdt1Network.outDim = 2 := rfl

@[simp, grind =]
theorem tdt1Network_length : tdt1Network.length = 6 := rfl

/-- Layer dimension list `[100, 50, 50, 50, 50, 50, 2]` of `tdt1Network`. -/
@[simp, grind =]
theorem tdt1Network_dims : tdt1Network.dims = [100, 50, 50, 50, 50, 50, 2] := by
  simp only [tdt1Network_def, NeuralNetwork.ANN.dims_mk, NeuralNetwork.ANNChain.dims_cons,
    NeuralNetwork.ANNChain.dims_single]

/-- Hidden-layer count `5` of `tdt1Network`. -/
@[simp, grind =]
theorem tdt1Network_hiddenLength : tdt1Network.hiddenLength = 5 := by
  simp only [tdt1Network_def, NeuralNetwork.ANN.hiddenLength_mk,
    NeuralNetwork.ANNChain.hiddenLength_cons, NeuralNetwork.ANNChain.length_cons,
    NeuralNetwork.ANNChain.length_single]

/-- Hidden-layer width tuple `[50, 50, 50, 50, 50]` of `tdt1Network`. -/
@[simp, grind =]
theorem tdt1Network_hiddenDim : tdt1Network.hiddenDim = [50, 50, 50, 50, 50] := by
  rw [NeuralNetwork.ANN.hiddenDim_def, tdt1Network_dims]
  rfl

/-- Every layer width of `tdt1Network` is strictly positive. -/
theorem tdt1Network_hasPosDims : tdt1Network.HasPosDims := by
  rw [NeuralNetwork.ANN.hasPosDims_def, tdt1Network_dims]
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Exact scalar parameter count `15,352` of `tdt1Network`. -/
@[simp, grind =]
theorem tdt1Network_paramCount : tdt1Network.paramCount = 15352 := by
  simp only [tdt1Network_def, NeuralNetwork.ANN.paramCount_mk,
    NeuralNetwork.ANNChain.paramCount_cons, NeuralNetwork.ANNChain.paramCount_single]

/-- `NeuralTDT` wrapper for Case 1 (`n_v = 2`, `n_M = 49`, `n_γ = 0`) backed by `tdt1Network`. -/
@[expose] def tdt1NeuralTDT : NeuralTDT 2 49 0 where
  net := tdt1Network
  inDim_eq := rfl
  outDim_eq := rfl

/-- Definitional unfolding of `tdt1NeuralTDT`. -/
theorem tdt1NeuralTDT_def : tdt1NeuralTDT = ⟨tdt1Network, rfl, rfl⟩ := rfl

@[simp, grind =]
theorem tdt1NeuralTDT_net : tdt1NeuralTDT.net = tdt1Network := rfl

/-- Global `C^∞` smoothness (`ContDiff ℝ ⊤`) of `tdt1NeuralTDT.eval Real.sigmoid`. -/
theorem tdt1NeuralTDT_contDiff_sigmoid :
    ContDiff ℝ ⊤
      (fun p : (Fin 50 → EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 0) ↦
        tdt1NeuralTDT.eval Real.sigmoid p.1 p.2) :=
  tdt1NeuralTDT.contDiff_eval_sigmoid

/-- Global `C^∞` smoothness (`ContDiff ℝ ⊤`) of `tdt1NeuralTDT.eval Real.tanh`. -/
theorem tdt1NeuralTDT_contDiff_tanh :
    ContDiff ℝ ⊤
      (fun p : (Fin 50 → EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 0) ↦
        tdt1NeuralTDT.eval Real.tanh p.1 p.2) :=
  tdt1NeuralTDT.contDiff_eval_tanh

/-- Predictive rollout equivalence for `tdt1NeuralTDT` under `Real.sigmoid`. -/
theorem tdt1_rollout_eq_recurrentRollout
    (init : Fin 50 → EuclideanSpace ℝ (Fin 2)) (m : ℕ) :
    (tdt1NeuralTDT.toMemoryForecaster Real.sigmoid).rollout init 0 m =
      recurrentRollout (fun hist g (_ : Unit) ↦ tdt1NeuralTDT.eval Real.sigmoid hist g)
        init 0 () m :=
  neuralTDT_rollout_eq_recurrentRollout tdt1NeuralTDT Real.sigmoid init 0 m

/-- Concrete feedforward neural network `tdt2Network` for Case 2 (`main.tex` line 728, Fig. 2)
with layer widths `[3050, 256, 64, 64, 64, 64, 61]`: input dimension `(49 + 1) * 61 = 3050`,
five hidden layers `[256, 64, 64, 64, 64]`, and output dimension `61`. -/
@[expose] def tdt2Network : NeuralNetwork.ANN where
  inDim := 3050
  outDim := 61
  chain :=
    .cons (canonicalAffineLayer 3050 256)
      (.cons (canonicalAffineLayer 256 64)
        (.cons (canonicalAffineLayer 64 64)
          (.cons (canonicalAffineLayer 64 64)
            (.cons (canonicalAffineLayer 64 64)
              (.single (canonicalAffineLayer 64 61))))))

/-- Definitional unfolding of `tdt2Network`. -/
theorem tdt2Network_def :
    tdt2Network =
      NeuralNetwork.ANN.mk 3050 61
        (.cons (canonicalAffineLayer 3050 256)
          (.cons (canonicalAffineLayer 256 64)
            (.cons (canonicalAffineLayer 64 64)
              (.cons (canonicalAffineLayer 64 64)
                (.cons (canonicalAffineLayer 64 64)
                  (.single (canonicalAffineLayer 64 61))))))) := rfl

@[simp, grind =]
theorem tdt2Network_inDim : tdt2Network.inDim = 3050 := rfl

@[simp, grind =]
theorem tdt2Network_outDim : tdt2Network.outDim = 61 := rfl

@[simp, grind =]
theorem tdt2Network_length : tdt2Network.length = 6 := rfl

/-- Layer dimension list `[3050, 256, 64, 64, 64, 64, 61]` of `tdt2Network`. -/
@[simp, grind =]
theorem tdt2Network_dims : tdt2Network.dims = [3050, 256, 64, 64, 64, 64, 61] := by
  simp only [tdt2Network_def, NeuralNetwork.ANN.dims_mk, NeuralNetwork.ANNChain.dims_cons,
    NeuralNetwork.ANNChain.dims_single]

/-- Hidden-layer count `5` of `tdt2Network`. -/
@[simp, grind =]
theorem tdt2Network_hiddenLength : tdt2Network.hiddenLength = 5 := by
  simp only [tdt2Network_def, NeuralNetwork.ANN.hiddenLength_mk,
    NeuralNetwork.ANNChain.hiddenLength_cons, NeuralNetwork.ANNChain.length_cons,
    NeuralNetwork.ANNChain.length_single]

/-- Hidden-layer width tuple `[256, 64, 64, 64, 64]` of `tdt2Network`. -/
@[simp, grind =]
theorem tdt2Network_hiddenDim : tdt2Network.hiddenDim = [256, 64, 64, 64, 64] := by
  rw [NeuralNetwork.ANN.hiddenDim_def, tdt2Network_dims]
  rfl

/-- Every layer width of `tdt2Network` is strictly positive. -/
theorem tdt2Network_hasPosDims : tdt2Network.HasPosDims := by
  rw [NeuralNetwork.ANN.hasPosDims_def, tdt2Network_dims]
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Exact scalar parameter count `813,949` of `tdt2Network`. -/
@[simp, grind =]
theorem tdt2Network_paramCount : tdt2Network.paramCount = 813949 := by
  simp only [tdt2Network_def, NeuralNetwork.ANN.paramCount_mk,
    NeuralNetwork.ANNChain.paramCount_cons, NeuralNetwork.ANNChain.paramCount_single]

/-- `NeuralTDT` wrapper for Case 2 (`n_v = 61`, `n_M = 49`, `n_γ = 0`) backed by `tdt2Network`. -/
@[expose] def tdt2NeuralTDT : NeuralTDT 61 49 0 where
  net := tdt2Network
  inDim_eq := rfl
  outDim_eq := rfl

/-- Definitional unfolding of `tdt2NeuralTDT`. -/
theorem tdt2NeuralTDT_def : tdt2NeuralTDT = ⟨tdt2Network, rfl, rfl⟩ := rfl

@[simp, grind =]
theorem tdt2NeuralTDT_net : tdt2NeuralTDT.net = tdt2Network := rfl

/-- Global `C^∞` smoothness (`ContDiff ℝ ⊤`) of `tdt2NeuralTDT.eval Real.sigmoid`. -/
theorem tdt2NeuralTDT_contDiff_sigmoid :
    ContDiff ℝ ⊤
      (fun p : (Fin 50 → EuclideanSpace ℝ (Fin 61)) × EuclideanSpace ℝ (Fin 0) ↦
        tdt2NeuralTDT.eval Real.sigmoid p.1 p.2) :=
  tdt2NeuralTDT.contDiff_eval_sigmoid

/-- Global `C^∞` smoothness (`ContDiff ℝ ⊤`) of `tdt2NeuralTDT.eval Real.tanh`. -/
theorem tdt2NeuralTDT_contDiff_tanh :
    ContDiff ℝ ⊤
      (fun p : (Fin 50 → EuclideanSpace ℝ (Fin 61)) × EuclideanSpace ℝ (Fin 0) ↦
        tdt2NeuralTDT.eval Real.tanh p.1 p.2) :=
  tdt2NeuralTDT.contDiff_eval_tanh

/-- Predictive rollout equivalence for `tdt2NeuralTDT` under `Real.sigmoid`. -/
theorem tdt2_rollout_eq_recurrentRollout
    (init : Fin 50 → EuclideanSpace ℝ (Fin 61)) (m : ℕ) :
    (tdt2NeuralTDT.toMemoryForecaster Real.sigmoid).rollout init 0 m =
      recurrentRollout (fun hist g (_ : Unit) ↦ tdt2NeuralTDT.eval Real.sigmoid hist g)
        init 0 () m :=
  neuralTDT_rollout_eq_recurrentRollout tdt2NeuralTDT Real.sigmoid init 0 m

/-- Exponentially decaying cyclic learning rate schedule (`main.tex` line 732) with base rate
`lrBase`, maximum rate `lrMax`, per-step decay factor `decayFactor`, mini-batch size `batchSize`,
and total training epochs `numEpochs`. -/
@[ext]
structure CyclicLRSchedule where
  /-- Base learning rate $\eta_{\min} > 0$ (default $10^{-7}$). -/
  lrBase : ℝ := 1e-7
  /-- Maximum learning rate $\eta_{\max} \ge \eta_{\min}$ (default $10^{-3}$). -/
  lrMax : ℝ := 1e-3
  /-- Per-step exponential decay factor $\gamma \in [0, 1]$ (default $0.999997$). -/
  decayFactor : ℝ := 999997 / 1000000
  /-- Mini-batch size $B \ge 1$ (default $64$). -/
  batchSize : ℕ := 64
  /-- Total training epochs $E \ge 1$ (default $3{,}000$). -/
  numEpochs : ℕ := 3000
  /-- Strict positivity of `lrBase`. -/
  lrBase_pos : 0 < lrBase := by norm_num
  /-- Ordering `lrBase ≤ lrMax`. -/
  lrBase_le_lrMax : lrBase ≤ lrMax := by norm_num
  /-- Non-negativity of `decayFactor`. -/
  decayFactor_nonneg : 0 ≤ decayFactor := by norm_num
  /-- Upper bound `decayFactor ≤ 1`. -/
  decayFactor_le_one : decayFactor ≤ 1 := by norm_num
  /-- Positivity of `batchSize`. -/
  batchSize_pos : 0 < batchSize := by norm_num
  /-- Positivity of `numEpochs`. -/
  numEpochs_pos : 0 < numEpochs := by norm_num

/-- Triangular cycle phase factor in `[0, 1]` at iteration `step` with half-cycle step size
`cycleLen` (returning `0` when `cycleLen = 0`). -/
@[expose] def cyclicTriangularPhase (step cycleLen : ℕ) : ℝ :=
  if cycleLen = 0 then 0
  else 1 - |((step % (2 * cycleLen) : ℕ) : ℝ) / (cycleLen : ℝ) - 1|

/-- Definitional unfolding of `cyclicTriangularPhase`. -/
theorem cyclicTriangularPhase_def (step cycleLen : ℕ) :
    cyclicTriangularPhase step cycleLen =
      if cycleLen = 0 then 0
      else 1 - |((step % (2 * cycleLen) : ℕ) : ℝ) / (cycleLen : ℝ) - 1| := rfl

@[simp, grind =]
theorem cyclicTriangularPhase_apply (step cycleLen : ℕ) :
    cyclicTriangularPhase step cycleLen =
      if cycleLen = 0 then 0
      else 1 - |((step % (2 * cycleLen) : ℕ) : ℝ) / (cycleLen : ℝ) - 1| := rfl

/-- Non-negativity `0 ≤ cyclicTriangularPhase step cycleLen`. -/
theorem cyclicTriangularPhase_nonneg (step cycleLen : ℕ) :
    0 ≤ cyclicTriangularPhase step cycleLen := by
  rw [cyclicTriangularPhase_apply]
  split_ifs with h
  · exact le_rfl
  · have hpos : (0 : ℝ) < (cycleLen : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hlt : step % (2 * cycleLen) < 2 * cycleLen := Nat.mod_lt step (by omega)
    have hltR : ((step % (2 * cycleLen) : ℕ) : ℝ) < 2 * (cycleLen : ℝ) := by
      exact_mod_cast hlt
    have hdiv_nonneg : 0 ≤ ((step % (2 * cycleLen) : ℕ) : ℝ) / (cycleLen : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) hpos.le
    have hdiv_lt : ((step % (2 * cycleLen) : ℕ) : ℝ) / (cycleLen : ℝ) < 2 := by
      rw [div_lt_iff₀ hpos]
      exact hltR
    have habs : |((step % (2 * cycleLen) : ℕ) : ℝ) / (cycleLen : ℝ) - 1| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith

/-- Upper bound `cyclicTriangularPhase step cycleLen ≤ 1`. -/
theorem cyclicTriangularPhase_le_one (step cycleLen : ℕ) :
    cyclicTriangularPhase step cycleLen ≤ 1 := by
  rw [cyclicTriangularPhase_apply]
  split_ifs
  · exact zero_le_one
  · linarith [abs_nonneg (((step % (2 * cycleLen) : ℕ) : ℝ) / (cycleLen : ℝ) - 1)]

/-- Learning rate evaluated at optimization iteration `step` with half-cycle step size
`cycleLen`. -/
@[expose] def CyclicLRSchedule.eval (sched : CyclicLRSchedule) (step cycleLen : ℕ) : ℝ :=
  sched.lrBase +
    (sched.lrMax - sched.lrBase) * cyclicTriangularPhase step cycleLen * sched.decayFactor ^ step

/-- Definitional unfolding of `CyclicLRSchedule.eval`. -/
theorem CyclicLRSchedule.eval_def (sched : CyclicLRSchedule) (step cycleLen : ℕ) :
    sched.eval step cycleLen =
      sched.lrBase +
        (sched.lrMax - sched.lrBase) * cyclicTriangularPhase step cycleLen *
          sched.decayFactor ^ step := rfl

@[simp, grind =]
theorem CyclicLRSchedule.eval_apply (sched : CyclicLRSchedule) (step cycleLen : ℕ) :
    sched.eval step cycleLen =
      sched.lrBase +
        (sched.lrMax - sched.lrBase) * cyclicTriangularPhase step cycleLen *
          sched.decayFactor ^ step := rfl

/-- Concrete Adam cyclic learning rate schedule used to train `tDT-1` and `tDT-2`
(`main.tex` line 732): `lrBase = 1e-7`, `lrMax = 1e-3`, `decayFactor = 999997 / 1000000`,
`batchSize = 64`, `numEpochs = 3000`. -/
@[expose] def cylinderCyclicLR : CyclicLRSchedule := {}

/-- Definitional unfolding of `cylinderCyclicLR`. -/
theorem cylinderCyclicLR_def :
    cylinderCyclicLR =
      { lrBase := 1e-7
        lrMax := 1e-3
        decayFactor := 999997 / 1000000
        batchSize := 64
        numEpochs := 3000 } := rfl

@[simp, grind =]
theorem cylinderCyclicLR_lrBase : cylinderCyclicLR.lrBase = 1e-7 := rfl

@[simp, grind =]
theorem cylinderCyclicLR_lrMax : cylinderCyclicLR.lrMax = 1e-3 := rfl

@[simp, grind =]
theorem cylinderCyclicLR_decayFactor : cylinderCyclicLR.decayFactor = 999997 / 1000000 := rfl

@[simp, grind =]
theorem cylinderCyclicLR_batchSize : cylinderCyclicLR.batchSize = 64 := rfl

@[simp, grind =]
theorem cylinderCyclicLR_numEpochs : cylinderCyclicLR.numEpochs = 3000 := rfl

/-- Two-sided learning rate bounds `sched.lrBase ≤ sched.eval step cycleLen ≤ sched.lrMax` for any
`CyclicLRSchedule`. -/
theorem cyclicLR_bounds (sched : CyclicLRSchedule) (step cycleLen : ℕ) :
    sched.lrBase ≤ sched.eval step cycleLen ∧ sched.eval step cycleLen ≤ sched.lrMax := by
  rw [CyclicLRSchedule.eval_apply]
  have hdiff : 0 ≤ sched.lrMax - sched.lrBase := sub_nonneg.mpr sched.lrBase_le_lrMax
  have hp0 : 0 ≤ cyclicTriangularPhase step cycleLen :=
    cyclicTriangularPhase_nonneg step cycleLen
  have hp1 : cyclicTriangularPhase step cycleLen ≤ 1 :=
    cyclicTriangularPhase_le_one step cycleLen
  have hd0 : 0 ≤ sched.decayFactor ^ step := pow_nonneg sched.decayFactor_nonneg step
  have hd1 : sched.decayFactor ^ step ≤ 1 :=
    pow_le_one₀ sched.decayFactor_nonneg sched.decayFactor_le_one
  have hprod_nonneg :
      0 ≤ (sched.lrMax - sched.lrBase) * cyclicTriangularPhase step cycleLen *
        sched.decayFactor ^ step :=
    mul_nonneg (mul_nonneg hdiff hp0) hd0
  have hprod_le :
      (sched.lrMax - sched.lrBase) * cyclicTriangularPhase step cycleLen *
        sched.decayFactor ^ step ≤ sched.lrMax - sched.lrBase := by
    calc
      (sched.lrMax - sched.lrBase) * cyclicTriangularPhase step cycleLen *
          sched.decayFactor ^ step
        ≤ (sched.lrMax - sched.lrBase) * cyclicTriangularPhase step cycleLen * 1 :=
          mul_le_mul_of_nonneg_left hd1 (mul_nonneg hdiff hp0)
      _ = (sched.lrMax - sched.lrBase) * cyclicTriangularPhase step cycleLen := mul_one _
      _ ≤ (sched.lrMax - sched.lrBase) * 1 := mul_le_mul_of_nonneg_left hp1 hdiff
      _ = sched.lrMax - sched.lrBase := mul_one _
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity `0 < sched.eval step cycleLen` of the learning rate at every step. -/
theorem cyclicLR_pos (sched : CyclicLRSchedule) (step cycleLen : ℕ) :
    0 < sched.eval step cycleLen :=
  lt_of_lt_of_le sched.lrBase_pos (cyclicLR_bounds sched step cycleLen).1

/-- Strict contraction `cylinderCyclicLR.decayFactor < 1` of the cyclic LR decay factor. -/
theorem decayFactor_lt_one : cylinderCyclicLR.decayFactor < 1 := by
  rw [cylinderCyclicLR_decayFactor]
  norm_num

/-! ### 4. Validation Time Windows, Strouhal Number, Spectra, and Surface Pressure L^2 Error -/

/-- Synchronized full-DT physical time $\hat{t} = \hat{t}_0 + t$ corresponding to post-memory
tDT rollout elapsed time $t$ after loading an initial history window ending at $\hat{t}_0$
(`main.tex` lines 740–752). -/
@[expose] def synchronizedPhysicalTime (tHat₀ t : ℝ) : ℝ := tHat₀ + t

/-- Definitional unfolding of `synchronizedPhysicalTime`. -/
theorem synchronizedPhysicalTime_def (tHat₀ t : ℝ) :
    synchronizedPhysicalTime tHat₀ t = tHat₀ + t := rfl

@[simp, grind =]
theorem synchronizedPhysicalTime_apply (tHat₀ t : ℝ) :
    synchronizedPhysicalTime tHat₀ t = tHat₀ + t := rfl

/-- Exact image of a closed prediction horizon `[0, tMax]` under
`synchronizedPhysicalTime tHat₀`. -/
theorem synchronizedPhysicalTime_image_Icc (tHat₀ tMax : ℝ) :
    synchronizedPhysicalTime tHat₀ '' Set.Icc 0 tMax = Set.Icc tHat₀ (tHat₀ + tMax) := by
  ext y
  simp only [Set.mem_image, Set.mem_Icc, synchronizedPhysicalTime_apply]
  constructor
  · rintro ⟨t, ⟨ht0, htMax⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hy0, hyMax⟩
    refine ⟨y - tHat₀, ⟨by linarith, by linarith⟩, by ring⟩

/-- Validation Test 1-1 (`Re = 1900`, `main.tex` lines 747–752): `Re ∈ (100, 2000)`, memory window
`[195, 200]` spans `(49 + 1) * 0.1 = 5`, and post-memory rollout `t ∈ [0, 200]` synchronizes
bijectively with physical time `tHat ∈ [200, 400]`. -/
theorem test1_1_physicalTimeWindow :
    (1900 : ℝ) ∈ reynoldsSamplingInterval ∧
    (200 : ℝ) - 195 = ((cylinderMemorySteps + 1 : ℕ) : ℝ) * cylinderDeltaT ∧
    synchronizedPhysicalTime 200 0 = 200 ∧
    synchronizedPhysicalTime 200 200 = 400 ∧
    synchronizedPhysicalTime 200 '' Set.Icc 0 200 = Set.Icc 200 400 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_reynoldsSamplingInterval_iff]; norm_num
  · rw [cylinderMemoryWindowSpan_eq]; norm_num
  · simp
  · simp; norm_num
  · rw [synchronizedPhysicalTime_image_Icc]; norm_num

/-- Validation Test 1-2 (`Re = 1750`, `main.tex` lines 809–810): `Re ∈ (100, 2000)`, memory window
`[1, 6]` spans `(49 + 1) * 0.1 = 5`, and post-memory rollout `t ∈ [0, 194]` synchronizes
bijectively with physical time `tHat ∈ [6, 200]`. -/
theorem test1_2_physicalTimeWindow :
    (1750 : ℝ) ∈ reynoldsSamplingInterval ∧
    (6 : ℝ) - 1 = ((cylinderMemorySteps + 1 : ℕ) : ℝ) * cylinderDeltaT ∧
    synchronizedPhysicalTime 6 0 = 6 ∧
    synchronizedPhysicalTime 6 194 = 200 ∧
    synchronizedPhysicalTime 6 '' Set.Icc 0 194 = Set.Icc 6 200 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_reynoldsSamplingInterval_iff]; norm_num
  · rw [cylinderMemoryWindowSpan_eq]; norm_num
  · simp
  · simp; norm_num
  · rw [synchronizedPhysicalTime_image_Icc]; norm_num

/-- Validation Test 2-1 (`Re = 1500`, `main.tex` lines 849–850): `Re ∈ (100, 2000)`, memory window
`[195, 200]` spans `(49 + 1) * 0.1 = 5`, and post-memory rollout `t ∈ [0, 285]` synchronizes
bijectively with physical time `tHat ∈ [200, 485]`. -/
theorem test2_1_physicalTimeWindow :
    (1500 : ℝ) ∈ reynoldsSamplingInterval ∧
    (200 : ℝ) - 195 = ((cylinderMemorySteps + 1 : ℕ) : ℝ) * cylinderDeltaT ∧
    synchronizedPhysicalTime 200 0 = 200 ∧
    synchronizedPhysicalTime 200 285 = 485 ∧
    synchronizedPhysicalTime 200 '' Set.Icc 0 285 = Set.Icc 200 485 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_reynoldsSamplingInterval_iff]; norm_num
  · rw [cylinderMemoryWindowSpan_eq]; norm_num
  · simp
  · simp; norm_num
  · rw [synchronizedPhysicalTime_image_Icc]; norm_num

/-- Validation Test 2-2 (`Re = 1000`, `main.tex` line 858): `Re ∈ (100, 2000)`, memory window
`[195, 200]` spans `(49 + 1) * 0.1 = 5`, and post-memory rollout `t ∈ [0, 285]` synchronizes
bijectively with physical time `tHat ∈ [200, 485]`. -/
theorem test2_2_physicalTimeWindow :
    (1000 : ℝ) ∈ reynoldsSamplingInterval ∧
    (200 : ℝ) - 195 = ((cylinderMemorySteps + 1 : ℕ) : ℝ) * cylinderDeltaT ∧
    synchronizedPhysicalTime 200 0 = 200 ∧
    synchronizedPhysicalTime 200 285 = 485 ∧
    synchronizedPhysicalTime 200 '' Set.Icc 0 285 = Set.Icc 200 485 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_reynoldsSamplingInterval_iff]; norm_num
  · rw [cylinderMemoryWindowSpan_eq]; norm_num
  · simp
  · simp; norm_num
  · rw [synchronizedPhysicalTime_image_Icc]; norm_num

/-- Non-dimensional Strouhal number $St = \hat{f} L / U_\infty$ (`main.tex` line 752). -/
@[expose] def strouhalNumber (freq L U_inf : ℝ) : ℝ := freq * L / U_inf

/-- Definitional unfolding of `strouhalNumber`. -/
theorem strouhalNumber_def (freq L U_inf : ℝ) :
    strouhalNumber freq L U_inf = freq * L / U_inf := rfl

@[simp, grind =]
theorem strouhalNumber_apply (freq L U_inf : ℝ) :
    strouhalNumber freq L U_inf = freq * L / U_inf := rfl

/-- Under unit characteristic length $L = 1$ and free-stream velocity $U_\infty = 1$, the
Strouhal number equals the oscillation frequency $\hat{f}$ (`main.tex` line 752). -/
theorem strouhalNumber_nonDim (freq : ℝ) : strouhalNumber freq 1 1 = freq := by
  rw [strouhalNumber_apply]
  ring

/-- For any non-dimensional cylinder flow configuration `nonDimCylinderFlow ν hν`
($U_\infty = 1$, $L = 1$), the Strouhal number equals `freq`. -/
theorem strouhalNumber_nonDimCylinderFlow (freq ν : ℝ) (hν : 0 < ν) :
    strouhalNumber freq (nonDimCylinderFlow ν hν).L (nonDimCylinderFlow ν hν).uInf =
      freq := by
  simp [strouhalNumber_apply]

/-- Top four dominating lift frequencies (`0.247`, `0.028`, `0.467`, `0.302`) from the full CFD
simulation in Table 1 (Fig. 9, `main.tex` line 799). -/
@[expose] def fullCFDFrequencies : Fin 4 → ℝ := ![0.247, 0.028, 0.467, 0.302]

/-- Definitional unfolding of `fullCFDFrequencies`. -/
theorem fullCFDFrequencies_def :
    fullCFDFrequencies = ![0.247, 0.028, 0.467, 0.302] := rfl

@[simp, grind =]
theorem fullCFDFrequencies_apply (i : Fin 4) :
    fullCFDFrequencies i = (![0.247, 0.028, 0.467, 0.302] : Fin 4 → ℝ) i := rfl

/-- Top four dominating lift frequencies (`0.247`, `0.027`, `0.467`, `0.302`) predicted by `tDT-1`
in Table 1 (Fig. 9, `main.tex` line 800). -/
@[expose] def fmlPredFrequencies : Fin 4 → ℝ := ![0.247, 0.027, 0.467, 0.302]

/-- Definitional unfolding of `fmlPredFrequencies`. -/
theorem fmlPredFrequencies_def :
    fmlPredFrequencies = ![0.247, 0.027, 0.467, 0.302] := rfl

@[simp, grind =]
theorem fmlPredFrequencies_apply (i : Fin 4) :
    fmlPredFrequencies i = (![0.247, 0.027, 0.467, 0.302] : Fin 4 → ℝ) i := rfl

/-- Exact 3-significant-digit agreement between `tDT-1` and full CFD on frequency ranks 1, 3, and 4
in Table 1 (Fig. 9, `main.tex` lines 798–800). -/
theorem table_spec_exact_ranks_1_3_4 :
    fullCFDFrequencies 0 = fmlPredFrequencies 0 ∧
    fullCFDFrequencies 2 = fmlPredFrequencies 2 ∧
    fullCFDFrequencies 3 = fmlPredFrequencies 3 := by
  simp only [fullCFDFrequencies_apply, fmlPredFrequencies_apply]
  norm_num

/-- Uniform absolute frequency discrepancy bound `≤ 10⁻³` across all four dominating modes in
Table 1 (Fig. 9, `main.tex` lines 798–800). -/
theorem table_spec_max_abs_error :
    ∀ i : Fin 4, |fullCFDFrequencies i - fmlPredFrequencies i| ≤ 1 / 1000 := by
  intro i
  fin_cases i <;> simp only [fullCFDFrequencies_apply, fmlPredFrequencies_apply] <;> norm_num

/-- Surface pressure $L^2([-\pi, \pi])$ error
$e_2 = \left(\int_{-\pi}^{\pi} (p_{\mathrm{pred}}(\theta) - p_{\mathrm{ref}}(\theta))^2
\,d\theta\right)^{1/2}$ (`main.tex` line 862). -/
@[expose] def surfacePressureL2Error (pPred pRef : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ θ in (-Real.pi)..Real.pi, (pPred θ - pRef θ) ^ 2)

/-- Definitional unfolding of `surfacePressureL2Error`. -/
theorem surfacePressureL2Error_def (pPred pRef : ℝ → ℝ) :
    surfacePressureL2Error pPred pRef =
      Real.sqrt (∫ θ in (-Real.pi)..Real.pi, (pPred θ - pRef θ) ^ 2) := rfl

@[simp, grind =]
theorem surfacePressureL2Error_apply (pPred pRef : ℝ → ℝ) :
    surfacePressureL2Error pPred pRef =
      Real.sqrt (∫ θ in (-Real.pi)..Real.pi, (pPred θ - pRef θ) ^ 2) := rfl

/-- Non-negativity $0 \le e_2(p_{\mathrm{pred}}, p_{\mathrm{ref}})$ of the surface pressure
$L^2([-\pi, \pi])$ error. -/
theorem surfacePressureL2Error_nonneg (pPred pRef : ℝ → ℝ) :
    0 ≤ surfacePressureL2Error pPred pRef := by
  rw [surfacePressureL2Error_apply]
  exact Real.sqrt_nonneg _

/-- Zero self-distance $e_2(p, p) = 0$ for the surface pressure $L^2([-\pi, \pi])$ error. -/
theorem surfacePressureL2Error_self (p : ℝ → ℝ) :
    surfacePressureL2Error p p = 0 := by
  rw [surfacePressureL2Error_apply]
  simp

/-- Symmetry $e_2(p_{\mathrm{pred}}, p_{\mathrm{ref}}) = e_2(p_{\mathrm{ref}}, p_{\mathrm{pred}})$
of the surface pressure $L^2([-\pi, \pi])$ error. -/
theorem surfacePressureL2Error_comm (pPred pRef : ℝ → ℝ) :
    surfacePressureL2Error pPred pRef = surfacePressureL2Error pRef pPred := by
  rw [surfacePressureL2Error_apply, surfacePressureL2Error_apply]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  ring

private lemma intervalIntegral_mul_le_sqrt_mul_sqrt {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    ∫ x in a..b, f x * g x ≤
      Real.sqrt (∫ x in a..b, f x ^ 2) * Real.sqrt (∫ x in a..b, g x ^ 2) := by
  let A : ℝ := ∫ x in a..b, f x ^ 2
  let B : ℝ := ∫ x in a..b, g x ^ 2
  let C : ℝ := ∫ x in a..b, f x * g x
  have hA_nonneg : 0 ≤ A := intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg _
  have hB_nonneg : 0 ≤ B := intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg _
  have hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) MeasureTheory.volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) MeasureTheory.volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have hfg : IntervalIntegrable (fun x ↦ f x * g x) MeasureTheory.volume a b :=
    (hf.mul hg).intervalIntegrable_of_Icc hab
  have hquad (t : ℝ) : 0 ≤ A - 2 * t * C + t ^ 2 * B := by
    have hnn : 0 ≤ ∫ x in a..b, (f x - t * g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg _
    have heq : ∫ x in a..b, (f x - t * g x) ^ 2 = A - 2 * t * C + t ^ 2 * B := by
      have hfun : (fun x ↦ (f x - t * g x) ^ 2) =
          fun x ↦ f x ^ 2 + (-2 * t) * (f x * g x) + t ^ 2 * g x ^ 2 := by
        ext x; ring
      rw [hfun,
        intervalIntegral.integral_add (hf2.add (hfg.const_mul (-2 * t))) (hg2.const_mul (t ^ 2)),
        intervalIntegral.integral_add hf2 (hfg.const_mul (-2 * t)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      dsimp [A, B, C]
      ring
    linarith
  have hCS : C ^ 2 ≤ A * B := by
    by_cases hB : B = 0
    · have hC : C = 0 := by
        by_contra hC
        have hq := hquad ((A + 1) / (2 * C))
        have hsimp : 2 * ((A + 1) / (2 * C)) * C = A + 1 := by
          field_simp [hC]
        rw [hB, mul_zero, add_zero, hsimp] at hq
        linarith
      rw [hC, hB, mul_zero, sq, mul_zero]
    · have hB_pos : 0 < B := lt_of_le_of_ne hB_nonneg (Ne.symm hB)
      have hq := mul_nonneg (hquad (C / B)) hB_pos.le
      have hsimp : (A - 2 * (C / B) * C + (C / B) ^ 2 * B) * B = A * B - C ^ 2 := by
        field_simp [hB]
        ring
      linarith
  calc
    C ≤ |C| := le_abs_self C
    _ = Real.sqrt (C ^ 2) := (Real.sqrt_sq_eq_abs C).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hCS
    _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA_nonneg B

/-- Triangle inequality $e_2(p_1, p_3) \le e_2(p_1, p_2) + e_2(p_2, p_3)$ for the surface
pressure $L^2([-\pi, \pi])$ error on functions continuous on $[-\pi, \pi]$. -/
theorem surfacePressureL2Error_triangle {p₁ p₂ p₃ : ℝ → ℝ}
    (hp₁ : ContinuousOn p₁ (Set.Icc (-Real.pi) Real.pi))
    (hp₂ : ContinuousOn p₂ (Set.Icc (-Real.pi) Real.pi))
    (hp₃ : ContinuousOn p₃ (Set.Icc (-Real.pi) Real.pi)) :
    surfacePressureL2Error p₁ p₃ ≤
      surfacePressureL2Error p₁ p₂ + surfacePressureL2Error p₂ p₃ := by
  rw [surfacePressureL2Error_apply, surfacePressureL2Error_apply, surfacePressureL2Error_apply]
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let f : ℝ → ℝ := fun θ ↦ p₁ θ - p₂ θ
  let g : ℝ → ℝ := fun θ ↦ p₂ θ - p₃ θ
  have hf : ContinuousOn f (Set.Icc (-Real.pi) Real.pi) := hp₁.sub hp₂
  have hg : ContinuousOn g (Set.Icc (-Real.pi) Real.pi) := hp₂.sub hp₃
  have hf2 : IntervalIntegrable (fun θ ↦ f θ ^ 2) MeasureTheory.volume (-Real.pi) Real.pi :=
    (hf.pow 2).intervalIntegrable_of_Icc hpi
  have hg2 : IntervalIntegrable (fun θ ↦ g θ ^ 2) MeasureTheory.volume (-Real.pi) Real.pi :=
    (hg.pow 2).intervalIntegrable_of_Icc hpi
  have hfg : IntervalIntegrable (fun θ ↦ f θ * g θ) MeasureTheory.volume (-Real.pi) Real.pi :=
    (hf.mul hg).intervalIntegrable_of_Icc hpi
  have hA_nonneg : 0 ≤ ∫ θ in (-Real.pi)..Real.pi, f θ ^ 2 :=
    intervalIntegral.integral_nonneg hpi fun θ _ ↦ sq_nonneg _
  have hB_nonneg : 0 ≤ ∫ θ in (-Real.pi)..Real.pi, g θ ^ 2 :=
    intervalIntegral.integral_nonneg hpi fun θ _ ↦ sq_nonneg _
  have hCS := intervalIntegral_mul_le_sqrt_mul_sqrt hpi hf hg
  have hsum :
      ∫ θ in (-Real.pi)..Real.pi, (p₁ θ - p₃ θ) ^ 2 =
        (∫ θ in (-Real.pi)..Real.pi, f θ ^ 2) +
        2 * (∫ θ in (-Real.pi)..Real.pi, f θ * g θ) +
        (∫ θ in (-Real.pi)..Real.pi, g θ ^ 2) := by
    have hfun : (fun θ ↦ (p₁ θ - p₃ θ) ^ 2) =
        fun θ ↦ f θ ^ 2 + 2 * (f θ * g θ) + g θ ^ 2 := by
      ext θ; dsimp [f, g]; ring
    rw [hfun,
      intervalIntegral.integral_add (hf2.add (hfg.const_mul 2)) hg2,
      intervalIntegral.integral_add hf2 (hfg.const_mul 2),
      intervalIntegral.integral_const_mul]
  have hsq_le :
      ∫ θ in (-Real.pi)..Real.pi, (p₁ θ - p₃ θ) ^ 2 ≤
        (Real.sqrt (∫ θ in (-Real.pi)..Real.pi, f θ ^ 2) +
         Real.sqrt (∫ θ in (-Real.pi)..Real.pi, g θ ^ 2)) ^ 2 := by
    rw [hsum]
    have hA_sq : Real.sqrt (∫ θ in (-Real.pi)..Real.pi, f θ ^ 2) ^ 2 =
        ∫ θ in (-Real.pi)..Real.pi, f θ ^ 2 := Real.sq_sqrt hA_nonneg
    have hB_sq : Real.sqrt (∫ θ in (-Real.pi)..Real.pi, g θ ^ 2) ^ 2 =
        ∫ θ in (-Real.pi)..Real.pi, g θ ^ 2 := Real.sq_sqrt hB_nonneg
    nlinarith
  change Real.sqrt (∫ θ in (-Real.pi)..Real.pi, (p₁ θ - p₃ θ) ^ 2) ≤
      Real.sqrt (∫ θ in (-Real.pi)..Real.pi, f θ ^ 2) +
      Real.sqrt (∫ θ in (-Real.pi)..Real.pi, g θ ^ 2)
  have hnonneg :
      0 ≤ Real.sqrt (∫ θ in (-Real.pi)..Real.pi, f θ ^ 2) +
          Real.sqrt (∫ θ in (-Real.pi)..Real.pi, g θ ^ 2) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact (Real.sqrt_le_sqrt hsq_le).trans (Real.sqrt_sq hnonneg).le

/-- **Parseval's Exact Identity for Truncated Surface-Pressure Expansions**: for any degree
`N : ℕ` and any `P₁ P₂ : SurfacePressureExpansion N`,
$$
  e_2(P_1, P_2)^2 = 2\pi (a_0^{(1)} - a_0^{(2)})^2 +
    \pi \sum_{k=0}^{N-1} \left( (a_{k+1}^{(1)} - a_{k+1}^{(2)})^2 +
      (b_{k+1}^{(1)} - b_{k+1}^{(2)})^2 \right).
$$ -/
theorem surfacePressureL2Error_expansion_sq {N : ℕ}
    (P₁ P₂ : SurfacePressureExpansion N) :
    (surfacePressureL2Error P₁ P₂) ^ 2 =
      2 * Real.pi * (P₁.a0 - P₂.a0) ^ 2 +
        Real.pi * ∑ k : Fin N,
          ((P₁.cosCoeff k - P₂.cosCoeff k) ^ 2 + (P₁.sinCoeff k - P₂.sinCoeff k) ^ 2) := by
  let Q : SurfacePressureExpansion N := P₁ - P₂
  have hsub_eval (θ : ℝ) : P₁ θ - P₂ θ = Q θ := by
    simp only [SurfacePressureExpansion.eval_apply, SurfacePressureExpansion.sub_a0,
      SurfacePressureExpansion.sub_cosCoeff, SurfacePressureExpansion.sub_sinCoeff,
      Pi.sub_apply, Q]
    rw [show P₁.a0 +
          (∑ k : Fin N,
            (P₁.cosCoeff k * Real.cos (((k : ℝ) + 1) * θ) +
             P₁.sinCoeff k * Real.sin (((k : ℝ) + 1) * θ))) -
          (P₂.a0 +
          (∑ k : Fin N,
            (P₂.cosCoeff k * Real.cos (((k : ℝ) + 1) * θ) +
             P₂.sinCoeff k * Real.sin (((k : ℝ) + 1) * θ)))) =
        (P₁.a0 - P₂.a0) +
          ((∑ k : Fin N,
            (P₁.cosCoeff k * Real.cos (((k : ℝ) + 1) * θ) +
             P₁.sinCoeff k * Real.sin (((k : ℝ) + 1) * θ))) -
           (∑ k : Fin N,
            (P₂.cosCoeff k * Real.cos (((k : ℝ) + 1) * θ) +
             P₂.sinCoeff k * Real.sin (((k : ℝ) + 1) * θ)))) by ring,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [surfacePressureL2Error_apply]
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hnn : 0 ≤ ∫ θ in (-Real.pi)..Real.pi, (P₁ θ - P₂ θ) ^ 2 :=
    intervalIntegral.integral_nonneg hpi fun θ _ ↦ sq_nonneg _
  rw [Real.sq_sqrt hnn]
  have hexpand (θ : ℝ) :
      (P₁ θ - P₂ θ) ^ 2 =
        Q θ * Q.a0 +
        ∑ k : Fin N,
          (Q.cosCoeff k * (Q θ * Real.cos (((k : ℝ) + 1) * θ)) +
           Q.sinCoeff k * (Q θ * Real.sin (((k : ℝ) + 1) * θ))) := by
    rw [hsub_eval θ]
    calc
      Q θ ^ 2 = Q θ * Q θ := sq (Q θ)
      _ = Q θ * (Q.a0 + ∑ k : Fin N,
            (Q.cosCoeff k * Real.cos (((k : ℝ) + 1) * θ) +
             Q.sinCoeff k * Real.sin (((k : ℝ) + 1) * θ))) := by
          rw [SurfacePressureExpansion.eval_apply]
      _ = Q θ * Q.a0 + ∑ k : Fin N,
            (Q.cosCoeff k * (Q θ * Real.cos (((k : ℝ) + 1) * θ)) +
             Q.sinCoeff k * (Q θ * Real.sin (((k : ℝ) + 1) * θ))) := by
          rw [mul_add, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
  simp_rw [hexpand]
  have hQ_cont : Continuous (fun θ ↦ Q θ) := Q.continuous
  have hterm_cont (k : Fin N) :
      Continuous (fun θ ↦
        Q.cosCoeff k * (Q θ * Real.cos (((k : ℝ) + 1) * θ)) +
        Q.sinCoeff k * (Q θ * Real.sin (((k : ℝ) + 1) * θ))) := by
    have hcos : Continuous (fun θ ↦ Real.cos (((k : ℝ) + 1) * θ)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hsin : Continuous (fun θ ↦ Real.sin (((k : ℝ) + 1) * θ)) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_id)
    exact (continuous_const.mul (hQ_cont.mul hcos)).add
      (continuous_const.mul (hQ_cont.mul hsin))
  have hint_a0 :
      IntervalIntegrable (fun θ ↦ Q θ * Q.a0) MeasureTheory.volume (-Real.pi) Real.pi :=
    (hQ_cont.mul continuous_const).intervalIntegrable _ _
  have hint_sum :
      IntervalIntegrable
        (fun θ ↦ ∑ k : Fin N,
          (Q.cosCoeff k * (Q θ * Real.cos (((k : ℝ) + 1) * θ)) +
           Q.sinCoeff k * (Q θ * Real.sin (((k : ℝ) + 1) * θ))))
        MeasureTheory.volume (-Real.pi) Real.pi := by
    have hsum_fn :
        (fun θ ↦ ∑ k : Fin N,
          (Q.cosCoeff k * (Q θ * Real.cos (((k : ℝ) + 1) * θ)) +
           Q.sinCoeff k * (Q θ * Real.sin (((k : ℝ) + 1) * θ)))) =
        ∑ k : Fin N, fun θ ↦
          Q.cosCoeff k * (Q θ * Real.cos (((k : ℝ) + 1) * θ)) +
          Q.sinCoeff k * (Q θ * Real.sin (((k : ℝ) + 1) * θ)) := by
      ext θ
      simp
    rw [hsum_fn]
    exact IntervalIntegrable.sum Finset.univ fun k _ ↦
      (hterm_cont k).intervalIntegrable (-Real.pi) Real.pi
  rw [intervalIntegral.integral_add hint_a0 hint_sum, intervalIntegral.integral_mul_const,
    integral_surfacePressure_eq_two_pi_mul_a0 Q]
  have hsum_int :
      ∫ θ in (-Real.pi)..Real.pi,
        (∑ k : Fin N,
          (Q.cosCoeff k * (Q θ * Real.cos (((k : ℝ) + 1) * θ)) +
           Q.sinCoeff k * (Q θ * Real.sin (((k : ℝ) + 1) * θ)))) =
      Real.pi * ∑ k : Fin N, (Q.cosCoeff k ^ 2 + Q.sinCoeff k ^ 2) := by
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      (hterm_cont k).intervalIntegrable (-Real.pi) Real.pi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcos_int :
        IntervalIntegrable (fun θ ↦ Q.cosCoeff k * (Q θ * Real.cos (((k : ℝ) + 1) * θ)))
          MeasureTheory.volume (-Real.pi) Real.pi :=
      (continuous_const.mul (hQ_cont.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    have hsin_int :
        IntervalIntegrable (fun θ ↦ Q.sinCoeff k * (Q θ * Real.sin (((k : ℝ) + 1) * θ)))
          MeasureTheory.volume (-Real.pi) Real.pi :=
      (continuous_const.mul (hQ_cont.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hcos_int hsin_int,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_surfacePressure_mul_cos_eq Q k, integral_surfacePressure_mul_sin_eq Q k]
    ring
  rw [hsum_int]
  simp only [Q, SurfacePressureExpansion.sub_a0, SurfacePressureExpansion.sub_cosCoeff,
    SurfacePressureExpansion.sub_sinCoeff, Pi.sub_apply]
  ring

/-- Definiteness of `surfacePressureL2Error` on `SurfacePressureExpansion N`:
`surfacePressureL2Error P₁ P₂ = 0` if and only if `P₁ = P₂`. -/
theorem surfacePressureL2Error_expansion_eq_zero_iff {N : ℕ}
    (P₁ P₂ : SurfacePressureExpansion N) :
    surfacePressureL2Error P₁ P₂ = 0 ↔ P₁ = P₂ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq_iff : surfacePressureL2Error P₁ P₂ = 0 ↔ (surfacePressureL2Error P₁ P₂) ^ 2 = 0 := by
    constructor
    · intro h; rw [h, sq, mul_zero]
    · exact sq_eq_zero_iff.mp
  rw [hsq_iff, surfacePressureL2Error_expansion_sq]
  have h1_nn : 0 ≤ 2 * Real.pi * (P₁.a0 - P₂.a0) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hpi.le) (sq_nonneg _)
  have h2_nn :
      0 ≤ Real.pi * ∑ k : Fin N,
        ((P₁.cosCoeff k - P₂.cosCoeff k) ^ 2 + (P₁.sinCoeff k - P₂.sinCoeff k) ^ 2) :=
    mul_nonneg hpi.le (Finset.sum_nonneg fun k _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [add_eq_zero_iff_of_nonneg h1_nn h2_nn, mul_eq_zero, or_iff_right (by positivity),
    sq_eq_zero_iff, sub_eq_zero, mul_eq_zero, or_iff_right hpi.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))]
  constructor
  · rintro ⟨ha0, hmodes⟩
    ext k
    · exact ha0
    · have hk := (add_eq_zero_iff_of_nonneg (sq_nonneg (P₁.cosCoeff k - P₂.cosCoeff k))
        (sq_nonneg (P₁.sinCoeff k - P₂.sinCoeff k))).mp (hmodes k (Finset.mem_univ k))
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hk.1)
    · have hk := (add_eq_zero_iff_of_nonneg (sq_nonneg (P₁.cosCoeff k - P₂.cosCoeff k))
        (sq_nonneg (P₁.sinCoeff k - P₂.sinCoeff k))).mp (hmodes k (Finset.mem_univ k))
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hk.2)
  · rintro rfl
    refine ⟨rfl, fun k _ ↦ ?_⟩
    simp

/-- Exact Parseval $L^2([-\pi, \pi])$ squared norm `103 * π / 100` of the $N = 30$ benchmark
surface pressure expansion `benchmarkSurfacePressure`. -/
theorem benchmarkSurfacePressure_l2Error_zero_sq :
    (surfacePressureL2Error benchmarkSurfacePressure
      (0 : SurfacePressureExpansion cylinderPressureModes)) ^ 2 = 103 * Real.pi / 100 := by
  rw [surfacePressureL2Error_expansion_sq]
  simp only [SurfacePressureExpansion.zero_a0, SurfacePressureExpansion.zero_cosCoeff,
    SurfacePressureExpansion.zero_sinCoeff, Pi.zero_apply, sub_zero,
    benchmarkSurfacePressure_a0, benchmarkSurfacePressure_cosCoeff,
    benchmarkSurfacePressure_sinCoeff]
  have hsum :
      ∑ k : Fin cylinderPressureModes,
        ((if (k : ℕ) = 0 then -(3 / 5 : ℝ) else if (k : ℕ) = 29 then 1 / 10 else 0) ^ 2 +
         (if (k : ℕ) = 0 then -(2 / 5 : ℝ) else 0) ^ 2) = 53 / 100 := by
    have hsplit :
        (∑ k : Fin cylinderPressureModes,
          ((if (k : ℕ) = 0 then -(3 / 5 : ℝ) else if (k : ℕ) = 29 then 1 / 10 else 0) ^ 2 +
           (if (k : ℕ) = 0 then -(2 / 5 : ℝ) else 0) ^ 2)) =
        (∑ k : Fin cylinderPressureModes,
          (if (k : ℕ) = 0 then -(3 / 5 : ℝ) else if (k : ℕ) = 29 then 1 / 10 else 0) ^ 2) +
        (∑ k : Fin cylinderPressureModes,
          (if (k : ℕ) = 0 then -(2 / 5 : ℝ) else 0) ^ 2) :=
      Finset.sum_add_distrib
    rw [hsplit]
    let k0 : Fin cylinderPressureModes := ⟨0, by rw [cylinderPressureModes_eq]; omega⟩
    let k29 : Fin cylinderPressureModes := ⟨29, by rw [cylinderPressureModes_eq]; omega⟩
    have hcos :
        (∑ k : Fin cylinderPressureModes,
          (if (k : ℕ) = 0 then -(3 / 5 : ℝ) else if (k : ℕ) = 29 then 1 / 10 else 0) ^ 2) =
        (-(3 / 5 : ℝ)) ^ 2 + (1 / 10 : ℝ) ^ 2 := by
      have hterm :
          ∀ k : Fin cylinderPressureModes,
            (if (k : ℕ) = 0 then -(3 / 5 : ℝ) else if (k : ℕ) = 29 then 1 / 10 else 0) ^ 2 =
            (if k = k0 then (-(3 / 5 : ℝ)) ^ 2 else 0) +
            (if k = k29 then (1 / 10 : ℝ) ^ 2 else 0) := by
        intro k
        split_ifs <;> simp only [Fin.ext_iff, k0, k29] at * <;> first | omega | norm_num
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp
    have hsin :
        (∑ k : Fin cylinderPressureModes,
          (if (k : ℕ) = 0 then -(2 / 5 : ℝ) else 0) ^ 2) = (-(2 / 5 : ℝ)) ^ 2 := by
      have hterm :
          ∀ k : Fin cylinderPressureModes,
            (if (k : ℕ) = 0 then -(2 / 5 : ℝ) else 0) ^ 2 =
            if k = k0 then (-(2 / 5 : ℝ)) ^ 2 else 0 := by
        intro k
        split_ifs <;> simp only [Fin.ext_iff, k0] at * <;> first | omega | norm_num
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
      simp
    rw [hcos, hsin]
    norm_num
  rw [hsum]
  ring

attribute [nolint defsWithUnderscore]
  reynoldsSamplingInterval cylinderNumSims cylinderDeltaT cylinderNumSteps
  cylinderPhysicalHorizon cylinderExplicitParamDim cylinderParamPartition
  cylinderMemorySteps cylinderRecurrentSteps cylinderBurstLength
  case1BurstsPerSim case2BurstsPerSim case1TotalBursts case2TotalBursts
  case1SampleTrajectoryArchive case1SampleBurstArchive
  case2SampleTrajectoryArchive case2SampleBurstArchive
  canonicalAffineLayer tdt1Network tdt1NeuralTDT tdt2Network tdt2NeuralTDT
  CyclicLRSchedule.lrBase CyclicLRSchedule.lrMax CyclicLRSchedule.decayFactor
  CyclicLRSchedule.batchSize CyclicLRSchedule.numEpochs cyclicTriangularPhase
  CyclicLRSchedule.eval cylinderCyclicLR synchronizedPhysicalTime
  strouhalNumber fullCFDFrequencies fmlPredFrequencies surfacePressureL2Error

end Papers.arxiv_2510_07549

end
