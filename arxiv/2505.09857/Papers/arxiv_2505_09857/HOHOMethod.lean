module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Lee, Daniel Appelö, "High-Order
   Hermite Optimization: Fast and Exact Gradient Computation in Open-Loop Quantum Optimal
   Control using a Discrete Adjoint Approach", arXiv:2505.09857,
   https://arxiv.org/abs/2505.09857, DOI: https://doi.org/10.1016/j.jcp.2026.114697. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09857.ControlPulseAnsatz
public import Papers.arxiv_2505_09857.DiscreteAdjoint

import PaperLib.NumericalAnalysis.Approximation.BSplineSmoothness
import PaperLib.NumericalAnalysis.Approximation.BSplineSupport
import TauCeti.Topology.Instances.Matrix

/-!
# High-Order Hermite Optimization: End-to-End Discrete Adjoint and Quantum Control Benchmarks

Full-trajectory parameter-count-independent discrete adjoint gradient accumulation for Hermite
Runge–Kutta integration of linearly parameterized control-pulse Hamiltonians, composite quantum
gate-design objectives combining generalized infidelity with stagewise guard-subspace penalties,
unconditional two-parameter Rabi Hadamard gradient verification, and 288-parameter B-spline
carrier-wave optimal control on the 160-level tripartite CNOT3 model.

## Main declarations
* `efficientTrajectoryGradTable`, `efficientTrajectoryGrad`, `hermiteGateForwardRollout`,
  `hasDerivAt_hohoStateCost_eq_efficientTrajectoryGrad`,
  `hasDerivAt_hohoGateCost_eq_sum_efficientTrajectoryGrad`,
  `hasDerivAt_hohoStateCostWithin_eq_efficientTrajectoryGrad`,
  `hasDerivAt_hohoGateCostWithin_eq_sum_efficientTrajectoryGrad`, `trajectoryGradMatvecCount`.
* `quantumGateStageObjective`, `quantumGateStageGrad`, `hohoQuantumGateTable`,
  `hohoQuantumGateTableWithin`, `hasFDerivAt_quantumGateStageObjective`,
  `hasDerivAt_hohoQuantumGateObjective`, `hasDerivAt_hohoQuantumGateObjectiveWithin`.
* `rabiRealCtrlMatrix`, `rabiConstPulseBasis`, `rabiBenchmarkTheta`,
  `hasDerivAt_rabiGateInfidelity`, `rabi_hadamard_benchmark_gradient_verification`.
* `cnot3RealDriftMatrix`, `cnot3RealCtrlMatrix`, `cnot3CarrierFreq`, `cnot3ParamEquiv`,
  `cnot3BSplineBasis`, `cnot3BSplineBasis_ne_zero`, `contDiffOn_cnot3BSplineBasis`,
  `iteratedDerivWithin_controlPulseAnsatz_cnot3`, `exists_pos_ball_isUnit_cnot3_hermiteLeftOp`,
  `exists_pos_ball_isUnit_cnot3_hermiteLeftOpWithin`, `exists_cnot3_bspline288_hoho_witness`,
  `exists_cnot3_bspline270_hoho_witness`.

## Source correspondence
Corresponds to Sections 2.3, 3.4, 4.1.2, and 4.2 of `arXiv:2505.09857` (`revised_manuscript.tex`):
* Algorithm 2, Theorem 2, Remark 3, Algorithm 3: `efficientTrajectoryGradTable`,
  `efficientTrajectoryGrad`, `gradientAccumulation_eq_efficientTrajectoryGrad`,
  `hasDerivAt_hohoStateCost_eq_efficientTrajectoryGrad`,
  `hasDerivAt_hohoGateCost_eq_sum_efficientTrajectoryGrad`,
  `hasDerivAt_hohoStateCostWithin_eq_efficientTrajectoryGrad`,
  `hasDerivAt_hohoGateCostWithin_eq_sum_efficientTrajectoryGrad`, `channelBasisPairingMatvecCount`,
  `trajectoryGradMatvecCount_eq`.
* Eqs. (8)–(9), Remark 2 (lines 652–654): `quantumGateStageObjective`, `quantumGateStageGrad`,
  `hasFDerivAt_quantumGateStageObjective`, `hohoQuantumGateTable`, `hohoQuantumGateTableWithin`,
  `hasDerivAt_hohoQuantumGateObjective`, `hasDerivAt_hohoQuantumGateObjectiveWithin`.
* Section 4.1, Table 4: `rabiRealCtrlMatrix`, `rabiConstPulseBasis`, `controlPulseAnsatz_rabi`,
  `isUnit_one_sub_hermiteLeftOp_rabi`, `sum_sq_hermiteForwardRollout_rabi`,
  `hasDerivAt_rabiGateInfidelity`, `rabi_hadamard_benchmark_gradient_verification`.
* Section 4.2, Eq. (38), Table 6a: `cnot3RealDriftMatrix`, `cnot3RealCtrlMatrix`,
  `controlPulseAnsatz_cnot3_eq_realSchrodingerMatrix`, `cnot3CarrierFreq`, `cnot3ParamEquiv`,
  `cnot3BSplineBasis`, `linearControlPulse_cnot3BSplineBasis_eq_sum_bsplineCarrierPulse`,
  `linearControlPulse_cnot3BSplineBasis_false_eq`, `linearControlPulse_cnot3BSplineBasis_true_eq`,
  `linearControlPulse_cnot3BSplineBasis_complex_eq`, `cnot3BSplineBasis_ne_zero`,
  `contDiffOn_cnot3BSplineBasis`, `iteratedDerivWithin_controlPulseAnsatz_cnot3`,
  `iteratedDerivWithin_one_cnot3BSplineBasis_zero_eq`, `exists_cnot3_bspline288_hoho_witness`,
  `exists_cnot3_bspline270_hoho_witness`.
-/

public section
noncomputable section

open scoped ComplexOrder Matrix Nat

namespace Papers.arxiv_2505_09857

/-! ### 1. Full-Trajectory Parameter-Independent Gradient Accumulation and Complexity -/
section TrajectoryGradientAccumulation
section TableDefs
variable {α M : Type*} [Fintype α] [DecidableEq α] (p q N_T : ℕ) (Δt : ℝ)
  (A_grid : Fin (N_T + 1) → ℕ → Matrix α α ℝ) (A_ctrl : M → Matrix α α ℝ)
  (w : Fin (N_T + 1) → (α → ℝ)) (lam : Fin N_T → (α → ℝ))
/-- Parameter-independent trajectory gradient coefficient table over `N_T` timesteps. -/
def efficientTrajectoryGradTable (n : Fin N_T) : (M → ℕ → ℝ) × (M → ℕ → ℝ) :=
  efficientStepGradCoeff p q Δt (A_grid n.castSucc) (A_grid n.succ) A_ctrl
    (w n.castSucc) (w n.succ) (lam n)
/-- Definitional expansion of `efficientTrajectoryGradTable`. -/
theorem efficientTrajectoryGradTable_def : efficientTrajectoryGradTable p q N_T Δt A_grid A_ctrl w
    lam = fun n ↦ efficientStepGradCoeff p q Δt (A_grid n.castSucc) (A_grid n.succ) A_ctrl
      (w n.castSucc) (w n.succ) (lam n) := by rfl
@[simp, grind =] theorem efficientTrajectoryGradTable_apply (n : Fin N_T) :
    efficientTrajectoryGradTable p q N_T Δt A_grid A_ctrl w lam n =
      efficientStepGradCoeff p q Δt (A_grid n.castSucc) (A_grid n.succ) A_ctrl
        (w n.castSucc) (w n.succ) (lam n) := by rfl
end TableDefs
section ContractionDefs
variable {M : Type*} [Fintype M] (p q : ℕ)
/-- Scalar contraction of a precomputed trajectory table against pulse-derivative jets `dϕ_grid`. -/
def efficientTrajectoryGrad (N_T : ℕ) (table : Fin N_T → (M → ℕ → ℝ) × (M → ℕ → ℝ))
    (dϕ_grid : Fin (N_T + 1) → M → ℕ → ℝ) : ℝ :=
  ∑ n : Fin N_T, ((∑ m : M, ∑ r ∈ Finset.range p, dϕ_grid n.castSucc m r * (table n).1 m r) +
    (∑ m : M, ∑ r ∈ Finset.range q, dϕ_grid n.succ m r * (table n).2 m r))
/-- Definitional expansion of `efficientTrajectoryGrad`. -/
theorem efficientTrajectoryGrad_def (N_T : ℕ) (table : Fin N_T → (M → ℕ → ℝ) × (M → ℕ → ℝ))
    (dϕ_grid : Fin (N_T + 1) → M → ℕ → ℝ) :
    efficientTrajectoryGrad p q N_T table dϕ_grid =
      ∑ n : Fin N_T, ((∑ m : M, ∑ r ∈ Finset.range p, dϕ_grid n.castSucc m r * (table n).1 m r) +
        (∑ m : M, ∑ r ∈ Finset.range q, dϕ_grid n.succ m r * (table n).2 m r)) := by rfl
@[simp, grind =] theorem efficientTrajectoryGrad_zero_steps
    (table : Fin 0 → (M → ℕ → ℝ) × (M → ℕ → ℝ)) (dϕ_grid : Fin 1 → M → ℕ → ℝ) :
    efficientTrajectoryGrad p q 0 table dϕ_grid = 0 := by simp [efficientTrajectoryGrad_def]
@[simp, grind =] theorem efficientTrajectoryGrad_zero_jet (N_T : ℕ)
    (table : Fin N_T → (M → ℕ → ℝ) × (M → ℕ → ℝ)) :
    efficientTrajectoryGrad p q N_T table 0 = 0 := by simp [efficientTrajectoryGrad_def]
end ContractionDefs
/-- Exact reduction of `gradientAccumulation` to `efficientTrajectoryGrad` on
`efficientTrajectoryGradTable`. -/
theorem gradientAccumulation_eq_efficientTrajectoryGrad {α M : Type*} [Fintype α] [DecidableEq α]
    [Fintype M] (p q N_T : ℕ) (Δt : ℝ) (A_grid : Fin (N_T + 1) → ℕ → Matrix α α ℝ)
    (A_ctrl : M → Matrix α α ℝ) (dϕ_grid : Fin (N_T + 1) → M → ℕ → ℝ)
    (w : Fin (N_T + 1) → (α → ℝ)) (lam : Fin N_T → (α → ℝ)) :
    gradientAccumulation N_T
      (fun n ↦ hermiteLeftOpParamDeriv p q Δt (A_grid n.succ)
        (fun r ↦ ∑ m : M, dϕ_grid n.succ m r • A_ctrl m))
      (fun n ↦ hermiteRightOpParamDeriv p q Δt (A_grid n.castSucc)
        (fun r ↦ ∑ m : M, dϕ_grid n.castSucc m r • A_ctrl m)) w lam =
      efficientTrajectoryGrad p q N_T
        (efficientTrajectoryGradTable p q N_T Δt A_grid A_ctrl w lam) dϕ_grid := by
  rw [gradientAccumulation_def, ← Finset.sum_neg_distrib, efficientTrajectoryGrad_def]
  exact Finset.sum_congr rfl fun n _ ↦ by
    simpa only [efficientTrajectoryGradTable_apply] using
      neg_add_hermiteOpParamDeriv_eq_efficientStepGradCoeff p q Δt (A_grid n.castSucc)
        (A_grid n.succ) A_ctrl (dϕ_grid n.castSucc) (dϕ_grid n.succ) (w n.castSucc) (w n.succ)
        (lam n)
section AnsatzRolloutTheorems
variable {α M P : Type*} [Fintype α] [DecidableEq α] [Fintype M] [Fintype P] [DecidableEq P]
private lemma hasDerivAt_hermiteLeftOp_ansatz (p q : ℕ) (Δt t : ℝ) (A_d : Matrix α α ℝ)
    (A_ctrl : M → Matrix α α ℝ) (ϕ : M → P → ℝ → ℝ) (θ : P → ℝ) (k : P) :
    HasDerivAt
      (fun s ↦ hermiteLeftOp p q Δt (controlPulseAnsatzJet A_d A_ctrl ϕ t (Function.update θ k s)))
      (hermiteLeftOpParamDeriv p q Δt (controlPulseAnsatzJet A_d A_ctrl ϕ t θ)
        (fun r ↦ ∑ ch : M, iteratedDeriv r (ϕ ch k) t • A_ctrl ch)) (θ k) := by
  simpa only [Function.update_eq_self k θ] using hasDerivAt_hermiteLeftOp p q Δt
    (A_fam := fun s ↦ controlPulseAnsatzJet A_d A_ctrl ϕ t (Function.update θ k s))
    fun r _ ↦ hasDerivAt_param_controlPulseAnsatzJet A_d A_ctrl ϕ t θ k r
private lemma hasDerivAt_hermiteRightOp_ansatz (p q : ℕ) (Δt t : ℝ) (A_d : Matrix α α ℝ)
    (A_ctrl : M → Matrix α α ℝ) (ϕ : M → P → ℝ → ℝ) (θ : P → ℝ) (k : P) :
    HasDerivAt
      (fun s ↦ hermiteRightOp p q Δt (controlPulseAnsatzJet A_d A_ctrl ϕ t (Function.update θ k s)))
      (hermiteRightOpParamDeriv p q Δt (controlPulseAnsatzJet A_d A_ctrl ϕ t θ)
        (fun r ↦ ∑ ch : M, iteratedDeriv r (ϕ ch k) t • A_ctrl ch)) (θ k) := by
  simpa only [Function.update_eq_self k θ] using hasDerivAt_hermiteRightOp p q Δt
    (A_fam := fun s ↦ controlPulseAnsatzJet A_d A_ctrl ϕ t (Function.update θ k s))
    fun r _ ↦ hasDerivAt_param_controlPulseAnsatzJet A_d A_ctrl ϕ t θ k r
/-- Single-state full HOHO discrete adjoint and `|P|`-independent gradient theorem. -/
theorem hasDerivAt_hohoStateCost_eq_efficientTrajectoryGrad (p q N_T : ℕ) (Δt : ℝ)
    {j : Fin (N_T + 1) → (α → ℝ) → ℝ} (A_d : Matrix α α ℝ) (A_ctrl : M → Matrix α α ℝ)
    (ϕ : M → P → ℝ → ℝ) (θ : P → ℝ) (w₀ : α → ℝ) {grad_j : Fin (N_T + 1) → (α → ℝ)}
    (hL_unit : ∀ n : Fin N_T, IsUnit (1 - hermiteLeftOp p q Δt
      (controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt n.succ.val) θ)))
    (hj : ∀ m : Fin (N_T + 1), HasFDerivAt (j m) (dotProductCLM (grad_j m))
      (hermiteForwardRollout p q N_T Δt
        (fun l ↦ controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt l.val) θ) w₀ m)) (k : P) :
    let A_grid := fun m : Fin (N_T + 1) ↦
      controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt m.val) θ
    let table := efficientTrajectoryGradTable p q N_T Δt A_grid A_ctrl
      (hermiteForwardRollout p q N_T Δt A_grid w₀) (hermiteAdjointRollout p q N_T Δt A_grid grad_j)
    HasDerivAt
      (fun s : ℝ ↦ discreteCost N_T j (hermiteForwardRollout p q N_T Δt
        (fun m ↦ controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt m.val)
          (Function.update θ k s)) w₀))
      (efficientTrajectoryGrad p q N_T table
        (fun m ch r ↦ iteratedDeriv r (ϕ ch k) (uniformGrid Δt m.val))) (θ k) := by
  dsimp only; have hupd : Function.update θ k (θ k) = θ := Function.update_eq_self k θ
  have hroll := hasDerivAt_hermiteRolloutCost_eq_gradientAccumulation p q N_T Δt
    (A_deriv := fun m s ↦ controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt m.val)
      (Function.update θ k s)) w₀ (by simpa only [hupd] using hL_unit)
    (fun _ ↦ hasDerivAt_hermiteLeftOp_ansatz p q Δt _ A_d A_ctrl ϕ θ k)
    (fun _ ↦ hasDerivAt_hermiteRightOp_ansatz p q Δt _ A_d A_ctrl ϕ θ k)
    (by simpa only [hupd] using hj)
  simp only [hupd] at hroll
  exact hroll.congr_deriv (gradientAccumulation_eq_efficientTrajectoryGrad p q N_T Δt
    (fun m ↦ controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt m.val) θ) A_ctrl
    (fun m ch r ↦ iteratedDeriv r (ϕ ch k) (uniformGrid Δt m.val)) _ _)
/-- Multi-column gate full HOHO discrete adjoint and `|P|`-independent gradient theorem summing
`efficientTrajectoryGrad` across `c : κ` for `gateForwardRollout` and `gateAdjointRollout`. -/
theorem hasDerivAt_hohoGateCost_eq_sum_efficientTrajectoryGrad {κ : Type*} [Fintype κ]
    (p q N_T : ℕ) (Δt : ℝ) {J : Fin (N_T + 1) → (κ → (α → ℝ)) → ℝ} (A_d : Matrix α α ℝ)
    (A_ctrl : M → Matrix α α ℝ) (ϕ : M → P → ℝ → ℝ) (θ : P → ℝ) (W₀ : κ → (α → ℝ))
    {grad_J : Fin (N_T + 1) → κ → (α → ℝ)}
    (hL_unit : ∀ n : Fin N_T, IsUnit (1 - hermiteLeftOp p q Δt
      (controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt n.succ.val) θ)))
    (hJ : ∀ m : Fin (N_T + 1), HasFDerivAt (J m) (colDotProductCLM (grad_J m))
      (gateForwardRollout N_T
        (fun n ↦ hermiteLeftOp p q Δt
          (controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt n.succ.val) θ))
        (fun n ↦ hermiteRightOp p q Δt
          (controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt n.castSucc.val) θ)) W₀ m)) (k : P) :
    let A_grid := fun m : Fin (N_T + 1) ↦
      controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt m.val) θ
    let L_θ := fun n : Fin N_T ↦ hermiteLeftOp p q Δt (A_grid n.succ)
    let R_θ := fun n : Fin N_T ↦ hermiteRightOp p q Δt (A_grid n.castSucc)
    let W := gateForwardRollout N_T L_θ R_θ W₀
    let Lam := gateAdjointRollout N_T L_θ R_θ grad_J
    let table := fun c : κ ↦
      efficientTrajectoryGradTable p q N_T Δt A_grid A_ctrl (fun m ↦ W m c) (fun n ↦ Lam n c)
    HasDerivAt
      (fun s : ℝ ↦ gateDiscreteCost N_T J (gateForwardRollout N_T
        (fun n ↦ hermiteLeftOp p q Δt
          (controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt n.succ.val) (Function.update θ k s)))
        (fun n ↦ hermiteRightOp p q Δt
          (controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt n.castSucc.val)
            (Function.update θ k s))) W₀))
      (∑ c : κ, efficientTrajectoryGrad p q N_T (table c)
        (fun m ch r ↦ iteratedDeriv r (ϕ ch k) (uniformGrid Δt m.val))) (θ k) := by
  dsimp only; have hupd : Function.update θ k (θ k) = θ := Function.update_eq_self k θ
  have hgate := hasDerivAt_gateRolloutCost_eq_sum_gradientAccumulation N_T
    (L := fun n s ↦ hermiteLeftOp p q Δt
      (controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt n.succ.val) (Function.update θ k s)))
    (R := fun n s ↦ hermiteRightOp p q Δt
      (controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt n.castSucc.val) (Function.update θ k s)))
    W₀ (by simpa only [hupd] using hL_unit)
    (fun _ ↦ hasDerivAt_hermiteLeftOp_ansatz p q Δt _ A_d A_ctrl ϕ θ k)
    (fun _ ↦ hasDerivAt_hermiteRightOp_ansatz p q Δt _ A_d A_ctrl ϕ θ k)
    (by simpa only [hupd] using hJ)
  simp only [hupd] at hgate
  exact hgate.congr_deriv (Finset.sum_congr rfl fun c _ ↦
    gradientAccumulation_eq_efficientTrajectoryGrad p q N_T Δt
      (fun m ↦ controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt m.val) θ) A_ctrl
      (fun m ch r ↦ iteratedDeriv r (ϕ ch k) (uniformGrid Δt m.val)) _ _)
private lemma hasDerivAt_hermiteOpWithin_ansatz (I : Set ℝ) (p q : ℕ) (Δt t : ℝ)
    (A_d : Matrix α α ℝ) (A_ctrl : M → Matrix α α ℝ) (ϕ : M → P → ℝ → ℝ) (θ : P → ℝ)
    (k : P) :
    HasDerivAt
      (fun s ↦ hermiteLeftOp p q Δt
        (controlPulseAnsatzJetWithin I A_d A_ctrl ϕ t (Function.update θ k s)))
      (hermiteLeftOpParamDeriv p q Δt (controlPulseAnsatzJetWithin I A_d A_ctrl ϕ t θ)
        (fun r ↦ ∑ ch : M, iteratedDerivWithin r (ϕ ch k) I t • A_ctrl ch)) (θ k) ∧
    HasDerivAt
      (fun s ↦ hermiteRightOp p q Δt
        (controlPulseAnsatzJetWithin I A_d A_ctrl ϕ t (Function.update θ k s)))
      (hermiteRightOpParamDeriv p q Δt (controlPulseAnsatzJetWithin I A_d A_ctrl ϕ t θ)
        (fun r ↦ ∑ ch : M, iteratedDerivWithin r (ϕ ch k) I t • A_ctrl ch)) (θ k) := by
  let A_fam : ℝ → ℕ → Matrix α α ℝ :=
    fun s ↦ controlPulseAnsatzJetWithin I A_d A_ctrl ϕ t (Function.update θ k s)
  exact ⟨by simpa only [A_fam, Function.update_eq_self k θ] using
      hasDerivAt_hermiteLeftOp p q Δt (A_fam := A_fam) fun r _ ↦
        hasDerivAt_param_controlPulseAnsatzJetWithin I A_d A_ctrl ϕ t θ k r,
    by simpa only [A_fam, Function.update_eq_self k θ] using
      hasDerivAt_hermiteRightOp p q Δt (A_fam := A_fam) fun r _ ↦
        hasDerivAt_param_controlPulseAnsatzJetWithin I A_d A_ctrl ϕ t θ k r⟩
/-- Single-state full HOHO discrete adjoint theorem using domain-restricted jets on `I`. -/
theorem hasDerivAt_hohoStateCostWithin_eq_efficientTrajectoryGrad (I : Set ℝ) (p q N_T : ℕ)
    (Δt : ℝ) {j : Fin (N_T + 1) → (α → ℝ) → ℝ} (A_d : Matrix α α ℝ)
    (A_ctrl : M → Matrix α α ℝ) (ϕ : M → P → ℝ → ℝ) (θ : P → ℝ) (w₀ : α → ℝ)
    {grad_j : Fin (N_T + 1) → (α → ℝ)}
    (hL_unit : ∀ n : Fin N_T, IsUnit (1 - hermiteLeftOp p q Δt
      (controlPulseAnsatzJetWithin I A_d A_ctrl ϕ (uniformGrid Δt n.succ.val) θ)))
    (hj : ∀ m : Fin (N_T + 1), HasFDerivAt (j m) (dotProductCLM (grad_j m))
      (hermiteForwardRollout p q N_T Δt
        (fun l ↦ controlPulseAnsatzJetWithin I A_d A_ctrl ϕ (uniformGrid Δt l.val) θ) w₀ m))
    (k : P) :
    let A_grid := fun m : Fin (N_T + 1) ↦
      controlPulseAnsatzJetWithin I A_d A_ctrl ϕ (uniformGrid Δt m.val) θ
    let table := efficientTrajectoryGradTable p q N_T Δt A_grid A_ctrl
      (hermiteForwardRollout p q N_T Δt A_grid w₀)
      (hermiteAdjointRollout p q N_T Δt A_grid grad_j)
    HasDerivAt
      (fun s : ℝ ↦ discreteCost N_T j (hermiteForwardRollout p q N_T Δt
        (fun m ↦ controlPulseAnsatzJetWithin I A_d A_ctrl ϕ (uniformGrid Δt m.val)
          (Function.update θ k s)) w₀))
      (efficientTrajectoryGrad p q N_T table
        (fun m ch r ↦ iteratedDerivWithin r (ϕ ch k) I (uniformGrid Δt m.val))) (θ k) := by
  dsimp only; have hupd : Function.update θ k (θ k) = θ := Function.update_eq_self k θ
  have hroll := hasDerivAt_hermiteRolloutCost_eq_gradientAccumulation p q N_T Δt
    (A_deriv := fun m s ↦ controlPulseAnsatzJetWithin I A_d A_ctrl ϕ (uniformGrid Δt m.val)
      (Function.update θ k s)) w₀ (by simpa only [hupd] using hL_unit)
    (fun _ ↦ (hasDerivAt_hermiteOpWithin_ansatz I p q Δt _ A_d A_ctrl ϕ θ k).1)
    (fun _ ↦ (hasDerivAt_hermiteOpWithin_ansatz I p q Δt _ A_d A_ctrl ϕ θ k).2)
    (by simpa only [hupd] using hj)
  simp only [hupd] at hroll
  exact hroll.congr_deriv (gradientAccumulation_eq_efficientTrajectoryGrad p q N_T Δt
    (fun m ↦ controlPulseAnsatzJetWithin I A_d A_ctrl ϕ (uniformGrid Δt m.val) θ) A_ctrl
    (fun m ch r ↦ iteratedDerivWithin r (ϕ ch k) I (uniformGrid Δt m.val)) _ _)
/-- Multi-column gate full HOHO discrete adjoint theorem using domain-restricted jets on `I`. -/
theorem hasDerivAt_hohoGateCostWithin_eq_sum_efficientTrajectoryGrad {κ : Type*} [Fintype κ]
    (I : Set ℝ) (p q N_T : ℕ) (Δt : ℝ) {J : Fin (N_T + 1) → (κ → (α → ℝ)) → ℝ}
    (A_d : Matrix α α ℝ) (A_ctrl : M → Matrix α α ℝ) (ϕ : M → P → ℝ → ℝ) (θ : P → ℝ)
    (W₀ : κ → (α → ℝ)) {grad_J : Fin (N_T + 1) → κ → (α → ℝ)}
    (hL_unit : ∀ n : Fin N_T, IsUnit (1 - hermiteLeftOp p q Δt
      (controlPulseAnsatzJetWithin I A_d A_ctrl ϕ (uniformGrid Δt n.succ.val) θ)))
    (hJ : ∀ m : Fin (N_T + 1), HasFDerivAt (J m) (colDotProductCLM (grad_J m))
      (gateForwardRollout N_T
        (fun n ↦ hermiteLeftOp p q Δt
          (controlPulseAnsatzJetWithin I A_d A_ctrl ϕ (uniformGrid Δt n.succ.val) θ))
        (fun n ↦ hermiteRightOp p q Δt
          (controlPulseAnsatzJetWithin I A_d A_ctrl ϕ (uniformGrid Δt n.castSucc.val) θ))
        W₀ m)) (k : P) :
    let A_grid := fun m : Fin (N_T + 1) ↦
      controlPulseAnsatzJetWithin I A_d A_ctrl ϕ (uniformGrid Δt m.val) θ
    let L_θ := fun n : Fin N_T ↦ hermiteLeftOp p q Δt (A_grid n.succ)
    let R_θ := fun n : Fin N_T ↦ hermiteRightOp p q Δt (A_grid n.castSucc)
    let W := gateForwardRollout N_T L_θ R_θ W₀
    let Lam := gateAdjointRollout N_T L_θ R_θ grad_J
    let table := fun c : κ ↦
      efficientTrajectoryGradTable p q N_T Δt A_grid A_ctrl (fun m ↦ W m c) (fun n ↦ Lam n c)
    HasDerivAt
      (fun s : ℝ ↦ gateDiscreteCost N_T J (gateForwardRollout N_T
        (fun n ↦ hermiteLeftOp p q Δt
          (controlPulseAnsatzJetWithin I A_d A_ctrl ϕ (uniformGrid Δt n.succ.val)
            (Function.update θ k s)))
        (fun n ↦ hermiteRightOp p q Δt
          (controlPulseAnsatzJetWithin I A_d A_ctrl ϕ (uniformGrid Δt n.castSucc.val)
            (Function.update θ k s))) W₀))
      (∑ c : κ, efficientTrajectoryGrad p q N_T (table c)
        (fun m ch r ↦ iteratedDerivWithin r (ϕ ch k) I (uniformGrid Δt m.val))) (θ k) := by
  dsimp only; have hupd : Function.update θ k (θ k) = θ := Function.update_eq_self k θ
  have hgate := hasDerivAt_gateRolloutCost_eq_sum_gradientAccumulation N_T
    (L := fun n s ↦ hermiteLeftOp p q Δt
      (controlPulseAnsatzJetWithin I A_d A_ctrl ϕ (uniformGrid Δt n.succ.val)
        (Function.update θ k s)))
    (R := fun n s ↦ hermiteRightOp p q Δt
      (controlPulseAnsatzJetWithin I A_d A_ctrl ϕ (uniformGrid Δt n.castSucc.val)
        (Function.update θ k s)))
    W₀ (by simpa only [hupd] using hL_unit)
    (fun _ ↦ (hasDerivAt_hermiteOpWithin_ansatz I p q Δt _ A_d A_ctrl ϕ θ k).1)
    (fun _ ↦ (hasDerivAt_hermiteOpWithin_ansatz I p q Δt _ A_d A_ctrl ϕ θ k).2)
    (by simpa only [hupd] using hJ)
  simp only [hupd] at hgate
  exact hgate.congr_deriv (Finset.sum_congr rfl fun c _ ↦
    gradientAccumulation_eq_efficientTrajectoryGrad p q N_T Δt
      (fun m ↦ controlPulseAnsatzJetWithin I A_d A_ctrl ϕ (uniformGrid Δt m.val) θ) A_ctrl
      (fun m ch r ↦ iteratedDerivWithin r (ϕ ch k) I (uniformGrid Δt m.val)) _ _)
end AnsatzRolloutTheorems
section GateRolloutWrapper
variable {α κ : Type*} [Fintype α] [DecidableEq α] (p q N_T : ℕ) (Δt : ℝ)
  (A_grid : Fin (N_T + 1) → ℕ → Matrix α α ℝ) (W₀ : κ → (α → ℝ))
/-- Multi-column Hermite `(p, q)` forward gate rollout via `gateForwardRollout`. -/
def hermiteGateForwardRollout : Fin (N_T + 1) → κ → (α → ℝ) :=
  gateForwardRollout N_T (fun n ↦ hermiteLeftOp p q Δt (A_grid n.succ))
    (fun n ↦ hermiteRightOp p q Δt (A_grid n.castSucc)) W₀
/-- Definitional expansion of `hermiteGateForwardRollout`. -/
theorem hermiteGateForwardRollout_def : hermiteGateForwardRollout p q N_T Δt A_grid W₀ =
    gateForwardRollout N_T (fun n ↦ hermiteLeftOp p q Δt (A_grid n.succ))
      (fun n ↦ hermiteRightOp p q Δt (A_grid n.castSucc)) W₀ := by rfl
@[simp, grind =] theorem hermiteGateForwardRollout_apply (m : Fin (N_T + 1)) (c : κ) :
    hermiteGateForwardRollout p q N_T Δt A_grid W₀ m c =
      hermiteForwardRollout p q N_T Δt A_grid (W₀ c) m := by
  rw [hermiteGateForwardRollout_def, gateForwardRollout_def, hermiteForwardRollout_def]
end GateRolloutWrapper
/-- Recursive count of nontrivial `(A_deriv (j - i))ᵀ *ᵥ y` products in `channelBasisPairing`. -/
def channelBasisPairingMatvecCount : ℕ → ℕ
  | 0 => 0
  | j + 1 => (Finset.Icc 1 j).attach.sum fun i ↦ 1 + channelBasisPairingMatvecCount i.1
decreasing_by have := (Finset.mem_Icc.mp i.2).2; omega
@[simp, grind =] theorem channelBasisPairingMatvecCount_zero :
    channelBasisPairingMatvecCount 0 = 0 := by simp [channelBasisPairingMatvecCount]
@[simp, grind =] theorem channelBasisPairingMatvecCount_succ (j : ℕ) :
    channelBasisPairingMatvecCount (j + 1) =
      ∑ i ∈ Finset.Icc 1 j, (1 + channelBasisPairingMatvecCount i) := by
  conv_lhs => rw [channelBasisPairingMatvecCount]
  exact Finset.sum_attach (Finset.Icc 1 j) fun i ↦ 1 + channelBasisPairingMatvecCount i
private lemma Icc_one_succ (n : ℕ) : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
/-- Closed exponential formula `channelBasisPairingMatvecCount (j + 1) = 2 ^ j - 1`. -/
theorem channelBasisPairingMatvecCount_succ_eq (j : ℕ) :
    channelBasisPairingMatvecCount (j + 1) = 2 ^ j - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    rw [channelBasisPairingMatvecCount_succ, Icc_one_succ, Finset.sum_insert (by simp),
      ← channelBasisPairingMatvecCount_succ, ih, pow_succ]; omega
/-- Cumulative recursive matvec count across `1, ..., q`, guarded by `q + 1 ≤ 2 ^ q`. -/
theorem sum_channelBasisPairingMatvecCount_Icc (q : ℕ) :
    q + 1 ≤ 2 ^ q ∧
      ∑ j ∈ Finset.Icc 1 q, channelBasisPairingMatvecCount j = 2 ^ q - (q + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    obtain ⟨hle, hsum⟩ := ih; have hpow : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    refine ⟨by rw [pow_succ]; omega, ?_⟩
    rw [Icc_one_succ, Finset.sum_insert (by simp), channelBasisPairingMatvecCount_succ_eq, hsum,
      pow_succ]; omega
/-- Total matvec count for `efficientTrajectoryGradTable` across `N_T` steps with `numCtrl = |M|`
channels, depending solely on `(p, q, numCtrl, N_T)` and independent of `|P|`. -/
def trajectoryGradMatvecCount (p q numCtrl N_T : ℕ) : ℕ :=
  N_T * (numCtrl * (p + q) + (∑ j ∈ Finset.Icc 1 p, channelBasisPairingMatvecCount j) +
    (∑ j ∈ Finset.Icc 1 q, channelBasisPairingMatvecCount j))
/-- Definitional expansion of `trajectoryGradMatvecCount`. -/
theorem trajectoryGradMatvecCount_def (p q numCtrl N_T : ℕ) :
    trajectoryGradMatvecCount p q numCtrl N_T =
      N_T * (numCtrl * (p + q) + (∑ j ∈ Finset.Icc 1 p, channelBasisPairingMatvecCount j) +
        (∑ j ∈ Finset.Icc 1 q, channelBasisPairingMatvecCount j)) := by rfl
/-- Closed-form evaluation of `trajectoryGradMatvecCount` in terms of `(p, q, numCtrl, N_T)`. -/
theorem trajectoryGradMatvecCount_eq (p q numCtrl N_T : ℕ) :
    trajectoryGradMatvecCount p q numCtrl N_T =
      N_T * (numCtrl * (p + q) + (2 ^ p - (p + 1)) + (2 ^ q - (q + 1))) := by
  rw [trajectoryGradMatvecCount_def, (sum_channelBasisPairingMatvecCount_Icc p).2,
    (sum_channelBasisPairingMatvecCount_Icc q).2]
end TrajectoryGradientAccumulation

/-! ### 2. Composite Quantum Gate-Design Objective and Exact HOHO Gradients -/
section QuantumGateObjective
section StageObjectiveDefs
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
/-- Stagewise discrete quantum gate-design objective combining terminal `generalizedInfidelity` at
`m.val = N_T` with stagewise guard-subspace leakage weighted by `guardWeight m`. -/
def quantumGateStageObjective (N_T : ℕ) (U_target : Matrix ι κ ℂ) (W_guard : Matrix ι ι ℂ)
    (guardWeight : Fin (N_T + 1) → ℝ) (m : Fin (N_T + 1)) (V : κ → (ι ⊕ ι → ℝ)) : ℝ :=
  (if m.val = N_T then generalizedInfidelity (realColsToComplexMatrix ι κ V) U_target else 0) +
    guardWeight m *
      (frobInner (realColsToComplexMatrix ι κ V) (W_guard * realColsToComplexMatrix ι κ V)).re
/-- Definitional expansion of `quantumGateStageObjective`. -/
theorem quantumGateStageObjective_def (N_T : ℕ) (U_target : Matrix ι κ ℂ) (W_guard : Matrix ι ι ℂ)
    (guardWeight : Fin (N_T + 1) → ℝ) (m : Fin (N_T + 1)) (V : κ → (ι ⊕ ι → ℝ)) :
    quantumGateStageObjective N_T U_target W_guard guardWeight m V =
      (if m.val = N_T then generalizedInfidelity (realColsToComplexMatrix ι κ V) U_target else 0) +
        guardWeight m * (frobInner (realColsToComplexMatrix ι κ V)
          (W_guard * realColsToComplexMatrix ι κ V)).re := by rfl
@[simp, grind =] theorem quantumGateStageObjective_last (N_T : ℕ) (U_target : Matrix ι κ ℂ)
    (W_guard : Matrix ι ι ℂ) (guardWeight : Fin (N_T + 1) → ℝ) (V : κ → (ι ⊕ ι → ℝ)) :
    quantumGateStageObjective N_T U_target W_guard guardWeight (Fin.last N_T) V =
      generalizedInfidelity (realColsToComplexMatrix ι κ V) U_target +
        guardWeight (Fin.last N_T) * (frobInner (realColsToComplexMatrix ι κ V)
          (W_guard * realColsToComplexMatrix ι κ V)).re := by simp [quantumGateStageObjective_def]
/-- When `guardWeight = 0`, `gateDiscreteCost` recovers pure terminal `generalizedInfidelity`. -/
@[simp, grind =] theorem gateDiscreteCost_quantumGateStageObjective_zero_guard (N_T : ℕ)
    (U_target : Matrix ι κ ℂ) (W_guard : Matrix ι ι ℂ) (W : Fin (N_T + 1) → κ → (ι ⊕ ι → ℝ)) :
    gateDiscreteCost N_T (quantumGateStageObjective N_T U_target W_guard 0) W =
      generalizedInfidelity (realColsToComplexMatrix ι κ (W (Fin.last N_T))) U_target := by
  rw [gateDiscreteCost_def, Finset.sum_eq_single (Fin.last N_T)]
  · simp [quantumGateStageObjective_def]
  · intro m _ hm
    have hval : m.val ≠ N_T := fun h ↦ hm (Fin.ext (by simpa using h))
    simp [quantumGateStageObjective_def, hval]
  · intro habs; exact False.elim (habs (Finset.mem_univ _))
/-- Nonnegativity of `quantumGateStageObjective` for isometric `U_target` and PSD `W_guard`. -/
theorem quantumGateStageObjective_nonneg [DecidableEq κ] {N_T : ℕ} {U_target : Matrix ι κ ℂ}
    (hUt : U_targetᴴ * U_target = 1) {W_guard : Matrix ι ι ℂ} (hWg : W_guard.PosSemidef)
    {guardWeight : Fin (N_T + 1) → ℝ} {m : Fin (N_T + 1)} (hw : 0 ≤ guardWeight m)
    (V : κ → (ι ⊕ ι → ℝ)) : 0 ≤ quantumGateStageObjective N_T U_target W_guard guardWeight m V := by
  rw [quantumGateStageObjective_def]
  refine add_nonneg ?_ (mul_nonneg hw (re_frobInner_mul_nonneg hWg _))
  split_ifs; · exact generalizedInfidelity_nonneg hUt _
  · exact le_rfl
/-- Stagewise column gradient of `quantumGateStageObjective`. -/
def quantumGateStageGrad (N_T : ℕ) (U_target : Matrix ι κ ℂ) (W_guard : Matrix ι ι ℂ)
    (guardWeight : Fin (N_T + 1) → ℝ) (m : Fin (N_T + 1)) (V : κ → (ι ⊕ ι → ℝ)) :
    κ → (ι ⊕ ι → ℝ) :=
  (if m.val = N_T then generalizedInfidelityGrad U_target V else 0) +
    guardWeight m • guardStageGrad W_guard V
/-- Definitional expansion of `quantumGateStageGrad`. -/
theorem quantumGateStageGrad_def (N_T : ℕ) (U_target : Matrix ι κ ℂ) (W_guard : Matrix ι ι ℂ)
    (guardWeight : Fin (N_T + 1) → ℝ) (m : Fin (N_T + 1)) (V : κ → (ι ⊕ ι → ℝ)) :
    quantumGateStageGrad N_T U_target W_guard guardWeight m V =
      (if m.val = N_T then generalizedInfidelityGrad U_target V else 0) +
        guardWeight m • guardStageGrad W_guard V := by rfl
/-- Interior column decoupling of `quantumGateStageGrad` for `m.val < N_T`. -/
theorem quantumGateStageGrad_of_lt {N_T : ℕ} (U_target : Matrix ι κ ℂ) (W_guard : Matrix ι ι ℂ)
    (guardWeight : Fin (N_T + 1) → ℝ) {m : Fin (N_T + 1)} (hm : m.val < N_T)
    (V : κ → (ι ⊕ ι → ℝ)) (c : κ) :
    quantumGateStageGrad N_T U_target W_guard guardWeight m V c =
      guardWeight m • guardStageSingleGrad W_guard (V c) := by
  rw [quantumGateStageGrad_def, ite_eq_right (Nat.ne_of_lt hm), zero_add, Pi.smul_apply,
    guardStageGrad_def]
private lemma colDotProductCLM_zero_grad :
    colDotProductCLM (0 : κ → (ι ⊕ ι → ℝ)) = 0 := by ext V; simp
private lemma colDotProductCLM_add_smul (G₁ G₂ : κ → (ι ⊕ ι → ℝ)) (r : ℝ) :
    colDotProductCLM (G₁ + r • G₂) = colDotProductCLM G₁ + r • colDotProductCLM G₂ := by
  ext V
  change colDotProductCLM (G₁ + r • G₂) V = colDotProductCLM G₁ V + r * colDotProductCLM G₂ V
  simp only [colDotProductCLM_apply, Pi.add_apply, Pi.smul_apply, dotProduct_add, dotProduct_smul,
    smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
/-- Exact Fréchet derivative of `quantumGateStageObjective` at `V : κ → (ι ⊕ ι → ℝ)`. -/
theorem hasFDerivAt_quantumGateStageObjective (N_T : ℕ) (U_target : Matrix ι κ ℂ)
    (W_guard : Matrix ι ι ℂ) (guardWeight : Fin (N_T + 1) → ℝ) (m : Fin (N_T + 1))
    (V : κ → (ι ⊕ ι → ℝ)) :
    HasFDerivAt (quantumGateStageObjective N_T U_target W_guard guardWeight m)
      (colDotProductCLM (quantumGateStageGrad N_T U_target W_guard guardWeight m V)) V := by
  have hterm : HasFDerivAt
      (fun U : κ → (ι ⊕ ι → ℝ) ↦
        if m.val = N_T then generalizedInfidelity (realColsToComplexMatrix ι κ U) U_target else 0)
      (colDotProductCLM (if m.val = N_T then generalizedInfidelityGrad U_target V else 0)) V := by
    by_cases hm : m.val = N_T
    · simpa only [hm, ↓reduceIte] using hasFDerivAt_generalizedInfidelity_realCols U_target V
    · simpa only [hm, ↓reduceIte, colDotProductCLM_zero_grad] using hasFDerivAt_const (0 : ℝ) V
  have hsum := hterm.add ((hasFDerivAt_guardStage_realCols W_guard V).const_smul (guardWeight m))
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ ?_)).congr_fderiv ?_
  · simp [quantumGateStageObjective_def]
  · rw [quantumGateStageGrad_def, colDotProductCLM_add_smul]
end StageObjectiveDefs
section GateHOHO
variable {ι κ M P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype M] [Fintype P]
  (p q N_T : ℕ) (Δt : ℝ) (U_target : Matrix ι κ ℂ) (W_guard : Matrix ι ι ℂ)
  (guardWeight : Fin (N_T + 1) → ℝ) (A_d : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
  (A_ctrl : M → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (ϕ : M → P → ℝ → ℝ) (θ : P → ℝ)
  (W₀ : κ → (ι ⊕ ι → ℝ))
/-- Column `|P|`-independent trajectory gradient table for `quantumGateStageObjective` at `θ`. -/
def hohoQuantumGateTable (c : κ) : Fin N_T → (M → ℕ → ℝ) × (M → ℕ → ℝ) :=
  let A_grid := fun m : Fin (N_T + 1) ↦ controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt m.val) θ
  let W := hermiteGateForwardRollout p q N_T Δt A_grid W₀
  let Lam := gateAdjointRollout N_T (fun n ↦ hermiteLeftOp p q Δt (A_grid n.succ))
    (fun n ↦ hermiteRightOp p q Δt (A_grid n.castSucc))
    (fun m ↦ quantumGateStageGrad N_T U_target W_guard guardWeight m (W m))
  efficientTrajectoryGradTable p q N_T Δt A_grid A_ctrl (fun m ↦ W m c) (fun n ↦ Lam n c)
/-- Definitional expansion of `hohoQuantumGateTable`. -/
theorem hohoQuantumGateTable_def (c : κ) :
    hohoQuantumGateTable p q N_T Δt U_target W_guard guardWeight A_d A_ctrl ϕ θ W₀ c =
      let A_grid := fun m : Fin (N_T + 1) ↦
        controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt m.val) θ
      let W := hermiteGateForwardRollout p q N_T Δt A_grid W₀
      let Lam := gateAdjointRollout N_T (fun n ↦ hermiteLeftOp p q Δt (A_grid n.succ))
        (fun n ↦ hermiteRightOp p q Δt (A_grid n.castSucc))
        (fun m ↦ quantumGateStageGrad N_T U_target W_guard guardWeight m (W m))
      efficientTrajectoryGradTable p q N_T Δt A_grid A_ctrl (fun m ↦ W m c) (fun n ↦ Lam n c) :=
  by rfl
end GateHOHO
/-- End-to-end HOHO discrete adjoint parameter derivative for `quantumGateStageObjective`. -/
theorem hasDerivAt_hohoQuantumGateObjective {ι κ M P : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype M] [Fintype P] [DecidableEq P] (p q N_T : ℕ) (Δt : ℝ)
    (U_target : Matrix ι κ ℂ) (W_guard : Matrix ι ι ℂ) (guardWeight : Fin (N_T + 1) → ℝ)
    (A_d : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (A_ctrl : M → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (ϕ : M → P → ℝ → ℝ) (θ : P → ℝ) (W₀ : κ → (ι ⊕ ι → ℝ))
    (hL_unit : ∀ n : Fin N_T, IsUnit (1 - hermiteLeftOp p q Δt
      (controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt n.succ.val) θ))) (k : P) :
    let J := quantumGateStageObjective N_T U_target W_guard guardWeight
    let table := hohoQuantumGateTable p q N_T Δt U_target W_guard guardWeight A_d A_ctrl ϕ θ W₀
    HasDerivAt
      (fun s : ℝ ↦ gateDiscreteCost N_T J (hermiteGateForwardRollout p q N_T Δt
        (fun m ↦ controlPulseAnsatzJet A_d A_ctrl ϕ (uniformGrid Δt m.val)
          (Function.update θ k s)) W₀))
      (∑ c : κ, efficientTrajectoryGrad p q N_T (table c)
        (fun m ch r ↦ iteratedDeriv r (ϕ ch k) (uniformGrid Δt m.val))) (θ k) := by
  dsimp only [hohoQuantumGateTable_def, hermiteGateForwardRollout_def]
  exact hasDerivAt_hohoGateCost_eq_sum_efficientTrajectoryGrad p q N_T Δt A_d A_ctrl ϕ θ W₀
    hL_unit (fun m ↦ hasFDerivAt_quantumGateStageObjective N_T U_target W_guard guardWeight m _) k
section GateHOHOWithin
variable {ι κ M P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype M] [Fintype P]
  (I : Set ℝ) (p q N_T : ℕ) (Δt : ℝ) (U_target : Matrix ι κ ℂ) (W_guard : Matrix ι ι ℂ)
  (guardWeight : Fin (N_T + 1) → ℝ) (A_d : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
  (A_ctrl : M → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (ϕ : M → P → ℝ → ℝ) (θ : P → ℝ)
  (W₀ : κ → (ι ⊕ ι → ℝ))
/-- Column `|P|`-independent trajectory gradient table using domain-restricted jets on `I`. -/
def hohoQuantumGateTableWithin (c : κ) : Fin N_T → (M → ℕ → ℝ) × (M → ℕ → ℝ) :=
  let A_grid := fun m : Fin (N_T + 1) ↦
    controlPulseAnsatzJetWithin I A_d A_ctrl ϕ (uniformGrid Δt m.val) θ
  let W := hermiteGateForwardRollout p q N_T Δt A_grid W₀
  let Lam := gateAdjointRollout N_T (fun n ↦ hermiteLeftOp p q Δt (A_grid n.succ))
    (fun n ↦ hermiteRightOp p q Δt (A_grid n.castSucc))
    (fun m ↦ quantumGateStageGrad N_T U_target W_guard guardWeight m (W m))
  efficientTrajectoryGradTable p q N_T Δt A_grid A_ctrl (fun m ↦ W m c) (fun n ↦ Lam n c)
/-- Definitional expansion of `hohoQuantumGateTableWithin`. -/
theorem hohoQuantumGateTableWithin_def (c : κ) :
    hohoQuantumGateTableWithin I p q N_T Δt U_target W_guard guardWeight A_d A_ctrl ϕ θ W₀ c =
      let A_grid := fun m : Fin (N_T + 1) ↦
        controlPulseAnsatzJetWithin I A_d A_ctrl ϕ (uniformGrid Δt m.val) θ
      let W := hermiteGateForwardRollout p q N_T Δt A_grid W₀
      let Lam := gateAdjointRollout N_T (fun n ↦ hermiteLeftOp p q Δt (A_grid n.succ))
        (fun n ↦ hermiteRightOp p q Δt (A_grid n.castSucc))
        (fun m ↦ quantumGateStageGrad N_T U_target W_guard guardWeight m (W m))
      efficientTrajectoryGradTable p q N_T Δt A_grid A_ctrl (fun m ↦ W m c) (fun n ↦ Lam n c) :=
  by rfl
end GateHOHOWithin
/-- End-to-end HOHO discrete adjoint parameter derivative for `quantumGateStageObjective` using
domain-restricted jets on `I`. -/
theorem hasDerivAt_hohoQuantumGateObjectiveWithin {ι κ M P : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype M] [Fintype P] [DecidableEq P] (I : Set ℝ) (p q N_T : ℕ) (Δt : ℝ)
    (U_target : Matrix ι κ ℂ) (W_guard : Matrix ι ι ℂ) (guardWeight : Fin (N_T + 1) → ℝ)
    (A_d : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (A_ctrl : M → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (ϕ : M → P → ℝ → ℝ) (θ : P → ℝ) (W₀ : κ → (ι ⊕ ι → ℝ))
    (hL_unit : ∀ n : Fin N_T, IsUnit (1 - hermiteLeftOp p q Δt
      (controlPulseAnsatzJetWithin I A_d A_ctrl ϕ (uniformGrid Δt n.succ.val) θ))) (k : P) :
    let J := quantumGateStageObjective N_T U_target W_guard guardWeight
    let table := hohoQuantumGateTableWithin I p q N_T Δt U_target W_guard guardWeight
      A_d A_ctrl ϕ θ W₀
    HasDerivAt
      (fun s : ℝ ↦ gateDiscreteCost N_T J (hermiteGateForwardRollout p q N_T Δt
        (fun m ↦ controlPulseAnsatzJetWithin I A_d A_ctrl ϕ (uniformGrid Δt m.val)
          (Function.update θ k s)) W₀))
      (∑ c : κ, efficientTrajectoryGrad p q N_T (table c)
        (fun m ch r ↦ iteratedDerivWithin r (ϕ ch k) I (uniformGrid Δt m.val))) (θ k) := by
  dsimp only [hohoQuantumGateTableWithin_def, hermiteGateForwardRollout_def]
  exact hasDerivAt_hohoGateCostWithin_eq_sum_efficientTrajectoryGrad I p q N_T Δt A_d A_ctrl ϕ θ
    W₀ hL_unit (fun m ↦ hasFDerivAt_quantumGateStageObjective N_T U_target W_guard guardWeight m _)
    k
end QuantumGateObjective

/-! ### 3. Benchmark 1: Rabi Oscillator Two-Parameter Gate Control and Hadamard Verification -/
section RabiBenchmarkHOHO
private lemma add_conjTranspose_isHermitian {ι : Type*} (A : Matrix ι ι ℂ) :
    (A + Aᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
private lemma I_smul_sub_conjTranspose_isHermitian {ι : Type*} (A : Matrix ι ι ℂ) :
    (Complex.I • (A - Aᴴ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I, neg_smul,
    ← smul_neg, neg_sub]
/-- Real `4 × 4` two-channel quadrature control generators of the rotating-frame Rabi oscillator. -/
def rabiRealCtrlMatrix (m : Fin 2) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  if m = 0 then realSchrodingerMatrix (quditLowering 2 + (quditLowering 2)ᴴ)
  else realSchrodingerMatrix (Complex.I • (quditLowering 2 - (quditLowering 2)ᴴ))
/-- Definitional expansion of `rabiRealCtrlMatrix`. -/
theorem rabiRealCtrlMatrix_def (m : Fin 2) : rabiRealCtrlMatrix m =
    if m = 0 then realSchrodingerMatrix (quditLowering 2 + (quditLowering 2)ᴴ)
    else realSchrodingerMatrix (Complex.I • (quditLowering 2 - (quditLowering 2)ᴴ)) := by rfl
@[simp, grind =] theorem rabiRealCtrlMatrix_zero :
    rabiRealCtrlMatrix 0 = realSchrodingerMatrix (quditLowering 2 + (quditLowering 2)ᴴ) := by rfl
@[simp, grind =] theorem rabiRealCtrlMatrix_one : rabiRealCtrlMatrix 1 =
    realSchrodingerMatrix (Complex.I • (quditLowering 2 - (quditLowering 2)ᴴ)) := by rfl
/-- Skew-symmetry `(rabiRealCtrlMatrix m)ᵀ = -rabiRealCtrlMatrix m` of both Rabi control channels.
-/
theorem rabiRealCtrlMatrix_transpose_eq_neg (m : Fin 2) :
    (rabiRealCtrlMatrix m)ᵀ = -rabiRealCtrlMatrix m := by
  fin_cases m
  · exact (realSchrodingerMatrix_transpose_eq_neg_iff _).mpr (add_conjTranspose_isHermitian _)
  · exact (realSchrodingerMatrix_transpose_eq_neg_iff _).mpr
      (I_smul_sub_conjTranspose_isHermitian _)
/-- Constant two-parameter pulse basis `ϕ_m(k, t) = δ_{m,k}` for the Rabi oscillator. -/
def rabiConstPulseBasis (m k : Fin 2) (_t : ℝ) : ℝ := if m = k then 1 else 0
/-- Definitional expansion of `rabiConstPulseBasis`. -/
theorem rabiConstPulseBasis_def (m k : Fin 2) (t : ℝ) :
    rabiConstPulseBasis m k t = if m = k then 1 else 0 := by rfl
@[simp, grind =] theorem rabiConstPulseBasis_apply (m k : Fin 2) (t : ℝ) :
    rabiConstPulseBasis m k t = if m = k then 1 else 0 := by rfl
/-- Exact agreement of `controlPulseAnsatz 0 rabiRealCtrlMatrix rabiConstPulseBasis` with
`realSchrodingerMatrix (rabiHamiltonian (θ 0 + i θ 1))`. -/
@[simp, grind =] theorem controlPulseAnsatz_rabi (t : ℝ) (θ : Fin 2 → ℝ) :
    controlPulseAnsatz 0 rabiRealCtrlMatrix rabiConstPulseBasis t θ =
      realSchrodingerMatrix (rabiHamiltonian ((θ 0 : ℂ) + Complex.I * (θ 1 : ℂ))) := by
  have hpulse : ∀ m : Fin 2, linearControlPulse (rabiConstPulseBasis m) θ t = θ m := fun m ↦ by
    fin_cases m <;> simp [linearControlPulse_def]
  rw [controlPulseAnsatz_def, zero_add, Fin.sum_univ_two, hpulse 0, hpulse 1,
    rabiRealCtrlMatrix_zero, rabiRealCtrlMatrix_one, ← realSchrodingerMatrix_smul,
    ← realSchrodingerMatrix_smul, ← realSchrodingerMatrix_add, rabiHamiltonian_eq_re_im]
  congr 1; ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.ofReal_im, mul_zero,
    sub_self, add_zero, Complex.add_im, Complex.mul_im, Complex.I_im, one_mul, zero_add]; ring
/-- Exact agreement of `controlPulseAnsatzJet 0 rabiRealCtrlMatrix rabiConstPulseBasis` with
`constMatrixDeriv (realSchrodingerMatrix (rabiHamiltonian (θ 0 + i θ 1)))`. -/
@[simp, grind =] theorem controlPulseAnsatzJet_rabi (t : ℝ) (θ : Fin 2 → ℝ) :
    controlPulseAnsatzJet 0 rabiRealCtrlMatrix rabiConstPulseBasis t θ =
      constMatrixDeriv
        (realSchrodingerMatrix (rabiHamiltonian ((θ 0 : ℂ) + Complex.I * (θ 1 : ℂ)))) := by
  ext i a b; rcases i with _ | i
  · rw [controlPulseAnsatzJet_zero, constMatrixDeriv_zero, controlPulseAnsatz_rabi]
  · rw [controlPulseAnsatzJet_succ, constMatrixDeriv_succ]
    have hc : ∀ m k : Fin 2, iteratedDeriv (i + 1) (rabiConstPulseBasis m k) t = 0 := fun m k ↦ by
      change iteratedDeriv (i + 1) (fun _ ↦ if m = k then (1 : ℝ) else 0) t = 0
      rw [iteratedDeriv_const]; simp
    simp [hc]
/-- Unconditional invertibility of `1 - hermiteLeftOp p p Δt` on the Rabi control-pulse jet. -/
theorem isUnit_one_sub_hermiteLeftOp_rabi (p : ℕ) (Δt t : ℝ) (θ : Fin 2 → ℝ) :
    IsUnit (1 - hermiteLeftOp p p Δt
      (controlPulseAnsatzJet 0 rabiRealCtrlMatrix rabiConstPulseBasis t θ)) := by
  rw [controlPulseAnsatzJet_rabi]
  exact isUnit_one_sub_hermiteLeftOp_of_isHermitian p Δt (rabiHamiltonian_isHermitian _)
/-- Multi-step Euclidean norm conservation along `hermiteForwardRollout` for constant skew-symmetric
`A_d`. -/
theorem sum_sq_hermiteForwardRollout_const_skewSymm {α : Type*} [Fintype α] [DecidableEq α]
    (p N_T : ℕ) (Δt : ℝ) {A_d : Matrix α α ℝ} (hA : A_dᵀ = -A_d) (w₀ : α → ℝ)
    (m : Fin (N_T + 1)) :
    ∑ a : α, (hermiteForwardRollout p p N_T Δt (fun _ ↦ constMatrixDeriv A_d) w₀ m a) ^ 2 =
      ∑ a : α, (w₀ a) ^ 2 := by
  have hfw : IsForwardStepTrajectory N_T (fun _ ↦ hermiteLeftOp p p Δt (constMatrixDeriv A_d))
      (fun _ ↦ hermiteRightOp p p Δt (constMatrixDeriv A_d)) w₀
      (hermiteForwardRollout p p N_T Δt (fun _ ↦ constMatrixDeriv A_d) w₀) := by
    rw [hermiteForwardRollout_def, isForwardStepTrajectory_iff_eq_forwardStepRollout N_T
      (fun _ ↦ isUnit_one_sub_hermiteLeftOp_of_skewSymm p Δt hA)]
  induction m using Fin.induction with
  | zero => rw [hfw.init]
  | succ n ih =>
    exact (sum_sq_eq_of_const_hermite_step_skewSymm p Δt hA (hfw.one_sub_mulVec n)).trans ih
/-- Exact discrete norm conservation across all `N_T` timesteps for the Rabi `(p, p)` rollout. -/
theorem sum_sq_hermiteForwardRollout_rabi (p N_T : ℕ) (Δt : ℝ) (θ : Fin 2 → ℝ)
    (w₀ : Fin 2 ⊕ Fin 2 → ℝ) (m : Fin (N_T + 1)) :
    ∑ a : Fin 2 ⊕ Fin 2,
        (hermiteForwardRollout p p N_T Δt
          (fun l ↦ controlPulseAnsatzJet 0 rabiRealCtrlMatrix rabiConstPulseBasis
            (uniformGrid Δt l.val) θ) w₀ m a) ^ 2 = ∑ a : Fin 2 ⊕ Fin 2, (w₀ a) ^ 2 := by
  simp only [controlPulseAnsatzJet_rabi]
  exact sum_sq_hermiteForwardRollout_const_skewSymm p N_T Δt
    ((realSchrodingerMatrix_transpose_eq_neg_iff _).mpr (rabiHamiltonian_isHermitian _)) w₀ m
private lemma frobNormSq_gateForwardRollout_rabi (p N_T : ℕ) (Δt : ℝ) (θ : Fin 2 → ℝ)
    (m : Fin (N_T + 1)) :
    frobNormSq (realColsToComplexMatrix (Fin 2) (Fin 2)
      (hermiteGateForwardRollout p p N_T Δt
        (fun l ↦ controlPulseAnsatzJet 0 rabiRealCtrlMatrix rabiConstPulseBasis
          (uniformGrid Δt l.val) θ) ((realColsToComplexMatrix (Fin 2) (Fin 2)).symm 1) m)) = 2 := by
  rw [frobNormSq_def, Finset.sum_comm]
  have hcol : ∀ c : Fin 2, ∑ i : Fin 2, Complex.normSq (realColsToComplexMatrix (Fin 2) (Fin 2)
      (hermiteGateForwardRollout p p N_T Δt
        (fun l ↦ controlPulseAnsatzJet 0 rabiRealCtrlMatrix rabiConstPulseBasis
          (uniformGrid Δt l.val) θ)
        ((realColsToComplexMatrix (Fin 2) (Fin 2)).symm 1) m) i c) = 1 := fun c ↦ by
    have hsq := (sum_sq_complexToRealVec ((complexToRealVec (Fin 2)).symm
      (hermiteGateForwardRollout p p N_T Δt
        (fun l ↦ controlPulseAnsatzJet 0 rabiRealCtrlMatrix rabiConstPulseBasis
          (uniformGrid Δt l.val) θ) ((realColsToComplexMatrix (Fin 2) (Fin 2)).symm 1) m c))).symm
    rw [LinearEquiv.apply_symm_apply] at hsq
    simp only [realColsToComplexMatrix_apply, ← complexToRealVec_symm_apply]
    rw [hsq, hermiteGateForwardRollout_apply, sum_sq_hermiteForwardRollout_rabi]
    fin_cases c <;> simp [Fintype.sum_sum_type, Matrix.one_apply]
  rw [Fin.sum_univ_two, hcol 0, hcol 1]; norm_num
/-- Unconditional exact HOHO discrete-adjoint gradient theorem for both `generalizedInfidelity` and
`traceInfidelity` on the two-parameter Rabi gate problem. -/
theorem hasDerivAt_rabiGateInfidelity (p N_T : ℕ) (Δt : ℝ)
    (U_target : Matrix (Fin 2) (Fin 2) ℂ) (θ : Fin 2 → ℝ) (k : Fin 2) :
    let W₀ := (realColsToComplexMatrix (Fin 2) (Fin 2)).symm 1
    let table := hohoQuantumGateTable p p N_T Δt U_target 0 0 0
      rabiRealCtrlMatrix rabiConstPulseBasis θ W₀
    let dJ := ∑ c : Fin 2, efficientTrajectoryGrad p p N_T (table c)
      (fun m ch r ↦ iteratedDeriv r (rabiConstPulseBasis ch k) (uniformGrid Δt m.val))
    HasDerivAt
      (fun s : ℝ ↦ generalizedInfidelity (realColsToComplexMatrix (Fin 2) (Fin 2)
        (hermiteGateForwardRollout p p N_T Δt
          (fun m ↦ controlPulseAnsatzJet 0 rabiRealCtrlMatrix rabiConstPulseBasis
            (uniformGrid Δt m.val) (Function.update θ k s)) W₀ (Fin.last N_T))) U_target)
      dJ (θ k) ∧
    HasDerivAt
      (fun s : ℝ ↦ traceInfidelity (realColsToComplexMatrix (Fin 2) (Fin 2)
        (hermiteGateForwardRollout p p N_T Δt
          (fun m ↦ controlPulseAnsatzJet 0 rabiRealCtrlMatrix rabiConstPulseBasis
            (uniformGrid Δt m.val) (Function.update θ k s)) W₀ (Fin.last N_T))) U_target)
      dJ (θ k) := by
  dsimp only
  have hgen := hasDerivAt_hohoQuantumGateObjective p p N_T Δt U_target 0 0 0
    rabiRealCtrlMatrix rabiConstPulseBasis θ ((realColsToComplexMatrix (Fin 2) (Fin 2)).symm 1)
    (fun n ↦ isUnit_one_sub_hermiteLeftOp_rabi p Δt (uniformGrid Δt n.succ.val) θ) k
  simp only [gateDiscreteCost_quantumGateStageObjective_zero_guard] at hgen
  refine ⟨hgen, hgen.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)⟩
  dsimp only; rw [generalizedInfidelity_def, traceInfidelity_def,
    frobNormSq_gateForwardRollout_rabi]; norm_num
/-- Benchmark Rabi parameter vector `θ = ![Re Ω, Im Ω]` for `Ω = rabiBenchmarkOmega`. -/
def rabiBenchmarkTheta : Fin 2 → ℝ := ![rabiBenchmarkOmega.re, rabiBenchmarkOmega.im]
/-- Definitional expansion of `rabiBenchmarkTheta`. -/
theorem rabiBenchmarkTheta_def :
    rabiBenchmarkTheta = ![rabiBenchmarkOmega.re, rabiBenchmarkOmega.im] := by rfl
@[simp, grind =] theorem rabiBenchmarkTheta_zero :
    rabiBenchmarkTheta 0 = rabiBenchmarkOmega.re := by rfl
@[simp, grind =] theorem rabiBenchmarkTheta_one :
    rabiBenchmarkTheta 1 = rabiBenchmarkOmega.im := by rfl
/-- Joint benchmark verification for the Rabi Hadamard gate-control experiment over `9.5` Rabi
periods (`1 ≤ p`, `1 ≤ N_T`). -/
theorem rabi_hadamard_benchmark_gradient_verification {p N_T : ℕ} (hp : 1 ≤ p) (hNT : 1 ≤ N_T) :
    let T := (9.5 : ℝ) * rabiPeriod rabiBenchmarkOmega
    let Δt := T / (N_T : ℝ)
    let W₀ := (realColsToComplexMatrix (Fin 2) (Fin 2)).symm 1
    let A_grid := fun m : Fin (N_T + 1) ↦ controlPulseAnsatzJet 0 rabiRealCtrlMatrix
      rabiConstPulseBasis (uniformGrid Δt m.val) rabiBenchmarkTheta
    let table := hohoQuantumGateTable p p N_T Δt hadamardGate 0 0 0
      rabiRealCtrlMatrix rabiConstPulseBasis rabiBenchmarkTheta W₀
    rabiBenchmarkTheta ≠ 0 ∧ 0 < Δt ∧ uniformGrid Δt N_T = T ∧
      0 < trajectoryGradMatvecCount p p (Fintype.card (Fin 2)) N_T ∧
      (∀ n : Fin N_T, IsUnit (1 - hermiteLeftOp p p Δt (A_grid n.succ))) ∧
      frobNormSq (realColsToComplexMatrix (Fin 2) (Fin 2)
        (hermiteGateForwardRollout p p N_T Δt A_grid W₀ (Fin.last N_T))) = 2 ∧
      ∀ k : Fin 2,
        HasDerivAt
          (fun s : ℝ ↦ traceInfidelity (realColsToComplexMatrix (Fin 2) (Fin 2)
            (hermiteGateForwardRollout p p N_T Δt
              (fun m ↦ controlPulseAnsatzJet 0 rabiRealCtrlMatrix rabiConstPulseBasis
                (uniformGrid Δt m.val) (Function.update rabiBenchmarkTheta k s))
              W₀ (Fin.last N_T))) hadamardGate)
          (∑ c : Fin 2, efficientTrajectoryGrad p p N_T (table c)
            (fun m ch r ↦ iteratedDeriv r (rabiConstPulseBasis ch k) (uniformGrid Δt m.val)))
          (rabiBenchmarkTheta k) := by
  dsimp only
  have hΩ_ne : rabiBenchmarkOmega ≠ 0 := fun h0 ↦ rabiBenchmarkOmega_im_ne_zero (by simp [h0])
  exact ⟨fun h0 ↦ rabiBenchmarkOmega_im_ne_zero (by simpa using congr_fun h0 1),
    div_pos (mul_pos (by norm_num) (rabiPeriod_pos hΩ_ne)) (by exact_mod_cast hNT),
    uniformGrid_div_self _ (by omega),
    by rw [trajectoryGradMatvecCount_def, Fintype.card_fin]; exact Nat.mul_pos hNT (by omega),
    fun _ ↦ isUnit_one_sub_hermiteLeftOp_rabi p _ _ rabiBenchmarkTheta,
    frobNormSq_gateForwardRollout_rabi p N_T _ rabiBenchmarkTheta (Fin.last N_T),
    fun k ↦ (hasDerivAt_rabiGateInfidelity p N_T _ hadamardGate rabiBenchmarkTheta k).2⟩
end RabiBenchmarkHOHO

/-! ### 4. Benchmark 2: 160-Level Tripartite CNOT3 Gate Control with 288 B-Spline Parameters -/
section TripartiteCNOT3HOHO
open scoped Matrix.Norms.Frobenius
/-- Real `320 × 320` Schrödinger drift generator of `cnot3RotatingDriftHamiltonian ξ ξ_cross`. -/
def cnot3RealDriftMatrix (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ) :
    Matrix ((∀ K : Fin 3, Fin (tripartiteLevels K)) ⊕ (∀ K : Fin 3, Fin (tripartiteLevels K)))
      ((∀ K : Fin 3, Fin (tripartiteLevels K)) ⊕ (∀ K : Fin 3, Fin (tripartiteLevels K))) ℝ :=
  realSchrodingerMatrix (cnot3RotatingDriftHamiltonian ξ ξ_cross)
/-- Definitional expansion of `cnot3RealDriftMatrix`. -/
theorem cnot3RealDriftMatrix_def (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ) :
    cnot3RealDriftMatrix ξ ξ_cross =
      realSchrodingerMatrix (cnot3RotatingDriftHamiltonian ξ ξ_cross) := by rfl
/-- Skew-symmetry `(cnot3RealDriftMatrix ξ ξ_cross)ᵀ = -cnot3RealDriftMatrix ξ ξ_cross`. -/
theorem cnot3RealDriftMatrix_transpose_eq_neg (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ) :
    (cnot3RealDriftMatrix ξ ξ_cross)ᵀ = -cnot3RealDriftMatrix ξ ξ_cross :=
  (realSchrodingerMatrix_transpose_eq_neg_iff _).mpr
    (cnot3RotatingDriftHamiltonian_isHermitian ξ ξ_cross)
/-- Six-channel (`Fin 3 × Bool`) real `320 × 320` rotating-wave control generators for CNOT3. -/
def cnot3RealCtrlMatrix (ch : Fin 3 × Bool) :
    Matrix ((∀ K : Fin 3, Fin (tripartiteLevels K)) ⊕ (∀ K : Fin 3, Fin (tripartiteLevels K)))
      ((∀ K : Fin 3, Fin (tripartiteLevels K)) ⊕ (∀ K : Fin 3, Fin (tripartiteLevels K))) ℝ :=
  if ch.2 then realSchrodingerMatrix (Complex.I •
    (subsystemLowering tripartiteLevels ch.1 - (subsystemLowering tripartiteLevels ch.1)ᴴ))
  else realSchrodingerMatrix
    (subsystemLowering tripartiteLevels ch.1 + (subsystemLowering tripartiteLevels ch.1)ᴴ)
/-- Definitional expansion of `cnot3RealCtrlMatrix`. -/
theorem cnot3RealCtrlMatrix_def (ch : Fin 3 × Bool) : cnot3RealCtrlMatrix ch =
    if ch.2 then realSchrodingerMatrix (Complex.I •
      (subsystemLowering tripartiteLevels ch.1 - (subsystemLowering tripartiteLevels ch.1)ᴴ))
    else realSchrodingerMatrix
      (subsystemLowering tripartiteLevels ch.1 + (subsystemLowering tripartiteLevels ch.1)ᴴ) :=
  by rfl
@[simp, grind =] theorem cnot3RealCtrlMatrix_false (K : Fin 3) :
    cnot3RealCtrlMatrix (K, false) = realSchrodingerMatrix
      (subsystemLowering tripartiteLevels K + (subsystemLowering tripartiteLevels K)ᴴ) := by rfl
@[simp, grind =] theorem cnot3RealCtrlMatrix_true (K : Fin 3) :
    cnot3RealCtrlMatrix (K, true) = realSchrodingerMatrix (Complex.I •
      (subsystemLowering tripartiteLevels K - (subsystemLowering tripartiteLevels K)ᴴ)) := by rfl
/-- Skew-symmetry `(cnot3RealCtrlMatrix ch)ᵀ = -cnot3RealCtrlMatrix ch` for all `6` channels. -/
theorem cnot3RealCtrlMatrix_transpose_eq_neg (ch : Fin 3 × Bool) :
    (cnot3RealCtrlMatrix ch)ᵀ = -cnot3RealCtrlMatrix ch := by
  rcases ch with ⟨K, _ | _⟩
  · exact (realSchrodingerMatrix_transpose_eq_neg_iff _).mpr (add_conjTranspose_isHermitian _)
  · exact (realSchrodingerMatrix_transpose_eq_neg_iff _).mpr
      (I_smul_sub_conjTranspose_isHermitian _)
/-- Exact bridge between `controlPulseAnsatz` on `(cnot3RealDriftMatrix, cnot3RealCtrlMatrix)` and
`cnot3RotatingDriftHamiltonian + ∑_K rotatingWaveControlHamiltonian`. -/
theorem controlPulseAnsatz_cnot3_eq_realSchrodingerMatrix {P : Type*} [Fintype P]
    (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ) (ϕ : (Fin 3 × Bool) → P → ℝ → ℝ)
    (t : ℝ) (θ : P → ℝ) :
    controlPulseAnsatz (cnot3RealDriftMatrix ξ ξ_cross) cnot3RealCtrlMatrix ϕ t θ =
      realSchrodingerMatrix (cnot3RotatingDriftHamiltonian ξ ξ_cross +
        ∑ K : Fin 3, rotatingWaveControlHamiltonian tripartiteLevels K
          (linearControlPulse (ϕ (K, false)) θ t) (linearControlPulse (ϕ (K, true)) θ t)) := by
  have hsum3 : ∀ f : Fin 3 →
      Matrix (∀ K, Fin (tripartiteLevels K)) (∀ K, Fin (tripartiteLevels K)) ℂ,
      realSchrodingerMatrix (∑ K : Fin 3, f K) = ∑ K : Fin 3, realSchrodingerMatrix (f K) :=
    fun f ↦ by simp only [Fin.sum_univ_three, realSchrodingerMatrix_add]
  rw [controlPulseAnsatz_def, cnot3RealDriftMatrix_def, Fintype.sum_prod_type,
    realSchrodingerMatrix_add, hsum3]
  congr 1; refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [Fintype.sum_bool, add_comm, cnot3RealCtrlMatrix_false, cnot3RealCtrlMatrix_true,
    ← realSchrodingerMatrix_smul, ← realSchrodingerMatrix_smul, ← realSchrodingerMatrix_add,
    rotatingWaveControlHamiltonian_def]
  congr 1; ext σ τ; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  ring
/-- At zero control amplitude `θ = 0`, `controlPulseAnsatzJet` reduces to `constMatrixDeriv A_d`. -/
@[simp, grind =] theorem controlPulseAnsatzJet_zero_param {α M P : Type*} [Fintype M] [Fintype P]
    (A_d : Matrix α α ℝ) (A_ctrl : M → Matrix α α ℝ) (ϕ : M → P → ℝ → ℝ) (t : ℝ) :
    controlPulseAnsatzJet A_d A_ctrl ϕ t 0 = constMatrixDeriv A_d := by
  ext i a b; rcases i with _ | i
  · rw [controlPulseAnsatzJet_zero, controlPulseAnsatz_zero_param, constMatrixDeriv_zero]
  · simp [controlPulseAnsatzJet_succ]
/-- At zero control amplitude `θ = 0`, `controlPulseAnsatzJetWithin` reduces to
`constMatrixDeriv A_d`. -/
@[simp, grind =] theorem controlPulseAnsatzJetWithin_zero_param {α M P : Type*} [Fintype M]
    [Fintype P] (I : Set ℝ) (A_d : Matrix α α ℝ) (A_ctrl : M → Matrix α α ℝ)
    (ϕ : M → P → ℝ → ℝ) (t : ℝ) :
    controlPulseAnsatzJetWithin I A_d A_ctrl ϕ t 0 = constMatrixDeriv A_d := by
  ext i a b; rcases i with _ | i
  · simp [controlPulseAnsatzJetWithin_def, constMatrixDeriv_zero]
  · simp [controlPulseAnsatzJetWithin_succ]
private lemma continuous_derivMatrix_of_continuous {X α : Type*} [TopologicalSpace X] [Fintype α]
    [DecidableEq α] {A_fam : X → ℕ → Matrix α α ℝ} {j : ℕ}
    (hA : ∀ i < j, Continuous (fun x ↦ A_fam x i)) :
    Continuous (fun x ↦ derivMatrix (A_fam x) j) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rcases j with _ | j
    · simpa only [derivMatrix_zero] using continuous_const
    · rw [show (fun x ↦ derivMatrix (A_fam x) (j + 1)) = fun x ↦ ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) • (A_fam x (j - i) * derivMatrix (A_fam x) i) from
        funext fun x ↦ derivMatrix_succ (A_fam x) j]
      refine continuous_finsetSum _ fun i hi ↦ ?_
      have hij : i < j + 1 := Finset.mem_range.mp hi
      exact ((hA (j - i) (by omega)).matrix_mul
        (ih i hij fun r hr ↦ hA r (by omega))).const_smul (j.choose i : ℝ)
private lemma exists_pos_ball_isUnit_hermiteLeftOp_fam_of_skewSymm
    {α P : Type*} [Fintype α] [DecidableEq α] [Finite P] (p N_T : ℕ) (Δt : ℝ)
    {A_d : Matrix α α ℝ} (hAd : A_dᵀ = -A_d) (jet : ℝ → (P → ℝ) → ℕ → Matrix α α ℝ)
    (hjet : ∀ t i, Continuous (fun θ : P → ℝ ↦ jet t θ i))
    (h0 : ∀ t, jet t 0 = constMatrixDeriv A_d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ θ : P → ℝ, (∀ k : P, |θ k| < ε) → ∀ n : Fin N_T,
      IsUnit (1 - hermiteLeftOp p p Δt (jet (uniformGrid Δt n.succ.val) θ)) := by
  let _ : Fintype P := Fintype.ofFinite P
  have hop : ∀ t : ℝ, Continuous (fun θ : P → ℝ ↦ 1 - hermiteLeftOp p p Δt (jet t θ)) :=
    fun t ↦ by
      rw [show (fun θ : P → ℝ ↦ 1 - hermiteLeftOp p p Δt (jet t θ)) =
          fun θ ↦ ∑ j ∈ Finset.range (p + 1),
            ((-1 : ℝ) ^ j * (hermiteCoeff p p j / (j ! : ℝ)) * Δt ^ j) •
              derivMatrix (jet t θ) j from funext fun _ ↦ one_sub_hermiteLeftOp_eq_sum p p Δt _]
      exact continuous_finsetSum _ fun j _ ↦
        (continuous_derivMatrix_of_continuous fun i _ ↦ hjet t i).const_smul
          ((-1 : ℝ) ^ j * (hermiteCoeff p p j / (j ! : ℝ)) * Δt ^ j)
  let detProd : (P → ℝ) → ℝ := fun θ ↦
    ∏ n : Fin N_T, (1 - hermiteLeftOp p p Δt (jet (uniformGrid Δt n.succ.val) θ)).det
  have hcont : Continuous detProd :=
    continuous_finsetProd _ fun n _ ↦ (hop (uniformGrid Δt n.succ.val)).matrix_det
  have h0_ne : detProd 0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n _ ↦ by
    rw [h0]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_hermiteLeftOp_of_skewSymm p Δt hAd)).ne_zero
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hcont.continuousAt.eventually_ne h0_ne)
  refine ⟨ε, hε, fun θ hθ n ↦ ?_⟩
  have hmem : θ ∈ Metric.ball (0 : P → ℝ) ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro k; simpa [Real.dist_0_eq_abs] using hθ k
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    ((Finset.prod_ne_zero_iff.mp (hball θ hmem)) n (Finset.mem_univ n)))
private lemma continuous_linearComb {α M P : Type*} [Fintype M] [Fintype P]
    (c₀ : ℕ → Matrix α α ℝ) (A_ctrl : M → Matrix α α ℝ) (w : M → P → ℕ → ℝ) (i : ℕ) :
    Continuous fun θ : P → ℝ ↦ c₀ i + ∑ ch : M, (∑ k : P, θ k * w ch k i) • A_ctrl ch :=
  continuous_matrix fun a b ↦ by
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact continuous_const.add (continuous_finsetSum _ fun _ _ ↦
      (continuous_finsetSum _ fun k _ ↦ (continuous_apply k).mul continuous_const).mul
        continuous_const)
/-- Joint open-neighborhood non-vacuity for the 160-level tripartite CNOT3 optimal control problem:
there exists `ε > 0` such that on `{θ : P → ℝ | ∀ k, |θ k| < ε}`, every implicit step matrix is
invertible and the exact `|P|`-independent HOHO discrete-adjoint gradient theorem holds for
`cnot3InitialBasis`, `cnot3TargetGate`, and `tripartiteGuardMatrix`. -/
theorem exists_pos_ball_isUnit_cnot3_hermiteLeftOp {P : Type*} [Fintype P] [DecidableEq P]
    (p N_T : ℕ) (Δt : ℝ) (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ)
    (guardWeight : Fin (N_T + 1) → ℝ) (ϕ : (Fin 3 × Bool) → P → ℝ → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ θ : P → ℝ, (∀ k : P, |θ k| < ε) →
      (∀ n : Fin N_T, IsUnit (1 - hermiteLeftOp p p Δt
        (controlPulseAnsatzJet (cnot3RealDriftMatrix ξ ξ_cross) cnot3RealCtrlMatrix ϕ
          (uniformGrid Δt n.succ.val) θ))) ∧
      ∀ k : P,
        let J := quantumGateStageObjective N_T cnot3TargetGate tripartiteGuardMatrix guardWeight
        let W₀ := (realColsToComplexMatrix _ (Fin 4)).symm cnot3InitialBasis
        let table := hohoQuantumGateTable p p N_T Δt cnot3TargetGate tripartiteGuardMatrix
          guardWeight (cnot3RealDriftMatrix ξ ξ_cross) cnot3RealCtrlMatrix ϕ θ W₀
        HasDerivAt
          (fun s : ℝ ↦ gateDiscreteCost N_T J (hermiteGateForwardRollout p p N_T Δt
            (fun m ↦ controlPulseAnsatzJet (cnot3RealDriftMatrix ξ ξ_cross) cnot3RealCtrlMatrix ϕ
              (uniformGrid Δt m.val) (Function.update θ k s)) W₀))
          (∑ c : Fin 4, efficientTrajectoryGrad p p N_T (table c)
            (fun m ch r ↦ iteratedDeriv r (ϕ ch k) (uniformGrid Δt m.val))) (θ k) := by
  obtain ⟨ε, hε, hunit⟩ := exists_pos_ball_isUnit_hermiteLeftOp_fam_of_skewSymm p N_T Δt
    (cnot3RealDriftMatrix_transpose_eq_neg ξ ξ_cross)
    (controlPulseAnsatzJet (cnot3RealDriftMatrix ξ ξ_cross) cnot3RealCtrlMatrix ϕ)
    (fun t i ↦ by
      simpa only [controlPulseAnsatzJet_def] using continuous_linearComb
        (fun r ↦ if r = 0 then cnot3RealDriftMatrix ξ ξ_cross else 0) cnot3RealCtrlMatrix
        (fun ch k r ↦ iteratedDeriv r (ϕ ch k) t) i)
    (controlPulseAnsatzJet_zero_param (cnot3RealDriftMatrix ξ ξ_cross) cnot3RealCtrlMatrix ϕ)
  exact ⟨ε, hε, fun θ hθ ↦ ⟨hunit θ hθ, fun k ↦ hasDerivAt_hohoQuantumGateObjective p p N_T Δt
    cnot3TargetGate tripartiteGuardMatrix guardWeight (cnot3RealDriftMatrix ξ ξ_cross)
    cnot3RealCtrlMatrix ϕ θ ((realColsToComplexMatrix _ (Fin 4)).symm cnot3InitialBasis)
    (hunit θ hθ) k⟩⟩
/-- Domain-restricted joint open-neighborhood non-vacuity for the 160-level tripartite CNOT3
optimal control problem using `controlPulseAnsatzJetWithin I`. -/
theorem exists_pos_ball_isUnit_cnot3_hermiteLeftOpWithin {P : Type*} [Fintype P] [DecidableEq P]
    (I : Set ℝ) (p N_T : ℕ) (Δt : ℝ) (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ)
    (guardWeight : Fin (N_T + 1) → ℝ) (ϕ : (Fin 3 × Bool) → P → ℝ → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ θ : P → ℝ, (∀ k : P, |θ k| < ε) →
      (∀ n : Fin N_T, IsUnit (1 - hermiteLeftOp p p Δt
        (controlPulseAnsatzJetWithin I (cnot3RealDriftMatrix ξ ξ_cross) cnot3RealCtrlMatrix ϕ
          (uniformGrid Δt n.succ.val) θ))) ∧
      ∀ k : P,
        let J := quantumGateStageObjective N_T cnot3TargetGate tripartiteGuardMatrix guardWeight
        let W₀ := (realColsToComplexMatrix _ (Fin 4)).symm cnot3InitialBasis
        let table := hohoQuantumGateTableWithin I p p N_T Δt cnot3TargetGate
          tripartiteGuardMatrix guardWeight (cnot3RealDriftMatrix ξ ξ_cross)
          cnot3RealCtrlMatrix ϕ θ W₀
        HasDerivAt
          (fun s : ℝ ↦ gateDiscreteCost N_T J (hermiteGateForwardRollout p p N_T Δt
            (fun m ↦ controlPulseAnsatzJetWithin I (cnot3RealDriftMatrix ξ ξ_cross)
              cnot3RealCtrlMatrix ϕ (uniformGrid Δt m.val) (Function.update θ k s)) W₀))
          (∑ c : Fin 4, efficientTrajectoryGrad p p N_T (table c)
            (fun m ch r ↦ iteratedDerivWithin r (ϕ ch k) I (uniformGrid Δt m.val))) (θ k) := by
  obtain ⟨ε, hε, hunit⟩ := exists_pos_ball_isUnit_hermiteLeftOp_fam_of_skewSymm p N_T Δt
    (cnot3RealDriftMatrix_transpose_eq_neg ξ ξ_cross)
    (controlPulseAnsatzJetWithin I (cnot3RealDriftMatrix ξ ξ_cross) cnot3RealCtrlMatrix ϕ)
    (fun t i ↦ by
      simpa only [controlPulseAnsatzJetWithin_def] using continuous_linearComb
        (fun r ↦ if r = 0 then cnot3RealDriftMatrix ξ ξ_cross else 0) cnot3RealCtrlMatrix
        (fun ch k r ↦ iteratedDerivWithin r (ϕ ch k) I t) i)
    (controlPulseAnsatzJetWithin_zero_param I (cnot3RealDriftMatrix ξ ξ_cross)
      cnot3RealCtrlMatrix ϕ)
  exact ⟨ε, hε, fun θ hθ ↦ ⟨hunit θ hθ, fun k ↦ hasDerivAt_hohoQuantumGateObjectiveWithin I p p
    N_T Δt cnot3TargetGate tripartiteGuardMatrix guardWeight (cnot3RealDriftMatrix ξ ξ_cross)
    cnot3RealCtrlMatrix ϕ θ ((realColsToComplexMatrix _ (Fin 4)).symm cnot3InitialBasis)
    (hunit θ hθ) k⟩⟩
/-- Carrier angular frequencies `{0, -2π ξ_{R1}, -2π ξ_{R2}}` (`K = 0`) and `{0, -2π ξ_1, -2π ξ_2}`
(`K = 1, 2`) for the tripartite CNOT3 B-spline ansatz. -/
def cnot3CarrierFreq (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ) (K f : Fin 3) : ℝ :=
  if f = 0 then 0 else if f = 1 then
    (if K = 0 then -2 * Real.pi * ξ_cross 1 0 else -2 * Real.pi * ξ 1)
  else (if K = 0 then -2 * Real.pi * ξ_cross 2 0 else -2 * Real.pi * ξ 2)
/-- Definitional expansion of `cnot3CarrierFreq`. -/
theorem cnot3CarrierFreq_def (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ) (K f : Fin 3) :
    cnot3CarrierFreq ξ ξ_cross K f = if f = 0 then 0 else if f = 1 then
      (if K = 0 then -2 * Real.pi * ξ_cross 1 0 else -2 * Real.pi * ξ 1)
    else (if K = 0 then -2 * Real.pi * ξ_cross 2 0 else -2 * Real.pi * ξ 2) := by rfl
@[simp, grind =] theorem cnot3CarrierFreq_zero (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ)
    (K : Fin 3) : cnot3CarrierFreq ξ ξ_cross K 0 = 0 := by rfl
/-- Explicit bijection `Fin 288 ≃ Fin 3 × Fin 3 × Bool × Fin 16` (`3 × 3 × 2 × 16 = 288`),
indexing subsystem `K : Fin 3`, carrier frequency `f : Fin 3`, envelope part `isIm : Bool`, and
degree-`14` B-spline wavelet `i : Fin 16`. -/
def cnot3ParamEquiv : Fin 288 ≃ Fin 3 × Fin 3 × Bool × Fin 16 :=
  (Equiv.prodCongr (.refl _) ((Equiv.prodCongr (.refl _)
    ((Equiv.prodCongr finTwoEquiv.symm (.refl _)).trans
      (finProdFinEquiv : Fin 2 × _ ≃ Fin 32))).trans
    (finProdFinEquiv : Fin 3 × _ ≃ Fin 96))).trans
    (finProdFinEquiv : Fin 3 × _ ≃ Fin 288) |>.symm
/-- Definitional expansion of `cnot3ParamEquiv`. -/
theorem cnot3ParamEquiv_def : cnot3ParamEquiv =
    ((Equiv.prodCongr (Equiv.refl (Fin 3))
      ((Equiv.prodCongr (Equiv.refl (Fin 3))
        ((Equiv.prodCongr finTwoEquiv.symm (Equiv.refl (Fin 16))).trans
          (finProdFinEquiv : Fin 2 × Fin 16 ≃ Fin 32))).trans
        (finProdFinEquiv : Fin 3 × Fin 32 ≃ Fin 96))).trans
      (finProdFinEquiv : Fin 3 × Fin 96 ≃ Fin 288)).symm := by rfl
private lemma cnot3KnotSeq_14 : BSpline.clampedUniformKnot 15 14 0 550 14 = 0 :=
  BSpline.clampedUniformKnot_of_le 15 14 0 550 le_rfl
/-- Single interior knot `BSpline.clampedUniformKnot 15 14 0 550 15 = 275`. -/
theorem cnot3KnotSeq_15 : BSpline.clampedUniformKnot 15 14 0 550 15 = 275 := by
  rw [BSpline.clampedUniformKnot_def]
  simp only [show ¬(15 ≤ 14) by omega, show ¬(15 + 1 ≤ 15) by omega, ↓reduceIte]; norm_num
private lemma cnot3KnotSeq_16 : BSpline.clampedUniformKnot 15 14 0 550 16 = 550 :=
  BSpline.clampedUniformKnot_of_ge (by omega : 14 ≤ 15) 0 550 le_rfl
private def cnot3BSplineBasisGen (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ)
    {n : ℕ} {P : Type*} (equiv : P ≃ Fin 3 × Fin 3 × Bool × Fin (n + 1))
    (ch : Fin 3 × Bool) (k : P) (t : ℝ) : ℝ :=
  let idx := equiv k
  if idx.1 = ch.1 then
    (match ch.2, idx.2.2.1 with
      | false, false => Real.cos (cnot3CarrierFreq ξ ξ_cross ch.1 idx.2.1 * t)
      | false, true => -Real.sin (cnot3CarrierFreq ξ ξ_cross ch.1 idx.2.1 * t)
      | true, false => Real.sin (cnot3CarrierFreq ξ ξ_cross ch.1 idx.2.1 * t)
      | true, true => Real.cos (cnot3CarrierFreq ξ ξ_cross ch.1 idx.2.1 * t)) *
      BSpline.clampedBasis (BSpline.clampedUniformKnot n 14 0 550) 14 n idx.2.2.2.val t
  else 0
private lemma linearControlPulse_cnot3BSplineBasisGen_eq
    (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ) {n : ℕ} {P : Type*} [Fintype P]
    (equiv : P ≃ Fin 3 × Fin 3 × Bool × Fin (n + 1)) (K : Fin 3) (isQ : Bool)
    (θ : P → ℝ) (t : ℝ) :
    linearControlPulse (cnot3BSplineBasisGen ξ ξ_cross equiv (K, isQ)) θ t =
      ∑ f : Fin 3,
        ((if isQ then Real.sin (cnot3CarrierFreq ξ ξ_cross K f * t)
            else Real.cos (cnot3CarrierFreq ξ ξ_cross K f * t)) *
            bsplineEnvelope (BSpline.clampedUniformKnot n 14 0 550) 14 n
              (fun i : Fin (n + 1) ↦ θ (equiv.symm (K, f, false, i))) t +
          (if isQ then Real.cos (cnot3CarrierFreq ξ ξ_cross K f * t)
            else -Real.sin (cnot3CarrierFreq ξ ξ_cross K f * t)) *
            bsplineEnvelope (BSpline.clampedUniformKnot n 14 0 550) 14 n
              (fun i : Fin (n + 1) ↦ θ (equiv.symm (K, f, true, i))) t) := by
  rw [linearControlPulse_def, ← equiv.symm.sum_comp]
  simp only [cnot3BSplineBasisGen, Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single K]
  · simp only [↓reduceIte, Fintype.sum_prod_type, Fintype.sum_bool]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp only [bsplineEnvelope_def, Finset.mul_sum]; rw [add_comm]
    cases isQ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> congr 1 <;>
      refine Finset.sum_congr rfl fun i _ ↦ by ring
  · intro K' _ hne; simp [hne]
  · intro habs; exact False.elim (habs (Finset.mem_univ K))
private lemma contDiffOn_cnot3BSplineBasisGen (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ)
    {n : ℕ} (hn : 14 ≤ n) {P : Type*} (equiv : P ≃ Fin 3 × Fin 3 × Bool × Fin (n + 1))
    (ch : Fin 3 × Bool) (k : P) :
    ContDiffOn ℝ (13 : ℕ) (cnot3BSplineBasisGen ξ ξ_cross equiv ch k) (Set.Icc (0 : ℝ) 550) := by
  let idx := equiv k; let c : Fin (n + 1) → ℝ := fun j ↦ if j = idx.2.2.2 then 1 else 0
  have hB : BSpline.clampedBasis (BSpline.clampedUniformKnot n 14 0 550) 14 n idx.2.2.2.val =
      BSpline.clampedUniformCurve 14 n 0 550 c := by
    ext t; rw [BSpline.clampedUniformCurve_apply, Finset.sum_eq_single idx.2.2.2]
    · simp [c]
    · intro j _ hne; simp [c, hne]
    · intro habs; exact False.elim (habs (Finset.mem_univ _))
  by_cases hk : idx.1 = ch.1
  · have hfun : cnot3BSplineBasisGen ξ ξ_cross equiv ch k = fun t : ℝ ↦
        (match ch.2, idx.2.2.1 with
          | false, false => Real.cos (cnot3CarrierFreq ξ ξ_cross ch.1 idx.2.1 * t)
          | false, true => -Real.sin (cnot3CarrierFreq ξ ξ_cross ch.1 idx.2.1 * t)
          | true, false => Real.sin (cnot3CarrierFreq ξ ξ_cross ch.1 idx.2.1 * t)
          | true, true => Real.cos (cnot3CarrierFreq ξ ξ_cross ch.1 idx.2.1 * t)) *
          BSpline.clampedUniformCurve 14 n 0 550 c t := by
      ext t; simp [cnot3BSplineBasisGen, idx, hk, hB]
    have hc : ContDiff ℝ 13 (fun t ↦ Real.cos (cnot3CarrierFreq ξ ξ_cross ch.1 idx.2.1 * t)) :=
      Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    have hs : ContDiff ℝ 13 (fun t ↦ Real.sin (cnot3CarrierFreq ξ ξ_cross ch.1 idx.2.1 * t)) :=
      Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    have htrig : ContDiff ℝ (13 : ℕ) fun t : ℝ ↦ match ch.2, idx.2.2.1 with
        | false, false => Real.cos (cnot3CarrierFreq ξ ξ_cross ch.1 idx.2.1 * t)
        | false, true => -Real.sin (cnot3CarrierFreq ξ ξ_cross ch.1 idx.2.1 * t)
        | true, false => Real.sin (cnot3CarrierFreq ξ ξ_cross ch.1 idx.2.1 * t)
        | true, true => Real.cos (cnot3CarrierFreq ξ ξ_cross ch.1 idx.2.1 * t) := by
      cases ch.2 <;> cases idx.2.2.1 <;> [exact hc; exact hs.neg; exact hs; exact hc]
    rw [hfun]
    exact htrig.contDiffOn.mul (BSpline.contDiffOn_clampedUniformCurve (by norm_num) hn
      (by norm_num : (0 : ℝ) < 550) c)
  · rw [show cnot3BSplineBasisGen ξ ξ_cross equiv ch k = 0 from
      funext fun t ↦ ite_eq_right hk]; exact contDiffOn_const
/-- Full `288`-parameter degree-`14` B-spline complex-envelope carrier-wave pulse basis on
`[0, 550]` with `16` wavelets (`1` interior knot at `275`):
`p_K(t) + i q_K(t) = ∑ f, exp(i ω_{K,f} t) (S_re(K, f, t) + i S_im(K, f, t))`. -/
def cnot3BSplineBasis (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ)
    (ch : Fin 3 × Bool) (k : Fin 288) (t : ℝ) : ℝ :=
  cnot3BSplineBasisGen ξ ξ_cross cnot3ParamEquiv ch k t
/-- Definitional expansion of `cnot3BSplineBasis`. -/
theorem cnot3BSplineBasis_def (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ)
    (ch : Fin 3 × Bool) (k : Fin 288) (t : ℝ) :
    cnot3BSplineBasis ξ ξ_cross ch k t = let idx := cnot3ParamEquiv k
      if idx.1 = ch.1 then
        (match ch.2, idx.2.2.1 with
          | false, false => Real.cos (cnot3CarrierFreq ξ ξ_cross ch.1 idx.2.1 * t)
          | false, true => -Real.sin (cnot3CarrierFreq ξ ξ_cross ch.1 idx.2.1 * t)
          | true, false => Real.sin (cnot3CarrierFreq ξ ξ_cross ch.1 idx.2.1 * t)
          | true, true => Real.cos (cnot3CarrierFreq ξ ξ_cross ch.1 idx.2.1 * t)) *
          BSpline.clampedBasis (BSpline.clampedUniformKnot 15 14 0 550) 14 15 idx.2.2.2.val t
      else 0 := by rfl
/-- Expansion of the in-phase control pulse `p_K(t)` into real and imaginary degree-`14`
B-spline envelopes on `[0, 550]`. -/
theorem linearControlPulse_cnot3BSplineBasis_false_eq
    (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ) (K : Fin 3) (θ : Fin 288 → ℝ) (t : ℝ) :
    linearControlPulse (cnot3BSplineBasis ξ ξ_cross (K, false)) θ t =
      ∑ f : Fin 3,
        (Real.cos (cnot3CarrierFreq ξ ξ_cross K f * t) *
            bsplineEnvelope (BSpline.clampedUniformKnot 15 14 0 550) 14 15
              (fun i : Fin 16 ↦ θ (cnot3ParamEquiv.symm (K, f, false, i))) t -
          Real.sin (cnot3CarrierFreq ξ ξ_cross K f * t) *
            bsplineEnvelope (BSpline.clampedUniformKnot 15 14 0 550) 14 15
              (fun i : Fin 16 ↦ θ (cnot3ParamEquiv.symm (K, f, true, i))) t) := by
  rw [show cnot3BSplineBasis ξ ξ_cross = cnot3BSplineBasisGen ξ ξ_cross cnot3ParamEquiv from rfl]
  simpa [sub_eq_add_neg, neg_mul] using
    linearControlPulse_cnot3BSplineBasisGen_eq ξ ξ_cross cnot3ParamEquiv K false θ t
/-- Expansion of the quadrature control pulse `q_K(t)` into real and imaginary degree-`14`
B-spline envelopes on `[0, 550]`. -/
theorem linearControlPulse_cnot3BSplineBasis_true_eq
    (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ) (K : Fin 3) (θ : Fin 288 → ℝ) (t : ℝ) :
    linearControlPulse (cnot3BSplineBasis ξ ξ_cross (K, true)) θ t =
      ∑ f : Fin 3,
        (Real.sin (cnot3CarrierFreq ξ ξ_cross K f * t) *
            bsplineEnvelope (BSpline.clampedUniformKnot 15 14 0 550) 14 15
              (fun i : Fin 16 ↦ θ (cnot3ParamEquiv.symm (K, f, false, i))) t +
          Real.cos (cnot3CarrierFreq ξ ξ_cross K f * t) *
            bsplineEnvelope (BSpline.clampedUniformKnot 15 14 0 550) 14 15
              (fun i : Fin 16 ↦ θ (cnot3ParamEquiv.symm (K, f, true, i))) t) := by
  rw [show cnot3BSplineBasis ξ ξ_cross = cnot3BSplineBasisGen ξ ξ_cross cnot3ParamEquiv from rfl]
  simpa using linearControlPulse_cnot3BSplineBasisGen_eq ξ ξ_cross cnot3ParamEquiv K true θ t
/-- Decomposition of `linearControlPulse (cnot3BSplineBasis ξ ξ_cross ch)` into degree-`14`
`bsplineCarrierPulse` envelopes on `[0, 550]`. -/
theorem linearControlPulse_cnot3BSplineBasis_eq_sum_bsplineCarrierPulse
    (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ) (ch : Fin 3 × Bool) (θ : Fin 288 → ℝ) (t : ℝ) :
    linearControlPulse (cnot3BSplineBasis ξ ξ_cross ch) θ t =
      ∑ f : Fin 3,
        (bsplineCarrierPulse (BSpline.clampedUniformKnot 15 14 0 550) 14 15
          (cnot3CarrierFreq ξ ξ_cross ch.1 f) (if ch.2 then -Real.pi / 2 else 0)
          (fun i : Fin 16 ↦ θ (cnot3ParamEquiv.symm (ch.1, f, false, i))) t +
        bsplineCarrierPulse (BSpline.clampedUniformKnot 15 14 0 550) 14 15
          (cnot3CarrierFreq ξ ξ_cross ch.1 f) (if ch.2 then 0 else Real.pi / 2)
          (fun i : Fin 16 ↦ θ (cnot3ParamEquiv.symm (ch.1, f, true, i))) t) := by
  rcases ch with ⟨K, isQ⟩; cases isQ
  · rw [linearControlPulse_cnot3BSplineBasis_false_eq]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp only [bsplineCarrierPulse_def, Bool.false_eq_true, ↓reduceIte, add_zero,
      Real.cos_add_pi_div_two]; ring
  · rw [linearControlPulse_cnot3BSplineBasis_true_eq]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp only [bsplineCarrierPulse_def, ↓reduceIte, add_zero]
    rw [show cnot3CarrierFreq ξ ξ_cross K f * t + -Real.pi / 2 =
      cnot3CarrierFreq ξ ξ_cross K f * t - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
/-- Complex carrier-wave identity
`p_K(t) + i q_K(t) = ∑_f exp(i ω_{K,f} t) (S_re(K, f, t) + i S_im(K, f, t))`. -/
theorem linearControlPulse_cnot3BSplineBasis_complex_eq
    (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ) (K : Fin 3) (θ : Fin 288 → ℝ) (t : ℝ) :
    (linearControlPulse (cnot3BSplineBasis ξ ξ_cross (K, false)) θ t : ℂ) +
        Complex.I * (linearControlPulse (cnot3BSplineBasis ξ ξ_cross (K, true)) θ t : ℂ) =
      ∑ f : Fin 3,
        Complex.exp (Complex.I * (cnot3CarrierFreq ξ ξ_cross K f * t : ℝ)) *
          ((bsplineEnvelope (BSpline.clampedUniformKnot 15 14 0 550) 14 15
              (fun i : Fin 16 ↦ θ (cnot3ParamEquiv.symm (K, f, false, i))) t : ℂ) +
            Complex.I * (bsplineEnvelope (BSpline.clampedUniformKnot 15 14 0 550) 14 15
              (fun i : Fin 16 ↦ θ (cnot3ParamEquiv.symm (K, f, true, i))) t : ℂ)) := by
  rw [linearControlPulse_cnot3BSplineBasis_false_eq, linearControlPulse_cnot3BSplineBasis_true_eq]
  push_cast; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [mul_comm Complex.I (↑(cnot3CarrierFreq ξ ξ_cross K f) * ↑t), Complex.exp_mul_I]
  ring_nf; rw [Complex.I_sq]; ring
private lemma exists_mem_Ioo_cos_mul_ne_zero (ω a b : ℝ) (hab : a < b) :
    ∃ t ∈ Set.Ioo a b, Real.cos (ω * t) ≠ 0 := by
  by_cases hω : ω = 0
  · exact ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, by simp [hω]⟩
  · let t₀ : ℝ := (a + b) / 2
    by_cases hc : Real.cos (ω * t₀) ≠ 0
    · exact ⟨t₀, ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩, hc⟩
    · have hc0 : Real.cos (ω * t₀) = 0 := not_ne_iff.mp hc
      have hs : Real.sin (ω * t₀) ≠ 0 := fun h0 ↦ by
        have h1 := Real.sin_sq_add_cos_sq (ω * t₀); simp [hc0, h0] at h1
      let δ : ℝ := min ((b - a) / 4) (1 / |ω|)
      have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos one_pos (abs_pos.mpr hω))
      have hδ_le : δ ≤ (b - a) / 4 := min_le_left _ _
      refine ⟨t₀ + δ, ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩, ?_⟩
      rw [mul_add, Real.cos_add, hc0, zero_mul, zero_sub, neg_ne_zero]
      refine mul_ne_zero hs (Real.sin_ne_zero_iff.mpr fun k hk ↦ ?_)
      have hωδ_abs : |ω * δ| ≤ 1 := by
        rw [abs_mul, abs_of_pos hδ_pos]
        exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg ω)).trans
          (by rw [mul_one_div_cancel (abs_pos.mpr hω).ne'])
      have h1 : |((k : ℤ) : ℝ) * Real.pi| = |ω * δ| := congrArg abs hk
      rw [abs_mul, abs_of_pos Real.pi_pos] at h1
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [Int.cast_zero, zero_mul] at hk; exact (mul_ne_zero hω hδ_pos.ne') hk.symm
      · have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
        have : (2 : ℝ) ≤ Real.pi := Real.two_le_pi; nlinarith
/-- Non-degeneracy of all `288` basis functions in `cnot3BSplineBasis`: no basis function is
identically zero on `[0, 550]` (including baseband `f = 0` real and imaginary envelope parts). -/
theorem cnot3BSplineBasis_ne_zero (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ)
    (k : Fin 288) :
    ∃ ch : Fin 3 × Bool, ∃ t ∈ Set.Icc (0 : ℝ) 550, cnot3BSplineBasis ξ ξ_cross ch k t ≠ 0 := by
  rcases hidx : cnot3ParamEquiv k with ⟨K, f, isIm, i⟩
  refine ⟨(K, isIm), ?_⟩
  let kn := BSpline.clampedUniformKnot 15 14 0 550
  have hmono : Monotone kn := BSpline.monotone_clampedUniformKnot 15 14 (by norm_num)
  have hpos_sub : ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) 550 ∧
      ∀ t ∈ Set.Ioo a b, 0 < BSpline.clampedBasis kn 14 15 i.val t := by
    by_cases hi15 : i.val < 15
    · refine ⟨0, 275, by norm_num, fun t ht ↦ ⟨ht.1, ht.2.trans (by norm_num)⟩, fun t ht ↦ ?_⟩
      rw [BSpline.clampedBasis_eq_basis_of_lt kn 14 15 i.val
        (by dsimp only [kn]; rw [cnot3KnotSeq_16]; exact ht.2.trans (by norm_num))]
      exact BSpline.basis_pos_of_mem_Ioo hmono
        ⟨by dsimp only [kn]
            rw [BSpline.clampedUniformKnot_of_le 15 14 0 550 (by omega)]; exact ht.1,
         ht.2.trans_le (by dsimp only [kn]; rw [← cnot3KnotSeq_15]; exact hmono (by omega))⟩
    · have hi_eq : i.val = 15 := by omega
      refine ⟨275, 550, by norm_num, fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩, fun t ht ↦ ?_⟩
      rw [BSpline.clampedBasis_eq_basis_of_lt kn 14 15 i.val
        (by dsimp only [kn]; rw [cnot3KnotSeq_16]; exact ht.2)]
      exact BSpline.basis_pos_of_mem_Ioo hmono
        ⟨by rw [show kn i.val = 275 from by rw [hi_eq]; exact cnot3KnotSeq_15]; exact ht.1,
         by dsimp only [kn]
            rw [BSpline.clampedUniformKnot_of_ge (by omega : 14 ≤ 15) 0 550 (by omega)]; exact ht.2⟩
  obtain ⟨a, b, hab, hsub, hBpos⟩ := hpos_sub
  obtain ⟨t, ht_ab, hcos⟩ :=
    exists_mem_Ioo_cos_mul_ne_zero (cnot3CarrierFreq ξ ξ_cross K f) a b hab
  have ht_Ioo := hsub ht_ab
  refine ⟨t, ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩, ?_⟩
  rw [cnot3BSplineBasis_def]; dsimp only; rw [hidx]; simp only [↓reduceIte]
  cases isIm <;> exact mul_ne_zero hcos (hBpos t ht_ab).ne'
/-- Each basis function `cnot3BSplineBasis ξ ξ_cross ch k` is `C^{13}` on `[0, 550]`. -/
theorem contDiffOn_cnot3BSplineBasis (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ)
    (ch : Fin 3 × Bool) (k : Fin 288) :
    ContDiffOn ℝ (13 : ℕ) (cnot3BSplineBasis ξ ξ_cross ch k) (Set.Icc (0 : ℝ) 550) :=
  contDiffOn_cnot3BSplineBasisGen ξ ξ_cross (by norm_num) cnot3ParamEquiv ch k
/-- Exact `i`-th one-sided domain time derivative (`i ≤ 13`) on `[0, 550]` of the CNOT3
`controlPulseAnsatz` agrees with `controlPulseAnsatzJetWithin (Set.Icc 0 550)` at every point of
`[0, 550]`, including the boundary endpoints `t = 0` and `t = 550`. -/
theorem iteratedDerivWithin_controlPulseAnsatz_cnot3 {i : ℕ} (hi : i ≤ 13)
    (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 550)
    (θ : Fin 288 → ℝ) :
    iteratedDerivWithin i (fun s ↦ controlPulseAnsatz (cnot3RealDriftMatrix ξ ξ_cross)
      cnot3RealCtrlMatrix (cnot3BSplineBasis ξ ξ_cross) s θ) (Set.Icc (0 : ℝ) 550) t =
      controlPulseAnsatzJetWithin (Set.Icc (0 : ℝ) 550) (cnot3RealDriftMatrix ξ ξ_cross)
        cnot3RealCtrlMatrix (cnot3BSplineBasis ξ ξ_cross) t θ i :=
  iteratedDerivWithin_controlPulseAnsatz (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 550))
    (cnot3RealDriftMatrix ξ ξ_cross) cnot3RealCtrlMatrix
    (fun ch k ↦ contDiffOn_cnot3BSplineBasis ξ ξ_cross ch k) hi ht θ
/-- Nonzero one-sided right derivative `-14 / 275` of the `0`-th baseband degree-`14` B-spline
basis function at the left endpoint `t = 0` on `Set.Icc 0 550`. -/
theorem iteratedDerivWithin_one_cnot3BSplineBasis_zero_eq
    (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ) :
    iteratedDerivWithin 1
      (cnot3BSplineBasis ξ ξ_cross (0, false) (cnot3ParamEquiv.symm (0, 0, false, 0)))
      (Set.Icc (0 : ℝ) 550) 0 = -(14 : ℝ) / 275 := by
  let p : Fin 16 → ℝ := fun j ↦ if j = 0 then 1 else 0
  have heq : cnot3BSplineBasis ξ ξ_cross (0, false) (cnot3ParamEquiv.symm (0, 0, false, 0)) =
      BSpline.clampedUniformCurve 14 15 0 550 p := by
    ext t; rw [cnot3BSplineBasis_def]
    simp only [Equiv.apply_symm_apply, ↓reduceIte, cnot3CarrierFreq_zero, zero_mul, Real.cos_zero,
      one_mul, BSpline.clampedUniformCurve_apply]
    rw [Finset.sum_eq_single (0 : Fin 16)]
    · simp [p]
    · intro j _ hne; simp [p, hne]
    · intro habs; exact False.elim (habs (Finset.mem_univ _))
  rw [heq, BSpline.iteratedDerivWithin_clampedUniformCurve_left (d := 14) (N := 15) (r := 1)
    (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 550) p,
    BSpline.vcp_succ_of_mem _ 14 15 p 0 (by decide) (by decide)]
  simp only [BSpline.vcp_zero, Nat.sub_zero, Nat.add_zero, smul_eq_mul, p]
  norm_num [BSpline.clampedUniformKnot_of_le 15 14 0 550 (by omega : 1 ≤ 14), cnot3KnotSeq_15]
private lemma cnot3RealCtrlMatrix_zero_false_ne_zero : cnot3RealCtrlMatrix (0, false) ≠ 0 := by
  intro h0
  let σ₀ : ∀ K : Fin 3, Fin (tripartiteLevels K) := fun K ↦ ⟨0, by fin_cases K <;> simp⟩
  let τ₀ : ∀ K : Fin 3, Fin (tripartiteLevels K)
    | 0 => ⟨1, by simp⟩ | 1 => ⟨0, by simp⟩ | 2 => ⟨0, by simp⟩
  have hentry := congr_fun (congr_fun h0 (Sum.inl σ₀)) (Sum.inr τ₀)
  simp only [cnot3RealCtrlMatrix_false, realSchrodingerMatrix_inl_inr, Matrix.add_apply,
    Matrix.conjTranspose_apply, subsystemLowering_apply, Matrix.zero_apply, quditLowering_apply,
    σ₀, τ₀] at hentry
  rw [ite_eq_left fun r hr ↦ by fin_cases r <;> [exact False.elim (hr rfl); rfl; rfl]] at hentry
  norm_num at hentry
private def CNOT3Witness (n : ℕ) {P : Type*} [Fintype P] [DecidableEq P]
    (equiv : P ≃ Fin 3 × Fin 3 × Bool × Fin (n + 1)) (ξ : Fin 3 → ℝ)
    (ξ_cross : Fin 3 → Fin 3 → ℝ) (guardWeight : Fin 5410 → ℝ) : Prop :=
  let Δt : ℝ := (550 : ℝ) / 5409; let I : Set ℝ := Set.Icc (0 : ℝ) 550
  let ϕ := cnot3BSplineBasisGen ξ ξ_cross equiv
  let J := quantumGateStageObjective 5409 cnot3TargetGate tripartiteGuardMatrix guardWeight
  let W₀ := (realColsToComplexMatrix _ (Fin 4)).symm cnot3InitialBasis
  ∃ θ : P → ℝ, θ ≠ 0 ∧ (∀ k : P, |θ k| ≤ (0.05 : ℝ)) ∧
    (∀ t ∈ I, (∀ K f : Fin 3, ∀ isIm : Bool,
        |bsplineEnvelope (BSpline.clampedUniformKnot n 14 0 550) 14 n
          (fun i : Fin (n + 1) ↦ θ (equiv.symm (K, f, isIm, i))) t| ≤ (0.05 : ℝ)) ∧
      controlPulseAnsatz (cnot3RealDriftMatrix ξ ξ_cross) cnot3RealCtrlMatrix ϕ t θ ≠
        cnot3RealDriftMatrix ξ ξ_cross) ∧
    (∀ m : Fin 5410, uniformGrid Δt m.val ∈ I ∧ ∀ i ≤ 13,
      iteratedDerivWithin i (fun s ↦ controlPulseAnsatz (cnot3RealDriftMatrix ξ ξ_cross)
          cnot3RealCtrlMatrix ϕ s θ) I (uniformGrid Δt m.val) =
        controlPulseAnsatzJetWithin I (cnot3RealDriftMatrix ξ ξ_cross)
          cnot3RealCtrlMatrix ϕ (uniformGrid Δt m.val) θ i) ∧
    (∀ s : Fin 5409, IsUnit (1 - hermiteLeftOp 3 3 Δt (controlPulseAnsatzJetWithin I
      (cnot3RealDriftMatrix ξ ξ_cross) cnot3RealCtrlMatrix ϕ (uniformGrid Δt s.succ.val) θ))) ∧
    trajectoryGradMatvecCount 3 3 (Fintype.card (Fin 3 × Bool)) 5409 = 5409 * 44 ∧
    (let A_grid := fun m : Fin 5410 ↦ controlPulseAnsatzJetWithin I
        (cnot3RealDriftMatrix ξ ξ_cross) cnot3RealCtrlMatrix ϕ (uniformGrid Δt m.val) θ
     let table := hohoQuantumGateTableWithin I 3 3 5409 Δt cnot3TargetGate
       tripartiteGuardMatrix guardWeight (cnot3RealDriftMatrix ξ ξ_cross)
       cnot3RealCtrlMatrix ϕ θ W₀
     0 ≤ gateDiscreteCost 5409 J (hermiteGateForwardRollout 3 3 5409 Δt A_grid W₀) ∧
     ∀ k : P, HasDerivAt
       (fun s : ℝ ↦ gateDiscreteCost 5409 J (hermiteGateForwardRollout 3 3 5409 Δt
         (fun m ↦ controlPulseAnsatzJetWithin I (cnot3RealDriftMatrix ξ ξ_cross)
           cnot3RealCtrlMatrix ϕ (uniformGrid Δt m.val) (Function.update θ k s)) W₀))
       (∑ c : Fin 4, efficientTrajectoryGrad 3 3 5409 (table c)
         (fun m ch r ↦ iteratedDerivWithin r (ϕ ch k) I (uniformGrid Δt m.val))) (θ k))
private lemma exists_cnot3_bspline_hoho_witness_aux (n : ℕ) (hn : 14 ≤ n)
    {P : Type*} [Fintype P] [DecidableEq P] (equiv : P ≃ Fin 3 × Fin 3 × Bool × Fin (n + 1))
    (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ) {guardWeight : Fin 5410 → ℝ}
    (hguard : ∀ m : Fin 5410, 0 ≤ guardWeight m) :
    CNOT3Witness n equiv ξ ξ_cross guardWeight := by
  dsimp only [CNOT3Witness]; let ϕ := cnot3BSplineBasisGen ξ ξ_cross equiv
  obtain ⟨ε, hε, hball⟩ := exists_pos_ball_isUnit_cnot3_hermiteLeftOpWithin (Set.Icc (0 : ℝ) 550)
    3 5409 ((550 : ℝ) / 5409) ξ ξ_cross guardWeight ϕ
  let δ : ℝ := min (ε / 2) 0.05
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  let θ : P → ℝ := fun k ↦
    if (equiv k).1 = 0 ∧ (equiv k).2.1 = 0 ∧ (equiv k).2.2.1 = false then δ else 0
  have hθ_box : ∀ k : P, |θ k| ≤ 0.05 := fun k ↦ by
    dsimp [θ]; split_ifs
    · rw [abs_of_pos hδ_pos]; exact min_le_right _ _
    · rw [abs_zero]; norm_num
  obtain ⟨hunit, hgrad⟩ := hball θ fun k ↦ by
    dsimp [θ]; split_ifs; · rwa [abs_of_pos hδ_pos]
    · rwa [abs_zero]
  have hgrid_mem : ∀ m : Fin 5410,
      uniformGrid ((550 : ℝ) / 5409) m.val ∈ Set.Icc (0 : ℝ) 550 := fun m ↦ by
    rw [uniformGrid_def]
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (by norm_num),
      by have hm : (m.val : ℝ) ≤ 5409 := Nat.cast_le.mpr (Nat.le_of_lt_succ m.isLt); nlinarith⟩
  refine ⟨θ, ?_, hθ_box, ?_, fun m ↦ ⟨hgrid_mem m, fun i hi ↦
      iteratedDerivWithin_controlPulseAnsatz (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 550))
        (cnot3RealDriftMatrix ξ ξ_cross) cnot3RealCtrlMatrix
        (fun ch k ↦ contDiffOn_cnot3BSplineBasisGen ξ ξ_cross hn equiv ch k)
        hi (hgrid_mem m) θ⟩, hunit,
    by rw [trajectoryGradMatvecCount_eq]; norm_num, ?_, hgrad⟩
  · intro h0; have hk0 := congr_fun h0 (equiv.symm (0, 0, false, 0))
    simp only [θ, Equiv.apply_symm_apply, and_self, ↓reduceIte, Pi.zero_apply] at hk0
    exact hδ_pos.ne' hk0
  · intro t ht
    have hk0 : BSpline.clampedUniformKnot n 14 0 550 14 = 0 :=
      BSpline.clampedUniformKnot_of_le n 14 0 550 le_rfl
    have hk1 : BSpline.clampedUniformKnot n 14 0 550 (n + 1) = 550 :=
      BSpline.clampedUniformKnot_of_ge hn 0 550 (by omega)
    have hk_lt : BSpline.clampedUniformKnot n 14 0 550 14 <
        BSpline.clampedUniformKnot n 14 0 550 (n + 1) := by rw [hk0, hk1]; norm_num
    have ht_knot : t ∈ Set.Icc (BSpline.clampedUniformKnot n 14 0 550 14)
        (BSpline.clampedUniformKnot n 14 0 550 (n + 1)) := by rwa [hk0, hk1]
    refine ⟨fun K f isIm ↦ abs_bsplineEnvelope_le_of_mem_Icc
      (BSpline.monotone_clampedUniformKnot n 14 (by norm_num)) hk_lt
      (fun _ ↦ hθ_box _) ht_knot, fun h_eq ↦ ?_⟩
    have hpulse : ∀ ch : Fin 3 × Bool, linearControlPulse (ϕ ch) θ t =
        if ch = (0, false) then δ else 0 := fun ch ↦ by
      rcases ch with ⟨K, isQ⟩; by_cases hK : K = 0
      · subst hK
        have hfne : ∀ f : Fin 3, f ≠ 0 → ∀ isIm : Bool,
            (fun i : Fin (n + 1) ↦ θ (equiv.symm (0, f, isIm, i))) = 0 :=
          fun f hf _ ↦ funext fun _ ↦ by simp [θ, hf]
        have him0 : (fun i : Fin (n + 1) ↦ θ (equiv.symm (0, 0, true, i))) = 0 :=
          funext fun _ ↦ by simp [θ]
        cases isQ
        · simp only [↓reduceIte, ϕ, linearControlPulse_cnot3BSplineBasisGen_eq, Fin.sum_univ_three]
          rw [show (fun i : Fin (n + 1) ↦ θ (equiv.symm (0, 0, false, i))) = fun _ ↦ δ from
              funext fun _ ↦ by simp [θ], him0, hfne 1 (by decide) false, hfne 1 (by decide) true,
            hfne 2 (by decide) false, hfne 2 (by decide) true]
          simp only [cnot3CarrierFreq_zero, zero_mul, Real.cos_zero, Real.sin_zero,
            Bool.false_eq_true, ↓reduceIte, bsplineEnvelope_zero_param, mul_zero, add_zero,
            neg_zero, one_mul]
          exact bsplineEnvelope_const_eq
            (BSpline.monotone_clampedUniformKnot n 14 (by norm_num)) hk_lt δ ht_knot
        · simp only [Prod.mk.injEq, true_and, Bool.true_eq_false, ↓reduceIte, ϕ,
            linearControlPulse_cnot3BSplineBasisGen_eq, Fin.sum_univ_three]
          rw [him0, hfne 1 (by decide) false, hfne 1 (by decide) true,
            hfne 2 (by decide) false, hfne 2 (by decide) true]
          simp [cnot3CarrierFreq_zero]
      · have hKne : ∀ f isIm, (fun i : Fin (n + 1) ↦ θ (equiv.symm (K, f, isIm, i))) = 0 :=
          fun _ _ ↦ funext fun _ ↦ by simp [θ, hK]
        cases isQ <;> simp [Prod.mk.injEq, hK, ϕ, linearControlPulse_cnot3BSplineBasisGen_eq, hKne]
    rw [controlPulseAnsatz_def, Finset.sum_eq_single (0, false)
      (fun ch _ hne ↦ by rw [hpulse ch, ite_eq_right hne, zero_smul])
      (fun habs ↦ False.elim (habs (Finset.mem_univ _))), hpulse (0, false), ite_eq_left rfl]
      at h_eq
    exact cnot3RealCtrlMatrix_zero_false_ne_zero
      ((smul_eq_zero.mp (add_eq_left.mp h_eq)).resolve_left hδ_pos.ne')
  · rw [gateDiscreteCost_def]
    exact Finset.sum_nonneg fun m _ ↦ quantumGateStageObjective_nonneg
      cnot3TargetGate_conjTranspose_mul_self tripartiteGuardMatrix_posSemidef (hguard m) _
/-- Concrete joint intended-domain inhabitation for the 160-level tripartite CNOT3 Order-`6`
(`p = 3`, `N_T = 5409`, `T = 550`, `Δt = 550 / 5409`) gate-design problem with `P = Fin 288`
degree-`14` B-spline complex-envelope carrier-wave parameters (`16` wavelets, `1` interior knot at
`275`) and one-sided `Set.Icc 0 550` time-derivative jets. -/
theorem exists_cnot3_bspline288_hoho_witness (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ)
    {guardWeight : Fin 5410 → ℝ} (hguard : ∀ m : Fin 5410, 0 ≤ guardWeight m) :
    let Δt : ℝ := (550 : ℝ) / 5409; let I : Set ℝ := Set.Icc (0 : ℝ) 550
    let ϕ := cnot3BSplineBasis ξ ξ_cross
    let J := quantumGateStageObjective 5409 cnot3TargetGate tripartiteGuardMatrix guardWeight
    let W₀ := (realColsToComplexMatrix _ (Fin 4)).symm cnot3InitialBasis
    ∃ θ : Fin 288 → ℝ, θ ≠ 0 ∧ (∀ k : Fin 288, |θ k| ≤ (0.05 : ℝ)) ∧
      (∀ t ∈ I, (∀ K f : Fin 3, ∀ isIm : Bool,
          |bsplineEnvelope (BSpline.clampedUniformKnot 15 14 0 550) 14 15
            (fun i : Fin 16 ↦ θ (cnot3ParamEquiv.symm (K, f, isIm, i))) t| ≤ (0.05 : ℝ)) ∧
        controlPulseAnsatz (cnot3RealDriftMatrix ξ ξ_cross) cnot3RealCtrlMatrix ϕ t θ ≠
          cnot3RealDriftMatrix ξ ξ_cross) ∧
      (∀ m : Fin 5410, uniformGrid Δt m.val ∈ I ∧ ∀ i ≤ 13,
        iteratedDerivWithin i (fun s ↦ controlPulseAnsatz (cnot3RealDriftMatrix ξ ξ_cross)
            cnot3RealCtrlMatrix ϕ s θ) I (uniformGrid Δt m.val) =
          controlPulseAnsatzJetWithin I (cnot3RealDriftMatrix ξ ξ_cross)
            cnot3RealCtrlMatrix ϕ (uniformGrid Δt m.val) θ i) ∧
      (∀ n : Fin 5409, IsUnit (1 - hermiteLeftOp 3 3 Δt (controlPulseAnsatzJetWithin I
        (cnot3RealDriftMatrix ξ ξ_cross) cnot3RealCtrlMatrix ϕ (uniformGrid Δt n.succ.val) θ))) ∧
      trajectoryGradMatvecCount 3 3 (Fintype.card (Fin 3 × Bool)) 5409 = 5409 * 44 ∧
      (let A_grid := fun m : Fin 5410 ↦ controlPulseAnsatzJetWithin I
          (cnot3RealDriftMatrix ξ ξ_cross) cnot3RealCtrlMatrix ϕ (uniformGrid Δt m.val) θ
       let table := hohoQuantumGateTableWithin I 3 3 5409 Δt cnot3TargetGate
         tripartiteGuardMatrix guardWeight (cnot3RealDriftMatrix ξ ξ_cross)
         cnot3RealCtrlMatrix ϕ θ W₀
       0 ≤ gateDiscreteCost 5409 J (hermiteGateForwardRollout 3 3 5409 Δt A_grid W₀) ∧
       ∀ k : Fin 288, HasDerivAt
         (fun s : ℝ ↦ gateDiscreteCost 5409 J (hermiteGateForwardRollout 3 3 5409 Δt
           (fun m ↦ controlPulseAnsatzJetWithin I (cnot3RealDriftMatrix ξ ξ_cross)
             cnot3RealCtrlMatrix ϕ (uniformGrid Δt m.val) (Function.update θ k s)) W₀))
         (∑ c : Fin 4, efficientTrajectoryGrad 3 3 5409 (table c)
           (fun m ch r ↦ iteratedDerivWithin r (ϕ ch k) I (uniformGrid Δt m.val))) (θ k)) :=
  exists_cnot3_bspline_hoho_witness_aux 15 (by omega) cnot3ParamEquiv ξ ξ_cross hguard
/-- Reduced `270`-parameter (`3 × 3 × 2 × 15 = 270`, `15` degree-`14` clamped B-spline wavelets
with `0` interior knots) complex-envelope carrier-wave HOHO witness on `Set.Icc 0 550`, preserving
the `270`-parameter specialization with one-sided domain time-derivative jets. -/
theorem exists_cnot3_bspline270_hoho_witness (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ)
    {guardWeight : Fin 5410 → ℝ} (hguard : ∀ m : Fin 5410, 0 ≤ guardWeight m) :
    let Δt : ℝ := (550 : ℝ) / 5409; let I : Set ℝ := Set.Icc (0 : ℝ) 550
    let equiv270 : Fin 270 ≃ Fin 3 × Fin 3 × Bool × Fin 15 :=
      (Equiv.prodCongr (.refl _) ((Equiv.prodCongr (.refl _)
        ((Equiv.prodCongr finTwoEquiv.symm (.refl _)).trans
          (finProdFinEquiv : Fin 2 × _ ≃ Fin 30))).trans
        (finProdFinEquiv : Fin 3 × _ ≃ Fin 90))).trans
        (finProdFinEquiv : Fin 3 × _ ≃ Fin 270) |>.symm
    let ϕ270 : (Fin 3 × Bool) → Fin 270 → ℝ → ℝ := fun ch k t ↦
      let idx := equiv270 k
      if idx.1 = ch.1 then
        (match ch.2, idx.2.2.1 with
          | false, false => Real.cos (cnot3CarrierFreq ξ ξ_cross ch.1 idx.2.1 * t)
          | false, true => -Real.sin (cnot3CarrierFreq ξ ξ_cross ch.1 idx.2.1 * t)
          | true, false => Real.sin (cnot3CarrierFreq ξ ξ_cross ch.1 idx.2.1 * t)
          | true, true => Real.cos (cnot3CarrierFreq ξ ξ_cross ch.1 idx.2.1 * t)) *
          BSpline.clampedBasis (BSpline.clampedUniformKnot 14 14 0 550) 14 14 idx.2.2.2.val t
      else 0
    let J := quantumGateStageObjective 5409 cnot3TargetGate tripartiteGuardMatrix guardWeight
    let W₀ := (realColsToComplexMatrix _ (Fin 4)).symm cnot3InitialBasis
    ∃ θ : Fin 270 → ℝ, θ ≠ 0 ∧ (∀ k : Fin 270, |θ k| ≤ (0.05 : ℝ)) ∧
      (∀ t ∈ I, (∀ K f : Fin 3, ∀ isIm : Bool,
          |bsplineEnvelope (BSpline.clampedUniformKnot 14 14 0 550) 14 14
            (fun i : Fin 15 ↦ θ (equiv270.symm (K, f, isIm, i))) t| ≤ (0.05 : ℝ)) ∧
        controlPulseAnsatz (cnot3RealDriftMatrix ξ ξ_cross) cnot3RealCtrlMatrix ϕ270 t θ ≠
          cnot3RealDriftMatrix ξ ξ_cross) ∧
      (∀ m : Fin 5410, uniformGrid Δt m.val ∈ I ∧ ∀ i ≤ 13,
        iteratedDerivWithin i (fun s ↦ controlPulseAnsatz (cnot3RealDriftMatrix ξ ξ_cross)
            cnot3RealCtrlMatrix ϕ270 s θ) I (uniformGrid Δt m.val) =
          controlPulseAnsatzJetWithin I (cnot3RealDriftMatrix ξ ξ_cross)
            cnot3RealCtrlMatrix ϕ270 (uniformGrid Δt m.val) θ i) ∧
      (∀ n : Fin 5409, IsUnit (1 - hermiteLeftOp 3 3 Δt (controlPulseAnsatzJetWithin I
        (cnot3RealDriftMatrix ξ ξ_cross) cnot3RealCtrlMatrix ϕ270 (uniformGrid Δt n.succ.val) θ))) ∧
      trajectoryGradMatvecCount 3 3 (Fintype.card (Fin 3 × Bool)) 5409 = 5409 * 44 ∧
      (let A_grid := fun m : Fin 5410 ↦ controlPulseAnsatzJetWithin I
          (cnot3RealDriftMatrix ξ ξ_cross) cnot3RealCtrlMatrix ϕ270 (uniformGrid Δt m.val) θ
       let table := hohoQuantumGateTableWithin I 3 3 5409 Δt cnot3TargetGate
         tripartiteGuardMatrix guardWeight (cnot3RealDriftMatrix ξ ξ_cross)
         cnot3RealCtrlMatrix ϕ270 θ W₀
       0 ≤ gateDiscreteCost 5409 J (hermiteGateForwardRollout 3 3 5409 Δt A_grid W₀) ∧
       ∀ k : Fin 270, HasDerivAt
         (fun s : ℝ ↦ gateDiscreteCost 5409 J (hermiteGateForwardRollout 3 3 5409 Δt
           (fun m ↦ controlPulseAnsatzJetWithin I (cnot3RealDriftMatrix ξ ξ_cross)
             cnot3RealCtrlMatrix ϕ270 (uniformGrid Δt m.val) (Function.update θ k s)) W₀))
         (∑ c : Fin 4, efficientTrajectoryGrad 3 3 5409 (table c)
           (fun m ch r ↦ iteratedDerivWithin r (ϕ270 ch k) I (uniformGrid Δt m.val))) (θ k)) :=
  exists_cnot3_bspline_hoho_witness_aux 14 (le_refl 14) _ ξ ξ_cross hguard
end TripartiteCNOT3HOHO

end Papers.arxiv_2505_09857
