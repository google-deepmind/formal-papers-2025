module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Qifan Chen, Zhongshu Xu, Jinjin Zhang, Dongbin Xiu, "Targeted Digital Twin via Flow
Map Learning and Its Application to Fluid Dynamics", arXiv:2510.07549 (v1),
https://arxiv.org/abs/2510.07549v1. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

import PaperLib.NumericalAnalysis.NeuralNetwork.Parallelization
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Papers.arxiv_2510_07549.DiscreteFramework

import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Targeted Digital Twin Training, Multi-Step Loss, and Neural Architecture (`arXiv:2510.07549v1`)

Formalization of Sections 3.2 and 3.3 of Qifan Chen, Zhongshu Xu, Jinjin Zhang, and Dongbin Xiu,
*Targeted Digital Twin via Flow Map Learning and Its Application to Fluid Dynamics*
(`arXiv:2510.07549v1`, `main.tex` lines 382–529, strictly before
`\end{document}`, together with Fig. 2 in `DT_DNN_1.pdf`).

## Main declarations

* `Papers.arxiv_2510_07549.ParameterPartition.explicitParam_def`,
  `Papers.arxiv_2510_07549.ParameterPartition.hiddenParam_def`,
  `Papers.arxiv_2510_07549.emptyExplicitPartition`: API lemmas and canonical partition
  decomposing full digital twin and QoI parameters `(p, q)` into explicit parameters `γ` and
  hidden parameters `\hat{γ}`.
* `Papers.arxiv_2510_07549.burstLength_def`, `Papers.arxiv_2510_07549.burstLength_ge`: QoI
  burst length `n_L = (n_M + 1) + n_R` and lower bound `n_M + 2 ≤ n_L` for `1 ≤ n_R`.
* `Papers.arxiv_2510_07549.TrajectoryEnsemble.totalForwardSteps_def`,
  `Papers.arxiv_2510_07549.TrajectoryEnsemble.inDomains_def`,
  `Papers.arxiv_2510_07549.TrajectoryEnsemble.inDomains_iff`,
  `Papers.arxiv_2510_07549.collectQoITrajectories_def`: API lemmas for the full digital twin
  simulation ensemble (`N_sim ≥ 1`, `N_step ≥ n_M + 2`), domain membership, total forward-step
  cost `N_sim * N_step`, and QoI trajectory archive `\mathcal{Q}`.
* `Papers.arxiv_2510_07549.BurstArchive.totalCount_def`,
  `Papers.arxiv_2510_07549.BurstArchive.initWindow_def`,
  `Papers.arxiv_2510_07549.extractBurstArchive_def`: API lemmas for the QoI burst training
  dataset `\mathcal{D}` of cardinality `N_data = n_B * N_sim`.
* `Papers.arxiv_2510_07549.recurrentRollout_def`,
  `Papers.arxiv_2510_07549.recurrentRollout_of_le`,
  `Papers.arxiv_2510_07549.recurrentRollout_add_one`,
  `Papers.arxiv_2510_07549.oneStepBurstLoss_def`,
  `Papers.arxiv_2510_07549.stepBurstLoss_def`,
  `Papers.arxiv_2510_07549.multiStepBurstLoss_def`,
  `Papers.arxiv_2510_07549.oneStepBurstLoss_nonneg`,
  `Papers.arxiv_2510_07549.stepBurstLoss_nonneg`,
  `Papers.arxiv_2510_07549.multiStepBurstLoss_nonneg`,
  `Papers.arxiv_2510_07549.multiStepBurstLoss_one_eq_oneStepBurstLoss`,
  `Papers.arxiv_2510_07549.multiStepBurstLoss_eq_zero_iff`: API lemmas for recurrent multi-step
  rollout (Eq. (19)), one-step loss `\mathcal{L}_1`, `k`-step mismatch loss
  `\mathcal{L}_k`, multi-step recurrent loss `\mathcal{L}`,
  reduction `n_R = 1` to `\mathcal{L}_1`, and exact zero-loss characterization.
* `Papers.arxiv_2510_07549.recurrentRollout_lipschitz_error_bound`: discrete multi-step Grönwall
  stability bound `‖recurrentRollout G init γ θ m - V m‖ ≤ δ * ∑ i < m - n_M, (max 1 L)^i`
  for `L`-Lipschitz memory propagators with one-step defect `≤ δ`.
* `Papers.arxiv_2510_07549.packMemoryInput_def`, `Papers.arxiv_2510_07549.memoryInputEquiv`,
  `Papers.arxiv_2510_07549.NeuralTDT.eval_def`,
  `Papers.arxiv_2510_07549.NeuralTDT.toMemoryForecaster_def`,
  `Papers.arxiv_2510_07549.NeuralTDT.contDiff_eval_sigmoid`,
  `Papers.arxiv_2510_07549.NeuralTDT.contDiff_eval_tanh`,
  `Papers.arxiv_2510_07549.exists_neuralTDT_sigmoid_approx_compact`: API lemmas for the deep
  neural network targeted digital twin architecture (`Eq. (24)`, Fig. 2 `DT_DNN_1.pdf`),
  `C^∞` smoothness under logistic sigmoid and hyperbolic tangent activations, and vector-valued
  compact universal approximation theorem.
* `Papers.arxiv_2510_07549.predictiveRollout_eq_recurrentRollout`,
  `Papers.arxiv_2510_07549.neuralTDT_rollout_eq_recurrentRollout`,
  `Papers.arxiv_2510_07549.oscillatorParamPartition`,
  `Papers.arxiv_2510_07549.oscillatorTrajectoryEnsemble`,
  `Papers.arxiv_2510_07549.oscillatorTrajectoryArchive`,
  `Papers.arxiv_2510_07549.oscillatorBurstArchive`,
  `Papers.arxiv_2510_07549.oscillatorNeuralTDT`,
  `Papers.arxiv_2510_07549.oscillatorTrainingWitness_nondegenerate`: predictive rollout
  equivalence and non-degenerate 2D damped rotational oscillator witness
  instantiating every custom structure.

## Source correspondence

* Section 3.2:
  `Papers.arxiv_2510_07549.ParameterPartition.explicitParam_def`,
  `Papers.arxiv_2510_07549.ParameterPartition.hiddenParam_def`,
  `Papers.arxiv_2510_07549.emptyExplicitPartition`.
* Section 3.2.1:
  `Papers.arxiv_2510_07549.TrajectoryEnsemble.totalForwardSteps_def`,
  `Papers.arxiv_2510_07549.TrajectoryEnsemble.inDomains_def`,
  `Papers.arxiv_2510_07549.collectQoITrajectories_def`.
* Section 3.2.2 (`Eq. (16)`, Eq. (19),
  Fig. 2 `DT_DNN_1.pdf`): `Papers.arxiv_2510_07549.burstLength_def`,
  `Papers.arxiv_2510_07549.burstLength_ge`,
  `Papers.arxiv_2510_07549.BurstArchive.totalCount_def`,
  `Papers.arxiv_2510_07549.extractBurstArchive_def`,
  `Papers.arxiv_2510_07549.recurrentRollout_def`,
  `Papers.arxiv_2510_07549.oneStepBurstLoss_def`,
  `Papers.arxiv_2510_07549.stepBurstLoss_def`,
  `Papers.arxiv_2510_07549.multiStepBurstLoss_def`,
  `Papers.arxiv_2510_07549.multiStepBurstLoss_one_eq_oneStepBurstLoss`,
  `Papers.arxiv_2510_07549.multiStepBurstLoss_eq_zero_iff`,
  `Papers.arxiv_2510_07549.recurrentRollout_lipschitz_error_bound`,
  `Papers.arxiv_2510_07549.NeuralTDT.eval_def`,
  `Papers.arxiv_2510_07549.NeuralTDT.toMemoryForecaster_def`,
  `Papers.arxiv_2510_07549.NeuralTDT.contDiff_eval_sigmoid`,
  `Papers.arxiv_2510_07549.NeuralTDT.contDiff_eval_tanh`,
  `Papers.arxiv_2510_07549.exists_neuralTDT_sigmoid_approx_compact`.
* Section 3.3:
  `Papers.arxiv_2510_07549.predictiveRollout_eq_recurrentRollout`,
  `Papers.arxiv_2510_07549.neuralTDT_rollout_eq_recurrentRollout`,
  `Papers.arxiv_2510_07549.oscillatorNeuralTDT`,
  `Papers.arxiv_2510_07549.oscillatorTrainingWitness_nondegenerate`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_07549

/-! ### 1. Parameter Partition into Explicit and Hidden Parameters -/

namespace ParameterPartition

/-- Definitional unfolding of `ParameterPartition.explicitParam`. -/
theorem explicitParam_def {N_p N_q n_γ n_hat : ℕ}
    (part : ParameterPartition N_p N_q n_γ n_hat)
    (p : EuclideanSpace ℝ (Fin N_p)) (q : EuclideanSpace ℝ (Fin N_q)) :
    part.explicitParam p q = (part.equiv (p, q)).1 := rfl

@[simp, grind =]
theorem explicitParam_apply {N_p N_q n_γ n_hat : ℕ}
    (part : ParameterPartition N_p N_q n_γ n_hat)
    (p : EuclideanSpace ℝ (Fin N_p)) (q : EuclideanSpace ℝ (Fin N_q)) :
    part.explicitParam p q = (part.equiv (p, q)).1 := rfl

/-- Definitional unfolding of `ParameterPartition.hiddenParam`. -/
theorem hiddenParam_def {N_p N_q n_γ n_hat : ℕ}
    (part : ParameterPartition N_p N_q n_γ n_hat)
    (p : EuclideanSpace ℝ (Fin N_p)) (q : EuclideanSpace ℝ (Fin N_q)) :
    part.hiddenParam p q = (part.equiv (p, q)).2 := rfl

@[simp, grind =]
theorem hiddenParam_apply {N_p N_q n_γ n_hat : ℕ}
    (part : ParameterPartition N_p N_q n_γ n_hat)
    (p : EuclideanSpace ℝ (Fin N_p)) (q : EuclideanSpace ℝ (Fin N_q)) :
    part.hiddenParam p q = (part.equiv (p, q)).2 := rfl

end ParameterPartition

/-- Canonical parameter partition with no explicit parameters (`n_γ = 0`), placing all
parameters `(p, q)` into the hidden component `ℝ^{N_p + N_q}`. -/
@[expose] noncomputable def emptyExplicitPartition (N_p N_q : ℕ) :
    ParameterPartition N_p N_q 0 (N_p + N_q) where
  equiv :=
    { toFun := fun pq ↦ (0, WithLp.toLp 2 (Fin.append pq.1.ofLp pq.2.ofLp))
      invFun := fun zw ↦
        (WithLp.toLp 2 (fun i ↦ zw.2.ofLp (Fin.castAdd N_q i)),
         WithLp.toLp 2 (fun j ↦ zw.2.ofLp (Fin.natAdd N_p j)))
      left_inv := fun pq ↦ by
        ext i <;> simp
      right_inv := fun zw ↦ by
        ext i
        · exact Fin.elim0 i
        · refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;> simp
      map_add' := fun pq₁ pq₂ ↦ by
        ext i
        · simp
        · refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;> simp
      map_smul' := fun c pq ↦ by
        ext i
        · simp
        · refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;> simp
      continuous_toFun := by
        have h1 :
            Continuous (fun pq : EuclideanSpace ℝ (Fin N_p) × EuclideanSpace ℝ (Fin N_q) ↦
              pq.1.ofLp) :=
          (PiLp.continuous_ofLp 2 _).comp continuous_fst
        have h2 :
            Continuous (fun pq : EuclideanSpace ℝ (Fin N_p) × EuclideanSpace ℝ (Fin N_q) ↦
              pq.2.ofLp) :=
          (PiLp.continuous_ofLp 2 _).comp continuous_snd
        refine Continuous.prodMk continuous_const ?_
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
        have h_eq :
            (fun pq : EuclideanSpace ℝ (Fin N_p) × EuclideanSpace ℝ (Fin N_q) ↦
              Fin.append pq.1.ofLp pq.2.ofLp i) =
            Fin.addCases (fun i₁ pq ↦ pq.1.ofLp i₁) (fun i₂ pq ↦ pq.2.ofLp i₂) i := by
          refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;> ext pq <;> simp
        rw [h_eq]
        refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
        · rw [Fin.addCases_left]
          exact (continuous_apply i₁).comp h1
        · rw [Fin.addCases_right]
          exact (continuous_apply i₂).comp h2
      continuous_invFun := by
        refine Continuous.prodMk ?_ ?_
        · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
          exact (PiLp.continuous_apply 2 _ (Fin.castAdd N_q i)).comp continuous_snd
        · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
          exact (PiLp.continuous_apply 2 _ (Fin.natAdd N_p j)).comp continuous_snd }

/-- Evaluation formula for `emptyExplicitPartition`. -/
theorem emptyExplicitPartition_def (N_p N_q : ℕ)
    (p : EuclideanSpace ℝ (Fin N_p)) (q : EuclideanSpace ℝ (Fin N_q)) :
    (emptyExplicitPartition N_p N_q).equiv (p, q) =
      (0, WithLp.toLp 2 (Fin.append p.ofLp q.ofLp)) := rfl

@[grind =]
theorem emptyExplicitPartition_explicitParam (N_p N_q : ℕ)
    (p : EuclideanSpace ℝ (Fin N_p)) (q : EuclideanSpace ℝ (Fin N_q)) :
    (emptyExplicitPartition N_p N_q).explicitParam p q = 0 := rfl

@[grind =]
theorem emptyExplicitPartition_hiddenParam (N_p N_q : ℕ)
    (p : EuclideanSpace ℝ (Fin N_p)) (q : EuclideanSpace ℝ (Fin N_q)) :
    (emptyExplicitPartition N_p N_q).hiddenParam p q =
      WithLp.toLp 2 (Fin.append p.ofLp q.ofLp) := rfl

/-! ### 2. Full DT Simulation Ensemble, QoI Trajectory Archive, and Burst Dataset -/

/-- Definitional unfolding of `burstLength`. -/
theorem burstLength_def (n_M n_R : ℕ) : burstLength n_M n_R = (n_M + 1) + n_R := rfl

@[simp, grind =]
theorem burstLength_apply (n_M n_R : ℕ) : burstLength n_M n_R = (n_M + 1) + n_R := rfl

/-- For `1 ≤ n_R`, a QoI burst has at least `n_M + 2` entries. -/
theorem burstLength_ge {n_M n_R : ℕ} (hnR : 1 ≤ n_R) : n_M + 2 ≤ burstLength n_M n_R := by
  rw [burstLength_def]
  omega

namespace TrajectoryEnsemble

/-- Definitional unfolding of `TrajectoryEnsemble.totalForwardSteps`. -/
theorem totalForwardSteps_def {N_U N_p N_q n_M N_sim N_step : ℕ}
    (ens : TrajectoryEnsemble N_U N_p N_q n_M N_sim N_step) :
    ens.totalForwardSteps = N_sim * N_step := rfl

@[simp, grind =]
theorem totalForwardSteps_apply {N_U N_p N_q n_M N_sim N_step : ℕ}
    (ens : TrajectoryEnsemble N_U N_p N_q n_M N_sim N_step) :
    ens.totalForwardSteps = N_sim * N_step := rfl

/-- Definitional unfolding of `TrajectoryEnsemble.InDomains`. -/
theorem inDomains_def {N_U N_p N_q n_M N_sim N_step : ℕ}
    (ens : TrajectoryEnsemble N_U N_p N_q n_M N_sim N_step)
    (I_U : Set (EuclideanSpace ℝ (Fin N_U)))
    (I_P : Set (EuclideanSpace ℝ (Fin N_p)))
    (I_Q : Set (EuclideanSpace ℝ (Fin N_q))) :
    ens.InDomains I_U I_P I_Q ↔
      (∀ j : Fin N_sim, ens.initStates j ∈ I_U) ∧
      (∀ j : Fin N_sim, ens.sysParams j ∈ I_P) ∧
      (∀ j : Fin N_sim, ens.qoiParams j ∈ I_Q) := by
  have _ := ens.initStates
  exact Iff.rfl

@[grind =]
theorem inDomains_iff {N_U N_p N_q n_M N_sim N_step : ℕ}
    (ens : TrajectoryEnsemble N_U N_p N_q n_M N_sim N_step)
    (I_U : Set (EuclideanSpace ℝ (Fin N_U)))
    (I_P : Set (EuclideanSpace ℝ (Fin N_p)))
    (I_Q : Set (EuclideanSpace ℝ (Fin N_q))) :
    ens.InDomains I_U I_P I_Q ↔
      (∀ j : Fin N_sim, ens.initStates j ∈ I_U) ∧
      (∀ j : Fin N_sim, ens.sysParams j ∈ I_P) ∧
      (∀ j : Fin N_sim, ens.qoiParams j ∈ I_Q) :=
  inDomains_def ens I_U I_P I_Q

end TrajectoryEnsemble

/-- Definitional unfolding of `collectQoITrajectories`. -/
theorem collectQoITrajectories_def {N_U N_p N_q n_v n_γ n_hat n_M N_sim N_step : ℕ}
    (twin : DiscreteFullTwin N_U N_p) (qoi : DiscreteQoIMap N_U n_v N_q)
    (part : ParameterPartition N_p N_q n_γ n_hat)
    (ens : TrajectoryEnsemble N_U N_p N_q n_M N_sim N_step) :
    collectQoITrajectories twin qoi part ens =
      { trajectories := fun j step ↦
          inducedQoISequence twin qoi
            (ens.initStates j) (ens.sysParams j) (ens.qoiParams j) step.val
        explicitParams := fun j ↦ part.explicitParam (ens.sysParams j) (ens.qoiParams j) } := rfl

@[simp, grind =]
theorem collectQoITrajectories_trajectories {N_U N_p N_q n_v n_γ n_hat n_M N_sim N_step : ℕ}
    (twin : DiscreteFullTwin N_U N_p) (qoi : DiscreteQoIMap N_U n_v N_q)
    (part : ParameterPartition N_p N_q n_γ n_hat)
    (ens : TrajectoryEnsemble N_U N_p N_q n_M N_sim N_step)
    (j : Fin N_sim) (step : Fin (N_step + 1)) :
    (collectQoITrajectories twin qoi part ens).trajectories j step =
      inducedQoISequence twin qoi
        (ens.initStates j) (ens.sysParams j) (ens.qoiParams j) step.val := rfl

@[simp, grind =]
theorem collectQoITrajectories_explicitParams {N_U N_p N_q n_v n_γ n_hat n_M N_sim N_step : ℕ}
    (twin : DiscreteFullTwin N_U N_p) (qoi : DiscreteQoIMap N_U n_v N_q)
    (part : ParameterPartition N_p N_q n_γ n_hat)
    (ens : TrajectoryEnsemble N_U N_p N_q n_M N_sim N_step) (j : Fin N_sim) :
    (collectQoITrajectories twin qoi part ens).explicitParams j =
      part.explicitParam (ens.sysParams j) (ens.qoiParams j) := rfl

namespace BurstArchive

/-- Definitional unfolding of `BurstArchive.totalCount`. -/
theorem totalCount_def {n_v n_M n_R n_γ n_B N_sim : ℕ}
    (arch : BurstArchive n_v n_M n_R n_γ n_B N_sim) :
    arch.totalCount = n_B * N_sim := rfl

@[simp, grind =]
theorem totalCount_apply {n_v n_M n_R n_γ n_B N_sim : ℕ}
    (arch : BurstArchive n_v n_M n_R n_γ n_B N_sim) :
    arch.totalCount = n_B * N_sim := rfl

/-- Definitional unfolding of `BurstArchive.initWindow`. -/
theorem initWindow_def {n_v n_M n_R n_γ n_B N_sim : ℕ}
    (arch : BurstArchive n_v n_M n_R n_γ n_B N_sim) (j : Fin (n_B * N_sim))
    (i : Fin (n_M + 1)) :
    arch.initWindow j i = arch.bursts j ⟨i.val, by rw [burstLength_def]; omega⟩ := rfl

@[simp, grind =]
theorem initWindow_apply {n_v n_M n_R n_γ n_B N_sim : ℕ}
    (arch : BurstArchive n_v n_M n_R n_γ n_B N_sim) (j : Fin (n_B * N_sim))
    (i : Fin (n_M + 1)) :
    arch.initWindow j i = arch.bursts j ⟨i.val, by rw [burstLength_def]; omega⟩ := rfl

end BurstArchive

/-- Definitional unfolding of `extractBurstArchive`. -/
theorem extractBurstArchive_def {n_v n_γ N_sim N_step : ℕ}
    (arch : TrajectoryArchive n_v n_γ N_sim N_step) (n_M n_R n_B : ℕ)
    (offsets : Fin N_sim → Fin n_B → ℕ)
    (hoff : ∀ s b, offsets s b + burstLength n_M n_R ≤ N_step + 1) :
    extractBurstArchive arch n_M n_R n_B offsets hoff =
      { bursts := fun idx k ↦
          let bs := finProdFinEquiv.symm idx
          arch.trajectories bs.2 ⟨offsets bs.2 bs.1 + k.val, by have := hoff bs.2 bs.1; omega⟩
        explicitParams := fun idx ↦
          arch.explicitParams (finProdFinEquiv.symm idx).2 } := rfl

@[simp, grind =]
theorem extractBurstArchive_bursts {n_v n_γ N_sim N_step : ℕ}
    (arch : TrajectoryArchive n_v n_γ N_sim N_step) (n_M n_R n_B : ℕ)
    (offsets : Fin N_sim → Fin n_B → ℕ)
    (hoff : ∀ s b, offsets s b + burstLength n_M n_R ≤ N_step + 1)
    (b : Fin n_B) (s : Fin N_sim) (k : Fin (burstLength n_M n_R)) :
    (extractBurstArchive arch n_M n_R n_B offsets hoff).bursts (finProdFinEquiv (b, s)) k =
      arch.trajectories s ⟨offsets s b + k.val, by have := hoff s b; omega⟩ := by
  simp only [extractBurstArchive_def arch, Equiv.symm_apply_apply]

@[simp, grind =]
theorem extractBurstArchive_explicitParams {n_v n_γ N_sim N_step : ℕ}
    (arch : TrajectoryArchive n_v n_γ N_sim N_step) (n_M n_R n_B : ℕ)
    (offsets : Fin N_sim → Fin n_B → ℕ)
    (hoff : ∀ s b, offsets s b + burstLength n_M n_R ≤ N_step + 1)
    (b : Fin n_B) (s : Fin N_sim) :
    (extractBurstArchive arch n_M n_R n_B offsets hoff).explicitParams
        (finProdFinEquiv (b, s)) =
      arch.explicitParams s := by
  rw [extractBurstArchive_def arch]
  dsimp only
  rw [Equiv.symm_apply_apply]

/-! ### 3. Recurrent Rollout, Multi-Step Burst Losses, and Grönwall Stability -/

/-- Definitional unfolding of `recurrentRollout`. -/
theorem recurrentRollout_def {n_v n_M n_γ : ℕ} {Θ : Type*}
    (G : (Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) →
      EuclideanSpace ℝ (Fin n_γ) → Θ → EuclideanSpace ℝ (Fin n_v))
    (init : Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v))
    (γ : EuclideanSpace ℝ (Fin n_γ)) (θ : Θ) (m : ℕ) :
    recurrentRollout G init γ θ m =
      MemoryForecaster.rollout ⟨fun hist g ↦ G hist g θ⟩ init γ m := rfl

/-- Within the initial window `k ≤ n_M`, `recurrentRollout` equals `init k` (`Eq. (19)`). -/
@[simp, grind =]
theorem recurrentRollout_of_le {n_v n_M n_γ : ℕ} {Θ : Type*}
    (G : (Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) →
      EuclideanSpace ℝ (Fin n_γ) → Θ → EuclideanSpace ℝ (Fin n_v))
    (init : Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v))
    (γ : EuclideanSpace ℝ (Fin n_γ)) (θ : Θ) {k : ℕ} (hk : k ≤ n_M) :
    recurrentRollout G init γ θ k = init ⟨k, Nat.lt_succ_of_le hk⟩ :=
  MemoryForecaster.rollout_of_le ⟨fun hist g ↦ G hist g θ⟩ init γ hk

/-- For `n_M ≤ n`, `recurrentRollout` advances via `G` applied to the descending memory window
`(\widetilde{V}_n, ..., \widetilde{V}_{n - n_M})` (`Eq. (19)`). -/
@[simp, grind =]
theorem recurrentRollout_add_one {n_v n_M n_γ : ℕ} {Θ : Type*}
    (G : (Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) →
      EuclideanSpace ℝ (Fin n_γ) → Θ → EuclideanSpace ℝ (Fin n_v))
    (init : Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v))
    (γ : EuclideanSpace ℝ (Fin n_γ)) (θ : Θ) {n : ℕ} (hn : n_M ≤ n) :
    recurrentRollout G init γ θ (n + 1) =
      G (fun k : Fin (n_M + 1) ↦ recurrentRollout G init γ θ (n - k.val)) γ θ :=
  MemoryForecaster.rollout_add_one ⟨fun hist g ↦ G hist g θ⟩ init γ hn

/-- Definitional unfolding of `oneStepBurstLoss`. -/
theorem oneStepBurstLoss_def {n_v n_M n_R n_γ n_B N_sim : ℕ} {Θ : Type*}
    (arch : BurstArchive n_v n_M n_R n_γ n_B N_sim)
    (G : (Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) →
      EuclideanSpace ℝ (Fin n_γ) → Θ → EuclideanSpace ℝ (Fin n_v))
    (θ : Θ) (hnR : 1 ≤ n_R) :
    oneStepBurstLoss arch G θ hnR =
      (∑ j : Fin (n_B * N_sim),
        ‖arch.bursts j ⟨n_M + 1, by rw [burstLength_def]; omega⟩ -
          G (fun i : Fin (n_M + 1) ↦
              arch.initWindow j ⟨n_M - i.val, Nat.sub_lt_succ n_M i.val⟩)
            (arch.explicitParams j) θ‖ ^ 2) /
        ((n_B * N_sim : ℕ) : ℝ) := rfl

@[simp, grind =]
theorem oneStepBurstLoss_apply {n_v n_M n_R n_γ n_B N_sim : ℕ} {Θ : Type*}
    (arch : BurstArchive n_v n_M n_R n_γ n_B N_sim)
    (G : (Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) →
      EuclideanSpace ℝ (Fin n_γ) → Θ → EuclideanSpace ℝ (Fin n_v))
    (θ : Θ) (hnR : 1 ≤ n_R) :
    oneStepBurstLoss arch G θ hnR =
      (∑ j : Fin (n_B * N_sim),
        ‖arch.bursts j ⟨n_M + 1, by rw [burstLength_def]; omega⟩ -
          G (fun i : Fin (n_M + 1) ↦
              arch.initWindow j ⟨n_M - i.val, Nat.sub_lt_succ n_M i.val⟩)
            (arch.explicitParams j) θ‖ ^ 2) /
        ((n_B * N_sim : ℕ) : ℝ) := rfl

/-- Definitional unfolding of `stepBurstLoss`. -/
theorem stepBurstLoss_def {n_v n_M n_R n_γ n_B N_sim : ℕ} {Θ : Type*}
    (arch : BurstArchive n_v n_M n_R n_γ n_B N_sim)
    (G : (Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) →
      EuclideanSpace ℝ (Fin n_γ) → Θ → EuclideanSpace ℝ (Fin n_v))
    (θ : Θ) (k : ℕ) (hk1 : 1 ≤ k) (hkR : k ≤ n_R) :
    stepBurstLoss arch G θ k hk1 hkR =
      (∑ j : Fin (n_B * N_sim),
        ‖arch.bursts j ⟨n_M + k, by rw [burstLength_def]; omega⟩ -
          recurrentRollout G (arch.initWindow j) (arch.explicitParams j) θ (n_M + k)‖ ^ 2) /
        ((n_B * N_sim : ℕ) : ℝ) := rfl

@[simp, grind =]
theorem stepBurstLoss_apply {n_v n_M n_R n_γ n_B N_sim : ℕ} {Θ : Type*}
    (arch : BurstArchive n_v n_M n_R n_γ n_B N_sim)
    (G : (Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) →
      EuclideanSpace ℝ (Fin n_γ) → Θ → EuclideanSpace ℝ (Fin n_v))
    (θ : Θ) (k : ℕ) (hk1 : 1 ≤ k) (hkR : k ≤ n_R) :
    stepBurstLoss arch G θ k hk1 hkR =
      (∑ j : Fin (n_B * N_sim),
        ‖arch.bursts j ⟨n_M + k, by rw [burstLength_def]; omega⟩ -
          recurrentRollout G (arch.initWindow j) (arch.explicitParams j) θ (n_M + k)‖ ^ 2) /
        ((n_B * N_sim : ℕ) : ℝ) := rfl

/-- Definitional unfolding of `multiStepBurstLoss`. -/
theorem multiStepBurstLoss_def {n_v n_M n_R n_γ n_B N_sim : ℕ} {Θ : Type*}
    (arch : BurstArchive n_v n_M n_R n_γ n_B N_sim)
    (G : (Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) →
      EuclideanSpace ℝ (Fin n_γ) → Θ → EuclideanSpace ℝ (Fin n_v))
    (θ : Θ) :
    multiStepBurstLoss arch G θ =
      (∑ k : Fin n_R,
        stepBurstLoss arch G θ (k.val + 1) (Nat.succ_pos k.val) k.isLt) / (n_R : ℝ) := rfl

@[simp, grind =]
theorem multiStepBurstLoss_apply {n_v n_M n_R n_γ n_B N_sim : ℕ} {Θ : Type*}
    (arch : BurstArchive n_v n_M n_R n_γ n_B N_sim)
    (G : (Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) →
      EuclideanSpace ℝ (Fin n_γ) → Θ → EuclideanSpace ℝ (Fin n_v))
    (θ : Θ) :
    multiStepBurstLoss arch G θ =
      (∑ k : Fin n_R,
        stepBurstLoss arch G θ (k.val + 1) (Nat.succ_pos k.val) k.isLt) / (n_R : ℝ) := rfl

/-- Non-negativity of `oneStepBurstLoss`. -/
theorem oneStepBurstLoss_nonneg {n_v n_M n_R n_γ n_B N_sim : ℕ} {Θ : Type*}
    (arch : BurstArchive n_v n_M n_R n_γ n_B N_sim)
    (G : (Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) →
      EuclideanSpace ℝ (Fin n_γ) → Θ → EuclideanSpace ℝ (Fin n_v))
    (θ : Θ) (hnR : 1 ≤ n_R) : 0 ≤ oneStepBurstLoss arch G θ hnR := by
  rw [oneStepBurstLoss_apply arch]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Non-negativity of `stepBurstLoss`. -/
theorem stepBurstLoss_nonneg {n_v n_M n_R n_γ n_B N_sim : ℕ} {Θ : Type*}
    (arch : BurstArchive n_v n_M n_R n_γ n_B N_sim)
    (G : (Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) →
      EuclideanSpace ℝ (Fin n_γ) → Θ → EuclideanSpace ℝ (Fin n_v))
    (θ : Θ) (k : ℕ) (hk1 : 1 ≤ k) (hkR : k ≤ n_R) :
    0 ≤ stepBurstLoss arch G θ k hk1 hkR := by
  rw [stepBurstLoss_apply arch]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Non-negativity of `multiStepBurstLoss`. -/
theorem multiStepBurstLoss_nonneg {n_v n_M n_R n_γ n_B N_sim : ℕ} {Θ : Type*}
    (arch : BurstArchive n_v n_M n_R n_γ n_B N_sim)
    (G : (Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) →
      EuclideanSpace ℝ (Fin n_γ) → Θ → EuclideanSpace ℝ (Fin n_v))
    (θ : Θ) : 0 ≤ multiStepBurstLoss arch G θ := by
  rw [multiStepBurstLoss_apply]
  exact div_nonneg (Finset.sum_nonneg fun k _ ↦ stepBurstLoss_nonneg arch G θ _ _ _)
    (Nat.cast_nonneg _)

/-- At recurrent horizon `k = 1`, `stepBurstLoss` coincides with `oneStepBurstLoss`. -/
theorem stepBurstLoss_one_eq_oneStepBurstLoss {n_v n_M n_R n_γ n_B N_sim : ℕ} {Θ : Type*}
    (arch : BurstArchive n_v n_M n_R n_γ n_B N_sim)
    (G : (Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) →
      EuclideanSpace ℝ (Fin n_γ) → Θ → EuclideanSpace ℝ (Fin n_v))
    (θ : Θ) (hnR : 1 ≤ n_R) :
    stepBurstLoss arch G θ 1 le_rfl hnR = oneStepBurstLoss arch G θ hnR := by
  rw [stepBurstLoss_apply, oneStepBurstLoss_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [recurrentRollout_add_one G (arch.initWindow j) (arch.explicitParams j) θ le_rfl]
  have hwin :
      (fun i : Fin (n_M + 1) ↦
        recurrentRollout G (arch.initWindow j) (arch.explicitParams j) θ (n_M - i.val)) =
      (fun i : Fin (n_M + 1) ↦
        arch.initWindow j ⟨n_M - i.val, Nat.sub_lt_succ n_M i.val⟩) := by
    funext i
    exact recurrentRollout_of_le G (arch.initWindow j) (arch.explicitParams j) θ
      (Nat.sub_le n_M i.val)
  rw [hwin]

/-- Reduction of the multi-step loss `\mathcal{L}(Θ)` to the one-step loss
`\mathcal{L}_1(Θ)` when `n_R = 1`. -/
theorem multiStepBurstLoss_one_eq_oneStepBurstLoss {n_v n_M n_γ n_B N_sim : ℕ} {Θ : Type*}
    (arch : BurstArchive n_v n_M 1 n_γ n_B N_sim)
    (G : (Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) →
      EuclideanSpace ℝ (Fin n_γ) → Θ → EuclideanSpace ℝ (Fin n_v))
    (θ : Θ) :
    multiStepBurstLoss arch G θ = oneStepBurstLoss arch G θ le_rfl := by
  rw [multiStepBurstLoss_apply, Fin.sum_univ_one]
  simp only [Fin.val_zero, zero_add, Nat.cast_one, div_one]
  exact stepBurstLoss_one_eq_oneStepBurstLoss arch G θ le_rfl

/-- Exact vanishing characterization of `stepBurstLoss` when `1 ≤ n_B * N_sim`. -/
theorem stepBurstLoss_eq_zero_iff {n_v n_M n_R n_γ n_B N_sim : ℕ} {Θ : Type*}
    (arch : BurstArchive n_v n_M n_R n_γ n_B N_sim)
    (G : (Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) →
      EuclideanSpace ℝ (Fin n_γ) → Θ → EuclideanSpace ℝ (Fin n_v))
    (θ : Θ) (k : ℕ) (hk1 : 1 ≤ k) (hkR : k ≤ n_R) (hdata : 1 ≤ n_B * N_sim) :
    stepBurstLoss arch G θ k hk1 hkR = 0 ↔
      ∀ j : Fin (n_B * N_sim),
        recurrentRollout G (arch.initWindow j) (arch.explicitParams j) θ (n_M + k) =
          arch.bursts j ⟨n_M + k, by rw [burstLength_def]; omega⟩ := by
  have hcard : ((n_B * N_sim : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr hdata).ne'
  rw [stepBurstLoss_apply, div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h j ↦ ?_, fun h j _ ↦ ?_⟩
  · have hj :
        ‖arch.bursts j ⟨n_M + k, by rw [burstLength_def]; omega⟩ -
          recurrentRollout G (arch.initWindow j) (arch.explicitParams j) θ (n_M + k)‖ = 0 :=
      sq_eq_zero_iff.mp (h j (Finset.mem_univ j))
    exact (sub_eq_zero.mp (norm_eq_zero.mp hj)).symm
  · rw [h j, sub_self, norm_zero, sq, mul_zero]

/-- Exact vanishing characterization of the multi-step loss `\mathcal{L}(Θ)`:
when `1 ≤ n_R` and `1 ≤ n_B * N_sim`, `multiStepBurstLoss arch G θ = 0` if and only if
`recurrentRollout` matches every entry of every burst in `arch`. -/
theorem multiStepBurstLoss_eq_zero_iff {n_v n_M n_R n_γ n_B N_sim : ℕ} {Θ : Type*}
    (arch : BurstArchive n_v n_M n_R n_γ n_B N_sim)
    (G : (Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) →
      EuclideanSpace ℝ (Fin n_γ) → Θ → EuclideanSpace ℝ (Fin n_v))
    (θ : Θ) (hnR : 1 ≤ n_R) (hdata : 1 ≤ n_B * N_sim) :
    multiStepBurstLoss arch G θ = 0 ↔
      ∀ (j : Fin (n_B * N_sim)) (m : Fin (burstLength n_M n_R)),
        recurrentRollout G (arch.initWindow j) (arch.explicitParams j) θ m.val =
          arch.bursts j m := by
  have hnR_ne : (n_R : ℝ) ≠ 0 := (Nat.cast_pos.mpr hnR).ne'
  rw [multiStepBurstLoss_apply, div_eq_zero_iff, or_iff_left hnR_ne,
    Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ stepBurstLoss_nonneg arch G θ _ _ _]
  constructor
  · intro h j m
    by_cases hm : m.val ≤ n_M
    · rw [recurrentRollout_of_le G (arch.initWindow j) (arch.explicitParams j) θ hm,
        BurstArchive.initWindow_apply]
    · have hm_gt : n_M < m.val := Nat.lt_of_not_ge hm
      have hm_lt : m.val < (n_M + 1) + n_R := by
        simpa [burstLength_apply] using m.isLt
      let k : Fin n_R := ⟨m.val - n_M - 1, by omega⟩
      have hk_step := (stepBurstLoss_eq_zero_iff arch G θ (k.val + 1)
        (Nat.succ_pos k.val) k.isLt hdata).mp (h k (Finset.mem_univ k)) j
      have hm_eq : n_M + (k.val + 1) = m.val := by dsimp [k]; omega
      have hrec_eq :
          recurrentRollout G (arch.initWindow j) (arch.explicitParams j) θ m.val =
            recurrentRollout G (arch.initWindow j) (arch.explicitParams j) θ
              (n_M + (k.val + 1)) := by
        rw [hm_eq]
      have hburst_eq :
          arch.bursts j ⟨n_M + (k.val + 1), by rw [burstLength_def]; omega⟩ =
            arch.bursts j m := by
        congr 1; ext; exact hm_eq
      exact hrec_eq.trans (hk_step.trans hburst_eq)
  · intro h k _
    rw [stepBurstLoss_eq_zero_iff arch G θ (k.val + 1) (Nat.succ_pos k.val) k.isLt hdata]
    intro j
    exact h j ⟨n_M + (k.val + 1), by rw [burstLength_def]; omega⟩

/-- **Discrete Multi-Step Lipschitz / Grönwall Stability Theorem**: if `G` is `L`-Lipschitz in
the sup-norm on memory windows `(Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v))`, `init` matches `V`
on `0, ..., n_M`, and `G` has one-step defect `≤ δ` along `V` for all `n ≥ n_M`, then for every
horizon `m : ℕ`,
`‖recurrentRollout G init γ θ m - V m‖ ≤ δ * ∑ i ∈ Finset.range (m - n_M), (max 1 L) ^ i`. -/
theorem recurrentRollout_lipschitz_error_bound {n_v n_M n_γ : ℕ} {Θ : Type*}
    (G : (Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) →
      EuclideanSpace ℝ (Fin n_γ) → Θ → EuclideanSpace ℝ (Fin n_v))
    (init : Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v))
    (γ : EuclideanSpace ℝ (Fin n_γ)) (θ : Θ)
    (V : ℕ → EuclideanSpace ℝ (Fin n_v)) (L δ : ℝ)
    (hinit : ∀ k : Fin (n_M + 1), init k = V k.val)
    (hLip : ∀ (h₁ h₂ : Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)),
      ‖G h₁ γ θ - G h₂ γ θ‖ ≤ L * ‖h₁ - h₂‖)
    (hdefect : ∀ n : ℕ, n_M ≤ n →
      ‖G (fun k : Fin (n_M + 1) ↦ V (n - k.val)) γ θ - V (n + 1)‖ ≤ δ)
    (m : ℕ) :
    ‖recurrentRollout G init γ θ m - V m‖ ≤
      δ * (∑ i ∈ Finset.range (m - n_M), (max 1 L) ^ i) := by
  let M : ℝ := max 1 L
  have hM_one : 1 ≤ M := le_max_left 1 L
  have hM_nonneg : 0 ≤ M := zero_le_one.trans hM_one
  have hL_le_M : L ≤ M := le_max_right 1 L
  have hδ_nonneg : 0 ≤ δ :=
    (norm_nonneg (G (fun k : Fin (n_M + 1) ↦ V (n_M - k.val)) γ θ - V (n_M + 1))).trans
      (hdefect n_M le_rfl)
  let S : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range k, M ^ i
  have hS_nonneg : ∀ k, 0 ≤ S k := fun k ↦
    Finset.sum_nonneg fun i _ ↦ pow_nonneg hM_nonneg i
  have hS_mono : ∀ {a b : ℕ}, a ≤ b → S a ≤ S b := fun {a b} hab ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
      fun i _ _ ↦ pow_nonneg hM_nonneg i
  have hS_succ : ∀ k, M * S k + 1 = S (k + 1) := fun k ↦ by
    dsimp [S]
    rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ']
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m ≤ n_M
    · have hsub : m - n_M = 0 := by omega
      rw [hsub]
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
      rw [recurrentRollout_of_le G init γ θ hm, hinit ⟨m, Nat.lt_succ_of_le hm⟩, sub_self,
        norm_zero]
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      have hn : n_M ≤ n := by omega
      rw [recurrentRollout_add_one G init γ θ hn]
      let wRec : Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v) :=
        fun k ↦ recurrentRollout G init γ θ (n - k.val)
      let wV : Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v) :=
        fun k ↦ V (n - k.val)
      have htri :
          ‖G wRec γ θ - V (n + 1)‖ ≤
            ‖G wRec γ θ - G wV γ θ‖ + ‖G wV γ θ - V (n + 1)‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (G wRec γ θ - G wV γ θ) (G wV γ θ - V (n + 1))
      have hwin_norm : ‖wRec - wV‖ ≤ δ * S (n - n_M) := by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg hδ_nonneg (hS_nonneg (n - n_M)))]
        intro k
        have hlt : n - k.val < n + 1 := by omega
        have hle_sub : (n - k.val) - n_M ≤ n - n_M := by omega
        exact (ih (n - k.val) hlt).trans
          (mul_le_mul_of_nonneg_left (hS_mono hle_sub) hδ_nonneg)
      have hlip_bound : L * ‖wRec - wV‖ ≤ M * (δ * S (n - n_M)) := by
        rcases le_or_gt 0 L with hL0 | hL0
        · exact (mul_le_mul_of_nonneg_left hwin_norm hL0).trans
            (mul_le_mul_of_nonneg_right hL_le_M
              (mul_nonneg hδ_nonneg (hS_nonneg (n - n_M))))
        · exact (mul_nonpos_of_nonpos_of_nonneg hL0.le (norm_nonneg _)).trans
            (mul_nonneg hM_nonneg (mul_nonneg hδ_nonneg (hS_nonneg (n - n_M))))
      have h1 : ‖G wRec γ θ - G wV γ θ‖ ≤ M * (δ * S (n - n_M)) :=
        (hLip wRec wV).trans hlip_bound
      have h2 : ‖G wV γ θ - V (n + 1)‖ ≤ δ := hdefect n hn
      have hsub_succ : (n + 1) - n_M = (n - n_M) + 1 := by omega
      rw [hsub_succ]
      calc
        ‖G wRec γ θ - V (n + 1)‖
          ≤ ‖G wRec γ θ - G wV γ θ‖ + ‖G wV γ θ - V (n + 1)‖ := htri
        _ ≤ M * (δ * S (n - n_M)) + δ := add_le_add h1 h2
        _ = δ * (M * S (n - n_M) + 1) := by ring
        _ = δ * S ((n - n_M) + 1) := by rw [hS_succ]

/-! ### 4. Neural Network Targeted Digital Twin (`Eq. (24)`, Fig. 2 `DT_DNN_1.pdf`) -/

/-- Definitional unfolding of `packMemoryInput`. -/
theorem packMemoryInput_def {n_v n_M n_γ : ℕ}
    (hist : Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v))
    (γ : EuclideanSpace ℝ (Fin n_γ)) :
    packMemoryInput hist γ =
      Fin.append (NeuralNetwork.concatVec (fun k ↦ (hist k).ofLp)) γ.ofLp := rfl

@[simp, grind =]
theorem packMemoryInput_apply {n_v n_M n_γ : ℕ}
    (hist : Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v))
    (γ : EuclideanSpace ℝ (Fin n_γ)) (i : Fin ((n_M + 1) * n_v + n_γ)) :
    packMemoryInput hist γ i =
      Fin.append (NeuralNetwork.concatVec (fun k ↦ (hist k).ofLp)) γ.ofLp i := rfl

/-- Continuous linear equivalence between memory-window-plus-parameter pairs
`(Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) × EuclideanSpace ℝ (Fin n_γ)` and the flat
Euclidean input space `EuclideanSpace ℝ (Fin ((n_M + 1) * n_v + n_γ))`. -/
@[expose] noncomputable def memoryInputEquiv (n_v n_M n_γ : ℕ) :
    ((Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) × EuclideanSpace ℝ (Fin n_γ)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin ((n_M + 1) * n_v + n_γ)) where
  toFun p := WithLp.toLp 2 (packMemoryInput p.1 p.2)
  invFun x :=
    (fun k ↦ WithLp.toLp 2 (NeuralNetwork.blockVec (fun i ↦ x.ofLp (Fin.castAdd n_γ i)) k),
     WithLp.toLp 2 (fun j ↦ x.ofLp (Fin.natAdd ((n_M + 1) * n_v) j)))
  left_inv p := by
    ext k i
    · simp
    · simp
  right_inv x := by
    ext idx
    simp only [packMemoryInput_def]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp only [Fin.append_left]
      have hcb := congrFun (NeuralNetwork.concatVec_blockVec
        (fun r : Fin ((n_M + 1) * n_v) ↦ x.ofLp (Fin.castAdd n_γ r))) i
      simp [hcb]
    · simp
  map_add' p₁ p₂ := by
    ext idx
    simp only [packMemoryInput_def, Prod.fst_add, Prod.snd_add, PiLp.add_apply]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp only [Fin.append_left]
      have hadd := congrFun (NeuralNetwork.concatVec_add
        (fun k ↦ (p₁.1 k).ofLp) (fun k ↦ (p₂.1 k).ofLp)) i
      simp [hadd]
    · simp
  map_smul' c p := by
    ext idx
    simp only [packMemoryInput_def, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp only [Fin.append_left]
      have hsmul := congrFun (NeuralNetwork.concatVec_smul c (fun k ↦ (p.1 k).ofLp)) i
      simp [hsmul]
    · simp
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx ↦ ?_)
    have h_eq :
        (fun p : (Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) × EuclideanSpace ℝ (Fin n_γ) ↦
          packMemoryInput p.1 p.2 idx) =
        Fin.addCases
          (fun i p ↦ NeuralNetwork.concatVec (fun k ↦ (p.1 k).ofLp) i)
          (fun j p ↦ p.2.ofLp j) idx := by
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx <;> ext p <;>
        simp [packMemoryInput_apply]
    rw [h_eq]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · rw [Fin.addCases_left]
      obtain ⟨⟨k, r⟩, rfl⟩ := finProdFinEquiv.surjective i
      have h_concat :
          (fun p : (Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) × EuclideanSpace ℝ (Fin n_γ) ↦
            NeuralNetwork.concatVec (fun k ↦ (p.1 k).ofLp) (finProdFinEquiv (k, r))) =
          fun p ↦ (p.1 k).ofLp r := by
        ext p; simp
      rw [h_concat]
      have hk_cont :
          Continuous (fun f : Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v) ↦ f k) :=
        continuous_apply k
      exact ((PiLp.continuous_apply 2 (fun _ : Fin n_v ↦ ℝ) r).comp hk_cont).comp continuous_fst
    · rw [Fin.addCases_right]
      exact (PiLp.continuous_apply 2 (fun _ : Fin n_γ ↦ ℝ) j).comp continuous_snd
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · refine continuous_pi fun k ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r ↦ ?_)
      exact PiLp.continuous_apply 2 _ (Fin.castAdd n_γ (finProdFinEquiv (k, r)))
    · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
      exact PiLp.continuous_apply 2 _ (Fin.natAdd ((n_M + 1) * n_v) j)

/-- Definitional unfolding of `memoryInputEquiv`. -/
theorem memoryInputEquiv_def (n_v n_M n_γ : ℕ)
    (p : (Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) × EuclideanSpace ℝ (Fin n_γ)) :
    memoryInputEquiv n_v n_M n_γ p = WithLp.toLp 2 (packMemoryInput p.1 p.2) := rfl

@[simp, grind =]
theorem memoryInputEquiv_apply (n_v n_M n_γ : ℕ)
    (p : (Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) × EuclideanSpace ℝ (Fin n_γ)) :
    memoryInputEquiv n_v n_M n_γ p = WithLp.toLp 2 (packMemoryInput p.1 p.2) := rfl

@[simp, grind =]
theorem memoryInputEquiv_symm_apply (n_v n_M n_γ : ℕ)
    (x : EuclideanSpace ℝ (Fin ((n_M + 1) * n_v + n_γ))) :
    (memoryInputEquiv n_v n_M n_γ).symm x =
      (fun k ↦ WithLp.toLp 2 (NeuralNetwork.blockVec (fun i ↦ x.ofLp (Fin.castAdd n_γ i)) k),
       WithLp.toLp 2 (fun j ↦ x.ofLp (Fin.natAdd ((n_M + 1) * n_v) j))) := rfl

namespace NeuralTDT

/-- Definitional unfolding of `NeuralTDT.eval`. -/
theorem eval_def {n_v n_M n_γ : ℕ} (ntdt : NeuralTDT n_v n_M n_γ)
    (a : ℝ → ℝ) (hist : Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v))
    (γ : EuclideanSpace ℝ (Fin n_γ)) :
    ntdt.eval a hist γ =
      WithLp.toLp 2
        (ntdt.net.realizeAt a ntdt.inDim_eq ntdt.outDim_eq (packMemoryInput hist γ)) := rfl

@[simp, grind =]
theorem eval_apply {n_v n_M n_γ : ℕ} (ntdt : NeuralTDT n_v n_M n_γ)
    (a : ℝ → ℝ) (hist : Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v))
    (γ : EuclideanSpace ℝ (Fin n_γ)) :
    ntdt.eval a hist γ =
      WithLp.toLp 2
        (ntdt.net.realizeAt a ntdt.inDim_eq ntdt.outDim_eq (packMemoryInput hist γ)) := rfl

/-- Definitional unfolding of `NeuralTDT.toMemoryForecaster`. -/
theorem toMemoryForecaster_def {n_v n_M n_γ : ℕ}
    (ntdt : NeuralTDT n_v n_M n_γ) (a : ℝ → ℝ) :
    ntdt.toMemoryForecaster a = ⟨ntdt.eval a⟩ := rfl

@[simp, grind =]
theorem toMemoryForecaster_step {n_v n_M n_γ : ℕ}
    (ntdt : NeuralTDT n_v n_M n_γ) (a : ℝ → ℝ)
    (hist : Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v))
    (γ : EuclideanSpace ℝ (Fin n_γ)) :
    (ntdt.toMemoryForecaster a).step hist γ = ntdt.eval a hist γ := rfl

/-- Smoothness (`ContDiff ℝ k`) of `ntdt.eval a` for any `ContDiff ℝ k` scalar activation `a`. -/
theorem contDiff_eval {n_v n_M n_γ : ℕ} (ntdt : NeuralTDT n_v n_M n_γ)
    {k : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ k a) :
    ContDiff ℝ k
      (fun p : (Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) × EuclideanSpace ℝ (Fin n_γ) ↦
        ntdt.eval a p.1 p.2) := by
  have hnet :
      ContDiff ℝ k
        (fun x : EuclideanSpace ℝ (Fin ((n_M + 1) * n_v + n_γ)) ↦
          WithLp.toLp 2 (ntdt.net.realizeAt a ntdt.inDim_eq ntdt.outDim_eq x.ofLp)) :=
    (PiLp.contDiff_toLp (p := 2)).comp
      ((ntdt.net.contDiff_realizeAt ha ntdt.inDim_eq ntdt.outDim_eq).comp
        (PiLp.contDiff_ofLp (p := 2)))
  exact hnet.comp (memoryInputEquiv n_v n_M n_γ).contDiff

/-- Smoothness (`ContDiff ℝ k` for every `k : WithTop ℕ∞`, including `k = ⊤`) of
`NeuralTDT.eval Real.sigmoid`. -/
theorem contDiff_eval_sigmoid {n_v n_M n_γ : ℕ} (ntdt : NeuralTDT n_v n_M n_γ)
    {k : WithTop ℕ∞} :
    ContDiff ℝ k
      (fun p : (Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) × EuclideanSpace ℝ (Fin n_γ) ↦
        ntdt.eval Real.sigmoid p.1 p.2) :=
  ntdt.contDiff_eval NeuralNetwork.contDiff_sigmoid'

/-- Smoothness (`ContDiff ℝ k` for every `k : WithTop ℕ∞`, including `k = ⊤`) of
`NeuralTDT.eval Real.tanh`. -/
theorem contDiff_eval_tanh {n_v n_M n_γ : ℕ} (ntdt : NeuralTDT n_v n_M n_γ)
    {k : WithTop ℕ∞} :
    ContDiff ℝ k
      (fun p : (Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) × EuclideanSpace ℝ (Fin n_γ) ↦
        ntdt.eval Real.tanh p.1 p.2) :=
  ntdt.contDiff_eval NeuralNetwork.contDiff_tanh

end NeuralTDT

/-- **Vector-Valued Compact Universal Approximation Theorem for `NeuralTDT`**: on every compact
subset `K` of memory-window-plus-parameter space
`(Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) × EuclideanSpace ℝ (Fin n_γ)`, every continuous
propagator `G(V_n, ..., V_{n - n_M}; γ)` into `EuclideanSpace ℝ (Fin n_v)` can be uniformly
approximated within any `ε > 0` by a `Real.sigmoid`-activated `NeuralTDT n_v n_M n_γ`
constructed via coordinatewise Cybenko networks, `ANN.parallelizeConstInOut`, and
`ANN.extensionANN`. -/
theorem exists_neuralTDT_sigmoid_approx_compact (n_v n_M n_γ : ℕ)
    {K : Set ((Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) × EuclideanSpace ℝ (Fin n_γ))}
    {G : (Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) →
      EuclideanSpace ℝ (Fin n_γ) → EuclideanSpace ℝ (Fin n_v)}
    {ε : ℝ} (hK : IsCompact K) (hG : ContinuousOn (fun p ↦ G p.1 p.2) K) (hε : 0 < ε) :
    ∃ ntdt : NeuralTDT n_v n_M n_γ,
      ∀ (hist : Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v))
        (γ : EuclideanSpace ℝ (Fin n_γ)),
        (hist, γ) ∈ K → ‖ntdt.eval Real.sigmoid hist γ - G hist γ‖ < ε := by
  let d : ℕ := (n_M + 1) * n_v + n_γ
  rcases Nat.eq_zero_or_pos n_v with rfl | hnv
  · refine ⟨⟨NeuralNetwork.ANN.affineANN (0 : Matrix (Fin 0) (Fin d) ℝ) 0, rfl, rfl⟩,
      fun hist γ _ ↦ ?_⟩
    have hzero :
        (⟨NeuralNetwork.ANN.affineANN (0 : Matrix (Fin 0) (Fin d) ℝ) 0, rfl, rfl⟩ :
          NeuralTDT 0 n_M n_γ).eval Real.sigmoid hist γ - G hist γ = 0 := by
      ext i
      exact Fin.elim0 i
    rw [hzero, norm_zero]
    exact hε
  · let e := memoryInputEquiv n_v n_M n_γ
    let K_e : Set (EuclideanSpace ℝ (Fin d)) := e '' K
    have hK_e : IsCompact K_e := hK.image e.continuous
    let G_e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n_v) :=
      fun x ↦ G (e.symm x).1 (e.symm x).2
    have hG_e : ContinuousOn G_e K_e := by
      refine hG.comp e.symm.continuous.continuousOn fun x hx ↦ ?_
      rcases hx with ⟨p, hp, rfl⟩
      simpa [e] using hp
    let η : ℝ := ε / (n_v : ℝ)
    have hη : 0 < η := div_pos hε (Nat.cast_pos.mpr hnv)
    have hcoord_approx :
        ∀ i : Fin n_v,
          ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
            ∀ x ∈ K_e,
              |(NeuralNetwork.ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar
                Real.sigmoid rfl rfl x - G_e x i| < η := fun i ↦
      NeuralNetwork.exists_singleHiddenLayer_sigmoid_approx_compact hK_e
        ((PiLp.continuous_apply 2 _ i).continuousOn.comp hG_e (Set.mapsTo_univ _ _)) hη
    choose N W₁ b₁ w₂ b₂ happrox using hcoord_approx
    let Φ : Fin n_v → NeuralNetwork.ANN :=
      fun i ↦ NeuralNetwork.ANN.singleHiddenLayer (W₁ i) (b₁ i) (w₂ i) (b₂ i)
    let P : NeuralNetwork.ANN :=
      NeuralNetwork.ANN.parallelizeConstInOut 2 d 1 Φ
        (fun i ↦ NeuralNetwork.ANN.length_singleHiddenLayer (W₁ i) (b₁ i) (w₂ i) (b₂ i))
        (fun i ↦ NeuralNetwork.ANN.inDim_singleHiddenLayer (W₁ i) (b₁ i) (w₂ i) (b₂ i))
        (fun i ↦ NeuralNetwork.ANN.outDim_singleHiddenLayer (W₁ i) (b₁ i) (w₂ i) (b₂ i))
    let net : NeuralNetwork.ANN :=
      P.comp (NeuralNetwork.ANN.extensionANN d n_v)
        (by rw [NeuralNetwork.ANN.inDim_parallelizeConstInOut,
          NeuralNetwork.ANN.outDim_extensionANN])
    let ntdt : NeuralTDT n_v n_M n_γ :=
      ⟨net, rfl, Nat.mul_one n_v⟩
    refine ⟨ntdt, fun hist γ hmem ↦ ?_⟩
    let x : EuclideanSpace ℝ (Fin d) := e (hist, γ)
    have hcoord : ∀ i : Fin n_v,
        |(ntdt.eval Real.sigmoid hist γ - G hist γ) i| < η := by
      intro i
      rw [PiLp.sub_apply]
      have heval_i :
          ntdt.eval Real.sigmoid hist γ i =
            (Φ i).realizeEuclidScalar Real.sigmoid
              (NeuralNetwork.ANN.inDim_singleHiddenLayer (W₁ i) (b₁ i) (w₂ i) (b₂ i))
              (NeuralNetwork.ANN.outDim_singleHiddenLayer (W₁ i) (b₁ i) (w₂ i) (b₂ i)) x := by
        have hcomp_dim :
            P.inDim = (NeuralNetwork.ANN.extensionANN d n_v).outDim := by
          rw [NeuralNetwork.ANN.inDim_parallelizeConstInOut,
            NeuralNetwork.ANN.outDim_extensionANN]
        have hin_ext : (NeuralNetwork.ANN.extensionANN d n_v).inDim = d :=
          NeuralNetwork.ANN.inDim_extensionANN d n_v
        have hout_ext : (NeuralNetwork.ANN.extensionANN d n_v).outDim = n_v * d :=
          NeuralNetwork.ANN.outDim_extensionANN d n_v
        have hin_P : P.inDim = n_v * d :=
          NeuralNetwork.ANN.inDim_parallelizeConstInOut 2 d 1 Φ _ _ _
        have hout_P : P.outDim = n_v := by
          rw [NeuralNetwork.ANN.outDim_parallelizeConstInOut, Nat.mul_one]
        have hrealAt :
            ntdt.net.realizeAt Real.sigmoid ntdt.inDim_eq ntdt.outDim_eq
                (packMemoryInput hist γ) =
              P.realizeAt Real.sigmoid hin_P hout_P
                ((NeuralNetwork.ANN.extensionANN d n_v).realizeAt Real.sigmoid
                  hin_ext hout_ext (packMemoryInput hist γ)) :=
          NeuralNetwork.ANN.realizeAt_comp P (NeuralNetwork.ANN.extensionANN d n_v) hcomp_dim
            Real.sigmoid hin_ext hout_ext hin_P hout_P (packMemoryInput hist γ)
        have hext :
            (NeuralNetwork.ANN.extensionANN d n_v).realizeAt Real.sigmoid
                hin_ext hout_ext (packMemoryInput hist γ) =
              NeuralNetwork.concatVec (fun _ : Fin n_v ↦ packMemoryInput hist γ) := by
          ext idx
          rw [NeuralNetwork.ANN.realizeAt_apply]
          have hre := congrFun
            (NeuralNetwork.ANN.realize_extensionANN d n_v Real.sigmoid
              (NeuralNetwork.castVec hin_ext (packMemoryInput hist γ)))
            (idx.cast hout_ext.symm)
          obtain ⟨⟨k, r⟩, rfl⟩ := finProdFinEquiv.surjective idx
          have hfin :
              (finProdFinEquiv (k, r)).cast hout_ext.symm =
                finProdFinEquiv (k, r.cast hin_ext.symm) := by
            apply Fin.ext
            simp only [Fin.val_cast, finProdFinEquiv_apply_val, hin_ext]
          have hconcat := @NeuralNetwork.concatVec_apply
            n_v (NeuralNetwork.ANN.extensionANN d n_v).inDim
            (fun _ : Fin n_v ↦ NeuralNetwork.castVec hin_ext (packMemoryInput hist γ))
            k (r.cast hin_ext.symm)
          have hcast_r := @NeuralNetwork.castVec_apply
            (NeuralNetwork.ANN.extensionANN d n_v).inDim d hin_ext
            (packMemoryInput hist γ) (r.cast hin_ext.symm)
          have hr_eq : (r.cast hin_ext.symm).cast hin_ext = r := by
            apply Fin.ext
            simp
          have hlast :
              packMemoryInput hist γ ((r.cast hin_ext.symm).cast hin_ext) =
                NeuralNetwork.concatVec (fun _ : Fin n_v ↦ packMemoryInput hist γ)
                  (finProdFinEquiv (k, r)) := by
            rw [hr_eq, NeuralNetwork.concatVec_apply]
          exact hre.trans ((congrArg _ hfin).trans (hconcat.trans (hcast_r.trans hlast)))
        have hcast_in :
            NeuralNetwork.castVec hin_P
                (NeuralNetwork.concatVec (fun _ : Fin n_v ↦ packMemoryInput hist γ)) =
              NeuralNetwork.concatVec (fun _ : Fin n_v ↦ packMemoryInput hist γ) := by
          have hcb := NeuralNetwork.concatVec_blockVec (n := n_v) (m := d)
            (NeuralNetwork.castVec hin_P
              (NeuralNetwork.concatVec (fun _ : Fin n_v ↦ packMemoryInput hist γ)))
          refine hcb.symm.trans ?_
          congr 1
          funext k
          ext r
          rw [NeuralNetwork.blockVec_apply]
          change
            (NeuralNetwork.concatVec (fun _ : Fin n_v ↦ packMemoryInput hist γ))
              ((finProdFinEquiv (k, r)).cast hin_P) = packMemoryInput hist γ r
          have hfin :
              (finProdFinEquiv (k, r)).cast hin_P = finProdFinEquiv (k, r) := by
            apply Fin.ext
            exact @Fin.val_cast P.inDim (n_v * d) hin_P (finProdFinEquiv (k, r))
          rw [hfin, NeuralNetwork.concatVec_apply]
        rw [NeuralTDT.eval_apply, WithLp.ofLp_toLp, hrealAt, hext,
          NeuralNetwork.ANN.realizeAt_apply, hcast_in]
        have hpar := congrFun
          (NeuralNetwork.ANN.realize_parallelizeConstInOut 2 d 1 Φ
            (fun j ↦ NeuralNetwork.ANN.length_singleHiddenLayer (W₁ j) (b₁ j) (w₂ j) (b₂ j))
            (fun j ↦ NeuralNetwork.ANN.inDim_singleHiddenLayer (W₁ j) (b₁ j) (w₂ j) (b₂ j))
            (fun j ↦ NeuralNetwork.ANN.outDim_singleHiddenLayer (W₁ j) (b₁ j) (w₂ j) (b₂ j))
            Real.sigmoid (fun _ ↦ packMemoryInput hist γ))
          (i.cast hout_P.symm)
        rw [hpar]
        have hidx : i.cast hout_P.symm = finProdFinEquiv (i, (0 : Fin 1)) := by
          apply Fin.ext
          simp [finProdFinEquiv_apply_val]
        rw [hidx, NeuralNetwork.concatVec_apply, NeuralNetwork.ANN.realizeEuclidScalar_apply]
        rfl
      rw [heval_i]
      have hGx : G_e x i = G hist γ i := by
        dsimp [G_e, x]
        rw [e.symm_apply_apply]
      rw [← hGx]
      exact happrox i x ⟨(hist, γ), hmem, rfl⟩
    have hsq_sum :
        ∑ i : Fin n_v, ‖(ntdt.eval Real.sigmoid hist γ - G hist γ) i‖ ^ 2 < ε ^ 2 := by
      have hnonempty : (Finset.univ : Finset (Fin n_v)).Nonempty :=
        ⟨⟨0, hnv⟩, Finset.mem_univ _⟩
      have hlt :
          ∑ i : Fin n_v, ‖(ntdt.eval Real.sigmoid hist γ - G hist γ) i‖ ^ 2 <
            ∑ _i : Fin n_v, η ^ 2 := by
        refine Finset.sum_lt_sum_of_nonempty hnonempty fun i _ ↦ ?_
        rw [Real.norm_eq_abs]
        exact sq_lt_sq'
          (by linarith [abs_nonneg ((ntdt.eval Real.sigmoid hist γ - G hist γ) i), hη])
          (hcoord i)
      have hnv_ge : (1 : ℝ) ≤ (n_v : ℝ) := by exact_mod_cast hnv
      have hnv_ne : (n_v : ℝ) ≠ 0 := (Nat.cast_pos.mpr hnv).ne'
      have hsum_eq : ∑ _i : Fin n_v, η ^ 2 = ε ^ 2 / (n_v : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, η]
        field_simp [hnv_ne]
      have hdiv_le : ε ^ 2 / (n_v : ℝ) ≤ ε ^ 2 := div_le_self (sq_nonneg ε) hnv_ge
      linarith
    rw [EuclideanSpace.norm_eq]
    calc
      √(∑ i : Fin n_v, ‖(ntdt.eval Real.sigmoid hist γ - G hist γ) i‖ ^ 2)
        < √(ε ^ 2) := Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsq_sum
      _ = ε := Real.sqrt_sq hε.le

/-! ### 5. Predictive Rollout Equivalence and Oscillator Witness -/

/-- Predictive rollout equivalence: whenever a trained `MemoryForecaster`
`fc` realizes the parameterized propagator `G(·; γ, θ)` at trained parameters `θ`, its forward
prediction `fc.rollout init γ m` equals the unrolled Eq. (19) rollout
`recurrentRollout G init γ θ m` for all `m : ℕ`. -/
theorem predictiveRollout_eq_recurrentRollout {n_v n_M n_γ : ℕ} {Θ : Type*}
    (fc : MemoryForecaster n_v n_M n_γ)
    (G : (Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v)) →
      EuclideanSpace ℝ (Fin n_γ) → Θ → EuclideanSpace ℝ (Fin n_v))
    (θ : Θ) (hfc : ∀ hist γ, fc.step hist γ = G hist γ θ)
    (init : Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v))
    (γ : EuclideanSpace ℝ (Fin n_γ)) (m : ℕ) :
    fc.rollout init γ m = recurrentRollout G init γ θ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m ≤ n_M
    · rw [MemoryForecaster.rollout_of_le fc init γ hm,
        recurrentRollout_of_le G init γ θ hm]
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      have hn : n_M ≤ n := by omega
      rw [MemoryForecaster.rollout_add_one fc init γ hn,
        recurrentRollout_add_one G init γ θ hn, hfc]
      congr 1
      funext k
      exact ih (n - k.val) (by omega)

/-- Specialization of `predictiveRollout_eq_recurrentRollout` to a `NeuralTDT` forecaster
`(ntdt.toMemoryForecaster a).rollout init γ m`. -/
theorem neuralTDT_rollout_eq_recurrentRollout {n_v n_M n_γ : ℕ}
    (ntdt : NeuralTDT n_v n_M n_γ) (a : ℝ → ℝ)
    (init : Fin (n_M + 1) → EuclideanSpace ℝ (Fin n_v))
    (γ : EuclideanSpace ℝ (Fin n_γ)) (m : ℕ) :
    (ntdt.toMemoryForecaster a).rollout init γ m =
      recurrentRollout (fun hist g (_ : Unit) ↦ ntdt.eval a hist g) init γ () m :=
  predictiveRollout_eq_recurrentRollout (ntdt.toMemoryForecaster a)
    (fun hist g (_ : Unit) ↦ ntdt.eval a hist g) () (fun _ _ ↦ rfl) init γ m

/-- Concrete non-degenerate parameter partition (`N_p = 2, N_q = 1, n_γ = 2, n_hat = 1`) for
the 2D damped rotational oscillator, retaining the 2D oscillator parameter `p` as explicit
parameter `γ` and placing `q` in the hidden component `\hat{γ}`. -/
@[expose] noncomputable def oscillatorParamPartition : ParameterPartition 2 1 2 1 where
  equiv := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))

/-- Definitional unfolding of `oscillatorParamPartition`. -/
theorem oscillatorParamPartition_def :
    oscillatorParamPartition.equiv =
      ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) := rfl

@[grind =]
theorem oscillatorParamPartition_explicitParam
    (p : EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 1)) :
    oscillatorParamPartition.explicitParam p q = p := rfl

@[grind =]
theorem oscillatorParamPartition_hiddenParam
    (p : EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 1)) :
    oscillatorParamPartition.hiddenParam p q = q := rfl

/-- Concrete non-degenerate simulation ensemble (`N_U = 2, N_p = 2, N_q = 1, n_M = 1, N_sim = 2,
N_step = 4`) for the 2D damped rotational oscillator starting from `!₂[1, 0]` and `!₂[0, 1]`. -/
@[expose] noncomputable def oscillatorTrajectoryEnsemble : TrajectoryEnsemble 2 2 1 1 2 4 where
  simPos := by omega
  stepGe := by omega
  initStates j := if j = 0 then !₂[1, 0] else !₂[0, 1]
  sysParams _ := oscillatorWitnessParam
  qoiParams _ := 0

/-- Concrete QoI trajectory archive collected from `oscillatorDiscreteTwin` and
`oscillatorDiscreteQoI` across `oscillatorTrajectoryEnsemble`. -/
@[expose] noncomputable def oscillatorTrajectoryArchive : TrajectoryArchive 1 2 2 4 :=
  collectQoITrajectories oscillatorDiscreteTwin oscillatorDiscreteQoI
    oscillatorParamPartition oscillatorTrajectoryEnsemble

/-- Concrete QoI burst dataset (`n_v = 1, n_M = 1, n_R = 2, n_γ = 2, n_B = 2, N_sim = 2`,
total `N_data = 4` bursts of length `4`) extracted from `oscillatorTrajectoryArchive`. -/
@[expose] noncomputable def oscillatorBurstArchive : BurstArchive 1 1 2 2 2 2 :=
  extractBurstArchive oscillatorTrajectoryArchive 1 2 2
    (fun _ b ↦ b.val)
    (fun _ b ↦ by rw [burstLength_def]; fin_cases b <;> omega)

/-- Concrete non-degenerate 2-layer `NeuralTDT` (`n_v = 1, n_M = 1, n_γ = 2`, architecture
`[4, 2, 1]`) for the 2D damped rotational oscillator (`Eq. (24)`, Fig. 2). -/
@[expose] noncomputable def oscillatorNeuralTDT : NeuralTDT 1 1 2 where
  net := NeuralNetwork.ANN.singleHiddenLayer
    (Matrix.of fun (i : Fin 2) (j : Fin 4) ↦ if i.val = j.val then (1 : ℝ) else 0)
    ![-1, 1]
    ![1, -1]
    0
  inDim_eq := rfl
  outDim_eq := rfl

/-- Definitional unfolding of `oscillatorNeuralTDT`. -/
theorem oscillatorNeuralTDT_def :
    oscillatorNeuralTDT.net =
      NeuralNetwork.ANN.singleHiddenLayer
        (Matrix.of fun (i : Fin 2) (j : Fin 4) ↦ if i.val = j.val then (1 : ℝ) else 0)
        ![-1, 1]
        ![1, -1]
        0 := rfl

/-- Joint non-vacuity witness on the `n = 2` damped rotational oscillator instantiating every
custom structure (`ParameterPartition`, `TrajectoryEnsemble`, `TrajectoryArchive`, `BurstArchive`,
and `NeuralTDT`) and establishing domain membership, exact zero multi-step burst loss for
`oscillatorForecaster`, strict positive layer dimensions of `oscillatorNeuralTDT`, and global
`C^∞` smoothness of `oscillatorNeuralTDT.eval Real.sigmoid`. -/
theorem oscillatorTrainingWitness_nondegenerate :
    oscillatorParamPartition.explicitParam oscillatorWitnessParam 0 = oscillatorWitnessParam ∧
    oscillatorParamPartition.hiddenParam oscillatorWitnessParam
      (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) =
      (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) ∧
    oscillatorTrajectoryEnsemble.InDomains Set.univ Set.univ Set.univ ∧
    oscillatorTrajectoryEnsemble.totalForwardSteps = 8 ∧
    oscillatorBurstArchive.totalCount = 4 ∧
    multiStepBurstLoss oscillatorBurstArchive
      (fun hist γ (fc : MemoryForecaster 1 1 2) ↦ fc.step hist γ) oscillatorForecaster = 0 ∧
    oscillatorNeuralTDT.net.length = 2 ∧
    oscillatorNeuralTDT.net.HasPosDims ∧
    ContDiff ℝ ⊤
      (fun p : (Fin 2 → EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 2) ↦
        oscillatorNeuralTDT.eval Real.sigmoid p.1 p.2) := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, ?_, rfl, ?_, oscillatorNeuralTDT.contDiff_eval_sigmoid⟩
  · rw [TrajectoryEnsemble.inDomains_iff]
    exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_univ _⟩
  · rw [multiStepBurstLoss_eq_zero_iff _ _ _ (by omega) (by omega)]
    intro j m
    obtain ⟨⟨b, s⟩, rfl⟩ := finProdFinEquiv.surjective j
    have hexp :
        oscillatorBurstArchive.explicitParams (finProdFinEquiv (b, s)) =
          oscillatorWitnessParam := by
      rw [oscillatorBurstArchive, extractBurstArchive_explicitParams,
        oscillatorTrajectoryArchive, collectQoITrajectories_explicitParams,
        oscillatorParamPartition_explicitParam]
      rfl
    have hburst :
        ∀ t : Fin (burstLength 1 2),
          oscillatorBurstArchive.bursts (finProdFinEquiv (b, s)) t =
            inducedQoISequence oscillatorDiscreteTwin oscillatorDiscreteQoI
              (oscillatorTrajectoryEnsemble.initStates s) oscillatorWitnessParam 0
              (b.val + t.val) := fun t ↦ by
      rw [oscillatorBurstArchive, extractBurstArchive_bursts,
        oscillatorTrajectoryArchive, collectQoITrajectories_trajectories]
      rfl
    rw [hexp, hburst m]
    suffices hrec :
        ∀ k : ℕ, k < burstLength 1 2 →
          recurrentRollout (fun hist γ (fc : MemoryForecaster 1 1 2) ↦ fc.step hist γ)
            (oscillatorBurstArchive.initWindow (finProdFinEquiv (b, s)))
            oscillatorWitnessParam oscillatorForecaster k =
          inducedQoISequence oscillatorDiscreteTwin oscillatorDiscreteQoI
            (oscillatorTrajectoryEnsemble.initStates s) oscillatorWitnessParam 0 (b.val + k) from
      hrec m.val m.isLt
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk1 : k ≤ 1
      · rw [recurrentRollout_of_le _ _ _ _ hk1, BurstArchive.initWindow_apply]
        exact hburst ⟨k, by rw [burstLength_def]; omega⟩
      · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
        have hn1 : 1 ≤ n := by omega
        obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
        rw [recurrentRollout_add_one _ _ _ _ hn1]
        have ih1 :
            recurrentRollout (fun hist γ (fc : MemoryForecaster 1 1 2) ↦ fc.step hist γ)
              (oscillatorBurstArchive.initWindow (finProdFinEquiv (b, s)))
              oscillatorWitnessParam oscillatorForecaster (r + 1) =
            inducedQoISequence oscillatorDiscreteTwin oscillatorDiscreteQoI
              (oscillatorTrajectoryEnsemble.initStates s) oscillatorWitnessParam 0
              (b.val + (r + 1)) := ih (r + 1) (by omega) (by omega)
        have ih0 :
            recurrentRollout (fun hist γ (fc : MemoryForecaster 1 1 2) ↦ fc.step hist γ)
              (oscillatorBurstArchive.initWindow (finProdFinEquiv (b, s)))
              oscillatorWitnessParam oscillatorForecaster r =
            inducedQoISequence oscillatorDiscreteTwin oscillatorDiscreteQoI
              (oscillatorTrajectoryEnsemble.initStates s) oscillatorWitnessParam 0
              (b.val + r) := ih r (by omega) (by omega)
        ext i
        fin_cases i
        rw [oscillatorForecaster_step]
        have hsub0 : r + 1 - (0 : Fin 2).val = r + 1 := rfl
        have hsub1 : r + 1 - (1 : Fin 2).val = r := rfl
        simp only [hsub0, hsub1, ih1, ih0]
        rw [show b.val + (r + 1 + 1) = (b.val + r) + 2 by ring,
          show b.val + (r + 1) = (b.val + r) + 1 by ring]
        exact (oscillator_inducedQoISequence_recurrence
          (oscillatorTrajectoryEnsemble.initStates s) oscillatorWitnessParam 0 (b.val + r)).symm
  · rw [oscillatorNeuralTDT_def, NeuralNetwork.ANN.hasPosDims_def,
      NeuralNetwork.ANN.dims_singleHiddenLayer]
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> omega

attribute [nolint defsWithUnderscore]
  emptyExplicitPartition memoryInputEquiv oscillatorParamPartition
  oscillatorTrajectoryEnsemble oscillatorTrajectoryArchive
  oscillatorBurstArchive oscillatorNeuralTDT

end Papers.arxiv_2510_07549
