module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Schildbach,
   "Contingency Model-based Control (CMC) for Communicationless Cooperative
   Collision Avoidance in Robot Swarms", arXiv:2512.20391 (v3),
   https://arxiv.org/abs/2512.20391. Original paper copyright (c) 2025
   Georg Schildbach, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2512_20391.Algorithm

/-!
# Truncated-Horizon Counterexamples in $\mathbb{R}^3$

Sharp boundary counterexamples in $\mathbb{R}^3$ demonstrating why the collision-avoidance index
range in Eq. (26h) (`MultiAgentMPC_vf.tex:584-585`) of `arXiv:2512.20391v3` must cover the full
prediction horizon $1 \le i \le N$ (`IsFeasibleFTOCP`) rather than stopping at
$1 \le i \le \hat{N}_{k+1}^{(m)} + 1$ (`IsFeasibleTruncatedFTOCP`), proved under standard Lean
axioms:

- `erratum1InitState`: a two-agent configuration in $\mathbb{R}^3$ satisfying all standing
  assumptions under the simulation parameters $\rho = 1$, $\Delta t = 1/5$, $\bar{v} = \bar{a} = 3$,
  $N = 12$, and $\tilde{N} = 5$, with collision-free canonical contingency trajectories across all
  steps $i \in \mathbb{N}$ (`isSwarmCollisionFree_contingencyPos_erratum1InitState`).
- `erratum1_truncatedFTOCP_ctg_collision_at_step5`: under `IsFeasibleTruncatedFTOCP`, both agents
  follow the three-branch CMC cascade at $k = 0$ with confirmed horizons $\hat{N}_1^{(0)} = 1$ and
  $\hat{N}_1^{(1)} = 4$ and global cost optimality, yet their augmented contingency positions at
  step $i = 5 \le N$ lie at distance $47 / 25 < 2 = 2\rho$.
- `erratum1_truncatedFTOCP_step1_infeasible`: at the resulting closed-loop step $k = 1$
  (`erratum1Step1State`), agent `1` admits no horizon-confirmed feasible solution under
  `IsFeasibleTruncatedFTOCP` for any candidate horizon $\hat{N} \in \mathbb{N}$.

## Main declarations

- `Papers.arxiv_2512_20391.erratum1StateConstraintSet`,
  `Papers.arxiv_2512_20391.erratum1InitState`,
  `Papers.arxiv_2512_20391.isSwarmCollisionFree_contingencyPos_erratum1InitState`,
  `Papers.arxiv_2512_20391.erratum1Step0Input`,
  `Papers.arxiv_2512_20391.erratum1Step1State`,
  `Papers.arxiv_2512_20391.erratum1_truncatedFTOCP_ctg_collision_at_step5`,
  `Papers.arxiv_2512_20391.erratum1_truncatedFTOCP_step1_infeasible`.

## Source correspondence

In `MultiAgentMPC_vf.tex` (`arXiv:2512.20391v3`):
- Eq. (26h) (`MultiAgentMPC_vf.tex:584-585`), Lemma 11 (`MultiAgentMPC_vf.tex:673-675`), and
  Theorem 12 (`MultiAgentMPC_vf.tex:694-696`):
  `erratum1InitState`, `erratum1Step0Input`, `erratum1Step1State`,
  `erratum1_truncatedFTOCP_ctg_collision_at_step5`, `erratum1_truncatedFTOCP_step1_infeasible`.

## Formalization Notes

Documents the discrepancy in Eq. (26h) (`MultiAgentMPC_vf.tex:584-585`) of `arXiv:2512.20391v3`;
see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2512_20391

open Matrix

/-! ### Collinear axis helpers for Euclidean separation and bisecting half-spaces -/

section AxisHelpers
variable {d : ℕ} [NeZero d]

private lemma norm_single_zero : ‖(EuclideanSpace.single (0 : Fin d) (1 : ℝ))‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 0

private lemma norm_smul_single_zero (c : ℝ) :
    ‖c • (EuclideanSpace.single (0 : Fin d) (1 : ℝ))‖ = |c| := by
  rw [norm_smul, norm_single_zero, mul_one, Real.norm_eq_abs]

private lemma dist_smul_single_zero (a b : ℝ) :
    dist (a • (EuclideanSpace.single (0 : Fin d) (1 : ℝ)))
      (b • (EuclideanSpace.single (0 : Fin d) (1 : ℝ))) = |a - b| := by
  rw [dist_eq_norm, ← sub_smul, norm_smul_single_zero]

private lemma inner_single_zero_left (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (EuclideanSpace.single (0 : Fin d) (1 : ℝ)) x = x 0 := by
  simpa using EuclideanSpace.inner_single_left (0 : Fin d) (1 : ℝ) x

private lemma apply_zero_le_norm (x : EuclideanSpace ℝ (Fin d)) : x 0 ≤ ‖x‖ :=
  (le_abs_self (x 0)).trans (Real.norm_eq_abs (x 0) ▸ PiLp.norm_apply_le x 0)

private lemma bisectorDist_smul_of_lt {a b : ℝ} (hab : a < b) :
    bisectorDist (a • (EuclideanSpace.single (0 : Fin d) (1 : ℝ)))
      (b • (EuclideanSpace.single (0 : Fin d) (1 : ℝ))) = b - a := by
  rw [bisectorDist_eq_dist, dist_smul_single_zero, abs_sub_comm, abs_of_pos (sub_pos.mpr hab)]

private lemma bisectorNormal_smul_of_lt {a b : ℝ} (hab : a < b) :
    bisectorNormal (a • (EuclideanSpace.single (0 : Fin d) (1 : ℝ)))
      (b • (EuclideanSpace.single (0 : Fin d) (1 : ℝ))) = EuclideanSpace.single 0 1 := by
  rw [bisectorNormal_def, bisectorDist_smul_of_lt hab, ← sub_smul, smul_smul,
    inv_mul_cancel₀ (sub_pos.mpr hab).ne', one_smul]

private lemma mem_bisectorHalfSpace_smul_left {ρ a b : ℝ} (hab : a < b)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ bisectorHalfSpace ρ (a • (EuclideanSpace.single (0 : Fin d) (1 : ℝ)))
      (b • (EuclideanSpace.single (0 : Fin d) (1 : ℝ))) ↔ x 0 ≤ (a + b) / 2 - ρ := by
  rw [mem_bisectorHalfSpace_iff, bisectorBound_def, bisectorNormal_smul_of_lt hab,
    bisectorDist_smul_of_lt hab, inner_single_zero_left, inner_single_zero_left]
  simp only [PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma mem_bisectorHalfSpace_smul_right {ρ a b : ℝ} (hab : a < b)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ bisectorHalfSpace ρ (b • (EuclideanSpace.single (0 : Fin d) (1 : ℝ)))
      (a • (EuclideanSpace.single (0 : Fin d) (1 : ℝ))) ↔ (a + b) / 2 + ρ ≤ x 0 := by
  rw [mem_bisectorHalfSpace_iff, bisectorBound_def, bisectorNormal_swap,
    bisectorNormal_smul_of_lt hab, bisectorDist_comm, bisectorDist_smul_of_lt hab,
    inner_neg_left, inner_neg_left, inner_single_zero_left, inner_single_zero_left]
  simp only [PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end AxisHelpers

private lemma isMinOn_sum_norm_sub_sq {d N : ℕ} (a_ref : Fin N → EuclideanSpace ℝ (Fin d))
    {D : Set (Fin N → EuclideanSpace ℝ (Fin d))} :
    IsMinOn (fun a ↦ ∑ i : Fin N, ‖a i - a_ref i‖ ^ 2) D a_ref := fun _ _ ↦ by
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-! ### Truncated-horizon counterexample to multi-step contingency separation and step-1 FTOCP -/

section Erratum1Counterexample

/-- Velocity-bounded state set $\{\mathbf{s} \in \mathbb{R}^6 \mid \|\mathbf{v}\|_2 \le 3\}$. -/
@[nolint defsWithUnderscore]
def erratum1StateConstraintSet (_ : Fin 2) : Set (Fin 3 ⊕ Fin 3 → ℝ) :=
  cmcStateConstraintSet Set.univ 3

theorem erratum1StateConstraintSet_def (m : Fin 2) :
    erratum1StateConstraintSet m = cmcStateConstraintSet Set.univ 3 := by rfl

/-- Initial two-agent states in $\mathbb{R}^6$: agent `0` starts at rest at `0`, while agent `1`
starts at $(7/2)\,\mathbf{e}_0$ with velocity $-3\,\mathbf{e}_0$. -/
@[nolint defsWithUnderscore]
noncomputable def erratum1InitState : Fin 2 → Fin 3 ⊕ Fin 3 → ℝ
  | 0 => cmcStateVec 0 0
  | 1 => cmcStateVec ((7 / 2 : ℝ) • EuclideanSpace.single 0 1)
      ((-3 : ℝ) • EuclideanSpace.single 0 1)

theorem erratum1InitState_def (m : Fin 2) : erratum1InitState m = match m with
    | 0 => cmcStateVec 0 0
    | 1 => cmcStateVec ((7 / 2 : ℝ) • EuclideanSpace.single 0 1)
        ((-3 : ℝ) • EuclideanSpace.single 0 1) := by rfl

@[simp, grind =] lemma erratum1InitState_zero : erratum1InitState 0 = cmcStateVec 0 0 := by rfl
@[simp, grind =] lemma erratum1InitState_one : erratum1InitState 1 =
    cmcStateVec ((7 / 2 : ℝ) • EuclideanSpace.single 0 1)
      ((-3 : ℝ) • EuclideanSpace.single 0 1) := by rfl

/-- Both initial states in `erratum1InitState` satisfy `‖v‖ ≤ 3`. -/
theorem erratum1InitState_mem_stateConstraintSet (m : Fin 2) :
    erratum1InitState m ∈ erratum1StateConstraintSet m := by
  fin_cases m <;> simp [erratum1StateConstraintSet_def, norm_smul_single_zero]

lemma contingencyHorizon_erratum1InitState_zero :
    contingencyHorizon 3 (1 / 5) (cmcVel (erratum1InitState 0)) = 0 := by simp

lemma contingencyHorizon_erratum1InitState_one :
    contingencyHorizon 3 (1 / 5) (cmcVel (erratum1InitState 1)) = 5 := by
  rw [erratum1InitState_one, cmcVel_cmcStateVec, contingencyHorizon_def, norm_smul_single_zero,
    show |(-3 : ℝ)| / (3 * (1 / 5)) = ((5 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]

/-- Every agent's initial contingency horizon in `erratum1InitState` is at most $5$. -/
theorem contingencyHorizon_erratum1InitState_le (m : Fin 2) :
    contingencyHorizon 3 (1 / 5) (cmcVel (erratum1InitState m)) ≤ 5 := by
  fin_cases m
  · change contingencyHorizon 3 (1 / 5) (cmcVel (erratum1InitState 0)) ≤ 5
    rw [contingencyHorizon_erratum1InitState_zero]; decide
  · change contingencyHorizon 3 (1 / 5) (cmcVel (erratum1InitState 1)) ≤ 5
    rw [contingencyHorizon_erratum1InitState_one]

private lemma contingencyPos_erratum1InitState_zero (i : ℕ) :
    contingencyPos 3 (1 / 5) (erratum1InitState 0) i = 0 := by
  rw [contingencyPos_def, contingencyTraj_def, contingencyHorizon_erratum1InitState_zero,
    contingencyStepTraj_zero_horizon_of_vel_eq_zero (1 / 5) (by simp) i]; simp

private lemma contingencyPos_erratum1InitState_one_eq (i : ℕ) :
    contingencyPos 3 (1 / 5) (erratum1InitState 1) i =
      (7 / 2 - 3 * ((min i 5 : ℕ) : ℝ) * (10 - ((min i 5 : ℕ) : ℝ)) / 50) •
        EuclideanSpace.single (0 : Fin 3) 1 := by
  have hdt : (0 : ℝ) < 1 / 5 := by norm_num
  have hred : contingencyPos 3 (1 / 5) (erratum1InitState 1) i =
      contingencyPos 3 (1 / 5) (erratum1InitState 1) (min i 5) := by
    by_cases hi : i ≤ 5; · rw [Nat.min_eq_left hi]
    · have hle : contingencyHorizon 3 (1 / 5) (cmcVel (erratum1InitState 1)) ≤ i := by
        rw [contingencyHorizon_erratum1InitState_one]; omega
      rw [Nat.min_eq_right (by omega), contingencyPos_eq_of_le (by norm_num) hdt hle,
        contingencyHorizon_erratum1InitState_one]
  rw [hred, contingencyPos_def, contingencyTraj_def, contingencyHorizon_erratum1InitState_one,
    cmcPos_contingencyStepTraj_of_le hdt (by decide) (Nat.min_le_right i 5),
    erratum1InitState_one, cmcPos_cmcStateVec, cmcVel_cmcStateVec, smul_smul, ← add_smul]
  congr 1; ring

private lemma two_le_contingencyPos_coord_erratum1InitState_one (i : ℕ) :
    2 ≤ 7 / 2 - 3 * ((min i 5 : ℕ) : ℝ) * (10 - ((min i 5 : ℕ) : ℝ)) / 50 := by
  set k : ℕ := min i 5; nlinarith [sq_nonneg ((k : ℝ) - 5)]

/-- Canonical contingency trajectories from `erratum1InitState` are collision-free across all
steps $i \in \mathbb{N}$. -/
theorem isSwarmCollisionFree_contingencyPos_erratum1InitState (i : ℕ) :
    IsSwarmCollisionFree 1 (fun m ↦ contingencyPos 3 (1 / 5) (erratum1InitState m) i) := by
  have hpair : IsCollisionFreePair 1 (contingencyPos 3 (1 / 5) (erratum1InitState 0) i)
      (contingencyPos 3 (1 / 5) (erratum1InitState 1) i) := by
    rw [isCollisionFreePair_iff, contingencyPos_erratum1InitState_zero,
      contingencyPos_erratum1InitState_one_eq,
      show (0 : EuclideanSpace ℝ (Fin 3)) = (0 : ℝ) • EuclideanSpace.single 0 1 by simp,
      dist_smul_single_zero, abs_sub_comm,
      abs_of_nonneg (by linarith [two_le_contingencyPos_coord_erratum1InitState_one i])]
    linarith [two_le_contingencyPos_coord_erratum1InitState_one i]
  rw [isSwarmCollisionFree_iff]; intro m j hmj; fin_cases m <;> fin_cases j <;> dsimp only
  · exact absurd rfl hmj
  · exact hpair
  · exact hpair.symm
  · exact absurd rfl hmj

/-- Initial positions in `erratum1InitState` are separated by $7/2 \ge 2\rho = 2$. -/
theorem isSwarmCollisionFree_erratum1InitState :
    IsSwarmCollisionFree 1 (fun m ↦ cmcPos (erratum1InitState m)) := by
  simpa only [contingencyPos_zero] using isSwarmCollisionFree_contingencyPos_erratum1InitState 0

/-- Nominal step-`0` control sequences of horizon $N = 12$ for the two-agent counterexample. -/
@[nolint defsWithUnderscore]
noncomputable def erratum1Step0Input : Fin 2 → Fin 12 → EuclideanSpace ℝ (Fin 3)
  | 0 => fun l ↦
    if l.1 = 0 then (3 : ℝ) • EuclideanSpace.single 0 1
    else if l.1 = 1 then (-3 : ℝ) • EuclideanSpace.single 0 1 else 0
  | 1 => fun l ↦ if l.1 < 5 then (3 : ℝ) • EuclideanSpace.single 0 1 else 0

theorem erratum1Step0Input_def (m : Fin 2) (l : Fin 12) : erratum1Step0Input m l = match m with
    | 0 =>
      if l.1 = 0 then (3 : ℝ) • EuclideanSpace.single 0 1
      else if l.1 = 1 then (-3 : ℝ) • EuclideanSpace.single 0 1 else 0
    | 1 => if l.1 < 5 then (3 : ℝ) • EuclideanSpace.single 0 1 else 0 := by fin_cases m <;> rfl

/-- Strictly convex quadratic cost uniquely minimized at `erratum1Step0Input m`. -/
@[nolint defsWithUnderscore]
noncomputable def erratum1Step0Cost (m : Fin 2) (a : Fin 12 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 12, ‖a i - erratum1Step0Input m i‖ ^ 2

theorem erratum1Step0Cost_def (m : Fin 2) (a : Fin 12 → EuclideanSpace ℝ (Fin 3)) :
    erratum1Step0Cost m a = ∑ i : Fin 12, ‖a i - erratum1Step0Input m i‖ ^ 2 := by rfl

/-- Closed-loop state at step $k = 1$ resulting from `erratum1Step0Input`. -/
@[nolint defsWithUnderscore]
noncomputable def erratum1Step1State (m : Fin 2) : Fin 3 ⊕ Fin 3 → ℝ :=
  nominalPredState (1 / 5) (erratum1InitState m) (erratum1Step0Input m) 1

theorem erratum1Step1State_def (m : Fin 2) : erratum1Step1State m =
    nominalPredState (1 / 5) (erratum1InitState m) (erratum1Step0Input m) 1 := by rfl

private lemma erratum1Step1State_zero_eq :
    erratum1Step1State 0 = cmcStateVec ((3 / 50 : ℝ) • EuclideanSpace.single 0 1)
      ((3 / 5 : ℝ) • EuclideanSpace.single 0 1) := by
  rw [← cmcStateVec_cmcPos_cmcVel (erratum1Step1State 0), erratum1Step1State_def,
    cmcPos_nominalPredState_one, cmcVel_nominalPredState_one, ftocpFirstInput_of_neZero]
  simp only [erratum1InitState_zero, cmcPos_cmcStateVec, cmcVel_cmcStateVec, smul_zero, add_zero,
    zero_add, erratum1Step0Input_def, Fin.val_zero, ↓reduceIte, smul_smul]; norm_num

private lemma erratum1Step1State_one_eq :
    erratum1Step1State 1 = cmcStateVec ((74 / 25 : ℝ) • EuclideanSpace.single 0 1)
      ((-12 / 5 : ℝ) • EuclideanSpace.single 0 1) := by
  rw [← cmcStateVec_cmcPos_cmcVel (erratum1Step1State 1), erratum1Step1State_def,
    cmcPos_nominalPredState_one, cmcVel_nominalPredState_one, ftocpFirstInput_of_neZero]
  simp only [erratum1InitState_one, cmcPos_cmcStateVec, cmcVel_cmcStateVec, erratum1Step0Input_def,
    Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, smul_smul, ← add_smul]; norm_num

private lemma nominalPredState_erratum1_zero_mem (i : ℕ) :
    nominalPredState (1 / 5) (erratum1InitState 0) (erratum1Step0Input 0) i ∈
      erratum1StateConstraintSet 0 := by
  rw [erratum1StateConstraintSet_def, mem_cmcStateConstraintSet_iff]; refine ⟨Set.mem_univ _, ?_⟩
  have hvel : ∀ k : ℕ, 2 ≤ k →
      cmcVel (nominalPredState (1 / 5) (erratum1InitState 0) (erratum1Step0Input 0) k) = 0 := by
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; induction m with
    | zero =>
      rw [Nat.add_zero, nominalPredState_def, cmcVel_doubleIntegratorRollout_succ,
        cmcVel_doubleIntegratorRollout_succ, cmcVel_doubleIntegratorRollout_zero]
      simp [erratum1Step0Input_def, smul_smul]
    | succ m ih =>
      rw [Nat.add_succ, nominalPredState_def, cmcVel_doubleIntegratorRollout_succ,
        ← nominalPredState_def, ih (Nat.le_add_right 2 m)]
      have hne1 : 2 + m ≠ 1 := by omega
      by_cases hlt : 2 + m < 12 <;> simp [erratum1Step0Input_def, hlt, hne1]
  rcases i with _ | _ | k
  · simp
  · rw [← erratum1Step1State_def, erratum1Step1State_zero_eq, cmcVel_cmcStateVec,
      norm_smul_single_zero]; norm_num
  · rw [hvel (k + 2) (by omega)]; norm_num

private lemma nominalPredState_erratum1_one_eq_contingencyStepTraj (i : ℕ) :
    nominalPredState (1 / 5) (erratum1InitState 1) (erratum1Step0Input 1) i =
      contingencyStepTraj (1 / 5) 5 (erratum1InitState 1) i := by
  rw [nominalPredState_def, contingencyStepTraj_def]
  refine doubleIntegratorRollout_congr fun l _ ↦ ?_
  rw [erratum1InitState_one, cmcVel_cmcStateVec, contingencyStepAccel_def]
  by_cases hl5 : l < 5
  · have hl12 : l < 12 := by omega
    simp only [hl12, ↓reduceDIte, erratum1Step0Input_def, hl5, ↓reduceIte, smul_smul]; norm_num
  · by_cases hl12 : l < 12 <;> simp [hl12, erratum1Step0Input_def, hl5]

private lemma contingencyStepTraj_erratum1_one_mem (i : ℕ) :
    contingencyStepTraj (1 / 5) 5 (erratum1InitState 1) i ∈ erratum1StateConstraintSet 1 := by
  rw [erratum1StateConstraintSet_def, mem_cmcStateConstraintSet_iff]; refine ⟨Set.mem_univ _, ?_⟩
  by_cases hi : i ≤ 5
  · rw [cmcVel_contingencyStepTraj_of_le (by norm_num) (by decide) hi, erratum1InitState_one,
      cmcVel_cmcStateVec, smul_smul, norm_smul_single_zero, abs_le]
    exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) i],
      by nlinarith [show (i : ℝ) ≤ 5 by exact_mod_cast hi]⟩
  · rw [cmcVel_contingencyStepTraj_eq_zero_of_le (by norm_num) (by decide) (by omega)]; norm_num

private lemma ftocpCtgState_erratum1_zero_two :
    ftocpCtgState (1 / 5) 1 (erratum1InitState 0) (ftocpFirstInput (erratum1Step0Input 0)) 2 =
      cmcStateVec ((3 / 25 : ℝ) • EuclideanSpace.single 0 1) 0 := by
  have hdt : (0 : ℝ) < 1 / 5 := by norm_num
  rw [ftocpCtgState_succ_eq_contingencyStepTraj hdt (Or.inl Nat.one_pos) 1,
    ← nominalPredState_one_eq_ftocpCtgState_one, ← erratum1Step1State_def,
    erratum1Step1State_zero_eq, ← cmcStateVec_cmcPos_cmcVel (contingencyStepTraj _ _ _ _),
    cmcPos_contingencyStepTraj_of_le hdt Nat.one_pos le_rfl,
    cmcVel_contingencyStepTraj_eq_zero_of_le hdt Nat.one_pos le_rfl,
    cmcPos_cmcStateVec, cmcVel_cmcStateVec, smul_smul, ← add_smul]; norm_num

private lemma ftocpCtgState_erratum1_one_succ (j : ℕ) :
    ftocpCtgState (1 / 5) 4 (erratum1InitState 1)
      (ftocpFirstInput (erratum1Step0Input 1)) (j + 1) =
      contingencyStepTraj (1 / 5) 5 (erratum1InitState 1) (j + 1) := by
  have hdt : (0 : ℝ) < 1 / 5 := by norm_num
  rw [ftocpCtgState_succ_eq_contingencyStepTraj hdt (Or.inl (by decide)) j,
    ← nominalPredState_one_eq_ftocpCtgState_one,
    nominalPredState_erratum1_one_eq_contingencyStepTraj 1]
  exact (contingencyStepTraj_succ_eq (dt := 1 / 5) (K := 5) hdt (by decide)
    (erratum1InitState 1) j).symm

/-- Under truncated FTOCP at step $k = 0$ from `erratum1InitState`, Branch (3b) with candidate
horizon $\hat{N} = 5$ is empty for agent `1`. -/
theorem not_exists_isFeasibleTruncatedFTOCP_erratum1InitState_one_five :
    ¬ ∃ a : Fin 12 → EuclideanSpace ℝ (Fin 3),
      IsFeasibleTruncatedFTOCP 1 3 (1 / 5) erratum1StateConstraintSet erratum1InitState 1 5 a := by
  rintro ⟨a, ha⟩; have hdt : (0 : ℝ) < 1 / 5 := by norm_num
  rw [isFeasibleTruncatedFTOCP_iff] at ha
  have ha0_coord : (ftocpFirstInput a) 0 ≤ 3 :=
    (apply_zero_le_norm (ftocpFirstInput a)).trans (ftocpFirstInput_of_neZero a ▸ ha.1 0)
  have hmem := ha.2.2.2 6 (by omega) (by omega) 0 (by decide)
  rw [ctgAvoidanceHalfSpace_def, contingencyPos_erratum1InitState_zero,
    contingencyPos_erratum1InitState_one_eq 6,
    show (0 : EuclideanSpace ℝ (Fin 3)) = (0 : ℝ) • EuclideanSpace.single 0 1 by simp,
    show (7 / 2 - 3 * ((min 6 5 : ℕ) : ℝ) * (10 - ((min 6 5 : ℕ) : ℝ)) / 50) = (2 : ℝ) by
      norm_num,
    mem_bisectorHalfSpace_smul_right (by norm_num)] at hmem
  have hpos6 : cmcPos (ftocpCtgState (1 / 5) 5 (erratum1InitState 1) (ftocpFirstInput a) 6) =
      cmcPos (erratum1InitState 1) + (1 / 5 : ℝ) • cmcVel (erratum1InitState 1) +
        ((1 / 5 : ℝ) ^ 2 / 2) • ftocpFirstInput a +
        ((1 / 5 : ℝ) * (5 : ℕ) * (2 * (5 : ℕ) - (5 : ℕ)) / (2 * (5 : ℕ))) •
          (cmcVel (erratum1InitState 1) + (1 / 5 : ℝ) • ftocpFirstInput a) := by
    rw [ftocpCtgState_succ_eq_contingencyStepTraj hdt (Or.inl (by decide)) 5,
      cmcPos_contingencyStepTraj_of_le hdt (by decide) le_rfl,
      cmcPos_ftocpCtgState_one, cmcVel_ftocpCtgState_one]
  rw [hpos6, erratum1InitState_one, cmcPos_cmcStateVec, cmcVel_cmcStateVec] at hmem
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul,
    mul_one] at hmem
  linarith

/-- Counterexample to multi-step contingency collision avoidance under `IsFeasibleTruncatedFTOCP`:
from `erratum1InitState`, both agents follow the three-branch CMC cascade at $k = 0$ with confirmed
horizons $\hat{N}_1^{(0)} = 1$ and $\hat{N}_1^{(1)} = 4$ and global cost optimality, yet at
prediction step $i = 5 \le N$ their augmented contingency positions lie at distance $47 / 25 < 2$.
-/
theorem erratum1_truncatedFTOCP_ctg_collision_at_step5 :
    (contingencyHorizon 3 (1 / 5) (cmcVel (erratum1InitState 0)) < 5 ∧
      IsFeasibleTruncatedFTOCP 1 3 (1 / 5) erratum1StateConstraintSet erratum1InitState 0 1
        (erratum1Step0Input 0) ∧
      IsConfirmedHorizon 3 (1 / 5) (erratum1InitState 0) 1 (erratum1Step0Input 0) ∧
      IsMinOn (erratum1Step0Cost 0)
        {a | IsFeasibleTruncatedFTOCP 1 3 (1 / 5) erratum1StateConstraintSet erratum1InitState 0 1
          a} (erratum1Step0Input 0)) ∧
    (¬ contingencyHorizon 3 (1 / 5) (cmcVel (erratum1InitState 1)) < 5 ∧
      (¬ ∃ a : Fin 12 → EuclideanSpace ℝ (Fin 3),
        IsFeasibleTruncatedFTOCP 1 3 (1 / 5) erratum1StateConstraintSet erratum1InitState 1 5 a) ∧
      IsFeasibleTruncatedFTOCP 1 3 (1 / 5) erratum1StateConstraintSet erratum1InitState 1 4
        (erratum1Step0Input 1) ∧
      ‖WithLp.toLp 2 (doubleIntegratorVelProj 3 *ᵥ
          nominalPredState (1 / 5) (erratum1InitState 1) (erratum1Step0Input 1) 1)‖ ≤
        3 * (4 : ℝ) * (1 / 5) ∧
      IsConfirmedHorizon 3 (1 / 5) (erratum1InitState 1) 4 (erratum1Step0Input 1) ∧
      IsMinOn (erratum1Step0Cost 1)
        {a | IsFeasibleTruncatedFTOCP 1 3 (1 / 5) erratum1StateConstraintSet erratum1InitState 1 4
          a ∧ ‖WithLp.toLp 2 (doubleIntegratorVelProj 3 *ᵥ
            nominalPredState (1 / 5) (erratum1InitState 1) a 1)‖ ≤ 3 * (4 : ℝ) * (1 / 5)}
        (erratum1Step0Input 1)) ∧
    dist (cmcPos (ftocpCtgState (1 / 5) 1 (erratum1InitState 0)
        (ftocpFirstInput (erratum1Step0Input 0)) 5))
      (cmcPos (ftocpCtgState (1 / 5) 4 (erratum1InitState 1)
        (ftocpFirstInput (erratum1Step0Input 1)) 5)) = 47 / 25 ∧
    ¬ IsCollisionFreePair 1
      (cmcPos (ftocpCtgState (1 / 5) 1 (erratum1InitState 0)
        (ftocpFirstInput (erratum1Step0Input 0)) 5))
      (cmcPos (ftocpCtgState (1 / 5) 4 (erratum1InitState 1)
        (ftocpFirstInput (erratum1Step0Input 1)) 5)) := by
  have hfeas0 : IsFeasibleTruncatedFTOCP 1 3 (1 / 5) erratum1StateConstraintSet erratum1InitState
      0 1 (erratum1Step0Input 0) := by
    rw [isFeasibleTruncatedFTOCP_iff]
    refine ⟨fun l ↦ ?_, fun i _ _ ↦ nominalPredState_erratum1_zero_mem i, fun i hi₁ hi₂ ↦ ?_,
      fun i hi₁ hi₂ j hj0 ↦ ?_⟩
    · rw [erratum1Step0Input_def]; split_ifs <;> simp [norm_smul_single_zero]
    · have hi2 : i = 2 := by omega
      subst hi2; rw [ftocpCtgState_erratum1_zero_two, erratum1StateConstraintSet_def]; simp
    · have hj1 : j = 1 := by fin_cases j <;> omega
      subst hj1
      rw [ctgAvoidanceHalfSpace_def, contingencyPos_erratum1InitState_zero,
        contingencyPos_erratum1InitState_one_eq i,
        show (0 : EuclideanSpace ℝ (Fin 3)) = (0 : ℝ) • EuclideanSpace.single 0 1 by simp]
      have hpos : 0 < 7 / 2 - 3 * ((min i 5 : ℕ) : ℝ) * (10 - ((min i 5 : ℕ) : ℝ)) / 50 := by
        linarith [two_le_contingencyPos_coord_erratum1InitState_one i]
      rw [mem_bisectorHalfSpace_smul_left hpos]
      rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
      · rw [← nominalPredState_one_eq_ftocpCtgState_one, ← erratum1Step1State_def,
          erratum1Step1State_zero_eq, cmcPos_cmcStateVec]
        simp only [PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one]; norm_num
      · rw [ftocpCtgState_erratum1_zero_two, cmcPos_cmcStateVec]
        simp only [PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one]; norm_num
  have hconf0 : IsConfirmedHorizon 3 (1 / 5) (erratum1InitState 0) 1 (erratum1Step0Input 0) := by
    rw [isConfirmedHorizon_iff, ← erratum1Step1State_def, erratum1Step1State_zero_eq,
      cmcVel_cmcStateVec, contingencyHorizon_def, norm_smul_single_zero,
      show |(3 / 5 : ℝ)| / (3 * (1 / 5)) = ((1 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  have hfeas1 : IsFeasibleTruncatedFTOCP 1 3 (1 / 5) erratum1StateConstraintSet erratum1InitState
      1 4 (erratum1Step0Input 1) := by
    rw [isFeasibleTruncatedFTOCP_iff]
    refine ⟨fun l ↦ ?_, fun i _ _ ↦ ?_, fun i hi₁ _ ↦ ?_, fun i hi₁ _ j hj1 ↦ ?_⟩
    · rw [erratum1Step0Input_def]; split_ifs <;> simp [norm_smul_single_zero]
    · rw [nominalPredState_erratum1_one_eq_contingencyStepTraj i]
      exact contingencyStepTraj_erratum1_one_mem i
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i by omega)
      rw [Nat.add_comm 1 k, ftocpCtgState_erratum1_one_succ k]
      exact contingencyStepTraj_erratum1_one_mem (k + 1)
    · have hj0 : j = 0 := by fin_cases j <;> omega
      subst hj0; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi₁
      rw [Nat.add_comm 1 k, ftocpCtgState_erratum1_one_succ k, ctgAvoidanceHalfSpace_def]
      have hpos_eq : cmcPos (contingencyStepTraj (1 / 5) 5 (erratum1InitState 1) (k + 1)) =
          contingencyPos 3 (1 / 5) (erratum1InitState 1) (k + 1) := by
        rw [contingencyPos_def, contingencyTraj_def, contingencyHorizon_erratum1InitState_one]
      rw [hpos_eq, self_mem_bisectorHalfSpace_iff]
      exact isSwarmCollisionFree_iff.mp
        (isSwarmCollisionFree_contingencyPos_erratum1InitState (k + 1)) (by decide)
  have hvel1 : ‖WithLp.toLp 2 (doubleIntegratorVelProj 3 *ᵥ
      nominalPredState (1 / 5) (erratum1InitState 1) (erratum1Step0Input 1) 1)‖ ≤
      3 * (4 : ℝ) * (1 / 5) := by
    rw [norm_toLp_doubleIntegratorVelProj_mulVec, ← erratum1Step1State_def,
      erratum1Step1State_one_eq, cmcVel_cmcStateVec, norm_smul_single_zero]; norm_num
  have hconf1 : IsConfirmedHorizon 3 (1 / 5) (erratum1InitState 1) 4 (erratum1Step0Input 1) := by
    rw [isConfirmedHorizon_iff, ← erratum1Step1State_def, erratum1Step1State_one_eq,
      cmcVel_cmcStateVec, contingencyHorizon_def, norm_smul_single_zero,
      show |(-12 / 5 : ℝ)| / (3 * (1 / 5)) = ((4 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  have hdist5 : dist (cmcPos (ftocpCtgState (1 / 5) 1 (erratum1InitState 0)
        (ftocpFirstInput (erratum1Step0Input 0)) 5))
      (cmcPos (ftocpCtgState (1 / 5) 4 (erratum1InitState 1)
        (ftocpFirstInput (erratum1Step0Input 1)) 5)) = 47 / 25 := by
    rw [ftocpCtgState_eq_of_succ_le (1 / 5) (show 1 + 1 ≤ 5 by omega),
      ftocpCtgState_erratum1_zero_two, cmcPos_cmcStateVec,
      show (5 : ℕ) = 4 + 1 from rfl, ftocpCtgState_erratum1_one_succ 4,
      show cmcPos (contingencyStepTraj (1 / 5) 5 (erratum1InitState 1) (4 + 1)) =
        contingencyPos 3 (1 / 5) (erratum1InitState 1) 5 by
        rw [contingencyPos_def, contingencyTraj_def, contingencyHorizon_erratum1InitState_one],
      contingencyPos_erratum1InitState_one_eq 5, dist_smul_single_zero]; norm_num
  refine ⟨⟨by rw [contingencyHorizon_erratum1InitState_zero]; decide, hfeas0, hconf0, ?_⟩,
    ⟨by rw [contingencyHorizon_erratum1InitState_one]; decide,
      not_exists_isFeasibleTruncatedFTOCP_erratum1InitState_one_five, hfeas1, hvel1, hconf1, ?_⟩,
    hdist5, ?_⟩
  · simpa only [funext (erratum1Step0Cost_def 0)] using
      isMinOn_sum_norm_sub_sq (erratum1Step0Input 0)
  · simpa only [funext (erratum1Step0Cost_def 1)] using
      isMinOn_sum_norm_sub_sq (erratum1Step0Input 1)
  · rw [isCollisionFreePair_iff, hdist5]; norm_num

/-- At step $k = 1$ (`erratum1Step1State`), no input sequence satisfies `IsFeasibleTruncatedFTOCP`
for agent `1` under any candidate horizon $\hat{N} \ge 3$. -/
theorem not_isFeasibleTruncatedFTOCP_erratum1Step1State_of_three_le {N_hat : ℕ} (hN : 3 ≤ N_hat)
    (a : Fin 12 → EuclideanSpace ℝ (Fin 3)) :
    ¬ IsFeasibleTruncatedFTOCP 1 3 (1 / 5) erratum1StateConstraintSet erratum1Step1State 1 N_hat
      a := by
  intro ha; have hdt : (0 : ℝ) < 1 / 5 := by norm_num
  rw [isFeasibleTruncatedFTOCP_iff] at ha
  have ha0_coord : (ftocpFirstInput a) 0 ≤ 3 :=
    (apply_zero_le_norm (ftocpFirstInput a)).trans (ftocpFirstInput_of_neZero a ▸ ha.1 0)
  have hhor0 : contingencyHorizon 3 (1 / 5) (cmcVel (erratum1Step1State 0)) = 1 := by
    rw [erratum1Step1State_zero_eq, cmcVel_cmcStateVec, contingencyHorizon_def,
      norm_smul_single_zero, show |(3 / 5 : ℝ)| / (3 * (1 / 5)) = ((1 : ℕ) : ℝ) by norm_num,
      Nat.ceil_natCast]
  have hhor1 : contingencyHorizon 3 (1 / 5) (cmcVel (erratum1Step1State 1)) = 4 := by
    rw [erratum1Step1State_one_eq, cmcVel_cmcStateVec, contingencyHorizon_def,
      norm_smul_single_zero, show |(-12 / 5 : ℝ)| / (3 * (1 / 5)) = ((4 : ℕ) : ℝ) by norm_num,
      Nat.ceil_natCast]
  have hp0_4 : contingencyPos 3 (1 / 5) (erratum1Step1State 0) 4 =
      (3 / 25 : ℝ) • EuclideanSpace.single 0 1 := by
    rw [contingencyPos_eq_of_le (by norm_num) hdt (by omega), hhor0, contingencyPos_def,
      contingencyTraj_def, hhor0, cmcPos_contingencyStepTraj_of_le hdt Nat.one_pos le_rfl,
      erratum1Step1State_zero_eq, cmcPos_cmcStateVec, cmcVel_cmcStateVec, smul_smul, ← add_smul]
    norm_num
  have hp1_4 : contingencyPos 3 (1 / 5) (erratum1Step1State 1) 4 =
      (2 : ℝ) • EuclideanSpace.single 0 1 := by
    rw [contingencyPos_def, contingencyTraj_def, hhor1,
      cmcPos_contingencyStepTraj_of_le hdt (by decide) le_rfl,
      erratum1Step1State_one_eq, cmcPos_cmcStateVec, cmcVel_cmcStateVec, smul_smul, ← add_smul]
    norm_num
  have hmem := ha.2.2.2 4 (by omega) (by omega) 0 (by decide)
  rw [ctgAvoidanceHalfSpace_def, hp0_4, hp1_4, mem_bisectorHalfSpace_smul_right (by norm_num)]
    at hmem
  have hpos4 : cmcPos (ftocpCtgState (1 / 5) N_hat (erratum1Step1State 1) (ftocpFirstInput a) 4) =
      cmcPos (erratum1Step1State 1) + (1 / 5 : ℝ) • cmcVel (erratum1Step1State 1) +
        ((1 / 5 : ℝ) ^ 2 / 2) • ftocpFirstInput a +
        ((1 / 5 : ℝ) * (3 : ℕ) * (2 * (N_hat : ℝ) - (3 : ℕ)) / (2 * (N_hat : ℝ))) •
          (cmcVel (erratum1Step1State 1) + (1 / 5 : ℝ) • ftocpFirstInput a) := by
    rw [ftocpCtgState_succ_eq_contingencyStepTraj hdt (Or.inl (by omega)) 3,
      cmcPos_contingencyStepTraj_of_le hdt (by omega) hN,
      cmcPos_ftocpCtgState_one, cmcVel_ftocpCtgState_one]
  rw [hpos4, erratum1Step1State_one_eq, cmcPos_cmcStateVec, cmcVel_cmcStateVec] at hmem
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul,
    mul_one] at hmem
  have hN_real : (3 : ℝ) ≤ N_hat := by exact_mod_cast hN
  have hcoef :
      (3 / 10 : ℝ) ≤ (1 / 5) * (3 : ℕ) * (2 * (N_hat : ℝ) - (3 : ℕ)) / (2 * (N_hat : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; linarith
  nlinarith

/-- Counterexample to recursive feasibility under `IsFeasibleTruncatedFTOCP`: at closed-loop step
$k = 1$ (`erratum1Step1State`), agent `1` admits no horizon-confirmed feasible solution for any
candidate horizon $\hat{N} \in \mathbb{N}$. -/
theorem erratum1_truncatedFTOCP_step1_infeasible :
    ¬ ∃ (N_hat : ℕ) (a : Fin 12 → EuclideanSpace ℝ (Fin 3)),
      IsFeasibleTruncatedFTOCP 1 3 (1 / 5) erratum1StateConstraintSet erratum1Step1State 1 N_hat a ∧
        IsConfirmedHorizon 3 (1 / 5) (erratum1Step1State 1) N_hat a := by
  rintro ⟨N_hat, a, hfeas, hconf⟩
  have hhor1 : contingencyHorizon 3 (1 / 5) (cmcVel (erratum1Step1State 1)) = 4 := by
    rw [erratum1Step1State_one_eq, cmcVel_cmcStateVec, contingencyHorizon_def,
      norm_smul_single_zero, show |(-12 / 5 : ℝ)| / (3 * (1 / 5)) = ((4 : ℕ) : ℝ) by norm_num,
      Nat.ceil_natCast]
  have hcases := contingencyHorizon_step_cases (v_k := cmcVel (erratum1Step1State 1))
    (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 1 / 5)
    (ftocpFirstInput_of_neZero a ▸ (isFeasibleTruncatedFTOCP_iff.mp hfeas).1 0)
  rw [← cmcVel_nominalPredState_one, ← isConfirmedHorizon_iff.mp hconf, hhor1] at hcases
  exact not_isFeasibleTruncatedFTOCP_erratum1Step1State_of_three_le (by omega) a hfeas

end Erratum1Counterexample

end Papers.arxiv_2512_20391
