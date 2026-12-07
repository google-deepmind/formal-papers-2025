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

public import Papers.arxiv_2512_20391.Contingency

/-!
# Cooperative Model-Based Control: Predictions, Horizon Change, FTOCP, and Convexity

Formalization of Sections V-A through V-C of Georg Schildbach, *Contingency Model-based Control
(CMC) for Communicationless Cooperative Collision Avoidance in Robot Swarms* (`arXiv:2512.20391v3`),
proved under standard Lean axioms:

1. **Nominal predictions and horizon step bounds**: finite-horizon rollout `nominalPredState`,
   variation-of-constants formula, continuity `continuous_nominalPredState`, and one-step change
   bounds on `contingencyHorizon` (`change_of_contingencyHorizon`).
2. **Candidate contingency predictions**: affine deceleration inputs `ftocpCtgInput` and candidate
   state trajectory `ftocpCtgState` with variation-of-constants up to $\hat{N} + 1$, stationarity
   for $i \ge \hat{N} + 1$, and agreement with `contingencyTraj` under a confirmed horizon.
3. **Finite-time optimal control problem (FTOCP), convexity, and compactness**: state constraint set
   `cmcStateConstraintSet`, truncated feasibility `IsFeasibleTruncatedFTOCP` and full-horizon
   feasibility `IsFeasibleFTOCP`, automatic reference-point separation
   `contingencyPos_ne_of_isFeasibleFTOCP`, horizon confirmation `IsConfirmedHorizon`, convexity
   (`convexOn_ftocpObjective`, `convexOn_ftocpAugmentedObjective`), continuity
   (`continuous_ftocpObjective`, `continuous_ftocpAugmentedObjective`), and compactness / minimizer
   attainment under closed state constraints (`isCompact_setOf_isFeasibleFTOCP`,
   `exists_isMinOn_isFeasibleFTOCP`, `exists_isMinOn_ftocpAugmentedObjective`).

## Main declarations

- `Papers.arxiv_2512_20391.nominalPredState`,
  `Papers.arxiv_2512_20391.nominalPredState_eq_pow_add_sum`,
  `Papers.arxiv_2512_20391.contingencyHorizon_step_mem`,
  `Papers.arxiv_2512_20391.contingencyHorizon_step_cases`,
  `Papers.arxiv_2512_20391.change_of_contingencyHorizon`.
- `Papers.arxiv_2512_20391.ftocpCtgInput`, `Papers.arxiv_2512_20391.ftocpCtgRollout`,
  `Papers.arxiv_2512_20391.ftocpCtgState`,
  `Papers.arxiv_2512_20391.ftocpCtgState_eq_pow_add_sum`,
  `Papers.arxiv_2512_20391.ftocpCtgState_succ_eq_contingencyStepTraj`.
- `Papers.arxiv_2512_20391.cmcStateConstraintSet`,
  `Papers.arxiv_2512_20391.IsFeasibleTruncatedFTOCP`,
  `Papers.arxiv_2512_20391.IsFeasibleFTOCP`,
  `Papers.arxiv_2512_20391.contingencyPos_ne_of_isFeasibleFTOCP`,
  `Papers.arxiv_2512_20391.IsConfirmedHorizon`,
  `Papers.arxiv_2512_20391.norm_ftocpCtgInput_le_of_isConfirmedHorizon`,
  `Papers.arxiv_2512_20391.convex_setOf_isFeasibleFTOCP`,
  `Papers.arxiv_2512_20391.convexOn_ftocpObjective`,
  `Papers.arxiv_2512_20391.convexOn_ftocpAugmentedObjective`,
  `Papers.arxiv_2512_20391.continuous_ftocpFirstInput`,
  `Papers.arxiv_2512_20391.continuous_ftocpCtgInput`,
  `Papers.arxiv_2512_20391.continuous_ftocpCtgState`,
  `Papers.arxiv_2512_20391.continuous_ftocpObjective`,
  `Papers.arxiv_2512_20391.continuous_ftocpAugmentedObjective`,
  `Papers.arxiv_2512_20391.isCompact_setOf_isFeasibleFTOCP`,
  `Papers.arxiv_2512_20391.exists_isMinOn_isFeasibleFTOCP`,
  `Papers.arxiv_2512_20391.exists_isMinOn_ftocpAugmentedObjective`.

## Source correspondence

In `MultiAgentMPC_vf.tex` (`arXiv:2512.20391v3`):
- Section V (`MultiAgentMPC_vf.tex:439-475`) and Eq. (19) (`MultiAgentMPC_vf.tex:468-473`):
  `nominalPredState`, `nominalPredState_eq_pow_add_sum`, `continuous_nominalPredState`.
- Proposition 8 (`MultiAgentMPC_vf.tex:501-512`) and Eq. (23) (`MultiAgentMPC_vf.tex:532-534`):
  `norm_sub_le_norm_vel_step_and_le_add`, `contingencyHorizon_step_mem`,
  `contingencyHorizon_step_cases`, `contingencyHorizon_step_le_maxContingencyHorizon`,
  `change_of_contingencyHorizon`.
- Eq. (20) (`MultiAgentMPC_vf.tex:477-483`) and Eq. (29c) (`MultiAgentMPC_vf.tex:625`):
  `ftocpCtgInput`, `ftocpCtgRollout`, `ftocpCtgState`, `ftocpCtgState_eq_pow_add_sum`,
  `ftocpCtgState_eq_of_succ_le`, `ftocpCtgState_succ_eq_contingencyStepTraj`.
- Section V-C (`MultiAgentMPC_vf.tex:556-630`) and Eq. (28) (`MultiAgentMPC_vf.tex:608-613`):
  `cmcStateConstraintSet`, `IsFeasibleTruncatedFTOCP`, `IsFeasibleFTOCP`, `IsConfirmedHorizon`,
  `norm_ftocpCtgInput_le_of_isConfirmedHorizon`, `convex_setOf_isFeasibleFTOCP`, `ftocpObjective`,
  `ftocpAugmentedObjective`, `convexOn_ftocpObjective`, `convexOn_ftocpAugmentedObjective`,
  `continuous_ftocpFirstInput`, `continuous_ftocpCtgInput`, `continuous_ftocpCtgState`,
  `continuous_ftocpObjective`, `continuous_ftocpAugmentedObjective`,
  `isCompact_setOf_isFeasibleFTOCP`, `exists_isMinOn_isFeasibleFTOCP`,
  `exists_isMinOn_ftocpAugmentedObjective`.

## Formalization Notes

In Eq. (26h) (`MultiAgentMPC_vf.tex:584-585`) of `arXiv:2512.20391v3`, the collision-avoidance
index runs over $i = 1, \dots, \hat{N}_{k+1}^{(m)} + 1$, whereas Step (2) of the CMC algorithm and
the recursive feasibility / collision-avoidance analysis require the augmented stationary
contingency state to satisfy the bisecting half-space constraints across all prediction steps
$i = 1, \dots, N$. Both `IsFeasibleTruncatedFTOCP` and `IsFeasibleFTOCP` are formalized here; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2512_20391

open Matrix

/-! ### Nominal predictions and one-step change of the contingency horizon -/

section NominalAndHorizonChange
variable {d N : ℕ}

/-- Nominal predicted state $\mathbf{s}_{i|k}^{(m)}$ rolled out from `s_k` under `a` (zero-extended
beyond `N`). -/
@[nolint defsWithUnderscore]
noncomputable def nominalPredState (dt : ℝ) (s_k : Fin d ⊕ Fin d → ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (i : ℕ) : Fin d ⊕ Fin d → ℝ :=
  doubleIntegratorRollout dt s_k (fun l ↦ if h : l < N then a ⟨l, h⟩ else 0) i

theorem nominalPredState_def (dt : ℝ) (s_k : Fin d ⊕ Fin d → ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (i : ℕ) :
    nominalPredState dt s_k a i =
      doubleIntegratorRollout dt s_k (fun l ↦ if h : l < N then a ⟨l, h⟩ else 0) i := by rfl

@[simp, grind =] lemma nominalPredState_zero (dt : ℝ) (s_k : Fin d ⊕ Fin d → ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) : nominalPredState dt s_k a 0 = s_k := by
  simp [nominalPredState_def]

/-- First input extracted from `a : Fin N → EuclideanSpace ℝ (Fin d)` (`0` when `N = 0`). -/
@[nolint defsWithUnderscore]
def ftocpFirstInput (a : Fin N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if h : 0 < N then a ⟨0, h⟩ else 0

theorem ftocpFirstInput_def (a : Fin N → EuclideanSpace ℝ (Fin d)) :
    ftocpFirstInput a = if h : 0 < N then a ⟨0, h⟩ else 0 := by rfl

@[simp, grind =] lemma ftocpFirstInput_of_neZero [NeZero N] (a : Fin N → EuclideanSpace ℝ (Fin d)) :
    ftocpFirstInput a = a 0 := by simp [ftocpFirstInput_def, NeZero.pos N]

lemma ftocpFirstInput_of_pos (hN : 0 < N) (a : Fin N → EuclideanSpace ℝ (Fin d)) :
    ftocpFirstInput a = a ⟨0, hN⟩ := by simp [ftocpFirstInput_def, hN]

/-- One-step nominal state $\mathbf{s}_{1|k} = \mathbf{A}\mathbf{s}_k + \mathbf{B}\mathbf{a}_{0|k}$.
-/
theorem nominalPredState_one (dt : ℝ) (s_k : Fin d ⊕ Fin d → ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) :
    nominalPredState dt s_k a 1 =
      doubleIntegratorA d dt *ᵥ s_k +
        doubleIntegratorB d dt *ᵥ (ftocpFirstInput a : Fin d → ℝ) := by
  rw [nominalPredState_def, doubleIntegratorRollout_succ, doubleIntegratorRollout_zero,
    ftocpFirstInput_def]

@[simp, grind =] lemma cmcPos_nominalPredState_one (dt : ℝ) (s_k : Fin d ⊕ Fin d → ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) :
    cmcPos (nominalPredState dt s_k a 1) =
      cmcPos s_k + dt • cmcVel s_k + (dt ^ 2 / 2) • ftocpFirstInput a := by
  rw [nominalPredState_def, cmcPos_doubleIntegratorRollout_succ,
    cmcPos_doubleIntegratorRollout_zero, cmcVel_doubleIntegratorRollout_zero, ftocpFirstInput_def]

@[simp, grind =] lemma cmcVel_nominalPredState_one (dt : ℝ) (s_k : Fin d ⊕ Fin d → ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) :
    cmcVel (nominalPredState dt s_k a 1) = cmcVel s_k + dt • ftocpFirstInput a := by
  rw [nominalPredState_def, cmcVel_doubleIntegratorRollout_succ,
    cmcVel_doubleIntegratorRollout_zero, ftocpFirstInput_def]

/-- Variation-of-constants representation of $\mathbf{s}_{i|k}^{(m)}$ for $i \le N$. -/
theorem nominalPredState_eq_pow_add_sum (dt : ℝ) (s_k : Fin d ⊕ Fin d → ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) {i : ℕ} (hi : i ≤ N) :
    nominalPredState dt s_k a i = (doubleIntegratorA d dt ^ i) *ᵥ s_k +
      ∑ l : Fin i, (doubleIntegratorA d dt ^ (i - 1 - l.1) * doubleIntegratorB d dt) *ᵥ
        (a ⟨l.1, lt_of_lt_of_le l.2 hi⟩ : Fin d → ℝ) := by
  rw [nominalPredState_def, doubleIntegratorRollout_eq_pow_add_sum, ← Fin.sum_univ_eq_sum_range]
  congr 1; exact Finset.sum_congr rfl fun l _ ↦ by simp [lt_of_lt_of_le l.2 hi]

private lemma rollout_combo (dt : ℝ) (s_k : Fin d ⊕ Fin d → ℝ)
    {u u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin d)} {c₁ c₂ : ℝ} (hc : c₁ + c₂ = 1)
    (hu : ∀ l, u l = c₁ • u₁ l + c₂ • u₂ l) (i : ℕ) :
    doubleIntegratorRollout dt s_k u i =
      c₁ • doubleIntegratorRollout dt s_k u₁ i + c₂ • doubleIntegratorRollout dt s_k u₂ i := by
  rw [doubleIntegratorRollout_def, doubleIntegratorRollout_def, doubleIntegratorRollout_def]
  have hs : s_k = c₁ • s_k + c₂ • s_k := by rw [← add_smul, hc, one_smul]
  conv_lhs => enter [3]; rw [hs]
  have hu' : (fun k ↦ (u k : Fin d → ℝ)) =
      c₁ • (fun k ↦ (u₁ k : Fin d → ℝ)) + c₂ • (fun k ↦ (u₂ k : Fin d → ℝ)) := by
    ext l j; simp [hu l]
  rw [hu', Matrix.controlTrajectory_add, Matrix.controlTrajectory_smul,
    Matrix.controlTrajectory_smul]

/-- Affine combination preservation of `nominalPredState` in `a` when `c₁ + c₂ = 1`. -/
theorem nominalPredState_combo (dt : ℝ) (s_k : Fin d ⊕ Fin d → ℝ)
    (a₁ a₂ : Fin N → EuclideanSpace ℝ (Fin d)) {c₁ c₂ : ℝ} (hc : c₁ + c₂ = 1) (i : ℕ) :
    nominalPredState dt s_k (c₁ • a₁ + c₂ • a₂) i =
      c₁ • nominalPredState dt s_k a₁ i + c₂ • nominalPredState dt s_k a₂ i :=
  rollout_combo dt s_k hc (fun l ↦ by by_cases h : l < N <;> simp [h]) i

/-- Triangle-inequality bounds on $\|\mathbf{v}_k + \Delta t\,\mathbf{a}_0\|_2$ under
$\|\mathbf{a}_0\|_2 \le \bar{a}$ and $\Delta t \ge 0$. -/
theorem norm_sub_le_norm_vel_step_and_le_add {aBar dt : ℝ} (hdt : 0 ≤ dt)
    {v_k a₀ : EuclideanSpace ℝ (Fin d)} (ha₀ : ‖a₀‖ ≤ aBar) :
    ‖v_k‖ - aBar * dt ≤ ‖v_k + dt • a₀‖ ∧ ‖v_k + dt • a₀‖ ≤ ‖v_k‖ + aBar * dt := by
  have hstep : ‖dt • a₀‖ ≤ aBar * dt := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hdt, mul_comm]
    exact mul_le_mul_of_nonneg_right ha₀ hdt
  have hhi := norm_add_le v_k (dt • a₀)
  have hlo : ‖v_k‖ - ‖dt • a₀‖ ≤ ‖v_k + dt • a₀‖ := by
    simpa [sub_eq_add_neg] using norm_sub_norm_le v_k (-dt • a₀)
  exact ⟨by linarith, by linarith⟩

/-- One-step integer change of `contingencyHorizon` ($\bar{a} > 0$, $\Delta t > 0$,
$\|\mathbf{a}_0\|_2 \le \bar{a}$): $\tilde{N}_{k+1} - \tilde{N}_k \in \{-1, 0, 1\}$. -/
theorem contingencyHorizon_step_mem {aBar dt : ℝ} (ha : 0 < aBar) (hdt : 0 < dt)
    {v_k a₀ : EuclideanSpace ℝ (Fin d)} (ha₀ : ‖a₀‖ ≤ aBar) :
    (contingencyHorizon aBar dt (v_k + dt • a₀) : ℤ) = (contingencyHorizon aBar dt v_k : ℤ) - 1 ∨
      (contingencyHorizon aBar dt (v_k + dt • a₀) : ℤ) = (contingencyHorizon aBar dt v_k : ℤ) ∨
      (contingencyHorizon aBar dt (v_k + dt • a₀) : ℤ) =
        (contingencyHorizon aBar dt v_k : ℤ) + 1 := by
  obtain ⟨hlo, hhi⟩ := norm_sub_le_norm_vel_step_and_le_add (v_k := v_k) hdt.le ha₀
  set K := contingencyHorizon aBar dt v_k; set K' := contingencyHorizon aBar dt (v_k + dt • a₀)
  have hK_ub : ‖v_k‖ ≤ aBar * (K : ℝ) * dt := (contingencyHorizon_le_iff ha hdt v_k K).mp le_rfl
  have hK'_le : K' ≤ K + 1 := by rw [contingencyHorizon_le_iff ha hdt]; push_cast; linarith
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · omega
  · have hK_lb := ((contingencyHorizon_eq_iff_of_pos ha hdt hKpos v_k).mp rfl).1
    have hK'_ge : K - 1 ≤ K' := by
      rcases lt_or_ge K 2 with hK1 | hK2
      · omega
      · by_contra! hlt
        have h_ub' := (contingencyHorizon_le_iff ha hdt (v_k + dt • a₀) (K - 2)).mp (by omega)
        have h1 : 1 ≤ K := hKpos
        rw [Nat.cast_sub h1, Nat.cast_one] at hK_lb
        rw [Nat.cast_sub hK2, Nat.cast_ofNat] at h_ub'; linarith
    omega

/-- Natural-number three-case bound on the one-step change of `contingencyHorizon`. -/
theorem contingencyHorizon_step_cases {aBar dt : ℝ} (ha : 0 < aBar) (hdt : 0 < dt)
    {v_k a₀ : EuclideanSpace ℝ (Fin d)} (ha₀ : ‖a₀‖ ≤ aBar) :
    contingencyHorizon aBar dt (v_k + dt • a₀) = contingencyHorizon aBar dt v_k - 1 ∨
      contingencyHorizon aBar dt (v_k + dt • a₀) = contingencyHorizon aBar dt v_k ∨
      contingencyHorizon aBar dt (v_k + dt • a₀) = contingencyHorizon aBar dt v_k + 1 := by
  have hmem := contingencyHorizon_step_mem (v_k := v_k) ha hdt ha₀; omega

/-- Range bound $0 \le \tilde{N}_{k+1} \le \tilde{N}$ under $\|\mathbf{v}_k + \Delta t\,
\mathbf{a}_0\|_2 \le \bar{v}$. -/
theorem contingencyHorizon_step_le_maxContingencyHorizon {vBar aBar dt : ℝ} (ha : 0 < aBar)
    (hdt : 0 < dt) {v_k a₀ : EuclideanSpace ℝ (Fin d)} (hv₁ : ‖v_k + dt • a₀‖ ≤ vBar) :
    contingencyHorizon aBar dt (v_k + dt • a₀) ≤ maxContingencyHorizon vBar aBar dt :=
  contingencyHorizon_le_maxContingencyHorizon ha hdt hv₁

/-- Change of the contingency horizon along a discrete-time double-integrator step under
$\|\mathbf{u}_0\|_2 \le \bar{a}$ and $\|\mathbf{v}_{k+1}\|_2 \le \bar{v}$ ($\bar{a} > 0$,
$\Delta t > 0$). -/
theorem change_of_contingencyHorizon {vBar aBar dt : ℝ} (ha : 0 < aBar) (hdt : 0 < dt)
    (s_k : Fin d ⊕ Fin d → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin d)) (hu₀ : ‖u 0‖ ≤ aBar)
    (hv₁ : ‖cmcVel (doubleIntegratorRollout dt s_k u 1)‖ ≤ vBar) :
    ((contingencyHorizon aBar dt (cmcVel (doubleIntegratorRollout dt s_k u 1)) : ℤ) =
        (contingencyHorizon aBar dt (cmcVel s_k) : ℤ) - 1 ∨
      (contingencyHorizon aBar dt (cmcVel (doubleIntegratorRollout dt s_k u 1)) : ℤ) =
        (contingencyHorizon aBar dt (cmcVel s_k) : ℤ) ∨
      (contingencyHorizon aBar dt (cmcVel (doubleIntegratorRollout dt s_k u 1)) : ℤ) =
        (contingencyHorizon aBar dt (cmcVel s_k) : ℤ) + 1) ∧
      contingencyHorizon aBar dt (cmcVel (doubleIntegratorRollout dt s_k u 1)) ≤
        maxContingencyHorizon vBar aBar dt := by
  have hvel : cmcVel (doubleIntegratorRollout dt s_k u 1) = cmcVel s_k + dt • u 0 := by simp
  rw [hvel] at hv₁ ⊢
  exact ⟨contingencyHorizon_step_mem (v_k := cmcVel s_k) ha hdt hu₀,
    contingencyHorizon_step_le_maxContingencyHorizon ha hdt hv₁⟩

end NominalAndHorizonChange

/-! ### Candidate-horizon contingency inputs and state predictions -/

section ContingencyPredictions
variable {d N : ℕ}

/-- Candidate contingency input $\tilde{\mathbf{a}}_{i|k}^{(m)} = -\frac{1}{\hat{N}\,\Delta t}
\mathbf{v}_k - \frac{1}{\hat{N}}\mathbf{a}_0$ for $1 \le i \le \hat{N}$ and $0$ otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def ftocpCtgInput (dt : ℝ) (N_hat : ℕ) (s_k : Fin d ⊕ Fin d → ℝ)
    (a₀ : EuclideanSpace ℝ (Fin d)) (i : ℕ) : EuclideanSpace ℝ (Fin d) :=
  if 1 ≤ i ∧ i ≤ N_hat then (-(1 / ((N_hat : ℝ) * dt))) • cmcVel s_k + (-(1 / (N_hat : ℝ))) • a₀
  else 0

theorem ftocpCtgInput_def (dt : ℝ) (N_hat : ℕ) (s_k : Fin d ⊕ Fin d → ℝ)
    (a₀ : EuclideanSpace ℝ (Fin d)) (i : ℕ) :
    ftocpCtgInput dt N_hat s_k a₀ i =
      if 1 ≤ i ∧ i ≤ N_hat then
        (-(1 / ((N_hat : ℝ) * dt))) • cmcVel s_k + (-(1 / (N_hat : ℝ))) • a₀
      else 0 := by rfl

@[simp, grind =] lemma ftocpCtgInput_zero (dt : ℝ) (N_hat : ℕ) (s_k : Fin d ⊕ Fin d → ℝ)
    (a₀ : EuclideanSpace ℝ (Fin d)) : ftocpCtgInput dt N_hat s_k a₀ 0 = 0 := by
  simp [ftocpCtgInput_def]

lemma ftocpCtgInput_of_mem {dt : ℝ} {N_hat i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ N_hat)
    (s_k : Fin d ⊕ Fin d → ℝ) (a₀ : EuclideanSpace ℝ (Fin d)) :
    ftocpCtgInput dt N_hat s_k a₀ i =
      (-(1 / ((N_hat : ℝ) * dt))) • cmcVel s_k + (-(1 / (N_hat : ℝ))) • a₀ := by
  simp [ftocpCtgInput_def, hi₁, hi₂]

lemma ftocpCtgInput_of_gt {dt : ℝ} {N_hat i : ℕ} (hi : N_hat < i) (s_k : Fin d ⊕ Fin d → ℝ)
    (a₀ : EuclideanSpace ℝ (Fin d)) : ftocpCtgInput dt N_hat s_k a₀ i = 0 := by
  simp [ftocpCtgInput_def, Nat.not_le.mpr hi]

/-- Equivalence between `ftocpCtgInput` and `contingencyStepAccel` from $\mathbf{v}_k + \Delta t\,
\mathbf{a}_0$ ($\Delta t > 0$, $1 \le i$). -/
theorem ftocpCtgInput_eq_contingencyStepAccel {dt : ℝ} (hdt : 0 < dt) (N_hat : ℕ)
    (s_k : Fin d ⊕ Fin d → ℝ) (a₀ : EuclideanSpace ℝ (Fin d)) {i : ℕ} (hi : 1 ≤ i) :
    ftocpCtgInput dt N_hat s_k a₀ i =
      contingencyStepAccel dt N_hat (cmcVel s_k + dt • a₀) (i - 1) := by
  by_cases hle : i ≤ N_hat
  · have hN : (N_hat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [ftocpCtgInput_of_mem hi hle, contingencyStepAccel_of_lt (by omega), smul_add, smul_smul]
    congr 2; field_simp [hN, hdt.ne']
  · rw [ftocpCtgInput_of_gt (Nat.lt_of_not_ge hle), contingencyStepAccel_of_le (by omega)]

/-- Affine combination preservation of `ftocpCtgInput` in `a₀` when `c₁ + c₂ = 1`. -/
theorem ftocpCtgInput_combo (dt : ℝ) (N_hat : ℕ) (s_k : Fin d ⊕ Fin d → ℝ)
    (a₁ a₂ : EuclideanSpace ℝ (Fin d)) {c₁ c₂ : ℝ} (hc : c₁ + c₂ = 1) (i : ℕ) :
    ftocpCtgInput dt N_hat s_k (c₁ • a₁ + c₂ • a₂) i =
      c₁ • ftocpCtgInput dt N_hat s_k a₁ i + c₂ • ftocpCtgInput dt N_hat s_k a₂ i := by
  rw [ftocpCtgInput_def, ftocpCtgInput_def, ftocpCtgInput_def]
  split_ifs with h
  · have hv : (-(1 / ((N_hat : ℝ) * dt))) • cmcVel s_k =
        c₁ • ((-(1 / ((N_hat : ℝ) * dt))) • cmcVel s_k) +
          c₂ • ((-(1 / ((N_hat : ℝ) * dt))) • cmcVel s_k) := by rw [← add_smul, hc, one_smul]
    conv_lhs => rw [hv]
    simp only [smul_add]
    rw [smul_comm (-(1 / (N_hat : ℝ))) c₁ a₁, smul_comm (-(1 / (N_hat : ℝ))) c₂ a₂]; abel
  · simp

/-- Unclamped double-integrator rollout applying `a₀` at step `0` followed by `ftocpCtgInput`. -/
@[nolint defsWithUnderscore]
noncomputable def ftocpCtgRollout (dt : ℝ) (N_hat : ℕ) (s_k : Fin d ⊕ Fin d → ℝ)
    (a₀ : EuclideanSpace ℝ (Fin d)) : ℕ → Fin d ⊕ Fin d → ℝ :=
  doubleIntegratorRollout dt s_k (fun l ↦ if l = 0 then a₀ else ftocpCtgInput dt N_hat s_k a₀ l)

theorem ftocpCtgRollout_def (dt : ℝ) (N_hat : ℕ) (s_k : Fin d ⊕ Fin d → ℝ)
    (a₀ : EuclideanSpace ℝ (Fin d)) : ftocpCtgRollout dt N_hat s_k a₀ =
      doubleIntegratorRollout dt s_k
        (fun l ↦ if l = 0 then a₀ else ftocpCtgInput dt N_hat s_k a₀ l) := by rfl

/-- Candidate contingency state $\tilde{\mathbf{s}}_{i|k}^{(m)}$ for candidate horizon `N_hat`,
clamped at step `N_hat + 1` for all `i ≥ N_hat + 1`. -/
@[nolint defsWithUnderscore]
noncomputable def ftocpCtgState (dt : ℝ) (N_hat : ℕ) (s_k : Fin d ⊕ Fin d → ℝ)
    (a₀ : EuclideanSpace ℝ (Fin d)) (i : ℕ) : Fin d ⊕ Fin d → ℝ :=
  ftocpCtgRollout dt N_hat s_k a₀ (min i (N_hat + 1))

theorem ftocpCtgState_def (dt : ℝ) (N_hat : ℕ) (s_k : Fin d ⊕ Fin d → ℝ)
    (a₀ : EuclideanSpace ℝ (Fin d)) (i : ℕ) :
    ftocpCtgState dt N_hat s_k a₀ i = ftocpCtgRollout dt N_hat s_k a₀ (min i (N_hat + 1)) := by rfl

@[simp, grind =] lemma ftocpCtgState_zero (dt : ℝ) (N_hat : ℕ) (s_k : Fin d ⊕ Fin d → ℝ)
    (a₀ : EuclideanSpace ℝ (Fin d)) : ftocpCtgState dt N_hat s_k a₀ 0 = s_k := by
  simp [ftocpCtgState_def, ftocpCtgRollout_def]

/-- At step $1$, `ftocpCtgState` equals $\mathbf{A}\mathbf{s}_k + \mathbf{B}\mathbf{a}_0$. -/
theorem ftocpCtgState_one (dt : ℝ) (N_hat : ℕ) (s_k : Fin d ⊕ Fin d → ℝ)
    (a₀ : EuclideanSpace ℝ (Fin d)) : ftocpCtgState dt N_hat s_k a₀ 1 =
      doubleIntegratorA d dt *ᵥ s_k + doubleIntegratorB d dt *ᵥ (a₀ : Fin d → ℝ) := by
  rw [ftocpCtgState_def, Nat.min_eq_left (Nat.succ_le_succ (Nat.zero_le N_hat)),
    ftocpCtgRollout_def, doubleIntegratorRollout_succ, doubleIntegratorRollout_zero]; simp

@[simp, grind =] lemma cmcPos_ftocpCtgState_one (dt : ℝ) (N_hat : ℕ) (s_k : Fin d ⊕ Fin d → ℝ)
    (a₀ : EuclideanSpace ℝ (Fin d)) : cmcPos (ftocpCtgState dt N_hat s_k a₀ 1) =
      cmcPos s_k + dt • cmcVel s_k + (dt ^ 2 / 2) • a₀ := by
  rw [ftocpCtgState_def, Nat.min_eq_left (Nat.succ_le_succ (Nat.zero_le N_hat)),
    ftocpCtgRollout_def, cmcPos_doubleIntegratorRollout_succ,
    cmcPos_doubleIntegratorRollout_zero, cmcVel_doubleIntegratorRollout_zero]; simp

@[simp, grind =] lemma cmcVel_ftocpCtgState_one (dt : ℝ) (N_hat : ℕ) (s_k : Fin d ⊕ Fin d → ℝ)
    (a₀ : EuclideanSpace ℝ (Fin d)) :
    cmcVel (ftocpCtgState dt N_hat s_k a₀ 1) = cmcVel s_k + dt • a₀ := by
  rw [ftocpCtgState_def, Nat.min_eq_left (Nat.succ_le_succ (Nat.zero_le N_hat)),
    ftocpCtgRollout_def, cmcVel_doubleIntegratorRollout_succ,
    cmcVel_doubleIntegratorRollout_zero]; simp

/-- Agreement between the one-step nominal state and the one-step candidate contingency state. -/
theorem nominalPredState_one_eq_ftocpCtgState_one (dt : ℝ) (N_hat : ℕ) (s_k : Fin d ⊕ Fin d → ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) :
    nominalPredState dt s_k a 1 = ftocpCtgState dt N_hat s_k (ftocpFirstInput a) 1 := by
  rw [nominalPredState_one, ftocpCtgState_one]

/-- For $i \le \hat{N} + 1$, `ftocpCtgState` coincides with `ftocpCtgRollout`. -/
theorem ftocpCtgState_eq_rollout_of_le (dt : ℝ) {N_hat i : ℕ} (hi : i ≤ N_hat + 1)
    (s_k : Fin d ⊕ Fin d → ℝ) (a₀ : EuclideanSpace ℝ (Fin d)) :
    ftocpCtgState dt N_hat s_k a₀ i = ftocpCtgRollout dt N_hat s_k a₀ i := by
  rw [ftocpCtgState_def, Nat.min_eq_left hi]

/-- Post-horizon stationarity $\tilde{\mathbf{s}}_{i|k} = \tilde{\mathbf{s}}_{\hat{N}+1|k}$ for all
$i \ge \hat{N} + 1$. -/
theorem ftocpCtgState_eq_of_succ_le (dt : ℝ) {N_hat i : ℕ} (hi : N_hat + 1 ≤ i)
    (s_k : Fin d ⊕ Fin d → ℝ) (a₀ : EuclideanSpace ℝ (Fin d)) :
    ftocpCtgState dt N_hat s_k a₀ i = ftocpCtgState dt N_hat s_k a₀ (N_hat + 1) := by
  rw [ftocpCtgState_def, ftocpCtgState_def, Nat.min_eq_right hi, Nat.min_self]

/-- Variation-of-constants formula for $\tilde{\mathbf{s}}_{i|k}$ ($1 \le i \le \hat{N} + 1$). -/
theorem ftocpCtgState_eq_pow_add_sum (dt : ℝ) {N_hat i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ N_hat + 1)
    (s_k : Fin d ⊕ Fin d → ℝ) (a₀ : EuclideanSpace ℝ (Fin d)) :
    ftocpCtgState dt N_hat s_k a₀ i = (doubleIntegratorA d dt ^ i) *ᵥ s_k +
      (doubleIntegratorA d dt ^ (i - 1) * doubleIntegratorB d dt) *ᵥ (a₀ : Fin d → ℝ) +
      ∑ l ∈ Finset.Ico 1 i, (doubleIntegratorA d dt ^ (i - 1 - l) * doubleIntegratorB d dt) *ᵥ
        (ftocpCtgInput dt N_hat s_k a₀ l : Fin d → ℝ) := by
  rw [ftocpCtgState_eq_rollout_of_le dt hi₂, ftocpCtgRollout_def,
    doubleIntegratorRollout_eq_pow_add_sum]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi₁
  rw [Nat.add_comm 1 k, Finset.sum_range_succ', Nat.add_sub_cancel, Nat.sub_zero]
  simp only [↓reduceIte, Nat.succ_ne_zero]
  rw [add_comm (∑ _ ∈ Finset.range k, _), ← add_assoc, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Nat.add_comm 1 l, show k - (l + 1) = k - 1 - l by omega]

/-- Affine combination preservation of `ftocpCtgState` in `a₀` when `c₁ + c₂ = 1`. -/
theorem ftocpCtgState_combo (dt : ℝ) (N_hat : ℕ) (s_k : Fin d ⊕ Fin d → ℝ)
    (a₁ a₂ : EuclideanSpace ℝ (Fin d)) {c₁ c₂ : ℝ} (hc : c₁ + c₂ = 1) (i : ℕ) :
    ftocpCtgState dt N_hat s_k (c₁ • a₁ + c₂ • a₂) i =
      c₁ • ftocpCtgState dt N_hat s_k a₁ i + c₂ • ftocpCtgState dt N_hat s_k a₂ i :=
  rollout_combo dt s_k hc
    (fun l ↦ by by_cases hl : l = 0 <;> simp [hl, ftocpCtgInput_combo dt N_hat s_k a₁ a₂ hc l])
    (min i (N_hat + 1))

/-- For $\Delta t > 0$ and either $\hat{N} > 0$ or zero one-step velocity, `ftocpCtgState` at step
$j + 1$ coincides with `contingencyStepTraj` rolled out from the one-step state. -/
theorem ftocpCtgState_succ_eq_contingencyStepTraj {dt : ℝ} (hdt : 0 < dt) {N_hat : ℕ}
    {s_k : Fin d ⊕ Fin d → ℝ} {a₀ : EuclideanSpace ℝ (Fin d)}
    (hN : 0 < N_hat ∨ cmcVel (ftocpCtgState dt N_hat s_k a₀ 1) = 0) (j : ℕ) :
    ftocpCtgState dt N_hat s_k a₀ (j + 1) =
      contingencyStepTraj dt N_hat (ftocpCtgState dt N_hat s_k a₀ 1) j := by
  have hroll : ∀ m : ℕ, ftocpCtgRollout dt N_hat s_k a₀ (m + 1) =
      contingencyStepTraj dt N_hat (ftocpCtgState dt N_hat s_k a₀ 1) m := fun m ↦ by
    rw [ftocpCtgState_eq_rollout_of_le dt (Nat.succ_le_succ (Nat.zero_le N_hat)) s_k a₀,
      ftocpCtgRollout_def, Nat.add_comm m 1, doubleIntegratorRollout_add_time,
      contingencyStepTraj_def]
    refine doubleIntegratorRollout_congr fun l _ ↦ ?_
    simp only [Nat.succ_add, Nat.succ_ne_zero, ↓reduceIte]
    rw [ftocpCtgInput_eq_contingencyStepAccel hdt N_hat s_k a₀ (Nat.succ_pos _),
      Nat.succ_sub_one, cmcVel_doubleIntegratorRollout_succ, cmcVel_doubleIntegratorRollout_zero]
    simp
  by_cases hj : j ≤ N_hat
  · rw [ftocpCtgState_eq_rollout_of_le dt (Nat.succ_le_succ hj), hroll j]
  · have hge : N_hat ≤ j := by omega
    rw [ftocpCtgState_eq_of_succ_le dt (Nat.succ_le_succ hge),
      ftocpCtgState_eq_rollout_of_le dt le_rfl, hroll N_hat]
    rcases Nat.eq_zero_or_pos N_hat with rfl | hpos
    · rw [contingencyStepTraj_zero_horizon_of_vel_eq_zero dt (hN.resolve_left (Nat.lt_irrefl 0)) j,
        contingencyStepTraj_zero]
    · exact (contingencyStepTraj_eq_of_le hdt hpos hge _).symm

/-- Under a confirmed horizon $\hat{N} = \tilde{N}(\mathbf{v}_{1|k})$ ($\bar{a} > 0$,
$\Delta t > 0$), `ftocpCtgState` at step $j + 1$ equals `contingencyTraj` from $\mathbf{s}_{1|k}$.
-/
theorem ftocpCtgState_succ_eq_contingencyTraj_of_eq_contingencyHorizon {aBar dt : ℝ}
    (ha : 0 < aBar) (hdt : 0 < dt) {N_hat : ℕ} {s_k : Fin d ⊕ Fin d → ℝ}
    {a₀ : EuclideanSpace ℝ (Fin d)}
    (hN : N_hat = contingencyHorizon aBar dt (cmcVel (ftocpCtgState dt N_hat s_k a₀ 1))) (j : ℕ) :
    ftocpCtgState dt N_hat s_k a₀ (j + 1) =
      contingencyTraj aBar dt (ftocpCtgState dt N_hat s_k a₀ 1) j := by
  have hor : 0 < N_hat ∨ cmcVel (ftocpCtgState dt N_hat s_k a₀ 1) = 0 := by
    rcases Nat.eq_zero_or_pos N_hat with rfl | hpos
    · exact Or.inr ((contingencyHorizon_eq_zero_iff ha hdt _).mp hN.symm)
    · exact Or.inl hpos
  rw [ftocpCtgState_succ_eq_contingencyStepTraj hdt hor j, contingencyTraj_def, ← hN]

end ContingencyPredictions

/-! ### Finite-time optimal control problem (FTOCP), horizon confirmation, and convexity -/

section FTOCP
variable {M : Type*} {d N : ℕ}

/-- Block state constraint set $\{\mathbf{s} \mid \mathbf{p} \in \mathbb{S}_{\mathrm{pos}} \land
\|\mathbf{v}\|_2 \le \bar{v}\}$. -/
@[nolint defsWithUnderscore]
def cmcStateConstraintSet (S_pos : Set (EuclideanSpace ℝ (Fin d))) (vBar : ℝ) :
    Set (Fin d ⊕ Fin d → ℝ) := {s | cmcPos s ∈ S_pos ∧ ‖cmcVel s‖ ≤ vBar}

theorem cmcStateConstraintSet_def (S_pos : Set (EuclideanSpace ℝ (Fin d))) (vBar : ℝ) :
    cmcStateConstraintSet S_pos vBar = {s | cmcPos s ∈ S_pos ∧ ‖cmcVel s‖ ≤ vBar} := by rfl

@[simp, grind =] lemma mem_cmcStateConstraintSet_iff {S_pos : Set (EuclideanSpace ℝ (Fin d))}
    {vBar : ℝ} {s : Fin d ⊕ Fin d → ℝ} :
    s ∈ cmcStateConstraintSet S_pos vBar ↔ cmcPos s ∈ S_pos ∧ ‖cmcVel s‖ ≤ vBar := Iff.rfl

private lemma norm_combo_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x₁ x₂ : E} {B c₁ c₂ : ℝ} (hx₁ : ‖x₁‖ ≤ B) (hx₂ : ‖x₂‖ ≤ B)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc : c₁ + c₂ = 1) : ‖c₁ • x₁ + c₂ • x₂‖ ≤ B := by
  calc
    ‖c₁ • x₁ + c₂ • x₂‖ ≤ c₁ * ‖x₁‖ + c₂ * ‖x₂‖ := by
      simpa [norm_smul, abs_of_nonneg hc₁, abs_of_nonneg hc₂] using norm_add_le (c₁ • x₁) (c₂ • x₂)
    _ ≤ c₁ * B + c₂ * B :=
      add_le_add (mul_le_mul_of_nonneg_left hx₁ hc₁) (mul_le_mul_of_nonneg_left hx₂ hc₂)
    _ = B := by rw [← add_mul, hc, one_mul]

/-- If `S_pos` is convex over `ℝ`, then `cmcStateConstraintSet S_pos vBar` is convex. -/
theorem convex_cmcStateConstraintSet {S_pos : Set (EuclideanSpace ℝ (Fin d))}
    (hS : Convex ℝ S_pos) (vBar : ℝ) : Convex ℝ (cmcStateConstraintSet S_pos vBar) := by
  rw [convex_iff_add_mem]; intro s₁ hs₁ s₂ hs₂ c₁ c₂ hc₁ hc₂ hc
  rw [mem_cmcStateConstraintSet_iff] at hs₁ hs₂ ⊢
  rw [cmcPos_add, cmcPos_smul, cmcPos_smul, cmcVel_add, cmcVel_smul, cmcVel_smul]
  exact ⟨hS hs₁.1 hs₂.1 hc₁ hc₂ hc, norm_combo_le hs₁.2 hs₂.2 hc₁ hc₂ hc⟩

/-- If `S_pos` is closed, then `cmcStateConstraintSet S_pos vBar` is closed. -/
theorem isClosed_cmcStateConstraintSet {S_pos : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsClosed S_pos) (vBar : ℝ) : IsClosed (cmcStateConstraintSet S_pos vBar) :=
  (hS.preimage continuous_cmcPos).inter (isClosed_le continuous_cmcVel.norm continuous_const)

/-- FTOCP feasibility predicate with collision-avoidance horizon bound `H` (`1 ≤ i ≤ H`). -/
@[nolint defsWithUnderscore]
def IsFeasibleFTOCPUpTo (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (N_hat H : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i : Fin N, ‖a i‖ ≤ aBar) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ N → nominalPredState dt (s_k m) a i ∈ S m) ∧
    (∀ i : ℕ, 2 ≤ i → i ≤ N_hat + 1 →
      ftocpCtgState dt N_hat (s_k m) (ftocpFirstInput a) i ∈ S m) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ H → ∀ j : M, j ≠ m →
      cmcPos (ftocpCtgState dt N_hat (s_k m) (ftocpFirstInput a) i) ∈
        ctgAvoidanceHalfSpace ρ aBar dt (s_k m) (s_k j) i)

/-- Literal horizon-truncated FTOCP feasibility predicate (`1 ≤ i ≤ N_hat + 1`). -/
@[nolint defsWithUnderscore]
def IsFeasibleTruncatedFTOCP (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (N_hat : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsFeasibleFTOCPUpTo ρ aBar dt S s_k m N_hat (N_hat + 1) a

/-- Full-horizon FTOCP feasibility predicate (`1 ≤ i ≤ N`) on the augmented contingency rollout. -/
@[nolint defsWithUnderscore]
def IsFeasibleFTOCP (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (N_hat : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsFeasibleFTOCPUpTo ρ aBar dt S s_k m N_hat N a

/-- Candidate horizon confirmation $\hat{N}_{k+1}^{(m)} = \tilde{N}(\mathbf{v}_{1|k}^{(m)})$. -/
@[nolint defsWithUnderscore]
def IsConfirmedHorizon (aBar dt : ℝ) (s_k : Fin d ⊕ Fin d → ℝ) (N_hat : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  N_hat = contingencyHorizon aBar dt (cmcVel (nominalPredState dt s_k a 1))

/-- Reduced nominal FTOCP objective $J^{(m)}(\mathbf{a}_{0..N-1}, \mathbf{s}_{1..N})$. -/
@[nolint defsWithUnderscore]
noncomputable def ftocpObjective (dt : ℝ) (s_k : Fin d ⊕ Fin d → ℝ)
    (J : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → Fin d ⊕ Fin d → ℝ) → ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  J (a, fun i ↦ nominalPredState dt s_k a (i.1 + 1))

/-- Augmented FTOCP objective adding a contingency cost $\tilde{J}^{(m)}$ to $J^{(m)}$. -/
@[nolint defsWithUnderscore]
noncomputable def ftocpAugmentedObjective (dt : ℝ) (N_hat : ℕ) (s_k : Fin d ⊕ Fin d → ℝ)
    (J : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → Fin d ⊕ Fin d → ℝ) → ℝ)
    (J_ctg : (Fin N_hat → EuclideanSpace ℝ (Fin d)) × (Fin N_hat → Fin d ⊕ Fin d → ℝ) → ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ftocpObjective dt s_k J a +
    J_ctg (fun i ↦ ftocpCtgInput dt N_hat s_k (ftocpFirstInput a) (i.1 + 1),
      fun i ↦ ftocpCtgState dt N_hat s_k (ftocpFirstInput a) (i.1 + 2))

theorem isFeasibleFTOCPUpTo_def (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (N_hat H : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsFeasibleFTOCPUpTo ρ aBar dt S s_k m N_hat H a =
      ((∀ i : Fin N, ‖a i‖ ≤ aBar) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ N → nominalPredState dt (s_k m) a i ∈ S m) ∧
        (∀ i : ℕ, 2 ≤ i → i ≤ N_hat + 1 →
          ftocpCtgState dt N_hat (s_k m) (ftocpFirstInput a) i ∈ S m) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ H → ∀ j : M, j ≠ m →
          cmcPos (ftocpCtgState dt N_hat (s_k m) (ftocpFirstInput a) i) ∈
            ctgAvoidanceHalfSpace ρ aBar dt (s_k m) (s_k j) i)) := by rfl

@[simp, grind =] lemma isFeasibleFTOCPUpTo_iff {ρ aBar dt : ℝ}
    {S : M → Set (Fin d ⊕ Fin d → ℝ)} {s_k : M → Fin d ⊕ Fin d → ℝ} {m : M} {N_hat H : ℕ}
    {a : Fin N → EuclideanSpace ℝ (Fin d)} :
    IsFeasibleFTOCPUpTo ρ aBar dt S s_k m N_hat H a ↔
      (∀ i : Fin N, ‖a i‖ ≤ aBar) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ N → nominalPredState dt (s_k m) a i ∈ S m) ∧
        (∀ i : ℕ, 2 ≤ i → i ≤ N_hat + 1 →
          ftocpCtgState dt N_hat (s_k m) (ftocpFirstInput a) i ∈ S m) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ H → ∀ j : M, j ≠ m →
          cmcPos (ftocpCtgState dt N_hat (s_k m) (ftocpFirstInput a) i) ∈
            ctgAvoidanceHalfSpace ρ aBar dt (s_k m) (s_k j) i) := Iff.rfl

theorem isFeasibleTruncatedFTOCP_def (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (N_hat : ℕ) (a : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsFeasibleTruncatedFTOCP ρ aBar dt S s_k m N_hat a =
      IsFeasibleFTOCPUpTo ρ aBar dt S s_k m N_hat (N_hat + 1) a := by rfl

@[simp, grind =] lemma isFeasibleTruncatedFTOCP_iff {ρ aBar dt : ℝ}
    {S : M → Set (Fin d ⊕ Fin d → ℝ)} {s_k : M → Fin d ⊕ Fin d → ℝ} {m : M} {N_hat : ℕ}
    {a : Fin N → EuclideanSpace ℝ (Fin d)} :
    IsFeasibleTruncatedFTOCP ρ aBar dt S s_k m N_hat a ↔
      (∀ i : Fin N, ‖a i‖ ≤ aBar) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ N → nominalPredState dt (s_k m) a i ∈ S m) ∧
        (∀ i : ℕ, 2 ≤ i → i ≤ N_hat + 1 →
          ftocpCtgState dt N_hat (s_k m) (ftocpFirstInput a) i ∈ S m) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ N_hat + 1 → ∀ j : M, j ≠ m →
          cmcPos (ftocpCtgState dt N_hat (s_k m) (ftocpFirstInput a) i) ∈
            ctgAvoidanceHalfSpace ρ aBar dt (s_k m) (s_k j) i) := Iff.rfl

theorem isFeasibleFTOCP_def (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (N_hat : ℕ) (a : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsFeasibleFTOCP ρ aBar dt S s_k m N_hat a =
      IsFeasibleFTOCPUpTo ρ aBar dt S s_k m N_hat N a := by rfl

@[simp, grind =] lemma isFeasibleFTOCP_iff {ρ aBar dt : ℝ} {S : M → Set (Fin d ⊕ Fin d → ℝ)}
    {s_k : M → Fin d ⊕ Fin d → ℝ} {m : M} {N_hat : ℕ} {a : Fin N → EuclideanSpace ℝ (Fin d)} :
    IsFeasibleFTOCP ρ aBar dt S s_k m N_hat a ↔
      (∀ i : Fin N, ‖a i‖ ≤ aBar) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ N → nominalPredState dt (s_k m) a i ∈ S m) ∧
        (∀ i : ℕ, 2 ≤ i → i ≤ N_hat + 1 →
          ftocpCtgState dt N_hat (s_k m) (ftocpFirstInput a) i ∈ S m) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ N → ∀ j : M, j ≠ m →
          cmcPos (ftocpCtgState dt N_hat (s_k m) (ftocpFirstInput a) i) ∈
            ctgAvoidanceHalfSpace ρ aBar dt (s_k m) (s_k j) i) := Iff.rfl

/-- Under `N_tilde ≤ N`, enforcing collision-avoidance constraints up to `max N N_tilde` coincides
with `IsFeasibleFTOCP`. -/
theorem isFeasibleFTOCPUpTo_max_eq_isFeasibleFTOCP (ρ aBar dt : ℝ)
    (S : M → Set (Fin d ⊕ Fin d → ℝ)) (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M)
    {N_hat N_tilde : ℕ} (hN : N_tilde ≤ N) (a : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsFeasibleFTOCPUpTo ρ aBar dt S s_k m N_hat (max N N_tilde) a =
      IsFeasibleFTOCP ρ aBar dt S s_k m N_hat a := by
  rw [Nat.max_eq_left hN, isFeasibleFTOCP_def]

/-- Whenever `N_hat + 1 ≤ N`, full-horizon FTOCP feasibility implies truncated FTOCP feasibility. -/
theorem IsFeasibleFTOCP.to_truncated {ρ aBar dt : ℝ} {S : M → Set (Fin d ⊕ Fin d → ℝ)}
    {s_k : M → Fin d ⊕ Fin d → ℝ} {m : M} {N_hat : ℕ} {a : Fin N → EuclideanSpace ℝ (Fin d)}
    (h : IsFeasibleFTOCP ρ aBar dt S s_k m N_hat a) (hN : N_hat + 1 ≤ N) :
    IsFeasibleTruncatedFTOCP ρ aBar dt S s_k m N_hat a :=
  ⟨h.1, h.2.1, h.2.2.1, fun i hi₁ hi₂ j hjm ↦ h.2.2.2 i hi₁ (hi₂.trans hN) j hjm⟩

/-- For strictly positive agent radius `0 < ρ`, feasibility of agent `m`'s FTOCP implies that at
every prediction step `1 ≤ i ≤ N` and for every other agent `j ≠ m`, the reference contingency
positions `contingencyPos aBar dt (s_k m) i` and `contingencyPos aBar dt (s_k j) i` are distinct
(so `0 < ctgAgentDist aBar dt (s_k m) (s_k j) i` and no division by zero occurs in
`ctgBisectorNormal`). -/
theorem contingencyPos_ne_of_isFeasibleFTOCP {ρ aBar dt : ℝ} {S : M → Set (Fin d ⊕ Fin d → ℝ)}
    {s_k : M → Fin d ⊕ Fin d → ℝ} {m j : M} {N_hat i : ℕ} {a : Fin N → EuclideanSpace ℝ (Fin d)}
    (hρ : 0 < ρ) (hfeas : IsFeasibleFTOCP ρ aBar dt S s_k m N_hat a)
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ N) (hjm : j ≠ m) :
    contingencyPos aBar dt (s_k m) i ≠ contingencyPos aBar dt (s_k j) i := by
  have hmem := hfeas.2.2.2 i hi₁ hi₂ j hjm
  rw [ctgAvoidanceHalfSpace_def] at hmem
  exact ne_of_mem_bisectorHalfSpace_of_pos hρ hmem

/-- When all agents satisfy `‖cmcVel (s_k j)‖ ≤ vBar` and `max (N_hat + 1) N_tilde ≤ N`, checking
collision avoidance over `1 ≤ i ≤ N` is equivalent to checking `1 ≤ i ≤ max (N_hat + 1) N_tilde`. -/
theorem isFeasibleFTOCP_iff_le_max {ρ vBar aBar dt : ℝ} {S : M → Set (Fin d ⊕ Fin d → ℝ)}
    {s_k : M → Fin d ⊕ Fin d → ℝ} {m : M} {N_hat : ℕ} (ha : 0 < aBar) (hdt : 0 < dt)
    (hv : ∀ j : M, ‖cmcVel (s_k j)‖ ≤ vBar)
    (hmax : max (N_hat + 1) (maxContingencyHorizon vBar aBar dt) ≤ N)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsFeasibleFTOCP ρ aBar dt S s_k m N_hat a ↔
      IsFeasibleFTOCPUpTo ρ aBar dt S s_k m N_hat
        (max (N_hat + 1) (maxContingencyHorizon vBar aBar dt)) a := by
  set K := max (N_hat + 1) (maxContingencyHorizon vBar aBar dt)
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun i hi₁ hiK j hjm ↦
    h.2.2.2 i hi₁ (hiK.trans hmax) j hjm⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun i hi₁ _ j hjm ↦ ?_⟩⟩
  by_cases hiK : i ≤ K
  · exact h.2.2.2 i hi₁ hiK j hjm
  · have hKi : K ≤ i := by omega
    have hNhat_K : N_hat + 1 ≤ K := le_max_left _ _
    have hmax_K : maxContingencyHorizon vBar aBar dt ≤ K := le_max_right _ _
    rw [ftocpCtgState_eq_of_succ_le dt (hNhat_K.trans hKi),
      ← ftocpCtgState_eq_of_succ_le dt hNhat_K,
      ctgAvoidanceHalfSpace_eq_of_le_maxContingencyHorizon ha hdt (hv m) (hv j) (hmax_K.trans hKi),
      ← ctgAvoidanceHalfSpace_eq_of_le_maxContingencyHorizon ha hdt (hv m) (hv j) hmax_K]
    exact h.2.2.2 K (le_trans (Nat.succ_le_succ (Nat.zero_le N_hat)) hNhat_K) le_rfl j hjm

theorem isConfirmedHorizon_def (aBar dt : ℝ) (s_k : Fin d ⊕ Fin d → ℝ) (N_hat : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) : IsConfirmedHorizon aBar dt s_k N_hat a =
      (N_hat = contingencyHorizon aBar dt (cmcVel (nominalPredState dt s_k a 1))) := by rfl

@[simp, grind =] lemma isConfirmedHorizon_iff {aBar dt : ℝ} {s_k : Fin d ⊕ Fin d → ℝ} {N_hat : ℕ}
    {a : Fin N → EuclideanSpace ℝ (Fin d)} : IsConfirmedHorizon aBar dt s_k N_hat a ↔
      N_hat = contingencyHorizon aBar dt (cmcVel (nominalPredState dt s_k a 1)) := Iff.rfl

/-- Under `IsConfirmedHorizon`, every candidate contingency input satisfies `‖·‖ ≤ aBar`. -/
theorem norm_ftocpCtgInput_le_of_isConfirmedHorizon {aBar dt : ℝ} (ha : 0 < aBar) (hdt : 0 < dt)
    {s_k : Fin d ⊕ Fin d → ℝ} {N_hat : ℕ} {a : Fin N → EuclideanSpace ℝ (Fin d)}
    (hconf : IsConfirmedHorizon aBar dt s_k N_hat a) (i : ℕ) :
    ‖ftocpCtgInput dt N_hat s_k (ftocpFirstInput a) i‖ ≤ aBar := by
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · simp [ha.le]
  · rw [ftocpCtgInput_eq_contingencyStepAccel hdt N_hat s_k (ftocpFirstInput a) hipos]
    rw [isConfirmedHorizon_iff, cmcVel_nominalPredState_one] at hconf
    rw [hconf, ← contingencyAccel_def]; exact norm_contingencyAccel_le ha hdt _ _

/-- Under `IsConfirmedHorizon`, `ftocpCtgState` at step `j + 1` equals `contingencyTraj` starting
from `nominalPredState dt s_k a 1`. -/
theorem ftocpCtgState_succ_eq_contingencyTraj_of_isConfirmedHorizon {aBar dt : ℝ} (ha : 0 < aBar)
    (hdt : 0 < dt) {s_k : Fin d ⊕ Fin d → ℝ} {N_hat : ℕ} {a : Fin N → EuclideanSpace ℝ (Fin d)}
    (hconf : IsConfirmedHorizon aBar dt s_k N_hat a) (j : ℕ) :
    ftocpCtgState dt N_hat s_k (ftocpFirstInput a) (j + 1) =
      contingencyTraj aBar dt (nominalPredState dt s_k a 1) j := by
  have hs1 := nominalPredState_one_eq_ftocpCtgState_one dt N_hat s_k a
  rw [hs1]; rw [isConfirmedHorizon_iff, hs1] at hconf
  exact ftocpCtgState_succ_eq_contingencyTraj_of_eq_contingencyHorizon ha hdt hconf j

private lemma ftocpFirstInput_combo (a₁ a₂ : Fin N → EuclideanSpace ℝ (Fin d)) (c₁ c₂ : ℝ) :
    ftocpFirstInput (c₁ • a₁ + c₂ • a₂) = c₁ • ftocpFirstInput a₁ + c₂ • ftocpFirstInput a₂ := by
  by_cases hN : 0 < N <;> simp [ftocpFirstInput_def, hN]

private lemma convex_ftocpUpTo (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (N_hat H : ℕ) (hS : Convex ℝ (S m)) :
    Convex ℝ {a : Fin N → EuclideanSpace ℝ (Fin d) |
      IsFeasibleFTOCPUpTo ρ aBar dt S s_k m N_hat H a} := by
  rw [convex_iff_add_mem]; intro a₁ ha₁ a₂ ha₂ c₁ c₂ hc₁ hc₂ hc
  refine ⟨fun i ↦ norm_combo_le (ha₁.1 i) (ha₂.1 i) hc₁ hc₂ hc, fun i hi₁ hi₂ ↦ ?_,
    fun i hi₁ hi₂ ↦ ?_, fun i hi₁ hi₂ j hjm ↦ ?_⟩
  · rw [nominalPredState_combo dt (s_k m) a₁ a₂ hc i]
    exact hS (ha₁.2.1 i hi₁ hi₂) (ha₂.2.1 i hi₁ hi₂) hc₁ hc₂ hc
  · rw [ftocpFirstInput_combo, ftocpCtgState_combo dt N_hat (s_k m) _ _ hc i]
    exact hS (ha₁.2.2.1 i hi₁ hi₂) (ha₂.2.2.1 i hi₁ hi₂) hc₁ hc₂ hc
  · rw [ftocpFirstInput_combo, ftocpCtgState_combo dt N_hat (s_k m) _ _ hc i, cmcPos_add,
      cmcPos_smul, cmcPos_smul, ctgAvoidanceHalfSpace_def]
    exact convex_bisectorHalfSpace ρ _ _
      (by simpa only [ctgAvoidanceHalfSpace_def] using ha₁.2.2.2 i hi₁ hi₂ j hjm)
      (by simpa only [ctgAvoidanceHalfSpace_def] using ha₂.2.2.2 i hi₁ hi₂ j hjm) hc₁ hc₂ hc

/-- Convexity of the truncated FTOCP feasible input set whenever `S m` is convex. -/
theorem convex_setOf_isFeasibleTruncatedFTOCP (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (N_hat : ℕ) (hS : Convex ℝ (S m)) :
    Convex ℝ {a : Fin N → EuclideanSpace ℝ (Fin d) |
      IsFeasibleTruncatedFTOCP ρ aBar dt S s_k m N_hat a} :=
  convex_ftocpUpTo ρ aBar dt S s_k m N_hat (N_hat + 1) hS

/-- Convexity of the full-horizon FTOCP feasible input set whenever `S m` is convex. -/
theorem convex_setOf_isFeasibleFTOCP (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (N_hat : ℕ) (hS : Convex ℝ (S m)) :
    Convex ℝ {a : Fin N → EuclideanSpace ℝ (Fin d) | IsFeasibleFTOCP ρ aBar dt S s_k m N_hat a} :=
  convex_ftocpUpTo ρ aBar dt S s_k m N_hat N hS

theorem ftocpObjective_def (dt : ℝ) (s_k : Fin d ⊕ Fin d → ℝ)
    (J : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → Fin d ⊕ Fin d → ℝ) → ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) :
    ftocpObjective dt s_k J a = J (a, fun i ↦ nominalPredState dt s_k a (i.1 + 1)) := by rfl

theorem ftocpAugmentedObjective_def (dt : ℝ) (N_hat : ℕ) (s_k : Fin d ⊕ Fin d → ℝ)
    (J : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → Fin d ⊕ Fin d → ℝ) → ℝ)
    (J_ctg : (Fin N_hat → EuclideanSpace ℝ (Fin d)) × (Fin N_hat → Fin d ⊕ Fin d → ℝ) → ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) : ftocpAugmentedObjective dt N_hat s_k J J_ctg a =
      ftocpObjective dt s_k J a +
        J_ctg (fun i ↦ ftocpCtgInput dt N_hat s_k (ftocpFirstInput a) (i.1 + 1),
          fun i ↦ ftocpCtgState dt N_hat s_k (ftocpFirstInput a) (i.1 + 2)) := by rfl

private lemma convexOn_ftocpObjective_of_convex (dt : ℝ) (s_k : Fin d ⊕ Fin d → ℝ)
    {D : Set (Fin N → EuclideanSpace ℝ (Fin d))} (hD : Convex ℝ D)
    {J : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → Fin d ⊕ Fin d → ℝ) → ℝ}
    (hJ : ConvexOn ℝ Set.univ J) : ConvexOn ℝ D (ftocpObjective dt s_k J) := by
  refine ⟨hD, fun a₁ _ a₂ _ c₁ c₂ hc₁ hc₂ hc ↦ ?_⟩
  have hcomb : ((c₁ • a₁ + c₂ • a₂,
        fun i : Fin N ↦ nominalPredState dt s_k (c₁ • a₁ + c₂ • a₂) (i.1 + 1)) :
        (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → Fin d ⊕ Fin d → ℝ)) =
      c₁ • (a₁, fun i ↦ nominalPredState dt s_k a₁ (i.1 + 1)) +
        c₂ • (a₂, fun i ↦ nominalPredState dt s_k a₂ (i.1 + 1)) := by
    ext <;> simp [nominalPredState_combo dt s_k a₁ a₂ hc]
  simpa only [ftocpObjective_def, hcomb] using hJ.2 trivial trivial hc₁ hc₂ hc

/-- Convexity of the FTOCP (full-horizon formulation) when `J` and `S m` are convex. -/
theorem convexOn_ftocpObjective (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (N_hat : ℕ)
    {J : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → Fin d ⊕ Fin d → ℝ) → ℝ}
    (hJ : ConvexOn ℝ Set.univ J) (hS : Convex ℝ (S m)) :
    ConvexOn ℝ {a | IsFeasibleFTOCP ρ aBar dt S s_k m N_hat a} (ftocpObjective dt (s_k m) J) :=
  convexOn_ftocpObjective_of_convex dt (s_k m)
    (convex_setOf_isFeasibleFTOCP ρ aBar dt S s_k m N_hat hS) hJ

/-- Convexity of the FTOCP (truncated formulation) when `J` and `S m` are convex. -/
theorem convexOn_truncatedFtocpObjective (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (N_hat : ℕ)
    {J : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → Fin d ⊕ Fin d → ℝ) → ℝ}
    (hJ : ConvexOn ℝ Set.univ J) (hS : Convex ℝ (S m)) :
    ConvexOn ℝ {a | IsFeasibleTruncatedFTOCP ρ aBar dt S s_k m N_hat a}
      (ftocpObjective dt (s_k m) J) :=
  convexOn_ftocpObjective_of_convex dt (s_k m)
    (convex_setOf_isFeasibleTruncatedFTOCP ρ aBar dt S s_k m N_hat hS) hJ

/-- Convexity of `ftocpAugmentedObjective` when `J`, `J_ctg`, and `S m` are convex. -/
theorem convexOn_ftocpAugmentedObjective (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (N_hat : ℕ)
    {J : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → Fin d ⊕ Fin d → ℝ) → ℝ}
    {J_ctg : (Fin N_hat → EuclideanSpace ℝ (Fin d)) × (Fin N_hat → Fin d ⊕ Fin d → ℝ) → ℝ}
    (hJ : ConvexOn ℝ Set.univ J) (hJ_ctg : ConvexOn ℝ Set.univ J_ctg) (hS : Convex ℝ (S m)) :
    ConvexOn ℝ {a | IsFeasibleFTOCP ρ aBar dt S s_k m N_hat a}
      (ftocpAugmentedObjective dt N_hat (s_k m) J J_ctg) := by
  refine (convexOn_ftocpObjective ρ aBar dt S s_k m N_hat hJ hS).add
    ⟨convex_setOf_isFeasibleFTOCP ρ aBar dt S s_k m N_hat hS, fun a₁ _ a₂ _ c₁ c₂ hc₁ hc₂ hc ↦ ?_⟩
  have hcomb : ((fun i : Fin N_hat ↦
        ftocpCtgInput dt N_hat (s_k m) (ftocpFirstInput (c₁ • a₁ + c₂ • a₂)) (i.1 + 1),
        fun i : Fin N_hat ↦
        ftocpCtgState dt N_hat (s_k m) (ftocpFirstInput (c₁ • a₁ + c₂ • a₂)) (i.1 + 2)) :
        (Fin N_hat → EuclideanSpace ℝ (Fin d)) × (Fin N_hat → Fin d ⊕ Fin d → ℝ)) =
      c₁ • (fun i ↦ ftocpCtgInput dt N_hat (s_k m) (ftocpFirstInput a₁) (i.1 + 1),
          fun i ↦ ftocpCtgState dt N_hat (s_k m) (ftocpFirstInput a₁) (i.1 + 2)) +
        c₂ • (fun i ↦ ftocpCtgInput dt N_hat (s_k m) (ftocpFirstInput a₂) (i.1 + 1),
          fun i ↦ ftocpCtgState dt N_hat (s_k m) (ftocpFirstInput a₂) (i.1 + 2)) := by
    ext <;> simp [ftocpFirstInput_combo, ftocpCtgInput_combo dt N_hat (s_k m) _ _ hc,
      ftocpCtgState_combo dt N_hat (s_k m) _ _ hc]
  simpa only [hcomb] using hJ_ctg.2 trivial trivial hc₁ hc₂ hc

private lemma continuous_mulVec_const {n m : Type*} [Fintype m]
    (A : Matrix n m ℝ) : Continuous (fun v : m → ℝ ↦ A *ᵥ v) := by
  classical
  refine continuous_pi fun i ↦ ?_
  simpa only [mulVec, dotProduct] using
    (Finset.univ.induction_on (motive := fun s ↦ Continuous fun v : m → ℝ ↦ ∑ j ∈ s, A i j * v j)
      continuous_const fun j s hj ih ↦ by
        simp only [Finset.sum_insert hj]; exact (continuous_const.mul (continuous_apply j)).add ih)

private lemma continuous_rollout {X : Type*} [TopologicalSpace X] (dt : ℝ)
    (s_k : Fin d ⊕ Fin d → ℝ) {u : X → ℕ → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ l, Continuous fun x ↦ u x l) (i : ℕ) :
    Continuous fun x ↦ doubleIntegratorRollout dt s_k (u x) i := by
  induction i with
  | zero =>
    simpa only [doubleIntegratorRollout_zero] using continuous_const
  | succ i ih =>
    simp only [doubleIntegratorRollout_succ]
    exact ((continuous_mulVec_const _).comp ih).add
      ((continuous_mulVec_const _).comp ((PiLp.continuous_ofLp 2 _).comp (hu i)))

/-- Continuity of `nominalPredState` with respect to the finite-horizon control input vector `a`. -/
theorem continuous_nominalPredState (dt : ℝ) (s_k : Fin d ⊕ Fin d → ℝ) (i : ℕ) :
    Continuous fun a : Fin N → EuclideanSpace ℝ (Fin d) ↦ nominalPredState dt s_k a i :=
  continuous_rollout dt s_k (fun l ↦ by
    split_ifs with h
    · exact continuous_apply (⟨l, h⟩ : Fin N)
    · exact continuous_const) i

/-- Continuity of the first-input projection `ftocpFirstInput`. -/
theorem continuous_ftocpFirstInput :
    Continuous (ftocpFirstInput : (Fin N → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) :=
by
  unfold ftocpFirstInput; split_ifs with hN
  · exact continuous_apply (⟨0, hN⟩ : Fin N)
  · exact continuous_const

/-- Continuity of the candidate contingency input `ftocpCtgInput` with respect to `a₀`. -/
theorem continuous_ftocpCtgInput (dt : ℝ) (N_hat : ℕ) (s_k : Fin d ⊕ Fin d → ℝ) (i : ℕ) :
    Continuous fun a₀ : EuclideanSpace ℝ (Fin d) ↦ ftocpCtgInput dt N_hat s_k a₀ i := by
  simp only [ftocpCtgInput_def]; split_ifs
  · exact continuous_const.add (continuous_const_smul _)
  · exact continuous_const

/-- Continuity of the candidate contingency state `ftocpCtgState` with respect to `a₀`. -/
theorem continuous_ftocpCtgState (dt : ℝ) (N_hat : ℕ) (s_k : Fin d ⊕ Fin d → ℝ) (i : ℕ) :
    Continuous fun a₀ : EuclideanSpace ℝ (Fin d) ↦ ftocpCtgState dt N_hat s_k a₀ i :=
  continuous_rollout dt s_k (fun l ↦ by
    split_ifs
    · exact continuous_id
    · exact continuous_ftocpCtgInput dt N_hat s_k l) (min i (N_hat + 1))

/-- Continuity of the nominal FTOCP objective `ftocpObjective` when `J` is continuous. -/
theorem continuous_ftocpObjective (dt : ℝ) (s_k : Fin d ⊕ Fin d → ℝ)
    {J : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → Fin d ⊕ Fin d → ℝ) → ℝ}
    (hJ : Continuous J) : Continuous (ftocpObjective dt s_k J) :=
  hJ.comp
    (continuous_id.prodMk (continuous_pi fun i ↦ continuous_nominalPredState dt s_k (i.1 + 1)))

/-- Continuity of the augmented FTOCP objective `ftocpAugmentedObjective` when `J` and `J_ctg`
are continuous. -/
theorem continuous_ftocpAugmentedObjective (dt : ℝ) (N_hat : ℕ) (s_k : Fin d ⊕ Fin d → ℝ)
    {J : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → Fin d ⊕ Fin d → ℝ) → ℝ}
    {J_ctg : (Fin N_hat → EuclideanSpace ℝ (Fin d)) × (Fin N_hat → Fin d ⊕ Fin d → ℝ) → ℝ}
    (hJ : Continuous J) (hJ_ctg : Continuous J_ctg) :
    Continuous (ftocpAugmentedObjective dt N_hat s_k J J_ctg) :=
  (continuous_ftocpObjective dt s_k hJ).add
    (hJ_ctg.comp
      ((continuous_pi fun i : Fin N_hat ↦
          (continuous_ftocpCtgInput dt N_hat s_k (i.1 + 1)).comp continuous_ftocpFirstInput).prodMk
        (continuous_pi fun i : Fin N_hat ↦
          (continuous_ftocpCtgState dt N_hat s_k (i.1 + 2)).comp continuous_ftocpFirstInput)))

private lemma isCompact_ftocpUpTo (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (N_hat H : ℕ) (hS : IsClosed (S m)) :
    IsCompact {a : Fin N → EuclideanSpace ℝ (Fin d) |
      IsFeasibleFTOCPUpTo ρ aBar dt S s_k m N_hat H a} := by
  refine (isCompact_univ_pi fun _ : Fin N ↦
    isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) aBar).of_isClosed_subset ?_
      fun a ha i _ ↦ by simpa using ha.1 i
  simp only [IsFeasibleFTOCPUpTo, mem_ctgAvoidanceHalfSpace_iff, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun i : Fin N ↦
      isClosed_le (continuous_apply i).norm continuous_const).inter
    ((isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        hS.preimage (continuous_nominalPredState dt (s_k m) i)).inter
      ((isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
          hS.preimage ((continuous_ftocpCtgState dt N_hat (s_k m) i).comp
            continuous_ftocpFirstInput)).inter
        (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
          isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
            isClosed_le (continuous_const.inner (continuous_cmcPos.comp
              ((continuous_ftocpCtgState dt N_hat (s_k m) i).comp continuous_ftocpFirstInput)))
              continuous_const)))

/-- Compactness of the truncated FTOCP feasible input set whenever `S m` is closed (`IsClosed`). -/
theorem isCompact_setOf_isFeasibleTruncatedFTOCP (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (N_hat : ℕ) (hS : IsClosed (S m)) :
    IsCompact {a : Fin N → EuclideanSpace ℝ (Fin d) |
      IsFeasibleTruncatedFTOCP ρ aBar dt S s_k m N_hat a} :=
  isCompact_ftocpUpTo ρ aBar dt S s_k m N_hat (N_hat + 1) hS

/-- Compactness of the full-horizon FTOCP feasible input set whenever `S m` is closed. -/
theorem isCompact_setOf_isFeasibleFTOCP (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (N_hat : ℕ) (hS : IsClosed (S m)) :
    IsCompact {a : Fin N → EuclideanSpace ℝ (Fin d) | IsFeasibleFTOCP ρ aBar dt S s_k m N_hat a} :=
  isCompact_ftocpUpTo ρ aBar dt S s_k m N_hat N hS

/-- Attainment of a global minimizer (`IsMinOn`) of any continuous objective on a nonempty
full-horizon FTOCP feasible set with closed state constraint set `S m`. -/
theorem exists_isMinOn_isFeasibleFTOCP (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (N_hat : ℕ) (hS : IsClosed (S m))
    (hne : ({a : Fin N → EuclideanSpace ℝ (Fin d) |
      IsFeasibleFTOCP ρ aBar dt S s_k m N_hat a}).Nonempty)
    {cost : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hcost : ContinuousOn cost {a | IsFeasibleFTOCP ρ aBar dt S s_k m N_hat a}) :
    ∃ a_star, IsFeasibleFTOCP ρ aBar dt S s_k m N_hat a_star ∧
      IsMinOn cost {a | IsFeasibleFTOCP ρ aBar dt S s_k m N_hat a} a_star :=
  (isCompact_setOf_isFeasibleFTOCP ρ aBar dt S s_k m N_hat hS).exists_isMinOn hne hcost

/-- Attainment of a global minimizer (`IsMinOn`) of the augmented FTOCP objective
`ftocpAugmentedObjective` on a nonempty full-horizon FTOCP feasible set with closed `S m`. -/
theorem exists_isMinOn_ftocpAugmentedObjective (ρ aBar dt : ℝ)
    (S : M → Set (Fin d ⊕ Fin d → ℝ)) (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (N_hat : ℕ)
    (hS : IsClosed (S m))
    (hne : ({a : Fin N → EuclideanSpace ℝ (Fin d) |
      IsFeasibleFTOCP ρ aBar dt S s_k m N_hat a}).Nonempty)
    {J : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → Fin d ⊕ Fin d → ℝ) → ℝ}
    {J_ctg : (Fin N_hat → EuclideanSpace ℝ (Fin d)) × (Fin N_hat → Fin d ⊕ Fin d → ℝ) → ℝ}
    (hJ : Continuous J) (hJ_ctg : Continuous J_ctg) :
    ∃ a_star, IsFeasibleFTOCP ρ aBar dt S s_k m N_hat a_star ∧
      IsMinOn (ftocpAugmentedObjective dt N_hat (s_k m) J J_ctg)
        {a | IsFeasibleFTOCP ρ aBar dt S s_k m N_hat a} a_star :=
  exists_isMinOn_isFeasibleFTOCP ρ aBar dt S s_k m N_hat hS hne
    (continuous_ftocpAugmentedObjective dt N_hat (s_k m) hJ hJ_ctg).continuousOn

end FTOCP

end Papers.arxiv_2512_20391
