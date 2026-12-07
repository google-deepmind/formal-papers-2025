module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Tianchun Li, Mengshi Lu, Pengyi
   Shi, "Dynamic Redeployment of Nurses Across Hospitals: A Sample Robust Optimization
   Approach", arXiv:2509.07387, https://arxiv.org/abs/2509.07387v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07387.StateTransition

import Mathlib.Tactic.Linarith

/-!
# Rolling-Horizon Sub-Horizon Lookahead and Global Feasibility (`arXiv:2509.07387`)

Formalization of Section 4.4 (L1648–1794) of Wei Liu, Tianchun Li,
Mengshi Lu, and Pengyi Shi, *Dynamic Redeployment of Nurses Across Hospitals: A Sample Robust
Optimization Approach* (`arXiv:2509.07387`,
`Nurse_transshipment_problem_2.tex`):

1. **Rolling lookahead length (`rollingHorizonLen`)**: sub-horizon length
   `S(t) = ω ∧ (T - t + 1)` on 0-based `Fin T` (`rollingHorizonLen_pos`, `rollingHorizonLen_le`).
2. **Iterative step feasibility (`IsRollingStepFeasible`, `rollingStep_isDeployFeasible`)**:
   state-capacity feasibility at each implemented day-`t` decision guarantees global feasibility
   `IsDeployFeasible spec bImpl` across the full horizon `[0, T)`.
3. **Complete recourse and future-discard invariance**: `zero_isRollingStepFeasible_of_prev`
   (zero transfers are always rolling-feasible from any feasible past),
   `isRollingStepFeasible_of_subhorizon_deploy`, and `rollingSubhorizon_global_deployFeasible`
   (executing only the first-day action `(bSub t) t` from each day-`t` sub-horizon re-optimization
   yields global `IsDeployFeasible` regardless of future recourse feasibility for `s > t`).

## Main declarations

- `Papers.arxiv_2509_07387.rollingHorizonLen`,
  `Papers.arxiv_2509_07387.rollingHorizonLen_pos`.
- `Papers.arxiv_2509_07387.IsRollingStepFeasible`,
  `Papers.arxiv_2509_07387.rollingStep_isDeployFeasible`,
  `Papers.arxiv_2509_07387.zero_isRollingStepFeasible_of_prev`,
  `Papers.arxiv_2509_07387.isRollingStepFeasible_of_subhorizon_deploy`,
  `Papers.arxiv_2509_07387.rollingSubhorizon_global_deployFeasible`.

## Source correspondence

- `Nurse_transshipment_problem_2.tex`, Section 4.4 (L1773–1789): `rollingHorizonLen`,
  `IsRollingStepFeasible`, `rollingStep_isDeployFeasible`,
  `isRollingStepFeasible_of_subhorizon_deploy`, `rollingSubhorizon_global_deployFeasible`.

Zero `sorry`s, standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2509_07387

section RollingHorizon

variable {L T : ℕ}

/-- Rolling-horizon decision sub-horizon length `S(t) = ω ∧ (T - t + 1)`
(Section 4.4, L1788) expressed on 0-based `Fin T` indices. -/
@[expose] def rollingHorizonLen (spec : NetworkSpec L T) (t : Fin T) : ℕ :=
  min (maxMinStay spec) (T - t.1)

/-- Definitional unfolding lemma for `rollingHorizonLen`. -/
lemma rollingHorizonLen_def (spec : NetworkSpec L T) (t : Fin T) :
    rollingHorizonLen spec t = min (maxMinStay spec) (T - t.1) := rfl

/-- When `1 ≤ maxMinStay spec`, the rolling sub-horizon length `rollingHorizonLen spec t` is at
least `1`. -/
lemma rollingHorizonLen_pos (spec : NetworkSpec L T) (hω : 1 ≤ maxMinStay spec) (t : Fin T) :
    1 ≤ rollingHorizonLen spec t := by
  rw [rollingHorizonLen_def spec]
  exact le_min hω (Nat.sub_pos_of_lt t.isLt)

/-- Rolling sub-horizon length never exceeds the remaining horizon `T - t.1`. -/
lemma rollingHorizonLen_le (spec : NetworkSpec L T) (t : Fin T) :
    rollingHorizonLen spec t ≤ T - t.1 := by
  rw [rollingHorizonLen_def spec]
  exact min_le_right _ _

/-- Day-`t` sub-horizon deployment feasibility in the rolling-horizon procedure: given previously
committed deployment decisions `bHist s` for `s < t`, day-`t` candidate `bToday` satisfies
nonnegativity, zero self-transfer, and state-capacity feasibility
`∑ j, bToday i j ≤ capacity i - ∑ j, ∑ k ∈ Ico 1 (maxMinStay spec), z_t^{ij}(k)`. -/
@[expose] def IsRollingStepFeasible (spec : NetworkSpec L T) (bHist : TransferSchedule L T)
    (t : Fin T) (bToday : Fin L → Fin L → ℝ) : Prop :=
  (∀ i j, 0 ≤ bToday i j) ∧ (∀ i, bToday i i = 0) ∧
    ∀ i, ∑ j : Fin L, bToday i j ≤ spec.capacity i -
      ∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec), secondmentState spec bHist t.1 i j k

/-- Definitional unfolding lemma for `IsRollingStepFeasible`. -/
lemma isRollingStepFeasible_def (spec : NetworkSpec L T) (bHist : TransferSchedule L T)
    (t : Fin T) (bToday : Fin L → Fin L → ℝ) :
    IsRollingStepFeasible spec bHist t bToday =
      ((∀ i j, 0 ≤ bToday i j) ∧ (∀ i, bToday i i = 0) ∧
        ∀ i, ∑ j : Fin L, bToday i j ≤ spec.capacity i -
          ∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec),
            secondmentState spec bHist t.1 i j k) := rfl

@[grind =]
lemma isRollingStepFeasible_iff {spec : NetworkSpec L T} {bHist : TransferSchedule L T}
    {t : Fin T} {bToday : Fin L → Fin L → ℝ} :
    IsRollingStepFeasible spec bHist t bToday ↔
      (∀ i j, 0 ≤ bToday i j) ∧ (∀ i, bToday i i = 0) ∧
        ∀ i, ∑ j : Fin L, bToday i j ≤ spec.capacity i -
          ∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec),
            secondmentState spec bHist t.1 i j k := Iff.rfl

/-- **Rolling-Horizon Global Feasibility Theorem** (Section 4.4, L1782):
if at every day `t : Fin T` the executed rolling-horizon action `bImpl t` satisfies
`IsRollingStepFeasible spec bImpl t (bImpl t)`, then the concatenated schedule `bImpl` satisfies
`IsDeployFeasible spec bImpl` across the full horizon `[0, T)`. -/
theorem rollingStep_isDeployFeasible (spec : NetworkSpec L T)
    (hω : ∀ i j, 1 ≤ spec.minStay i j) (bImpl : TransferSchedule L T)
    (hstep : ∀ t : Fin T, IsRollingStepFeasible spec bImpl t (bImpl t)) :
    IsDeployFeasible spec bImpl := by
  refine ⟨fun t i j ↦ (hstep t).1 i j, fun t i ↦ (hstep t).2.1 i, fun t i ↦ ?_⟩
  exact (activeOut_le_iff_state_cap spec hω bImpl t i).mpr ((hstep t).2.2 i)

/-- Relative complete recourse at any rolling step `t`: whenever `0 ≤ spec.capacity` and prior
steps `s < t.1` satisfy nonnegativity and state capacity, choosing zero day-`t` transfers (`0`) is
always rolling-step feasible (`IsRollingStepFeasible spec bHist t 0`). -/
theorem zero_isRollingStepFeasible_of_prev (spec : NetworkSpec L T)
    (hK : ∀ i, 0 ≤ spec.capacity i) (bHist : TransferSchedule L T) (t : Fin T)
    (hprev : ∀ s : Fin T, s.1 < t.1 →
      (∀ i j, 0 ≤ bHist s i j) ∧
      ∀ i, ∑ j : Fin L, bHist s i j ≤ spec.capacity i -
        ∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec), secondmentState spec bHist s.1 i j k) :
    IsRollingStepFeasible spec bHist t 0 := by
  refine ⟨fun _ _ ↦ le_rfl, fun _ ↦ rfl, fun i ↦ ?_⟩
  simp only [Pi.zero_apply, Finset.sum_const_zero, sub_nonneg]
  exact secondmentState_sum_le_capacity_of_steps spec hK bHist t.1 t.isLt.le hprev i

/-- **Sub-horizon first-day feasibility (Section 4.4, L1777–1783)**: any
sub-horizon candidate schedule `bSub` agreeing with past realized transfers `bHist` before day `t`
and satisfying day-`t` nonnegativity, zero self-transfer, and active capacity
`activeOut spec bSub t i ≤ spec.capacity i` yields a rolling-feasible day-`t` action `bSub t`
regardless of whether future sub-horizon decisions `bSub s` (`s > t`) remain feasible. -/
theorem isRollingStepFeasible_of_subhorizon_deploy (spec : NetworkSpec L T)
    (hω : ∀ i j, 1 ≤ spec.minStay i j) (bHist bSub : TransferSchedule L T) (t : Fin T)
    (hpast : ∀ s : Fin T, s.1 < t.1 → bSub s = bHist s)
    (hb0 : ∀ i j, 0 ≤ bSub t i j) (hdiag : ∀ i, bSub t i i = 0)
    (hcap : ∀ i, activeOut spec bSub t i ≤ spec.capacity i) :
    IsRollingStepFeasible spec bHist t (bSub t) := by
  refine ⟨hb0, hdiag, fun i ↦ ?_⟩
  have hst := (activeOut_le_iff_state_cap spec hω bSub t i).mp (hcap i)
  refine hst.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  exact secondmentState_eq_of_lt spec t.1 hpast i j k

/-- **Rolling-Horizon Sub-Horizon Execution Theorem**: if at each day `t`, re-optimization solves a
sub-horizon schedule `bSub t` agreeing with previously implemented actions `bImpl` for `s < t`
and feasible at day `t`, then implementing only the current-day action `bImpl t = (bSub t) t`
guarantees global `IsDeployFeasible spec bImpl` over `[0, T)`. -/
theorem rollingSubhorizon_global_deployFeasible (spec : NetworkSpec L T)
    (hω : ∀ i j, 1 ≤ spec.minStay i j) (bSub : Fin T → TransferSchedule L T)
    (bImpl : TransferSchedule L T)
    (himpl : ∀ t : Fin T, bImpl t = bSub t t)
    (hpast : ∀ t s : Fin T, s.1 < t.1 → bSub t s = bImpl s)
    (hb0 : ∀ t i j, 0 ≤ bSub t t i j) (hdiag : ∀ t i, bSub t t i i = 0)
    (hcap : ∀ t i, activeOut spec (bSub t) t i ≤ spec.capacity i) :
    IsDeployFeasible spec bImpl := by
  refine rollingStep_isDeployFeasible spec hω bImpl fun t ↦ ?_
  rw [himpl t]
  exact isRollingStepFeasible_of_subhorizon_deploy spec hω bImpl (bSub t) t (hpast t)
    (hb0 t) (hdiag t) (hcap t)

end RollingHorizon

end Papers.arxiv_2509_07387
