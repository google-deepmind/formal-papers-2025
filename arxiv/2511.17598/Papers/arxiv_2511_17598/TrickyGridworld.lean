module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhizuo Chen, Theodore T. Allen,
   "Non-stationary and Varying-discounting Markov Decision Processes for Reinforcement
   Learning", arXiv:2511.17598 (v2), https://arxiv.org/abs/2511.17598. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17598.TRPOBound

/-!
# Tricky Gridworld Environment, Episodic Regularity, and Optimal Trajectories

This module formalizes Section 5 (`\label{sec:expt}`, Figures 1–3)
and the episodic regularity / TRPO discount-sum property of Zhizuo Chen and Theodore T. Allen,
*Non-stationary and
Varying-discounting Markov Decision Processes for Reinforcement Learning* (`arXiv:2511.17598v2`),
in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Gridworld dynamics**: `GridState`, `startState`, `targetState`, `GridAction`, `gridMove`,
   `trickyWindShift`, `trickyNextState`, and period-6 invariance.
2. **Rewards, discount schedules, and NVMDPs**: `gridMeanReward`, `sigmaLVN`, `sigmaSVN`,
   `isAvoidedGridCell`, `dr0Discount`–`dr3Discount`, `truncateDiscount`, `vanillaGridworld`, and
   `trickyGridworld` (with absorbing `targetState` and zero post-termination reward).
3. **Regularity and TRPO bounds**: `HasTRPODiscountBound`, `isRegularNVMDP_vanillaGridworld`,
   `isRegularNVMDP_trickyGridworld_dr0`, `isRegularNVMDP_episodic`,
   `isRegularNVMDP_episodic_of_finite`, and horizon-200 instantiations under `dr0`–`dr3`.
4. **Optimal 12-step trajectories (Figure 3)**: `greenActions`, `blueActions`, `greenTraj`,
   `blueTraj`, wind-validity, cell avoidance, exact 12-step discounted-return identities, numerical
   bounds (`-120 < G < -119` under `dr-0`), strict `dr-1`–`dr-3` comparisons, and absorption
   non-degeneracy witnesses.

## Source correspondence

* `NVMDP.tex` (`arXiv:2511.17598v2`):
  * `\label{asm:trpo-Gamma-bd}` and Section 4.2 episodic remark: `HasTRPODiscountBound`,
    `isRegularNVMDP_episodic`, `isRegularNVMDP_episodic_of_finite`.
  * `\label{sec:expt}`, Figures 1–2 (`Vanilla_Gridworld.png`,
    `Tricky_Gridworld.png`), Eqs. `\eqref{tricky-gwd-r-lvn}` and `\eqref{tricky-gwd-r-svn}`:
    `GridState`, `GridAction`, `gridMove`, `trickyWindShift`, `trickyNextState`, `gridMeanReward`,
    `sigmaLVN`, `sigmaSVN`, `dr0Discount`–`dr3Discount`, `vanillaGridworld`, `trickyGridworld`.
  * Figure 3 (`\label{fig:tricky-gwd-traj}`, `Tricky_Gridworld_Trajectories.png`): `greenActions`,
    `blueActions`, `greenTraj`, `blueTraj`, and return comparison theorems.
-/

@[expose] public section

namespace Papers.arxiv_2511_17598

open Filter Finset
open scoped Topology

/-! ### Gridworld states, actions, and periodic wind dynamics -/

section GridDynamics

/-- State space of the $8 \times 3$ gridworld, using 0-indexed coordinates `(x, y) : Fin 8 × Fin 3`
corresponding to 1-indexed grid coordinates `(x + 1, y + 1)`. -/
abbrev GridState := Fin 8 × Fin 3

/-- Start state `(1, 1)` in 1-indexed coordinates, represented as `(0, 0)`. -/
def startState : GridState := (0, 0)

/-- Target state `(8, 3)` in 1-indexed coordinates, represented as `(7, 2)`. -/
def targetState : GridState := (7, 2)

/-- Cardinal movement actions available at each step in the gridworld. -/
inductive GridAction where
  | up
  | down
  | left
  | right
  deriving DecidableEq, Repr

instance : Fintype GridAction :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun i ↦ match i with
        | 0 => .up
        | 1 => .down
        | 2 => .left
        | 3 => .right
      invFun := fun a ↦ match a with
        | .up => 0
        | .down => 1
        | .left => 2
        | .right => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun a ↦ by cases a <;> rfl }

/-- Boundary-clamped one-cell movement on the $8 \times 3$ grid. -/
def gridMove (s : GridState) (a : GridAction) : GridState :=
  match a with
  | .up => (s.1, ⟨min 2 (s.2.1 + 1), by omega⟩)
  | .down => (s.1, ⟨s.2.1 - 1, by omega⟩)
  | .left => (⟨s.1.1 - 1, by omega⟩, s.2)
  | .right => (⟨min 7 (s.1.1 + 1), by omega⟩, s.2)

/-- Definitional unfolding of `gridMove`. -/
theorem gridMove_def (s : GridState) (a : GridAction) :
    gridMove s a = match a with
      | .up => (s.1, ⟨min 2 (s.2.1 + 1), by omega⟩)
      | .down => (s.1, ⟨s.2.1 - 1, by omega⟩)
      | .left => (⟨s.1.1 - 1, by omega⟩, s.2)
      | .right => (⟨min 7 (s.1.1 + 1), by omega⟩, s.2) := rfl

/-- Evaluation of `gridMove` on `GridAction.up`. -/
@[simp, grind =] theorem gridMove_up (s : GridState) :
    gridMove s .up = (s.1, ⟨min 2 (s.2.1 + 1), by omega⟩) := rfl

/-- Evaluation of `gridMove` on `GridAction.down`. -/
@[simp, grind =] theorem gridMove_down (s : GridState) :
    gridMove s .down = (s.1, ⟨s.2.1 - 1, by omega⟩) := rfl

/-- Evaluation of `gridMove` on `GridAction.left`. -/
@[simp, grind =] theorem gridMove_left (s : GridState) :
    gridMove s .left = (⟨s.1.1 - 1, by omega⟩, s.2) := rfl

/-- Evaluation of `gridMove` on `GridAction.right`. -/
@[simp, grind =] theorem gridMove_right (s : GridState) :
    gridMove s .right = (⟨min 7 (s.1.1 + 1), by omega⟩, s.2) := rfl

/-- Periodic wind displacement at time `t` on state `s`:
- `s.1 = 4` (1-indexed `x = 5`): push 2 cells left except when `t % 6 = 0`;
- `s.1 = 5` (1-indexed `x = 6`): push 3 cells left except when `t % 6 ∈ {1, 2, 3, 4}`;
- `s.1 = 6` (1-indexed `x = 7`): push 4 cells left except when `t % 6 = 5`;
- otherwise unchanged. -/
def trickyWindShift (t : ℕ) (s : GridState) : GridState :=
  match s.1.1 with
  | 4 => if t % 6 = 0 then s else (2, s.2)
  | 5 => if t % 6 = 1 ∨ t % 6 = 2 ∨ t % 6 = 3 ∨ t % 6 = 4 then s else (2, s.2)
  | 6 => if t % 6 = 5 then s else (2, s.2)
  | _ => s

/-- Definitional unfolding of `trickyWindShift`. -/
theorem trickyWindShift_def (t : ℕ) (s : GridState) :
    trickyWindShift t s = match s.1.1 with
      | 4 => if t % 6 = 0 then s else (2, s.2)
      | 5 => if t % 6 = 1 ∨ t % 6 = 2 ∨ t % 6 = 3 ∨ t % 6 = 4 then s else (2, s.2)
      | 6 => if t % 6 = 5 then s else (2, s.2)
      | _ => s := rfl

/-- Period-6 invariance of `trickyWindShift`. -/
@[simp] theorem trickyWindShift_add_six (t : ℕ) (s : GridState) :
    trickyWindShift (t + 6) s = trickyWindShift t s := by
  simp [trickyWindShift_def]

/-- Deterministic next state in Tricky Gridworld: wind blows leftward first, then `gridMove`
applies action `a`. -/
def trickyNextState (t : ℕ) (s : GridState) (a : GridAction) : GridState :=
  gridMove (trickyWindShift t s) a

/-- Definitional unfolding of `trickyNextState`. -/
theorem trickyNextState_def (t : ℕ) (s : GridState) (a : GridAction) :
    trickyNextState t s a = gridMove (trickyWindShift t s) a := rfl

/-- Period-6 invariance of `trickyNextState`. -/
@[simp] theorem trickyNextState_add_six (t : ℕ) (s : GridState) (a : GridAction) :
    trickyNextState (t + 6) s a = trickyNextState t s a := by
  simp [trickyNextState_def]

/-- Staying at `targetState` under `GridAction.up` is invariant for all times `t`. -/
@[simp] theorem trickyNextState_targetState_up (t : ℕ) :
    trickyNextState t targetState .up = targetState := rfl

end GridDynamics

/-! ### Rewards, discount rate configurations, and NVMDP instances -/

section Models

/-- Expected per-step reward `-10` in both Vanilla Gridworld and Tricky Gridworld. -/
def gridMeanReward : ℝ := -10

/-- Gaussian noise standard deviation `3.0398` for the large-variance reward setting `r-lvn`. -/
def sigmaLVN : ℝ := 3.0398

/-- Gaussian noise standard deviation `0.6080` for the small-variance reward setting `r-svn`. -/
def sigmaSVN : ℝ := 0.6080

/-- Episode horizon `200` for Tricky Gridworld. -/
def gridEpisodeHorizon : ℕ := 200

/-- Active time window `50` for time-limited non-uniform discount schedules `dr-2` and `dr-3`. -/
def drWindowHorizon : ℕ := 50

/-- Cells `(3, 1)` and `(4, 2)` in 1-indexed coordinates (`(2, 0)` and `(3, 1)` in 0-indexed
coordinates) assigned elevated discount rates under `dr-1`, `dr-2`, and `dr-3`. -/
def isAvoidedGridCell (s' : GridState) : Prop :=
  s' = (2, 0) ∨ s' = (3, 1)

/-- Definitional unfolding of `isAvoidedGridCell`. -/
theorem isAvoidedGridCell_def (s' : GridState) :
    isAvoidedGridCell s' = (s' = (2, 0) ∨ s' = (3, 1)) := rfl

/-- Characterization of `isAvoidedGridCell`. -/
@[simp, grind =] theorem isAvoidedGridCell_iff {s' : GridState} :
    isAvoidedGridCell s' ↔ s' = (2, 0) ∨ s' = (3, 1) := Iff.rfl

instance : DecidablePred isAvoidedGridCell :=
  fun s' ↦ inferInstanceAs (Decidable (s' = (2, 0) ∨ s' = (3, 1)))

/-- Discount configuration `dr-0`: uniform discount factor `0.999` everywhere. -/
def dr0Discount (_ : ℕ) (_ : GridState) (_ : GridAction) (_ : GridState) : ℝ := 0.999

/-- Pointwise evaluation of `dr0Discount`. -/
@[simp, grind =] theorem dr0Discount_apply (t : ℕ) (s : GridState) (a : GridAction)
    (s' : GridState) : dr0Discount t s a s' = 0.999 := rfl

/-- Discount configuration `dr-1`: `1.02` upon entering `(3, 1)` or `(4, 2)`, else `0.999`. -/
def dr1Discount (_ : ℕ) (_ : GridState) (_ : GridAction) (s' : GridState) : ℝ :=
  if isAvoidedGridCell s' then 1.02 else 0.999

/-- Pointwise evaluation of `dr1Discount`. -/
@[simp, grind =] theorem dr1Discount_apply (t : ℕ) (s : GridState) (a : GridAction)
    (s' : GridState) : dr1Discount t s a s' = if isAvoidedGridCell s' then 1.02 else 0.999 := rfl

/-- Discount configuration `dr-2`: `1.02` for `t < 50` when entering `(3, 1)` or `(4, 2)`,
else `0.999`. -/
def dr2Discount (t : ℕ) (_ : GridState) (_ : GridAction) (s' : GridState) : ℝ :=
  if t < drWindowHorizon ∧ isAvoidedGridCell s' then 1.02 else 0.999

/-- Pointwise evaluation of `dr2Discount`. -/
@[simp, grind =] theorem dr2Discount_apply (t : ℕ) (s : GridState) (a : GridAction)
    (s' : GridState) :
    dr2Discount t s a s' = if t < drWindowHorizon ∧ isAvoidedGridCell s' then 1.02 else 0.999 := rfl

/-- Discount configuration `dr-3`: `1.05` for `t < 50` when entering `(3, 1)` or `(4, 2)`,
else `0.999`. -/
def dr3Discount (t : ℕ) (_ : GridState) (_ : GridAction) (s' : GridState) : ℝ :=
  if t < drWindowHorizon ∧ isAvoidedGridCell s' then 1.05 else 0.999

/-- Pointwise evaluation of `dr3Discount`. -/
@[simp, grind =] theorem dr3Discount_apply (t : ℕ) (s : GridState) (a : GridAction)
    (s' : GridState) :
    dr3Discount t s a s' = if t < drWindowHorizon ∧ isAvoidedGridCell s' then 1.05 else 0.999 := rfl

/-- Episodic horizon truncation of a discount schedule: sets $\gamma_{t+1}(s, a, s') = 0$
for all $t \ge H - 1$ (equivalently $\neg (t + 1 < H)$). -/
def truncateDiscount {S A : Type*} (H : ℕ) (γ : ℕ → S → A → S → ℝ)
    (t : ℕ) (s : S) (a : A) (s' : S) : ℝ :=
  if t + 1 < H then γ t s a s' else 0

/-- Pointwise evaluation of `truncateDiscount`. -/
@[simp, grind =] theorem truncateDiscount_apply {S A : Type*} (H : ℕ) (γ : ℕ → S → A → S → ℝ)
    (t : ℕ) (s : S) (a : A) (s' : S) :
    truncateDiscount H γ t s a s' = if t + 1 < H then γ t s a s' else 0 := rfl

/-- Horizon-200 truncated `dr-0`, `dr-1`, `dr-2`, and `dr-3` discount schedules. -/
abbrev dr0EpisodicDiscount := truncateDiscount gridEpisodeHorizon dr0Discount
/-- Horizon-200 truncated `dr-1` discount schedule. -/
abbrev dr1EpisodicDiscount := truncateDiscount gridEpisodeHorizon dr1Discount
/-- Horizon-200 truncated `dr-2` discount schedule. -/
abbrev dr2EpisodicDiscount := truncateDiscount gridEpisodeHorizon dr2Discount
/-- Horizon-200 truncated `dr-3` discount schedule. -/
abbrev dr3EpisodicDiscount := truncateDiscount gridEpisodeHorizon dr3Discount

/-- The stationary Vanilla Gridworld NVMDP with deterministic `gridMove` transitions, absorbing
`targetState` with zero post-termination reward, mean reward `-10` elsewhere, and constant
discount rate `0.999`. -/
noncomputable def vanillaGridworld : NVMDP GridState GridAction where
  transition _ s a := if s = targetState then PMF.pure targetState else PMF.pure (gridMove s a)
  reward _ s _ _ := if s = targetState then 0 else gridMeanReward
  discount := dr0Discount

/-- The non-stationary Tricky Gridworld NVMDP parameterized by a discount schedule `γ`, with
deterministic `trickyNextState` transitions, absorbing `targetState` with zero post-termination
reward, and mean reward `-10` elsewhere. -/
noncomputable def trickyGridworld (γ : ℕ → GridState → GridAction → GridState → ℝ) :
    NVMDP GridState GridAction where
  transition t s a :=
    if s = targetState then PMF.pure targetState else PMF.pure (trickyNextState t s a)
  reward _ s _ _ := if s = targetState then 0 else gridMeanReward
  discount := γ

/-- Transition distribution of `vanillaGridworld`. -/
@[simp, grind =] theorem vanillaGridworld_transition (t : ℕ) (s : GridState) (a : GridAction) :
    vanillaGridworld.transition t s a =
      if s = targetState then PMF.pure targetState else PMF.pure (gridMove s a) := rfl

/-- Reward function of `vanillaGridworld`. -/
@[simp, grind =] theorem vanillaGridworld_reward (t : ℕ) (s : GridState) (a : GridAction)
    (s' : GridState) :
    vanillaGridworld.reward t s a s' = if s = targetState then 0 else gridMeanReward := rfl

/-- Discount function of `vanillaGridworld`. -/
@[simp, grind =] theorem vanillaGridworld_discount (t : ℕ) (s : GridState) (a : GridAction)
    (s' : GridState) : vanillaGridworld.discount t s a s' = dr0Discount t s a s' := rfl

/-- Transition distribution of `trickyGridworld`. -/
@[simp, grind =] theorem trickyGridworld_transition
    (γ : ℕ → GridState → GridAction → GridState → ℝ) (t : ℕ) (s : GridState) (a : GridAction) :
    (trickyGridworld γ).transition t s a =
      if s = targetState then PMF.pure targetState else PMF.pure (trickyNextState t s a) := rfl

/-- Reward function of `trickyGridworld`. -/
@[simp, grind =] theorem trickyGridworld_reward
    (γ : ℕ → GridState → GridAction → GridState → ℝ) (t : ℕ) (s : GridState) (a : GridAction)
    (s' : GridState) :
    (trickyGridworld γ).reward t s a s' = if s = targetState then 0 else gridMeanReward := rfl

/-- Discount function of `trickyGridworld`. -/
@[simp, grind =] theorem trickyGridworld_discount
    (γ : ℕ → GridState → GridAction → GridState → ℝ) (t : ℕ) (s : GridState) (a : GridAction)
    (s' : GridState) : (trickyGridworld γ).discount t s a s' = γ t s a s' := rfl

end Models

/-! ### Regularity and TRPO discount-sum bounds -/

section Regularity

/-- `vanillaGridworld` is a regular NVMDP. -/
theorem isRegularNVMDP_vanillaGridworld : IsRegularNVMDP vanillaGridworld :=
  isRegularNVMDP_of_discount_lt_one (γ := 0.999)
    (fun _ _ _ _ ↦ by norm_num [dr0Discount])
    ⟨10, by norm_num, fun _ s _ _ ↦ by
      rw [vanillaGridworld_reward]; split_ifs <;> norm_num [gridMeanReward]⟩
    (by norm_num) (by norm_num) (fun _ _ _ _ ↦ le_rfl)

/-- Infinite-horizon `trickyGridworld dr0Discount` is a regular NVMDP. -/
theorem isRegularNVMDP_trickyGridworld_dr0 : IsRegularNVMDP (trickyGridworld dr0Discount) :=
  isRegularNVMDP_of_discount_lt_one (γ := 0.999)
    (fun _ _ _ _ ↦ by norm_num [dr0Discount])
    ⟨10, by norm_num, fun _ s _ _ ↦ by
      rw [trickyGridworld_reward]; split_ifs <;> norm_num [gridMeanReward]⟩
    (by norm_num) (by norm_num) (fun _ _ _ _ ↦ le_rfl)

/-- Any NVMDP with nonnegative bounded discount rates vanishing from time `H` onward
($\gamma_{t+1}(s, a, s') = 0$ for all $t \ge H$) and bounded rewards satisfies both
`IsRegularNVMDP` and the TRPO discount-sum condition `HasTRPODiscountBound`. -/
theorem isRegularNVMDP_episodic {S A : Type*} {M : NVMDP S A}
    (hγ_nonneg : HasNonnegDiscount M) (hr : HasBoundedRewards M)
    {H : ℕ} (hH : ∀ t ≥ H, ∀ s a s', M.discount t s a s' = 0)
    {B : ℝ} (hB : 0 ≤ B) (hγ_le : ∀ t s a s', M.discount t s a s' ≤ B) :
    IsRegularNVMDP M ∧ HasTRPODiscountBound M := by
  let C : ℝ := max B 1
  have hC_ge_one : 1 ≤ C := le_max_right B 1
  have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge_one
  have hmax_le : ∀ j, maxDiscount M j ≤ C := fun j ↦
    maxDiscount_le_of_nonneg (hB.trans (le_max_left B 1))
      fun s a s' ↦ (hγ_le j s a s').trans (le_max_left B 1)
  have hmax_zero : ∀ j ≥ H, maxDiscount M j = 0 := fun j hj ↦
    le_antisymm (maxDiscount_le_of_nonneg le_rfl fun s a s' ↦ (hH j hj s a s').le)
      (maxDiscount_nonneg hγ_nonneg j)
  have hbdd : ∀ j, BddAbove (Set.range fun p : S × A × S ↦ M.discount j p.1 p.2.1 p.2.2) :=
    fun j ↦ ⟨B, fun _ ⟨p, hp⟩ ↦ hp ▸ hγ_le j p.1 p.2.1 p.2.2⟩
  have hmdp_zero : ∀ (t i : ℕ), H + 1 ≤ i → maxDiscountProd M t (t + i) = 0 := by
    intro t i hi
    rw [maxDiscountProd_def]
    refine Finset.prod_eq_zero (i := max t H)
      (Finset.mem_Ico.2 ⟨le_max_left t H, Nat.max_lt.2 ⟨by omega, by omega⟩⟩) ?_
    exact hmax_zero (max t H) (le_max_right t H)
  have hmdp_le : ∀ (t i : ℕ), i ≤ H → maxDiscountProd M t (t + i) ≤ C ^ H := by
    intro t i hi
    rw [maxDiscountProd_def]
    calc ∏ j ∈ Finset.Ico t (t + i), maxDiscount M j
      _ ≤ ∏ _ ∈ Finset.Ico t (t + i), C :=
        Finset.prod_le_prod₀ (fun j _ ↦ maxDiscount_nonneg hγ_nonneg j) (fun j _ ↦ hmax_le j)
      _ = C ^ i := by simp
      _ ≤ C ^ H := pow_le_pow_right₀ hC_ge_one hi
  refine ⟨⟨hγ_nonneg, hr, ?_, ?_⟩, ?_⟩
  · refine ⟨((H : ℝ) + 1) * C ^ H, mul_pos (by positivity) (pow_pos hC_pos H), fun traj t ↦ ?_⟩
    have hsupp : ∀ i ∉ Finset.range (H + 1), discountProd M traj t (t + i) = 0 := fun i hi ↦
      le_antisymm
        ((discountProd_le_maxDiscountProd hγ_nonneg hbdd traj t (t + i)).trans
          (hmdp_zero t i (by simp only [Finset.mem_range, not_lt] at hi; omega)).le)
        (discountProd_nonneg hγ_nonneg traj t (t + i))
    refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
    rw [tsum_eq_sum hsupp]
    calc ∑ i ∈ Finset.range (H + 1), discountProd M traj t (t + i)
      _ ≤ ∑ _ ∈ Finset.range (H + 1), C ^ H :=
        Finset.sum_le_sum fun i hi ↦
          (discountProd_le_maxDiscountProd hγ_nonneg hbdd traj t (t + i)).trans
            (hmdp_le t i (by simp only [Finset.mem_range] at hi; omega))
      _ = ((H : ℝ) + 1) * C ^ H := by simp [Nat.cast_add]
  · intro t
    refine tendsto_atTop_of_eventually_const (i₀ := t + H + 1) fun m hm ↦ ?_
    have hmt : t + (m - t) = m := by omega
    rw [← hmt]
    exact hmdp_zero t (m - t) (by omega)
  · rw [hasTRPODiscountBound_iff]
    refine ⟨((H : ℝ) + 1) * (H : ℝ) * C ^ H + 1, by positivity, fun t ↦ ?_⟩
    have hsupp : ∀ i ∉ Finset.range (H + 1), (i : ℝ) * maxDiscountProd M t (t + i) = 0 := by
      intro i hi
      rw [hmdp_zero t i (by simp only [Finset.mem_range, not_lt] at hi; omega), mul_zero]
    refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
    rw [tsum_eq_sum hsupp]
    calc ∑ i ∈ Finset.range (H + 1), (i : ℝ) * maxDiscountProd M t (t + i)
      _ ≤ ∑ _ ∈ Finset.range (H + 1), (H : ℝ) * C ^ H := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hiH : i ≤ H := by simp only [Finset.mem_range] at hi; omega
        exact mul_le_mul (Nat.cast_le.2 hiH) (hmdp_le t i hiH)
          (maxDiscountProd_nonneg hγ_nonneg t (t + i)) (by positivity)
      _ = ((H : ℝ) + 1) * (H : ℝ) * C ^ H := by simp [Nat.cast_add, mul_assoc]
      _ < ((H : ℝ) + 1) * (H : ℝ) * C ^ H + 1 := lt_add_one _

/-- On finite state and action spaces, any episodic NVMDP with nonnegative discount rates vanishing
from time `H` onward and bounded rewards automatically satisfies `IsRegularNVMDP` and
`HasTRPODiscountBound` without an explicit global upper bound on the discount rate. -/
theorem isRegularNVMDP_episodic_of_finite {S A : Type*} [Finite S] [Finite A] {M : NVMDP S A}
    (hγ_nonneg : HasNonnegDiscount M) (hr : HasBoundedRewards M)
    {H : ℕ} (hH : ∀ t ≥ H, ∀ s a s', M.discount t s a s' = 0) :
    IsRegularNVMDP M ∧ HasTRPODiscountBound M := by
  classical
  let : Fintype S := Fintype.ofFinite S
  let : Fintype A := Fintype.ofFinite A
  let B : ℝ := ∑ t ∈ Finset.range H, ∑ s : S, ∑ a : A, ∑ s' : S, M.discount t s a s'
  have hB : 0 ≤ B := Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun s _ ↦
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun s' _ ↦ hγ_nonneg t s a s'
  refine isRegularNVMDP_episodic hγ_nonneg hr hH hB fun t s a s' ↦ ?_
  by_cases ht : t < H
  · refine (Finset.single_le_sum (fun s' _ ↦ hγ_nonneg t s a s') (Finset.mem_univ s')).trans ?_
    refine (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun s' _ ↦ hγ_nonneg t s a s')
      (Finset.mem_univ a)).trans ?_
    refine (Finset.single_le_sum (fun s _ ↦ Finset.sum_nonneg fun a _ ↦
      Finset.sum_nonneg fun s' _ ↦ hγ_nonneg t s a s') (Finset.mem_univ s)).trans ?_
    exact Finset.single_le_sum (fun t _ ↦ Finset.sum_nonneg fun s _ ↦
      Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun s' _ ↦ hγ_nonneg t s a s')
      (Finset.mem_range.2 ht)
  · rw [hH t (not_lt.1 ht) s a s']
    exact hB

private theorem isRegularNVMDP_trickyGridworld_truncated
    (γ : ℕ → GridState → GridAction → GridState → ℝ)
    (hγ_bounds : ∀ t s a s', 0 ≤ γ t s a s' ∧ γ t s a s' ≤ 1.05) :
    IsRegularNVMDP (trickyGridworld (truncateDiscount gridEpisodeHorizon γ)) ∧
      HasTRPODiscountBound (trickyGridworld (truncateDiscount gridEpisodeHorizon γ)) :=
  isRegularNVMDP_episodic
    (fun t s a s' ↦ by
      rw [trickyGridworld_discount, truncateDiscount_apply]
      split_ifs
      · exact (hγ_bounds t s a s').1
      · exact le_rfl)
    ⟨10, by norm_num, fun _ s _ _ ↦ by
      rw [trickyGridworld_reward]; split_ifs <;> norm_num [gridMeanReward]⟩
    (H := gridEpisodeHorizon)
    (fun t ht s a s' ↦ by
      rw [trickyGridworld_discount, truncateDiscount_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by simp only [gridEpisodeHorizon] at h; omega))
    (B := 1.05) (by norm_num)
    (fun t s a s' ↦ by
      rw [trickyGridworld_discount, truncateDiscount_apply]
      split_ifs
      · exact (hγ_bounds t s a s').2
      · norm_num)

/-- Horizon-200 `trickyGridworld dr0EpisodicDiscount` satisfies `IsRegularNVMDP` and
`HasTRPODiscountBound`. -/
theorem trickyGridworld_episodic_dr0 :
    IsRegularNVMDP (trickyGridworld dr0EpisodicDiscount) ∧
      HasTRPODiscountBound (trickyGridworld dr0EpisodicDiscount) :=
  isRegularNVMDP_trickyGridworld_truncated dr0Discount fun _ _ _ _ ↦ by norm_num

/-- Horizon-200 `trickyGridworld dr1EpisodicDiscount` satisfies `IsRegularNVMDP` and
`HasTRPODiscountBound`. -/
theorem trickyGridworld_episodic_dr1 :
    IsRegularNVMDP (trickyGridworld dr1EpisodicDiscount) ∧
      HasTRPODiscountBound (trickyGridworld dr1EpisodicDiscount) :=
  isRegularNVMDP_trickyGridworld_truncated dr1Discount fun _ _ _ s' ↦ by
    rw [dr1Discount_apply]; split_ifs <;> norm_num

/-- Horizon-200 `trickyGridworld dr2EpisodicDiscount` satisfies `IsRegularNVMDP` and
`HasTRPODiscountBound`. -/
theorem trickyGridworld_episodic_dr2 :
    IsRegularNVMDP (trickyGridworld dr2EpisodicDiscount) ∧
      HasTRPODiscountBound (trickyGridworld dr2EpisodicDiscount) :=
  isRegularNVMDP_trickyGridworld_truncated dr2Discount fun t _ _ s' ↦ by
    rw [dr2Discount_apply]; split_ifs <;> norm_num

/-- Horizon-200 `trickyGridworld dr3EpisodicDiscount` satisfies `IsRegularNVMDP` and
`HasTRPODiscountBound`. -/
theorem trickyGridworld_episodic_dr3 :
    IsRegularNVMDP (trickyGridworld dr3EpisodicDiscount) ∧
      HasTRPODiscountBound (trickyGridworld dr3EpisodicDiscount) :=
  isRegularNVMDP_trickyGridworld_truncated dr3Discount fun t _ _ s' ↦ by
    rw [dr3Discount_apply]; split_ifs <;> norm_num

end Regularity

/-! ### Optimal 12-step trajectories from Figure 3 and discounted return comparisons -/

section OptimalTrajectories

/-- Deterministic state rollout under `trickyNextState` starting from `s₀` with action sequence
`acts`. -/
def trickyRolloutState (s₀ : GridState) (acts : ℕ → GridAction) : ℕ → GridState
  | 0 => s₀
  | t + 1 => trickyNextState t (trickyRolloutState s₀ acts t) (acts t)

/-- Infinite state-action trajectory generated by `acts` from `s₀` under `trickyNextState`. -/
def trickyRolloutTraj (s₀ : GridState) (acts : ℕ → GridAction) (t : ℕ) : GridState × GridAction :=
  (trickyRolloutState s₀ acts t, acts t)

/-- A trajectory `traj : ℕ → GridState × GridAction` is wind-valid if every step satisfies
$s_{t+1} = \mathrm{trickyNextState}(t, s_t, a_t)$. -/
def IsWindValidTrajectory (traj : ℕ → GridState × GridAction) : Prop :=
  ∀ t : ℕ, (traj (t + 1)).1 = trickyNextState t (traj t).1 (traj t).2

/-- Every rollout `trickyRolloutTraj s₀ acts` is wind-valid. -/
theorem isWindValidTrajectory_trickyRolloutTraj (s₀ : GridState) (acts : ℕ → GridAction) :
    IsWindValidTrajectory (trickyRolloutTraj s₀ acts) := fun _ ↦ rfl

/-- Finite $N$-step discounted return $\sum_{i=0}^{N-1} \Gamma^\tau_{t, t+i}
r_{t+i}(s_{t+i}, a_{t+i}, s_{t+i+1})$ along `traj`. -/
def finiteDiscountedReturn {S A : Type*} (M : NVMDP S A) (traj : ℕ → S × A)
    (t N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, discountProd M traj t (t + i) *
    M.reward (t + i) (traj (t + i)).1 (traj (t + i)).2 (traj (t + i + 1)).1

/-- Definitional unfolding of `finiteDiscountedReturn`. -/
theorem finiteDiscountedReturn_def {S A : Type*} (M : NVMDP S A) (traj : ℕ → S × A)
    (t N : ℕ) :
    finiteDiscountedReturn M traj t N =
      ∑ i ∈ Finset.range N, discountProd M traj t (t + i) *
        M.reward (t + i) (traj (t + i)).1 (traj (t + i)).2 (traj (t + i + 1)).1 := rfl

/-- Action sequence for the optimal green trajectory under `dr-0` (Figure 3):
stay at `(1, 1)` at `t = 0, 1`, move right along row `1` to `(6, 1)` at `t = 2..6`, move up
to `(6, 3)` at `t = 7, 8`, stay at `(6, 3)` at `t = 9`, move right at `t = 10, 11` to `(8, 3)`,
and remain at `(8, 3)` via `.up` for `t ≥ 12`. -/
def greenActions (t : ℕ) : GridAction :=
  match t with
  | 0 | 1 => .down
  | 2 | 3 | 4 | 5 | 6 => .right
  | 7 | 8 | 9 => .up
  | 10 | 11 => .right
  | _ => .up

/-- Action sequence for the optimal blue trajectory under `dr-1` and `dr-2` (Figure 3):
move up to `(1, 2)`, right to `(3, 2)`, up to `(3, 3)`, right to `(6, 3)` at `t = 0..6`, stay at
`(6, 3)` at `t = 7, 8, 9`, move right at `t = 10, 11` to `(8, 3)`, and remain at `(8, 3)` via
`.up` for `t ≥ 12`. -/
def blueActions (t : ℕ) : GridAction :=
  match t with
  | 0 => .up
  | 1 | 2 => .right
  | 3 => .up
  | 4 | 5 | 6 => .right
  | 7 | 8 | 9 => .up
  | 10 | 11 => .right
  | _ => .up

/-- Infinite state-action trajectory corresponding to the green path in Figure 3. -/
def greenTraj : ℕ → GridState × GridAction :=
  trickyRolloutTraj startState greenActions

/-- Infinite state-action trajectory corresponding to the blue path in Figure 3. -/
def blueTraj : ℕ → GridState × GridAction :=
  trickyRolloutTraj startState blueActions

/-- `greenTraj` is wind-valid at every timestep. -/
theorem isWindValidTrajectory_greenTraj : IsWindValidTrajectory greenTraj :=
  isWindValidTrajectory_trickyRolloutTraj startState greenActions

/-- `blueTraj` is wind-valid at every timestep. -/
theorem isWindValidTrajectory_blueTraj : IsWindValidTrajectory blueTraj :=
  isWindValidTrajectory_trickyRolloutTraj startState blueActions

/-- `greenTraj` starts at `startState` (`(0, 0)` / 1-indexed `(1, 1)`). -/
@[simp] theorem greenTraj_zero_state : (greenTraj 0).1 = startState := rfl

/-- `blueTraj` starts at `startState` (`(0, 0)` / 1-indexed `(1, 1)`). -/
@[simp] theorem blueTraj_zero_state : (blueTraj 0).1 = startState := rfl

/-- `greenTraj` reaches `targetState` (`(7, 2)` / 1-indexed `(8, 3)`) at `t = 12`. -/
theorem greenTraj_twelve_state : (greenTraj 12).1 = targetState := by decide

/-- `blueTraj` reaches `targetState` (`(7, 2)` / 1-indexed `(8, 3)`) at `t = 12`. -/
theorem blueTraj_twelve_state : (blueTraj 12).1 = targetState := by decide

/-- `greenTraj` remains at `targetState` for all `t ≥ 12`. -/
theorem greenTraj_state_of_ge_twelve {t : ℕ} (ht : 12 ≤ t) : (greenTraj t).1 = targetState := by
  induction t, ht using Nat.le_induction with
  | base => exact greenTraj_twelve_state
  | succ k hk ih =>
    have hact : greenActions k = .up := by simp only [greenActions]; split <;> first | omega | rfl
    change trickyNextState k (greenTraj k).1 (greenActions k) = targetState
    rw [ih, hact, trickyNextState_targetState_up]

/-- `blueTraj` remains at `targetState` for all `t ≥ 12`. -/
theorem blueTraj_state_of_ge_twelve {t : ℕ} (ht : 12 ≤ t) : (blueTraj t).1 = targetState := by
  induction t, ht using Nat.le_induction with
  | base => exact blueTraj_twelve_state
  | succ k hk ih =>
    have hact : blueActions k = .up := by simp only [blueActions]; split <;> first | omega | rfl
    change trickyNextState k (blueTraj k).1 (blueActions k) = targetState
    rw [ih, hact, trickyNextState_targetState_up]

/-- `greenTraj` visits cell `(3, 1)` (`(2, 0)` in 0-indexed coordinates) at `t = 4`. -/
theorem greenTraj_four_state : (greenTraj 4).1 = (2, 0) := by decide

/-- `blueTraj` never enters either avoided cell `(3, 1)` or `(4, 2)` at any timestep `t`. -/
theorem blueTraj_not_avoided (t : ℕ) : ¬ isAvoidedGridCell (blueTraj t).1 := by
  rcases lt_or_ge t 12 with ht | ht
  · have hfin : ∀ k ∈ Finset.range 12, ¬ isAvoidedGridCell (blueTraj k).1 := by decide
    exact hfin t (Finset.mem_range.2 ht)
  · rw [blueTraj_state_of_ge_twelve ht]
    decide

private theorem greenTraj_not_avoided_of_ne_four {t : ℕ} (ht : t ≠ 4) :
    ¬ isAvoidedGridCell (greenTraj t).1 := by
  rcases lt_or_ge t 12 with hlt | hge
  · have hfin : ∀ k ∈ Finset.range 12, k ≠ 4 → ¬ isAvoidedGridCell (greenTraj k).1 := by decide
    exact hfin t (Finset.mem_range.2 hlt) ht
  · rw [greenTraj_state_of_ge_twelve hge]
    decide

private theorem discountProd_blue_of_avoided_only
    {γ : ℕ → GridState → GridAction → GridState → ℝ}
    (hγ : ∀ t s a s', ¬ isAvoidedGridCell s' → γ t s a s' = 0.999) (i : ℕ) :
    discountProd (trickyGridworld γ) blueTraj 0 i = (0.999 : ℝ) ^ i := by
  rw [discountProd_def]
  calc ∏ j ∈ Finset.Ico 0 i, (trickyGridworld γ).discount j
        (blueTraj j).1 (blueTraj j).2 (blueTraj (j + 1)).1
    _ = ∏ _ ∈ Finset.Ico 0 i, (0.999 : ℝ) :=
      Finset.prod_congr rfl fun j _ ↦ hγ j _ _ _ (blueTraj_not_avoided (j + 1))
    _ = (0.999 : ℝ) ^ i := by simp

private theorem discountProd_green_of_avoided_only
    {γ : ℕ → GridState → GridAction → GridState → ℝ} {c : ℝ}
    (h_other : ∀ t s a s', ¬ isAvoidedGridCell s' → γ t s a s' = 0.999)
    (h_four : γ 3 (greenTraj 3).1 (greenTraj 3).2 (greenTraj 4).1 = c) (i : ℕ) :
    discountProd (trickyGridworld γ) greenTraj 0 i =
      if i < 4 then (0.999 : ℝ) ^ i else (0.999 : ℝ) ^ (i - 1) * c := by
  induction i with
  | zero => simp
  | succ m ih =>
    rw [discountProd_succ_right _ _ (Nat.zero_le m), ih]
    rcases lt_trichotomy m 3 with hm3 | rfl | hm3
    · have hdisc : (trickyGridworld γ).discount m
          (greenTraj m).1 (greenTraj m).2 (greenTraj (m + 1)).1 = 0.999 :=
        h_other m _ _ _ (greenTraj_not_avoided_of_ne_four (by omega))
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h (by omega)),
        ite_eq_left_iff.mpr (fun h ↦ absurd h (by omega)), hdisc, pow_succ]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h (by omega)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), trickyGridworld_discount, h_four]
    · have hdisc : (trickyGridworld γ).discount m
          (greenTraj m).1 (greenTraj m).2 (greenTraj (m + 1)).1 = 0.999 :=
        h_other m _ _ _ (greenTraj_not_avoided_of_ne_four (by omega))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), hdisc]
      have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [hsub, pow_succ]
      ring

/-- `greenTraj` has not yet reached `targetState` at any step `t < 12`. -/
theorem greenTraj_ne_target_of_lt_twelve {t : ℕ} (ht : t < 12) :
    (greenTraj t).1 ≠ targetState := by
  have hfin : ∀ k ∈ Finset.range 12, (greenTraj k).1 ≠ targetState := by decide
  exact hfin t (Finset.mem_range.2 ht)

/-- `blueTraj` has not yet reached `targetState` at any step `t < 12`. -/
theorem blueTraj_ne_target_of_lt_twelve {t : ℕ} (ht : t < 12) :
    (blueTraj t).1 ≠ targetState := by
  have hfin : ∀ k ∈ Finset.range 12, (blueTraj k).1 ≠ targetState := by decide
  exact hfin t (Finset.mem_range.2 ht)

/-- Under any discount schedule `γ`, the infinite-horizon `discountedReturn` of `greenTraj` equals
its exact 12-step `finiteDiscountedReturn` because `targetState` is absorbing with zero reward. -/
theorem discountedReturn_green_eq_finite (γ : ℕ → GridState → GridAction → GridState → ℝ) :
    discountedReturn (trickyGridworld γ) greenTraj 0 =
      finiteDiscountedReturn (trickyGridworld γ) greenTraj 0 12 := by
  rw [discountedReturn_def, finiteDiscountedReturn_def]
  refine tsum_eq_sum fun i hi ↦ ?_
  have hi12 : 12 ≤ i := by simp only [Finset.mem_range, not_lt] at hi; omega
  simp [trickyGridworld_reward, greenTraj_state_of_ge_twelve hi12]

/-- Under any discount schedule `γ`, the infinite-horizon `discountedReturn` of `blueTraj` equals
its exact 12-step `finiteDiscountedReturn` because `targetState` is absorbing with zero reward. -/
theorem discountedReturn_blue_eq_finite (γ : ℕ → GridState → GridAction → GridState → ℝ) :
    discountedReturn (trickyGridworld γ) blueTraj 0 =
      finiteDiscountedReturn (trickyGridworld γ) blueTraj 0 12 := by
  rw [discountedReturn_def, finiteDiscountedReturn_def]
  refine tsum_eq_sum fun i hi ↦ ?_
  have hi12 : 12 ≤ i := by simp only [Finset.mem_range, not_lt] at hi; omega
  simp [trickyGridworld_reward, blueTraj_state_of_ge_twelve hi12]

private theorem finiteDiscountedReturn_truncated_twelve
    (γ : ℕ → GridState → GridAction → GridState → ℝ) (traj : ℕ → GridState × GridAction) :
    finiteDiscountedReturn (trickyGridworld (truncateDiscount gridEpisodeHorizon γ)) traj 0 12 =
      finiteDiscountedReturn (trickyGridworld γ) traj 0 12 := by
  rw [finiteDiscountedReturn_def, finiteDiscountedReturn_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi12 : i < 12 := Finset.mem_range.1 hi
  simp only [Nat.zero_add, trickyGridworld_reward]
  congr 1
  rw [discountProd_def, discountProd_def]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjH : j + 1 < gridEpisodeHorizon := by
    simp only [Finset.mem_Ico, gridEpisodeHorizon] at hj ⊢; omega
  simp [hjH]

/-- Under any horizon-200 episodic discount schedule `truncateDiscount gridEpisodeHorizon γ`,
the infinite-horizon `discountedReturn` of `greenTraj` equals its exact 12-step
`finiteDiscountedReturn` under `γ`. -/
theorem discountedReturn_green_episodic_eq_finite
    (γ : ℕ → GridState → GridAction → GridState → ℝ) :
    discountedReturn (trickyGridworld (truncateDiscount gridEpisodeHorizon γ)) greenTraj 0 =
      finiteDiscountedReturn (trickyGridworld γ) greenTraj 0 12 := by
  rw [discountedReturn_green_eq_finite, finiteDiscountedReturn_truncated_twelve]

/-- Under any horizon-200 episodic discount schedule `truncateDiscount gridEpisodeHorizon γ`,
the infinite-horizon `discountedReturn` of `blueTraj` equals its exact 12-step
`finiteDiscountedReturn` under `γ`. -/
theorem discountedReturn_blue_episodic_eq_finite
    (γ : ℕ → GridState → GridAction → GridState → ℝ) :
    discountedReturn (trickyGridworld (truncateDiscount gridEpisodeHorizon γ)) blueTraj 0 =
      finiteDiscountedReturn (trickyGridworld γ) blueTraj 0 12 := by
  rw [discountedReturn_blue_eq_finite, finiteDiscountedReturn_truncated_twelve]

private theorem finiteDiscountedReturn_green_lt_blue_of_disc
    {γ : ℕ → GridState → GridAction → GridState → ℝ} {c : ℝ} (hc : 0.999 < c)
    (h_other : ∀ t s a s', ¬ isAvoidedGridCell s' → γ t s a s' = 0.999)
    (h_four : γ 3 (greenTraj 3).1 (greenTraj 3).2 (greenTraj 4).1 = c)
    {N : ℕ} (hN : 5 ≤ N) :
    finiteDiscountedReturn (trickyGridworld γ) greenTraj 0 N <
      finiteDiscountedReturn (trickyGridworld γ) blueTraj 0 N := by
  simp only [finiteDiscountedReturn_def, Nat.zero_add, trickyGridworld_reward, gridMeanReward]
  refine Finset.sum_lt_sum ?_ ⟨4, Finset.mem_range.2 (by omega), ?_⟩
  · intro i _
    rcases lt_or_ge i 12 with hi12 | hi12
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (greenTraj_ne_target_of_lt_twelve hi12)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (blueTraj_ne_target_of_lt_twelve hi12)),
        discountProd_green_of_avoided_only h_other h_four,
        discountProd_blue_of_avoided_only h_other]
      split_ifs with h4
      · exact le_rfl
      · have hpow : (0.999 : ℝ) ^ i = (0.999 : ℝ) ^ (i - 1) * 0.999 := by
          conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ i by omega), pow_succ]
        rw [hpow]
        have hpos : 0 ≤ (0.999 : ℝ) ^ (i - 1) := by positivity
        nlinarith
    · rw [greenTraj_state_of_ge_twelve hi12, blueTraj_state_of_ge_twelve hi12]
      simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (greenTraj_ne_target_of_lt_twelve (by omega))),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (blueTraj_ne_target_of_lt_twelve (by omega))),
      discountProd_green_of_avoided_only h_other h_four,
      discountProd_blue_of_avoided_only h_other]
    simp only [Nat.not_lt_of_ge (show 4 ≤ 4 by omega), ↓reduceIte]
    nlinarith [show (0 : ℝ) < (0.999 : ℝ) ^ 3 by positivity]

private theorem discountedReturn_episodic_eq_finite (γ : ℕ → GridState → GridAction → GridState → ℝ)
    (traj : ℕ → GridState × GridAction) :
    discountedReturn (trickyGridworld (truncateDiscount gridEpisodeHorizon γ)) traj 0 =
      finiteDiscountedReturn (trickyGridworld γ) traj 0 gridEpisodeHorizon := by
  rw [discountedReturn_def, finiteDiscountedReturn_def]
  have hsupp : ∀ i ∉ Finset.range gridEpisodeHorizon,
      discountProd (trickyGridworld (truncateDiscount gridEpisodeHorizon γ)) traj 0 (0 + i) *
        (trickyGridworld (truncateDiscount gridEpisodeHorizon γ)).reward (0 + i)
          (traj (0 + i)).1 (traj (0 + i)).2 (traj (0 + i + 1)).1 = 0 := by
    intro i hi
    have hiH : gridEpisodeHorizon ≤ i := by simp only [Finset.mem_range, not_lt] at hi; omega
    have hprod : discountProd (trickyGridworld (truncateDiscount gridEpisodeHorizon γ)) traj 0
        (0 + i) = 0 := by
      rw [discountProd_def]
      refine Finset.prod_eq_zero (i := gridEpisodeHorizon - 1)
        (Finset.mem_Ico.2 ⟨Nat.zero_le _, by simp [gridEpisodeHorizon] at hiH ⊢; omega⟩) ?_
      simp [gridEpisodeHorizon]
    rw [hprod, zero_mul]
  rw [tsum_eq_sum hsupp]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiH : i < gridEpisodeHorizon := Finset.mem_range.1 hi
  simp only [Nat.zero_add, trickyGridworld_reward]
  congr 1
  rw [discountProd_def, discountProd_def]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjH : j + 1 < gridEpisodeHorizon := by simp only [Finset.mem_Ico] at hj; omega
  simp [hjH]

private theorem discountedReturn_green_lt_blue_episodic_of_disc
    {γ : ℕ → GridState → GridAction → GridState → ℝ} {c : ℝ} (hc : 0.999 < c)
    (h_other : ∀ t s a s', ¬ isAvoidedGridCell s' → γ t s a s' = 0.999)
    (h_four : γ 3 (greenTraj 3).1 (greenTraj 3).2 (greenTraj 4).1 = c) :
    discountedReturn (trickyGridworld (truncateDiscount gridEpisodeHorizon γ)) greenTraj 0 <
      discountedReturn (trickyGridworld (truncateDiscount gridEpisodeHorizon γ)) blueTraj 0 := by
  rw [discountedReturn_green_episodic_eq_finite, discountedReturn_blue_episodic_eq_finite]
  exact finiteDiscountedReturn_green_lt_blue_of_disc (c := c) hc h_other h_four (by omega)

private theorem dr1_not_avoided (t : ℕ) (s : GridState) (a : GridAction) (s' : GridState)
    (hs : ¬ isAvoidedGridCell s') : dr1Discount t s a s' = 0.999 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hs

private theorem dr2_not_avoided (t : ℕ) (s : GridState) (a : GridAction) (s' : GridState)
    (hs : ¬ isAvoidedGridCell s') : dr2Discount t s a s' = 0.999 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h.2 hs

private theorem dr3_not_avoided (t : ℕ) (s : GridState) (a : GridAction) (s' : GridState)
    (hs : ¬ isAvoidedGridCell s') : dr3Discount t s a s' = 0.999 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h.2 hs

private theorem dr1_at_green_four :
    dr1Discount 3 (greenTraj 3).1 (greenTraj 3).2 (greenTraj 4).1 = 1.02 :=
  ite_eq_left_iff.mpr fun h ↦ absurd (isAvoidedGridCell_iff.2 (Or.inl greenTraj_four_state)) h

private theorem dr2_at_green_four :
    dr2Discount 3 (greenTraj 3).1 (greenTraj 3).2 (greenTraj 4).1 = 1.02 :=
  ite_eq_left_iff.mpr fun h ↦ absurd
    ⟨by simp [drWindowHorizon], isAvoidedGridCell_iff.2 (Or.inl greenTraj_four_state)⟩ h

private theorem dr3_at_green_four :
    dr3Discount 3 (greenTraj 3).1 (greenTraj 3).2 (greenTraj 4).1 = 1.05 :=
  ite_eq_left_iff.mpr fun h ↦ absurd
    ⟨by simp [drWindowHorizon], isAvoidedGridCell_iff.2 (Or.inl greenTraj_four_state)⟩ h

private theorem finiteDiscountedReturn_green_dr0_eq :
    finiteDiscountedReturn (trickyGridworld dr0Discount) greenTraj 0 12 =
      ∑ i ∈ Finset.range 12, (0.999 : ℝ) ^ i * (-10) := by
  rw [finiteDiscountedReturn_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi12 : i < 12 := Finset.mem_range.1 hi
  simp only [Nat.zero_add, trickyGridworld_reward, gridMeanReward,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (greenTraj_ne_target_of_lt_twelve hi12))]
  congr 1
  simp [discountProd_def]

private theorem finiteDiscountedReturn_blue_dr0_eq :
    finiteDiscountedReturn (trickyGridworld dr0Discount) blueTraj 0 12 =
      ∑ i ∈ Finset.range 12, (0.999 : ℝ) ^ i * (-10) := by
  rw [finiteDiscountedReturn_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi12 : i < 12 := Finset.mem_range.1 hi
  simp only [Nat.zero_add, trickyGridworld_reward, gridMeanReward,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (blueTraj_ne_target_of_lt_twelve hi12))]
  congr 1
  simp [discountProd_def]

/-- Under `dr-0`, `greenTraj` and `blueTraj` achieve identical 12-step discounted returns. -/
theorem finiteDiscountedReturn_blue_eq_green_dr0 :
    finiteDiscountedReturn (trickyGridworld dr0Discount) blueTraj 0 12 =
      finiteDiscountedReturn (trickyGridworld dr0Discount) greenTraj 0 12 := by
  rw [finiteDiscountedReturn_blue_dr0_eq, finiteDiscountedReturn_green_dr0_eq]

/-- Under `dr-1`, `blueTraj` achieves a strictly higher 12-step discounted return than
`greenTraj` because `greenTraj` enters `(3, 1)` at `t = 4` where $\gamma_4 = 1.02 > 0.999$ and
all step rewards before reaching `targetState` are `-10 < 0`. -/
theorem finiteDiscountedReturn_green_lt_blue_dr1 :
    finiteDiscountedReturn (trickyGridworld dr1Discount) greenTraj 0 12 <
      finiteDiscountedReturn (trickyGridworld dr1Discount) blueTraj 0 12 :=
  finiteDiscountedReturn_green_lt_blue_of_disc (c := 1.02) (by norm_num)
    dr1_not_avoided dr1_at_green_four (by omega)

/-- Under `dr-2`, `blueTraj` achieves a strictly higher 12-step discounted return than
`greenTraj`. -/
theorem finiteDiscountedReturn_green_lt_blue_dr2 :
    finiteDiscountedReturn (trickyGridworld dr2Discount) greenTraj 0 12 <
      finiteDiscountedReturn (trickyGridworld dr2Discount) blueTraj 0 12 :=
  finiteDiscountedReturn_green_lt_blue_of_disc (c := 1.02) (by norm_num)
    dr2_not_avoided dr2_at_green_four (by omega)

/-- Under `dr-3`, `blueTraj` achieves a strictly higher 12-step discounted return than
`greenTraj`. -/
theorem finiteDiscountedReturn_green_lt_blue_dr3 :
    finiteDiscountedReturn (trickyGridworld dr3Discount) greenTraj 0 12 <
      finiteDiscountedReturn (trickyGridworld dr3Discount) blueTraj 0 12 :=
  finiteDiscountedReturn_green_lt_blue_of_disc (c := 1.05) (by norm_num)
    dr3_not_avoided dr3_at_green_four (by omega)

/-- On the horizon-200 episodic `dr-0` Tricky Gridworld, `greenTraj` and `blueTraj` achieve
identical infinite-horizon `discountedReturn`. -/
theorem discountedReturn_blue_eq_green_episodic_dr0 :
    discountedReturn (trickyGridworld dr0EpisodicDiscount) blueTraj 0 =
      discountedReturn (trickyGridworld dr0EpisodicDiscount) greenTraj 0 := by
  rw [discountedReturn_blue_episodic_eq_finite, discountedReturn_green_episodic_eq_finite,
    finiteDiscountedReturn_blue_eq_green_dr0]

/-- Symmetric form: on episodic `dr-0` Tricky Gridworld, `greenTraj` and `blueTraj` achieve
identical `discountedReturn`. -/
theorem discountedReturn_green_eq_blue_episodic_dr0 :
    discountedReturn (trickyGridworld dr0EpisodicDiscount) greenTraj 0 =
      discountedReturn (trickyGridworld dr0EpisodicDiscount) blueTraj 0 :=
  discountedReturn_blue_eq_green_episodic_dr0.symm

/-- Exact numerical return bounds for `greenTraj` under episodic `dr-0`:
$-120 < G_0(\text{greenTraj}) < -119$ (matching the paper's `return ≈ -119` for optimal 12-step
trajectories). -/
theorem discountedReturn_green_episodic_dr0_bounds :
    -120 < discountedReturn (trickyGridworld dr0EpisodicDiscount) greenTraj 0 ∧
      discountedReturn (trickyGridworld dr0EpisodicDiscount) greenTraj 0 < -119 := by
  rw [discountedReturn_green_episodic_eq_finite, finiteDiscountedReturn_green_dr0_eq,
    ← Finset.sum_mul, geom_sum_eq (by norm_num : (0.999 : ℝ) ≠ 1)]
  constructor <;> norm_num

/-- On the horizon-200 episodic `dr-1` Tricky Gridworld, `blueTraj` achieves a strictly higher
infinite-horizon `discountedReturn` than `greenTraj`. -/
theorem discountedReturn_green_lt_blue_episodic_dr1 :
    discountedReturn (trickyGridworld dr1EpisodicDiscount) greenTraj 0 <
      discountedReturn (trickyGridworld dr1EpisodicDiscount) blueTraj 0 :=
  discountedReturn_green_lt_blue_episodic_of_disc (c := 1.02) (by norm_num)
    dr1_not_avoided dr1_at_green_four

/-- On the horizon-200 episodic `dr-2` Tricky Gridworld, `blueTraj` achieves a strictly higher
infinite-horizon `discountedReturn` than `greenTraj`. -/
theorem discountedReturn_green_lt_blue_episodic_dr2 :
    discountedReturn (trickyGridworld dr2EpisodicDiscount) greenTraj 0 <
      discountedReturn (trickyGridworld dr2EpisodicDiscount) blueTraj 0 :=
  discountedReturn_green_lt_blue_episodic_of_disc (c := 1.02) (by norm_num)
    dr2_not_avoided dr2_at_green_four

/-- On the horizon-200 episodic `dr-3` Tricky Gridworld, `blueTraj` achieves a strictly higher
infinite-horizon `discountedReturn` than `greenTraj`. -/
theorem discountedReturn_green_lt_blue_episodic_dr3 :
    discountedReturn (trickyGridworld dr3EpisodicDiscount) greenTraj 0 <
      discountedReturn (trickyGridworld dr3EpisodicDiscount) blueTraj 0 :=
  discountedReturn_green_lt_blue_episodic_of_disc (c := 1.05) (by norm_num)
    dr3_not_avoided dr3_at_green_four

/-- Non-terminating trajectory that stays at `startState` forever by repeating `.down`. -/
def stayStartTraj : ℕ → GridState × GridAction :=
  trickyRolloutTraj startState (fun _ ↦ .down)

/-- `stayStartTraj` remains at `startState` for all `t`. -/
theorem stayStartTraj_state (t : ℕ) : (stayStartTraj t).1 = startState := by
  induction t with
  | zero => rfl
  | succ k ih =>
    change trickyNextState k (stayStartTraj k).1 .down = startState
    rw [ih]; rfl

/-- Absorption non-degeneracy in Tricky Gridworld: under `dr0EpisodicDiscount`, `blueTraj`
strictly outperforms the non-terminating trajectory `stayStartTraj`. -/
theorem discountedReturn_stayStart_lt_blue_episodic_dr0 :
    discountedReturn (trickyGridworld dr0EpisodicDiscount) stayStartTraj 0 <
      discountedReturn (trickyGridworld dr0EpisodicDiscount) blueTraj 0 := by
  rw [discountedReturn_episodic_eq_finite, discountedReturn_blue_episodic_eq_finite,
    finiteDiscountedReturn_blue_dr0_eq, finiteDiscountedReturn_def]
  have hstay : ∀ i ∈ Finset.range gridEpisodeHorizon,
      discountProd (trickyGridworld dr0Discount) stayStartTraj 0 (0 + i) *
        (trickyGridworld dr0Discount).reward (0 + i) (stayStartTraj (0 + i)).1
          (stayStartTraj (0 + i)).2 (stayStartTraj (0 + i + 1)).1 =
        (0.999 : ℝ) ^ i * (-10) := fun i _ ↦ by
    simp [trickyGridworld_reward, stayStartTraj_state, startState, targetState,
      gridMeanReward, discountProd_def]
  rw [Finset.sum_congr rfl hstay]
  have hsplit : Finset.range gridEpisodeHorizon =
      Finset.range 12 ∪ Finset.Ico 12 gridEpisodeHorizon := by
    ext i; simp [gridEpisodeHorizon]; omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.2 fun i h1 h2 ↦ by
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
  have hneg : ∑ i ∈ Finset.Ico 12 gridEpisodeHorizon, (0.999 : ℝ) ^ i * (-10) < 0 := by
    refine Finset.sum_neg (fun i _ ↦ ?_) ⟨12, Finset.mem_Ico.2 ⟨le_rfl, by decide⟩⟩
    have hpos : (0 : ℝ) < (0.999 : ℝ) ^ i := by positivity
    linarith
  linarith

private theorem sum_pmf_pure_toReal_mul {α : Type*} [Fintype α]
    (y : α) (g : α → ℝ) : ∑ x : α, (PMF.pure y x).toReal * g x = g y := by
  classical
  rw [Finset.sum_eq_single y (fun x _ hx ↦ by simp [PMF.pure_apply, hx])
    (fun h ↦ absurd (Finset.mem_univ y) h)]
  simp

private theorem stateValue_vanillaGridworld_target (π : Policy GridState GridAction) (t : ℕ) :
    stateValue vanillaGridworld π t targetState = 0 := by
  have hreg := isRegularNVMDP_vanillaGridworld
  have hstep (k : ℕ) :
      stateValue vanillaGridworld π k targetState =
        0.999 * stateValue vanillaGridworld π (k + 1) targetState := by
    rw [stateValue_eq_sum_actionValue hreg.nonnegDiscount hreg.boundedRewards
      hreg.boundedDiscountSum π k targetState]
    have hQ (a : GridAction) :
        actionValue vanillaGridworld π k targetState a =
          0.999 * stateValue vanillaGridworld π (k + 1) targetState := by
      rw [actionValue_eq_avgReward_add_sum hreg.nonnegDiscount hreg.boundedRewards
        hreg.boundedDiscountSum π k targetState a, avgReward_eq_sum]
      simp only [vanillaGridworld_transition, vanillaGridworld_reward, vanillaGridworld_discount,
        dr0Discount_apply, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add, mul_assoc]
      exact sum_pmf_pure_toReal_mul targetState
        (fun s' ↦ 0.999 * stateValue vanillaGridworld π (k + 1) s')
    simp_rw [hQ, ← Finset.sum_mul, sum_pmf_toReal_eq_one'', one_mul]
  have hiter (n : ℕ) :
      stateValue vanillaGridworld π t targetState =
        (0.999 : ℝ) ^ n * stateValue vanillaGridworld π (t + n) targetState := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [ih, hstep (t + m), pow_succ]
      have hadd : t + m + 1 = t + (m + 1) := by omega
      rw [hadd]; ring
  obtain ⟨B, _, hVbnd⟩ := hreg.exists_value_bound
  have hle (n : ℕ) : |stateValue vanillaGridworld π t targetState| ≤ (0.999 : ℝ) ^ n * B := by
    rw [hiter n, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (0.999 : ℝ) ^ n)]
    exact mul_le_mul_of_nonneg_left (hVbnd.1 π (t + n) targetState) (by positivity)
  have htend : Tendsto (fun n : ℕ ↦ (0.999 : ℝ) ^ n * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const B
  exact abs_nonpos_iff.1 (ge_of_tendsto' htend hle)

private theorem stateValue_vanillaGridworld_pure (f : GridState → GridAction) (t : ℕ)
    {s : GridState} (hs : s ≠ targetState) :
    stateValue vanillaGridworld (fun _ x ↦ PMF.pure (f x)) t s =
      -10 + 0.999 * stateValue vanillaGridworld (fun _ x ↦ PMF.pure (f x)) (t + 1)
        (gridMove s (f s)) := by
  have hreg := isRegularNVMDP_vanillaGridworld
  rw [stateValue_eq_sum_actionValue hreg.nonnegDiscount hreg.boundedRewards
    hreg.boundedDiscountSum _ t s,
    sum_pmf_pure_toReal_mul (f s) (actionValue vanillaGridworld (fun _ x ↦ PMF.pure (f x)) t s),
    actionValue_eq_avgReward_add_sum hreg.nonnegDiscount hreg.boundedRewards
      hreg.boundedDiscountSum _ t s (f s), avgReward_eq_sum]
  simp only [vanillaGridworld_transition, vanillaGridworld_reward, vanillaGridworld_discount,
    dr0Discount_apply, gridMeanReward, ite_eq_right_iff.mpr (fun h ↦ absurd h hs), mul_assoc]
  rw [sum_pmf_pure_toReal_mul (gridMove s (f s)) (fun _ ↦ (-10 : ℝ)),
    sum_pmf_pure_toReal_mul (gridMove s (f s))
      (fun s' ↦ 0.999 * stateValue vanillaGridworld (fun _ x ↦ PMF.pure (f x)) (t + 1) s')]

private theorem stateValue_vanillaGridworld_nonpos (π : Policy GridState GridAction)
    (t : ℕ) (s : GridState) : stateValue vanillaGridworld π t s ≤ 0 := by
  rw [stateValue_def]
  refine MeasureTheory.integral_nonpos fun ω ↦ ?_
  let tr : ℕ → GridState × GridAction := ω
  change discountedReturn vanillaGridworld tr t ≤ 0
  rw [discountedReturn_def]
  refine tsum_nonpos fun i ↦ mul_nonpos_of_nonneg_of_nonpos
    (discountProd_nonneg isRegularNVMDP_vanillaGridworld.nonnegDiscount tr t (t + i)) ?_
  rw [vanillaGridworld_reward]; split_ifs <;> norm_num [gridMeanReward]

/-- Absorption non-degeneracy in `vanillaGridworld`: a policy that reaches `targetState` strictly
outperforms a policy that stays at `startState`. -/
theorem exists_vanillaGridworld_reach_gt_stay :
    ∃ π_reach π_stay : Policy GridState GridAction,
      stateValue vanillaGridworld π_stay 0 startState <
        stateValue vanillaGridworld π_reach 0 startState := by
  let fReach : GridState → GridAction := fun s ↦ if s.1.1 < 7 then .right else .up
  let fStay : GridState → GridAction := fun _ ↦ .down
  let π_reach : Policy GridState GridAction := fun _ s ↦ PMF.pure (fReach s)
  let π_stay : Policy GridState GridAction := fun _ s ↦ PMF.pure (fStay s)
  refine ⟨π_reach, π_stay, ?_⟩
  have hR0 := stateValue_vanillaGridworld_pure fReach 0 (s := (0, 0)) (by decide)
  have hR1 := stateValue_vanillaGridworld_pure fReach 1 (s := (1, 0)) (by decide)
  have hR2 := stateValue_vanillaGridworld_pure fReach 2 (s := (2, 0)) (by decide)
  have hR3 := stateValue_vanillaGridworld_pure fReach 3 (s := (3, 0)) (by decide)
  have hR4 := stateValue_vanillaGridworld_pure fReach 4 (s := (4, 0)) (by decide)
  have hR5 := stateValue_vanillaGridworld_pure fReach 5 (s := (5, 0)) (by decide)
  have hR6 := stateValue_vanillaGridworld_pure fReach 6 (s := (6, 0)) (by decide)
  have hR7 := stateValue_vanillaGridworld_pure fReach 7 (s := (7, 0)) (by decide)
  have hR8 := stateValue_vanillaGridworld_pure fReach 8 (s := (7, 1)) (by decide)
  have hR9 := stateValue_vanillaGridworld_target π_reach 9
  have hS (k : ℕ) :
      stateValue vanillaGridworld π_stay k startState =
        -10 + 0.999 * stateValue vanillaGridworld π_stay (k + 1) startState := by
    simpa [π_stay, fStay, startState] using
      stateValue_vanillaGridworld_pure fStay k (s := startState) (by decide)
  have hS10 : stateValue vanillaGridworld π_stay 10 startState ≤ 0 :=
    stateValue_vanillaGridworld_nonpos π_stay 10 startState
  have hR_val : -90 < stateValue vanillaGridworld π_reach 0 startState := by
    change -90 < stateValue vanillaGridworld π_reach 0 (0, 0)
    have hstep : ∀ (x : GridState), gridMove x (fReach x) = gridMove x (fReach x) := fun _ ↦ rfl
    simp only [fReach, gridMove, targetState] at hR0 hR1 hR2 hR3 hR4 hR5 hR6 hR7 hR8 hR9
    norm_num at hR0 hR1 hR2 hR3 hR4 hR5 hR6 hR7 hR8
    linarith
  have hS_val : stateValue vanillaGridworld π_stay 0 startState < -95 := by
    have h0 := hS 0; have h1 := hS 1; have h2 := hS 2; have h3 := hS 3; have h4 := hS 4
    have h5 := hS 5; have h6 := hS 6; have h7 := hS 7; have h8 := hS 8; have h9 := hS 9
    linarith
  linarith

end OptimalTrajectories

end Papers.arxiv_2511_17598
