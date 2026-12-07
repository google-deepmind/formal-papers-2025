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

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Papers.arxiv_2511_17598.ValueFunctions

/-!
# Matrix Representations for Non-stationary and Varying-discounting MDPs

This module formalizes Section 2.2 of Zhizuo Chen and Theodore T.
Allen, *Non-stationary and Varying-discounting Markov Decision Processes for Reinforcement Learning*
(`arXiv:2511.17598v2`), in Lean with standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Value, advantage, and immediate-reward vectors**: `stateValueVec` ($\bm{V}^\pi_t$),
   `actionValueVec` ($\bm{Q}^\pi_t$), `advantageVec` ($\bm{A}^\pi_t$), and `avgRewardVec`
   ($\bm{r}_t$).
2. **Transition, policy, discount, and lifting matrices**: `transitionMat` ($\bm{P}_t$),
   `policyMat` ($\bm{\Pi}^\pi_t$), `discountWeightMat`
   ($\bm{W}_{t+1}$), `stateDiscountMat` ($\bm{J}_{t+1} = \bm{W}_{t+1} \odot \bm{P}_t$),
   `stateStepMat` ($\bm{L}^\pi_{t+1} = \bm{\Pi}^\pi_t \bm{J}_{t+1}$), `stateActionDiscountMat`
   ($\bm{M}_{t+1}$), `stateActionTransMat`
   ($\bm{P}^\pi_t = \bm{P}_t \bm{\Pi}^\pi_{t+1}$), `actionStepMat`
   ($\bm{K}^\pi_{t+1} = \bm{M}_{t+1} \odot \bm{P}^\pi_t$), `stateLiftMat`
   ($\bm{U}$), and ordered matrix product chains `stateStepProd` and
   `actionStepProd`.
3. **Matrix Bellman equations, unrolled series, and algebraic relations**:
   * `stateValueVec_eq_policyMat_mul`:
     $\bm{V}^\pi_t = \bm{\Pi}^\pi_t \bm{Q}^\pi_t$.
   * `actionValueVec_eq_add_stateDiscountMat_mul`:
     $\bm{Q}^\pi_t = \bm{r}_t + \bm{J}_{t+1} \bm{V}^\pi_{t+1}$.
   * `stateValueVec_selfiter`, `stateValueVec_eq_sum_range_add`, and
     `tendsto_stateValueVec_partial_sum`.
   * `actionValueVec_selfiter`, `actionValueVec_eq_sum_range_add`, and
     `tendsto_actionValueVec_partial_sum`.
   * `stateDiscountMat_mul_policyMat`:
     $\bm{J}_{t+1} \bm{\Pi}^\pi_{t+1} = \bm{K}^\pi_{t+1}$.
   * `advantageVec_eq_sub_stateLiftMat_mul`,
     `policyMat_mul_stateLiftMat`, and
     `policyMat_mulVec_advantageVec`.
4. **Sup-norm contraction and row-sum bounds**: `norm_policyMat_mulVec_le`,
   `norm_stateDiscountMat_mulVec_le`, `norm_actionStepMat_mulVec_le`, `norm_stateStepMat_mulVec_le`,
   `norm_stateStepProd_mulVec_le`, and `norm_actionStepProd_mulVec_le`.

## Main declarations

* **Vectors**: `stateValueVec`, `actionValueVec`, `advantageVec`, `avgRewardVec`.
* **Matrices & ordered products**: `transitionMat`, `policyMat`, `discountWeightMat`,
  `stateDiscountMat`, `stateDiscountMat_eq_hadamard`, `stateStepMat`, `stateActionDiscountMat`,
  `stateActionTransMat`, `actionStepMat`, `actionStepMat_eq_hadamard`, `stateLiftMat`,
  `stateStepProd`, `actionStepProd`.
* **Matrix Bellman & advantage equations**: `stateValueVec_eq_policyMat_mul`,
  `actionValueVec_eq_add_stateDiscountMat_mul`, `stateValueVec_selfiter`,
  `stateValueVec_eq_sum_range_add`, `tendsto_stateValueVec_partial_sum`,
  `actionValueVec_selfiter`, `actionValueVec_eq_sum_range_add`,
  `tendsto_actionValueVec_partial_sum`, `stateDiscountMat_mul_policyMat`,
  `advantageVec_eq_sub_stateLiftMat_mul`, `policyMat_mul_stateLiftMat`,
  `policyMat_mulVec_advantageVec`.
* **Sup-norm operator bounds**: `norm_policyMat_mulVec_le`, `norm_stateDiscountMat_mulVec_le`,
  `norm_actionStepMat_mulVec_le`, `norm_stateStepMat_mulVec_le`, `norm_stateStepProd_mulVec_le`,
  `norm_actionStepProd_mulVec_le`.

## Source correspondence

* `NVMDP.tex` (`arXiv:2511.17598v2`, Section 2.2):
  * `\label{sec:nvmdp-mat-rep}`: section overview and vector/matrix definitions.
  * `\label{pi-def-nvmdp-mat}`: `policyMat`.
  * `\label{sv-av-nvmdp-mat}`: `stateValueVec_eq_policyMat_mul`.
  * `\label{av-iter-nvmdp-mat}`, `\label{j-def-nvmdp-mat}`: `discountWeightMat`,
    `stateDiscountMat`, `stateDiscountMat_eq_hadamard`,
    `actionValueVec_eq_add_stateDiscountMat_mul`.
  * `\label{sv-selfiter-nvmdp-mat}`, `\label{l-def-nvmdp-mat}`: `stateStepMat`,
    `stateValueVec_selfiter`.
  * `\label{sv-recurs-nvmdp-mat}`: `stateStepProd`, `stateValueVec_eq_sum_range_add`,
    `tendsto_stateValueVec_partial_sum`.
  * `\label{av-selfiter-nvmdp-mat}`, `\label{k-def-nvmdp-mat}`: `stateActionDiscountMat`,
    `stateActionTransMat`, `actionStepMat`, `actionStepMat_eq_hadamard`, `actionValueVec_selfiter`.
  * `\label{av-recurs-nvmdp-mat}`: `actionStepProd`, `actionValueVec_eq_sum_range_add`,
    `tendsto_actionValueVec_partial_sum`.
  * `\label{jk-relp-nvmdp-mat}`: `stateDiscountMat_mul_policyMat`.
  * `\label{u-def-nvmdp-mat}`, `\label{piu-relp-nvmdp-mat}`:
    `stateLiftMat`, `advantageVec_eq_sub_stateLiftMat_mul`, `policyMat_mul_stateLiftMat`,
    `policyMat_mulVec_advantageVec`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset
open scoped Matrix Topology

namespace Papers.arxiv_2511_17598

section MatrixDefinitions

variable {S A : Type*}

/-! ### Value, advantage, and immediate-reward vectors -/

/-- State-value vector $\bm{V}^\pi_t \in \mathbb{R}^{|S|}$ at time `t` under policy `π`. -/
noncomputable def stateValueVec (M : NVMDP S A) (π : Policy S A) (t : ℕ) : S → ℝ :=
  fun s ↦ stateValue M π t s

/-- Definitional unfolding of `stateValueVec`. -/
theorem stateValueVec_def (M : NVMDP S A) (π : Policy S A) (t : ℕ) :
    stateValueVec M π t = fun s ↦ stateValue M π t s := rfl

/-- Pointwise evaluation of `stateValueVec`. -/
@[simp, grind =]
theorem stateValueVec_apply (M : NVMDP S A) (π : Policy S A) (t : ℕ) (s : S) :
    stateValueVec M π t s = stateValue M π t s := rfl

/-- Action-value vector $\bm{Q}^\pi_t \in \mathbb{R}^{|S \times A|}$ at time `t` under policy
`π`. -/
noncomputable def actionValueVec (M : NVMDP S A) (π : Policy S A) (t : ℕ) : S × A → ℝ :=
  fun sa ↦ actionValue M π t sa.1 sa.2

/-- Definitional unfolding of `actionValueVec`. -/
theorem actionValueVec_def (M : NVMDP S A) (π : Policy S A) (t : ℕ) :
    actionValueVec M π t = fun sa ↦ actionValue M π t sa.1 sa.2 := rfl

/-- Pointwise evaluation of `actionValueVec`. -/
@[simp, grind =]
theorem actionValueVec_apply (M : NVMDP S A) (π : Policy S A) (t : ℕ) (sa : S × A) :
    actionValueVec M π t sa = actionValue M π t sa.1 sa.2 := rfl

/-- Advantage vector $\bm{A}^\pi_t \in \mathbb{R}^{|S \times A|}$ at time `t` under policy `π`. -/
noncomputable def advantageVec (M : NVMDP S A) (π : Policy S A) (t : ℕ) : S × A → ℝ :=
  fun sa ↦ advantage M π t sa.1 sa.2

/-- Definitional unfolding of `advantageVec`. -/
theorem advantageVec_def (M : NVMDP S A) (π : Policy S A) (t : ℕ) :
    advantageVec M π t = fun sa ↦ advantage M π t sa.1 sa.2 := rfl

/-- Pointwise evaluation of `advantageVec`. -/
@[simp, grind =]
theorem advantageVec_apply (M : NVMDP S A) (π : Policy S A) (t : ℕ) (sa : S × A) :
    advantageVec M π t sa = advantage M π t sa.1 sa.2 := rfl

/-- Expected immediate-reward vector $\bm{r}_t \in \mathbb{R}^{|S \times A|}$ at time `t`. -/
noncomputable def avgRewardVec (M : NVMDP S A) (t : ℕ) : S × A → ℝ :=
  fun sa ↦ avgReward M t sa.1 sa.2

/-- Definitional unfolding of `avgRewardVec`. -/
theorem avgRewardVec_def (M : NVMDP S A) (t : ℕ) :
    avgRewardVec M t = fun sa ↦ avgReward M t sa.1 sa.2 := rfl

/-- Pointwise evaluation of `avgRewardVec`. -/
@[simp, grind =]
theorem avgRewardVec_apply (M : NVMDP S A) (t : ℕ) (sa : S × A) :
    avgRewardVec M t sa = avgReward M t sa.1 sa.2 := rfl

/-! ### Transition, policy, discount, and lifting matrices -/

/-- State-transition probability matrix $\bm{P}_t \in \mathbb{R}^{|S \times A| \times |S|}$ with
entries $(\bm{P}_t)_{(s, a), s'} = p_t(s' \mid s, a)$. -/
noncomputable def transitionMat (M : NVMDP S A) (t : ℕ) : Matrix (S × A) S ℝ :=
  fun sa s' ↦ (M.transition t sa.1 sa.2 s').toReal

/-- Definitional unfolding of `transitionMat`. -/
theorem transitionMat_def (M : NVMDP S A) (t : ℕ) :
    transitionMat M t = fun sa s' ↦ (M.transition t sa.1 sa.2 s').toReal := rfl

/-- Entrywise evaluation of `transitionMat`. -/
@[simp, grind =]
theorem transitionMat_apply (M : NVMDP S A) (t : ℕ) (sa : S × A) (s' : S) :
    transitionMat M t sa s' = (M.transition t sa.1 sa.2 s').toReal := rfl

/-- Policy selection matrix $\bm{\Pi}^\pi_t \in \mathbb{R}^{|S| \times |S \times A|}$
with entry $\pi_t(\bar{a} \mid s)$ if $s = \bar{s}$ and `0` otherwise. -/
noncomputable def policyMat [DecidableEq S] (π : Policy S A) (t : ℕ) : Matrix S (S × A) ℝ :=
  fun s sa ↦ if s = sa.1 then (π t s sa.2).toReal else 0

/-- Definitional unfolding of `policyMat`. -/
theorem policyMat_def [DecidableEq S] (π : Policy S A) (t : ℕ) :
    policyMat π t = fun s sa ↦ if s = sa.1 then (π t s sa.2).toReal else 0 := rfl

/-- Entrywise evaluation of `policyMat`. -/
@[simp, grind =]
theorem policyMat_apply [DecidableEq S] (π : Policy S A) (t : ℕ) (s : S) (sa : S × A) :
    policyMat π t s sa = if s = sa.1 then (π t s sa.2).toReal else 0 := rfl

/-- Discount-rate matrix $\bm{W}_{t+1} \in \mathbb{R}^{|S \times A| \times |S|}$ with entries
$(\bm{W}_{t+1})_{(s, a), s'} = \gamma_{t+1}(s, a, s')$. -/
def discountWeightMat (M : NVMDP S A) (t : ℕ) : Matrix (S × A) S ℝ :=
  fun sa s' ↦ M.discount t sa.1 sa.2 s'

/-- Definitional unfolding of `discountWeightMat`. -/
theorem discountWeightMat_def (M : NVMDP S A) (t : ℕ) :
    discountWeightMat M t = fun sa s' ↦ M.discount t sa.1 sa.2 s' := rfl

/-- Entrywise evaluation of `discountWeightMat`. -/
@[simp, grind =]
theorem discountWeightMat_apply (M : NVMDP S A) (t : ℕ) (sa : S × A) (s' : S) :
    discountWeightMat M t sa s' = M.discount t sa.1 sa.2 s' := rfl

/-- Discounted state-transition matrix $\bm{J}_{t+1} \in \mathbb{R}^{|S \times A| \times |S|}$
with entries $\gamma_{t+1}(s, a, s') p_t(s' \mid s, a)$. -/
noncomputable def stateDiscountMat (M : NVMDP S A) (t : ℕ) : Matrix (S × A) S ℝ :=
  fun sa s' ↦ M.discount t sa.1 sa.2 s' * (M.transition t sa.1 sa.2 s').toReal

/-- Definitional unfolding of `stateDiscountMat`. -/
theorem stateDiscountMat_def (M : NVMDP S A) (t : ℕ) :
    stateDiscountMat M t =
      fun sa s' ↦ M.discount t sa.1 sa.2 s' * (M.transition t sa.1 sa.2 s').toReal := rfl

/-- Entrywise evaluation of `stateDiscountMat`. -/
@[simp, grind =]
theorem stateDiscountMat_apply (M : NVMDP S A) (t : ℕ) (sa : S × A) (s' : S) :
    stateDiscountMat M t sa s' =
      M.discount t sa.1 sa.2 s' * (M.transition t sa.1 sa.2 s').toReal := rfl

/-- Hadamard-product identity $\bm{J}_{t+1} = \bm{W}_{t+1} \odot \bm{P}_t$. -/
theorem stateDiscountMat_eq_hadamard (M : NVMDP S A) (t : ℕ) :
    stateDiscountMat M t = discountWeightMat M t ⊙ transitionMat M t := by
  ext sa s'; simp [Matrix.hadamard_apply]

/-- Policy-induced discounted state-step matrix $\bm{L}^\pi_{t+1} = \bm{\Pi}^\pi_t \bm{J}_{t+1}
\in \mathbb{R}^{|S| \times |S|}$. -/
noncomputable def stateStepMat [Fintype S] [Fintype A] [DecidableEq S]
    (M : NVMDP S A) (π : Policy S A) (t : ℕ) : Matrix S S ℝ :=
  policyMat π t * stateDiscountMat M t

/-- Definitional unfolding of `stateStepMat`. -/
theorem stateStepMat_def [Fintype S] [Fintype A] [DecidableEq S]
    (M : NVMDP S A) (π : Policy S A) (t : ℕ) :
    stateStepMat M π t = policyMat π t * stateDiscountMat M t := rfl

/-- Entrywise evaluation of `stateStepMat`. -/
@[simp, grind =]
theorem stateStepMat_apply [Fintype S] [Fintype A] [DecidableEq S]
    (M : NVMDP S A) (π : Policy S A) (t : ℕ) (s s' : S) :
    stateStepMat M π t s s' =
      ∑ a : A, (π t s a).toReal *
        (M.discount t s a s' * (M.transition t s a s').toReal) := by
  rw [stateStepMat_def, Matrix.mul_apply, Fintype.sum_prod_type]
  simp

/-- State-action discount matrix $\bm{M}_{t+1} \in \mathbb{R}^{|S \times A| \times |S \times A|}$
with entries $(\bm{M}_{t+1})_{(s, a), (s', a')} = \gamma_{t+1}(s, a, s')$. -/
def stateActionDiscountMat (M : NVMDP S A) (t : ℕ) : Matrix (S × A) (S × A) ℝ :=
  fun sa sa' ↦ M.discount t sa.1 sa.2 sa'.1

/-- Definitional unfolding of `stateActionDiscountMat`. -/
theorem stateActionDiscountMat_def (M : NVMDP S A) (t : ℕ) :
    stateActionDiscountMat M t = fun sa sa' ↦ M.discount t sa.1 sa.2 sa'.1 := rfl

/-- Entrywise evaluation of `stateActionDiscountMat`. -/
@[simp, grind =]
theorem stateActionDiscountMat_apply (M : NVMDP S A) (t : ℕ) (sa sa' : S × A) :
    stateActionDiscountMat M t sa sa' = M.discount t sa.1 sa.2 sa'.1 := rfl

/-- Policy-induced state-action transition matrix $\bm{P}^\pi_t = \bm{P}_t \bm{\Pi}^\pi_{t+1}
\in \mathbb{R}^{|S \times A| \times |S \times A|}$. -/
noncomputable def stateActionTransMat [Fintype S] [DecidableEq S]
    (M : NVMDP S A) (π : Policy S A) (t : ℕ) : Matrix (S × A) (S × A) ℝ :=
  transitionMat M t * policyMat π (t + 1)

/-- Definitional unfolding of `stateActionTransMat`. -/
theorem stateActionTransMat_def [Fintype S] [DecidableEq S]
    (M : NVMDP S A) (π : Policy S A) (t : ℕ) :
    stateActionTransMat M π t = transitionMat M t * policyMat π (t + 1) := rfl

/-- Entrywise evaluation of `stateActionTransMat`. -/
@[simp, grind =]
theorem stateActionTransMat_apply [Fintype S] [DecidableEq S]
    (M : NVMDP S A) (π : Policy S A) (t : ℕ) (sa sa' : S × A) :
    stateActionTransMat M π t sa sa' =
      (M.transition t sa.1 sa.2 sa'.1).toReal * (π (t + 1) sa'.1 sa'.2).toReal := by
  rw [stateActionTransMat_def, Matrix.mul_apply]; simp

/-- Policy-induced discounted state-action step matrix
$\bm{K}^\pi_{t+1} \in \mathbb{R}^{|S \times A| \times |S \times A|}$. -/
noncomputable def actionStepMat [Fintype S] [DecidableEq S]
    (M : NVMDP S A) (π : Policy S A) (t : ℕ) : Matrix (S × A) (S × A) ℝ :=
  fun sa sa' ↦ M.discount t sa.1 sa.2 sa'.1 * stateActionTransMat M π t sa sa'

/-- Definitional unfolding of `actionStepMat`. -/
theorem actionStepMat_def [Fintype S] [DecidableEq S]
    (M : NVMDP S A) (π : Policy S A) (t : ℕ) :
    actionStepMat M π t =
      fun sa sa' ↦ M.discount t sa.1 sa.2 sa'.1 * stateActionTransMat M π t sa sa' := rfl

/-- Entrywise evaluation of `actionStepMat`. -/
@[simp, grind =]
theorem actionStepMat_apply [Fintype S] [DecidableEq S]
    (M : NVMDP S A) (π : Policy S A) (t : ℕ) (sa sa' : S × A) :
    actionStepMat M π t sa sa' =
      M.discount t sa.1 sa.2 sa'.1 *
        ((M.transition t sa.1 sa.2 sa'.1).toReal * (π (t + 1) sa'.1 sa'.2).toReal) := by
  dsimp only [actionStepMat]; rw [stateActionTransMat_apply]

/-- Hadamard-product identity $\bm{K}^\pi_{t+1} = \bm{M}_{t+1} \odot \bm{P}^\pi_t$. -/
theorem actionStepMat_eq_hadamard [Fintype S] [DecidableEq S]
    (M : NVMDP S A) (π : Policy S A) (t : ℕ) :
    actionStepMat M π t = stateActionDiscountMat M t ⊙ stateActionTransMat M π t := by
  ext sa sa'; simp [Matrix.hadamard_apply]

/-- State-to-state-action lifting matrix $\bm{U} \in \mathbb{R}^{|S \times A| \times |S|}$
with entry `1` if $s = \bar{s}$ and `0` otherwise. -/
def stateLiftMat [DecidableEq S] : Matrix (S × A) S ℝ :=
  fun sa s ↦ if s = sa.1 then 1 else 0

/-- Definitional unfolding of `stateLiftMat`. -/
theorem stateLiftMat_def [DecidableEq S] :
    (stateLiftMat : Matrix (S × A) S ℝ) = fun sa s ↦ if s = sa.1 then 1 else 0 := rfl

/-- Entrywise evaluation of `stateLiftMat`. -/
@[simp, grind =]
theorem stateLiftMat_apply [DecidableEq S] (sa : S × A) (s : S) :
    (stateLiftMat : Matrix (S × A) S ℝ) sa s = if s = sa.1 then 1 else 0 := rfl

end MatrixDefinitions

/-! ### Ordered matrix product chains -/

section OrderedProducts

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]

/-- Ordered product $\prod_{j=t}^{m-1} \bm{L}^\pi_{j+1} = \bm{L}^\pi_{t+1} \cdots \bm{L}^\pi_m$
of discounted state-step matrices, equal to `1` whenever `m ≤ t`. -/
noncomputable def stateStepProd (M : NVMDP S A) (π : Policy S A) (t : ℕ) : ℕ → Matrix S S ℝ
  | 0 => 1
  | m + 1 => if t ≤ m then stateStepProd M π t m * stateStepMat M π m else 1

/-- At `m = 0`, `stateStepProd M π t 0 = 1`. -/
@[simp]
theorem stateStepProd_zero (M : NVMDP S A) (π : Policy S A) (t : ℕ) :
    stateStepProd M π t 0 = 1 := rfl

/-- Recursive step of `stateStepProd` at `m + 1`. -/
theorem stateStepProd_succ (M : NVMDP S A) (π : Policy S A) (t m : ℕ) :
    stateStepProd M π t (m + 1) =
      if t ≤ m then stateStepProd M π t m * stateStepMat M π m else 1 := rfl

/-- When `m ≤ t`, `stateStepProd M π t m = 1`. -/
@[simp, grind =]
theorem stateStepProd_of_le (M : NVMDP S A) (π : Policy S A) {t m : ℕ} (h : m ≤ t) :
    stateStepProd M π t m = 1 := by
  cases m with
  | zero => rfl
  | succ k => simp [stateStepProd_succ, Nat.not_le.2 (Nat.lt_of_succ_le h)]

/-- At equal endpoints, `stateStepProd M π t t = 1`. -/
theorem stateStepProd_self (M : NVMDP S A) (π : Policy S A) (t : ℕ) :
    stateStepProd M π t t = 1 := stateStepProd_of_le M π le_rfl

/-- One-step product `stateStepProd M π t (t + 1) = stateStepMat M π t`. -/
@[simp]
theorem stateStepProd_succ_left (M : NVMDP S A) (π : Policy S A) (t : ℕ) :
    stateStepProd M π t (t + 1) = stateStepMat M π t := by
  simp [stateStepProd_succ]

/-- Right-endpoint splitting of `stateStepProd` for `t ≤ m`. -/
theorem stateStepProd_succ_right (M : NVMDP S A) (π : Policy S A) {t m : ℕ} (h : t ≤ m) :
    stateStepProd M π t (m + 1) = stateStepProd M π t m * stateStepMat M π m := by
  simp [stateStepProd_succ, h]

/-- Multiplicativity of `stateStepProd` across `t ≤ k ≤ m`. -/
theorem stateStepProd_mul_stateStepProd (M : NVMDP S A) (π : Policy S A) {t k m : ℕ}
    (htk : t ≤ k) (hkm : k ≤ m) :
    stateStepProd M π t k * stateStepProd M π k m = stateStepProd M π t m := by
  induction m, hkm using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    rw [stateStepProd_succ_right M π hr, ← Matrix.mul_assoc, ih,
      stateStepProd_succ_right M π (htk.trans hr)]

/-- Left-endpoint splitting of `stateStepProd` for `t < m`. -/
theorem stateStepProd_succ_split (M : NVMDP S A) (π : Policy S A) {t m : ℕ} (h : t < m) :
    stateStepProd M π t m = stateStepMat M π t * stateStepProd M π (t + 1) m := by
  rw [← stateStepProd_mul_stateStepProd M π (Nat.le_succ t) (Nat.succ_le_of_lt h),
    stateStepProd_succ_left]

/-- Ordered product $\prod_{j=t}^{m-1} \bm{K}^\pi_{j+1} = \bm{K}^\pi_{t+1} \cdots \bm{K}^\pi_m$
of discounted state-action step matrices, equal to `1` whenever `m ≤ t`. -/
noncomputable def actionStepProd [DecidableEq A] (M : NVMDP S A) (π : Policy S A) (t : ℕ) :
    ℕ → Matrix (S × A) (S × A) ℝ
  | 0 => 1
  | m + 1 => if t ≤ m then actionStepProd M π t m * actionStepMat M π m else 1

/-- At `m = 0`, `actionStepProd M π t 0 = 1`. -/
@[simp]
theorem actionStepProd_zero [DecidableEq A] (M : NVMDP S A) (π : Policy S A) (t : ℕ) :
    actionStepProd M π t 0 = 1 := rfl

/-- Recursive step of `actionStepProd` at `m + 1`. -/
theorem actionStepProd_succ [DecidableEq A] (M : NVMDP S A) (π : Policy S A) (t m : ℕ) :
    actionStepProd M π t (m + 1) =
      if t ≤ m then actionStepProd M π t m * actionStepMat M π m else 1 := rfl

/-- When `m ≤ t`, `actionStepProd M π t m = 1`. -/
@[simp, grind =]
theorem actionStepProd_of_le [DecidableEq A] (M : NVMDP S A) (π : Policy S A) {t m : ℕ}
    (h : m ≤ t) : actionStepProd M π t m = 1 := by
  cases m with
  | zero => rfl
  | succ k => simp [actionStepProd_succ, Nat.not_le.2 (Nat.lt_of_succ_le h)]

/-- At equal endpoints, `actionStepProd M π t t = 1`. -/
theorem actionStepProd_self [DecidableEq A] (M : NVMDP S A) (π : Policy S A) (t : ℕ) :
    actionStepProd M π t t = 1 := actionStepProd_of_le M π le_rfl

/-- One-step product `actionStepProd M π t (t + 1) = actionStepMat M π t`. -/
@[simp]
theorem actionStepProd_succ_left [DecidableEq A] (M : NVMDP S A) (π : Policy S A) (t : ℕ) :
    actionStepProd M π t (t + 1) = actionStepMat M π t := by
  simp [actionStepProd_succ]

/-- Right-endpoint splitting of `actionStepProd` for `t ≤ m`. -/
theorem actionStepProd_succ_right [DecidableEq A] (M : NVMDP S A) (π : Policy S A) {t m : ℕ}
    (h : t ≤ m) :
    actionStepProd M π t (m + 1) = actionStepProd M π t m * actionStepMat M π m := by
  simp [actionStepProd_succ, h]

/-- Multiplicativity of `actionStepProd` across `t ≤ k ≤ m`. -/
theorem actionStepProd_mul_actionStepProd [DecidableEq A] (M : NVMDP S A) (π : Policy S A)
    {t k m : ℕ} (htk : t ≤ k) (hkm : k ≤ m) :
    actionStepProd M π t k * actionStepProd M π k m = actionStepProd M π t m := by
  induction m, hkm using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    rw [actionStepProd_succ_right M π hr, ← Matrix.mul_assoc, ih,
      actionStepProd_succ_right M π (htk.trans hr)]

/-- Left-endpoint splitting of `actionStepProd` for `t < m`. -/
theorem actionStepProd_succ_split [DecidableEq A] (M : NVMDP S A) (π : Policy S A) {t m : ℕ}
    (h : t < m) :
    actionStepProd M π t m = actionStepMat M π t * actionStepProd M π (t + 1) m := by
  rw [← actionStepProd_mul_actionStepProd M π (Nat.le_succ t) (Nat.succ_le_of_lt h),
    actionStepProd_succ_left]

end OrderedProducts

/-! ### Matrix Bellman equations, structural identities, and norm bounds -/

section MatrixEquations

variable {S A : Type*}

private lemma sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have h1 : (∑ a : α, (p a).toReal) = (∑ a : α, p a).toReal :=
    (ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a).symm
  have h2 : ∑ a : α, p a = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  rw [h1, h2, ENNReal.toReal_one]

/-- Matrix identity $\bm{V}^\pi_t = \bm{\Pi}^\pi_t \bm{Q}^\pi_t$. -/
theorem stateValueVec_eq_policyMat_mul [Fintype S] [Fintype A] [DecidableEq S] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) :
    stateValueVec M π t = (policyMat π t).mulVec (actionValueVec M π t) := by
  ext s
  rw [stateValueVec_apply, stateValue_eq_sum_actionValue hγ hr hΓ π t s,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp

/-- Matrix Bellman recursion $\bm{Q}^\pi_t = \bm{r}_t + \bm{J}_{t+1} \bm{V}^\pi_{t+1}$. -/
theorem actionValueVec_eq_add_stateDiscountMat_mul [Fintype S] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) :
    actionValueVec M π t =
      avgRewardVec M t + (stateDiscountMat M t).mulVec (stateValueVec M π (t + 1)) := by
  ext ⟨s, a⟩
  rw [actionValueVec_apply, Pi.add_apply, avgRewardVec_apply,
    actionValue_eq_avgReward_add_sum hγ hr hΓ π t s a, Matrix.mulVec, dotProduct]
  congr 1; refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [stateDiscountMat_apply, stateValueVec_apply]; ring

/-- Matrix state-value recursion
$\bm{V}^\pi_t = \bm{\Pi}^\pi_t \bm{r}_t + \bm{L}^\pi_{t+1} \bm{V}^\pi_{t+1}$. -/
theorem stateValueVec_selfiter [Fintype S] [Fintype A] [DecidableEq S] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) :
    stateValueVec M π t =
      (policyMat π t).mulVec (avgRewardVec M t) +
        (stateStepMat M π t).mulVec (stateValueVec M π (t + 1)) := by
  rw [stateValueVec_eq_policyMat_mul hγ hr hΓ π t,
    actionValueVec_eq_add_stateDiscountMat_mul hγ hr hΓ π t,
    Matrix.mulVec_add, stateStepMat_def, ← Matrix.mulVec_mulVec]

/-- Finite-horizon state-value matrix unrolling: for all $m \ge t$,
$\bm{V}^\pi_t = \sum_{i=t}^{m-1} (\prod_{j=t+1}^i \bm{L}^\pi_j) \bm{\Pi}^\pi_i \bm{r}_i +
(\prod_{j=t+1}^m \bm{L}^\pi_j) \bm{V}^\pi_m$. -/
theorem stateValueVec_eq_sum_range_add [Fintype S] [Fintype A] [DecidableEq S] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) {t m : ℕ} (hm : t ≤ m) :
    stateValueVec M π t =
      (∑ i ∈ Finset.Ico t m,
        (stateStepProd M π t i).mulVec ((policyMat π i).mulVec (avgRewardVec M i))) +
      (stateStepProd M π t m).mulVec (stateValueVec M π m) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ r hr_le ih =>
    rw [ih, Finset.sum_Ico_succ_top hr_le, add_assoc]; congr 1
    rw [stateValueVec_selfiter hγ hr hΓ π r, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, stateStepProd_succ_right M π hr_le]

/-- Factorization $\bm{J}_{t+1} \bm{\Pi}^\pi_{t+1} = \bm{K}^\pi_{t+1}$. -/
theorem stateDiscountMat_mul_policyMat [Fintype S] [DecidableEq S]
    (M : NVMDP S A) (π : Policy S A) (t : ℕ) :
    stateDiscountMat M t * policyMat π (t + 1) = actionStepMat M π t := by
  ext sa sa'
  rw [Matrix.mul_apply, actionStepMat_apply]
  simp [mul_assoc]

/-- Matrix action-value recursion $\bm{Q}^\pi_t = \bm{r}_t + \bm{K}^\pi_{t+1} \bm{Q}^\pi_{t+1}$. -/
theorem actionValueVec_selfiter [Fintype S] [Fintype A] [DecidableEq S] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) :
    actionValueVec M π t =
      avgRewardVec M t + (actionStepMat M π t).mulVec (actionValueVec M π (t + 1)) := by
  rw [actionValueVec_eq_add_stateDiscountMat_mul hγ hr hΓ π t,
    stateValueVec_eq_policyMat_mul hγ hr hΓ π (t + 1),
    Matrix.mulVec_mulVec, stateDiscountMat_mul_policyMat]

/-- Finite-horizon action-value matrix unrolling: for all $m \ge t$,
$\bm{Q}^\pi_t = \sum_{i=t}^{m-1} (\prod_{j=t+1}^i \bm{K}^\pi_j) \bm{r}_i +
(\prod_{j=t+1}^m \bm{K}^\pi_j) \bm{Q}^\pi_m$. -/
theorem actionValueVec_eq_sum_range_add [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M)
    (hΓ : HasBoundedDiscountSum M) (π : Policy S A) {t m : ℕ} (hm : t ≤ m) :
    actionValueVec M π t =
      (∑ i ∈ Finset.Ico t m, (actionStepProd M π t i).mulVec (avgRewardVec M i)) +
      (actionStepProd M π t m).mulVec (actionValueVec M π m) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ r hr_le ih =>
    rw [ih, Finset.sum_Ico_succ_top hr_le, add_assoc]; congr 1
    rw [actionValueVec_selfiter hγ hr hΓ π r, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      actionStepProd_succ_right M π hr_le]

/-- Advantage vector identity $\bm{A}^\pi_t = \bm{Q}^\pi_t - \bm{U} \bm{V}^\pi_t$. -/
theorem advantageVec_eq_sub_stateLiftMat_mul [Fintype S] [DecidableEq S]
    (M : NVMDP S A) (π : Policy S A) (t : ℕ) :
    advantageVec M π t = actionValueVec M π t - stateLiftMat.mulVec (stateValueVec M π t) := by
  ext ⟨s, a⟩
  rw [advantageVec_apply, advantage_apply, Pi.sub_apply, actionValueVec_apply,
    Matrix.mulVec, dotProduct]
  simp

/-- Right-inverse identity $\bm{\Pi}^\pi_t \bm{U} = \bm{I}$. -/
theorem policyMat_mul_stateLiftMat [Fintype S] [Fintype A] [DecidableEq S]
    (π : Policy S A) (t : ℕ) :
    policyMat π t * (stateLiftMat : Matrix (S × A) S ℝ) = 1 := by
  ext s s'
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  by_cases hss : s = s'
  · subst hss; simp [sum_pmf_toReal_eq_one]
  · simp [hss]

/-- Expected advantage vector under the policy matrix vanishes:
$\bm{\Pi}^\pi_t \bm{A}^\pi_t = \bm{0}$. -/
theorem policyMat_mulVec_advantageVec [Fintype S] [Fintype A] [DecidableEq S] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) :
    (policyMat π t).mulVec (advantageVec M π t) = 0 := by
  rw [advantageVec_eq_sub_stateLiftMat_mul, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    policyMat_mul_stateLiftMat, Matrix.one_mulVec,
    ← stateValueVec_eq_policyMat_mul hγ hr hΓ π t, sub_self]

/-! ### Sup-norm contraction bounds and infinite-horizon convergence -/

/-- The policy matrix $\bm{\Pi}^\pi_t$ is nonexpansive in the entrywise supremum norm:
$\|\bm{\Pi}^\pi_t v\|_\infty \le \|v\|_\infty$. -/
theorem norm_policyMat_mulVec_le [Fintype S] [Fintype A] [DecidableEq S]
    (π : Policy S A) (t : ℕ) (v : S × A → ℝ) :
    ‖(policyMat π t).mulVec v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun s ↦ ?_
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hrow : (∑ s' : S, ∑ a : A, policyMat π t s (s', a) * v (s', a)) =
      ∑ a : A, (π t s a).toReal * v (s, a) := by simp
  rw [hrow]
  calc |∑ a : A, (π t s a).toReal * v (s, a)|
    _ ≤ ∑ a : A, |(π t s a).toReal * v (s, a)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : A, (π t s a).toReal * ‖v‖ := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v (s, a)) ENNReal.toReal_nonneg
    _ = ‖v‖ := by rw [← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul]

/-- Entrywise supremum norm bound for $\bm{J}_{t+1}$:
$\|\bm{J}_{t+1} v\|_\infty \le (\max_{s,a,s'} \gamma_{t+1}(s, a, s')) \|v\|_\infty$. -/
theorem norm_stateDiscountMat_mulVec_le [Fintype S] [Fintype A] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (t : ℕ) (v : S → ℝ) :
    ‖(stateDiscountMat M t).mulVec v‖ ≤ maxDiscount M t * ‖v‖ := by
  have hmax0 := maxDiscount_nonneg hγ t
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hmax0 (norm_nonneg v))).2 fun ⟨s, a⟩ ↦ ?_
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc |∑ s' : S, stateDiscountMat M t (s, a) s' * v s'|
    _ ≤ ∑ s' : S, |stateDiscountMat M t (s, a) s' * v s'| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s' : S, maxDiscount M t * (M.transition t s a s').toReal * ‖v‖ := by
      refine Finset.sum_le_sum fun s' _ ↦ ?_
      rw [stateDiscountMat_apply, abs_mul, abs_mul, abs_of_nonneg (hγ t s a s'),
        abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (discount_le_maxDiscount_of_finite M t s a s') ENNReal.toReal_nonneg)
        (norm_le_pi_norm v s') (abs_nonneg _) (mul_nonneg hmax0 ENNReal.toReal_nonneg)
    _ = maxDiscount M t * ‖v‖ := by
      simp_rw [mul_assoc (maxDiscount M t) _ ‖v‖]
      rw [← Finset.mul_sum, ← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul]

/-- Entrywise supremum norm bound for $\bm{K}^\pi_{t+1}$:
$\|\bm{K}^\pi_{t+1} v\|_\infty \le (\max_{s,a,s'} \gamma_{t+1}(s, a, s')) \|v\|_\infty$. -/
theorem norm_actionStepMat_mulVec_le [Fintype S] [Fintype A] [DecidableEq S] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (π : Policy S A) (t : ℕ) (v : S × A → ℝ) :
    ‖(actionStepMat M π t).mulVec v‖ ≤ maxDiscount M t * ‖v‖ := by
  rw [← stateDiscountMat_mul_policyMat, ← Matrix.mulVec_mulVec]
  exact (norm_stateDiscountMat_mulVec_le hγ t _).trans
    (mul_le_mul_of_nonneg_left (norm_policyMat_mulVec_le π (t + 1) v) (maxDiscount_nonneg hγ t))

/-- Entrywise supremum norm bound for $\bm{L}^\pi_{t+1}$:
$\|\bm{L}^\pi_{t+1} v\|_\infty \le (\max_{s,a,s'} \gamma_{t+1}(s, a, s')) \|v\|_\infty$. -/
theorem norm_stateStepMat_mulVec_le [Fintype S] [Fintype A] [DecidableEq S] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (π : Policy S A) (t : ℕ) (v : S → ℝ) :
    ‖(stateStepMat M π t).mulVec v‖ ≤ maxDiscount M t * ‖v‖ := by
  rw [stateStepMat_def, ← Matrix.mulVec_mulVec]
  exact (norm_policyMat_mulVec_le π t _).trans (norm_stateDiscountMat_mulVec_le hγ t v)

/-- Entrywise supremum norm bound for the ordered product $\prod_{j=t}^{m-1} \bm{L}^\pi_{j+1}$. -/
theorem norm_stateStepProd_mulVec_le [Fintype S] [Fintype A] [DecidableEq S] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (π : Policy S A) (t m : ℕ) (v : S → ℝ) :
    ‖(stateStepProd M π t m).mulVec v‖ ≤ maxDiscountProd M t m * ‖v‖ := by
  rcases le_or_gt m t with hmt | htm
  · simp [stateStepProd_of_le M π hmt, maxDiscountProd_of_le M hmt]
  · induction m, htm using Nat.le_induction generalizing v with
    | base => simpa using norm_stateStepMat_mulVec_le hγ π t v
    | succ r hr ih =>
      have htr : t ≤ r := Nat.le_of_succ_le hr
      rw [stateStepProd_succ_right M π htr, ← Matrix.mulVec_mulVec,
        maxDiscountProd_succ_right M htr, mul_assoc]
      exact (ih _).trans (mul_le_mul_of_nonneg_left
        (norm_stateStepMat_mulVec_le hγ π r v) (maxDiscountProd_nonneg hγ t r))

/-- Entrywise supremum norm bound for the ordered product $\prod_{j=t}^{m-1} \bm{K}^\pi_{j+1}$. -/
theorem norm_actionStepProd_mulVec_le [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) (π : Policy S A) (t m : ℕ) (v : S × A → ℝ) :
    ‖(actionStepProd M π t m).mulVec v‖ ≤ maxDiscountProd M t m * ‖v‖ := by
  rcases le_or_gt m t with hmt | htm
  · simp [actionStepProd_of_le M π hmt, maxDiscountProd_of_le M hmt]
  · induction m, htm using Nat.le_induction generalizing v with
    | base => simpa using norm_actionStepMat_mulVec_le hγ π t v
    | succ r hr ih =>
      have htr : t ≤ r := Nat.le_of_succ_le hr
      rw [actionStepProd_succ_right M π htr, ← Matrix.mulVec_mulVec,
        maxDiscountProd_succ_right M htr, mul_assoc]
      exact (ih _).trans (mul_le_mul_of_nonneg_left
        (norm_actionStepMat_mulVec_le hγ π r v) (maxDiscountProd_nonneg hγ t r))

/-- Infinite-horizon convergence of state-value matrix partial sums:
$\sum_{i=t}^{m-1} (\prod_{j=t+1}^i \bm{L}^\pi_j) \bm{\Pi}^\pi_i \bm{r}_i \to \bm{V}^\pi_t$
as $m \to \infty$ under `HasVanishingDiscountProd`. -/
theorem tendsto_stateValueVec_partial_sum [Fintype S] [Fintype A] [DecidableEq S] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (hvan : HasVanishingDiscountProd M) (π : Policy S A) (t : ℕ) :
    Tendsto (fun m : ℕ ↦ ∑ i ∈ Finset.Ico t m,
      (stateStepProd M π t i).mulVec ((policyMat π i).mulVec (avgRewardVec M i)))
      atTop (𝓝 (stateValueVec M π t)) := by
  rcases hr with ⟨R_B, hR, hr_le⟩; rcases hΓ with ⟨Γ_B, hΓ0, hΓ_le⟩
  have hV_bnd (m : ℕ) : ‖stateValueVec M π m‖ ≤ Γ_B * R_B :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg hΓ0.le hR.le)).2 fun s ↦
      abs_stateValue_le hγ hR.le hr_le
        (fun tr k ↦ (hΓ_le tr k).1) (fun tr k ↦ (hΓ_le tr k).2) π m s
  have hrem_norm : Tendsto
      (fun m : ℕ ↦ ‖(stateStepProd M π t m).mulVec (stateValueVec M π m)‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hvan t).mul_const (Γ_B * R_B))
      (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    exact (norm_stateStepProd_mulVec_le hγ π t m _).trans
      (mul_le_mul_of_nonneg_left (hV_bnd m) (maxDiscountProd_nonneg hγ t m))
  have hrem : Tendsto
      (fun m : ℕ ↦ (stateStepProd M π t m).mulVec (stateValueVec M π m)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 hrem_norm
  have hev : ∀ᶠ m in atTop,
      (∑ i ∈ Finset.Ico t m,
        (stateStepProd M π t i).mulVec ((policyMat π i).mulVec (avgRewardVec M i))) =
      stateValueVec M π t - (stateStepProd M π t m).mulVec (stateValueVec M π m) := by
    refine eventually_atTop.2 ⟨t, fun m hm ↦ ?_⟩
    exact eq_sub_of_add_eq (stateValueVec_eq_sum_range_add hγ ⟨R_B, hR, hr_le⟩
      ⟨Γ_B, hΓ0, hΓ_le⟩ π hm).symm
  simpa using (tendsto_const_nhds.sub hrem).congr' (hev.mono fun _ hm ↦ hm.symm)

/-- Infinite-horizon convergence of action-value matrix partial sums:
$\sum_{i=t}^{m-1} (\prod_{j=t+1}^i \bm{K}^\pi_j) \bm{r}_i \to \bm{Q}^\pi_t$
as $m \to \infty$ under `HasVanishingDiscountProd`. -/
theorem tendsto_actionValueVec_partial_sum [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M)
    (hΓ : HasBoundedDiscountSum M) (hvan : HasVanishingDiscountProd M) (π : Policy S A) (t : ℕ) :
    Tendsto (fun m : ℕ ↦ ∑ i ∈ Finset.Ico t m, (actionStepProd M π t i).mulVec (avgRewardVec M i))
      atTop (𝓝 (actionValueVec M π t)) := by
  rcases hr with ⟨R_B, hR, hr_le⟩; rcases hΓ with ⟨Γ_B, hΓ0, hΓ_le⟩
  have hQ_bnd (m : ℕ) : ‖actionValueVec M π m‖ ≤ Γ_B * R_B :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg hΓ0.le hR.le)).2 fun sa ↦
      abs_actionValue_le hγ hR.le hr_le
        (fun tr k ↦ (hΓ_le tr k).1) (fun tr k ↦ (hΓ_le tr k).2) π m sa.1 sa.2
  have hrem_norm : Tendsto
      (fun m : ℕ ↦ ‖(actionStepProd M π t m).mulVec (actionValueVec M π m)‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hvan t).mul_const (Γ_B * R_B))
      (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    exact (norm_actionStepProd_mulVec_le hγ π t m _).trans
      (mul_le_mul_of_nonneg_left (hQ_bnd m) (maxDiscountProd_nonneg hγ t m))
  have hrem : Tendsto
      (fun m : ℕ ↦ (actionStepProd M π t m).mulVec (actionValueVec M π m)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 hrem_norm
  have hev : ∀ᶠ m in atTop,
      (∑ i ∈ Finset.Ico t m, (actionStepProd M π t i).mulVec (avgRewardVec M i)) =
      actionValueVec M π t - (actionStepProd M π t m).mulVec (actionValueVec M π m) := by
    refine eventually_atTop.2 ⟨t, fun m hm ↦ ?_⟩
    exact eq_sub_of_add_eq (actionValueVec_eq_sum_range_add hγ ⟨R_B, hR, hr_le⟩
      ⟨Γ_B, hΓ0, hΓ_le⟩ π hm).symm
  simpa using (tendsto_const_nhds.sub hrem).congr' (hev.mono fun _ hm ↦ hm.symm)

end MatrixEquations

end Papers.arxiv_2511_17598
