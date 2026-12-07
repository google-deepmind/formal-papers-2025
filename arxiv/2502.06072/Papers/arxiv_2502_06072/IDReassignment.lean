module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangcheng Zhang, Yige Hong, Weina Wang,
   "Projection-based Lyapunov method for fully heterogeneous weakly-coupled MDPs",
   arXiv:2502.06072 (v6), https://arxiv.org/abs/2502.06072v6. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06072.Basic

/-!
# Optimal Single-Armed Policies and ID Reassignment

This module defines the optimal single-armed policies $\bar{\pi}_i^*$, induced Markov transition
matrices $P_i$, stationary state distributions $\mu_i^*$, expected arm costs $C_{k,i}^*$, active
budget constraints $\mathcal{A}$, remaining budgets $\overline{C}_k^*(D)$ and $\overline{C}^*(D)$,
and the ID reassignment algorithm (`reassignIDs`, Algorithm 1) together with coordinate reindexing
and cost regularity (`remainingBudget_sub_ge`, `remainingBudgetMin_sub_ge`, Lemma `lem:positiveC`).

## Main declarations

* `Papers.arxiv_2502_06072.WCMDP.singleArmPolicy`: optimal single-armed randomized policy
  $\bar{\pi}_i^*(\cdot \mid s)$ induced by an LP solution `y`.
* `Papers.arxiv_2502_06072.WCMDP.armTransitionMatrix`,
  `Papers.arxiv_2502_06072.WCMDP.armStationaryDist`,
  `Papers.arxiv_2502_06072.WCMDP.armStatMatrix`: transition matrix $P_i$, stationary distribution
  $\mu_i^*$, and constant-row matrix $\Xi_i$.
* `Papers.arxiv_2502_06072.WCMDP.expectedArmCost`,
  `Papers.arxiv_2502_06072.WCMDP.activeConstraints`,
  `Papers.arxiv_2502_06072.WCMDP.remainingBudget`,
  `Papers.arxiv_2502_06072.WCMDP.remainingBudgetMin`: expected arm costs, active constraints, and
  remaining budgets with inactive-constraint slack correction.
* `Papers.arxiv_2502_06072.WCMDP.reassignIDs`,
  `Papers.arxiv_2502_06072.WCMDP.reindex`,
  `Papers.arxiv_2502_06072.WCMDP.remainingBudget_sub_ge`,
  `Papers.arxiv_2502_06072.WCMDP.remainingBudgetMin_sub_ge`: Algorithm 1 ID reassignment,
  coordinate reindexing, and Lemma `lem:positiveC`.

## Source correspondence

Corresponds to Section 3, Section 4, and Appendix D of `arXiv:2502.06072v6`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2502_06072

/-! ### 1. Prefix and Interval Index Sets on `Fin N` -/

section IndexSets

/-- Prefix index set $[n] = \{i \in \mathrm{Fin}\, N : i < n\}$. -/
def prefixSet (N n : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N ↦ i.1 < n

lemma prefixSet_def (N n : ℕ) :
    prefixSet N n = Finset.univ.filter fun i : Fin N ↦ i.1 < n := rfl

@[simp, grind =]
lemma mem_prefixSet {N n : ℕ} {i : Fin N} : i ∈ prefixSet N n ↔ i.1 < n := by
  simp [prefixSet]

@[simp]
lemma prefixSet_zero (N : ℕ) : prefixSet N 0 = ∅ := by
  ext i; simp

@[simp]
lemma prefixSet_self (N : ℕ) : prefixSet N N = Finset.univ := by
  ext i; simp [i.isLt]

lemma prefixSet_mono {N n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : prefixSet N n₁ ⊆ prefixSet N n₂ :=
  fun _ hi ↦ mem_prefixSet.mpr (lt_of_lt_of_le (mem_prefixSet.mp hi) h)

lemma prefixSet_eq_self_of_ge {N n : ℕ} (h : N ≤ n) : prefixSet N n = Finset.univ := by
  ext i; simp [lt_of_lt_of_le i.isLt h]

@[simp]
lemma card_prefixSet {N n : ℕ} (h : n ≤ N) : (prefixSet N n).card = n := by
  have heq : prefixSet N n =
      (Finset.univ : Finset (Fin n)).map
        ⟨fun j : Fin n ↦ ⟨j.1, lt_of_lt_of_le j.isLt h⟩,
          fun _ _ hab ↦ Fin.ext (Fin.mk.inj hab)⟩ := by
    ext ⟨i, hiN⟩
    simp only [mem_prefixSet, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun hin ↦ ⟨⟨i, hin⟩, rfl⟩, fun ⟨⟨j, hjn⟩, hj⟩ ↦ Fin.mk.inj hj ▸ hjn⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma card_prefixSet_le (N n : ℕ) : (prefixSet N n).card ≤ n := by
  rcases le_total n N with h | h
  · rw [card_prefixSet h]
  · rw [prefixSet_eq_self_of_ge h, Finset.card_univ, Fintype.card_fin]; exact h

/-- Contiguous interval index set $[a : b] = \{i \in \mathrm{Fin}\, N : a \le i < b\}$. -/
def intervalSet (N a b : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N ↦ a ≤ i.1 ∧ i.1 < b

@[simp, grind =]
lemma mem_intervalSet {N a b : ℕ} {i : Fin N} : i ∈ intervalSet N a b ↔ a ≤ i.1 ∧ i.1 < b := by
  simp [intervalSet]

lemma prefixSet_sdiff_eq_intervalSet {N n₁ n₂ : ℕ} (_h : n₁ ≤ n₂) :
    prefixSet N n₂ \ prefixSet N n₁ = intervalSet N n₁ n₂ := by
  ext i
  simp only [Finset.mem_sdiff, mem_prefixSet, mem_intervalSet]
  omega

lemma intervalSet_subset_intervalSet {N a₁ b₁ a₂ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) :
    intervalSet N a₂ b₂ ⊆ intervalSet N a₁ b₁ := by
  intro i hi
  rw [mem_intervalSet] at hi ⊢
  omega

lemma pairwiseDisjoint_intervalSet (N L : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint fun ℓ ↦ intervalSet N (ℓ * L) ((ℓ + 1) * L) := by
  intro ℓ₁ _ ℓ₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  rw [mem_intervalSet] at hi₁ hi₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1 : (ℓ₁ + 1) * L ≤ ℓ₂ * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hlt)
    omega
  · have h2 : (ℓ₂ + 1) * L ≤ ℓ₁ * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hlt)
    omega

end IndexSets

/-! ### 2. Optimal Single-Armed Policies and Induced Markov Chains -/

namespace WCMDP

section StationaryDist

/-- Stationary state distribution $\mu_i^*(s) = \sum_{a \in \mathbb{A}} y_i^*(s,a)$ of arm `i`. -/
def armStationaryDist {S A : Type*} [Fintype A] {N : ℕ} (y : Fin N → S → A → ℝ)
    (i : Fin N) (s : S) : ℝ :=
  ∑ a : A, y i s a

lemma armStationaryDist_def {S A : Type*} [Fintype A] {N : ℕ} (y : Fin N → S → A → ℝ)
    (i : Fin N) (s : S) :
    armStationaryDist y i s = ∑ a : A, y i s a := rfl

lemma armStationaryDist_nonneg {S A : Type*} [Fintype A] {N : ℕ} {y : Fin N → S → A → ℝ}
    (hy : ∀ i s a, 0 ≤ y i s a) (i : Fin N) (s : S) : 0 ≤ armStationaryDist y i s :=
  Finset.sum_nonneg fun a _ ↦ hy i s a

lemma sum_armStationaryDist_eq_one {S A : Type*} [Fintype S] [Fintype A] {N : ℕ}
    {y : Fin N → S → A → ℝ} (hy : ∀ i, ∑ s : S, ∑ a : A, y i s a = 1) (i : Fin N) :
    ∑ s : S, armStationaryDist y i s = 1 :=
  hy i

/-- Constant-row stationary matrix $\Xi_i(s, s') = \mu_i^*(s')$. -/
def armStatMatrix {S A : Type*} [Fintype A] {N : ℕ} (y : Fin N → S → A → ℝ)
    (i : Fin N) : Matrix S S ℝ :=
  fun _ s' ↦ armStationaryDist y i s'

@[simp]
lemma armStatMatrix_apply {S A : Type*} [Fintype A] {N : ℕ} (y : Fin N → S → A → ℝ)
    (i : Fin N) (s s' : S) :
    armStatMatrix y i s s' = armStationaryDist y i s' := rfl

end StationaryDist

section SingleArmPolicy

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]

/-- Optimal single-armed randomized policy $\bar{\pi}_i^*(\cdot \mid s)$
(`eq:optimal-single-armed-policy`). When $\sum_{a'} y_i(s,a') = 0$, defaults to uniform on `A`. -/
noncomputable def singleArmPolicy (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (i : Fin N) (s : S) : PMF A :=
  let μ : ℝ := ∑ a' : A, y i s a'
  if hμ : 0 < μ then
    PMF.ofFintype (fun a : A ↦ ENNReal.ofReal (y i s a / μ)) <| by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ div_nonneg (hy.nonneg i s a) hμ.le),
        ← Finset.sum_div, div_self hμ.ne', ENNReal.ofReal_one]
  else
    have : Nonempty A := ⟨M.zeroAction⟩
    PMF.ofFintype (fun _ : A ↦ (Fintype.card A : ℝ≥0∞)⁻¹) <| by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)]

lemma singleArmPolicy_apply_toReal (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (i : Fin N) (s : S) (a : A) :
    (M.singleArmPolicy y hy i s a).toReal =
      if 0 < ∑ a' : A, y i s a' then y i s a / ∑ a' : A, y i s a'
      else 1 / (Fintype.card A : ℝ) := by
  dsimp only [singleArmPolicy]
  split_ifs with hμ
  · rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg (hy.nonneg i s a) hμ.le)]
  · rw [PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

lemma singleArmPolicy_nonneg (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (i : Fin N) (s : S) (a : A) :
    0 ≤ (M.singleArmPolicy y hy i s a).toReal :=
  ENNReal.toReal_nonneg

lemma sum_singleArmPolicy_eq_one (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (i : Fin N) (s : S) :
    ∑ a : A, (M.singleArmPolicy y hy i s a).toReal = 1 := by
  have hs : (∑ a : A, M.singleArmPolicy y hy i s a) = 1 :=
    (tsum_fintype _).symm.trans (M.singleArmPolicy y hy i s).tsum_coe
  have hto := congrArg ENNReal.toReal hs
  rwa [ENNReal.toReal_sum (fun a _ ↦ (M.singleArmPolicy y hy i s).apply_ne_top a),
    ENNReal.toReal_one] at hto

lemma sum_singleArmPolicy_mul (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (i : Fin N) (s : S) (f : A → ℝ) :
    (∑ a : A, (M.singleArmPolicy y hy i s a).toReal * f a) * (∑ a' : A, y i s a') =
      ∑ a : A, y i s a * f a := by
  by_cases hμ : 0 < ∑ a' : A, y i s a'
  · have hterm : ∀ a : A,
        (M.singleArmPolicy y hy i s a).toReal * f a * (∑ a' : A, y i s a') = y i s a * f a := by
      intro a
      simp only [singleArmPolicy_apply_toReal, hμ, ↓reduceIte, div_mul_eq_mul_div,
        div_mul_cancel₀ _ hμ.ne']
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ hterm a
  · have hsum0 : ∑ a' : A, y i s a' = 0 :=
      le_antisymm (not_lt.mp hμ) (Finset.sum_nonneg fun a' _ ↦ hy.nonneg i s a')
    have hy0 : ∀ a : A, y i s a = 0 := fun a ↦
      le_antisymm (hsum0 ▸ Finset.single_le_sum (fun a' _ ↦ hy.nonneg i s a')
        (Finset.mem_univ a)) (hy.nonneg i s a)
    simp [hy0]

/-- Induced single-arm Markov transition matrix
$P_i(s, s') = \sum_{a \in \mathbb{A}} \mathbb{P}_i(s' \mid s, a) \bar{\pi}_i^*(a \mid s)$. -/
noncomputable def armTransitionMatrix (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (i : Fin N) : Matrix S S ℝ :=
  fun s s' ↦ ∑ a : A, M.kernel i s a s' * (M.singleArmPolicy y hy i s a).toReal

lemma armTransitionMatrix_apply (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (i : Fin N) (s s' : S) :
    M.armTransitionMatrix y hy i s s' =
      ∑ a : A, M.kernel i s a s' * (M.singleArmPolicy y hy i s a).toReal := rfl

lemma armTransitionMatrix_nonneg (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (i : Fin N) (s s' : S) :
    0 ≤ M.armTransitionMatrix y hy i s s' :=
  Finset.sum_nonneg fun a _ ↦
    mul_nonneg (M.kernel_nonneg i s a s') (M.singleArmPolicy_nonneg y hy i s a)

lemma sum_armTransitionMatrix_eq_one (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (i : Fin N) (s : S) :
    ∑ s' : S, M.armTransitionMatrix y hy i s s' = 1 := by
  simp_rw [armTransitionMatrix_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, M.kernel_sum_eq_one, one_mul]
  exact M.sum_singleArmPolicy_eq_one y hy i s

lemma sum_armStationaryDist_mul_armTransitionMatrix (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (i : Fin N) (s' : S) :
    ∑ s : S, armStationaryDist y i s * M.armTransitionMatrix y hy i s s' =
      armStationaryDist y i s' := by
  have hterm : ∀ s : S, armStationaryDist y i s * M.armTransitionMatrix y hy i s s' =
      ∑ a : A, M.kernel i s a s' * y i s a := fun s ↦ by
    have hcomm : (∑ a : A, M.kernel i s a s' * (M.singleArmPolicy y hy i s a).toReal) =
        ∑ a : A, (M.singleArmPolicy y hy i s a).toReal * M.kernel i s a s' :=
      Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    rw [armTransitionMatrix_apply, hcomm, mul_comm, armStationaryDist,
      M.sum_singleArmPolicy_mul y hy i s (fun a ↦ M.kernel i s a s')]
    exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  simp_rw [hterm]
  exact hy.stationarity i s'

/-- Single-arm expected reward function
$r_i^*(s) = \sum_{a \in \mathbb{A}} \bar{\pi}_i^*(a \mid s) r_i(s, a)$. -/
noncomputable def armReward (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (i : Fin N) (s : S) : ℝ :=
  ∑ a : A, (M.singleArmPolicy y hy i s a).toReal * M.reward i s a

/-- Single-arm expected type-$k$ cost function
$c_{k,i}^*(s) = \sum_{a \in \mathbb{A}} \bar{\pi}_i^*(a \mid s) c_{k,i}(s, a)$. -/
noncomputable def armCost (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (k : Fin K) (i : Fin N) (s : S) : ℝ :=
  ∑ a : A, (M.singleArmPolicy y hy i s a).toReal * M.cost k i s a

lemma abs_armReward_le_rMax (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (i : Fin N) (s : S) :
    |M.armReward y hy i s| ≤ M.rMax := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ a : A, |(M.singleArmPolicy y hy i s a).toReal * M.reward i s a|
        ≤ ∑ a : A, (M.singleArmPolicy y hy i s a).toReal * M.rMax :=
          Finset.sum_le_sum fun a _ ↦ by
            rw [abs_mul, abs_of_nonneg (M.singleArmPolicy_nonneg y hy i s a)]
            exact mul_le_mul_of_nonneg_left (M.abs_reward_le_rMax i s a)
              (M.singleArmPolicy_nonneg y hy i s a)
    _ = M.rMax := by
          rw [← Finset.sum_mul, M.sum_singleArmPolicy_eq_one y hy i s, one_mul]

lemma armCost_nonneg (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (k : Fin K) (i : Fin N) (s : S) :
    0 ≤ M.armCost y hy k i s :=
  Finset.sum_nonneg fun a _ ↦
    mul_nonneg (M.singleArmPolicy_nonneg y hy i s a) (M.cost_nonneg k i s a)

lemma armCost_le_cMax (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (k : Fin K) (i : Fin N) (s : S) :
    M.armCost y hy k i s ≤ M.cMax := by
  calc
    M.armCost y hy k i s
        ≤ ∑ a : A, (M.singleArmPolicy y hy i s a).toReal * M.cMax :=
          Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (M.cost_le_cMax k i s a)
              (M.singleArmPolicy_nonneg y hy i s a)
    _ = M.cMax := by
          rw [← Finset.sum_mul, M.sum_singleArmPolicy_eq_one y hy i s, one_mul]

lemma sum_armStationaryDist_mul_armReward (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (i : Fin N) :
    ∑ s : S, armStationaryDist y i s * M.armReward y hy i s =
      ∑ s : S, ∑ a : A, y i s a * M.reward i s a := by
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_comm, armReward, armStationaryDist]
  exact M.sum_singleArmPolicy_mul y hy i s (fun a ↦ M.reward i s a)

end SingleArmPolicy

/-! ### 3. Expected Arm Costs, Active Constraints, and Remaining Budgets -/

section RemainingBudgets

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]

/-- Expected type-$k$ cost $C_{k,i}^* = \sum_{s,a} y_i^*(s,a) c_{k,i}(s,a)$ of arm `i`. -/
def expectedArmCost (M : WCMDP S A N K) (y : Fin N → S → A → ℝ) (k : Fin K) (i : Fin N) : ℝ :=
  ∑ s : S, ∑ a : A, y i s a * M.cost k i s a

lemma expectedArmCost_def (M : WCMDP S A N K) (y : Fin N → S → A → ℝ) (k : Fin K) (i : Fin N) :
    M.expectedArmCost y k i = ∑ s : S, ∑ a : A, y i s a * M.cost k i s a := rfl

lemma expectedArmCost_nonneg (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    (hy : ∀ i s a, 0 ≤ y i s a) (k : Fin K) (i : Fin N) :
    0 ≤ M.expectedArmCost y k i :=
  Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦
    mul_nonneg (hy i s a) (M.cost_nonneg k i s a)

lemma expectedArmCost_le_cMax (M : WCMDP S A N K) {y : Fin N → S → A → ℝ} (hy : M.IsLPFeasible y)
    (k : Fin K) (i : Fin N) :
    M.expectedArmCost y k i ≤ M.cMax := by
  calc
    M.expectedArmCost y k i
        ≤ ∑ s : S, ∑ a : A, y i s a * M.cMax :=
          Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (M.cost_le_cMax k i s a) (hy.nonneg i s a)
    _ = M.cMax := by simp_rw [← Finset.sum_mul, hy.sum_eq_one i, one_mul]

lemma sum_armStationaryDist_mul_armCost (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (k : Fin K) (i : Fin N) :
    ∑ s : S, armStationaryDist y i s * M.armCost y hy k i s = M.expectedArmCost y k i := by
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_comm, armCost, armStationaryDist]
  exact M.sum_singleArmPolicy_mul y hy i s (fun a ↦ M.cost k i s a)

/-- Total expected type-$k$ cost $C_k^*(D) = \sum_{i \in D} C_{k,i}^*$ over subset $D$. -/
def subsetExpectedCost (M : WCMDP S A N K) (y : Fin N → S → A → ℝ) (k : Fin K)
    (D : Finset (Fin N)) : ℝ :=
  ∑ i ∈ D, M.expectedArmCost y k i

lemma subsetExpectedCost_def (M : WCMDP S A N K) (y : Fin N → S → A → ℝ) (k : Fin K)
    (D : Finset (Fin N)) :
    M.subsetExpectedCost y k D = ∑ i ∈ D, M.expectedArmCost y k i := rfl

@[simp]
lemma subsetExpectedCost_empty (M : WCMDP S A N K) (y : Fin N → S → A → ℝ) (k : Fin K) :
    M.subsetExpectedCost y k ∅ = 0 := by
  simp [subsetExpectedCost]

lemma subsetExpectedCost_nonneg (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    (hy : ∀ i s a, 0 ≤ y i s a) (k : Fin K) (D : Finset (Fin N)) :
    0 ≤ M.subsetExpectedCost y k D :=
  Finset.sum_nonneg fun i _ ↦ M.expectedArmCost_nonneg hy k i

lemma subsetExpectedCost_mono (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    (hy : ∀ i s a, 0 ≤ y i s a) (k : Fin K) {D₁ D₂ : Finset (Fin N)} (h : D₁ ⊆ D₂) :
    M.subsetExpectedCost y k D₁ ≤ M.subsetExpectedCost y k D₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ ↦ M.expectedArmCost_nonneg hy k i

lemma subsetExpectedCost_sdiff (M : WCMDP S A N K) (y : Fin N → S → A → ℝ) (k : Fin K)
    {D₁ D₂ : Finset (Fin N)} (h : D₁ ⊆ D₂) :
    M.subsetExpectedCost y k D₂ - M.subsetExpectedCost y k D₁ =
      ∑ i ∈ D₂ \ D₁, M.expectedArmCost y k i := by
  rw [subsetExpectedCost, subsetExpectedCost, ← Finset.sum_sdiff h, add_sub_cancel_right]

lemma subsetExpectedCost_le_budget (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    (hy : M.IsLPFeasible y) (k : Fin K) (D : Finset (Fin N)) :
    M.subsetExpectedCost y k D ≤ M.budget k * N := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hbud := hy.budget_le k
  rw [one_div, inv_mul_le_iff₀ hN, mul_comm] at hbud
  exact (M.subsetExpectedCost_mono hy.nonneg k (Finset.subset_univ D)).trans hbud

/-- Set of active constraints
$\mathcal{A} = \{k \in \mathrm{Fin}\, K : \sum_{i} C_{k,i}^* \ge \frac{\alpha_k}{2} N\}$
(`eq:active`). -/
noncomputable def activeConstraints (M : WCMDP S A N K) (y : Fin N → S → A → ℝ) : Finset (Fin K) :=
  Finset.univ.filter fun k : Fin K ↦ (M.budget k / 2) * N ≤ ∑ i : Fin N, M.expectedArmCost y k i

@[simp, grind =]
lemma mem_activeConstraints {M : WCMDP S A N K} {y : Fin N → S → A → ℝ} {k : Fin K} :
    k ∈ M.activeConstraints y ↔ (M.budget k / 2) * N ≤ ∑ i : Fin N, M.expectedArmCost y k i := by
  simp [activeConstraints]

/-- Remaining budget $\overline{C}_k^*(D)$ (`eq:remain-bud`) for constraint $k$ and subset $D$. -/
noncomputable def remainingBudget (M : WCMDP S A N K) (y : Fin N → S → A → ℝ) (k : Fin K)
    (D : Finset (Fin N)) : ℝ :=
  if k ∈ M.activeConstraints y then
    M.budget k * N - M.subsetExpectedCost y k D
  else
    M.budget k * N - M.subsetExpectedCost y k D - (M.budget k / 3) * D.card

lemma remainingBudget_def (M : WCMDP S A N K) (y : Fin N → S → A → ℝ) (k : Fin K)
    (D : Finset (Fin N)) :
    M.remainingBudget y k D =
      if k ∈ M.activeConstraints y then M.budget k * N - M.subsetExpectedCost y k D
      else M.budget k * N - M.subsetExpectedCost y k D - (M.budget k / 3) * D.card := rfl

@[simp]
lemma remainingBudget_empty (M : WCMDP S A N K) (y : Fin N → S → A → ℝ) (k : Fin K) :
    M.remainingBudget y k ∅ = M.budget k * N := by
  simp [remainingBudget]

lemma remainingBudget_le_budget_sub (M : WCMDP S A N K) (y : Fin N → S → A → ℝ) (k : Fin K)
    (D : Finset (Fin N)) :
    M.remainingBudget y k D ≤ M.budget k * N - M.subsetExpectedCost y k D := by
  rw [remainingBudget_def]
  split_ifs
  · exact le_rfl
  · have h0 : (0 : ℝ) ≤ (M.budget k / 3) * (D.card : ℝ) :=
      mul_nonneg (div_nonneg (M.budget_pos k).le (by norm_num)) (Nat.cast_nonneg D.card)
    linarith

lemma remainingBudget_nonneg (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    (hy : M.IsLPFeasible y) (k : Fin K) (D : Finset (Fin N)) :
    0 ≤ M.remainingBudget y k D := by
  rw [remainingBudget_def]
  split_ifs with hk
  · linarith [M.subsetExpectedCost_le_budget hy k D]
  · rw [mem_activeConstraints, not_le] at hk
    have hD1 : M.subsetExpectedCost y k D ≤ ∑ i : Fin N, M.expectedArmCost y k i :=
      M.subsetExpectedCost_mono hy.nonneg k (Finset.subset_univ D)
    have hD2 : (D.card : ℝ) ≤ N := by
      exact_mod_cast (Finset.card_le_univ D).trans_eq (Fintype.card_fin N)
    have hcorr : (M.budget k / 3) * (D.card : ℝ) ≤ (M.budget k / 3) * N :=
      mul_le_mul_of_nonneg_left hD2 (div_nonneg (M.budget_pos k).le (by norm_num))
    have hbudpos : 0 < M.budget k * N :=
      mul_pos (M.budget_pos k) (Nat.cast_pos.mpr (NeZero.pos N))
    have hfrac : (M.budget k / 2) * N + (M.budget k / 3) * N ≤ M.budget k * N := by linarith
    linarith

/-- Minimum remaining budget $\overline{C}^*(D)$ over $k \in \mathrm{Fin}\, K$. -/
noncomputable def remainingBudgetMin (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (D : Finset (Fin N)) : ℝ :=
  (Finset.univ : Finset (Fin K)).inf' ⟨0, Finset.mem_univ 0⟩ fun k ↦ M.remainingBudget y k D

lemma remainingBudgetMin_def (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (D : Finset (Fin N)) :
    M.remainingBudgetMin y D =
      (Finset.univ : Finset (Fin K)).inf' ⟨0, Finset.mem_univ 0⟩ fun k ↦ M.remainingBudget y k D :=
  rfl

lemma remainingBudgetMin_le (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (D : Finset (Fin N)) (k : Fin K) :
    M.remainingBudgetMin y D ≤ M.remainingBudget y k D :=
  Finset.inf'_le (fun k' ↦ M.remainingBudget y k' D) (Finset.mem_univ k)

lemma le_remainingBudgetMin (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (D : Finset (Fin N)) {b : ℝ} (h : ∀ k : Fin K, b ≤ M.remainingBudget y k D) :
    b ≤ M.remainingBudgetMin y D :=
  (Finset.le_inf'_iff ⟨0, Finset.mem_univ 0⟩ _).mpr fun k _ ↦ h k

lemma remainingBudgetMin_nonneg (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    (hy : M.IsLPFeasible y) (D : Finset (Fin N)) :
    0 ≤ M.remainingBudgetMin y D :=
  M.le_remainingBudgetMin y D fun k ↦ M.remainingBudget_nonneg hy k D

lemma remainingBudgetMin_pos_empty (M : WCMDP S A N K) (y : Fin N → S → A → ℝ) :
    0 < M.remainingBudgetMin y ∅ := by
  refine (Finset.lt_inf'_iff ⟨0, Finset.mem_univ 0⟩).mpr fun k _ ↦ ?_
  rw [remainingBudget_empty]
  exact mul_pos (M.budget_pos k) (Nat.cast_pos.mpr (NeZero.pos N))

lemma remainingBudgetMin_le_budget_sub (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (k : Fin K) (D : Finset (Fin N)) :
    M.remainingBudgetMin y D ≤ M.budget k * N - M.subsetExpectedCost y k D :=
  (M.remainingBudgetMin_le y D k).trans (M.remainingBudget_le_budget_sub y k D)

end RemainingBudgets

/-! ### 4. ID Reassignment Algorithm, Coordinate Reindexing, and Lemma `lem:positiveC` -/

section Reassignment

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]

/-- Threshold $\underline{c} = \alpha_{\min} / 4$ in Algorithm 1. -/
noncomputable def reassignCostThreshold (M : WCMDP S A N K) : ℝ :=
  M.αMin / 4

lemma reassignCostThreshold_def (M : WCMDP S A N K) :
    M.reassignCostThreshold = M.αMin / 4 := rfl

lemma reassignCostThreshold_pos (M : WCMDP S A N K) : 0 < M.reassignCostThreshold :=
  div_pos M.αMin_pos (by norm_num)

/-- Group size $L$ in Algorithm 1:
$\max\{1, \lceil (c_{\max} - \underline{c}) K / (\alpha_{\min}/2 - \underline{c}) \rceil\}$.
Equals the ceiling whenever $\mathcal{A} \ne \emptyset$. -/
noncomputable def reassignGroupSize (M : WCMDP S A N K) : ℕ :=
  max 1 (Nat.ceil (((M.cMax - M.reassignCostThreshold) * K) /
    (M.αMin / 2 - M.reassignCostThreshold)))

lemma reassignGroupSize_def (M : WCMDP S A N K) :
    M.reassignGroupSize = max 1 (Nat.ceil (((M.cMax - M.reassignCostThreshold) * K) /
      (M.αMin / 2 - M.reassignCostThreshold))) := rfl

lemma one_le_reassignGroupSize (M : WCMDP S A N K) : 1 ≤ M.reassignGroupSize :=
  le_max_left 1 _

lemma reassignGroupSize_pos (M : WCMDP S A N K) : 0 < M.reassignGroupSize :=
  M.one_le_reassignGroupSize

/-- Slope constant $\eta_c = \min\{\alpha_{\min}/3, \underline{c} / L\} > 0$ in `lem:positiveC`. -/
noncomputable def reassignSlope (M : WCMDP S A N K) : ℝ :=
  min (M.αMin / 3) (M.reassignCostThreshold / (M.reassignGroupSize : ℝ))

lemma reassignSlope_def (M : WCMDP S A N K) :
    M.reassignSlope = min (M.αMin / 3) (M.reassignCostThreshold / (M.reassignGroupSize : ℝ)) := rfl

lemma reassignSlope_pos (M : WCMDP S A N K) : 0 < M.reassignSlope :=
  lt_min (div_pos M.αMin_pos (by norm_num))
    (div_pos M.reassignCostThreshold_pos (Nat.cast_pos.mpr M.reassignGroupSize_pos))

/-- Intercept constant $M_c = 2\underline{c} > 0$ in `lem:positiveC`. -/
noncomputable def reassignIntercept (M : WCMDP S A N K) : ℝ :=
  2 * M.reassignCostThreshold

lemma reassignIntercept_def (M : WCMDP S A N K) :
    M.reassignIntercept = 2 * M.reassignCostThreshold := rfl

lemma reassignIntercept_pos (M : WCMDP S A N K) : 0 < M.reassignIntercept :=
  mul_pos (by norm_num) M.reassignCostThreshold_pos

lemma alphaMin_half_le_cMax_of_active (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    (hy : M.IsLPFeasible y) (hact : (M.activeConstraints y).Nonempty) :
    M.αMin / 2 ≤ M.cMax := by
  obtain ⟨k₀, hk₀⟩ := hact
  rw [mem_activeConstraints] at hk₀
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have h1 : (M.αMin / 2) * N ≤ (M.budget k₀ / 2) * N :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (M.αMin_le_budget k₀) (by norm_num))
      hN.le
  have h2 : ∑ i : Fin N, M.expectedArmCost y k₀ i ≤ (N : ℝ) * M.cMax :=
    (Finset.sum_le_sum fun i _ ↦ M.expectedArmCost_le_cMax hy k₀ i).trans_eq (by simp)
  have h3 : (M.αMin / 2) * N ≤ M.cMax * N := by linarith
  exact le_of_mul_le_mul_right h3 hN

lemma card_K_le_reassignGroupSize (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    (hy : M.IsLPFeasible y) (hact : (M.activeConstraints y).Nonempty) :
    K ≤ M.reassignGroupSize := by
  have hcmax := M.alphaMin_half_le_cMax_of_active hy hact
  have hden : (0 : ℝ) < M.αMin / 2 - M.reassignCostThreshold := by
    rw [reassignCostThreshold]; linarith [M.αMin_pos]
  have hnum : M.αMin / 2 - M.reassignCostThreshold ≤ M.cMax - M.reassignCostThreshold :=
    sub_le_sub_right hcmax _
  have hK1 : (K : ℝ) ≤ ((M.cMax - M.reassignCostThreshold) * K) /
      (M.αMin / 2 - M.reassignCostThreshold) := by
    rw [le_div_iff₀ hden, mul_comm (K : ℝ)]
    exact mul_le_mul_of_nonneg_right hnum (Nat.cast_nonneg K)
  have hceil : K ≤ Nat.ceil (((M.cMax - M.reassignCostThreshold) * K) /
      (M.αMin / 2 - M.reassignCostThreshold)) := Nat.cast_le.mp (hK1.trans (Nat.le_ceil _))
  exact hceil.trans (le_max_right 1 _)

lemma card_highCostArms_ge (M : WCMDP S A N K) {y : Fin N → S → A → ℝ} (hy : M.IsLPFeasible y)
    {k : Fin K} (hk : k ∈ M.activeConstraints y) :
    K * (N / M.reassignGroupSize) ≤
      (Finset.univ.filter
        fun i : Fin N ↦ M.reassignCostThreshold ≤ M.expectedArmCost y k i).card := by
  let Dk : Finset (Fin N) :=
    Finset.univ.filter fun i : Fin N ↦ M.reassignCostThreshold ≤ M.expectedArmCost y k i
  set L := M.reassignGroupSize
  have hcmax : M.αMin / 2 ≤ M.cMax := M.alphaMin_half_le_cMax_of_active hy ⟨k, hk⟩
  have hden : (0 : ℝ) < M.αMin / 2 - M.reassignCostThreshold := by
    rw [reassignCostThreshold]; linarith [M.αMin_pos]
  have hnum : M.αMin / 2 - M.reassignCostThreshold ≤ M.cMax - M.reassignCostThreshold :=
    sub_le_sub_right hcmax _
  have hLge : ((M.cMax - M.reassignCostThreshold) * K) /
      (M.αMin / 2 - M.reassignCostThreshold) ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hsum_split : (∑ i ∈ Dk, M.expectedArmCost y k i) +
      (∑ i ∈ Finset.univ \ Dk, M.expectedArmCost y k i) =
      ∑ i : Fin N, M.expectedArmCost y k i := by
    rw [add_comm]
    exact Finset.sum_sdiff (Finset.filter_subset _ _)
  have hle_Dk : ∑ i ∈ Dk, M.expectedArmCost y k i ≤ (Dk.card : ℝ) * M.cMax :=
    (Finset.sum_le_sum fun i _ ↦ M.expectedArmCost_le_cMax hy k i).trans_eq (by simp)
  have hle_rest : ∑ i ∈ Finset.univ \ Dk, M.expectedArmCost y k i ≤
      ((Finset.univ \ Dk).card : ℝ) * M.reassignCostThreshold := by
    calc
      ∑ i ∈ Finset.univ \ Dk, M.expectedArmCost y k i
          ≤ ∑ _i ∈ Finset.univ \ Dk, M.reassignCostThreshold := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [Finset.mem_sdiff, Finset.mem_filter] at hi
            exact le_of_not_ge fun hge ↦ hi.2 ⟨hi.1, hge⟩
      _ = ((Finset.univ \ Dk).card : ℝ) * M.reassignCostThreshold := by simp
  have hcard_rest : ((Finset.univ \ Dk).card : ℝ) = (N : ℝ) - (Dk.card : ℝ) := by
    have hle : Dk.card ≤ N := (Finset.card_le_univ Dk).trans_eq (Fintype.card_fin N)
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
      Fintype.card_fin, Nat.cast_sub hle]
  rw [hcard_rest] at hle_rest
  rw [mem_activeConstraints] at hk
  have hact_lb : (M.αMin / 2) * N ≤ (Dk.card : ℝ) * M.cMax +
      ((N : ℝ) - (Dk.card : ℝ)) * M.reassignCostThreshold := by
    have hbud : (M.αMin / 2) * N ≤ (M.budget k / 2) * N :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (M.αMin_le_budget k) (by norm_num))
        (Nat.cast_nonneg N)
    linarith [hsum_split, hle_Dk, hle_rest]
  have hreal_lb : ((K * (N / L) : ℕ) : ℝ) ≤ (Dk.card : ℝ) := by
    have hdiv : ((N / L : ℕ) : ℝ) * L ≤ (N : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self N L
    have h1 : (K : ℝ) * ((N / L : ℕ) : ℝ) * (M.cMax - M.reassignCostThreshold) ≤
        (M.αMin / 2 - M.reassignCostThreshold) * (N : ℝ) := by
      have hKL : ((M.cMax - M.reassignCostThreshold) * K) ≤
          (M.αMin / 2 - M.reassignCostThreshold) * (L : ℝ) := by
        rw [mul_comm (M.αMin / 2 - M.reassignCostThreshold)]
        exact (div_le_iff₀ hden).mp hLge
      calc
        (K : ℝ) * ((N / L : ℕ) : ℝ) * (M.cMax - M.reassignCostThreshold)
            = ((M.cMax - M.reassignCostThreshold) * K) * ((N / L : ℕ) : ℝ) := by ring
        _ ≤ ((M.αMin / 2 - M.reassignCostThreshold) * (L : ℝ)) * ((N / L : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hKL (Nat.cast_nonneg _)
        _ = (M.αMin / 2 - M.reassignCostThreshold) * (((N / L : ℕ) : ℝ) * L) := by ring
        _ ≤ (M.αMin / 2 - M.reassignCostThreshold) * (N : ℝ) :=
            mul_le_mul_of_nonneg_left hdiv hden.le
    have h2 : (M.αMin / 2 - M.reassignCostThreshold) * (N : ℝ) ≤
        (Dk.card : ℝ) * (M.cMax - M.reassignCostThreshold) := by
      linarith
    have hmul : ((K * (N / L) : ℕ) : ℝ) * (M.cMax - M.reassignCostThreshold) ≤
        (Dk.card : ℝ) * (M.cMax - M.reassignCostThreshold) := by
      push_cast; exact h1.trans h2
    exact le_of_mul_le_mul_right hmul (lt_of_lt_of_le hden hnum)
  exact Nat.cast_le.mp hreal_lb

/-! #### Constructive greedy ID reassignment loop (Algorithm 1) -/

/-- Partial bijection invariant on pairs `(oldId, newId)`. -/
def PairInj {N : ℕ} (pairs : Finset (Fin N × Fin N)) : Prop :=
  ∀ p ∈ pairs, ∀ q ∈ pairs, p.1 = q.1 ↔ p.2 = q.2

/-- Extend a partial bijection on `Fin N × Fin N` to a full permutation `Equiv.Perm (Fin N)`. -/
noncomputable def extendPartialBij {N : ℕ} (pairs : Finset (Fin N × Fin N))
    (hbij : PairInj pairs) : Equiv.Perm (Fin N) :=
  let F := pairs.image Prod.fst
  let J := pairs.image Prod.snd
  have hF : F.card = pairs.card := Finset.card_image_of_injOn fun p hp q hq hpq ↦
    Prod.ext hpq ((hbij p hp q hq).mp hpq)
  have hJ : J.card = pairs.card := Finset.card_image_of_injOn fun p hp q hq hpq ↦
    Prod.ext ((hbij p hp q hq).mpr hpq) hpq
  have hcompl : Fintype.card ↥(Finset.univ \ F) = Fintype.card ↥(Finset.univ \ J) := by
    simp only [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hF, hJ]
  let remEquiv := Fintype.equivOfCardEq hcompl
  { toFun := fun i ↦
      if hi : i ∈ F then (Classical.choose (Finset.mem_image.mp hi)).2
      else (remEquiv ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1
    invFun := fun j ↦
      if hj : j ∈ J then (Classical.choose (Finset.mem_image.mp hj)).1
      else (remEquiv.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).1
    left_inv := fun i ↦ by
      dsimp only
      by_cases hi : i ∈ F
      · rw [dite_eq_left_of_eq_true (eq_true hi)]
        set p := Classical.choose (Finset.mem_image.mp hi)
        have hp_mem : p ∈ pairs := (Classical.choose_spec (Finset.mem_image.mp hi)).1
        have hp_fst : p.1 = i := (Classical.choose_spec (Finset.mem_image.mp hi)).2
        have hj : p.2 ∈ J := Finset.mem_image.mpr ⟨p, hp_mem, rfl⟩
        rw [dite_eq_left_of_eq_true (eq_true hj)]
        set q := Classical.choose (Finset.mem_image.mp hj)
        have hq_mem : q ∈ pairs := (Classical.choose_spec (Finset.mem_image.mp hj)).1
        have hq_snd : q.2 = p.2 := (Classical.choose_spec (Finset.mem_image.mp hj)).2
        exact ((hbij q hq_mem p hp_mem).mpr hq_snd).trans hp_fst
      · rw [dite_eq_right_of_eq_false (eq_false hi)]
        set u := remEquiv ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
        have hu_notin : u.1 ∉ J := (Finset.mem_sdiff.mp u.2).2
        rw [dite_eq_right_of_eq_false (eq_false hu_notin)]
        exact congrArg Subtype.val (remEquiv.symm_apply_apply _)
    right_inv := fun j ↦ by
      dsimp only
      by_cases hj : j ∈ J
      · rw [dite_eq_left_of_eq_true (eq_true hj)]
        set p := Classical.choose (Finset.mem_image.mp hj)
        have hp_mem : p ∈ pairs := (Classical.choose_spec (Finset.mem_image.mp hj)).1
        have hp_snd : p.2 = j := (Classical.choose_spec (Finset.mem_image.mp hj)).2
        have hi : p.1 ∈ F := Finset.mem_image.mpr ⟨p, hp_mem, rfl⟩
        rw [dite_eq_left_of_eq_true (eq_true hi)]
        set q := Classical.choose (Finset.mem_image.mp hi)
        have hq_mem : q ∈ pairs := (Classical.choose_spec (Finset.mem_image.mp hi)).1
        have hq_fst : q.1 = p.1 := (Classical.choose_spec (Finset.mem_image.mp hi)).2
        exact ((hbij q hq_mem p hp_mem).mp hq_fst).trans hp_snd
      · rw [dite_eq_right_of_eq_false (eq_false hj)]
        set v := remEquiv.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
        have hv_notin : v.1 ∉ F := (Finset.mem_sdiff.mp v.2).2
        rw [dite_eq_right_of_eq_false (eq_false hv_notin)]
        exact congrArg Subtype.val (remEquiv.apply_symm_apply _) }

lemma extendPartialBij_apply_of_mem {N : ℕ} (pairs : Finset (Fin N × Fin N))
    (hbij : PairInj pairs) {i j : Fin N} (hij : (i, j) ∈ pairs) :
    extendPartialBij pairs hbij i = j := by
  dsimp only [extendPartialBij, Equiv.coe_fn_mk]
  have hi : i ∈ pairs.image Prod.fst := Finset.mem_image.mpr ⟨(i, j), hij, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hi)]
  set p := Classical.choose (Finset.mem_image.mp hi)
  have hp_mem : p ∈ pairs := (Classical.choose_spec (Finset.mem_image.mp hi)).1
  have hp_fst : p.1 = i := (Classical.choose_spec (Finset.mem_image.mp hi)).2
  exact (hbij p hp_mem (i, j) hij).mp hp_fst

/-- Loop state for greedy ID reassignment. -/
structure ReassignState (N : ℕ) where
  /-- Assigned pairs `(oldId, newId)`. -/
  pairs : Finset (Fin N × Fin N)
  /-- Next available offset within the current group. -/
  jNext : ℕ

/-- Single inner-loop constraint check and greedy arm assignment step in Algorithm 1. -/
noncomputable def reassignInnerStep (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (ℓ : ℕ) (hℓ : ℓ < N / M.reassignGroupSize) (r : ℕ) (hr : r < K)
    (st : ReassignState N)
    (hbij : PairInj st.pairs)
    (hcard : st.pairs.card ≤ ℓ * K + r)
    (hj : st.jNext ≤ r)
    (hsnd : ∀ p ∈ st.pairs, p.2.1 < ℓ * M.reassignGroupSize + st.jNext) :
    {st' : ReassignState N //
      PairInj st'.pairs ∧
      st'.pairs.card ≤ ℓ * K + (r + 1) ∧
      st'.jNext ≤ r + 1 ∧
      (∀ p ∈ st'.pairs, p.2.1 < ℓ * M.reassignGroupSize + st'.jNext) ∧
      (∀ p ∈ st.pairs, p ∈ st'.pairs) ∧
      ((⟨r, hr⟩ : Fin K) ∈ M.activeConstraints y →
        M.reassignCostThreshold ≤ ∑ p ∈ st'.pairs,
          if ℓ * M.reassignGroupSize ≤ p.2.1 ∧ p.2.1 < (ℓ + 1) * M.reassignGroupSize
          then M.expectedArmCost y ⟨r, hr⟩ p.1 else 0)} := by
  classical
  set L := M.reassignGroupSize
  let k : Fin K := ⟨r, hr⟩
  let curSum : ℝ := ∑ p ∈ st.pairs,
    if ℓ * L ≤ p.2.1 ∧ p.2.1 < (ℓ + 1) * L then M.expectedArmCost y k p.1 else 0
  by_cases hcond : k ∈ M.activeConstraints y ∧ curSum < M.reassignCostThreshold
  · have hKleL : K ≤ L := M.card_K_le_reassignGroupSize hy ⟨k, hcond.1⟩
    set Dk := Finset.univ.filter fun i : Fin N ↦ M.reassignCostThreshold ≤ M.expectedArmCost y k i
    have hDk_card : K * (N / L) ≤ Dk.card := M.card_highCostArms_ge hy hcond.1
    have hfst_card : (st.pairs.image Prod.fst).card < Dk.card := by
      have h1 : (st.pairs.image Prod.fst).card ≤ st.pairs.card := Finset.card_image_le
      have h2 : ℓ * K + r < (ℓ + 1) * K := by rw [add_mul, one_mul]; exact Nat.add_lt_add_left hr _
      have h3 : (ℓ + 1) * K ≤ (N / L) * K := Nat.mul_le_mul_right K hℓ
      have h4 : (N / L) * K = K * (N / L) := Nat.mul_comm _ _
      omega
    have hnonempty : (Dk \ st.pairs.image Prod.fst).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have hle := Finset.card_le_card hempty
      omega
    let iNew : Fin N := (Dk \ st.pairs.image Prod.fst).min' hnonempty
    have hiNew_mem : iNew ∈ Dk \ st.pairs.image Prod.fst := Finset.min'_mem _ hnonempty
    have hjNew_lt : ℓ * L + st.jNext < N := by
      have h1 : ℓ * L + st.jNext < ℓ * L + K := Nat.add_lt_add_left (lt_of_le_of_lt hj hr) _
      have h2 : ℓ * L + K ≤ ℓ * L + L := Nat.add_le_add_left hKleL _
      have h3 : ℓ * L + L = (ℓ + 1) * L := by ring
      have h4 : (ℓ + 1) * L ≤ (N / L) * L := Nat.mul_le_mul_right L hℓ
      have h5 : (N / L) * L ≤ N := Nat.div_mul_le_self N L
      omega
    let jNew : Fin N := ⟨ℓ * L + st.jNext, hjNew_lt⟩
    have hiNew_notin : iNew ∉ st.pairs.image Prod.fst := (Finset.mem_sdiff.mp hiNew_mem).2
    have hijNew_notin : (iNew, jNew) ∉ st.pairs := fun hmem ↦
      hiNew_notin (Finset.mem_image.mpr ⟨(iNew, jNew), hmem, rfl⟩)
    have hbij' : PairInj (insert (iNew, jNew) st.pairs) := by
      intro p hp q hq
      rw [Finset.mem_insert] at hp hq
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
      · constructor
        · intro heq; exact absurd (Finset.mem_image.mpr ⟨q, hq, heq.symm⟩) hiNew_notin
        · intro heq
          have hql := hsnd q hq
          have hjval : q.2.1 = ℓ * L + st.jNext := congrArg Fin.val heq.symm
          omega
      · constructor
        · intro heq; exact absurd (Finset.mem_image.mpr ⟨p, hp, heq⟩) hiNew_notin
        · intro heq
          have hpl := hsnd p hp
          have hjval : p.2.1 = ℓ * L + st.jNext := congrArg Fin.val heq
          omega
      · exact hbij p hp q hq
    refine ⟨⟨insert (iNew, jNew) st.pairs, st.jNext + 1⟩, hbij', ?_, by dsimp; omega, ?_, ?_, ?_⟩
    · dsimp only; rw [Finset.card_insert_of_notMem hijNew_notin]; omega
    · intro p hp
      dsimp only at hp ⊢
      rw [Finset.mem_insert] at hp
      rcases hp with rfl | hp
      · change ℓ * L + st.jNext < ℓ * L + (st.jNext + 1); omega
      · exact lt_trans (hsnd p hp) (by omega)
    · exact fun p hp ↦ Finset.mem_insert_of_mem hp
    · intro _
      dsimp only
      rw [Finset.sum_insert hijNew_notin]
      have hjNew_in_I : ℓ * L ≤ jNew.1 ∧ jNew.1 < (ℓ + 1) * L := by
        change ℓ * L ≤ ℓ * L + st.jNext ∧ ℓ * L + st.jNext < (ℓ + 1) * L
        have h1 : st.jNext < L := lt_of_le_of_lt hj (lt_of_lt_of_le hr hKleL)
        rw [add_mul, one_mul]
        omega
      have hiNew_cost : M.reassignCostThreshold ≤ M.expectedArmCost y k iNew :=
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hiNew_mem).1).2
      have hcur_nn : 0 ≤ curSum := Finset.sum_nonneg fun p _ ↦ by
        split_ifs
        · exact M.expectedArmCost_nonneg hy.nonneg k p.1
        · exact le_rfl
      change (if ℓ * L ≤ jNew.1 ∧ jNew.1 < (ℓ + 1) * L then M.expectedArmCost y k iNew else 0) +
          curSum ≥ M.reassignCostThreshold
      simp only [hjNew_in_I, and_self, ↓reduceIte]
      linarith
  · refine ⟨st, hbij, by omega, by omega, hsnd, fun _ hp ↦ hp, fun hk ↦ ?_⟩
    exact not_lt.mp (fun hlt ↦ hcond ⟨hk, hlt⟩)

/-- Inner loop over all $K$ constraints for group $\ell$ in Algorithm 1. -/
noncomputable def reassignInnerLoop (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (ℓ : ℕ) (hℓ : ℓ < N / M.reassignGroupSize) :
    ∀ (m : ℕ) (_hm : m ≤ K) (pairs₀ : Finset (Fin N × Fin N))
      (_hbij₀ : PairInj pairs₀)
      (_hcard₀ : pairs₀.card ≤ ℓ * K)
      (_hsnd₀ : ∀ p ∈ pairs₀, p.2.1 < ℓ * M.reassignGroupSize),
    {st : ReassignState N //
      PairInj st.pairs ∧
      st.pairs.card ≤ ℓ * K + m ∧
      st.jNext ≤ m ∧
      (∀ p ∈ st.pairs, p.2.1 < ℓ * M.reassignGroupSize + st.jNext) ∧
      (∀ p ∈ pairs₀, p ∈ st.pairs) ∧
      (∀ r : Fin K, r.1 < m → r ∈ M.activeConstraints y →
        M.reassignCostThreshold ≤ ∑ p ∈ st.pairs,
          if ℓ * M.reassignGroupSize ≤ p.2.1 ∧ p.2.1 < (ℓ + 1) * M.reassignGroupSize
          then M.expectedArmCost y r p.1 else 0)}
  | 0, _, pairs₀, hbij₀, hcard₀, hsnd₀ =>
      ⟨⟨pairs₀, 0⟩, hbij₀, by simpa using hcard₀, le_rfl, by simpa using hsnd₀, fun _ hp ↦ hp,
        fun r hr ↦ absurd hr (Nat.not_lt_zero _)⟩
  | m + 1, hm, pairs₀, hbij₀, hcard₀, hsnd₀ => by
      obtain ⟨st, hbij, hcard, hj, hsnd, hsub, hcov⟩ :=
        reassignInnerLoop M y hy ℓ hℓ m (Nat.le_of_succ_le hm) pairs₀ hbij₀ hcard₀ hsnd₀
      obtain ⟨st', hbij', hcard', hj', hsnd', hsub', hcov'⟩ :=
        reassignInnerStep M y hy ℓ hℓ m hm st hbij hcard hj hsnd
      refine ⟨st', hbij', hcard', hj', hsnd', fun p hp ↦ hsub' p (hsub p hp), fun r hr hact ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hrm | hreq
      · have hprev := hcov r hrm hact
        have hmono : (∑ p ∈ st.pairs,
            if ℓ * M.reassignGroupSize ≤ p.2.1 ∧ p.2.1 < (ℓ + 1) * M.reassignGroupSize
            then M.expectedArmCost y r p.1 else 0) ≤
          ∑ p ∈ st'.pairs,
            if ℓ * M.reassignGroupSize ≤ p.2.1 ∧ p.2.1 < (ℓ + 1) * M.reassignGroupSize
            then M.expectedArmCost y r p.1 else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub' fun p _ _ ↦ by
            split_ifs
            · exact M.expectedArmCost_nonneg hy.nonneg r p.1
            · exact le_rfl
        exact hprev.trans hmono
      · have hreq' : r = ⟨m, hm⟩ := Fin.ext hreq
        subst hreq'
        exact hcov' hact

/-- Outer loop over contiguous groups $\ell = 0, \dots, g - 1$ in Algorithm 1. -/
noncomputable def reassignOuterLoop (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (hact : (M.activeConstraints y).Nonempty) :
    ∀ (g : ℕ) (_hg : g ≤ N / M.reassignGroupSize),
    {pairs : Finset (Fin N × Fin N) //
      PairInj pairs ∧
      pairs.card ≤ g * K ∧
      (∀ p ∈ pairs, p.2.1 < g * M.reassignGroupSize) ∧
      (∀ ℓ : ℕ, ℓ < g → ∀ k ∈ M.activeConstraints y,
        M.reassignCostThreshold ≤ ∑ p ∈ pairs,
          if ℓ * M.reassignGroupSize ≤ p.2.1 ∧ p.2.1 < (ℓ + 1) * M.reassignGroupSize
          then M.expectedArmCost y k p.1 else 0)}
  | 0, _ => ⟨∅, by simp [PairInj], by simp, by simp, fun _ hℓ ↦ absurd hℓ (Nat.not_lt_zero _)⟩
  | g + 1, hg => by
      obtain ⟨pairs₀, hbij₀, hcard₀, hsnd₀, hcov₀⟩ :=
        reassignOuterLoop M y hy hact g (Nat.le_of_succ_le hg)
      obtain ⟨st, hbij, hcard, hj, hsnd, hsub, hcov⟩ :=
        reassignInnerLoop M y hy g hg K le_rfl pairs₀ hbij₀ hcard₀ hsnd₀
      have hKleL : K ≤ M.reassignGroupSize := M.card_K_le_reassignGroupSize hy hact
      refine ⟨st.pairs, hbij, hcard.trans_eq (by ring), fun p hp ↦ ?_, fun ℓ hℓ k hk ↦ ?_⟩
      · have h1 := hsnd p hp
        have h2 : g * M.reassignGroupSize + st.jNext ≤ (g + 1) * M.reassignGroupSize := by
          rw [add_mul, one_mul]; omega
        exact lt_of_lt_of_le h1 h2
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hℓ with hlt | rfl
        · have hprev := hcov₀ ℓ hlt k hk
          have hmono : (∑ p ∈ pairs₀,
              if ℓ * M.reassignGroupSize ≤ p.2.1 ∧ p.2.1 < (ℓ + 1) * M.reassignGroupSize
              then M.expectedArmCost y k p.1 else 0) ≤
            ∑ p ∈ st.pairs,
              if ℓ * M.reassignGroupSize ≤ p.2.1 ∧ p.2.1 < (ℓ + 1) * M.reassignGroupSize
              then M.expectedArmCost y k p.1 else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ by
              split_ifs
              · exact M.expectedArmCost_nonneg hy.nonneg k p.1
              · exact le_rfl
          exact hprev.trans hmono
        · exact hcov k k.isLt hk

/-- ID reassignment permutation $\mathrm{newID} \in \mathrm{Perm}(\mathrm{Fin}\, N)$
(Algorithm 1, `alg:id-assign`), mapping each original arm ID `i` to its reassigned ID `newID i`. -/
noncomputable def reassignIDs (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) : Equiv.Perm (Fin N) :=
  if hact : (M.activeConstraints y).Nonempty then
    let res := reassignOuterLoop M y hy hact (N / M.reassignGroupSize) le_rfl
    extendPartialBij res.1 res.2.1
  else
    Equiv.refl (Fin N)

/-- Reindexing permutation $\sigma = \mathrm{newID}^{-1} \in \mathrm{Perm}(\mathrm{Fin}\, N)$,
mapping each reassigned arm ID `i` to its original arm ID `σ i`. -/
noncomputable def reassignPerm (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) : Equiv.Perm (Fin N) :=
  (M.reassignIDs y hy).symm

/-- Reindex a WCMDP instance by a permutation `σ` of arm IDs (replacing arm `i` with `σ i`). -/
def reindex (M : WCMDP S A N K) (σ : Equiv.Perm (Fin N)) : WCMDP S A N K where
  kernel i := M.kernel (σ i)
  isMDPKernel i := M.isMDPKernel (σ i)
  reward i := M.reward (σ i)
  cost k i := M.cost k (σ i)
  cost_nonneg k i := M.cost_nonneg k (σ i)
  zeroAction := M.zeroAction
  cost_zeroAction k i := M.cost_zeroAction k (σ i)
  budget := M.budget
  budget_pos := M.budget_pos

@[simp]
lemma reindex_kernel (M : WCMDP S A N K) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    (M.reindex σ).kernel i = M.kernel (σ i) := rfl

@[simp]
lemma reindex_reward (M : WCMDP S A N K) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    (M.reindex σ).reward i = M.reward (σ i) := rfl

@[simp]
lemma reindex_cost (M : WCMDP S A N K) (σ : Equiv.Perm (Fin N)) (k : Fin K) (i : Fin N) :
    (M.reindex σ).cost k i = M.cost k (σ i) := rfl

@[simp]
lemma reindex_zeroAction (M : WCMDP S A N K) (σ : Equiv.Perm (Fin N)) :
    (M.reindex σ).zeroAction = M.zeroAction := rfl

@[simp]
lemma reindex_budget (M : WCMDP S A N K) (σ : Equiv.Perm (Fin N)) :
    (M.reindex σ).budget = M.budget := rfl

@[simp]
lemma reindex_αMin (M : WCMDP S A N K) (σ : Equiv.Perm (Fin N)) :
    (M.reindex σ).αMin = M.αMin := rfl

@[simp]
lemma reindex_rMax (M : WCMDP S A N K) (σ : Equiv.Perm (Fin N)) :
    (M.reindex σ).rMax = M.rMax := by
  simp only [rMax_def, reindex_reward]
  apply congrArg NNReal.toReal
  refine le_antisymm ?_ ?_ <;> refine Finset.sup_le fun ⟨i, s, a⟩ _ ↦ ?_
  · exact Finset.le_sup (f := fun p : Fin N × S × A ↦ ‖M.reward p.1 p.2.1 p.2.2‖₊)
      (Finset.mem_univ (σ i, s, a))
  · have hle : ‖M.reward (σ (σ.symm i)) s a‖₊ ≤
        (Finset.univ : Finset (Fin N × S × A)).sup
          (fun p ↦ ‖M.reward (σ p.1) p.2.1 p.2.2‖₊) :=
      Finset.le_sup (f := fun p : Fin N × S × A ↦ ‖M.reward (σ p.1) p.2.1 p.2.2‖₊)
        (Finset.mem_univ (σ.symm i, s, a))
    simpa [σ.apply_symm_apply] using hle

@[simp]
lemma reindex_cMax (M : WCMDP S A N K) (σ : Equiv.Perm (Fin N)) :
    (M.reindex σ).cMax = M.cMax := by
  simp only [cMax_def, reindex_cost]
  apply congrArg NNReal.toReal
  refine le_antisymm ?_ ?_ <;> refine Finset.sup_le fun ⟨k, i, s, a⟩ _ ↦ ?_
  · exact Finset.le_sup (f := fun p : Fin K × Fin N × S × A ↦ ‖M.cost p.1 p.2.1 p.2.2.1 p.2.2.2‖₊)
      (Finset.mem_univ (k, σ i, s, a))
  · have hle : ‖M.cost k (σ (σ.symm i)) s a‖₊ ≤
        (Finset.univ : Finset (Fin K × Fin N × S × A)).sup
          (fun p ↦ ‖M.cost p.1 (σ p.2.1) p.2.2.1 p.2.2.2‖₊) :=
      Finset.le_sup
        (f := fun p : Fin K × Fin N × S × A ↦ ‖M.cost p.1 (σ p.2.1) p.2.2.1 p.2.2.2‖₊)
        (Finset.mem_univ (k, σ.symm i, s, a))
    simpa [σ.apply_symm_apply] using hle

@[simp]
lemma reindex_reassignSlope (M : WCMDP S A N K) (σ : Equiv.Perm (Fin N)) :
    (M.reindex σ).reassignSlope = M.reassignSlope := by
  simp [reassignSlope, reassignGroupSize, reassignCostThreshold]

@[simp]
lemma reindex_reassignIntercept (M : WCMDP S A N K) (σ : Equiv.Perm (Fin N)) :
    (M.reindex σ).reassignIntercept = M.reassignIntercept := by
  simp [reassignIntercept, reassignCostThreshold]

/-- Reindex an LP solution `y` along permutation `σ : Equiv.Perm (Fin N)`. -/
def lpSolReindex {S A : Type*} {N : ℕ} (y : Fin N → S → A → ℝ) (σ : Equiv.Perm (Fin N)) :
    Fin N → S → A → ℝ :=
  fun i s a ↦ y (σ i) s a

lemma lpSolReindex_symm_self {S A : Type*} {N : ℕ} (y : Fin N → S → A → ℝ)
    (σ : Equiv.Perm (Fin N)) :
    lpSolReindex (lpSolReindex y σ) σ.symm = y := by
  ext i s a; simp [lpSolReindex, σ.apply_symm_apply]

lemma lpSolReindex_self_symm {S A : Type*} {N : ℕ} (y : Fin N → S → A → ℝ)
    (σ : Equiv.Perm (Fin N)) :
    lpSolReindex (lpSolReindex y σ.symm) σ = y := by
  ext i s a; simp [lpSolReindex, σ.symm_apply_apply]

lemma isLPFeasible_reindex {M : WCMDP S A N K} {y : Fin N → S → A → ℝ} (hy : M.IsLPFeasible y)
    (σ : Equiv.Perm (Fin N)) :
    (M.reindex σ).IsLPFeasible (lpSolReindex y σ) := by
  refine ⟨fun i s a ↦ hy.nonneg (σ i) s a, fun i ↦ hy.sum_eq_one (σ i),
    fun i s ↦ hy.stationarity (σ i) s, fun k ↦ ?_⟩
  have hsum : (∑ i : Fin N, ∑ s : S, ∑ a : A, y (σ i) s a * M.cost k (σ i) s a) =
      ∑ i : Fin N, ∑ s : S, ∑ a : A, y i s a * M.cost k i s a :=
    Equiv.sum_comp σ fun i ↦ ∑ s : S, ∑ a : A, y i s a * M.cost k i s a
  simp only [lpSolReindex, reindex_budget, reindex_cost, hsum]
  exact hy.budget_le k

lemma lpObj_reindex (M : WCMDP S A N K) (y : Fin N → S → A → ℝ) (σ : Equiv.Perm (Fin N)) :
    (M.reindex σ).lpObj (lpSolReindex y σ) = M.lpObj y := by
  simp only [lpObj_def, reindex_reward, lpSolReindex]
  rw [Equiv.sum_comp σ fun i ↦ ∑ s : S, ∑ a : A, y i s a * M.reward i s a]

@[simp]
lemma lpOptimalValue_reindex (M : WCMDP S A N K) (σ : Equiv.Perm (Fin N)) :
    (M.reindex σ).lpOptimalValue = M.lpOptimalValue := by
  simp only [lpOptimalValue_def]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y', hy', rfl⟩
    refine ⟨lpSolReindex y' σ.symm, ?_, ?_⟩
    · have h1 := isLPFeasible_reindex hy' σ.symm
      simpa [reindex] using h1
    · have h2 := lpObj_reindex (M.reindex σ) y' σ.symm
      simpa [reindex] using h2
  · rintro ⟨y, hy, rfl⟩
    exact ⟨lpSolReindex y σ, isLPFeasible_reindex hy σ, lpObj_reindex M y σ⟩

lemma isOptimalLPSolution_reindex {M : WCMDP S A N K} {y : Fin N → S → A → ℝ}
    (hy : M.IsOptimalLPSolution y) (σ : Equiv.Perm (Fin N)) :
    (M.reindex σ).IsOptimalLPSolution (lpSolReindex y σ) :=
  ⟨isLPFeasible_reindex hy.1 σ, by rw [lpObj_reindex, hy.2, lpOptimalValue_reindex]⟩

lemma expectedArmCost_reindex (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (σ : Equiv.Perm (Fin N)) (k : Fin K) (i : Fin N) :
    (M.reindex σ).expectedArmCost (lpSolReindex y σ) k i = M.expectedArmCost y k (σ i) := rfl

lemma activeConstraints_reindex (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (σ : Equiv.Perm (Fin N)) :
    (M.reindex σ).activeConstraints (lpSolReindex y σ) = M.activeConstraints y := by
  ext k
  simp only [mem_activeConstraints, reindex_budget, expectedArmCost_reindex]
  rw [Equiv.sum_comp σ fun i ↦ M.expectedArmCost y k i]

lemma interval_cost_ge_after_reassign (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    (hy : M.IsLPFeasible y) (ℓ : ℕ) (hℓ : ℓ < N / M.reassignGroupSize)
    {k : Fin K} (hk : k ∈ M.activeConstraints y) :
    M.reassignCostThreshold ≤
      ∑ i ∈ intervalSet N (ℓ * M.reassignGroupSize) ((ℓ + 1) * M.reassignGroupSize),
        (M.reindex (M.reassignPerm y hy)).expectedArmCost
          (lpSolReindex y (M.reassignPerm y hy)) k i := by
  have hact : (M.activeConstraints y).Nonempty := ⟨k, hk⟩
  set L := M.reassignGroupSize
  set res := reassignOuterLoop M y hy hact (N / L) le_rfl
  have hcov := res.2.2.2.2 ℓ hℓ k hk
  have hnewID : M.reassignIDs y hy = extendPartialBij res.1 res.2.1 := by
    simp only [reassignIDs, hact, ↓reduceDIte]
    rfl
  let f : Fin N × Fin N → Fin N := fun p ↦ p.2
  have hinj : Set.InjOn f (res.1 : Set (Fin N × Fin N)) := fun p hp q hq hpq ↦
    Prod.ext ((res.2.1 p hp q hq).mpr hpq) hpq
  have hsum_eq : (∑ p ∈ res.1,
      if ℓ * L ≤ p.2.1 ∧ p.2.1 < (ℓ + 1) * L then M.expectedArmCost y k p.1 else 0) =
      ∑ j ∈ res.1.image f,
        if ℓ * L ≤ j.1 ∧ j.1 < (ℓ + 1) * L then
          (M.reindex (M.reassignPerm y hy)).expectedArmCost
            (lpSolReindex y (M.reassignPerm y hy)) k j
        else 0 := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    split_ifs
    · have happ : extendPartialBij res.1 res.2.1 p.1 = p.2 :=
        extendPartialBij_apply_of_mem res.1 res.2.1 (i := p.1) (j := p.2) hp
      have hsymm : (extendPartialBij res.1 res.2.1).symm p.2 = p.1 :=
        (Equiv.symm_apply_eq (extendPartialBij res.1 res.2.1)).mpr happ.symm
      rw [expectedArmCost_reindex, reassignPerm, hnewID]
      exact congrArg (M.expectedArmCost y k) hsymm.symm
    · rfl
  have hle_univ : (∑ j ∈ res.1.image f,
      if ℓ * L ≤ j.1 ∧ j.1 < (ℓ + 1) * L then
        (M.reindex (M.reassignPerm y hy)).expectedArmCost
          (lpSolReindex y (M.reassignPerm y hy)) k j
      else 0) ≤
      ∑ j : Fin N,
        if ℓ * L ≤ j.1 ∧ j.1 < (ℓ + 1) * L then
          (M.reindex (M.reassignPerm y hy)).expectedArmCost
            (lpSolReindex y (M.reassignPerm y hy)) k j
        else 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ by
      split_ifs
      · exact M.expectedArmCost_nonneg hy.nonneg k _
      · exact le_rfl
  have hfilter : (∑ j : Fin N,
      if ℓ * L ≤ j.1 ∧ j.1 < (ℓ + 1) * L then
        (M.reindex (M.reassignPerm y hy)).expectedArmCost
          (lpSolReindex y (M.reassignPerm y hy)) k j
      else 0) =
      ∑ j ∈ intervalSet N (ℓ * L) ((ℓ + 1) * L),
        (M.reindex (M.reassignPerm y hy)).expectedArmCost
          (lpSolReindex y (M.reassignPerm y hy)) k j := by
    rw [← Finset.sum_filter]
    rfl
  linarith

/-- **Lemma `lem:positiveC` (componentwise remaining budget decrease)**:
After applying Algorithm 1 ID reassignment (`M' = M.reindex (M.reassignPerm y hy)` and
`y' = lpSolReindex y (M.reassignPerm y hy)`), for any `0 ≤ n₁ ≤ n₂ ≤ N` and any constraint `k`,
$$\overline{C}_k^*([n_1]) - \overline{C}_k^*([n_2]) \ge \eta_c (n_2 - n_1) - M_c.$$ -/
theorem remainingBudget_sub_ge (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    (hy : M.IsLPFeasible y) {n₁ n₂ : ℕ} (hn12 : n₁ ≤ n₂) (hn2N : n₂ ≤ N) (k : Fin K) :
    M.reassignSlope * ((n₂ : ℝ) - n₁) - M.reassignIntercept ≤
      (M.reindex (M.reassignPerm y hy)).remainingBudget
          (lpSolReindex y (M.reassignPerm y hy)) k (prefixSet N n₁) -
        (M.reindex (M.reassignPerm y hy)).remainingBudget
          (lpSolReindex y (M.reassignPerm y hy)) k (prefixSet N n₂) := by
  set M' := M.reindex (M.reassignPerm y hy)
  set y' := lpSolReindex y (M.reassignPerm y hy)
  have hy' : M'.IsLPFeasible y' := isLPFeasible_reindex hy _
  have hsub : prefixSet N n₁ ⊆ prefixSet N n₂ := prefixSet_mono hn12
  have hnn_diff : (0 : ℝ) ≤ (n₂ : ℝ) - n₁ := sub_nonneg.mpr (Nat.cast_le.mpr hn12)
  have hbud : M'.budget k = M.budget k := rfl
  by_cases hk : k ∈ M'.activeConstraints y'
  · have hkM : k ∈ M.activeConstraints y := by
      rw [← activeConstraints_reindex M y (M.reassignPerm y hy)]
      exact hk
    simp only [remainingBudget_def, hk, ↓reduceIte]
    have hrem_eq : (M'.budget k * N - M'.subsetExpectedCost y' k (prefixSet N n₁)) -
        (M'.budget k * N - M'.subsetExpectedCost y' k (prefixSet N n₂)) =
        ∑ i ∈ intervalSet N n₁ n₂, M'.expectedArmCost y' k i := by
      have h1 : (M'.budget k * N - M'.subsetExpectedCost y' k (prefixSet N n₁)) -
          (M'.budget k * N - M'.subsetExpectedCost y' k (prefixSet N n₂)) =
          M'.subsetExpectedCost y' k (prefixSet N n₂) -
            M'.subsetExpectedCost y' k (prefixSet N n₁) := by ring
      rw [h1, M'.subsetExpectedCost_sdiff y' k hsub, prefixSet_sdiff_eq_intervalSet hn12]
    rw [hrem_eq]
    set L := M.reassignGroupSize
    have hLpos : 0 < L := M.reassignGroupSize_pos
    set q₁ : ℕ := (n₁ + L - 1) / L
    set q₂ : ℕ := n₂ / L
    have hq₁_bound : q₁ * L < n₁ + L := Nat.div_mul_le_self (n₁ + L - 1) L |>.trans_lt (by omega)
    have hn₁_le_q₁ : n₁ ≤ q₁ * L := by
      by_cases hn10 : n₁ = 0
      · subst hn10; simp
      · have hmod : (n₁ + L - 1) % L < L := Nat.mod_lt _ hLpos
        have hdivmod : L * q₁ + (n₁ + L - 1) % L = n₁ + L - 1 := Nat.div_add_mod (n₁ + L - 1) L
        rw [mul_comm] at hdivmod
        omega
    have hq₂_bound : n₂ < (q₂ + 1) * L := by
      rw [add_mul, one_mul]
      exact Nat.lt_div_mul_add hLpos
    have hI_disj : ((Finset.Ico q₁ q₂ : Finset ℕ) : Set ℕ).PairwiseDisjoint
        fun ℓ ↦ intervalSet N (ℓ * L) ((ℓ + 1) * L) :=
      (pairwiseDisjoint_intervalSet N L).subset (Set.subset_univ _)
    have hI_union_sub : (Finset.Ico q₁ q₂).biUnion (fun ℓ ↦ intervalSet N (ℓ * L) ((ℓ + 1) * L)) ⊆
        intervalSet N n₁ n₂ := by
      intro i hi
      rw [Finset.mem_biUnion] at hi
      rcases hi with ⟨ℓ, hℓ, hiℓ⟩
      rw [Finset.mem_Ico] at hℓ
      have ha : n₁ ≤ ℓ * L := hn₁_le_q₁.trans (Nat.mul_le_mul_right L hℓ.1)
      have hb : (ℓ + 1) * L ≤ n₂ :=
        (Nat.mul_le_mul_right L (Nat.succ_le_of_lt hℓ.2)).trans (Nat.div_mul_le_self n₂ L)
      exact intervalSet_subset_intervalSet ha hb hiℓ
    have hsum_groups : ((Finset.Ico q₁ q₂).card : ℝ) * M.reassignCostThreshold ≤
        ∑ i ∈ intervalSet N n₁ n₂, M'.expectedArmCost y' k i := by
      have h1 : ((Finset.Ico q₁ q₂).card : ℝ) * M.reassignCostThreshold =
          ∑ _ℓ ∈ Finset.Ico q₁ q₂, M.reassignCostThreshold := by simp
      have h2 : ∑ _ℓ ∈ Finset.Ico q₁ q₂, M.reassignCostThreshold ≤
          ∑ ℓ ∈ Finset.Ico q₁ q₂, ∑ i ∈ intervalSet N (ℓ * L) ((ℓ + 1) * L),
            M'.expectedArmCost y' k i := by
        refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
        have hℓ_lt : ℓ < N / L := lt_of_lt_of_le (Finset.mem_Ico.mp hℓ).2
          (Nat.div_le_div_right hn2N)
        exact M.interval_cost_ge_after_reassign hy ℓ hℓ_lt hkM
      have h3 : (∑ ℓ ∈ Finset.Ico q₁ q₂, ∑ i ∈ intervalSet N (ℓ * L) ((ℓ + 1) * L),
          M'.expectedArmCost y' k i) =
          ∑ i ∈ (Finset.Ico q₁ q₂).biUnion (fun ℓ ↦ intervalSet N (ℓ * L) ((ℓ + 1) * L)),
            M'.expectedArmCost y' k i :=
        (Finset.sum_biUnion hI_disj).symm
      have h4 : (∑ i ∈ (Finset.Ico q₁ q₂).biUnion (fun ℓ ↦ intervalSet N (ℓ * L) ((ℓ + 1) * L)),
          M'.expectedArmCost y' k i) ≤
          ∑ i ∈ intervalSet N n₁ n₂, M'.expectedArmCost y' k i :=
        Finset.sum_le_sum_of_subset_of_nonneg hI_union_sub fun i _ _ ↦
          M'.expectedArmCost_nonneg hy'.nonneg k i
      linarith
    have hnat_gap : n₂ - n₁ ≤ ((q₂ - q₁) + 2) * L := by
      have hrhs : ((q₂ - q₁) + 2) * L = (q₂ - q₁) * L + 2 * L := by ring
      have h2L : 2 * L = L + L := by ring
      rw [hrhs, h2L]
      rcases le_or_gt q₁ q₂ with hq12 | hq12
      · have hmul : (q₂ + 1) * L = (q₂ - q₁) * L + q₁ * L + L := by
          rw [← add_mul, Nat.sub_add_cancel hq12, add_mul, one_mul]
        omega
      · have hmul : (q₂ + 1) * L ≤ q₁ * L := Nat.mul_le_mul_right L hq12
        omega
    have hreal_gap : (n₂ : ℝ) - n₁ ≤ (((Finset.Ico q₁ q₂).card : ℝ) + 2) * (L : ℝ) := by
      have h1 : ((n₂ - n₁ : ℕ) : ℝ) = (n₂ : ℝ) - n₁ := Nat.cast_sub hn12
      have h2 : (((q₂ - q₁ : ℕ) : ℝ) + 2) * (L : ℝ) = (((q₂ - q₁ + 2) * L : ℕ) : ℝ) := by
        push_cast; ring
      rw [Nat.card_Ico, ← h1, h2]
      exact Nat.cast_le.mpr hnat_gap
    have hLreal : (0 : ℝ) < L := Nat.cast_pos.mpr hLpos
    have hslope_le : M.reassignSlope ≤ M.reassignCostThreshold / (L : ℝ) :=
      min_le_right _ _
    have hlin1 : M.reassignSlope * ((n₂ : ℝ) - n₁) ≤
        (M.reassignCostThreshold / (L : ℝ)) * (((Finset.Ico q₁ q₂).card : ℝ) + 2) * (L : ℝ) := by
      calc
        M.reassignSlope * ((n₂ : ℝ) - n₁)
            ≤ (M.reassignCostThreshold / (L : ℝ)) * ((n₂ : ℝ) - n₁) :=
              mul_le_mul_of_nonneg_right hslope_le hnn_diff
        _ ≤ (M.reassignCostThreshold / (L : ℝ)) *
              ((((Finset.Ico q₁ q₂).card : ℝ) + 2) * (L : ℝ)) :=
              mul_le_mul_of_nonneg_left hreal_gap
                (div_nonneg M.reassignCostThreshold_pos.le hLreal.le)
        _ = (M.reassignCostThreshold / (L : ℝ)) *
              (((Finset.Ico q₁ q₂).card : ℝ) + 2) * (L : ℝ) := by ring
    have hlin2 :
        (M.reassignCostThreshold / (L : ℝ)) * (((Finset.Ico q₁ q₂).card : ℝ) + 2) * (L : ℝ) -
          M.reassignIntercept = ((Finset.Ico q₁ q₂).card : ℝ) * M.reassignCostThreshold := by
      rw [reassignIntercept]
      field_simp [hLreal.ne']
      ring
    linarith
  · simp only [remainingBudget_def, hk, ↓reduceIte,
      card_prefixSet (hn12.trans hn2N), card_prefixSet hn2N, hbud]
    have hcost_mono : M'.subsetExpectedCost y' k (prefixSet N n₁) ≤
        M'.subsetExpectedCost y' k (prefixSet N n₂) :=
      M'.subsetExpectedCost_mono hy'.nonneg k hsub
    have hslope_le : M.reassignSlope ≤ M.budget k / 3 :=
      (min_le_left _ _).trans (div_le_div_of_nonneg_right (M.αMin_le_budget k) (by norm_num))
    have hlin : M.reassignSlope * ((n₂ : ℝ) - n₁) ≤ (M.budget k / 3) * ((n₂ : ℝ) - n₁) :=
      mul_le_mul_of_nonneg_right hslope_le hnn_diff
    linarith [M.reassignIntercept_pos]

/-- **Lemma `lem:positiveC` (minimum remaining budget decrease)**:
After applying Algorithm 1 ID reassignment, for any `0 ≤ n₁ ≤ n₂ ≤ N`,
$$\overline{C}^*([n_1]) - \overline{C}^*([n_2]) \ge \eta_c (n_2 - n_1) - M_c.$$ -/
theorem remainingBudgetMin_sub_ge (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    (hy : M.IsLPFeasible y) {n₁ n₂ : ℕ} (hn12 : n₁ ≤ n₂) (hn2N : n₂ ≤ N) :
    M.reassignSlope * ((n₂ : ℝ) - n₁) - M.reassignIntercept ≤
      (M.reindex (M.reassignPerm y hy)).remainingBudgetMin
          (lpSolReindex y (M.reassignPerm y hy)) (prefixSet N n₁) -
        (M.reindex (M.reassignPerm y hy)).remainingBudgetMin
          (lpSolReindex y (M.reassignPerm y hy)) (prefixSet N n₂) := by
  set M' := M.reindex (M.reassignPerm y hy)
  set y' := lpSolReindex y (M.reassignPerm y hy)
  obtain ⟨k₁, _, hk₁⟩ := (Finset.univ : Finset (Fin K)).exists_mem_eq_inf'
    ⟨0, Finset.mem_univ 0⟩ (fun k ↦ M'.remainingBudget y' k (prefixSet N n₁))
  have hmin₁ : M'.remainingBudgetMin y' (prefixSet N n₁) =
      M'.remainingBudget y' k₁ (prefixSet N n₁) := by
    rw [remainingBudgetMin, ← hk₁]
  have hmin₂ : M'.remainingBudgetMin y' (prefixSet N n₂) ≤
      M'.remainingBudget y' k₁ (prefixSet N n₂) :=
    M'.remainingBudgetMin_le y' (prefixSet N n₂) k₁
  calc
    M.reassignSlope * ((n₂ : ℝ) - n₁) - M.reassignIntercept
        ≤ M'.remainingBudget y' k₁ (prefixSet N n₁) -
            M'.remainingBudget y' k₁ (prefixSet N n₂) :=
          M.remainingBudget_sub_ge hy hn12 hn2N k₁
    _ ≤ M'.remainingBudget y' k₁ (prefixSet N n₁) -
            M'.remainingBudgetMin y' (prefixSet N n₂) :=
          sub_le_sub_left hmin₂ _
    _ = M'.remainingBudgetMin y' (prefixSet N n₁) -
            M'.remainingBudgetMin y' (prefixSet N n₂) := by rw [hmin₁]

end Reassignment

end WCMDP

end Papers.arxiv_2502_06072



