module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiuyuan Cheng, Zheng Dong, Yao Xie, "Deep
   spatio-temporal point processes: Advances and new directions", arXiv:2504.06364 (v2),
   https://arxiv.org/abs/2504.06364v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete Space-Time Bernoulli Time Series and Granger Causality

Formalizes Section 3.7 (Eq. (8), lines 480–488) of Cheng, Dong, and Xie, *Deep
Spatio-temporal Point Processes: Advances and New Directions* (`arXiv:2504.06364v2`):

1. **Binary space-time event history and Bernoulli autoregressive conditional probability**:
   - `IsBinaryHistory`: $\omega_{jk} \in \{0, 1\}$ over discrete times $j \in \mathbb{Z}$ and
     spatial locations $k \in \mathrm{Fin}\,K$.
   - `bernConditionalProb`:
     $\mathbb{P}\{\omega_{jk} = 1 \mid \mathcal{H}_j\} = \beta_0 + \sum_{\ell=1}^K \sum_{1 \le i
     \le d} \beta_{k\ell i} \omega_{j-i,\ell}$ (Eq. (8)).
2. **Exact feasibility domain characterization**:
   - `IsFeasibleBernoulliParam`: $\beta_0 + \sum_{\ell,i} \min(\beta_{k\ell i}, 0) \ge 0$ and
     $\beta_0 + \sum_{\ell,i} \max(\beta_{k\ell i}, 0) \le 1$ for every $k$.
   - `bernConditionalProb_mem_Icc_iff_isFeasible`: proves via extremal binary histories
     (`minAttainingHistory`, `maxAttainingHistory`) that $\mathbb{P}\{\omega_{jk} = 1 \mid
     \mathcal{H}_j\} \in [0, 1]$ holds across all binary histories iff `IsFeasibleBernoulliParam`
     holds.
3. **Granger causality and discrete kernel connection**:
   - `bernConditionalProb_sub_flip_eq`: flipping a single historical lag $\omega_{j-i,\ell}$ from
     `0` to `1` shifts the conditional probability by exact $\beta_{k\ell i}$.
   - `granger_noncausal_iff`: location $\ell$ has zero Granger causal effect on location $k$ iff
     $\beta_{k\ell i} = 0$ for all lags $i \in \mathrm{Fin}\,d$.
   - `bernoulliTimeSeries_granger_witness`: concrete $K = 2, d = 2$ witness with excitatory and
     inhibitory interactions and strictly one-way Granger causality from location `0` to `1`.

## Main declarations

- `Papers.arxiv_2504_06364.IsBinaryHistory`,
  `Papers.arxiv_2504_06364.bernConditionalProb`,
  `Papers.arxiv_2504_06364.IsFeasibleBernoulliParam`,
  `Papers.arxiv_2504_06364.minAttainingHistory`,
  `Papers.arxiv_2504_06364.maxAttainingHistory`,
  `Papers.arxiv_2504_06364.bernConditionalProb_mem_Icc_iff_isFeasible`,
  `Papers.arxiv_2504_06364.bernConditionalProb_sub_flip_eq`,
  `Papers.arxiv_2504_06364.granger_noncausal_iff`,
  `Papers.arxiv_2504_06364.bernoulliTimeSeries_granger_witness`.

## Source correspondence

- `final.tex` (`arXiv:2504.06364v2`):
  - Section 3.7 (Eq. (8), lines 480–488).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_06364

/-! ### 1. Binary History and Bernoulli Autoregressive Model -/

section BernoulliModel

/-- Binary event history predicate $\omega_{jk} \in \{0, 1\}$ over discrete times
$j \in \mathbb{Z}$ and spatial locations $k \in \mathrm{Fin}\,K$. -/
def IsBinaryHistory {K : ℕ} (ω : ℤ → Fin K → ℝ) : Prop :=
  ∀ j : ℤ, ∀ k : Fin K, ω j k = 0 ∨ ω j k = 1

/-- Definitional characterization of `IsBinaryHistory`. -/
@[simp, grind =]
theorem isBinaryHistory_iff {K : ℕ} {ω : ℤ → Fin K → ℝ} :
    IsBinaryHistory ω ↔ ∀ j : ℤ, ∀ k : Fin K, ω j k = 0 ∨ ω j k = 1 := by
  exact Iff.rfl

/-- Every entry of a binary history is nonnegative. -/
theorem IsBinaryHistory.nonneg {K : ℕ} {ω : ℤ → Fin K → ℝ} (hω : IsBinaryHistory ω)
    (j : ℤ) (k : Fin K) : 0 ≤ ω j k := by
  rcases hω j k with h0 | h1
  · rw [h0]
  · rw [h1]; norm_num

/-- Every entry of a binary history is at most `1`. -/
theorem IsBinaryHistory.le_one {K : ℕ} {ω : ℤ → Fin K → ℝ} (hω : IsBinaryHistory ω)
    (j : ℤ) (k : Fin K) : ω j k ≤ 1 := by
  rcases hω j k with h0 | h1
  · rw [h0]; norm_num
  · rw [h1]

/-- Conditional occurrence probability
$\mathbb{P}\{\omega_{jk} = 1 \mid \mathcal{H}_t\} =
\beta_0 + \sum_{\ell=1}^K \sum_{1 \le i \le d} \beta_{k\ell i} \omega_{j-i,\ell}$
in the discrete space-time Bernoulli nonlinear time-series model with memory depth `d`. -/
def bernConditionalProb {K d : ℕ} (β₀ : ℝ) (β : Fin K → Fin K → Fin d → ℝ)
    (ω : ℤ → Fin K → ℝ) (j : ℤ) (k : Fin K) : ℝ :=
  β₀ + ∑ l : Fin K, ∑ i : Fin d, β k l i * ω (j - ((i : ℕ) + 1 : ℤ)) l

/-- Definitional unfolding of `bernConditionalProb`. -/
theorem bernConditionalProb_def {K d : ℕ} (β₀ : ℝ) (β : Fin K → Fin K → Fin d → ℝ)
    (ω : ℤ → Fin K → ℝ) :
    bernConditionalProb β₀ β ω = fun j k ↦
      β₀ + ∑ l : Fin K, ∑ i : Fin d, β k l i * ω (j - ((i : ℕ) + 1 : ℤ)) l := by
  rfl

/-- Pointwise evaluation of `bernConditionalProb`. -/
@[simp, grind =]
theorem bernConditionalProb_apply {K d : ℕ} (β₀ : ℝ) (β : Fin K → Fin K → Fin d → ℝ)
    (ω : ℤ → Fin K → ℝ) (j : ℤ) (k : Fin K) :
    bernConditionalProb β₀ β ω j k =
      β₀ + ∑ l : Fin K, ∑ i : Fin d, β k l i * ω (j - ((i : ℕ) + 1 : ℤ)) l := by
  rfl

/-- Discrete kernel interpretation of Eq. (8): when $\omega$ is a binary history,
`bernConditionalProb` equals baseline $\beta_0$ plus a sum over activated historical events
`ω (j - (i + 1)) l = 1` weighted by the discretized kernel coefficients `β k l i`. -/
theorem bernConditionalProb_eq_active_kernel_sum {K d : ℕ} (β₀ : ℝ)
    (β : Fin K → Fin K → Fin d → ℝ) {ω : ℤ → Fin K → ℝ} (hω : IsBinaryHistory ω)
    (j : ℤ) (k : Fin K) :
    bernConditionalProb β₀ β ω j k =
      β₀ + ∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin d ↦
        ω (j - ((p.2 : ℕ) + 1 : ℤ)) p.1 = 1), β k p.1 p.2 := by
  classical
  rw [bernConditionalProb_apply, Finset.sum_filter, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hω (j - ((i : ℕ) + 1 : ℤ)) l with h0 | h1
  · simp [h0]
  · simp [h1]

end BernoulliModel

/-! ### 2. Feasibility Domain and Granger Causality -/

section FeasibilityAndGranger

/-- Parameter feasibility condition ensuring that the discrete Bernoulli conditional probability
lies in $[0, 1]$ across all binary histories: for every location `k`, the worst-case inhibitory
sum is at least `0` and the worst-case excitatory sum is at most `1`. -/
def IsFeasibleBernoulliParam {K d : ℕ} (β₀ : ℝ) (β : Fin K → Fin K → Fin d → ℝ) : Prop :=
  ∀ k : Fin K,
    0 ≤ β₀ + ∑ l : Fin K, ∑ i : Fin d, min (β k l i) 0 ∧
    β₀ + ∑ l : Fin K, ∑ i : Fin d, max (β k l i) 0 ≤ 1

/-- Explicit binary history attaining the minimum conditional probability at time `0` and location
`k` by activating precisely the negative (inhibitory) lag coefficients `β k l i < 0`. -/
def minAttainingHistory {K d : ℕ} (β : Fin K → Fin K → Fin d → ℝ) (k : Fin K)
    (t : ℤ) (l : Fin K) : ℝ :=
  if h : 0 ≤ -t - 1 ∧ (-t - 1).toNat < d then
    if β k l ⟨(-t - 1).toNat, h.2⟩ < 0 then 1 else 0
  else 0

/-- `minAttainingHistory` takes values strictly in `{0, 1}`. -/
theorem isBinaryHistory_minAttainingHistory {K d : ℕ}
    (β : Fin K → Fin K → Fin d → ℝ) (k : Fin K) :
    IsBinaryHistory (minAttainingHistory β k) := by
  intro t l
  rw [minAttainingHistory]
  split_ifs <;> simp

/-- At time `0` and location `k`, `minAttainingHistory` attains the lower bound
$\beta_0 + \sum_{\ell, i} \min(\beta_{k\ell i}, 0)$. -/
theorem bernConditionalProb_minAttainingHistory {K d : ℕ}
    (β₀ : ℝ) (β : Fin K → Fin K → Fin d → ℝ) (k : Fin K) :
    bernConditionalProb β₀ β (minAttainingHistory β k) 0 k =
      β₀ + ∑ l : Fin K, ∑ i : Fin d, min (β k l i) 0 := by
  rw [bernConditionalProb_apply]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : -(0 - ((i : ℕ) + 1 : ℤ)) - 1 = (i : ℕ) := by omega
  have htoNat : (-(0 - ((i : ℕ) + 1 : ℤ)) - 1).toNat = (i : ℕ) := by
    rw [hsub, Int.toNat_natCast]
  have h : 0 ≤ -(0 - ((i : ℕ) + 1 : ℤ)) - 1 ∧ (-(0 - ((i : ℕ) + 1 : ℤ)) - 1).toNat < d := by
    omega
  rw [minAttainingHistory, dite_eq_left_of_eq_true (eq_true h)]
  simp only [htoNat, Fin.eta]
  split_ifs with hneg
  · rw [mul_one, min_eq_left hneg.le]
  · rw [mul_zero, min_eq_right (not_lt.mp hneg)]

/-- Explicit binary history attaining the maximum conditional probability at time `0` and location
`k` by activating precisely the positive (excitatory) lag coefficients `0 < β k l i`. -/
def maxAttainingHistory {K d : ℕ} (β : Fin K → Fin K → Fin d → ℝ) (k : Fin K)
    (t : ℤ) (l : Fin K) : ℝ :=
  if h : 0 ≤ -t - 1 ∧ (-t - 1).toNat < d then
    if 0 < β k l ⟨(-t - 1).toNat, h.2⟩ then 1 else 0
  else 0

/-- `maxAttainingHistory` takes values strictly in `{0, 1}`. -/
theorem isBinaryHistory_maxAttainingHistory {K d : ℕ}
    (β : Fin K → Fin K → Fin d → ℝ) (k : Fin K) :
    IsBinaryHistory (maxAttainingHistory β k) := by
  intro t l
  rw [maxAttainingHistory]
  split_ifs <;> simp

/-- At time `0` and location `k`, `maxAttainingHistory` attains the upper bound
$\beta_0 + \sum_{\ell, i} \max(\beta_{k\ell i}, 0)$. -/
theorem bernConditionalProb_maxAttainingHistory {K d : ℕ}
    (β₀ : ℝ) (β : Fin K → Fin K → Fin d → ℝ) (k : Fin K) :
    bernConditionalProb β₀ β (maxAttainingHistory β k) 0 k =
      β₀ + ∑ l : Fin K, ∑ i : Fin d, max (β k l i) 0 := by
  rw [bernConditionalProb_apply]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : -(0 - ((i : ℕ) + 1 : ℤ)) - 1 = (i : ℕ) := by omega
  have htoNat : (-(0 - ((i : ℕ) + 1 : ℤ)) - 1).toNat = (i : ℕ) := by
    rw [hsub, Int.toNat_natCast]
  have h : 0 ≤ -(0 - ((i : ℕ) + 1 : ℤ)) - 1 ∧ (-(0 - ((i : ℕ) + 1 : ℤ)) - 1).toNat < d := by
    omega
  rw [maxAttainingHistory, dite_eq_left_of_eq_true (eq_true h)]
  simp only [htoNat, Fin.eta]
  split_ifs with hpos
  · rw [mul_one, max_eq_left hpos.le]
  · rw [mul_zero, max_eq_right (not_lt.mp hpos)]

/-- Characterization of the feasible domain of the discrete space-time Bernoulli model:
`bernConditionalProb β₀ β ω j k ∈ [0, 1]` holds for every binary history `ω`, time `j`, and
location `k` iff `IsFeasibleBernoulliParam β₀ β` holds. -/
theorem bernConditionalProb_mem_Icc_iff_isFeasible {K d : ℕ}
    (β₀ : ℝ) (β : Fin K → Fin K → Fin d → ℝ) :
    (∀ ω, IsBinaryHistory ω → ∀ j k, bernConditionalProb β₀ β ω j k ∈ Set.Icc 0 1) ↔
      IsFeasibleBernoulliParam β₀ β := by
  constructor
  · intro h k
    have hmin := h (minAttainingHistory β k) (isBinaryHistory_minAttainingHistory β k) 0 k
    have hmax := h (maxAttainingHistory β k) (isBinaryHistory_maxAttainingHistory β k) 0 k
    rw [bernConditionalProb_minAttainingHistory] at hmin
    rw [bernConditionalProb_maxAttainingHistory] at hmax
    exact ⟨hmin.1, hmax.2⟩
  · intro hfeas ω hω j k
    rcases hfeas k with ⟨hlo, hhi⟩
    rw [bernConditionalProb_apply, Set.mem_Icc]
    constructor
    · refine le_trans hlo (add_le_add_right (Finset.sum_le_sum fun l _ ↦
        Finset.sum_le_sum fun i _ ↦ ?_) β₀)
      rcases hω (j - ((i : ℕ) + 1 : ℤ)) l with h0 | h1
      · simp [h0]
      · simp [h1]
    · refine le_trans (add_le_add_right (Finset.sum_le_sum fun l _ ↦
        Finset.sum_le_sum fun i _ ↦ ?_) β₀) hhi
      rcases hω (j - ((i : ℕ) + 1 : ℤ)) l with h0 | h1
      · simp [h0]
      · simp [h1]

/-- Updating historical occurrence $\omega_{j-(i+1), \ell}$ from `0` to `1` changes
`bernConditionalProb` at `(j, k)` by exact `β k l i`. -/
theorem bernConditionalProb_update_one_eq_update_zero_add {K d : ℕ}
    (β₀ : ℝ) (β : Fin K → Fin K → Fin d → ℝ) (ω : ℤ → Fin K → ℝ)
    (j : ℤ) (k l : Fin K) (i : Fin d) :
    bernConditionalProb β₀ β
        (Function.update ω (j - ((i : ℕ) + 1 : ℤ))
          (Function.update (ω (j - ((i : ℕ) + 1 : ℤ))) l 1)) j k =
      bernConditionalProb β₀ β
        (Function.update ω (j - ((i : ℕ) + 1 : ℤ))
          (Function.update (ω (j - ((i : ℕ) + 1 : ℤ))) l 0)) j k + β k l i := by
  rw [bernConditionalProb_apply, bernConditionalProb_apply]
  have houter :
      (∑ l' : Fin K, ∑ i' : Fin d,
        β k l' i' * Function.update ω (j - ((i : ℕ) + 1 : ℤ))
          (Function.update (ω (j - ((i : ℕ) + 1 : ℤ))) l 1)
          (j - ((i' : ℕ) + 1 : ℤ)) l') =
      (∑ l' : Fin K, ∑ i' : Fin d,
        β k l' i' * Function.update ω (j - ((i : ℕ) + 1 : ℤ))
          (Function.update (ω (j - ((i : ℕ) + 1 : ℤ))) l 0)
          (j - ((i' : ℕ) + 1 : ℤ)) l') + β k l i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    have hinner :
        (∑ i' : Fin d,
          β k l i' * Function.update ω (j - ((i : ℕ) + 1 : ℤ))
            (Function.update (ω (j - ((i : ℕ) + 1 : ℤ))) l 1)
            (j - ((i' : ℕ) + 1 : ℤ)) l) =
        (∑ i' : Fin d,
          β k l i' * Function.update ω (j - ((i : ℕ) + 1 : ℤ))
            (Function.update (ω (j - ((i : ℕ) + 1 : ℤ))) l 0)
            (j - ((i' : ℕ) + 1 : ℤ)) l) + β k l i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [Function.update_self, mul_one, mul_zero, zero_add]
      have herase :
          (∑ i' ∈ Finset.univ.erase i,
            β k l i' * Function.update ω (j - ((i : ℕ) + 1 : ℤ))
              (Function.update (ω (j - ((i : ℕ) + 1 : ℤ))) l 1)
              (j - ((i' : ℕ) + 1 : ℤ)) l) =
          ∑ i' ∈ Finset.univ.erase i,
            β k l i' * Function.update ω (j - ((i : ℕ) + 1 : ℤ))
              (Function.update (ω (j - ((i : ℕ) + 1 : ℤ))) l 0)
              (j - ((i' : ℕ) + 1 : ℤ)) l := by
        refine Finset.sum_congr rfl fun i' hi' ↦ ?_
        have hii' : i' ≠ i := Finset.ne_of_mem_erase hi'
        have hne : j - ((i' : ℕ) + 1 : ℤ) ≠ j - ((i : ℕ) + 1 : ℤ) := by omega
        rw [Function.update_of_ne hne, Function.update_of_ne hne]
      rw [herase, add_comm]
    have hrest :
        (∑ l' ∈ Finset.univ.erase l, ∑ i' : Fin d,
          β k l' i' * Function.update ω (j - ((i : ℕ) + 1 : ℤ))
            (Function.update (ω (j - ((i : ℕ) + 1 : ℤ))) l 1)
            (j - ((i' : ℕ) + 1 : ℤ)) l') =
        ∑ l' ∈ Finset.univ.erase l, ∑ i' : Fin d,
          β k l' i' * Function.update ω (j - ((i : ℕ) + 1 : ℤ))
            (Function.update (ω (j - ((i : ℕ) + 1 : ℤ))) l 0)
            (j - ((i' : ℕ) + 1 : ℤ)) l' := by
      refine Finset.sum_congr rfl fun l' hl' ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
      rcases eq_or_ne i' i with rfl | hii'
      · simp [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hl')]
      · have hne : j - ((i' : ℕ) + 1 : ℤ) ≠ j - ((i : ℕ) + 1 : ℤ) := by omega
        rw [Function.update_of_ne hne, Function.update_of_ne hne]
    rw [hinner, hrest]
    ring
  rw [houter]
  ring

/-- Single-lag causal contrast identity: flipping lag `i` at location `l` from `0` to `1` increases
the conditional probability at `(j, k)` by exact `β k l i`. -/
theorem bernConditionalProb_sub_flip_eq {K d : ℕ}
    (β₀ : ℝ) (β : Fin K → Fin K → Fin d → ℝ) (ω : ℤ → Fin K → ℝ)
    (j : ℤ) (k l : Fin K) (i : Fin d) :
    bernConditionalProb β₀ β
        (Function.update ω (j - ((i : ℕ) + 1 : ℤ))
          (Function.update (ω (j - ((i : ℕ) + 1 : ℤ))) l 1)) j k -
      bernConditionalProb β₀ β
        (Function.update ω (j - ((i : ℕ) + 1 : ℤ))
          (Function.update (ω (j - ((i : ℕ) + 1 : ℤ))) l 0)) j k = β k l i := by
  rw [bernConditionalProb_update_one_eq_update_zero_add, add_sub_cancel_left]

/-- Granger non-causality characterization: location `l` has zero Granger causal effect on
location `k` across all binary histories and lags iff every lag interaction coefficient
`β k l i` vanishes for `i : Fin d`. -/
theorem granger_noncausal_iff {K d : ℕ}
    (β₀ : ℝ) (β : Fin K → Fin K → Fin d → ℝ) (k l : Fin K) :
    (∀ ω, IsBinaryHistory ω → ∀ j (i : Fin d),
      bernConditionalProb β₀ β
        (Function.update ω (j - ((i : ℕ) + 1 : ℤ))
          (Function.update (ω (j - ((i : ℕ) + 1 : ℤ))) l 1)) j k =
      bernConditionalProb β₀ β
        (Function.update ω (j - ((i : ℕ) + 1 : ℤ))
          (Function.update (ω (j - ((i : ℕ) + 1 : ℤ))) l 0)) j k) ↔
      ∀ i : Fin d, β k l i = 0 := by
  constructor
  · intro h i
    have hzero : IsBinaryHistory (fun (_ : ℤ) (_ : Fin K) ↦ (0 : ℝ)) := fun _ _ ↦ Or.inl rfl
    have heq := h (fun _ _ ↦ 0) hzero 0 i
    rw [bernConditionalProb_update_one_eq_update_zero_add] at heq
    linarith
  · intro hβ ω _ j i
    rw [bernConditionalProb_update_one_eq_update_zero_add, hβ i, add_zero]

end FeasibilityAndGranger

/-! ### 3. Concrete Two-Location Granger Witness -/

section Witness

/-- Concrete `[Nontrivial]` witness for the discrete space-time Bernoulli time series on `K = 2`
locations and memory depth `d = 2`, featuring both excitatory (`> 0`) and inhibitory (`< 0`) lag
coefficients, verifying `IsFeasibleBernoulliParam`, conditional probabilities in `[0, 1]`, and
strictly one-way Granger causality from location `0` to location `1`. -/
theorem bernoulliTimeSeries_granger_witness :
    ∃ (β₀ : ℝ) (β : Fin 2 → Fin 2 → Fin 2 → ℝ),
      0 < β 1 0 0 ∧
      β 1 0 1 < 0 ∧
      IsFeasibleBernoulliParam β₀ β ∧
      (∀ ω, IsBinaryHistory ω → ∀ j k, bernConditionalProb β₀ β ω j k ∈ Set.Icc 0 1) ∧
      (∀ ω, IsBinaryHistory ω → ∀ j (i : Fin 2),
        bernConditionalProb β₀ β
          (Function.update ω (j - ((i : ℕ) + 1 : ℤ))
            (Function.update (ω (j - ((i : ℕ) + 1 : ℤ))) 1 1)) j 0 =
        bernConditionalProb β₀ β
          (Function.update ω (j - ((i : ℕ) + 1 : ℤ))
            (Function.update (ω (j - ((i : ℕ) + 1 : ℤ))) 1 0)) j 0) ∧
      ¬ (∀ ω, IsBinaryHistory ω → ∀ j (i : Fin 2),
        bernConditionalProb β₀ β
          (Function.update ω (j - ((i : ℕ) + 1 : ℤ))
            (Function.update (ω (j - ((i : ℕ) + 1 : ℤ))) 0 1)) j 1 =
        bernConditionalProb β₀ β
          (Function.update ω (j - ((i : ℕ) + 1 : ℤ))
            (Function.update (ω (j - ((i : ℕ) + 1 : ℤ))) 0 0)) j 1) := by
  let β₀ : ℝ := 1 / 4
  let β : Fin 2 → Fin 2 → Fin 2 → ℝ := fun k l i ↦
    match k, l, i with
    | 0, 0, 0 => 1 / 4
    | 0, 0, 1 => -1 / 8
    | 0, 1, _ => 0
    | 1, 0, 0 => 1 / 2
    | 1, 0, 1 => -1 / 8
    | 1, 1, 0 => 1 / 8
    | 1, 1, 1 => -1 / 16
  have hfeas : IsFeasibleBernoulliParam β₀ β := by
    rw [IsFeasibleBernoulliParam]
    intro k
    fin_cases k <;>
      simp only [Fin.sum_univ_two, Fin.isValue, β₀, β] <;>
      norm_num
  refine ⟨β₀, β, ?_, ?_, hfeas,
    (bernConditionalProb_mem_Icc_iff_isFeasible β₀ β).mpr hfeas, ?_, ?_⟩
  · norm_num [β]
  · norm_num [β]
  · rw [granger_noncausal_iff]
    intro i
    fin_cases i <;> rfl
  · rw [granger_noncausal_iff]
    push Not
    refine ⟨0, ?_⟩
    norm_num [β]

end Witness

end Papers.arxiv_2504_06364
