module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krause, Lars Gottesbüren, Nikolai
   Maas, "Deterministic Parallel High-Quality Hypergraph Partitioning", arXiv:2504.12013v2,
   https://arxiv.org/abs/2504.12013v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2504_12013.Defs

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.List.Perm.Basic
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Rebalancing for Jet Refinement

This module formalizes Section 3.3 (`Deterministic Rebalancing`, `main.tex:479-503`) of
Krause–Gottesbüren–Maas, *Deterministic Parallel High-Quality Hypergraph Partitioning*
(`arXiv:2504.12013`).

## Main definitions

- `Papers.«arxiv-2504.12013».rebalPriority`: vertex priority `gain / c(v)` for `gain < 0` and
  `gain * c(v)` for `gain ≥ 0` (`main.tex:487`).
- `Papers.«arxiv-2504.12013».WeightedHypergraph.deadzoneSize`, `deadzoneThreshold`, `InDeadzone`,
  `IsValidRebalTarget`, `IsRebalEligibleWeight`: deadzone below `L_max`, eligible target blocks,
  and the `3/2`-excess vertex weight filter (`main.tex:485, 497-501`).
- `Papers.«arxiv-2504.12013».prefixWeight`, `binarySearchLowerBound`, `selectMinimalPrefix`:
  prefix-sum weights and executable binary search finding the minimal prefix restoring block
  balance (`main.tex:493`).
- `Papers.«arxiv-2504.12013».RebalOrderKey`, `rebalSort`: deterministic sorting by descending
  rebalancing priority and ascending vertex ID using `Cslib.Algorithms.Lean.TimeM.mergeSort`
  (`main.tex:493`).

## Main results

- `Papers.«arxiv-2504.12013».rebalPriority_lt_of_neg_of_nonneg`, `rebalPriority_mono_gain`,
  `rebalPriority_neg_mono_weight`, `rebalPriority_pos_mono_weight`: order properties of
  weight-aware rebalancing priority.
- `Papers.«arxiv-2504.12013».WeightedHypergraph.weightFilter_anti_overshoot`: any vertex excluded
  by the `3/2`-excess weight filter would decrease its source block weight strictly below average
  block weight (`main.tex:501`).
- `Papers.«arxiv-2504.12013».binarySearchLowerBound_spec` and `selectMinimalPrefix_spec`:
  exactness and minimality of binary search over monotone prefix sums (`main.tex:493`).
- `Papers.«arxiv-2504.12013».WeightedHypergraph.selectMinimalPrefix_restores_balance` and
  `selectMinimalPrefix_minimal`: moving the binary-searched prefix restores the `L_max` balance
  constraint, and no strictly shorter prefix does.
- `Papers.«arxiv-2504.12013».WeightedHypergraph.selectMinimalPrefix_lands_in_deadzone`: when the
  final moved vertex has weight at most the deadzone size, the source block lands strictly inside
  the deadzone and is excluded as a subsequent target block (`main.tex:499`).
- `Papers.«arxiv-2504.12013».rebalSort_perm_invariant`: deterministic invariance under any input
  permutation of vertices.
-/

public section

namespace Papers.arxiv_2504_12013

open scoped Finset

/-! ### Rebalancing Priority Function (`main.tex:487`) -/

/-- Rebalancing priority of a vertex with move gain `g` and vertex weight `w`:
`g / w` when `g < 0`, and `g * w` when `g ≥ 0` (`main.tex:487`). -/
def rebalPriority (g : ℤ) (w : ℕ) : ℚ :=
  if g < 0 then (g : ℚ) / (w : ℚ) else (g : ℚ) * (w : ℚ)

/-- Every non-negative gain move strictly outranks every negative gain move (for `w₁ > 0`). -/
theorem rebalPriority_lt_of_neg_of_nonneg {g₁ g₂ : ℤ} {w₁ w₂ : ℕ}
    (hw₁ : 0 < w₁) (hg₁ : g₁ < 0) (hg₂ : 0 ≤ g₂) :
    rebalPriority g₁ w₁ < rebalPriority g₂ w₂ := by
  unfold rebalPriority
  have hg₂' : ¬ g₂ < 0 := not_lt.mpr hg₂
  simp only [hg₁, hg₂', ↓reduceIte]
  have hneg : (g₁ : ℚ) / (w₁ : ℚ) < 0 :=
    div_neg_of_neg_of_pos (by exact_mod_cast hg₁) (by exact_mod_cast hw₁)
  have hnonneg : (0 : ℚ) ≤ (g₂ : ℚ) * (w₂ : ℚ) :=
    mul_nonneg (by exact_mod_cast hg₂) (Nat.cast_nonneg _)
  linarith

/-- For fixed positive vertex weight `w`, `rebalPriority` is monotone in move gain `g`. -/
theorem rebalPriority_mono_gain {g₁ g₂ : ℤ} {w : ℕ} (hw : 0 < w) (hg : g₁ ≤ g₂) :
    rebalPriority g₁ w ≤ rebalPriority g₂ w := by
  by_cases h1 : g₁ < 0
  · by_cases h2 : g₂ < 0
    · unfold rebalPriority
      simp only [h1, h2, ↓reduceIte]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hg) (Nat.cast_nonneg _)
    · exact le_of_lt (rebalPriority_lt_of_neg_of_nonneg hw h1 (not_lt.mp h2))
  · have h2 : ¬ g₂ < 0 := by omega
    unfold rebalPriority
    simp only [h1, h2, ↓reduceIte]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (Nat.cast_nonneg _)

/-- For fixed negative gain `g < 0`, heavier vertices have higher priority (less quality penalty
per unit weight moved, `main.tex:487-489`). -/
theorem rebalPriority_neg_mono_weight {g : ℤ} {w₁ w₂ : ℕ} (hg : g < 0)
    (hw₁ : 0 < w₁) (hw : w₁ ≤ w₂) :
    rebalPriority g w₁ ≤ rebalPriority g w₂ := by
  unfold rebalPriority
  simp only [hg, ↓reduceIte]
  have hw₁Q : (0 : ℚ) < (w₁ : ℚ) := by exact_mod_cast hw₁
  have hw₂Q : (0 : ℚ) < (w₂ : ℚ) := by exact_mod_cast lt_of_lt_of_le hw₁ hw
  have hgQ : (g : ℚ) < 0 := by exact_mod_cast hg
  rw [div_le_div_iff₀ hw₁Q hw₂Q]
  have hle : (w₁ : ℚ) ≤ (w₂ : ℚ) := by exact_mod_cast hw
  nlinarith

/-- For fixed non-negative gain `g ≥ 0`, heavier vertices have higher priority (`main.tex:487`). -/
theorem rebalPriority_pos_mono_weight {g : ℤ} {w₁ w₂ : ℕ} (hg : 0 ≤ g) (hw : w₁ ≤ w₂) :
    rebalPriority g w₁ ≤ rebalPriority g w₂ := by
  unfold rebalPriority
  have hg' : ¬ g < 0 := not_lt.mpr hg
  simp only [hg', ↓reduceIte]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hw) (by exact_mod_cast hg)

/-! ### Deadzone and Weight-Filter Predicates (`main.tex:485, 497-501`) -/

namespace WeightedHypergraph

section Deadzone

variable {V E : Type*} (H : WeightedHypergraph V E) {k : ℕ}

/-- Size `d · ε · ⌈c(V) / k⌉` of the rebalancing deadzone below `L_max` (`main.tex:497`). -/
noncomputable def deadzoneSize (k : ℕ) (ε d : ℝ) : ℝ :=
  d * ε * (H.avgBlockWeight k : ℝ)

/-- The deadzone size is fraction `d` of the balance slack `L_max - ⌈c(V) / k⌉`
(`main.tex:497`). -/
theorem deadzoneSize_eq_mul_slack (k : ℕ) (ε d : ℝ) :
    H.deadzoneSize k ε d = d * (H.maxBlockWeight k ε - (H.avgBlockWeight k : ℝ)) := by
  rw [deadzoneSize, H.maxBlockWeight_eq_add_mul]
  ring

/-- Lower boundary `L_max - d · ε · ⌈c(V) / k⌉` of the rebalancing deadzone (`main.tex:498`). -/
noncomputable def deadzoneThreshold (k : ℕ) (ε d : ℝ) : ℝ :=
  H.maxBlockWeight k ε - H.deadzoneSize k ε d

/-- Algebraic form of the deadzone threshold: `L_max - d · ε · avg = (1 + (1 - d) ε) · avg`
(`main.tex:498`). -/
theorem deadzoneThreshold_eq_avg_mul (k : ℕ) (ε d : ℝ) :
    H.deadzoneThreshold k ε d = (1 + (1 - d) * ε) * (H.avgBlockWeight k : ℝ) := by
  rw [deadzoneThreshold, deadzoneSize, H.maxBlockWeight_eq_add_mul]
  ring

/-- A block `V_i` lies in the deadzone if it is not overloaded and its weight is at least
`L_max - d · ε · ⌈c(V) / k⌉` (`main.tex:498`). -/
def InDeadzone (ε d : ℝ) (π : V → Fin k) (i : Fin k) : Prop :=
  H.deadzoneThreshold k ε d ≤ (H.blockWeight π i : ℝ) ∧
    (H.blockWeight π i : ℝ) ≤ H.maxBlockWeight k ε

/-- A block `j` is an eligible rebalancing target for vertex `v` if `V_j` is strictly below the
deadzone threshold and remains balanced after adding `v` (`main.tex:485, 498`). -/
def IsValidRebalTarget (ε d : ℝ) (π : V → Fin k) (v : V) (j : Fin k) : Prop :=
  (H.blockWeight π j : ℝ) < H.deadzoneThreshold k ε d ∧
    ((H.blockWeight π j + H.vertexWeight v : ℕ) : ℝ) ≤ H.maxBlockWeight k ε

/-- Any block inside the deadzone is ineligible as a rebalancing target (`main.tex:498-499`). -/
theorem not_isValidRebalTarget_of_inDeadzone {ε d : ℝ} {π : V → Fin k} {j : Fin k}
    (hdz : H.InDeadzone ε d π j) (v : V) : ¬ H.IsValidRebalTarget ε d π v j := by
  intro hval
  linarith [hdz.1, hval.1]

/-- Exact integer form of the Jet vertex-weight eligibility filter (`main.tex:501`):
`c(v) ≤ (3/2) (c(V_{π(v)}) - ⌈c(V)/k⌉)`. -/
def IsRebalEligibleWeight (π : V → Fin k) (v : V) : Prop :=
  2 * (H.vertexWeight v : ℤ) ≤ 3 * ((H.blockWeight π (π v) : ℤ) - (H.avgBlockWeight k : ℤ))

/-- **Anti-overshoot property of the weight filter** (`main.tex:501`): if a vertex `v` exceeds
`(3/2)(c(V_{π(v)}) - ⌈c(V)/k⌉)`, then removing `v` strictly reduces its source block weight below
the average block weight `⌈c(V)/k⌉`. -/
theorem weightFilter_anti_overshoot {π : V → Fin k} {v : V}
    (hheavy : ¬ H.IsRebalEligibleWeight π v) :
    (H.blockWeight π (π v) : ℤ) - (H.vertexWeight v : ℤ) < (H.avgBlockWeight k : ℤ) := by
  unfold IsRebalEligibleWeight at hheavy
  omega

end Deadzone

end WeightedHypergraph

/-! ### Prefix Sums and Executable Binary Search (`main.tex:493`) -/

section PrefixBinarySearch

variable {V : Type*}

/-- Prefix sum `W[l] = ∑_{j < l} c(xs[j])` of vertex weights along list `xs` (`main.tex:493`). -/
def prefixWeight (c : V → ℕ) (xs : List V) (l : ℕ) : ℕ :=
  ((xs.take l).map c).sum

/-- Empty prefix has weight `0`. -/
@[simp]
theorem prefixWeight_zero (c : V → ℕ) (xs : List V) : prefixWeight c xs 0 = 0 := by
  simp [prefixWeight]

/-- Step relation for `prefixWeight` on a cons list. -/
@[simp]
theorem prefixWeight_cons_succ (c : V → ℕ) (a : V) (rest : List V) (l : ℕ) :
    prefixWeight c (a :: rest) (l + 1) = c a + prefixWeight c rest l := by
  simp [prefixWeight]

/-- Step relation for `prefixWeight` at valid index `l < xs.length`. -/
theorem prefixWeight_succ (c : V → ℕ) {xs : List V} {l : ℕ} (hl : l < xs.length) :
    prefixWeight c xs (l + 1) = prefixWeight c xs l + c xs[l] := by
  unfold prefixWeight
  rw [List.take_succ_eq_append_getElem hl, List.map_append, List.sum_append]
  simp

/-- `prefixWeight` is monotone in the prefix length `l`. -/
theorem prefixWeight_mono (c : V → ℕ) (xs : List V) : Monotone (prefixWeight c xs) := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih =>
    by_cases hlt : m < xs.length
    · rw [prefixWeight_succ c hlt]
      omega
    · have hge : xs.length ≤ m := not_lt.mp hlt
      unfold prefixWeight at ih ⊢
      rw [List.take_of_length_le hge] at ih
      rw [List.take_of_length_le (Nat.le_succ_of_le hge)]
      exact ih

/-- For a duplicate-free list `xs`, `prefixWeight c xs l` equals the `Finset` sum over
`(xs.take l).toFinset`. -/
theorem prefixWeight_eq_sum_toFinset [DecidableEq V] (c : V → ℕ) {xs : List V} (hnd : xs.Nodup)
    (l : ℕ) :
    prefixWeight c xs l = ∑ v ∈ (xs.take l).toFinset, c v := by
  unfold prefixWeight
  exact (List.sum_toFinset c hnd.take).symm

/-- Executable binary search returning the smallest index `p ∈ [lo, hi]` with `target ≤ f p`
for a monotone function `f : ℕ → ℕ` (`main.tex:493`). -/
def binarySearchLowerBound (f : ℕ → ℕ) (target lo hi : ℕ) : ℕ :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    if target ≤ f mid then
      binarySearchLowerBound f target lo mid
    else
      binarySearchLowerBound f target (mid + 1) hi
  else
    lo
termination_by hi - lo
decreasing_by
  · omega
  · omega

/-- Exactness and minimality of `binarySearchLowerBound` on any monotone function `f : ℕ → ℕ`. -/
theorem binarySearchLowerBound_spec {f : ℕ → ℕ} (hf : Monotone f) (target lo hi : ℕ)
    (hle : lo ≤ hi) (hhi : target ≤ f hi)
    (hlo : ∀ q < lo, f q < target) :
    let p := binarySearchLowerBound f target lo hi
    lo ≤ p ∧ p ≤ hi ∧ target ≤ f p ∧ ∀ q < p, f q < target := by
  fun_induction binarySearchLowerBound f target lo hi with
  | case1 lo hi hlt mid hmid ih =>
    have hmid_le : lo ≤ mid := by omega
    obtain ⟨h1, h2, h3, h4⟩ := ih hmid_le hmid hlo
    exact ⟨h1, le_trans h2 (by omega), h3, h4⟩
  | case2 lo hi hlt mid hmid ih =>
    have hmid_lt : f mid < target := Nat.lt_of_not_ge hmid
    have hlo' : ∀ q < mid + 1, f q < target := fun q hq ↦
      lt_of_le_of_lt (hf (by omega)) hmid_lt
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega) hhi hlo'
    exact ⟨le_trans (by omega) h1, h2, h3, h4⟩
  | case3 lo hi hnot =>
    have heq : lo = hi := by omega
    subst heq
    exact ⟨le_rfl, le_rfl, hhi, hlo⟩

/-- Minimal prefix length `p ≤ xs.length` whose cumulative vertex weight is at least `deficit`,
computed via `binarySearchLowerBound` (`main.tex:493`). -/
def selectMinimalPrefix (c : V → ℕ) (xs : List V) (deficit : ℕ) : ℕ :=
  binarySearchLowerBound (prefixWeight c xs) deficit 0 xs.length

/-- Exactness and strict minimality of `selectMinimalPrefix` (`main.tex:493`). -/
theorem selectMinimalPrefix_spec (c : V → ℕ) (xs : List V) (deficit : ℕ)
    (htotal : deficit ≤ prefixWeight c xs xs.length) :
    let p := selectMinimalPrefix c xs deficit
    p ≤ xs.length ∧ deficit ≤ prefixWeight c xs p ∧
      ∀ q < p, prefixWeight c xs q < deficit := by
  have h := binarySearchLowerBound_spec (prefixWeight_mono c xs) deficit 0 xs.length
    (Nat.zero_le _) htotal (fun q hq ↦ absurd hq (Nat.not_lt_zero q))
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

end PrefixBinarySearch

/-! ### Balance Restoration and Deadzone Landing (`main.tex:493-500`) -/

namespace WeightedHypergraph

section RebalanceGuarantees

variable {V E : Type*} (H : WeightedHypergraph V E) {k : ℕ}

/-- **Balance restoration by minimal prefix selection** (`main.tex:493`): given an overloaded block
`V_s` and a duplicate-free list `xs` of eligible vertices in `V_s` whose total weight covers the
integer deficit `⌈c(V_s) - L_max⌉₊`, removing the binary-searched prefix `xs.take p` restores the
balance constraint `c(V_s \ moved) ≤ L_max`. -/
theorem selectMinimalPrefix_restores_balance [DecidableEq V] {ε : ℝ} {π : V → Fin k} {s : Fin k}
    {xs : List V} (hnd : xs.Nodup) (hsub : ∀ v ∈ xs, v ∈ H.block π s)
    (htotal : ⌈(H.blockWeight π s : ℝ) - H.maxBlockWeight k ε⌉₊ ≤
      prefixWeight H.vertexWeight xs xs.length) :
    let deficit := ⌈(H.blockWeight π s : ℝ) - H.maxBlockWeight k ε⌉₊
    let p := selectMinimalPrefix H.vertexWeight xs deficit
    (H.setVertexWeight (H.block π s \ (xs.take p).toFinset) : ℝ) ≤ H.maxBlockWeight k ε := by
  intro deficit p
  have hspec := selectMinimalPrefix_spec H.vertexWeight xs deficit htotal
  have htake_sub : (xs.take p).toFinset ⊆ H.block π s := fun v hv ↦
    hsub v (List.mem_of_mem_take (List.mem_toFinset.mp hv))
  have hsplit : H.setVertexWeight (H.block π s \ (xs.take p).toFinset) +
      H.setVertexWeight (xs.take p).toFinset = H.blockWeight π s := by
    rw [H.blockWeight_eq_setVertexWeight]
    exact H.setVertexWeight_sdiff_add htake_sub
  have hpref : H.setVertexWeight (xs.take p).toFinset = prefixWeight H.vertexWeight xs p := by
    rw [H.setVertexWeight_eq_sum]
    exact (prefixWeight_eq_sum_toFinset H.vertexWeight hnd p).symm
  have hceil : (H.blockWeight π s : ℝ) - H.maxBlockWeight k ε ≤ (deficit : ℝ) :=
    Nat.le_ceil _
  have hdef_le : (deficit : ℝ) ≤ (prefixWeight H.vertexWeight xs p : ℝ) := by
    exact_mod_cast hspec.2.1
  have hsplitR : (H.setVertexWeight (H.block π s \ (xs.take p).toFinset) : ℝ) +
      (prefixWeight H.vertexWeight xs p : ℝ) = (H.blockWeight π s : ℝ) := by
    rw [← hpref]
    exact_mod_cast hsplit
  linarith

/-- **Strict minimality of the binary-searched prefix** (`main.tex:493`): every strictly shorter
prefix `xs.take q` (`q < p`) leaves the overloaded block `V_s` above `L_max`. -/
theorem selectMinimalPrefix_minimal [DecidableEq V] {ε : ℝ} {π : V → Fin k} {s : Fin k}
    {xs : List V} (hnd : xs.Nodup) (hsub : ∀ v ∈ xs, v ∈ H.block π s)
    (htotal : ⌈(H.blockWeight π s : ℝ) - H.maxBlockWeight k ε⌉₊ ≤
      prefixWeight H.vertexWeight xs xs.length)
    {q : ℕ}
    (hq : q < selectMinimalPrefix H.vertexWeight xs
      ⌈(H.blockWeight π s : ℝ) - H.maxBlockWeight k ε⌉₊) :
    H.maxBlockWeight k ε < (H.setVertexWeight (H.block π s \ (xs.take q).toFinset) : ℝ) := by
  set deficit := ⌈(H.blockWeight π s : ℝ) - H.maxBlockWeight k ε⌉₊
  have hspec := selectMinimalPrefix_spec H.vertexWeight xs deficit htotal
  have hlt_nat : prefixWeight H.vertexWeight xs q < deficit := hspec.2.2 q hq
  have hlt_real : (prefixWeight H.vertexWeight xs q : ℝ) <
      (H.blockWeight π s : ℝ) - H.maxBlockWeight k ε := by
    by_contra hge
    push Not at hge
    have hceil_le : deficit ≤ prefixWeight H.vertexWeight xs q :=
      Nat.ceil_le.mpr hge
    omega
  have htake_sub : (xs.take q).toFinset ⊆ H.block π s := fun v hv ↦
    hsub v (List.mem_of_mem_take (List.mem_toFinset.mp hv))
  have hsplit : H.setVertexWeight (H.block π s \ (xs.take q).toFinset) +
      H.setVertexWeight (xs.take q).toFinset = H.blockWeight π s := by
    rw [H.blockWeight_eq_setVertexWeight]
    exact H.setVertexWeight_sdiff_add htake_sub
  have hpref : H.setVertexWeight (xs.take q).toFinset = prefixWeight H.vertexWeight xs q := by
    rw [H.setVertexWeight_eq_sum]
    exact (prefixWeight_eq_sum_toFinset H.vertexWeight hnd q).symm
  have hsplitR : (H.setVertexWeight (H.block π s \ (xs.take q).toFinset) : ℝ) +
      (prefixWeight H.vertexWeight xs q : ℝ) = (H.blockWeight π s : ℝ) := by
    rw [← hpref]
    exact_mod_cast hsplit
  linarith

/-- **Deadzone landing guarantee** (`main.tex:499-500`): when an overloaded block `V_s`
(`L_max < c(V_s)`) moves its minimal balancing prefix `xs.take p` and the last moved vertex
`xs[p - 1]` has weight at most `deadzoneSize`, the remaining weight of `V_s` lands strictly above
`deadzoneThreshold` (and at most `L_max`), preventing `V_s` from being chosen as a target block in
subsequent rounds. -/
theorem selectMinimalPrefix_lands_in_deadzone [DecidableEq V] {ε d : ℝ} {π : V → Fin k}
    {s : Fin k} {xs : List V} (hnd : xs.Nodup) (hsub : ∀ v ∈ xs, v ∈ H.block π s)
    (hover : H.maxBlockWeight k ε < (H.blockWeight π s : ℝ))
    (htotal : ⌈(H.blockWeight π s : ℝ) - H.maxBlockWeight k ε⌉₊ ≤
      prefixWeight H.vertexWeight xs xs.length)
    (hlast : ∀ (hlt : selectMinimalPrefix H.vertexWeight xs
        ⌈(H.blockWeight π s : ℝ) - H.maxBlockWeight k ε⌉₊ - 1 < xs.length),
      (H.vertexWeight xs[selectMinimalPrefix H.vertexWeight xs
        ⌈(H.blockWeight π s : ℝ) - H.maxBlockWeight k ε⌉₊ - 1] : ℝ) ≤ H.deadzoneSize k ε d) :
    let deficit := ⌈(H.blockWeight π s : ℝ) - H.maxBlockWeight k ε⌉₊
    let p := selectMinimalPrefix H.vertexWeight xs deficit
    H.deadzoneThreshold k ε d < (H.setVertexWeight (H.block π s \ (xs.take p).toFinset) : ℝ) ∧
      (H.setVertexWeight (H.block π s \ (xs.take p).toFinset) : ℝ) ≤ H.maxBlockWeight k ε := by
  intro deficit p
  refine ⟨?_, H.selectMinimalPrefix_restores_balance hnd hsub htotal⟩
  have hdef_pos : 0 < deficit := Nat.ceil_pos.mpr (by linarith)
  have hspec : p ≤ xs.length ∧ deficit ≤ prefixWeight H.vertexWeight xs p ∧
      ∀ q < p, prefixWeight H.vertexWeight xs q < deficit :=
    selectMinimalPrefix_spec H.vertexWeight xs deficit htotal
  have hp_pos : 0 < p := by
    by_contra hp0
    have hpz : p = 0 := by omega
    have hge := hspec.2.1
    rw [hpz, prefixWeight_zero] at hge
    omega
  have hp_sub_lt : p - 1 < xs.length := by omega
  have hmin_prev : H.maxBlockWeight k ε <
      (H.setVertexWeight (H.block π s \ (xs.take (p - 1)).toFinset) : ℝ) :=
    H.selectMinimalPrefix_minimal hnd hsub htotal (Nat.sub_lt hp_pos Nat.zero_lt_one)
  have hsplit_p : H.setVertexWeight (H.block π s \ (xs.take p).toFinset) +
      prefixWeight H.vertexWeight xs p = H.blockWeight π s := by
    have htake_sub : (xs.take p).toFinset ⊆ H.block π s := fun v hv ↦
      hsub v (List.mem_of_mem_take (List.mem_toFinset.mp hv))
    rw [prefixWeight_eq_sum_toFinset H.vertexWeight hnd p, ← H.setVertexWeight_eq_sum,
      H.blockWeight_eq_setVertexWeight]
    exact H.setVertexWeight_sdiff_add htake_sub
  have hsplit_prev : H.setVertexWeight (H.block π s \ (xs.take (p - 1)).toFinset) +
      prefixWeight H.vertexWeight xs (p - 1) = H.blockWeight π s := by
    have htake_sub : (xs.take (p - 1)).toFinset ⊆ H.block π s := fun v hv ↦
      hsub v (List.mem_of_mem_take (List.mem_toFinset.mp hv))
    rw [prefixWeight_eq_sum_toFinset H.vertexWeight hnd (p - 1), ← H.setVertexWeight_eq_sum,
      H.blockWeight_eq_setVertexWeight]
    exact H.setVertexWeight_sdiff_add htake_sub
  have hstep : prefixWeight H.vertexWeight xs p =
      prefixWeight H.vertexWeight xs (p - 1) + H.vertexWeight xs[p - 1] := by
    have heq : p = (p - 1) + 1 := by omega
    conv_lhs => rw [heq]
    exact prefixWeight_succ H.vertexWeight hp_sub_lt
  have hlast_le : (H.vertexWeight xs[p - 1] : ℝ) ≤ H.deadzoneSize k ε d :=
    hlast hp_sub_lt
  have hrem_rel : (H.setVertexWeight (H.block π s \ (xs.take p).toFinset) : ℝ) +
      (H.vertexWeight xs[p - 1] : ℝ) =
      (H.setVertexWeight (H.block π s \ (xs.take (p - 1)).toFinset) : ℝ) := by
    have hnat : H.setVertexWeight (H.block π s \ (xs.take p).toFinset) +
        H.vertexWeight xs[p - 1] =
        H.setVertexWeight (H.block π s \ (xs.take (p - 1)).toFinset) := by omega
    exact_mod_cast hnat
  unfold deadzoneThreshold
  linarith

end RebalanceGuarantees

end WeightedHypergraph

/-! ### Deterministic Priority Sorting for Rebalancing (`main.tex:491-493`) -/

section DeterministicRebalSort

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM

/-- Sort key for deterministic rebalancing (`main.tex:493`): descending priority (stored as
`-prio`) with ascending vertex-ID tie-breaking. -/
@[ext]
structure RebalOrderKey (V : Type) where
  /-- Negated rebalancing priority `-rebalPriority(g, w)`. -/
  negPrio : ℚ
  /-- Vertex identifier used for deterministic tie-breaking. -/
  vertex : V

namespace RebalOrderKey

variable {V : Type}

instance [DecidableEq V] : DecidableEq (RebalOrderKey V) := fun a b ↦
  if h1 : a.negPrio = b.negPrio then
    if h2 : a.vertex = b.vertex then
      isTrue (RebalOrderKey.ext h1 h2)
    else
      isFalse fun h ↦ h2 (congrArg vertex h)
  else
    isFalse fun h ↦ h1 (congrArg negPrio h)

/-- Lexicographic linear order on `RebalOrderKey V`: higher priority first, breaking ties by
smaller vertex ID. -/
instance [LinearOrder V] : LinearOrder (RebalOrderKey V) :=
  LinearOrder.lift' (fun a : RebalOrderKey V ↦ toLex (a.negPrio, a.vertex)) fun a b h ↦ by
    have h' : (a.negPrio, a.vertex) = (b.negPrio, b.vertex) := ofLex.injective h
    exact RebalOrderKey.ext (congrArg Prod.fst h') (congrArg Prod.snd h')

end RebalOrderKey

/-- Deterministically sort vertices by descending rebalancing priority (with vertex-ID
tie-breaking) using `Cslib.Algorithms.Lean.TimeM.mergeSort` (`main.tex:493`). -/
def rebalSort {V : Type} [LinearOrder V] (gainOf : V → ℤ) (weightOf : V → ℕ) (xs : List V) :
    TimeM ℕ (List V) := do
  let keyed := xs.map fun v ↦ RebalOrderKey.mk (-rebalPriority (gainOf v) (weightOf v)) v
  let sorted ← mergeSort keyed
  return sorted.map RebalOrderKey.vertex

/-- `rebalSort` returns a permutation of its input list. -/
theorem rebalSort_perm {V : Type} [LinearOrder V] (gainOf : V → ℤ) (weightOf : V → ℕ)
    (xs : List V) : List.Perm (rebalSort gainOf weightOf xs).ret xs := by
  let f : V → RebalOrderKey V := fun v ↦
    RebalOrderKey.mk (-rebalPriority (gainOf v) (weightOf v)) v
  have hret : (rebalSort gainOf weightOf xs).ret =
      (mergeSort (xs.map f)).ret.map RebalOrderKey.vertex := rfl
  rw [hret]
  have h1 := (mergeSort_perm (xs.map f)).map RebalOrderKey.vertex
  simpa [f, List.map_map, Function.comp_def] using h1

private theorem rebalSort_keyed_sorted {V : Type} [LinearOrder V] (gainOf : V → ℤ)
    (weightOf : V → ℕ) (xs : List V) :
    List.Pairwise (· ≤ ·)
      ((rebalSort gainOf weightOf xs).ret.map fun v ↦
        RebalOrderKey.mk (-rebalPriority (gainOf v) (weightOf v)) v) := by
  let f : V → RebalOrderKey V := fun v ↦
    RebalOrderKey.mk (-rebalPriority (gainOf v) (weightOf v)) v
  have hret : (rebalSort gainOf weightOf xs).ret =
      (mergeSort (xs.map f)).ret.map RebalOrderKey.vertex := rfl
  rw [hret, List.map_map]
  have hperm : List.Perm (mergeSort (xs.map f)).ret (xs.map f) := mergeSort_perm (xs.map f)
  have hmem : ∀ x ∈ (mergeSort (xs.map f)).ret, f x.vertex = x := fun x hx ↦ by
    rcases List.mem_map.mp (hperm.subset hx) with ⟨v, _, rfl⟩
    rfl
  have hmap_eq : ((mergeSort (xs.map f)).ret.map (f ∘ RebalOrderKey.vertex)) =
      (mergeSort (xs.map f)).ret := by
    calc (mergeSort (xs.map f)).ret.map (f ∘ RebalOrderKey.vertex)
        = (mergeSort (xs.map f)).ret.map id := List.map_congr_left fun x hx ↦ hmem x hx
      _ = (mergeSort (xs.map f)).ret := List.map_id _
  rw [hmap_eq]
  exact mergeSort_sorted (xs.map f)

/-- **Determinism of priority-sorted rebalancing selection** (`main.tex:491-493`): any two
permutations `xs₁, xs₂` of the eligible vertices in an overloaded block produce the exact same
sorted list and therefore the exact same selected prefix of rebalancing moves. -/
theorem rebalSort_perm_invariant {V : Type} [LinearOrder V] (gainOf : V → ℤ) (weightOf : V → ℕ)
    {xs₁ xs₂ : List V} (hperm : List.Perm xs₁ xs₂) :
    (rebalSort gainOf weightOf xs₁).ret = (rebalSort gainOf weightOf xs₂).ret := by
  let f : V → RebalOrderKey V := fun v ↦
    RebalOrderKey.mk (-rebalPriority (gainOf v) (weightOf v)) v
  have hinj : Function.Injective f := fun _ _ h ↦ congrArg RebalOrderKey.vertex h
  have hperm' : List.Perm (rebalSort gainOf weightOf xs₁).ret (rebalSort gainOf weightOf xs₂).ret :=
    (rebalSort_perm gainOf weightOf xs₁).trans
      (hperm.trans (rebalSort_perm gainOf weightOf xs₂).symm)
  have hkey : (rebalSort gainOf weightOf xs₁).ret.map f =
      (rebalSort gainOf weightOf xs₂).ret.map f :=
    (hperm'.map f).eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
      (rebalSort_keyed_sorted gainOf weightOf xs₁)
      (rebalSort_keyed_sorted gainOf weightOf xs₂)
  exact List.map_injective_iff.mpr hinj hkey

end DeterministicRebalSort

end Papers.arxiv_2504_12013
