module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maneesha Papireddygari, Xintong Wang, Bo
   Waggoner, David M. Pennock, "Efficiency of Constant Log Utility Market Makers",
   arXiv:2510.12952, https://arxiv.org/abs/2510.12952. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12952.IntervalTree
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Basic.Real.Basic
import Papers.arxiv_2510_12952.CLUM
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval Securities, Query Lower Bound, and Interval-Market Oracle (Section 4)

This module formalizes Section 4 (`sec:examples`, `main.tex:713-925`, `1023-1027`) of
Papireddygari, Wang, Waggoner, and Pennock, *"Efficiency of Constant Log Utility Market Makers"*
(`arXiv:2510.12952`):

* Interval security updates and CLUM prices `C(q') - C(q)` (`main.tex:719-735`).
* **Section 4.2 Proposition** (`main.tex:741-743`): any deterministic query algorithm with only
  coordinate query access to `q : Fin N → ℝ` that correctly prices a single interval security
  under CLUM must make at least `N` queries in the worst case for `N ≥ 2` (`Ω(N)` lower bound).
  We also record `intervalPrice_all_outcomes_eq_one`, showing that the full-range interval
  `J = {0, ..., N - 1}` used in the paper's proof (`main.tex:759-774`) has constant price `1`,
  and prove the proposition cleanly using the single-outcome interval `J = {0}`.
* **Section 4.3 End-to-End Interval-Market Oracle** (`alg:bst_complete_full`,
  `alg:support_bst_complete_full`, `main.tex:779-925`): building on `IntervalTree`, proves the
  Fibonacci and `O(log k)` height bounds, `O(log k)` node-visit complexity and exactness of
  `intervalPurchase`, and exact `O(1)` `(q_max, s_{qmax})` query maintenance across arbitrary
  sequences of `U` interval purchases (`k ≤ 2U + 1`).
-/

public section

namespace Papers.arxiv_2510_12952

open Finset

section IntervalQueryLowerBound

/-- Share vector update after purchasing `val` shares of the interval security `J = [l, r]`
(`main.tex:721-729`). -/
def intervalUpdate {N : ℕ} (q : Fin N → ℝ) (l r : ℕ) (val : ℝ) (i : Fin N) : ℝ :=
  if l ≤ i.1 ∧ i.1 ≤ r then q i + val else q i

/-- CLUM price of purchasing one share of the interval security `J = [l, r]` (`main.tex:732`). -/
noncomputable def intervalPrice {N : ℕ} (C₀ : ℝ) (q : Fin N → ℝ) (l r : ℕ) : ℝ :=
  clumCost C₀ (intervalUpdate q l r 1) - clumCost C₀ q

/-- **Proof-level discrepancy witness** (`main.tex:759-774`): purchasing one share of the
all-outcomes interval `J = {0, ..., N - 1}` always has CLUM price identically `1`, regardless of
the market state `q` (contradicting the claim `P^A ≠ P^B` for `J = {1, ..., N}` at
`main.tex:774`). -/
theorem intervalPrice_all_outcomes_eq_one {N : ℕ} (hN : 0 < N) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (q : Fin N → ℝ) :
    intervalPrice C₀ q 0 (N - 1) = 1 := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  unfold intervalPrice
  have hupd : intervalUpdate q 0 (N - 1) 1 = fun i ↦ q i + 1 := by
    ext i
    unfold intervalUpdate
    have hi : 0 ≤ i.1 ∧ i.1 ≤ N - 1 := ⟨Nat.zero_le _, by omega⟩
    simp [hi]
  rw [hupd, clumCost_add_const hC₀]
  ring

/-- Deterministic adaptive query algorithm (decision tree) accessing coordinates of `q : Fin N → ℝ`
(`main.tex:741-748`). -/
inductive QueryAlgorithm (N : ℕ) (α : Type*) where
  /-- Terminate and return output `out`. -/
  | leaf (out : α)
  /-- Query coordinate `idx` of `q` and branch on its real value. -/
  | query (idx : Fin N) (next : ℝ → QueryAlgorithm N α)

/-- Output produced by `alg` on input `q`. -/
def QueryAlgorithm.eval {N : ℕ} {α : Type*} : QueryAlgorithm N α → (Fin N → ℝ) → α
  | .leaf out, _ => out
  | .query idx next, q => (next (q idx)).eval q

/-- Number of coordinate queries performed by `alg` on input `q`. -/
def QueryAlgorithm.queriesOn {N : ℕ} {α : Type*} : QueryAlgorithm N α → (Fin N → ℝ) → ℕ
  | .leaf _, _ => 0
  | .query idx next, q => 1 + (next (q idx)).queriesOn q

/-- Finset of coordinates read by `alg` on input `q`. -/
def QueryAlgorithm.readIndices {N : ℕ} {α : Type*} :
    QueryAlgorithm N α → (Fin N → ℝ) → Finset (Fin N)
  | .leaf _, _ => ∅
  | .query idx next, q => insert idx ((next (q idx)).readIndices q)

/-- The number of distinct queried coordinates is at most `queriesOn`. -/
theorem QueryAlgorithm.card_readIndices_le_queriesOn {N : ℕ} {α : Type*}
    (alg : QueryAlgorithm N α) (q : Fin N → ℝ) :
    (alg.readIndices q).card ≤ alg.queriesOn q := by
  induction alg with
  | leaf _ => simp [readIndices, queriesOn]
  | query idx next ih =>
    simp only [readIndices, queriesOn]
    exact (Finset.card_insert_le _ _).trans (by have := ih (q idx); omega)

/-- If two inputs agree on every coordinate read by `alg` on `q₁`, then `alg` returns the same
output on both (`main.tex:763-764`). -/
theorem QueryAlgorithm.eval_eq_of_agrees_on_readIndices {N : ℕ} {α : Type*}
    (alg : QueryAlgorithm N α) {q₁ q₂ : Fin N → ℝ}
    (hagree : ∀ i ∈ alg.readIndices q₁, q₁ i = q₂ i) :
    alg.eval q₁ = alg.eval q₂ := by
  induction alg with
  | leaf _ => rfl
  | query idx next ih =>
    have hidx : q₁ idx = q₂ idx := hagree idx (by simp [readIndices])
    simp only [eval, hidx]
    exact ih (q₂ idx) fun i hi ↦ hagree i (by
      simp only [readIndices, Finset.mem_insert]
      exact Or.inr (by rwa [hidx]))

/-- Product form of the CLUM invariant Equation (1): `∏ i, (C(q) - q_i) = C₀ ^ N`. -/
private theorem prod_clumCost_sub_eq {N : ℕ} [Nonempty (Fin N)] {C₀ : ℝ} (hC₀ : 0 < C₀)
    (q : Fin N → ℝ) :
    ∏ i : Fin N, (clumCost C₀ q - q i) = C₀ ^ N := by
  have hU := clumUtility_clumCost hC₀ q
  rw [clumUtility_eq, Fintype.card_fin] at hU
  have hN_ne : (N : ℝ) ≠ 0 := by
    have : 0 < N := Fin.pos_iff_nonempty.mpr inferInstance
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt this)
  have hsum : ∑ i : Fin N, Real.log (clumCost C₀ q - q i) = (N : ℝ) * Real.log C₀ := by
    have h1 := congrArg ((N : ℝ) * ·) hU
    rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul] at h1
    exact h1
  have hexp := congrArg Real.exp hsum
  rw [Real.exp_sum] at hexp
  have hprod : ∏ i : Fin N, Real.exp (Real.log (clumCost C₀ q - q i)) =
      ∏ i : Fin N, (clumCost C₀ q - q i) :=
    Finset.prod_congr rfl fun i _ ↦ Real.exp_log (clumCost_sub_pos hC₀ q i)
  rw [hprod, Real.exp_nat_mul, Real.exp_log hC₀] at hexp
  exact hexp

/-- **Section 4.2 Proposition** (`main.tex:741-743`):
Given only query access to entries of `q : Fin N → ℝ`, pricing the single interval security
`J = {0}` under CLUM has deterministic query complexity at least `N` (`Ω(N)`) for every `N ≥ 2`
and `C₀ > 0` (even when restricted to integral share vectors `q : Fin N → ℕ`). -/
theorem intervalPrice_query_complexity_ge_N {N : ℕ} (hN : 2 ≤ N) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (alg : QueryAlgorithm N ℝ)
    (hcorrect : ∀ q : Fin N → ℕ,
      alg.eval (fun i ↦ (q i : ℝ)) = intervalPrice C₀ (fun i ↦ (q i : ℝ)) 0 0) :
    ∃ q : Fin N → ℕ, N ≤ alg.queriesOn (fun i ↦ (q i : ℝ)) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  by_contra hlt
  push Not at hlt
  have h0 : alg.queriesOn (fun _ : Fin N ↦ (0 : ℝ)) < N := by
    simpa using hlt (fun _ ↦ 0)
  have hcard : (alg.readIndices (fun _ : Fin N ↦ (0 : ℝ))).card < Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    exact (alg.card_readIndices_le_queriesOn _).trans_lt h0
  obtain ⟨j, hj_not⟩ : ∃ j : Fin N, j ∉ alg.readIndices (fun _ : Fin N ↦ (0 : ℝ)) := by
    by_contra hall
    push Not at hall
    have huniv : alg.readIndices (fun _ : Fin N ↦ (0 : ℝ)) = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr hall
    rw [huniv, Finset.card_univ] at hcard
    exact lt_irrefl _ hcard
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let q0 : Fin N → ℝ := fun _ ↦ 0
  set PA : ℝ := intervalPrice C₀ q0 0 0
  have hupd0 : intervalUpdate q0 0 0 1 = Function.update q0 i0 1 := by
    ext i
    unfold intervalUpdate
    by_cases h : i = i0
    · subst h; simp [i0, q0]
    · have hi : i.1 ≠ 0 := fun hz ↦ h (Fin.ext hz)
      simp [h, hi]
  have hPA_pos : 0 < PA := by
    unfold PA intervalPrice
    rw [hupd0]
    have hlt' : clumCost C₀ q0 < clumCost C₀ (Function.update q0 i0 1) :=
      clumCost_strictMono_of_lt hC₀
        (fun i ↦ by by_cases h : i = i0 <;> simp [h, q0])
        ⟨i0, by simp [q0]⟩
    linarith
  have hPA_lt_one : PA < 1 := by
    unfold PA intervalPrice
    rw [hupd0]
    have hlt' : clumCost C₀ (Function.update q0 i0 1) < clumCost C₀ (fun i ↦ q0 i + 1) :=
      clumCost_strictMono_of_lt hC₀
        (fun i ↦ by by_cases h : i = i0 <;> simp [h, q0])
        ⟨i1, by simp [hi01.symm, q0]⟩
    rw [clumCost_add_const hC₀] at hlt'
    linarith
  -- Any integer update at unread coordinate `j` must yield the same price `PA`.
  have hsame : ∀ d : ℕ, intervalPrice C₀ (Function.update q0 j (d : ℝ)) 0 0 = PA := by
    intro d
    let qNat : Fin N → ℕ := Function.update (fun _ ↦ 0) j d
    have hcast : (fun i : Fin N ↦ (qNat i : ℝ)) = Function.update q0 j (d : ℝ) := by
      ext i
      by_cases hi : i = j <;> simp [qNat, q0, hi]
    have h0_eq : alg.eval q0 = PA := by simpa [q0, PA] using hcorrect (fun _ ↦ 0)
    have hd_eq : alg.eval (Function.update q0 j (d : ℝ)) =
        intervalPrice C₀ (Function.update q0 j (d : ℝ)) 0 0 := by
      rw [← hcast]; exact hcorrect qNat
    have hagree : alg.eval q0 = alg.eval (Function.update q0 j (d : ℝ)) :=
      alg.eval_eq_of_agrees_on_readIndices fun i hi ↦ by
        have hne : i ≠ j := fun heq ↦ hj_not (heq ▸ hi)
        simp [q0, hne]
    linarith
  by_cases hj0 : j = i0
  · -- Case 1: `j = 0 ∈ J`. Choose `d` large so `P^B > 1 - C₀^N / d > P^A`.
    subst hj0
    set d : ℕ := max 2 (Nat.ceil (C₀ ^ N / (1 - PA)) + 1)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    have hd_gt : C₀ ^ N / (1 - PA) < (d : ℝ) := by
      have h1 : C₀ ^ N / (1 - PA) ≤ (Nat.ceil (C₀ ^ N / (1 - PA)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (C₀ ^ N / (1 - PA)) : ℝ) + 1 ≤ (d : ℝ) := by
        exact_mod_cast le_max_right 2 (Nat.ceil (C₀ ^ N / (1 - PA)) + 1)
      linarith
    set qB : Fin N → ℝ := Function.update q0 i0 (d : ℝ)
    set cB : ℝ := clumCost C₀ qB
    have hcB_gt_d : (d : ℝ) < cB := by
      have := lt_clumCost hC₀ qB i0
      simpa [qB] using this
    have hprod := prod_clumCost_sub_eq hC₀ qB
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)] at hprod
    have herase : ∏ i ∈ Finset.univ.erase i0, (cB - qB i) = cB ^ (N - 1) := by
      calc ∏ i ∈ Finset.univ.erase i0, (cB - qB i)
          = ∏ _i ∈ Finset.univ.erase i0, cB := Finset.prod_congr rfl fun i hi ↦ by
              have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
              simp [qB, q0, hne]
        _ = cB ^ (N - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
              Finset.card_univ, Fintype.card_fin]
    have hqBi0 : qB i0 = (d : ℝ) := by simp [qB]
    rw [hqBi0, herase] at hprod
    have hcB_pow : (d : ℝ) < cB ^ (N - 1) := by
      have h1 : (d : ℝ) ≤ (d : ℝ) ^ (N - 1) := le_self_pow₀ hd1 (by omega)
      have h2 : (d : ℝ) ^ (N - 1) < cB ^ (N - 1) :=
        pow_lt_pow_left₀ hcB_gt_d (by linarith) (by omega)
      linarith
    have hcB_sub_lt : cB - (d : ℝ) < 1 - PA := by
      have hpow_pos : 0 < cB ^ (N - 1) := pow_pos (by linarith) _
      have h1 : cB - (d : ℝ) = C₀ ^ N / cB ^ (N - 1) :=
        eq_div_of_mul_eq (ne_of_gt hpow_pos) hprod
      rw [h1, div_lt_iff₀ hpow_pos]
      have h2 : C₀ ^ N < (1 - PA) * (d : ℝ) := by
        have := (div_lt_iff₀ (sub_pos.mpr hPA_lt_one)).mp hd_gt
        linarith
      nlinarith
    have hupdB : intervalUpdate qB 0 0 1 i0 = (d : ℝ) + 1 := by
      simp [intervalUpdate, i0, qB]
    have hcB'_gt : (d : ℝ) + 1 < clumCost C₀ (intervalUpdate qB 0 0 1) := by
      rw [← hupdB]
      exact lt_clumCost hC₀ _ i0
    have hPB_gt : PA < intervalPrice C₀ qB 0 0 := by
      unfold intervalPrice
      linarith
    linarith [hsame d]
  · -- Case 2: `j ≠ 0`, so `j ∉ J`. Choose `d` large so `P^B < C₀^N / (d - 1) < P^A`.
    set d : ℕ := max 2 (Nat.ceil (C₀ ^ N / PA) + 2)
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
    have hd_sub_gt : C₀ ^ N / PA < (d : ℝ) - 1 := by
      have h1 : C₀ ^ N / PA ≤ (Nat.ceil (C₀ ^ N / PA) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (C₀ ^ N / PA) : ℝ) + 2 ≤ (d : ℝ) := by
        exact_mod_cast le_max_right 2 (Nat.ceil (C₀ ^ N / PA) + 2)
      linarith
    set qB : Fin N → ℝ := Function.update q0 j (d : ℝ)
    set qB' : Fin N → ℝ := intervalUpdate qB 0 0 1
    set cB' : ℝ := clumCost C₀ qB'
    have hqBj : qB j = (d : ℝ) := by simp [qB]
    have hqB'j : qB' j = (d : ℝ) := by
      have hjne : j.1 ≠ 0 := fun hz ↦ hj0 (Fin.ext hz)
      simp [qB', intervalUpdate, hjne, hqBj]
    have hqB'i0 : qB' i0 = 1 := by
      simp [qB', intervalUpdate, i0, qB, q0, Ne.symm hj0]
    have hcB_gt_d : (d : ℝ) < clumCost C₀ qB := by
      rw [← hqBj]; exact lt_clumCost hC₀ qB j
    have hcB'_gt_d : (d : ℝ) < cB' := by
      rw [← hqB'j]; exact lt_clumCost hC₀ qB' j
    have hprod := prod_clumCost_sub_eq hC₀ qB'
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)] at hprod
    have hi0_mem : i0 ∈ Finset.univ.erase j :=
      Finset.mem_erase.mpr ⟨Ne.symm hj0, Finset.mem_univ i0⟩
    rw [← Finset.mul_prod_erase _ _ hi0_mem] at hprod
    have hrest_ge : (1 : ℝ) ≤ ∏ i ∈ (Finset.univ.erase j).erase i0, (cB' - qB' i) := by
      have hprod_ge : ∀ s : Finset (Fin N), (∀ i ∈ s, (1 : ℝ) ≤ cB' - qB' i) →
          (1 : ℝ) ≤ ∏ i ∈ s, (cB' - qB' i) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro h
          rw [Finset.prod_insert ha]
          have h1 := h a (Finset.mem_insert_self a s)
          have h2 := ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx)
          nlinarith
      refine hprod_ge _ fun i hi ↦ ?_
      have hnei0 : i ≠ i0 := (Finset.mem_erase.mp hi).1
      have hnej : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hine : i.1 ≠ 0 := fun hz ↦ hnei0 (Fin.ext hz)
      have hqB'i : qB' i = 0 := by simp [qB', intervalUpdate, hine, qB, q0, hnej]
      rw [hqB'i, sub_zero]
      linarith
    rw [hqB'j, hqB'i0] at hprod
    have hcB'_sub_lt : cB' - (d : ℝ) < PA := by
      have h1 : (cB' - (d : ℝ)) * (cB' - 1) ≤ C₀ ^ N := by
        have hpos : 0 ≤ (cB' - (d : ℝ)) * (cB' - 1) := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hrest_ge hpos
        linarith
      have h2 : C₀ ^ N < PA * ((d : ℝ) - 1) := by
        linarith [(div_lt_iff₀ hPA_pos).mp hd_sub_gt]
      nlinarith
    have hPB_lt : intervalPrice C₀ qB 0 0 < PA := by
      unfold intervalPrice
      change cB' - clumCost C₀ qB < PA
      linarith
    linarith [hsame d]

/-- **Sharpness of `2 ≤ N` in Proposition 4 (`main.tex:741-743`)**: when `N = 1`, the only
nonempty interval security `J = {0}` covers all outcomes and hence has constant CLUM price `1`, so
a zero-query algorithm prices it exactly (`0 < 1 = N`). -/
theorem intervalPrice_N_one_zero_queries {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ alg : QueryAlgorithm 1 ℝ,
      (∀ q : Fin 1 → ℝ, alg.eval q = intervalPrice C₀ q 0 0) ∧
      (∀ q : Fin 1 → ℝ, alg.queriesOn q = 0) :=
  ⟨.leaf 1, fun q ↦ (intervalPrice_all_outcomes_eq_one one_pos hC₀ q).symm, fun _ ↦ rfl⟩

/-- Non-vacuity witness for `QueryAlgorithm`: reading all `N` coordinates in order computes any
function `f : (Fin N → ℝ) → α` in exactly `N` queries. -/
def readAllAlgorithm {N : ℕ} {α : Type*} (f : (Fin N → ℝ) → α) : QueryAlgorithm N α :=
  let rec go : (k : ℕ) → k ≤ N → (Fin N → ℝ) → QueryAlgorithm N α
    | 0, _, acc => .leaf (f acc)
    | k + 1, hk, acc =>
      let idx : Fin N := ⟨k, hk⟩
      .query idx fun v ↦ go k (Nat.le_of_succ_le hk) (Function.update acc idx v)
  go N le_rfl (fun _ ↦ 0)

/-- `readAllAlgorithm f` evaluates to `f q` using exactly `N` queries on every input `q`. -/
theorem readAllAlgorithm_spec {N : ℕ} {α : Type*} (f : (Fin N → ℝ) → α) (q : Fin N → ℝ) :
    (readAllAlgorithm f).eval q = f q ∧ (readAllAlgorithm f).queriesOn q = N := by
  have hgo : ∀ (k : ℕ) (hk : k ≤ N) (acc : Fin N → ℝ),
      (∀ i : Fin N, k ≤ i.1 → acc i = q i) →
      (readAllAlgorithm.go f k hk acc).eval q = f q ∧
      (readAllAlgorithm.go f k hk acc).queriesOn q = k := by
    intro k
    induction k with
    | zero =>
      intro hk acc hacc
      have heq : acc = q := funext fun i ↦ hacc i (Nat.zero_le _)
      simp [readAllAlgorithm.go, QueryAlgorithm.eval, QueryAlgorithm.queriesOn, heq]
    | succ k ih =>
      intro hk acc hacc
      have hnext := ih (Nat.le_of_succ_le hk)
          (Function.update acc ⟨k, hk⟩ (q ⟨k, hk⟩)) fun i hi ↦ by
        by_cases h : i = ⟨k, hk⟩
        · subst h; simp
        · have hgt : k + 1 ≤ i.1 := by
            have hne : i.1 ≠ k := fun heq ↦ h (Fin.ext heq)
            omega
          simp [h, hacc i hgt]
      simp only [readAllAlgorithm.go, QueryAlgorithm.eval, QueryAlgorithm.queriesOn, hnext.1,
        hnext.2, true_and]
      omega
  exact hgo N le_rfl (fun _ ↦ 0) (fun i hi ↦ by omega)

end IntervalQueryLowerBound

section IntervalTreeOracle

namespace IntervalTree

/-- Initialize the interval tree for outcome universe `{0, ..., N - 1}` (`main.tex:801-805`):
a single elementary interval `[0, N)` with value `0` (empty if `N = 0`). -/
def init (N : ℕ) : IntervalTree :=
  if N = 0 then .nil else mkNode 0 N 0 .nil .nil

/-- **`IntervalPurchase`** (`alg:bst_complete_full`, `main.tex:838-852`):
add `delta` shares to every outcome in `[l, r]` via `EnsureEndpointExists`, two `Split`s,
a single `O(1)` lazy increment on `T_mid`, and two `Merge`s. -/
def intervalPurchase (t : IntervalTree) (l r : ℕ) (delta : ℤ) : IntervalTree :=
  let t₁ := ensureEndpoint t l
  let t₂ := ensureEndpoint t₁ (r + 1)
  let (tL, tMR) := split t₂ l
  let (tM, tR) := split tMR (r + 1)
  merge (merge tL (addLazy delta tM)) tR

/-- Total node-visit cost of `intervalPurchase`. -/
def intervalPurchaseVisits (t : IntervalTree) (l r : ℕ) : ℕ :=
  let t₁ := ensureEndpoint t l
  let t₂ := ensureEndpoint t₁ (r + 1)
  let (tL, tMR) := split t₂ l
  let (tM, tR) := split tMR (r + 1)
  ensureEndpointVisits t l + ensureEndpointVisits t₁ (r + 1) +
    splitVisits t₂ l + splitVisits tMR (r + 1) +
    mergeVisits tL tM + mergeVisits (merge tL tM) tR

/-- Pointwise share count evaluated from a segment list. -/
def evalSegs : List (ℕ × ℕ × ℤ) → ℕ → ℤ
  | [], _ => 0
  | (k, e, v) :: rest, x => if k ≤ x ∧ x < e then v else evalSegs rest x

theorem evalSegs_append_left {lo mid : ℕ} {s₁ s₂ : List (ℕ × ℕ × ℤ)}
    (h1 : Contiguous lo mid s₁) {x : ℕ} (hx : lo ≤ x ∧ x < mid) :
    evalSegs (s₁ ++ s₂) x = evalSegs s₁ x := by
  induction s₁ generalizing lo with
  | nil => rw [contiguous_nil] at h1; omega
  | cons seg rest ih =>
    rcases seg with ⟨k, e, v⟩
    rcases contiguous_cons.mp h1 with ⟨rfl, hke, hrest⟩
    simp only [List.cons_append, evalSegs]
    split_ifs with h
    · rfl
    · exact ih hrest ⟨by omega, hx.2⟩

theorem evalSegs_append_right {lo mid hi : ℕ} {s₁ s₂ : List (ℕ × ℕ × ℤ)}
    (h1 : Contiguous lo mid s₁) (_h2 : Contiguous mid hi s₂) {x : ℕ} (hx : mid ≤ x ∧ x < hi) :
    evalSegs (s₁ ++ s₂) x = evalSegs s₂ x := by
  induction s₁ generalizing lo with
  | nil => rfl
  | cons seg rest ih =>
    rcases seg with ⟨k, e, v⟩
    rcases contiguous_cons.mp h1 with ⟨rfl, hke, hrest⟩
    have he_le : e ≤ mid := contiguous_le hrest
    simp only [List.cons_append, evalSegs]
    have hnot : ¬ (k ≤ x ∧ x < e) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    exact ih hrest

theorem evalSegs_splitSegAt {lo hi : ℕ} {s : List (ℕ × ℕ × ℤ)} (hc : Contiguous lo hi s)
    (key x : ℕ) : evalSegs (splitSegAt key s) x = evalSegs s x := by
  induction s generalizing lo with
  | nil => simp [splitSegAt_nil]
  | cons seg rest ih =>
    rcases seg with ⟨k, e, v⟩
    rcases contiguous_cons.mp hc with ⟨rfl, hke, hrest⟩
    rw [splitSegAt_cons]
    split_ifs with h
    · simp only [evalSegs]
      by_cases h1 : k ≤ x ∧ x < key
      · have h2 : k ≤ x ∧ x < e := ⟨h1.1, h1.2.trans h.2⟩
        simp [h1, h2]
      · by_cases h3 : key ≤ x ∧ x < e
        · have h2 : k ≤ x ∧ x < e := ⟨(le_of_lt h.1).trans h3.1, h3.2⟩
          simp [h3, h2]
        · have h2 : ¬ (k ≤ x ∧ x < e) := by omega
          simp [h1, h3, h2, ih hrest]
    · simp only [evalSegs]
      split_ifs
      · rfl
      · exact ih hrest

theorem evalSegs_shift (s : List (ℕ × ℕ × ℤ)) (d : ℤ) {lo hi : ℕ}
    (hc : Contiguous lo hi s) {x : ℕ} (hx : lo ≤ x ∧ x < hi) :
    evalSegs (s.map fun seg ↦ (seg.1, seg.2.1, seg.2.2 + d)) x = evalSegs s x + d := by
  induction s generalizing lo with
  | nil => rw [contiguous_nil] at hc; omega
  | cons seg rest ih =>
    rcases seg with ⟨k, e, v⟩
    rcases contiguous_cons.mp hc with ⟨rfl, hke, hrest⟩
    simp only [List.map_cons, evalSegs]
    split_ifs with h
    · rfl
    · exact ih hrest ⟨by omega, hx.2⟩

theorem contiguous_shift {lo hi : ℕ} {s : List (ℕ × ℕ × ℤ)} (hc : Contiguous lo hi s) (d : ℤ) :
    Contiguous lo hi (s.map fun seg ↦ (seg.1, seg.2.1, seg.2.2 + d)) := by
  induction s generalizing lo with
  | nil => exact hc
  | cons seg rest ih =>
    rcases seg with ⟨k, e, v⟩
    rcases contiguous_cons.mp hc with ⟨rfl, hke, hrest⟩
    exact contiguous_cons.mpr ⟨rfl, hke, ih hrest⟩

/-- **Fibonacci height bound**: any valid `IntervalTree` satisfies
`Nat.fib (t.height + 2) ≤ t.numNodes + 1`. -/
theorem fib_height_le_numNodes_add_one {t : IntervalTree} (ht : t.AVLValid) :
    Nat.fib (t.height + 2) ≤ t.numNodes + 1 := by
  induction t with
  | nil => simp only [height_nil, numNodes_nil]; decide
  | node k e v la mv mc h l r ihl ihr =>
    rcases avlValid_node.mp ht with ⟨hl, hr, hh, h12, h21, _⟩
    have hfl := ihl hl
    have hfr := ihr hr
    simp only [height_node, numNodes_node]
    rw [hh]
    rcases le_total l.height r.height with hle | hle
    · rw [max_eq_right hle]
      have hfib_le : Nat.fib (r.height + 1) ≤ Nat.fib (l.height + 2) :=
        Nat.fib_mono (by omega)
      have hfib_eq : Nat.fib (1 + r.height + 2) =
          Nat.fib (r.height + 1) + Nat.fib (r.height + 2) := by
        have : 1 + r.height + 2 = (r.height + 1) + 2 := by omega
        rw [this, Nat.fib_add_two]
      omega
    · rw [max_eq_left hle]
      have hfib_le : Nat.fib (l.height + 1) ≤ Nat.fib (r.height + 2) :=
        Nat.fib_mono (by omega)
      have hfib_eq : Nat.fib (1 + l.height + 2) =
          Nat.fib (l.height + 1) + Nat.fib (l.height + 2) := by
        have : 1 + l.height + 2 = (l.height + 1) + 2 := by omega
        rw [this, Nat.fib_add_two]
      omega

/-- **Logarithmic height bound** (`main.tex:824`): every valid `IntervalTree` satisfies
`t.height ≤ 2 * Nat.log 2 (t.numNodes + 1)` (`O(log k)` height). -/
theorem height_le_two_mul_log {t : IntervalTree} (ht : t.AVLValid) :
    t.height ≤ 2 * Nat.log 2 (t.numNodes + 1) := by
  by_contra hgt
  push Not at hgt
  set k := Nat.log 2 (t.numNodes + 1) + 1
  have hpow_gt : t.numNodes + 1 < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) _
  have hfib_sharp : ∀ m : ℕ, 1 ≤ m → 2 ^ m ≤ Nat.fib (2 * m + 1) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; decide
      · have ihm := ih (Nat.pos_of_ne_zero hm0)
        have hstep : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
        rw [hstep, Nat.fib_add_two]
        have hmono : Nat.fib (2 * m + 1) ≤ Nat.fib (2 * m + 1 + 1) := Nat.fib_mono (by omega)
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
        omega
  have h1 : 2 ^ k ≤ Nat.fib (2 * k + 1) := hfib_sharp k (by omega)
  have h2 : Nat.fib (2 * k + 1) ≤ Nat.fib (t.height + 2) := Nat.fib_mono (by omega)
  have h3 := fib_height_le_numNodes_add_one ht
  omega

/-- Exact correspondence between `segsMax` of a contiguous partition of `[0, N)` and the
global `(qMax, sQmax)` of the represented function `x ↦ evalSegs s x` on `Fin N`. -/
theorem segsMax_eq_max_and_count {N : ℕ} (hN : 0 < N) {s : List (ℕ × ℕ × ℤ)}
    (hc : Contiguous 0 N s) :
    ∃ mv mc, segsMax s = some (mv, mc) ∧
      (∀ i : Fin N, evalSegs s i.1 ≤ mv) ∧
      (∃ i : Fin N, evalSegs s i.1 = mv) ∧
      mc = (Finset.univ.filter fun i : Fin N ↦ evalSegs s i.1 = mv).card := by
  have hgen : ∀ (lo hi : ℕ) (_hlo : lo < hi) (l : List (ℕ × ℕ × ℤ)),
      Contiguous lo hi l →
      ∃ mv mc, segsMax l = some (mv, mc) ∧
        (∀ x, lo ≤ x → x < hi → evalSegs l x ≤ mv) ∧
        (∃ x, lo ≤ x ∧ x < hi ∧ evalSegs l x = mv) ∧
        mc = ((Finset.Ico lo hi).filter fun x ↦ evalSegs l x = mv).card := by
    intro lo hi hlo l
    induction l generalizing lo with
    | nil =>
      intro h; rw [contiguous_nil] at h; omega
    | cons seg rest ih =>
      rcases seg with ⟨k, e, v⟩
      intro h
      rcases contiguous_cons.mp h with ⟨rfl, hke, hrest⟩
      cases rest with
      | nil =>
        have heq : e = hi := contiguous_nil.mp hrest
        subst heq
        refine ⟨v, e - k, segsMax_singleton k e v, ?_, ?_, ?_⟩
        · intro x hx1 hx2; simp [evalSegs, hx1, hx2]
        · exact ⟨k, le_rfl, hke, by simp [evalSegs, hke]⟩
        · have hfilt : (Finset.Ico k e).filter (fun x ↦ evalSegs [(k, e, v)] x = v) =
              Finset.Ico k e := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_Ico, and_iff_left_iff_imp]
            intro hx; simp [evalSegs, hx.1, hx.2]
          rw [hfilt, Nat.card_Ico]
      | cons seg2 rest2 =>
        have he_lt_hi : e < hi := by
          rcases seg2 with ⟨k2, e2, v2⟩
          rcases contiguous_cons.mp hrest with ⟨rfl, hlt2, hrest2⟩
          have hle := contiguous_le hrest2
          omega
        obtain ⟨mv2, mc2, hsm2, hle2, ⟨x2, hx2a, hx2b, hx2v⟩, hcard2⟩ :=
          ih e he_lt_hi hrest
        have hsplit : Finset.Ico k hi = Finset.Ico k e ∪ Finset.Ico e hi :=
          (Finset.Ico_union_Ico_eq_Ico (le_of_lt hke) (le_of_lt he_lt_hi)).symm
        have hdisj : Disjoint (Finset.Ico k e) (Finset.Ico e hi) :=
          Finset.Ico_disjoint_Ico_consecutive k e hi
        have heval_lo : ∀ x, k ≤ x → x < e → evalSegs ((k, e, v) :: seg2 :: rest2) x = v := by
          intro x h1 h2; simp [evalSegs, h1, h2]
        have heval_hi : ∀ x, e ≤ x → x < hi →
            evalSegs ((k, e, v) :: seg2 :: rest2) x = evalSegs (seg2 :: rest2) x := by
          intro x h1 _
          have hnot : ¬ (k ≤ x ∧ x < e) := by omega
          simp [evalSegs, hnot]
        by_cases hgt1 : v > mv2
        · refine ⟨v, e - k, by simp [segsMax_cons, hsm2, combineMax_eq, hgt1], ?_,
            ⟨k, le_rfl, hke.trans he_lt_hi, heval_lo k le_rfl hke⟩, ?_⟩
          · intro x h1 h2
            by_cases hx : x < e
            · rw [heval_lo x h1 hx]
            · rw [heval_hi x (by omega) h2]; exact (hle2 x (by omega) h2).trans (le_of_lt hgt1)
          · rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
              (Finset.disjoint_filter_filter hdisj)]
            have h1 : (Finset.Ico k e).filter
                (fun x ↦ evalSegs ((k, e, v) :: seg2 :: rest2) x = v) = Finset.Ico k e := by
              ext x; simp only [Finset.mem_filter, Finset.mem_Ico, and_iff_left_iff_imp]
              intro hx; exact heval_lo x hx.1 hx.2
            have h2 : (Finset.Ico e hi).filter
                (fun x ↦ evalSegs ((k, e, v) :: seg2 :: rest2) x = v) = ∅ := by
              ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false,
                not_and]
              intro hx heq
              rw [heval_hi x hx.1 hx.2] at heq
              linarith [hle2 x hx.1 hx.2]
            rw [h1, h2, Nat.card_Ico, Finset.card_empty, add_zero]
        · by_cases hgt2 : mv2 > v
          · refine ⟨mv2, mc2, by simp [segsMax_cons, hsm2, combineMax_eq, hgt1, hgt2], ?_,
              ⟨x2, (le_of_lt hke).trans hx2a, hx2b, by rw [heval_hi x2 hx2a hx2b, hx2v]⟩, ?_⟩
            · intro x h1 h2
              by_cases hx : x < e
              · rw [heval_lo x h1 hx]; exact le_of_lt hgt2
              · rw [heval_hi x (by omega) h2]; exact hle2 x (by omega) h2
            · rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
                (Finset.disjoint_filter_filter hdisj)]
              have h1 : (Finset.Ico k e).filter
                  (fun x ↦ evalSegs ((k, e, v) :: seg2 :: rest2) x = mv2) = ∅ := by
                ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false,
                  not_and]
                intro hx heq
                rw [heval_lo x hx.1 hx.2] at heq; omega
              have h2 : (Finset.Ico e hi).filter
                  (fun x ↦ evalSegs ((k, e, v) :: seg2 :: rest2) x = mv2) =
                  (Finset.Ico e hi).filter (fun x ↦ evalSegs (seg2 :: rest2) x = mv2) := by
                refine Finset.filter_congr fun x hx ↦ ?_
                have hx' := Finset.mem_Ico.mp hx
                rw [heval_hi x hx'.1 hx'.2]
              rw [h1, h2, Finset.card_empty, zero_add, hcard2]
          · have heqv : v = mv2 := by omega
            subst heqv
            refine ⟨v, e - k + mc2, by simp [segsMax_cons, hsm2, combineMax_eq], ?_,
              ⟨k, le_rfl, hke.trans he_lt_hi, heval_lo k le_rfl hke⟩, ?_⟩
            · intro x h1 h2
              by_cases hx : x < e
              · rw [heval_lo x h1 hx]
              · rw [heval_hi x (by omega) h2]; exact hle2 x (by omega) h2
            · rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
                (Finset.disjoint_filter_filter hdisj)]
              have h1 : (Finset.Ico k e).filter
                  (fun x ↦ evalSegs ((k, e, v) :: seg2 :: rest2) x = v) = Finset.Ico k e := by
                ext x; simp only [Finset.mem_filter, Finset.mem_Ico, and_iff_left_iff_imp]
                intro hx; exact heval_lo x hx.1 hx.2
              have h2 : (Finset.Ico e hi).filter
                  (fun x ↦ evalSegs ((k, e, v) :: seg2 :: rest2) x = v) =
                  (Finset.Ico e hi).filter (fun x ↦ evalSegs (seg2 :: rest2) x = v) := by
                refine Finset.filter_congr fun x hx ↦ ?_
                have hx' := Finset.mem_Ico.mp hx
                rw [heval_hi x hx'.1 hx'.2]
              rw [h1, h2, Nat.card_Ico, hcard2]
  obtain ⟨mv, mc, hsm, hle, ⟨x₀, _, hx₀, hval₀⟩, hcard⟩ := hgen 0 N hN s hc
  refine ⟨mv, mc, hsm, fun i ↦ hle i.1 (Nat.zero_le _) i.2, ⟨⟨x₀, hx₀⟩, hval₀⟩, ?_⟩
  rw [hcard]
  refine Finset.card_bij (fun x _ ↦ ⟨x, (Finset.mem_Ico.mp (Finset.mem_filter.mp ‹_›).1).2⟩)
    (fun x hx ↦ ?_) (fun x₁ _ x₂ _ heq ↦ by simpa using congrArg Fin.val heq) (fun i hi ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Finset.mem_filter.mp hx).2
  · exact ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, i.2⟩,
      (Finset.mem_filter.mp hi).2⟩, Fin.ext rfl⟩

private theorem contiguous_last_end {a b : ℕ} {s : List (ℕ × ℕ × ℤ)} (hne : s ≠ [])
    (hc : Contiguous a b s) : ∃ x ∈ s, x.2.1 = b := by
  induction s generalizing a with
  | nil => exact absurd rfl hne
  | cons y ys ihy =>
    rcases y with ⟨ky, ey, vy⟩
    rcases contiguous_cons.mp hc with ⟨rfl, _, hys⟩
    cases ys with
    | nil => exact ⟨(ky, ey, vy), List.mem_cons_self .., contiguous_nil.mp hys⟩
    | cons z zs =>
      obtain ⟨x, hx, hxb⟩ := ihy (by simp) hys
      exact ⟨x, List.mem_cons_of_mem _ hx, hxb⟩

/-- **Main Interval-Purchase Correctness & Complexity Theorem (Section 4.3)**
(`alg:bst_complete_full`, `main.tex:807-855`):
`intervalPurchase t l r delta` preserves AVL validity and `[0, N)` contiguity, updates the
represented share vector by `+ delta` on `[l, r]`, adds at most `2` nodes (`k ≤ 2U + 1`), and
performs `O(height) = O(log k)` node visits. -/
theorem intervalPurchase_spec {N : ℕ} {t : IntervalTree} (ht : t.AVLValid)
    (hcont : Contiguous 0 N (t.toSegments 0)) (l r : ℕ) (delta : ℤ) :
    let t' := intervalPurchase t l r delta
    t'.AVLValid ∧
    Contiguous 0 N (t'.toSegments 0) ∧
    (∀ x, x < N → evalSegs (t'.toSegments 0) x =
      if l ≤ x ∧ x ≤ r then evalSegs (t.toSegments 0) x + delta else evalSegs (t.toSegments 0) x) ∧
    t'.numNodes ≤ t.numNodes + 2 ∧
    intervalPurchaseVisits t l r ≤ 18 * t.height + 42 := by
  set t₁ := ensureEndpoint t l
  have h1 := ensureEndpoint_spec ht hcont l
  rcases h1 with ⟨ht₁_v, _, ht₁_h, ht₁_seg, ht₁_num, ht₁_vis⟩
  have ht₁_cont : Contiguous 0 N (t₁.toSegments 0) := by
    rw [ht₁_seg]; exact contiguous_splitSegAt hcont l
  set t₂ := ensureEndpoint t₁ (r + 1)
  have h2 := ensureEndpoint_spec ht₁_v ht₁_cont (r + 1)
  rcases h2 with ⟨ht₂_v, _, ht₂_h, ht₂_seg, ht₂_num, ht₂_vis⟩
  have ht₂_cont : Contiguous 0 N (t₂.toSegments 0) := by
    rw [ht₂_seg]; exact contiguous_splitSegAt ht₁_cont (r + 1)
  have hno_l : ∀ seg ∈ t₂.toSegments 0, ¬ (seg.1 < l ∧ l < seg.2.1) := by
    intro seg hseg
    rw [ht₂_seg] at hseg
    have h1_no : ∀ s ∈ t₁.toSegments 0, ¬ (s.1 < l ∧ l < s.2.1) := by
      rw [ht₁_seg]; exact splitSegAt_no_straddle l (t.toSegments 0)
    have hpres : ∀ (segs : List (ℕ × ℕ × ℤ)),
        (∀ s ∈ segs, ¬ (s.1 < l ∧ l < s.2.1)) →
        ∀ x ∈ splitSegAt (r + 1) segs, ¬ (x.1 < l ∧ l < x.2.1) := by
      intro segs
      induction segs with
      | nil => intro _ x hx; simp [splitSegAt_nil] at hx
      | cons hd tl ih =>
        rcases hd with ⟨kx, ex, vx⟩
        intro hall x hx
        have hx_no := hall (kx, ex, vx) (List.mem_cons_self ..)
        dsimp only at hx_no
        have htl_no : ∀ s ∈ tl, ¬ (s.1 < l ∧ l < s.2.1) := fun s hs ↦
          hall s (List.mem_cons_of_mem (kx, ex, vx) hs)
        rw [splitSegAt_cons] at hx
        split_ifs at hx with hsplit
        · rcases List.mem_cons.mp hx with rfl | hx
          · dsimp only; omega
          · rcases List.mem_cons.mp hx with rfl | hx
            · dsimp only; omega
            · exact ih htl_no x hx
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hx_no
          · exact ih htl_no x hx
    exact hpres (t₁.toSegments 0) h1_no seg hseg
  have hno_r1 : ∀ seg ∈ t₂.toSegments 0, ¬ (seg.1 < r + 1 ∧ r + 1 < seg.2.1) := by
    rw [ht₂_seg]; exact splitSegAt_no_straddle (r + 1) (t₁.toSegments 0)
  have hs1 := split_spec ht₂_v ht₂_cont l
  rcases hsp1 : split t₂ l with ⟨tL, tMR⟩
  rw [hsp1] at hs1
  rcases hs1 with ⟨htL_v, htMR_v, htL_h, htMR_h, hs1_seg, hs1_lt, hs1_ge, hs1_num, hs1_vis⟩
  obtain ⟨mid₁, htL_cont, htMR_cont⟩ := contiguous_append.mp (hs1_seg.symm ▸ ht₂_cont)
  have hs2 := split_spec htMR_v htMR_cont (r + 1)
  rcases hsp2 : split tMR (r + 1) with ⟨tM, tR⟩
  rw [hsp2] at hs2
  rcases hs2 with ⟨htM_v, htR_v, htM_h, htR_h, hs2_seg, hs2_lt, hs2_ge, hs2_num, hs2_vis⟩
  obtain ⟨mid₂, htM_cont, htR_cont⟩ := contiguous_append.mp (hs2_seg.symm ▸ htMR_cont)
  have hm1 := merge_spec htL_v (avlValid_addLazy (d := delta) htM_v)
  rcases hm1 with ⟨hm1_v, hm1_h, hm1_seg, hm1_num, hm1_vis⟩
  simp only [height_addLazy, numNodes_addLazy] at hm1_h hm1_num hm1_vis
  have hm2 := merge_spec hm1_v htR_v
  rcases hm2 with ⟨hm2_v, _, hm2_seg, hm2_num, hm2_vis⟩
  have hm1_raw := merge_spec htL_v htM_v
  have hm2_raw := merge_spec hm1_raw.1 htR_v
  have htM_shift_seg : (addLazy delta tM).toSegments 0 =
      (tM.toSegments 0).map fun seg ↦ (seg.1, seg.2.1, seg.2.2 + delta) := by
    simpa [zero_add] using (toSegments_addLazy delta tM 0).trans (toSegments_shift tM 0 delta)
  have htM_shift_cont : Contiguous mid₁ mid₂ ((addLazy delta tM).toSegments 0) := by
    rw [htM_shift_seg]; exact contiguous_shift htM_cont delta
  have ht'_cont : Contiguous 0 N ((merge (merge tL (addLazy delta tM)) tR).toSegments 0) := by
    rw [hm2_seg, hm1_seg]
    exact contiguous_append.mpr ⟨mid₂, contiguous_append.mpr ⟨mid₁, htL_cont, htM_shift_cont⟩,
      htR_cont⟩
  have hmid₁_le_mid₂ : mid₁ ≤ mid₂ := contiguous_le htM_cont
  have hmid₂_le_N : mid₂ ≤ N := contiguous_le htR_cont
  have hmid₁_eq : mid₁ = min l N := by
    cases hl_segs : tL.toSegments 0 with
    | nil =>
      rw [hl_segs] at htL_cont
      have h0 : (0 : ℕ) = mid₁ := contiguous_nil.mp htL_cont
      subst h0
      cases hmr_segs : tMR.toSegments 0 with
      | nil =>
        rw [hmr_segs] at htMR_cont
        have h0N : (0 : ℕ) = N := contiguous_nil.mp htMR_cont
        omega
      | cons seg rest =>
        rw [hmr_segs] at htMR_cont
        rcases seg with ⟨sk, se, sv⟩
        have hk0 : sk = 0 := (contiguous_cons.mp htMR_cont).1
        have hge := hs1_ge (sk, se, sv) (by rw [hmr_segs]; exact List.mem_cons_self ..)
        dsimp only at hge
        omega
    | cons seg rest =>
      cases hmr_segs : tMR.toSegments 0 with
      | nil =>
        rw [hmr_segs] at htMR_cont
        have hmN : mid₁ = N := contiguous_nil.mp htMR_cont
        obtain ⟨x, hx, hxe⟩ := contiguous_last_end (by rw [hl_segs]; simp) htL_cont
        have h1 := hs1_lt x hx
        have h2 := hno_l x (by rw [← hs1_seg]; exact List.mem_append_left _ hx)
        omega
      | cons segR restR =>
        rw [hmr_segs] at htMR_cont
        rcases segR with ⟨sk, se, sv⟩
        have hge := hs1_ge (sk, se, sv) (by rw [hmr_segs]; exact List.mem_cons_self ..)
        have hmid_ge : l ≤ mid₁ := by
          dsimp only at hge
          rw [← (contiguous_cons.mp htMR_cont).1]
          exact hge
        obtain ⟨x, hx, hxe⟩ := contiguous_last_end (by rw [hl_segs]; simp) htL_cont
        have h1 := hs1_lt x hx
        have h2 := hno_l x (by rw [← hs1_seg]; exact List.mem_append_left _ hx)
        omega
  have hmid₂_eq : mid₂ = max mid₁ (min (r + 1) N) := by
    cases hm_segs : tM.toSegments 0 with
    | nil =>
      rw [hm_segs] at htM_cont
      have heq : mid₁ = mid₂ := contiguous_nil.mp htM_cont
      cases hr_segs : tR.toSegments 0 with
      | nil =>
        rw [hr_segs] at htR_cont
        have hmN : mid₂ = N := contiguous_nil.mp htR_cont
        omega
      | cons segR restR =>
        rw [hr_segs] at htR_cont
        rcases segR with ⟨sk, se, sv⟩
        have hge := hs2_ge (sk, se, sv) (by rw [hr_segs]; exact List.mem_cons_self ..)
        dsimp only at hge
        rw [(contiguous_cons.mp htR_cont).1] at hge
        omega
    | cons segM restM =>
      cases hr_segs : tR.toSegments 0 with
      | nil =>
        rw [hr_segs] at htR_cont
        have hmN : mid₂ = N := contiguous_nil.mp htR_cont
        obtain ⟨x, hx, hxe⟩ := contiguous_last_end (by rw [hm_segs]; simp) htM_cont
        have h1 := hs2_lt x hx
        have h2 := hno_r1 x (by
          rw [← hs1_seg, ← hs2_seg]
          exact List.mem_append_right _ (List.mem_append_left _ hx))
        omega
      | cons segR restR =>
        rw [hr_segs] at htR_cont
        rcases segR with ⟨sk, se, sv⟩
        have hge := hs2_ge (sk, se, sv) (by rw [hr_segs]; exact List.mem_cons_self ..)
        dsimp only at hge
        rw [(contiguous_cons.mp htR_cont).1] at hge
        obtain ⟨x, hx, hxe⟩ := contiguous_last_end (by rw [hm_segs]; simp) htM_cont
        have h1 := hs2_lt x hx
        have h2 := hno_r1 x (by
          rw [← hs1_seg, ← hs2_seg]
          exact List.mem_append_right _ (List.mem_append_left _ hx))
        omega
  have hip_eq : intervalPurchase t l r delta = merge (merge tL (addLazy delta tM)) tR := by
    unfold intervalPurchase
    change (let (a, b) := split t₂ l; let (c, d) := split b (r + 1);
      merge (merge a (addLazy delta c)) d) = _
    rw [hsp1]; dsimp only; rw [hsp2]
  have hipv_eq : intervalPurchaseVisits t l r =
      ensureEndpointVisits t l + ensureEndpointVisits t₁ (r + 1) +
        splitVisits t₂ l + splitVisits tMR (r + 1) +
        mergeVisits tL tM + mergeVisits (merge tL tM) tR := by
    unfold intervalPurchaseVisits
    change (let (a, b) := split t₂ l; let (c, d) := split b (r + 1);
      ensureEndpointVisits t l + ensureEndpointVisits t₁ (r + 1) +
        splitVisits t₂ l + splitVisits b (r + 1) +
        mergeVisits a c + mergeVisits (merge a c) d) = _
    rw [hsp1]; dsimp only; rw [hsp2]
  dsimp only
  rw [hip_eq, hipv_eq]
  refine ⟨hm2_v, ht'_cont, ?_, by omega, ?_⟩
  · intro x hx
    have ht₂_eval : evalSegs (t₂.toSegments 0) x = evalSegs (t.toSegments 0) x := by
      rw [ht₂_seg, evalSegs_splitSegAt ht₁_cont, ht₁_seg, evalSegs_splitSegAt hcont]
    rw [hm2_seg, hm1_seg, ← ht₂_eval, ← hs1_seg]
    have hLMR : Contiguous 0 mid₂ (tL.toSegments 0 ++ (addLazy delta tM).toSegments 0) :=
      contiguous_append.mpr ⟨mid₁, htL_cont, htM_shift_cont⟩
    by_cases hlt1 : x < mid₁
    · have hnot : ¬ (l ≤ x ∧ x ≤ r) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      rw [evalSegs_append_left hLMR ⟨Nat.zero_le _, hlt1.trans_le hmid₁_le_mid₂⟩,
        evalSegs_append_left htL_cont ⟨Nat.zero_le _, hlt1⟩,
        evalSegs_append_left htL_cont ⟨Nat.zero_le _, hlt1⟩]
    · by_cases hlt2 : x < mid₂
      · have hin : l ≤ x ∧ x ≤ r := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hin h]
        rw [evalSegs_append_left hLMR ⟨Nat.zero_le _, hlt2⟩,
          evalSegs_append_right htL_cont htM_shift_cont ⟨by omega, hlt2⟩,
          htM_shift_seg, evalSegs_shift _ _ htM_cont ⟨by omega, hlt2⟩,
          evalSegs_append_right htL_cont htMR_cont ⟨by omega, hx⟩,
          ← hs2_seg, evalSegs_append_left htM_cont ⟨by omega, hlt2⟩]
      · have hnot : ¬ (l ≤ x ∧ x ≤ r) := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
        rw [evalSegs_append_right hLMR htR_cont ⟨by omega, hx⟩,
          evalSegs_append_right htL_cont htMR_cont ⟨by omega, hx⟩,
          ← hs2_seg, evalSegs_append_right htM_cont htR_cont ⟨by omega, hx⟩]
  · have ht₁_h' : t₁.height ≤ t.height + 1 := ht₁_h
    have ht₂_h' : t₂.height ≤ t₁.height + 1 := ht₂_h
    have hh_l : tL.height ≤ t.height + 2 := by omega
    have hh_mr : tMR.height ≤ t.height + 2 := by omega
    have hh_m : tM.height ≤ t.height + 2 := by omega
    have hh_r : tR.height ≤ t.height + 2 := by omega
    have hh_lm : (merge tL tM).height ≤ t.height + 3 := by
      have := hm1_raw.2.1; omega
    have hmv1 : mergeVisits tL tM ≤ 3 * t.height + 7 := by
      have := hm1_raw.2.2.2.2; omega
    have hmv2 : mergeVisits (merge tL tM) tR ≤ 3 * t.height + 9 := by
      have := hm2_raw.2.2.2.2; omega
    have hvis1 : ensureEndpointVisits t l ≤ t.height + 2 := ht₁_vis
    have hvis2 : ensureEndpointVisits t₁ (r + 1) ≤ t₁.height + 2 := ht₂_vis
    have hvis3 : splitVisits t₂ l ≤ 3 * t₂.height + tL.height + tMR.height := hs1_vis
    omega

/-- Apply a list of interval purchases `(l, r, delta)` to an initial tree `init N`. -/
def applyPurchases (N : ℕ) (ops : List (ℕ × ℕ × ℤ)) : IntervalTree :=
  ops.foldl (fun t op ↦ intervalPurchase t op.1 op.2.1 op.2.2) (init N)

/-- Exact share vector on `Fin N` after applying a list of interval purchases. -/
def applyPurchasesVec (N : ℕ) (ops : List (ℕ × ℕ × ℤ)) (i : Fin N) : ℤ :=
  ops.foldl (fun q op j ↦ if op.1 ≤ j.1 ∧ j.1 ≤ op.2.1 then q j + op.2.2 else q j)
    (fun _ ↦ 0) i

/-- **End-to-end Interval-Market Oracle Theorem (Section 4.3)** (`main.tex:779-925`):
Starting from `init N` (`N > 0`), after any sequence of `U = ops.length` interval purchases,
the augmented self-balancing AVL tree `t = applyPurchases N ops`:
1. is valid and stores at most `2 * U + 1` nodes (`O(k)` space with `k ≤ 2U + 1`);
2. has height at most `2 * Nat.log 2 (2 * U + 2)` (`O(log k)` height);
3. answers `(q_max, s_{qmax})` in `O(1)` time via `t.queryMax` matching `applyPurchasesVec N ops`
   exactly. -/
theorem applyPurchases_spec {N : ℕ} (hN : 0 < N) (ops : List (ℕ × ℕ × ℤ)) :
    let t := applyPurchases N ops
    t.AVLValid ∧
    t.numNodes ≤ 2 * ops.length + 1 ∧
    t.height ≤ 2 * Nat.log 2 (2 * ops.length + 2) ∧
    ∃ mv mc, t.queryMax = some (mv, mc) ∧
      (∀ i : Fin N, applyPurchasesVec N ops i ≤ mv) ∧
      (∃ i : Fin N, applyPurchasesVec N ops i = mv) ∧
      mc = (Finset.univ.filter fun i : Fin N ↦ applyPurchasesVec N ops i = mv).card := by
  have hfold : ∀ (ls : List (ℕ × ℕ × ℤ)) (t₀ : IntervalTree) (q₀ : Fin N → ℤ),
      t₀.AVLValid → Contiguous 0 N (t₀.toSegments 0) →
      (∀ i : Fin N, evalSegs (t₀.toSegments 0) i.1 = q₀ i) →
      let t := ls.foldl (fun acc op ↦ intervalPurchase acc op.1 op.2.1 op.2.2) t₀
      let q := ls.foldl (fun q op j ↦ if op.1 ≤ j.1 ∧ j.1 ≤ op.2.1 then q j + op.2.2 else q j) q₀
      t.AVLValid ∧ Contiguous 0 N (t.toSegments 0) ∧
      t.numNodes ≤ t₀.numNodes + 2 * ls.length ∧
      (∀ i : Fin N, evalSegs (t.toSegments 0) i.1 = q i) := by
    intro ls
    induction ls with
    | nil =>
      intro t₀ q₀ hv hc hev
      exact ⟨hv, hc, by simp, hev⟩
    | cons op rest ih =>
      intro t₀ q₀ hv hc hev
      have hp := intervalPurchase_spec hv hc op.1 op.2.1 op.2.2
      rcases hp with ⟨hv1, hc1, hev1, hnum1, _⟩
      have hev1' : ∀ i : Fin N,
          evalSegs ((intervalPurchase t₀ op.1 op.2.1 op.2.2).toSegments 0) i.1 =
            (if op.1 ≤ i.1 ∧ i.1 ≤ op.2.1 then q₀ i + op.2.2 else q₀ i) := fun i ↦ by
        rw [hev1 i.1 i.2, hev i]
      have hrec := ih _ _ hv1 hc1 hev1'
      rcases hrec with ⟨hv2, hc2, hnum2, hev2⟩
      refine ⟨hv2, hc2, ?_, hev2⟩
      simp only [List.length_cons, List.foldl_cons]
      omega
  have hinit_v : (init N).AVLValid := by
    unfold init
    rw [ite_eq_right_iff.mpr fun h ↦ by omega]
    exact avlValid_mkNode avlValid_nil avlValid_nil (by simp) (by simp)
  have hinit_c : Contiguous 0 N ((init N).toSegments 0) := by
    unfold init
    rw [ite_eq_right_iff.mpr fun h ↦ by omega, toSegments_mkNode]
    simp [toSegments_nil, contiguous_cons, contiguous_nil, hN]
  have hinit_ev : ∀ i : Fin N, evalSegs ((init N).toSegments 0) i.1 = 0 := fun i ↦ by
    unfold init
    rw [ite_eq_right_iff.mpr fun h ↦ by omega, toSegments_mkNode]
    simp [toSegments_nil, evalSegs, i.2]
  have hinit_num : (init N).numNodes = 1 := by
    unfold init
    rw [ite_eq_right_iff.mpr fun h ↦ by omega]
    simp
  have hres := hfold ops (init N) (fun _ ↦ 0) hinit_v hinit_c hinit_ev
  rcases hres with ⟨hv, hc, hnum, hev⟩
  rw [hinit_num] at hnum
  change (applyPurchases N ops).AVLValid at hv
  change Contiguous 0 N ((applyPurchases N ops).toSegments 0) at hc
  change (applyPurchases N ops).numNodes ≤ 1 + 2 * ops.length at hnum
  change ∀ i : Fin N, evalSegs ((applyPurchases N ops).toSegments 0) i.1 =
    applyPurchasesVec N ops i at hev
  have hlog : (applyPurchases N ops).height ≤ 2 * Nat.log 2 (2 * ops.length + 2) := by
    have h1 := height_le_two_mul_log hv
    have h2 : Nat.log 2 ((applyPurchases N ops).numNodes + 1) ≤
        Nat.log 2 (2 * ops.length + 2) := Nat.log_mono_right (by omega)
    omega
  obtain ⟨mv, mc, hsm, hle, ⟨i₀, hi₀⟩, hcard⟩ := segsMax_eq_max_and_count hN hc
  refine ⟨hv, by omega, hlog, mv, mc, ?_, fun i ↦ ?_, ⟨i₀, ?_⟩, ?_⟩
  · rw [avlValid_queryMax_eq_segsMax hv, hsm]
  · rw [← hev i]; exact hle i
  · rw [← hev i₀]; exact hi₀
  · rw [hcard]
    congr 1; ext i; simp [hev i]

end IntervalTree

end IntervalTreeOracle

end Papers.arxiv_2510_12952
