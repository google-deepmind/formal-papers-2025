module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Zafari, Shirin Jalali,
"Bayesian Despeckling of Structured Sources", arXiv:2501.11860 (v2),
https://arxiv.org/abs/2501.11860. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_11860.Quantization

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Trellis Representation and Viterbi Dynamic Programming for BD-QMAP_b

This module formalizes the finite-state trellis decomposition, index reconciliation for
the Section 5.1 BD-QMAP_b display (`main.tex:914`), and exact Viterbi dynamic programming
optimality from Section 5.1 of *Bayesian Despeckling of Structured Sources* (`arXiv:2501.11860v2`).

## Main declarations

* `Papers.arxiv_2501_11860.trellisObj`, `trellisTailObj`,
  `trellisObj_eq_prefix_add_trellisTailObj`, `trellisObj_eq_trellisTailObj_of_k_eq_one`,
  `bdqmapDiscreteObj_eq_trellisObj`: trellis representation of the quantized BD-QMAP_b objective
  across all `n` observations vs. the literal `i = k..n` tail display.
* `Papers.arxiv_2501_11860.eq_qmap_b_despeckle_index_counterexample`,
  `eq_qmap_b_despeckle_index_qmapWeights_counterexample`: counterexamples to starting the
  fidelity sum in the Section 5.1 BD-QMAP_b display at `i = k` instead of `i = 1`, for both unit
  weights and genuine `qmapWeights`.
* `Papers.arxiv_2501_11860.prevState`, `viterbiCost`,
  `viterbiCost_min_eq_trellisObj_min`, `viterbiCost_min_eq_bdqmapDiscreteObj_min`,
  `exists_viterbiCost_min`, `viterbiCost_min_eq_bdqmapDiscreteObj_qmapWeights_min`: exact Viterbi
  dynamic programming optimality over `Xb^n`.

## Source correspondence

* Section 5.1 (lines 910–925): `main.tex:914` (`bdqmapDiscreteObj_eq_trellisObj`,
  `trellisTailObj`), Viterbi recursion (`viterbiCost`, `viterbiCost_min_eq_trellisObj_min`,
  `viterbiCost_min_eq_bdqmapDiscreteObj_min`, `exists_viterbiCost_min`,
  `viterbiCost_min_eq_bdqmapDiscreteObj_qmapWeights_min`).

## Formalization notes

* Section 5.1 (`main.tex:914`): the displayed BD-QMAP_b objective writes
  `∑_{i=k}^n (log u_i^2 + y_i^2 / u_i^2 + (λ / b) w_{u_{i-k+1}^i})`, dropping the first `k - 1`
  log-likelihood fidelity terms `i = 1, ..., k - 1`, whereas the surrounding text (`main.tex:912,
  916, 918, 920`) defines BD-QMAP_b by restricting Eq. (3) to `X_b^n` across
  all `n` observations with `(n - k + 1) / n` absorbed into `λ`. See
  `trellisObj_eq_prefix_add_trellisTailObj`, `eq_qmap_b_despeckle_index_counterexample`, and
  `eq_qmap_b_despeckle_index_qmapWeights_counterexample`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2501_11860

/-! ### Trellis representation and Viterbi dynamic programming optimality (Section 5.1) -/

/-- Additive trellis objective corresponding to BD-QMAP_b on length-`n` sequences (`1 ≤ k ≤ n`):
`∑_{i=0}^{n-1} (log u_i^2 + y_i^2 / u_i^2) + μ ∑_{i=k-1}^{n-1} w_{u_{i-k+1}^i}`. -/
@[expose] noncomputable def trellisObj {n k : ℕ} (hk : k ≤ n) (y : Fin n → ℝ) (mu : ℝ)
    (w : (Fin k → ℝ) → ℝ) (u : Fin n → ℝ) : ℝ := by
  classical
  exact if 1 ≤ k ∧ (∀ i, u i ≠ 0) then
    (∑ i : Fin n, (Real.log (u i ^ 2) + y i ^ 2 / u i ^ 2)) +
      mu * ∑ i : Fin (n - k + 1), w (windowSlice hk u i)
  else 0

/-- Definitional unfolding of `trellisObj`. -/
theorem trellisObj_def {n k : ℕ} (hk : k ≤ n) (y : Fin n → ℝ) (mu : ℝ)
    (w : (Fin k → ℝ) → ℝ) (u : Fin n → ℝ) :
    trellisObj hk y mu w u = by
      classical
      exact if 1 ≤ k ∧ (∀ i, u i ≠ 0) then
        (∑ i : Fin n, (Real.log (u i ^ 2) + y i ^ 2 / u i ^ 2)) +
          mu * ∑ i : Fin (n - k + 1), w (windowSlice hk u i)
      else 0 := rfl

/-- Evaluation of `trellisObj` under `1 ≤ k` and `∀ i, u i ≠ 0`. -/
theorem trellisObj_eq {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (y : Fin n → ℝ) (mu : ℝ)
    (w : (Fin k → ℝ) → ℝ) (u : Fin n → ℝ) (hu : ∀ i, u i ≠ 0) :
    trellisObj hk y mu w u =
      (∑ i : Fin n, (Real.log (u i ^ 2) + y i ^ 2 / u i ^ 2)) +
        mu * ∑ i : Fin (n - k + 1), w (windowSlice hk u i) := by
  classical
  rw [trellisObj_def]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hk1, hu⟩)

/-- Literal tail-only expression of the Section 5.1 BD-QMAP_b display (`main.tex:914`), summing
log-likelihood fidelity terms only over `i = k, ..., n` (0-based `k - 1 ≤ i < n`). -/
@[expose] noncomputable def trellisTailObj {n k : ℕ} (hk : k ≤ n) (y : Fin n → ℝ) (mu : ℝ)
    (w : (Fin k → ℝ) → ℝ) (u : Fin n → ℝ) : ℝ := by
  classical
  exact if h : 1 ≤ k ∧ (∀ i, u i ≠ 0) then
    (∑ i : Fin (n - k + 1),
      (Real.log (u ⟨k - 1 + i.1, by have := h.1; omega⟩ ^ 2) +
        y ⟨k - 1 + i.1, by have := h.1; omega⟩ ^ 2 /
          u ⟨k - 1 + i.1, by have := h.1; omega⟩ ^ 2)) +
      mu * ∑ i : Fin (n - k + 1), w (windowSlice hk u i)
  else 0

/-- Definitional unfolding of `trellisTailObj`. -/
theorem trellisTailObj_def {n k : ℕ} (hk : k ≤ n) (y : Fin n → ℝ) (mu : ℝ)
    (w : (Fin k → ℝ) → ℝ) (u : Fin n → ℝ) :
    trellisTailObj hk y mu w u = by
      classical
      exact if h : 1 ≤ k ∧ (∀ i, u i ≠ 0) then
        (∑ i : Fin (n - k + 1),
          (Real.log (u ⟨k - 1 + i.1, by have := h.1; omega⟩ ^ 2) +
            y ⟨k - 1 + i.1, by have := h.1; omega⟩ ^ 2 /
              u ⟨k - 1 + i.1, by have := h.1; omega⟩ ^ 2)) +
          mu * ∑ i : Fin (n - k + 1), w (windowSlice hk u i)
      else 0 := rfl

/-- Evaluation of `trellisTailObj` under `1 ≤ k` and `∀ i, u i ≠ 0`. -/
theorem trellisTailObj_eq {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (y : Fin n → ℝ) (mu : ℝ)
    (w : (Fin k → ℝ) → ℝ) (u : Fin n → ℝ) (hu : ∀ i, u i ≠ 0) :
    trellisTailObj hk y mu w u =
      (∑ i : Fin (n - k + 1),
        (Real.log (u ⟨k - 1 + i.1, by omega⟩ ^ 2) +
          y ⟨k - 1 + i.1, by omega⟩ ^ 2 / u ⟨k - 1 + i.1, by omega⟩ ^ 2)) +
        mu * ∑ i : Fin (n - k + 1), w (windowSlice hk u i) := by
  classical
  rw [trellisTailObj_def]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hk1, hu⟩)

/-- Exact relationship between `trellisObj` (all `n` fidelity terms) and `trellisTailObj`
(literal `i = k..n` Section 5.1 display, `main.tex:914`): `trellisObj` adds the first `k - 1`
fidelity terms `0 ≤ i < k - 1`. -/
theorem trellisObj_eq_prefix_add_trellisTailObj {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    (y : Fin n → ℝ) (mu : ℝ) (w : (Fin k → ℝ) → ℝ) (u : Fin n → ℝ) (hu : ∀ i, u i ≠ 0) :
    trellisObj hk y mu w u =
      (∑ i : Fin (k - 1),
        (Real.log (u ⟨i.1, by omega⟩ ^ 2) + y ⟨i.1, by omega⟩ ^ 2 / u ⟨i.1, by omega⟩ ^ 2)) +
        trellisTailObj hk y mu w u := by
  rw [trellisObj_eq hk1 hk y mu w u hu, trellisTailObj_eq hk1 hk y mu w u hu]
  let f : Fin n → ℝ := fun i ↦ Real.log (u i ^ 2) + y i ^ 2 / u i ^ 2
  let e : Fin ((k - 1) + (n - k + 1)) ≃ Fin n :=
    (Fin.castOrderIso (by omega : (k - 1) + (n - k + 1) = n)).toEquiv
  have hsum : (∑ i : Fin n, f i) =
      (∑ i : Fin (k - 1), f ⟨i.1, by omega⟩) +
        ∑ i : Fin (n - k + 1), f ⟨k - 1 + i.1, by omega⟩ := by
    rw [← Fintype.sum_equiv e (fun i ↦ f (e i)) f (fun _ ↦ rfl), Fin.sum_univ_add]
    rfl
  change (∑ i : Fin n, f i) + _ = (∑ i : Fin (k - 1), f ⟨i.1, by omega⟩) +
    ((∑ i : Fin (n - k + 1), f ⟨k - 1 + i.1, by omega⟩) + _)
  rw [hsum]
  ring

/-- When `k = 1`, `trellisObj` and `trellisTailObj` coincide identically. -/
theorem trellisObj_eq_trellisTailObj_of_k_eq_one {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ)
    (mu : ℝ) (w : (Fin 1 → ℝ) → ℝ) (u : Fin n → ℝ) (hu : ∀ i, u i ≠ 0) :
    trellisObj hn y mu w u = trellisTailObj hn y mu w u := by
  rw [trellisObj_eq_prefix_add_trellisTailObj le_rfl hn y mu w u hu]
  simp

/-- Exact equivalence between `n * bdqmapQuantizedObj` (and `n * bdqmapObj`) on `Xb^n` and
`trellisObj` when `Xb` is quantized (`∀ x ∈ Xb, [x]_b = x`) and `S` contains all `k`-tuples over
`Xb`, with `mu = (n / (n - k + 1)) * (λ / b)`. -/
theorem bdqmapDiscreteObj_eq_trellisObj {n k b : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n) (hb : 1 ≤ b)
    (Xb : Finset ℝ) (hXb0 : (0 : ℝ) ∉ Xb) (hXbq : ∀ x ∈ Xb, quantize b x = x)
    (S : Finset (Fin k → ℝ)) (hS : ∀ s : Fin k → ℝ, (∀ j, s j ∈ Xb) → s ∈ S)
    (lam : ℝ) (w : (Fin k → ℝ) → ℝ) (y u : Fin n → ℝ) (hu : ∀ i, u i ∈ Xb) :
    (n : ℝ) * bdqmapQuantizedObj S b lam w y u =
      trellisObj hk2 y (((n : ℝ) / ((n - k + 1 : ℕ) : ℝ)) * (lam / (b : ℝ))) w u := by
  classical
  have hn_pos : 0 < n := lt_of_lt_of_le hk1 hk2
  have hn1 : 1 ≤ n := hn_pos
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hu0 : ∀ i, u i ≠ 0 := fun i ↦ ne_of_mem_of_not_mem (hu i) hXb0
  have huq : ∀ i, quantize b (u i) = u i := fun i ↦ hXbq _ (hu i)
  rw [bdqmapQuantizedObj_eq_bdqmapObj_of_quantized S b lam w y u hn1 hb hu0 huq,
    bdqmapObj_eq S b lam w y u hn1 hb hu0, trellisObj_eq hk1 hk2 y _ w u hu0,
    mul_add, ← mul_assoc, mul_one_div_cancel hn, one_mul]
  congr 1
  have hreg : qmapRegularizer S w u =
      (∑ i : Fin (n - k + 1), w (windowSlice hk2 u i)) / ((n - k + 1 : ℕ) : ℝ) := by
    rw [qmapRegularizer_def]
    have hterm : ∀ a ∈ S, w a * empDist k a u =
        (∑ i : Fin (n - k + 1), if windowSlice hk2 u i = a then w a else 0) /
          ((n - k + 1 : ℕ) : ℝ) := by
      intro a _
      rw [empDist_of_pos_le hk1 hk2 a u, Finset.card_filter, Nat.cast_sum, div_eq_mul_inv,
        div_eq_mul_inv, mul_comm (w a), mul_right_comm, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_mem : windowSlice hk2 u i ∈ S := hS _ fun j ↦ hu _
    rw [Finset.sum_ite_eq_of_mem _ _ _ hi_mem]
  rw [hreg]
  ring

/-- Counterexample to the literal index lower bound `i = k` in the Section 5.1 BD-QMAP_b display
(`main.tex:914`): for `n = 2`, `k = 2`, `b = 1`, `Xb = {1, 2}`, `y = ![2, 1]`, `w = const 1`, and
`lam = 1`, `trellisTailObj` ignores observation `y_0 = 2` and assigns identical cost to
`u₁ = ![2, 1]` and `u₂ = ![1, 1]` (making `u₂` a minimizer of `trellisTailObj`), whereas restricting
Eq. (3) (`bdqmapQuantizedObj` / `bdqmapObj` / `trellisObj`) to `Xb^2` strictly
prefers `u₁` over `u₂`. -/
theorem eq_qmap_b_despeckle_index_counterexample :
    let n : ℕ := 2
    let k : ℕ := 2
    let b : ℕ := 1
    let Xb : Finset ℝ := {1, 2}
    let S : Finset (Fin k → ℝ) := {![1, 1], ![1, 2], ![2, 1], ![2, 2]}
    let lam : ℝ := 1
    let w : (Fin k → ℝ) → ℝ := fun _ ↦ 1
    let y : Fin n → ℝ := ![2, 1]
    let u₁ : Fin n → ℝ := ![2, 1]
    let u₂ : Fin n → ℝ := ![1, 1]
    let mu : ℝ := ((n : ℝ) / ((n - k + 1 : ℕ) : ℝ)) * (lam / (b : ℝ))
    (0 : ℝ) ∉ Xb ∧ (∀ x ∈ Xb, quantize b x = x) ∧ (∀ a ∈ S, 0 < w a) ∧
      (∀ i, u₁ i ∈ Xb) ∧ (∀ i, u₂ i ∈ Xb) ∧
      trellisTailObj (le_rfl : k ≤ n) y mu w u₁ = trellisTailObj (le_rfl : k ≤ n) y mu w u₂ ∧
      bdqmapQuantizedObj S b lam w y u₁ < bdqmapQuantizedObj S b lam w y u₂ := by
  intro n k b Xb S lam w y u₁ u₂ mu
  have hXb0 : (0 : ℝ) ∉ Xb := by norm_num [Xb]
  have hXbq : ∀ x ∈ Xb, quantize b x = x := by
    intro x hx
    simp only [Xb, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · calc quantize b (1 : ℝ) = ((2 : ℤ) : ℝ) * (2 : ℝ) ^ (-(1 : ℤ)) :=
          quantize_eq_of_mem_Ico (b := 1) (k := 2) (x := 1) (by norm_num) (by norm_num)
        _ = 1 := by norm_num
    · calc quantize b (2 : ℝ) = ((4 : ℤ) : ℝ) * (2 : ℝ) ^ (-(1 : ℤ)) :=
          quantize_eq_of_mem_Ico (b := 1) (k := 4) (x := 2) (by norm_num) (by norm_num)
        _ = 2 := by norm_num
  have hw : ∀ a ∈ S, 0 < w a := fun _ _ ↦ by norm_num [w]
  have hS : ∀ s : Fin k → ℝ, (∀ j, s j ∈ Xb) → s ∈ S := by
    intro s hs
    have h0 := hs 0
    have h1 := hs 1
    simp only [Xb, Finset.mem_insert, Finset.mem_singleton] at h0 h1
    have hseq : s = ![s 0, s 1] := by
      ext j
      fin_cases j <;> rfl
    rw [hseq]
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp [S, h0, h1]
  have hu₁ : ∀ i, u₁ i ∈ Xb := fun i ↦ by fin_cases i <;> simp [u₁, Xb]
  have hu₂ : ∀ i, u₂ i ∈ Xb := fun i ↦ by fin_cases i <;> simp [u₂, Xb]
  have hu₁0 : ∀ i, u₁ i ≠ 0 := fun i ↦ ne_of_mem_of_not_mem (hu₁ i) hXb0
  have hu₂0 : ∀ i, u₂ i ≠ 0 := fun i ↦ ne_of_mem_of_not_mem (hu₂ i) hXb0
  refine ⟨hXb0, hXbq, hw, hu₁, hu₂, ?_, ?_⟩
  · rw [trellisTailObj_eq (by omega) le_rfl y mu w u₁ hu₁0,
      trellisTailObj_eq (by omega) le_rfl y mu w u₂ hu₂0]
    norm_num [n, k, Fin.sum_univ_one, u₁, u₂, y, w]
  · have h1 := bdqmapDiscreteObj_eq_trellisObj (by omega : 1 ≤ k) le_rfl (by omega : 1 ≤ b)
      Xb hXb0 hXbq S hS lam w y u₁ hu₁
    have h2 := bdqmapDiscreteObj_eq_trellisObj (by omega : 1 ≤ k) le_rfl (by omega : 1 ≤ b)
      Xb hXb0 hXbq S hS lam w y u₂ hu₂
    have htr : trellisObj (le_rfl : k ≤ n) y mu w u₁ <
        trellisObj (le_rfl : k ≤ n) y mu w u₂ := by
      rw [trellisObj_eq (by omega) le_rfl y mu w u₁ hu₁0,
        trellisObj_eq (by omega) le_rfl y mu w u₂ hu₂0, Fin.sum_univ_two]
      have hlog4 : Real.log ((2 : ℝ) ^ 2) < 3 := by
        have hlt := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 4) (by norm_num)
        norm_num at hlt ⊢
        linarith
      norm_num [n, k, u₁, u₂, y, w] at hlog4 ⊢
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by norm_num [n]
    dsimp only [mu] at htr
    rw [← h1, ← h2] at htr
    exact (mul_lt_mul_iff_right₀ hn_pos).mp htr

/-- Genuine-weights strengthening of `eq_qmap_b_despeckle_index_counterexample`: under the uniform
probability distribution `μ` on `Xb^2 = {1, 2}^2`, every cell weight
`w a = qmapWeights μ 2 1 le_rfl a` equals `Real.log 4 > 0`, `trellisTailObj` assigns equal cost
to `u₁ = ![2, 1]` and `u₂ = ![1, 1]`, and `bdqmapQuantizedObj` strictly prefers `u₁`. -/
theorem eq_qmap_b_despeckle_index_qmapWeights_counterexample :
    let n : ℕ := 2
    let k : ℕ := 2
    let b : ℕ := 1
    let Xb : Finset ℝ := {1, 2}
    let S : Finset (Fin k → ℝ) := {![1, 1], ![1, 2], ![2, 1], ![2, 2]}
    let μ : Measure (Fin 2 → ℝ) :=
      (1 / 4 : ℝ≥0∞) •
        (Measure.dirac ![1, 1] + Measure.dirac ![1, 2] +
          Measure.dirac ![2, 1] + Measure.dirac ![2, 2])
    let lam : ℝ := 1
    let w : (Fin k → ℝ) → ℝ := qmapWeights μ 2 1 le_rfl
    let y : Fin n → ℝ := ![2, 1]
    let u₁ : Fin n → ℝ := ![2, 1]
    let u₂ : Fin n → ℝ := ![1, 1]
    let mu : ℝ := ((n : ℝ) / ((n - k + 1 : ℕ) : ℝ)) * (lam / (b : ℝ))
    IsProbabilityMeasure μ ∧ (0 : ℝ) ∉ Xb ∧ (∀ x ∈ Xb, quantize b x = x) ∧
      (∀ a ∈ S, w a = Real.log 4) ∧ (∀ a ∈ S, 0 < w a) ∧
      (∀ i, u₁ i ∈ Xb) ∧ (∀ i, u₂ i ∈ Xb) ∧
      trellisTailObj (le_rfl : k ≤ n) y mu w u₁ = trellisTailObj (le_rfl : k ≤ n) y mu w u₂ ∧
      bdqmapQuantizedObj S b lam w y u₁ < bdqmapQuantizedObj S b lam w y u₂ := by
  intro n k b Xb S μ lam w y u₁ u₂ mu
  have hProb : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
      Pi.one_apply, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 by norm_num]
    exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  have hXb0 : (0 : ℝ) ∉ Xb := by norm_num [Xb]
  have hXbq : ∀ x ∈ Xb, quantize b x = x := by
    intro x hx
    simp only [Xb, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · calc quantize b (1 : ℝ) = ((2 : ℤ) : ℝ) * (2 : ℝ) ^ (-(1 : ℤ)) :=
          quantize_eq_of_mem_Ico (b := 1) (k := 2) (x := 1) (by norm_num) (by norm_num)
        _ = 1 := by norm_num
    · calc quantize b (2 : ℝ) = ((4 : ℤ) : ℝ) * (2 : ℝ) ^ (-(1 : ℤ)) :=
          quantize_eq_of_mem_Ico (b := 1) (k := 4) (x := 2) (by norm_num) (by norm_num)
        _ = 2 := by norm_num
  have hq_self : ∀ p : Fin 2 → ℝ, (∀ j, p j ∈ Xb) →
      quantizeVec b (fun j : Fin 2 ↦ p ⟨j.1, lt_of_lt_of_le j.2 le_rfl⟩) = p := by
    intro p hp
    ext j
    simp only [quantizeVec_apply]
    exact hXbq _ (hp _)
  have hp11 : ∀ j, (![1, 1] : Fin 2 → ℝ) j ∈ Xb := fun j ↦ by fin_cases j <;> simp [Xb]
  have hp12 : ∀ j, (![1, 2] : Fin 2 → ℝ) j ∈ Xb := fun j ↦ by fin_cases j <;> simp [Xb]
  have hp21 : ∀ j, (![2, 1] : Fin 2 → ℝ) j ∈ Xb := fun j ↦ by fin_cases j <;> simp [Xb]
  have hp22 : ∀ j, (![2, 2] : Fin 2 → ℝ) j ∈ Xb := fun j ↦ by fin_cases j <;> simp [Xb]
  have hw_eq : ∀ a ∈ S, w a = Real.log 4 := by
    intro a ha
    let E : Set (Fin 2 → ℝ) :=
      {x | quantizeVec b (fun j : Fin 2 ↦ x ⟨j.1, lt_of_lt_of_le j.2 le_rfl⟩) = a}
    have hmem_iff : ∀ p : Fin 2 → ℝ, (∀ j, p j ∈ Xb) → (p ∈ E ↔ p = a) := by
      intro p hp
      simp only [E, Set.mem_ofPred_eq, hq_self p hp]
    have hμE : μ E = 1 / 4 := by
      simp only [μ, smul_apply, add_apply, Measure.dirac_apply, smul_eq_mul]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · have h1 : (![1, 1] : Fin 2 → ℝ) ∈ E := (hmem_iff _ hp11).mpr rfl
        have h2 : (![1, 2] : Fin 2 → ℝ) ∉ E := fun h ↦ by
          have := (hmem_iff _ hp12).mp h
          simpa using congrFun this 1
        have h3 : (![2, 1] : Fin 2 → ℝ) ∉ E := fun h ↦ by
          have := (hmem_iff _ hp21).mp h
          simpa using congrFun this 0
        have h4 : (![2, 2] : Fin 2 → ℝ) ∉ E := fun h ↦ by
          have := (hmem_iff _ hp22).mp h
          simpa using congrFun this 0
        simp [h1, h2, h3, h4]
      · have h1 : (![1, 1] : Fin 2 → ℝ) ∉ E := fun h ↦ by
          have := (hmem_iff _ hp11).mp h
          simpa using congrFun this 1
        have h2 : (![1, 2] : Fin 2 → ℝ) ∈ E := (hmem_iff _ hp12).mpr rfl
        have h3 : (![2, 1] : Fin 2 → ℝ) ∉ E := fun h ↦ by
          have := (hmem_iff _ hp21).mp h
          simpa using congrFun this 0
        have h4 : (![2, 2] : Fin 2 → ℝ) ∉ E := fun h ↦ by
          have := (hmem_iff _ hp22).mp h
          simpa using congrFun this 0
        simp [h1, h2, h3, h4]
      · have h1 : (![1, 1] : Fin 2 → ℝ) ∉ E := fun h ↦ by
          have := (hmem_iff _ hp11).mp h
          simpa using congrFun this 0
        have h2 : (![1, 2] : Fin 2 → ℝ) ∉ E := fun h ↦ by
          have := (hmem_iff _ hp12).mp h
          simpa using congrFun this 0
        have h3 : (![2, 1] : Fin 2 → ℝ) ∈ E := (hmem_iff _ hp21).mpr rfl
        have h4 : (![2, 2] : Fin 2 → ℝ) ∉ E := fun h ↦ by
          have := (hmem_iff _ hp22).mp h
          simpa using congrFun this 1
        simp [h1, h2, h3, h4]
      · have h1 : (![1, 1] : Fin 2 → ℝ) ∉ E := fun h ↦ by
          have := (hmem_iff _ hp11).mp h
          simpa using congrFun this 0
        have h2 : (![1, 2] : Fin 2 → ℝ) ∉ E := fun h ↦ by
          have := (hmem_iff _ hp12).mp h
          simpa using congrFun this 0
        have h3 : (![2, 1] : Fin 2 → ℝ) ∉ E := fun h ↦ by
          have := (hmem_iff _ hp21).mp h
          simpa using congrFun this 1
        have h4 : (![2, 2] : Fin 2 → ℝ) ∈ E := (hmem_iff _ hp22).mpr rfl
        simp [h1, h2, h3, h4]
    have hreal : μ.real E = 1 / 4 := by
      simp [MeasureTheory.measureReal_def, hμE]
    have hpos : 0 < μ.real E := by rw [hreal]; norm_num
    dsimp only [w]
    rw [qmapWeights_eq μ (by omega : 1 ≤ 2) le_rfl (by omega : 1 ≤ 1) hpos, hreal]
    rw [one_div, Real.log_inv, neg_neg]
  have hw : ∀ a ∈ S, 0 < w a := fun a ha ↦ by
    rw [hw_eq a ha]
    exact Real.log_pos (by norm_num)
  have hS : ∀ s : Fin k → ℝ, (∀ j, s j ∈ Xb) → s ∈ S := by
    intro s hs
    have h0 := hs 0
    have h1 := hs 1
    simp only [Xb, Finset.mem_insert, Finset.mem_singleton] at h0 h1
    have hseq : s = ![s 0, s 1] := by
      ext j
      fin_cases j <;> rfl
    rw [hseq]
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp [S, h0, h1]
  have hu₁ : ∀ i, u₁ i ∈ Xb := fun i ↦ by fin_cases i <;> simp [u₁, Xb]
  have hu₂ : ∀ i, u₂ i ∈ Xb := fun i ↦ by fin_cases i <;> simp [u₂, Xb]
  have hu₁0 : ∀ i, u₁ i ≠ 0 := fun i ↦ ne_of_mem_of_not_mem (hu₁ i) hXb0
  have hu₂0 : ∀ i, u₂ i ≠ 0 := fun i ↦ ne_of_mem_of_not_mem (hu₂ i) hXb0
  have hw_u₁ : (∑ i : Fin (n - k + 1), w (windowSlice (le_rfl : k ≤ n) u₁ i)) = Real.log 4 := by
    let e : Fin 1 ≃ Fin (n - k + 1) := (Fin.castOrderIso (by omega : 1 = n - k + 1)).toEquiv
    rw [← Fintype.sum_equiv e
      (fun i ↦ w (windowSlice (le_rfl : k ≤ n) u₁ (e i)))
      (fun i ↦ w (windowSlice (le_rfl : k ≤ n) u₁ i))
      (fun _ ↦ rfl), Fin.sum_univ_one]
    exact hw_eq _ (hS _ fun j ↦ hu₁ _)
  have hw_u₂ : (∑ i : Fin (n - k + 1), w (windowSlice (le_rfl : k ≤ n) u₂ i)) = Real.log 4 := by
    let e : Fin 1 ≃ Fin (n - k + 1) := (Fin.castOrderIso (by omega : 1 = n - k + 1)).toEquiv
    rw [← Fintype.sum_equiv e
      (fun i ↦ w (windowSlice (le_rfl : k ≤ n) u₂ (e i)))
      (fun i ↦ w (windowSlice (le_rfl : k ≤ n) u₂ i))
      (fun _ ↦ rfl), Fin.sum_univ_one]
    exact hw_eq _ (hS _ fun j ↦ hu₂ _)
  refine ⟨hProb, hXb0, hXbq, hw_eq, hw, hu₁, hu₂, ?_, ?_⟩
  · rw [trellisTailObj_eq (by omega) le_rfl y mu w u₁ hu₁0,
      trellisTailObj_eq (by omega) le_rfl y mu w u₂ hu₂0, hw_u₁, hw_u₂]
    congr 1
  · have h1 := bdqmapDiscreteObj_eq_trellisObj (by omega : 1 ≤ k) le_rfl (by omega : 1 ≤ b)
      Xb hXb0 hXbq S hS lam w y u₁ hu₁
    have h2 := bdqmapDiscreteObj_eq_trellisObj (by omega : 1 ≤ k) le_rfl (by omega : 1 ≤ b)
      Xb hXb0 hXbq S hS lam w y u₂ hu₂
    have htr : trellisObj (le_rfl : k ≤ n) y mu w u₁ <
        trellisObj (le_rfl : k ≤ n) y mu w u₂ := by
      rw [trellisObj_eq (by omega) le_rfl y mu w u₁ hu₁0,
        trellisObj_eq (by omega) le_rfl y mu w u₂ hu₂0, hw_u₁, hw_u₂, Fin.sum_univ_two]
      have hlog4 : Real.log ((2 : ℝ) ^ 2) < 3 := by
        have hlt := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 4) (by norm_num)
        norm_num at hlt ⊢
        linarith
      norm_num [n, k, u₁, u₂, y] at hlog4 ⊢
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by norm_num [n]
    dsimp only [mu] at htr
    rw [← h1, ← h2] at htr
    exact (mul_lt_mul_iff_right₀ hn_pos).mp htr

/-- Predecessor `k`-tuple obtained by prepending `a` and dropping the last coordinate of `s`. -/
@[expose] def prevState {k : ℕ} (a : ℝ) (s : Fin k → ℝ) : Fin k → ℝ :=
  fun j ↦ if hj : j.1 = 0 then a else s ⟨j.1 - 1, by omega⟩

/-- Definitional unfolding of `prevState`. -/
theorem prevState_def {k : ℕ} (a : ℝ) (s : Fin k → ℝ) :
    prevState a s = fun j ↦ if _ : j.1 = 0 then a else s ⟨j.1 - 1, by omega⟩ := rfl

@[simp, grind =]
theorem prevState_zero {k : ℕ} (hk : 0 < k) (a : ℝ) (s : Fin k → ℝ) :
    prevState a s ⟨0, hk⟩ = a := by
  simp [prevState]

@[simp, grind =]
theorem prevState_succ {k : ℕ} (a : ℝ) (s : Fin k → ℝ) (j : ℕ) (hj : j + 1 < k) :
    prevState a s ⟨j + 1, hj⟩ = s ⟨j, by omega⟩ := by
  simp [prevState]

/-- Recursive Viterbi trellis cost `C_t(s)` for state `s : Fin k → ℝ` at stage `t` (`t + k ≤ n`),
minimizing the prefix trellis cost over all `Xb`-valued trajectories ending in `s` (`0 ∉ Xb`). -/
@[expose] noncomputable def viterbiCost {n k : ℕ} (hk : 1 ≤ k) (Xb : Finset ℝ) (hXb : Xb.Nonempty)
    (y : Fin n → ℝ) (mu : ℝ) (w : (Fin k → ℝ) → ℝ) : ℕ → (Fin k → ℝ) → ℝ
  | 0, s => by
      classical
      exact if (0 : ℝ) ∉ Xb then
        (∑ j : Fin k,
          if hj : j.1 < n then Real.log (s j ^ 2) + y ⟨j.1, hj⟩ ^ 2 / s j ^ 2 else 0) +
          mu * w s
      else 0
  | t + 1, s => by
      classical
      exact if (0 : ℝ) ∉ Xb then
        (if h : t + k < n then
          Real.log (s ⟨k - 1, by omega⟩ ^ 2) + y ⟨t + k, h⟩ ^ 2 / s ⟨k - 1, by omega⟩ ^ 2
        else 0) + mu * w s +
          (Xb.image (fun a ↦ viterbiCost hk Xb hXb y mu w t (prevState a s))).min'
            (hXb.image _)
      else 0

/-- Evaluation of `viterbiCost` at stage `0` under `0 ∉ Xb`. -/
theorem viterbiCost_zero {n k : ℕ} (hk : 1 ≤ k) (Xb : Finset ℝ) (hXb : Xb.Nonempty)
    (hXb0 : (0 : ℝ) ∉ Xb) (y : Fin n → ℝ) (mu : ℝ) (w : (Fin k → ℝ) → ℝ) (s : Fin k → ℝ) :
    viterbiCost hk Xb hXb y mu w 0 s =
      (∑ j : Fin k,
        if hj : j.1 < n then Real.log (s j ^ 2) + y ⟨j.1, hj⟩ ^ 2 / s j ^ 2 else 0) +
        mu * w s := by
  classical
  change (if (0 : ℝ) ∉ Xb then _ else 0) = _
  simp only [hXb0, not_false_eq_true, ↓reduceIte]

/-- Evaluation of `viterbiCost` at stage `t + 1` under `0 ∉ Xb`. -/
theorem viterbiCost_succ {n k : ℕ} (hk : 1 ≤ k) (Xb : Finset ℝ) (hXb : Xb.Nonempty)
    (hXb0 : (0 : ℝ) ∉ Xb) (y : Fin n → ℝ) (mu : ℝ) (w : (Fin k → ℝ) → ℝ) (t : ℕ)
    (s : Fin k → ℝ) :
    viterbiCost hk Xb hXb y mu w (t + 1) s =
      (if h : t + k < n then
        Real.log (s ⟨k - 1, by omega⟩ ^ 2) + y ⟨t + k, h⟩ ^ 2 / s ⟨k - 1, by omega⟩ ^ 2
      else 0) + mu * w s +
        (Xb.image (fun a ↦ viterbiCost hk Xb hXb y mu w t (prevState a s))).min'
          (hXb.image _) := by
  classical
  change (if (0 : ℝ) ∉ Xb then _ else 0) = _
  simp only [hXb0, not_false_eq_true, ↓reduceIte]

private theorem viterbiCost_spec {n k : ℕ} (hk : 1 ≤ k) (Xb : Finset ℝ) (hXb : Xb.Nonempty)
    (hXb0 : (0 : ℝ) ∉ Xb) (y : Fin n → ℝ) (mu : ℝ) (w : (Fin k → ℝ) → ℝ) :
    ∀ (t : ℕ) (ht : t + k ≤ n) (s : Fin k → ℝ) (hs : ∀ j, s j ∈ Xb),
      (∀ u : Fin (t + k) → ℝ, (∀ i, u i ∈ Xb) →
        (∀ j : Fin k, u ⟨t + j.1, by omega⟩ = s j) →
        viterbiCost hk Xb hXb y mu w t s ≤
          (∑ i : Fin (t + k), (Real.log (u i ^ 2) + y ⟨i.1, by omega⟩ ^ 2 / u i ^ 2)) +
            mu * ∑ i : Fin (t + 1), w (fun j : Fin k ↦ u ⟨i.1 + j.1, by omega⟩)) ∧
      ∃ u : Fin (t + k) → ℝ, (∀ i, u i ∈ Xb) ∧
        (∀ j : Fin k, u ⟨t + j.1, by omega⟩ = s j) ∧
        viterbiCost hk Xb hXb y mu w t s =
          (∑ i : Fin (t + k), (Real.log (u i ^ 2) + y ⟨i.1, by omega⟩ ^ 2 / u i ^ 2)) +
            mu * ∑ i : Fin (t + 1), w (fun j : Fin k ↦ u ⟨i.1 + j.1, by omega⟩) := by
  intro t
  induction t with
  | zero =>
    intro ht s hs
    constructor
    · intro u _ hus
      rw [viterbiCost_zero hk Xb hXb hXb0]
      have hsum1 :
          (∑ i : Fin (0 + k), (Real.log (u i ^ 2) + y ⟨i.1, by omega⟩ ^ 2 / u i ^ 2)) =
            ∑ j : Fin k, if hj : j.1 < n then
              Real.log (s j ^ 2) + y ⟨j.1, hj⟩ ^ 2 / s j ^ 2 else 0 := by
        refine Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; ext; exact Fin.mk.inj h
        · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_univ _, by ext; rfl⟩
        · intro i _
          have hin : i.1 < n := by omega
          have hi_eq : u i = s ⟨i.1, by omega⟩ := by
            have h0 := hus ⟨i.1, by omega⟩
            simpa using h0
          simp only [hin, ↓reduceDIte, hi_eq]
      have hsum2 : (∑ i : Fin 1, w (fun j : Fin k ↦ u ⟨i.1 + j.1, by omega⟩)) = w s := by
        rw [Fin.sum_univ_one]
        congr 1
        ext j
        simpa using hus j
      rw [hsum1, hsum2]
    · refine ⟨fun i ↦ s ⟨i.1, by omega⟩, fun i ↦ hs _, fun j ↦ by simp, ?_⟩
      rw [viterbiCost_zero hk Xb hXb hXb0]
      have hsum1 :
          (∑ i : Fin (0 + k),
            (Real.log (s ⟨i.1, by omega⟩ ^ 2) +
              y ⟨i.1, by omega⟩ ^ 2 / s ⟨i.1, by omega⟩ ^ 2)) =
            ∑ j : Fin k, if hj : j.1 < n then
              Real.log (s j ^ 2) + y ⟨j.1, hj⟩ ^ 2 / s j ^ 2 else 0 := by
        refine Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; ext; exact Fin.mk.inj h
        · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_univ _, by ext; rfl⟩
        · intro i _
          have hin : i.1 < n := by omega
          simp only [hin, ↓reduceDIte]
      have hsum2 : (∑ i : Fin 1, w (fun j : Fin k ↦ s ⟨(i.1 + j.1), by omega⟩)) = w s := by
        rw [Fin.sum_univ_one]
        congr 1
        ext j
        simp
      rw [hsum1, hsum2]
  | succ t ih =>
    intro ht s hs
    have ht_le : t + k ≤ n := by omega
    have htk_lt : t + k < n := by omega
    have hprev_mem : ∀ a ∈ Xb, ∀ j : Fin k, prevState a s j ∈ Xb := by
      intro a ha j
      dsimp only [prevState]
      split_ifs
      · exact ha
      · exact hs _
    constructor
    · intro u hu hus
      let a : ℝ := u ⟨t, by omega⟩
      have ha : a ∈ Xb := hu _
      let uPrefix : Fin (t + k) → ℝ := fun i ↦ u ⟨i.1, by omega⟩
      have huPrefix_mem : ∀ i, uPrefix i ∈ Xb := fun i ↦ hu _
      have huPrefix_end : ∀ j : Fin k, uPrefix ⟨t + j.1, by omega⟩ = prevState a s j := by
        intro j
        rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
        · have hj_eq : j = ⟨0, hk⟩ := by ext; exact hj0
          rw [hj_eq, prevState_zero]
          simp [uPrefix, a]
        · obtain ⟨m, hm⟩ : ∃ m, j.1 = m + 1 := ⟨j.1 - 1, by omega⟩
          have hj_eq : j = ⟨m + 1, by omega⟩ := by ext; exact hm
          rw [hj_eq, prevState_succ]
          have h1 := hus ⟨m, by omega⟩
          simpa [uPrefix, show t + 1 + m = t + (m + 1) by omega] using h1
      have hih := (ih ht_le (prevState a s) (hprev_mem a ha)).1 uPrefix huPrefix_mem huPrefix_end
      have hmin_le : (Xb.image (fun x ↦ viterbiCost hk Xb hXb y mu w t (prevState x s))).min'
          (hXb.image _) ≤ viterbiCost hk Xb hXb y mu w t (prevState a s) :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ ha)
      have hsplit1 :
          (∑ i : Fin (t + 1 + k), (Real.log (u i ^ 2) + y ⟨i.1, by omega⟩ ^ 2 / u i ^ 2)) =
            (∑ i : Fin (t + k),
              (Real.log (uPrefix i ^ 2) + y ⟨i.1, by omega⟩ ^ 2 / uPrefix i ^ 2)) +
              (Real.log (s ⟨k - 1, by omega⟩ ^ 2) +
                y ⟨t + k, htk_lt⟩ ^ 2 / s ⟨k - 1, by omega⟩ ^ 2) := by
        let eSum : Fin ((t + k) + 1) ≃ Fin (t + 1 + k) := (Fin.castOrderIso (by omega)).toEquiv
        have hreindex :
            (∑ i : Fin ((t + k) + 1),
              (Real.log (u (eSum i) ^ 2) + y ⟨(eSum i).1, by omega⟩ ^ 2 / u (eSum i) ^ 2)) =
              ∑ i : Fin (t + 1 + k),
                (Real.log (u i ^ 2) + y ⟨i.1, by omega⟩ ^ 2 / u i ^ 2) :=
          Fintype.sum_equiv eSum
            (fun i ↦ Real.log (u (eSum i) ^ 2) + y ⟨(eSum i).1, by omega⟩ ^ 2 / u (eSum i) ^ 2)
            (fun i ↦ Real.log (u i ^ 2) + y ⟨i.1, by omega⟩ ^ 2 / u i ^ 2)
            (fun _ ↦ rfl)
        have hleft :
            (∑ i : Fin (t + k),
              (Real.log (u (eSum i.castSucc) ^ 2) +
                y ⟨(eSum i.castSucc).1, by omega⟩ ^ 2 / u (eSum i.castSucc) ^ 2)) =
              ∑ i : Fin (t + k),
                (Real.log (uPrefix i ^ 2) + y ⟨i.1, by omega⟩ ^ 2 / uPrefix i ^ 2) := rfl
        have hright :
            Real.log (u (eSum (Fin.last (t + k))) ^ 2) +
              y ⟨(eSum (Fin.last (t + k))).1, by omega⟩ ^ 2 / u (eSum (Fin.last (t + k))) ^ 2 =
              Real.log (s ⟨k - 1, by omega⟩ ^ 2) +
                y ⟨t + k, htk_lt⟩ ^ 2 / s ⟨k - 1, by omega⟩ ^ 2 := by
          have hval : (eSum (Fin.last (t + k))).1 = t + 1 + (k - 1) := by simp [eSum]; omega
          have hlast := hus ⟨k - 1, by omega⟩
          have hu_eq : u (eSum (Fin.last (t + k))) = s ⟨k - 1, by omega⟩ := by
            have heq : eSum (Fin.last (t + k)) = ⟨t + 1 + (k - 1), by omega⟩ := by
              ext; exact hval
            rw [heq, hlast]
          have hidx2 : (⟨(eSum (Fin.last (t + k))).1, by omega⟩ : Fin n) = ⟨t + k, htk_lt⟩ := by
            ext; simp [eSum]
          rw [hu_eq, hidx2]
        rw [← hreindex, Fin.sum_univ_castSucc, hleft, hright]
      have hsplit2 : (∑ i : Fin (t + 1 + 1),
          w (fun j : Fin k ↦ u ⟨i.1 + j.1, by omega⟩)) =
          (∑ i : Fin (t + 1), w (fun j : Fin k ↦ uPrefix ⟨i.1 + j.1, by omega⟩)) + w s := by
        rw [Fin.sum_univ_castSucc]
        congr 2
        ext j
        have h1 := hus j
        simpa using h1
      rw [viterbiCost_succ hk Xb hXb hXb0]
      simp only [htk_lt, ↓reduceDIte]
      rw [hsplit1, hsplit2]
      linarith
    · obtain ⟨a, ha, ha_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hXb.image
        (fun x ↦ viterbiCost hk Xb hXb y mu w t (prevState x s))))
      obtain ⟨uPrefix, huPrefix_mem, huPrefix_end, hih⟩ :=
        (ih ht_le (prevState a s) (hprev_mem a ha)).2
      let u : Fin (t + 1 + k) → ℝ := fun i ↦
        if hi : i.1 < t + k then uPrefix ⟨i.1, hi⟩ else s ⟨k - 1, by omega⟩
      have hu_mem : ∀ i, u i ∈ Xb := by
        intro i
        dsimp only [u]
        split_ifs
        · exact huPrefix_mem _
        · exact hs _
      have hu_end : ∀ j : Fin k, u ⟨t + 1 + j.1, by omega⟩ = s j := by
        intro j
        dsimp only [u]
        split_ifs with hj
        · have hj1 : j.1 + 1 < k := by omega
          have h1 := huPrefix_end ⟨j.1 + 1, hj1⟩
          rw [prevState_succ] at h1
          simpa [show t + (j.1 + 1) = t + 1 + j.1 by omega] using h1
        · have hj_eq : j = ⟨k - 1, by omega⟩ := by ext; simp; omega
          congr 1
          exact hj_eq.symm
      have hsplit1 :
          (∑ i : Fin (t + 1 + k), (Real.log (u i ^ 2) + y ⟨i.1, by omega⟩ ^ 2 / u i ^ 2)) =
            (∑ i : Fin (t + k),
              (Real.log (uPrefix i ^ 2) + y ⟨i.1, by omega⟩ ^ 2 / uPrefix i ^ 2)) +
              (Real.log (s ⟨k - 1, by omega⟩ ^ 2) +
                y ⟨t + k, htk_lt⟩ ^ 2 / s ⟨k - 1, by omega⟩ ^ 2) := by
        let eSum : Fin ((t + k) + 1) ≃ Fin (t + 1 + k) := (Fin.castOrderIso (by omega)).toEquiv
        have hreindex :
            (∑ i : Fin ((t + k) + 1),
              (Real.log (u (eSum i) ^ 2) + y ⟨(eSum i).1, by omega⟩ ^ 2 / u (eSum i) ^ 2)) =
              ∑ i : Fin (t + 1 + k),
                (Real.log (u i ^ 2) + y ⟨i.1, by omega⟩ ^ 2 / u i ^ 2) :=
          Fintype.sum_equiv eSum
            (fun i ↦ Real.log (u (eSum i) ^ 2) + y ⟨(eSum i).1, by omega⟩ ^ 2 / u (eSum i) ^ 2)
            (fun i ↦ Real.log (u i ^ 2) + y ⟨i.1, by omega⟩ ^ 2 / u i ^ 2)
            (fun _ ↦ rfl)
        rw [← hreindex, Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi : (eSum i.castSucc).1 < t + k := by simp [eSum]
          have hu_eq : u (eSum i.castSucc) = uPrefix i := by
            simp only [u, hi, ↓reduceDIte]
            congr 1
          have hidx2 : (⟨(eSum i.castSucc).1, by omega⟩ : Fin n) = ⟨i.1, by omega⟩ := by
            ext; simp [eSum]
          rw [hu_eq, hidx2]
        · have hnot : ¬ (eSum (Fin.last (t + k))).1 < t + k := by simp [eSum]
          have hu_eq : u (eSum (Fin.last (t + k))) = s ⟨k - 1, by omega⟩ := by
            simp [u, hnot]
          have hidx2 : (⟨(eSum (Fin.last (t + k))).1, by omega⟩ : Fin n) = ⟨t + k, htk_lt⟩ := by
            ext; simp [eSum]
          rw [hu_eq, hidx2]
      have hsplit2 : (∑ i : Fin (t + 1 + 1),
          w (fun j : Fin k ↦ u ⟨i.1 + j.1, by omega⟩)) =
          (∑ i : Fin (t + 1), w (fun j : Fin k ↦ uPrefix ⟨i.1 + j.1, by omega⟩)) + w s := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          ext j
          simp [u, show i.1 + j.1 < t + k by omega]
        · congr 1
          ext j
          have h1 := hu_end j
          simpa using h1
      refine ⟨u, hu_mem, hu_end, ?_⟩
      rw [viterbiCost_succ hk Xb hXb hXb0]
      simp only [htk_lt, ↓reduceDIte]
      rw [← ha_eq, hih, hsplit1, hsplit2]
      ring

/-- **Viterbi Dynamic Programming Optimality**: for any nonempty finite quantized alphabet `Xb`
with `0 ∉ Xb` and `1 ≤ k ≤ n`, the minimum of `viterbiCost` over all terminal trellis states
`s : Fin k → ℝ` in `Xb^k` equals the global minimum of `trellisObj` over all `u : Fin n → ℝ` in
`Xb^n`. -/
theorem viterbiCost_min_eq_trellisObj_min {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n)
    (Xb : Finset ℝ) (hXb : Xb.Nonempty) (hXb0 : (0 : ℝ) ∉ Xb) (y : Fin n → ℝ) (mu : ℝ)
    (w : (Fin k → ℝ) → ℝ) :
    (∀ u : Fin n → ℝ, (∀ i, u i ∈ Xb) →
      ∃ s : Fin k → ℝ, (∀ j, s j ∈ Xb) ∧
        viterbiCost hk1 Xb hXb y mu w (n - k) s ≤ trellisObj hk2 y mu w u) ∧
    (∀ s : Fin k → ℝ, (∀ j, s j ∈ Xb) →
      ∃ u : Fin n → ℝ, (∀ i, u i ∈ Xb) ∧
        trellisObj hk2 y mu w u = viterbiCost hk1 Xb hXb y mu w (n - k) s) := by
  have ht : (n - k) + k = n := Nat.sub_add_cancel hk2
  let e : Fin ((n - k) + k) ≃ Fin n := (Fin.castOrderIso ht).toEquiv
  constructor
  · intro u hu
    let s : Fin k → ℝ := fun j ↦ u ⟨(n - k) + j.1, by omega⟩
    have hs : ∀ j, s j ∈ Xb := fun j ↦ hu _
    let u' : Fin ((n - k) + k) → ℝ := fun i ↦ u (e i)
    have hu' : ∀ i, u' i ∈ Xb := fun i ↦ hu _
    have hu0 : ∀ i, u i ≠ 0 := fun i ↦ ne_of_mem_of_not_mem (hu i) hXb0
    have hu'_end : ∀ j : Fin k, u' ⟨(n - k) + j.1, by omega⟩ = s j := fun j ↦ rfl
    have hspec := (viterbiCost_spec hk1 Xb hXb hXb0 y mu w (n - k) ht.le s hs).1 u' hu' hu'_end
    refine ⟨s, hs, hspec.trans_eq ?_⟩
    rw [trellisObj_eq hk1 hk2 y mu w u hu0]
    congr 1
    refine Finset.sum_bij (fun i _ ↦ e i) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun i _ ↦ ⟨e.symm i, Finset.mem_univ _, e.apply_symm_apply i⟩)
      (fun i _ ↦ rfl)
  · intro s hs
    obtain ⟨u', hu', _, heq⟩ := (viterbiCost_spec hk1 Xb hXb hXb0 y mu w (n - k) ht.le s hs).2
    let u : Fin n → ℝ := fun i ↦ u' (e.symm i)
    have hu_mem : ∀ i, u i ∈ Xb := fun i ↦ hu' _
    have hu0 : ∀ i, u i ≠ 0 := fun i ↦ ne_of_mem_of_not_mem (hu_mem i) hXb0
    refine ⟨u, hu_mem, ?_⟩
    rw [heq, trellisObj_eq hk1 hk2 y mu w u hu0]
    congr 1
    refine Finset.sum_bij (fun i _ ↦ e.symm i) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun i _ ↦ ⟨e i, Finset.mem_univ _, e.symm_apply_apply i⟩)
      (fun i _ ↦ rfl)

/-- **Viterbi Dynamic Programming Optimality for BD-QMAP_b**: under `1 ≤ k ≤ n`, `1 ≤ b`,
`0 ∉ Xb`, quantized `Xb` (`∀ x ∈ Xb, [x]_b = x`), and positive weights `w > 0` on `S`, minimizing
`viterbiCost` at terminal stage `n - k` produces a global minimizer `IsBdqmapDiscreteMinimizer` of
`bdqmapQuantizedObj` (and equivalently `bdqmapObj`) over `Xb^n`. -/
theorem viterbiCost_min_eq_bdqmapDiscreteObj_min {n k b : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n)
    (hb : 1 ≤ b) (Xb : Finset ℝ) (hXb : Xb.Nonempty) (hXb0 : (0 : ℝ) ∉ Xb)
    (hXbq : ∀ x ∈ Xb, quantize b x = x) (S : Finset (Fin k → ℝ))
    (hS : ∀ s : Fin k → ℝ, (∀ j, s j ∈ Xb) → s ∈ S) (lam : ℝ) (w : (Fin k → ℝ) → ℝ)
    (hw : ∀ a ∈ S, 0 < w a) (y : Fin n → ℝ) :
    let mu : ℝ := ((n : ℝ) / ((n - k + 1 : ℕ) : ℝ)) * (lam / (b : ℝ))
    ∀ sStar : Fin k → ℝ, (∀ j, sStar j ∈ Xb) →
      (∀ s : Fin k → ℝ, (∀ j, s j ∈ Xb) →
        viterbiCost hk1 Xb hXb y mu w (n - k) sStar ≤ viterbiCost hk1 Xb hXb y mu w (n - k) s) →
      ∃ uStar : Fin n → ℝ, IsBdqmapDiscreteMinimizer Xb S b lam w y uStar ∧
        (n : ℝ) * bdqmapQuantizedObj S b lam w y uStar =
          viterbiCost hk1 Xb hXb y mu w (n - k) sStar := by
  intro mu sStar hsStar hs_min
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hk1 hk2)
  have hn1 : 1 ≤ n := lt_of_lt_of_le hk1 hk2
  have hspec := viterbiCost_min_eq_trellisObj_min hk1 hk2 Xb hXb hXb0 y mu w
  obtain ⟨uStar, huStar, huStar_eq⟩ := hspec.2 sStar hsStar
  refine ⟨uStar, ⟨hn1, hk1, hk2, hb, hXb0, hXbq, hw, huStar, fun v hv ↦ ?_⟩, ?_⟩
  · obtain ⟨s, hs, hs_le⟩ := hspec.1 v hv
    have htr : trellisObj hk2 y mu w uStar ≤ trellisObj hk2 y mu w v :=
      huStar_eq.symm ▸ (hs_min s hs).trans hs_le
    rw [← bdqmapDiscreteObj_eq_trellisObj hk1 hk2 hb Xb hXb0 hXbq S hS lam w y uStar huStar,
      ← bdqmapDiscreteObj_eq_trellisObj hk1 hk2 hb Xb hXb0 hXbq S hS lam w y v hv] at htr
    exact (mul_le_mul_iff_right₀ hn_pos).mp htr
  · rw [bdqmapDiscreteObj_eq_trellisObj hk1 hk2 hb Xb hXb0 hXbq S hS lam w y uStar huStar,
      huStar_eq]

/-- Existence of an optimal terminal trellis state `sStar ∈ Xb^k` and corresponding global
BD-QMAP_b discrete minimizer `uStar ∈ Xb^n` attaining the minimum Viterbi cost. -/
theorem exists_viterbiCost_min {n k b : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n)
    (hb : 1 ≤ b) (Xb : Finset ℝ) (hXb : Xb.Nonempty) (hXb0 : (0 : ℝ) ∉ Xb)
    (hXbq : ∀ x ∈ Xb, quantize b x = x) (S : Finset (Fin k → ℝ))
    (hS : ∀ s : Fin k → ℝ, (∀ j, s j ∈ Xb) → s ∈ S) (lam : ℝ) (w : (Fin k → ℝ) → ℝ)
    (hw : ∀ a ∈ S, 0 < w a) (y : Fin n → ℝ) :
    let mu : ℝ := ((n : ℝ) / ((n - k + 1 : ℕ) : ℝ)) * (lam / (b : ℝ))
    ∃ sStar : Fin k → ℝ, (∀ j, sStar j ∈ Xb) ∧
      (∀ s : Fin k → ℝ, (∀ j, s j ∈ Xb) →
        viterbiCost hk1 Xb hXb y mu w (n - k) sStar ≤ viterbiCost hk1 Xb hXb y mu w (n - k) s) ∧
      ∃ uStar : Fin n → ℝ, IsBdqmapDiscreteMinimizer Xb S b lam w y uStar ∧
        (n : ℝ) * bdqmapQuantizedObj S b lam w y uStar =
          viterbiCost hk1 Xb hXb y mu w (n - k) sStar := by
  intro mu
  have hne : (Fintype.piFinset fun _ : Fin k ↦ Xb).Nonempty :=
    Fintype.piFinset_nonempty.mpr fun _ ↦ hXb
  obtain ⟨sStar, hsStar_mem, hs_min⟩ :=
    Finset.exists_min_image (Fintype.piFinset fun _ : Fin k ↦ Xb)
      (fun s ↦ viterbiCost hk1 Xb hXb y mu w (n - k) s) hne
  have hsStar : ∀ j, sStar j ∈ Xb := Fintype.mem_piFinset.mp hsStar_mem
  have hs_min' : ∀ s : Fin k → ℝ, (∀ j, s j ∈ Xb) →
      viterbiCost hk1 Xb hXb y mu w (n - k) sStar ≤ viterbiCost hk1 Xb hXb y mu w (n - k) s :=
    fun s hs ↦ hs_min s (Fintype.mem_piFinset.mpr hs)
  obtain ⟨uStar, huStar, huStar_eq⟩ :=
    viterbiCost_min_eq_bdqmapDiscreteObj_min hk1 hk2 hb Xb hXb hXb0 hXbq S hS lam w hw y
      sStar hsStar hs_min'
  exact ⟨sStar, hsStar, hs_min', uStar, huStar, huStar_eq⟩

/-- Specialization of `viterbiCost_min_eq_bdqmapDiscreteObj_min` to learned weights
`w = qmapWeights μ k b hk2` when every cell in `S = Xb^k` has probability strictly
between `0` and `1` under probability measure `μ`. -/
theorem viterbiCost_min_eq_bdqmapDiscreteObj_qmapWeights_min {n k b : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ n) (hb : 1 ≤ b) (μ : Measure (Fin n → ℝ))
    (Xb : Finset ℝ) (hXb : Xb.Nonempty) (hXb0 : (0 : ℝ) ∉ Xb)
    (hXbq : ∀ x ∈ Xb, quantize b x = x) (S : Finset (Fin k → ℝ))
    (hS : ∀ s : Fin k → ℝ, s ∈ S ↔ ∀ j, s j ∈ Xb)
    (hprob : ∀ s ∈ S,
      0 < μ.real {x | quantizeVec b (fun j : Fin k ↦ x ⟨j.1, lt_of_lt_of_le j.2 hk2⟩) = s} ∧
      μ.real {x | quantizeVec b (fun j : Fin k ↦ x ⟨j.1, lt_of_lt_of_le j.2 hk2⟩) = s} < 1)
    (lam : ℝ) (y : Fin n → ℝ) :
    let w : (Fin k → ℝ) → ℝ := qmapWeights μ k b hk2
    let mu : ℝ := ((n : ℝ) / ((n - k + 1 : ℕ) : ℝ)) * (lam / (b : ℝ))
    ∀ sStar : Fin k → ℝ, (∀ j, sStar j ∈ Xb) →
      (∀ s : Fin k → ℝ, (∀ j, s j ∈ Xb) →
        viterbiCost hk1 Xb hXb y mu w (n - k) sStar ≤ viterbiCost hk1 Xb hXb y mu w (n - k) s) →
      ∃ uStar : Fin n → ℝ, IsBdqmapDiscreteMinimizer Xb S b lam w y uStar ∧
        (n : ℝ) * bdqmapQuantizedObj S b lam w y uStar =
          viterbiCost hk1 Xb hXb y mu w (n - k) sStar := by
  intro w mu sStar hsStar hs_min
  have hw : ∀ a ∈ S, 0 < w a := fun a ha ↦
    qmapWeights_pos μ hk1 hk2 hb (hprob a ha).1 (hprob a ha).2
  exact viterbiCost_min_eq_bdqmapDiscreteObj_min hk1 hk2 hb Xb hXb hXb0 hXbq S
    (fun s hs ↦ (hS s).mpr hs) lam w hw y sStar hsStar hs_min

end Papers.arxiv_2501_11860
