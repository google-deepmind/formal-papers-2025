module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Shenoy, "The discrete renewal theorem
   with bounded interevent times", arXiv:2510.14020 (v1), https://arxiv.org/abs/2510.14020, DOI:
   https://doi.org/10.1017/mag.2023.73. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14020.Theorem1

/-!
# Sliding-Window Bounds and Strict Window Inequalities

Sliding-window extrema `windowMax` (`Mₙ`) and `windowMin` (`mₙ`) for discrete renewal sequences
`renewalProb P X` under bounded jump support `HasBoundedJumpSupport`, together with boundedness,
attainment, monotonicity (`antitoneOn_windowMax`, `monotoneOn_windowMin`), monotone convergence
(`tendsto_windowMax`, `tendsto_windowMin`), and strict window inequalities
(`theorem2_strict_lt_windowMax`, `theorem2_windowMin_strict_lt`).

## Main declarations

* `Papers.«arxiv-2510.14020».windowMax`, `Papers.«arxiv-2510.14020».windowMin`: sliding-window
  maximum `Mₙ` and minimum `mₙ` of `(u_{n - S}, ..., u_{n - 1})` guarded for `1 ≤ S`.
* `Papers.«arxiv-2510.14020».renewalProb_le_windowMax_of_hasBoundedJumpSupport`,
  `Papers.«arxiv-2510.14020».windowMin_le_renewalProb_of_hasBoundedJumpSupport`: window enclosure
  `mₙ ≤ uₙ ≤ Mₙ` for `n ≥ S`.
* `Papers.«arxiv-2510.14020».antitoneOn_windowMax`,
  `Papers.«arxiv-2510.14020».monotoneOn_windowMin`, `Papers.«arxiv-2510.14020».tendsto_windowMax`,
  `Papers.«arxiv-2510.14020».tendsto_windowMin`: monotonicity on `Set.Ici S` and monotone
  convergence to finite limits `M` and `m`.
* `Papers.«arxiv-2510.14020».theorem2_strict_lt_windowMax`,
  `Papers.«arxiv-2510.14020».theorem2_windowMin_strict_lt`: strict window inequalities
  `mₙ < uₙ < Mₙ` for `n ≥ S` under `2 ≤ S` and positive jump probabilities on `Finset.Icc 1 S`.

## Source correspondence

* `2.Convergence.tex` (lines 11--18, 38):
  `Papers.«arxiv-2510.14020».windowMax`, `Papers.«arxiv-2510.14020».windowMin`,
  `Papers.«arxiv-2510.14020».antitoneOn_windowMax`,
  `Papers.«arxiv-2510.14020».monotoneOn_windowMin`, `Papers.«arxiv-2510.14020».tendsto_windowMax`,
  `Papers.«arxiv-2510.14020».tendsto_windowMin`,
  `Papers.«arxiv-2510.14020».theorem2_strict_lt_windowMax`,
  `Papers.«arxiv-2510.14020».theorem2_windowMin_strict_lt`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2510_14020

section WindowExtrema

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The sliding-window maximum `Mₙ = max {u_{n - j} | 1 ≤ j ≤ S}` when `1 ≤ S`, defaulting to
`renewalProb P X n` when `S = 0`. -/
@[nolint defsWithUnderscore]
def windowMax (P : Measure Ω) (X : ℕ → Ω → ℕ) (S n : ℕ) : ℝ :=
  if hS : 1 ≤ S then
    (Finset.Icc 1 S).sup' (Finset.nonempty_Icc.2 hS) fun j ↦ renewalProb P X (n - j)
  else renewalProb P X n

/-- Definitional formula for `Papers.«arxiv-2510.14020».windowMax`. -/
theorem windowMax_def (P : Measure Ω) (X : ℕ → Ω → ℕ) (S n : ℕ) :
    windowMax P X S n =
      if hS : 1 ≤ S then
        (Finset.Icc 1 S).sup' (Finset.nonempty_Icc.2 hS) fun j ↦ renewalProb P X (n - j)
      else renewalProb P X n := (rfl)

/-- The sliding-window minimum `mₙ = min {u_{n - j} | 1 ≤ j ≤ S}` when `1 ≤ S`, defaulting to
`renewalProb P X n` when `S = 0`. -/
@[nolint defsWithUnderscore]
def windowMin (P : Measure Ω) (X : ℕ → Ω → ℕ) (S n : ℕ) : ℝ :=
  if hS : 1 ≤ S then
    (Finset.Icc 1 S).inf' (Finset.nonempty_Icc.2 hS) fun j ↦ renewalProb P X (n - j)
  else renewalProb P X n

/-- Definitional formula for `Papers.«arxiv-2510.14020».windowMin`. -/
theorem windowMin_def (P : Measure Ω) (X : ℕ → Ω → ℕ) (S n : ℕ) :
    windowMin P X S n =
      if hS : 1 ≤ S then
        (Finset.Icc 1 S).inf' (Finset.nonempty_Icc.2 hS) fun j ↦ renewalProb P X (n - j)
      else renewalProb P X n := (rfl)

/-- Every window term `renewalProb P X (n - j)` for `j ∈ Finset.Icc 1 S` is at most
`windowMax P X S n`. -/
theorem le_windowMax (P : Measure Ω) (X : ℕ → Ω → ℕ) {S n j : ℕ}
    (hj : j ∈ Finset.Icc 1 S) : renewalProb P X (n - j) ≤ windowMax P X S n := by
  have hS : 1 ≤ S := (Finset.mem_Icc.1 hj).1.trans (Finset.mem_Icc.1 hj).2
  rw [windowMax_def, dite_eq_left hS]
  exact Finset.le_sup' (fun k ↦ renewalProb P X (n - k)) hj

/-- If `1 ≤ S` and every term `renewalProb P X (n - j)` for `j ∈ Finset.Icc 1 S` is at most
`c`, then `windowMax P X S n ≤ c`. -/
theorem windowMax_le (P : Measure Ω) (X : ℕ → Ω → ℕ) {S n : ℕ} (hS : 1 ≤ S) {c : ℝ}
    (hc : ∀ j ∈ Finset.Icc 1 S, renewalProb P X (n - j) ≤ c) :
    windowMax P X S n ≤ c := by
  rw [windowMax_def, dite_eq_left hS]
  exact Finset.sup'_le (Finset.nonempty_Icc.2 hS) _ hc

/-- `windowMin P X S n` is at most every window term `renewalProb P X (n - j)` for
`j ∈ Finset.Icc 1 S`. -/
theorem windowMin_le (P : Measure Ω) (X : ℕ → Ω → ℕ) {S n j : ℕ}
    (hj : j ∈ Finset.Icc 1 S) : windowMin P X S n ≤ renewalProb P X (n - j) := by
  have hS : 1 ≤ S := (Finset.mem_Icc.1 hj).1.trans (Finset.mem_Icc.1 hj).2
  rw [windowMin_def, dite_eq_left hS]
  exact Finset.inf'_le (fun k ↦ renewalProb P X (n - k)) hj

/-- If `1 ≤ S` and `c ≤ renewalProb P X (n - j)` for all `j ∈ Finset.Icc 1 S`, then
`c ≤ windowMin P X S n`. -/
theorem le_windowMin (P : Measure Ω) (X : ℕ → Ω → ℕ) {S n : ℕ} (hS : 1 ≤ S) {c : ℝ}
    (hc : ∀ j ∈ Finset.Icc 1 S, c ≤ renewalProb P X (n - j)) :
    c ≤ windowMin P X S n := by
  rw [windowMin_def, dite_eq_left hS]
  exact Finset.le_inf' (Finset.nonempty_Icc.2 hS) _ hc

/-- The window minimum never exceeds the window maximum. -/
theorem windowMin_le_windowMax (P : Measure Ω) (X : ℕ → Ω → ℕ) (S n : ℕ) :
    windowMin P X S n ≤ windowMax P X S n := by
  by_cases hS : 1 ≤ S
  · have h1 : 1 ∈ Finset.Icc 1 S := Finset.mem_Icc.2 ⟨le_rfl, hS⟩
    exact (windowMin_le P X h1).trans (le_windowMax P X h1)
  · rw [windowMin_def, windowMax_def, dite_eq_right hS, dite_eq_right hS]

/-- The window maximum is nonnegative. -/
theorem windowMax_nonneg (P : Measure Ω) (X : ℕ → Ω → ℕ) (S n : ℕ) :
    0 ≤ windowMax P X S n := by
  by_cases hS : 1 ≤ S
  · exact (renewalProb_nonneg P X (n - 1)).trans
      (le_windowMax P X (Finset.mem_Icc.2 ⟨le_rfl, hS⟩))
  · rw [windowMax_def, dite_eq_right hS]
    exact renewalProb_nonneg P X n

/-- Under a probability measure, the window maximum is at most `1`. -/
theorem windowMax_le_one {P : Measure Ω} [IsProbabilityMeasure P] (X : ℕ → Ω → ℕ) (S n : ℕ) :
    windowMax P X S n ≤ 1 := by
  by_cases hS : 1 ≤ S
  · exact windowMax_le P X hS fun j _ ↦ renewalProb_le_one X (n - j)
  · rw [windowMax_def, dite_eq_right hS]
    exact renewalProb_le_one X n

/-- The window minimum is nonnegative. -/
theorem windowMin_nonneg (P : Measure Ω) (X : ℕ → Ω → ℕ) (S n : ℕ) :
    0 ≤ windowMin P X S n := by
  by_cases hS : 1 ≤ S
  · exact le_windowMin P X hS fun j _ ↦ renewalProb_nonneg P X (n - j)
  · rw [windowMin_def, dite_eq_right hS]
    exact renewalProb_nonneg P X n

/-- Under a probability measure, the window minimum is at most `1`. -/
theorem windowMin_le_one {P : Measure Ω} [IsProbabilityMeasure P] (X : ℕ → Ω → ℕ) (S n : ℕ) :
    windowMin P X S n ≤ 1 :=
  (windowMin_le_windowMax P X S n).trans (windowMax_le_one X S n)

/-- When `1 ≤ S`, the window minimum is attained at some index `j ∈ Finset.Icc 1 S`. -/
theorem exists_mem_Icc_windowMin_eq (P : Measure Ω) (X : ℕ → Ω → ℕ) {S : ℕ} (hS : 1 ≤ S)
    (n : ℕ) : ∃ j ∈ Finset.Icc 1 S, windowMin P X S n = renewalProb P X (n - j) := by
  rw [windowMin_def, dite_eq_left hS]
  exact Finset.exists_mem_eq_inf' (Finset.nonempty_Icc.2 hS) fun j ↦ renewalProb P X (n - j)

/-- When `1 ≤ S`, the window maximum is attained at some index `j ∈ Finset.Icc 1 S`. -/
theorem exists_mem_Icc_windowMax_eq (P : Measure Ω) (X : ℕ → Ω → ℕ) {S : ℕ} (hS : 1 ≤ S)
    (n : ℕ) : ∃ j ∈ Finset.Icc 1 S, windowMax P X S n = renewalProb P X (n - j) := by
  rw [windowMax_def, dite_eq_left hS]
  exact Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.2 hS) fun j ↦ renewalProb P X (n - j)

/-- Under bounded jump support `S`, the jump probabilities on `Finset.Icc 1 S` sum to `1`. -/
theorem sum_jumpProb_Icc_eq_one {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℕ} (hX0 : AEMeasurable (X 0) P) (hpos : P {ω | X 0 ω = 0} = 0) {S : ℕ}
    (hbdd : HasBoundedJumpSupport P X S) :
    ∑ j ∈ Finset.Icc 1 S, jumpProb P X j = 1 := by
  have hsub := jumpTailProb_eq_one_sub_sum hX0 hpos S
  have hzero := jumpTailProb_eq_zero_of_hasBoundedJumpSupport hbdd (le_refl S)
  linarith

/-- Fixed-length bounded-support renewal recurrence for `n ≥ S`:
`renewalProb P X n = ∑ j ∈ Finset.Icc 1 S, jumpProb P X j * renewalProb P X (n - j)`. -/
theorem renewalProb_eq_sum_Icc_of_le {P : Measure Ω} {X : ℕ → Ω → ℕ}
    (hindep : iIndepFun X P) (hid : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hpos : P {ω | X 0 ω = 0} = 0) {S : ℕ} (hbdd : HasBoundedJumpSupport P X S) {n : ℕ}
    (hn : S ≤ n) :
    renewalProb P X n = ∑ j ∈ Finset.Icc 1 S, jumpProb P X j * renewalProb P X (n - j) := by
  have := hindep.isProbabilityMeasure
  rw [obs3_theorem1_a_bounded_support hindep hid hpos hbdd
    ((one_le_of_hasBoundedJumpSupport hpos hbdd).trans hn), min_eq_right hn]

/-- Under bounded jump support `S`, `renewalProb P X n ≤ windowMax P X S n` for all `n ≥ S`. -/
theorem renewalProb_le_windowMax_of_hasBoundedJumpSupport {P : Measure Ω} {X : ℕ → Ω → ℕ}
    (hindep : iIndepFun X P) (hid : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hpos : P {ω | X 0 ω = 0} = 0) {S : ℕ} (hbdd : HasBoundedJumpSupport P X S) {n : ℕ}
    (hn : S ≤ n) : renewalProb P X n ≤ windowMax P X S n := by
  have := hindep.isProbabilityMeasure
  have hX0 : AEMeasurable (X 0) P := (hid 0).aemeasurable_fst
  rw [renewalProb_eq_sum_Icc_of_le hindep hid hpos hbdd hn]
  calc
    ∑ j ∈ Finset.Icc 1 S, jumpProb P X j * renewalProb P X (n - j)
        ≤ ∑ j ∈ Finset.Icc 1 S, jumpProb P X j * windowMax P X S n :=
      Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_left (le_windowMax P X hj) (jumpProb_nonneg P X j)
    _ = (∑ j ∈ Finset.Icc 1 S, jumpProb P X j) * windowMax P X S n := by rw [Finset.sum_mul]
    _ = windowMax P X S n := by rw [sum_jumpProb_Icc_eq_one hX0 hpos hbdd, one_mul]

/-- Under bounded jump support `S`, `windowMin P X S n ≤ renewalProb P X n` for all `n ≥ S`. -/
theorem windowMin_le_renewalProb_of_hasBoundedJumpSupport {P : Measure Ω} {X : ℕ → Ω → ℕ}
    (hindep : iIndepFun X P) (hid : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hpos : P {ω | X 0 ω = 0} = 0) {S : ℕ} (hbdd : HasBoundedJumpSupport P X S) {n : ℕ}
    (hn : S ≤ n) : windowMin P X S n ≤ renewalProb P X n := by
  have := hindep.isProbabilityMeasure
  have hX0 : AEMeasurable (X 0) P := (hid 0).aemeasurable_fst
  rw [renewalProb_eq_sum_Icc_of_le hindep hid hpos hbdd hn]
  calc
    windowMin P X S n
        = (∑ j ∈ Finset.Icc 1 S, jumpProb P X j) * windowMin P X S n := by
      rw [sum_jumpProb_Icc_eq_one hX0 hpos hbdd, one_mul]
    _ = ∑ j ∈ Finset.Icc 1 S, jumpProb P X j * windowMin P X S n := by rw [Finset.sum_mul]
    _ ≤ ∑ j ∈ Finset.Icc 1 S, jumpProb P X j * renewalProb P X (n - j) :=
      Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_left (windowMin_le P X hj) (jumpProb_nonneg P X j)

/-- One-step monotonicity of the window maximum for `n ≥ S`:
`windowMax P X S (n + 1) ≤ windowMax P X S n`. -/
theorem windowMax_succ_le {P : Measure Ω} {X : ℕ → Ω → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ k, IdentDistrib (X k) (X 0) P P) (hpos : P {ω | X 0 ω = 0} = 0) {S : ℕ}
    (hbdd : HasBoundedJumpSupport P X S) {n : ℕ} (hn : S ≤ n) :
    windowMax P X S (n + 1) ≤ windowMax P X S n := by
  have := hindep.isProbabilityMeasure
  have hS : 1 ≤ S := one_le_of_hasBoundedJumpSupport hpos hbdd
  refine windowMax_le P X hS fun j hj ↦ ?_
  have hj_mem := Finset.mem_Icc.1 hj
  rcases Nat.eq_or_lt_of_le hj_mem.1 with rfl | hj2
  · simpa using renewalProb_le_windowMax_of_hasBoundedJumpSupport hindep hid hpos hbdd hn
  · have hpred : j - 1 ∈ Finset.Icc 1 S := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    rw [show n + 1 - j = n - (j - 1) by omega]; exact le_windowMax P X hpred

/-- One-step monotonicity of the window minimum for `n ≥ S`:
`windowMin P X S n ≤ windowMin P X S (n + 1)`. -/
theorem windowMin_le_succ {P : Measure Ω} {X : ℕ → Ω → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ k, IdentDistrib (X k) (X 0) P P) (hpos : P {ω | X 0 ω = 0} = 0) {S : ℕ}
    (hbdd : HasBoundedJumpSupport P X S) {n : ℕ} (hn : S ≤ n) :
    windowMin P X S n ≤ windowMin P X S (n + 1) := by
  have := hindep.isProbabilityMeasure
  have hS : 1 ≤ S := one_le_of_hasBoundedJumpSupport hpos hbdd
  refine le_windowMin P X hS fun j hj ↦ ?_
  have hj_mem := Finset.mem_Icc.1 hj
  rcases Nat.eq_or_lt_of_le hj_mem.1 with rfl | hj2
  · simpa using windowMin_le_renewalProb_of_hasBoundedJumpSupport hindep hid hpos hbdd hn
  · have hpred : j - 1 ∈ Finset.Icc 1 S := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    rw [show n + 1 - j = n - (j - 1) by omega]; exact windowMin_le P X hpred

/-- The window maximum sequence is antitone on `Set.Ici S`. -/
theorem antitoneOn_windowMax {P : Measure Ω} {X : ℕ → Ω → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ k, IdentDistrib (X k) (X 0) P P) (hpos : P {ω | X 0 ω = 0} = 0) {S : ℕ}
    (hbdd : HasBoundedJumpSupport P X S) : AntitoneOn (windowMax P X S) (Set.Ici S) := by
  intro a ha b hb hab
  have haS : S ≤ a := ha
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear ha hb hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := windowMax_succ_le hindep hid hpos hbdd (show S ≤ a + k by omega)
    exact hstep.trans ih

/-- The window minimum sequence is monotone on `Set.Ici S`. -/
theorem monotoneOn_windowMin {P : Measure Ω} {X : ℕ → Ω → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ k, IdentDistrib (X k) (X 0) P P) (hpos : P {ω | X 0 ω = 0} = 0) {S : ℕ}
    (hbdd : HasBoundedJumpSupport P X S) : MonotoneOn (windowMin P X S) (Set.Ici S) := by
  intro a ha b hb hab
  have haS : S ≤ a := ha
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear ha hb hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := windowMin_le_succ hindep hid hpos hbdd (show S ≤ a + k by omega)
    exact ih.trans hstep

/-- The window maximum sequence converges monotonically downward to a finite limit `M` with
`M ≤ windowMax P X S n` for all `n ≥ S`. -/
theorem tendsto_windowMax {P : Measure Ω} {X : ℕ → Ω → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ k, IdentDistrib (X k) (X 0) P P) (hpos : P {ω | X 0 ω = 0} = 0) {S : ℕ}
    (hbdd : HasBoundedJumpSupport P X S) :
    ∃ M : ℝ, Tendsto (windowMax P X S) atTop (𝓝 M) ∧ ∀ n, S ≤ n → M ≤ windowMax P X S n := by
  let f : ℕ → ℝ := fun k ↦ windowMax P X S (k + S)
  have hanti : Antitone f := fun a b hab ↦
    antitoneOn_windowMax hindep hid hpos hbdd (Set.mem_Ici.2 (Nat.le_add_left S a))
      (Set.mem_Ici.2 (Nat.le_add_left S b)) (Nat.add_le_add_right hab S)
  have hbddBelow : BddBelow (Set.range f) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact windowMax_nonneg P X S (k + S)
  refine ⟨⨅ k, f k, (tendsto_add_atTop_iff_nat S).1 (tendsto_atTop_ciInf hanti hbddBelow), ?_⟩
  intro n hn; rw [show n = n - S + S by omega]; exact ciInf_le hbddBelow (n - S)

/-- The window minimum sequence converges monotonically upward to a finite limit `m` with
`windowMin P X S n ≤ m` for all `n ≥ S`. -/
theorem tendsto_windowMin {P : Measure Ω} {X : ℕ → Ω → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ k, IdentDistrib (X k) (X 0) P P) (hpos : P {ω | X 0 ω = 0} = 0) {S : ℕ}
    (hbdd : HasBoundedJumpSupport P X S) :
    ∃ m : ℝ, Tendsto (windowMin P X S) atTop (𝓝 m) ∧ ∀ n, S ≤ n → windowMin P X S n ≤ m := by
  have := hindep.isProbabilityMeasure
  let g : ℕ → ℝ := fun k ↦ windowMin P X S (k + S)
  have hmono : Monotone g := fun a b hab ↦
    monotoneOn_windowMin hindep hid hpos hbdd (Set.mem_Ici.2 (Nat.le_add_left S a))
      (Set.mem_Ici.2 (Nat.le_add_left S b)) (Nat.add_le_add_right hab S)
  have hbddAbove : BddAbove (Set.range g) := ⟨1, by rintro _ ⟨k, rfl⟩; exact windowMin_le_one X S _⟩
  refine ⟨⨆ k, g k, (tendsto_add_atTop_iff_nat S).1 (tendsto_atTop_ciSup hmono hbddAbove), ?_⟩
  intro n hn; rw [show n = n - S + S by omega]; exact le_ciSup hbddAbove (n - S)

end WindowExtrema

section StrictWindowInequality

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma windowMin_lt_windowMax_of_pos_Icc {P : Measure Ω} {X : ℕ → Ω → ℕ}
    (hindep : iIndepFun X P) (hid : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hpos : P {ω | X 0 ω = 0} = 0) {S : ℕ} (hbdd : HasBoundedJumpSupport P X S)
    (h2 : 2 ≤ S) (hposIcc : ∀ j ∈ Finset.Icc 1 S, 0 < jumpProb P X j) :
    ∀ n, S ≤ n → windowMin P X S n < windowMax P X S n := by
  have := hindep.isProbabilityMeasure
  have hX0 : AEMeasurable (X 0) P := (hid 0).aemeasurable_fst
  have hS1 : 1 ≤ S := by omega
  have hsum1 : ∑ j ∈ Finset.Icc 1 S, jumpProb P X j = 1 := sum_jumpProb_Icc_eq_one hX0 hpos hbdd
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero =>
    rw [Nat.add_zero]
    have hu1 : renewalProb P X 1 = jumpProb P X 1 := by
      rw [theorem1_a hindep hid hpos le_rfl]
      simp [renewalProb_zero]
    have hf12 : jumpProb P X 1 + jumpProb P X 2 ≤ ∑ j ∈ Finset.Icc 1 S, jumpProb P X j := by
      have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 S := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have h12 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by decide
      calc
        jumpProb P X 1 + jumpProb P X 2
            = ∑ j ∈ ({1, 2} : Finset ℕ), jumpProb P X j := by
          rw [Finset.sum_insert h12, Finset.sum_singleton]
        _ ≤ ∑ j ∈ Finset.Icc 1 S, jumpProb P X j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ jumpProb_nonneg P X j
    have hf2_pos : 0 < jumpProb P X 2 := hposIcc 2 (Finset.mem_Icc.2 ⟨by omega, h2⟩)
    have hu1_lt : renewalProb P X 1 < renewalProb P X 0 := by
      rw [renewalProb_zero, hu1]
      linarith
    have hmin_le : windowMin P X S S ≤ renewalProb P X 1 := by
      have hmem : S - 1 ∈ Finset.Icc 1 S := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      simpa [show S - (S - 1) = 1 by omega] using windowMin_le P X (n := S) hmem
    have hle_max : renewalProb P X 0 ≤ windowMax P X S S := by
      have hmem : S ∈ Finset.Icc 1 S := Finset.mem_Icc.2 ⟨hS1, le_rfl⟩
      simpa using le_windowMax P X (n := S) hmem
    linarith
  | succ k ih =>
    by_contra! hle
    have heq : windowMin P X S (S + (k + 1)) = windowMax P X S (S + (k + 1)) :=
      le_antisymm (windowMin_le_windowMax P X S (S + (k + 1))) hle
    set c : ℝ := windowMax P X S (S + (k + 1))
    have hconst : ∀ j ∈ Finset.Icc 1 S, renewalProb P X (S + (k + 1) - j) = c := fun j hj ↦ by
      have hmin := windowMin_le P X hj (n := S + (k + 1))
      have hmax := le_windowMax P X hj (n := S + (k + 1))
      linarith
    have hu_prev : renewalProb P X (S + k) = c := by
      simpa using hconst 1 (Finset.mem_Icc.2 ⟨le_rfl, hS1⟩)
    have hrec_prev := renewalProb_eq_sum_Icc_of_le hindep hid hpos hbdd (show S ≤ S + k by omega)
    have hsum_rec :
        ∑ j ∈ Finset.Icc 1 S, jumpProb P X j * renewalProb P X (S + k - j) =
          (∑ j ∈ Finset.Icc 1 (S - 1), jumpProb P X j * c) +
            jumpProb P X S * renewalProb P X (S + k - S) := by
      have htop :
          ∑ j ∈ Finset.Icc 1 S, jumpProb P X j * renewalProb P X (S + k - j) =
            (∑ j ∈ Finset.Icc 1 (S - 1), jumpProb P X j * renewalProb P X (S + k - j)) +
              jumpProb P X S * renewalProb P X (S + k - S) := by
        rw [← Nat.sub_add_cancel hS1, Finset.sum_Icc_succ_top (by omega)]
        simp_rw [Nat.sub_add_cancel hS1]
      rw [htop]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_mem := Finset.mem_Icc.1 hj
      have hj1_mem : j + 1 ∈ Finset.Icc 1 S := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      rw [show S + k - j = S + (k + 1) - (j + 1) by omega, hconst (j + 1) hj1_mem]
    have hsum_c :
        (∑ j ∈ Finset.Icc 1 (S - 1), jumpProb P X j * c) + jumpProb P X S * c = c := by
      have hsplit1 : (∑ j ∈ Finset.Icc 1 (S - 1), jumpProb P X j) + jumpProb P X S = 1 := by
        rw [← hsum1, ← Nat.sub_add_cancel hS1, Finset.sum_Icc_succ_top (by omega)]
        simp_rw [Nat.sub_add_cancel hS1]
      rw [← Finset.sum_mul, ← add_mul, hsplit1, one_mul]
    have hmul_eq : jumpProb P X S * renewalProb P X (S + k - S) = jumpProb P X S * c := by
      linarith [hrec_prev, hsum_rec, hsum_c, hu_prev]
    have hfS_pos : 0 < jumpProb P X S := hposIcc S (Finset.mem_Icc.2 ⟨hS1, le_rfl⟩)
    have hu_S : renewalProb P X (S + k - S) = c := mul_left_cancel₀ hfS_pos.ne' hmul_eq
    have hconst_prev : ∀ j ∈ Finset.Icc 1 S, renewalProb P X (S + k - j) = c := fun j hj ↦ by
      rcases Nat.eq_or_lt_of_le (Finset.mem_Icc.1 hj).2 with rfl | hjlt
      · exact hu_S
      · have hj1_mem : j + 1 ∈ Finset.Icc 1 S :=
          Finset.mem_Icc.2 ⟨by have := (Finset.mem_Icc.1 hj).1; omega, by omega⟩
        rw [show S + k - j = S + (k + 1) - (j + 1) by omega, hconst (j + 1) hj1_mem]
    obtain ⟨jmin, hjmin, hmin_eq⟩ := exists_mem_Icc_windowMin_eq P X hS1 (S + k)
    obtain ⟨jmax, hjmax, hmax_eq⟩ := exists_mem_Icc_windowMax_eq P X hS1 (S + k)
    rw [hmin_eq, hmax_eq, hconst_prev jmin hjmin, hconst_prev jmax hjmax] at ih
    exact lt_irrefl c ih

/-- Strict upper window bound for `n ≥ S`: under `2 ≤ S` and positive jump probabilities on
`Finset.Icc 1 S`, `renewalProb P X n < windowMax P X S n`. -/
theorem theorem2_strict_lt_windowMax {P : Measure Ω} {X : ℕ → Ω → ℕ}
    (hindep : iIndepFun X P) (hid : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hpos : P {ω | X 0 ω = 0} = 0) {S : ℕ} (hbdd : HasBoundedJumpSupport P X S)
    (h2 : 2 ≤ S) (hposIcc : ∀ j ∈ Finset.Icc 1 S, 0 < jumpProb P X j) :
    ∀ n, S ≤ n → renewalProb P X n < windowMax P X S n := by
  have := hindep.isProbabilityMeasure
  have hX0 : AEMeasurable (X 0) P := (hid 0).aemeasurable_fst
  have hS1 : 1 ≤ S := by omega
  have hsum1 : ∑ j ∈ Finset.Icc 1 S, jumpProb P X j = 1 := sum_jumpProb_Icc_eq_one hX0 hpos hbdd
  intro n hn
  have hlt : windowMin P X S n < windowMax P X S n :=
    windowMin_lt_windowMax_of_pos_Icc hindep hid hpos hbdd h2 hposIcc n hn
  obtain ⟨j₀, hj₀, hmin_eq⟩ := exists_mem_Icc_windowMin_eq P X hS1 n
  rw [renewalProb_eq_sum_Icc_of_le hindep hid hpos hbdd hn]
  have hsum_lt :
      ∑ j ∈ Finset.Icc 1 S, jumpProb P X j * renewalProb P X (n - j) <
        ∑ j ∈ Finset.Icc 1 S, jumpProb P X j * windowMax P X S n :=
    Finset.sum_lt_sum
      (fun j hj ↦ mul_le_mul_of_nonneg_left (le_windowMax P X hj) (jumpProb_nonneg P X j))
      ⟨j₀, hj₀, hmin_eq ▸ mul_lt_mul_of_pos_left hlt (hposIcc j₀ hj₀)⟩
  rwa [← Finset.sum_mul, hsum1, one_mul] at hsum_lt

/-- Strict lower window bound for `n ≥ S`: under `2 ≤ S` and positive jump probabilities on
`Finset.Icc 1 S`, `windowMin P X S n < renewalProb P X n`. -/
theorem theorem2_windowMin_strict_lt {P : Measure Ω} {X : ℕ → Ω → ℕ}
    (hindep : iIndepFun X P) (hid : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hpos : P {ω | X 0 ω = 0} = 0) {S : ℕ} (hbdd : HasBoundedJumpSupport P X S)
    (h2 : 2 ≤ S) (hposIcc : ∀ j ∈ Finset.Icc 1 S, 0 < jumpProb P X j) :
    ∀ n, S ≤ n → windowMin P X S n < renewalProb P X n := by
  have := hindep.isProbabilityMeasure
  have hX0 : AEMeasurable (X 0) P := (hid 0).aemeasurable_fst
  have hS1 : 1 ≤ S := by omega
  have hsum1 : ∑ j ∈ Finset.Icc 1 S, jumpProb P X j = 1 := sum_jumpProb_Icc_eq_one hX0 hpos hbdd
  intro n hn
  have hlt : windowMin P X S n < windowMax P X S n :=
    windowMin_lt_windowMax_of_pos_Icc hindep hid hpos hbdd h2 hposIcc n hn
  obtain ⟨j₀, hj₀, hmax_eq⟩ := exists_mem_Icc_windowMax_eq P X hS1 n
  rw [renewalProb_eq_sum_Icc_of_le hindep hid hpos hbdd hn]
  have hsum_lt :
      ∑ j ∈ Finset.Icc 1 S, jumpProb P X j * windowMin P X S n <
        ∑ j ∈ Finset.Icc 1 S, jumpProb P X j * renewalProb P X (n - j) :=
    Finset.sum_lt_sum
      (fun j hj ↦ mul_le_mul_of_nonneg_left (windowMin_le P X hj) (jumpProb_nonneg P X j))
      ⟨j₀, hj₀, hmax_eq ▸ mul_lt_mul_of_pos_left hlt (hposIcc j₀ hj₀)⟩
  rwa [← Finset.sum_mul, hsum1, one_mul] at hsum_lt

end StrictWindowInequality

end Papers.arxiv_2510_14020
