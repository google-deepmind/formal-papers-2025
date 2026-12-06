module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Rajoriya, Prateek Priyaranjan
   Pradhan, Ketan Rajawat, "Hinge-Proximal Stochastic Gradient Methods for Convex Optimization
   with Functional Constraints", arXiv:2512.13017, https://arxiv.org/abs/2512.13017. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Telescoping Recurrence and Complexity Helpers for Hinge-Proximal SGD

This module formalizes the step-size schedule, telescoping recurrence bound, hypothesis-sharpness
counterexample, complexity inversion inequalities, and logarithmic inner-loop contraction bounds
used in the convergence analysis of HPS, VR-HPS, and Nested HPS (`arXiv:2512.13017`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_13017.reclemStepsize`: diminishing step-size schedule
  `2 / (a * t + 2 * L)` and its API (`reclemStepsize_def`, `reclemStepsize_zero`,
  `reclemStepsize_pos`, `reclemStepsize_le_inv`, `reclemStepsize_antitone`).
- `Papers.arxiv_2512_13017.reclem_telescope_step`: single-step telescoping inequality obtained
  by multiplying the recursion by `(a * t + 2 * L) ^ 2`.
- `Papers.arxiv_2512_13017.reclem_telescope_sum`: summed telescoping bound from `1` to `T`.
- `Papers.arxiv_2512_13017.reclem_bound_sharp`: sharp denominator-preserving bound valid for
  all `a > 0` and `L > 0` without assuming `a ≤ 2 * L`.
- `Papers.arxiv_2512_13017.reclem_bound`: the `O(1 / T^2 + 1 / T)` recurrence bound under the
  sharp condition `a ≤ 2 * L`, with specializations `reclem_bound_zero_B` and
  `reclem_bound_zero_Y`.
- `Papers.arxiv_2512_13017.exists_reclem_counterexample_of_two_mul_lt`: concrete counterexample
  (`a = 10`, `L = 1`, `B = 1`, `T = 2`) showing `reclem_bound` fails when `2 * L < a`.
- `Papers.arxiv_2512_13017.div_add_div_sq_le_of_ge`,
  `Papers.arxiv_2512_13017.div_sq_le_of_ge`: complexity inversion lemmas converting
  `O(1 / T + 1 / T^2)` and `O(1 / T^2)` rates to sample complexity bounds.
- `Papers.arxiv_2512_13017.two_mul_le_log_one_add_div_one_sub`,
  `Papers.arxiv_2512_13017.pow_one_sub_div_one_add_le`,
  `Papers.arxiv_2512_13017.sum_Ico_log_le`: logarithmic contraction and outer-loop sum bounds
  for Nested HPS inner-loop iteration counts.

## Source correspondence

Read against `arxiv15.tex` (`arXiv:2512.13017`):

- `reclemStepsize`, `reclemStepsize_def`, `reclemStepsize_zero`, `reclemStepsize_pos`,
  `reclemStepsize_le_inv`, `reclemStepsize_antitone`, `reclem_telescope_step`,
  `reclem_telescope_sum`, `reclem_bound_sharp`, `reclem_bound`, `reclem_bound_zero_B`,
  `reclem_bound_zero_Y`: Appendix (`arxiv15.tex`, `\eqref{rect}`).
- `exists_reclem_counterexample_of_two_mul_lt`: sharpness of the additional `a ≤ 2 * L` condition
  for `\label{reclem}`.
- `two_mul_le_log_one_add_div_one_sub`, `pow_one_sub_div_one_add_le`, `sum_Ico_log_le`:
  inner-loop iteration count analysis in the proof of `\label{nhps-thm}` (`arxiv15.tex`, lines
  793-812).
- `div_add_div_sq_le_of_ge`, `div_sq_le_of_ge`: iteration-to-accuracy inversion used in the
  complexity bounds of `\label{hps-thm}`, and `\label{nhps-thm}`.

## Formalization notes

- The recurrence statement (`\label{reclem}`, `\eqref{rect}`) omits the condition `a ≤ 2 * L`
  needed to compare `a * (T - 1) + 2 * L` against `a * T`. While `reclem_bound_sharp` holds for
  all `a > 0, L > 0`, `reclem_bound` requires `a ≤ 2 * L`, and
  `exists_reclem_counterexample_of_two_mul_lt` exhibits a counterexample with `a = 10 > 2 * 1`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2512_13017

/-- Diminishing step-size schedule `η_t = 2 / (a * t + 2 * L)` used in the telescoping recurrence
analysis. -/
def reclemStepsize (a L : ℝ) (t : ℕ) : ℝ :=
  2 / (a * (t : ℝ) + 2 * L)

/-- Definitional equation for `reclemStepsize`. -/
lemma reclemStepsize_def (a L : ℝ) (t : ℕ) :
    reclemStepsize a L t = 2 / (a * (t : ℝ) + 2 * L) :=
  rfl

/-- At `t = 0`, the step-size schedule equals `L⁻¹`. -/
@[simp, grind =]
lemma reclemStepsize_zero (a L : ℝ) : reclemStepsize a L 0 = L⁻¹ := by
  simp only [reclemStepsize_def, Nat.cast_zero, mul_zero, zero_add]
  rw [div_mul_eq_div_div, div_self (by norm_num : (2 : ℝ) ≠ 0), one_div]

/-- For `0 ≤ a` and `0 < L`, `reclemStepsize a L t` is strictly positive for every `t`. -/
lemma reclemStepsize_pos {a L : ℝ} (ha : 0 ≤ a) (hL : 0 < L) (t : ℕ) :
    0 < reclemStepsize a L t := by
  rw [reclemStepsize_def]
  positivity

/-- For `0 ≤ a` and `0 < L`, `reclemStepsize a L t` is bounded above by `L⁻¹`. -/
lemma reclemStepsize_le_inv {a L : ℝ} (ha : 0 ≤ a) (hL : 0 < L) (t : ℕ) :
    reclemStepsize a L t ≤ L⁻¹ := by
  rw [reclemStepsize_def, inv_eq_one_div]
  have hden : 0 < a * (t : ℝ) + 2 * L := by positivity
  rw [div_le_div_iff₀ hden hL]
  have h0 : 0 ≤ a * (t : ℝ) := by positivity
  nlinarith

/-- For `0 ≤ a` and `0 < L`, the step-size schedule `t ↦ reclemStepsize a L t` is antitone. -/
lemma reclemStepsize_antitone {a L : ℝ} (ha : 0 ≤ a) (hL : 0 < L) :
    Antitone (reclemStepsize a L) := by
  intro s t hst
  simp only [reclemStepsize_def]
  have hs : 0 < a * (s : ℝ) + 2 * L := by positivity
  have hle : a * (s : ℝ) + 2 * L ≤ a * (t : ℝ) + 2 * L := by
    have hst' : (s : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hst
    nlinarith
  exact div_le_div_of_nonneg_left (by norm_num) hs hle

/-- Single-step telescoping inequality for the recurrence with step-size `reclemStepsize a L t`.
Multiplying the recursion by `(a * t + 2 * L) ^ 2` and bounding `(a * t + 2 * L - 2 * a) *
(a * t + 2 * L) ≤ (a * (t - 1) + 2 * L) ^ 2` yields a telescoping inequality on weighted
potentials. -/
theorem reclem_telescope_step {a L B : ℝ} {X Y : ℕ → ℝ} {t : ℕ}
    (ha : 0 < a) (hL : 0 < L) (ht : 1 ≤ t) (hX : 0 ≤ X t)
    (hrec : X (t + 1) + (reclemStepsize a L t) ^ 2 * Y (t + 1) ≤
      (1 - a * reclemStepsize a L t) * X t +
        (reclemStepsize a L t) ^ 2 * Y t + (reclemStepsize a L t) ^ 2 * B) :
    (a * (t : ℝ) + 2 * L) ^ 2 * X (t + 1) + 4 * Y (t + 1) ≤
      (a * ((t - 1 : ℕ) : ℝ) + 2 * L) ^ 2 * X t + 4 * Y t + 4 * B := by
  have hd_pos : 0 < a * (t : ℝ) + 2 * L := by positivity
  have hd_ne : a * (t : ℝ) + 2 * L ≠ 0 := hd_pos.ne'
  have hd2_nonneg : 0 ≤ (a * (t : ℝ) + 2 * L) ^ 2 := sq_nonneg _
  rw [reclemStepsize_def] at hrec
  have hmul := mul_le_mul_of_nonneg_left hrec hd2_nonneg
  have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
    rw [Nat.cast_sub ht, Nat.cast_one]
  have hlhs :
      (a * (t : ℝ) + 2 * L) ^ 2 *
          (X (t + 1) + (2 / (a * (t : ℝ) + 2 * L)) ^ 2 * Y (t + 1)) =
        (a * (t : ℝ) + 2 * L) ^ 2 * X (t + 1) + 4 * Y (t + 1) := by
    field_simp [hd_ne]
    ring
  have hrhs :
      (a * (t : ℝ) + 2 * L) ^ 2 *
          ((1 - a * (2 / (a * (t : ℝ) + 2 * L))) * X t +
            (2 / (a * (t : ℝ) + 2 * L)) ^ 2 * Y t +
            (2 / (a * (t : ℝ) + 2 * L)) ^ 2 * B) =
        ((a * (t : ℝ) + 2 * L) ^ 2 - 2 * a * (a * (t : ℝ) + 2 * L)) * X t +
          4 * Y t + 4 * B := by
    field_simp [hd_ne]
    ring
  rw [hlhs, hrhs] at hmul
  have hcoeff :
      (a * (t : ℝ) + 2 * L) ^ 2 - 2 * a * (a * (t : ℝ) + 2 * L) ≤
        (a * ((t - 1 : ℕ) : ℝ) + 2 * L) ^ 2 := by
    rw [hcast]
    nlinarith [sq_nonneg a]
  have hXle :
      ((a * (t : ℝ) + 2 * L) ^ 2 - 2 * a * (a * (t : ℝ) + 2 * L)) * X t ≤
        (a * ((t - 1 : ℕ) : ℝ) + 2 * L) ^ 2 * X t :=
    mul_le_mul_of_nonneg_right hcoeff hX
  linarith

/-- Summed telescoping inequality from index `1` to `T` for the weighted recurrence. -/
theorem reclem_telescope_sum {a L B : ℝ} {X Y : ℕ → ℝ} {T : ℕ}
    (ha : 0 < a) (hL : 0 < L) (hT : 1 ≤ T)
    (hX : ∀ t, 1 ≤ t → t < T → 0 ≤ X t)
    (hrec : ∀ t, 1 ≤ t → t < T →
      X (t + 1) + (reclemStepsize a L t) ^ 2 * Y (t + 1) ≤
        (1 - a * reclemStepsize a L t) * X t +
          (reclemStepsize a L t) ^ 2 * Y t + (reclemStepsize a L t) ^ 2 * B) :
    (a * ((T - 1 : ℕ) : ℝ) + 2 * L) ^ 2 * X T + 4 * Y T ≤
      4 * L ^ 2 * X 1 + 4 * Y 1 + 4 * B * ((T - 1 : ℕ) : ℝ) := by
  induction T, hT using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_add, add_zero]
    ring_nf
    exact le_rfl
  | succ k hk ih =>
    have hX' : ∀ t, 1 ≤ t → t < k → 0 ≤ X t := fun t h1 hlt ↦
      hX t h1 (Nat.lt_succ_of_lt hlt)
    have hrec' : ∀ t, 1 ≤ t → t < k →
        X (t + 1) + (reclemStepsize a L t) ^ 2 * Y (t + 1) ≤
          (1 - a * reclemStepsize a L t) * X t +
            (reclemStepsize a L t) ^ 2 * Y t + (reclemStepsize a L t) ^ 2 * B :=
      fun t h1 hlt ↦ hrec t h1 (Nat.lt_succ_of_lt hlt)
    have hih := ih hX' hrec'
    have hstep := reclem_telescope_step ha hL hk (hX k hk (Nat.lt_succ_self k))
      (hrec k hk (Nat.lt_succ_self k))
    have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      rw [Nat.cast_sub hk, Nat.cast_one]
      ring
    have hksub : (k + 1 - 1 : ℕ) = k := Nat.add_sub_cancel k 1
    rw [hksub]
    have hBmul : 4 * B * ((k - 1 : ℕ) : ℝ) + 4 * B = 4 * B * (k : ℝ) := by
      rw [← hcast]
      ring
    linarith

/-- Sharp recurrence bound preserving the exact denominator `(a * (T - 1) + 2 * L) ^ 2`.
Unlike `reclem_bound`, this bound holds for all `a > 0` and `L > 0` without assuming
`a ≤ 2 * L`. -/
theorem reclem_bound_sharp {a L B : ℝ} {X Y : ℕ → ℝ} {T : ℕ}
    (ha : 0 < a) (hL : 0 < L) (hT : 1 ≤ T)
    (hX : ∀ t, 1 ≤ t → t < T → 0 ≤ X t) (hYT : 0 ≤ Y T)
    (hrec : ∀ t, 1 ≤ t → t < T →
      X (t + 1) + (reclemStepsize a L t) ^ 2 * Y (t + 1) ≤
        (1 - a * reclemStepsize a L t) * X t +
          (reclemStepsize a L t) ^ 2 * Y t + (reclemStepsize a L t) ^ 2 * B) :
    X T ≤ (4 * L ^ 2 * (X 1 + Y 1 / L ^ 2) + 4 * B * ((T - 1 : ℕ) : ℝ)) /
      (a * ((T - 1 : ℕ) : ℝ) + 2 * L) ^ 2 := by
  have hsum := reclem_telescope_sum ha hL hT hX hrec
  have hden_pos : 0 < (a * ((T - 1 : ℕ) : ℝ) + 2 * L) ^ 2 := by positivity
  have hL_ne : L ≠ 0 := hL.ne'
  have hrew : 4 * L ^ 2 * X 1 + 4 * Y 1 + 4 * B * ((T - 1 : ℕ) : ℝ) =
      4 * L ^ 2 * (X 1 + Y 1 / L ^ 2) + 4 * B * ((T - 1 : ℕ) : ℝ) := by
    field_simp [hL_ne]
  have hmul : (a * ((T - 1 : ℕ) : ℝ) + 2 * L) ^ 2 * X T ≤
      4 * L ^ 2 * (X 1 + Y 1 / L ^ 2) + 4 * B * ((T - 1 : ℕ) : ℝ) := by
    linarith
  exact (le_div_iff₀ hden_pos).2 (by simpa [mul_comm] using hmul)

/-- Recurrence convergence bound yielding `O(1 / T^2 + 1 / T)` decay for the weighted recursion
with step-size `reclemStepsize a L t`, under the sharp condition `a ≤ 2 * L`. -/
theorem reclem_bound {a L B : ℝ} {X Y : ℕ → ℝ} {T : ℕ}
    (ha : 0 < a) (hL : 0 < L) (haL : a ≤ 2 * L) (hB : 0 ≤ B) (hT : 1 ≤ T)
    (hX : ∀ t, 1 ≤ t → t ≤ T → 0 ≤ X t) (hYT : 0 ≤ Y T)
    (hrec : ∀ t, 1 ≤ t → t < T →
      X (t + 1) + (reclemStepsize a L t) ^ 2 * Y (t + 1) ≤
        (1 - a * reclemStepsize a L t) * X t +
          (reclemStepsize a L t) ^ 2 * Y t + (reclemStepsize a L t) ^ 2 * B) :
    X T ≤ (4 * L ^ 2 / (a ^ 2 * (T : ℝ) ^ 2)) * (X 1 + Y 1 / L ^ 2) +
      4 * B / (a ^ 2 * (T : ℝ)) := by
  have hsum := reclem_telescope_sum ha hL hT (fun t h1 hlt ↦ hX t h1 hlt.le) hrec
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hcast : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
    rw [Nat.cast_sub hT, Nat.cast_one]
  have hden_ge : a * (T : ℝ) ≤ a * ((T - 1 : ℕ) : ℝ) + 2 * L := by
    rw [hcast]
    linarith
  have hden_sq_ge : a ^ 2 * (T : ℝ) ^ 2 ≤ (a * ((T - 1 : ℕ) : ℝ) + 2 * L) ^ 2 := by
    have h0 : 0 ≤ a * (T : ℝ) := by positivity
    nlinarith
  have hXT : 0 ≤ X T := hX T hT le_rfl
  have haT2_pos : 0 < a ^ 2 * (T : ℝ) ^ 2 := by positivity
  have hL_ne : L ≠ 0 := hL.ne'
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  have ha_ne : a ≠ 0 := ha.ne'
  have hmul : a ^ 2 * (T : ℝ) ^ 2 * X T ≤
      4 * L ^ 2 * X 1 + 4 * Y 1 + 4 * B * (T : ℝ) := by
    have h1 : a ^ 2 * (T : ℝ) ^ 2 * X T ≤ (a * ((T - 1 : ℕ) : ℝ) + 2 * L) ^ 2 * X T :=
      mul_le_mul_of_nonneg_right hden_sq_ge hXT
    have h2 : 4 * B * ((T - 1 : ℕ) : ℝ) ≤ 4 * B * (T : ℝ) := by
      rw [hcast]
      nlinarith
    linarith
  have hrhs_eq :
      (4 * L ^ 2 * X 1 + 4 * Y 1 + 4 * B * (T : ℝ)) / (a ^ 2 * (T : ℝ) ^ 2) =
        (4 * L ^ 2 / (a ^ 2 * (T : ℝ) ^ 2)) * (X 1 + Y 1 / L ^ 2) +
          4 * B / (a ^ 2 * (T : ℝ)) := by
    field_simp [ha_ne, hT_ne, hL_ne]
  rw [← hrhs_eq, le_div_iff₀ haT2_pos]
  linarith

/-- Specialization of `reclem_bound` to the variance-reduced case `B = 0`, yielding an
`O(1 / T^2)` rate. -/
theorem reclem_bound_zero_B {a L : ℝ} {X Y : ℕ → ℝ} {T : ℕ}
    (ha : 0 < a) (hL : 0 < L) (haL : a ≤ 2 * L) (hT : 1 ≤ T)
    (hX : ∀ t, 1 ≤ t → t ≤ T → 0 ≤ X t) (hYT : 0 ≤ Y T)
    (hrec : ∀ t, 1 ≤ t → t < T →
      X (t + 1) + (reclemStepsize a L t) ^ 2 * Y (t + 1) ≤
        (1 - a * reclemStepsize a L t) * X t +
          (reclemStepsize a L t) ^ 2 * Y t) :
    X T ≤ (4 * L ^ 2 / (a ^ 2 * (T : ℝ) ^ 2)) * (X 1 + Y 1 / L ^ 2) := by
  have h := reclem_bound (B := 0) ha hL haL le_rfl hT hX hYT (by
    intro t h1 hlt
    simpa using hrec t h1 hlt)
  simpa using h

/-- Specialization of `reclem_bound` when the auxiliary sequence `Y` vanishes identically. -/
theorem reclem_bound_zero_Y {a L B : ℝ} {X : ℕ → ℝ} {T : ℕ}
    (ha : 0 < a) (hL : 0 < L) (haL : a ≤ 2 * L) (hB : 0 ≤ B) (hT : 1 ≤ T)
    (hX : ∀ t, 1 ≤ t → t ≤ T → 0 ≤ X t)
    (hrec : ∀ t, 1 ≤ t → t < T →
      X (t + 1) ≤ (1 - a * reclemStepsize a L t) * X t + (reclemStepsize a L t) ^ 2 * B) :
    X T ≤ (4 * L ^ 2 / (a ^ 2 * (T : ℝ) ^ 2)) * X 1 + 4 * B / (a ^ 2 * (T : ℝ)) := by
  have h := reclem_bound (Y := fun _ ↦ 0) ha hL haL hB hT hX le_rfl (by
    intro t h1 hlt
    simpa using hrec t h1 hlt)
  simpa using h

/-- Concrete counterexample showing that the `O(1 / T^2 + 1 / T)` recurrence bound in
`reclem_bound` fails when `2 * L < a`. Taking `a = 10`, `L = 1`, `B = 1`, `T = 2`,
`X t = if t = 2 then 1 / 36 else 0`, and `Y t = 0` satisfies all positivity, step-size, and
recursion hypotheses for all `t ≥ 1`, yet the claimed upper bound is `1 / 50 < 1 / 36 = X 2`. -/
theorem exists_reclem_counterexample_of_two_mul_lt :
    ∃ (a L B : ℝ) (X Y : ℕ → ℝ) (T : ℕ),
      0 < a ∧ 0 < L ∧ 2 * L < a ∧ 0 < B ∧ 1 ≤ T ∧
      (∀ t, 0 ≤ X t) ∧ (∀ t, 0 ≤ Y t) ∧
      (∀ t, reclemStepsize a L t ≤ L⁻¹) ∧
      (∀ t, 1 ≤ t →
        X (t + 1) + (reclemStepsize a L t) ^ 2 * Y (t + 1) ≤
          (1 - a * reclemStepsize a L t) * X t +
            (reclemStepsize a L t) ^ 2 * Y t + (reclemStepsize a L t) ^ 2 * B) ∧
      (4 * L ^ 2 / (a ^ 2 * (T : ℝ) ^ 2)) * (X 1 + Y 1 / L ^ 2) +
        4 * B / (a ^ 2 * (T : ℝ)) < X T := by
  refine ⟨10, 1, 1, fun t ↦ if t = 2 then 1 / 36 else 0, fun _ ↦ 0, 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    dsimp only
    split_ifs <;> norm_num
  · intro _
    exact le_rfl
  · intro t
    exact reclemStepsize_le_inv (by norm_num) (by norm_num) t
  · intro t ht
    simp only [mul_zero, add_zero, mul_one]
    by_cases ht1 : t = 1
    · subst ht1
      simp only [reclemStepsize_def]
      norm_num
    · by_cases ht2 : t = 2
      · subst ht2
        simp only [reclemStepsize_def]
        norm_num
      · have hne1 : t + 1 ≠ 2 := by omega
        have hne2 : t ≠ 2 := ht2
        simp only [hne1, hne2, ↓reduceIte, mul_zero, zero_add]
        exact sq_nonneg _
  · norm_num

/-- Complexity inversion for `C₁ / T + C₂ / T ^ 2`: if `T ≥ 2 * C₁ / ε` and
`T ≥ √(2 * C₂ / ε)`, then `C₁ / T + C₂ / T ^ 2 ≤ ε`. -/
theorem div_add_div_sq_le_of_ge {ε C₁ C₂ : ℝ} {T : ℕ}
    (hε : 0 < ε) (hC₂ : 0 ≤ C₂) (hT : 1 ≤ T)
    (h1 : 2 * C₁ / ε ≤ (T : ℝ)) (h2 : Real.sqrt (2 * C₂ / ε) ≤ (T : ℝ)) :
    C₁ / (T : ℝ) + C₂ / (T : ℝ) ^ 2 ≤ ε := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hT2_pos : (0 : ℝ) < (T : ℝ) ^ 2 := sq_pos_of_pos hT_pos
  have hterm1 : C₁ / (T : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ hT_pos]
    have h1' : 2 * C₁ ≤ (T : ℝ) * ε := (div_le_iff₀ hε).1 h1
    linarith
  have hterm2 : C₂ / (T : ℝ) ^ 2 ≤ ε / 2 := by
    have hsq : 2 * C₂ / ε ≤ (T : ℝ) ^ 2 := by
      have hnn : 0 ≤ 2 * C₂ / ε := by positivity
      calc 2 * C₂ / ε = (Real.sqrt (2 * C₂ / ε)) ^ 2 := (Real.sq_sqrt hnn).symm
        _ ≤ (T : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    have h2' : 2 * C₂ ≤ (T : ℝ) ^ 2 * ε := (div_le_iff₀ hε).1 hsq
    rw [div_le_iff₀ hT2_pos]
    linarith
  linarith

/-- Complexity inversion for `C / T ^ 2`: if `T ≥ √(C / ε)`, then `C / T ^ 2 ≤ ε`. -/
theorem div_sq_le_of_ge {ε C : ℝ} {T : ℕ}
    (hε : 0 < ε) (hC : 0 ≤ C) (hT : 1 ≤ T)
    (h : Real.sqrt (C / ε) ≤ (T : ℝ)) :
    C / (T : ℝ) ^ 2 ≤ ε := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hT2_pos : (0 : ℝ) < (T : ℝ) ^ 2 := sq_pos_of_pos hT_pos
  have hsq : C / ε ≤ (T : ℝ) ^ 2 := by
    have hnn : 0 ≤ C / ε := by positivity
    calc C / ε = (Real.sqrt (C / ε)) ^ 2 := (Real.sq_sqrt hnn).symm
      _ ≤ (T : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  have h' : C ≤ (T : ℝ) ^ 2 * ε := (div_le_iff₀ hε).1 hsq
  rw [div_le_iff₀ hT2_pos]
  linarith

private lemma hasDerivAt_log_one_add_div_one_sub_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasDerivAt (fun t : ℝ ↦ Real.log ((1 + t) / (1 - t)) - 2 * t)
      (2 * x ^ 2 / ((1 + x) * (1 - x))) x := by
  have h1x : 1 + x ≠ 0 := by linarith
  have h1mx : 1 - x ≠ 0 := by linarith
  have hdiv : (1 + x) / (1 - x) ≠ 0 := div_ne_zero h1x h1mx
  have hd_num : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
  have hd_den : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have hd_frac : HasDerivAt (fun t : ℝ ↦ (1 + t) / (1 - t))
      ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x :=
    hd_num.div hd_den h1mx
  have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log ((1 + t) / (1 - t)))
      (((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) / ((1 + x) / (1 - x))) x :=
    hd_frac.log hdiv
  have hd_lin : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  have hval :
      ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) / ((1 + x) / (1 - x)) - 2 =
        2 * x ^ 2 / ((1 + x) * (1 - x)) := by
    field_simp [h1x, h1mx]
    ring
  rw [← hval]
  exact hd_log.sub hd_lin

/-- Elementary hyperbolic-tangent lower bound: for `0 ≤ β < 1`,
`2 * β ≤ Real.log ((1 + β) / (1 - β))`. -/
theorem two_mul_le_log_one_add_div_one_sub {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    2 * β ≤ Real.log ((1 + β) / (1 - β)) := by
  let f : ℝ → ℝ := fun t ↦ Real.log ((1 + t) / (1 - t)) - 2 * t
  have hmono : MonotoneOn f (Set.Icc 0 β) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 β)
    · intro x hx
      exact (hasDerivAt_log_one_add_div_one_sub_sub hx.1
        (lt_of_le_of_lt hx.2 hβ1)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_log_one_add_div_one_sub_sub hx.1.le
        (lt_trans hx.2 hβ1)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx1 : x < 1 := lt_trans hx.2 hβ1
      have hd := hasDerivAt_log_one_add_div_one_sub_sub hx.1.le hx1
      rw [show deriv f x = 2 * x ^ 2 / ((1 + x) * (1 - x)) from hd.deriv]
      have h1x : 0 < 1 + x := by linarith [hx.1]
      have h1mx : 0 < 1 - x := by linarith
      positivity
  have hle := hmono ⟨le_rfl, hβ0⟩ ⟨hβ0, le_rfl⟩ hβ0
  have hf0 : f 0 = 0 := by simp [f]
  linarith

/-- Logarithmic contraction bound for the Nested HPS inner loop: for `0 < β ≤ 1`, `0 < r`,
and `1 ≤ k`, if `Real.log (1 / r) / (2 * β) ≤ k`, then `((1 - β) / (1 + β)) ^ k ≤ r`. -/
theorem pow_one_sub_div_one_add_le {β r : ℝ} {k : ℕ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hr : 0 < r) (hk : 1 ≤ k)
    (hlog : Real.log (1 / r) / (2 * β) ≤ (k : ℝ)) :
    ((1 - β) / (1 + β)) ^ k ≤ r := by
  rcases eq_or_lt_of_le hβ1 with rfl | hβlt
  · have hk_ne : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    simp [hk_ne, hr.le]
  · have hratio_pos : 0 < (1 - β) / (1 + β) := by
      have h1 : 0 < 1 - β := by linarith
      have h2 : 0 < 1 + β := by linarith
      positivity
    have hpow_pos : 0 < ((1 - β) / (1 + β)) ^ k := pow_pos hratio_pos k
    have h2β_pos : 0 < 2 * β := by positivity
    have hlog_ge : 2 * β ≤ Real.log ((1 + β) / (1 - β)) :=
      two_mul_le_log_one_add_div_one_sub hβ0.le hβlt
    have hk_ge : Real.log (1 / r) ≤ (k : ℝ) * (2 * β) := (div_le_iff₀ h2β_pos).1 hlog
    have hmul : (k : ℝ) * (2 * β) ≤ (k : ℝ) * Real.log ((1 + β) / (1 - β)) :=
      mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg k)
    have hlog_inv : Real.log ((1 - β) / (1 + β)) = -Real.log ((1 + β) / (1 - β)) := by
      rw [← Real.log_inv, inv_div]
    have hlog_r : Real.log (1 / r) = -Real.log r := by
      rw [one_div, Real.log_inv]
    have hlog_pow : Real.log (((1 - β) / (1 + β)) ^ k) ≤ Real.log r := by
      rw [Real.log_pow, hlog_inv]
      linarith
    exact (Real.log_le_log_iff hpow_pos hr).1 hlog_pow

/-- Upper bound on the sum of logarithmic outer-loop factors: for `1 ≤ T` and `1 ≤ K`,
`∑ t ∈ Finset.Ico 1 T, Real.log (((t : ℝ) + 32) * K) ≤ (T : ℝ) * Real.log (((T : ℝ) + 32) * K)`. -/
theorem sum_Ico_log_le {T : ℕ} {K : ℝ} (hT : 1 ≤ T) (hK : 1 ≤ K) :
    ∑ t ∈ Finset.Ico 1 T, Real.log (((t : ℝ) + 32) * K) ≤
      (T : ℝ) * Real.log (((T : ℝ) + 32) * K) := by
  have hterm : ∀ t ∈ Finset.Ico 1 T,
      Real.log (((t : ℝ) + 32) * K) ≤ Real.log (((T : ℝ) + 32) * K) := by
    intro t ht
    have ht_lt : t < T := (Finset.mem_Ico.1 ht).2
    have hpos : 0 < ((t : ℝ) + 32) * K := by positivity
    have hle : ((t : ℝ) + 32) * K ≤ ((T : ℝ) + 32) * K := by
      have ht' : (t : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr ht_lt.le
      nlinarith
    exact Real.log_le_log hpos hle
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
  have hlog_nonneg : 0 ≤ Real.log (((T : ℝ) + 32) * K) := by
    apply Real.log_nonneg
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
    nlinarith
  have hcard : ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (Nat.sub_le T 1)
  have hmul : ((T - 1 : ℕ) : ℝ) * Real.log (((T : ℝ) + 32) * K) ≤
      (T : ℝ) * Real.log (((T : ℝ) + 32) * K) :=
    mul_le_mul_of_nonneg_right hcard hlog_nonneg
  exact le_trans hsum hmul

end Papers.arxiv_2512_13017

end
