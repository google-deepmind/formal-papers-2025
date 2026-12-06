module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zepeng Wang, Juan Peypouquet, "Adaptive
   Accelerated Gradient Method for Smooth Convex Optimization", arXiv:2512.20478,
   https://arxiv.org/abs/2512.20478. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Optimization.FirstOrder.AdaptiveStepsize

/-!
# Adaptive Accelerated Gradient Method (AdaAGM): Iteration and Step-Size Bounds

Formalization of Section 2 (Adaptive accelerated gradient method) of Zepeng Wang and Juan
Peypouquet, *Adaptive Accelerated Gradient Method for Smooth Convex Optimization*
(`arXiv:2512.20478v1`).

## Main declarations

* `Papers.arxiv_2512_20478.tSeq`: inertial parameter sequence `(t_k)_{k ≥ 0}` with quadratic
  recurrence `t_{k+1}^2 = t_k^2 + m * t_{k+1}` and linear growth bounds `m * k / 2 + t₀ ≤ t_k ≤
  m * k + t₀`.
* `Papers.arxiv_2512_20478.coeffA`, `Papers.arxiv_2512_20478.coeffB`,
  `Papers.arxiv_2512_20478.coeffC`, `Papers.arxiv_2512_20478.kappaQ`,
  `Papers.arxiv_2512_20478.StepParamCond`, `Papers.arxiv_2512_20478.AdaAgmParamHypothesis`:
  adaptive step-size coefficients, lower-bound constant `q`, and standing parameter hypothesis.
* `Papers.arxiv_2512_20478.localSmoothEst`, `Papers.arxiv_2512_20478.AdaAgmState`,
  `Papers.arxiv_2512_20478.adaAgmState`, `Papers.arxiv_2512_20478.adaAgmX`,
  `Papers.arxiv_2512_20478.adaAgmY`, `Papers.arxiv_2512_20478.adaAgmL`,
  `Papers.arxiv_2512_20478.adaAgmS`: local smoothness estimate and AdaAGM trajectory.
* `Papers.arxiv_2512_20478.adaAgmS_ge_div`, `Papers.arxiv_2512_20478.adaAgmS_le_rpow`,
  `Papers.arxiv_2512_20478.not_adaAgmS_le_rpow_at_zero`: uniform step-size lower bound `q / L`,
  polynomial growth upper bound for `k ≥ 1`, and boundary counterexample at `k = 0`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2512.20478v1`, Section 2):
* AdaAGM iteration and inertial identity (Eq. 2.1): `AdaAgmState`, `adaAgmState`,
  `adaAgmX`, `adaAgmY`, `adaAgm_inertial_identity`.
* Inertial parameter sequence `(t_k)` (Eq. 2.2): `tSeq`, `tSeq_sq`, `tSeq_lower_bound`,
  `tSeq_upper_bound`.
* Local smoothness estimate `(L_k)` (Eq. 2.3): `localSmoothEst`, `localSmoothEst_nonneg`,
  `localSmoothEst_le`, `localSmoothEst_bregman_eq`.
* Adaptive step-size scheme `(s_k)` and standing parameter hypothesis (Eqs. 2.5–2.7):
  `coeffA`, `coeffB`, `coeffC`, `kappaQ`, `StepParamCond`, `AdaAgmParamHypothesis`.
* Proposition 2.1: `adaAgmS_ge_div`.
* Proposition 2.2: `adaAgmS_le_rpow` (for `k ≥ 1`), `not_adaAgmS_le_rpow_at_zero` (boundary case
  at `k = 0`; see `README.md` for details).
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2512_20478

/-! ### Inertial parameter sequence `(t_k)` -/

section InertialSeq

/-- Inertial parameter sequence `(t_k)_{k ≥ 0}` defined by `t_0 = t₀` and
`t_{k+1} = (m + √(m^2 + 4 t_k^2)) / 2`. -/
def tSeq (m t₀ : ℝ) : ℕ → ℝ
  | 0 => t₀
  | k + 1 => (m + Real.sqrt (m ^ 2 + 4 * tSeq m t₀ k ^ 2)) / 2

/-- Definitional unfolding of `tSeq`. -/
theorem tSeq_def (m t₀ : ℝ) (k : ℕ) :
    tSeq m t₀ k =
      match k with
      | 0 => t₀
      | n + 1 => (m + Real.sqrt (m ^ 2 + 4 * tSeq m t₀ n ^ 2)) / 2 := by
  cases k <;> rfl

@[simp, grind =] theorem tSeq_zero (m t₀ : ℝ) : tSeq m t₀ 0 = t₀ := by rfl

@[simp, grind =] theorem tSeq_succ (m t₀ : ℝ) (k : ℕ) :
    tSeq m t₀ (k + 1) = (m + Real.sqrt (m ^ 2 + 4 * tSeq m t₀ k ^ 2)) / 2 := by rfl

/-- Fundamental quadratic recurrence `t_{k+1}^2 = t_k^2 + m * t_{k+1}`. -/
theorem tSeq_sq (m t₀ : ℝ) (k : ℕ) :
    tSeq m t₀ (k + 1) ^ 2 = tSeq m t₀ k ^ 2 + m * tSeq m t₀ (k + 1) := by
  have hnonneg : 0 ≤ m ^ 2 + 4 * tSeq m t₀ k ^ 2 := by positivity
  rw [tSeq_succ]
  have hsq : Real.sqrt (m ^ 2 + 4 * tSeq m t₀ k ^ 2) ^ 2 = m ^ 2 + 4 * tSeq m t₀ k ^ 2 :=
    Real.sq_sqrt hnonneg
  nlinarith

/-- Factored quadratic identity `t_{k+1} * (t_{k+1} - m) = t_k^2`. -/
theorem tSeq_mul_sub_eq_sq (m t₀ : ℝ) (k : ℕ) :
    tSeq m t₀ (k + 1) * (tSeq m t₀ (k + 1) - m) = tSeq m t₀ k ^ 2 := by
  linarith [tSeq_sq m t₀ k]

/-- For `0 ≤ m` and `0 ≤ t₀`, every `t_k` is nonnegative. -/
theorem tSeq_nonneg {m t₀ : ℝ} (hm : 0 ≤ m) (ht₀ : 0 ≤ t₀) (k : ℕ) : 0 ≤ tSeq m t₀ k := by
  induction k with
  | zero => exact ht₀
  | succ n ih =>
    rw [tSeq_succ]
    positivity

/-- Lower linear growth bound `m * k / 2 + t₀ ≤ t_k` for `0 ≤ m` and `0 ≤ t₀`. -/
theorem tSeq_lower_bound {m t₀ : ℝ} (hm : 0 ≤ m) (ht₀ : 0 ≤ t₀) (k : ℕ) :
    m * (k : ℝ) / 2 + t₀ ≤ tSeq m t₀ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    have htn : 0 ≤ tSeq m t₀ n := tSeq_nonneg hm ht₀ n
    have hsqrt : 2 * tSeq m t₀ n ≤ Real.sqrt (m ^ 2 + 4 * tSeq m t₀ n ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [sq_nonneg m]
    rw [tSeq_succ, Nat.cast_succ]
    linarith

/-- Upper linear growth bound `t_k ≤ m * k + t₀` for `0 ≤ m` and `0 ≤ t₀`. -/
theorem tSeq_upper_bound {m t₀ : ℝ} (hm : 0 ≤ m) (ht₀ : 0 ≤ t₀) (k : ℕ) :
    tSeq m t₀ k ≤ m * (k : ℝ) + t₀ := by
  induction k with
  | zero => simp
  | succ n ih =>
    have htn : 0 ≤ tSeq m t₀ n := tSeq_nonneg hm ht₀ n
    have hsqrt : Real.sqrt (m ^ 2 + 4 * tSeq m t₀ n ^ 2) ≤ m + 2 * tSeq m t₀ n := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith
    rw [tSeq_succ, Nat.cast_succ]
    linarith

/-- Monotonicity `t₀ ≤ t_k` for `0 ≤ m` and `0 ≤ t₀`. -/
theorem tSeq_ge_init {m t₀ : ℝ} (hm : 0 ≤ m) (ht₀ : 0 ≤ t₀) (k : ℕ) :
    t₀ ≤ tSeq m t₀ k := by
  have h := tSeq_lower_bound hm ht₀ k
  have hmk : 0 ≤ m * (k : ℝ) / 2 := by positivity
  linarith

/-- Strict step growth `t_k < t_{k+1}` whenever `0 < m` and `0 ≤ t₀`. -/
theorem tSeq_lt_succ {m t₀ : ℝ} (hm : 0 < m) (ht₀ : 0 ≤ t₀) (k : ℕ) :
    tSeq m t₀ k < tSeq m t₀ (k + 1) := by
  have htn : 0 ≤ tSeq m t₀ k := tSeq_nonneg hm.le ht₀ k
  have hsqrt : 2 * tSeq m t₀ k ≤ Real.sqrt (m ^ 2 + 4 * tSeq m t₀ k ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg m])
  rw [tSeq_succ]
  linarith

/-- Strict monotonicity of `k ↦ tSeq m t₀ k` for `0 < m` and `0 ≤ t₀`. -/
theorem tSeq_strictMono {m t₀ : ℝ} (hm : 0 < m) (ht₀ : 0 ≤ t₀) :
    StrictMono (tSeq m t₀) :=
  strictMono_nat_of_lt_succ (tSeq_lt_succ hm ht₀)

/-- Bound `t_{k+1} - 1 < t_k` when `0 < m ≤ 1` and `1 ≤ t₀`. -/
theorem tSeq_succ_sub_one_lt {m t₀ : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (ht₀ : 1 ≤ t₀) (k : ℕ) :
    tSeq m t₀ (k + 1) - 1 < tSeq m t₀ k := by
  have ht0_pos : 0 ≤ t₀ := zero_le_one.trans ht₀
  have htn : 0 < tSeq m t₀ k :=
    lt_of_lt_of_le zero_lt_one (ht₀.trans (tSeq_ge_init hm0.le ht0_pos k))
  have hsqrt : Real.sqrt (m ^ 2 + 4 * tSeq m t₀ k ^ 2) < m + 2 * tSeq m t₀ k :=
    Real.sqrt_lt' (by positivity) |>.mpr (by nlinarith)
  rw [tSeq_succ]
  linarith

/-- Divergence `t_k → +∞` as `k → ∞` whenever `0 < m` and `0 ≤ t₀`. -/
theorem tendsto_tSeq_atTop {m t₀ : ℝ} (hm : 0 < m) (ht₀ : 0 ≤ t₀) :
    Tendsto (tSeq m t₀) atTop atTop := by
  refine tendsto_atTop_mono (tSeq_lower_bound hm.le ht₀) ?_
  have h1 : Tendsto (fun k : ℕ ↦ (m / 2) * (k : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (half_pos hm) tendsto_natCast_atTop_atTop
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1.atTop_add tendsto_const_nhds

end InertialSeq

/-! ### Step-size coefficients `A_k, B_k, C_k, q` and standing parameter hypothesis -/

section StepSizeParams

/-- Adaptive step-size growth factor `A_k = (t_{k+1} - m) / (t_{k+1} - 1)`. -/
def coeffA (m t₀ : ℝ) (k : ℕ) : ℝ :=
  (tSeq m t₀ (k + 1) - m) / (tSeq m t₀ (k + 1) - 1)

/-- Defining formula for `coeffA`. -/
theorem coeffA_def (m t₀ : ℝ) (k : ℕ) :
    coeffA m t₀ k = (tSeq m t₀ (k + 1) - m) / (tSeq m t₀ (k + 1) - 1) := by rfl

/-- Ratio form `A_k = t_k^2 / (t_{k+1} * (t_{k+1} - 1))` for `0 < m` and `1 ≤ t₀`. -/
theorem coeffA_eq_sq_div {m t₀ : ℝ} (hm : 0 < m) (ht₀ : 1 ≤ t₀) (k : ℕ) :
    coeffA m t₀ k = tSeq m t₀ k ^ 2 / (tSeq m t₀ (k + 1) * (tSeq m t₀ (k + 1) - 1)) := by
  have ht1 : 1 < tSeq m t₀ (k + 1) :=
    lt_of_le_of_lt ht₀ (tSeq_lt_succ hm (zero_le_one.trans ht₀) k |>.trans_le'
      (tSeq_ge_init hm.le (zero_le_one.trans ht₀) k))
  have ht1_ne : tSeq m t₀ (k + 1) ≠ 0 := by linarith
  have ht1_sub_ne : tSeq m t₀ (k + 1) - 1 ≠ 0 := by linarith
  rw [coeffA_def, ← tSeq_mul_sub_eq_sq m t₀ k]
  field_simp

/-- Adaptive step-size ratio factor `B_k = (2 / ((1 + β) * γ)) * (1 - 1 / t_{k+1})`. -/
def coeffB (m t₀ β γ : ℝ) (k : ℕ) : ℝ :=
  (2 / ((1 + β) * γ)) * (1 - 1 / tSeq m t₀ (k + 1))

/-- Defining formula for `coeffB`. -/
theorem coeffB_def (m t₀ β γ : ℝ) (k : ℕ) :
    coeffB m t₀ β γ k = (2 / ((1 + β) * γ)) * (1 - 1 / tSeq m t₀ (k + 1)) := by rfl

/-- Adaptive curvature coefficient `C_k`. -/
def coeffC (m t₀ ω δ β γ : ℝ) (k : ℕ) : ℝ :=
  (1 - ω) / ((1 + β) * γ * tSeq m t₀ (k + 1) / (tSeq m t₀ (k + 1) - 1) +
    tSeq m t₀ (k + 1) * (tSeq m t₀ (k + 1) - 1) / (β * (1 - δ) * γ * tSeq m t₀ k ^ 2))

/-- Defining formula for `coeffC`. -/
theorem coeffC_def (m t₀ ω δ β γ : ℝ) (k : ℕ) :
    coeffC m t₀ ω δ β γ k =
      (1 - ω) / ((1 + β) * γ * tSeq m t₀ (k + 1) / (tSeq m t₀ (k + 1) - 1) +
        tSeq m t₀ (k + 1) * (tSeq m t₀ (k + 1) - 1) / (β * (1 - δ) * γ * tSeq m t₀ k ^ 2)) := by
  rfl

/-- Uniform step-size lower-bound constant `q` (Eq. (2.7), `main.tex:229-232`). -/
def kappaQ (t₀ ω δ β γ : ℝ) : ℝ :=
  (1 - ω) / ((1 + β) * γ * t₀ / (t₀ - 1) + 1 / (β * γ * (1 - δ)))

/-- Defining formula for `kappaQ`. -/
theorem kappaQ_def (t₀ ω δ β γ : ℝ) :
    kappaQ t₀ ω δ β γ =
      (1 - ω) / ((1 + β) * γ * t₀ / (t₀ - 1) + 1 / (β * γ * (1 - δ))) := by rfl

/-- Condition Eq. (2.6) (`main.tex:212-214`) ensuring `B_k > 1`. -/
def StepParamCond (t₀ β γ : ℝ) : Prop :=
  1 ≤ (2 / ((1 + β) * γ)) * (1 - 1 / t₀)

/-- Defining formula for `StepParamCond`. -/
theorem stepParamCond_def (t₀ β γ : ℝ) :
    StepParamCond t₀ β γ = (1 ≤ (2 / ((1 + β) * γ)) * (1 - 1 / t₀)) := by rfl

/-- Unfolding equivalence for `StepParamCond`. -/
@[simp, grind =]
theorem stepParamCond_iff {t₀ β γ : ℝ} :
    StepParamCond t₀ β γ ↔ 1 ≤ (2 / ((1 + β) * γ)) * (1 - 1 / t₀) := by exact Iff.rfl

/-- Standing parameter assumption (Hypothesis 2.3, `main.tex:276-278`). -/
def AdaAgmParamHypothesis (L m t₀ ω δ β γ s₀ : ℝ) : Prop :=
  0 < L ∧ 0 < m ∧ m < 1 ∧ 0 ≤ ω ∧ ω < 1 ∧ 0 ≤ δ ∧ δ < 1 ∧
    0 < β ∧ 0 < γ ∧ γ < 2 ∧ 1 ≤ t₀ ∧ kappaQ t₀ ω δ β γ / L ≤ s₀ ∧ StepParamCond t₀ β γ

/-- Defining formula for `AdaAgmParamHypothesis`. -/
theorem adaAgmParamHypothesis_def (L m t₀ ω δ β γ s₀ : ℝ) :
    AdaAgmParamHypothesis L m t₀ ω δ β γ s₀ =
      (0 < L ∧ 0 < m ∧ m < 1 ∧ 0 ≤ ω ∧ ω < 1 ∧ 0 ≤ δ ∧ δ < 1 ∧
        0 < β ∧ 0 < γ ∧ γ < 2 ∧ 1 ≤ t₀ ∧ kappaQ t₀ ω δ β γ / L ≤ s₀ ∧ StepParamCond t₀ β γ) := by
  rfl

/-- Unfolding equivalence for `AdaAgmParamHypothesis`. -/
@[grind =]
theorem adaAgmParamHypothesis_iff {L m t₀ ω δ β γ s₀ : ℝ} :
    AdaAgmParamHypothesis L m t₀ ω δ β γ s₀ ↔
      0 < L ∧ 0 < m ∧ m < 1 ∧ 0 ≤ ω ∧ ω < 1 ∧ 0 ≤ δ ∧ δ < 1 ∧
        0 < β ∧ 0 < γ ∧ γ < 2 ∧ 1 ≤ t₀ ∧ kappaQ t₀ ω δ β γ / L ≤ s₀ ∧ StepParamCond t₀ β γ := by
  exact Iff.rfl

/-- From `StepParamCond t₀ β γ` with `1 ≤ t₀`, we necessarily have `1 < t₀`. -/
theorem one_lt_init_of_stepParamCond {t₀ β γ : ℝ} (ht₀ : 1 ≤ t₀)
    (hB : StepParamCond t₀ β γ) : 1 < t₀ := by
  by_contra hle
  have heq : t₀ = 1 := le_antisymm (not_lt.mp hle) ht₀
  rw [stepParamCond_iff, heq] at hB
  norm_num at hB

/-- From `StepParamCond t₀ β γ` with `0 < β`, `0 < γ`, and `1 ≤ t₀`, we necessarily have `γ < 2`. -/
theorem gamma_lt_two_of_stepParamCond {t₀ β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (ht₀ : 1 ≤ t₀)
    (hB : StepParamCond t₀ β γ) : γ < 2 := by
  have ht0_pos : 0 < t₀ := zero_lt_one.trans_le ht₀
  have h1 : 1 - 1 / t₀ < 1 := by
    have : 0 < 1 / t₀ := one_div_pos.mpr ht0_pos
    linarith
  have hpos : 0 < 2 / ((1 + β) * γ) := by positivity
  have hmul : (2 / ((1 + β) * γ)) * (1 - 1 / t₀) < 2 / ((1 + β) * γ) := by
    nlinarith
  rw [stepParamCond_iff] at hB
  have hlt : 1 < 2 / ((1 + β) * γ) := lt_of_le_of_lt hB hmul
  rw [one_lt_div (by positivity)] at hlt
  nlinarith

/-- `1 ≤ coeffA m t₀ k` whenever `0 < m ≤ 1` and `1 ≤ t₀`. -/
theorem one_le_coeffA {m t₀ : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (ht₀ : 1 ≤ t₀) (k : ℕ) :
    1 ≤ coeffA m t₀ k := by
  have ht1 : 1 < tSeq m t₀ (k + 1) :=
    lt_of_le_of_lt ht₀ (lt_of_le_of_lt (tSeq_ge_init hm0.le (zero_le_one.trans ht₀) k)
      (tSeq_lt_succ hm0 (zero_le_one.trans ht₀) k))
  rw [coeffA_def, le_div_iff₀ (by linarith)]
  linarith

/-- Strict inequality `1 < coeffA m t₀ k` whenever `0 < m < 1` and `1 ≤ t₀`. -/
theorem one_lt_coeffA {m t₀ : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (ht₀ : 1 ≤ t₀) (k : ℕ) :
    1 < coeffA m t₀ k := by
  have ht1 : 1 < tSeq m t₀ (k + 1) :=
    lt_of_le_of_lt ht₀ (lt_of_le_of_lt (tSeq_ge_init hm0.le (zero_le_one.trans ht₀) k)
      (tSeq_lt_succ hm0 (zero_le_one.trans ht₀) k))
  rw [coeffA_def, lt_div_iff₀ (by linarith)]
  linarith

/-- Strict inequality `1 < coeffB m t₀ β γ k` under `StepParamCond t₀ β γ`. -/
theorem one_lt_coeffB {m t₀ β γ : ℝ} (hm : 0 < m) (hβ : 0 < β) (hγ : 0 < γ) (ht₀ : 1 ≤ t₀)
    (hB : StepParamCond t₀ β γ) (k : ℕ) :
    1 < coeffB m t₀ β γ k := by
  have ht0_pos : 0 < t₀ := zero_lt_one.trans_le ht₀
  have htk1 : t₀ < tSeq m t₀ (k + 1) :=
    lt_of_le_of_lt (tSeq_ge_init hm.le ht0_pos.le k) (tSeq_lt_succ hm ht0_pos.le k)
  have hinv : 1 / tSeq m t₀ (k + 1) < 1 / t₀ := one_div_lt_one_div_of_lt ht0_pos htk1
  have hpos : 0 < 2 / ((1 + β) * γ) := by positivity
  rw [stepParamCond_iff] at hB
  rw [coeffB_def]
  nlinarith

/-- Algebraic identity relating `coeffC` to `coeffA` and `coeffB`. -/
theorem coeffC_eq_div_coeffB_coeffA {m t₀ ω δ β γ : ℝ} (hm : 0 < m) (ht₀ : 1 ≤ t₀) (k : ℕ) :
    coeffC m t₀ ω δ β γ k =
      (1 - ω) / (2 / coeffB m t₀ β γ k + 1 / (β * (1 - δ) * γ * coeffA m t₀ k)) := by
  have ht1 : 1 < tSeq m t₀ (k + 1) :=
    lt_of_le_of_lt ht₀ (lt_of_le_of_lt (tSeq_ge_init hm.le (zero_le_one.trans ht₀) k)
      (tSeq_lt_succ hm (zero_le_one.trans ht₀) k))
  have ht1_ne : tSeq m t₀ (k + 1) ≠ 0 := by linarith
  have ht1_sub_ne : tSeq m t₀ (k + 1) - 1 ≠ 0 := by linarith
  rw [coeffC_def, coeffB_def, coeffA_eq_sq_div hm ht₀ k]
  congr 1
  congr 1
  · field_simp
  · field_simp

/-- Positivity `0 < kappaQ t₀ ω δ β γ` when `ω < 1`, `δ < 1`, `0 < β`, `0 < γ`, and `1 < t₀`. -/
theorem kappaQ_pos {t₀ ω δ β γ : ℝ} (hω1 : ω < 1) (hδ1 : δ < 1) (hβ : 0 < β) (hγ : 0 < γ)
    (ht₀ : 1 < t₀) : 0 < kappaQ t₀ ω δ β γ := by
  rw [kappaQ_def]
  have h1 : 0 < 1 - ω := sub_pos.mpr hω1
  have h2 : 0 < (1 + β) * γ * t₀ / (t₀ - 1) + 1 / (β * γ * (1 - δ)) := by
    have : 0 < t₀ - 1 := sub_pos.mpr ht₀
    have : 0 < 1 - δ := sub_pos.mpr hδ1
    positivity
  exact div_pos h1 h2

/-- Uniform lower bound `kappaQ t₀ ω δ β γ ≤ coeffC m t₀ ω δ β γ k`. -/
theorem kappaQ_le_coeffC {m t₀ ω δ β γ : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hω1 : ω < 1) (hδ1 : δ < 1) (hβ : 0 < β) (hγ : 0 < γ) (ht₀ : 1 ≤ t₀)
    (hB : StepParamCond t₀ β γ) (k : ℕ) :
    kappaQ t₀ ω δ β γ ≤ coeffC m t₀ ω δ β γ k := by
  have ht0_gt : 1 < t₀ := one_lt_init_of_stepParamCond ht₀ hB
  have hq_pos : 0 < kappaQ t₀ ω δ β γ := kappaQ_pos hω1 hδ1 hβ hγ ht0_gt
  have h1ω : 0 < 1 - ω := sub_pos.mpr hω1
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hA : 1 ≤ coeffA m t₀ k := one_le_coeffA hm0 hm1 ht₀ k
  have hBgt : 1 < coeffB m t₀ β γ k := one_lt_coeffB hm0 hβ hγ ht₀ hB k
  have hBpos : 0 < coeffB m t₀ β γ k := zero_lt_one.trans hBgt
  have h2B : 2 / coeffB m t₀ β γ k ≤ (1 + β) * γ * t₀ / (t₀ - 1) := by
    have ht0_pos : 0 < t₀ := zero_lt_one.trans ht0_gt
    have htk1 : t₀ < tSeq m t₀ (k + 1) :=
      lt_of_le_of_lt (tSeq_ge_init hm0.le ht0_pos.le k) (tSeq_lt_succ hm0 ht0_pos.le k)
    have htk1_gt : 1 < tSeq m t₀ (k + 1) := ht0_gt.trans htk1
    have htk1_pos : 0 < tSeq m t₀ (k + 1) := zero_lt_one.trans htk1_gt
    have h2Beq : 2 / coeffB m t₀ β γ k =
        (1 + β) * γ * tSeq m t₀ (k + 1) / (tSeq m t₀ (k + 1) - 1) := by
      rw [coeffB_def]
      field_simp [htk1_pos.ne', (sub_pos.mpr htk1_gt).ne']
    rw [h2Beq, div_le_div_iff₀ (sub_pos.mpr htk1_gt) (sub_pos.mpr ht0_gt)]
    nlinarith [mul_pos (by positivity : 0 < (1 + β) * γ) (sub_pos.mpr htk1)]
  have h1A : 1 / (β * (1 - δ) * γ * coeffA m t₀ k) ≤ 1 / (β * γ * (1 - δ)) := by
    have hden1 : 0 < β * γ * (1 - δ) := by positivity
    have hden2 : β * γ * (1 - δ) ≤ β * (1 - δ) * γ * coeffA m t₀ k := by
      have : β * (1 - δ) * γ = β * γ * (1 - δ) := by ring
      rw [this]
      nlinarith
    exact one_div_le_one_div_of_le hden1 hden2
  rw [coeffC_eq_div_coeffB_coeffA hm0 ht₀ k, kappaQ_def]
  have hden_pos : 0 < 2 / coeffB m t₀ β γ k + 1 / (β * (1 - δ) * γ * coeffA m t₀ k) := by
    positivity
  exact div_le_div_of_nonneg_left h1ω.le hden_pos (add_le_add h2B h1A)

/-- Positivity `0 < coeffC m t₀ ω δ β γ k` under `StepParamCond`. -/
theorem coeffC_pos {m t₀ ω δ β γ : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hω1 : ω < 1) (hδ1 : δ < 1) (hβ : 0 < β) (hγ : 0 < γ) (ht₀ : 1 ≤ t₀)
    (hB : StepParamCond t₀ β γ) (k : ℕ) :
    0 < coeffC m t₀ ω δ β γ k :=
  lt_of_lt_of_le (kappaQ_pos hω1 hδ1 hβ hγ (one_lt_init_of_stepParamCond ht₀ hB))
    (kappaQ_le_coeffC hm0 hm1 hω1 hδ1 hβ hγ ht₀ hB k)

end StepSizeParams

/-! ### Local smoothness estimate and AdaAGM trajectory -/

section AdaAgmIteration

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Local smoothness estimate `L_{k+1}` (Eq. (2.3), `main.tex:171-178`): `0` if `g u = g v`, and
`(1 / 2 * ‖g u - g v‖ ^ 2) / (⟪g u, u - v⟫_ℝ - (f u - f v))` otherwise. -/
def localSmoothEst (f : H → ℝ) (g : H → H) (u v : H) : ℝ := by
  classical
  exact if g u = g v then 0
  else ((1 / 2 : ℝ) * ‖g u - g v‖ ^ 2) / (⟪g u, u - v⟫_ℝ - (f u - f v))

/-- Defining formula for `localSmoothEst`. -/
theorem localSmoothEst_def (f : H → ℝ) (g : H → H) (u v : H) :
    localSmoothEst f g u v =
      by
        classical
        exact if g u = g v then 0
        else ((1 / 2 : ℝ) * ‖g u - g v‖ ^ 2) / (⟪g u, u - v⟫_ℝ - (f u - f v)) := by rfl

@[simp, grind =] theorem localSmoothEst_of_eq {f : H → ℝ} {g : H → H} {u v : H}
    (h : g u = g v) : localSmoothEst f g u v = 0 := by
  classical
  simp only [localSmoothEst, ite_eq_left_iff]
  intro hne
  exact absurd h hne

theorem localSmoothEst_of_ne {f : H → ℝ} {g : H → H} {u v : H}
    (h : g u ≠ g v) :
    localSmoothEst f g u v =
      ((1 / 2 : ℝ) * ‖g u - g v‖ ^ 2) / (⟪g u, u - v⟫_ℝ - (f u - f v)) := by
  classical
  simp only [localSmoothEst, ite_eq_right_iff]
  intro heq
  exact absurd heq h

private lemma bregman_denom_pos {L : ℝ} {f : H → ℝ} {g : H → H} (hL : 0 < L)
    (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) {u v : H}
    (h : g u ≠ g v) :
    0 < ⟪g u, u - v⟫_ℝ - (f u - f v) ∧
      1 / (2 * L) * ‖g u - g v‖ ^ 2 ≤ ⟪g u, u - v⟫_ℝ - (f u - f v) := by
  have hbh := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hL hf hsmooth.hasFDerivAt
    hsmooth.apply_le_add_inner_add_div_norm_sq u v
  rw [norm_sub_rev (g v) (g u)] at hbh
  have hin : -⟪g u, v - u⟫_ℝ = ⟪g u, u - v⟫_ℝ := by
    rw [show v - u = -(u - v) by abel, inner_neg_right, neg_neg]
  have hne : g u - g v ≠ 0 := sub_ne_zero.mpr h
  have hsq : 0 < ‖g u - g v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have h1 : 0 < 1 / (2 * L) * ‖g u - g v‖ ^ 2 := by positivity
  exact ⟨by linarith, by linarith⟩

/-- Nonnegativity `0 ≤ localSmoothEst f g u v` for any convex `L`-smooth function (`0 < L`). -/
theorem localSmoothEst_nonneg {L : ℝ} {f : H → ℝ} {g : H → H} (hL : 0 < L)
    (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (u v : H) :
    0 ≤ localSmoothEst f g u v := by
  by_cases h : g u = g v
  · simp [h]
  · rw [localSmoothEst_of_ne h]
    have hpos := (bregman_denom_pos hL hf hsmooth h).1
    positivity

/-- Upper bound `localSmoothEst f g u v ≤ L` (`L_{k+1} ≤ L`). -/
theorem localSmoothEst_le {L : ℝ} {f : H → ℝ} {g : H → H} (hL : 0 < L)
    (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (u v : H) :
    localSmoothEst f g u v ≤ L := by
  by_cases h : g u = g v
  · rw [localSmoothEst_of_eq h]
    exact hL.le
  · rw [localSmoothEst_of_ne h]
    obtain ⟨hden, hlow⟩ := bregman_denom_pos hL hf hsmooth h
    rw [div_le_iff₀ hden]
    have hmul : (1 / 2 : ℝ) * ‖g u - g v‖ ^ 2 ≤ L * (1 / (2 * L) * ‖g u - g v‖ ^ 2) := by
      have hL0 : L ≠ 0 := hL.ne'
      field_simp
      linarith
    nlinarith

/-- Positivity `0 < localSmoothEst f g u v` whenever `g u ≠ g v`. -/
theorem localSmoothEst_pos_of_ne {L : ℝ} {f : H → ℝ} {g : H → H} (hL : 0 < L)
    (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) {u v : H}
    (h : g u ≠ g v) : 0 < localSmoothEst f g u v := by
  rw [localSmoothEst_of_ne h]
  have hden := (bregman_denom_pos hL hf hsmooth h).1
  have hsq : 0 < ‖g u - g v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))
  positivity

/-- Bregman identity (Eq. (3.8), `main.tex:387-389`):
`⟪g u, u - v⟫_ℝ = f u - f v + (1 / (2 * localSmoothEst f g u v)) * ‖g u - g v‖ ^ 2`. -/
theorem localSmoothEst_bregman_eq {L : ℝ} {f : H → ℝ} {g : H → H} (hL : 0 < L)
    (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (u v : H) :
    ⟪g u, u - v⟫_ℝ =
      f u - f v + (1 / (2 * localSmoothEst f g u v)) * ‖g u - g v‖ ^ 2 := by
  by_cases h : g u = g v
  · rw [localSmoothEst_of_eq h, h]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero]
    have h1 := hf.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt v) u
    have h2 := hf.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt u) v
    rw [h] at h2
    have hin : ⟪g v, v - u⟫_ℝ = -⟪g v, u - v⟫_ℝ := by
      rw [show v - u = -(u - v) by abel, inner_neg_right]
    linarith
  · rw [localSmoothEst_of_ne h]
    have hden : ⟪g u, u - v⟫_ℝ - (f u - f v) ≠ 0 := (bregman_denom_pos hL hf hsmooth h).1.ne'
    have hne : ‖g u - g v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    field_simp [hden, hne]
    ring

/-- One-step state of the AdaAGM iteration (`(x_k, y_k, L_k, s_k)`). -/
@[ext]
structure AdaAgmState (H : Type*) where
  /-- Primary iterate `x_k`. -/
  x : H
  /-- Gradient-step iterate `y_k`. -/
  y : H
  /-- Local smoothness estimate `L_k`. -/
  L : ℝ
  /-- Adaptive step size `s_k`. -/
  s : ℝ

/-- Inductive trajectory `(x_k, y_k, L_k, s_k)_{k ≥ 0}` generated by `(AdaAGM)`
(`main.tex:127-136`). -/
def adaAgmState (f : H → ℝ) (g : H → H) (m t₀ ω δ β γ : ℝ) (x₀ y₀ : H) (s₀ : ℝ) :
    ℕ → AdaAgmState H
  | 0 => ⟨x₀, y₀, 0, s₀⟩
  | k + 1 =>
    let st := adaAgmState f g m t₀ ω δ β γ x₀ y₀ s₀ k
    let yNext : H := st.x - st.s • g st.x
    let xNext : H := yNext +
      ((tSeq m t₀ k - 1) / tSeq m t₀ (k + 1)) • (yNext - st.y) +
      (((γ - 1) * tSeq m t₀ k) / tSeq m t₀ (k + 1)) • (yNext - st.x)
    let LNext : ℝ := localSmoothEst f g xNext st.x
    let A : ℝ := coeffA m t₀ k
    let B : ℝ := coeffB m t₀ β γ k
    let C : ℝ := coeffC m t₀ ω δ β γ k
    let sNext : ℝ :=
      if LNext = 0 then min (A * st.s) (B * st.s)
      else min (min (A * st.s) (B * st.s)) (C / LNext)
    ⟨xNext, yNext, LNext, sNext⟩

/-- Sequence of primary iterates `(x_k)_{k ≥ 0}`. -/
def adaAgmX (f : H → ℝ) (g : H → H) (m t₀ ω δ β γ : ℝ) (x₀ y₀ : H) (s₀ : ℝ) (k : ℕ) : H :=
  (adaAgmState f g m t₀ ω δ β γ x₀ y₀ s₀ k).x

/-- Sequence of intermediate iterates `(y_k)_{k ≥ 0}`. -/
def adaAgmY (f : H → ℝ) (g : H → H) (m t₀ ω δ β γ : ℝ) (x₀ y₀ : H) (s₀ : ℝ) (k : ℕ) : H :=
  (adaAgmState f g m t₀ ω δ β γ x₀ y₀ s₀ k).y

/-- Sequence of local smoothness estimates `(L_k)_{k ≥ 0}`. -/
def adaAgmL (f : H → ℝ) (g : H → H) (m t₀ ω δ β γ : ℝ) (x₀ y₀ : H) (s₀ : ℝ) (k : ℕ) : ℝ :=
  (adaAgmState f g m t₀ ω δ β γ x₀ y₀ s₀ k).L

/-- Sequence of adaptive step sizes `(s_k)_{k ≥ 0}`. -/
def adaAgmS (f : H → ℝ) (g : H → H) (m t₀ ω δ β γ : ℝ) (x₀ y₀ : H) (s₀ : ℝ) (k : ℕ) : ℝ :=
  (adaAgmState f g m t₀ ω δ β γ x₀ y₀ s₀ k).s

@[simp, grind =] theorem adaAgmX_zero (f : H → ℝ) (g : H → H) (m t₀ ω δ β γ : ℝ) (x₀ y₀ : H)
    (s₀ : ℝ) : adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ 0 = x₀ := by rfl

@[simp, grind =] theorem adaAgmY_zero (f : H → ℝ) (g : H → H) (m t₀ ω δ β γ : ℝ) (x₀ y₀ : H)
    (s₀ : ℝ) : adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ 0 = y₀ := by rfl

@[simp, grind =] theorem adaAgmL_zero (f : H → ℝ) (g : H → H) (m t₀ ω δ β γ : ℝ) (x₀ y₀ : H)
    (s₀ : ℝ) : adaAgmL f g m t₀ ω δ β γ x₀ y₀ s₀ 0 = 0 := by rfl

@[simp, grind =] theorem adaAgmS_zero (f : H → ℝ) (g : H → H) (m t₀ ω δ β γ : ℝ) (x₀ y₀ : H)
    (s₀ : ℝ) : adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ 0 = s₀ := by rfl

/-- Step formula for `y_{k+1} = x_k - s_k • g(x_k)`. -/
theorem adaAgmY_succ (f : H → ℝ) (g : H → H) (m t₀ ω δ β γ : ℝ) (x₀ y₀ : H) (s₀ : ℝ) (k : ℕ) :
    adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) =
      adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k -
        adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k • g (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k) := by
  rfl

/-- Step formula for `x_{k+1}` (`(AdaAGM)`, `main.tex:127-136`). -/
theorem adaAgmX_succ (f : H → ℝ) (g : H → H) (m t₀ ω δ β γ : ℝ) (x₀ y₀ : H) (s₀ : ℝ) (k : ℕ) :
    adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) =
      adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) +
        ((tSeq m t₀ k - 1) / tSeq m t₀ (k + 1)) •
          (adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) -
            adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ k) +
        (((γ - 1) * tSeq m t₀ k) / tSeq m t₀ (k + 1)) •
          (adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) -
            adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k) := by rfl

/-- Step formula for `L_{k+1}` (Eq. (2.3), `main.tex:171-178`). -/
theorem adaAgmL_succ (f : H → ℝ) (g : H → H) (m t₀ ω δ β γ : ℝ) (x₀ y₀ : H) (s₀ : ℝ) (k : ℕ) :
    adaAgmL f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) =
      localSmoothEst f g (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1))
        (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k) := by rfl

/-- Step formula for `s_{k+1}` (Eq. (2.5), `main.tex:195-203`). -/
theorem adaAgmS_succ (f : H → ℝ) (g : H → H) (m t₀ ω δ β γ : ℝ) (x₀ y₀ : H) (s₀ : ℝ) (k : ℕ) :
    adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) =
      if adaAgmL f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) = 0 then
        min (coeffA m t₀ k * adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k)
          (coeffB m t₀ β γ k * adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k)
      else
        min (min (coeffA m t₀ k * adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k)
            (coeffB m t₀ β γ k * adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k))
          (coeffC m t₀ ω δ β γ k / adaAgmL f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1)) := by rfl

/-- Inertial iterate identity (Eq. (2.1), `main.tex:138-144`):
`t_{k+1} • (x_{k+1} - y_{k+1}) = t_k • (x_k - y_k) + (γ * t_k) • (y_{k+1} - x_k) -
(y_{k+1} - y_k)`. -/
theorem adaAgm_inertial_identity (f : H → ℝ) (g : H → H) {m t₀ : ℝ} (hm : 0 ≤ m) (ht₀ : 1 ≤ t₀)
    (ω δ β γ : ℝ) (x₀ y₀ : H) (s₀ : ℝ) (k : ℕ) :
    tSeq m t₀ (k + 1) •
        (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) - adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1)) =
      tSeq m t₀ k •
        (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k - adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ k) +
      (γ * tSeq m t₀ k) •
        (adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) - adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k) -
      (adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) - adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ k) := by
  have htk1 : 1 ≤ tSeq m t₀ (k + 1) := ht₀.trans (tSeq_ge_init hm (zero_le_one.trans ht₀) (k + 1))
  have htk1_ne : tSeq m t₀ (k + 1) ≠ 0 := by linarith
  have hx := adaAgmX_succ f g m t₀ ω δ β γ x₀ y₀ s₀ k
  set y1 := adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1)
  set y0 := adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ k
  set x0 := adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k
  have hsub : adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) - y1 =
      ((tSeq m t₀ k - 1) / tSeq m t₀ (k + 1)) • (y1 - y0) +
        (((γ - 1) * tSeq m t₀ k) / tSeq m t₀ (k + 1)) • (y1 - x0) := by
    rw [hx]; abel
  rw [hsub, smul_add, smul_smul, smul_smul,
    mul_div_cancel₀ _ htk1_ne, mul_div_cancel₀ _ htk1_ne]
  have hy1y0 : y1 - y0 = (y1 - x0) + (x0 - y0) := by abel
  rw [hy1y0]
  module

/-! ### Uniform lower bound and repaired polynomial upper bound for `(s_k)` -/

/-- **Proposition 2.1 (`main.tex:235-238`):** under `m ∈ (0, 1]`, Eq. (2.6) (`main.tex:212-214`),
and `s_0 ≥ q / L`, every step size satisfies `s_k ≥ q / L`. -/
theorem adaAgmS_ge_div {L : ℝ} {f : H → ℝ} {g : H → H} (hL : 0 < L)
    (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {m t₀ ω δ β γ s₀ : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hω1 : ω < 1) (hδ1 : δ < 1)
    (hβ : 0 < β) (hγ : 0 < γ) (ht₀ : 1 ≤ t₀) (hB : StepParamCond t₀ β γ)
    (hs₀ : kappaQ t₀ ω δ β γ / L ≤ s₀) (x₀ y₀ : H) (k : ℕ) :
    kappaQ t₀ ω δ β γ / L ≤ adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k := by
  induction k with
  | zero => exact hs₀
  | succ n ih =>
    rw [adaAgmS_succ]
    have hq_pos : 0 < kappaQ t₀ ω δ β γ :=
      kappaQ_pos hω1 hδ1 hβ hγ (one_lt_init_of_stepParamCond ht₀ hB)
    have hql_pos : 0 < kappaQ t₀ ω δ β γ / L := div_pos hq_pos hL
    have hsn_pos : 0 < adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ n := lt_of_lt_of_le hql_pos ih
    have hA : 1 ≤ coeffA m t₀ n := one_le_coeffA hm0 hm1 ht₀ n
    have hBgt : 1 < coeffB m t₀ β γ n := one_lt_coeffB hm0 hβ hγ ht₀ hB n
    have hAs : kappaQ t₀ ω δ β γ / L ≤ coeffA m t₀ n * adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ n :=
      ih.trans (le_mul_of_one_le_left hsn_pos.le hA)
    have hBs : kappaQ t₀ ω δ β γ / L ≤ coeffB m t₀ β γ n * adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ n :=
      ih.trans (le_mul_of_one_le_left hsn_pos.le hBgt.le)
    split_ifs with hL0
    · exact le_min hAs hBs
    · refine le_min (le_min hAs hBs) ?_
      have hLn_nonneg : 0 ≤ adaAgmL f g m t₀ ω δ β γ x₀ y₀ s₀ (n + 1) := by
        rw [adaAgmL_succ]; exact localSmoothEst_nonneg hL hf hsmooth _ _
      have hLn_pos : 0 < adaAgmL f g m t₀ ω δ β γ x₀ y₀ s₀ (n + 1) :=
        lt_of_le_of_ne hLn_nonneg (Ne.symm hL0)
      have hLn_le : adaAgmL f g m t₀ ω δ β γ x₀ y₀ s₀ (n + 1) ≤ L := by
        rw [adaAgmL_succ]; exact localSmoothEst_le hL hf hsmooth _ _
      have hCq : kappaQ t₀ ω δ β γ ≤ coeffC m t₀ ω δ β γ n :=
        kappaQ_le_coeffC hm0 hm1 hω1 hδ1 hβ hγ ht₀ hB n
      calc kappaQ t₀ ω δ β γ / L
          ≤ kappaQ t₀ ω δ β γ / adaAgmL f g m t₀ ω δ β γ x₀ y₀ s₀ (n + 1) :=
            div_le_div_of_nonneg_left hq_pos.le hLn_pos hLn_le
        _ ≤ coeffC m t₀ ω δ β γ n / adaAgmL f g m t₀ ω δ β γ x₀ y₀ s₀ (n + 1) :=
            div_le_div_of_nonneg_right hCq hLn_pos.le

/-- Positivity `0 < s_k` under the lower-bound hypotheses. -/
theorem adaAgmS_pos {L : ℝ} {f : H → ℝ} {g : H → H} (hL : 0 < L)
    (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {m t₀ ω δ β γ s₀ : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hω1 : ω < 1) (hδ1 : δ < 1)
    (hβ : 0 < β) (hγ : 0 < γ) (ht₀ : 1 ≤ t₀) (hB : StepParamCond t₀ β γ)
    (hs₀ : kappaQ t₀ ω δ β γ / L ≤ s₀) (x₀ y₀ : H) (k : ℕ) :
    0 < adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k :=
  lt_of_lt_of_le
    (div_pos (kappaQ_pos hω1 hδ1 hβ hγ (one_lt_init_of_stepParamCond ht₀ hB)) hL)
    (adaAgmS_ge_div hL hf hsmooth hm0 hm1 hω1 hδ1 hβ hγ ht₀ hB hs₀ x₀ y₀ k)

/-- Step bound `s_{k+1} ≤ A_k * s_k`. -/
theorem adaAgmS_succ_le_coeffA_mul (f : H → ℝ) (g : H → H) (m t₀ ω δ β γ : ℝ) (x₀ y₀ : H)
    (s₀ : ℝ) (k : ℕ) :
    adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) ≤
      coeffA m t₀ k * adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k := by
  rw [adaAgmS_succ]
  split_ifs
  · exact min_le_left _ _
  · exact (min_le_left _ _).trans (min_le_left _ _)

/-- Step bound `s_{k+1} ≤ B_k * s_k`. -/
theorem adaAgmS_succ_le_coeffB_mul (f : H → ℝ) (g : H → H) (m t₀ ω δ β γ : ℝ) (x₀ y₀ : H)
    (s₀ : ℝ) (k : ℕ) :
    adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) ≤
      coeffB m t₀ β γ k * adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k := by
  rw [adaAgmS_succ]
  split_ifs
  · exact min_le_right _ _
  · exact (min_le_left _ _).trans (min_le_right _ _)

/-- Step bound `s_{k+1} * L_{k+1} ≤ C_k` when `0 < C_k` and `0 ≤ L_{k+1}`. -/
theorem adaAgmS_succ_mul_L_le_coeffC {L : ℝ} {f : H → ℝ} {g : H → H} (hL : 0 < L)
    (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {m t₀ ω δ β γ s₀ : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hω1 : ω < 1) (hδ1 : δ < 1)
    (hβ : 0 < β) (hγ : 0 < γ) (ht₀ : 1 ≤ t₀) (hB : StepParamCond t₀ β γ)
    (x₀ y₀ : H) (k : ℕ) :
    adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) *
        adaAgmL f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) ≤ coeffC m t₀ ω δ β γ k := by
  have hC_pos : 0 < coeffC m t₀ ω δ β γ k := coeffC_pos hm0 hm1 hω1 hδ1 hβ hγ ht₀ hB k
  rw [adaAgmS_succ]
  split_ifs with hL0
  · rw [hL0, mul_zero]; exact hC_pos.le
  · have hLn_nonneg : 0 ≤ adaAgmL f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) := by
      rw [adaAgmL_succ]; exact localSmoothEst_nonneg hL hf hsmooth _ _
    have hLn_pos : 0 < adaAgmL f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) :=
      lt_of_le_of_ne hLn_nonneg (Ne.symm hL0)
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hLn_pos.le).trans
      (by rw [div_mul_cancel₀ _ hLn_pos.ne'])

private lemma log_step_le_two_mul_div_succ {m t₀ : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (ht₀ : 1 ≤ t₀)
    {sPrev sNext : ℝ} (hsPrev : 0 < sPrev) (hsNext : 0 < sNext) (k : ℕ)
    (hstep : sNext ≤ coeffA m t₀ k * sPrev) :
    Real.log sNext - Real.log sPrev ≤ 2 * (1 - m) / m * (1 / ((k : ℝ) + 1)) := by
  have ht1 : 1 < tSeq m t₀ (k + 1) :=
    lt_of_le_of_lt ht₀ (lt_of_le_of_lt (tSeq_ge_init hm0.le (zero_le_one.trans ht₀) k)
      (tSeq_lt_succ hm0 (zero_le_one.trans ht₀) k))
  have hA_eq : coeffA m t₀ k = 1 + (1 - m) / (tSeq m t₀ (k + 1) - 1) := by
    rw [coeffA_def]
    field_simp [(sub_pos.mpr ht1).ne']
    ring
  have hdiv : sNext / sPrev ≤ 1 + (1 - m) / (tSeq m t₀ (k + 1) - 1) := by
    rw [← hA_eq, div_le_iff₀ hsPrev]
    exact hstep
  have hlog_div : Real.log sNext - Real.log sPrev = Real.log (sNext / sPrev) :=
    (Real.log_div hsNext.ne' hsPrev.ne').symm
  have hlog1 : Real.log (sNext / sPrev) ≤ sNext / sPrev - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hsNext hsPrev)
  have hlow : m * ((k : ℝ) + 1) / 2 ≤ tSeq m t₀ (k + 1) - 1 := by
    have hl := tSeq_lower_bound hm0.le (zero_le_one.trans ht₀) (k + 1)
    rw [Nat.cast_succ] at hl
    linarith
  have hk1_pos : 0 < m * ((k : ℝ) + 1) / 2 := by positivity
  have hquot : (1 - m) / (tSeq m t₀ (k + 1) - 1) ≤ 2 * (1 - m) / m * (1 / ((k : ℝ) + 1)) := by
    have h1 : (1 - m) / (tSeq m t₀ (k + 1) - 1) ≤ (1 - m) / (m * ((k : ℝ) + 1) / 2) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hm1) hk1_pos hlow
    have h2 : (1 - m) / (m * ((k : ℝ) + 1) / 2) = 2 * (1 - m) / m * (1 / ((k : ℝ) + 1)) := by
      field_simp [hm0.ne', (show (k : ℝ) + 1 ≠ 0 by positivity)]
    linarith
  linarith

/-- **Repaired Proposition 2.2 (`main.tex:250-253`):** for `m ∈ (0, 1]`, `t₀ ≥ 1`, `s₀ > 0`, and
all `k ≥ 1`, `s_k ≤ [s_0 * exp(2 * (1 - m) / m)] * k ^ (2 * (1 - m) / m)`. -/
theorem adaAgmS_le_rpow (f : H → ℝ) (g : H → H) {m t₀ : ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (ht₀ : 1 ≤ t₀) (ω δ β γ : ℝ)
    (x₀ y₀ : H) {s₀ : ℝ} (hs₀ : 0 < s₀) {k : ℕ} (hk : 1 ≤ k) :
    adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k ≤
      s₀ * Real.exp (2 * (1 - m) / m) * (k : ℝ) ^ (2 * (1 - m) / m) := by
  let s := adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk)
  have hrhs_pos1 : 0 < s₀ * Real.exp (2 * (1 - m) / m) := mul_pos hs₀ (Real.exp_pos _)
  have hrhs_pos2 : 0 < (k : ℝ) ^ (2 * (1 - m) / m) := Real.rpow_pos_of_pos hk_pos _
  by_cases hsk_pos : 0 < s k
  · have hs_nonpos_prop : ∀ j d : ℕ, s j ≤ 0 → s (j + d) ≤ 0 := by
      intro j d hj
      induction d with
      | zero => simpa using hj
      | succ n ih =>
        have hstep : s (j + n + 1) ≤ coeffA m t₀ (j + n) * s (j + n) :=
          adaAgmS_succ_le_coeffA_mul f g m t₀ ω δ β γ x₀ y₀ s₀ (j + n)
        have hA_nonneg : 0 ≤ coeffA m t₀ (j + n) :=
          zero_le_one.trans (one_le_coeffA hm0 hm1 ht₀ (j + n))
        exact hstep.trans (mul_nonpos_of_nonneg_of_nonpos hA_nonneg ih)
    have hs_pos : ∀ j : ℕ, j ≤ k → 0 < s j := by
      intro j hjk
      by_contra hj_nonpos
      have hle : s j ≤ 0 := not_lt.mp hj_nonpos
      have hk_nonpos : s k ≤ 0 := by
        have hsum := hs_nonpos_prop j (k - j) hle
        rwa [Nat.add_sub_of_le hjk] at hsum
      exact (not_le.mpr hsk_pos) hk_nonpos
    have hsum : Real.log (s k) - Real.log s₀ ≤
        (2 * (1 - m) / m) * ∑ j ∈ Finset.range k, (1 / ((j : ℝ) + 1)) := by
      have htele : ∑ j ∈ Finset.range k, (Real.log (s (j + 1)) - Real.log (s j)) =
          Real.log (s k) - Real.log (s 0) :=
        Finset.sum_range_sub (fun j ↦ Real.log (s j)) k
      have hs0_eq : s 0 = s₀ := rfl
      rw [hs0_eq] at htele
      rw [← htele, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_lt : j < k := Finset.mem_range.mp hj
      exact log_step_le_two_mul_div_succ hm0 hm1 ht₀ (hs_pos j hj_lt.le) (hs_pos (j + 1) hj_lt) j
        (adaAgmS_succ_le_coeffA_mul f g m t₀ ω δ β γ x₀ y₀ s₀ j)
    have hharm : ∑ j ∈ Finset.range k, (1 / ((j : ℝ) + 1)) ≤ 1 + Real.log (k : ℝ) := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_add, div_one]
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
      rw [hcast]
      have h3 : ∑ i ∈ Finset.range n, (1 / (((i + 1 : ℕ) : ℝ) + 1)) ≤ Real.log ((n : ℝ) + 1) := by
        simpa [one_div, Nat.cast_succ, add_assoc, one_add_one_eq_two] using
          Optimization.sum_range_inv_add_two_le_log n
      linarith
    have hc_nonneg : 0 ≤ 2 * (1 - m) / m := by
      have : 0 ≤ 1 - m := sub_nonneg.mpr hm1
      positivity
    have hlog_bound : Real.log (s k) ≤
        Real.log (s₀ * Real.exp (2 * (1 - m) / m) * (k : ℝ) ^ (2 * (1 - m) / m)) := by
      have h1 : Real.log (s k) ≤ Real.log s₀ + (2 * (1 - m) / m) * (1 + Real.log (k : ℝ)) := by
        nlinarith
      rw [Real.log_mul hrhs_pos1.ne' hrhs_pos2.ne',
        Real.log_mul hs₀.ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_rpow hk_pos]
      linarith
    exact (Real.log_le_log_iff hsk_pos (mul_pos hrhs_pos1 hrhs_pos2)).mp hlog_bound
  · exact (not_lt.mp hsk_pos).trans (mul_pos hrhs_pos1 hrhs_pos2).le

/-- **Counterexample to Proposition 2.2 (`main.tex:250-253`) at `k = 0`:**
on `ℝ` with `f(x) = x^2 / 2` (`L = 1`), `m = 1 / 2`, `t₀ = 2`, `ω = 0`, `δ = 0`, `β = 1`,
`γ = 1 / 2`, and `s₀ = 1 / 4`, all hypotheses of Proposition 2.2 hold, yet at `k = 0` we have
`s_0 = 1 / 4 > 0 = [s_0 * exp(2 * (1 - m) / m)] * 0 ^ (2 * (1 - m) / m)`. -/
theorem not_adaAgmS_le_rpow_at_zero :
    ¬ (adaAgmS (fun x : ℝ ↦ x ^ 2 / 2) (fun x : ℝ ↦ x) (1 / 2) 2 0 0 1 (1 / 2) (1 : ℝ) 1 (1 / 4) 0 ≤
      (1 / 4 : ℝ) * Real.exp (2 * (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ)) *
        ((0 : ℕ) : ℝ) ^ (2 * (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ))) := by
  have hexp : 2 * (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) = 2 := by norm_num
  rw [adaAgmS_zero, hexp]
  norm_num

end AdaAgmIteration

end Papers.arxiv_2512_20478
