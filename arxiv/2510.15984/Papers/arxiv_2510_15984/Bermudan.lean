module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. E. Feldman, "Berms without Calibration",
   arXiv:2510.15984 (v2), https://arxiv.org/abs/2510.15984, DOI:
   https://doi.org/10.21314/JOR.2025.015. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2510_15984.Basic
public import Papers.arxiv_2510_15984.Midcurve

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2510_15984.RelativeStrike
import TauCeti.Probability.Independence.CondExp

/-!
# Bermudan Swaptions, Multi-Exercise Correlation, and Lattice Rollback

Formalizes Sections 4-5 of K. E. Feldman, *Berms without Calibration* (`arXiv:2510.15984v2`) under
standard Lean axioms:

1. **Generic Bermudan backward recursion (Eq. (32), lines 388–393)**: `bermudanBack` and
   `bermudanFairValue`, with nonnegativity, measurability, and integrability.
2. **Multi-exercise correlation (Eqs. (34)–(37), lines 408–431)**: `tower_covariance_condExp`,
   `bermudanPair_corr_cond_eq`, `bermudanPair_corr_eq`, and `bermudan_brownian_corr_eq`.
3. **Perfect correlation collapse (Theorem 7, Eqs. (38)–(40), lines 440–471)**:
   `bermudanBack_eq_sup_of_perfectCorr`, `bermudan_perfectCorr_corr_eq` (repaired Eq. (39)), and
   Gaussian counterexample `bermudan_perfectCorr_literal_denom_counterexample`.
4. **Hagan lattice rollback and stochastic annuity ratios (Theorem 8, Eqs. (41)–(45),
   lines 477–511; Section 5, lines 531–540)**: `bermudan_hagan_rollback_bayes`,
   `bermudan_hagan_rollback_of_condMean_one`, `bermudan_hagan_lattice_step`, counterexample
   `bermudan_hagan_rollback_stochastic_ratio_counterexample`,
   `bermudan_stochastic_ratio_linearisation_step`, and joint non-vacuity `bermudan_nonvacuity`.

## Main declarations

- `Papers.arxiv_2510_15984.bermudanBack`, `bermudanFairValue`: Recursive Bermudan payoff and
  fair value under the terminal swap annuity measure.
- `Papers.arxiv_2510_15984.bermudanPair_corr_eq`, `bermudan_brownian_corr_eq`: Multi-exercise
  swap-rate correlation decomposition (Eq. (37), line 427).
- `Papers.arxiv_2510_15984.bermudanBack_eq_sup_of_perfectCorr`,
  `bermudan_perfectCorr_corr_eq`: Theorem 7 supremum collapse and repaired correlation formula.
- `Papers.arxiv_2510_15984.bermudan_hagan_rollback_bayes`,
  `bermudan_hagan_rollback_of_condMean_one`: General Bayes and normalized Hagan lattice rollback.
- `Papers.arxiv_2510_15984.bermudan_stochastic_ratio_linearisation_step`: Section 5 single-step
  linearisation valuation under stochastic annuity ratios.

## Source correspondence

- `Konstantin_Feldman_Berms_without_Calibration_Very_Final.tex`, Sections 4–5: Eq. (32)
  (lines 388–393), Eqs. (34)–(37) (lines 408–431), Theorem 7 (Eqs. (38)–(40), lines 440–471),
  Theorem 8 (Eqs. (41)–(45), lines 477–511), and Section 5 (lines 531–545).

## Formalization Notes

- **Theorem 7 denominator discrepancy (Eqs. (39)–(40), lines 457, 470)**: Printed denominator
  `2 a_{i,e} a_{i,j} σ_{X_j} σ_Y` should be `2 a_{i,e} a_{j,e} σ_{X_i} σ_{X_j}`.
- **Theorem 8 conditional Bayes factor (Eqs. (42), (44), lines 486, 500)**: For stochastic annuity
  ratios varying with `x_{j-1}`, changing measure from `P_prev` to `P_curr` introduces
  `P_curr[L | m_x]` on the left-hand side.
-/

namespace Papers.arxiv_2510_15984

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

public section

/-! ### 1. Generic Bermudan Recursive Expectation (Eq. (32), lines 388–393) -/

private lemma stronglyMeasurable_sup {Ω : Type*} {m : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hf : StronglyMeasurable[m] f) (hg : StronglyMeasurable[m] g) :
    StronglyMeasurable[m] (f ⊔ g) := @StronglyMeasurable.sup _ _ _ _ m _ _ _ hf hg

private lemma measurable_payoff {Ω : Type*} {m : MeasurableSpace Ω} {f : Ω → ℝ}
    (hf : Measurable[m] f) (ω K : ℝ) : Measurable[m] (fun y ↦ swaptionPayoff ω K (f y)) := by
  simp_rw [swaptionPayoff_def]; exact ((hf.sub_const K).const_mul ω).max measurable_const

/-- Exercise-date index visited after `k` backward steps from terminal date `Fin.last n`. -/
@[nolint defsWithUnderscore]
def bermudanBackIdx (n k : ℕ) : Fin (n + 1) := if hk : k ≤ n then ⟨n - k, by omega⟩ else 0
/-- Definitional unfolding of `bermudanBackIdx`. -/
theorem bermudanBackIdx_def (n k : ℕ) :
    bermudanBackIdx n k = if hk : k ≤ n then ⟨n - k, by omega⟩ else 0 := by with_unfolding_all rfl
/-- Evaluation of `bermudanBackIdx`. -/
@[simp, grind =] theorem bermudanBackIdx_apply (n k : ℕ) :
    bermudanBackIdx n k = if hk : k ≤ n then ⟨n - k, by omega⟩ else 0 := by with_unfolding_all rfl
/-- When `k ≤ n`, `bermudanBackIdx n k` is `⟨n - k, _⟩`. -/
theorem bermudanBackIdx_of_le {n k : ℕ} (hk : k ≤ n) :
    bermudanBackIdx n k = ⟨n - k, by omega⟩ := by simp [hk]

/-- Backward Bermudan continuation value under terminal annuity measure `P`
(Section 4, Eq. (32), line 389). -/
@[nolint defsWithUnderscore]
noncomputable def bermudanBack {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω) {n : ℕ}
    (ℱ : Fin (n + 1) → MeasurableSpace Ω) (ratio R : Fin (n + 1) → Ω → ℝ) (ω K : ℝ) : ℕ → Ω → ℝ :=
  Nat.rec (fun y ↦ swaptionPayoff ω K (R (Fin.last n) y)) fun k prev y ↦
    if k + 1 ≤ n then max (ratio (bermudanBackIdx n (k + 1)) y * swaptionPayoff ω K
      (R (bermudanBackIdx n (k + 1)) y)) (P[prev | ℱ (bermudanBackIdx n (k + 1))] y) else 0
/-- Definitional unfolding of `bermudanBack`. -/
theorem bermudanBack_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω) {n : ℕ}
    (ℱ : Fin (n + 1) → MeasurableSpace Ω) (ratio R : Fin (n + 1) → Ω → ℝ) (ω K : ℝ) :
    bermudanBack P ℱ ratio R ω K = Nat.rec (fun y ↦ swaptionPayoff ω K (R (Fin.last n) y))
      fun k prev y ↦ if k + 1 ≤ n then max (ratio (bermudanBackIdx n (k + 1)) y *
        swaptionPayoff ω K (R (bermudanBackIdx n (k + 1)) y))
        (P[prev | ℱ (bermudanBackIdx n (k + 1))] y) else 0 := by with_unfolding_all rfl
/-- Evaluation of `bermudanBack` at step `k` and sample `y`. -/
@[simp, grind =] theorem bermudanBack_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure[mΩ] Ω) {n : ℕ} (ℱ : Fin (n + 1) → MeasurableSpace Ω)
    (ratio R : Fin (n + 1) → Ω → ℝ) (ω K : ℝ) (k : ℕ) (y : Ω) :
    bermudanBack P ℱ ratio R ω K k y = Nat.rec (fun z ↦ swaptionPayoff ω K (R (Fin.last n) z))
      (fun j prev z ↦ if j + 1 ≤ n then max (ratio (bermudanBackIdx n (j + 1)) z *
        swaptionPayoff ω K (R (bermudanBackIdx n (j + 1)) z))
        (P[prev | ℱ (bermudanBackIdx n (j + 1))] z) else 0) k y := by with_unfolding_all rfl
/-- Base step `k = 0` of `bermudanBack`. -/
theorem bermudanBack_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω) {n : ℕ}
    (ℱ : Fin (n + 1) → MeasurableSpace Ω) (ratio R : Fin (n + 1) → Ω → ℝ) (ω K : ℝ) (y : Ω) :
    bermudanBack P ℱ ratio R ω K 0 y = swaptionPayoff ω K (R (Fin.last n) y) := by
  rw [bermudanBack_def]; rfl
/-- Recursive step `k + 1 ≤ n` of `bermudanBack`. -/
theorem bermudanBack_succ_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω)
    {n k : ℕ} (hk : k + 1 ≤ n) (ℱ : Fin (n + 1) → MeasurableSpace Ω)
    (ratio R : Fin (n + 1) → Ω → ℝ) (ω K : ℝ) (y : Ω) :
    bermudanBack P ℱ ratio R ω K (k + 1) y = max (ratio (bermudanBackIdx n (k + 1)) y *
        swaptionPayoff ω K (R (bermudanBackIdx n (k + 1)) y))
      (P[bermudanBack P ℱ ratio R ω K k | ℱ (bermudanBackIdx n (k + 1))] y) := by
  rw [bermudanBack_def]; exact ite_eq_left_iff.mpr fun h ↦ (h hk).elim

/-- Fair value of a Bermudan swaption at valuation filtration `m_t`
(Section 4, Eq. (32), line 389). -/
@[nolint defsWithUnderscore]
noncomputable def bermudanFairValue {Ω : Type*} {m_t mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω)
    {n : ℕ} (a_n : ℝ) (ℱ : Fin (n + 1) → MeasurableSpace Ω) (ratio R : Fin (n + 1) → Ω → ℝ)
    (ω K : ℝ) (y : Ω) : ℝ := a_n * P[bermudanBack P ℱ ratio R ω K n | m_t] y
/-- Definitional unfolding of `bermudanFairValue`. -/
theorem bermudanFairValue_def {Ω : Type*} {m_t mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω)
    {n : ℕ} (a_n : ℝ) (ℱ : Fin (n + 1) → MeasurableSpace Ω) (ratio R : Fin (n + 1) → Ω → ℝ)
    (ω K : ℝ) : bermudanFairValue (m_t := m_t) P a_n ℱ ratio R ω K =
      fun y ↦ a_n * P[bermudanBack P ℱ ratio R ω K n | m_t] y := by with_unfolding_all rfl
/-- Evaluation of `bermudanFairValue`. -/
@[simp, grind =] theorem bermudanFairValue_apply {Ω : Type*} {m_t mΩ : MeasurableSpace Ω}
    (P : Measure[mΩ] Ω) {n : ℕ} (a_n : ℝ) (ℱ : Fin (n + 1) → MeasurableSpace Ω)
    (ratio R : Fin (n + 1) → Ω → ℝ) (ω K : ℝ) (y : Ω) : bermudanFairValue (m_t := m_t) P a_n ℱ
    ratio R ω K y = a_n * P[bermudanBack P ℱ ratio R ω K n | m_t] y := by with_unfolding_all rfl

private lemma bermudanBack_eq_zero_of_lt {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω)
    {n k : ℕ} (hk : n < k) (ℱ : Fin (n + 1) → MeasurableSpace Ω) (ratio R : Fin (n + 1) → Ω → ℝ)
    (ω K : ℝ) : bermudanBack P ℱ ratio R ω K k = 0 := by
  rcases k with _ | k; · omega
  ext y; rw [bermudanBack_def]; exact ite_eq_right_iff.mpr fun h ↦ by omega

/-- Every step of `bermudanBack` is pointwise nonnegative when all ratios are nonnegative. -/
theorem bermudanBack_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω) {n : ℕ}
    (ℱ : Fin (n + 1) → MeasurableSpace Ω) (ratio R : Fin (n + 1) → Ω → ℝ)
    (hratio : ∀ j y, 0 ≤ ratio j y) (ω K : ℝ) (k : ℕ) (y : Ω) :
    0 ≤ bermudanBack P ℱ ratio R ω K k y := by
  rcases k with _ | k; · rw [bermudanBack_zero]; exact swaptionPayoff_nonneg ω K _
  by_cases hk : k + 1 ≤ n
  · rw [bermudanBack_succ_of_le P hk]
    exact le_max_of_le_left (mul_nonneg (hratio _ y) (swaptionPayoff_nonneg ω K _))
  · rw [bermudanBack_eq_zero_of_lt P (Nat.lt_of_not_le hk)]; rfl

/-- Strong measurability of `bermudanBack ... k` wrt `ℱ (bermudanBackIdx n k)` when `k ≤ n`. -/
theorem stronglyMeasurable_bermudanBack_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure[mΩ] Ω) {n k : ℕ} (hk : k ≤ n) (ℱ : Fin (n + 1) → MeasurableSpace Ω)
    (ratio R : Fin (n + 1) → Ω → ℝ) (hratio : ∀ j, Measurable[ℱ j] (ratio j))
    (hR : ∀ j, Measurable[ℱ j] (R j)) (ω K : ℝ) :
    StronglyMeasurable[ℱ (bermudanBackIdx n k)] (bermudanBack P ℱ ratio R ω K k) := by
  rcases k with _ | k
  · rw [show bermudanBackIdx n 0 = Fin.last n from by ext; simp,
      funext (bermudanBack_zero P ℱ ratio R ω K)]
    exact (measurable_payoff (hR (Fin.last n)) ω K).stronglyMeasurable
  · rw [funext (bermudanBack_succ_of_le P hk ℱ ratio R ω K)]
    refine stronglyMeasurable_sup ?_ stronglyMeasurable_condExp
    exact ((hratio _).mul (measurable_payoff (hR _) ω K)).stronglyMeasurable

/-- Ambient strong measurability of `bermudanBack ... k` for all `k`. -/
theorem stronglyMeasurable_bermudanBack {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω)
    {n : ℕ} (ℱ : Fin (n + 1) → MeasurableSpace Ω) (hm : ∀ j, ℱ j ≤ mΩ)
    (ratio R : Fin (n + 1) → Ω → ℝ) (hratio : ∀ j, Measurable[ℱ j] (ratio j))
    (hR : ∀ j, Measurable[ℱ j] (R j)) (ω K : ℝ) (k : ℕ) :
    StronglyMeasurable[mΩ] (bermudanBack P ℱ ratio R ω K k) := by
  by_cases hk : k ≤ n
  · exact (stronglyMeasurable_bermudanBack_of_le P hk ℱ ratio R hratio hR ω K).mono (hm _)
  · rw [bermudanBack_eq_zero_of_lt P (Nat.lt_of_not_le hk)]; exact stronglyMeasurable_zero

/-- Integrability of `bermudanBack ... k` when immediate exercise payoffs are integrable. -/
theorem integrable_bermudanBack {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω) {n : ℕ}
    (ℱ : Fin (n + 1) → MeasurableSpace Ω) (ratio R : Fin (n + 1) → Ω → ℝ) (ω K : ℝ)
    (hlast : Integrable (fun y ↦ swaptionPayoff ω K (R (Fin.last n) y)) P)
    (himm : ∀ j, Integrable (fun y ↦ ratio j y * swaptionPayoff ω K (R j y)) P) (k : ℕ) :
    Integrable (bermudanBack P ℱ ratio R ω K k) P := by
  rcases k with _ | k; · rw [funext (bermudanBack_zero P ℱ ratio R ω K)]; exact hlast
  by_cases hk : k + 1 ≤ n
  · rw [funext (bermudanBack_succ_of_le P hk _ _ _ _ _)]; exact (himm _).sup integrable_condExp
  · rw [bermudanBack_eq_zero_of_lt P (Nat.lt_of_not_le hk)]; exact integrable_zero _ _ P

/-! ### 2. Multi-Exercise Correlation (Eqs. (34)–(37), lines 408–431) -/

private lemma covariance_ae_congr {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure[mΩ] Ω}
    {X₁ X₂ Y₁ Y₂ : Ω → ℝ} (hX : X₁ =ᵐ[P] X₂) (hY : Y₁ =ᵐ[P] Y₂) :
    cov[X₁, Y₁; P] = cov[X₂, Y₂; P] := by
  simp only [covariance]; rw [integral_congr_ae hX, integral_congr_ae hY]
  exact integral_congr_ae (by filter_upwards [hX, hY] with y hx hy; rw [hx, hy])
private lemma var_const_add_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω)
    [IsProbabilityMeasure P] {A : Ω → ℝ} (μ c : ℝ) (hA : MemLp A 2 P) :
    Var[fun y ↦ μ + c * A y; P] = c ^ 2 * Var[A; P] := by
  rw [variance_const_add (hA.const_mul _).aestronglyMeasurable, variance_const_mul]
private lemma cov_const_add_mul_right {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω)
    [IsProbabilityMeasure P] {A B : Ω → ℝ} (μ c : ℝ) (hB : MemLp B 2 P) :
    cov[A, fun y ↦ μ + c * B y; P] = c * cov[A, B; P] := by
  rw [covariance_const_add_right ((hB.const_mul _).integrable one_le_two),
    covariance_const_mul_right]
private lemma cov_add_fun_left {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω)
    [IsFiniteMeasure P] {A B C : Ω → ℝ} (hA : MemLp A 2 P) (hB : MemLp B 2 P) (hC : MemLp C 2 P) :
    cov[fun y ↦ A y + B y, C; P] = cov[A, C; P] + cov[B, C; P] := covariance_add_left hA hB hC
private lemma cov_add_fun_right {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω)
    [IsFiniteMeasure P] {A B C : Ω → ℝ} (hA : MemLp A 2 P) (hB : MemLp B 2 P) (hC : MemLp C 2 P) :
    cov[A, fun y ↦ B y + C y; P] = cov[A, B; P] + cov[A, C; P] := covariance_add_right hA hB hC
private lemma var_ortho_add {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω)
    [IsFiniteMeasure P] {A B : Ω → ℝ} (hA : MemLp A 2 P) (hB : MemLp B 2 P)
    (hc : cov[A, B; P] = 0) : Var[fun y ↦ A y + B y; P] = Var[A; P] + Var[B; P] := by
  rw [variance_fun_add hA hB, hc, mul_zero, add_zero]

/-- Tower property for covariance: if `X_i` is `m_i`-measurable and `Z =ᵐ[P] P[X_j | m_i]`,
then `cov[X_i, X_j; P] = cov[X_i, Z; P]`. -/
theorem tower_covariance_condExp {Ω : Type*} {m_i mΩ : MeasurableSpace Ω} (hm : m_i ≤ mΩ)
    (P : Measure[mΩ] Ω) [IsProbabilityMeasure P] {X_i X_j Z : Ω → ℝ}
    (hXi_meas : StronglyMeasurable[m_i] X_i) (hXi : MemLp X_i 2 P) (hXj : MemLp X_j 2 P)
    (hZ_ce : Z =ᵐ[P] P[X_j | m_i]) : cov[X_i, X_j; P] = cov[X_i, Z; P] := by
  have hZ : MemLp Z 2 P := (memLp_two_condExp P hXj).ae_eq hZ_ce.symm
  rw [covariance_eq_sub hXi hXj, covariance_eq_sub hXi hZ,
    (integral_condExp hm).symm.trans (integral_congr_ae hZ_ce.symm)]
  congr 1; refine (integral_condExp hm).symm.trans <| (integral_congr_ae <|
    condExp_mul_of_stronglyMeasurable_left hXi_meas (hXi.integrable_mul hXj)
    (hXj.integrable one_le_two)).trans (integral_congr_ae (hZ_ce.mono fun y hy ↦ by simp [hy]))

/-- If `X_i` is `m_i`-measurable and `Z =ᵐ[P] P[X_j | m_i]`, then
`pearsonCorr X_i X_j P = pearsonCorr X_i Z P * pearsonCorr X_j Z P`. -/
theorem pearsonCorr_eq_mul_of_ae_eq_condExp {Ω : Type*} {m_i mΩ : MeasurableSpace Ω}
    (hm : m_i ≤ mΩ) (P : Measure[mΩ] Ω) [IsProbabilityMeasure P] {X_i X_j Z : Ω → ℝ}
    (hXi_meas : StronglyMeasurable[m_i] X_i) (hXi : MemLp X_i 2 P) (hXj : MemLp X_j 2 P)
    (hZ_ce : Z =ᵐ[P] P[X_j | m_i]) :
    pearsonCorr X_i X_j P = pearsonCorr X_i Z P * pearsonCorr X_j Z P := by
  have hZ : MemLp Z 2 P := (memLp_two_condExp P hXj).ae_eq hZ_ce.symm
  have hcov_ij := tower_covariance_condExp hm P hXi_meas hXi hXj hZ_ce
  have hcov_jZ := covariance_eq_variance_of_ae_eq_condExp hm P hXj hZ_ce
  by_cases hVi : √Var[X_i; P] = 0; · simp [pearsonCorr_def, hVi]
  by_cases hVj : √Var[X_j; P] = 0; · simp [pearsonCorr_def, hVj]
  by_cases hVZ : √Var[Z; P] = 0
  · have hle := (abs_covariance_le_sqrt_variance_mul hXi hZ).trans_eq (by rw [hVZ, mul_zero])
    simp [pearsonCorr_def, hcov_ij, hcov_jZ, abs_nonpos_iff.mp hle,
      (Real.sqrt_eq_zero (variance_nonneg Z P)).mp hVZ]
  · simp only [pearsonCorr_def, hcov_ij, hcov_jZ]
    nth_rw 2 [← Real.mul_self_sqrt (variance_nonneg Z P)]; field_simp

/-- Correlation between `X_i` and `Z = (a_{i,e}/a_{j,e}) X_i - (a_{i,j}/a_{j,e}) Y`. -/
theorem bermudanPair_corr_cond_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω)
    [IsProbabilityMeasure P] {X_i Y Z : Ω → ℝ} {a_ie a_ij a_je σ_Xi σ_Y σ_Z : ℝ}
    (hXi : MemLp X_i 2 P) (hY : MemLp Y 2 P) (hσ_Xi : Var[X_i; P] = σ_Xi ^ 2)
    (hσ_Y : Var[Y; P] = σ_Y ^ 2) (hσ_Z : Var[Z; P] = σ_Z ^ 2) (hσ_Xi_pos : 0 < σ_Xi)
    (hσ_Y_pos : 0 < σ_Y) (hσ_Z_pos : 0 < σ_Z)
    (hZ_lin : Z =ᵐ[P] fun y ↦ (a_ie / a_je) * X_i y - (a_ij / a_je) * Y y) : pearsonCorr X_i Z P =
      (a_ie / a_je) * (σ_Xi / σ_Z) - (a_ij / a_je) * (σ_Y / σ_Z) * pearsonCorr X_i Y P := by
  have hcov_XY : cov[X_i, Y; P] = pearsonCorr X_i Y P * (σ_Xi * σ_Y) := by
    rw [pearsonCorr_def, hσ_Xi, hσ_Y, Real.sqrt_sq hσ_Xi_pos.le, Real.sqrt_sq hσ_Y_pos.le]
    have := mul_ne_zero hσ_Xi_pos.ne' hσ_Y_pos.ne'; field_simp
  rw [pearsonCorr_def, covariance_ae_congr EventuallyEq.rfl hZ_lin,
    covariance_fun_sub_right hXi (hXi.const_mul _) (hY.const_mul _),
    covariance_const_mul_right, covariance_const_mul_right, covariance_self hXi.aemeasurable,
    hcov_XY, hσ_Xi, hσ_Z, Real.sqrt_sq hσ_Xi_pos.le, Real.sqrt_sq hσ_Z_pos.le]
  have := hσ_Xi_pos.ne'; have := hσ_Z_pos.ne'; field_simp

/-- Multi-exercise swap rate correlation identity (Section 4, Eq. (37), line 427). -/
theorem bermudanPair_corr_eq {Ω : Type*} {m_i mΩ : MeasurableSpace Ω} (hm : m_i ≤ mΩ)
    (P : Measure[mΩ] Ω) [IsProbabilityMeasure P] {X_i X_j Y Z : Ω → ℝ}
    {a_ie a_ij a_je σ_Xi σ_Y σ_Z : ℝ} (hXi_meas : StronglyMeasurable[m_i] X_i)
    (hXi : MemLp X_i 2 P) (hXj : MemLp X_j 2 P) (hY : MemLp Y 2 P)
    (hσ_Xi : Var[X_i; P] = σ_Xi ^ 2) (hσ_Y : Var[Y; P] = σ_Y ^ 2) (hσ_Z : Var[Z; P] = σ_Z ^ 2)
    (hσ_Xi_pos : 0 < σ_Xi) (hσ_Y_pos : 0 < σ_Y) (hσ_Z_pos : 0 < σ_Z)
    (hZ_lin : Z =ᵐ[P] fun y ↦ (a_ie / a_je) * X_i y - (a_ij / a_je) * Y y)
    (hZ_ce : Z =ᵐ[P] P[X_j | m_i]) : pearsonCorr X_i X_j P = ((a_ie / a_je) * (σ_Xi / σ_Z) -
      (a_ij / a_je) * (σ_Y / σ_Z) * pearsonCorr X_i Y P) * pearsonCorr X_j Z P := by
  rw [pearsonCorr_eq_mul_of_ae_eq_condExp hm P hXi_meas hXi hXj hZ_ce,
    bermudanPair_corr_cond_eq P hXi hY hσ_Xi hσ_Y hσ_Z hσ_Xi_pos hσ_Y_pos hσ_Z_pos hZ_lin]

/-- Brownian / orthogonal-increment correlation derivation (Section 4, lines 413–428). -/
theorem bermudan_brownian_corr_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω)
    [IsProbabilityMeasure P] {W_Xi W_Y W_Z W_Xj W_Xj_ij X_i Y Z X_j : Ω → ℝ}
    {μ_Xi μ_Y μ_Z μ_Xj T_i T_j tσ_Xi tσ_Y tσ_Z tσ_Xj ρ_XiY ρ_inner a_ie a_ij a_je : ℝ}
    (hTi : 0 < T_i) (hTij : T_i ≤ T_j) (htσ_Xi : 0 < tσ_Xi) (htσ_Y : 0 < tσ_Y) (htσ_Z : 0 < tσ_Z)
    (htσ_Xj : 0 < tσ_Xj) (hρ1 : |ρ_XiY| ≤ 1) (hρ2 : |ρ_inner| ≤ 1) (hWXi : MemLp W_Xi 2 P)
    (hWY : MemLp W_Y 2 P) (hWZ : MemLp W_Z 2 P) (hWXj : MemLp W_Xj 2 P)
    (hWXj_ij : MemLp W_Xj_ij 2 P) (hV_WXi : Var[W_Xi; P] = T_i) (hV_WY : Var[W_Y; P] = T_i)
    (hV_WZ : Var[W_Z; P] = T_i) (hV_WXj : Var[W_Xj; P] = T_i)
    (hV_WXj_ij : Var[W_Xj_ij; P] = T_j - T_i) (hc_XY : cov[W_Xi, W_Y; P] = 0)
    (hc_XXj : cov[W_Xi, W_Xj; P] = 0) (hc_XXjij : cov[W_Xi, W_Xj_ij; P] = 0)
    (hc_YXj : cov[W_Y, W_Xj; P] = 0) (hc_YXjij : cov[W_Y, W_Xj_ij; P] = 0)
    (hc_ZXj : cov[W_Z, W_Xj; P] = 0) (hc_ZXjij : cov[W_Z, W_Xj_ij; P] = 0)
    (hc_XjXjij : cov[W_Xj, W_Xj_ij; P] = 0)
    (hXi_eq : X_i =ᵐ[P] fun y ↦ μ_Xi + tσ_Xi * (√(1 - ρ_XiY ^ 2) * W_Xi y + ρ_XiY * W_Y y))
    (hY_eq : Y =ᵐ[P] fun y ↦ μ_Y + tσ_Y * W_Y y) (hZ_eq : Z =ᵐ[P] fun y ↦ μ_Z + tσ_Z * W_Z y)
    (hXj_eq : X_j =ᵐ[P] fun y ↦
      μ_Xj + tσ_Xj * (W_Xj_ij y + ρ_inner * W_Z y + √(1 - ρ_inner ^ 2) * W_Xj y))
    (hWZ_lin : (fun y ↦ tσ_Z * W_Z y) =ᵐ[P]
      fun y ↦ (a_ie / a_je) * (X_i y - μ_Xi) - (a_ij / a_je) * (Y y - μ_Y)) :
    let σ_Xi := tσ_Xi * √T_i; let σ_Y := tσ_Y * √T_i; let σ_Z := tσ_Z * √T_i
    pearsonCorr X_i Y P = ρ_XiY ∧ pearsonCorr X_j Z P = ρ_inner * √(T_i / T_j) ∧
      pearsonCorr X_i X_j P = ((a_ie / a_je) * (σ_Xi / σ_Z) -
        (a_ij / a_je) * (σ_Y / σ_Z) * ρ_XiY) * pearsonCorr X_j Z P := by
  intro σ_Xi σ_Y σ_Z; have hTj := hTi.trans_le hTij
  have hS1 : MemLp (fun y ↦ √(1 - ρ_XiY ^ 2) * W_Xi y + ρ_XiY * W_Y y) 2 P :=
    (hWXi.const_mul _).add (hWY.const_mul _)
  have hS2a : MemLp (fun y ↦ W_Xj_ij y + ρ_inner * W_Z y) 2 P := hWXj_ij.add (hWZ.const_mul _)
  have hS2 : MemLp (fun y ↦ (W_Xj_ij y + ρ_inner * W_Z y) + √(1 - ρ_inner ^ 2) * W_Xj y) 2 P :=
    hS2a.add (hWXj.const_mul _)
  have hXim := ((memLp_const μ_Xi).add (hS1.const_mul tσ_Xi)).ae_eq hXi_eq.symm
  have hYm := ((memLp_const μ_Y).add (hWY.const_mul tσ_Y)).ae_eq hY_eq.symm
  have hcov_Xi {U : Ω → ℝ} (hU : MemLp U 2 P) :
      cov[X_i, U; P] = tσ_Xi * (√(1 - ρ_XiY ^ 2) * cov[W_Xi, U; P] + ρ_XiY * cov[W_Y, U; P]) := by
    rw [covariance_ae_congr hXi_eq EventuallyEq.rfl, covariance_const_add_left
      ((hS1.const_mul _).integrable one_le_two), covariance_const_mul_left,
      cov_add_fun_left P (hWXi.const_mul _) (hWY.const_mul _) hU,
      covariance_const_mul_left, covariance_const_mul_left]
  have hcov_Xj {U : Ω → ℝ} (hU : MemLp U 2 P) : cov[U, X_j; P] = tσ_Xj *
      (cov[U, W_Xj_ij; P] + ρ_inner * cov[U, W_Z; P] + √(1 - ρ_inner ^ 2) * cov[U, W_Xj; P]) := by
    rw [covariance_ae_congr EventuallyEq.rfl hXj_eq, cov_const_add_mul_right P _ _ hS2,
      cov_add_fun_right P hU hS2a (hWXj.const_mul _), cov_add_fun_right P hU hWXj_ij
      (hWZ.const_mul _), covariance_const_mul_right, covariance_const_mul_right]
  have hV_Xi : Var[X_i; P] = σ_Xi ^ 2 := by
    rw [variance_congr hXi_eq, var_const_add_mul P _ _ hS1, var_ortho_add P (hWXi.const_mul _)
      (hWY.const_mul _) (by simp [covariance_const_mul_left, covariance_const_mul_right, hc_XY]),
      variance_const_mul, variance_const_mul, hV_WXi, hV_WY, mul_pow, Real.sq_sqrt hTi.le,
      Real.sq_sqrt (sub_nonneg.mpr (by nlinarith [abs_le.mp hρ1]))]; ring
  have hV_Y : Var[Y; P] = σ_Y ^ 2 := by
    rw [variance_congr hY_eq, var_const_add_mul P _ _ hWY, hV_WY, mul_pow, Real.sq_sqrt hTi.le]
  have hV_Z : Var[Z; P] = σ_Z ^ 2 := by
    rw [variance_congr hZ_eq, var_const_add_mul P _ _ hWZ, hV_WZ, mul_pow, Real.sq_sqrt hTi.le]
  have hV_Xj : Var[X_j; P] = (tσ_Xj * √T_j) ^ 2 := by
    rw [variance_congr hXj_eq, var_const_add_mul P _ _ hS2,
      var_ortho_add P hS2a (hWXj.const_mul _) (by
        rw [covariance_const_mul_right, cov_add_fun_left P hWXj_ij (hWZ.const_mul _) hWXj,
          covariance_const_mul_left, covariance_comm W_Xj_ij W_Xj, hc_XjXjij, hc_ZXj]; ring),
      var_ortho_add P hWXj_ij (hWZ.const_mul _) (by rw [covariance_const_mul_right,
        covariance_comm, hc_ZXjij, mul_zero]), variance_const_mul, variance_const_mul,
      hV_WXj_ij, hV_WZ, hV_WXj, Real.sq_sqrt (sub_nonneg.mpr (by nlinarith [abs_le.mp hρ2])),
      mul_pow, Real.sq_sqrt hTj.le]; ring
  have hsi := Real.sqrt_pos.mpr hTi; have hsj := Real.sqrt_pos.mpr hTj
  have hσ_Xi_pos := mul_pos htσ_Xi hsi
  have hcov_XY : cov[X_i, Y; P] = tσ_Xi * tσ_Y * ρ_XiY * T_i := by
    rw [covariance_ae_congr EventuallyEq.rfl hY_eq, cov_const_add_mul_right P _ _ hWY,
      hcov_Xi hWY, hc_XY, covariance_self hWY.aemeasurable, hV_WY]; ring
  have hcorr_XY : pearsonCorr X_i Y P = ρ_XiY := by
    rw [pearsonCorr_def, hcov_XY, hV_Xi, hV_Y, Real.sqrt_sq hσ_Xi_pos.le,
      Real.sqrt_sq (mul_pos htσ_Y hsi).le]; nth_rw 1 [← Real.mul_self_sqrt hTi.le]; field_simp
  have hcorr_jZ : pearsonCorr X_j Z P = ρ_inner * √(T_i / T_j) := by
    have hcov : cov[X_j, Z; P] = tσ_Xj * tσ_Z * ρ_inner * T_i := by
      rw [covariance_ae_congr .rfl hZ_eq, cov_const_add_mul_right P _ _ hWZ, covariance_comm,
        hcov_Xj hWZ, hc_ZXjij, covariance_self hWZ.aemeasurable, hc_ZXj, hV_WZ]; ring
    rw [pearsonCorr_def, hcov, hV_Xj, hV_Z, Real.sqrt_sq (mul_pos htσ_Xj hsj).le,
      Real.sqrt_sq (mul_pos htσ_Z hsi).le, Real.sqrt_div hTi.le]
    nth_rw 1 [← Real.mul_self_sqrt hTi.le]; field_simp
  refine ⟨hcorr_XY, hcorr_jZ, ?_⟩
  have hZ_sub : MemLp (fun y ↦ (a_ie / a_je) * X_i y - (a_ij / a_je) * Y y) 2 P :=
    (hXim.const_mul _).sub (hYm.const_mul _)
  have hcov_XZ : cov[X_i, Z; P] = (a_ie / a_je) * σ_Xi ^ 2 - (a_ij / a_je) * cov[X_i, Y; P] := by
    rw [covariance_ae_congr .rfl (hZ_eq.trans (hWZ_lin.mono fun y hy ↦ by linarith) :
        Z =ᵐ[P] fun y ↦ (μ_Z - ((a_ie / a_je) * μ_Xi - (a_ij / a_je) * μ_Y)) +
          ((a_ie / a_je) * X_i y - (a_ij / a_je) * Y y)),
      covariance_const_add_right (hZ_sub.integrable one_le_two), covariance_fun_sub_right hXim
      (hXim.const_mul _) (hYm.const_mul _), covariance_const_mul_right,
      covariance_const_mul_right, covariance_self hXim.aemeasurable, hV_Xi]
  have hcov_Xi_Xj : cov[X_i, X_j; P] = (tσ_Xj * ρ_inner / tσ_Z) * cov[X_i, Z; P] := by
    rw [hcov_Xj hXim, hcov_Xi hWXj_ij, hcov_Xi hWXj, hc_XXjij, hc_YXjij, hc_XXj, hc_YXj,
      (covariance_ae_congr EventuallyEq.rfl hZ_eq).trans (cov_const_add_mul_right P _ _ hWZ)]
    have := htσ_Z.ne'; field_simp; ring
  rw [pearsonCorr_def, hcov_Xi_Xj, hcov_XZ, hcov_XY, hV_Xi, hV_Xj, hcorr_jZ,
    Real.sqrt_sq hσ_Xi_pos.le, Real.sqrt_sq (mul_pos htσ_Xj hsj).le, Real.sqrt_div hTi.le]
  have := htσ_Z.ne'; have := htσ_Xj.ne'; have := hsi.ne'; have := hsj.ne'; have := hσ_Xi_pos.ne'
  dsimp only [σ_Xi, σ_Y, σ_Z]; field_simp; rw [Real.sq_sqrt hTi.le]; ring

/-! ### 3. Theorem 7 (Eqs. (38)–(40), lines 440–471) + Denominator Repair & Counterexample -/

private lemma finset_sup'_max_zero {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    s.sup' hs (fun j ↦ max (f j) 0) = max (s.sup' hs f) 0 :=
  have h {i} (hi : i ∈ s) := Finset.le_sup' (fun j ↦ max (f j) 0) hi
  le_antisymm (Finset.sup'_le _ _ fun _ hj ↦ max_le_max_right 0 (Finset.le_sup' f hj)) <|
    max_le (Finset.sup'_le _ _ fun _ hj ↦ (le_max_left _ _).trans (h hj))
      ((le_max_right _ _).trans (h hs.choose_spec))

/-- Positive-variance `pearsonCorr R P[R | m] P = 1` implies `Var[R; P] = Var[P[R | m]; P]`. -/
theorem variance_eq_condExp_of_pearsonCorr_eq_one {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) (P : Measure[mΩ] Ω) [IsProbabilityMeasure P] {R : Ω → ℝ}
    (hR : MemLp R 2 P) (hVR : 0 < Var[R; P]) (hVC : 0 < Var[P[R | m]; P])
    (hcorr : pearsonCorr R (P[R | m]) P = 1) : Var[R; P] = Var[P[R | m]; P] := by
  have h1 := (martingaleCorrelation_eq hm P hR EventuallyEq.rfl hVR hVC).1
  rw [← pearsonCorr_def, hcorr] at h1
  have hsq := congrArg (· ^ 2) ((div_eq_one_iff_eq (Real.sqrt_pos.mpr hVR).ne').mp h1.symm)
  simpa only [Real.sq_sqrt hVC.le, Real.sq_sqrt hVR.le] using hsq.symm

/-- **Theorem 7 (Eq. (38), line 444)**: under deterministic ratios and perfect forward
correlation (`Var[R j] = Var[P[R j | ℱ 0]]`), `bermudanBack` collapses a.e. to the sup. -/
theorem bermudanBack_eq_sup_of_perfectCorr {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure[mΩ] Ω) [IsProbabilityMeasure P] {n : ℕ} (ℱ : Fin (n + 1) → MeasurableSpace Ω)
    (hm : ∀ j, ℱ j ≤ mΩ) (hℱ_mono : Monotone ℱ) (a : Fin (n + 1) → ℝ)
    (ha_last : a (Fin.last n) ≠ 0) (ha_nonneg : ∀ j, 0 ≤ a j / a (Fin.last n))
    (ratio R : Fin (n + 1) → Ω → ℝ) (hratio_det : ∀ j, ratio j =ᵐ[P] fun _ ↦ a j / a (Fin.last n))
    (hR_L2 : ∀ j, MemLp (R j) 2 P) (hR_corr : ∀ j, Var[R j; P] = Var[P[R j | ℱ 0]; P]) (ω K : ℝ) :
    bermudanBack P ℱ ratio R ω K n =ᵐ[P] (fun y ↦ Finset.univ.sup' Finset.univ_nonempty
        fun j ↦ (a j / a (Fin.last n)) * swaptionPayoff ω K (R j y)) ∧
      bermudanBack P ℱ ratio R ω K n =ᵐ[P] fun y ↦ max (Finset.univ.sup' Finset.univ_nonempty
        fun j ↦ (a j / a (Fin.last n)) * (ω * (R j y - K))) 0 := by
  have hR_all_ae : ∀ᵐ y ∂P, ∀ j : Fin (n + 1), R j y = P[R j | ℱ 0] y := ae_all_iff.mpr fun j ↦
    ae_eq_of_variance_eq_condExp (hm 0) P (hR_L2 j) EventuallyEq.rfl (hR_corr j)
  let F : ℕ → Finset (Fin (n + 1)) := fun m ↦ Finset.univ.filter fun j ↦ n - m ≤ j.val
  have hF_ne (m : ℕ) : (F m).Nonempty := ⟨Fin.last n, by simp [F]⟩
  let S : ℕ → Ω → ℝ := fun k y ↦ (F k).sup' (hF_ne k) fun j ↦
    (a j / a (Fin.last n)) * swaptionPayoff ω K (R j y)
  have h_ind : ∀ k ≤ n, bermudanBack P ℱ ratio R ω K k =ᵐ[P] S k := fun k hk ↦ by
    induction k with
    | zero =>
      have hF0 : F 0 = {Fin.last n} := by ext j; simp [F, Fin.ext_iff]; omega
      exact ae_of_all P fun y ↦ by dsimp only [S]; rw [bermudanBack_zero, Finset.sup'_congr
        (hF_ne 0) hF0 fun _ _ ↦ rfl, Finset.sup'_singleton, div_self ha_last, one_mul]
    | succ k ih =>
      set idx := bermudanBackIdx n (k + 1)
      let S' : Ω → ℝ := (F k).sup' (hF_ne k) fun j y ↦
        (a j / a (Fin.last n)) * swaptionPayoff ω K (P[R j | ℱ 0] y)
      have hS'_eq : S k =ᵐ[P] S' := hR_all_ae.mono fun y hy ↦ by
        simpa [S, S'] using Finset.sup'_congr (hF_ne k) rfl fun j _ ↦ by rw [hy j]
      have h_ce : P[bermudanBack P ℱ ratio R ω K k | ℱ idx] =ᵐ[P] S k := by
        have hsm : StronglyMeasurable[ℱ idx] S' := Finset.sup'_induction
          (p := fun f : Ω → ℝ ↦ StronglyMeasurable[ℱ idx] f) (hF_ne k) _
          (fun _ hf _ hg ↦ stronglyMeasurable_sup hf hg) fun j _ ↦
          ((measurable_payoff ((stronglyMeasurable_condExp (m := ℱ 0)).mono
            (hℱ_mono (Fin.zero_le idx))).measurable ω K).const_mul _).stronglyMeasurable
        have hint : Integrable S' P := Finset.sup'_induction (p := fun f : Ω → ℝ ↦ Integrable f P)
          (hF_ne k) _ (fun _ hf _ hg ↦ hf.sup hg) fun j _ ↦ by
            simp_rw [swaptionPayoff_def]; exact (((integrable_condExp.sub
              (integrable_const K)).const_mul ω).sup (integrable_zero _ _ P)).const_mul _
        refine (condExp_congr_ae (m := ℱ idx) ((ih (by omega)).trans hS'_eq)).trans ?_
        rw [condExp_of_stronglyMeasurable (hm idx) hsm hint]; exact hS'_eq.symm
      have hfilt : F (k + 1) = insert idx (F k) := by
        ext j; simp [F, Fin.ext_iff, idx, hk]; omega
      filter_upwards [hratio_det idx, h_ce] with y hrat hce_y
      rw [bermudanBack_succ_of_le P hk]
      change max (ratio idx y * swaptionPayoff ω K (R idx y)) _ = S (k + 1) y
      rw [hrat, hce_y]; dsimp only [S]; rw [Finset.sup'_congr (hF_ne (k + 1)) hfilt fun _ _ ↦ rfl]
      rw [Finset.sup'_insert]
  have h1 := (h_ind n le_rfl).trans (EventuallyEq.of_eq (funext fun y ↦ Finset.sup'_congr
    (hF_ne n) (by ext j; simp [F] : F n = Finset.univ) fun _ _ ↦ rfl))
  refine ⟨h1, h1.mono fun y hy ↦ ?_⟩; dsimp only; rw [hy, ← finset_sup'_max_zero]
  exact Finset.sup'_congr _ rfl fun j _ ↦ by
    rw [swaptionPayoff_apply, mul_max_of_nonneg _ _ (ha_nonneg j), mul_zero]

/-- Fair-value corollary of Theorem 7 (Eq. (38), line 444): conditioning `bermudanBack` on `m_t`. -/
theorem bermudanFairValue_eq_sup_of_perfectCorr {Ω : Type*} {m_t mΩ : MeasurableSpace Ω}
    (P : Measure[mΩ] Ω) [IsProbabilityMeasure P] {n : ℕ} (a_n : ℝ)
    (ℱ : Fin (n + 1) → MeasurableSpace Ω) (hm : ∀ j, ℱ j ≤ mΩ) (hℱ_mono : Monotone ℱ)
    (a : Fin (n + 1) → ℝ) (ha_last : a (Fin.last n) ≠ 0)
    (ha_nonneg : ∀ j, 0 ≤ a j / a (Fin.last n)) (ratio R : Fin (n + 1) → Ω → ℝ)
    (hratio_det : ∀ j, ratio j =ᵐ[P] fun _ ↦ a j / a (Fin.last n)) (hR_L2 : ∀ j, MemLp (R j) 2 P)
    (hR_corr : ∀ j, Var[R j; P] = Var[P[R j | ℱ 0]; P]) (ω K : ℝ) :
    bermudanFairValue (m_t := m_t) P a_n ℱ ratio R ω K =ᵐ[P] (fun y ↦ a_n * P[fun z ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦
          (a j / a (Fin.last n)) * swaptionPayoff ω K (R j z) | m_t] y) ∧
      bermudanFairValue (m_t := m_t) P a_n ℱ ratio R ω K =ᵐ[P] fun y ↦ a_n * P[fun z ↦ max
        (Finset.univ.sup' Finset.univ_nonempty fun j ↦
          (a j / a (Fin.last n)) * (ω * (R j z - K))) 0 | m_t] y := by
  obtain ⟨h1, h2⟩ := bermudanBack_eq_sup_of_perfectCorr P ℱ hm hℱ_mono a ha_last ha_nonneg ratio R
    hratio_det hR_L2 hR_corr ω K
  exact ⟨(condExp_congr_ae (m := m_t) h1).mono fun y hy ↦ by simp [hy],
    (condExp_congr_ae (m := m_t) h2).mono fun y hy ↦ by simp [hy]⟩

/-- **Repaired Theorem 7 correlation formula (Eqs. (39)–(40), lines 457, 466–470)**. -/
theorem bermudan_perfectCorr_corr_eq {Ω : Type*} {m_i mΩ : MeasurableSpace Ω} (hm : m_i ≤ mΩ)
    (P : Measure[mΩ] Ω) [IsProbabilityMeasure P] {X_i X_j Y Z : Ω → ℝ}
    {a_ie a_ij a_je σ_Xi σ_Y σ_Xj : ℝ} (hXi_meas : StronglyMeasurable[m_i] X_i)
    (hXi : MemLp X_i 2 P) (hXj : MemLp X_j 2 P) (hY : MemLp Y 2 P)
    (hσ_Xi : Var[X_i; P] = σ_Xi ^ 2) (hσ_Y : Var[Y; P] = σ_Y ^ 2)
    (hσ_Xj : Var[X_j; P] = σ_Xj ^ 2) (hσ_Xi_pos : 0 < σ_Xi) (hσ_Y_pos : 0 < σ_Y)
    (hσ_Xj_pos : 0 < σ_Xj) (ha_ie : a_ie ≠ 0) (ha_ij : a_ij ≠ 0) (ha_je : a_je ≠ 0)
    (hZ_lin : Z =ᵐ[P] fun y ↦ (a_ie / a_je) * X_i y - (a_ij / a_je) * Y y)
    (hZ_ce : Z =ᵐ[P] P[X_j | m_i]) (hcorr_jZ : pearsonCorr X_j Z P = 1) :
    pearsonCorr X_i X_j P = (a_ie ^ 2 * σ_Xi ^ 2 + a_je ^ 2 * σ_Xj ^ 2 - a_ij ^ 2 * σ_Y ^ 2) /
        (2 * a_ie * a_je * σ_Xi * σ_Xj) := by
  have hZ_var_eq : Var[Z; P] = σ_Xj ^ 2 := by
    by_cases hVZ : 0 < Var[Z; P]
    · exact (variance_congr hZ_ce).trans ((variance_eq_condExp_of_pearsonCorr_eq_one hm P hXj
        (by rw [hσ_Xj]; positivity) (variance_congr hZ_ce ▸ hVZ)
        (by rwa [pearsonCorr_congr EventuallyEq.rfl hZ_ce] at hcorr_jZ)).symm.trans hσ_Xj)
    · simp [pearsonCorr_def, le_antisymm (not_lt.mp hVZ) (variance_nonneg Z P)] at hcorr_jZ
  have hvar : σ_Xj ^ 2 = (a_ie / a_je) ^ 2 * σ_Xi ^ 2 - 2 * (a_ie / a_je) * (a_ij / a_je) *
      pearsonCorr X_i Y P * σ_Xi * σ_Y + (a_ij / a_je) ^ 2 * σ_Y ^ 2 := by
    rw [← hZ_var_eq, variance_congr hZ_lin, variance_sub_linear_eq P hXi hY,
      hσ_Xi, hσ_Y, Real.sqrt_sq hσ_Xi_pos.le, Real.sqrt_sq hσ_Y_pos.le]
  rw [bermudanPair_corr_eq hm P hXi_meas hXi hXj hY hσ_Xi hσ_Y hZ_var_eq hσ_Xi_pos hσ_Y_pos
      hσ_Xj_pos hZ_lin hZ_ce, hcorr_jZ, mul_one, (midcurve_zero_residual_vol_corr_iff
      (σ_x := σ_Xj) ha_je ha_ie ha_ij hσ_Xi_pos.ne' hσ_Y_pos.ne' hvar).mp rfl]
  have := hσ_Xi_pos.ne'; have := hσ_Y_pos.ne'; have := hσ_Xj_pos.ne'; field_simp; ring

private noncomputable abbrev stdNormalProd : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (gaussianReal 0 1)
private lemma memLp_fst_stdNormalProd : MemLp (fun p : ℝ × ℝ ↦ p.1) 2 stdNormalProd :=
  (memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_fst
private lemma memLp_snd_stdNormalProd : MemLp (fun p : ℝ × ℝ ↦ p.2) 2 stdNormalProd :=
  (memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_snd
private lemma var_fst_stdNormalProd : Var[fun p : ℝ × ℝ ↦ p.1; stdNormalProd] = 1 := by
  simpa [measurePreserving_fst.map_eq] using (variance_map (X := id) (Y := Prod.fst)
    (μ := stdNormalProd) aemeasurable_id measurable_fst.aemeasurable).symm
private lemma var_snd_stdNormalProd : Var[fun p : ℝ × ℝ ↦ p.2; stdNormalProd] = 1 := by
  simpa [measurePreserving_snd.map_eq] using (variance_map (X := id) (Y := Prod.snd)
    (μ := stdNormalProd) aemeasurable_id measurable_snd.aemeasurable).symm
private lemma cov_fst_snd_stdNormalProd :
    cov[fun p : ℝ × ℝ ↦ p.1, fun p : ℝ × ℝ ↦ p.2; stdNormalProd] = 0 := by
  rw [covariance_eq_sub memLp_fst_stdNormalProd memLp_snd_stdNormalProd]; simp only [Pi.mul_apply]
  rw [integral_prod_mul (fun u : ℝ ↦ u) (fun v : ℝ ↦ v),
    integral_prod _ (memLp_snd_stdNormalProd.integrable one_le_two)]; simp

/-- **Counterexample to the literal denominator formula (Theorem 7, Eqs. (39)–(40),
lines 457, 470)**: on a product of two standard Gaussians, all hypotheses hold with
`pearsonCorr X_i X_j P = 12/13`, while the printed formula exceeds `1`. -/
theorem bermudan_perfectCorr_literal_denom_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure[mΩ] Ω) (_ : IsProbabilityMeasure P)
      (m_i : MeasurableSpace Ω) (_ : m_i ≤ mΩ) (X_i X_j Y Z : Ω → ℝ) (a_ie a_ij a_je
        σ_Xi σ_Y σ_Xj : ℝ), a_ie = a_ij + a_je ∧ 0 < a_ie ∧ 0 < a_ij ∧ 0 < a_je ∧
      0 < σ_Xi ∧ 0 < σ_Y ∧ 0 < σ_Xj ∧ StronglyMeasurable[m_i] X_i ∧ MemLp X_i 2 P ∧
      MemLp X_j 2 P ∧ MemLp Y 2 P ∧ Var[X_i; P] = σ_Xi ^ 2 ∧ Var[Y; P] = σ_Y ^ 2 ∧
      Var[X_j; P] = σ_Xj ^ 2 ∧ (Z =ᵐ[P] fun y ↦ (a_ie / a_je) * X_i y - (a_ij / a_je) * Y y) ∧
      (Z =ᵐ[P] P[X_j | m_i]) ∧ pearsonCorr X_j Z P = 1 ∧ pearsonCorr X_i X_j P = 12 / 13 ∧
      1 < (a_ie ^ 2 * σ_Xi ^ 2 + a_je ^ 2 * σ_Xj ^ 2 - a_ij ^ 2 * σ_Y ^ 2) /
          (2 * a_ie * a_ij * σ_Xj * σ_Y) ∧
      pearsonCorr X_i X_j P ≠ (a_ie ^ 2 * σ_Xi ^ 2 + a_je ^ 2 * σ_Xj ^ 2 - a_ij ^ 2 * σ_Y ^ 2) /
          (2 * a_ie * a_ij * σ_Xj * σ_Y) := by
  let P := stdNormalProd; let X_i : ℝ × ℝ → ℝ := fun p ↦ 48 * p.1
  let Y : ℝ × ℝ → ℝ := fun p ↦ 100 * p.2; let Z : ℝ × ℝ → ℝ := fun p ↦ 60 * p.1 - 25 * p.2
  have hXi : MemLp X_i 2 P := memLp_fst_stdNormalProd.const_mul 48
  have hZ : MemLp Z 2 P :=
    (memLp_fst_stdNormalProd.const_mul 60).sub (memLp_snd_stdNormalProd.const_mul 25)
  have hVXi : Var[X_i; P] = 48 ^ 2 := by rw [variance_const_mul, var_fst_stdNormalProd, mul_one]
  have hVY : Var[Y; P] = 100 ^ 2 := by rw [variance_const_mul, var_snd_stdNormalProd, mul_one]
  have hVZ : Var[Z; P] = 65 ^ 2 := by
    rw [variance_fun_sub (memLp_fst_stdNormalProd.const_mul 60)
      (memLp_snd_stdNormalProd.const_mul 25), variance_const_mul, variance_const_mul,
      covariance_const_mul_left, covariance_const_mul_right, var_fst_stdNormalProd,
      var_snd_stdNormalProd, cov_fst_snd_stdNormalProd]; norm_num
  have hcorr_val : pearsonCorr X_i Z P = 12 / 13 := by
    rw [pearsonCorr_def, hVXi, hVZ, Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num),
      covariance_fun_sub_right hXi (memLp_fst_stdNormalProd.const_mul 60)
      (memLp_snd_stdNormalProd.const_mul 25), covariance_const_mul_right,
      covariance_const_mul_right]; dsimp only [X_i]
    rw [covariance_const_mul_left, covariance_self memLp_fst_stdNormalProd.aemeasurable,
      var_fst_stdNormalProd, covariance_const_mul_left, cov_fst_snd_stdNormalProd]; norm_num
  refine ⟨ℝ × ℝ, inferInstance, P, inferInstance, inferInstance, le_rfl, X_i, Z, Y, Z, 5, 1, 4,
    48, 100, 65, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by fun_prop, hXi, hZ, memLp_snd_stdNormalProd.const_mul 100, hVXi, hVY, hVZ,
    EventuallyEq.of_eq (funext fun p ↦ by dsimp [X_i, Y, Z]; ring),
    (condExp_of_stronglyMeasurable le_rfl (by fun_prop) (hZ.integrable
      one_le_two)).symm.eventuallyEq, pearsonCorr_self hZ (by rw [hVZ]; norm_num), hcorr_val,
    by norm_num, by rw [hcorr_val]; norm_num⟩

/-! ### 4. Theorem 8 (Eqs. (41)–(45), lines 477–511), Stochastic Ratios & Non-Vacuity -/

private lemma setIntegral_numeraireMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} {L f : Ω → ℝ} (hL_nonneg : ∀ y, 0 ≤ L y) (hL_meas : Measurable[mΩ] L)
    {s : Set Ω} (hs : MeasurableSet[mΩ] s) :
    ∫ y in s, f y ∂(numeraireMeasure P L) = ∫ y in s, (L * f) y ∂P := by
  rw [numeraireMeasure_def, setIntegral_withDensity_eq_setIntegral_toReal_smul
    (f := fun y ↦ ENNReal.ofReal (L y)) (ENNReal.measurable_ofReal.comp hL_meas)
    (ae_restrict_of_ae (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)) f hs]
  exact setIntegral_congr_fun hs fun y _ ↦ by simp [ENNReal.toReal_ofReal (hL_nonneg y)]

/-- **General Bayes tower rollback for Theorem 8 (Eqs. (41)–(45), lines 478–511)**. -/
theorem bermudan_hagan_rollback_bayes {Ω : Type*} {m_x m_mid m_prev m_curr mΩ : MeasurableSpace Ω}
    (hm_x : m_x ≤ m_mid) (hm_mid : m_mid ≤ m_prev) (hm_prev_curr : m_prev ≤ m_curr)
    (hm_curr : m_curr ≤ mΩ) (P_curr P_prev : Measure[mΩ] Ω) [IsProbabilityMeasure P_curr]
    {N₀ N₁ N_curr B_prev B_curr x_prev x_curr x_tilde : Ω → ℝ} {f_curr : ℝ → ℝ} {n₀ n₁ ω K : ℝ}
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (hN₀_meas : Measurable[m_prev] N₀)
    (hN₁_meas : Measurable[m_prev] N₁) (hN₀_pos : ∀ y, 0 < N₀ y) (hN₁_pos : ∀ y, 0 < N₁ y)
    (hP_prev : P_prev = numeraireMeasure P_curr (fun y ↦ (N₀ y / n₀) / (N₁ y / n₁)))
    (hL_int : Integrable (fun y ↦ (N₀ y / n₀) / (N₁ y / n₁)) P_curr)
    (hB_int : Integrable (fun y ↦ B_prev y / N₁ y) P_curr)
    (hf_curr : P_curr[fun w ↦ B_curr w / N_curr w | m_curr] =ᵐ[P_curr] fun w ↦ f_curr (x_curr w))
    (hB_prev : B_prev =ᵐ[P_curr] fun y ↦ max (N₀ y * swaptionPayoff ω K (x_prev y))
      (N₁ y * P_curr[fun w ↦ B_curr w / N_curr w | m_prev] y)) :
    let L : Ω → ℝ := fun y ↦ (N₀ y / n₀) / (N₁ y / n₁)
    let z : Ω → ℝ := fun y ↦ x_curr y - x_tilde y
    let B_prev_val : Ω → ℝ := fun y ↦ max ((N₀ y / N₁ y) * swaptionPayoff ω K (x_prev y))
      (P_curr[fun w ↦ f_curr (z w + x_tilde w) | m_prev] y)
    (fun y ↦ P_curr[L | m_x] y * P_prev[fun w ↦ B_prev w / N₀ w | m_x] y) =ᵐ[P_curr]
      (n₁ / n₀) • P_curr[P_curr[B_prev_val | m_mid] | m_x] := by
  intro L z B_prev_val
  have hm_prev := hm_prev_curr.trans hm_curr; have hm_x_curr := hm_x.trans (hm_mid.trans hm_prev)
  have hL_nonneg (y) : 0 ≤ L y := by have := hN₀_pos y; have := hN₁_pos y; positivity
  have hL_meas : Measurable[mΩ] L :=
    ((hN₀_meas.div_const n₀).div (hN₁_meas.div_const n₁)).mono hm_prev le_rfl
  have hP_prev_fin : IsFiniteMeasure P_prev := ⟨by simp [hP_prev, numeraireMeasure_def,
    withDensity_apply, ← ofReal_integral_eq_lintegral_ofReal hL_int (ae_of_all _ hL_nonneg)]⟩
  have hpoint (y : Ω) : L y * (B_prev y / N₀ y) = (n₁ / n₀) * (B_prev y / N₁ y) := by
    dsimp [L]; field_simp [(hN₀_pos y).ne', (hN₁_pos y).ne', hn₀.ne', hn₁.ne']
  have hint_withD (f : Ω → ℝ) : Integrable f P_prev ↔ Integrable (fun y ↦ L y * f y) P_curr := by
    rw [hP_prev, numeraireMeasure_def, integrable_withDensity_iff (f := (ENNReal.ofReal <| L ·))
      (ENNReal.measurable_ofReal.comp hL_meas) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integrable_congr (ae_of_all _ fun y ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hL_nonneg y), mul_comm])
  have hB0_int : Integrable (fun y ↦ B_prev y / N₀ y) P_prev := (hint_withD _).mpr <|
    (hB_int.const_mul (n₁ / n₀)).congr (ae_of_all _ fun y ↦ (hpoint y).symm)
  let g := P_prev[fun w ↦ B_prev w / N₀ w | m_x]
  have hLg_int : Integrable (L * g) P_curr := (hint_withD _).mp integrable_condExp
  have h_lhs : (fun y ↦ P_curr[L | m_x] y * g y) =ᵐ[P_curr]
      P_curr[fun y ↦ (n₁ / n₀) * (B_prev y / N₁ y) | m_x] := by
    refine (condExp_mul_of_stronglyMeasurable_right (stronglyMeasurable_condExp (μ := P_prev))
      hLg_int hL_int).symm.trans (ae_eq_condExp_of_forall_setIntegral_eq hm_x_curr
      (hB_int.const_mul (n₁ / n₀)) (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun s hs _ ↦ ?_)
      stronglyMeasurable_condExp.aestronglyMeasurable)
    have hsi {φ} := setIntegral_numeraireMeasure (P := P_curr) (f := φ) hL_nonneg hL_meas
      (hm_x_curr s hs)
    rw [setIntegral_condExp hm_x_curr hLg_int hs, ← hsi, ← hP_prev,
      setIntegral_condExp hm_x_curr hB0_int hs, hP_prev, hsi]
    exact setIntegral_congr_fun (hm_x_curr s hs) fun y _ ↦ hpoint y
  have hcont_ce : P_curr[fun w ↦ B_curr w / N_curr w | m_prev] =ᵐ[P_curr]
      P_curr[fun w ↦ f_curr (z w + x_tilde w) | m_prev] :=
    (condExp_condExp_of_le hm_prev_curr hm_curr).symm.trans
      (condExp_congr_ae (hf_curr.mono fun w hw ↦ by dsimp only [z]; rw [hw, sub_add_cancel]))
  have hB_eq : (fun y ↦ (n₁ / n₀) * (B_prev y / N₁ y)) =ᵐ[P_curr] (n₁ / n₀) • B_prev_val := by
    filter_upwards [hB_prev, hcont_ce] with y hy hce_y
    simp only [Pi.smul_apply, smul_eq_mul, B_prev_val]; congr 1
    rw [hy, hce_y, div_eq_mul_inv, max_mul_of_nonneg _ _ (inv_nonneg.mpr (hN₁_pos y).le)]
    simp only [← div_eq_mul_inv, mul_div_right_comm, mul_div_cancel_left₀ _ (hN₁_pos y).ne']
  refine h_lhs.trans ((condExp_congr_ae hB_eq).trans ((condExp_smul _ B_prev_val m_x).trans ?_))
  exact (condExp_condExp_of_le (f := B_prev_val) (μ := P_curr)
    hm_x (hm_mid.trans hm_prev)).symm.mono fun _ hy ↦ by simp [hy]

/-- Literal Theorem 8 rollback (Eq. (42), line 486) when `P_curr[L | m_x] =ᵐ[P_curr] 1`. -/
theorem bermudan_hagan_rollback_of_condMean_one {Ω : Type*} {m_x m_mid m_prev m_curr mΩ :
    MeasurableSpace Ω} (hm_x : m_x ≤ m_mid) (hm_mid : m_mid ≤ m_prev)
    (hm_prev_curr : m_prev ≤ m_curr) (hm_curr : m_curr ≤ mΩ) (P_curr P_prev : Measure[mΩ] Ω)
    [IsProbabilityMeasure P_curr] {N₀ N₁ N_curr B_prev B_curr x_prev x_curr x_tilde : Ω → ℝ}
    {f_curr : ℝ → ℝ} {n₀ n₁ ω K : ℝ} (hn₀ : 0 < n₀) (hn₁ : 0 < n₁)
    (hN₀_meas : Measurable[m_prev] N₀) (hN₁_meas : Measurable[m_prev] N₁)
    (hN₀_pos : ∀ y, 0 < N₀ y) (hN₁_pos : ∀ y, 0 < N₁ y)
    (hP_prev : P_prev = numeraireMeasure P_curr (fun y ↦ (N₀ y / n₀) / (N₁ y / n₁)))
    (hL_int : Integrable (fun y ↦ (N₀ y / n₀) / (N₁ y / n₁)) P_curr)
    (hB_int : Integrable (fun y ↦ B_prev y / N₁ y) P_curr)
    (hf_curr : P_curr[fun w ↦ B_curr w / N_curr w | m_curr] =ᵐ[P_curr] fun w ↦ f_curr (x_curr w))
    (hB_prev : B_prev =ᵐ[P_curr] fun y ↦ max (N₀ y * swaptionPayoff ω K (x_prev y))
      (N₁ y * P_curr[fun w ↦ B_curr w / N_curr w | m_prev] y))
    (hL_one : P_curr[fun y ↦ (N₀ y / n₀) / (N₁ y / n₁) | m_x] =ᵐ[P_curr] 1) :
    let z : Ω → ℝ := fun y ↦ x_curr y - x_tilde y
    let B_prev_val : Ω → ℝ := fun y ↦ max ((N₀ y / N₁ y) * swaptionPayoff ω K (x_prev y))
      (P_curr[fun w ↦ f_curr (z w + x_tilde w) | m_prev] y)
    P_prev[fun w ↦ B_prev w / N₀ w | m_x] =ᵐ[P_curr]
      (n₁ / n₀) • P_curr[P_curr[B_prev_val | m_mid] | m_x] := by
  filter_upwards [bermudan_hagan_rollback_bayes (x_tilde := x_tilde) hm_x hm_mid hm_prev_curr
    hm_curr P_curr P_prev hn₀ hn₁ hN₀_meas hN₁_meas hN₀_pos hN₁_pos hP_prev hL_int hB_int hf_curr
    hB_prev, hL_one] with y hy hLy; simp only [Pi.one_apply] at hLy; rwa [hLy, one_mul] at hy

/-- At `m_x = ⊥`, if `P_prev` is a probability measure then `P_curr[L | ⊥] =ᵐ 1`, so literal
Eq. (42) (line 486) holds even for stochastic annuity ratios. -/
theorem bermudan_hagan_rollback_of_bot {Ω : Type*} {m_mid m_prev m_curr mΩ : MeasurableSpace Ω}
    (hm_mid : m_mid ≤ m_prev) (hm_prev_curr : m_prev ≤ m_curr) (hm_curr : m_curr ≤ mΩ)
    (P_curr P_prev : Measure[mΩ] Ω) [IsProbabilityMeasure P_curr] [IsProbabilityMeasure P_prev]
    {N₀ N₁ N_curr B_prev B_curr x_prev x_curr x_tilde : Ω → ℝ} {f_curr : ℝ → ℝ} {n₀ n₁ ω K : ℝ}
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (hN₀_meas : Measurable[m_prev] N₀)
    (hN₁_meas : Measurable[m_prev] N₁) (hN₀_pos : ∀ y, 0 < N₀ y) (hN₁_pos : ∀ y, 0 < N₁ y)
    (hP_prev : P_prev = numeraireMeasure P_curr (fun y ↦ (N₀ y / n₀) / (N₁ y / n₁)))
    (hL_int : Integrable (fun y ↦ (N₀ y / n₀) / (N₁ y / n₁)) P_curr)
    (hB_int : Integrable (fun y ↦ B_prev y / N₁ y) P_curr)
    (hf_curr : P_curr[fun w ↦ B_curr w / N_curr w | m_curr] =ᵐ[P_curr] fun w ↦ f_curr (x_curr w))
    (hB_prev : B_prev =ᵐ[P_curr] fun y ↦ max (N₀ y * swaptionPayoff ω K (x_prev y))
      (N₁ y * P_curr[fun w ↦ B_curr w / N_curr w | m_prev] y)) :
    let z : Ω → ℝ := fun y ↦ x_curr y - x_tilde y
    let B_prev_val : Ω → ℝ := fun y ↦ max ((N₀ y / N₁ y) * swaptionPayoff ω K (x_prev y))
      (P_curr[fun w ↦ f_curr (z w + x_tilde w) | m_prev] y)
    P_prev[fun w ↦ B_prev w / N₀ w | ⊥] =ᵐ[P_curr]
      (n₁ / n₀) • P_curr[P_curr[B_prev_val | m_mid] | ⊥] := by
  have hL_nonneg (y : Ω) : 0 ≤ (N₀ y / n₀) / (N₁ y / n₁) :=
    div_nonneg (div_nonneg (hN₀_pos y).le hn₀.le) (div_nonneg (hN₁_pos y).le hn₁.le)
  have hL_bot : P_curr[fun y ↦ (N₀ y / n₀) / (N₁ y / n₁) | ⊥] =ᵐ[P_curr] 1 := .of_eq <| by
    rw [condExp_bot' (μ := P_curr), probReal_univ, inv_one, one_smul]; ext _
    simpa [hP_prev, numeraireMeasure_def, withDensity_apply,
      ← ofReal_integral_eq_lintegral_ofReal hL_int (ae_of_all _ hL_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg hL_nonneg)] using
      congrArg ENNReal.toReal (measure_univ (μ := P_prev))
  exact bermudan_hagan_rollback_of_condMean_one bot_le hm_mid hm_prev_curr hm_curr P_curr P_prev
    hn₀ hn₁ hN₀_meas hN₁_meas hN₀_pos hN₁_pos hP_prev hL_int hB_int hf_curr hB_prev hL_bot

/-- Lattice-step expectation (Section 4, line 524): when `z` is independent of `m_prev` under
`P_curr`, conditioning `f_curr (z + x_tilde)` on `m_prev` integrates out `z`. -/
theorem bermudan_hagan_lattice_step {Ω : Type*} {m_prev mΩ : MeasurableSpace Ω}
    (hm_prev : m_prev ≤ mΩ) (P_curr : Measure[mΩ] Ω) [IsProbabilityMeasure P_curr]
    {z x_tilde : Ω → ℝ} {f_curr : ℝ → ℝ} (hx_tilde : Measurable[m_prev] x_tilde)
    (hz : Measurable[mΩ] z) (hf : StronglyMeasurable f_curr)
    (hindep : Indep (MeasurableSpace.comap z Real.measurableSpace) m_prev P_curr)
    (hint : Integrable (fun w ↦ f_curr (z w + x_tilde w)) P_curr) :
    P_curr[fun w ↦ f_curr (z w + x_tilde w) | m_prev] =ᵐ[P_curr]
      fun y ↦ ∫ r, f_curr (x_tilde y + r) ∂(P_curr.map z) := by
  have hrew : (fun w ↦ f_curr (z w + x_tilde w)) = fun w ↦
      (fun p : ℝ × ℝ ↦ f_curr (p.1 + p.2)) (x_tilde w, z w) := funext fun _ ↦ by simp [add_comm]
  rw [hrew]; exact TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep hm_prev
    hx_tilde hz hindep (hf.comp_measurable (measurable_fst.add measurable_snd)) (hrew ▸ hint)

/-- **Counterexample for stochastic annuity ratios (Theorem 8, Eqs. (42), (44), lines 486, 500)**:
on `fairBoolMeasure`, omitting `P_curr[L | m_x]` breaks Eq. (42) when `L` varies with `x_prev`. -/
theorem bermudan_hagan_rollback_stochastic_ratio_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P_curr P_prev : Measure[mΩ] Ω)
      (_ : IsProbabilityMeasure P_curr) (_ : IsProbabilityMeasure P_prev)
      (m_x m_mid m_prev m_curr : MeasurableSpace Ω) (_ : m_x ≤ m_mid) (_ : m_mid ≤ m_prev)
      (_ : m_prev ≤ m_curr) (_ : m_curr ≤ mΩ) (N₀ N₁ N_curr B_prev B_curr x_prev x_curr x_tilde :
        Ω → ℝ) (f_curr : ℝ → ℝ) (n₀ n₁ ω K : ℝ), 0 < n₀ ∧ 0 < n₁ ∧ Measurable[m_prev] N₀ ∧
      Measurable[m_prev] N₁ ∧ (∀ y, 0 < N₀ y) ∧ (∀ y, 0 < N₁ y) ∧ Measurable[m_x] x_prev ∧
      Measurable[m_prev] x_tilde ∧
      P_prev = @numeraireMeasure Ω mΩ P_curr (fun y ↦ (N₀ y / n₀) / (N₁ y / n₁)) ∧
      Integrable (fun y ↦ (N₀ y / n₀) / (N₁ y / n₁)) P_curr ∧
      Integrable (fun y ↦ B_prev y / N₁ y) P_curr ∧
      (∫ y, N₀ y ∂P_curr = n₀) ∧ (∫ y, N₁ y ∂P_curr = n₁) ∧
      (x_tilde =ᵐ[P_curr] P_curr[x_curr | m_prev]) ∧
      (P_curr[fun w ↦ B_curr w / N_curr w | m_curr] =ᵐ[P_curr] fun w ↦ f_curr (x_curr w)) ∧
      (B_prev =ᵐ[P_curr] fun y ↦ max (N₀ y * swaptionPayoff ω K (x_prev y))
        (N₁ y * P_curr[fun w ↦ B_curr w / N_curr w | m_prev] y)) ∧
      ¬ (P_prev[fun w ↦ B_prev w / N₀ w | m_x] =ᵐ[P_curr] (n₁ / n₀) • P_curr[P_curr[fun y ↦
        max ((N₀ y / N₁ y) * swaptionPayoff ω K (x_prev y))
          (P_curr[fun w ↦ f_curr ((x_curr w - x_tilde w) + x_tilde w) | m_prev] y) | m_mid] |
        m_x]) := by
  let P_curr : Measure Bool := fairBoolMeasure; let x_prev : Bool → ℝ := fun b ↦ if b then 1 else 0
  let N₀ : Bool → ℝ := fun b ↦ if b then 3 / 2 else 1 / 2
  let P_prev : Measure Bool := numeraireMeasure P_curr fun b ↦ (N₀ b / 1) / (1 / 1)
  let B_prev : Bool → ℝ := fun b ↦ max (N₀ b * swaptionPayoff 1 0 (x_prev b)) (1 * 1)
  have hP_prev_prob : IsProbabilityMeasure P_prev := isProbabilityMeasure_numeraireMeasure P_curr
    (ae_of_all _ fun b ↦ by cases b <;> norm_num [N₀]) Integrable.of_finite
    (by rw [integral_fairBoolMeasure]; norm_num [N₀])
  refine ⟨Bool, inferInstance, P_curr, P_prev, inferInstance, hP_prev_prob, inferInstance,
    inferInstance, inferInstance, inferInstance, le_rfl, le_rfl, le_rfl, le_rfl, N₀, fun _ ↦ 1,
    (fun _ ↦ 1), B_prev, (fun _ ↦ 1), x_prev, x_prev, x_prev, (fun _ ↦ 1), 1, 1, 1, 0,
    zero_lt_one, zero_lt_one, by fun_prop, by fun_prop, (fun b ↦ by cases b <;> norm_num [N₀]),
    (fun _ ↦ zero_lt_one), by fun_prop, by fun_prop, rfl, Integrable.of_finite,
    Integrable.of_finite, (by rw [integral_fairBoolMeasure]; norm_num [N₀]),
    (by rw [integral_fairBoolMeasure]; norm_num),
    (condExp_of_stronglyMeasurable le_rfl (by fun_prop) Integrable.of_finite).symm.eventuallyEq,
    by simp, by simp [B_prev], fun h ↦ ?_⟩
  have hdisc (μ : Measure Bool) [IsFiniteMeasure μ] (f : Bool → ℝ) : μ[f | inferInstance] = f :=
    condExp_of_stronglyMeasurable le_rfl (by fun_prop) Integrable.of_finite
  rw [hdisc, condExp_const le_rfl 1, hdisc, hdisc] at h
  have hfalse : ∀ᵐ b ∂P_curr, b ≠ true := h.mono fun b hb hbt ↦ by
    subst hbt; norm_num [B_prev, N₀, x_prev, swaptionPayoff_apply] at hb
  simpa [P_curr, fairBoolMeasure_def] using ae_iff.mp hfalse

/-- **Section 5 linearisation valuation step (`lines 538-540`)**. -/
theorem bermudan_stochastic_ratio_linearisation_step {s : Set (ℝ × ℝ)} {K a b ω : ℝ}
    {f g fx gy : ℝ → ℝ → ℝ} {Df Dg : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)} {Ψ : ℝ → ℝ → ℝ}
    {cdf_e cdf_s pdf_e pdf_s tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s : ℝ → ℝ}
    (hs : MeasurableSet s) (ha : a ≠ 0) (hinj : Set.InjOn (midcurveCoordMap K f g) s)
    (hrel : ∀ p ∈ s, ∀ᶠ q in 𝓝 p, a * f q.1 q.2 = b * g q.1 q.2 + 1)
    (hf_deriv : ∀ p ∈ s, HasFDerivAt (Function.uncurry f) (Df p) p)
    (hg_deriv : ∀ p ∈ s, HasFDerivAt (Function.uncurry g) (Dg p) p)
    (hfx : ∀ p ∈ s, fx p.1 p.2 = Df p (1, 0)) (hgy : ∀ p ∈ s, gy p.1 p.2 = Dg p (0, 1))
    (hf_ne : ∀ p ∈ s, f p.1 p.2 ≠ 0) (hg_ne : ∀ p ∈ s, g p.1 p.2 ≠ 0)
    (hw_pos : ∀ p ∈ s, 0 < linearisationWeight K f g fx gy p.1 p.2)
    (hdef : IsLinearisationDeformation s K f g fx gy Ψ
      cdf_e cdf_s pdf_e pdf_s tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s) :
    (∫ p in s, swaptionPayoff ω K ((a * f p.1 p.2) * p.1 - (b * g p.1 p.2) * p.2) *
        copulaJointPDF Ψ cdf_e cdf_s pdf_e pdf_s p) =
      ∫ q in midcurveCoordMap K f g '' s, swaptionPayoff ω 0 (a * q.1 - b * q.2) *
        copulaJointPDF Ψ tildeCdf_e tildeCdf_s tildePdf_e tildePdf_s q := by
  rw [← midcurve_linearisation_valuation hs (fun u v ↦ swaptionPayoff ω 0 (u - v))
    ha hinj hrel hf_deriv hg_deriv hfx hgy hf_ne hg_ne hw_pos hdef]
  refine setIntegral_congr_fun hs fun p hp ↦ ?_; congr 1
  simp only [swaptionPayoff_apply, sub_zero, midcurveCoordMap_apply]
  congr 2; linear_combination K * (hrel p hp).self_of_nhds

/-- Joint non-vacuity witness confirming all standing hypotheses of Theorems 7 and 8 are jointly
inhabited on `(gaussianReal 0 1).prod (gaussianReal 0 1)`. -/
theorem bermudan_nonvacuity :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure[mΩ] Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Fin 2 → MeasurableSpace Ω) (_ : ∀ j, ℱ j ≤ mΩ) (_ : Monotone ℱ) (a : Fin 2 → ℝ)
      (_ : a (Fin.last 1) ≠ 0) (_ : ∀ j, 0 ≤ a j / a (Fin.last 1)) (ratio R : Fin 2 → Ω → ℝ)
      (m_x m_mid m_prev m_curr : MeasurableSpace Ω) (_ : m_x ≤ m_mid) (_ : m_mid ≤ m_prev)
      (_ : m_prev ≤ m_curr) (_ : m_curr ≤ mΩ) (N₀ N₁ z x_tilde x_curr : Ω → ℝ) (n₀ n₁ : ℝ),
      0 < n₀ ∧ 0 < n₁ ∧ (∀ y, 0 < N₀ y) ∧ (∀ y, 0 < N₁ y) ∧
      (∀ j, ratio j =ᵐ[P] fun _ ↦ a j / a (Fin.last 1)) ∧ (∀ j, MemLp (R j) 2 P) ∧
      (∀ j, 0 < Var[R j; P]) ∧ (∀ j, Var[R j; P] = Var[P[R j | ℱ 0]; P]) ∧
      Measurable[m_prev] x_tilde ∧ Measurable[mΩ] z ∧
      Indep (MeasurableSpace.comap z Real.measurableSpace) m_prev P ∧
      (x_tilde =ᵐ[P] P[x_curr | m_prev]) ∧ (∀ y, z y = x_curr y - x_tilde y) := by
  let P := stdNormalProd; let a : Fin 2 → ℝ := ![2, 1]
  let m_fst : MeasurableSpace (ℝ × ℝ) := MeasurableSpace.comap Prod.fst Real.measurableSpace
  have hm_fst : m_fst ≤ Prod.instMeasurableSpace := le_sup_left
  let R : Fin 2 → ℝ × ℝ → ℝ := fun j p ↦ p.1 + (j : ℝ)
  have hindep : Indep (MeasurableSpace.comap Prod.snd Real.measurableSpace) m_fst P :=
    (indepFun_prod measurable_id measurable_id).symm
  have hxt_meas : Measurable[m_fst] (Prod.fst : ℝ × ℝ → ℝ) := measurable_iff_comap_le.mpr le_rfl
  have hce_x : (Prod.fst : ℝ × ℝ → ℝ) =ᵐ[P] P[fun p : ℝ × ℝ ↦ p.1 + p.2 | m_fst] := by
    refine .symm <| (TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      (f := fun q : ℝ × ℝ ↦ q.1 + q.2) hm_fst hxt_meas measurable_snd hindep (by fun_prop)
      ((memLp_fst_stdNormalProd.add memLp_snd_stdNormalProd).integrable one_le_two)).trans
      (.of_eq <| funext fun y ↦ ?_)
    rw [Measure.map_snd_prod, measure_univ, one_smul]; dsimp only
    rw [integral_add (integrable_const _) (g := fun x : ℝ ↦ x)
      ((memLp_id_gaussianReal 2).integrable one_le_two)]; simp
  have hR_L2 (j : Fin 2) : MemLp (R j) 2 P := memLp_fst_stdNormalProd.add (memLp_const _)
  refine ⟨ℝ × ℝ, _, P, inferInstance, (fun _ ↦ m_fst), (fun _ ↦ hm_fst), monotone_const, a,
    by norm_num [a], (fun j ↦ by fin_cases j <;> norm_num [a]), (fun j _ ↦ a j / a (Fin.last 1)),
    R, m_fst, m_fst, m_fst, _, le_rfl, le_rfl, hm_fst, le_rfl, (fun _ ↦ 2), (fun _ ↦ 1),
    Prod.snd, Prod.fst, (fun p ↦ p.1 + p.2), 2, 1, by norm_num, by norm_num,
    (fun _ ↦ by norm_num), (fun _ ↦ by norm_num), (fun _ ↦ .rfl), hR_L2,
    (fun j ↦ by dsimp only [R]; rw [variance_add_const
      memLp_fst_stdNormalProd.aestronglyMeasurable, var_fst_stdNormalProd]; norm_num),
    (fun j ↦ by rw [condExp_of_stronglyMeasurable (μ := P) hm_fst
      (hxt_meas.add_const (j : ℝ)).stronglyMeasurable ((hR_L2 j).integrable one_le_two)]),
    hxt_meas, measurable_snd, hindep, hce_x, fun p ↦ by ring⟩

end

end Papers.arxiv_2510_15984
