module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu S. Tharakan, Hayssam Dahrouj,
   Nour Kouzayha, Hesham ElSawy, Tareq Y. Al-Naffouri, "Personalized Federated Learning for
   Cellular VR: Online Learning and Dynamic Caching", arXiv:2501.11745 (v2),
   https://arxiv.org/abs/2501.11745. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Statistics.HighDimensional.SparseRegression
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2501_11745.MetricsAndConcentration

import Mathlib.Analysis.Real.Sqrt

/-!
# One-Bit Sign-Quantized Stochastic Gradient and Projected Descent Step Bounds

Formalizes elementwise one-bit sign quantization (via `Real.sign`), the Markov–Jensen sign-mismatch
probability bound (Appendix B, Eqs. (833)–(838)), mini-batch variance reduction, deterministic and
expected one-step coordinate-smooth signSGD descent bounds (Eqs. (807)–(848)), and smooth
projected-gradient one-step descent bounds (Eqs. (852)–(884)) of `arXiv:2501.11745v2`.

## Main declarations

* `Papers.«arxiv-2501.11745».signVec`, `Papers.«arxiv-2501.11745».vecL1Norm`:
  elementwise vector sign quantization operator using `Real.sign` on `Fin d → ℝ` and
  elementwise `ℓ₁` norm.
* `Papers.«arxiv-2501.11745».sign_mismatch_prob_le`,
  `Papers.«arxiv-2501.11745».abs_mul_sign_mismatch_prob_le`,
  `Papers.«arxiv-2501.11745».minibatch_variance_le`,
  `Papers.«arxiv-2501.11745».abs_mul_sign_mismatch_minibatch_prob_le`,
  `Papers.«arxiv-2501.11745».integral_abs_mul_sign_mismatch_le`:
  Markov–Jensen sign-flip probability and expectation bounds with mini-batch variance reduction.
* `Papers.«arxiv-2501.11745».coord_smooth_one_bit_step_agg`,
  `Papers.«arxiv-2501.11745».coord_smooth_one_bit_step_multi`,
  `Papers.«arxiv-2501.11745».coord_smooth_one_bit_step_expected`:
  deterministic and expected one-step coordinate-smooth descent bounds for one-bit SGD.
* `Papers.«arxiv-2501.11745».proj_grad_smooth_step_bound`,
  `Papers.«arxiv-2501.11745».scaled_proj_grad_smooth_step_bound`:
  one-step smooth descent bounds for canonical and scaled projected gradient updates.

## Source correspondence

* `single_main.tex` (`arXiv:2501.11745v2`), Subsection
  `\label{sec:theo_guarant}` (Communication Cost and Convergence, Eqs. (375)–(380)) and Appendix B
  (`\label{appendix:proof_convg_cachingvr}`, Eqs. (805)–(884)).

## Formalization notes

See `README.md#formalization-notes` for Appendix B cross-term/weight discrepancies
and Eq. (46) `|g| = √θ` mini-batch variance identification.
-/

@[expose] public section

open Filter Finset MeasureTheory PaperLib Set
open scoped MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2501_11745

/-! ### Elementwise sign quantization and Markov-Jensen sign-flip bound -/

section SignQuantization

private lemma abs_real_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> simp [h]

private lemma sq_real_sign_le_one (x : ℝ) : Real.sign x ^ 2 ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> simp [h]

/-- Algebraic sign-flip identity `g * Real.sign gtilde = |g| - 2 * |g| * 1_{sign gtilde ≠ sign g}`
whenever `gtilde ≠ 0`. -/
theorem mul_sign_eq {g gtilde : ℝ} (hgt : gtilde ≠ 0) :
    g * Real.sign gtilde =
      |g| - if Real.sign gtilde ≠ Real.sign g then
        if g = 0 then 0 else 2 * |g|
      else 0 := by
  rcases lt_trichotomy g 0 with hg_neg | rfl | hg_pos
  · rcases lt_trichotomy gtilde 0 with hgt_neg | hgt0 | hgt_pos
    · simp [Real.sign_of_neg hgt_neg, Real.sign_of_neg hg_neg, abs_of_neg hg_neg]
    · exact absurd hgt0 hgt
    · simp [Real.sign_of_pos hgt_pos, Real.sign_of_neg hg_neg, abs_of_neg hg_neg,
        hg_neg.ne, (by norm_num : (1 : ℝ) ≠ -1)]
      ring
  · simp
  · rcases lt_trichotomy gtilde 0 with hgt_neg | hgt0 | hgt_pos
    · simp [Real.sign_of_neg hgt_neg, Real.sign_of_pos hg_pos, abs_of_pos hg_pos,
        hg_pos.ne', (by norm_num : (-1 : ℝ) ≠ 1)]
      ring
    · exact absurd hgt0 hgt
    · simp [Real.sign_of_pos hgt_pos, Real.sign_of_pos hg_pos, abs_of_pos hg_pos]

/-- General sign-mismatch lower bound holding for all `g gtilde : ℝ` (including `gtilde = 0`):
`|g| - 2 * |g| * (if Real.sign gtilde ≠ Real.sign g then 1 else 0) ≤ g * Real.sign gtilde`. -/
theorem abs_sub_two_mul_indicator_le_mul_sign (g gtilde : ℝ) :
    |g| - 2 * |g| * (if Real.sign gtilde ≠ Real.sign g then (1 : ℝ) else 0) ≤
      g * Real.sign gtilde := by
  rcases lt_trichotomy g 0 with hg_neg | rfl | hg_pos
  · rcases lt_trichotomy gtilde 0 with hgt_neg | rfl | hgt_pos
    · simp [Real.sign_of_neg hgt_neg, Real.sign_of_neg hg_neg, abs_of_neg hg_neg]
    · simp [Real.sign_of_neg hg_neg, abs_of_neg hg_neg]
      linarith
    · simp [Real.sign_of_pos hgt_pos, Real.sign_of_neg hg_neg, abs_of_neg hg_neg,
        (by norm_num : (1 : ℝ) ≠ -1)]
      linarith
  · simp
  · rcases lt_trichotomy gtilde 0 with hgt_neg | rfl | hgt_pos
    · simp [Real.sign_of_neg hgt_neg, Real.sign_of_pos hg_pos, abs_of_pos hg_pos,
        (by norm_num : (-1 : ℝ) ≠ 1)]
      linarith
    · simp [Real.sign_of_pos hg_pos, abs_of_pos hg_pos]
      linarith
    · simp [Real.sign_of_pos hgt_pos, Real.sign_of_pos hg_pos, abs_of_pos hg_pos]

/-- Pointwise bound `|g| * 1_{Real.sign gtilde ≠ Real.sign g} ≤ |gtilde - g|` holding for all
`g gtilde : ℝ`. -/
theorem abs_mul_sign_mismatch_indicator_le (g gtilde : ℝ) :
    |g| * (if Real.sign gtilde ≠ Real.sign g then (1 : ℝ) else 0) ≤ |gtilde - g| := by
  split_ifs with hne
  · rw [mul_one]
    rcases lt_trichotomy g 0 with hg_neg | rfl | hg_pos
    · have hge : 0 ≤ gtilde := by
        by_contra hlt
        push Not at hlt
        exact hne (by simp [Real.sign_of_neg hg_neg, Real.sign_of_neg hlt])
      rw [abs_of_neg hg_neg, abs_of_nonneg (by linarith)]
      linarith
    · simp
    · have hle : gtilde ≤ 0 := by
        by_contra hlt
        push Not at hlt
        exact hne (by simp [Real.sign_of_pos hg_pos, Real.sign_of_pos hlt])
      rw [abs_of_pos hg_pos, abs_of_nonpos (by linarith)]
      linarith
  · simp

/-- Elementwise sign vector `(Real.sign (x i))_{i}` on `Fin d → ℝ`. -/
noncomputable def signVec {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ Real.sign (x i)

/-- Defining formula for `signVec`. -/
theorem signVec_def {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    signVec x i = Real.sign (x i) := rfl

/-- Elementwise `ℓ₁` norm `∑ i, |x i|` on `Fin d → ℝ`. -/
def vecL1Norm {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i : Fin d, |x i|

/-- Defining formula for `vecL1Norm`. -/
theorem vecL1Norm_def {d : ℕ} (x : Fin d → ℝ) :
    vecL1Norm x = ∑ i : Fin d, |x i| := rfl

/-- Jensen's inequality `(∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂P` on a probability space. -/
private lemma sq_integral_le_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf1 : Integrable f P) (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  set m := ∫ ω, f ω ∂P
  have hexp : (fun ω ↦ (f ω - m) ^ 2) =
      fun ω ↦ f ω ^ 2 - (2 * m) * f ω + m ^ 2 := by
    ext ω; ring
  have hint_diff : Integrable (fun ω ↦ f ω ^ 2 - (2 * m) * f ω) P :=
    hf2.sub (hf1.const_mul (2 * m))
  have hnonneg : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂P :=
    integral_nonneg fun ω ↦ sq_nonneg (f ω - m)
  rw [hexp, integral_add hint_diff (integrable_const (m ^ 2)),
    integral_sub hf2 (hf1.const_mul (2 * m)), integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul] at hnonneg
  change 0 ≤ ∫ ω, f ω ^ 2 ∂P - 2 * m * m + m ^ 2 at hnonneg
  linarith

/-- **Appendix B, Eqs. (833)–(838) (Markov–Jensen Sign-Mismatch Probability Bound)**:
If `gtilde : Ω → ℝ` is an estimate of `g : ℝ` with bounded mean squared error
`∫ ω, (gtilde ω - g) ^ 2 ∂P ≤ ωSq`, and `g ≠ 0`, then
`P.real {ω | Real.sign (gtilde ω) ≠ Real.sign g} ≤ Real.sqrt ωSq / |g|`. -/
theorem sign_mismatch_prob_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {gtilde : Ω → ℝ} {g ωSq : ℝ} (hg : g ≠ 0)
    (hint1 : Integrable (fun ω ↦ |gtilde ω - g|) P)
    (hint2 : Integrable (fun ω ↦ (gtilde ω - g) ^ 2) P)
    (hvar : ∫ ω, (gtilde ω - g) ^ 2 ∂P ≤ ωSq) :
    P.real {ω | Real.sign (gtilde ω) ≠ Real.sign g} ≤ Real.sqrt ωSq / |g| := by
  have hg_abs : 0 < |g| := abs_pos.mpr hg
  have hsub : {ω | Real.sign (gtilde ω) ≠ Real.sign g} ⊆ {ω | |g| ≤ |gtilde ω - g|} := by
    intro ω hω
    change |g| ≤ |gtilde ω - g|
    change Real.sign (gtilde ω) ≠ Real.sign g at hω
    rcases lt_trichotomy g 0 with hg_neg | rfl | hg_pos
    · have hge : 0 ≤ gtilde ω := by
        by_contra hlt
        push Not at hlt
        exact hω (by simp [Real.sign_of_neg hg_neg, Real.sign_of_neg hlt])
      rw [abs_of_neg hg_neg, abs_of_nonneg (by linarith)]
      linarith
    · exact absurd rfl hg
    · have hle : gtilde ω ≤ 0 := by
        by_contra hlt
        push Not at hlt
        exact hω (by simp [Real.sign_of_pos hg_pos, Real.sign_of_pos hlt])
      rw [abs_of_pos hg_pos, abs_of_nonpos (by linarith)]
      linarith
  have hmeas_mono : P.real {ω | Real.sign (gtilde ω) ≠ Real.sign g} ≤
      P.real {ω | |g| ≤ |gtilde ω - g|} := measureReal_mono hsub
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (ae_of_all P fun _ ↦ abs_nonneg _) hint1 |g|
  have hmarkov_div : P.real {ω | |g| ≤ |gtilde ω - g|} ≤
      (∫ ω, |gtilde ω - g| ∂P) / |g| := by
    rwa [le_div_iff₀ hg_abs, mul_comm]
  have hint2_abs : Integrable (fun ω ↦ |gtilde ω - g| ^ 2) P := by
    simpa [sq_abs] using hint2
  have hjensen : (∫ ω, |gtilde ω - g| ∂P) ^ 2 ≤ ∫ ω, (gtilde ω - g) ^ 2 ∂P := by
    simpa [sq_abs] using sq_integral_le_integral_sq P hint1 hint2_abs
  have hint_le_sqrt : ∫ ω, |gtilde ω - g| ∂P ≤ Real.sqrt ωSq := by
    calc ∫ ω, |gtilde ω - g| ∂P
        ≤ |∫ ω, |gtilde ω - g| ∂P| := le_abs_self _
      _ = Real.sqrt ((∫ ω, |gtilde ω - g| ∂P) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (∫ ω, (gtilde ω - g) ^ 2 ∂P) := Real.sqrt_le_sqrt hjensen
      _ ≤ Real.sqrt ωSq := Real.sqrt_le_sqrt hvar
  exact hmeas_mono.trans (hmarkov_div.trans (div_le_div_of_nonneg_right hint_le_sqrt hg_abs.le))

/-- Same-sign-or-zero version directly multiplying by `|g|`:
`|g| * P.real {ω | Real.sign (gtilde ω) ≠ Real.sign g} ≤ Real.sqrt ωSq`.
Valid for all `g : ℝ`, including `g = 0`. -/
theorem abs_mul_sign_mismatch_prob_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {gtilde : Ω → ℝ} {g ωSq : ℝ}
    (hint1 : Integrable (fun ω ↦ |gtilde ω - g|) P)
    (hint2 : Integrable (fun ω ↦ (gtilde ω - g) ^ 2) P)
    (hvar : ∫ ω, (gtilde ω - g) ^ 2 ∂P ≤ ωSq) :
    |g| * P.real {ω | Real.sign (gtilde ω) ≠ Real.sign g} ≤ Real.sqrt ωSq := by
  by_cases hg : g = 0
  · subst hg
    simp [Real.sqrt_nonneg ωSq]
  · have h := sign_mismatch_prob_le P hg hint1 hint2 hvar
    rwa [le_div_iff₀ (abs_pos.mpr hg), mul_comm] at h

/-- **Mini-batch variance reduction**: if `gAvg - g = (θ : ℝ)⁻¹ * ∑ k ∈ range θ, ξ k` (`θ > 0`)
where the `θ` noise samples `ξ k` are pair-uncorrelated (`∫ ξ_k * ξ_l = 0` for `k ≠ l`) and have
second moment at most `ωBound ^ 2`, then `∫ (gAvg - g)^2 ≤ ωBound ^ 2 / θ`. -/
theorem minibatch_variance_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    {gAvg : Ω → ℝ} {g ωBound : ℝ} {θ : ℕ} (hθ : 0 < θ) (ξ : ℕ → Ω → ℝ)
    (havg : ∀ ω, gAvg ω - g = (θ : ℝ)⁻¹ * ∑ k ∈ Finset.range θ, ξ k ω)
    (hprod_int : ∀ k < θ, ∀ l < θ, Integrable (fun ω ↦ ξ k ω * ξ l ω) P)
    (huncorr : ∀ k < θ, ∀ l < θ, k ≠ l → ∫ ω, ξ k ω * ξ l ω ∂P = 0)
    (hvar : ∀ k < θ, ∫ ω, ξ k ω ^ 2 ∂P ≤ ωBound ^ 2) :
    ∫ ω, (gAvg ω - g) ^ 2 ∂P ≤ ωBound ^ 2 / (θ : ℝ) := by
  have hθ_pos : (0 : ℝ) < (θ : ℝ) := Nat.cast_pos.mpr hθ
  have hexp : (fun ω ↦ (gAvg ω - g) ^ 2) =
      fun ω ↦ (θ : ℝ)⁻¹ ^ 2 *
        ∑ k ∈ Finset.range θ, ∑ l ∈ Finset.range θ, ξ k ω * ξ l ω := by
    ext ω
    rw [havg ω, mul_pow]
    congr 1
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hexp, integral_const_mul, integral_finsetSum _ fun k hk ↦ ?_]
  · have hinner : ∀ k ∈ Finset.range θ,
        ∫ ω, (∑ l ∈ Finset.range θ, ξ k ω * ξ l ω) ∂P ≤ ωBound ^ 2 := by
      intro k hk
      have hk_lt : k < θ := Finset.mem_range.mp hk
      rw [integral_finsetSum _ fun l hl ↦ hprod_int k hk_lt l (Finset.mem_range.mp hl)]
      have hsum_diag :
          ∑ l ∈ Finset.range θ, ∫ ω, ξ k ω * ξ l ω ∂P = ∫ ω, ξ k ω ^ 2 ∂P := by
        rw [← Finset.add_sum_erase _ _ hk]
        have hrest : ∑ l ∈ (Finset.range θ).erase k, ∫ ω, ξ k ω * ξ l ω ∂P = 0 := by
          refine Finset.sum_eq_zero fun l hl ↦ ?_
          have hl_mem := Finset.mem_erase.mp hl
          exact huncorr k hk_lt l (Finset.mem_range.mp hl_mem.2) hl_mem.1.symm
        rw [hrest, add_zero]
        refine integral_congr_ae (ae_of_all P fun ω ↦ by ring)
      rw [hsum_diag]
      exact hvar k hk_lt
    have hsum_le :
        ∑ k ∈ Finset.range θ, ∫ ω, (∑ l ∈ Finset.range θ, ξ k ω * ξ l ω) ∂P ≤
          (θ : ℝ) * ωBound ^ 2 := by
      calc ∑ k ∈ Finset.range θ, ∫ ω, (∑ l ∈ Finset.range θ, ξ k ω * ξ l ω) ∂P
          ≤ ∑ _k ∈ Finset.range θ, ωBound ^ 2 := Finset.sum_le_sum hinner
        _ = (θ : ℝ) * ωBound ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (θ : ℝ)⁻¹ ^ 2 *
          ∑ k ∈ Finset.range θ, ∫ ω, (∑ l ∈ Finset.range θ, ξ k ω * ξ l ω) ∂P
        ≤ (θ : ℝ)⁻¹ ^ 2 * ((θ : ℝ) * ωBound ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = ωBound ^ 2 / (θ : ℝ) := by field_simp
  · have hk_lt : k < θ := Finset.mem_range.mp hk
    have h := integrable_finsetSum' (Finset.range θ) fun l hl ↦
      hprod_int k hk_lt l (Finset.mem_range.mp hl)
    convert h using 1
    ext ω
    simp only [Finset.sum_apply]

/-- **Mini-batch sign-mismatch bound (Eq. (836))**: combining `minibatch_variance_le` with
`abs_mul_sign_mismatch_prob_le` yields `|g| * P[sign(gAvg) ≠ sign(g)] ≤ ωBound / √θ`. -/
theorem abs_mul_sign_mismatch_minibatch_prob_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {gAvg : Ω → ℝ} {g ωBound : ℝ} {θ : ℕ}
    (hω : 0 ≤ ωBound) (hθ : 0 < θ) (ξ : ℕ → Ω → ℝ)
    (havg : ∀ ω, gAvg ω - g = (θ : ℝ)⁻¹ * ∑ k ∈ Finset.range θ, ξ k ω)
    (hprod_int : ∀ k < θ, ∀ l < θ, Integrable (fun ω ↦ ξ k ω * ξ l ω) P)
    (huncorr : ∀ k < θ, ∀ l < θ, k ≠ l → ∫ ω, ξ k ω * ξ l ω ∂P = 0)
    (hvar : ∀ k < θ, ∫ ω, ξ k ω ^ 2 ∂P ≤ ωBound ^ 2)
    (hint1 : Integrable (fun ω ↦ |gAvg ω - g|) P)
    (hint2 : Integrable (fun ω ↦ (gAvg ω - g) ^ 2) P) :
    |g| * P.real {ω | Real.sign (gAvg ω) ≠ Real.sign g} ≤ ωBound / Real.sqrt θ := by
  have hmvar := minibatch_variance_le P hθ ξ havg hprod_int huncorr hvar
  have h := abs_mul_sign_mismatch_prob_le P hint1 hint2 hmvar
  refine h.trans_eq ?_
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hω]

/-- Expected sign-mismatch error for a random gradient component `g : Ω → ℝ` and estimator
`gtilde : Ω → ℝ`: `∫ ω, |g ω| * 1_{sign(gtilde ω) ≠ sign(g ω)} ≤ √ωSq` whenever
`∫ ω, (gtilde ω - g ω) ^ 2 ≤ ωSq`. -/
theorem integral_abs_mul_sign_mismatch_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {g gtilde : Ω → ℝ} {ωSq : ℝ}
    (hint_lhs : Integrable
      (fun ω ↦ |g ω| * (if Real.sign (gtilde ω) ≠ Real.sign (g ω) then (1 : ℝ) else 0)) P)
    (hint1 : Integrable (fun ω ↦ |gtilde ω - g ω|) P)
    (hint2 : Integrable (fun ω ↦ (gtilde ω - g ω) ^ 2) P)
    (hvar : ∫ ω, (gtilde ω - g ω) ^ 2 ∂P ≤ ωSq) :
    ∫ ω, |g ω| * (if Real.sign (gtilde ω) ≠ Real.sign (g ω) then (1 : ℝ) else 0) ∂P ≤
      Real.sqrt ωSq := by
  have hmono : ∫ ω, |g ω| *
      (if Real.sign (gtilde ω) ≠ Real.sign (g ω) then (1 : ℝ) else 0) ∂P ≤
      ∫ ω, |gtilde ω - g ω| ∂P :=
    integral_mono_ae hint_lhs hint1
      (ae_of_all P fun ω ↦ abs_mul_sign_mismatch_indicator_le (g ω) (gtilde ω))
  have hint2_abs : Integrable (fun ω ↦ |gtilde ω - g ω| ^ 2) P := by
    simpa [sq_abs] using hint2
  have hjensen : (∫ ω, |gtilde ω - g ω| ∂P) ^ 2 ≤ ∫ ω, (gtilde ω - g ω) ^ 2 ∂P := by
    simpa [sq_abs] using sq_integral_le_integral_sq P hint1 hint2_abs
  have hint_le_sqrt : ∫ ω, |gtilde ω - g ω| ∂P ≤ Real.sqrt ωSq := by
    calc ∫ ω, |gtilde ω - g ω| ∂P
        ≤ |∫ ω, |gtilde ω - g ω| ∂P| := le_abs_self _
      _ = Real.sqrt ((∫ ω, |gtilde ω - g ω| ∂P) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (∫ ω, (gtilde ω - g ω) ^ 2 ∂P) := Real.sqrt_le_sqrt hjensen
      _ ≤ Real.sqrt ωSq := Real.sqrt_le_sqrt hvar
  exact hmono.trans hint_le_sqrt

end SignQuantization

/-! ### Step-Descent Bounds for One-Bit SignSGD and Projected Gradient Steps -/

section OneStepDescent

/-- **Appendix B, Eqs. (807)–(821) (Deterministic Coordinate-Smooth One-Bit Step)**:
For a coordinate-`L`-smooth objective `J : (Fin d → ℝ) → ℝ` with true gradient `g` and
one-bit signSGD update `x_next - x_t = -η • signVec gtilde` (`η ≥ 0`),
`J x_next - J x_t ≤ -η * ‖g‖₁ + (η^2 / 2) * ∑ i, L i + 2 * η * ∑ i, |g i| * 1_{sign(g̃) ≠ sign(g)}`.
-/
theorem coord_smooth_one_bit_step_agg {d : ℕ}
    (J : (Fin d → ℝ) → ℝ) (x_t x_next : Fin d → ℝ)
    (L : Fin d → ℝ) (hL : ∀ i, 0 ≤ L i)
    (g gtilde : Fin d → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hsmooth : J x_next - J x_t ≤
      (∑ i : Fin d, g i * (x_next i - x_t i)) +
        ∑ i : Fin d, (L i / 2) * (x_next i - x_t i) ^ 2)
    (hstep : ∀ i : Fin d, x_next i - x_t i = -(η * Real.sign (gtilde i))) :
    J x_next - J x_t ≤
      -η * vecL1Norm g + (η ^ 2 / 2) * (∑ i : Fin d, L i) +
        2 * η * ∑ i : Fin d,
          |g i| * (if Real.sign (gtilde i) ≠ Real.sign (g i) then (1 : ℝ) else 0) := by
  have h1 : ∑ i : Fin d, g i * (x_next i - x_t i) ≤
      -η * vecL1Norm g +
        2 * η * ∑ i : Fin d,
          |g i| * (if Real.sign (gtilde i) ≠ Real.sign (g i) then (1 : ℝ) else 0) := by
    have hrw : ∑ i : Fin d, g i * (x_next i - x_t i) =
        ∑ i : Fin d, -(η * (g i * Real.sign (gtilde i))) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hstep i]
      ring
    rw [hrw]
    have hpt : ∀ i : Fin d, -(η * (g i * Real.sign (gtilde i))) ≤
        -(η * |g i|) +
          2 * η * (|g i| * (if Real.sign (gtilde i) ≠ Real.sign (g i) then (1 : ℝ) else 0)) := by
      intro i
      have hsc := abs_sub_two_mul_indicator_le_mul_sign (g i) (gtilde i)
      have hmul := mul_le_mul_of_nonneg_left hsc hη
      linarith
    calc ∑ i : Fin d, -(η * (g i * Real.sign (gtilde i)))
        ≤ ∑ i : Fin d, (-(η * |g i|) +
            2 * η * (|g i| * (if Real.sign (gtilde i) ≠ Real.sign (g i) then (1 : ℝ) else 0))) :=
          Finset.sum_le_sum fun i _ ↦ hpt i
      _ = -η * vecL1Norm g +
            2 * η * ∑ i : Fin d,
              |g i| * (if Real.sign (gtilde i) ≠ Real.sign (g i) then (1 : ℝ) else 0) := by
          rw [Finset.sum_add_distrib, vecL1Norm_def]
          simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have h2 : ∑ i : Fin d, (L i / 2) * (x_next i - x_t i) ^ 2 ≤
      (η ^ 2 / 2) * (∑ i : Fin d, L i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hstep i, neg_sq, mul_pow]
    have hsq : Real.sign (gtilde i) ^ 2 ≤ 1 := sq_real_sign_le_one _
    have hLhalf : 0 ≤ L i / 2 := div_nonneg (hL i) zero_le_two
    calc (L i / 2) * (η ^ 2 * Real.sign (gtilde i) ^ 2)
        ≤ (L i / 2) * (η ^ 2 * 1) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsq (sq_nonneg η)) hLhalf
      _ = (η ^ 2 / 2) * L i := by ring
  linarith

/-- **Appendix B, Eqs. (817)–(821) (Per-BS Weighted Quadratic and First-Order Bounds)**:
For simplex-bounded weights `w m ≥ 0` with `∑ m, w m ≤ 1` (`w m = σ_{mb} * ρ_{mb}`) and
step `x_next i - x_t i = -η * ∑ m, w m * Real.sign (gtilde m i)`, both the quadratic curvature
term `(L i / 2) * (x_next i - x_t i)^2` (via `|∑ w_m s_m| ≤ ∑ w_m ≤ 1`) and the per-BS linear
mismatch sum satisfy the Appendix B bounds. -/
theorem coord_smooth_one_bit_step_multi {d B : ℕ}
    (L : Fin d → ℝ) (hL : ∀ i, 0 ≤ L i)
    (w : Fin B → ℝ) (hw : ∀ m, 0 ≤ w m) (hw_sum : ∑ m : Fin B, w m ≤ 1)
    (g gtilde : Fin B → Fin d → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (x_t x_next : Fin d → ℝ)
    (hstep : ∀ i : Fin d,
      x_next i - x_t i = -(η * ∑ m : Fin B, w m * Real.sign (gtilde m i))) :
    (∑ i : Fin d, (L i / 2) * (x_next i - x_t i) ^ 2) ≤ (η ^ 2 / 2) * (∑ i : Fin d, L i) ∧
    (∑ m : Fin B, w m * ∑ i : Fin d, (g m i * -(η * Real.sign (gtilde m i)))) ≤
      -η * (∑ m : Fin B, w m * vecL1Norm (g m)) +
        2 * η * ∑ m : Fin B, w m * ∑ i : Fin d,
          |g m i| * (if Real.sign (gtilde m i) ≠ Real.sign (g m i) then (1 : ℝ) else 0) := by
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hstep i, neg_sq, mul_pow]
    have hsum_abs : |∑ m : Fin B, w m * Real.sign (gtilde m i)| ≤ 1 := by
      calc |∑ m : Fin B, w m * Real.sign (gtilde m i)|
          ≤ ∑ m : Fin B, |w m * Real.sign (gtilde m i)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ m : Fin B, w m * |Real.sign (gtilde m i)| := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hw m)]
        _ ≤ ∑ m : Fin B, w m * 1 := by
            refine Finset.sum_le_sum fun m _ ↦
              mul_le_mul_of_nonneg_left (abs_real_sign_le_one _) (hw m)
        _ = ∑ m : Fin B, w m := by simp
        _ ≤ 1 := hw_sum
    have hsum_sq : (∑ m : Fin B, w m * Real.sign (gtilde m i)) ^ 2 ≤ 1 := by
      have hab : |∑ m : Fin B, w m * Real.sign (gtilde m i)| ^ 2 ≤ 1 ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (∑ m : Fin B, w m * Real.sign (gtilde m i))]) hsum_abs
      simpa [sq_abs] using hab
    calc (L i / 2) * (η ^ 2 * (∑ m : Fin B, w m * Real.sign (gtilde m i)) ^ 2)
        ≤ (L i / 2) * (η ^ 2 * 1) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg η))
            (div_nonneg (hL i) zero_le_two)
      _ = (η ^ 2 / 2) * L i := by ring
  · have hlin_left :
        ∑ m : Fin B, w m * ∑ i : Fin d, g m i * -(η * Real.sign (gtilde m i)) ≤
        ∑ m : Fin B, w m * (-(η * vecL1Norm (g m)) + 2 * η * ∑ i : Fin d,
          |g m i| * (if Real.sign (gtilde m i) ≠ Real.sign (g m i) then (1 : ℝ) else 0)) := by
      refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (hw m)
      have hpt : ∀ i : Fin d, g m i * -(η * Real.sign (gtilde m i)) ≤
          -(η * |g m i|) + 2 * η *
            (|g m i| * (if Real.sign (gtilde m i) ≠ Real.sign (g m i) then (1 : ℝ) else 0)) := by
        intro i
        have hsc := abs_sub_two_mul_indicator_le_mul_sign (g m i) (gtilde m i)
        have hmul := mul_le_mul_of_nonneg_left hsc hη
        linarith
      calc ∑ i : Fin d, g m i * -(η * Real.sign (gtilde m i))
          ≤ ∑ i : Fin d, (-(η * |g m i|) + 2 * η *
              (|g m i| * (if Real.sign (gtilde m i) ≠ Real.sign (g m i) then (1 : ℝ) else 0))) :=
            Finset.sum_le_sum fun i _ ↦ hpt i
        _ = -(η * vecL1Norm (g m)) + 2 * η * ∑ i : Fin d,
              |g m i| * (if Real.sign (gtilde m i) ≠ Real.sign (g m i) then (1 : ℝ) else 0) := by
            rw [Finset.sum_add_distrib, vecL1Norm_def]
            simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]
    refine hlin_left.trans_eq ?_
    simp only [mul_add, Finset.sum_add_distrib, neg_mul, mul_neg, Finset.sum_neg_distrib]
    congr 1
    · rw [Finset.mul_sum]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun m _ ↦ ?_)
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring

/-- **Appendix B, Eqs. (825)–(848) (Expected One-Step Descent of One-Bit SignSGD)**:
Taking expectations of `coord_smooth_one_bit_step_agg` with coordinate variance bounds
`∫ ω, (gtilde ω i - g i)^2 ∂P ≤ ωSq i` gives:
`∫ ω, (J (x_next ω) - J x_t) ∂P ≤ -η * ‖g‖₁ + (η^2 / 2) * ∑ i, L i + 2 * η * ∑ i, √(ωSq i)`. -/
theorem coord_smooth_one_bit_step_expected {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ}
    (J : (Fin d → ℝ) → ℝ) (x_t : Fin d → ℝ) (x_next : Ω → Fin d → ℝ)
    (L : Fin d → ℝ) (hL : ∀ i, 0 ≤ L i)
    (g : Fin d → ℝ) (gtilde : Ω → Fin d → ℝ) (ωSq : Fin d → ℝ)
    (η : ℝ) (hη : 0 ≤ η)
    (hJ_int : Integrable (fun ω ↦ J (x_next ω) - J x_t) P)
    (hsmooth : ∀ᵐ ω ∂P, J (x_next ω) - J x_t ≤
      (∑ i : Fin d, g i * (x_next ω i - x_t i)) +
        ∑ i : Fin d, (L i / 2) * (x_next ω i - x_t i) ^ 2)
    (hstep : ∀ᵐ ω ∂P, ∀ i : Fin d, x_next ω i - x_t i = -(η * Real.sign (gtilde ω i)))
    (hind_meas : ∀ i : Fin d,
      MeasurableSet {ω | Real.sign (gtilde ω i) ≠ Real.sign (g i)})
    (hgt_int1 : ∀ i : Fin d, Integrable (fun ω ↦ |gtilde ω i - g i|) P)
    (hgt_int2 : ∀ i : Fin d, Integrable (fun ω ↦ (gtilde ω i - g i) ^ 2) P)
    (hvar : ∀ i : Fin d, ∫ ω, (gtilde ω i - g i) ^ 2 ∂P ≤ ωSq i) :
    ∫ ω, (J (x_next ω) - J x_t) ∂P ≤
      -η * vecL1Norm g + (η ^ 2 / 2) * (∑ i : Fin d, L i) +
        2 * η * ∑ i : Fin d, Real.sqrt (ωSq i) := by
  let indFn : Fin d → Ω → ℝ := fun i ω ↦
    |g i| * (if Real.sign (gtilde ω i) ≠ Real.sign (g i) then (1 : ℝ) else 0)
  let rhsFn : Ω → ℝ := fun ω ↦
    -η * vecL1Norm g + (η ^ 2 / 2) * (∑ i : Fin d, L i) + 2 * η * ∑ i : Fin d, indFn i ω
  have hind_int : ∀ i : Fin d, Integrable (indFn i) P := fun i ↦ by
    have hInd : Integrable
        ({ω | Real.sign (gtilde ω i) ≠ Real.sign (g i)}.indicator fun _ ↦ (1 : ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator (hind_meas i)
    have hconst := hInd.const_mul |g i|
    convert hconst using 1
    ext ω
    simp [indFn, Set.indicator_apply]
  have hrhs_int : Integrable rhsFn P := by
    have hsum_int : Integrable (fun ω ↦ ∑ i : Fin d, indFn i ω) P := by
      have h := integrable_finsetSum' Finset.univ fun i _ ↦ hind_int i
      convert h using 1
      ext ω
      simp only [Finset.sum_apply]
    exact ((integrable_const (-η * vecL1Norm g + (η ^ 2 / 2) * (∑ i : Fin d, L i))).add
      (hsum_int.const_mul (2 * η)))
  have hpt_ae : ∀ᵐ ω ∂P, J (x_next ω) - J x_t ≤ rhsFn ω := by
    filter_upwards [hsmooth, hstep] with ω hω_sm hω_st
    exact coord_smooth_one_bit_step_agg J x_t (x_next ω) L hL g (gtilde ω) η hη hω_sm hω_st
  have hint_le : ∫ ω, (J (x_next ω) - J x_t) ∂P ≤ ∫ ω, rhsFn ω ∂P :=
    integral_mono_ae hJ_int hrhs_int hpt_ae
  have hind_integral : ∀ i : Fin d,
      ∫ ω, indFn i ω ∂P = |g i| * P.real {ω | Real.sign (gtilde ω i) ≠ Real.sign (g i)} := by
    intro i
    have heq : indFn i = fun ω ↦ |g i| *
        ({ω | Real.sign (gtilde ω i) ≠ Real.sign (g i)}.indicator (1 : Ω → ℝ) ω) := by
      ext ω
      simp [indFn, Set.indicator_apply]
    rw [heq, integral_const_mul, integral_indicator_one (hind_meas i)]
  have hrhs_eval : ∫ ω, rhsFn ω ∂P =
      -η * vecL1Norm g + (η ^ 2 / 2) * (∑ i : Fin d, L i) +
        2 * η * ∑ i : Fin d, |g i| * P.real {ω | Real.sign (gtilde ω i) ≠ Real.sign (g i)} := by
    have hsum_int : Integrable (fun ω ↦ ∑ i : Fin d, indFn i ω) P := by
      have h := integrable_finsetSum' Finset.univ fun i _ ↦ hind_int i
      convert h using 1
      ext ω
      simp only [Finset.sum_apply]
    have hc_int : Integrable
        (fun _ : Ω ↦ -η * vecL1Norm g + (η ^ 2 / 2) * (∑ i : Fin d, L i)) P :=
      integrable_const _
    have hm_int : Integrable (fun ω ↦ 2 * η * ∑ i : Fin d, indFn i ω) P :=
      hsum_int.const_mul (2 * η)
    change ∫ ω, ((-η * vecL1Norm g + (η ^ 2 / 2) * (∑ i : Fin d, L i)) +
        2 * η * ∑ i : Fin d, indFn i ω) ∂P = _
    rw [integral_add hc_int hm_int, integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, integral_finsetSum _ fun i _ ↦ hind_int i]
    simp_rw [hind_integral]
  have hprob_le : ∑ i : Fin d, |g i| * P.real {ω | Real.sign (gtilde ω i) ≠ Real.sign (g i)} ≤
      ∑ i : Fin d, Real.sqrt (ωSq i) :=
    Finset.sum_le_sum fun i _ ↦
      abs_mul_sign_mismatch_prob_le P (hgt_int1 i) (hgt_int2 i) (hvar i)
  calc ∫ ω, (J (x_next ω) - J x_t) ∂P
      ≤ ∫ ω, rhsFn ω ∂P := hint_le
    _ = -η * vecL1Norm g + (η ^ 2 / 2) * (∑ i : Fin d, L i) +
          2 * η * ∑ i : Fin d,
            |g i| * P.real {ω | Real.sign (gtilde ω i) ≠ Real.sign (g i)} := hrhs_eval
    _ ≤ -η * vecL1Norm g + (η ^ 2 / 2) * (∑ i : Fin d, L i) +
          2 * η * ∑ i : Fin d, Real.sqrt (ωSq i) := by
        linarith [mul_le_mul_of_nonneg_left hprob_le (by positivity : 0 ≤ 2 * η)]

/-- **Appendix B, Eqs. (852)–(884) (Canonical Projected-Gradient Smooth Descent Step)**:
If `J : H → ℝ` is `L`-smooth in the sense of `TauCeti.HasLipschitzGrad L J g` on a Hilbert space
`H`, and `x_next = Optimization.convexProj K (x - μ • g x) = x - μ • projectedGradient K μ g x`
for `x ∈ K` and `μ > 0` on a nonempty closed convex set `K ⊆ H`, then:
`J x_next - J x ≤ -(μ - (L / 2) * μ^2) * ‖projectedGradient K μ g x‖^2`. -/
theorem proj_grad_smooth_step_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : Set H} (hKne : K.Nonempty) (hKcl : IsClosed K) (hK : Convex ℝ K)
    {L : ℝ} {J : H → ℝ} {g : H → H} (hJ : TauCeti.HasLipschitzGrad L J g)
    {μ : ℝ} (hμ : 0 < μ) {x : H} (hx : x ∈ K) :
    J (Optimization.convexProj K (x - μ • g x)) - J x ≤
      -(μ - L / 2 * μ ^ 2) * ‖projectedGradient K μ g x‖ ^ 2 := by
  set x_next := Optimization.convexProj K (x - μ • g x)
  have hdesc := hJ.apply_le_add_inner_add_div_norm_sq x x_next
  have hdisp : x_next - x = -(μ • projectedGradient K μ g x) := by
    have h := convexProj_sub_smul_eq (K := K) hμ.ne' g x
    change x_next = x - μ • projectedGradient K μ g x at h
    rw [h]
    abel
  have hlem := inner_projectedGradient_ge_norm_sq hKne hKcl hK hμ g hx
  rw [hdisp, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_of_nonneg hμ.le, mul_pow] at hdesc
  have hinner : -(μ * inner ℝ (g x) (projectedGradient K μ g x)) ≤
      -(μ * ‖projectedGradient K μ g x‖ ^ 2) :=
    neg_le_neg (mul_le_mul_of_nonneg_left hlem hμ.le)
  linarith

/-- **Appendix B, Eqs. (852)–(884) (Scaled Eq. (406) Projected-Gradient Smooth Descent Step)**:
Version using the literal scaled projected gradient `scaledProjectedGradient K μ g x`
for `0 < μ ≤ 1` (`μ = 1 / √T` with `T ≥ 1`), showing that when
`x_next - x = -(μ • scaledProjectedGradient K μ g x)`:
`J x_next - J x ≤ -(μ - L / 2 * μ^2) * ‖scaledProjectedGradient K μ g x‖^2`. -/
theorem scaled_proj_grad_smooth_step_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : Set H} (hKne : K.Nonempty) (hKcl : IsClosed K) (hK : Convex ℝ K)
    {L : ℝ} {J : H → ℝ} {g : H → H} (hJ : TauCeti.HasLipschitzGrad L J g)
    {μ : ℝ} (hμ_pos : 0 < μ) (hμ_le : μ ≤ 1) {x x_next : H} (hx : x ∈ K)
    (hstep : x_next - x = -(μ • scaledProjectedGradient K μ g x)) :
    J x_next - J x ≤ -(μ - L / 2 * μ ^ 2) * ‖scaledProjectedGradient K μ g x‖ ^ 2 := by
  have hdesc := hJ.apply_le_add_inner_add_div_norm_sq x x_next
  have hlem := inner_scaledProjectedGradient_ge_norm_sq hKne hKcl hK hμ_pos hμ_le g hx
  rw [hstep, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_of_nonneg hμ_pos.le, mul_pow] at hdesc
  have hinner : -(μ * inner ℝ (g x) (scaledProjectedGradient K μ g x)) ≤
      -(μ * ‖scaledProjectedGradient K μ g x‖ ^ 2) :=
    neg_le_neg (mul_le_mul_of_nonneg_left hlem hμ_pos.le)
  linarith

end OneStepDescent

end Papers.arxiv_2501_11745
