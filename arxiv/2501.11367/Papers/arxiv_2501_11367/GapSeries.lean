module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail N. Kolountzakis, Sha Wu,
   "Spectrality of a measure consisting of two line segments", arXiv:2501.11367,
   https://arxiv.org/abs/2501.11367, DOI: https://doi.org/10.1007/s00041-025-10212-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.ThreeCircles
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Analytic Estimates for Gap Dirichlet-Type Series and Three-Circles Propagation

Helper estimates supporting Lemma `\label{l:periodic}` (Section 4) of M. N. Kolountzakis and
S. Wu, *Spectrality of a measure consisting of two line segments* (`arXiv:2501.11367`):

1. Twice integration by parts against `exp (w * ξ)` on `[0, 1]` for `C^3` compactly supported test
   functions (`integral_mul_exp_eq_integral_deriv2`).
2. Half-plane convergence, continuity, holomorphy, and second-derivative formulas for the
   frequency-gap series (`hasDerivAt_tsum_exp_div`, `exp_div_sq_halfPlane_props`).
3. Cauchy second-derivative bound and Hadamard three-circles ball-to-ball propagation
   (`norm_iteratedDeriv2_le_of_differentiableOn_closedBall`, `threeCircles_ball_step`,
   `threeCircles_chain_bound`).

## Source correspondence

* `sticks.tex`:
  * Section 4, Lemma `\label{l:periodic}` (lines 631–649).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2501_11367

section GapSeries

lemma integral_mul_exp_eq_integral_deriv2 {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 3 ψ)
    (hsupp : ∀ ξ ∉ Set.Ioo (0 : ℝ) 1, ψ ξ = 0) {w : ℂ} (hw : w ≠ 0) :
    (∫ ξ in (0 : ℝ)..1, ψ ξ * Complex.exp (w * (ξ : ℂ))) =
      ∫ ξ in (0 : ℝ)..1, deriv (deriv ψ) ξ * (Complex.exp (w * (ξ : ℂ)) / w ^ 2) := by
  have hψ' : ContDiff ℝ ((2 : ℕ) + 1) ψ := hψ
  have hψ_d1 : ContDiff ℝ 2 (deriv ψ) := by simpa using (contDiff_succ_iff_deriv.mp hψ').2
  have hψ_d1' : ContDiff ℝ ((1 : ℕ) + 1) (deriv ψ) := hψ_d1
  have hψ_d2 : ContDiff ℝ 1 (deriv (deriv ψ)) :=
    by simpa using (contDiff_succ_iff_deriv.mp hψ_d1').2
  have hψ0 : ψ 0 = 0 := hsupp 0 (by simp)
  have hψ1 : ψ 1 = 0 := hsupp 1 (by simp)
  have hdψ0 : deriv ψ 0 = 0 := by
    have hev : ψ =ᶠ[𝓝[<] (0 : ℝ)] fun _ ↦ (0 : ℂ) :=
      eventually_nhdsWithin_of_forall fun ξ hξ ↦ hsupp ξ (by simp [le_of_lt hξ])
    have hdw : HasDerivWithinAt ψ 0 (Set.Iio (0 : ℝ)) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Iio (0 : ℝ)) (0 : ℂ)).congr_of_eventuallyEq hev hψ0
    have hdiff : DifferentiableAt ℝ ψ 0 := hψ.contDiffAt.differentiableAt (by norm_num)
    rw [← hdiff.derivWithin (uniqueDiffWithinAt_Iio (0 : ℝ)),
      hdw.derivWithin (uniqueDiffWithinAt_Iio (0 : ℝ))]
  have hdψ1 : deriv ψ 1 = 0 := by
    have hev : ψ =ᶠ[𝓝[>] (1 : ℝ)] fun _ ↦ (0 : ℂ) :=
      eventually_nhdsWithin_of_forall fun ξ hξ ↦ hsupp ξ (by simp [le_of_lt hξ])
    have hdw : HasDerivWithinAt ψ 0 (Set.Ioi (1 : ℝ)) 1 :=
      (hasDerivWithinAt_const (1 : ℝ) (Set.Ioi (1 : ℝ)) (0 : ℂ)).congr_of_eventuallyEq hev hψ1
    have hdiff : DifferentiableAt ℝ ψ 1 := hψ.contDiffAt.differentiableAt (by norm_num)
    rw [← hdiff.derivWithin (uniqueDiffWithinAt_Ioi (1 : ℝ)),
      hdw.derivWithin (uniqueDiffWithinAt_Ioi (1 : ℝ))]
  have hv1 : ∀ ξ : ℝ,
      HasDerivAt (fun x : ℝ ↦ Complex.exp (w * (x : ℂ)) / w) (Complex.exp (w * (ξ : ℂ))) ξ := by
    intro ξ
    have h1 : HasDerivAt (fun x : ℝ ↦ w * (x : ℂ)) w ξ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul w
    have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (w * (x : ℂ)))
        (Complex.exp (w * (ξ : ℂ)) * w) ξ := h1.cexp
    simpa [mul_div_cancel_right₀ _ hw] using h2.div_const w
  have hv2 : ∀ ξ : ℝ,
      HasDerivAt (fun x : ℝ ↦ Complex.exp (w * (x : ℂ)) / w ^ 2)
        (Complex.exp (w * (ξ : ℂ)) / w) ξ := by
    intro ξ
    simpa [sq, div_div] using (hv1 ξ).div_const w
  have step1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := ψ) (v := fun x : ℝ ↦ Complex.exp (w * (x : ℂ)) / w)
    (u' := deriv ψ) (v' := fun x : ℝ ↦ Complex.exp (w * (x : ℂ)))
    (fun ξ _ ↦ (hψ.contDiffAt.differentiableAt (by norm_num)).hasDerivAt)
    (fun ξ _ ↦ hv1 ξ)
    (hψ_d1.continuous.intervalIntegrable 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have step2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := deriv ψ) (v := fun x : ℝ ↦ Complex.exp (w * (x : ℂ)) / w ^ 2)
    (u' := deriv (deriv ψ)) (v' := fun x : ℝ ↦ Complex.exp (w * (x : ℂ)) / w)
    (fun ξ _ ↦ (hψ_d1.contDiffAt.differentiableAt (by norm_num)).hasDerivAt)
    (fun ξ _ ↦ hv2 ξ)
    (hψ_d2.continuous.intervalIntegrable 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [step1, hψ1, hψ0, zero_mul, zero_mul, sub_self, zero_sub,
    step2, hdψ1, hdψ0, zero_mul, zero_mul, sub_self, zero_sub, neg_neg]

lemma hasDerivAt_tsum_exp_div {s : ℕ → ℝ} {δ r₀ : ℝ} (hδ : 0 < δ) (hr₀ : 0 < r₀)
    (hs : ∀ k : ℕ, ((k : ℝ) + 1) * δ ≤ s k) {β : ℂ} (hβ : β ≠ 0)
    {U : Set ℂ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hU_re : ∀ z ∈ U, (β * z).re ≤ -r₀) (z₀ : ℂ) (hz₀ : z₀ ∈ U) :
    (∀ z ∈ U, HasDerivAt
      (fun w : ℂ ↦ ∑' k : ℕ, Complex.exp (β * w * (s k : ℂ)) / (β * (s k : ℂ)) ^ 2)
      (∑' k : ℕ, Complex.exp (β * z * (s k : ℂ)) / (β * (s k : ℂ))) z) ∧
    (∀ z ∈ U, HasDerivAt
      (fun w : ℂ ↦ ∑' k : ℕ, Complex.exp (β * w * (s k : ℂ)) / (β * (s k : ℂ)))
      (∑' k : ℕ, Complex.exp (β * z * (s k : ℂ))) z) ∧
    (∀ z ∈ U, deriv (deriv
      (fun w : ℂ ↦ ∑' k : ℕ, Complex.exp (β * w * (s k : ℂ)) / (β * (s k : ℂ)) ^ 2)) z =
      ∑' k : ℕ, Complex.exp (β * z * (s k : ℂ))) := by
  let r : ℝ := Real.exp (-r₀ * δ)
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hr_sum : Summable fun k : ℕ ↦ r ^ (k + 1) :=
    ((summable_geometric_of_lt_one (Real.exp_nonneg _) hr_lt).comp_injective
      Nat.succ_injective).congr fun k ↦ by dsimp [r]
  have hexp_bound : ∀ (k : ℕ) (z : ℂ), z ∈ U →
      ‖Complex.exp (β * z * (s k : ℂ))‖ ≤ r ^ (k + 1) := by
    intro k z hz
    rw [Complex.norm_exp]
    have hre : (β * z * (s k : ℂ)).re = (β * z).re * s k := by simp
    rw [hre]
    have hsk_pos : 0 < s k := lt_of_lt_of_le (by positivity) (hs k)
    have h1 : (β * z).re * s k ≤ -r₀ * s k :=
      mul_le_mul_of_nonneg_right (hU_re z hz) hsk_pos.le
    have h2 : -r₀ * s k ≤ -r₀ * (((k : ℝ) + 1) * δ) :=
      mul_le_mul_of_nonpos_left (hs k) (by linarith)
    calc Real.exp ((β * z).re * s k)
        ≤ Real.exp ((-r₀ * δ) * (((k + 1 : ℕ) : ℝ))) := by
          refine Real.exp_le_exp.mpr ?_; push_cast; linarith
      _ = r ^ (k + 1) := by dsimp [r]; rw [← Real.exp_nat_mul]; ring_nf
  have hβs_norm : ∀ k : ℕ, ‖β‖ * δ ≤ ‖β * (s k : ℂ)‖ := by
    intro k
    have hsk_pos : 0 < s k := lt_of_lt_of_le (by positivity) (hs k)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsk_pos.le]
    exact mul_le_mul_of_nonneg_left (le_trans (by nlinarith) (hs k)) (norm_nonneg β)
  have hβs_pos : 0 < ‖β‖ * δ := mul_pos (norm_pos_iff.mpr hβ) hδ
  have hd_h1 : ∀ (k : ℕ) (z : ℂ),
      HasDerivAt (fun w : ℂ ↦ Complex.exp (β * w * (s k : ℂ)) / (β * (s k : ℂ)))
        (Complex.exp (β * z * (s k : ℂ))) z := by
    intro k z
    have hsk_ne : (β * (s k : ℂ)) ≠ 0 := by
      rw [← norm_ne_zero_iff]; linarith [hβs_norm k]
    have h1 : HasDerivAt (fun w : ℂ ↦ β * w * (s k : ℂ)) (β * (s k : ℂ)) z := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        ((hasDerivAt_id z).const_mul β).mul_const (s k : ℂ)
    simpa [mul_div_cancel_right₀ _ hsk_ne] using h1.cexp.div_const (β * (s k : ℂ))
  have hd_h0 : ∀ (k : ℕ) (z : ℂ),
      HasDerivAt (fun w : ℂ ↦ Complex.exp (β * w * (s k : ℂ)) / (β * (s k : ℂ)) ^ 2)
        (Complex.exp (β * z * (s k : ℂ)) / (β * (s k : ℂ))) z := by
    intro k z
    simpa [sq, div_div] using (hd_h1 k z).div_const (β * (s k : ℂ))
  have hsum0_z₀ : Summable fun k : ℕ ↦
      Complex.exp (β * z₀ * (s k : ℂ)) / (β * (s k : ℂ)) ^ 2 := by
    refine Summable.of_norm_bounded (hr_sum.mul_left (1 / (‖β‖ * δ) ^ 2)) fun k ↦ ?_
    rw [norm_div, norm_pow]
    have h1 : (‖β‖ * δ) ^ 2 ≤ ‖β * (s k : ℂ)‖ ^ 2 :=
      pow_le_pow_left₀ hβs_pos.le (hβs_norm k) 2
    calc ‖Complex.exp (β * z₀ * (s k : ℂ))‖ / ‖β * (s k : ℂ)‖ ^ 2
        ≤ r ^ (k + 1) / (‖β‖ * δ) ^ 2 :=
          div_le_div₀ (by positivity) (hexp_bound k z₀ hz₀) (sq_pos_of_pos hβs_pos) h1
      _ = (1 / (‖β‖ * δ) ^ 2) * r ^ (k + 1) := by ring
  have hsum1_z₀ : Summable fun k : ℕ ↦
      Complex.exp (β * z₀ * (s k : ℂ)) / (β * (s k : ℂ)) := by
    refine Summable.of_norm_bounded (hr_sum.mul_left (1 / (‖β‖ * δ))) fun k ↦ ?_
    rw [norm_div]
    calc ‖Complex.exp (β * z₀ * (s k : ℂ))‖ / ‖β * (s k : ℂ)‖
        ≤ r ^ (k + 1) / (‖β‖ * δ) :=
          div_le_div₀ (by positivity) (hexp_bound k z₀ hz₀) hβs_pos (hβs_norm k)
      _ = (1 / (‖β‖ * δ)) * r ^ (k + 1) := by ring
  have hdiff0 : ∀ z ∈ U, HasDerivAt
      (fun w : ℂ ↦ ∑' k : ℕ, Complex.exp (β * w * (s k : ℂ)) / (β * (s k : ℂ)) ^ 2)
      (∑' k : ℕ, Complex.exp (β * z * (s k : ℂ)) / (β * (s k : ℂ))) z := by
    intro z hz
    refine hasDerivAt_tsum_of_isPreconnected (hr_sum.mul_left (1 / (‖β‖ * δ)))
      hU_open hU_conv.isPreconnected (fun k y _ ↦ hd_h0 k y)
      (fun k y hy ↦ ?_) hz₀ hsum0_z₀ hz
    rw [norm_div]
    calc ‖Complex.exp (β * y * (s k : ℂ))‖ / ‖β * (s k : ℂ)‖
        ≤ r ^ (k + 1) / (‖β‖ * δ) :=
          div_le_div₀ (by positivity) (hexp_bound k y hy) hβs_pos (hβs_norm k)
      _ = (1 / (‖β‖ * δ)) * r ^ (k + 1) := by ring
  have hdiff1 : ∀ z ∈ U, HasDerivAt
      (fun w : ℂ ↦ ∑' k : ℕ, Complex.exp (β * w * (s k : ℂ)) / (β * (s k : ℂ)))
      (∑' k : ℕ, Complex.exp (β * z * (s k : ℂ))) z :=
    fun z hz ↦ hasDerivAt_tsum_of_isPreconnected hr_sum hU_open hU_conv.isPreconnected
      (fun k y _ ↦ hd_h1 k y) (fun k y hy ↦ hexp_bound k y hy) hz₀ hsum1_z₀ hz
  refine ⟨hdiff0, hdiff1, fun z hz ↦ ?_⟩
  have hev : (deriv
      (fun w : ℂ ↦ ∑' k : ℕ, Complex.exp (β * w * (s k : ℂ)) / (β * (s k : ℂ)) ^ 2)) =ᶠ[𝓝 z]
      (fun w : ℂ ↦ ∑' k : ℕ, Complex.exp (β * w * (s k : ℂ)) / (β * (s k : ℂ))) :=
    Filter.eventuallyEq_of_mem (hU_open.mem_nhds hz) fun w hw ↦ (hdiff0 w hw).deriv
  rw [hev.deriv_eq, (hdiff1 z hz).deriv]

lemma norm_iteratedDeriv2_le_of_differentiableOn_closedBall {Φ : ℂ → ℂ} {c : ℂ}
    {R M : ℝ} (hR : 0 < R) (_hM : 0 ≤ M)
    (hΦ_diff : DifferentiableOn ℂ Φ (Metric.closedBall c R))
    (hΦ_bound : ∀ w ∈ Metric.sphere c R, ‖Φ w‖ ≤ M) :
    ‖iteratedDeriv 2 Φ c‖ ≤ 2 * M / R ^ 2 := by
  have hc := hΦ_diff.circleIntegral_one_div_sub_pow_smul 2 (Metric.mem_ball_self hR)
  have hint_le : ‖∮ z in C(c, R), (1 / (z - c) ^ (2 + 1)) • Φ z‖ ≤
      2 * Real.pi * R * (M / R ^ 3) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hR.le fun z hz ↦ ?_
    have hzc : ‖z - c‖ = R := mem_sphere_iff_norm.mp hz
    rw [norm_smul, norm_div, norm_one, norm_pow, hzc, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (hΦ_bound z hz) (by positivity)
  rw [hc, norm_smul] at hint_le
  have hpref : ‖(2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ).factorial : ℂ))‖ = Real.pi := by
    simp [Nat.factorial]
  rw [hpref] at hint_le
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrhs : 2 * Real.pi * R * (M / R ^ 3) = Real.pi * (2 * M / R ^ 2) := by
    field_simp [hR.ne']
  rw [hrhs] at hint_le
  exact le_of_mul_le_mul_left hint_le hpi

lemma threeCircles_ball_step {Ψ : ℂ → ℂ} {c₁ c₂ : ℂ} (hc : ‖c₂ - c₁‖ = 1 / 8)
    {A₁ B : ℝ} (hA₁ : 0 < A₁) (hA₁B : A₁ ≤ B)
    (hΨ_diff : DifferentiableOn ℂ Ψ (Metric.closedBall c₁ (3 / 8)))
    (hΨ_inner : ∀ w ∈ Metric.closedBall c₁ (1 / 8), ‖Ψ w‖ ≤ A₁)
    (hΨ_outer : ∀ w ∈ Metric.closedBall c₁ (3 / 8), ‖Ψ w‖ ≤ B) :
    let θ₀ : ℝ := Complex.annulusExponent (1 / 8) (3 / 8) (1 / 4)
    0 < θ₀ ∧ θ₀ < 1 ∧
    ∀ w ∈ Metric.closedBall c₂ (1 / 8), ‖Ψ w‖ ≤ A₁ ^ (1 - θ₀) * B ^ θ₀ := by
  dsimp only
  set θ₀ : ℝ := Complex.annulusExponent (1 / 8) (3 / 8) (1 / 4)
  have hθ₀_eq : θ₀ = (Real.log (1 / 4) - Real.log (1 / 8)) /
      (Real.log (3 / 8) - Real.log (1 / 8)) :=
    Complex.annulusExponent_eq_sub_div_sub (by norm_num) (by norm_num) (by norm_num)
  have hlog1 : Real.log (1 / 8) < Real.log (1 / 4) := Real.log_lt_log (by norm_num) (by norm_num)
  have hlog2 : Real.log (1 / 4) < Real.log (3 / 8) := Real.log_lt_log (by norm_num) (by norm_num)
  have hθ₀_pos : 0 < θ₀ := by rw [hθ₀_eq]; exact div_pos (by linarith) (by linarith)
  have hθ₀_lt : θ₀ < 1 := by rw [hθ₀_eq, div_lt_one (by linarith)]; linarith
  have hB_pos : 0 < B := lt_of_lt_of_le hA₁ hA₁B
  have hAB_le : A₁ / B ≤ 1 := (div_le_one hB_pos).mpr hA₁B
  have hAB_pos : 0 < A₁ / B := div_pos hA₁ hB_pos
  refine ⟨hθ₀_pos, hθ₀_lt, fun w hw ↦ ?_⟩
  have hwc₂ : ‖w - c₂‖ ≤ 1 / 8 := mem_closedBall_iff_norm.mp hw
  have hwc₁_le : ‖w - c₁‖ ≤ 1 / 4 := by
    calc ‖w - c₁‖ = ‖(w - c₂) + (c₂ - c₁)‖ := by ring_nf
      _ ≤ ‖w - c₂‖ + ‖c₂ - c₁‖ := norm_add_le _ _
      _ ≤ 1 / 8 + 1 / 8 := by linarith
      _ = 1 / 4 := by norm_num
  by_cases h_in : ‖w - c₁‖ ≤ 1 / 8
  · have h1 := hΨ_inner w (mem_closedBall_iff_norm.mpr h_in)
    have h2 : A₁ ≤ A₁ ^ (1 - θ₀) * B ^ θ₀ := by
      have hpow : (A₁ / B) ^ (1 : ℝ) ≤ (A₁ / B) ^ (1 - θ₀) :=
        Real.rpow_le_rpow_of_exponent_ge hAB_pos hAB_le (by linarith)
      rw [Real.rpow_one, Real.div_rpow hA₁.le hB_pos.le,
        div_le_div_iff₀ hB_pos (Real.rpow_pos_of_pos hB_pos _)] at hpow
      have hB1 : B ^ (1 : ℝ) = B ^ (1 - θ₀) * B ^ θ₀ := by
        rw [← Real.rpow_add hB_pos]; ring_nf
      rw [Real.rpow_one] at hB1
      nlinarith [Real.rpow_pos_of_pos hB_pos θ₀]
    exact le_trans h1 h2
  · push Not at h_in
    have hw_ann : w ∈ c₁.closedAnnulusAt (1 / 8) (3 / 8) :=
      Complex.mem_closedAnnulusAt.mpr ⟨h_in.le, by linarith⟩
    have hsub_ann : c₁.closedAnnulusAt (1 / 8) (3 / 8) ⊆ Metric.closedBall c₁ (3 / 8) := fun z hz ↦
      mem_closedBall_iff_norm.mpr (Complex.mem_closedAnnulusAt.mp hz).2
    have hsub_open : c₁.openAnnulusAt (1 / 8) (3 / 8) ⊆ Metric.closedBall c₁ (3 / 8) := fun z hz ↦
      mem_closedBall_iff_norm.mpr (Complex.mem_openAnnulusAt.mp hz).2.le
    have htc := Complex.norm_le_rpow_annulusExponent (by norm_num : (0 : ℝ) < 1 / 8)
      (by norm_num : (1 / 8 : ℝ) < 3 / 8)
      (hΨ_diff.continuousOn.mono hsub_ann)
      (hΨ_diff.mono hsub_open)
      (fun z hz ↦ hΨ_inner z (Metric.sphere_subset_closedBall hz))
      (fun z hz ↦ hΨ_outer z (Metric.sphere_subset_closedBall hz))
      hw_ann
    set θ_w : ℝ := Complex.annulusExponent (1 / 8) (3 / 8) ‖w - c₁‖
    have hθw_le : θ_w ≤ θ₀ := by
      dsimp [θ_w]
      rw [Complex.annulusExponent_eq_sub_div_sub (by norm_num) (by norm_num) (by linarith),
        hθ₀_eq]
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      exact sub_le_sub_right (Real.log_le_log (by linarith) hwc₁_le) _
    have hpow : (A₁ / B) ^ (1 - θ_w) ≤ (A₁ / B) ^ (1 - θ₀) :=
      Real.rpow_le_rpow_of_exponent_ge hAB_pos hAB_le (by linarith)
    rw [Real.div_rpow hA₁.le hB_pos.le, Real.div_rpow hA₁.le hB_pos.le,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hB_pos _) (Real.rpow_pos_of_pos hB_pos _)] at hpow
    have hB_eq : B ^ (1 - θ_w) * B ^ θ_w = B ^ (1 - θ₀) * B ^ θ₀ := by
      rw [← Real.rpow_add hB_pos, ← Real.rpow_add hB_pos]; ring_nf
    have hmul_le : A₁ ^ (1 - θ_w) * B ^ θ_w ≤ A₁ ^ (1 - θ₀) * B ^ θ₀ := by
      have hpos1 : 0 < B ^ (1 - θ_w) := Real.rpow_pos_of_pos hB_pos _
      have hpos2 : 0 < B ^ (1 - θ₀) := Real.rpow_pos_of_pos hB_pos _
      have hstep := mul_le_mul_of_nonneg_right hpow
        (mul_nonneg (Real.rpow_pos_of_pos hB_pos θ_w).le (Real.rpow_pos_of_pos hB_pos θ₀).le)
      have h1 : A₁ ^ (1 - θ_w) * B ^ (1 - θ₀) * (B ^ θ_w * B ^ θ₀) =
          (A₁ ^ (1 - θ_w) * B ^ θ_w) * (B ^ (1 - θ₀) * B ^ θ₀) := by ring
      have h2 : A₁ ^ (1 - θ₀) * B ^ (1 - θ_w) * (B ^ θ_w * B ^ θ₀) =
          (A₁ ^ (1 - θ₀) * B ^ θ₀) * (B ^ (1 - θ_w) * B ^ θ_w) := by ring
      rw [h1, h2, ← hB_eq] at hstep
      exact le_of_mul_le_mul_right hstep (mul_pos hpos1 (Real.rpow_pos_of_pos hB_pos θ_w))
    exact le_trans htc hmul_le

lemma exp_div_sq_halfPlane_props {s : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ k : ℕ, ((k : ℝ) + 1) * δ ≤ s k) {β : ℂ} (hβ_norm : ‖β‖ = 2 * Real.pi)
    (hβ_re : β.re = 0) :
    let F : ℂ → ℂ := fun z ↦ ∑' k : ℕ, Complex.exp (β * z * (s k : ℂ)) / (β * (s k : ℂ)) ^ 2
    let C₁ : ℝ := (1 / (4 * Real.pi ^ 2 * δ ^ 2)) * ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2
    (∀ z : ℂ, (β * z).re ≤ 0 →
      Summable fun k : ℕ ↦ Complex.exp (β * z * (s k : ℂ)) / (β * (s k : ℂ)) ^ 2) ∧
    (∀ z : ℂ, (β * z).re ≤ 0 → ‖F z‖ ≤ C₁) ∧
    ContinuousOn F {z : ℂ | (β * z).re ≤ 0} ∧
    DifferentiableOn ℂ F {z : ℂ | (β * z).re < 0} ∧
    (∀ z : ℂ, (β * z).re < 0 → deriv (deriv F) z = ∑' k : ℕ, Complex.exp (β * z * (s k : ℂ))) ∧
    (∀ (ψ : ℝ → ℂ), ContDiff ℝ 3 ψ → (∀ ξ ∉ Set.Ioo (0 : ℝ) 1, ψ ξ = 0) →
      (Summable fun k : ℕ ↦ ∫ ξ in (0 : ℝ)..1, ψ ξ * Complex.exp (β * (ξ : ℂ) * (s k : ℂ))) ∧
      (∫ ξ in (0 : ℝ)..1, deriv (deriv ψ) ξ * F (ξ : ℂ)) =
        ∑' k : ℕ, ∫ ξ in (0 : ℝ)..1, ψ ξ * Complex.exp (β * (ξ : ℂ) * (s k : ℂ))) := by
  dsimp only
  have hβ_ne : β ≠ 0 := by rw [← norm_ne_zero_iff, hβ_norm]; positivity
  have hsum_inv_sq : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2 := by
    have h := ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)).comp_injective
      Nat.succ_injective
    refine h.congr fun k ↦ ?_; simp [Nat.cast_add]
  let u : ℕ → ℝ := fun k ↦ (1 / (4 * Real.pi ^ 2 * δ ^ 2)) * (1 / ((k : ℝ) + 1) ^ 2)
  have hu_sum : Summable u := hsum_inv_sq.mul_left _
  have hu_tsum : ∑' k : ℕ, u k =
      (1 / (4 * Real.pi ^ 2 * δ ^ 2)) * ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 := tsum_mul_left
  have hterm_le : ∀ (k : ℕ) (z : ℂ), (β * z).re ≤ 0 →
      ‖Complex.exp (β * z * (s k : ℂ)) / (β * (s k : ℂ)) ^ 2‖ ≤ u k := by
    intro k z hz
    have hsk_pos : 0 < s k := lt_of_lt_of_le (by positivity) (hs k)
    have hnum : ‖Complex.exp (β * z * (s k : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, mul_comm, Complex.re_ofReal_mul, mul_comm]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hz hsk_pos.le)
    have hden : 4 * Real.pi ^ 2 * δ ^ 2 * ((k : ℝ) + 1) ^ 2 ≤ ‖(β * (s k : ℂ)) ^ 2‖ := by
      have hsq : (((k : ℝ) + 1) * δ) ^ 2 ≤ (s k) ^ 2 := pow_le_pow_left₀ (by positivity) (hs k) 2
      have hrew : 4 * Real.pi ^ 2 * δ ^ 2 * ((k : ℝ) + 1) ^ 2 =
          (2 * Real.pi) ^ 2 * (((k : ℝ) + 1) * δ) ^ 2 := by ring
      rw [norm_pow, norm_mul, hβ_norm, Complex.norm_real, Real.norm_of_nonneg hsk_pos.le,
        mul_pow, hrew]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    rw [norm_div]
    calc ‖Complex.exp (β * z * (s k : ℂ))‖ / ‖(β * (s k : ℂ)) ^ 2‖
        ≤ 1 / (4 * Real.pi ^ 2 * δ ^ 2 * ((k : ℝ) + 1) ^ 2) :=
          div_le_div₀ zero_le_one hnum (by positivity) hden
      _ = u k := by dsimp [u]; field_simp
  have hsumm : ∀ z : ℂ, (β * z).re ≤ 0 →
      Summable fun k : ℕ ↦ Complex.exp (β * z * (s k : ℂ)) / (β * (s k : ℂ)) ^ 2 :=
    fun z hz ↦ hu_sum.of_norm_bounded (hterm_le · z hz)
  have hnorm_le : ∀ z : ℂ, (β * z).re ≤ 0 →
      ‖∑' k : ℕ, Complex.exp (β * z * (s k : ℂ)) / (β * (s k : ℂ)) ^ 2‖ ≤
        (1 / (4 * Real.pi ^ 2 * δ ^ 2)) * ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 := fun z hz ↦ by
    rw [← hu_tsum]
    exact (norm_tsum_le_tsum_norm (hsumm z hz).norm).trans
      ((hsumm z hz).norm.tsum_le_tsum (hterm_le · z hz) hu_sum)
  have hcont : ContinuousOn
      (fun z ↦ ∑' k : ℕ, Complex.exp (β * z * (s k : ℂ)) / (β * (s k : ℂ)) ^ 2)
      {z : ℂ | (β * z).re ≤ 0} :=
    continuousOn_tsum (fun _ ↦ (by fun_prop : Continuous _).continuousOn) hu_sum hterm_le
  have hholo_and_d2 :
      DifferentiableOn ℂ
        (fun z ↦ ∑' k : ℕ, Complex.exp (β * z * (s k : ℂ)) / (β * (s k : ℂ)) ^ 2)
        {z : ℂ | (β * z).re < 0} ∧
      ∀ z : ℂ, (β * z).re < 0 →
        deriv (deriv (fun w ↦ ∑' k : ℕ, Complex.exp (β * w * (s k : ℂ)) / (β * (s k : ℂ)) ^ 2)) z =
          ∑' k : ℕ, Complex.exp (β * z * (s k : ℂ)) := by
    have hloc : ∀ z : ℂ, (β * z).re < 0 →
        DifferentiableAt ℂ
          (fun w ↦ ∑' k : ℕ, Complex.exp (β * w * (s k : ℂ)) / (β * (s k : ℂ)) ^ 2) z ∧
        deriv (deriv (fun w ↦ ∑' k : ℕ, Complex.exp (β * w * (s k : ℂ)) / (β * (s k : ℂ)) ^ 2)) z =
          ∑' k : ℕ, Complex.exp (β * z * (s k : ℂ)) := by
      intro z hz
      let r₀ : ℝ := -((β * z).re) / 2
      have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
      let U : Set ℂ := {w : ℂ | (β * w).re < -r₀}
      have hU_open : IsOpen U := isOpen_lt
        (Complex.continuous_re.comp (continuous_const.mul continuous_id)) continuous_const
      have hU_conv : Convex ℝ U := by
        intro x hx y hy a b ha hb hab
        change (β * (a • x + b • y)).re < -r₀
        have hx' : (β * x).re < -r₀ := hx
        have hy' : (β * y).re < -r₀ := hy
        have hlin : (β * (a • x + b • y)).re = a * (β * x).re + b * (β * y).re := by
          simp [Complex.mul_re, Complex.add_re, Complex.real_smul]; ring
        rw [hlin]
        by_cases ha0 : a = 0
        · subst ha0; simp only [zero_mul, zero_add] at hab ⊢; subst hab; simpa using hy'
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have h1 : a * (β * x).re < a * (-r₀) := mul_lt_mul_of_pos_left hx' ha_pos
          have h2 : b * (β * y).re ≤ b * (-r₀) := mul_le_mul_of_nonneg_left hy'.le hb
          nlinarith [show a * (-r₀) + b * (-r₀) = -r₀ by linear_combination hab * (-r₀)]
      have hU_re : ∀ w ∈ U, (β * w).re ≤ -r₀ := fun _ hw ↦ le_of_lt hw
      have hzU : z ∈ U := by change (β * z).re < -r₀; dsimp [r₀]; linarith
      have hd := hasDerivAt_tsum_exp_div hδ hr₀ hs hβ_ne hU_open hU_conv hU_re z hzU
      exact ⟨(hd.1 z hzU).differentiableAt, hd.2.2 z hzU⟩
    exact ⟨fun z hz ↦ (hloc z hz).1.differentiableWithinAt, fun z hz ↦ (hloc z hz).2⟩
  refine ⟨hsumm, hnorm_le, hcont, hholo_and_d2.1, hholo_and_d2.2, fun ψ hψ hsupp ↦ ?_⟩
  have hψ' : ContDiff ℝ ((2 : ℕ) + 1) ψ := hψ
  have hψ_d1 : ContDiff ℝ 2 (deriv ψ) := by simpa using (contDiff_succ_iff_deriv.mp hψ').2
  have hψ_d1' : ContDiff ℝ ((1 : ℕ) + 1) (deriv ψ) := hψ_d1
  have hψ_d2 : ContDiff ℝ 1 (deriv (deriv ψ)) :=
    by simpa using (contDiff_succ_iff_deriv.mp hψ_d1').2
  have hre0 : ∀ ξ : ℝ, (β * (ξ : ℂ)).re ≤ 0 := fun ξ ↦ by
    rw [mul_comm, Complex.re_ofReal_mul, hβ_re, mul_zero]
  have hibp_k : ∀ k : ℕ,
      (∫ ξ in (0 : ℝ)..1, deriv (deriv ψ) ξ *
        (Complex.exp (β * (ξ : ℂ) * (s k : ℂ)) / (β * (s k : ℂ)) ^ 2)) =
      ∫ ξ in (0 : ℝ)..1, ψ ξ * Complex.exp (β * (ξ : ℂ) * (s k : ℂ)) := by
    intro k
    have hsk_pos : 0 < s k := lt_of_lt_of_le (by positivity) (hs k)
    have hw : β * (s k : ℂ) ≠ 0 := mul_ne_zero hβ_ne (Complex.ofReal_ne_zero.mpr hsk_pos.ne')
    have hibp := integral_mul_exp_eq_integral_deriv2 hψ hsupp hw
    have hcongr1 : (fun ξ : ℝ ↦ deriv (deriv ψ) ξ *
        (Complex.exp (β * (ξ : ℂ) * (s k : ℂ)) / (β * (s k : ℂ)) ^ 2)) =
        fun ξ : ℝ ↦ deriv (deriv ψ) ξ *
          (Complex.exp ((β * (s k : ℂ)) * (ξ : ℂ)) / (β * (s k : ℂ)) ^ 2) := by
      ext ξ; ring_nf
    have hcongr2 : (fun ξ : ℝ ↦ ψ ξ * Complex.exp (β * (ξ : ℂ) * (s k : ℂ))) =
        fun ξ : ℝ ↦ ψ ξ * Complex.exp ((β * (s k : ℂ)) * (ξ : ℂ)) := by
      ext ξ; ring_nf
    rw [hcongr1, hcongr2, ← hibp]
  have hsumm_int : Summable fun k : ℕ ↦
      ∫ ξ in (0 : ℝ)..1, ψ ξ * Complex.exp (β * (ξ : ℂ) * (s k : ℂ)) := by
    let M₂ : ℝ := ∫ ξ in (0 : ℝ)..1, ‖deriv (deriv ψ) ξ‖
    refine (hu_sum.mul_left M₂).of_norm_bounded fun k ↦ ?_
    rw [← hibp_k k]
    calc ‖∫ ξ in (0 : ℝ)..1, deriv (deriv ψ) ξ *
          (Complex.exp (β * (ξ : ℂ) * (s k : ℂ)) / (β * (s k : ℂ)) ^ 2)‖
        ≤ ∫ ξ in (0 : ℝ)..1, ‖deriv (deriv ψ) ξ *
            (Complex.exp (β * (ξ : ℂ) * (s k : ℂ)) / (β * (s k : ℂ)) ^ 2)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ ξ in (0 : ℝ)..1, ‖deriv (deriv ψ) ξ‖ * u k := by
          refine intervalIntegral.integral_mono_on zero_le_one
            ((hψ_d2.continuous.mul (by fun_prop)).norm.intervalIntegrable 0 1)
            ((hψ_d2.continuous.norm.mul continuous_const).intervalIntegrable 0 1) fun ξ _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hterm_le k ξ (hre0 ξ)) (norm_nonneg _)
      _ = M₂ * u k := intervalIntegral.integral_mul_const _ _
  refine ⟨hsumm_int, ?_⟩
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  have hcongr : (fun ξ : ℝ ↦ deriv (deriv ψ) ξ *
      ∑' k : ℕ, Complex.exp (β * (ξ : ℂ) * (s k : ℂ)) / (β * (s k : ℂ)) ^ 2) =
      fun ξ : ℝ ↦ ∑' k : ℕ, deriv (deriv ψ) ξ *
        (Complex.exp (β * (ξ : ℂ) * (s k : ℂ)) / (β * (s k : ℂ)) ^ 2) := by
    ext ξ; exact tsum_mul_left.symm
  rw [hcongr]
  have hint_tsum := MeasureTheory.integral_tsum (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
    (fun k ↦ (hψ_d2.continuous.mul (by fun_prop : Continuous fun ξ : ℝ ↦
      Complex.exp (β * (ξ : ℂ) * (s k : ℂ)) / (β * (s k : ℂ)) ^ 2)).aestronglyMeasurable) ?_
  · dsimp only [Pi.mul_apply] at hint_tsum
    rw [hint_tsum]
    refine tsum_congr fun k ↦ ?_
    have h1 := hibp_k k
    simp_rw [intervalIntegral.integral_of_le zero_le_one] at h1
    exact h1
  · have hdom : ∀ k : ℕ,
        (∫⁻ ξ in Set.Ioc (0 : ℝ) 1, ‖deriv (deriv ψ) ξ *
          (Complex.exp (β * (ξ : ℂ) * (s k : ℂ)) / (β * (s k : ℂ)) ^ 2)‖ₑ) ≤
        (∫⁻ ξ in Set.Ioc (0 : ℝ) 1, ‖deriv (deriv ψ) ξ‖ₑ) * ENNReal.ofReal (u k) := by
      intro k
      rw [← lintegral_mul_const _ (hψ_d2.continuous.eNorm.measurable)]
      refine lintegral_mono fun ξ ↦ ?_
      rw [eNorm_mul, ← ofReal_norm, ← ofReal_norm]
      gcongr
      exact hterm_le k ξ (hre0 ξ)
    have hint_d2 : (∫⁻ ξ in Set.Ioc (0 : ℝ) 1, ‖deriv (deriv ψ) ξ‖ₑ) ≠ ⊤ :=
      (hψ_d2.continuous.integrableOn_Ioc).2.ne
    have hsum_top : (∑' k : ℕ, (∫⁻ ξ in Set.Ioc (0 : ℝ) 1, ‖deriv (deriv ψ) ξ‖ₑ) *
        ENNReal.ofReal (u k)) ≠ ⊤ := by
      rw [ENNReal.tsum_mul_left]
      refine ENNReal.mul_ne_top hint_d2 ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by dsimp [u]; positivity) hu_sum]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hsum_top (tsum_le_tsum hdom)

lemma threeCircles_chain_bound {Ψ : ℂ → ℂ} {σ Y A₀ B_hi : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hY : 1 ≤ Y) (hA₀ : 0 < A₀) (hA₀B : A₀ ≤ B_hi)
    (hΨ_holo : DifferentiableOn ℂ Ψ (Set.Ioo (0 : ℝ) 1 ×ℂ Set.Ioo (-(Y + 1)) (Y + 1)))
    (hΨ_B : ∀ z : ℂ,
      Metric.closedBall z (1 / 16) ⊆ (Set.Ioo (0 : ℝ) 1 ×ℂ Set.Ioo (-(Y + 1)) (Y + 1)) →
      ‖Ψ z‖ ≤ B_hi)
    (hΨ_top : ∀ w ∈
      Metric.closedBall ((1 / 2 : ℂ) + Complex.I * (σ : ℂ) * ((1 / 2 : ℝ) : ℂ)) (1 / 8),
      ‖Ψ w‖ ≤ A₀) :
    let θ₀ : ℝ := Complex.annulusExponent (1 / 8) (3 / 8) (1 / 4)
    let K : ℕ := ⌈8 * (Y + 1 / 2)⌉₊
    ‖Ψ ((1 / 2 : ℂ) - Complex.I * (σ : ℂ) * (Y : ℂ))‖ ≤
      B_hi * (A₀ / B_hi) ^ ((1 - θ₀) ^ K) := by
  dsimp only
  set θ₀ : ℝ := Complex.annulusExponent (1 / 8) (3 / 8) (1 / 4)
  set K : ℕ := ⌈8 * (Y + 1 / 2)⌉₊
  have hθ₀_lt : θ₀ < 1 := by
    have hθ₀_eq : θ₀ = (Real.log (1 / 4) - Real.log (1 / 8)) /
        (Real.log (3 / 8) - Real.log (1 / 8)) :=
      Complex.annulusExponent_eq_sub_div_sub (by norm_num) (by norm_num) (by norm_num)
    have hlog1 : Real.log (1 / 8) < Real.log (1 / 4) := Real.log_lt_log (by norm_num) (by norm_num)
    have hlog2 : Real.log (1 / 4) < Real.log (3 / 8) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [hθ₀_eq, div_lt_one (by linarith)]; linarith
  have hB_pos : 0 < B_hi := lt_of_lt_of_le hA₀ hA₀B
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let y_step : ℕ → ℝ := fun k ↦ 1 / 2 - (k : ℝ) * (1 / 8)
  let c_pt : ℕ → ℂ := fun k ↦ (1 / 2 : ℂ) + Complex.I * (σ : ℂ) * (y_step k : ℂ)
  have hc_diff : ∀ k : ℕ, ‖c_pt (k + 1) - c_pt k‖ = 1 / 8 := fun k ↦ by
    have h1 : c_pt (k + 1) - c_pt k = Complex.I * (σ : ℂ) * (-(1 / 8 : ℝ) : ℂ) := by
      dsimp [c_pt, y_step]; push_cast; ring
    rw [h1, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, hσ_abs,
      norm_neg, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hc_outer : ∀ k ≤ K, ∀ w ∈ Metric.closedBall (c_pt k) (3 / 8),
      Metric.closedBall w (1 / 16) ⊆ (Set.Ioo (0 : ℝ) 1 ×ℂ Set.Ioo (-(Y + 1)) (Y + 1)) := by
    intro k hk w hw z hz
    have hK_lt : (K : ℝ) < 8 * (Y + 1 / 2) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hk_le : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hk
    have hyk_lo : -Y - 1 / 8 < y_step k := by dsimp [y_step]; linarith
    have hyk_hi : y_step k ≤ 1 / 2 := by dsimp [y_step]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hzc : ‖z - c_pt k‖ ≤ 7 / 16 := by
      calc ‖z - c_pt k‖ = ‖(z - w) + (w - c_pt k)‖ := by ring_nf
        _ ≤ ‖z - w‖ + ‖w - c_pt k‖ := norm_add_le _ _
        _ ≤ 1 / 16 + 3 / 8 :=
            add_le_add (mem_closedBall_iff_norm.mp hz) (mem_closedBall_iff_norm.mp hw)
        _ = 7 / 16 := by norm_num
    have hre_abs : |z.re - 1 / 2| ≤ 7 / 16 := by
      have h1 : (z - c_pt k).re = z.re - 1 / 2 := by dsimp [c_pt]; simp
      rw [← h1]; exact (Complex.abs_re_le_norm _).trans hzc
    have him_abs : |σ * z.im - y_step k| ≤ 7 / 16 := by
      have h1 : (z - c_pt k).im = z.im - σ * y_step k := by dsimp [c_pt]; simp
      have h2 : |z.im - σ * y_step k| ≤ 7 / 16 :=
        by rw [← h1]; exact (Complex.abs_im_le_norm _).trans hzc
      have h3 : σ * z.im - y_step k = σ * (z.im - σ * y_step k) := by
        calc σ * z.im - y_step k = σ * z.im - σ ^ 2 * y_step k := by rw [hσ_sq]; ring
          _ = σ * (z.im - σ * y_step k) := by ring
      rw [h3, abs_mul, hσ_abs, one_mul]; exact h2
    rw [abs_le] at hre_abs him_abs
    refine Complex.mem_reProdIm.mpr ⟨⟨by linarith, by linarith⟩, ?_⟩
    rcases hσ with rfl | rfl <;> constructor <;> linarith
  have hstep_ind : ∀ k ≤ K, ∀ w ∈ Metric.closedBall (c_pt k) (1 / 8),
      ‖Ψ w‖ ≤ A₀ ^ ((1 - θ₀) ^ k) * B_hi ^ (1 - (1 - θ₀) ^ k) := by
    intro k
    induction k with
    | zero =>
      intro _ w hw
      simp only [pow_zero, sub_self, Real.rpow_one, Real.rpow_zero, mul_one]
      exact hΨ_top w (by simpa [c_pt, y_step] using hw)
    | succ k ih =>
      intro hk w hw
      have hk_le : k ≤ K := Nat.le_of_succ_le hk
      set A_k : ℝ := A₀ ^ ((1 - θ₀) ^ k) * B_hi ^ (1 - (1 - θ₀) ^ k)
      have hAk_pos : 0 < A_k :=
        mul_pos (Real.rpow_pos_of_pos hA₀ _) (Real.rpow_pos_of_pos hB_pos _)
      have hAk_le_B : A_k ≤ B_hi := by
        have hAB : A₀ / B_hi ≤ 1 := (div_le_one hB_pos).mpr hA₀B
        have hpow : (A₀ / B_hi) ^ ((1 - θ₀) ^ k) ≤ 1 :=
          Real.rpow_le_one (div_nonneg hA₀.le hB_pos.le) hAB (pow_nonneg (by linarith) k)
        rw [Real.div_rpow hA₀.le hB_pos.le,
          div_le_one (Real.rpow_pos_of_pos hB_pos _)] at hpow
        have hB1 : B_hi ^ ((1 - θ₀) ^ k) * B_hi ^ (1 - (1 - θ₀) ^ k) = B_hi := by
          rw [← Real.rpow_add hB_pos]; simp
        nlinarith [Real.rpow_pos_of_pos hB_pos (1 - (1 - θ₀) ^ k)]
      have hΨ_diff_k : DifferentiableOn ℂ Ψ (Metric.closedBall (c_pt k) (3 / 8)) :=
        hΨ_holo.mono fun z hz ↦ hc_outer k hk_le z hz (Metric.mem_closedBall_self (by norm_num))
      have hΨ_out_k : ∀ z ∈ Metric.closedBall (c_pt k) (3 / 8), ‖Ψ z‖ ≤ B_hi := fun z hz ↦
        hΨ_B z (hc_outer k hk_le z hz)
      have htc := (threeCircles_ball_step (hc_diff k) hAk_pos hAk_le_B
        hΨ_diff_k (ih hk_le) hΨ_out_k).2.2 w hw
      have halg : A_k ^ (1 - θ₀) * B_hi ^ θ₀ =
          A₀ ^ ((1 - θ₀) ^ (k + 1)) * B_hi ^ (1 - (1 - θ₀) ^ (k + 1)) := by
        dsimp [A_k]
        rw [Real.mul_rpow (Real.rpow_nonneg hA₀.le _) (Real.rpow_nonneg hB_pos.le _),
          ← Real.rpow_mul hA₀.le, ← Real.rpow_mul hB_pos.le, mul_assoc,
          ← Real.rpow_add hB_pos]
        congr 2; ring
      rwa [halg] at htc
  let z₀ : ℂ := (1 / 2 : ℂ) - Complex.I * (σ : ℂ) * (Y : ℂ)
  have hz₀_in_K : z₀ ∈ Metric.closedBall (c_pt K) (1 / 8) := by
    rw [mem_closedBall_iff_norm]
    have h1 : z₀ - c_pt K = Complex.I * (σ : ℂ) * (((-Y - y_step K : ℝ)) : ℂ) := by
      dsimp [z₀, c_pt]; push_cast; ring
    rw [h1, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, hσ_abs,
      Complex.norm_real, Real.norm_eq_abs, one_mul, one_mul, abs_le]
    have hK_ge : 8 * (Y + 1 / 2) ≤ (K : ℝ) := Nat.le_ceil _
    have hK_lt : (K : ℝ) < 8 * (Y + 1 / 2) + 1 := Nat.ceil_lt_add_one (by positivity)
    dsimp [y_step]; constructor <;> linarith
  have h1 := hstep_ind K le_rfl z₀ hz₀_in_K
  set q : ℝ := (1 - θ₀) ^ K
  have h2 : A₀ ^ q * B_hi ^ (1 - q) = B_hi * (A₀ / B_hi) ^ q := by
    rw [Real.div_rpow hA₀.le hB_pos.le]
    have hB1 : B_hi ^ q * B_hi ^ (1 - q) = B_hi := by rw [← Real.rpow_add hB_pos]; simp
    field_simp [(Real.rpow_pos_of_pos hB_pos q).ne']
    linarith
  dsimp [z₀] at h1
  linarith

end GapSeries

end Papers.arxiv_2501_11367
