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

public import Papers.arxiv_2501_11367.FiniteComplexity
public import Papers.arxiv_2501_11367.SpectralGap

import Papers.arxiv_2501_11367.GapSeries
import Papers.arxiv_2501_11367.MismatchProfile
import PaperLib.Analysis.Complex.ThreeCircles
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Periodicity of Coordinate Projections (Lemma 4.4)

Periodicity of the coordinate projections of any spectrum `Λ` of the two-segment probability
measure `twoSegmentMeasure t` for `t ≠ -1 / 2`, with positive half-integer period, from
M. N. Kolountzakis and S. Wu, *Spectrality of a measure consisting of two line segments*
(`arXiv:2501.11367`):

1. **Finite-complexity periodicity**: `exists_pos_period_enumFst_gaps` combines the pigeonhole
   mismatch profiles from `exists_mismatch_profile_of_not_periodic` with Morera gluing
   (`exists_gluedPotential_on_rect`) and Hadamard's three-circles theorem to prove that
   consecutive gaps of `enumFst hΛ h0` are periodic.
2. **Half-integer period**: `exists_pos_half_int_period_fst_of_isSpectralPair` and
   `exists_pos_half_int_period_snd_of_isSpectralPair` integrate the Level-2 `unitSinc ^ 2` tiling
   over one period to show the period lies in `(1 / 2) ℕ_{>0}`.

## Main declarations

* `exists_pos_half_int_period_fst_of_isSpectralPair`
* `exists_pos_half_int_period_snd_of_isSpectralPair`

## Source correspondence

* `sticks.tex`:
  * Section 4, Lemma `\label{l:periodic}` (lines 631–649):
    `exists_pos_half_int_period_fst_of_isSpectralPair`,
    `exists_pos_half_int_period_snd_of_isSpectralPair`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform

namespace Papers.arxiv_2501_11367

/-! ### 1. Finite-complexity periodicity and half-integer period (Lemma 4.4) -/

section Periodicity

private lemma norm_two_pi_I_mul_sign {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ‖2 * (Real.pi : ℂ) * Complex.I * (σ : ℂ)‖ = 2 * Real.pi := by
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, hσ_abs]
  ring

private lemma gluedPotential_bottom_lower_bound {σ δ η Y M_L : ℝ}
    {a b : ℕ → ℝ} {Φ : ℂ → ℂ}
    (hσ : σ = 1 ∨ σ = -1) (hδ : 0 < δ) (_hη : 0 < η) (hY_pos : 0 < Y)
    (hexp_δY : Real.exp (-2 * Real.pi * δ * Y) ≤ 1 / 7)
    (hexp_ηY : Real.exp (-2 * Real.pi * η * Y) ≤ 1 / 7)
    (ha1_ML : a 1 ≤ M_L) (hη_ab : η ≤ |b 1 - a 1|)
    (hstep_ab : ∀ k : ℕ, δ ≤ a (k + 1) - a k ∧ δ ≤ b (k + 1) - b k)
    (ha_step_lower : ∀ k : ℕ, ((k : ℝ) + 1) * δ ≤ a (k + 1))
    (hb_step_lower : ∀ k : ℕ, ((k : ℝ) + 1) * δ ≤ b (k + 1))
    (hΦ_neg : ∀ z : ℂ, σ * z.im ≤ 0 →
      let α : ℂ := 2 * Real.pi * Complex.I * (σ : ℂ)
      Φ z = (∑' k : ℕ, Complex.exp (-α * z * (a (k + 1) : ℂ)) / (-α * (a (k + 1) : ℂ)) ^ 2) -
        (∑' k : ℕ, Complex.exp (-α * z * (b (k + 1) : ℂ)) / (-α * (b (k + 1) : ℂ)) ^ 2)) :
    (11 / 21) * Real.exp (-2 * Real.pi * Y * M_L) ≤
      ‖iteratedDeriv 2 Φ ((1 / 2 : ℂ) - Complex.I * (σ : ℂ) * (Y : ℂ))‖ := by
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let α : ℂ := 2 * Real.pi * Complex.I * (σ : ℂ)
  have hα_norm : ‖α‖ = 2 * Real.pi := norm_two_pi_I_mul_sign hσ
  have hneg_α_re : ∀ z : ℂ, (-α * z).re = 2 * Real.pi * σ * z.im := fun z ↦ by
    dsimp [α]; simp
  have hpa := exp_div_sq_halfPlane_props (β := -α) hδ ha_step_lower (by simpa using hα_norm)
    (by dsimp [α]; simp)
  have hpb := exp_div_sq_halfPlane_props (β := -α) hδ hb_step_lower (by simpa using hα_norm)
    (by dsimp [α]; simp)
  let F1 : ℂ → ℂ := fun z ↦
    ∑' k : ℕ, Complex.exp (-α * z * (a (k + 1) : ℂ)) / (-α * (a (k + 1) : ℂ)) ^ 2
  let F2 : ℂ → ℂ := fun z ↦
    ∑' k : ℕ, Complex.exp (-α * z * (b (k + 1) : ℂ)) / (-α * (b (k + 1) : ℂ)) ^ 2
  let z₀ : ℂ := (1 / 2 : ℂ) - Complex.I * (σ : ℂ) * (Y : ℂ)
  have hz₀_neg : (-α * z₀).re < 0 := by
    rw [hneg_α_re]; have hz₀_im : z₀.im = -σ * Y := by dsimp [z₀]; simp
    rw [hz₀_im]; rcases hσ with rfl | rfl <;> nlinarith only [Real.pi_pos, hY_pos]
  have hU_re_open : IsOpen {w : ℂ | (-α * w).re < 0} :=
    isOpen_lt (Complex.continuous_re.comp (continuous_const.mul continuous_id)) continuous_const
  have hΦ_eq : Φ =ᶠ[𝓝 z₀] fun w ↦ F1 w - F2 w :=
    Filter.eventuallyEq_of_mem (hU_re_open.mem_nhds hz₀_neg) fun w hw ↦ by
      have hw_neg : σ * w.im ≤ 0 := by
        simp only [Set.mem_ofPred_eq] at hw
        rw [hneg_α_re] at hw
        rcases hσ with rfl | rfl <;> nlinarith only [Real.pi_pos, hw]
      exact hΦ_neg w hw_neg
  have hΨ_z₀ : iteratedDeriv 2 Φ z₀ =
      (∑' k : ℕ, Complex.exp (-α * z₀ * (a (k + 1) : ℂ))) -
      (∑' k : ℕ, Complex.exp (-α * z₀ * (b (k + 1) : ℂ))) := by
    have h1 : deriv Φ =ᶠ[𝓝 z₀] fun w ↦ deriv F1 w - deriv F2 w := by
      refine hΦ_eq.deriv.trans ?_
      filter_upwards [hU_re_open.mem_nhds hz₀_neg] with w hw
      have hd1 : DifferentiableAt ℂ F1 w :=
        (hpa.2.2.2.1 w hw).differentiableAt (hU_re_open.mem_nhds hw)
      have hd2 : DifferentiableAt ℂ F2 w :=
        (hpb.2.2.2.1 w hw).differentiableAt (hU_re_open.mem_nhds hw)
      exact (hd1.hasDerivAt.sub hd2.hasDerivAt).deriv
    have hd1_diff : DifferentiableAt ℂ (deriv F1) z₀ :=
      (hpa.2.2.2.1.analyticOnNhd hU_re_open z₀ hz₀_neg).deriv.differentiableAt
    have hd2_diff : DifferentiableAt ℂ (deriv F2) z₀ :=
      (hpb.2.2.2.1.analyticOnNhd hU_re_open z₀ hz₀_neg).deriv.differentiableAt
    have hd_sub : deriv (fun w ↦ deriv F1 w - deriv F2 w) z₀ =
        deriv (deriv F1) z₀ - deriv (deriv F2) z₀ :=
      (hd1_diff.hasDerivAt.sub hd2_diff.hasDerivAt).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1.deriv_eq, hd_sub,
      hpa.2.2.2.2.1 z₀ hz₀_neg, hpb.2.2.2.2.1 z₀ hz₀_neg]
  have hneg_α_z₀ : (-α * z₀).re = -2 * Real.pi * Y := by
    rw [hneg_α_re]; have hz₀_im : z₀.im = -σ * Y := by dsimp [z₀]; simp
    rw [hz₀_im]; rcases hσ with rfl | rfl <;> ring
  have hnorm_z₀ : ∀ x : ℝ, ‖Complex.exp (-α * z₀ * (x : ℂ))‖ = Real.exp (-2 * Real.pi * Y * x) :=
    fun x ↦ by
      rw [Complex.norm_exp, mul_comm, Complex.re_ofReal_mul, mul_comm, hneg_α_z₀]
  have hpiY_nonneg : 0 ≤ 2 * Real.pi * Y := by positivity
  let u₀ : ℝ := min (a 1) (b 1)
  let v₀ : ℝ := max (a 1) (b 1)
  have hu₀_le_ML : u₀ ≤ M_L := le_trans (min_le_left _ _) ha1_ML
  have huv₀_diff : η ≤ v₀ - u₀ := by
    have h1 : v₀ - u₀ = |b 1 - a 1| := by
      dsimp [u₀, v₀]
      rcases le_total (a 1) (b 1) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle, abs_of_nonneg (by linarith only [hle])]
      · rw [min_eq_right hle, max_eq_left hle, abs_of_nonpos (by linarith only [hle])]; ring
    linarith only [hη_ab, h1]
  have hk0_lower : (6 / 7) * Real.exp (-2 * Real.pi * Y * u₀) ≤
      ‖Complex.exp (-α * z₀ * (a 1 : ℂ)) - Complex.exp (-α * z₀ * (b 1 : ℂ))‖ := by
    have h1 := abs_norm_sub_norm_le (Complex.exp (-α * z₀ * (a 1 : ℂ)))
      (Complex.exp (-α * z₀ * (b 1 : ℂ)))
    rw [hnorm_z₀ (a 1), hnorm_z₀ (b 1)] at h1
    have h2 : |Real.exp (-2 * Real.pi * Y * a 1) - Real.exp (-2 * Real.pi * Y * b 1)| =
        Real.exp (-2 * Real.pi * Y * u₀) - Real.exp (-2 * Real.pi * Y * v₀) := by
      dsimp [u₀, v₀]
      rcases le_total (a 1) (b 1) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle, abs_of_nonneg]
        have hle' : -2 * Real.pi * Y * b 1 ≤ -2 * Real.pi * Y * a 1 := by
          have hm := mul_le_mul_of_nonneg_left hle hpiY_nonneg
          linarith only [hm]
        exact sub_nonneg.mpr (Real.exp_le_exp.mpr hle')
      · rw [min_eq_right hle, max_eq_left hle, abs_of_nonpos, neg_sub]
        have hle' : -2 * Real.pi * Y * a 1 ≤ -2 * Real.pi * Y * b 1 := by
          have hm := mul_le_mul_of_nonneg_left hle hpiY_nonneg
          linarith only [hm]
        exact sub_nonpos.mpr (Real.exp_le_exp.mpr hle')
    rw [h2] at h1
    have hfac : Real.exp (-2 * Real.pi * Y * u₀) - Real.exp (-2 * Real.pi * Y * v₀) =
        Real.exp (-2 * Real.pi * Y * u₀) * (1 - Real.exp (-2 * Real.pi * Y * (v₀ - u₀))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have hexp_diff : Real.exp (-2 * Real.pi * Y * (v₀ - u₀)) ≤ 1 / 7 := by
      have h3 : -2 * Real.pi * Y * (v₀ - u₀) ≤ -2 * Real.pi * η * Y := by
        have hm := mul_le_mul_of_nonneg_left huv₀_diff hpiY_nonneg
        linarith only [hm]
      exact (Real.exp_le_exp.mpr h3).trans hexp_ηY
    rw [hfac] at h1
    have hexp_u₀ := Real.exp_pos (-2 * Real.pi * Y * u₀)
    nlinarith only [h1, hexp_diff, hexp_u₀]
  have ha_shift : ∀ m : ℕ, u₀ + ((m : ℝ) + 1) * δ ≤ a (m + 2) := by
    intro m
    induction m with
    | zero =>
      have h1 := (hstep_ab 1).1; have hu : u₀ ≤ a 1 := min_le_left _ _; push_cast at h1 ⊢
      linarith only [h1, hu]
    | succ m ih =>
      have h1 := (hstep_ab (m + 2)).1; push_cast at ih h1 ⊢; linarith only [h1, ih]
  have hb_shift : ∀ m : ℕ, u₀ + ((m : ℝ) + 1) * δ ≤ b (m + 2) := by
    intro m
    induction m with
    | zero =>
      have h1 := (hstep_ab 1).2; have hu : u₀ ≤ b 1 := min_le_right _ _; push_cast at h1 ⊢
      linarith only [h1, hu]
    | succ m ih =>
      have h1 := (hstep_ab (m + 2)).2; push_cast at ih h1 ⊢; linarith only [h1, ih]
  let r_Y : ℝ := Real.exp (-2 * Real.pi * δ * Y)
  have hr_Y_lt : r_Y < 1 := by linarith only [hexp_δY]
  have htail_geom : Summable fun m : ℕ ↦ 2 * Real.exp (-2 * Real.pi * Y * u₀) * r_Y ^ (m + 1) :=
    ((summable_geometric_of_lt_one (Real.exp_nonneg _) hr_Y_lt).comp_injective
      Nat.succ_injective).mul_left (2 * Real.exp (-2 * Real.pi * Y * u₀)) |>.congr fun m ↦ by
      dsimp [r_Y]
  have htail_tsum : (∑' m : ℕ, 2 * Real.exp (-2 * Real.pi * Y * u₀) * r_Y ^ (m + 1)) ≤
      (1 / 3) * Real.exp (-2 * Real.pi * Y * u₀) := by
    have h1 : (∑' m : ℕ, 2 * Real.exp (-2 * Real.pi * Y * u₀) * r_Y ^ (m + 1)) =
        (2 * Real.exp (-2 * Real.pi * Y * u₀) * r_Y) * ∑' m : ℕ, r_Y ^ m := by
      have h2 : (fun m : ℕ ↦ 2 * Real.exp (-2 * Real.pi * Y * u₀) * r_Y ^ (m + 1)) =
          fun m : ℕ ↦ (2 * Real.exp (-2 * Real.pi * Y * u₀) * r_Y) * r_Y ^ m := by
        ext m; rw [pow_succ]; ring
      rw [h2]; exact tsum_mul_left
    rw [h1, tsum_geometric_of_lt_one (Real.exp_nonneg _) hr_Y_lt]
    have hfrac : r_Y / (1 - r_Y) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ (by linarith only [hr_Y_lt]) (by norm_num)]
      dsimp [r_Y]; linarith only [hexp_δY]
    have hexp_u₀ := Real.exp_pos (-2 * Real.pi * Y * u₀)
    have h2 : (2 * Real.exp (-2 * Real.pi * Y * u₀) * r_Y) * (1 - r_Y)⁻¹ =
        2 * Real.exp (-2 * Real.pi * Y * u₀) * (r_Y / (1 - r_Y)) := by ring
    rw [h2]
    nlinarith only [hfrac, hexp_u₀]
  have hna_bound : ∀ m : ℕ,
      ‖Complex.exp (-α * z₀ * (a (m + 2) : ℂ))‖ ≤
        Real.exp (-2 * Real.pi * Y * u₀) * r_Y ^ (m + 1) := by
    intro m
    rw [hnorm_z₀ (a (m + 2))]
    calc Real.exp (-2 * Real.pi * Y * a (m + 2))
        ≤ Real.exp (-2 * Real.pi * Y * (u₀ + ((m : ℝ) + 1) * δ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hm := mul_le_mul_of_nonneg_left (ha_shift m) hpiY_nonneg
          linarith only [hm]
      _ = Real.exp (-2 * Real.pi * Y * u₀) * r_Y ^ (m + 1) := by
          dsimp [r_Y]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hnb_bound : ∀ m : ℕ,
      ‖Complex.exp (-α * z₀ * (b (m + 2) : ℂ))‖ ≤
        Real.exp (-2 * Real.pi * Y * u₀) * r_Y ^ (m + 1) := by
    intro m
    rw [hnorm_z₀ (b (m + 2))]
    calc Real.exp (-2 * Real.pi * Y * b (m + 2))
        ≤ Real.exp (-2 * Real.pi * Y * (u₀ + ((m : ℝ) + 1) * δ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hm := mul_le_mul_of_nonneg_left (hb_shift m) hpiY_nonneg
          linarith only [hm]
      _ = Real.exp (-2 * Real.pi * Y * u₀) * r_Y ^ (m + 1) := by
          dsimp [r_Y]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have htail_bound : ∀ m : ℕ,
      ‖Complex.exp (-α * z₀ * (a (m + 2) : ℂ)) - Complex.exp (-α * z₀ * (b (m + 2) : ℂ))‖ ≤
      2 * Real.exp (-2 * Real.pi * Y * u₀) * r_Y ^ (m + 1) := fun m ↦ by
    have hna := hna_bound m
    have hnb := hnb_bound m
    calc ‖Complex.exp (-α * z₀ * (a (m + 2) : ℂ)) - Complex.exp (-α * z₀ * (b (m + 2) : ℂ))‖
        ≤ ‖Complex.exp (-α * z₀ * (a (m + 2) : ℂ))‖ +
          ‖Complex.exp (-α * z₀ * (b (m + 2) : ℂ))‖ := norm_sub_le _ _
      _ ≤ 2 * Real.exp (-2 * Real.pi * Y * u₀) * r_Y ^ (m + 1) := by linarith only [hna, hnb]
  have hsa_z₀ : Summable fun k : ℕ ↦ Complex.exp (-α * z₀ * (a (k + 1) : ℂ)) := by
    rw [← summable_nat_add_iff 1]
    refine htail_geom.of_norm_bounded fun m ↦ ?_
    change ‖Complex.exp (-α * z₀ * (a (m + 2) : ℂ))‖ ≤ _
    have hna := hna_bound m
    have hnonneg : 0 ≤ Real.exp (-2 * Real.pi * Y * u₀) * r_Y ^ (m + 1) := by positivity
    linarith only [hna, hnonneg]
  have hsb_z₀ : Summable fun k : ℕ ↦ Complex.exp (-α * z₀ * (b (k + 1) : ℂ)) := by
    rw [← summable_nat_add_iff 1]
    refine htail_geom.of_norm_bounded fun m ↦ ?_
    change ‖Complex.exp (-α * z₀ * (b (m + 2) : ℂ))‖ ≤ _
    have hnb := hnb_bound m
    have hnonneg : 0 ≤ Real.exp (-2 * Real.pi * Y * u₀) * r_Y ^ (m + 1) := by positivity
    linarith only [hnb, hnonneg]
  have hΨ_split : iteratedDeriv 2 Φ z₀ =
      (Complex.exp (-α * z₀ * (a 1 : ℂ)) - Complex.exp (-α * z₀ * (b 1 : ℂ))) +
      ∑' m : ℕ, (Complex.exp (-α * z₀ * (a (m + 2) : ℂ)) -
        Complex.exp (-α * z₀ * (b (m + 2) : ℂ))) := by
    rw [hΨ_z₀, ← hsa_z₀.tsum_sub hsb_z₀, (hsa_z₀.sub hsb_z₀).tsum_eq_zero_add]
  have htail_norm : ‖∑' m : ℕ, (Complex.exp (-α * z₀ * (a (m + 2) : ℂ)) -
      Complex.exp (-α * z₀ * (b (m + 2) : ℂ)))‖ ≤
      (1 / 3) * Real.exp (-2 * Real.pi * Y * u₀) := by
    have hsum_diff : Summable fun m : ℕ ↦
        Complex.exp (-α * z₀ * (a (m + 2) : ℂ)) - Complex.exp (-α * z₀ * (b (m + 2) : ℂ)) :=
      htail_geom.of_norm_bounded htail_bound
    exact ((norm_tsum_le_tsum_norm hsum_diff.norm).trans
      (hsum_diff.norm.tsum_le_tsum htail_bound htail_geom)).trans htail_tsum
  have hrev := norm_sub_norm_le
    (Complex.exp (-α * z₀ * (a 1 : ℂ)) - Complex.exp (-α * z₀ * (b 1 : ℂ)))
    (-(∑' m : ℕ, (Complex.exp (-α * z₀ * (a (m + 2) : ℂ)) -
      Complex.exp (-α * z₀ * (b (m + 2) : ℂ)))))
  rw [sub_neg_eq_add, norm_neg, ← hΨ_split] at hrev
  have hc_low_le : (11 / 21) * Real.exp (-2 * Real.pi * Y * M_L) ≤
      (11 / 21) * Real.exp (-2 * Real.pi * Y * u₀) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hm := mul_le_mul_of_nonneg_left hu₀_le_ML hpiY_nonneg
    linarith only [hm]
  linarith only [hrev, hk0_lower, htail_norm, hc_low_le]

private lemma gluedPotential_hi_strip_bound {σ δ : ℝ} {N : ℕ}
    {c d' : ℕ → ℝ} {A B : ℂ} {Φ : ℂ → ℂ}
    (hσ : σ = 1 ∨ σ = -1) (hδ : 0 < δ)
    (hc_full_lower : ∀ j : ℕ, (((N + j : ℕ) : ℝ) + 1) * δ ≤ c (N + j))
    (hd_full_lower : ∀ j : ℕ, (((N + j : ℕ) : ℝ) + 1) * δ ≤ d' (N + j))
    (hΦ_pos : ∀ w : ℂ, 0 < σ * w.im →
      let α : ℂ := 2 * Real.pi * Complex.I * (σ : ℂ)
      Φ w = A * w + B -
        ((∑' j : ℕ, Complex.exp (α * w * (c (N + j) : ℂ)) / (α * (c (N + j) : ℂ)) ^ 2) -
         (∑' j : ℕ, Complex.exp (α * w * (d' (N + j) : ℂ)) / (α * (d' (N + j) : ℂ)) ^ 2)))
    {z : ℂ} (hz : 1 / 4 ≤ σ * z.im) :
    ‖iteratedDeriv 2 Φ z‖ ≤ (2 / (1 - Real.exp (-min 1 δ))) * Real.exp (-min 1 δ) ^ (N + 1) := by
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let α : ℂ := 2 * Real.pi * Complex.I * (σ : ℂ)
  have hα_norm : ‖α‖ = 2 * Real.pi := norm_two_pi_I_mul_sign hσ
  have hpos_α_re : ∀ w : ℂ, (α * w).re = -2 * Real.pi * σ * w.im := fun w ↦ by
    dsimp [α]; simp
  have hc_shift_lower : ∀ j : ℕ, ((j : ℝ) + 1) * δ ≤ c (N + j) := fun j ↦ by
    have h1 := hc_full_lower j; push_cast at h1 ⊢; nlinarith only [hδ, h1]
  have hd_shift_lower : ∀ j : ℕ, ((j : ℝ) + 1) * δ ≤ d' (N + j) := fun j ↦ by
    have h1 := hd_full_lower j; push_cast at h1 ⊢; nlinarith only [hδ, h1]
  have hpc := exp_div_sq_halfPlane_props (β := α) hδ hc_shift_lower hα_norm
    (by dsimp [α]; simp)
  have hpd := exp_div_sq_halfPlane_props (β := α) hδ hd_shift_lower hα_norm
    (by dsimp [α]; simp)
  let G1 : ℂ → ℂ := fun w ↦
    ∑' j : ℕ, Complex.exp (α * w * (c (N + j) : ℂ)) / (α * (c (N + j) : ℂ)) ^ 2
  let G2 : ℂ → ℂ := fun w ↦
    ∑' j : ℕ, Complex.exp (α * w * (d' (N + j) : ℂ)) / (α * (d' (N + j) : ℂ)) ^ 2
  let r_dec : ℝ := Real.exp (-min 1 δ)
  have hr_dec_pos : 0 < r_dec := Real.exp_pos _
  have hr_dec_lt : r_dec < 1 := Real.exp_lt_one_iff.mpr (by have := lt_min zero_lt_one hδ; linarith)
  let C_dec : ℝ := 2 / (1 - r_dec)
  let U : Set ℂ := {w : ℂ | 1 / 8 < σ * w.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)
  have hΦ_eq : Φ =ᶠ[𝓝 z] fun w ↦ A * w + B - (G1 w - G2 w) :=
    Filter.eventuallyEq_of_mem (hU_open.mem_nhds (by change 1 / 8 < σ * z.im; linarith only [hz]))
      fun w hw ↦ by
        have hw_pos : 0 < σ * w.im := by change 1 / 8 < σ * w.im at hw; linarith only [hw]
        exact hΦ_pos w hw_pos
  have hz_pos : (α * z).re < 0 := by
    rw [hpos_α_re]; nlinarith only [Real.pi_pos, hz, hσ_sq]
  have hU_re_open : IsOpen {w : ℂ | (α * w).re < 0} :=
    isOpen_lt (Complex.continuous_re.comp (continuous_const.mul continuous_id)) continuous_const
  have hΨ_eq : iteratedDeriv 2 Φ z =
      -(∑' j : ℕ, Complex.exp (α * z * (c (N + j) : ℂ))) +
      (∑' j : ℕ, Complex.exp (α * z * (d' (N + j) : ℂ))) := by
    have h1 : deriv Φ =ᶠ[𝓝 z] fun w ↦ A - (deriv G1 w - deriv G2 w) := by
      refine hΦ_eq.deriv.trans ?_
      filter_upwards [hU_re_open.mem_nhds hz_pos] with w hw
      have hd1 : DifferentiableAt ℂ G1 w :=
        (hpc.2.2.2.1 w hw).differentiableAt (hU_re_open.mem_nhds hw)
      have hd2 : DifferentiableAt ℂ G2 w :=
        (hpd.2.2.2.1 w hw).differentiableAt (hU_re_open.mem_nhds hw)
      have hlin : HasDerivAt (fun x : ℂ ↦ A * x + B) A w := by
        simpa using ((hasDerivAt_id w).const_mul A).add_const B
      exact (hlin.sub (hd1.hasDerivAt.sub hd2.hasDerivAt)).deriv
    have hd1_diff : DifferentiableAt ℂ (deriv G1) z :=
      (hpc.2.2.2.1.analyticOnNhd hU_re_open z hz_pos).deriv.differentiableAt
    have hd2_diff : DifferentiableAt ℂ (deriv G2) z :=
      (hpd.2.2.2.1.analyticOnNhd hU_re_open z hz_pos).deriv.differentiableAt
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1.deriv_eq]
    have hd_sub : deriv (fun w ↦ A - (deriv G1 w - deriv G2 w)) z =
        0 - (deriv (deriv G1) z - deriv (deriv G2) z) :=
      ((hasDerivAt_const z A).sub (hd1_diff.hasDerivAt.sub hd2_diff.hasDerivAt)).deriv
    rw [hd_sub, hpc.2.2.2.2.1 z hz_pos, hpd.2.2.2.2.1 z hz_pos]; ring
  have hgeom : Summable fun j : ℕ ↦ 2 * r_dec ^ (N + 1) * r_dec ^ j :=
    ((summable_geometric_of_lt_one hr_dec_pos.le hr_dec_lt).mul_left
      (2 * r_dec ^ (N + 1))).congr fun j ↦ by ring
  have hgeom_tsum : (∑' j : ℕ, 2 * r_dec ^ (N + 1) * r_dec ^ j) = C_dec * r_dec ^ (N + 1) := by
    have h1 : (fun j : ℕ ↦ 2 * r_dec ^ (N + 1) * r_dec ^ j) =
        fun j ↦ (2 * r_dec ^ (N + 1)) * r_dec ^ j := by ext j; ring
    rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hr_dec_pos.le hr_dec_lt]; dsimp [C_dec]; ring
  have hre_le : (α * z).re ≤ -1 := by
    rw [hpos_α_re]
    have hpi : (6 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
    nlinarith only [hpi, hz]
  have hterm : ∀ j : ℕ,
      ‖Complex.exp (α * z * (c (N + j) : ℂ))‖ + ‖Complex.exp (α * z * (d' (N + j) : ℂ))‖ ≤
      2 * r_dec ^ (N + 1) * r_dec ^ j := by
    intro j
    have hc_pos : 0 < c (N + j) := lt_of_lt_of_le (by positivity) (hc_shift_lower j)
    have hd_pos : 0 < d' (N + j) := lt_of_lt_of_le (by positivity) (hd_shift_lower j)
    have hmin_le : min 1 δ ≤ δ := min_le_right 1 δ
    have hnc : ‖Complex.exp (α * z * (c (N + j) : ℂ))‖ ≤ r_dec ^ (N + 1) * r_dec ^ j := by
      rw [Complex.norm_exp, mul_comm, Complex.re_ofReal_mul, mul_comm]
      calc Real.exp ((α * z).re * c (N + j))
          ≤ Real.exp (-1 * c (N + j)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hre_le hc_pos.le)
        _ ≤ Real.exp (-min 1 δ * (((N + j : ℕ) : ℝ) + 1)) := by
            refine Real.exp_le_exp.mpr ?_; have h1 := hc_full_lower j; push_cast at h1 ⊢
            have h2 : min 1 δ * ((N : ℝ) + (j : ℝ) + 1) ≤ δ * ((N : ℝ) + (j : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right hmin_le (by positivity)
            linarith only [h1, h2]
        _ = r_dec ^ (N + 1) * r_dec ^ j := by
            dsimp [r_dec]; rw [← pow_add, ← Real.exp_nat_mul]; push_cast; ring_nf
    have hnd : ‖Complex.exp (α * z * (d' (N + j) : ℂ))‖ ≤ r_dec ^ (N + 1) * r_dec ^ j := by
      rw [Complex.norm_exp, mul_comm, Complex.re_ofReal_mul, mul_comm]
      calc Real.exp ((α * z).re * d' (N + j))
          ≤ Real.exp (-1 * d' (N + j)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hre_le hd_pos.le)
        _ ≤ Real.exp (-min 1 δ * (((N + j : ℕ) : ℝ) + 1)) := by
            refine Real.exp_le_exp.mpr ?_; have h1 := hd_full_lower j; push_cast at h1 ⊢
            have h2 : min 1 δ * ((N : ℝ) + (j : ℝ) + 1) ≤ δ * ((N : ℝ) + (j : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right hmin_le (by positivity)
            linarith only [h1, h2]
        _ = r_dec ^ (N + 1) * r_dec ^ j := by
            dsimp [r_dec]; rw [← pow_add, ← Real.exp_nat_mul]; push_cast; ring_nf
    linarith only [hnc, hnd]
  have hsc_sum : Summable fun j : ℕ ↦ Complex.exp (α * z * (c (N + j) : ℂ)) :=
    hgeom.of_norm_bounded fun j ↦ by
      have ht := hterm j
      have hn := norm_nonneg (Complex.exp (α * z * (d' (N + j) : ℂ)))
      linarith only [ht, hn]
  have hsd_sum : Summable fun j : ℕ ↦ Complex.exp (α * z * (d' (N + j) : ℂ)) :=
    hgeom.of_norm_bounded fun j ↦ by
      have ht := hterm j
      have hn := norm_nonneg (Complex.exp (α * z * (c (N + j) : ℂ)))
      linarith only [ht, hn]
  rw [hΨ_eq, ← hgeom_tsum]
  calc ‖-(∑' j : ℕ, Complex.exp (α * z * (c (N + j) : ℂ))) +
        (∑' j : ℕ, Complex.exp (α * z * (d' (N + j) : ℂ)))‖
      ≤ ‖∑' j : ℕ, Complex.exp (α * z * (c (N + j) : ℂ))‖ +
        ‖∑' j : ℕ, Complex.exp (α * z * (d' (N + j) : ℂ))‖ := by
          rw [neg_add_eq_sub, add_comm]; exact norm_sub_le _ _
    _ ≤ (∑' j : ℕ, ‖Complex.exp (α * z * (c (N + j) : ℂ))‖) +
        (∑' j : ℕ, ‖Complex.exp (α * z * (d' (N + j) : ℂ))‖) :=
          add_le_add (norm_tsum_le_tsum_norm hsc_sum.norm) (norm_tsum_le_tsum_norm hsd_sum.norm)
    _ = ∑' j : ℕ, (‖Complex.exp (α * z * (c (N + j) : ℂ))‖ +
          ‖Complex.exp (α * z * (d' (N + j) : ℂ))‖) := (hsc_sum.norm.tsum_add hsd_sum.norm).symm
    _ ≤ ∑' j : ℕ, 2 * r_dec ^ (N + 1) * r_dec ^ j :=
          (hsc_sum.norm.add hsd_sum.norm).tsum_le_tsum hterm hgeom

private lemma exists_gluedPotential_on_rect {δ Y σ : ℝ} {N : ℕ}
    {a b c d' : ℕ → ℝ}
    (hδ : 0 < δ) (hY_ge1 : 1 ≤ Y) (hσ : σ = 1 ∨ σ = -1)
    (ha_step_lower : ∀ k : ℕ, ((k : ℝ) + 1) * δ ≤ a (k + 1))
    (hb_step_lower : ∀ k : ℕ, ((k : ℝ) + 1) * δ ≤ b (k + 1))
    (hc_shift_lower : ∀ j : ℕ, ((j : ℝ) + 1) * δ ≤ c (N + j))
    (hd_shift_lower : ∀ j : ℕ, ((j : ℝ) + 1) * δ ≤ d' (N + j))
    (horth : ∀ ψ : ℝ → ℂ, ContDiff ℝ 3 ψ → (∀ ξ ∉ Set.Ioo (0 : ℝ) 1, ψ ξ = 0) →
      let α : ℂ := 2 * Real.pi * Complex.I * (σ : ℂ)
      (∑' k : ℕ, ∫ ξ in (0 : ℝ)..1,
          ψ ξ * (Complex.exp (-α * (ξ : ℂ) * (a (k + 1) : ℂ)) -
            Complex.exp (-α * (ξ : ℂ) * (b (k + 1) : ℂ)))) +
        (∑' j : ℕ, ∫ ξ in (0 : ℝ)..1,
          ψ ξ * (Complex.exp (α * (ξ : ℂ) * (c (N + j) : ℂ)) -
            Complex.exp (α * (ξ : ℂ) * (d' (N + j) : ℂ)))) = 0) :
    let S₀ : ℝ := ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2
    let C₀ : ℝ := (2 / (4 * Real.pi ^ 2 * δ ^ 2)) * S₀
    let M_Φ : ℝ := 4 * C₀ * (Y + 3) + 3 * C₀
    let R_σ : Set ℂ := Set.Ioo (0 : ℝ) 1 ×ℂ Set.Ioo (-(Y + 1)) (Y + 1)
    ∃ (Φ : ℂ → ℂ) (A B : ℂ),
      DifferentiableOn ℂ Φ R_σ ∧
      (∀ z ∈ R_σ, ‖Φ z‖ ≤ M_Φ) ∧
      (∀ z : ℂ, σ * z.im ≤ 0 →
        let α : ℂ := 2 * Real.pi * Complex.I * (σ : ℂ)
        Φ z = (∑' k : ℕ, Complex.exp (-α * z * (a (k + 1) : ℂ)) / (-α * (a (k + 1) : ℂ)) ^ 2) -
          (∑' k : ℕ, Complex.exp (-α * z * (b (k + 1) : ℂ)) / (-α * (b (k + 1) : ℂ)) ^ 2)) ∧
      (∀ w : ℂ, 0 < σ * w.im →
        let α : ℂ := 2 * Real.pi * Complex.I * (σ : ℂ)
        Φ w = A * w + B -
          ((∑' j : ℕ, Complex.exp (α * w * (c (N + j) : ℂ)) / (α * (c (N + j) : ℂ)) ^ 2) -
           (∑' j : ℕ, Complex.exp (α * w * (d' (N + j) : ℂ)) / (α * (d' (N + j) : ℂ)) ^ 2))) := by
  intro S₀ C₀ M_Φ R_σ
  have hC₀_pos : 0 < C₀ := by
    have hsum_inv_sq : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2 := by
      have h := ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)).comp_injective
        Nat.succ_injective
      refine h.congr fun k ↦ ?_; simp [Nat.cast_add]
    have hS₀_pos : 0 < S₀ :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / ((0 : ℕ) + 1 : ℝ) ^ 2)
        (hsum_inv_sq.le_tsum 0 fun _ _ ↦ by positivity)
    dsimp [C₀]; positivity
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let α : ℂ := 2 * Real.pi * Complex.I * (σ : ℂ)
  have hα_norm : ‖α‖ = 2 * Real.pi := norm_two_pi_I_mul_sign hσ
  have hneg_α_re : ∀ z : ℂ, (-α * z).re = 2 * Real.pi * σ * z.im := fun z ↦ by
    dsimp [α]; simp
  have hpos_α_re : ∀ z : ℂ, (α * z).re = -2 * Real.pi * σ * z.im := fun z ↦ by
    dsimp [α]; simp
  have hpa := exp_div_sq_halfPlane_props (β := -α) hδ ha_step_lower (by simpa using hα_norm)
    (by dsimp [α]; simp)
  have hpb := exp_div_sq_halfPlane_props (β := -α) hδ hb_step_lower (by simpa using hα_norm)
    (by dsimp [α]; simp)
  have hpc := exp_div_sq_halfPlane_props (β := α) hδ hc_shift_lower hα_norm
    (by dsimp [α]; simp)
  have hpd := exp_div_sq_halfPlane_props (β := α) hδ hd_shift_lower hα_norm
    (by dsimp [α]; simp)
  let F1 : ℂ → ℂ := fun z ↦
    ∑' k : ℕ, Complex.exp (-α * z * (a (k + 1) : ℂ)) / (-α * (a (k + 1) : ℂ)) ^ 2
  let F2 : ℂ → ℂ := fun z ↦
    ∑' k : ℕ, Complex.exp (-α * z * (b (k + 1) : ℂ)) / (-α * (b (k + 1) : ℂ)) ^ 2
  let G1 : ℂ → ℂ := fun z ↦
    ∑' j : ℕ, Complex.exp (α * z * (c (N + j) : ℂ)) / (α * (c (N + j) : ℂ)) ^ 2
  let G2 : ℂ → ℂ := fun z ↦
    ∑' j : ℕ, Complex.exp (α * z * (d' (N + j) : ℂ)) / (α * (d' (N + j) : ℂ)) ^ 2
  let F : ℂ → ℂ := fun z ↦ F1 z - F2 z
  let G : ℂ → ℂ := fun z ↦ G1 z - G2 z
  have hsub_neg_le : {z : ℂ | σ * z.im ≤ 0} ⊆ {z : ℂ | (-α * z).re ≤ 0} := fun z hz ↦ by
    simp only [Set.mem_ofPred_eq] at hz ⊢; rw [hneg_α_re]; nlinarith [Real.pi_pos]
  have hsub_pos_le : {z : ℂ | 0 ≤ σ * z.im} ⊆ {z : ℂ | (α * z).re ≤ 0} := fun z hz ↦ by
    simp only [Set.mem_ofPred_eq] at hz ⊢; rw [hpos_α_re]; nlinarith [Real.pi_pos]
  have hsub_neg_lt : {z : ℂ | σ * z.im < 0} ⊆ {z : ℂ | (-α * z).re < 0} := fun z hz ↦ by
    simp only [Set.mem_ofPred_eq] at hz ⊢; rw [hneg_α_re]; nlinarith [Real.pi_pos]
  have hsub_pos_lt : {z : ℂ | 0 < σ * z.im} ⊆ {z : ℂ | (α * z).re < 0} := fun z hz ↦ by
    simp only [Set.mem_ofPred_eq] at hz ⊢; rw [hpos_α_re]; nlinarith [Real.pi_pos]
  have hF_cont : ContinuousOn F {z : ℂ | σ * z.im ≤ 0} :=
    (hpa.2.2.1.mono hsub_neg_le).sub (hpb.2.2.1.mono hsub_neg_le)
  have hG_cont : ContinuousOn G {z : ℂ | 0 ≤ σ * z.im} :=
    (hpc.2.2.1.mono hsub_pos_le).sub (hpd.2.2.1.mono hsub_pos_le)
  have hF_bound : ∀ z : ℂ, σ * z.im ≤ 0 → ‖F z‖ ≤ C₀ := fun z hz ↦ by
    have h1 : ‖F1 z‖ ≤ (1 / (4 * Real.pi ^ 2 * δ ^ 2)) * S₀ := hpa.2.1 z (hsub_neg_le hz)
    have h2 : ‖F2 z‖ ≤ (1 / (4 * Real.pi ^ 2 * δ ^ 2)) * S₀ := hpb.2.1 z (hsub_neg_le hz)
    have hsum :
        (1 / (4 * Real.pi ^ 2 * δ ^ 2)) * S₀ + (1 / (4 * Real.pi ^ 2 * δ ^ 2)) * S₀ = C₀ := by
      dsimp [C₀]; ring
    exact (norm_sub_le _ _).trans (by linarith only [h1, h2, hsum])
  have hG_bound : ∀ z : ℂ, 0 ≤ σ * z.im → ‖G z‖ ≤ C₀ := fun z hz ↦ by
    have h1 : ‖G1 z‖ ≤ (1 / (4 * Real.pi ^ 2 * δ ^ 2)) * S₀ := hpc.2.1 z (hsub_pos_le hz)
    have h2 : ‖G2 z‖ ≤ (1 / (4 * Real.pi ^ 2 * δ ^ 2)) * S₀ := hpd.2.1 z (hsub_pos_le hz)
    have hsum :
        (1 / (4 * Real.pi ^ 2 * δ ^ 2)) * S₀ + (1 / (4 * Real.pi ^ 2 * δ ^ 2)) * S₀ = C₀ := by
      dsimp [C₀]; ring
    exact (norm_sub_le _ _).trans (by linarith only [h1, h2, hsum])
  have hFG_vanish : ∀ ψ : ℝ → ℂ, ContDiff ℝ 3 ψ → (∀ ξ ∉ Set.Ioo (0 : ℝ) 1, ψ ξ = 0) →
      ∫ ξ in (0 : ℝ)..1, deriv (deriv ψ) ξ * (F (ξ : ℂ) + G (ξ : ℂ)) = 0 := by
    intro ψ hψ hsupp
    have hψ' : ContDiff ℝ ((2 : ℕ) + 1) ψ := hψ
    have hψ_d1 : ContDiff ℝ 2 (deriv ψ) := (contDiff_succ_iff_deriv.mp hψ').2.2
    have hψ_d1' : ContDiff ℝ ((1 : ℕ) + 1) (deriv ψ) := hψ_d1
    have hψ_d2 : ContDiff ℝ 1 (deriv (deriv ψ)) := (contDiff_succ_iff_deriv.mp hψ_d1').2.2
    obtain ⟨hs_fa, hint_fa⟩ := hpa.2.2.2.2.2 ψ hψ hsupp
    obtain ⟨hs_fb, hint_fb⟩ := hpb.2.2.2.2.2 ψ hψ hsupp
    obtain ⟨hs_gc, hint_gc⟩ := hpc.2.2.2.2.2 ψ hψ hsupp
    obtain ⟨hs_gd, hint_gd⟩ := hpd.2.2.2.2.2 ψ hψ hsupp
    have hF_int : (∫ ξ in (0 : ℝ)..1, deriv (deriv ψ) ξ * F (ξ : ℂ)) =
        ∑' k : ℕ, ∫ ξ in (0 : ℝ)..1, ψ ξ *
          (Complex.exp (-α * (ξ : ℂ) * (a (k + 1) : ℂ)) -
            Complex.exp (-α * (ξ : ℂ) * (b (k + 1) : ℂ))) := by
      have hsub_fn : (fun ξ : ℝ ↦ deriv (deriv ψ) ξ * F (ξ : ℂ)) =
          fun ξ : ℝ ↦ deriv (deriv ψ) ξ * F1 (ξ : ℂ) - deriv (deriv ψ) ξ * F2 (ξ : ℂ) := by
        ext ξ; dsimp [F]; ring
      have hi1 : IntervalIntegrable (fun ξ : ℝ ↦ deriv (deriv ψ) ξ * F1 (ξ : ℂ))
          MeasureTheory.volume 0 1 :=
        (hψ_d2.continuous.mul ((hpa.2.2.1.mono hsub_neg_le).comp_continuous
          Complex.continuous_ofReal fun _ ↦ by simp)).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun ξ : ℝ ↦ deriv (deriv ψ) ξ * F2 (ξ : ℂ))
          MeasureTheory.volume 0 1 :=
        (hψ_d2.continuous.mul ((hpb.2.2.1.mono hsub_neg_le).comp_continuous
          Complex.continuous_ofReal fun _ ↦ by simp)).intervalIntegrable 0 1
      rw [hsub_fn, intervalIntegral.integral_sub hi1 hi2, hint_fa, hint_fb, ← hs_fa.tsum_sub hs_fb]
      refine tsum_congr fun k ↦ ?_
      rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      exact intervalIntegral.integral_congr fun ξ _ ↦ by ring
    have hG_int : (∫ ξ in (0 : ℝ)..1, deriv (deriv ψ) ξ * G (ξ : ℂ)) =
        ∑' j : ℕ, ∫ ξ in (0 : ℝ)..1, ψ ξ *
          (Complex.exp (α * (ξ : ℂ) * (c (N + j) : ℂ)) -
            Complex.exp (α * (ξ : ℂ) * (d' (N + j) : ℂ))) := by
      have hsub_fn : (fun ξ : ℝ ↦ deriv (deriv ψ) ξ * G (ξ : ℂ)) =
          fun ξ : ℝ ↦ deriv (deriv ψ) ξ * G1 (ξ : ℂ) - deriv (deriv ψ) ξ * G2 (ξ : ℂ) := by
        ext ξ; dsimp [G]; ring
      have hi1 : IntervalIntegrable (fun ξ : ℝ ↦ deriv (deriv ψ) ξ * G1 (ξ : ℂ))
          MeasureTheory.volume 0 1 :=
        (hψ_d2.continuous.mul ((hpc.2.2.1.mono hsub_pos_le).comp_continuous
          Complex.continuous_ofReal fun _ ↦ by simp)).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun ξ : ℝ ↦ deriv (deriv ψ) ξ * G2 (ξ : ℂ))
          MeasureTheory.volume 0 1 :=
        (hψ_d2.continuous.mul ((hpd.2.2.1.mono hsub_pos_le).comp_continuous
          Complex.continuous_ofReal fun _ ↦ by simp)).intervalIntegrable 0 1
      rw [hsub_fn, intervalIntegral.integral_sub hi1 hi2, hint_gc, hint_gd, ← hs_gc.tsum_sub hs_gd]
      refine tsum_congr fun j ↦ ?_
      rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      exact intervalIntegral.integral_congr fun ξ _ ↦ by ring
    have hadd : (fun ξ : ℝ ↦ deriv (deriv ψ) ξ * (F (ξ : ℂ) + G (ξ : ℂ))) =
        fun ξ : ℝ ↦ deriv (deriv ψ) ξ * F (ξ : ℂ) + deriv (deriv ψ) ξ * G (ξ : ℂ) := by
      ext ξ; ring
    have hiF : IntervalIntegrable (fun ξ : ℝ ↦ deriv (deriv ψ) ξ * F (ξ : ℂ))
        MeasureTheory.volume 0 1 :=
      (hψ_d2.continuous.mul (hF_cont.comp_continuous Complex.continuous_ofReal
        fun _ ↦ by simp)).intervalIntegrable 0 1
    have hiG : IntervalIntegrable (fun ξ : ℝ ↦ deriv (deriv ψ) ξ * G (ξ : ℂ))
        MeasureTheory.volume 0 1 :=
      (hψ_d2.continuous.mul (hG_cont.comp_continuous Complex.continuous_ofReal
        fun _ ↦ by simp)).intervalIntegrable 0 1
    rw [hadd, intervalIntegral.integral_add hiF hiG, hF_int, hG_int]
    exact horth ψ hψ hsupp
  obtain ⟨A, B, hAB_line⟩ := duBoisReymond_Icc
    ((hF_cont.comp_continuous Complex.continuous_ofReal fun _ ↦ by simp).add
      (hG_cont.comp_continuous Complex.continuous_ofReal fun _ ↦ by simp))
    hFG_vanish
  simp only [Pi.add_apply, Function.comp_apply] at hAB_line
  have hB_norm : ‖B‖ ≤ 2 * C₀ := by
    have h0 := hAB_line 0 (Set.left_mem_Icc.mpr zero_le_one)
    simp only [Complex.ofReal_zero, mul_zero, zero_add] at h0
    rw [← h0]
    exact (norm_add_le _ _).trans (by linarith [hF_bound 0 (by simp), hG_bound 0 (by simp)])
  have hA_norm : ‖A‖ ≤ 4 * C₀ := by
    have h1 := hAB_line 1 (Set.right_mem_Icc.mpr zero_le_one)
    simp only [Complex.ofReal_one, mul_one] at h1
    have hA_eq : A = F 1 + G 1 - B := by linear_combination -h1
    rw [hA_eq]
    calc ‖F 1 + G 1 - B‖ ≤ ‖F 1‖ + ‖G 1‖ + ‖B‖ := by
          linarith [norm_sub_le (F 1 + G 1) B, norm_add_le (F 1) (G 1)]
      _ ≤ C₀ + C₀ + 2 * C₀ := by linarith [hF_bound 1 (by simp), hG_bound 1 (by simp)]
      _ = 4 * C₀ := by ring
  let H : ℂ → ℂ := fun z ↦ A * z + B - G z
  have hH_cont : ContinuousOn H {z : ℂ | 0 ≤ σ * z.im} :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn.sub hG_cont
  have hF_holo : DifferentiableOn ℂ F {z : ℂ | σ * z.im < 0} :=
    (hpa.2.2.2.1.mono hsub_neg_lt).sub (hpb.2.2.2.1.mono hsub_neg_lt)
  have hG_holo : DifferentiableOn ℂ G {z : ℂ | 0 < σ * z.im} :=
    (hpc.2.2.2.1.mono hsub_pos_lt).sub (hpd.2.2.2.1.mono hsub_pos_lt)
  have hH_holo : DifferentiableOn ℂ H {z : ℂ | 0 < σ * z.im} :=
    (((differentiable_id.const_mul A).add (differentiable_const B)).differentiableOn).sub hG_holo
  let Φ : ℂ → ℂ := fun z ↦ if σ * z.im ≤ 0 then F z else H z
  refine ⟨Φ, A, B, ?_, ?_, ?_, ?_⟩
  · let rect : Set ℂ := Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-(Y + 1)) (Y + 1)
    let S_neg : Set ℂ := {z : ℂ | σ * z.im ≤ 0}
    let S_pos : Set ℂ := {z : ℂ | 0 ≤ σ * z.im}
    have hrect_closed : IsClosed rect := isClosed_Icc.reProdIm isClosed_Icc
    have hSneg_closed : IsClosed S_neg :=
      isClosed_le (continuous_const.mul Complex.continuous_im) continuous_const
    have hSpos_closed : IsClosed S_pos :=
      isClosed_le continuous_const (continuous_const.mul Complex.continuous_im)
    have hcont_neg : ContinuousOn Φ (S_neg ∩ rect) :=
      (hF_cont.mono Set.inter_subset_left).congr fun z hz ↦ by
        have hsign : σ * z.im ≤ 0 := hz.1
        dsimp [Φ]; simp only [hsign, ↓reduceIte]
    have hcont_pos : ContinuousOn Φ (S_pos ∩ rect) := by
      refine (hH_cont.mono Set.inter_subset_left).congr fun z hz ↦ ?_
      dsimp [Φ]
      split_ifs with hsign
      · have hprod0 : σ * z.im = 0 := le_antisymm hsign hz.1
        have hzim0 : z.im = 0 := by rcases hσ with rfl | rfl <;> linarith
        have hz_eq : z = (z.re : ℂ) := Complex.ext rfl hzim0
        have hzre : z.re ∈ Set.Icc (0 : ℝ) 1 := (Complex.mem_reProdIm.mp hz.2).1
        have h1 := hAB_line z.re hzre
        rw [hz_eq]; dsimp [H]; linear_combination h1
      · rfl
    have hunion_eq : (S_neg ∩ rect) ∪ (S_pos ∩ rect) = rect := by
      ext z
      simp only [Set.mem_union, Set.mem_inter_iff, S_neg, S_pos, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h
        rcases le_total (σ * z.im) 0 with hle | hge
        · exact Or.inl ⟨hle, h⟩
        · exact Or.inr ⟨hge, h⟩
    have hΦ_cont_rect : ContinuousOn Φ rect := by
      rw [← hunion_eq]
      exact hcont_neg.union_of_isClosed hcont_pos
        (hSneg_closed.inter hrect_closed) (hSpos_closed.inter hrect_closed)
    refine differentiableOn_rect_of_glue_real (a := 0) (b := 1)
      (c := -(Y + 1)) (d := Y + 1) (by linarith) (by linarith) hΦ_cont_rect ?_
    intro z _ hzim
    have hprod_ne : σ * z.im ≠ 0 := by rcases hσ with rfl | rfl <;> simp [hzim]
    rcases lt_or_gt_of_ne hprod_ne with hneg | hpos
    · have hopen_neg : IsOpen {w : ℂ | σ * w.im < 0} :=
        isOpen_lt (continuous_const.mul Complex.continuous_im) continuous_const
      refine (hF_holo.differentiableAt (hopen_neg.mem_nhds hneg)).congr_of_eventuallyEq ?_
      filter_upwards [hopen_neg.mem_nhds hneg] with w hw
      dsimp [Φ]; simp only [hw.le, ↓reduceIte]
    · have hopen_pos : IsOpen {w : ℂ | 0 < σ * w.im} :=
        isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)
      refine (hH_holo.differentiableAt (hopen_pos.mem_nhds hpos)).congr_of_eventuallyEq ?_
      filter_upwards [hopen_pos.mem_nhds hpos] with w hw
      dsimp [Φ]; simp only [not_le.mpr hw, ↓reduceIte]
  · intro z hz
    obtain ⟨hzre, hzim⟩ := Complex.mem_reProdIm.mp hz
    dsimp [Φ]
    split_ifs with hsign
    · calc ‖F z‖ ≤ C₀ := hF_bound z hsign
        _ ≤ M_Φ := by
            have hY3 : 0 ≤ Y + 3 := by linarith only [hY_ge1]
            have h4 : 0 ≤ 4 * C₀ * (Y + 3) :=
              mul_nonneg (mul_nonneg (by norm_num) hC₀_pos.le) hY3
            dsimp [M_Φ]
            linarith only [hC₀_pos, h4]
    · push Not at hsign
      have him_abs : |z.im| ≤ Y + 1 :=
        abs_le.mpr ⟨by linarith only [hzim.1], by linarith only [hzim.2]⟩
      have hznorm : ‖z‖ ≤ Y + 3 := by
        calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
          _ = z.re + |z.im| := by rw [abs_of_pos hzre.1]
          _ ≤ 1 + (Y + 1) := by linarith only [hzre.2, him_abs]
          _ ≤ Y + 3 := by linarith only
      have hAz : ‖A‖ * ‖z‖ ≤ (4 * C₀) * (Y + 3) :=
        mul_le_mul hA_norm hznorm (norm_nonneg z) (by linarith only [hC₀_pos])
      dsimp [H, M_Φ]
      calc ‖A * z + B - G z‖ ≤ ‖A‖ * ‖z‖ + ‖B‖ + ‖G z‖ := by
            rw [← norm_mul]
            exact le_trans (norm_sub_le (A * z + B) (G z))
              (add_le_add_left (norm_add_le (A * z) B) _)
        _ ≤ (4 * C₀) * (Y + 3) + 2 * C₀ + C₀ :=
            add_le_add (add_le_add hAz hB_norm) (hG_bound z hsign.le)
        _ = 4 * C₀ * (Y + 3) + 3 * C₀ := by ring
  · intro z hz
    dsimp [Φ, F, F1, F2, α]; simp only [hz, ↓reduceIte]
  · intro w hw
    dsimp [Φ, H, G, G1, G2, α]; simp only [not_le.mpr hw, ↓reduceIte]

private lemma contradiction_of_mismatch_profile {δ M_L η : ℝ}
    (hδ : 0 < δ) (_hδ_ML : δ ≤ M_L) (hη : 0 < η) {N : ℕ}
    (hN_lt : mismatchUpperBound δ M_L η N < mismatchLowerBound δ M_L η)
    {σ : ℝ} {a b c d' : ℕ → ℝ}
    (hσ : σ = 1 ∨ σ = -1) (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (ha1_ML : a 1 ≤ M_L) (_hb1_ML : b 1 ≤ M_L) (hη_ab : η ≤ |b 1 - a 1|)
    (hstep : ∀ k : ℕ,
      δ ≤ a (k + 1) - a k ∧ δ ≤ b (k + 1) - b k ∧
      δ ≤ c (k + 1) - c k ∧ δ ≤ d' (k + 1) - d' k)
    (hc0 : δ ≤ c 0) (hd0 : δ ≤ d' 0)
    (horth : ∀ ψ : ℝ → ℂ, ContDiff ℝ 3 ψ → (∀ ξ ∉ Set.Ioo (0 : ℝ) 1, ψ ξ = 0) →
      let α : ℂ := 2 * Real.pi * Complex.I * (σ : ℂ)
      (∑' k : ℕ, ∫ ξ in (0 : ℝ)..1,
          ψ ξ * (Complex.exp (-α * (ξ : ℂ) * (a (k + 1) : ℂ)) -
            Complex.exp (-α * (ξ : ℂ) * (b (k + 1) : ℂ)))) +
        (∑' j : ℕ, ∫ ξ in (0 : ℝ)..1,
          ψ ξ * (Complex.exp (α * (ξ : ℂ) * (c (N + j) : ℂ)) -
            Complex.exp (α * (ξ : ℂ) * (d' (N + j) : ℂ)))) = 0) : False := by
  have hsum_inv_sq : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2 := by
    have h := ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)).comp_injective
      Nat.succ_injective
    refine h.congr fun k ↦ ?_; simp [Nat.cast_add]
  let S₀ : ℝ := ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2
  let C₀ : ℝ := (2 / (4 * Real.pi ^ 2 * δ ^ 2)) * S₀
  have hS₀_pos : 0 < S₀ :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / ((0 : ℕ) + 1 : ℝ) ^ 2)
      (hsum_inv_sq.le_tsum 0 fun _ _ ↦ by positivity)
  have hC₀_pos : 0 < C₀ := by positivity
  let μ : ℝ := min δ η
  have hμ_pos : 0 < μ := lt_min hδ hη
  let Y : ℝ := max 1 (1 / μ)
  have hY_ge1 : 1 ≤ Y := le_max_left _ _
  have hY_pos : 0 < Y := by linarith
  have hexp_bound_Y : ∀ x : ℝ, μ ≤ x → Real.exp (-2 * Real.pi * x * Y) ≤ 1 / 7 := by
    intro x hx
    have hpi : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have h1 : 1 ≤ μ * Y := by
      rw [mul_comm]; exact (div_le_iff₀ hμ_pos).mp (le_max_right 1 (1 / μ))
    have h2 : μ * Y ≤ x * Y := mul_le_mul_of_nonneg_right hx hY_pos.le
    have h3 : Real.exp (-2 * Real.pi * x * Y) ≤ Real.exp (-6) := Real.exp_le_exp.mpr (by nlinarith)
    have h4 : (7 : ℝ) ≤ Real.exp 6 := by linarith [Real.add_one_le_exp (6 : ℝ)]
    have h5 : Real.exp (-6) ≤ 1 / 7 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    linarith
  have hexp_δY : Real.exp (-2 * Real.pi * δ * Y) ≤ 1 / 7 := hexp_bound_Y δ (min_le_left _ _)
  have hexp_ηY : Real.exp (-2 * Real.pi * η * Y) ≤ 1 / 7 := hexp_bound_Y η (min_le_right _ _)
  let M_Φ : ℝ := 4 * C₀ * (Y + 3) + 3 * C₀
  have hM_Φ_pos : 0 < M_Φ := by positivity
  let B_hi : ℝ := 2 * M_Φ / (1 / 16 : ℝ) ^ 2
  have hB_hi_pos : 0 < B_hi := by positivity
  let r_dec : ℝ := Real.exp (-min 1 δ)
  have hr_dec_pos : 0 < r_dec := Real.exp_pos _
  have hr_dec_lt : r_dec < 1 := Real.exp_lt_one_iff.mpr (by have := lt_min zero_lt_one hδ; linarith)
  let C_dec : ℝ := 2 / (1 - r_dec)
  have hC_dec_pos : 0 < C_dec := div_pos (by norm_num) (by linarith)
  let θ₀ : ℝ := Complex.annulusExponent (1 / 8) (3 / 8) (1 / 4)
  have hθ₀_lt : θ₀ < 1 := by
    have hθ₀_eq : θ₀ = (Real.log (1 / 4) - Real.log (1 / 8)) /
        (Real.log (3 / 8) - Real.log (1 / 8)) :=
      Complex.annulusExponent_eq_sub_div_sub (by norm_num) (by norm_num) (by norm_num)
    have hlog1 : Real.log (1 / 8) < Real.log (1 / 4) := Real.log_lt_log (by norm_num) (by norm_num)
    have hlog2 : Real.log (1 / 4) < Real.log (3 / 8) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [hθ₀_eq, div_lt_one (by linarith)]; linarith
  let K : ℕ := ⌈8 * (Y + 1 / 2)⌉₊
  let q : ℝ := (1 - θ₀) ^ K
  have hq_pos : 0 < q := pow_pos (by linarith) K
  let c_low : ℝ := (11 / 21) * Real.exp (-2 * Real.pi * Y * M_L)
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have ha_step_lower : ∀ k : ℕ, ((k : ℝ) + 1) * δ ≤ a (k + 1) := by
    intro k
    induction k with
    | zero => have h := (hstep 0).1; rw [ha0, sub_zero] at h; simpa using h
    | succ k ih => have h := (hstep (k + 1)).1; push_cast at ih ⊢; linarith
  have hb_step_lower : ∀ k : ℕ, ((k : ℝ) + 1) * δ ≤ b (k + 1) := by
    intro k
    induction k with
    | zero => have h := (hstep 0).2.1; rw [hb0, sub_zero] at h; simpa using h
    | succ k ih => have h := (hstep (k + 1)).2.1; push_cast at ih ⊢; linarith
  have hc_lower : ∀ r : ℕ, ((r : ℝ) + 1) * δ ≤ c r := by
    intro r
    induction r with
    | zero => simpa using hc0
    | succ r ih => have h := (hstep r).2.2.1; push_cast at ih ⊢; linarith
  have hd_lower : ∀ r : ℕ, ((r : ℝ) + 1) * δ ≤ d' r := by
    intro r
    induction r with
    | zero => simpa using hd0
    | succ r ih => have h := (hstep r).2.2.2; push_cast at ih ⊢; linarith
  have hc_shift_lower : ∀ j : ℕ, ((j : ℝ) + 1) * δ ≤ c (N + j) := fun j ↦ by
    have h1 := hc_lower (N + j); push_cast at h1 ⊢; nlinarith only [hδ, h1]
  have hd_shift_lower : ∀ j : ℕ, ((j : ℝ) + 1) * δ ≤ d' (N + j) := fun j ↦ by
    have h1 := hd_lower (N + j); push_cast at h1 ⊢; nlinarith only [hδ, h1]
  let R_σ : Set ℂ := Set.Ioo (0 : ℝ) 1 ×ℂ Set.Ioo (-(Y + 1)) (Y + 1)
  have hR_open : IsOpen R_σ := isOpen_Ioo.reProdIm isOpen_Ioo
  obtain ⟨Φ, A, B, hΦ_holo, hΦ_bound_R, hΦ_neg, hΦ_pos⟩ :=
    exists_gluedPotential_on_rect hδ hY_ge1 hσ ha_step_lower hb_step_lower
      hc_shift_lower hd_shift_lower horth
  let Ψ : ℂ → ℂ := iteratedDeriv 2 Φ
  have hΨ_holo : DifferentiableOn ℂ Ψ R_σ := by
    have hana := hΦ_holo.analyticOnNhd hR_open
    intro z hz
    have hd2 : DifferentiableAt ℂ (deriv (deriv Φ)) z := (hana z hz).deriv.deriv.differentiableAt
    have heq : Ψ = deriv (deriv Φ) := by ext w; simp [Ψ, iteratedDeriv_succ]
    rw [heq]; exact hd2.differentiableWithinAt
  have hΨ_B_hi : ∀ z : ℂ, Metric.closedBall z (1 / 16) ⊆ R_σ → ‖Ψ z‖ ≤ B_hi := fun z hz ↦
    norm_iteratedDeriv2_le_of_differentiableOn_closedBall (by norm_num) hM_Φ_pos.le
      (hΦ_holo.mono hz) fun w hw ↦ hΦ_bound_R w (hz (Metric.sphere_subset_closedBall hw))
  have hΨ_hi_strip : ∀ z : ℂ, 1 / 4 ≤ σ * z.im → ‖Ψ z‖ ≤ C_dec * r_dec ^ (N + 1) := fun z hz ↦
    gluedPotential_hi_strip_bound (A := A) (B := B) hσ hδ
      (fun j ↦ hc_lower (N + j)) (fun j ↦ hd_lower (N + j)) hΦ_pos hz
  let A₀ : ℝ := min B_hi (C_dec * r_dec ^ (N + 1))
  have hA₀_pos : 0 < A₀ := lt_min hB_hi_pos (mul_pos hC_dec_pos (pow_pos hr_dec_pos _))
  let z₀ : ℂ := (1 / 2 : ℂ) - Complex.I * (σ : ℂ) * (Y : ℂ)
  have hΨ_top_disc : ∀ w ∈
      Metric.closedBall ((1 / 2 : ℂ) + Complex.I * (σ : ℂ) * ((1 / 2 : ℝ) : ℂ)) (1 / 8),
      ‖Ψ w‖ ≤ A₀ := by
    intro w hw
    set c₀ : ℂ := (1 / 2 : ℂ) + Complex.I * (σ : ℂ) * ((1 / 2 : ℝ) : ℂ)
    have hwc : ‖w - c₀‖ ≤ 1 / 8 := mem_closedBall_iff_norm.mp hw
    have him_abs : |σ * w.im - 1 / 2| ≤ 1 / 8 := by
      have h1 : (w - c₀).im = w.im - σ * (1 / 2) := by dsimp [c₀]; simp
      have h2 : |w.im - σ * (1 / 2)| ≤ 1 / 8 := by
        rw [← h1]; exact (Complex.abs_im_le_norm _).trans hwc
      have h3 : σ * w.im - 1 / 2 = σ * (w.im - σ * (1 / 2)) := by
        calc σ * w.im - 1 / 2 = σ * w.im - σ ^ 2 * (1 / 2) := by rw [hσ_sq]; ring
          _ = σ * (w.im - σ * (1 / 2)) := by ring
      rw [h3, abs_mul, hσ_abs, one_mul]; exact h2
    rw [abs_le] at him_abs
    have hball : Metric.closedBall w (1 / 16) ⊆ R_σ := by
      intro z hz
      have hzc : ‖z - c₀‖ ≤ 3 / 16 := by
        calc ‖z - c₀‖ = ‖(z - w) + (w - c₀)‖ := by ring_nf
          _ ≤ ‖z - w‖ + ‖w - c₀‖ := norm_add_le _ _
          _ ≤ 1 / 16 + 1 / 8 := add_le_add (mem_closedBall_iff_norm.mp hz) hwc
          _ = 3 / 16 := by norm_num
      have hre_z : |z.re - 1 / 2| ≤ 3 / 16 := by
        have h1 : (z - c₀).re = z.re - 1 / 2 := by dsimp [c₀]; simp
        rw [← h1]; exact (Complex.abs_re_le_norm _).trans hzc
      have him_z : |σ * z.im - 1 / 2| ≤ 3 / 16 := by
        have h1 : (z - c₀).im = z.im - σ * (1 / 2) := by dsimp [c₀]; simp
        have h2 : |z.im - σ * (1 / 2)| ≤ 3 / 16 := by
          rw [← h1]; exact (Complex.abs_im_le_norm _).trans hzc
        have h3 : σ * z.im - 1 / 2 = σ * (z.im - σ * (1 / 2)) := by
          calc σ * z.im - 1 / 2 = σ * z.im - σ ^ 2 * (1 / 2) := by rw [hσ_sq]; ring
            _ = σ * (z.im - σ * (1 / 2)) := by ring
        rw [h3, abs_mul, hσ_abs, one_mul]; exact h2
      rw [abs_le] at hre_z him_z
      refine Complex.mem_reProdIm.mpr
        ⟨⟨by linarith only [hre_z.1], by linarith only [hre_z.2]⟩, ?_⟩
      rcases hσ with rfl | rfl <;> constructor <;> linarith only [him_z.1, him_z.2, hY_ge1]
    exact le_min (hΨ_B_hi w hball) (hΨ_hi_strip w (by linarith only [him_abs.1]))
  have hΨ_upper : ‖Ψ z₀‖ < c_low := by
    have hchain := threeCircles_chain_bound (Ψ := Ψ) (σ := σ) (Y := Y) (A₀ := A₀) (B_hi := B_hi)
      hσ hY_ge1 hA₀_pos (min_le_left _ _) hΨ_holo hΨ_B_hi hΨ_top_disc
    have hA₀_div : A₀ / B_hi = min 1 (C_dec * r_dec ^ (N + 1) / B_hi) := by
      dsimp [A₀]
      rcases le_total B_hi (C_dec * r_dec ^ (N + 1)) with hle | hle
      · rw [min_eq_left hle, div_self hB_hi_pos.ne', min_eq_left ((one_le_div hB_hi_pos).mpr hle)]
      · rw [min_eq_right hle, min_eq_right ((div_le_one hB_hi_pos).mpr hle)]
    dsimp [z₀] at hchain
    rw [hA₀_div] at hchain
    have hN_lt' : B_hi * (min 1 (C_dec * r_dec ^ (N + 1) / B_hi)) ^ ((1 - θ₀) ^ K) < c_low :=
      hN_lt
    linarith only [hchain, hN_lt']
  have hΨ_lower : c_low ≤ ‖Ψ z₀‖ :=
    gluedPotential_bottom_lower_bound hσ hδ hη hY_pos hexp_δY hexp_ηY ha1_ML hη_ab
      (fun k ↦ ⟨(hstep k).1, (hstep k).2.1⟩) ha_step_lower hb_step_lower hΦ_neg
  linarith only [hΨ_upper, hΨ_lower]

private lemma exists_pos_period_enumFst_gaps {t : ℝ} (ht : t ≠ -1 / 2)
    {Λ : Set (EuclideanSpace ℝ (Fin 2))} (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Λ) :
    ∃ p : ℕ, 0 < p ∧ ∀ n : ℤ,
      enumFst hΛ h0 (n + 1 + (p : ℤ)) - enumFst hΛ h0 (n + (p : ℤ)) =
        enumFst hΛ h0 (n + 1) - enumFst hΛ h0 n := by
  by_contra hnot_per
  obtain ⟨δ, M_L, η, hδ, hδ_ML, hη, hprof⟩ :=
    exists_mismatch_profile_of_not_periodic ht hΛ h0 hnot_per
  let S₀ : ℝ := ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2
  let C₀ : ℝ := (2 / (4 * Real.pi ^ 2 * δ ^ 2)) * S₀
  let μ : ℝ := min δ η
  have hμ_pos : 0 < μ := lt_min hδ hη
  let Y : ℝ := max 1 (1 / μ)
  let M_Φ : ℝ := 4 * C₀ * (Y + 3) + 3 * C₀
  let B_hi : ℝ := 2 * M_Φ / (1 / 16 : ℝ) ^ 2
  let r_dec : ℝ := Real.exp (-min 1 δ)
  have hr_dec_pos : 0 < r_dec := Real.exp_pos _
  have hr_dec_lt : r_dec < 1 := Real.exp_lt_one_iff.mpr (by have := lt_min zero_lt_one hδ; linarith)
  let C_dec : ℝ := 2 / (1 - r_dec)
  let θ₀ : ℝ := Complex.annulusExponent (1 / 8) (3 / 8) (1 / 4)
  have hθ₀_lt : θ₀ < 1 := by
    have hθ₀_eq : θ₀ = (Real.log (1 / 4) - Real.log (1 / 8)) /
        (Real.log (3 / 8) - Real.log (1 / 8)) :=
      Complex.annulusExponent_eq_sub_div_sub (by norm_num) (by norm_num) (by norm_num)
    have hlog1 : Real.log (1 / 8) < Real.log (1 / 4) := Real.log_lt_log (by norm_num) (by norm_num)
    have hlog2 : Real.log (1 / 4) < Real.log (3 / 8) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [hθ₀_eq, div_lt_one (by linarith)]; linarith
  let K : ℕ := ⌈8 * (Y + 1 / 2)⌉₊
  let q : ℝ := (1 - θ₀) ^ K
  have hq_pos : 0 < q := pow_pos (by linarith) K
  let c_low : ℝ := (11 / 21) * Real.exp (-2 * Real.pi * Y * M_L)
  have hc_low_pos : 0 < c_low := by positivity
  have hu_tendsto : Tendsto (mismatchUpperBound δ M_L η) atTop (𝓝 0) := by
    change Tendsto (fun N : ℕ ↦ B_hi * (min 1 (C_dec * r_dec ^ (N + 1) / B_hi)) ^ q) atTop (𝓝 0)
    have h1 : Tendsto (fun N : ℕ ↦ r_dec ^ (N + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_dec_pos.le hr_dec_lt).comp
        (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun N : ℕ ↦ min 1 (C_dec * r_dec ^ (N + 1) / B_hi)) atTop (𝓝 0) := by
      have h2' : Tendsto (fun N : ℕ ↦ C_dec * r_dec ^ (N + 1) / B_hi) atTop (𝓝 0) := by
        simpa using (h1.const_mul C_dec).div_const B_hi
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).min h2'
    have h3 : Tendsto (fun N : ℕ ↦ (min 1 (C_dec * r_dec ^ (N + 1) / B_hi)) ^ q) atTop (𝓝 0) := by
      have hcont : Continuous fun x : ℝ ↦ x ^ q := Real.continuous_rpow_const hq_pos.le
      simpa [Function.comp_def, Real.zero_rpow hq_pos.ne'] using (hcont.tendsto 0).comp h2
    simpa using h3.const_mul B_hi
  have hlow_pos : 0 < mismatchLowerBound δ M_L η := hc_low_pos
  obtain ⟨N, hN_lt⟩ := (hu_tendsto.eventually (gt_mem_nhds hlow_pos)).exists
  obtain ⟨σ, a, b, c, d', hσ, ha0, hb0, ha1_ML, hb1_ML, hη_ab, hstep, hc0, hd0, _, horth⟩ := hprof N
  exact contradiction_of_mismatch_profile hδ hδ_ML hη hN_lt
    hσ ha0 hb0 ha1_ML hb1_ML hη_ab hstep hc0 hd0 horth

/-- For `t ≠ -1 / 2`, the first-coordinate projection of any spectrum `Λ` of `twoSegmentMeasure t`
containing `0` is periodic with a positive half-integer period `(m : ℝ) / 2`. -/
theorem exists_pos_half_int_period_fst_of_isSpectralPair {t : ℝ} (ht : t ≠ -1 / 2)
    {Λ : Set (EuclideanSpace ℝ (Fin 2))} (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Λ) :
    ∃ m : ℕ, 0 < m ∧
      ∀ x : ℝ,
        x ∈ (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ ↔
          x + (m : ℝ) / 2 ∈ (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ := by
  obtain ⟨p, hp, hper⟩ := exists_pos_period_enumFst_gaps ht hΛ h0
  let e : ℤ → ℝ := enumFst hΛ h0
  let T : ℝ := e (p : ℤ) - e 0
  have hT_pos : 0 < T := sub_pos.mpr (strictMono_enumFst hΛ h0 (Int.natCast_pos.mpr hp))
  have he_add_p : ∀ n : ℤ, e (n + (p : ℤ)) = e n + T := by
    intro n
    refine Int.induction_on n (by simp [e, T]) (fun m ih ↦ ?_) (fun m ih ↦ ?_)
    · have h := hper (m : ℤ); dsimp [e] at ih ⊢; linarith
    · have h := hper (-(m : ℤ) - 1)
      have hi1 : -(m : ℤ) - 1 + 1 + (p : ℤ) = -(m : ℤ) + (p : ℤ) := by omega
      have hi2 : -(m : ℤ) - 1 + 1 = -(m : ℤ) := by omega
      rw [hi1, hi2] at h
      dsimp [e] at ih ⊢; linarith
  have he_add_mul : ∀ (n k : ℤ), e (n + k * (p : ℤ)) = e n + (k : ℝ) * T := by
    intro n k
    refine Int.induction_on k (by simp) (fun m ih ↦ ?_) (fun m ih ↦ ?_)
    · rw [show n + ((m : ℤ) + 1) * (p : ℤ) = (n + (m : ℤ) * (p : ℤ)) + (p : ℤ) by ring,
        he_add_p, ih]
      push_cast; ring
    · have h := he_add_p (n + (-(m : ℤ) - 1) * (p : ℤ))
      rw [show n + (-(m : ℤ) - 1) * (p : ℤ) + (p : ℤ) = n + -(m : ℤ) * (p : ℤ) by ring] at h
      rw [ih] at h; push_cast at h ⊢; linarith
  let Λ₁ : Set ℝ := (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ
  have hper_Λ₁ : ∀ x : ℝ, x ∈ Λ₁ ↔ x + T ∈ Λ₁ := by
    intro x
    change x ∈ (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ ↔
      x + T ∈ (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ
    rw [← range_enumFst hΛ h0]
    refine ⟨?_, ?_⟩
    · rintro ⟨n, rfl⟩
      refine ⟨n + (p : ℤ), ?_⟩
      change e (n + (p : ℤ)) = e n + T
      exact he_add_p n
    · rintro ⟨n, hn⟩
      refine ⟨n - (p : ℤ), ?_⟩
      change e (n - (p : ℤ)) = x
      have h := he_add_p (n - (p : ℤ))
      rw [sub_add_cancel] at h
      change e n = x + T at hn
      linarith
  have h2T : 2 * T = (p : ℝ) := by
    have he_bij : Function.Bijective fun n : ℤ ↦ (⟨e n, enumFst_mem hΛ h0 n⟩ : Λ₁) := by
      refine ⟨fun _ _ h ↦ (strictMono_enumFst hΛ h0).injective (Subtype.ext_iff.mp h), ?_⟩
      rintro ⟨x, hx⟩
      have hx' : x ∈ Set.range (enumFst hΛ h0) := (range_enumFst hΛ h0).symm ▸ hx
      obtain ⟨n, rfl⟩ := hx'; exact ⟨n, rfl⟩
    let eqZ : ℤ ≃ Λ₁ := Equiv.ofBijective _ he_bij
    have hpt_two : ∀ w : ℝ, (∑' n : ℤ, unitSinc (w - e n) ^ 2) = 2 := fun w ↦ by
      have heq := eqZ.tsum_eq (fun l₁ : Λ₁ ↦ unitSinc (w - l₁.1) ^ 2)
      change (∑' n : ℤ, unitSinc (w - e n) ^ 2) =
        ∑' l₁ : (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ, unitSinc (w - l₁.1) ^ 2 at heq
      exact heq.trans (two_eq_tsum_unitSinc_sq_fst hΛ w).2
    let eqGrid : Fin p × ℤ ≃ ℤ :=
      { toFun := fun ⟨r, k⟩ ↦ (r : ℤ) + k * (p : ℤ)
        invFun := fun n ↦
          (⟨(n % (p : ℤ)).toNat, by
            have hpZ : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
            have h1 := Int.emod_nonneg n hpZ.ne'
            have h2 := Int.emod_lt_of_pos n hpZ
            omega⟩, n / (p : ℤ))
        left_inv := fun ⟨r, k⟩ ↦ by
          have hpZ : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
          ext
          · dsimp only
            have hmod : ((r : ℤ) + k * (p : ℤ)) % (p : ℤ) = (r : ℤ) := by
              rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg _)
                (Int.ofNat_lt.mpr r.isLt)]
            rw [hmod, Int.toNat_natCast]
          · dsimp only
            rw [Int.add_mul_ediv_right _ _ hpZ.ne',
              Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r.isLt), zero_add]
        right_inv := fun n ↦ by
          have hpZ : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
          have hnn : 0 ≤ n % (p : ℤ) := Int.emod_nonneg n hpZ.ne'
          simp only [Int.ofNat_toNat, max_eq_left hnn]
          linarith [Int.emod_add_mul_ediv n (p : ℤ)] }
    have hlint_lhs : (∫⁻ w in Set.Ioc (0 : ℝ) T, (2 : ℝ≥0∞)) = ENNReal.ofReal (2 * T) := by
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have hlint_rhs : (∫⁻ w in Set.Ioc (0 : ℝ) T,
        ∑' n : ℤ, ENNReal.ofReal (unitSinc (w - e n) ^ 2)) = ENNReal.ofReal (p : ℝ) := by
      have hmeas : ∀ n : ℤ, Measurable fun w : ℝ ↦ ENNReal.ofReal (unitSinc (w - e n) ^ 2) :=
        fun n ↦
          (by fun_prop : Continuous fun w : ℝ ↦ unitSinc (w - e n) ^ 2).measurable.ennreal_ofReal
      rw [lintegral_tsum fun n ↦ (hmeas n).aemeasurable,
        ← eqGrid.tsum_eq fun n ↦ ∫⁻ w in Set.Ioc (0 : ℝ) T, ENNReal.ofReal (unitSinc (w - e n) ^ 2),
        tsum_prod']
      have hinner : ∀ r : Fin p,
          (∑' k : ℤ, ∫⁻ w in Set.Ioc (0 : ℝ) T,
            ENNReal.ofReal (unitSinc (w - e (eqGrid (r, k))) ^ 2)) = 1 := by
        intro r
        have hshift_int : ∀ k : ℤ,
            (∫⁻ w in Set.Ioc (0 : ℝ) T, ENNReal.ofReal (unitSinc (w - e (eqGrid (r, k))) ^ 2)) =
            ∫⁻ u in Set.Ioc (-e (r : ℤ) - (k : ℝ) * T) (-e (r : ℤ) - (k : ℝ) * T + T),
              ENNReal.ofReal (unitSinc u ^ 2) := by
          intro k
          let c : ℝ := -e (r : ℤ) - (k : ℝ) * T
          have heq_f : (fun w : ℝ ↦ ENNReal.ofReal (unitSinc (w - e (eqGrid (r, k))) ^ 2)) =
              fun w : ℝ ↦ ENNReal.ofReal (unitSinc (w + c) ^ 2) := by
            ext w; dsimp [eqGrid, c]; rw [he_add_mul]; congr 3; ring
          rw [heq_f]
          have hsub : (∫⁻ u : ℝ, ENNReal.ofReal (unitSinc u ^ 2)
              ∂(Measure.map (· + c) (volume.restrict (Set.Ioc (0 : ℝ) T)))) =
              ∫⁻ w in Set.Ioc (0 : ℝ) T, ENNReal.ofReal (unitSinc (w + c) ^ 2) :=
            lintegral_map (by fun_prop) (measurable_add_const c)
          have hmap : Measure.map (· + c) (volume.restrict (Set.Ioc (0 : ℝ) T)) =
              volume.restrict (Set.Ioc c (c + T)) := by
            have h1 : (· + c) ⁻¹' Set.Ioc c (c + T) = Set.Ioc (0 : ℝ) T := by
              ext u
              simp only [Set.mem_preimage, Set.mem_Ioc]
              constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
            rw [← h1, ← Measure.restrict_map (measurable_add_const _) measurableSet_Ioc,
              map_add_right_eq_self]
          rw [← hsub, hmap]
        simp_rw [hshift_int]
        let eqNeg : ℤ ≃ ℤ := Equiv.ofBijective (fun k : ℤ ↦ -k) neg_involutive.bijective
        rw [← eqNeg.tsum_eq]
        let I : ℤ → Set ℝ := fun m ↦
          Set.Ioc (-e (r : ℤ) + (m : ℝ) * T) (-e (r : ℤ) + ((m : ℝ) + 1) * T)
        have hI_meas : ∀ m : ℤ, MeasurableSet (I m) := fun _ ↦ measurableSet_Ioc
        have hI_disj : Pairwise fun m₁ m₂ ↦ Disjoint (I m₁) (I m₂) := by
          intro m₁ m₂ hne
          rw [Set.disjoint_left]
          intro u hu1 hu2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
            have hm : ((m₁ : ℝ) + 1) * T ≤ (m₂ : ℝ) * T := mul_le_mul_of_nonneg_right hle hT_pos.le
            linarith [hu1.2, hu2.1]
          · have hle : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
            have hm : ((m₂ : ℝ) + 1) * T ≤ (m₁ : ℝ) * T := mul_le_mul_of_nonneg_right hle hT_pos.le
            linarith [hu2.2, hu1.1]
        have hI_union : (⋃ m : ℤ, I m) = Set.univ := by
          ext u
          simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          let m : ℤ := ⌈(u + e (r : ℤ)) / T⌉ - 1
          refine ⟨m, ?_, ?_⟩
          · dsimp [I, m]
            have hlt : (⌈(u + e (r : ℤ)) / T⌉ : ℝ) - 1 < (u + e (r : ℤ)) / T :=
              sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one ((u + e (r : ℤ)) / T))
            have hmul := (lt_div_iff₀ hT_pos).mp hlt
            push_cast; linarith
          · dsimp [I, m]
            have hle : (u + e (r : ℤ)) / T ≤ (⌈(u + e (r : ℤ)) / T⌉ : ℝ) :=
              Int.le_ceil ((u + e (r : ℤ)) / T)
            have hmul := (div_le_iff₀ hT_pos).mp hle
            push_cast; linarith
        have hterm_eq : ∀ m : ℤ,
            (∫⁻ u in Set.Ioc (-e (r : ℤ) - ((eqNeg m : ℤ) : ℝ) * T)
              (-e (r : ℤ) - ((eqNeg m : ℤ) : ℝ) * T + T),
              ENNReal.ofReal (unitSinc u ^ 2)) =
            ∫⁻ u in I m, ENNReal.ofReal (unitSinc u ^ 2) := fun m ↦ by
          have hset : Set.Ioc (-e (r : ℤ) - ((eqNeg m : ℤ) : ℝ) * T)
              (-e (r : ℤ) - ((eqNeg m : ℤ) : ℝ) * T + T) = I m := by
            dsimp [eqNeg, I]
            push_cast
            congr 1 <;> ring
          rw [hset]
        simp_rw [hterm_eq]
        rw [← lintegral_iUnion hI_meas hI_disj, hI_union, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal integrable_unitSinc_sq
            (ae_of_all _ fun _ ↦ sq_nonneg _),
          integral_unitSinc_sq_eq_one, ENNReal.ofReal_one]
      simp_rw [hinner]
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        ENNReal.ofReal_natCast]
    have hlint_eq : (∫⁻ w in Set.Ioc (0 : ℝ) T, (2 : ℝ≥0∞)) =
        ∫⁻ w in Set.Ioc (0 : ℝ) T, ∑' n : ℤ, ENNReal.ofReal (unitSinc (w - e n) ^ 2) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun w _ ↦ ?_
      have hs_enn : (∑' n : ℤ, ENNReal.ofReal (unitSinc (w - e n) ^ 2)) =
          ENNReal.ofReal (∑' n : ℤ, unitSinc (w - e n) ^ 2) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
          (eqZ.summable_iff.mpr (two_eq_tsum_unitSinc_sq_fst hΛ w).1)).symm
      rw [hs_enn, hpt_two w]
      norm_num
    rw [hlint_lhs, hlint_rhs] at hlint_eq
    exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) (Nat.cast_nonneg p)).mp hlint_eq
  refine ⟨p, hp, fun x ↦ ?_⟩
  have hT_half : T = (p : ℝ) / 2 := by linarith
  have h := hper_Λ₁ x
  dsimp [Λ₁] at h
  rwa [hT_half] at h

/-- For `t ≠ -1 / 2`, the second-coordinate projection of any spectrum `Λ` of `twoSegmentMeasure t`
containing `0` is periodic with a positive half-integer period `(m : ℝ) / 2`. -/
theorem exists_pos_half_int_period_snd_of_isSpectralPair {t : ℝ} (ht : t ≠ -1 / 2)
    {Λ : Set (EuclideanSpace ℝ (Fin 2))} (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Λ) :
    ∃ m : ℕ, 0 < m ∧
      ∀ y : ℝ,
        y ∈ (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 1) '' Λ ↔
          y + (m : ℝ) / 2 ∈ (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 1) '' Λ := by
  let Λ' : Set (EuclideanSpace ℝ (Fin 2)) := swapEuclideanFinTwo '' Λ
  have hΛ' : IsSpectralPair (twoSegmentMeasure t) Λ' := (isSpectralPair_swap_iff t Λ).mpr hΛ
  have h0' : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Λ' := ⟨0, h0, by simp⟩
  obtain ⟨m, hm, hper⟩ := exists_pos_half_int_period_fst_of_isSpectralPair ht hΛ' h0'
  have himg : (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ' =
      (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 1) '' Λ := by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
      exact ⟨l, hl, swapEuclideanFinTwo_apply_zero l⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨swapEuclideanFinTwo l, ⟨l, hl, rfl⟩, swapEuclideanFinTwo_apply_zero l⟩
  refine ⟨m, hm, fun y ↦ ?_⟩
  have h := hper y
  simpa [himg] using h

end Periodicity

end Papers.arxiv_2501_11367
