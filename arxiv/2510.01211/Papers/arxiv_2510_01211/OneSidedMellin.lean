module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetano Agazzotti, Jean-Philippe Aguilar,
   "Fast and explicit European option pricing under tempered stable processes", arXiv:2510.01211
   (v2), https://arxiv.org/abs/2510.01211. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01211.Distributions
public import Papers.arxiv_2510_01211.MellinBarnes

import PaperLib.Analysis.MellinTransform.Strip
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# One-Sided Tempered Stable Mellin–Barnes Density Representation

Formalization of Section 3.2 (one-sided Proposition 3.1) of
`sections/3_series_ts_new_notations.tex` in Agazzotti and Aguilar (`arXiv:2510.01211v2`) under
standard Lean axioms:

- `tsOneSidedScale`, `tsOneSidedScale_pos`: scale $a = -\alpha\Gamma(-\beta) > 0$.
- `integrable_tsOneSided_mbIntegrand`: vertical integrability of the 1D Mellin–Barnes kernel.
- `tsPlusDensity_eq_mellinBarnes`, `tsPlusDensity_eq_mellinBarnes_re`,
  `tsPlusDensity_eq_mellinBarnesIntegral`: **Proposition 3.1**
  along any vertical contour $\Re(s) = c < 0$.

## Source correspondence

- `sections/3_series_ts_new_notations.tex`: `\label{prop:density-Mellin-TS}` (Section 3.2).
-/

public section
noncomputable section

namespace Papers.arxiv_2510_01211

open Filter Function MeasureTheory Set Topology
open scoped Real Topology

/-! ### Section 3.2: One-Sided Mellin–Barnes Representation (Proposition 3.1) -/

/-- One-sided tempered stable scale $a = -\alpha \Gamma(-\beta)$. -/
def tsOneSidedScale (α β : ℝ) : ℝ := -α * Real.Gamma (-β)

theorem tsOneSidedScale_def (α β : ℝ) : tsOneSidedScale α β = -α * Real.Gamma (-β) := by
  delta tsOneSidedScale; rfl

/-- Positivity of $a = -\alpha \Gamma(-\beta)$ for $\alpha > 0$ and $\beta \in (0, 1)$. -/
theorem tsOneSidedScale_pos {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 < tsOneSidedScale α β := by
  have hrec := Real.Gamma_add_one (neg_ne_zero.mpr hβ0.ne')
  have hpos : 0 < Real.Gamma (-β + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [hrec] at hpos
  rw [tsOneSidedScale_def]
  nlinarith

theorem norm_sin_add_mul_I_le (a b : ℝ) :
    ‖Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I)‖ ≤ Real.exp |b| := by
  have h1 : ‖Complex.exp (-((a : ℂ) + (b : ℂ) * Complex.I) * Complex.I)‖ = Real.exp b := by
    rw [Complex.norm_exp]; simp
  have h2 : ‖Complex.exp (((a : ℂ) + (b : ℂ) * Complex.I) * Complex.I)‖ = Real.exp (-b) := by
    rw [Complex.norm_exp]; simp
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  calc ‖Complex.exp (-((a : ℂ) + (b : ℂ) * Complex.I) * Complex.I) -
          Complex.exp (((a : ℂ) + (b : ℂ) * Complex.I) * Complex.I)‖ / 2
      ≤ (‖Complex.exp (-((a : ℂ) + (b : ℂ) * Complex.I) * Complex.I)‖ +
          ‖Complex.exp (((a : ℂ) + (b : ℂ) * Complex.I) * Complex.I)‖) / 2 :=
        div_le_div_of_nonneg_right (norm_sub_le _ _) zero_le_two
    _ = (Real.exp b + Real.exp (-b)) / 2 := by rw [h1, h2]
    _ ≤ (Real.exp |b| + Real.exp |b|) / 2 := by gcongr <;> [exact le_abs_self b; exact neg_le_abs b]
    _ = Real.exp |b| := by ring

theorem inv_Gamma_neg_eq {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    (Complex.Gamma (-s))⁻¹ = -(Complex.sin (Real.pi * s) / Real.pi) * Complex.Gamma (1 + s) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsin : Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h0
    apply hs k
    have hk' := congrArg (· * (Real.pi : ℂ)⁻¹) hk
    simpa [mul_assoc, hpi, mul_comm (Real.pi : ℂ)] using hk'
  have href := Complex.Gamma_mul_Gamma_one_sub (-s)
  rw [sub_neg_eq_add, add_comm 1 s, mul_neg, Complex.sin_neg, div_neg] at href
  have hG : Complex.Gamma (-s) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at href
    exact div_ne_zero hpi hsin (neg_eq_zero.mp href.symm)
  have href' : Complex.Gamma (-s) * Complex.Gamma (1 + s) =
      -(Real.pi / Complex.sin (Real.pi * s)) := by
    rwa [show 1 + s = s + 1 by ring]
  calc (Complex.Gamma (-s))⁻¹
      = (Complex.Gamma (-s))⁻¹ * ((Complex.Gamma (-s) * Complex.Gamma (1 + s)) *
          (-(Complex.sin ((Real.pi : ℂ) * s) / Real.pi))) := by
        rw [href', show -(↑Real.pi / Complex.sin (↑Real.pi * s)) *
          -(Complex.sin (↑Real.pi * s) / ↑Real.pi) = 1 by field_simp [hpi, hsin], mul_one]
    _ = -(Complex.sin (Real.pi * s) / Real.pi) * Complex.Gamma (1 + s) := by field_simp [hG]

private lemma norm_Gamma_neg_div_Gamma_neg_strip_bound {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (c₀ c₁ : ℝ) :
    ∃ C > 0, ∀ c ∈ Icc c₀ c₁, ∀ y : ℝ, 1 ≤ |y| →
      ‖Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ)) /
          Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        C * |y| ^ (c + 1 - c / β) * Real.exp (-(Real.pi / 2) * (β⁻¹ - 1) * |y|) := by
  obtain ⟨_, u₁, _, hu₁, hst₁⟩ := Complex.exists_vertical_strip_Gamma_bounds (-c₁ / β) (-c₀ / β)
  obtain ⟨_, u₂, _, hu₂, hst₂⟩ := Complex.exists_vertical_strip_Gamma_bounds (1 + c₀) (1 + c₁)
  refine ⟨(u₁ * u₂ / Real.pi) * (β ^ (c₁ / β + 1 / 2) + β ^ (c₀ / β + 1 / 2)),
    by positivity, fun c hc y hy1 ↦ ?_⟩
  let s : ℂ := (c : ℂ) + (y : ℂ) * Complex.I
  have hy0 : y ≠ 0 := abs_pos.mp (by linarith)
  have hrefl := inv_Gamma_neg_eq (s := s) fun k hk ↦ hy0 (by simpa [s] using congrArg Complex.im hk)
  have hprod_eq : Complex.Gamma (-s / (β : ℂ)) / Complex.Gamma (-s) =
      Complex.Gamma (-s / (β : ℂ)) *
        (-(Complex.sin ((Real.pi : ℂ) * s) / Real.pi) * Complex.Gamma (1 + s)) := by
    rw [div_eq_mul_inv, hrefl]
  have harg1 : -s / (β : ℂ) = (((-c / β : ℝ) : ℂ) + ((-y / β : ℝ) : ℂ) * Complex.I) := by
    simp only [s]; push_cast; ring_nf
  have harg2 : 1 + s = (((1 + c : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
    simp only [s]; push_cast; ring
  have harg3 : (Real.pi : ℂ) * s =
      (((Real.pi * c : ℝ) : ℂ) + ((Real.pi * y : ℝ) : ℂ) * Complex.I) := by
    simp only [s]; push_cast; ring
  have hy_div_ge : 1 ≤ |-y / β| := by
    rw [abs_div, abs_neg, abs_of_pos hβ0, one_le_div hβ0]; linarith
  have h1 := (hst₁ (-c / β)
    ⟨div_le_div_of_nonneg_right (neg_le_neg hc.2) hβ0.le,
     div_le_div_of_nonneg_right (neg_le_neg hc.1) hβ0.le⟩ (-y / β) hy_div_ge).2
  have h2 := (hst₂ (1 + c) ⟨by linarith [hc.1], by linarith [hc.2]⟩ y hy1).2
  have hsin_le : ‖Complex.sin ((Real.pi : ℂ) * s) / Real.pi‖ ≤
      Real.exp (Real.pi * |y|) / Real.pi := by
    rw [harg3, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
    simpa [abs_mul, abs_of_pos Real.pi_pos] using
      norm_sin_add_mul_I_le (Real.pi * c) (Real.pi * y)
  have hya : 0 < |y| := by linarith
  have hy_abs : |-y / β| = |y| / β := by rw [abs_div, abs_neg, abs_of_pos hβ0]
  have hrpow1 : (|y| / β) ^ (-c / β - 1 / 2) =
      β ^ (c / β + 1 / 2) * |y| ^ (-c / β - 1 / 2) := by
    rw [div_eq_mul_inv, Real.mul_rpow hya.le (inv_pos.mpr hβ0).le,
      Real.inv_rpow hβ0.le, ← Real.rpow_neg hβ0.le]
    ring_nf
  have hβ_pow_le : β ^ (c / β + 1 / 2) ≤ β ^ (c₁ / β + 1 / 2) + β ^ (c₀ / β + 1 / 2) :=
    (Real.rpow_le_rpow_of_exponent_ge hβ0 hβ1.le
      (by have := div_le_div_of_nonneg_right hc.1 hβ0.le; linarith)).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg hβ0.le _))
  have hrpow_comb : |y| ^ (-c / β - 1 / 2) * |y| ^ (1 + c - 1 / 2) = |y| ^ (c - c / β) := by
    rw [← Real.rpow_add hya, show (-c / β - 1 / 2) + (1 + c - 1 / 2) = c - c / β by ring]
  have hexp_comb :
      Real.exp (-Real.pi * (|y| / β) / 2) * Real.exp (Real.pi * |y|) *
          Real.exp (-Real.pi * |y| / 2) =
        Real.exp (-(Real.pi / 2) * (β⁻¹ - 1) * |y|) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  have h1_le_y : |y| ^ (c - c / β) ≤ |y| ^ (c + 1 - c / β) :=
    Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
  rw [hprod_eq, norm_mul, norm_mul, norm_neg, harg1, harg2]
  rw [hy_abs] at h1
  calc ‖Complex.Gamma ((-c / β : ℝ) + (-y / β : ℝ) * Complex.I)‖ *
        (‖Complex.sin ((Real.pi : ℂ) * s) / Real.pi‖ *
          ‖Complex.Gamma ((1 + c : ℝ) + (y : ℂ) * Complex.I)‖)
      ≤ (u₁ * (|y| / β) ^ (-c / β - 1 / 2) * Real.exp (-Real.pi * (|y| / β) / 2)) *
          ((Real.exp (Real.pi * |y|) / Real.pi) *
            (u₂ * |y| ^ (1 + c - 1 / 2) * Real.exp (-Real.pi * |y| / 2))) := by gcongr
    _ = (u₁ * u₂ / Real.pi) * β ^ (c / β + 1 / 2) *
          (|y| ^ (-c / β - 1 / 2) * |y| ^ (1 + c - 1 / 2)) *
          (Real.exp (-Real.pi * (|y| / β) / 2) * Real.exp (Real.pi * |y|) *
            Real.exp (-Real.pi * |y| / 2)) := by rw [hrpow1]; ring
    _ ≤ (u₁ * u₂ / Real.pi) * (β ^ (c₁ / β + 1 / 2) + β ^ (c₀ / β + 1 / 2)) *
          |y| ^ (c + 1 - c / β) * Real.exp (-(Real.pi / 2) * (β⁻¹ - 1) * |y|) := by
        rw [hrpow_comb, hexp_comb]; gcongr

theorem norm_cpow_mul_cpow_strip_bound {a x : ℝ} (ha : 0 < a) (hx : 0 < x)
    (c₀ c₁ : ℝ) {β : ℝ} (hβ0 : 0 < β) :
    ∃ K > 0, ∀ c ∈ Icc c₀ c₁, ∀ y : ℝ,
      ‖(a : ℂ) ^ (((c : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ)) *
          (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I) - 1)‖ ≤ K := by
  let Ma : ℝ := max (a ^ (c₀ / β)) (a ^ (c₁ / β))
  let Mx : ℝ := max (x ^ (-c₀ - 1)) (x ^ (-c₁ - 1))
  refine ⟨Ma * Mx, by positivity, fun c hc y ↦ ?_⟩
  have hre1 : ((((c : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ))).re = c / β := by
    rw [Complex.div_ofReal_re]; simp
  have hre2 : (-((c : ℂ) + (y : ℂ) * Complex.I) - 1).re = -c - 1 := by simp
  have ha_bd : ‖(a : ℂ) ^ (((c : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ))‖ ≤ Ma := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ha, hre1]
    rcases le_total 1 a with ha1 | ha1
    · exact (Real.rpow_le_rpow_of_exponent_le ha1
        (div_le_div_of_nonneg_right hc.2 hβ0.le)).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge ha ha1
        (div_le_div_of_nonneg_right hc.1 hβ0.le)).trans (le_max_left _ _)
  have hx_bd : ‖(x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I) - 1)‖ ≤ Mx := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, hre2]
    rcases le_total 1 x with hx1 | hx1
    · exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hc.1])).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith [hc.2])).trans (le_max_right _ _)
  rw [norm_mul]
  exact mul_le_mul ha_bd hx_bd (norm_nonneg _) (by positivity)

theorem tsOneSided_mbIntegrand_diffAt {α β x : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hx : 0 < x) {s : ℂ} (hs : ∀ k : ℕ, -s / (β : ℂ) ≠ -(k : ℂ)) :
    DifferentiableAt ℂ (fun w : ℂ ↦
      (Complex.Gamma (-w / (β : ℂ)) / Complex.Gamma (-w)) *
        (tsOneSidedScale α β : ℂ) ^ (w / (β : ℂ)) * (x : ℂ) ^ (-w - 1)) s := by
  have ha : 0 < tsOneSidedScale α β := tsOneSidedScale_pos hα hβ0 hβ1
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (-w / (β : ℂ))) s :=
    (Complex.differentiableAt_Gamma _ hs).comp s (by fun_prop)
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ (Complex.Gamma (-w))⁻¹) s :=
    (Complex.analyticAt_inv_Gamma (-s)).differentiableAt.comp s differentiableAt_id.neg
  have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ (tsOneSidedScale α β : ℂ) ^ (w / (β : ℂ))) s := by
    simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne')]; fun_prop
  have h4 : DifferentiableAt ℂ (fun w : ℂ ↦ (x : ℂ) ^ (-w - 1)) s := by
    simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')]; fun_prop
  have hprod : DifferentiableAt ℂ (fun w : ℂ ↦
      (Complex.Gamma (-w / (β : ℂ)) * (Complex.Gamma (-w))⁻¹) *
        (tsOneSidedScale α β : ℂ) ^ (w / (β : ℂ)) * (x : ℂ) ^ (-w - 1)) s :=
    ((h1.mul h2).mul h3).mul h4
  simpa only [div_eq_mul_inv] using hprod

theorem ne_neg_nat_div_of_re_or_im {β c y : ℝ} (hβ0 : 0 < β)
    (h : y ≠ 0 ∨ ∀ k : ℕ, c ≠ (k : ℝ) * β) :
    ∀ k : ℕ, -((c : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ) ≠ -(k : ℂ) := fun k hk ↦ by
  have him := congrArg Complex.im hk
  rw [div_eq_mul_inv, ← Complex.ofReal_inv] at him
  simp only [Complex.neg_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
    Complex.ofReal_re, Complex.natCast_im, neg_zero] at him
  have hy0 : y = 0 :=
    (mul_eq_zero.mp (by linarith : y * β⁻¹ = 0)).resolve_right (inv_ne_zero hβ0.ne')
  rcases h with hne | hne
  · exact hne hy0
  · subst hy0
    have hre := congrArg Complex.re hk
    rw [div_eq_mul_inv, ← Complex.ofReal_inv] at hre
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, zero_mul, add_zero,
      Complex.mul_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero,
      Complex.natCast_re] at hre
    have : c * β⁻¹ = (k : ℝ) := by linarith
    exact hne k (by calc c = (c * β⁻¹) * β := by field_simp [hβ0.ne']
                      _ = (k : ℝ) * β := by rw [this])

theorem integrable_tsOneSided_mbIntegrand_of_ne {α β x : ℝ} (hα : 0 < α)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hx : 0 < x) {c : ℝ} (hc : ∀ k : ℕ, c ≠ (k : ℝ) * β) :
    Integrable (fun y : ℝ ↦
      (Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ)) /
        Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I))) *
      (tsOneSidedScale α β : ℂ) ^ (((c : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ)) *
      (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I) - 1)) := by
  have ha : 0 < tsOneSidedScale α β := tsOneSidedScale_pos hα hβ0 hβ1
  have hcont_all : Continuous (fun y : ℝ ↦
      (Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ)) /
        Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I))) *
      (tsOneSidedScale α β : ℂ) ^ (((c : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ)) *
      (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I) - 1)) :=
    continuous_iff_continuousAt.mpr fun y ↦
      ((tsOneSided_mbIntegrand_diffAt hα hβ0 hβ1 hx (s := (c : ℂ) + (y : ℂ) * Complex.I)
        (ne_neg_nat_div_of_re_or_im hβ0 (Or.inr hc))).continuousAt).comp
        (f := fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * Complex.I) (by fun_prop)
  obtain ⟨C, _, hG_bd⟩ := norm_Gamma_neg_div_Gamma_neg_strip_bound hβ0 hβ1 c c
  obtain ⟨K, _, hpow_bd⟩ := norm_cpow_mul_cpow_strip_bound ha hx c c hβ0
  let ε : ℝ := (Real.pi / 2) * (β⁻¹ - 1) / 2
  have hε : 0 < ε := div_pos (mul_pos (div_pos Real.pi_pos two_pos)
    (sub_pos.mpr ((one_lt_inv₀ hβ0).mpr hβ1))) two_pos
  let m : ℕ := ⌈max (c + 1 - c / β) 0⌉₊ + 1
  let B : ℝ := C * K * ((m.factorial : ℝ) / ε ^ m)
  have h1 : IntegrableOn (fun y : ℝ ↦
      (Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ)) /
        Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I))) *
      (tsOneSidedScale α β : ℂ) ^ (((c : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ)) *
      (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I) - 1)) (Icc (-1 : ℝ) 1) :=
    hcont_all.continuousOn.integrableOn_Icc
  have h2 : IntegrableOn (fun y : ℝ ↦
      (Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ)) /
        Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I))) *
      (tsOneSidedScale α β : ℂ) ^ (((c : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ)) *
      (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I) - 1)) (Icc (-1 : ℝ) 1)ᶜ := by
    refine ((TauCeti.integrable_exp_neg_mul_abs hε).const_mul B).integrableOn.mono'
      hcont_all.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with y hy
    have hy1 : 1 ≤ |y| := by
      rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hy
      rcases hy with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;>
        linarith
    have hG := hG_bd c (left_mem_Icc.mpr le_rfl) y hy1
    have hP := hpow_bd c (left_mem_Icc.mpr le_rfl) y
    have hm_le : c + 1 - c / β ≤ (m : ℝ) := by
      dsimp [m]; push_cast
      linarith [le_max_left (c + 1 - c / β) 0, Nat.le_ceil (max (c + 1 - c / β) 0)]
    have hrpow : |y| ^ (c + 1 - c / β) ≤ ((m.factorial : ℝ) / ε ^ m) * Real.exp (ε * |y|) := by
      have hle_m : |y| ^ (c + 1 - c / β) ≤ |y| ^ m := by
        simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hy1 hm_le
      have hfac := Real.pow_div_factorial_le_exp (ε * |y|) (by positivity) m
      rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr m.factorial_pos)] at hfac
      exact hle_m.trans (by rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hε m)]; linarith)
    have hexp_eq : Real.exp (ε * |y|) * Real.exp (-(Real.pi / 2) * (β⁻¹ - 1) * |y|) =
        Real.exp (-(ε * |y|)) := by
      rw [← Real.exp_add]; dsimp [ε]; ring_nf
    calc ‖(Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ)) /
              Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I))) *
            (tsOneSidedScale α β : ℂ) ^ (((c : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ)) *
            (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I) - 1)‖
        = ‖Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ)) /
              Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I))‖ *
            ‖(tsOneSidedScale α β : ℂ) ^ (((c : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ)) *
              (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I) - 1)‖ := by rw [mul_assoc, norm_mul]
      _ ≤ (C * |y| ^ (c + 1 - c / β) * Real.exp (-(Real.pi / 2) * (β⁻¹ - 1) * |y|)) * K :=
          mul_le_mul hG hP (norm_nonneg _) (by positivity)
      _ ≤ (C * (((m.factorial : ℝ) / ε ^ m) * Real.exp (ε * |y|)) *
            Real.exp (-(Real.pi / 2) * (β⁻¹ - 1) * |y|)) * K := by gcongr
      _ = B * (Real.exp (ε * |y|) * Real.exp (-(Real.pi / 2) * (β⁻¹ - 1) * |y|)) := by
          dsimp [B]; ring
      _ = B * Real.exp (-(ε * |y|)) := by rw [hexp_eq]
  rw [← integrableOn_univ, ← union_compl_self (Icc (-1 : ℝ) 1)]
  exact h1.union h2

/-- Vertical integrability of the one-sided Mellin–Barnes integrand along any vertical line
$\Re(s) = c < 0$. -/
theorem integrable_tsOneSided_mbIntegrand {α β x : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hx : 0 < x) {c : ℝ} (hc : c < 0) :
    Integrable (fun y : ℝ ↦
      (Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ)) /
        Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I))) *
      (tsOneSidedScale α β : ℂ) ^ (((c : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ)) *
      (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I) - 1)) :=
  integrable_tsOneSided_mbIntegrand_of_ne hα hβ0 hβ1 hx fun k _ ↦ by
    linarith [mul_nonneg (Nat.cast_nonneg k : 0 ≤ (k : ℝ)) hβ0.le]

private lemma integral_Ioi_cpow_neg_mul_cexp_neg {x : ℝ} (hx : 0 < x) {z : ℂ} (hz1 : z.re < 1) :
    ∫ p in Ioi (0 : ℝ), (p : ℂ) ^ (-z) * Complex.exp (-((p : ℂ) * x)) =
      Complex.Gamma (1 - z) * (x : ℂ) ^ (z - 1) := by
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hgam1 := Complex.Gamma_eq_integral (s := 1 - z) (by simp; linarith)
  rw [Complex.GammaIntegral] at hgam1
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ (t : ℂ) ^ (-z) * Complex.exp (-t)) 0 hx
  rw [mul_zero] at hcomp
  have hpt : EqOn (fun p : ℝ ↦ (p : ℂ) ^ (-z) * Complex.exp (-((p : ℂ) * x)))
      (fun p : ℝ ↦ (x : ℂ) ^ z * (((x * p : ℝ) : ℂ) ^ (-z) * Complex.exp (-((x * p : ℝ) : ℂ))))
      (Ioi 0) := fun p (hp : 0 < p) ↦ by
    dsimp only
    have hm := Complex.mul_cpow_ofReal_nonneg hx.le hp.le (-z)
    have hxz : (x : ℂ) ^ z * (x : ℂ) ^ (-z) = 1 := by
      rw [← Complex.cpow_add _ _ hx_ne, add_neg_cancel, Complex.cpow_zero]
    rw [Complex.ofReal_mul, hm, show -((x : ℂ) * (p : ℂ)) = -((p : ℂ) * x) by ring]
    linear_combination (p : ℂ) ^ (-z) * Complex.exp (-((p : ℂ) * x)) * hxz.symm
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, hcomp,
    Complex.real_smul, Complex.ofReal_inv]
  have heq_int : (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (-z) * Complex.exp (-t)) =
      Complex.Gamma (1 - z) := by
    rw [hgam1]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [show (1 - z) - 1 = -z by ring, mul_comm, Complex.ofReal_exp, Complex.ofReal_neg]
  have hpow_eq : (x : ℂ) ^ z * (x : ℂ)⁻¹ = (x : ℂ) ^ (z - 1) := by
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hx_ne, sub_eq_add_neg]
  rw [heq_int, ← mul_assoc, hpow_eq, mul_comm]

private lemma integral_Ioi_cpow_neg_mul_cexp_rpow {a β : ℝ} (ha : 0 < a) (hβ0 : 0 < β)
    {z : ℂ} (hz1 : z.re < 1) :
    ∫ p in Ioi (0 : ℝ), (p : ℂ) ^ (-z) * Complex.exp (-(a : ℂ) * (p : ℂ) ^ (β : ℂ)) =
      (β : ℂ)⁻¹ * (a : ℂ) ^ ((z - 1) / (β : ℂ)) * Complex.Gamma ((1 - z) / (β : ℂ)) := by
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ0.ne'
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have h1zb_re : 0 < ((1 - z) / (β : ℂ)).re := by
    rw [Complex.div_ofReal_re]; exact div_pos (by simp; linarith) hβ0
  have hcomp := MeasureTheory.integral_comp_rpow_Ioi_of_pos
    (g := fun u : ℝ ↦ (u : ℂ) ^ ((1 - z) / (β : ℂ) - 1) * Complex.exp (-(a : ℂ) * u)) hβ0
  have hpt1 : EqOn (fun p : ℝ ↦ (p : ℂ) ^ (-z) * Complex.exp (-(a : ℂ) * (p : ℂ) ^ (β : ℂ)))
      (fun p : ℝ ↦ (β : ℂ)⁻¹ * (((β * p ^ (β - 1) : ℝ) : ℂ) *
        (((p ^ β : ℝ) : ℂ) ^ ((1 - z) / (β : ℂ) - 1) *
          Complex.exp (-(a : ℂ) * ((p ^ β : ℝ) : ℂ))))) (Ioi 0) := fun p (hp : 0 < p) ↦ by
    dsimp only
    have hpow1 : (p : ℂ) ^ ((β - 1 : ℝ) : ℂ) *
        ((p : ℂ) ^ (β : ℂ)) ^ ((1 - z) / (β : ℂ) - 1) = (p : ℂ) ^ (-z) := by
      have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
      have harg : (Complex.log (p : ℂ) * (β : ℂ)).im = 0 := by
        rw [← Complex.ofReal_log hp.le, ← Complex.ofReal_mul]; simp
      rw [← Complex.cpow_mul ((1 - z) / (β : ℂ) - 1) (by rw [harg]; linarith [Real.pi_pos])
        (by rw [harg]; exact Real.pi_pos.le),
        show (β : ℂ) * ((1 - z) / (β : ℂ) - 1) = 1 - z - β by field_simp [hβC],
        Complex.ofReal_sub, Complex.ofReal_one, ← Complex.cpow_add _ _ hpC]
      congr 1; ring
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hp.le, Complex.ofReal_cpow hp.le]
    calc (p : ℂ) ^ (-z) * Complex.exp (-(a : ℂ) * (p : ℂ) ^ (β : ℂ))
        = ((p : ℂ) ^ ((β - 1 : ℝ) : ℂ) * ((p : ℂ) ^ (β : ℂ)) ^ ((1 - z) / (β : ℂ) - 1)) *
            Complex.exp (-(a : ℂ) * (p : ℂ) ^ (β : ℂ)) := by rw [hpow1]
      _ = (β : ℂ)⁻¹ * (((β : ℂ) * (p : ℂ) ^ ((β - 1 : ℝ) : ℂ)) *
            (((p : ℂ) ^ (β : ℂ)) ^ ((1 - z) / (β : ℂ) - 1) *
              Complex.exp (-(a : ℂ) * (p : ℂ) ^ (β : ℂ)))) := by field_simp [hβC]
  simp_rw [Complex.real_smul] at hcomp
  rw [setIntegral_congr_fun measurableSet_Ioi hpt1, integral_const_mul, hcomp]
  have hcomp_a := MeasureTheory.integral_comp_mul_left_Ioi
    (fun v : ℝ ↦ (v : ℂ) ^ ((1 - z) / (β : ℂ) - 1) * Complex.exp (-v)) 0 ha
  rw [mul_zero] at hcomp_a
  have hgam_s := Complex.Gamma_eq_integral (s := (1 - z) / (β : ℂ)) h1zb_re
  rw [Complex.GammaIntegral] at hgam_s
  have hpt2 : EqOn
      (fun u : ℝ ↦ (u : ℂ) ^ ((1 - z) / (β : ℂ) - 1) * Complex.exp (-(a : ℂ) * u))
      (fun u : ℝ ↦ (a : ℂ) ^ (1 - (1 - z) / (β : ℂ)) *
        (((a * u : ℝ) : ℂ) ^ ((1 - z) / (β : ℂ) - 1) * Complex.exp (-((a * u : ℝ) : ℂ))))
      (Ioi 0) := fun u (hu : 0 < u) ↦ by
    dsimp only
    have hm := Complex.mul_cpow_ofReal_nonneg ha.le hu.le ((1 - z) / (β : ℂ) - 1)
    have hax : (a : ℂ) ^ (1 - (1 - z) / (β : ℂ)) * (a : ℂ) ^ ((1 - z) / (β : ℂ) - 1) = 1 := by
      rw [← Complex.cpow_add _ _ haC,
        show 1 - (1 - z) / (β : ℂ) + ((1 - z) / (β : ℂ) - 1) = 0 by ring, Complex.cpow_zero]
    rw [Complex.ofReal_mul, hm, show -((a : ℂ) * (u : ℂ)) = -(a : ℂ) * u by ring]
    linear_combination
      ((u : ℂ) ^ ((1 - z) / (β : ℂ) - 1) * Complex.exp (-(a : ℂ) * u)) * hax.symm
  rw [setIntegral_congr_fun measurableSet_Ioi hpt2, integral_const_mul, hcomp_a,
    Complex.real_smul, Complex.ofReal_inv]
  have heq_g : (∫ v : ℝ in Ioi 0, (v : ℂ) ^ ((1 - z) / (β : ℂ) - 1) * Complex.exp (-v)) =
      Complex.Gamma ((1 - z) / (β : ℂ)) := by
    rw [hgam_s]
    exact setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by
      rw [mul_comm, Complex.ofReal_exp, Complex.ofReal_neg]
  have hapow : (a : ℂ) ^ (1 - (1 - z) / (β : ℂ)) * (a : ℂ)⁻¹ =
      (a : ℂ) ^ ((z - 1) / (β : ℂ)) := by
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ haC]; congr 1; ring
  rw [heq_g, ← hapow]; ring

private lemma tilted_tsPlusDensity_laplace {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hlam : 0 < lam) {p : ℝ} (hp : 0 < p) :
    let a : ℝ := tsOneSidedScale α β
    ∫ x in Ioi (0 : ℝ), Real.exp (-p * x) * (Real.exp (lam * x - a * lam ^ β) *
      tsPlusDensity α β lam x) = Real.exp (-a * p ^ β) := by
  intro a
  have hcongr : (fun x : ℝ ↦ Real.exp (-p * x) *
        (Real.exp (lam * x - a * lam ^ β) * tsPlusDensity α β lam x)) =
      fun x : ℝ ↦ Real.exp (-a * lam ^ β) *
        (Real.exp (-((p - lam) * x)) * tsPlusDensity α β lam x) := by
    ext x
    rw [← mul_assoc, ← Real.exp_add, ← mul_assoc (Real.exp (-a * lam ^ β)), ← Real.exp_add]
    congr 2; ring
  have hscale : α * Real.Gamma (-β) = -a := by
    change α * Real.Gamma (-β) = -(tsOneSidedScale α β)
    rw [tsOneSidedScale_def]; ring
  rw [hcongr, integral_const_mul,
    integral_Ioi_exp_neg_mul_tsPlusDensity hα hβ0 hβ1 hlam (by linarith : -lam < p - lam),
    ← Real.exp_add, hscale, show lam + (p - lam) = p by ring]
  congr 1; ring

private lemma tilted_tsPlusDensity_mellinConvergent {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hlam : 0 < lam) {z : ℂ} (_hz0 : 0 < z.re) (hz1 : z.re < 1) :
    let a : ℝ := tsOneSidedScale α β
    let h : ℝ → ℂ := fun x ↦ (Real.exp (lam * x - a * lam ^ β) * tsPlusDensity α β lam x : ℝ)
    MellinConvergent h z ∧
      IntegrableOn (fun x : ℝ ↦ x ^ (z.re - 1) *
        (Real.exp (lam * x - a * lam ^ β) * tsPlusDensity α β lam x)) (Ioi 0) := by
  intro a h
  have ha : 0 < a := tsOneSidedScale_pos hα hβ0 hβ1
  let g_real : ℝ → ℝ := fun x ↦ Real.exp (lam * x - a * lam ^ β) * tsPlusDensity α β lam x
  have hg_nn : ∀ x, 0 ≤ g_real x := fun x ↦
    mul_nonneg (Real.exp_nonneg _) (tsPlusDensity_nonneg hα hβ0.le hβ1 hlam x)
  have hexp_rpow_int : IntegrableOn (fun p : ℝ ↦ p ^ (-z.re) * Real.exp (-a * p ^ β)) (Ioi 0) := by
    have hint_sub : IntegrableOn
        (fun u : ℝ ↦ u ^ ((1 - z.re) / β - 1) * Real.exp (-(a * u))) (Ioi 0) :=
      TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (div_pos (by linarith) hβ0) ha
    rw [← integrableOn_Ioi_comp_rpow_iff' _ hβ0.ne'] at hint_sub
    refine IntegrableOn.congr_fun hint_sub (fun p (hp : 0 < p) ↦ ?_) measurableSet_Ioi
    rw [smul_eq_mul, ← Real.rpow_mul hp.le,
      show β * ((1 - z.re) / β - 1) = 1 - z.re - β by field_simp [hβ0.ne'],
      ← mul_assoc, ← Real.rpow_add hp, show β - 1 + (1 - z.re - β) = -z.re by ring, neg_mul]
  have h1 : ∀ x ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (Real.Gamma (1 - z.re)) * ENNReal.ofReal (x ^ (z.re - 1) * g_real x) =
        ∫⁻ p in Ioi (0 : ℝ), ENNReal.ofReal (p ^ (-z.re) * Real.exp (-p * x) * g_real x) := by
    intro x (hx : 0 < x)
    rw [← ENNReal.ofReal_mul (Real.Gamma_pos_of_pos (by linarith)).le]
    have hint_p : IntegrableOn (fun p : ℝ ↦ p ^ (-z.re) * Real.exp (-p * x) * g_real x) (Ioi 0) :=
      IntegrableOn.congr_fun
        ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 1 - z.re) (r := x)
          (by linarith) hx).mul_const (g_real x))
        (fun p _ ↦ by ring_nf) measurableSet_Ioi
    rw [← ofReal_integral_eq_lintegral_ofReal hint_p (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with p (hp : 0 < p)
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _) (Real.exp_nonneg _)) (hg_nn x))]
    congr 1
    have hgam : ∫ p in Ioi (0 : ℝ), p ^ ((1 - z.re) - 1) * Real.exp (-(x * p)) =
        x ^ (-(1 - z.re)) * Real.Gamma (1 - z.re) := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hx, one_div, Real.inv_rpow hx.le,
        ← Real.rpow_neg hx.le]
    calc Real.Gamma (1 - z.re) * (x ^ (z.re - 1) * g_real x)
        = (x ^ (-(1 - z.re)) * Real.Gamma (1 - z.re)) * g_real x := by
          rw [show -(1 - z.re) = z.re - 1 by ring]; ring
      _ = (∫ p in Ioi (0 : ℝ), p ^ (-z.re) * Real.exp (-p * x)) * g_real x := by
          rw [← hgam]; congr 1
          exact setIntegral_congr_fun measurableSet_Ioi fun p _ ↦ by ring_nf
      _ = ∫ p in Ioi (0 : ℝ), p ^ (-z.re) * Real.exp (-p * x) * g_real x := by
          rw [integral_mul_const]
  have hG_pos : 0 < Real.Gamma (1 - z.re) := Real.Gamma_pos_of_pos (by linarith)
  have hmul_lt : ENNReal.ofReal (Real.Gamma (1 - z.re)) *
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (z.re - 1) * g_real x) < ⊤ := by
    rw [← lintegral_const_mul _ (by fun_prop : Measurable fun x : ℝ ↦
      ENNReal.ofReal (x ^ (z.re - 1) * g_real x)), setLIntegral_congr_fun measurableSet_Ioi h1,
      MeasureTheory.lintegral_lintegral_swap (by fun_prop : Measurable (Function.uncurry
        fun x p : ℝ ↦ ENNReal.ofReal (p ^ (-z.re) * Real.exp (-p * x) * g_real x))).aemeasurable]
    have h2 : ∀ p ∈ Ioi (0 : ℝ),
        (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (p ^ (-z.re) * Real.exp (-p * x) * g_real x)) =
          ENNReal.ofReal (p ^ (-z.re) * Real.exp (-a * p ^ β)) := fun p (hp : 0 < p) ↦ by
      have hd := exp_neg_mul_tsPlusDensity_eq hα hβ0 hβ1 hlam (by linarith : -lam < p - lam)
      have hi : IntegrableOn (fun x : ℝ ↦
          Real.exp (α * Real.Gamma (-β) * ((lam + (p - lam)) ^ β - lam ^ β)) *
            tsPlusDensity α β (lam + (p - lam)) x) (Ioi 0) :=
        (integrable_tsPlusDensity hα hβ0.le hβ1
          (by linarith : 0 < lam + (p - lam))).integrableOn.const_mul _
      have hdom : IntegrableOn
          (fun x : ℝ ↦ Real.exp (-((p - lam) * x)) * tsPlusDensity α β lam x) (Ioi 0) :=
        hi.congr_fun (fun x _ ↦ (hd x).symm) measurableSet_Ioi
      have hint_x : IntegrableOn (fun x : ℝ ↦ p ^ (-z.re) * Real.exp (-p * x) * g_real x)
          (Ioi 0) :=
        IntegrableOn.congr_fun (hdom.const_mul (p ^ (-z.re) * Real.exp (-a * lam ^ β)))
          (fun x _ ↦ by
            dsimp [g_real]; rw [mul_assoc, ← mul_assoc (Real.exp (-a * lam ^ β)), ← Real.exp_add,
              show -a * lam ^ β + -((p - lam) * x) = -p * x + (lam * x - a * lam ^ β) by ring,
              Real.exp_add]; ring)
          measurableSet_Ioi
      rw [← ofReal_integral_eq_lintegral_ofReal hint_x (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
          exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _) (Real.exp_nonneg _)) (hg_nn x))]
      congr 1; simp_rw [mul_assoc]
      rw [integral_const_mul, tilted_tsPlusDensity_laplace hα hβ0 hβ1 hlam hp]
    rw [setLIntegral_congr_fun measurableSet_Ioi h2]
    exact (ofReal_integral_eq_lintegral_ofReal hexp_rpow_int (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with p (hp : 0 < p)
      exact mul_nonneg (Real.rpow_nonneg hp.le _) (Real.exp_nonneg _))).symm ▸
      ENNReal.ofReal_lt_top
  have hton_lt : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (z.re - 1) * g_real x) < ⊤ := by
    have hG_ne : ENNReal.ofReal (Real.Gamma (1 - z.re)) ≠ 0 := by simpa using hG_pos
    rcases ENNReal.mul_lt_top_iff.mp hmul_lt with ⟨_, hlt⟩ | h0 | h0
    · exact hlt
    · exact absurd h0 hG_ne
    · simp [h0]
  have hmellin_real : IntegrableOn (fun x : ℝ ↦ x ^ (z.re - 1) * g_real x) (Ioi 0) := by
    refine ⟨(by fun_prop : Measurable fun x : ℝ ↦ x ^ (z.re - 1) * g_real x).aestronglyMeasurable,
      ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ x in Ioi (0 : ℝ), ‖x ^ (z.re - 1) * g_real x‖ₑ) =
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (z.re - 1) * g_real x) :=
      setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _) (hg_nn x))]
    rwa [heq]
  have hmellin_conv : MellinConvergent h z := by
    rw [mellinConvergent_iff_re, MellinConvergent]
    refine hmellin_real.ofReal.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    dsimp [h, g_real]; rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.le]; simp
  exact ⟨hmellin_conv, hmellin_real⟩

private lemma mellin_tilted_tsPlusDensity {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hlam : 0 < lam) {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1) :
    let a : ℝ := tsOneSidedScale α β
    let h : ℝ → ℂ := fun x ↦ (Real.exp (lam * x - a * lam ^ β) * tsPlusDensity α β lam x : ℝ)
    MellinConvergent h z ∧
      Complex.Gamma (1 - z) * mellin h z =
        (β : ℂ)⁻¹ * (a : ℂ) ^ ((z - 1) / (β : ℂ)) * Complex.Gamma ((1 - z) / (β : ℂ)) := by
  intro a h
  have ha : 0 < a := tsOneSidedScale_pos hα hβ0 hβ1
  let g_real : ℝ → ℝ := fun x ↦ Real.exp (lam * x - a * lam ^ β) * tsPlusDensity α β lam x
  have hg_nn : ∀ x, 0 ≤ g_real x := fun x ↦
    mul_nonneg (Real.exp_nonneg _) (tsPlusDensity_nonneg hα hβ0.le hβ1 hlam x)
  obtain ⟨hmellin_conv, hmellin_real⟩ :=
    tilted_tsPlusDensity_mellinConvergent hα hβ0 hβ1 hlam hz0 hz1
  refine ⟨hmellin_conv, ?_⟩
  have hprod_int : Integrable (Function.uncurry fun x p : ℝ ↦
      (p : ℂ) ^ (-z) * Complex.exp (-((p : ℂ) * x)) * h x)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    have hmeas_c : AEStronglyMeasurable (Function.uncurry fun x p : ℝ ↦
        (p : ℂ) ^ (-z) * Complex.exp (-((p : ℂ) * x)) * h x)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
      (by fun_prop : Measurable fun q : ℝ × ℝ ↦
        (q.2 : ℂ) ^ (-z) * Complex.exp (-((q.2 : ℂ) * q.1)) * h q.1).aestronglyMeasurable
    rw [integrable_prod_iff hmeas_c]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      have hbase : IntegrableOn (fun t : ℝ ↦ t ^ ((1 - z.re) - 1) * Real.exp (-(x * t))) (Ioi 0) :=
        TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 1 - z.re) (r := x) (by linarith) hx
      refine (hbase.mul_const ‖h x‖).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with p (hp : 0 < p)
      dsimp only [Function.uncurry_apply_pair]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.neg_re,
        Complex.norm_exp]
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, show 1 - z.re - 1 = -z.re by ring, mul_comm p x]
      exact le_rfl
    · have hnorm_int : ∀ x ∈ Ioi (0 : ℝ),
          (∫ p in Ioi (0 : ℝ), ‖(p : ℂ) ^ (-z) * Complex.exp (-((p : ℂ) * x)) * h x‖) =
            Real.Gamma (1 - z.re) * (x ^ (z.re - 1) * g_real x) := fun x (hx : 0 < x) ↦ by
        have hcongr : EqOn (fun p : ℝ ↦ ‖(p : ℂ) ^ (-z) * Complex.exp (-((p : ℂ) * x)) * h x‖)
            (fun p : ℝ ↦ p ^ (-z.re) * Real.exp (-(x * p)) * g_real x) (Ioi 0) :=
          fun p (hp : 0 < p) ↦ by
            dsimp only
            rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.neg_re,
              Complex.norm_exp]
            simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              mul_zero, sub_zero, h, Complex.norm_real]
            dsimp only [g_real]
            rw [Real.norm_of_nonneg (hg_nn x), mul_comm p x]
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const,
          show (fun p : ℝ ↦ p ^ (-z.re) * Real.exp (-(x * p))) =
            fun p : ℝ ↦ p ^ ((1 - z.re) - 1) * Real.exp (-(x * p)) by ext p; ring_nf,
          Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hx, one_div, Real.inv_rpow hx.le,
          ← Real.rpow_neg hx.le, show -(1 - z.re) = z.re - 1 by ring]
        ring
      exact IntegrableOn.congr_fun (hmellin_real.const_mul (Real.Gamma (1 - z.re)))
        (fun x hx ↦ (hnorm_int x hx).symm) measurableSet_Ioi
  have hswap := MeasureTheory.integral_integral_swap hprod_int
  have hlhs : (∫ x in Ioi (0 : ℝ), ∫ p in Ioi (0 : ℝ),
        (p : ℂ) ^ (-z) * Complex.exp (-((p : ℂ) * x)) * h x) =
      Complex.Gamma (1 - z) * mellin h z := by
    have hinner : ∀ x ∈ Ioi (0 : ℝ),
        (∫ p in Ioi (0 : ℝ), (p : ℂ) ^ (-z) * Complex.exp (-((p : ℂ) * x)) * h x) =
          Complex.Gamma (1 - z) * ((x : ℂ) ^ (z - 1) * h x) := fun x (hx : 0 < x) ↦ by
      rw [integral_mul_const, integral_Ioi_cpow_neg_mul_cexp_neg hx hz1, mul_assoc]
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul, mellin]
    simp [smul_eq_mul]
  have hrhs : (∫ p in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ),
        (p : ℂ) ^ (-z) * Complex.exp (-((p : ℂ) * x)) * h x) =
      (β : ℂ)⁻¹ * (a : ℂ) ^ ((z - 1) / (β : ℂ)) * Complex.Gamma ((1 - z) / (β : ℂ)) := by
    have hinner : ∀ p ∈ Ioi (0 : ℝ),
        (∫ x in Ioi (0 : ℝ), (p : ℂ) ^ (-z) * Complex.exp (-((p : ℂ) * x)) * h x) =
          (p : ℂ) ^ (-z) * Complex.exp (-(a : ℂ) * (p : ℂ) ^ (β : ℂ)) := fun p (hp : 0 < p) ↦ by
      simp_rw [mul_assoc]
      rw [integral_const_mul]
      congr 1
      have hd := exp_neg_mul_tsPlusDensity_eq hα hβ0 hβ1 hlam (by linarith : -lam < p - lam)
      have hint_x : IntegrableOn (fun x : ℝ ↦ Real.exp (-p * x) * g_real x) (Ioi 0) :=
        IntegrableOn.congr_fun
          ((integrable_tsPlusDensity hα hβ0.le hβ1
            (by linarith : 0 < lam + (p - lam))).integrableOn.const_mul
            (Real.exp (-a * lam ^ β) *
              Real.exp (α * Real.Gamma (-β) * ((lam + (p - lam)) ^ β - lam ^ β))))
          (fun x _ ↦ by
            have hd' := hd x
            dsimp [g_real]
            rw [mul_assoc (Real.exp (-a * lam ^ β)), ← hd', ← mul_assoc, ← Real.exp_add,
              ← mul_assoc (Real.exp (-p * x)), ← Real.exp_add]
            congr 2; ring)
          measurableSet_Ioi
      have hreal_comm : (∫ x in Ioi (0 : ℝ), Complex.exp (-((p : ℂ) * x)) * h x) =
          ((∫ x in Ioi (0 : ℝ), Real.exp (-p * x) * g_real x : ℝ) : ℂ) := by
        change _ = Complex.ofRealCLM (∫ x in Ioi (0 : ℝ), Real.exp (-p * x) * g_real x)
        rw [← Complex.ofRealCLM.integral_comp_comm hint_x]
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
        simp [h, g_real, Complex.ofReal_exp, Complex.ofReal_mul]
      rw [hreal_comm, tilted_tsPlusDensity_laplace hα hβ0 hβ1 hlam hp, Complex.ofReal_exp,
        Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_cpow hp.le]
    rw [setIntegral_congr_fun measurableSet_Ioi hinner]
    exact integral_Ioi_cpow_neg_mul_cexp_rpow ha hβ0 hz1
  rw [← hlhs, hswap, hrhs]

private lemma mellin_tilted_tsPlusDensity_formula {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hlam : 0 < lam) {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1) :
    let a : ℝ := tsOneSidedScale α β
    let h : ℝ → ℂ := fun x ↦ (Real.exp (lam * x - a * lam ^ β) * tsPlusDensity α β lam x : ℝ)
    mellin h z =
      (β : ℂ)⁻¹ * (Complex.Gamma ((1 - z) / (β : ℂ)) / Complex.Gamma (1 - z)) *
        (a : ℂ) ^ ((z - 1) / (β : ℂ)) := by
  intro a h
  have hmt := mellin_tilted_tsPlusDensity hα hβ0 hβ1 hlam hz0 hz1
  have h1z_ne : Complex.Gamma (1 - z) ≠ 0 := fun h0 ↦ by
    obtain ⟨m, hm⟩ := (Complex.Gamma_eq_zero_iff (1 - z)).mp h0
    have hre := congrArg Complex.re hm
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  calc mellin h z
      = (Complex.Gamma (1 - z))⁻¹ * (Complex.Gamma (1 - z) * mellin h z) := by
        rw [← mul_assoc, inv_mul_cancel₀ h1z_ne, one_mul]
    _ = (Complex.Gamma (1 - z))⁻¹ *
          ((β : ℂ)⁻¹ * (a : ℂ) ^ ((z - 1) / (β : ℂ)) * Complex.Gamma ((1 - z) / (β : ℂ))) := by
        rw [hmt.2]
    _ = (β : ℂ)⁻¹ * (Complex.Gamma ((1 - z) / (β : ℂ)) / Complex.Gamma (1 - z)) *
          (a : ℂ) ^ ((z - 1) / (β : ℂ)) := by ring

private lemma tsOneSided_mbIntegrand_diffOn_left {α β x : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hx : 0 < x) :
    DifferentiableOn ℂ (fun s : ℂ ↦
      (Complex.Gamma (-s / (β : ℂ)) / Complex.Gamma (-s)) *
        (tsOneSidedScale α β : ℂ) ^ (s / (β : ℂ)) * (x : ℂ) ^ (-s - 1))
      {s : ℂ | s.re < 0} := fun s hs ↦
  (tsOneSided_mbIntegrand_diffAt hα hβ0 hβ1 hx fun k hk ↦ by
    have hre_k := congrArg Complex.re hk
    rw [div_eq_mul_inv, ← Complex.ofReal_inv] at hre_k
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.natCast_re] at hre_k
    linarith [Nat.cast_nonneg (α := ℝ) k,
      mul_pos (neg_pos.mpr hs) (inv_pos.mpr hβ0)]).differentiableWithinAt

theorem tsOneSided_mbIntegrand_horiz_decay {α β x : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hx : 0 < x) {c₀ c₁ : ℝ} (hc : c₀ ≤ c₁) :
    let F : ℂ → ℂ := fun s ↦
      (Complex.Gamma (-s / (β : ℂ)) / Complex.Gamma (-s)) *
        (tsOneSidedScale α β : ℂ) ^ (s / (β : ℂ)) * (x : ℂ) ^ (-s - 1)
    Tendsto (fun Y : ℝ ↦ ∫ c in c₀..c₁,
        (‖F ((c : ℂ) + (Y : ℂ) * Complex.I)‖ + ‖F ((c : ℂ) - (Y : ℂ) * Complex.I)‖))
      atTop (𝓝 0) := by
  intro F
  have ha : 0 < tsOneSidedScale α β := tsOneSidedScale_pos hα hβ0 hβ1
  obtain ⟨C, _, hG_bd⟩ := norm_Gamma_neg_div_Gamma_neg_strip_bound hβ0 hβ1 c₀ c₁
  obtain ⟨K, _, hpow_bd⟩ := norm_cpow_mul_cpow_strip_bound ha hx c₀ c₁ hβ0
  let p_max : ℝ := max (c₀ + 1 - c₀ / β) (c₁ + 1 - c₁ / β)
  let δ : ℝ := (Real.pi / 2) * (β⁻¹ - 1)
  have hδ : 0 < δ := mul_pos (div_pos Real.pi_pos two_pos)
    (sub_pos.mpr ((one_lt_inv₀ hβ0).mpr hβ1))
  have hlim_zero : Tendsto (fun Y : ℝ ↦
      (c₁ - c₀) * (2 * C * K * (Y ^ p_max * Real.exp (-δ * Y)))) atTop (𝓝 0) := by
    simpa [mul_assoc] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p_max δ hδ).const_mul (2 * C * K)).const_mul
        (c₁ - c₀)
  refine squeeze_zero' ?_ ?_ hlim_zero
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y _
    exact intervalIntegral.integral_nonneg hc fun _ _ ↦ by positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
    have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY
    have hcont_pm : ∀ t : ℝ, t ≠ 0 →
        ContinuousOn (fun c : ℝ ↦ ‖F ((c : ℂ) + (t : ℂ) * Complex.I)‖) (Icc c₀ c₁) :=
      fun t ht ↦ ContinuousOn.norm fun c _ ↦
        (((tsOneSided_mbIntegrand_diffAt hα hβ0 hβ1 hx (s := (c : ℂ) + (t : ℂ) * Complex.I)
          (ne_neg_nat_div_of_re_or_im hβ0 (Or.inl ht))).continuousAt).comp
          (f := fun u : ℝ ↦ (u : ℂ) + (t : ℂ) * Complex.I) (by fun_prop)).continuousWithinAt
    have hcont_sum : ContinuousOn (fun c : ℝ ↦
        ‖F ((c : ℂ) + (Y : ℂ) * Complex.I)‖ + ‖F ((c : ℂ) - (Y : ℂ) * Complex.I)‖) (Icc c₀ c₁) :=
      (hcont_pm Y hY0.ne').add (by
        simpa [sub_eq_add_neg, neg_mul] using hcont_pm (-Y) (neg_ne_zero.mpr hY0.ne'))
    have hmono : (∫ c in c₀..c₁,
        (‖F ((c : ℂ) + (Y : ℂ) * Complex.I)‖ + ‖F ((c : ℂ) - (Y : ℂ) * Complex.I)‖)) ≤
        ∫ _c in c₀..c₁, (2 * C * K * (Y ^ p_max * Real.exp (-δ * Y))) := by
      refine intervalIntegral.integral_mono_on (μ := volume) hc
        (hcont_sum.intervalIntegrable_of_Icc hc) intervalIntegrable_const fun c hc' ↦ ?_
      have hb_pm : ∀ t : ℝ, |t| = Y → ‖F ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * K * (Y ^ p_max * Real.exp (-δ * Y)) := fun t ht ↦ by
        have hG := hG_bd c hc' t (by rw [ht]; exact hY)
        have hP := hpow_bd c hc' t
        have hexp_le : c + 1 - c / β ≤ p_max := by
          have h1 : 1 - β⁻¹ < 0 := sub_neg.mpr ((one_lt_inv₀ hβ0).mpr hβ1)
          have hle : (1 - β⁻¹) * c ≤ (1 - β⁻¹) * c₀ := mul_le_mul_of_nonpos_left hc'.1 h1.le
          have h0 : c + 1 - c / β = (1 - β⁻¹) * c + 1 := by ring
          have h1' : c₀ + 1 - c₀ / β = (1 - β⁻¹) * c₀ + 1 := by ring
          linarith [le_max_left (c₀ + 1 - c₀ / β) (c₁ + 1 - c₁ / β)]
        have hy_rpow : Y ^ (c + 1 - c / β) ≤ Y ^ p_max :=
          Real.rpow_le_rpow_of_exponent_le hY hexp_le
        dsimp [F]; rw [mul_assoc, norm_mul]
        calc ‖Complex.Gamma (-((c : ℂ) + (t : ℂ) * Complex.I) / (β : ℂ)) /
                Complex.Gamma (-((c : ℂ) + (t : ℂ) * Complex.I))‖ *
              ‖(tsOneSidedScale α β : ℂ) ^ (((c : ℂ) + (t : ℂ) * Complex.I) / (β : ℂ)) *
                (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I) - 1)‖
            ≤ (C * |t| ^ (c + 1 - c / β) * Real.exp (-(Real.pi / 2) * (β⁻¹ - 1) * |t|)) * K :=
              mul_le_mul hG hP (norm_nonneg _) (by positivity)
          _ = C * K * (Y ^ (c + 1 - c / β) * Real.exp (-δ * Y)) := by
              rw [ht]; dsimp [δ]; ring_nf
          _ ≤ C * K * (Y ^ p_max * Real.exp (-δ * Y)) := by gcongr
      have hb1 := hb_pm Y (abs_of_pos hY0)
      have hb2 : ‖F ((c : ℂ) - (Y : ℂ) * Complex.I)‖ ≤
          C * K * (Y ^ p_max * Real.exp (-δ * Y)) := by
        simpa [sub_eq_add_neg, neg_mul] using hb_pm (-Y) (by rw [abs_neg, abs_of_pos hY0])
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono.trans_eq (by ring)

private lemma mellin_tilted_tsPlusDensity_vertical_eq {α β lam x : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hlam : 0 < lam) (_hx : 0 < x) (y : ℝ) :
    let a : ℝ := tsOneSidedScale α β
    let h : ℝ → ℂ := fun t ↦ (Real.exp (lam * t - a * lam ^ β) * tsPlusDensity α β lam t : ℝ)
    (x : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
        mellin h (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
      (β : ℂ)⁻¹ * ((Complex.Gamma (-(((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ)) /
          Complex.Gamma (-(((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))) *
        (a : ℂ) ^ ((((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ)) *
        (x : ℂ) ^ (-(((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1)) := by
  intro a h
  have hz_eq := mellin_tilted_tsPlusDensity_formula hα hβ0 hβ1 hlam
    (z := ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) (by norm_num) (by norm_num)
  have hshift : ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I - 1 =
      ((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I := by push_cast; ring
  have hshift' : 1 - (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
      -(((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by push_cast; ring
  have hx_pow : (x : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      (x : ℂ) ^ (-(((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1) := by
    congr 1; push_cast; ring
  rw [hz_eq, hshift, hshift', hx_pow]; ring

private lemma verticalIntegrable_mellin_tilted_tsPlusDensity {α β lam x : ℝ} (hα : 0 < α)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 < lam) (hx : 0 < x)
    (hm_conv : MellinConvergent
      (fun t ↦ ((Real.exp (lam * t - tsOneSidedScale α β * lam ^ β) *
        tsPlusDensity α β lam t : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ)) :
    Complex.VerticalIntegrable
      (mellin fun t ↦ ((Real.exp (lam * t - tsOneSidedScale α β * lam ^ β) *
        tsPlusDensity α β lam t : ℝ) : ℂ)) (1 / 2 : ℝ) := by
  let a : ℝ := tsOneSidedScale α β
  let h : ℝ → ℂ := fun t ↦ (Real.exp (lam * t - a * lam ^ β) * tsPlusDensity α β lam t : ℝ)
  let F : ℂ → ℂ := fun s ↦
    (Complex.Gamma (-s / (β : ℂ)) / Complex.Gamma (-s)) *
      (a : ℂ) ^ (s / (β : ℂ)) * (x : ℂ) ^ (-s - 1)
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.VerticalIntegrable]
  have hint_mb := (integrable_tsOneSided_mbIntegrand hα hβ0 hβ1 hx (c := -1 / 2)
    (by norm_num)).const_mul (β : ℂ)⁻¹
  refine (hint_mb.norm.const_mul (x ^ (1 / 2 : ℝ))).mono'
    (MeasureTheory.continuous_mellin_vertical hm_conv).aestronglyMeasurable ?_
  filter_upwards with y
  have hrew : mellin h (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
      (x : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        ((β : ℂ)⁻¹ * F (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    have heq := mellin_tilted_tsPlusDensity_vertical_eq hα hβ0 hβ1 hlam hx y
    calc mellin h (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
        = (x : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
            ((x : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
              mellin h (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
          rw [← mul_assoc, ← Complex.cpow_add _ _ hxC, add_neg_cancel, Complex.cpow_zero, one_mul]
      _ = _ := by rw [heq]
  rw [show (1 / 2 : ℝ) = ((1 / 2 : ℝ) : ℂ) by rfl]
  rw [hrew, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
  exact le_rfl

/-- **Proposition 3.1**: Mellin–Barnes representation of the
one-sided positive tempered stable density along any vertical line $\Re(s) = c < 0$. -/
theorem tsPlusDensity_eq_mellinBarnes {α β lam c x : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) (hc : c < 0) (hx : 0 < x) :
    (tsPlusDensity α β lam x : ℂ) =
      (Real.exp (-lam * x + tsOneSidedScale α β * lam ^ β) / β : ℂ) *
        Complex.verticalIntegral c (fun s : ℂ ↦
          (Complex.Gamma (-s / (β : ℂ)) / Complex.Gamma (-s)) *
            (tsOneSidedScale α β : ℂ) ^ (s / (β : ℂ)) * (x : ℂ) ^ (-s - 1)) := by
  let a : ℝ := tsOneSidedScale α β
  let h : ℝ → ℂ := fun t ↦ (Real.exp (lam * t - a * lam ^ β) * tsPlusDensity α β lam t : ℝ)
  let F : ℂ → ℂ := fun s ↦
    (Complex.Gamma (-s / (β : ℂ)) / Complex.Gamma (-s)) *
      (a : ℂ) ^ (s / (β : ℂ)) * (x : ℂ) ^ (-s - 1)
  have hm_conv : MellinConvergent h ((1 / 2 : ℝ) : ℂ) :=
    (tilted_tsPlusDensity_mellinConvergent hα hβ0 hβ1 hlam
      (z := ((1 / 2 : ℝ) : ℂ)) (by norm_num) (by norm_num)).1
  have hFf_int := verticalIntegrable_mellin_tilted_tsPlusDensity hα hβ0 hβ1 hlam hx hm_conv
  have hcont_h : ContinuousAt h x :=
    Complex.continuous_ofReal.continuousAt.comp
      (((Real.continuous_exp.comp (by fun_prop)).mul
        (continuous_tsPlusDensity hα hβ0 hβ1 hlam)).continuousAt)
  have hinv := mellinInv_mellin_eq (1 / 2) h hx (by simpa using hm_conv) hFf_int hcont_h
  have hminv_eq : mellinInv (1 / 2) (mellin h) x =
      (β : ℂ)⁻¹ * Complex.verticalIntegral (-1 / 2) F := by
    rw [Complex.mellinInv_eq_verticalIntegral, Complex.verticalIntegral_def,
      Complex.verticalIntegral_def]
    have hpt : ∀ y : ℝ,
        (x : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
          mellin h (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
        (β : ℂ)⁻¹ * F (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) :=
      mellin_tilted_tsPlusDensity_vertical_eq hα hβ0 hβ1 hlam hx
    rw [integral_congr_ae (.of_forall hpt), integral_const_mul]
    ring
  have hshift : Complex.verticalIntegral (-1 / 2) F = Complex.verticalIntegral c F := by
    rcases le_total (-1 / 2 : ℝ) c with hle | hle
    · exact Complex.verticalIntegral_eq_of_differentiableOn_strip hle
        ((tsOneSided_mbIntegrand_diffOn_left hα hβ0 hβ1 hx).mono fun s hs ↦ lt_of_le_of_lt hs.2 hc)
        (integrable_tsOneSided_mbIntegrand hα hβ0 hβ1 hx (by norm_num))
        (integrable_tsOneSided_mbIntegrand hα hβ0 hβ1 hx hc)
        (tsOneSided_mbIntegrand_horiz_decay hα hβ0 hβ1 hx hle)
    · exact (Complex.verticalIntegral_eq_of_differentiableOn_strip hle
        ((tsOneSided_mbIntegrand_diffOn_left hα hβ0 hβ1 hx).mono fun s hs ↦
          lt_of_le_of_lt hs.2 (by norm_num))
        (integrable_tsOneSided_mbIntegrand hα hβ0 hβ1 hx hc)
        (integrable_tsOneSided_mbIntegrand hα hβ0 hβ1 hx (by norm_num))
        (tsOneSided_mbIntegrand_horiz_decay hα hβ0 hβ1 hx hle)).symm
  rw [hminv_eq, hshift] at hinv
  have hexp_mul : Real.exp (-lam * x + a * lam ^ β) * Real.exp (lam * x - a * lam ^ β) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc (tsPlusDensity α β lam x : ℂ)
      = ((Real.exp (-lam * x + a * lam ^ β) : ℝ) : ℂ) * h x := by
        dsimp [h]; rw [← Complex.ofReal_mul, ← mul_assoc, hexp_mul, one_mul]
    _ = ((Real.exp (-lam * x + a * lam ^ β) : ℝ) : ℂ) *
          ((β : ℂ)⁻¹ * Complex.verticalIntegral c F) := by rw [hinv]
    _ = (Real.exp (-lam * x + tsOneSidedScale α β * lam ^ β) / β : ℂ) *
          Complex.verticalIntegral c F := by push_cast; ring

/-- Real-part version of **Proposition 3.1**. -/
theorem tsPlusDensity_eq_mellinBarnes_re {α β lam c x : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hlam : 0 < lam) (hc : c < 0) (hx : 0 < x) :
    tsPlusDensity α β lam x =
      ((Real.exp (-lam * x + tsOneSidedScale α β * lam ^ β) / β : ℂ) *
        Complex.verticalIntegral c (fun s : ℂ ↦
          (Complex.Gamma (-s / (β : ℂ)) / Complex.Gamma (-s)) *
            (tsOneSidedScale α β : ℂ) ^ (s / (β : ℂ)) * (x : ℂ) ^ (-s - 1))).re := by
  simpa using congrArg Complex.re (tsPlusDensity_eq_mellinBarnes hα hβ0 hβ1 hlam hc hx)

/-- Multidimensional `mellinBarnesIntegral` form ($n = 1$) of **Proposition 3.1**. -/
theorem tsPlusDensity_eq_mellinBarnesIntegral {α β lam c x : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hlam : 0 < lam) (hc : c < 0) (hx : 0 < x) :
    (tsPlusDensity α β lam x : ℂ) =
      (Real.exp (-lam * x + tsOneSidedScale α β * lam ^ β) / (β * x) : ℂ) *
        mellinBarnesIntegral (n := 1) (mu := 1) (md := 1) (lu := 1) (ld := 1)
          le_rfl le_rfl !![-β⁻¹] ![0] !![-1] ![0] ![c]
          ![tsOneSidedScale α β ^ β⁻¹ * x⁻¹] := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have ha : 0 < tsOneSidedScale α β := tsOneSidedScale_pos hα hβ0 hβ1
  have haβ : 0 < tsOneSidedScale α β ^ β⁻¹ := Real.rpow_pos_of_pos ha _
  have hmb : mellinBarnesIntegral (n := 1) (mu := 1) (md := 1) (lu := 1) (ld := 1)
        le_rfl le_rfl !![-β⁻¹] ![0] !![-1] ![0] ![c]
        ![tsOneSidedScale α β ^ β⁻¹ * x⁻¹] =
      (x : ℂ) * Complex.verticalIntegral c (fun s : ℂ ↦
        (Complex.Gamma (-s / (β : ℂ)) / Complex.Gamma (-s)) *
          (tsOneSidedScale α β : ℂ) ^ (s / (β : ℂ)) * (x : ℂ) ^ (-s - 1)) := by
    rw [mellinBarnesIntegral_eq, multiVerticalIntegral_fin_one]
    simp only [Matrix.cons_val_zero]
    rw [← Complex.verticalIntegral_const_mul]
    refine Complex.verticalIntegral_congr fun y ↦ ?_
    set s : ℂ := (c : ℂ) + (y : ℂ) * Complex.I
    simp only [gammaProdRatio_def, Fin.prod_univ_one, affGammaArg_apply, vecPrefix_apply,
      Fin.sum_univ_one, Matrix.cons_val_zero, Complex.ofReal_zero, add_zero]
    have ha_pow : ((tsOneSidedScale α β ^ β⁻¹ : ℝ) : ℂ) ^ s =
        (tsOneSidedScale α β : ℂ) ^ (s / (β : ℂ)) := by
      have haC : (tsOneSidedScale α β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      have harg : (Complex.log (tsOneSidedScale α β : ℂ) * (β⁻¹ : ℂ)).im = 0 := by
        rw [← Complex.ofReal_log ha.le, ← Complex.ofReal_inv, ← Complex.ofReal_mul]; simp
      rw [Complex.ofReal_cpow ha.le, Complex.ofReal_inv,
        ← Complex.cpow_mul s (by rw [harg]; linarith [Real.pi_pos])
          (by rw [harg]; exact Real.pi_pos.le)]
      congr 1; rw [div_eq_mul_inv, mul_comm]
    have hx_pow : ((x⁻¹ : ℝ) : ℂ) ^ s = (x : ℂ) ^ (-s) := by
      rw [Complex.ofReal_inv,
        Complex.cpow_def_of_ne_zero (inv_ne_zero hxC), Complex.cpow_def_of_ne_zero hxC,
        ← Complex.ofReal_log hx.le,
        Complex.log_inv _ (by rw [Complex.arg_ofReal_of_nonneg hx.le]; exact Real.pi_ne_zero.symm),
        ← Complex.ofReal_log hx.le, neg_mul, mul_neg]
    have hpow_base : ((tsOneSidedScale α β ^ β⁻¹ * x⁻¹ : ℝ) : ℂ) ^ s =
        (tsOneSidedScale α β : ℂ) ^ (s / (β : ℂ)) * (x : ℂ) ^ (-s) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg haβ.le (inv_pos.mpr hx).le,
        ha_pow, hx_pow]
    have hx_split : (x : ℂ) * (x : ℂ) ^ (-s - 1) = (x : ℂ) ^ (-s) := by
      nth_rw 1 [← Complex.cpow_one (x : ℂ)]
      rw [← Complex.cpow_add _ _ hxC]
      congr 1; ring
    have hmat1 : ((!![-β⁻¹] (0 : Fin 1) (0 : Fin 1) : ℝ) : ℂ) * s = -s / (β : ℂ) := by
      simp [Matrix.of_apply, div_eq_mul_inv, mul_comm]
    have hmat2 : ((!![-1] (0 : Fin 1) (0 : Fin 1) : ℝ) : ℂ) * s = -s := by
      simp [Matrix.of_apply]
    rw [hmat1, hmat2, hpow_base]
    linear_combination
      (Complex.Gamma (-s / (β : ℂ)) / Complex.Gamma (-s)) *
        (tsOneSidedScale α β : ℂ) ^ (s / (β : ℂ)) * hx_split.symm
  rw [tsPlusDensity_eq_mellinBarnes hα hβ0 hβ1 hlam hc hx, hmb, ← mul_assoc]
  congr 1
  push_cast
  field_simp [hxC]


end Papers.arxiv_2510_01211
