module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phuc Tran, Nisheeth K. Vishnoi,
   "Perturbation Bounds for Low-Rank Inverse Approximations under Noise", arXiv:2510.25571 (v1),
   https://arxiv.org/abs/2510.25571v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25571.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-!
# One-Dimensional Integral Bounds and Horizontal/Connecting Segment Estimates (`arXiv:2510.25571v1`)

This module formalizes the core one-dimensional real integral lemmas (Lemma 6.1 and
Lemma 6.2) from Section 6, their specializations to vertical resolvent
products, the mixed-scale logarithmic integral bound required for the repaired `M₃` estimate, and
the horizontal segment estimates (Lemmas 4.5 and 4.6).

## Main declarations

- `integral_inv_sq_add_sq_le_pi_div`: Lemma 6.1
  (`∫_{-T}^T (t^2 + a^2)⁻¹ dt ≤ π / a` for `0 < a` and `0 ≤ T`, generalizing `a ≤ T`).
- `integral_inv_sqrt_prod_three_le`: Lemma 6.2
  (`∫_{-T}^T ((t^2 + a^2)(t^2 + b^2)(t^2 + c^2))^{-1/2} dt ≤`
  `π / (max a (max b c) * min a (min b c))` for `0 < a, b, c` and `0 ≤ T`, generalizing
  `a, b, c ≤ T`).
- `integral_inv_sqrt_prod_three_le_log`: sharp mixed-scale integral bound
  `∫_{-T}^T ((t^2 + a^2)(t^2 + b^2)(t^2 + c^2))^{-1/2} dt ≤ (4 / (a * c)) * (1 + Real.log (T / b))`
  when `0 < b ≤ T` and `0 < a, c`, underlying the repaired Lemma 5.4 bound.
- `horizResolventN_le_inv_sq`: Lemma 4.5 (`N₂, N₄ ≤ 1 / T^2` when
  `|a₁ - a₀| ≤ T`).
- `segmentFL_le`: Lemma 4.6 (`F₁^{[L]} ≤ (2π)⁻¹ * |a₀ - b₀| * ‖E‖ / T^3`).
- `isHermitian_toComplex`: Hermitian preservation under `Matrix.toComplex`.

## Source correspondence

- `inverse-arxiv.tex`:
  - Lemma 6.1 (lines 1030–1043): `integral_inv_sq_add_sq_le_pi_div`.
  - Lemma 6.2 (lines 1045–1058): `integral_inv_sqrt_prod_three_le`.
  - Lemma 4.5 (lines 953–955, 1164–1180): `horizResolventN_le_inv_sq`.
  - Lemma 4.6 (lines 966–968, 1181–1194): `segmentFL_le`.

## Formalization notes

None in the statements formalized in this module (Lemmas 6.1 and 6.2
hold unconditionally for all `T ≥ 0`, not only `a, b, c ≤ T`).
-/

public section

open MeasureTheory intervalIntegral
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2510_25571

/-! ### 1. Fundamental 1D Real Integral Bounds (Lemmas 6.1 and 6.2) -/

section RealIntegrals

/-- Exact evaluation `∫ t in (-T)..T, (t ^ 2 + a ^ 2)⁻¹ = (2 / a) * Real.arctan (T / a)` for
`0 < a`. -/
theorem integral_inv_sq_add_sq_eq {a : ℝ} (ha : 0 < a) (T : ℝ) :
    (∫ t : ℝ in (-T)..T, (t ^ 2 + a ^ 2)⁻¹) = 2 / a * Real.arctan (T / a) := by
  have hderiv : ∀ t ∈ Set.uIcc (-T) T,
      HasDerivAt (fun x : ℝ ↦ a⁻¹ * Real.arctan (x / a)) ((t ^ 2 + a ^ 2)⁻¹) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ x / a) a⁻¹ t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const a⁻¹
    have h2 := (Real.hasDerivAt_arctan (t / a)).comp t h1
    have h3 := h2.const_mul a⁻¹
    refine h3.congr_deriv ?_
    have hne : a ≠ 0 := ha.ne'
    field_simp [hne]
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ (t ^ 2 + a ^ 2)⁻¹) volume (-T) T := by
    refine Continuous.intervalIntegrable ?_ (-T) T
    exact Continuous.inv₀ (by fun_prop) fun t ↦ by positivity
  rw [integral_eq_sub_of_hasDerivAt hderiv hint, neg_div, Real.arctan_neg]
  ring

/-- **Lemma 6.1** (`inverse-arxiv.tex`, lines 1030–1035, generalized to
any `0 ≤ T` without requiring `a ≤ T`): for `0 < a` and `0 ≤ T`,
`∫_{-T}^T (t ^ 2 + a ^ 2)⁻¹ dt ≤ π / a`. -/
theorem integral_inv_sq_add_sq_le_pi_div {a T : ℝ} (ha : 0 < a) (_hT : 0 ≤ T) :
    (∫ t : ℝ in (-T)..T, (t ^ 2 + a ^ 2)⁻¹) ≤ π / a := by
  rw [integral_inv_sq_add_sq_eq ha T]
  have hlt : Real.arctan (T / a) ≤ π / 2 := (Real.arctan_lt_pi_div_two (T / a)).le
  calc 2 / a * Real.arctan (T / a)
      ≤ 2 / a * (π / 2) := mul_le_mul_of_nonneg_left hlt (by positivity)
    _ = π / a := by ring

private lemma inv_sqrt_prod_three_le_sorted {u v w t : ℝ}
    (hu : 0 < u) (huv : u ≤ v) (hvw : v ≤ w) :
    (Real.sqrt ((t ^ 2 + u ^ 2) * (t ^ 2 + v ^ 2) * (t ^ 2 + w ^ 2)))⁻¹ ≤
      w⁻¹ * (t ^ 2 + u ^ 2)⁻¹ := by
  have hw : 0 < w := hu.trans_le (huv.trans hvw)
  have htu : 0 < t ^ 2 + u ^ 2 := by positivity
  have htv : t ^ 2 + u ^ 2 ≤ t ^ 2 + v ^ 2 := by nlinarith
  have htw : w ^ 2 ≤ t ^ 2 + w ^ 2 := by nlinarith
  have hprod : (w * (t ^ 2 + u ^ 2)) ^ 2 ≤
      (t ^ 2 + u ^ 2) * (t ^ 2 + v ^ 2) * (t ^ 2 + w ^ 2) := by
    calc (w * (t ^ 2 + u ^ 2)) ^ 2
        = (t ^ 2 + u ^ 2) * (t ^ 2 + u ^ 2) * w ^ 2 := by ring
      _ ≤ (t ^ 2 + u ^ 2) * (t ^ 2 + v ^ 2) * (t ^ 2 + w ^ 2) := by
          gcongr
  have hsqrt : w * (t ^ 2 + u ^ 2) ≤
      Real.sqrt ((t ^ 2 + u ^ 2) * (t ^ 2 + v ^ 2) * (t ^ 2 + w ^ 2)) := by
    rw [← Real.sqrt_sq (mul_nonneg hw.le htu.le)]
    exact Real.sqrt_le_sqrt hprod
  rw [← mul_inv]
  exact inv_anti₀ (mul_pos hw htu) hsqrt

private lemma integral_inv_sqrt_prod_three_le_sorted {u v w T : ℝ}
    (hu : 0 < u) (huv : u ≤ v) (hvw : v ≤ w) (hT : 0 ≤ T) :
    (∫ t : ℝ in (-T)..T,
      (Real.sqrt ((t ^ 2 + u ^ 2) * (t ^ 2 + v ^ 2) * (t ^ 2 + w ^ 2)))⁻¹) ≤
      π / (w * u) := by
  have hv : 0 < v := hu.trans_le huv
  have hw : 0 < w := hv.trans_le hvw
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ (Real.sqrt ((t ^ 2 + u ^ 2) * (t ^ 2 + v ^ 2) * (t ^ 2 + w ^ 2)))⁻¹)
      volume (-T) T := by
    refine Continuous.intervalIntegrable ?_ (-T) T
    refine Continuous.inv₀ (Real.continuous_sqrt.comp (by fun_prop)) fun t ↦ ?_
    have h1 : 0 < t ^ 2 + u ^ 2 := by positivity
    have h2 : 0 < t ^ 2 + v ^ 2 := by positivity
    have h3 : 0 < t ^ 2 + w ^ 2 := by positivity
    exact (Real.sqrt_pos.mpr (mul_pos (mul_pos h1 h2) h3)).ne'
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ w⁻¹ * (t ^ 2 + u ^ 2)⁻¹) volume (-T) T := by
    refine Continuous.intervalIntegrable ?_ (-T) T
    exact continuous_const.mul (Continuous.inv₀ (by fun_prop) fun t ↦ by positivity)
  have hmono : (∫ t : ℝ in (-T)..T,
      (Real.sqrt ((t ^ 2 + u ^ 2) * (t ^ 2 + v ^ 2) * (t ^ 2 + w ^ 2)))⁻¹) ≤
      ∫ t : ℝ in (-T)..T, w⁻¹ * (t ^ 2 + u ^ 2)⁻¹ :=
    integral_mono_on (by linarith) hint1 hint2 fun t _ ↦
      inv_sqrt_prod_three_le_sorted hu huv hvw
  calc (∫ t : ℝ in (-T)..T,
        (Real.sqrt ((t ^ 2 + u ^ 2) * (t ^ 2 + v ^ 2) * (t ^ 2 + w ^ 2)))⁻¹)
      ≤ ∫ t : ℝ in (-T)..T, w⁻¹ * (t ^ 2 + u ^ 2)⁻¹ := hmono
    _ = w⁻¹ * ∫ t : ℝ in (-T)..T, (t ^ 2 + u ^ 2)⁻¹ := integral_const_mul _ _
    _ ≤ w⁻¹ * (π / u) :=
        mul_le_mul_of_nonneg_left (integral_inv_sq_add_sq_le_pi_div hu hT) (by positivity)
    _ = π / (w * u) := by ring

/-- **Lemma 6.2** (`inverse-arxiv.tex`, lines 1045–1050, generalized to
all `0 ≤ T`): for `0 < a, b, c` and `0 ≤ T`,
`∫_{-T}^T ((t^2 + a^2)(t^2 + b^2)(t^2 + c^2))^{-1/2} dt ≤`
`π / (max a (max b c) * min a (min b c))`. -/
theorem integral_inv_sqrt_prod_three_le {a b c T : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hT : 0 ≤ T) :
    (∫ t : ℝ in (-T)..T,
      (Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2) * (t ^ 2 + c ^ 2)))⁻¹) ≤
      π / (max a (max b c) * min a (min b c)) := by
  have hperm (x y z : ℝ)
      (heq : ∀ t : ℝ, (t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2) * (t ^ 2 + c ^ 2) =
        (t ^ 2 + x ^ 2) * (t ^ 2 + y ^ 2) * (t ^ 2 + z ^ 2))
      (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
      (hmax : max a (max b c) = z) (hmin : min a (min b c) = x) :
      (∫ t : ℝ in (-T)..T,
        (Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2) * (t ^ 2 + c ^ 2)))⁻¹) ≤
        π / (max a (max b c) * min a (min b c)) := by
    simp_rw [heq, hmax, hmin]
    exact integral_inv_sqrt_prod_three_le_sorted hx hxy hyz hT
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact hperm a b c (fun _ ↦ by ring) ha hab hbc
        (by rw [max_eq_right hbc, max_eq_right (hab.trans hbc)])
        (by rw [min_eq_left hbc, min_eq_left hab])
    · rcases le_total a c with hac | hca
      · exact hperm a c b (fun _ ↦ by ring) ha hac hcb
          (by rw [max_eq_left hcb, max_eq_right hab])
          (by rw [min_eq_right hcb, min_eq_left hac])
      · exact hperm c a b (fun _ ↦ by ring) hc hca hab
          (by rw [max_eq_left hcb, max_eq_right hab])
          (by rw [min_eq_right hcb, min_eq_right hca])
  · rcases le_total a c with hac | hca
    · exact hperm b a c (fun _ ↦ by ring) hb hba hac
        (by rw [max_eq_right (hba.trans hac), max_eq_right hac])
        (by rw [min_eq_left (hba.trans hac), min_eq_right hba])
    · rcases le_total b c with hbc | hcb
      · exact hperm b c a (fun _ ↦ by ring) hb hbc hca
          (by rw [max_eq_left (max_le hba hca)])
          (by rw [min_eq_left hbc, min_eq_right hba])
      · exact hperm c b a (fun _ ↦ by ring) hc hcb hba
          (by rw [max_eq_left (max_le hba hca)])
          (by rw [min_eq_right hcb, min_eq_right hca])

/-- Two-parameter vertical resolvent specialization:
`∫_{-T}^T (√(x^2 + t^2) * ((x - lam)^2 + t^2))⁻¹ dt ≤ π / (x * |x - lam|)` for `0 < x`, `x ≠ lam`,
and `0 ≤ T`. -/
theorem integral_inv_hypot_mul_sq_le {x lam T : ℝ}
    (hx : 0 < x) (hne : x ≠ lam) (hT : 0 ≤ T) :
    (∫ t : ℝ in (-T)..T, (Real.sqrt (x ^ 2 + t ^ 2) * ((x - lam) ^ 2 + t ^ 2))⁻¹) ≤
      π / (x * |x - lam|) := by
  set d := |x - lam|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hcongr : ∀ t : ℝ,
      (Real.sqrt (x ^ 2 + t ^ 2) * ((x - lam) ^ 2 + t ^ 2))⁻¹ =
        (Real.sqrt ((t ^ 2 + x ^ 2) * (t ^ 2 + d ^ 2) * (t ^ 2 + d ^ 2)))⁻¹ := by
    intro t
    have hd2 : d ^ 2 = (x - lam) ^ 2 := sq_abs (x - lam)
    have hpos1 : 0 ≤ t ^ 2 + x ^ 2 := by positivity
    have hpos2 : 0 ≤ t ^ 2 + d ^ 2 := by positivity
    rw [mul_assoc (t ^ 2 + x ^ 2), ← sq (t ^ 2 + d ^ 2), Real.sqrt_mul hpos1,
      Real.sqrt_sq hpos2, hd2]
    ring_nf
  simp_rw [hcongr]
  have h := integral_inv_sqrt_prod_three_le hx hd hd hT
  have hprod : max x (max d d) * min x (min d d) = x * d := by
    rw [max_self, min_self]
    rcases le_total x d with hxd | hdx
    · rw [max_eq_right hxd, min_eq_left hxd, mul_comm]
    · rw [max_eq_left hdx, min_eq_right hdx]
  rwa [hprod] at h

/-- **Mixed-scale logarithmic integral bound** (used in the repaired Lemma 5.4 bound):
for `0 < a`, `0 < c`, and `0 < b ≤ T`,
`∫_{-T}^T ((t^2 + a^2)(t^2 + b^2)(t^2 + c^2))^{-1/2} dt ≤`
`(4 / (a * c)) * (1 + Real.log (T / b))`. -/
theorem integral_inv_sqrt_prod_three_le_log {a b c T : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hbT : b ≤ T) :
    (∫ t : ℝ in (-T)..T,
      (Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2) * (t ^ 2 + c ^ 2)))⁻¹) ≤
      4 / (a * c) * (1 + Real.log (T / b)) := by
  let f : ℝ → ℝ := fun t ↦
    (Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2) * (t ^ 2 + c ^ 2)))⁻¹
  let g : ℝ → ℝ := fun t ↦ (a * c)⁻¹ * (Real.sqrt (t ^ 2 + b ^ 2))⁻¹
  have hf_int : ∀ u v : ℝ, IntervalIntegrable f volume u v := fun u v ↦
    (Continuous.inv₀ (Real.continuous_sqrt.comp (by fun_prop))
      fun t ↦ (Real.sqrt_pos.mpr (by positivity)).ne').intervalIntegrable u v
  have hg_int : ∀ u v : ℝ, IntervalIntegrable g volume u v := fun u v ↦
    (continuous_const.mul (Continuous.inv₀ (Real.continuous_sqrt.comp (by fun_prop))
      fun t ↦ (Real.sqrt_pos.mpr (by positivity)).ne')).intervalIntegrable u v
  have hfg : ∀ t : ℝ, f t ≤ g t := fun t ↦ by
    dsimp only [f, g]
    rw [← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    have hprod : (a * c) ^ 2 * (t ^ 2 + b ^ 2) ≤
        (t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2) * (t ^ 2 + c ^ 2) := by
      have ha2 : a ^ 2 ≤ t ^ 2 + a ^ 2 := by nlinarith
      have hc2 : c ^ 2 ≤ t ^ 2 + c ^ 2 := by nlinarith
      calc (a * c) ^ 2 * (t ^ 2 + b ^ 2)
          = a ^ 2 * (t ^ 2 + b ^ 2) * c ^ 2 := by ring
        _ ≤ (t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2) * (t ^ 2 + c ^ 2) := by gcongr
    calc a * c * Real.sqrt (t ^ 2 + b ^ 2)
        = Real.sqrt ((a * c) ^ 2) * Real.sqrt (t ^ 2 + b ^ 2) := by
            rw [Real.sqrt_sq (by positivity)]
      _ = Real.sqrt ((a * c) ^ 2 * (t ^ 2 + b ^ 2)) :=
            (Real.sqrt_mul (by positivity) _).symm
      _ ≤ Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2) * (t ^ 2 + c ^ 2)) :=
            Real.sqrt_le_sqrt hprod
  have hT0 : 0 ≤ T := hb.le.trans hbT
  have hstep1 : (∫ t : ℝ in (-T)..T, f t) ≤
      (a * c)⁻¹ * ∫ t : ℝ in (-T)..T, (Real.sqrt (t ^ 2 + b ^ 2))⁻¹ := by
    calc (∫ t : ℝ in (-T)..T, f t)
        ≤ ∫ t : ℝ in (-T)..T, g t :=
          integral_mono_on (by linarith) (hf_int _ _) (hg_int _ _) fun t _ ↦ hfg t
      _ = (a * c)⁻¹ * ∫ t : ℝ in (-T)..T, (Real.sqrt (t ^ 2 + b ^ 2))⁻¹ :=
          integral_const_mul _ _
  let h : ℝ → ℝ := fun t ↦ (Real.sqrt (t ^ 2 + b ^ 2))⁻¹
  have hh_int : ∀ u v : ℝ, IntervalIntegrable h volume u v := fun u v ↦
    (Continuous.inv₀ (Real.continuous_sqrt.comp (by fun_prop))
      fun t ↦ (Real.sqrt_pos.mpr (by positivity)).ne').intervalIntegrable u v
  have heven : (∫ t : ℝ in (-T)..T, h t) = 2 * ∫ t : ℝ in (0 : ℝ)..T, h t := by
    have hsplit := integral_add_adjacent_intervals (hh_int (-T) 0) (hh_int 0 T)
    have hneg : (∫ t : ℝ in (-T)..(0 : ℝ), h t) = ∫ t : ℝ in (0 : ℝ)..T, h t := by
      have hcomp := integral_comp_neg (a := (0 : ℝ)) (b := T) h
      simpa [h, neg_sq] using hcomp.symm
    linarith
  have hsplit_b : (∫ t : ℝ in (0 : ℝ)..T, h t) =
      (∫ t : ℝ in (0 : ℝ)..b, h t) + ∫ t : ℝ in b..T, h t :=
    (integral_add_adjacent_intervals (hh_int 0 b) (hh_int b T)).symm
  have hpart1 : (∫ t : ℝ in (0 : ℝ)..b, h t) ≤ 1 := by
    have hle : ∀ t ∈ Set.Icc (0 : ℝ) b, h t ≤ b⁻¹ := fun t _ ↦ by
      refine inv_anti₀ hb ?_
      have hb_le : b ^ 2 ≤ t ^ 2 + b ^ 2 := by nlinarith
      calc b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb.le).symm
        _ ≤ Real.sqrt (t ^ 2 + b ^ 2) := Real.sqrt_le_sqrt hb_le
    calc (∫ t : ℝ in (0 : ℝ)..b, h t)
        ≤ ∫ _ : ℝ in (0 : ℝ)..b, b⁻¹ :=
          integral_mono_on hb.le (hh_int 0 b) intervalIntegrable_const hle
      _ = b * b⁻¹ := by simp
      _ = 1 := mul_inv_cancel₀ hb.ne'
  have hpart2 : (∫ t : ℝ in b..T, h t) ≤ Real.log (T / b) := by
    have hinv_int : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume b T :=
      ContinuousOn.intervalIntegrable_of_Icc hbT
        (continuousOn_inv₀.mono fun t ht ↦ (hb.trans_le ht.1).ne')
    have hle : ∀ t ∈ Set.Icc b T, h t ≤ t⁻¹ := fun t ht ↦ by
      have ht_pos : 0 < t := hb.trans_le ht.1
      refine inv_anti₀ ht_pos ?_
      have ht_le : t ^ 2 ≤ t ^ 2 + b ^ 2 := by nlinarith
      calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht_pos.le).symm
        _ ≤ Real.sqrt (t ^ 2 + b ^ 2) := Real.sqrt_le_sqrt ht_le
    calc (∫ t : ℝ in b..T, h t)
        ≤ ∫ t : ℝ in b..T, t⁻¹ := integral_mono_on hbT (hh_int b T) hinv_int hle
      _ = Real.log (T / b) := integral_inv_of_pos hb (hb.trans_le hbT)
  have htotal : (∫ t : ℝ in (-T)..T, h t) ≤ 2 * (1 + Real.log (T / b)) := by
    linarith [heven, hsplit_b, hpart1, hpart2]
  calc (∫ t : ℝ in (-T)..T, f t)
      ≤ (a * c)⁻¹ * (2 * (1 + Real.log (T / b))) :=
        hstep1.trans (mul_le_mul_of_nonneg_left htotal (by positivity))
    _ ≤ 4 / (a * c) * (1 + Real.log (T / b)) := by
        have hlog : 0 ≤ Real.log (T / b) := Real.log_nonneg ((one_le_div hb).mpr hbT)
        have h24 : (a * c)⁻¹ * 2 ≤ 4 / (a * c) := by
          rw [div_eq_mul_inv, mul_comm 4]
          exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
        nlinarith

end RealIntegrals

/-! ### 2. Complexified Resolvent Norm & Horizontal / `L`-Segment Estimates -/

section HorizontalEstimates

/-- `A.toComplex` is Hermitian whenever `A : Matrix ι ι ℝ` is Hermitian (symmetric). -/
theorem isHermitian_toComplex {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    A.toComplex.IsHermitian := by
  rw [Matrix.IsHermitian, ← Matrix.toComplex_conjTranspose, hA.eq]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For non-real `z` (`z.im ≠ 0`), `‖complexResolvent A z‖ ≤ |z.im|⁻¹` for any real symmetric
`A`. -/
theorem norm_complexResolvent_le_inv_abs_im {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) :
    ‖complexResolvent A z‖ ≤ |z.im|⁻¹ := by
  rw [complexResolvent_eq_neg_inv_sub, norm_neg]
  simpa using (isHermitian_toComplex hA).l2_opNorm_inv_sub_smul_one_le (z := z) hz

/-- Pointwise bound `‖firstOrderIntegrand A E z‖ ≤ ‖E‖ * (‖z‖⁻¹ * ‖complexResolvent A z‖ ^ 2)`. -/
theorem norm_firstOrderIntegrand_le (A E : Matrix ι ι ℝ) (z : ℂ) :
    ‖firstOrderIntegrand A E z‖ ≤ ‖E‖ * (‖z‖⁻¹ * ‖complexResolvent A z‖ ^ 2) := by
  rw [firstOrderIntegrand_def, norm_smul, norm_inv]
  have hmul : ‖complexResolvent A z * E.toComplex * complexResolvent A z‖ ≤
      ‖complexResolvent A z‖ * ‖E‖ * ‖complexResolvent A z‖ := by
    calc ‖complexResolvent A z * E.toComplex * complexResolvent A z‖
        ≤ ‖complexResolvent A z * E.toComplex‖ * ‖complexResolvent A z‖ := norm_mul_le _ _
      _ ≤ ‖complexResolvent A z‖ * ‖E.toComplex‖ * ‖complexResolvent A z‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖complexResolvent A z‖ * ‖E‖ * ‖complexResolvent A z‖ := by
          rw [Matrix.l2_opNorm_toComplex]
  calc ‖z‖⁻¹ * ‖complexResolvent A z * E.toComplex * complexResolvent A z‖
      ≤ ‖z‖⁻¹ * (‖complexResolvent A z‖ * ‖E‖ * ‖complexResolvent A z‖) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = ‖E‖ * (‖z‖⁻¹ * ‖complexResolvent A z‖ ^ 2) := by ring

/-- Continuity of `z ↦ complexResolvent A z` on any set `S : Set ℂ` disjoint from the complex
spectrum of `A.toComplex`. -/
theorem continuousOn_complexResolvent {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {S : Set ℂ} (hS : ∀ z ∈ S, z ∉ spectrum ℂ A.toComplex) :
    ContinuousOn (complexResolvent A) S := by
  have hAC := isHermitian_toComplex hA
  let g : ℂ → Matrix ι ι ℂ := fun z ↦
    -(Unitary.conjStarAlgAut ℂ _ hAC.eigenvectorUnitary
      (Matrix.diagonal fun j ↦ ((hAC.eigenvalues j : ℂ) - z)⁻¹))
  have hdiag : ContinuousOn
      (fun z : ℂ ↦ Matrix.diagonal fun j ↦ ((hAC.eigenvalues j : ℂ) - z)⁻¹) S := by
    have hcd : Continuous (Matrix.diagonal : (ι → ℂ) → Matrix ι ι ℂ) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      by_cases hij : i = j
      · subst hij; simpa using continuous_apply i
      · simp [Matrix.diagonal_apply_ne _ hij, continuous_const]
    refine hcd.comp_continuousOn (continuousOn_pi.mpr fun k ↦ ?_)
    refine ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id) fun z hz hsub ↦ ?_
    have heq : z = (hAC.eigenvalues k : ℂ) := (sub_eq_zero.mp hsub).symm
    exact hS z hz (heq ▸ hAC.spectrum_eq_image_range ▸
      Set.mem_image_of_mem _ (Set.mem_range_self k))
  have hcg : ContinuousOn g S := by
    simp only [g, Unitary.conjStarAlgAut_apply]
    exact ContinuousOn.neg ((continuousOn_const.mul hdiag).mul continuousOn_const)
  refine hcg.congr fun z hz ↦ ?_
  rw [complexResolvent_eq_neg_inv_sub, hAC.inv_sub_smul_one_eq_conjStarAlgAut_diagonal (hS z hz)]
  rfl

private lemma continuous_complexResolvent_horiz {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {y : ℝ} (hy : y ≠ 0) :
    Continuous fun x : ℝ ↦ complexResolvent A ((x : ℂ) + (y : ℂ) * Complex.I) := by
  have hAC := isHermitian_toComplex hA
  have hnot : ∀ z ∈ {w : ℂ | w.im ≠ 0}, z ∉ spectrum ℂ A.toComplex := fun _ hz ↦
    hAC.notMem_spectrum_of_im_ne_zero (by simpa using hz)
  exact (continuousOn_complexResolvent hA hnot).comp_continuous (by fun_prop) fun x ↦ by
    simp [hy]

/-- General horizontal resolvent integral bound: for real symmetric `A` and `y ≠ 0`,
`horizResolventN A x₀ x₁ y ≤ |x₁ - x₀| / |y| ^ 3`. -/
theorem horizResolventN_le_abs_sub_div_cube {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (x₀ x₁ : ℝ) {y : ℝ} (hy : y ≠ 0) :
    horizResolventN A x₀ x₁ y ≤ |x₁ - x₀| / |y| ^ 3 := by
  rw [horizResolventN_def, horizArcIntegral_def]
  set a := min x₀ x₁
  set b := max x₀ x₁
  have hab : a ≤ b := min_le_max
  have hy_pos : 0 < |y| := abs_pos.mpr hy
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ ‖(x : ℂ) + (y : ℂ) * Complex.I‖⁻¹ *
        ‖complexResolvent A ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    refine (Continuous.inv₀ ?_ ?_).mul ((continuous_complexResolvent_horiz hA hy).norm.pow 2)
    · fun_prop
    · intro x
      refine norm_ne_zero_iff.mpr fun h0 ↦ hy ?_
      have him := congr_arg Complex.im h0
      simpa using him
  have hpt : ∀ x ∈ Set.Icc a b,
      ‖(x : ℂ) + (y : ℂ) * Complex.I‖⁻¹ *
        ‖complexResolvent A ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 ≤ (|y| ^ 3)⁻¹ := by
    intro x _
    have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    have hnorm_z : |y| ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := by
      simpa [him] using Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * Complex.I)
    have hz_inv : ‖(x : ℂ) + (y : ℂ) * Complex.I‖⁻¹ ≤ |y|⁻¹ := inv_anti₀ hy_pos hnorm_z
    have hz_im : ((x : ℂ) + (y : ℂ) * Complex.I).im ≠ 0 := by rw [him]; exact hy
    have hres : ‖complexResolvent A ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ |y|⁻¹ := by
      have h0 := norm_complexResolvent_le_inv_abs_im hA hz_im
      rwa [him] at h0
    have hres2 : ‖complexResolvent A ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 ≤ (|y|⁻¹) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hres 2
    calc ‖(x : ℂ) + (y : ℂ) * Complex.I‖⁻¹ *
          ‖complexResolvent A ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2
        ≤ |y|⁻¹ * (|y|⁻¹) ^ 2 := by gcongr
      _ = (|y| ^ 3)⁻¹ := by ring
  have hdiff : b - a = |x₁ - x₀| := by
    simp only [a, b]
    rcases le_total x₀ x₁ with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [max_eq_left h, min_eq_right h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
  calc (∫ x : ℝ in a..b,
        ‖(x : ℂ) + (y : ℂ) * Complex.I‖⁻¹ *
          ‖complexResolvent A ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2)
      ≤ ∫ _ : ℝ in a..b, (|y| ^ 3)⁻¹ :=
        integral_mono_on hab hint intervalIntegrable_const hpt
    _ = (b - a) * (|y| ^ 3)⁻¹ := by simp
    _ = |x₁ - x₀| / |y| ^ 3 := by rw [hdiff, div_eq_mul_inv]

/-- **Lemma 4.5** (`inverse-arxiv.tex`, lines 953–955 & 1164–1180):
if `0 < T` and `|a₁ - a₀| ≤ T`, then both `N₂ = horizResolventN A a₀ a₁ T` and
`N₄ = horizResolventN A a₀ a₁ (-T)` are bounded above by `1 / T ^ 2`. -/
theorem horizResolventN_le_inv_sq {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {a₀ a₁ T : ℝ} (hT : 0 < T) (hlen : |a₁ - a₀| ≤ T) :
    horizResolventN A a₀ a₁ T ≤ 1 / T ^ 2 ∧
      horizResolventN A a₀ a₁ (-T) ≤ 1 / T ^ 2 := by
  have h1 := horizResolventN_le_abs_sub_div_cube hA a₀ a₁ hT.ne'
  have h2 := horizResolventN_le_abs_sub_div_cube hA a₀ a₁ (neg_ne_zero.mpr hT.ne')
  rw [abs_of_pos hT] at h1
  rw [abs_neg, abs_of_pos hT] at h2
  have hstep : |a₁ - a₀| / T ^ 3 ≤ 1 / T ^ 2 := by
    calc |a₁ - a₀| / T ^ 3
        ≤ T / T ^ 3 := div_le_div_of_nonneg_right hlen (by positivity)
      _ = 1 / T ^ 2 := by field_simp [hT.ne']
  exact ⟨h1.trans hstep, h2.trans hstep⟩

/-- Horizontal first-order arc-length integral bound:
`horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₀ x₁ y ≤`
`‖E‖ * horizResolventN A x₀ x₁ y`. -/
theorem horizArcIntegral_firstOrder_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (E : Matrix ι ι ℝ) (x₀ x₁ : ℝ) {y : ℝ} (hy : y ≠ 0) :
    horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) x₀ x₁ y ≤
       ‖E‖ * horizResolventN A x₀ x₁ y := by
  rw [horizArcIntegral_def, horizResolventN_def, horizArcIntegral_def]
  set a := min x₀ x₁
  set b := max x₀ x₁
  have hcont_R := continuous_complexResolvent_horiz hA hy
  have hz_ne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun x h0 ↦
    hy (by simpa using congr_arg Complex.im h0)
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ ‖firstOrderIntegrand A E ((x : ℂ) + (y : ℂ) * Complex.I)‖) volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    simp only [firstOrderIntegrand_def]
    exact Continuous.norm ((Continuous.inv₀ (by fun_prop) hz_ne).smul
      ((hcont_R.mul continuous_const).mul hcont_R))
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ ‖E‖ * (‖(x : ℂ) + (y : ℂ) * Complex.I‖⁻¹ *
        ‖complexResolvent A ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2)) volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    exact continuous_const.mul
      ((Continuous.inv₀ (Continuous.norm (by fun_prop)) fun x ↦ norm_ne_zero_iff.mpr (hz_ne x)).mul
        (hcont_R.norm.pow 2))
  calc (∫ x : ℝ in a..b, ‖firstOrderIntegrand A E ((x : ℂ) + (y : ℂ) * Complex.I)‖)
      ≤ ∫ x : ℝ in a..b, ‖E‖ * (‖(x : ℂ) + (y : ℂ) * Complex.I‖⁻¹ *
          ‖complexResolvent A ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) :=
        integral_mono_on min_le_max hint1 hint2 fun x _ ↦ norm_firstOrderIntegrand_le A E _
    _ = ‖E‖ * ∫ x : ℝ in a..b, ‖(x : ℂ) + (y : ℂ) * Complex.I‖⁻¹ *
          ‖complexResolvent A ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 :=
        integral_const_mul _ _

/-- **Lemma 4.6** (`inverse-arxiv.tex`, lines 966–968 & 1181–1194):
for real symmetric `A`, perturbation `E`, and `0 < T`,
`segmentFL A E b₀ a₀ T ≤ (2 * π)⁻¹ * (|a₀ - b₀| * ‖E‖ / T ^ 3)`. -/
theorem segmentFL_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (E : Matrix ι ι ℝ)
    (b₀ a₀ : ℝ) {T : ℝ} (hT : 0 < T) :
    segmentFL A E b₀ a₀ T ≤ (2 * π)⁻¹ * (|a₀ - b₀| * ‖E‖ / T ^ 3) := by
  rw [segmentFL_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc horizArcIntegral (fun z ↦ ‖firstOrderIntegrand A E z‖) b₀ a₀ T
      ≤ ‖E‖ * horizResolventN A b₀ a₀ T := horizArcIntegral_firstOrder_le hA E b₀ a₀ hT.ne'
    _ ≤ ‖E‖ * (|a₀ - b₀| / |T| ^ 3) :=
        mul_le_mul_of_nonneg_left (horizResolventN_le_abs_sub_div_cube hA b₀ a₀ hT.ne')
          (norm_nonneg E)
    _ = |a₀ - b₀| * ‖E‖ / T ^ 3 := by rw [abs_of_pos hT]; ring

end HorizontalEstimates

end Papers.arxiv_2510_25571
