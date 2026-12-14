/-
Copyright (c) 2026 Marcio Diaz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Zandieh, Majid Daliri, Majid Hadian,
   Vahab Mirrokni, "TurboQuant: Online Vector Quantization with Near-optimal Distortion Rate",
   arXiv:2504.19874 (v1), https://arxiv.org/abs/2504.19874. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Local Log-Concave Variance Inequality for Non-Asymptotic Panter–Dite Bounds

Establishes the elementary local log-concave variance inequality
`∫_a^b (x - μ)^2 p(x) dx ≤ (1/12) * (∫_a^b p(x)^{1/3} dx)^3` for any strictly positive `C¹`
log-concave density `p` on `[a, b]` via the companding change of variables
`s(x) = ∫_a^x p(t)^{1/3} dt`, concavity of `g(s) = p(x(s))^{1/3}`, the logarithmic-geometric mean
inequality, Chebyshev's integral inequality on symmetric concave densities, and Cauchy–Schwarz.

## Main declarations

- `local_logConcave_variance_le_cube_third`: local Panter–Dite variance bound on any compact
  interval `[a, b]` for strictly positive `C¹` log-concave densities.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2504_19874

/-! ### Section 4: Local Log-Concave Variance Inequality and Non-Asymptotic Panter–Dite Bound -/

/-- **Lemma B1 (Concave density variance bound)**:
For any `L > 0` and continuous concave `g : ℝ → ℝ` on `[0, L]`,
`∫_0^L (s - L/2)^2 g(s) ds ≤ (L^2 / 12) ∫_0^L g(s) ds`. -/
private lemma concave_centered_second_moment_le {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 L)) (hg_conc : ConcaveOn ℝ (Icc 0 L) g) :
    ∫ s in (0 : ℝ)..L, (s - L / 2) ^ 2 * g s ≤ (L ^ 2 / 12) * ∫ s in (0 : ℝ)..L, g s := by
  -- Symmetrize `g` around `L / 2`.
  let gs : ℝ → ℝ := fun s ↦ (g s + g (L - s)) / 2
  have hgs_cont : ContinuousOn gs (Icc 0 L) := by
    have hsub : ContinuousOn (fun s : ℝ ↦ L - s) (Icc 0 L) := by fun_prop
    refine (hg_cont.add (hg_cont.comp hsub
      fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩)).div_const 2
  have hgs_symm : ∀ s, gs (L - s) = gs s := fun s ↦ by
    dsimp only [gs]; rw [sub_sub_cancel, add_comm]
  have hgs_conc : ConcaveOn ℝ (Icc 0 L) gs := by
    refine ⟨convex_Icc 0 L, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx' : L - x ∈ Icc 0 L := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hy' : L - y ∈ Icc 0 L := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have h1 := hg_conc.2 hx hy ha hb hab
    have h2 := hg_conc.2 hx' hy' ha hb hab
    have hcomb : a * (L - x) + b * (L - y) = L - (a * x + b * y) := by
      have : a * L + b * L = L := by nlinarith
      linarith
    simp only [smul_eq_mul] at h1 h2 ⊢
    dsimp only [gs]
    rw [hcomb] at h2
    linarith
  -- Symmetric concave functions on `[0, L]` are non-decreasing on `[0, L / 2]`.
  have hgs_mono : MonotoneOn gs (Icc 0 (L / 2)) := by
    intro x hx y hy hxy
    by_cases hxL : x = L / 2
    · have : y = L / 2 := le_antisymm hy.2 (hxL ▸ hxy)
      rw [hxL, this]
    · have hx_lt : x < L / 2 := lt_of_le_of_ne hx.2 hxL
      have hden : 0 < L - 2 * x := by linarith
      let t : ℝ := (y - x) / (L - 2 * x)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith [hy.2])
      have hcomb : (1 - t) * x + t * (L - x) = y := by
        calc
          (1 - t) * x + t * (L - x) = x + t * (L - 2 * x) := by ring
          _ = x + (y - x) := by rw [div_mul_cancel₀ _ hden.ne']
          _ = y := by ring
      have hxI : x ∈ Icc 0 L := ⟨hx.1, by linarith⟩
      have hxI' : L - x ∈ Icc 0 L := ⟨by linarith, by linarith [hx.1]⟩
      have hc := hgs_conc.2 hxI hxI' (by linarith : 0 ≤ 1 - t) ht0 (by ring)
      simp only [smul_eq_mul] at hc
      rw [hcomb, hgs_symm x] at hc
      linarith
  have hint_g : IntervalIntegrable g volume 0 L :=
    hg_cont.intervalIntegrable_of_Icc hL.le
  have hint_gs : IntervalIntegrable gs volume 0 L :=
    hgs_cont.intervalIntegrable_of_Icc hL.le
  have hint_sq_g : IntervalIntegrable (fun s ↦ (s - L / 2) ^ 2 * g s) volume 0 L :=
    (((continuous_id.sub continuous_const).pow 2).continuousOn.mul
      hg_cont).intervalIntegrable_of_Icc hL.le
  have hint_sq_gs : IntervalIntegrable (fun s ↦ (s - L / 2) ^ 2 * gs s) volume 0 L :=
    (((continuous_id.sub continuous_const).pow 2).continuousOn.mul
      hgs_cont).intervalIntegrable_of_Icc hL.le
  -- Symmetrization preserves both integrals.
  have hmass : ∫ s in (0 : ℝ)..L, gs s = ∫ s in (0 : ℝ)..L, g s := by
    have hrev : ∫ s in (0 : ℝ)..L, g (L - s) = ∫ s in (0 : ℝ)..L, g s := by
      simp [intervalIntegral.integral_comp_sub_left g L]
    have hsub : ContinuousOn (fun s : ℝ ↦ L - s) (Icc 0 L) := by fun_prop
    have hcomp_int : IntervalIntegrable (fun s ↦ g (L - s)) volume 0 L :=
      (hg_cont.comp hsub
        fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩).intervalIntegrable_of_Icc hL.le
    dsimp only [gs]
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add hint_g hcomp_int, hrev]
    ring
  have hmom : ∫ s in (0 : ℝ)..L, (s - L / 2) ^ 2 * gs s =
      ∫ s in (0 : ℝ)..L, (s - L / 2) ^ 2 * g s := by
    have hrev : ∫ s in (0 : ℝ)..L, (s - L / 2) ^ 2 * g (L - s) =
        ∫ s in (0 : ℝ)..L, (s - L / 2) ^ 2 * g s := by
      have h1 := intervalIntegral.integral_comp_sub_left
        (fun u ↦ (u - L / 2) ^ 2 * g u) L (a := (0 : ℝ)) (b := L)
      simp only [sub_zero, sub_self] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have : (L - s - L / 2) ^ 2 = (s - L / 2) ^ 2 := by ring
      rw [this]
    have hsub : ContinuousOn (fun s : ℝ ↦ L - s) (Icc 0 L) := by fun_prop
    have hcomp_int : IntervalIntegrable (fun s ↦ (s - L / 2) ^ 2 * g (L - s)) volume 0 L :=
      (((continuous_id.sub continuous_const).pow 2).continuousOn.mul
        (hg_cont.comp hsub
          fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩)).intervalIntegrable_of_Icc hL.le
    dsimp only [gs]
    have hpw : ∀ s, (s - L / 2) ^ 2 * ((g s + g (L - s)) / 2) =
        ((s - L / 2) ^ 2 * g s + (s - L / 2) ^ 2 * g (L - s)) * 2⁻¹ := fun s ↦ by ring
    simp_rw [hpw]
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_add hint_sq_g hcomp_int, hrev]
    ring
  rw [← hmass, ← hmom]
  -- Split `[0, L]` at `L / 2` and use symmetry.
  have hgs_cont_half : ContinuousOn gs (Icc 0 (L / 2)) :=
    hgs_cont.mono (Icc_subset_Icc_right (by linarith))
  have hint_gs_half : IntervalIntegrable gs volume 0 (L / 2) :=
    hgs_cont_half.intervalIntegrable_of_Icc (by linarith)
  have hint_sq_half : IntervalIntegrable (fun s ↦ (s - L / 2) ^ 2 * gs s) volume 0 (L / 2) :=
    (((continuous_id.sub continuous_const).pow 2).continuousOn.mul
      hgs_cont_half).intervalIntegrable_of_Icc (by linarith)
  have hmass_half : ∫ s in (0 : ℝ)..L, gs s = 2 * ∫ s in (0 : ℝ)..(L / 2), gs s := by
    have h2 : IntervalIntegrable gs volume (L / 2) L :=
      (hgs_cont.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc (by linarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_gs_half h2]
    have hrev : ∫ s in (L / 2)..L, gs s = ∫ s in (0 : ℝ)..(L / 2), gs s := by
      have h1 := intervalIntegral.integral_comp_sub_left gs L (a := (0 : ℝ)) (b := L / 2)
      have hsub : L - L / 2 = L / 2 := by ring
      rw [sub_zero, hsub] at h1
      rw [← h1]
      exact intervalIntegral.integral_congr fun s _ ↦ hgs_symm s
    rw [hrev]; ring
  have hmom_half : ∫ s in (0 : ℝ)..L, (s - L / 2) ^ 2 * gs s =
      2 * ∫ s in (0 : ℝ)..(L / 2), (s - L / 2) ^ 2 * gs s := by
    have h2 : IntervalIntegrable (fun s ↦ (s - L / 2) ^ 2 * gs s) volume (L / 2) L :=
      (((continuous_id.sub continuous_const).pow 2).continuousOn.mul
        (hgs_cont.mono (Icc_subset_Icc_left (by linarith)))).intervalIntegrable_of_Icc (by linarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_sq_half h2]
    have hrev : ∫ s in (L / 2)..L, (s - L / 2) ^ 2 * gs s =
        ∫ s in (0 : ℝ)..(L / 2), (s - L / 2) ^ 2 * gs s := by
      have h1 := intervalIntegral.integral_comp_sub_left
        (fun u ↦ (u - L / 2) ^ 2 * gs u) L (a := (0 : ℝ)) (b := L / 2)
      have hsub : L - L / 2 = L / 2 := by ring
      rw [sub_zero, hsub] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have : (L - s - L / 2) ^ 2 = (s - L / 2) ^ 2 := by ring
      rw [this, hgs_symm]
    rw [hrev]; ring
  rw [hmass_half, hmom_half]
  -- Chebyshev's integral inequality on `[0, L / 2]`: `(s - L/2)^2` is antitone, `gs` is monotone.
  have hcheb : (L / 2) * ∫ s in (0 : ℝ)..(L / 2), (s - L / 2) ^ 2 * gs s ≤
      (∫ s in (0 : ℝ)..(L / 2), (s - L / 2) ^ 2) * (∫ s in (0 : ℝ)..(L / 2), gs s) := by
    have hnonpos : ∀ s ∈ Icc 0 (L / 2),
        ∫ t in (0 : ℝ)..(L / 2), ((s - L / 2) ^ 2 - (t - L / 2) ^ 2) * (gs s - gs t) ≤ 0 := by
      intro s hs
      refine neg_nonneg.mp ?_
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg (by linarith) fun t ht ↦ ?_
      rcases le_total s t with hst | hts
      · have hgs_le : gs s ≤ gs t := hgs_mono hs ht hst
        have hsq_ge : (t - L / 2) ^ 2 ≤ (s - L / 2) ^ 2 := by nlinarith [hs.2, ht.2]
        nlinarith
      · have hgs_ge : gs t ≤ gs s := hgs_mono ht hs hts
        have hsq_le : (s - L / 2) ^ 2 ≤ (t - L / 2) ^ 2 := by nlinarith [hs.2, ht.2]
        nlinarith
    have hinner : ∀ s,
        ∫ t in (0 : ℝ)..(L / 2), ((s - L / 2) ^ 2 - (t - L / 2) ^ 2) * (gs s - gs t) =
          (L / 2) * ((s - L / 2) ^ 2 * gs s) -
            (s - L / 2) ^ 2 * (∫ t in (0 : ℝ)..(L / 2), gs t) -
            (∫ t in (0 : ℝ)..(L / 2), (t - L / 2) ^ 2) * gs s +
            ∫ t in (0 : ℝ)..(L / 2), (t - L / 2) ^ 2 * gs t := by
      intro s
      have hpw : ∀ t, ((s - L / 2) ^ 2 - (t - L / 2) ^ 2) * (gs s - gs t) =
          ((s - L / 2) ^ 2 * gs s - (s - L / 2) ^ 2 * gs t) -
            ((t - L / 2) ^ 2 * gs s - (t - L / 2) ^ 2 * gs t) := fun t ↦ by ring
      simp_rw [hpw]
      have hsq_i : IntervalIntegrable (fun t ↦ (t - L / 2) ^ 2) volume 0 (L / 2) :=
        ((continuous_id.sub continuous_const).pow 2).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub
          (intervalIntegrable_const.sub (hint_gs_half.const_mul _))
          ((hsq_i.mul_const _).sub hint_sq_half),
        intervalIntegral.integral_sub intervalIntegrable_const
          (hint_gs_half.const_mul _),
        intervalIntegral.integral_sub (hsq_i.mul_const _) hint_sq_half,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_mul_const]
      simp only [sub_zero, smul_eq_mul]
      ring
    have houter : ∫ s in (0 : ℝ)..(L / 2),
        ∫ t in (0 : ℝ)..(L / 2), ((s - L / 2) ^ 2 - (t - L / 2) ^ 2) * (gs s - gs t) ≤ 0 := by
      refine neg_nonneg.mp ?_
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_nonneg (by linarith) fun s hs ↦ neg_nonneg.mpr (hnonpos s hs)
    simp_rw [hinner] at houter
    have hsq_i : IntervalIntegrable (fun s ↦ (s - L / 2) ^ 2) volume 0 (L / 2) :=
      ((continuous_id.sub continuous_const).pow 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_add
        (((hint_sq_half.const_mul _).sub (hsq_i.mul_const _)).sub (hint_gs_half.const_mul _))
        intervalIntegrable_const,
      intervalIntegral.integral_sub ((hint_sq_half.const_mul _).sub (hsq_i.mul_const _))
        (hint_gs_half.const_mul _),
      intervalIntegral.integral_sub (hint_sq_half.const_mul _) (hsq_i.mul_const _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at houter
    simp only [sub_zero, smul_eq_mul] at houter
    linarith
  have hsq_val : ∫ s in (0 : ℝ)..(L / 2), (s - L / 2) ^ 2 = L ^ 3 / 24 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ (s - L / 2) ^ 3 / 3) (f' := fun s ↦ (s - L / 2) ^ 2) (a := (0 : ℝ)) (b := L / 2)
      (fun s _ ↦ by
        have h1 : HasDerivAt (fun t ↦ t - L / 2) 1 s := (hasDerivAt_id s).sub_const (L / 2)
        have h2 := (h1.pow 3).div_const 3
        convert h2 using 1; ring)
      (((continuous_id.sub continuous_const).pow 2).intervalIntegrable _ _)
    rw [hftc]; ring
  rw [hsq_val] at hcheb
  nlinarith

/-- **Lemma B2 (Logarithmic-geometric mean inequality)**:
For `u, v > 0`, `∫_0^1 ((1 - λ) u + λ v)⁻¹ dλ ≤ (√(u * v))⁻¹`. -/
private lemma integral_inv_affine_le_inv_sqrt_mul {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∫ t in (0 : ℝ)..1, ((1 - t) * u + t * v)⁻¹ ≤ (Real.sqrt (u * v))⁻¹ := by
  by_cases huv : u = v
  · subst huv
    have hpw : ∀ t : ℝ, ((1 - t) * u + t * u)⁻¹ = u⁻¹ := fun t ↦ by congr 1; ring
    simp_rw [hpw]
    rw [intervalIntegral.integral_const, sub_zero, one_smul, Real.sqrt_mul_self hu.le]
  · have hval : ∫ t in (0 : ℝ)..1, ((1 - t) * u + t * v)⁻¹ = Real.log (v / u) / (v - u) := by
      have hpos : ∀ t ∈ uIcc (0 : ℝ) 1, 0 < (1 - t) * u + t * v := by
        intro t ht
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        rcases ht.1.eq_or_lt with rfl | ht0
        · linarith
        · have : 0 ≤ (1 - t) * u := mul_nonneg (sub_nonneg.mpr ht.2) hu.le
          have : 0 < t * v := mul_pos ht0 hv
          linarith
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ Real.log ((1 - t) * u + t * v) / (v - u))
        (f' := fun t ↦ ((1 - t) * u + t * v)⁻¹) (a := (0 : ℝ)) (b := 1)
        (fun t ht ↦ by
          have hlin : HasDerivAt (fun x ↦ (1 - x) * u + x * v) (v - u) t := by
            have h1 : HasDerivAt (fun x : ℝ ↦ (1 - x) * u) (-u) t := by
              have := ((hasDerivAt_id' t).const_sub (1 : ℝ)).mul_const u
              convert this using 1
              ring
            have h2 : HasDerivAt (fun x : ℝ ↦ x * v) v t := by
              simpa using (hasDerivAt_id' t).mul_const v
            convert h1.add h2 using 1; ring
          have hlog := (hlin.log (hpos t ht).ne').div_const (v - u)
          convert hlog using 1
          have hvune : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
          field_simp [hvune])
        ((ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ (hpos t ht).ne').intervalIntegrable)
      rw [hftc]
      simp only [sub_self, zero_mul, zero_add, one_mul, sub_zero, add_zero]
      rw [← sub_div, ← Real.log_div hv.ne' hu.ne']
    rw [hval]
    -- Show `log(v / u) / (v - u) ≤ (√(u * v))⁻¹` via `2 log r ≤ r - r⁻¹` for `r ≥ 1`.
    have hkey : ∀ r : ℝ, 1 ≤ r → 2 * Real.log r ≤ r - r⁻¹ := by
      intro r hr
      let φ : ℝ → ℝ := fun x ↦ x - x⁻¹ - 2 * Real.log x
      have hmono : MonotoneOn φ (Ici 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
        · exact (continuousOn_id.sub (continuousOn_inv₀.mono fun x hx ↦ by
            have : (1 : ℝ) ≤ x := hx
            exact Set.mem_compl_singleton_iff.mpr (by linarith))).sub
            (continuousOn_const.mul (Real.continuousOn_log.mono fun x hx ↦ by
              have : (1 : ℝ) ≤ x := hx
              exact Set.mem_compl_singleton_iff.mpr (by linarith)))
        · intro x hx
          have hx0 : 0 < x := by
            have : (1 : ℝ) < x := by simpa [interior_Ici] using hx
            linarith
          have hd1 : HasDerivAt φ (1 + x⁻¹ ^ 2 - 2 * x⁻¹) x := by
            have h1 : HasDerivAt (fun t : ℝ ↦ t - t⁻¹) (1 - -(x ^ 2)⁻¹) x :=
              (hasDerivAt_id' x).sub (hasDerivAt_inv hx0.ne')
            have h2 := (Real.hasDerivAt_log hx0.ne').const_mul 2
            convert h1.sub h2 using 1
            ring
          exact hd1.differentiableAt.differentiableWithinAt
        · intro x hx
          have hx0 : 0 < x := by
            have : (1 : ℝ) < x := by simpa [interior_Ici] using hx
            linarith
          have hd1 : HasDerivAt φ (1 + x⁻¹ ^ 2 - 2 * x⁻¹) x := by
            have h1 : HasDerivAt (fun t : ℝ ↦ t - t⁻¹) (1 - -(x ^ 2)⁻¹) x :=
              (hasDerivAt_id' x).sub (hasDerivAt_inv hx0.ne')
            have h2 := (Real.hasDerivAt_log hx0.ne').const_mul 2
            convert h1.sub h2 using 1
            ring
          rw [hd1.deriv]
          have : 1 + x⁻¹ ^ 2 - 2 * x⁻¹ = (1 - x⁻¹) ^ 2 := by ring
          rw [this]; exact sq_nonneg _
      have h0 := hmono (le_refl (1 : ℝ)) hr hr
      simp only [φ, inv_one, sub_self, Real.log_one, mul_zero] at h0
      linarith
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · let r : ℝ := Real.sqrt (v / u)
      have hr : 1 ≤ r := Real.one_le_sqrt.mpr ((one_le_div hu).mpr hlt.le)
      have hlog : Real.log (v / u) = 2 * Real.log r := by
        dsimp only [r]
        rw [Real.log_sqrt (by positivity)]; ring
      have hdiff : (v - u) / Real.sqrt (u * v) = r - r⁻¹ := by
        dsimp only [r]
        rw [Real.sqrt_div hv.le, Real.sqrt_mul hu.le, inv_div]
        have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
        have hsv : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
        field_simp [hsu, hsv]
        rw [Real.sq_sqrt hv.le, Real.sq_sqrt hu.le]
      rw [div_le_iff₀ (sub_pos.mpr hlt), ← div_eq_inv_mul, hlog, hdiff]
      exact hkey r hr
    · let r : ℝ := Real.sqrt (u / v)
      have hr : 1 ≤ r := Real.one_le_sqrt.mpr ((one_le_div hv).mpr hgt.le)
      have hlog : Real.log (u / v) = 2 * Real.log r := by
        dsimp only [r]
        rw [Real.log_sqrt (by positivity)]; ring
      have hdiff : (u - v) / Real.sqrt (u * v) = r - r⁻¹ := by
        dsimp only [r]
        rw [Real.sqrt_div hu.le, Real.sqrt_mul hu.le, inv_div]
        have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
        have hsv : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
        field_simp [hsu, hsv]
        rw [Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]
      have hrew : Real.log (v / u) / (v - u) = Real.log (u / v) / (u - v) := by
        rw [show v / u = (u / v)⁻¹ by rw [inv_div], Real.log_inv,
          show v - u = -(u - v) by ring, neg_div_neg_eq]
      rw [hrew, div_le_iff₀ (sub_pos.mpr hgt), ← div_eq_inv_mul, hlog, hdiff]
      exact hkey r hr

/-- Elementary 1D Cauchy–Schwarz for continuous functions on `[a, b]`. -/
private lemma sq_integral_mul_le_mul_integral_sq {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ x in a..b, f x ^ 2) +
      2 * t * (∫ x in a..b, f x * g x) + (∫ x in a..b, g x ^ 2) := by
    intro t
    have hnn : 0 ≤ ∫ x in a..b, (t * f x + g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg _
    have hexp : ∀ x, (t * f x + g x) ^ 2 =
        t ^ 2 * f x ^ 2 + 2 * t * (f x * g x) + g x ^ 2 := fun x ↦ by ring
    simp_rw [hexp] at hnn
    have hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b :=
      (hf.pow 2).intervalIntegrable_of_Icc hab
    have hfg : IntervalIntegrable (fun x ↦ f x * g x) volume a b :=
      (hf.mul hg).intervalIntegrable_of_Icc hab
    have hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b :=
      (hg.pow 2).intervalIntegrable_of_Icc hab
    rw [intervalIntegral.integral_add ((hf2.const_mul _).add (hfg.const_mul _)) hg2,
      intervalIntegral.integral_add (hf2.const_mul _) (hfg.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  have hA : 0 ≤ ∫ x in a..b, f x ^ 2 := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  rcases hA.eq_or_lt with hA0 | hApos
  · by_contra hlt
    push Not at hlt
    rw [← hA0, zero_mul] at hlt
    have hne : ∫ x in a..b, f x * g x ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num)] at hlt
      linarith
    have hq2 := hquad (-((∫ x in a..b, g x ^ 2) + 1) / (2 * ∫ x in a..b, f x * g x))
    rw [← hA0, mul_zero, zero_add] at hq2
    have hsimp2 : 2 * (-((∫ x in a..b, g x ^ 2) + 1) / (2 * ∫ x in a..b, f x * g x)) *
        (∫ x in a..b, f x * g x) = -((∫ x in a..b, g x ^ 2) + 1) := by
      field_simp [hne]
    rw [hsimp2] at hq2
    linarith
  · have hq := hquad (-(∫ x in a..b, f x * g x) / (∫ x in a..b, f x ^ 2))
    have hmul : 0 ≤ (∫ x in a..b, f x ^ 2) *
        ((-(∫ x in a..b, f x * g x) / (∫ x in a..b, f x ^ 2)) ^ 2 * (∫ x in a..b, f x ^ 2) +
          2 * (-(∫ x in a..b, f x * g x) / (∫ x in a..b, f x ^ 2)) * (∫ x in a..b, f x * g x) +
          (∫ x in a..b, g x ^ 2)) :=
      mul_nonneg hApos.le hq
    have halg : (∫ x in a..b, f x ^ 2) *
        ((-(∫ x in a..b, f x * g x) / (∫ x in a..b, f x ^ 2)) ^ 2 * (∫ x in a..b, f x ^ 2) +
          2 * (-(∫ x in a..b, f x * g x) / (∫ x in a..b, f x ^ 2)) * (∫ x in a..b, f x * g x) +
          (∫ x in a..b, g x ^ 2)) =
        (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) - (∫ x in a..b, f x * g x) ^ 2 := by
      field_simp [hApos.ne']
      ring
    linarith

/-- **Lemma B3 (Local Panter–Dite inequality for strictly positive `C¹` log-concave densities)**:
For `a < b` and `p` continuous, strictly positive, differentiable on `(a, b)` with antitone
log-derivative `p' / p`, the mean `μ = (∫_a^b x p(x) dx) / (∫_a^b p(x) dx) ∈ [a, b]` satisfies
`∫_a^b (x - μ)^2 p(x) dx ≤ (1/12) * (∫_a^b p(x)^{1/3} dx)^3`. -/
theorem local_logConcave_variance_le_cube_third {a b : ℝ} (hab : a < b)
    {p p' : ℝ → ℝ} (hp_cont : ContinuousOn p (Icc a b))
    (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hp_deriv : ∀ x ∈ Ioo a b, HasDerivAt p (p' x) x)
    (hlog_anti : AntitoneOn (fun x ↦ p' x / p x) (Ioo a b)) :
    let Z := ∫ x in a..b, p x
    let μ := (∫ x in a..b, x * p x) / Z
    μ ∈ Icc a b ∧
      ∫ x in a..b, (x - μ) ^ 2 * p x ≤ (1 / 12 : ℝ) * (∫ x in a..b, p x ^ (1 / 3 : ℝ)) ^ 3 := by
  have hp13_cont : ContinuousOn (fun x ↦ p x ^ (1 / 3 : ℝ)) (Icc a b) :=
    hp_cont.rpow_const fun x hx ↦ Or.inl (hp_pos x hx).ne'
  have hp13_pos : ∀ x ∈ Icc a b, 0 < p x ^ (1 / 3 : ℝ) := fun x hx ↦
    Real.rpow_pos_of_pos (hp_pos x hx) _
  -- Companding coordinate `s(x) = ∫_a^x p(t)^{1/3} dt`.
  let s : ℝ → ℝ := fun x ↦ ∫ t in a..x, p t ^ (1 / 3 : ℝ)
  let L : ℝ := s b
  have hs_deriv : ∀ x ∈ Ioo a b, HasDerivAt s (p x ^ (1 / 3 : ℝ)) x := by
    intro x hx
    have hcont_at : ContinuousAt (fun t ↦ p t ^ (1 / 3 : ℝ)) x :=
      hp13_cont.continuousAt (Icc_mem_nhds hx.1 hx.2)
    have hint_s : ∀ y ∈ Ioo a b, IntervalIntegrable (fun t ↦ p t ^ (1 / 3 : ℝ)) volume a y :=
      fun y hy ↦ (hp13_cont.mono (Icc_subset_Icc_right hy.2.le)).intervalIntegrable_of_Icc hy.1.le
    exact intervalIntegral.integral_hasDerivAt_right (hint_s x hx)
      ((hp13_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      hcont_at
  have hs_cont : ContinuousOn s (Icc a b) := by
    intro x hx
    have hint_ab : IntegrableOn (fun t ↦ p t ^ (1 / 3 : ℝ)) (uIcc a b) volume := by
      rw [uIcc_of_le hab.le]
      exact hp13_cont.integrableOn_Icc
    have h1 := intervalIntegral.continuousOn_primitive_interval hint_ab
    rw [uIcc_of_le hab.le] at h1
    exact h1 x hx
  have hs_strict : StrictMonoOn s (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hs_cont fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hs_deriv x hx).deriv]
    exact hp13_pos x ⟨hx.1.le, hx.2.le⟩
  have hs_a : s a = 0 := intervalIntegral.integral_same
  have hL_pos : 0 < L := by
    dsimp only [L]
    rw [← hs_a]
    exact hs_strict (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  have hs_maps : MapsTo s (Icc a b) (Icc 0 L) := fun x hx ↦ by
    refine ⟨?_, ?_⟩
    · rw [← hs_a]; exact hs_strict.monotoneOn (left_mem_Icc.mpr hab.le) hx hx.1
    · exact hs_strict.monotoneOn hx (right_mem_Icc.mpr hab.le) hx.2
  have hs_surj : SurjOn s (Icc a b) (Icc 0 L) := by
    intro u hu
    have h := intermediate_value_Icc hab.le hs_cont
    rw [hs_a] at h
    exact h hu
  -- Homeomorphism `Icc a b ≃ₜ Icc 0 L` induced by `s`.
  let e : Icc a b ≃ Icc 0 L :=
    Equiv.ofBijective (fun x : Icc a b ↦ ⟨s x.1, hs_maps x.2⟩)
      ⟨fun x y hxy ↦ Subtype.ext (hs_strict.injOn x.2 y.2 (congrArg Subtype.val hxy)),
       fun u ↦ by
         obtain ⟨x, hx, hxu⟩ := hs_surj u.2
         exact ⟨⟨x, hx⟩, Subtype.ext hxu⟩⟩
  have he_cont : Continuous e :=
    (hs_cont.comp_continuous continuous_subtype_val fun x ↦ x.2).subtype_mk _
  let hHomeo : Icc a b ≃ₜ Icc 0 L := he_cont.homeoOfEquivCompactToT2 (f := e)
  let xInv : ℝ → ℝ := fun u ↦ if hu : u ∈ Icc 0 L then (hHomeo.symm ⟨u, hu⟩).1 else a
  have hxInv_mem : ∀ u ∈ Icc 0 L, xInv u ∈ Icc a b := fun u hu ↦ by
    dsimp only [xInv]; simp only [hu, ↓reduceDIte]; exact (hHomeo.symm ⟨u, hu⟩).2
  have hs_xInv : ∀ u ∈ Icc 0 L, s (xInv u) = u := fun u hu ↦ by
    dsimp only [xInv]; simp only [hu, ↓reduceDIte]
    have h := hHomeo.apply_symm_apply ⟨u, hu⟩
    exact congrArg Subtype.val h
  have hxInv_s : ∀ x ∈ Icc a b, xInv (s x) = x := fun x hx ↦ by
    have hsx := hs_maps hx
    dsimp only [xInv]; simp only [hsx, ↓reduceDIte]
    have h := hHomeo.symm_apply_apply ⟨x, hx⟩
    exact congrArg Subtype.val h
  have hxInv_cont : ContinuousOn xInv (Icc 0 L) := by
    have h1 : Continuous (fun u : Icc 0 L ↦ (hHomeo.symm u).1) :=
      continuous_subtype_val.comp hHomeo.symm.continuous
    rw [continuousOn_iff_continuous_domRestrict]
    refine h1.congr fun u ↦ ?_
    dsimp only [Set.domRestrict, xInv]
    simp only [u.2, ↓reduceDIte]
  have hxInv_strict : StrictMonoOn xInv (Icc 0 L) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    by_contra hge
    push Not at hge
    have hs_le : s (xInv u₂) ≤ s (xInv u₁) :=
      hs_strict.monotoneOn (hxInv_mem u₂ hu₂) (hxInv_mem u₁ hu₁) hge
    rw [hs_xInv u₂ hu₂, hs_xInv u₁ hu₁] at hs_le
    linarith
  have hxInv_Ioo : ∀ u ∈ Ioo 0 L, xInv u ∈ Ioo a b := by
    intro u hu
    have h0 : xInv 0 = a := by rw [← hs_a, hxInv_s a (left_mem_Icc.mpr hab.le)]
    have hL' : xInv L = b := hxInv_s b (right_mem_Icc.mpr hab.le)
    refine ⟨?_, ?_⟩
    · rw [← h0]; exact hxInv_strict (left_mem_Icc.mpr hL_pos.le) ⟨hu.1.le, hu.2.le⟩ hu.1
    · rw [← hL']; exact hxInv_strict ⟨hu.1.le, hu.2.le⟩ (right_mem_Icc.mpr hL_pos.le) hu.2
  have hxInv_deriv : ∀ u ∈ Ioo 0 L, HasDerivAt xInv (p (xInv u) ^ (1 / 3 : ℝ))⁻¹ u := by
    intro u hu
    have hmem_x := hxInv_Ioo u hu
    have hcont_at : ContinuousAt xInv u := hxInv_cont.continuousAt (Icc_mem_nhds hu.1 hu.2)
    have hs_at : HasDerivAt s (p (xInv u) ^ (1 / 3 : ℝ)) (xInv u) := hs_deriv (xInv u) hmem_x
    have hne : p (xInv u) ^ (1 / 3 : ℝ) ≠ 0 := (hp13_pos _ ⟨hmem_x.1.le, hmem_x.2.le⟩).ne'
    have hinv_loc : ∀ᶠ v in 𝓝 u, s (xInv v) = v := by
      filter_upwards [Icc_mem_nhds hu.1 hu.2] with v hv
      exact hs_xInv v hv
    exact hs_at.of_local_left_inverse hcont_at hne hinv_loc
  -- `g(u) = p(xInv u)^{1/3}` on `[0, L]`; its derivative is `(1/3)(p'/p)(xInv u)`, antitone!
  let g : ℝ → ℝ := fun u ↦ p (xInv u) ^ (1 / 3 : ℝ)
  have hg_cont : ContinuousOn g (Icc 0 L) := hp13_cont.comp hxInv_cont hxInv_mem
  have hg_pos : ∀ u ∈ Icc 0 L, 0 < g u := fun u hu ↦ hp13_pos (xInv u) (hxInv_mem u hu)
  have hg_deriv : ∀ u ∈ Ioo 0 L, HasDerivAt g ((1 / 3 : ℝ) * (p' (xInv u) / p (xInv u))) u := by
    intro u hu
    have hmem_x := hxInv_Ioo u hu
    have hp_x : 0 < p (xInv u) := hp_pos _ ⟨hmem_x.1.le, hmem_x.2.le⟩
    have hpx : HasDerivAt (fun v ↦ p (xInv v)) (p' (xInv u) * (p (xInv u) ^ (1 / 3 : ℝ))⁻¹) u :=
      (hp_deriv (xInv u) hmem_x).comp u (hxInv_deriv u hu)
    have hrpow := hpx.rpow_const (p := (1 / 3 : ℝ)) (Or.inl hp_x.ne')
    convert hrpow using 1
    have hexp : (1 / 3 : ℝ) - 1 = -(2 / 3 : ℝ) := by norm_num
    have hmul_pow :
        p (xInv u) ^ (-(2 / 3 : ℝ)) * (p (xInv u) ^ (1 / 3 : ℝ))⁻¹ = (p (xInv u))⁻¹ := by
      rw [← Real.rpow_neg hp_x.le, ← Real.rpow_add hp_x]
      have : -(2 / 3 : ℝ) + -(1 / 3 : ℝ) = -1 := by norm_num
      rw [this, Real.rpow_neg_one]
    rw [hexp]
    calc
      (1 / 3 : ℝ) * (p' (xInv u) / p (xInv u))
        = (1 / 3 : ℝ) * (p (xInv u))⁻¹ * p' (xInv u) := by ring
      _ = (1 / 3 : ℝ) * (p (xInv u) ^ (-(2 / 3 : ℝ)) * (p (xInv u) ^ (1 / 3 : ℝ))⁻¹) *
            p' (xInv u) := by rw [hmul_pow]
      _ = p' (xInv u) * (p (xInv u) ^ (1 / 3 : ℝ))⁻¹ * (1 / 3 : ℝ) *
            p (xInv u) ^ (-(2 / 3 : ℝ)) := by ring
  have hg_conc : ConcaveOn ℝ (Icc 0 L) g := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Icc 0 L) hg_cont ?_ ?_
    · rw [interior_Icc]
      intro u hu
      exact (hg_deriv u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro u₁ hu₁ u₂ hu₂ hle
      rw [(hg_deriv u₁ hu₁).deriv, (hg_deriv u₂ hu₂).deriv]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact hlog_anti (hxInv_Ioo u₁ hu₁) (hxInv_Ioo u₂ hu₂)
        (hxInv_strict.monotoneOn ⟨hu₁.1.le, hu₁.2.le⟩ ⟨hu₂.1.le, hu₂.2.le⟩ hle)
  -- Key pairwise distance inequality: `(x - y)^2 ≤ (s x - s y)^2 / (p x * p y)^{1/3}`.
  have hpair : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      (x - y) ^ 2 * (p x * p y) ≤ (s x - s y) ^ 2 * (p x ^ (2 / 3 : ℝ) * p y ^ (2 / 3 : ℝ)) := by
    have hordered : ∀ u₁ ∈ Icc 0 L, ∀ u₂ ∈ Icc 0 L, u₁ ≤ u₂ →
        xInv u₂ - xInv u₁ ≤ (u₂ - u₁) / Real.sqrt (g u₁ * g u₂) := by
      intro u₁ hu₁ u₂ hu₂ hle
      rcases hle.eq_or_lt with rfl | hlt
      · simp
      · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le
          (hxInv_cont.mono (Icc_subset_Icc hu₁.1 hu₂.2))
          (fun w hw ↦ hxInv_deriv w ⟨lt_of_le_of_lt hu₁.1 hw.1, lt_of_lt_of_le hw.2 hu₂.2⟩)
          ((hg_cont.mono (Icc_subset_Icc hu₁.1 hu₂.2)).inv₀ (fun w hw ↦
            (hg_pos w ⟨hu₁.1.trans hw.1, hw.2.trans hu₂.2⟩).ne') |>.intervalIntegrable_of_Icc
            hlt.le)
        rw [← hftc]
        have hsub : ∫ w in u₁..u₂, (g w)⁻¹ =
            (u₂ - u₁) * ∫ t in (0 : ℝ)..1, (g ((1 - t) * u₁ + t * u₂))⁻¹ := by
          have hlin := intervalIntegral.integral_comp_mul_add (fun w ↦ (g w)⁻¹)
            (a := (0 : ℝ)) (b := 1) (c := u₂ - u₁) (sub_ne_zero.mpr hlt.ne') u₁
          simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hlin
          have hrew : ∀ t : ℝ, (u₂ - u₁) * t + u₁ = (1 - t) * u₁ + t * u₂ := fun t ↦ by ring
          simp_rw [hrew] at hlin
          rw [hlin, mul_inv_cancel_left₀ (sub_ne_zero.mpr hlt.ne')]
        rw [hsub, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hlt.le)
        have hpos_aff : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (1 - t) * g u₁ + t * g u₂ := by
          intro t ht
          rcases ht.1.eq_or_lt with rfl | ht0
          · linarith [hg_pos u₁ hu₁]
          · have : 0 ≤ (1 - t) * g u₁ := mul_nonneg (sub_nonneg.mpr ht.2) (hg_pos u₁ hu₁).le
            have : 0 < t * g u₂ := mul_pos ht0 (hg_pos u₂ hu₂)
            linarith
        have hmono_int :
            ∫ t in (0 : ℝ)..1, (g ((1 - t) * u₁ + t * u₂))⁻¹ ≤
              ∫ t in (0 : ℝ)..1, ((1 - t) * g u₁ + t * g u₂)⁻¹ := by
          refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun t ht ↦ ?_
          · have hmap : MapsTo (fun t : ℝ ↦ (1 - t) * u₁ + t * u₂) (Icc 0 1) (Icc 0 L) := by
              intro t ht
              exact ⟨by nlinarith [ht.1, ht.2, hu₁.1, hu₂.1],
                by nlinarith [ht.1, ht.2, hu₁.2, hu₂.2]⟩
            exact ((hg_cont.comp (by fun_prop) hmap).inv₀ fun t ht ↦
              (hg_pos _ (hmap ht)).ne').intervalIntegrable_of_Icc (by norm_num)
          · exact (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦
              (hpos_aff t ht).ne').intervalIntegrable_of_Icc (by norm_num)
          · have hge := hg_conc.2 hu₁ hu₂ (sub_nonneg.mpr ht.2) ht.1 (by ring)
            simp only [smul_eq_mul] at hge
            exact inv_anti₀ (hpos_aff t ht) hge
        exact hmono_int.trans
          (integral_inv_affine_le_inv_sqrt_mul (hg_pos u₁ hu₁) (hg_pos u₂ hu₂))
    intro x hx y hy
    have hsx := hs_maps hx
    have hsy := hs_maps hy
    have hgx : g (s x) = p x ^ (1 / 3 : ℝ) := by dsimp only [g]; rw [hxInv_s x hx]
    have hgy : g (s y) = p y ^ (1 / 3 : ℝ) := by dsimp only [g]; rw [hxInv_s y hy]
    have habs_le : |x - y| ≤ |s x - s y| / Real.sqrt (g (s x) * g (s y)) := by
      rcases le_total (s y) (s x) with hle | hle
      · have hxy : y ≤ x := by
          by_contra hlt; push Not at hlt
          exact (hs_strict hx hy hlt).not_ge hle
        rw [abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (sub_nonneg.mpr hle)]
        have h := hordered (s y) hsy (s x) hsx hle
        rw [hxInv_s x hx, hxInv_s y hy, mul_comm (g (s y))] at h
        exact h
      · have hxy : x ≤ y := by
          by_contra hlt; push Not at hlt
          exact (hs_strict hy hx hlt).not_ge hle
        rw [abs_sub_comm x y, abs_sub_comm (s x) (s y),
          abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (sub_nonneg.mpr hle)]
        have h := hordered (s x) hsx (s y) hsy hle
        rw [hxInv_s x hx, hxInv_s y hy] at h
        exact h
    have hsq_le : (x - y) ^ 2 ≤ (s x - s y) ^ 2 / (g (s x) * g (s y)) := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      rw [sq_abs, div_pow, sq_abs, Real.sq_sqrt (mul_pos (hg_pos _ hsx) (hg_pos _ hsy)).le] at h1
      exact h1
    have hpx := hp_pos x hx
    have hpy := hp_pos y hy
    have hmul := mul_le_mul_of_nonneg_right hsq_le (mul_pos hpx hpy).le
    refine hmul.trans_eq ?_
    rw [hgx, hgy]
    have hdiv : ∀ r : ℝ, 0 < r → r / r ^ (1 / 3 : ℝ) = r ^ (2 / 3 : ℝ) := fun r hr ↦ by
      rw [div_eq_mul_inv, ← Real.rpow_neg hr.le, ← Real.rpow_one_add' hr.le (by norm_num)]
      norm_num
    calc
      (s x - s y) ^ 2 / (p x ^ (1 / 3 : ℝ) * p y ^ (1 / 3 : ℝ)) * (p x * p y)
        = (s x - s y) ^ 2 * ((p x / p x ^ (1 / 3 : ℝ)) * (p y / p y ^ (1 / 3 : ℝ))) := by ring
      _ = (s x - s y) ^ 2 * (p x ^ (2 / 3 : ℝ) * p y ^ (2 / 3 : ℝ)) := by
          rw [hdiv (p x) hpx, hdiv (p y) hpy]
  -- Evaluate the variance via the double integral identity and 1D substitution `u = s x`.
  dsimp only
  set Z : ℝ := ∫ x in a..b, p x
  set μ : ℝ := (∫ x in a..b, x * p x) / Z
  have hZ_pos : 0 < Z := intervalIntegral.integral_pos hab hp_cont
    (fun x hx ↦ (hp_pos x (Ioc_subset_Icc_self hx)).le)
    ⟨a, left_mem_Icc.mpr hab.le, hp_pos a (left_mem_Icc.mpr hab.le)⟩
  have hμ_mem : μ ∈ Icc a b := by
    constructor
    · rw [le_div_iff₀ hZ_pos]
      have h1 : a * Z = ∫ x in a..b, a * p x := (intervalIntegral.integral_const_mul a _).symm
      rw [h1]
      exact intervalIntegral.integral_mono_on hab.le
        ((continuousOn_const.mul hp_cont).intervalIntegrable_of_Icc hab.le)
        ((continuousOn_id.mul hp_cont).intervalIntegrable_of_Icc hab.le)
        fun x hx ↦ mul_le_mul_of_nonneg_right hx.1 (hp_pos x hx).le
    · rw [div_le_iff₀ hZ_pos]
      have h1 : b * Z = ∫ x in a..b, b * p x := (intervalIntegral.integral_const_mul b _).symm
      rw [h1]
      exact intervalIntegral.integral_mono_on hab.le
        ((continuousOn_id.mul hp_cont).intervalIntegrable_of_Icc hab.le)
        ((continuousOn_const.mul hp_cont).intervalIntegrable_of_Icc hab.le)
        fun x hx ↦ mul_le_mul_of_nonneg_right hx.2 (hp_pos x hx).le
  refine ⟨hμ_mem, ?_⟩
  -- Integrability of all 1D integrands on `[a, b]`.
  have hp23_cont : ContinuousOn (fun x ↦ p x ^ (2 / 3 : ℝ)) (Icc a b) :=
    hp_cont.rpow_const fun x hx ↦ Or.inl (hp_pos x hx).ne'
  have hint_p : IntervalIntegrable p volume a b := hp_cont.intervalIntegrable_of_Icc hab.le
  have hint_xp : IntervalIntegrable (fun x ↦ x * p x) volume a b :=
    (continuousOn_id.mul hp_cont).intervalIntegrable_of_Icc hab.le
  have hint_x2p : IntervalIntegrable (fun x ↦ x ^ 2 * p x) volume a b :=
    ((continuousOn_id.pow 2).mul hp_cont).intervalIntegrable_of_Icc hab.le
  have hint_p23 : IntervalIntegrable (fun x ↦ p x ^ (2 / 3 : ℝ)) volume a b :=
    hp23_cont.intervalIntegrable_of_Icc hab.le
  have hint_sp23 : IntervalIntegrable (fun x ↦ (s x - L / 2) * p x ^ (2 / 3 : ℝ)) volume a b :=
    ((hs_cont.sub continuousOn_const).mul hp23_cont).intervalIntegrable_of_Icc hab.le
  have hint_s2p23 :
      IntervalIntegrable (fun x ↦ (s x - L / 2) ^ 2 * p x ^ (2 / 3 : ℝ)) volume a b :=
    (((hs_cont.sub continuousOn_const).pow 2).mul hp23_cont).intervalIntegrable_of_Icc hab.le
  -- Integrate `hpair` over `y ∈ [a, b]` then `x ∈ [a, b]`.
  have hdouble :
      2 * Z * (∫ x in a..b, (x - μ) ^ 2 * p x) ≤
        2 * (∫ x in a..b, p x ^ (2 / 3 : ℝ)) *
          (∫ x in a..b, (s x - L / 2) ^ 2 * p x ^ (2 / 3 : ℝ)) := by
    have hinner_le : ∀ x ∈ Icc a b,
        ∫ y in a..b, (x - y) ^ 2 * (p x * p y) ≤
          ∫ y in a..b, (s x - s y) ^ 2 * (p x ^ (2 / 3 : ℝ) * p y ^ (2 / 3 : ℝ)) := by
      intro x hx
      refine intervalIntegral.integral_mono_on hab.le ?_ ?_ fun y hy ↦ hpair x hx y hy
      · exact (((continuousOn_const.sub continuousOn_id).pow 2).mul
          (continuousOn_const.mul hp_cont)).intervalIntegrable_of_Icc hab.le
      · exact (((continuousOn_const.sub hs_cont).pow 2).mul
          (continuousOn_const.mul hp23_cont)).intervalIntegrable_of_Icc hab.le
    have hinner_lhs : ∀ x,
        ∫ y in a..b, (x - y) ^ 2 * (p x * p y) =
          (x ^ 2 * p x) * Z - 2 * (x * p x) * (∫ y in a..b, y * p y) +
            p x * (∫ y in a..b, y ^ 2 * p y) := by
      intro x
      have hpw : ∀ y, (x - y) ^ 2 * (p x * p y) =
          (x ^ 2 * p x) * p y - (2 * (x * p x)) * (y * p y) + p x * (y ^ 2 * p y) := fun y ↦ by
        ring
      simp_rw [hpw]
      rw [intervalIntegral.integral_add ((hint_p.const_mul _).sub (hint_xp.const_mul _))
          (hint_x2p.const_mul _),
        intervalIntegral.integral_sub (hint_p.const_mul _) (hint_xp.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    have hinner_rhs : ∀ x,
        ∫ y in a..b, (s x - s y) ^ 2 * (p x ^ (2 / 3 : ℝ) * p y ^ (2 / 3 : ℝ)) =
          ((s x - L / 2) ^ 2 * p x ^ (2 / 3 : ℝ)) * (∫ y in a..b, p y ^ (2 / 3 : ℝ)) -
            2 * ((s x - L / 2) * p x ^ (2 / 3 : ℝ)) *
              (∫ y in a..b, (s y - L / 2) * p y ^ (2 / 3 : ℝ)) +
            p x ^ (2 / 3 : ℝ) * (∫ y in a..b, (s y - L / 2) ^ 2 * p y ^ (2 / 3 : ℝ)) := by
      intro x
      have hpw : ∀ y, (s x - s y) ^ 2 * (p x ^ (2 / 3 : ℝ) * p y ^ (2 / 3 : ℝ)) =
          ((s x - L / 2) ^ 2 * p x ^ (2 / 3 : ℝ)) * p y ^ (2 / 3 : ℝ) -
            (2 * ((s x - L / 2) * p x ^ (2 / 3 : ℝ))) * ((s y - L / 2) * p y ^ (2 / 3 : ℝ)) +
            p x ^ (2 / 3 : ℝ) * ((s y - L / 2) ^ 2 * p y ^ (2 / 3 : ℝ)) := fun y ↦ by ring
      simp_rw [hpw]
      rw [intervalIntegral.integral_add ((hint_p23.const_mul _).sub (hint_sp23.const_mul _))
          (hint_s2p23.const_mul _),
        intervalIntegral.integral_sub (hint_p23.const_mul _) (hint_sp23.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    have houter := intervalIntegral.integral_mono_on hab.le
      (by
        simp_rw [hinner_lhs]
        exact ((hint_x2p.mul_const _).sub ((hint_xp.const_mul _).mul_const _)).add
          (hint_p.mul_const _))
      (by
        simp_rw [hinner_rhs]
        exact ((hint_s2p23.mul_const _).sub ((hint_sp23.const_mul _).mul_const _)).add
          (hint_p23.mul_const _))
      hinner_le
    simp_rw [hinner_lhs, hinner_rhs] at houter
    rw [intervalIntegral.integral_add
        ((hint_x2p.mul_const _).sub ((hint_xp.const_mul _).mul_const _)) (hint_p.mul_const _),
      intervalIntegral.integral_sub (hint_x2p.mul_const _) ((hint_xp.const_mul _).mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_add
        ((hint_s2p23.mul_const _).sub ((hint_sp23.const_mul _).mul_const _))
        (hint_p23.mul_const _),
      intervalIntegral.integral_sub (hint_s2p23.mul_const _)
        ((hint_sp23.const_mul _).mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const] at houter
    have hvar_eq : 2 * Z * (∫ x in a..b, (x - μ) ^ 2 * p x) =
        2 * Z * (∫ x in a..b, x ^ 2 * p x) - 2 * (∫ x in a..b, x * p x) ^ 2 := by
      have hexp : ∀ x, (x - μ) ^ 2 * p x =
          x ^ 2 * p x - (2 * μ) * (x * p x) + μ ^ 2 * p x := fun x ↦ by ring
      simp_rw [hexp]
      rw [intervalIntegral.integral_add (hint_x2p.sub (hint_xp.const_mul _)) (hint_p.const_mul _),
        intervalIntegral.integral_sub hint_x2p (hint_xp.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      dsimp only [μ]
      field_simp [hZ_pos.ne']
      ring
    nlinarith [hvar_eq, houter, sq_nonneg (∫ x in a..b, (s x - L / 2) * p x ^ (2 / 3 : ℝ))]
  -- 1D change of variables `u = s x` (`s' x = p x^{1/3}`)!
  have hcov1 : ∫ x in a..b, p x ^ (2 / 3 : ℝ) = ∫ u in (0 : ℝ)..L, g u := by
    have h1 := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
      (f := s) (f' := fun x ↦ p x ^ (1 / 3 : ℝ)) (g := g) (a := a) (b := b)
      (by rwa [uIcc_of_le hab.le])
      (fun x hx ↦ hs_deriv x (by rwa [min_eq_left hab.le, max_eq_right hab.le] at hx))
      (fun x hx ↦ by
        rw [min_eq_left hab.le, max_eq_right hab.le] at hx
        exact (hp13_pos x ⟨hx.1.le, hx.2.le⟩).le)
    rw [hs_a] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hab.le] at hx
    dsimp only [Function.comp_apply, smul_eq_mul, g]
    rw [hxInv_s x hx, ← Real.rpow_add (hp_pos x hx)]
    norm_num
  have hcov2 : ∫ x in a..b, (s x - L / 2) ^ 2 * p x ^ (2 / 3 : ℝ) =
      ∫ u in (0 : ℝ)..L, (u - L / 2) ^ 2 * g u := by
    have h1 := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
      (f := s) (f' := fun x ↦ p x ^ (1 / 3 : ℝ))
      (g := fun u ↦ (u - L / 2) ^ 2 * g u) (a := a) (b := b)
      (by rwa [uIcc_of_le hab.le])
      (fun x hx ↦ hs_deriv x (by rwa [min_eq_left hab.le, max_eq_right hab.le] at hx))
      (fun x hx ↦ by
        rw [min_eq_left hab.le, max_eq_right hab.le] at hx
        exact (hp13_pos x ⟨hx.1.le, hx.2.le⟩).le)
    rw [hs_a] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hab.le] at hx
    dsimp only [Function.comp_apply, smul_eq_mul, g]
    rw [hxInv_s x hx]
    calc
      (s x - L / 2) ^ 2 * p x ^ (2 / 3 : ℝ)
        = (s x - L / 2) ^ 2 * (p x ^ (1 / 3 : ℝ) * p x ^ (1 / 3 : ℝ)) := by
            rw [← Real.rpow_add (hp_pos x hx)]; norm_num
      _ = p x ^ (1 / 3 : ℝ) * ((s x - L / 2) ^ 2 * p x ^ (1 / 3 : ℝ)) := by ring
  -- Apply Lemma B1 (`concave_centered_second_moment_le`) + Cauchy–Schwarz `M₀² ≤ L * Z`.
  have hB1 := concave_centered_second_moment_le hL_pos hg_cont hg_conc
  have hCS : (∫ x in a..b, p x ^ (2 / 3 : ℝ)) ^ 2 ≤ L * Z := by
    have hcs := sq_integral_mul_le_mul_integral_sq hab.le
      (f := fun x ↦ p x ^ (1 / 6 : ℝ)) (g := fun x ↦ p x ^ (1 / 2 : ℝ))
      (hp_cont.rpow_const fun x hx ↦ Or.inl (hp_pos x hx).ne')
      (hp_cont.rpow_const fun x hx ↦ Or.inl (hp_pos x hx).ne')
    have hfg : ∫ x in a..b, p x ^ (1 / 6 : ℝ) * p x ^ (1 / 2 : ℝ) =
        ∫ x in a..b, p x ^ (2 / 3 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hab.le] at hx
      rw [← Real.rpow_add (hp_pos x hx)]; norm_num
    have hf2 : ∫ x in a..b, (p x ^ (1 / 6 : ℝ)) ^ 2 = L := by
      dsimp only [L, s]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hab.le] at hx
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hp_pos x hx).le]; norm_num
    have hg2 : ∫ x in a..b, (p x ^ (1 / 2 : ℝ)) ^ 2 = Z := by
      dsimp only [Z]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hab.le] at hx
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hp_pos x hx).le]; norm_num
    rwa [hfg, hf2, hg2] at hcs
  have hM0_nn : 0 ≤ ∫ x in a..b, p x ^ (2 / 3 : ℝ) :=
    intervalIntegral.integral_nonneg hab.le fun x hx ↦
      (Real.rpow_pos_of_pos (hp_pos x hx) _).le
  rw [hcov1, hcov2] at hdouble
  rw [hcov1] at hCS hM0_nn
  have hfin : 2 * Z * (∫ x in a..b, (x - μ) ^ 2 * p x) ≤ 2 * Z * ((1 / 12 : ℝ) * L ^ 3) := by
    calc
      2 * Z * (∫ x in a..b, (x - μ) ^ 2 * p x)
        ≤ 2 * (∫ u in (0 : ℝ)..L, g u) * (∫ u in (0 : ℝ)..L, (u - L / 2) ^ 2 * g u) := hdouble
      _ ≤ 2 * (∫ u in (0 : ℝ)..L, g u) * ((L ^ 2 / 12) * (∫ u in (0 : ℝ)..L, g u)) :=
          mul_le_mul_of_nonneg_left hB1 (by linarith)
      _ = (L ^ 2 / 6) * (∫ u in (0 : ℝ)..L, g u) ^ 2 := by ring
      _ ≤ (L ^ 2 / 6) * (L * Z) := mul_le_mul_of_nonneg_left hCS (by positivity)
      _ = 2 * Z * ((1 / 12 : ℝ) * L ^ 3) := by ring
  nlinarith


end Papers.arxiv_2504_19874
