/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaihui Gan, Renjin Jiang, Fanghua Lin,
   "Improved Berezin-Li-Yau inequality and Kröger inequality and consequences", arXiv:2507.20330
   (v2), https://arxiv.org/abs/2507.20330. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20330.SpectralFourierDensity

import PaperLib.MeasureTheory.Function.RieszRearrangement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.SchwarzRearrangement.Lipschitz

/-!
# Improved Kröger Inequality

Formalization of the Neumann Parseval identities, Eq. (3.1), and Theorem 1.3 (Eq. (1.17)) from
Sections 1 and 3 of Zaihui Gan, Renjin Jiang, and Fanghua Lin, *Improved Berezin-Li-Yau inequality
and Kröger inequality and consequences* (`arXiv:2507.20330v2`). Laptev (Eq. (1.8)), Kröger
(Eq. (1.6)), Theorem 3.1, Corollary 1.4, and Euclidean ball Rellich–Kondrachov compactness are
proved in `NeumannPolya.lean`.

## Main declarations

* `Papers.«arxiv-2507.20330».neumannExtendByZero`: zero-extension of `g \in L^2(\Omega)` to
  `\mathbb{R}^n` for unitary Fourier analysis.
* `Papers.«arxiv-2507.20330».neumann_fourier_l2_parseval`,
  `Papers.«arxiv-2507.20330».neumann_fourier_eigenvalue_parseval`,
  `Papers.«arxiv-2507.20330».neumann_fourier_riesz_lower_bound`: Section 3 Parseval identities and
  Eq. (3.1).
* `Papers.«arxiv-2507.20330».neumannSpectralRootDensity`,
  `Papers.«arxiv-2507.20330».neumannSpectralRootDensity_lipschitzWith`: root spectral sum
  `F_\gamma(\xi)` and its `\sqrt{\gamma} (2\pi)^{-n/2} I(\Omega)^{1/2}` Lipschitz bound.
* `Papers.«arxiv-2507.20330».improved_kroger_riesz_mean`: Theorem 1.3 (Eq. (1.17)).

## Source correspondence

Corresponds to `BLYK_2025_.tex`:
* Theorem 1.3 (Eq. (1.17), lines 357–364 & 1154–1248):
  `improved_kroger_riesz_mean`.
* Section 3 Parseval & Eq. (3.1) (lines 1138–1152):
  `neumann_fourier_l2_parseval`, `neumann_fourier_eigenvalue_parseval`,
  `neumann_fourier_riesz_lower_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_20330

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace
open scoped NNReal Real Topology Interval

/-! ### Part 1: Zero-Extension of `L^2(\Omega)` Functions and Neumann Parseval Identities -/

/-- Zero-extension of `g \in L^2(\Omega)` to `\mathbb{R}^n` as a complex-valued function
(`\hat{u}_k` in `BLYK_2025_.tex` line 1137). -/
@[expose, nolint defsWithUnderscore]
def neumannExtendByZero {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    EuclideanSpace ℝ (Fin n) → ℂ :=
  fun x ↦ (((Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
    (g : EuclideanSpace ℝ (Fin n) → ℝ) x : ℝ) : ℂ)

theorem neumannExtendByZero_def {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    neumannExtendByZero Ω g = fun x ↦ (((Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
      (g : EuclideanSpace ℝ (Fin n) → ℝ) x : ℝ) : ℂ) := rfl

@[simp]
theorem neumannExtendByZero_apply {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (x : EuclideanSpace ℝ (Fin n)) :
    neumannExtendByZero Ω g x = (((Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
      (g : EuclideanSpace ℝ (Fin n) → ℝ) x : ℝ) : ℂ) := rfl

theorem memLp_neumannExtendByZero_two {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    MemLp (neumannExtendByZero Ω g) 2 volume :=
  ((memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr (Lp.memLp g)).ofReal

theorem integrable_neumannExtendByZero_of_isBounded {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    Integrable (neumannExtendByZero Ω g) volume := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by simpa using hΩ_bd.measure_lt_top⟩
  have heq : neumannExtendByZero Ω g = (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
      (fun x ↦ ((g : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)) := by
    ext x; by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) <;> simp [hx]
  rw [heq]
  exact IntegrableOn.integrable_indicator
    (((Lp.memLp g).integrable one_le_two).ofReal) Ω.isOpen.measurableSet

theorem integral_norm_neumannExtendByZero_sq {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∫ x : EuclideanSpace ℝ (Fin n), ‖neumannExtendByZero Ω g x‖ ^ 2 = ‖g‖ ^ 2 := by
  have hind : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖neumannExtendByZero Ω g x‖ ^ 2) =
      (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
        (fun x ↦ ((g : EuclideanSpace ℝ (Fin n) → ℝ) x) ^ 2) := by
    ext x
    by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) <;>
      simp [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hind, integral_indicator Ω.isOpen.measurableSet, ← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [sq])

theorem unitaryFourier_neumannExtendByZero_eq_setIntegral {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    unitaryFourier n (neumannExtendByZero Ω g) ξ =
      (((2 * Real.pi : ℝ) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) *
            ((g : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ) := by
  rw [unitaryFourier_apply]
  congr 1
  rw [← integral_indicator Ω.isOpen.measurableSet]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) <;> simp [hx]

private lemma norm_unitaryFourier_neumann_sq_eq_inner_sq_add {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (g C_lp S_lp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (ξ : EuclideanSpace ℝ (Fin n))
    (hC : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (C_lp : EuclideanSpace ℝ (Fin n) → ℝ) x =
        (2 * Real.pi) ^ (-((n : ℝ) / 2)) * Real.cos ⟪x, ξ⟫_ℝ)
    (hS : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (S_lp : EuclideanSpace ℝ (Fin n) → ℝ) x =
        -((2 * Real.pi) ^ (-((n : ℝ) / 2)) * Real.sin ⟪x, ξ⟫_ℝ)) :
    ‖unitaryFourier n (neumannExtendByZero Ω g) ξ‖ ^ 2 =
      ⟪g, C_lp⟫_ℝ ^ 2 + ⟪g, S_lp⟫_ℝ ^ 2 := by
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let c₀ : ℝ := (2 * Real.pi) ^ (-((n : ℝ) / 2))
  have hg_lp : MemLp (g : EuclideanSpace ℝ (Fin n) → ℝ) 2 μΩ := Lp.memLp g
  have hc_lp : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ c₀ * Real.cos ⟪x, ξ⟫_ℝ) 2 μΩ :=
    (Lp.memLp C_lp).ae_eq hC
  have hs_lp : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ -(c₀ * Real.sin ⟪x, ξ⟫_ℝ)) 2 μΩ :=
    (Lp.memLp S_lp).ae_eq hS
  have hcb_int : Integrable (fun x ↦ (c₀ * Real.cos ⟪x, ξ⟫_ℝ) * (g : _ → ℝ) x) μΩ :=
    hc_lp.integrable_mul hg_lp
  have hsb_int : Integrable (fun x ↦ -(c₀ * Real.sin ⟪x, ξ⟫_ℝ) * (g : _ → ℝ) x) μΩ :=
    hs_lp.integrable_mul hg_lp
  have hc_inn : ⟪g, C_lp⟫_ℝ = ∫ x, (c₀ * Real.cos ⟪x, ξ⟫_ℝ) * (g : _ → ℝ) x ∂μΩ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hC] with x hx; simp [c₀, hx]
  have hs_inn : ⟪g, S_lp⟫_ℝ = ∫ x, -(c₀ * Real.sin ⟪x, ξ⟫_ℝ) * (g : _ → ℝ) x ∂μΩ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hS] with x hx; simp [c₀, hx]
  have hrew : unitaryFourier n (neumannExtendByZero Ω g) ξ =
      ((⟪g, C_lp⟫_ℝ : ℂ) + (⟪g, S_lp⟫_ℝ : ℂ) * Complex.I) := by
    rw [unitaryFourier_neumannExtendByZero_eq_setIntegral, ← integral_const_mul]
    change (∫ x, (c₀ : ℂ) * (Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) *
        ((g : _ → ℝ) x : ℂ)) ∂μΩ) = _
    have hpt : (fun x : EuclideanSpace ℝ (Fin n) ↦
        (c₀ : ℂ) * (Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * ((g : _ → ℝ) x : ℂ))) =
        fun x ↦ (((c₀ * Real.cos ⟪x, ξ⟫_ℝ) * (g : _ → ℝ) x : ℝ) : ℂ) +
          ((-(c₀ * Real.sin ⟪x, ξ⟫_ℝ) * (g : _ → ℝ) x : ℝ) : ℂ) * Complex.I := by
      ext x
      have hexp : Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) =
          (Real.cos ⟪x, ξ⟫_ℝ : ℂ) - (Real.sin ⟪x, ξ⟫_ℝ : ℂ) * Complex.I := by
        rw [show -Complex.I * (⟪x, ξ⟫_ℝ : ℂ) = ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
          Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        ring
      rw [hexp]; push_cast; ring
    have hof1 : (∫ a, (((c₀ * Real.cos ⟪a, ξ⟫_ℝ) * (g : _ → ℝ) a : ℝ) : ℂ) ∂μΩ) =
        ((∫ a, (c₀ * Real.cos ⟪a, ξ⟫_ℝ) * (g : _ → ℝ) a ∂μΩ : ℝ) : ℂ) :=
      integral_ofReal (f := fun a ↦ (c₀ * Real.cos ⟪a, ξ⟫_ℝ) * (g : _ → ℝ) a)
    have hof2 : (∫ a, ((-(c₀ * Real.sin ⟪a, ξ⟫_ℝ) * (g : _ → ℝ) a : ℝ) : ℂ) ∂μΩ) =
        ((∫ a, -(c₀ * Real.sin ⟪a, ξ⟫_ℝ) * (g : _ → ℝ) a ∂μΩ : ℝ) : ℂ) :=
      integral_ofReal (f := fun a ↦ -(c₀ * Real.sin ⟪a, ξ⟫_ℝ) * (g : _ → ℝ) a)
    have hcb_intC : Integrable
        (fun x ↦ (((c₀ * Real.cos ⟪x, ξ⟫_ℝ) * (g : _ → ℝ) x : ℝ) : ℂ)) μΩ := hcb_int.ofReal
    have hsb_intI : Integrable
        (fun x ↦ ((-(c₀ * Real.sin ⟪x, ξ⟫_ℝ) * (g : _ → ℝ) x : ℝ) : ℂ) * Complex.I) μΩ :=
      hsb_int.ofReal.mul_const Complex.I
    rw [hpt, integral_add hcb_intC hsb_intI,
      integral_mul_const, hof1, hof2, ← hc_inn, ← hs_inn]
  rw [hrew, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.mul_im, zero_add]
  ring

private lemma hasSum_hilbertBasis_inner_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (B : HilbertBasis ℕ ℝ H) (u : H) :
    HasSum (fun k : ℕ ↦ ⟪B k, u⟫_ℝ ^ 2) (‖u‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (B.repr u)
  rw [ENNReal.toReal_ofNat, Real.rpow_two, B.repr.norm_map u] at h
  exact h.congr_fun fun k ↦ by rw [Real.rpow_two, B.repr_apply_apply, Real.norm_eq_abs, sq_abs]

/-- **Section 3 `L^2` Parseval Identity (`BLYK_2025_.tex` line 1139)**: for any orthonormal basis
`{u_k}_{k \in \mathbb{N}}` of `L^2(\Omega)` on a bounded open set `\Omega \subseteq \mathbb{R}^n`
and every `\xi \in \mathbb{R}^n`,
`\sum_{k=0}^\infty |\hat{u}_k(\xi)|^2 = (2\pi)^{-n} |\Omega|`. -/
theorem neumann_fourier_l2_parseval {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    HasSum (fun k : ℕ ↦ ‖unitaryFourier n (neumannExtendByZero Ω (basis k)) ξ‖ ^ 2)
      ((2 * Real.pi) ^ (-(n : ℝ)) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let c₀ : ℝ := (2 * Real.pi) ^ (-((n : ℝ) / 2))
  have : IsFiniteMeasure μΩ := ⟨by simpa [μΩ] using hΩ_bd.measure_lt_top⟩
  have hc_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ c₀ * Real.cos ⟪x, ξ⟫_ℝ) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_id.inner continuous_const))
  have hs_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ -(c₀ * Real.sin ⟪x, ξ⟫_ℝ)) :=
    (continuous_const.mul (Real.continuous_sin.comp (continuous_id.inner continuous_const))).neg
  have hc_lp : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ c₀ * Real.cos ⟪x, ξ⟫_ℝ) 2 μΩ :=
    (memLp_top_of_bound hc_cont.aestronglyMeasurable |c₀|
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))).mono_exponent le_top
  have hs_lp : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ -(c₀ * Real.sin ⟪x, ξ⟫_ℝ)) 2 μΩ :=
    (memLp_top_of_bound hs_cont.aestronglyMeasurable |c₀|
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_neg, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))).mono_exponent le_top
  let C_lp : Lp ℝ 2 μΩ := hc_lp.toLp _
  let S_lp : Lp ℝ 2 μΩ := hs_lp.toLp _
  have hpC := hasSum_hilbertBasis_inner_sq basis C_lp
  have hpS := hasSum_hilbertBasis_inner_sq basis S_lp
  have hsum_norm : ‖C_lp‖ ^ 2 + ‖S_lp‖ ^ 2 =
      (2 * Real.pi) ^ (-(n : ℝ)) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    have hC_sq : ‖C_lp‖ ^ 2 = ∫ x, (c₀ * Real.cos ⟪x, ξ⟫_ℝ) ^ 2 ∂μΩ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hc_lp.coeFn_toLp] with x hx
      dsimp only [C_lp]
      rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have hS_sq : ‖S_lp‖ ^ 2 = ∫ x, (-(c₀ * Real.sin ⟪x, ξ⟫_ℝ)) ^ 2 ∂μΩ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hs_lp.coeFn_toLp] with x hx
      dsimp only [S_lp]
      rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [hC_sq, hS_sq, ← integral_add hc_lp.integrable_sq hs_lp.integrable_sq]
    have hconst : (fun x : EuclideanSpace ℝ (Fin n) ↦
        (c₀ * Real.cos ⟪x, ξ⟫_ℝ) ^ 2 + (-(c₀ * Real.sin ⟪x, ξ⟫_ℝ)) ^ 2) =
        fun _ ↦ (2 * Real.pi) ^ (-(n : ℝ)) := by
      ext x
      have hc₀_sq : c₀ ^ 2 = (2 * Real.pi) ^ (-(n : ℝ)) := by
        dsimp [c₀]
        rw [← Real.rpow_natCast ((2 * Real.pi) ^ (-((n : ℝ) / 2))) 2,
          ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      calc (c₀ * Real.cos ⟪x, ξ⟫_ℝ) ^ 2 + (-(c₀ * Real.sin ⟪x, ξ⟫_ℝ)) ^ 2
          = c₀ ^ 2 * (Real.cos ⟪x, ξ⟫_ℝ ^ 2 + Real.sin ⟪x, ξ⟫_ℝ ^ 2) := by ring
        _ = (2 * Real.pi) ^ (-(n : ℝ)) := by rw [Real.cos_sq_add_sin_sq, mul_one, hc₀_sq]
    rw [hconst, integral_const]
    simp [μΩ, smul_eq_mul, mul_comm]
  rw [← hsum_norm]
  exact (hpC.add hpS).congr_fun fun k ↦
    norm_unitaryFourier_neumann_sq_eq_inner_sq_add Ω (basis k) C_lp S_lp ξ
      hc_lp.coeFn_toLp hs_lp.coeFn_toLp

private lemma w1p_inner_eq_value_add_gradient {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (u v : TauCeti.W1p volume Ω 2) :
    ⟪u, v⟫_ℝ = ⟪TauCeti.W1p.value u, TauCeti.W1p.value v⟫_ℝ +
      ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient v⟫_ℝ := by
  have h1 := norm_add_sq_real u v
  have h2 := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u + v)
  have hu := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
  have hv := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq v
  have hv_add : TauCeti.W1p.value (u + v) = TauCeti.W1p.value u + TauCeti.W1p.value v := by
    simp only [← TauCeti.W1p.valueL_apply, map_add]
  have hg_add : TauCeti.W1p.gradient (u + v) =
      TauCeti.W1p.gradient u + TauCeti.W1p.gradient v := by
    simp only [← TauCeti.W1p.gradientL_apply, map_add]
  simp only [hv_add, hg_add, norm_add_sq_real] at h2
  linarith

/-- **Section 3 Eigenvalue-Weighted Parseval Identity (`BLYK_2025_.tex` line 1143)**: for an
orthonormal Neumann eigenbasis `(basis, μ, eigvec)` on a bounded open set
`\Omega \subseteq \mathbb{R}^n` and every `\xi \in \mathbb{R}^n`,
`\sum_{k=0}^\infty \mu_k |\hat{u}_k(\xi)|^2 = (2\pi)^{-n} \|\xi\|^2 |\Omega|`. -/
theorem neumann_fourier_eigenvalue_parseval {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))}
    {μ : ℕ → ℝ} {eigvec : ℕ → TauCeti.W1p volume Ω 2}
    (hnn : ∀ k, 0 ≤ μ k)
    (hval : ∀ k, TauCeti.W1p.value (eigvec k) = basis k)
    (heig : ∀ (k : ℕ) (v : TauCeti.W1p volume Ω 2),
      TauCeti.PDE.neumannDirichletBilin Ω (eigvec k) v =
        μ k * TauCeti.PDE.neumannL2Bilin Ω (eigvec k) v)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    HasSum (fun k : ℕ ↦ μ k * ‖unitaryFourier n (neumannExtendByZero Ω (basis k)) ξ‖ ^ 2)
      ((2 * Real.pi) ^ (-(n : ℝ)) * ‖ξ‖ ^ 2 *
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let c₀ : ℝ := (2 * Real.pi) ^ (-((n : ℝ) / 2))
  have : IsFiniteMeasure μΩ := ⟨by simpa [μΩ] using hΩ_bd.measure_lt_top⟩
  -- Build a complete orthonormal `H^1(Ω)` Hilbert basis `e_k = (1 + μ_k)^{-1/2} eigvec k`.
  let eH1 : ℕ → TauCeti.W1p volume Ω 2 :=
    fun k ↦ (1 / Real.sqrt (1 + μ k)) • eigvec k
  have h1μ_pos (k : ℕ) : 0 < 1 + μ k := by linarith [hnn k]
  have heH1_inner (k : ℕ) (v : TauCeti.W1p volume Ω 2) :
      ⟪eH1 k, v⟫_ℝ = Real.sqrt (1 + μ k) * ⟪basis k, TauCeti.W1p.value v⟫_ℝ := by
    dsimp only [eH1]
    rw [real_inner_smul_left, w1p_inner_eq_value_add_gradient,
      ← TauCeti.PDE.neumannDirichletBilin_apply, heig k v,
      TauCeti.PDE.neumannL2Bilin_apply, hval k]
    have hne : Real.sqrt (1 + μ k) ≠ 0 := (Real.sqrt_pos.mpr (h1μ_pos k)).ne'
    apply mul_right_cancel₀ hne
    calc (1 / Real.sqrt (1 + μ k) *
            (⟪basis k, TauCeti.W1p.value v⟫_ℝ + μ k * ⟪basis k, TauCeti.W1p.value v⟫_ℝ)) *
            Real.sqrt (1 + μ k)
        = (1 / Real.sqrt (1 + μ k) * Real.sqrt (1 + μ k)) *
            ((1 + μ k) * ⟪basis k, TauCeti.W1p.value v⟫_ℝ) := by ring
      _ = (1 + μ k) * ⟪basis k, TauCeti.W1p.value v⟫_ℝ := by
            rw [one_div_mul_cancel hne, one_mul]
      _ = (Real.sqrt (1 + μ k) * Real.sqrt (1 + μ k)) *
            ⟪basis k, TauCeti.W1p.value v⟫_ℝ := by
            rw [Real.mul_self_sqrt (h1μ_pos k).le]
      _ = Real.sqrt (1 + μ k) * ⟪basis k, TauCeti.W1p.value v⟫_ℝ *
            Real.sqrt (1 + μ k) := by ring
  have horthoH1 : Orthonormal ℝ eH1 := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [heH1_inner i (eH1 j)]
    dsimp only [eH1]
    rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply, hval j,
      real_inner_smul_right]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, real_inner_self_eq_norm_sq, basis.orthonormal.1 i, one_pow, mul_one]
      have hne : Real.sqrt (1 + μ i) ≠ 0 := (Real.sqrt_pos.mpr (h1μ_pos i)).ne'
      field_simp
    · simp [hij, basis.orthonormal.2 hij]
  have hbotH1 : (Submodule.span ℝ (Set.range eH1))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hv_ortho (k : ℕ) : ⟪basis k, TauCeti.W1p.value v⟫_ℝ = 0 := by
      have hk := Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (⟨k, rfl⟩ : eH1 k ∈ Set.range eH1)) hv
      rw [heH1_inner k v] at hk
      exact (mul_eq_zero.mp hk).resolve_left (Real.sqrt_pos.mpr (h1μ_pos k)).ne'
    have hrepr : basis.repr (TauCeti.W1p.value v) = 0 := by
      ext k; simp [basis.repr_apply_apply, hv_ortho k]
    have hv0 : TauCeti.W1p.value v = 0 := basis.repr.injective (by simpa using hrepr)
    exact TauCeti.W1p.ext_value (hv0.trans (by rw [← TauCeti.W1p.valueL_apply, map_zero]))
  obtain ⟨BH1, hBH1_apply⟩ :
      ∃ BH1 : HilbertBasis ℕ ℝ (TauCeti.W1p volume Ω 2), ∀ k, BH1 k = eH1 k :=
    ⟨HilbertBasis.mkOfOrthogonalEqBot horthoH1 hbotH1, fun k ↦ by simp⟩
  -- Construct `W^{1,2}(Ω)` representatives of `c₀ cos ⟪x, ξ⟫` and `-c₀ sin ⟪x, ξ⟫`.
  let u_c : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ c₀ * Real.cos ⟪x, ξ⟫_ℝ
  let u_s : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ -(c₀ * Real.sin ⟪x, ξ⟫_ℝ)
  have hu_c_cd : ContDiff ℝ 1 u_c :=
    contDiff_const.mul (Real.contDiff_cos.comp (contDiff_id.inner ℝ contDiff_const))
  have hu_s_cd : ContDiff ℝ 1 u_s :=
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.inner ℝ contDiff_const))).neg
  have hd_inner (x : EuclideanSpace ℝ (Fin n)) :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, ξ⟫_ℝ) (innerSL ℝ ξ) x := by
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, ξ⟫_ℝ) = innerSL ℝ ξ := by
      ext y; simp [innerSL_apply_apply, real_inner_comm]
    rw [heq]; exact (innerSL ℝ ξ).hasFDerivAt
  have hgrad_uc : ∀ x : EuclideanSpace ℝ (Fin n),
      ∇ u_c x = (-(c₀ * Real.sin ⟪x, ξ⟫_ℝ)) • ξ := fun x ↦ by
    apply HasGradientAt.gradient; rw [hasGradientAt_iff_hasFDerivAt]
    have hd1 : HasDerivAt (fun t : ℝ ↦ c₀ * Real.cos t) (-(c₀ * Real.sin ⟪x, ξ⟫_ℝ)) ⟪x, ξ⟫_ℝ := by
      simpa [mul_neg] using (Real.hasDerivAt_cos ⟪x, ξ⟫_ℝ).const_mul c₀
    refine (hd1.comp_hasFDerivAt x (hd_inner x)).congr_fderiv ?_; ext y; simp [innerSL_apply_apply]
  have hgrad_us : ∀ x : EuclideanSpace ℝ (Fin n),
      ∇ u_s x = (-(c₀ * Real.cos ⟪x, ξ⟫_ℝ)) • ξ := fun x ↦ by
    apply HasGradientAt.gradient; rw [hasGradientAt_iff_hasFDerivAt]
    have hd1 : HasDerivAt (fun t : ℝ ↦ -(c₀ * Real.sin t))
        (-(c₀ * Real.cos ⟪x, ξ⟫_ℝ)) ⟪x, ξ⟫_ℝ :=
      (((Real.hasDerivAt_sin ⟪x, ξ⟫_ℝ).const_mul c₀).neg).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine (hd1.comp_hasFDerivAt x (hd_inner x)).congr_fderiv ?_; ext y; simp [innerSL_apply_apply]
  obtain ⟨Uc, hUc_val, hUc_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := Ω) (p := 2) isOpen_univ hu_c_cd.contDiffOn
      hΩ_bd.isCompact_closure subset_closure (Set.subset_univ _)
  obtain ⟨Us, hUs_val, hUs_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := Ω) (p := 2) isOpen_univ hu_s_cd.contDiffOn
      hΩ_bd.isCompact_closure subset_closure (Set.subset_univ _)
  -- Expand `Uc` and `Us` in `BH1`.
  have hp_Uc := hasSum_hilbertBasis_inner_sq BH1 Uc
  have hp_Us := hasSum_hilbertBasis_inner_sq BH1 Us
  have hterm_H1 (k : ℕ) :
      ⟪BH1 k, Uc⟫_ℝ ^ 2 + ⟪BH1 k, Us⟫_ℝ ^ 2 =
        (1 + μ k) * ‖unitaryFourier n (neumannExtendByZero Ω (basis k)) ξ‖ ^ 2 := by
    rw [hBH1_apply, heH1_inner k Uc, heH1_inner k Us, mul_pow, mul_pow,
      Real.sq_sqrt (h1μ_pos k).le, ← mul_add,
      norm_unitaryFourier_neumann_sq_eq_inner_sq_add Ω (basis k)
        (TauCeti.W1p.value Uc) (TauCeti.W1p.value Us) ξ hUc_val hUs_val]
  have hnorm_H1 : ‖Uc‖ ^ 2 + ‖Us‖ ^ 2 =
      (2 * Real.pi) ^ (-(n : ℝ)) * (1 + ‖ξ‖ ^ 2) *
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    have hUc_vsq : ‖TauCeti.W1p.value Uc‖ ^ 2 = ∫ x, u_c x ^ 2 ∂μΩ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hUc_val] with x hx
      rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have hUs_vsq : ‖TauCeti.W1p.value Us‖ ^ 2 = ∫ x, u_s x ^ 2 ∂μΩ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hUs_val] with x hx
      rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have hUc_gsq : ‖TauCeti.W1p.gradient Uc‖ ^ 2 = ∫ x, ‖∇ u_c x‖ ^ 2 ∂μΩ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hUc_grad] with x hx; rw [hx, real_inner_self_eq_norm_sq]
    have hUs_gsq : ‖TauCeti.W1p.gradient Us‖ ^ 2 = ∫ x, ‖∇ u_s x‖ ^ 2 ∂μΩ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hUs_grad] with x hx; rw [hx, real_inner_self_eq_norm_sq]
    have hint_vc : Integrable (fun x ↦ u_c x ^ 2) μΩ :=
      ((hu_c_cd.continuous.pow 2).continuousOn.integrableOn_compact
        hΩ_bd.isCompact_closure).mono_set subset_closure
    have hint_vs : Integrable (fun x ↦ u_s x ^ 2) μΩ :=
      ((hu_s_cd.continuous.pow 2).continuousOn.integrableOn_compact
        hΩ_bd.isCompact_closure).mono_set subset_closure
    have hint_gc : Integrable (fun x ↦ ‖∇ u_c x‖ ^ 2) μΩ := by
      have hc : Continuous (fun x ↦ ‖∇ u_c x‖ ^ 2) := by
        simp_rw [hgrad_uc]
        exact (((continuous_const.mul (Real.continuous_sin.comp
          (continuous_id.inner continuous_const))).neg.smul continuous_const).norm).pow 2
      exact (hc.continuousOn.integrableOn_compact hΩ_bd.isCompact_closure).mono_set subset_closure
    have hint_gs : Integrable (fun x ↦ ‖∇ u_s x‖ ^ 2) μΩ := by
      have hc : Continuous (fun x ↦ ‖∇ u_s x‖ ^ 2) := by
        simp_rw [hgrad_us]
        exact (((continuous_const.mul (Real.continuous_cos.comp
          (continuous_id.inner continuous_const))).neg.smul continuous_const).norm).pow 2
      exact (hc.continuousOn.integrableOn_compact hΩ_bd.isCompact_closure).mono_set subset_closure
    have hint_vcs : Integrable (fun x ↦ u_c x ^ 2 + u_s x ^ 2) μΩ := hint_vc.add hint_vs
    have hint_gcs : Integrable (fun x ↦ ‖∇ u_c x‖ ^ 2 + ‖∇ u_s x‖ ^ 2) μΩ := hint_gc.add hint_gs
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq Uc,
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq Us,
      hUc_vsq, hUs_vsq, hUc_gsq, hUs_gsq,
      show (∫ x, u_c x ^ 2 ∂μΩ) + (∫ x, ‖∇ u_c x‖ ^ 2 ∂μΩ) +
          ((∫ x, u_s x ^ 2 ∂μΩ) + (∫ x, ‖∇ u_s x‖ ^ 2 ∂μΩ)) =
        ((∫ x, u_c x ^ 2 ∂μΩ) + (∫ x, u_s x ^ 2 ∂μΩ)) +
          ((∫ x, ‖∇ u_c x‖ ^ 2 ∂μΩ) + (∫ x, ‖∇ u_s x‖ ^ 2 ∂μΩ)) by ring,
      ← integral_add hint_vc hint_vs, ← integral_add hint_gc hint_gs,
      ← integral_add hint_vcs hint_gcs]
    have hc₀_sq : c₀ ^ 2 = (2 * Real.pi) ^ (-(n : ℝ)) := by
      dsimp [c₀]
      rw [← Real.rpow_natCast ((2 * Real.pi) ^ (-((n : ℝ) / 2))) 2,
        ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
    have hpt_all : (fun x : EuclideanSpace ℝ (Fin n) ↦
        (u_c x ^ 2 + u_s x ^ 2) + (‖∇ u_c x‖ ^ 2 + ‖∇ u_s x‖ ^ 2)) =
        fun _ ↦ (2 * Real.pi) ^ (-(n : ℝ)) * (1 + ‖ξ‖ ^ 2) := by
      ext x
      simp only [hgrad_uc x, hgrad_us x, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      dsimp only [u_c, u_s]
      calc (c₀ * Real.cos ⟪x, ξ⟫_ℝ) ^ 2 + (-(c₀ * Real.sin ⟪x, ξ⟫_ℝ)) ^ 2 +
            ((-(c₀ * Real.sin ⟪x, ξ⟫_ℝ)) ^ 2 * ‖ξ‖ ^ 2 +
              (-(c₀ * Real.cos ⟪x, ξ⟫_ℝ)) ^ 2 * ‖ξ‖ ^ 2)
          = c₀ ^ 2 * (Real.cos ⟪x, ξ⟫_ℝ ^ 2 + Real.sin ⟪x, ξ⟫_ℝ ^ 2) * (1 + ‖ξ‖ ^ 2) := by ring
        _ = (2 * Real.pi) ^ (-(n : ℝ)) * (1 + ‖ξ‖ ^ 2) := by
            rw [Real.cos_sq_add_sin_sq, mul_one, hc₀_sq]
    rw [hpt_all, integral_const]
    simp [μΩ, smul_eq_mul, mul_comm, mul_assoc]
  have h1μ_sum : HasSum
      (fun k : ℕ ↦ (1 + μ k) * ‖unitaryFourier n (neumannExtendByZero Ω (basis k)) ξ‖ ^ 2)
      ((2 * Real.pi) ^ (-(n : ℝ)) * (1 + ‖ξ‖ ^ 2) *
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    rw [← hnorm_H1]
    exact (hp_Uc.add hp_Us).congr_fun fun k ↦ (hterm_H1 k).symm
  have hl2_sum := neumann_fourier_l2_parseval hΩ_bd basis ξ
  have hsub := h1μ_sum.sub hl2_sum
  have hsub_eq : (2 * Real.pi) ^ (-(n : ℝ)) * (1 + ‖ξ‖ ^ 2) *
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) -
      (2 * Real.pi) ^ (-(n : ℝ)) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) =
      (2 * Real.pi) ^ (-(n : ℝ)) * ‖ξ‖ ^ 2 *
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) := by ring
  rw [← hsub_eq]
  exact hsub.congr_fun fun k ↦ by ring

/-- **Eq. (3.1) (`BLYK_2025_.tex` lines 1146–1152)**: for any
`\gamma \in \mathbb{R}` and `\xi \in \mathbb{R}^n`,
`\sum_{k : \mu_k < \gamma} (\gamma - \mu_k) |\hat{u}_k(\xi)|^2 \ge
(2\pi)^{-n} \max(0, \gamma - \|\xi\|^2) |\Omega|`. -/
theorem neumann_fourier_riesz_lower_bound {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))}
    {eigvec : ℕ → TauCeti.W1p volume Ω 2}
    (hval : ∀ k, TauCeti.W1p.value (eigvec k) = basis k)
    (heig : ∀ (k : ℕ) (v : TauCeti.W1p volume Ω 2),
      TauCeti.PDE.neumannDirichletBilin Ω (eigvec k) v =
        TauCeti.PDE.neumannEigenvalue Ω k * TauCeti.PDE.neumannL2Bilin Ω (eigvec k) v)
    (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    (2 * Real.pi) ^ (-(n : ℝ)) * max 0 (γ - ‖ξ‖ ^ 2) *
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) ≤
      ∑ k ∈ (TauCeti.PDE.finite_setOf_neumannEigenvalue_lt hn hΩ_ne hK γ).toFinset,
        (γ - TauCeti.PDE.neumannEigenvalue Ω k) *
          ‖unitaryFourier n (neumannExtendByZero Ω (basis k)) ξ‖ ^ 2 := by
  set S := (TauCeti.PDE.finite_setOf_neumannEigenvalue_lt hn hΩ_ne hK γ).toFinset
  have hsum_nonneg : 0 ≤ ∑ k ∈ S,
      (γ - TauCeti.PDE.neumannEigenvalue Ω k) *
        ‖unitaryFourier n (neumannExtendByZero Ω (basis k)) ξ‖ ^ 2 := by
    refine Finset.sum_nonneg fun k hk ↦ ?_
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hk
    exact mul_nonneg (sub_nonneg.mpr hk.le) (sq_nonneg _)
  rcases le_total (γ - ‖ξ‖ ^ 2) 0 with hle0 | hge0
  · rw [max_eq_left hle0, mul_zero, zero_mul]
    exact hsum_nonneg
  · rw [max_eq_right hge0]
    have hl2 := (neumann_fourier_l2_parseval hΩ_bd basis ξ).const_smul γ
    have hev := neumann_fourier_eigenvalue_parseval hΩ_bd
      (TauCeti.PDE.neumannEigenvalue_nonneg Ω) hval heig ξ
    have hall : HasSum (fun k : ℕ ↦
        (γ - TauCeti.PDE.neumannEigenvalue Ω k) *
          ‖unitaryFourier n (neumannExtendByZero Ω (basis k)) ξ‖ ^ 2)
        ((2 * Real.pi) ^ (-(n : ℝ)) * (γ - ‖ξ‖ ^ 2) *
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
      have hsub := hl2.sub hev
      have hrhs : γ • ((2 * Real.pi) ^ (-(n : ℝ)) *
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) -
          (2 * Real.pi) ^ (-(n : ℝ)) * ‖ξ‖ ^ 2 *
            volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) =
          (2 * Real.pi) ^ (-(n : ℝ)) * (γ - ‖ξ‖ ^ 2) *
            volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) := by rw [smul_eq_mul]; ring
      rw [← hrhs]; exact hsub.congr_fun fun k ↦ by rw [smul_eq_mul]; ring
    have hfin : HasSum (fun k : ℕ ↦
        if k ∈ S then (γ - TauCeti.PDE.neumannEigenvalue Ω k) *
          ‖unitaryFourier n (neumannExtendByZero Ω (basis k)) ξ‖ ^ 2 else 0)
        (∑ k ∈ S, (γ - TauCeti.PDE.neumannEigenvalue Ω k) *
          ‖unitaryFourier n (neumannExtendByZero Ω (basis k)) ξ‖ ^ 2) := by
      have hsum_fin : Summable (fun k : ℕ ↦
          if k ∈ S then (γ - TauCeti.PDE.neumannEigenvalue Ω k) *
            ‖unitaryFourier n (neumannExtendByZero Ω (basis k)) ξ‖ ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := S) fun k hk ↦ by simp [hk]
      have htsum : (∑' k : ℕ,
          if k ∈ S then (γ - TauCeti.PDE.neumannEigenvalue Ω k) *
            ‖unitaryFourier n (neumannExtendByZero Ω (basis k)) ξ‖ ^ 2 else 0) =
          ∑ k ∈ S, (γ - TauCeti.PDE.neumannEigenvalue Ω k) *
            ‖unitaryFourier n (neumannExtendByZero Ω (basis k)) ξ‖ ^ 2 := by
        rw [tsum_eq_sum (s := S) fun k hk ↦ by simp [hk] ]
        exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
      exact htsum ▸ hsum_fin.hasSum
    have htail_nn : 0 ≤ (∑ k ∈ S, (γ - TauCeti.PDE.neumannEigenvalue Ω k) *
          ‖unitaryFourier n (neumannExtendByZero Ω (basis k)) ξ‖ ^ 2) -
        (2 * Real.pi) ^ (-(n : ℝ)) * (γ - ‖ξ‖ ^ 2) *
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
      refine (hfin.sub hall).nonneg fun k ↦ ?_
      by_cases hk : k ∈ S
      · simp [hk]
      · simp only [hk, ↓reduceIte, zero_sub, neg_nonneg]
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hk
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hk) (sq_nonneg _)
    linarith

/-! ### Part 2: Neumann Spectral Root Density `F_\gamma` and Theorem 1.3 (Improved Kröger) -/

/-- The **Neumann spectral root density** (`BLYK_2025_.tex` line 1159)
`F_\gamma(\xi) = \bigl(\sum_{k : \mu_k(\Omega) < \gamma} (\gamma - \mu_k(\Omega))
|\hat{u}_k(\xi)|^2\bigr)^{1/2}`. -/
@[expose, nolint defsWithUnderscore]
def neumannSpectralRootDensity {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (∑' k : ℕ, if TauCeti.PDE.neumannEigenvalue Ω k < γ then
    (γ - TauCeti.PDE.neumannEigenvalue Ω k) *
      ‖unitaryFourier n (neumannExtendByZero Ω (basis k)) ξ‖ ^ 2 else 0)

theorem neumannSpectralRootDensity_def {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    neumannSpectralRootDensity Ω basis γ ξ =
      Real.sqrt (∑' k : ℕ, if TauCeti.PDE.neumannEigenvalue Ω k < γ then
        (γ - TauCeti.PDE.neumannEigenvalue Ω k) *
          ‖unitaryFourier n (neumannExtendByZero Ω (basis k)) ξ‖ ^ 2 else 0) := rfl

theorem neumannSpectralRootDensity_nonneg {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ neumannSpectralRootDensity Ω basis γ ξ := Real.sqrt_nonneg _

theorem neumannSpectralRootDensity_eq_sqrt_sum {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    neumannSpectralRootDensity Ω basis γ ξ =
      Real.sqrt (∑ k ∈ (TauCeti.PDE.finite_setOf_neumannEigenvalue_lt hn hΩ_ne hK γ).toFinset,
        (γ - TauCeti.PDE.neumannEigenvalue Ω k) *
          ‖unitaryFourier n (neumannExtendByZero Ω (basis k)) ξ‖ ^ 2) := by
  let S := (TauCeti.PDE.finite_setOf_neumannEigenvalue_lt hn hΩ_ne hK γ).toFinset
  rw [neumannSpectralRootDensity_def]; congr 1
  rw [tsum_eq_sum (s := S) fun k hk ↦ by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hk; simp [hk] ]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hk; simp [hk]

theorem neumannSpectralRootDensity_sq {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    neumannSpectralRootDensity Ω basis γ ξ ^ 2 =
      ∑ k ∈ (TauCeti.PDE.finite_setOf_neumannEigenvalue_lt hn hΩ_ne hK γ).toFinset,
        (γ - TauCeti.PDE.neumannEigenvalue Ω k) *
          ‖unitaryFourier n (neumannExtendByZero Ω (basis k)) ξ‖ ^ 2 := by
  rw [neumannSpectralRootDensity_eq_sqrt_sum hn hΩ_ne hK basis γ ξ]
  refine Real.sq_sqrt (Finset.sum_nonneg fun k hk ↦ ?_)
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hk
  exact mul_nonneg (sub_nonneg.mpr hk.le) (sq_nonneg _)

theorem neumannSpectralRootDensity_le {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    {γ : ℝ} (hγ : 0 ≤ γ) (ξ : EuclideanSpace ℝ (Fin n)) :
    neumannSpectralRootDensity Ω basis γ ξ ≤
      Real.sqrt γ * (2 * Real.pi) ^ (-((n : ℝ) / 2)) *
        Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  set S := (TauCeti.PDE.finite_setOf_neumannEigenvalue_lt hn hΩ_ne hK γ).toFinset
  have hsq_le : neumannSpectralRootDensity Ω basis γ ξ ^ 2 ≤
      (Real.sqrt γ * (2 * Real.pi) ^ (-((n : ℝ) / 2)) *
        Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))))) ^ 2 := by
    rw [neumannSpectralRootDensity_sq hn hΩ_ne hK basis γ ξ]
    have hstep1 : ∑ k ∈ S, (γ - TauCeti.PDE.neumannEigenvalue Ω k) *
          ‖unitaryFourier n (neumannExtendByZero Ω (basis k)) ξ‖ ^ 2 ≤
        γ * ∑ k ∈ S, ‖unitaryFourier n (neumannExtendByZero Ω (basis k)) ξ‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      exact mul_le_mul_of_nonneg_right
        (sub_le_self γ (TauCeti.PDE.neumannEigenvalue_nonneg Ω k)) (sq_nonneg _)
    have hl2 := neumann_fourier_l2_parseval hΩ_bd basis ξ
    have hstep2 : ∑ k ∈ S, ‖unitaryFourier n (neumannExtendByZero Ω (basis k)) ξ‖ ^ 2 ≤
        (2 * Real.pi) ^ (-(n : ℝ)) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      hl2.summable.sum_le_tsum S (fun _ _ ↦ sq_nonneg _) |>.trans_eq hl2.tsum_eq
    refine (hstep1.trans (mul_le_mul_of_nonneg_left hstep2 hγ)).trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hγ, Real.sq_sqrt measureReal_nonneg,
      ← Real.rpow_natCast ((2 * Real.pi) ^ (-((n : ℝ) / 2))) 2, ← Real.rpow_mul (by positivity),
      show -((n : ℝ) / 2) * ((2 : ℕ) : ℝ) = -(n : ℝ) by push_cast; ring]
    ring
  exact (Real.sqrt_sq (neumannSpectralRootDensity_nonneg Ω basis γ ξ)).symm.trans_le
    ((Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity)))

private lemma bessel_setIntegral_neumann_le {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (S : Finset ℕ) {c s : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc_cont : Continuous c) (hs_cont : Continuous s) :
    ∑ j ∈ S, ‖∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (((c x : ℂ) + (s x : ℂ) * Complex.I) *
          ((basis j : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ))‖ ^ 2 ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (c x ^ 2 + s x ^ 2) := by
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have : IsFiniteMeasure μΩ := ⟨by simpa [μΩ] using hΩ_bd.measure_lt_top⟩
  obtain ⟨Mc, hMc⟩ := hΩ_bd.isCompact_closure.exists_bound_of_continuousOn hc_cont.continuousOn
  obtain ⟨Ms, hMs⟩ := hΩ_bd.isCompact_closure.exists_bound_of_continuousOn hs_cont.continuousOn
  have hc_lp : MemLp c 2 μΩ :=
    (memLp_top_of_bound hc_cont.aestronglyMeasurable Mc
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦
        hMc x (subset_closure hx))).mono_exponent le_top
  have hs_lp : MemLp s 2 μΩ :=
    (memLp_top_of_bound hs_cont.aestronglyMeasurable Ms
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦
        hMs x (subset_closure hx))).mono_exponent le_top
  let C_lp : Lp ℝ 2 μΩ := hc_lp.toLp c
  let S_lp : Lp ℝ 2 μΩ := hs_lp.toLp s
  have hterm_eq (j : ℕ) :
      ‖∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (((c x : ℂ) + (s x : ℂ) * Complex.I) *
            ((basis j : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ))‖ ^ 2 =
        ⟪basis j, C_lp⟫_ℝ ^ 2 + ⟪basis j, S_lp⟫_ℝ ^ 2 := by
    have hb_lp : MemLp (basis j : EuclideanSpace ℝ (Fin n) → ℝ) 2 μΩ := Lp.memLp (basis j)
    have hcb_int : Integrable (fun x ↦ c x * (basis j : _ → ℝ) x) μΩ := hc_lp.integrable_mul hb_lp
    have hsb_int : Integrable (fun x ↦ s x * (basis j : _ → ℝ) x) μΩ := hs_lp.integrable_mul hb_lp
    have hc_inn : ⟪basis j, C_lp⟫_ℝ = ∫ x, c x * (basis j : _ → ℝ) x ∂μΩ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hc_lp.coeFn_toLp] with x hx; simp [C_lp, hx]
    have hs_inn : ⟪basis j, S_lp⟫_ℝ = ∫ x, s x * (basis j : _ → ℝ) x ∂μΩ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hs_lp.coeFn_toLp] with x hx; simp [S_lp, hx]
    have hrew : (fun x : EuclideanSpace ℝ (Fin n) ↦
        (((c x : ℂ) + (s x : ℂ) * Complex.I) * ((basis j : _ → ℝ) x : ℂ))) =
        fun x ↦ ((c x * (basis j : _ → ℝ) x : ℝ) : ℂ) +
          ((s x * (basis j : _ → ℝ) x : ℝ) : ℂ) * Complex.I := by ext x; push_cast; ring
    have hof1 : (∫ a, ((c a * (basis j : _ → ℝ) a : ℝ) : ℂ) ∂μΩ) =
        ((∫ a, c a * (basis j : _ → ℝ) a ∂μΩ : ℝ) : ℂ) :=
      integral_ofReal (f := fun a ↦ c a * (basis j : _ → ℝ) a)
    have hof2 : (∫ a, ((s a * (basis j : _ → ℝ) a : ℝ) : ℂ) ∂μΩ) =
        ((∫ a, s a * (basis j : _ → ℝ) a ∂μΩ : ℝ) : ℂ) :=
      integral_ofReal (f := fun a ↦ s a * (basis j : _ → ℝ) a)
    have hcb_intC : Integrable (fun x ↦ ((c x * (basis j : _ → ℝ) x : ℝ) : ℂ)) μΩ :=
      hcb_int.ofReal
    have hsb_intI : Integrable
        (fun x ↦ ((s x * (basis j : _ → ℝ) x : ℝ) : ℂ) * Complex.I) μΩ :=
      hsb_int.ofReal.mul_const Complex.I
    have hint_eq : (∫ x, (((c x : ℂ) + (s x : ℂ) * Complex.I) *
          ((basis j : _ → ℝ) x : ℂ)) ∂μΩ) =
        (⟪basis j, C_lp⟫_ℝ : ℂ) + (⟪basis j, S_lp⟫_ℝ : ℂ) * Complex.I := by
      rw [hrew, integral_add hcb_intC hsb_intI,
        integral_mul_const, hof1, hof2, ← hc_inn, ← hs_inn]
    change ‖∫ x, (((c x : ℂ) + (s x : ℂ) * Complex.I) * ((basis j : _ → ℝ) x : ℂ)) ∂μΩ‖ ^ 2 = _
    rw [hint_eq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      Complex.add_im, Complex.mul_im, zero_add]; ring
  simp_rw [hterm_eq]; rw [Finset.sum_add_distrib]
  have hb1 : ∑ j ∈ S, ⟪basis j, C_lp⟫_ℝ ^ 2 ≤ ‖C_lp‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      basis.orthonormal.sum_inner_products_le (x := C_lp) (s := S)
  have hb2 : ∑ j ∈ S, ⟪basis j, S_lp⟫_ℝ ^ 2 ≤ ‖S_lp‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      basis.orthonormal.sum_inner_products_le (x := S_lp) (s := S)
  have hC_sq : ‖C_lp‖ ^ 2 = ∫ x, c x ^ 2 ∂μΩ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hc_lp.coeFn_toLp] with x hx
    dsimp only [C_lp]; rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hS_sq : ‖S_lp‖ ^ 2 = ∫ x, s x ^ 2 ∂μΩ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hs_lp.coeFn_toLp] with x hx
    dsimp only [S_lp]; rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  refine (add_le_add hb1 hb2).trans_eq ?_
  rw [hC_sq, hS_sq, ← integral_add hc_lp.integrable_sq hs_lp.integrable_sq]

/-- **Lipschitz Gradient Estimate for `F_\gamma` (`BLYK_2025_.tex` lines 1162–1171)**: for
`\gamma \ge 0`, `F_\gamma` is Lipschitz on `\mathbb{R}^n` with constant
`\sqrt{\gamma}\,(2\pi)^{-n/2} I(\Omega)^{1/2}`. -/
theorem neumannSpectralRootDensity_lipschitzWith {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    {γ : ℝ} (hγ : 0 ≤ γ) :
    LipschitzWith
      ⟨Real.sqrt γ * (2 * Real.pi) ^ (-((n : ℝ) / 2)) *
          Real.sqrt (momentOfInertia Ω), by positivity⟩
      (neumannSpectralRootDensity Ω basis γ) := by
  set S := (TauCeti.PDE.finite_setOf_neumannEigenvalue_lt hn hΩ_ne hK γ).toFinset
  refine LipschitzWith.of_dist_le_mul fun ξ η ↦ ?_
  change dist (neumannSpectralRootDensity Ω basis γ ξ)
      (neumannSpectralRootDensity Ω basis γ η) ≤
    (Real.sqrt γ * (2 * Real.pi) ^ (-((n : ℝ) / 2)) *
      Real.sqrt (momentOfInertia Ω)) * dist ξ η
  rw [Real.dist_eq]
  rcases eq_or_ne ξ η with rfl | hξη
  · simp
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · have h0 : ∀ ζ, neumannSpectralRootDensity Ω basis 0 ζ = 0 := fun ζ ↦ by
      rw [neumannSpectralRootDensity_eq_sqrt_sum hn hΩ_ne hK basis 0 ζ]
      have hempty :
          (TauCeti.PDE.finite_setOf_neumannEigenvalue_lt hn hΩ_ne hK 0).toFinset = ∅ := by
        ext k
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.notMem_empty, iff_false,
          not_lt]
        exact TauCeti.PDE.neumannEigenvalue_nonneg Ω k
      rw [hempty, Finset.sum_empty, Real.sqrt_zero]
    simp [h0]
  have hd_pos : 0 < dist ξ η := dist_pos.mpr hξη
  suffices hforall_a : ∀ a : EuclideanSpace ℝ (Fin n),
      |neumannSpectralRootDensity Ω basis γ ξ - neumannSpectralRootDensity Ω basis γ η| ≤
        Real.sqrt γ * (2 * Real.pi) ^ (-((n : ℝ) / 2)) *
          Real.sqrt (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖x - a‖ ^ 2) * dist ξ η by
    set C_pos : ℝ := Real.sqrt γ * (2 * Real.pi) ^ (-((n : ℝ) / 2)) * dist ξ η
    have hC_pos : 0 < C_pos := by dsimp [C_pos]; positivity
    have hle_inf : (|neumannSpectralRootDensity Ω basis γ ξ -
        neumannSpectralRootDensity Ω basis γ η| / C_pos) ^ 2 ≤ momentOfInertia Ω := by
      refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_; rintro _ ⟨a, rfl⟩
      have ha_nn : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖x - a‖ ^ 2 :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have ha_le : |neumannSpectralRootDensity Ω basis γ ξ -
          neumannSpectralRootDensity Ω basis γ η| / C_pos ≤
          Real.sqrt (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖x - a‖ ^ 2) := by
        rw [div_le_iff₀ hC_pos]; have h := hforall_a a; dsimp [C_pos]; linarith
      exact (pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hC_pos.le) ha_le 2).trans_eq
        (Real.sq_sqrt ha_nn)
    have hsqrt_le : |neumannSpectralRootDensity Ω basis γ ξ -
        neumannSpectralRootDensity Ω basis γ η| / C_pos ≤ Real.sqrt (momentOfInertia Ω) :=
      (Real.sqrt_sq (div_nonneg (abs_nonneg _) hC_pos.le)).symm.trans_le
        (Real.sqrt_le_sqrt hle_inf)
    rw [div_le_iff₀ hC_pos] at hsqrt_le; dsimp [C_pos] at hsqrt_le; linarith
  intro a
  let g_shift : ℕ → EuclideanSpace ℝ (Fin n) → ℂ := fun k ζ ↦
    Complex.exp (Complex.I * (⟪a, ζ⟫_ℝ : ℂ)) *
      unitaryFourier n (neumannExtendByZero Ω (basis k)) ζ
  have hg_norm (k : ℕ) (ζ : EuclideanSpace ℝ (Fin n)) :
      ‖g_shift k ζ‖ = ‖unitaryFourier n (neumannExtendByZero Ω (basis k)) ζ‖ := by
    dsimp only [g_shift]
    rw [norm_mul, show Complex.I * (⟪a, ζ⟫_ℝ : ℂ) = (⟪a, ζ⟫_ℝ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hF_ζ (ζ : EuclideanSpace ℝ (Fin n)) : neumannSpectralRootDensity Ω basis γ ζ =
      Real.sqrt (∑ k ∈ S, (Real.sqrt (γ - TauCeti.PDE.neumannEigenvalue Ω k) *
        ‖g_shift k ζ‖) ^ 2) := by
    rw [neumannSpectralRootDensity_eq_sqrt_sum hn hΩ_ne hK basis γ ζ]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun k hk ↦ ?_)
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hk
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hk.le), hg_norm k ζ]
  let a_k : ℕ → ℝ := fun k ↦ Real.sqrt (γ - TauCeti.PDE.neumannEigenvalue Ω k) * ‖g_shift k ξ‖
  let b_k : ℕ → ℝ := fun k ↦ Real.sqrt (γ - TauCeti.PDE.neumannEigenvalue Ω k) * ‖g_shift k η‖
  have hmink : (neumannSpectralRootDensity Ω basis γ ξ -
      neumannSpectralRootDensity Ω basis γ η) ^ 2 ≤
      γ * ∑ k ∈ S, ‖g_shift k ξ - g_shift k η‖ ^ 2 := by
    rw [hF_ζ ξ, hF_ζ η]
    have hA_nn : 0 ≤ ∑ k ∈ S, a_k k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hB_nn : 0 ≤ ∑ k ∈ S, b_k k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcs := Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq S a_k b_k)
    rw [Real.sqrt_sq (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (by dsimp [a_k]; positivity) (by dsimp [b_k]; positivity)),
      Real.sqrt_mul hA_nn] at hcs
    have hsq_diff : (Real.sqrt (∑ k ∈ S, a_k k ^ 2) - Real.sqrt (∑ k ∈ S, b_k k ^ 2)) ^ 2 ≤
        ∑ k ∈ S, (a_k k - b_k k) ^ 2 := by
      have hid : ∑ k ∈ S, (a_k k - b_k k) ^ 2 =
          (∑ k ∈ S, a_k k ^ 2) + (∑ k ∈ S, b_k k ^ 2) - 2 * ∑ k ∈ S, a_k k * b_k k := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hsq_lhs : (Real.sqrt (∑ k ∈ S, a_k k ^ 2) - Real.sqrt (∑ k ∈ S, b_k k ^ 2)) ^ 2 =
          (∑ k ∈ S, a_k k ^ 2) + (∑ k ∈ S, b_k k ^ 2) -
            2 * (Real.sqrt (∑ k ∈ S, a_k k ^ 2) * Real.sqrt (∑ k ∈ S, b_k k ^ 2)) := by
        nlinarith [Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
      linarith
    refine hsq_diff.trans ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hk; dsimp only [a_k, b_k]
    rw [← mul_sub, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hk.le), ← sq_abs (‖g_shift k ξ‖ - _)]
    exact mul_le_mul (sub_le_self γ (TauCeti.PDE.neumannEigenvalue_nonneg Ω k))
      (pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2) (sq_nonneg _) hγ_pos.le
  -- Bound `∑_{k ∈ S} ‖g_shift k ξ - g_shift k η‖^2` by Bessel's inequality on `L^2(Ω)`.
  have hshift_bessel : ∑ k ∈ S, ‖g_shift k ξ - g_shift k η‖ ^ 2 ≤
      (2 * Real.pi) ^ (-(n : ℝ)) *
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖x - a‖ ^ 2) * dist ξ η ^ 2 := by
    let c_fn : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      Real.cos ⟪x - a, ξ⟫_ℝ - Real.cos ⟪x - a, η⟫_ℝ
    let s_fn : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      -Real.sin ⟪x - a, ξ⟫_ℝ + Real.sin ⟪x - a, η⟫_ℝ
    have hdiff_eq (k : ℕ) :
        ‖g_shift k ξ - g_shift k η‖ ^ 2 =
          (2 * Real.pi) ^ (-(n : ℝ)) *
            ‖∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
              (((c_fn x : ℂ) + (s_fn x : ℂ) * Complex.I) *
                ((basis k : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ))‖ ^ 2 := by
      have hg_int (ζ : EuclideanSpace ℝ (Fin n)) :
          g_shift k ζ = (((2 * Real.pi : ℝ) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) *
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
              Complex.exp (-Complex.I * (⟪x - a, ζ⟫_ℝ : ℂ)) *
                ((basis k : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ) := by
        dsimp only [g_shift]
        rw [unitaryFourier_neumannExtendByZero_eq_setIntegral Ω (basis k) ζ, ← mul_assoc,
          mul_comm (Complex.exp _) _, mul_assoc, ← integral_const_mul]
        congr 1; refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
        rw [← mul_assoc, ← Complex.exp_add]; congr 2; rw [inner_sub_left]; push_cast; ring
      have hint_ζ (ζ : EuclideanSpace ℝ (Fin n)) : IntegrableOn
          (fun x ↦ Complex.exp (-Complex.I * (⟪x - a, ζ⟫_ℝ : ℂ)) *
            ((basis k : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ))
          (Ω : Set (EuclideanSpace ℝ (Fin n))) volume := by
        have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
          ⟨by simpa using hΩ_bd.measure_lt_top⟩
        have hb1 : Integrable (basis k : EuclideanSpace ℝ (Fin n) → ℝ)
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
          (Lp.memLp (basis k)).integrable one_le_two
        refine hb1.norm.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
        · have hexp_c : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
              Complex.exp (-Complex.I * (⟪x - a, ζ⟫_ℝ : ℂ)) :=
            Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp
                ((continuous_id.sub continuous_const).inner continuous_const)))
          exact hexp_c.aestronglyMeasurable.mul hb1.ofReal.aestronglyMeasurable
        · rw [norm_mul, show -Complex.I * (⟪x - a, ζ⟫_ℝ : ℂ) =
              ((-⟪x - a, ζ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
      rw [hg_int ξ, hg_int η, ← mul_sub, ← integral_sub (hint_ζ ξ) (hint_ζ η),
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        mul_pow, ← Real.rpow_natCast ((2 * Real.pi) ^ (-((n : ℝ) / 2))) 2,
        ← Real.rpow_mul (by positivity),
        show -((n : ℝ) / 2) * ((2 : ℕ) : ℝ) = -(n : ℝ) by push_cast; ring]
      congr 1; refine congrArg (fun z : ℂ ↦ ‖z‖ ^ 2)
        (setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_)
      have hexp (ζ : EuclideanSpace ℝ (Fin n)) :
          Complex.exp (-Complex.I * (⟪x - a, ζ⟫_ℝ : ℂ)) =
            (Real.cos ⟪x - a, ζ⟫_ℝ : ℂ) - (Real.sin ⟪x - a, ζ⟫_ℝ : ℂ) * Complex.I := by
        rw [show -Complex.I * (⟪x - a, ζ⟫_ℝ : ℂ) = ((-⟪x - a, ζ⟫_ℝ : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
          Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
      dsimp only [c_fn, s_fn]; rw [hexp ξ, hexp η]; push_cast; ring
    simp_rw [hdiff_eq, ← Finset.mul_sum]
    have hc_cont : Continuous c_fn :=
      (Real.continuous_cos.comp ((continuous_id.sub continuous_const).inner continuous_const)).sub
        (Real.continuous_cos.comp ((continuous_id.sub continuous_const).inner continuous_const))
    have hs_cont : Continuous s_fn :=
      (Real.continuous_sin.comp
        ((continuous_id.sub continuous_const).inner continuous_const)).neg.add
        (Real.continuous_sin.comp ((continuous_id.sub continuous_const).inner continuous_const))
    have hbessel := bessel_setIntegral_neumann_le hΩ_bd basis S hc_cont hs_cont
    have htrig_le : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (c_fn x ^ 2 + s_fn x ^ 2) ≤
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖x - a‖ ^ 2) * dist ξ η ^ 2 := by
      rw [← integral_mul_const]
      have hint_cs : IntegrableOn (fun x ↦ c_fn x ^ 2 + s_fn x ^ 2)
          (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
        (((hc_cont.pow 2).add (hs_cont.pow 2)).continuousOn.integrableOn_compact
          hΩ_bd.isCompact_closure).mono_set subset_closure
      have hint_rhs : IntegrableOn (fun x ↦ ‖x - a‖ ^ 2 * dist ξ η ^ 2)
          (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
        ((((continuous_id.sub continuous_const).norm.pow 2).continuousOn.integrableOn_compact
          hΩ_bd.isCompact_closure).mono_set subset_closure).mul_const _
      refine setIntegral_mono_on hint_cs hint_rhs Ω.isOpen.measurableSet fun x _ ↦ ?_
      dsimp only [c_fn, s_fn]; set u : ℝ := ⟪x - a, ξ⟫_ℝ; set v : ℝ := ⟪x - a, η⟫_ℝ
      have htrig_id : (Real.cos u - Real.cos v) ^ 2 + (-Real.sin u + Real.sin v) ^ 2 =
          4 * Real.sin ((u - v) / 2) ^ 2 := by
        have h1 : (Real.cos u - Real.cos v) ^ 2 + (-Real.sin u + Real.sin v) ^ 2 =
            (Real.cos u ^ 2 + Real.sin u ^ 2) + (Real.cos v ^ 2 + Real.sin v ^ 2) -
              2 * (Real.cos u * Real.cos v + Real.sin u * Real.sin v) := by ring
        have hc2 : Real.cos (u - v) = 1 - 2 * Real.sin ((u - v) / 2) ^ 2 := by
          conv_lhs => rw [show u - v = 2 * ((u - v) / 2) by ring, Real.cos_two_mul', Real.cos_sq']
          ring
        rw [h1, Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, ← Real.cos_sub, hc2]; ring
      have hsin_le : 4 * Real.sin ((u - v) / 2) ^ 2 ≤ (u - v) ^ 2 := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := (u - v) / 2)) 2
        rw [sq_abs, sq_abs] at hsq; linarith
      have hcs_inn : (u - v) ^ 2 ≤ ‖x - a‖ ^ 2 * dist ξ η ^ 2 := by
        dsimp only [u, v]; rw [← inner_sub_right, dist_eq_norm, ← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (x - a) (ξ - η)) 2
      exact (htrig_id ▸ hsin_le).trans hcs_inn
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbessel.trans htrig_le) (Real.rpow_nonneg (by positivity) _)
  have htot_sq : |neumannSpectralRootDensity Ω basis γ ξ -
        neumannSpectralRootDensity Ω basis γ η| ^ 2 ≤
      (Real.sqrt γ * (2 * Real.pi) ^ (-((n : ℝ) / 2)) *
        Real.sqrt (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖x - a‖ ^ 2) * dist ξ η) ^ 2 := by
    rw [sq_abs]
    refine (hmink.trans (mul_le_mul_of_nonneg_left hshift_bessel hγ_pos.le)).trans_eq ?_
    have ha_nn : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖x - a‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hγ_pos.le, Real.sq_sqrt ha_nn,
      ← Real.rpow_natCast ((2 * Real.pi) ^ (-((n : ℝ) / 2))) 2, ← Real.rpow_mul (by positivity),
      show -((n : ℝ) / 2) * ((2 : ℕ) : ℝ) = -(n : ℝ) by push_cast; ring]; ring
  exact (Real.sqrt_sq (abs_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt htot_sq).trans_eq (Real.sqrt_sq (by positivity)))

private lemma radial_polar_integral_neumann {n : ℕ} (hn : 2 ≤ n) {g : ℝ → ℝ}
    (hg : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g ‖ξ‖) volume) :
    IntegrableOn (fun r ↦ (n : ℝ) * unitBallVolume n * r ^ (n - 1) * g r) (Ioi (0 : ℝ)) ∧
      ∫ ξ : EuclideanSpace ℝ (Fin n), g ‖ξ‖ =
        ∫ r in Ioi (0 : ℝ), (n : ℝ) * unitBallVolume n * r ^ (n - 1) * g r := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ)
      (by simp only [finrank_euclideanSpace, Fintype.card_fin]; omega)
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    simp only [finrank_euclideanSpace, Fintype.card_fin]
  have hsphere_vol : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ =
      (n : ℝ) * unitBallVolume n := by
    have h := TauCeti.integral_Ioo_pow_mul_toSphere_real_univ
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (R := 1)
    rw [hfinrank] at h
    have hint_pow : (∫ s in Ioo (0 : ℝ) 1, s ^ (n - 1)) = 1 / (n : ℝ) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        integral_pow, show n - 1 + 1 = n by omega, one_pow, zero_pow (by omega : n ≠ 0),
        sub_zero, Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
    rw [hint_pow, ← unitBallVolume_def] at h
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp at h ⊢; linarith
  have hint_rad : IntegrableOn
      (fun r ↦ (n : ℝ) * unitBallVolume n * r ^ (n - 1) * g r) (Ioi (0 : ℝ)) := by
    have h1 := (MeasureTheory.integrable_fun_norm_addHaar
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (f := g)).1 hg
    rw [hfinrank] at h1
    have h1' : IntegrableOn (fun r ↦ r ^ (n - 1) * g r) (Ioi (0 : ℝ)) := by
      simpa only [smul_eq_mul] using h1
    exact IntegrableOn.congr_fun (h1'.const_mul ((n : ℝ) * unitBallVolume n))
      (fun r _ ↦ by ring) measurableSet_Ioi
  refine ⟨hint_rad, ?_⟩
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hg, hfinrank]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr_pos : 0 < r := hr
  have hsphere : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      g ‖r • (u : EuclideanSpace ℝ (Fin n))‖ = g r := fun u ↦ by
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_eq_of_mem_sphere u, mul_one]
  simp_rw [hsphere]
  rw [integral_const, hsphere_vol, smul_eq_mul, smul_eq_mul]
  ring

private lemma kroger_combine_algebra {w V P c d e f J₁ : ℝ}
    (hP : P ≠ 0) (hc : c + 2 ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) :
    (w * V / P) * (2 * (d * e) / (c + 2)) * (1 + (c * (c + 2) / 3) * (J₁ ^ 4 / (e * f))) =
      (w * V / P) * (2 * (d * e) / (c + 2)) +
        (c * V * w / (3 * P)) * d * (2 * J₁ ^ 4 / f) := by
  field_simp

private lemma kroger_radial_part1_ge {n : ℕ} (hn : 2 ≤ n)
    {V γ : ℝ} (hV : 0 < V) (hγ : 0 < γ) {ψ : ℝ → ℝ}
    (hf_int1 : IntervalIntegrable
      (fun r ↦ (n : ℝ) * unitBallVolume n * r ^ (n - 1) * ψ r ^ 2) volume 0 (Real.sqrt γ))
    (hφ_le_ψ : ∀ {r : ℝ}, 0 ≤ r →
      (2 * Real.pi) ^ (-((n : ℝ) / 2)) * Real.sqrt V * Real.sqrt (max 0 (γ - r ^ 2)) ≤ ψ r) :
    (unitBallVolume n * V / (2 * Real.pi) ^ n) *
        (2 * γ ^ (1 + (n : ℝ) / 2) / ((n : ℝ) + 2)) ≤
      ∫ r in (0 : ℝ)..Real.sqrt γ, (n : ℝ) * unitBallVolume n * r ^ (n - 1) * ψ r ^ 2 := by
  have hω_pos : 0 < unitBallVolume n := unitBallVolume_pos n
  let g₁ : ℝ → ℝ := fun r ↦
    (n : ℝ) * unitBallVolume n * r ^ (n - 1) * ((2 * Real.pi) ^ (-(n : ℝ)) * V * (γ - r ^ 2))
  have hg₁_cont : Continuous g₁ :=
    ((continuous_const.mul (continuous_pow (n - 1))).mul
      (continuous_const.mul (continuous_const.sub (continuous_pow 2))))
  have hg₁_le : ∀ r ∈ Icc (0 : ℝ) (Real.sqrt γ),
      g₁ r ≤ (n : ℝ) * unitBallVolume n * r ^ (n - 1) * ψ r ^ 2 := fun r hr ↦ by
    have hr_sq : r ^ 2 ≤ γ := (pow_le_pow_left₀ hr.1 hr.2 2).trans_eq (Real.sq_sqrt hγ.le)
    have hφ_sq : (2 * Real.pi) ^ (-(n : ℝ)) * V * (γ - r ^ 2) =
        ((2 * Real.pi) ^ (-((n : ℝ) / 2)) * Real.sqrt V * Real.sqrt (max 0 (γ - r ^ 2))) ^ 2 := by
      rw [max_eq_right (sub_nonneg.mpr hr_sq), mul_pow, mul_pow,
        Real.sq_sqrt hV.le, Real.sq_sqrt (sub_nonneg.mpr hr_sq),
        ← Real.rpow_natCast ((2 * Real.pi) ^ (-((n : ℝ) / 2))) 2,
        ← Real.rpow_mul (by positivity),
        show -((n : ℝ) / 2) * ((2 : ℕ) : ℝ) = -(n : ℝ) by push_cast; ring]
    have hsq_le := pow_le_pow_left₀ (by positivity) (hφ_le_ψ hr.1) 2
    dsimp only [g₁]; rw [hφ_sq]
    exact mul_le_mul_of_nonneg_left hsq_le (mul_nonneg (by positivity) (pow_nonneg hr.1 (n - 1)))
  have hmono1 := intervalIntegral.integral_mono_on (μ := volume) (Real.sqrt_pos.mpr hγ).le
    (hg₁_cont.intervalIntegrable _ _) hf_int1 hg₁_le
  let G₁ : ℝ → ℝ := fun r ↦ (unitBallVolume n * V / (2 * Real.pi) ^ n) *
    (γ * r ^ n - (n : ℝ) / ((n : ℝ) + 2) * r ^ (n + 2))
  have hG₁_deriv : ∀ r : ℝ, HasDerivAt G₁ (g₁ r) r := fun r ↦ by
    have hd_a : HasDerivAt (fun x : ℝ ↦ γ * x ^ n) ((n : ℝ) * γ * r ^ (n - 1)) r := by
      convert ((hasDerivAt_pow n r).const_mul γ) using 1; ring
    have hd_b : HasDerivAt (fun x : ℝ ↦ (n : ℝ) / ((n : ℝ) + 2) * x ^ (n + 2))
        ((n : ℝ) * r ^ (n + 1)) r := by
      convert ((hasDerivAt_pow (n + 2) r).const_mul ((n : ℝ) / ((n : ℝ) + 2))) using 1
      have : n + 2 - 1 = n + 1 := by omega
      rw [this]; push_cast; rw [← mul_assoc, div_mul_cancel₀ _ (by positivity : (n : ℝ) + 2 ≠ 0)]
    have hd_sub := ((hd_a.sub hd_b).const_mul (unitBallVolume n * V / (2 * Real.pi) ^ n))
    refine (hd_sub.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp only [g₁]
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast,
      show r ^ (n + 1) = r ^ (n - 1) * r ^ 2 by rw [← pow_add]; congr 1; omega]
    simp only [div_eq_mul_inv]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hG₁_deriv r)
    (hg₁_cont.intervalIntegrable _ _)] at hmono1
  refine (le_of_eq ?_).trans hmono1
  dsimp only [G₁]
  rw [zero_pow (by omega : n ≠ 0), zero_pow (by omega : n + 2 ≠ 0), mul_zero, mul_zero,
    sub_zero, mul_zero, sub_zero, Real.rpow_add hγ, Real.rpow_one]
  have hsq_n : Real.sqrt γ ^ n = γ ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ n, ← Real.rpow_mul hγ.le]; congr 1; ring
  have hsq_n2 : Real.sqrt γ ^ (n + 2) = γ * γ ^ ((n : ℝ) / 2) := by
    rw [pow_add, hsq_n, Real.sq_sqrt hγ.le, mul_comm]
  rw [hsq_n, hsq_n2]; congr 1
  rw [div_eq_iff (by positivity : (n : ℝ) + 2 ≠ 0), sub_mul,
    mul_right_comm ((n : ℝ) / ((n : ℝ) + 2)),
    div_mul_cancel₀ _ (by positivity : (n : ℝ) + 2 ≠ 0)]; ring

private lemma kroger_radial_part2_ge {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hV_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hI_pos : 0 < momentOfInertia Ω) {γ : ℝ} (hγ : 0 < γ) {ψ : ℝ → ℝ}
    (hf_int2 : IntervalIntegrable
      (fun r ↦ (n : ℝ) * unitBallVolume n * r ^ (n - 1) * ψ r ^ 2) volume
      (Real.sqrt γ) (Real.sqrt (4 * inertiaRatioJ1 Ω ^ 2 + γ)))
    (hψ_ge_cone : ∀ {r : ℝ},
      γ / Real.sqrt (4 * inertiaRatioJ1 Ω ^ 2 + γ) ≤ r →
      r ≤ Real.sqrt (4 * inertiaRatioJ1 Ω ^ 2 + γ) →
      (Real.sqrt γ * (2 * Real.pi) ^ (-((n : ℝ) / 2)) * Real.sqrt (momentOfInertia Ω)) *
        (Real.sqrt (4 * inertiaRatioJ1 Ω ^ 2 + γ) - r) ≤ ψ r) :
    ((n : ℝ) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * unitBallVolume n /
        (3 * (2 * Real.pi) ^ n)) *
        γ ^ (((n : ℝ) + 1) / 2) *
        (2 * inertiaRatioJ1 Ω ^ 4 / (4 * inertiaRatioJ1 Ω ^ 2 + γ) ^ ((3 : ℝ) / 2)) ≤
      ∫ r in Real.sqrt γ..Real.sqrt (4 * inertiaRatioJ1 Ω ^ 2 + γ),
        (n : ℝ) * unitBallVolume n * r ^ (n - 1) * ψ r ^ 2 := by
  set V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hω_pos : 0 < unitBallVolume n := unitBallVolume_pos n
  set J₁ : ℝ := inertiaRatioJ1 Ω
  have hJ₁_pos : 0 < J₁ := by
    dsimp only [J₁]; rw [inertiaRatioJ1_def]
    exact div_pos (Real.sqrt_pos.mpr hV_pos) (mul_pos two_pos (Real.sqrt_pos.mpr hI_pos))
  set K_N : ℝ := Real.sqrt γ * (2 * Real.pi) ^ (-((n : ℝ) / 2)) * Real.sqrt (momentOfInertia Ω)
  have hKN_pos : 0 < K_N := by dsimp [K_N]; positivity
  set r₁ : ℝ := Real.sqrt (4 * J₁ ^ 2 + γ)
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr (by positivity)
  have hsqrtγ_lt_r₁ : Real.sqrt γ < r₁ :=
    Real.sqrt_lt_sqrt hγ.le (by linarith [sq_pos_of_pos hJ₁_pos])
  have hr₀_lt_sqrtγ : γ / r₁ < Real.sqrt γ := by
    rw [div_lt_iff₀ hr₁_pos]
    calc γ = Real.sqrt γ * Real.sqrt γ := (Real.mul_self_sqrt hγ.le).symm
      _ < Real.sqrt γ * r₁ := mul_lt_mul_of_pos_left hsqrtγ_lt_r₁ (Real.sqrt_pos.mpr hγ)
  let C₂ : ℝ := (n : ℝ) * unitBallVolume n * Real.sqrt γ ^ (n - 1) * K_N ^ 2
  let g₂ : ℝ → ℝ := fun r ↦ C₂ * (r₁ - r) ^ 2
  have hg₂_cont : Continuous g₂ :=
    continuous_const.mul ((continuous_const.sub continuous_id).pow 2)
  have hg₂_le : ∀ r ∈ Icc (Real.sqrt γ) r₁,
      g₂ r ≤ (n : ℝ) * unitBallVolume n * r ^ (n - 1) * ψ r ^ 2 := fun r hr ↦ by
    have hcone := hψ_ge_cone (hr₀_lt_sqrtγ.le.trans hr.1) hr.2
    have hcone_sq : K_N ^ 2 * (r₁ - r) ^ 2 ≤ ψ r ^ 2 := by
      simpa only [mul_pow] using
        pow_le_pow_left₀ (mul_nonneg hKN_pos.le (sub_nonneg.mpr hr.2)) hcone 2
    have hr_pow : Real.sqrt γ ^ (n - 1) ≤ r ^ (n - 1) :=
      pow_le_pow_left₀ (Real.sqrt_nonneg γ) hr.1 (n - 1)
    dsimp only [g₂, C₂]
    calc (n : ℝ) * unitBallVolume n * Real.sqrt γ ^ (n - 1) * K_N ^ 2 * (r₁ - r) ^ 2
        = ((n : ℝ) * unitBallVolume n * Real.sqrt γ ^ (n - 1)) *
            (K_N ^ 2 * (r₁ - r) ^ 2) := by ring
      _ ≤ ((n : ℝ) * unitBallVolume n * r ^ (n - 1)) * (ψ r ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hr_pow (by positivity)) hcone_sq
          (mul_nonneg (sq_nonneg K_N) (sq_nonneg _))
          (mul_nonneg (by positivity) (pow_nonneg ((Real.sqrt_nonneg γ).trans hr.1) _))
  have hmono2 := intervalIntegral.integral_mono_on (μ := volume) hsqrtγ_lt_r₁.le
    (hg₂_cont.intervalIntegrable _ _) hf_int2 hg₂_le
  let G₂ : ℝ → ℝ := fun r ↦ -(C₂ / 3) * (r₁ - r) ^ 3
  have hG₂_deriv : ∀ r : ℝ, HasDerivAt G₂ (g₂ r) r := fun r ↦ by
    have hsub : HasDerivAt (fun x : ℝ ↦ r₁ - x) (-1) r := (hasDerivAt_id r).const_sub r₁
    have hd3 := ((hasDerivAt_pow 3 (r₁ - r)).comp r hsub).const_mul (-(C₂ / 3))
    refine (hd3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp only [g₂]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hG₂_deriv r)
    (hg₂_cont.intervalIntegrable _ _),
    show G₂ r₁ - G₂ (Real.sqrt γ) = (C₂ / 3) * (r₁ - Real.sqrt γ) ^ 3 by dsimp [G₂]; ring]
    at hmono2
  have hdiff_ge : 2 * J₁ ^ 2 / r₁ ≤ r₁ - Real.sqrt γ := by
    have hprod : (r₁ - Real.sqrt γ) * (r₁ + Real.sqrt γ) = 4 * J₁ ^ 2 := by
      have h1 : r₁ ^ 2 = 4 * J₁ ^ 2 + γ := Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
      nlinarith
    rw [div_le_iff₀ hr₁_pos]
    have : (r₁ - Real.sqrt γ) * (r₁ + Real.sqrt γ) ≤ (r₁ - Real.sqrt γ) * (2 * r₁) :=
      mul_le_mul_of_nonneg_left (by linarith [hsqrtγ_lt_r₁]) (sub_nonneg.mpr hsqrtγ_lt_r₁.le)
    linarith
  have hcube_ge : 8 * J₁ ^ 6 / r₁ ^ 3 ≤ (r₁ - Real.sqrt γ) ^ 3 :=
    (le_of_eq (by rw [div_pow]; ring)).trans (pow_le_pow_left₀ (by positivity) hdiff_ge 3)
  refine le_trans (le_of_eq ?_)
    ((mul_le_mul_of_nonneg_left hcube_ge (by dsimp [C₂]; positivity)).trans hmono2)
  dsimp only [C₂, K_N]
  have hKN_sq : (Real.sqrt γ * (2 * Real.pi) ^ (-((n : ℝ) / 2)) *
      Real.sqrt (momentOfInertia Ω)) ^ 2 = γ * momentOfInertia Ω / (2 * Real.pi) ^ n := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hγ.le, Real.sq_sqrt hI_pos.le,
      ← Real.rpow_natCast ((2 * Real.pi) ^ (-((n : ℝ) / 2))) 2, ← Real.rpow_mul (by positivity),
      show -((n : ℝ) / 2) * ((2 : ℕ) : ℝ) = -(n : ℝ) by push_cast; ring,
      Real.rpow_neg (by positivity), Real.rpow_natCast]; ring
  have hγ_pow : Real.sqrt γ ^ (n - 1) * γ = γ ^ (((n : ℝ) + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ (n - 1), ← Real.rpow_mul hγ.le,
      ← Real.rpow_add_one hγ.ne', Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; congr 1; ring
  have hr₁_cube : r₁ ^ 3 = (4 * J₁ ^ 2 + γ) ^ ((3 : ℝ) / 2) := by
    dsimp only [r₁]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  have hIJ : momentOfInertia Ω * (4 * J₁ ^ 2) = V := by
    dsimp only [J₁, V]
    rw [inertiaRatioJ1_sq hI_pos, ← mul_assoc, mul_comm (momentOfInertia Ω) 4,
      mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hI_pos.ne')]
  rw [hKN_sq, hr₁_cube]
  have hrew_g : (n : ℝ) * unitBallVolume n * Real.sqrt γ ^ (n - 1) *
      (γ * momentOfInertia Ω / (2 * Real.pi) ^ n) / 3 *
      (8 * J₁ ^ 6 / (4 * J₁ ^ 2 + γ) ^ ((3 : ℝ) / 2)) =
      ((n : ℝ) * (momentOfInertia Ω * (4 * J₁ ^ 2)) * unitBallVolume n /
        (3 * (2 * Real.pi) ^ n)) *
      (Real.sqrt γ ^ (n - 1) * γ) * (2 * J₁ ^ 4 / (4 * J₁ ^ 2 + γ) ^ ((3 : ℝ) / 2)) := by
    simp only [div_eq_mul_inv, mul_inv_rev]; ring
  rw [hrew_g, hIJ, hγ_pow]

private lemma kroger_radial_cone_integral_ge {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hV_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hI_pos : 0 < momentOfInertia Ω)
    {γ : ℝ} (hγ : 0 < γ) {ψ : ℝ → ℝ}
    (hψ_rad_int : IntegrableOn
      (fun r ↦ (n : ℝ) * unitBallVolume n * r ^ (n - 1) * ψ r ^ 2) (Ioi (0 : ℝ)))
    (hφ_le_ψ : ∀ {r : ℝ}, 0 ≤ r →
      (2 * Real.pi) ^ (-((n : ℝ) / 2)) *
        Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) *
        Real.sqrt (max 0 (γ - r ^ 2)) ≤ ψ r)
    (hψ_ge_cone : ∀ {r : ℝ},
      γ / Real.sqrt (4 * inertiaRatioJ1 Ω ^ 2 + γ) ≤ r →
      r ≤ Real.sqrt (4 * inertiaRatioJ1 Ω ^ 2 + γ) →
      (Real.sqrt γ * (2 * Real.pi) ^ (-((n : ℝ) / 2)) * Real.sqrt (momentOfInertia Ω)) *
        (Real.sqrt (4 * inertiaRatioJ1 Ω ^ 2 + γ) - r) ≤ ψ r) :
    (unitBallVolume n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) / (2 * Real.pi) ^ n) *
        (2 * γ ^ (1 + (n : ℝ) / 2) / ((n : ℝ) + 2)) *
        (1 + ((n : ℝ) * ((n : ℝ) + 2) / 3) *
          (inertiaRatioJ1 Ω ^ 4 /
            (γ ^ ((1 : ℝ) / 2) * (4 * inertiaRatioJ1 Ω ^ 2 + γ) ^ ((3 : ℝ) / 2)))) ≤
      ∫ r in Ioi (0 : ℝ), (n : ℝ) * unitBallVolume n * r ^ (n - 1) * ψ r ^ 2 := by
  have hω_pos : 0 < unitBallVolume n := unitBallVolume_pos n
  have hJ₁_pos : 0 < inertiaRatioJ1 Ω := by
    rw [inertiaRatioJ1_def]
    exact div_pos (Real.sqrt_pos.mpr hV_pos) (mul_pos two_pos (Real.sqrt_pos.mpr hI_pos))
  set r₁ : ℝ := Real.sqrt (4 * inertiaRatioJ1 Ω ^ 2 + γ)
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr (by positivity)
  have hsqrtγ_lt_r₁ : Real.sqrt γ < r₁ :=
    Real.sqrt_lt_sqrt hγ.le (by linarith [sq_pos_of_pos hJ₁_pos])
  let f_rad : ℝ → ℝ := fun r ↦ (n : ℝ) * unitBallVolume n * r ^ (n - 1) * ψ r ^ 2
  have hle_Ioi : (∫ r in (0 : ℝ)..r₁, f_rad r) ≤ ∫ r in Ioi (0 : ℝ), f_rad r := by
    rw [intervalIntegral.integral_of_le hr₁_pos.le]
    refine setIntegral_mono_set hψ_rad_int
      ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ ?_) Ioc_subset_Ioi_self.eventuallySubset
    have hr_pos : 0 < r := hr; dsimp [f_rad]; positivity
  have hf_int1 : IntervalIntegrable f_rad volume 0 (Real.sqrt γ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (Real.sqrt_pos.mpr hγ).le).mpr
      (hψ_rad_int.mono_set Ioc_subset_Ioi_self)
  have hf_int2 : IntervalIntegrable f_rad volume (Real.sqrt γ) r₁ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hsqrtγ_lt_r₁.le).mpr
      (hψ_rad_int.mono_set fun r hr ↦ (Real.sqrt_pos.mpr hγ).trans hr.1)
  have hsplit_adj := intervalIntegral.integral_add_adjacent_intervals hf_int1 hf_int2
  have hint1_ge := kroger_radial_part1_ge hn hV_pos hγ hf_int1 hφ_le_ψ
  have hint2_ge := kroger_radial_part2_ge hn hV_pos hI_pos hγ hf_int2 hψ_ge_cone
  refine (le_of_eq ?_).trans ((add_le_add hint1_ge hint2_ge).trans (hsplit_adj.trans_le hle_Ioi))
  have hγ_split : γ ^ (1 + (n : ℝ) / 2) = γ ^ (((n : ℝ) + 1) / 2) * γ ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hγ]; congr 1; ring
  rw [hγ_split]
  exact kroger_combine_algebra (by positivity) (by positivity)
    (Real.rpow_pos_of_pos hγ _).ne' (by positivity)

private lemma ofReal_toReal_schwarzRearrangement_neumann {n : ℕ} (hn1 : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    {γ : ℝ} (hγ : 0 ≤ γ) (z : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal ((TauCeti.schwarzRearrangement volume
        (fun y ↦ ENNReal.ofReal (neumannSpectralRootDensity Ω basis γ y)) z).toReal) =
      TauCeti.schwarzRearrangement volume
        (fun y ↦ ENNReal.ofReal (neumannSpectralRootDensity Ω basis γ y)) z := by
  have hF_le := neumannSpectralRootDensity_le hn1 hΩ_bd hΩ_ne hK basis hγ
  refine ENNReal.ofReal_toReal (ne_top_of_le_ne_top (@ENNReal.ofReal_ne_top
    (Real.sqrt γ * (2 * Real.pi) ^ (-((n : ℝ) / 2)) *
      Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))))) ?_)
  rw [TauCeti.schwarzRearrangement_def]; refine iSup₂_le fun t ht ↦ ?_
  obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero (zero_le.trans_lt ht).ne'
  exact hy.le.trans (ENNReal.ofReal_le_ofReal (hF_le y))

private lemma neumannRieszMean_eq_radial_integral {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    {γ : ℝ} (hγ : 0 < γ) :
    IntegrableOn (fun r ↦ (n : ℝ) * unitBallVolume n * r ^ (n - 1) *
        radialRearrangementProfile n (neumannSpectralRootDensity Ω basis γ) r ^ 2) (Ioi (0 : ℝ)) ∧
      TauCeti.PDE.neumannRieszMean Ω 1 γ =
        ∫ r in Ioi (0 : ℝ), (n : ℝ) * unitBallVolume n * r ^ (n - 1) *
          radialRearrangementProfile n (neumannSpectralRootDensity Ω basis γ) r ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ)
      (by simp only [finrank_euclideanSpace, Fintype.card_fin]; omega)
  set S := (TauCeti.PDE.finite_setOf_neumannEigenvalue_lt hn1 hΩ_ne hK γ).toFinset
  let F_γ := neumannSpectralRootDensity Ω basis γ
  let ψ := radialRearrangementProfile n F_γ
  let Fstar : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦
    (TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (F_γ y)) ξ).toReal
  have hFstar_eq_ψ : ∀ ξ : EuclideanSpace ℝ (Fin n), Fstar ξ = ψ ‖ξ‖ := fun ξ ↦ by
    dsimp only [Fstar, ψ]
    rw [radialRearrangementProfile_def, ← TauCeti.schwarzRearrangementProfile_norm]
  have hF_lip := neumannSpectralRootDensity_lipschitzWith hn1 hΩ_bd hΩ_ne hK basis hγ.le
  have hk_int (k : ℕ) :
      Integrable (fun ξ ↦ ‖unitaryFourier n (neumannExtendByZero Ω (basis k)) ξ‖ ^ 2) volume :=
    (memLp_unitaryFourier_two (integrable_neumannExtendByZero_of_isBounded hΩ_bd (basis k))
      (memLp_neumannExtendByZero_two Ω (basis k))).integrable_norm_rpow two_ne_zero
      ENNReal.ofNat_ne_top |>.congr (Filter.Eventually.of_forall fun ξ ↦ by simp)
  have hFsq_fun : (fun ξ ↦ F_γ ξ ^ 2) = fun ξ ↦ ∑ k ∈ S,
      (γ - TauCeti.PDE.neumannEigenvalue Ω k) *
        ‖unitaryFourier n (neumannExtendByZero Ω (basis k)) ξ‖ ^ 2 :=
    funext (neumannSpectralRootDensity_sq hn1 hΩ_ne hK basis γ)
  have hFsq_int : Integrable (fun ξ ↦ F_γ ξ ^ 2) volume := by
    rw [hFsq_fun]; exact integrable_finsetSum S fun k _ ↦ (hk_int k).const_mul _
  have hriesz_eq_Fsq : TauCeti.PDE.neumannRieszMean Ω 1 γ = ∫ ξ, F_γ ξ ^ 2 := by
    rw [hFsq_fun, integral_finsetSum S fun k _ ↦ (hk_int k).const_mul _,
      TauCeti.PDE.neumannRieszMean_eq_sum hn1 hΩ_ne hK 1 γ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.rpow_one, integral_const_mul,
      unitaryFourier_plancherel (integrable_neumannExtendByZero_of_isBounded hΩ_bd (basis k))
        (memLp_neumannExtendByZero_two Ω (basis k)),
      integral_norm_neumannExtendByZero_sq Ω (basis k), basis.orthonormal.1 k, one_pow, mul_one]
  have hofReal_Fstar := ofReal_toReal_schwarzRearrangement_neumann hn1 hΩ_bd hΩ_ne hK basis hγ.le
  have hconv_star : ∀ ξ, (TauCeti.schwarzRearrangement volume
      (fun y ↦ ENNReal.ofReal (F_γ y)) ξ) ^ (2 : ℝ) = ENNReal.ofReal (Fstar ξ ^ 2) := fun ξ ↦ by
    rw [← hofReal_Fstar ξ,
      ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ Fstar ξ from ENNReal.toReal_nonneg) zero_le_two,
      Real.rpow_two]
  have hconv_F : ∀ ξ, ENNReal.ofReal (F_γ ξ) ^ (2 : ℝ) = ENNReal.ofReal (F_γ ξ ^ 2) := fun ξ ↦ by
    rw [ENNReal.ofReal_rpow_of_nonneg
      (show 0 ≤ F_γ ξ from neumannSpectralRootDensity_nonneg Ω basis γ ξ) zero_le_two,
      Real.rpow_two]
  have hFstar_sq_int : Integrable (fun ξ ↦ Fstar ξ ^ 2) volume := by
    have hFstar_lip := schwarzSymmetrization_lipschitzWith hF_lip
    refine ⟨(hFstar_lip.continuous.pow 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (∫⁻ ξ, ‖Fstar ξ ^ 2‖ₑ) =
        ∫⁻ ξ, (TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (F_γ y)) ξ) ^ (2 : ℝ) by
        refine lintegral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
        dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), hconv_star ξ],
      TauCeti.lintegral_rpow_schwarzRearrangement volume
        hF_lip.continuous.measurable.aemeasurable.ennreal_ofReal two_pos,
      show (∫⁻ ξ, ENNReal.ofReal (F_γ ξ) ^ (2 : ℝ)) = ∫⁻ ξ, ‖F_γ ξ ^ 2‖ₑ by
        refine lintegral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
        dsimp only; rw [hconv_F ξ, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)] ]
    exact hFsq_int.hasFiniteIntegral
  have hFsq_eq_Fstar_sq : ∫ ξ, F_γ ξ ^ 2 = ∫ ξ, Fstar ξ ^ 2 := by
    have hl := TauCeti.lintegral_rpow_schwarzRearrangement volume
      hF_lip.continuous.measurable.aemeasurable.ennreal_ofReal two_pos
    have h1 : (∫⁻ ξ, (TauCeti.schwarzRearrangement volume
        (fun y ↦ ENNReal.ofReal (F_γ y)) ξ) ^ (2 : ℝ)) = ENNReal.ofReal (∫ ξ, Fstar ξ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hFstar_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact lintegral_congr_ae (ae_of_all _ hconv_star)
    have h2 : (∫⁻ ξ, ENNReal.ofReal (F_γ ξ) ^ (2 : ℝ)) = ENNReal.ofReal (∫ ξ, F_γ ξ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hFsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact lintegral_congr_ae (ae_of_all _ hconv_F)
    rw [h1, h2] at hl
    exact ((ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)).mp hl).symm
  have hFstar_rad_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ψ ‖ξ‖ ^ 2) volume := by
    simpa only [hFstar_eq_ψ] using hFstar_sq_int
  obtain ⟨hψ_rad_int, hpolar⟩ :=
    radial_polar_integral_neumann hn (g := fun r ↦ ψ r ^ 2) hFstar_rad_int
  refine ⟨hψ_rad_int, ?_⟩
  rw [hriesz_eq_Fsq, hFsq_eq_Fstar_sq]
  simpa only [hFstar_eq_ψ] using hpolar

private lemma neumann_rearrangement_cone_bounds {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))}
    {eigvec : ℕ → TauCeti.W1p volume Ω 2}
    (hval : ∀ k, TauCeti.W1p.value (eigvec k) = basis k)
    (heig : ∀ (k : ℕ) (v : TauCeti.W1p volume Ω 2),
      TauCeti.PDE.neumannDirichletBilin Ω (eigvec k) v =
        TauCeti.PDE.neumannEigenvalue Ω k * TauCeti.PDE.neumannL2Bilin Ω (eigvec k) v)
    {γ : ℝ} (hγ : 0 < γ) :
    (∀ {r : ℝ}, 0 ≤ r →
      (2 * Real.pi) ^ (-((n : ℝ) / 2)) *
        Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) *
        Real.sqrt (max 0 (γ - r ^ 2)) ≤
        radialRearrangementProfile n (neumannSpectralRootDensity Ω basis γ) r) ∧
      (∀ {r : ℝ},
        γ / Real.sqrt (4 * inertiaRatioJ1 Ω ^ 2 + γ) ≤ r →
        r ≤ Real.sqrt (4 * inertiaRatioJ1 Ω ^ 2 + γ) →
        (Real.sqrt γ * (2 * Real.pi) ^ (-((n : ℝ) / 2)) * Real.sqrt (momentOfInertia Ω)) *
          (Real.sqrt (4 * inertiaRatioJ1 Ω ^ 2 + γ) - r) ≤
          radialRearrangementProfile n (neumannSpectralRootDensity Ω basis γ) r) := by
  have hn1 : 1 ≤ n := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ)
      (by simp only [finrank_euclideanSpace, Fintype.card_fin]; omega)
  set V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ_bd.measure_lt_top.ne
  have hI_pos : 0 < momentOfInertia Ω := momentOfInertia_pos hn1 hΩ_bd hΩ_ne
  set J₁ : ℝ := inertiaRatioJ1 Ω
  have hJ₁_pos : 0 < J₁ := by
    dsimp only [J₁]; rw [inertiaRatioJ1_def]
    exact div_pos (Real.sqrt_pos.mpr hV_pos) (mul_pos two_pos (Real.sqrt_pos.mpr hI_pos))
  let F_γ := neumannSpectralRootDensity Ω basis γ
  let ψ := radialRearrangementProfile n F_γ
  let Fstar : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦
    (TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (F_γ y)) ξ).toReal
  have hFstar_eq_ψ : ∀ ξ : EuclideanSpace ℝ (Fin n), Fstar ξ = ψ ‖ξ‖ := fun ξ ↦ by
    dsimp only [Fstar, ψ]
    rw [radialRearrangementProfile_def, ← TauCeti.schwarzRearrangementProfile_norm]
  have hofReal_Fstar := ofReal_toReal_schwarzRearrangement_neumann hn1 hΩ_bd hΩ_ne hK basis hγ.le
  let φ_rad : ℝ → ℝ := fun r ↦
    (2 * Real.pi) ^ (-((n : ℝ) / 2)) * Real.sqrt V * Real.sqrt (max 0 (γ - r ^ 2))
  let φ_vec : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦ φ_rad ‖ξ‖
  have hφ_le_F : ∀ ξ, φ_vec ξ ≤ F_γ ξ := fun ξ ↦ by
    have hsq := Real.sqrt_le_sqrt
      (neumann_fourier_riesz_lower_bound hn1 hΩ_bd hΩ_ne hK hval heig γ ξ)
    rw [← neumannSpectralRootDensity_eq_sqrt_sum hn1 hΩ_ne hK basis γ ξ] at hsq
    refine (le_of_eq ?_).trans hsq
    dsimp only [φ_vec, φ_rad]
    rw [Real.sqrt_mul (mul_nonneg (Real.rpow_nonneg (by positivity) _) (le_max_left _ _)),
      Real.sqrt_mul (Real.rpow_nonneg (by positivity) _),
      show (2 * Real.pi) ^ (-(n : ℝ)) = ((2 * Real.pi) ^ (-((n : ℝ) / 2))) ^ 2 by
        rw [← Real.rpow_natCast ((2 * Real.pi) ^ (-((n : ℝ) / 2))) 2,
          ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring,
      Real.sqrt_sq (Real.rpow_nonneg (by positivity) _)]; ring
  have hφ_cont : Continuous φ_vec :=
    (continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_const.max (continuous_const.sub (continuous_norm.pow 2)))))
  have hφ_anti : ∀ x y : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ ‖y‖ → φ_vec y ≤ φ_vec x := by
    intro x y hxy; dsimp only [φ_vec, φ_rad]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (max_le_max_left 0 ?_)) (by positivity)
    exact sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg x) hxy 2) γ
  have hφ_le_Fstar : ∀ ξ, φ_vec ξ ≤ Fstar ξ := fun ξ ↦ by
    have hmono := TauCeti.schwarzRearrangement_mono volume
      (fun y ↦ ENNReal.ofReal_le_ofReal (hφ_le_F y)) ξ
    rw [MeasureTheory.schwarzRearrangement_eq_of_radial_antitone hφ_cont hφ_anti ξ,
      ← hofReal_Fstar ξ] at hmono
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hmono
  have hφ_le_ψ : ∀ {r : ℝ}, 0 ≤ r → φ_rad r ≤ ψ r := fun {r} hr ↦ by
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg e₀), ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_single_left]; simp [e₀, EuclideanSpace.single]
    have hnorm : ‖r • e₀‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr, he₀_norm, mul_one]
    simpa only [φ_vec, hFstar_eq_ψ, hnorm] using hφ_le_Fstar (r • e₀)
  set K_N : ℝ := Real.sqrt γ * (2 * Real.pi) ^ (-((n : ℝ) / 2)) * Real.sqrt (momentOfInertia Ω)
  set r₁ : ℝ := Real.sqrt (4 * J₁ ^ 2 + γ)
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr (by positivity)
  set r₀ : ℝ := γ / r₁
  have hr₀_pos : 0 < r₀ := div_pos hγ hr₁_pos
  have hr₁_sub_r₀ : r₁ - r₀ = 4 * J₁ ^ 2 / r₁ := by
    dsimp only [r₀]; have hne : r₁ ≠ 0 := hr₁_pos.ne'
    have hsq : r₁ * r₁ = 4 * J₁ ^ 2 + γ := Real.mul_self_sqrt (by positivity)
    apply mul_right_cancel₀ hne
    calc (r₁ - γ / r₁) * r₁ = r₁ * r₁ - (γ / r₁) * r₁ := by ring
      _ = 4 * J₁ ^ 2 := by rw [hsq, div_mul_cancel₀ _ hne]; ring
      _ = (4 * J₁ ^ 2 / r₁) * r₁ := (div_mul_cancel₀ _ hne).symm
  have hφ_r₀ : φ_rad r₀ = K_N * (r₁ - r₀) := by
    dsimp only [φ_rad]
    have hdiff : γ - r₀ ^ 2 = 4 * J₁ ^ 2 * γ / r₁ ^ 2 := by
      have hr₁_sq : r₁ ^ 2 = 4 * J₁ ^ 2 + γ := Real.sq_sqrt (by positivity)
      have hr₁_sq_ne : r₁ ^ 2 ≠ 0 := pow_ne_zero 2 hr₁_pos.ne'
      dsimp only [r₀]; rw [div_pow, eq_div_iff hr₁_sq_ne, sub_mul, div_mul_cancel₀ _ hr₁_sq_ne,
        hr₁_sq]; ring
    rw [hdiff, max_eq_right (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_sq hJ₁_pos.le, Real.sqrt_sq hr₁_pos.le, hr₁_sub_r₀]
    have hVJ : Real.sqrt V = 2 * J₁ * Real.sqrt (momentOfInertia Ω) := by
      have h2I : 2 * Real.sqrt (momentOfInertia Ω) ≠ 0 := by positivity
      calc Real.sqrt V = J₁ * (2 * Real.sqrt (momentOfInertia Ω)) := by
            dsimp only [J₁, V]; rw [inertiaRatioJ1_def, div_mul_cancel₀ _ h2I]
        _ = 2 * J₁ * Real.sqrt (momentOfInertia Ω) := by ring
    rw [hVJ]; dsimp only [K_N]; ring
  have hψ_lip := radialRearrangementProfile_lipschitzOnWith hn
    (neumannSpectralRootDensity_lipschitzWith hn1 hΩ_bd hΩ_ne hK basis hγ.le)
  refine ⟨hφ_le_ψ, fun {r} hr₀_le _ ↦ ?_⟩
  have hdist := hψ_lip.dist_le_mul r (hr₀_pos.le.trans hr₀_le) r₀ hr₀_pos.le
  change dist (ψ r) (ψ r₀) ≤ K_N * dist r r₀ at hdist
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr₀_le)] at hdist
  have h1 : ψ r₀ - ψ r ≤ K_N * (r - r₀) :=
    (le_abs_self (ψ r₀ - ψ r)).trans (by rwa [abs_sub_comm])
  have h2 : K_N * (r₁ - r₀) ≤ ψ r₀ := hφ_r₀ ▸ hφ_le_ψ hr₀_pos.le
  linarith

/-- **Theorem 1.3 (Eq. (1.17), `BLYK_2025_.tex`
lines 357–364 & 1154–1248 — Quantitative Improved Kröger Inequality)**:
let `\Omega \subseteq \mathbb{R}^n` (`n \ge 2`) be a bounded nonempty open set such that the
variational Neumann Laplacian has discrete spectrum (`IsCompactOperator W1p.valueL`). Then for
every `\gamma > 0`,
`\sum_{k : \mu_k(\Omega) < \gamma} (\gamma - \mu_k(\Omega)) \ge
\frac{\omega(n)|\Omega|}{(2\pi)^n} \frac{2\gamma^{1 + n/2}}{n + 2}
\left(1 + \frac{n(n+2)}{3}
\frac{J_1(\Omega)^4}{\gamma^{1/2} (4 J_1(\Omega)^2 + \gamma)^{3/2}}\right)`. -/
theorem improved_kroger_riesz_mean {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))
    {γ : ℝ} (hγ : 0 < γ) :
    (unitBallVolume n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) / (2 * Real.pi) ^ n) *
        (2 * γ ^ (1 + (n : ℝ) / 2) / ((n : ℝ) + 2)) *
        (1 + ((n : ℝ) * ((n : ℝ) + 2) / 3) *
          (inertiaRatioJ1 Ω ^ 4 /
            (γ ^ ((1 : ℝ) / 2) * (4 * inertiaRatioJ1 Ω ^ 2 + γ) ^ ((3 : ℝ) / 2)))) ≤
      TauCeti.PDE.neumannRieszMean Ω 1 γ := by
  have hn1 : 1 ≤ n := by omega
  have hV_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ_bd.measure_lt_top.ne
  have hI_pos : 0 < momentOfInertia Ω := momentOfInertia_pos hn1 hΩ_bd hΩ_ne
  obtain ⟨basis, μ, eigvec, _, _, _, hval, heig_μ, hμ_eq⟩ :=
    TauCeti.PDE.exists_neumann_hilbertBasis hn1 hΩ_ne hK
  have heig : ∀ (k : ℕ) (v : TauCeti.W1p volume Ω 2),
      TauCeti.PDE.neumannDirichletBilin Ω (eigvec k) v =
        TauCeti.PDE.neumannEigenvalue Ω k * TauCeti.PDE.neumannL2Bilin Ω (eigvec k) v := by
    intro k v; rw [← hμ_eq k]; exact heig_μ k v
  obtain ⟨hψ_rad_int, hriesz_eq⟩ :=
    neumannRieszMean_eq_radial_integral hn hΩ_bd hΩ_ne hK basis hγ
  obtain ⟨hφ_le_ψ, hψ_ge_cone⟩ :=
    neumann_rearrangement_cone_bounds hn hΩ_bd hΩ_ne hK hval heig hγ
  rw [hriesz_eq]
  exact kroger_radial_cone_integral_ge hn hV_pos hI_pos hγ hψ_rad_int hφ_le_ψ hψ_ge_cone

end Papers.arxiv_2507_20330
