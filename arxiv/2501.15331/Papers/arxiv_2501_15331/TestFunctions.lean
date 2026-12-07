module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexin Pan, Peter Kritzer, Takashi Goda,
   "$L_2$-approximation using median lattice algorithms", arXiv:2501.15331,
   https://arxiv.org/abs/2501.15331, DOI: https://doi.org/10.1007/s00365-026-09763-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.KorobovSpace

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Periodic Multivariate Test Functions and Sharp Korobov Smoothness Thresholds

This module formalizes the two periodic multivariate benchmark test functions `f₁` and `f₂` from
Section 5 of Pan, Kritzer, and Goda (`arXiv:2501.15331v3` and `anc/func.m`), proving continuity and
coordinatewise `1`-periodicity on `ℝ^d`, closed-form `L²` norms, closed-form Fourier coefficients,
sharp weighted Korobov smoothness thresholds (`α < 3 / 2` for `f₁` and `α < 5 / 2` for `f₂`),
canonical `QMC.KorobovSpace d α γ` inhabitants agreeing pointwise on `ℝ^d`, and exact Parseval
`L²`-approximation error decompositions against trigonometric polynomials.

## Main declarations

- `Papers.arxiv_2501_15331.kinkFactor1D`, `Papers.arxiv_2501_15331.periodizedKinkFun`,
  `Papers.arxiv_2501_15331.integral_unitCube_norm_periodizedKinkFun_sq`,
  `Papers.arxiv_2501_15331.kinkCoeff1D`,
  `Papers.arxiv_2501_15331.fourierCoeffCube_periodizedKinkFun`: test function `f₁`, unit `L²`
  norm, and Fourier coefficients.
- `Papers.arxiv_2501_15331.summable_kinkFun_korobovProdWeight`,
  `Papers.arxiv_2501_15331.not_summable_kinkFun_korobovProdWeight`,
  `Papers.arxiv_2501_15331.summable_kinkFun_korobovProdWeight_iff`,
  `Papers.arxiv_2501_15331.periodizedKinkKorobov`,
  `Papers.arxiv_2501_15331.periodizedKinkKorobov_apply`,
  `Papers.arxiv_2501_15331.one_le_norm_periodizedKinkKorobov`: sharp `α < 3 / 2` Korobov
  membership of `f₁`.
- `Papers.arxiv_2501_15331.smoothSinFactor1D`,
  `Papers.arxiv_2501_15331.periodizedSmoothSinFun`,
  `Papers.arxiv_2501_15331.integral_unitCube_norm_periodizedSmoothSinFun_sq`,
  `Papers.arxiv_2501_15331.smoothSinCoeff1D`,
  `Papers.arxiv_2501_15331.fourierCoeffCube_periodizedSmoothSinFun`: test function `f₂`,
  closed-form `L²` norm, and Fourier coefficients.
- `Papers.arxiv_2501_15331.summable_smoothSinFun_korobovProdWeight`,
  `Papers.arxiv_2501_15331.not_summable_smoothSinFun_korobovProdWeight`,
  `Papers.arxiv_2501_15331.summable_smoothSinFun_korobovProdWeight_iff`,
  `Papers.arxiv_2501_15331.periodizedSmoothSinKorobov`,
  `Papers.arxiv_2501_15331.periodizedSmoothSinKorobov_apply`,
  `Papers.arxiv_2501_15331.norm_periodizedSmoothSinKorobov_pos`: sharp `α < 5 / 2` Korobov
  membership of `f₂`.
- `Papers.arxiv_2501_15331.integral_unitCube_norm_periodizedKinkFun_sub_trigPoly_sq`,
  `Papers.arxiv_2501_15331.integral_unitCube_norm_periodizedSmoothSinFun_sub_trigPoly_sq`: exact
  Parseval `L²`-approximation error decompositions on `[0, 1]^d`.

## Source correspondence

- `L2_approximation_median_lattice_v2.tex`: `\label{sec:numerics}`.
- `anc/func.m`: exact `L²`-norms and Fourier coefficients.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2501_15331

/-! ### 1. Shared periodicity, tensor-product integration, and Fourier series helpers -/

private lemma comp_fract_of_mem_Icc {G : ℝ → ℝ} (h01 : G 0 = G 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : G (Int.fract t) = G t := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · simpa using h01
  · rw [Int.fract_eq_self.mpr ⟨ht.1, hlt⟩]

private lemma continuous_comp_fract {G : ℝ → ℝ} (hG : Continuous G) (h01 : G 0 = G 1) :
    Continuous fun t ↦ G (Int.fract t) := by
  rw [continuous_iff_continuousAt]; intro x
  let n : ℤ := ⌊x⌋
  by_cases hx : x = (n : ℝ)
  · rw [hx, continuousAt_iff_continuous_left_right]
    have hU : Ioo ((n : ℝ) - 1) ((n : ℝ) + 1) ∈ 𝓝 (n : ℝ) :=
      Ioo_mem_nhds (by linarith) (lt_add_one (n : ℝ))
    have hcont_l : ContinuousWithinAt (fun y : ℝ ↦ G (y - (n : ℝ) + 1)) (Iic (n : ℝ)) (n : ℝ) :=
      (hG.comp ((continuous_id.sub continuous_const).add continuous_const)).continuousWithinAt
    have hcont_r : ContinuousWithinAt (fun y : ℝ ↦ G (y - (n : ℝ))) (Ici (n : ℝ)) (n : ℝ) :=
      (hG.comp (continuous_id.sub continuous_const)).continuousWithinAt
    refine ⟨hcont_l.congr_of_eventuallyEq ?_ (by simp [h01]),
      hcont_r.congr_of_eventuallyEq ?_ (by simp)⟩
    · filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with y hy1 hy2
      rcases eq_or_lt_of_le hy2 with rfl | hlt
      · simp [h01]
      · have hfl : ⌊y⌋ = n - 1 :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hy1.1], by push_cast; linarith⟩
        simp [Int.fract, hfl, sub_eq_add_neg, add_assoc, add_comm]
    · filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with y hy1 hy2
      simp [Int.fract, Int.floor_eq_iff.mpr ⟨hy2, hy1.2⟩]
  · have hcont : ContinuousAt (fun y : ℝ ↦ G (y - (n : ℝ))) x :=
      (hG.comp (continuous_id.sub continuous_const)).continuousAt
    refine hcont.congr ?_
    filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne (Int.floor_le x) (Ne.symm hx))
      (Int.lt_floor_add_one x)] with y hy
    have hfl : ⌊y⌋ = n := Int.floor_eq_iff.mpr ⟨hy.1.le, hy.2⟩
    simp [Int.fract, hfl]

private lemma restrict_unitCube_eq_pi (d : ℕ) :
    (volume : Measure (Fin d → ℝ)).restrict (QMC.unitCube d) =
      Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1) := by
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)).restrict (QMC.unitCube d) = _
  rw [QMC.unitCube_def, Measure.restrict_pi_pi]

private lemma integral_unitCube_norm_prod_sq (d : ℕ) (g : ℝ → ℝ) :
    ∫ x in QMC.unitCube d, ‖((∏ j : Fin d, g (x j) : ℝ) : ℂ)‖ ^ 2 =
      (∫ t in Icc (0 : ℝ) 1, (g t) ^ 2) ^ d := by
  have hpt : ∀ x : Fin d → ℝ,
      ‖((∏ j : Fin d, g (x j) : ℝ) : ℂ)‖ ^ 2 = ∏ j : Fin d, (g (x j)) ^ 2 := fun x ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Finset.prod_pow]
  simp_rw [hpt, restrict_unitCube_eq_pi d,
    MeasureTheory.integral_fintype_prod_eq_prod (fun _ : Fin d ↦ fun t : ℝ ↦ (g t) ^ 2),
    Finset.prod_const, Finset.card_fin]

private lemma fourierCoeffCube_prod (d : ℕ) (g : ℝ → ℝ) (h : Fin d → ℤ) :
    QMC.fourierCoeffCube (fun x : Fin d → ℝ ↦ ((∏ j : Fin d, g (x j) : ℝ) : ℂ)) h =
      ∏ j : Fin d, ∫ t in Icc (0 : ℝ) 1,
        (g t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (h j : ℂ) * (t : ℂ)) := by
  rw [QMC.fourierCoeffCube_def]
  let ϕ : Fin d → ℝ → ℂ := fun j t ↦
    (g t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (h j : ℂ) * (t : ℂ))
  have hpt : ∀ x : Fin d → ℝ, ((∏ j : Fin d, g (x j) : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin d, (h j : ℂ) * (x j : ℂ)) =
      ∏ j : Fin d, ϕ j (x j) := fun x ↦ by
    dsimp only [ϕ]; rw [Complex.ofReal_prod, Finset.prod_mul_distrib, ← Complex.exp_sum,
      Finset.mul_sum]; congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hpt]; rw [restrict_unitCube_eq_pi d, MeasureTheory.integral_fintype_prod_eq_prod ϕ]

private lemma integral_shifted_quad_mul_exp (a b c₀ c₂ : ℝ) {ω : ℂ} (hω : ω ≠ 0) :
    ∫ t in a..b, ((c₀ + c₂ * (t - 1 / 2) ^ 2 : ℝ) : ℂ) * Complex.exp (ω * (t : ℂ)) =
      Complex.exp (ω * (b : ℂ)) * (((c₀ : ℂ) + (c₂ : ℂ) * ((b : ℂ) - 1 / 2) ^ 2) / ω -
          2 * (c₂ : ℂ) * ((b : ℂ) - 1 / 2) / ω ^ 2 + 2 * (c₂ : ℂ) / ω ^ 3) -
        Complex.exp (ω * (a : ℂ)) * (((c₀ : ℂ) + (c₂ : ℂ) * ((a : ℂ) - 1 / 2) ^ 2) / ω -
          2 * (c₂ : ℂ) * ((a : ℂ) - 1 / 2) / ω ^ 2 + 2 * (c₂ : ℂ) / ω ^ 3) := by
  let G : ℝ → ℂ := fun t ↦ Complex.exp (ω * (t : ℂ)) *
    (((c₀ : ℂ) + (c₂ : ℂ) * ((t : ℂ) - 1 / 2) ^ 2) / ω -
      2 * (c₂ : ℂ) * ((t : ℂ) - 1 / 2) / ω ^ 2 + 2 * (c₂ : ℂ) / ω ^ 3)
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt G
      (((c₀ + c₂ * (t - 1 / 2) ^ 2 : ℝ) : ℂ) * Complex.exp (ω * (t : ℂ))) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ ω * (s : ℂ)) ω t := by
      simpa [Complex.real_smul, one_smul, mul_comm] using (hasDerivAt_id t).smul_const ω
    have hu : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t := (hasDerivAt_id t).sub_const (1 / 2)
    have hp1 := (((hu.pow 2).const_mul c₂).const_add c₀).congr_deriv
      (show c₂ * (2 * (t - 1 / 2) ^ (2 - 1) * 1) = 2 * c₂ * (t - 1 / 2) by ring)
    have hp2 := (hu.const_mul (2 * c₂)).congr_deriv (mul_one (2 * c₂))
    have hq1 : HasDerivAt (fun s : ℝ ↦ ((c₀ : ℂ) + (c₂ : ℂ) * ((s : ℂ) - 1 / 2) ^ 2) / ω)
        (2 * (c₂ : ℂ) * ((t : ℂ) - 1 / 2) / ω) t :=
      ((hp1.smul_const (1 / ω)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        simp [Complex.real_smul, div_eq_mul_inv])).congr_deriv
        (by simp [Complex.real_smul, div_eq_mul_inv])
    have hq2 : HasDerivAt (fun s : ℝ ↦ 2 * (c₂ : ℂ) * ((s : ℂ) - 1 / 2) / ω ^ 2)
        (2 * (c₂ : ℂ) / ω ^ 2) t :=
      ((hp2.smul_const (1 / ω ^ 2)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        simp [Complex.real_smul, div_eq_mul_inv])).congr_deriv
        (by simp [Complex.real_smul, div_eq_mul_inv])
    refine ((hlin.cexp.mul ((hq1.sub hq2).add_const (2 * (c₂ : ℂ) / ω ^ 3))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · dsimp only [G, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
    · simp only [Pi.sub_apply]; push_cast; field_simp [hω]; ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous fun t : ℝ ↦
    ((c₀ + c₂ * (t - 1 / 2) ^ 2 : ℝ) : ℂ) * Complex.exp (ω * (t : ℂ))).intervalIntegrable _ _)

private def finConsEquiv (n : ℕ) : ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ) where
  toFun p := Fin.cons p.1 p.2
  invFun h := (h 0, Fin.tail h)
  left_inv _ := by simp
  right_inv h := by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i

private lemma summable_pi_prod_nonneg {d : ℕ} (g : Fin d → ℤ → ℝ)
    (hg_nn : ∀ j k, 0 ≤ g j k) (hg_sum : ∀ j, Summable (g j)) :
    Summable fun h : Fin d → ℤ ↦ ∏ j : Fin d, g j (h j) := by
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    have hs_pair := Summable.mul_of_nonneg (hg_sum 0)
      (ih (fun i ↦ g i.succ) (fun i ↦ hg_nn i.succ) (fun i ↦ hg_sum i.succ)) (hg_nn 0)
      (fun h' ↦ Finset.prod_nonneg fun i _ ↦ hg_nn i.succ (h' i))
    exact (finConsEquiv n).summable_iff.mp (hs_pair.congr fun p ↦ by
      simpa [finConsEquiv] using (Fin.prod_univ_succ fun j ↦ g j (finConsEquiv n p j)).symm)

private lemma tsum_pi_prod_complex {d : ℕ} (ψ : Fin d → ℤ → ℂ)
    (hψ : ∀ j, Summable fun k : ℤ ↦ ‖ψ j k‖) :
    (∑' h : Fin d → ℤ, ∏ j : Fin d, ψ j (h j)) = ∏ j : Fin d, ∑' k : ℤ, ψ j k := by
  induction d with
  | zero => rw [tsum_fintype]; simp
  | succ n ih =>
    have hs_tail : Summable fun h' : Fin n → ℤ ↦ ‖∏ i : Fin n, ψ i.succ (h' i)‖ := by
      simpa only [norm_prod] using summable_pi_prod_nonneg (fun i k ↦ ‖ψ i.succ k‖)
        (fun _ _ ↦ norm_nonneg _) (fun i ↦ hψ i.succ)
    rw [← (finConsEquiv n).tsum_eq]
    simp_rw [show ∀ p : ℤ × (Fin n → ℤ), (∏ j : Fin (n + 1), ψ j (finConsEquiv n p j)) =
      ψ 0 p.1 * ∏ i : Fin n, ψ i.succ (p.2 i) from fun p ↦ by
      simpa [finConsEquiv] using Fin.prod_univ_succ fun j ↦ ψ j (finConsEquiv n p j)]
    rw [← tsum_mul_tsum_of_summable_norm (hψ 0) hs_tail,
      ih (fun i ↦ ψ i.succ) (fun i ↦ hψ i.succ), Fin.prod_univ_succ]

private lemma tsum_fourier_1D_eq {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_per : Function.Periodic g 1) {c₁ : ℤ → ℂ}
    (hc₁ : ∀ k : ℤ, ∫ t in Icc (0 : ℝ) 1,
      (g t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) = c₁ k)
    (hsum : Summable fun k : ℤ ↦ ‖c₁ k‖) (t : ℝ) :
    (∑' k : ℤ, c₁ k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) = (g t : ℂ) := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hperC : Function.Periodic (fun u : ℝ ↦ (g u : ℂ)) 1 :=
    fun u ↦ congrArg Complex.ofReal (hg_per u)
  let G : C(AddCircle (1 : ℝ), ℂ) := ⟨Function.Periodic.lift hperC,
    continuous_coinduced_dom.mpr (Complex.continuous_ofReal.comp hg_cont)⟩
  have hcoeff : fourierCoeff G = c₁ := by
    ext k; rw [fourierCoeff_eq_intervalIntegral G k 0, zero_add, div_one, one_smul,
      intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, ← hc₁ k]
    refine setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
    change @fourier (1 : ℝ) (-k) (u : AddCircle (1 : ℝ)) * Function.Periodic.lift hperC u = _
    rw [Function.Periodic.lift_coe, fourier_coe_apply, Int.cast_neg, Complex.ofReal_one, div_one,
      mul_comm]; congr 2; ring
  have hpt := has_pointwise_sum_fourier_series_of_summable
    (Summable.of_norm (hcoeff.symm ▸ hsum)) (t : AddCircle (1 : ℝ))
  have hterm : (fun k : ℤ ↦ fourierCoeff G k • @fourier (1 : ℝ) k (t : AddCircle (1 : ℝ))) =
      fun k : ℤ ↦ c₁ k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) := by
    ext k; rw [hcoeff, smul_eq_mul, fourier_coe_apply, Complex.ofReal_one, div_one]
  rw [hterm] at hpt; exact hpt.tsum_eq.trans (Function.Periodic.lift_coe hperC t)

private lemma ofCoeff_prod_apply {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_per : Function.Periodic g 1) {c₁ : ℤ → ℂ}
    (hc₁ : ∀ k : ℤ, ∫ t in Icc (0 : ℝ) 1,
      (g t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) = c₁ k)
    (hsum₁ : Summable fun k : ℤ ↦ ‖c₁ k‖)
    (hc : Summable fun h : Fin d → ℤ ↦ ‖∏ j : Fin d, c₁ (h j)‖ ^ 2 * QMC.korobovProdWeight α γ h)
    (x : Fin d → ℝ) :
    QMC.KorobovSpace.ofCoeff (fun h : Fin d → ℤ ↦ ∏ j : Fin d, c₁ (h j)) hc x =
      ((∏ j : Fin d, g (x j) : ℝ) : ℂ) := by
  rw [QMC.KorobovSpace.apply_eq_tsum]
  let ψ : Fin d → ℤ → ℂ := fun j k ↦
    c₁ k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x j : ℂ))
  have hψ_eq : ∀ h : Fin d → ℤ,
      (QMC.KorobovSpace.ofCoeff (fun h' : Fin d → ℤ ↦ ∏ j : Fin d, c₁ (h' j)) hc).coeff h *
        QMC.fourierBasisFun h x = ∏ j : Fin d, ψ j (h j) := fun h ↦ by
    dsimp only [ψ]; rw [QMC.KorobovSpace.coeff_ofCoeff, QMC.fourierBasisFun_def,
      Finset.prod_mul_distrib, ← Complex.exp_sum, Finset.mul_sum]
    congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hψ_sum : ∀ j : Fin d, Summable fun k : ℤ ↦ ‖ψ j k‖ := fun j ↦ hsum₁.congr fun k ↦ by
    dsimp only [ψ]; rw [norm_mul, show (2 * Real.pi * Complex.I * (k : ℂ) * (x j : ℂ)) =
      ((2 * Real.pi * (k : ℝ) * x j : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  simp_rw [hψ_eq]; rw [tsum_pi_prod_complex ψ hψ_sum, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun j _ ↦ tsum_fourier_1D_eq hg_cont hg_per hc₁ hsum₁ (x j)

private lemma norm_toL2_sq_eq_integral_unitCube {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hα : 1 / 2 < α) (hγ : ∀ j, 0 < γ j) (f : QMC.KorobovSpace d α γ) :
    ‖QMC.KorobovSpace.toL2 f‖ ^ 2 = ∫ x in QMC.unitCube d, ‖f x‖ ^ 2 := by
  have h := QMC.KorobovSpace.integral_unitCube_norm_sub_trigPoly_sq hα hγ f ∅ 0
  have htp : QMC.trigPolyLp (∅ : Finset (Fin d → ℤ)) 0 = 0 := by
    rw [QMC.trigPolyLp_def, Finset.sum_empty]
  simpa [QMC.trigPoly_empty, htp] using h.symm

private lemma integral_unitCube_sub_trigPoly_sq_of_korobov {d : ℕ} {F : (Fin d → ℝ) → ℂ}
    {c₁ : ℤ → ℂ} (f : QMC.KorobovSpace d 1 (fun _ ↦ 1)) (hf : ∀ x, f x = F x)
    (hc : ∀ h, f.coeff h = ∏ j : Fin d, c₁ (h j))
    (A : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    ∫ x in QMC.unitCube d, ‖F x - QMC.trigPoly A c x‖ ^ 2 =
      ‖QMC.KorobovSpace.toL2 f‖ ^ 2 - (∑ h ∈ A, ‖∏ j : Fin d, c₁ (h j)‖ ^ 2) +
        ∑ h ∈ A, ‖c h - ∏ j : Fin d, c₁ (h j)‖ ^ 2 := by
  simp_rw [← hf]
  rw [QMC.KorobovSpace.integral_unitCube_norm_sub_trigPoly_sq
      (by norm_num) (fun _ ↦ zero_lt_one) f A c,
    QMC.KorobovSpace.norm_toL2_sub_trigPolyLp_sq_eq_norm_sq_sub]
  simp_rw [hc]

private lemma summable_int_of_abs_rpow_le {g : ℤ → ℝ} (hg : ∀ k, 0 ≤ g k) {B r : ℝ}
    (hr : 1 < r) (hb : ∀ k : ℤ, k ≠ 0 → g k ≤ B * |(k : ℝ)| ^ (-r)) : Summable g := by
  have hs_pos : Summable fun n : ℕ ↦ g ((n : ℤ) + 1) :=
    Summable.of_nonneg_of_le (fun _ ↦ hg _) (fun n ↦ by
      have h := hb ((n : ℤ) + 1) (by omega)
      rwa [show (((n : ℤ) + 1 : ℤ) : ℝ) = (n : ℝ) + 1 by push_cast; ring,
        abs_of_pos (by positivity)] at h) ((QMC.summable_nat_succ_rpow_neg hr).mul_left B)
  have hs_neg : Summable fun n : ℕ ↦ g (-((n : ℤ) + 1)) :=
    Summable.of_nonneg_of_le (fun _ ↦ hg _) (fun n ↦ by
      have h := hb (-((n : ℤ) + 1)) (by omega)
      rwa [Int.cast_neg, abs_neg, show (((n : ℤ) + 1 : ℤ) : ℝ) = (n : ℝ) + 1 by push_cast; ring,
        abs_of_pos (by positivity)] at h) ((QMC.summable_nat_succ_rpow_neg hr).mul_left B)
  exact Summable.of_add_one_of_neg_add_one hs_pos hs_neg

private lemma summable_prod_korobovProdWeight_of_bound {d : ℕ} {α C p : ℝ} {γ : Fin d → ℝ}
    {c₁ : ℤ → ℂ} (hα₁ : 1 / 2 < α) (hp : 1 < 2 * p - 2 * α) (hγ : ∀ j, 0 < γ j)
    (hbound : ∀ k : ℤ, k ≠ 0 → ‖c₁ k‖ ≤ C * |(k : ℝ)| ^ (-p)) :
    Summable fun h : Fin d → ℤ ↦
      ‖∏ j : Fin d, c₁ (h j)‖ ^ 2 * QMC.korobovProdWeight α γ h := by
  let g : Fin d → ℤ → ℝ := fun j k ↦ ‖c₁ k‖ ^ 2 * max (|(k : ℝ)| ^ (2 * α) / γ j) 1
  have hterm : ∀ h : Fin d → ℤ,
      ‖∏ j : Fin d, c₁ (h j)‖ ^ 2 * QMC.korobovProdWeight α γ h =
        ∏ j : Fin d, g j (h j) := fun h ↦ by
    rw [QMC.korobovProdWeight_def, norm_prod, ← Finset.prod_pow, Finset.prod_mul_distrib]
  simp_rw [hterm]
  refine summable_pi_prod_nonneg g (fun _ _ ↦ by dsimp only [g]; positivity) fun j ↦ ?_
  have hγj : 0 < γ j := hγ j
  refine summable_int_of_abs_rpow_le (B := C ^ 2 * (1 / γ j + 1))
    (fun _ ↦ by dsimp only [g]; positivity) hp fun k hk ↦ ?_
  dsimp only [g]
  have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hk_pos : (0 : ℝ) < |(k : ℝ)| := zero_lt_one.trans_le hk_ge
  have hsq : ‖c₁ k‖ ^ 2 ≤ C ^ 2 * (|(k : ℝ)| ^ (-p)) ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (hbound k hk) 2).trans_eq (mul_pow _ _ 2)
  have hpow1 : (1 : ℝ) ≤ |(k : ℝ)| ^ (2 * α) := Real.one_le_rpow hk_ge (by linarith)
  have hmax : max (|(k : ℝ)| ^ (2 * α) / γ j) 1 ≤ (1 / γ j + 1) * |(k : ℝ)| ^ (2 * α) :=
    max_le (by rw [div_eq_mul_one_div]; nlinarith [div_pos zero_lt_one hγj])
      (by nlinarith [div_pos zero_lt_one hγj])
  calc ‖c₁ k‖ ^ 2 * max (|(k : ℝ)| ^ (2 * α) / γ j) 1
      ≤ (C ^ 2 * (|(k : ℝ)| ^ (-p)) ^ 2) * ((1 / γ j + 1) * |(k : ℝ)| ^ (2 * α)) :=
        mul_le_mul hsq hmax (by positivity) (by positivity)
    _ = (C ^ 2 * (1 / γ j + 1)) * ((|(k : ℝ)| ^ (-p)) ^ 2 * |(k : ℝ)| ^ (2 * α)) := by ring
    _ = (C ^ 2 * (1 / γ j + 1)) * |(k : ℝ)| ^ (-(2 * p - 2 * α)) := by
        congr 1; rw [← Real.rpow_natCast (|(k : ℝ)| ^ (-p)) 2, ← Real.rpow_mul hk_pos.le,
          ← Real.rpow_add hk_pos]; congr 1; push_cast; ring

private lemma not_summable_prod_korobovProdWeight_of_arith {d : ℕ} (hd : 1 ≤ d) {c₁ : ℤ → ℂ}
    {α : ℝ} {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j) {k₀ : ℤ} (hk₀ : c₁ k₀ ≠ 0)
    {s r q : ℕ} (hs_pos : 0 < s) (hr_pos : 0 < r) (hq : (2 * (q : ℝ) - 1) / 2 ≤ α)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hlb : ∀ m : ℕ, C₀ / ((m : ℝ) + (r : ℝ)) ^ q ≤ ‖c₁ ((s : ℤ) * ((m : ℤ) + (r : ℤ)))‖) :
    ¬ Summable fun h : Fin d → ℤ ↦
      ‖∏ j : Fin d, c₁ (h j)‖ ^ 2 * QMC.korobovProdWeight α γ h := by
  intro hs
  let j₀ : Fin d := ⟨0, hd⟩
  let ι : ℕ → Fin d → ℤ := fun m ↦
    Function.update (fun _ : Fin d ↦ k₀) j₀ ((s : ℤ) * ((m : ℤ) + (r : ℤ)))
  have hι_inj : Function.Injective ι := fun m₁ m₂ heq ↦ by
    have h0 := congrFun heq j₀; simp only [ι, Function.update_self] at h0
    have := Int.eq_of_mul_eq_mul_left (by omega : (s : ℤ) ≠ 0) h0; omega
  have hγ0 : 0 < γ j₀ := hγ j₀
  have hs_real : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hr_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
  let K₀ : ℝ := ∏ j ∈ Finset.univ.erase j₀, ‖c₁ k₀‖ ^ 2
  have hK₀_pos : 0 < K₀ := Finset.prod_pos fun _ _ ↦ sq_pos_of_pos (norm_pos_iff.mpr hk₀)
  let B : ℝ := C₀ ^ 2 * ((s : ℝ) ^ (2 * α) / γ j₀) * K₀
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hlower : ∀ m : ℕ, B * ((m : ℝ) + (r : ℝ)) ^ (-1 : ℝ) ≤
      ‖∏ j : Fin d, c₁ (ι m j)‖ ^ 2 * QMC.korobovProdWeight α γ (ι m) := fun m ↦ by
    let km : ℤ := (s : ℤ) * ((m : ℤ) + (r : ℤ))
    have hm_ge : (1 : ℝ) ≤ (m : ℝ) + (r : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hm_pos : (0 : ℝ) < (m : ℝ) + (r : ℝ) := zero_lt_one.trans_le hm_ge
    have hkm_cast : (km : ℝ) = (s : ℝ) * ((m : ℝ) + (r : ℝ)) := by dsimp only [km]; push_cast; ring
    have hprod_c : ‖∏ j : Fin d, c₁ (ι m j)‖ ^ 2 = ‖c₁ km‖ ^ 2 * K₀ := by
      rw [norm_prod, ← Finset.prod_pow, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      simp only [ι, Function.update_self]; congr 1; refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hw_lb : ((s : ℝ) ^ (2 * α) / γ j₀) * ((m : ℝ) + (r : ℝ)) ^ (2 * α) ≤
        QMC.korobovProdWeight α γ (ι m) := by
      have hfac := Finset.le_prod_max_one (Finset.mem_univ j₀)
        (fun i ↦ |(ι m i : ℝ)| ^ (2 * α) / γ i)
      rw [← QMC.korobovProdWeight_def] at hfac; refine le_trans ?_ hfac
      simp only [ι, Function.update_self]
      rw [hkm_cast, abs_of_pos (mul_pos hs_real hm_pos), Real.mul_rpow hs_real.le hm_pos.le,
        mul_div_right_comm]
    have hpow_eq : ((m : ℝ) + (r : ℝ)) ^ (2 * α) / (((m : ℝ) + (r : ℝ)) ^ q) ^ 2 =
        ((m : ℝ) + (r : ℝ)) ^ (2 * α - 2 * (q : ℝ)) := by
      rw [← pow_mul, ← Real.rpow_natCast ((m : ℝ) + (r : ℝ)) (q * 2), ← Real.rpow_sub hm_pos]
      congr 1; push_cast; ring
    rw [hprod_c]
    calc B * ((m : ℝ) + (r : ℝ)) ^ (-1 : ℝ)
        ≤ B * ((m : ℝ) + (r : ℝ)) ^ (2 * α - 2 * (q : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm_ge (by linarith)) hB_pos.le
      _ = (C₀ / ((m : ℝ) + (r : ℝ)) ^ q) ^ 2 * K₀ *
            (((s : ℝ) ^ (2 * α) / γ j₀) * ((m : ℝ) + (r : ℝ)) ^ (2 * α)) := by
          rw [← hpow_eq]; dsimp only [B]; field_simp [hγ0.ne', hm_pos.ne']
      _ ≤ ‖c₁ km‖ ^ 2 * K₀ * QMC.korobovProdWeight α γ (ι m) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hlb m) 2)
            hK₀_pos.le) hw_lb (by positivity) (by positivity)
  have hsB := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hlower (hs.comp_injective hι_inj)
  have hs_harm : Summable fun m : ℕ ↦ ((m : ℝ) + (r : ℝ)) ^ (-1 : ℝ) := by
    simpa [inv_mul_cancel_left₀ hB_pos.ne'] using hsB.mul_left B⁻¹
  exact (Real.summable_nat_rpow.mp
    ((summable_nat_add_iff r).mp (hs_harm.congr fun m ↦ by push_cast; rfl))).false

/-! ### 2. First test function `f₁`: scaled periodized kink function -/

/-- Univariate factor `(121 √33 / 100) max(25 / 121 - ({t} - 1 / 2)^2, 0)` of `f₁` on `ℝ`. -/
noncomputable def kinkFactor1D (t : ℝ) : ℝ :=
  (121 * Real.sqrt 33 / 100) * max (25 / 121 - (Int.fract t - 1 / 2) ^ 2) 0
lemma kinkFactor1D_def (t : ℝ) : kinkFactor1D t =
    (121 * Real.sqrt 33 / 100) * max (25 / 121 - (Int.fract t - 1 / 2) ^ 2) 0 := rfl
@[simp, grind =] lemma kinkFactor1D_fract (t : ℝ) :
    kinkFactor1D (Int.fract t) = kinkFactor1D t := by simp [kinkFactor1D_def, Int.fract_fract]
@[simp, grind =] lemma kinkFactor1D_add_one (t : ℝ) :
    kinkFactor1D (t + 1) = kinkFactor1D t := by simp [kinkFactor1D_def, Int.fract_add_one]

/-- `kinkFactor1D` is `1`-periodic on `ℝ`. -/
theorem periodic_kinkFactor1D : Function.Periodic kinkFactor1D 1 := kinkFactor1D_add_one
/-- `kinkFactor1D` is nonnegative everywhere on `ℝ`. -/
theorem kinkFactor1D_nonneg (t : ℝ) : 0 ≤ kinkFactor1D t := by rw [kinkFactor1D_def]; positivity

/-- On `[0, 1]`, `kinkFactor1D` agrees with `(121 √33 / 100) max(25 / 121 - (t - 1 / 2)^2, 0)`. -/
theorem kinkFactor1D_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    kinkFactor1D t = (121 * Real.sqrt 33 / 100) * max (25 / 121 - (t - 1 / 2) ^ 2) 0 :=
  comp_fract_of_mem_Icc
    (G := fun u ↦ (121 * Real.sqrt 33 / 100) * max (25 / 121 - (u - 1 / 2) ^ 2) 0) (by norm_num) ht

/-- Continuity of `kinkFactor1D` on all of `ℝ`. -/
theorem continuous_kinkFactor1D : Continuous kinkFactor1D :=
  continuous_comp_fract
    (G := fun u ↦ (121 * Real.sqrt 33 / 100) * max (25 / 121 - (u - 1 / 2) ^ 2) 0)
    (by fun_prop) (by norm_num)

/-- Multivariate scaled periodized kink test function `f₁` on `ℝ^d`. -/
noncomputable def periodizedKinkFun (d : ℕ) (x : Fin d → ℝ) : ℂ :=
  ((∏ j : Fin d, kinkFactor1D (x j) : ℝ) : ℂ)
lemma periodizedKinkFun_def (d : ℕ) (x : Fin d → ℝ) :
    periodizedKinkFun d x = ((∏ j : Fin d, kinkFactor1D (x j) : ℝ) : ℂ) := rfl
@[simp] lemma periodizedKinkFun_fract (d : ℕ) (x : Fin d → ℝ) :
    periodizedKinkFun d (fun j ↦ Int.fract (x j)) = periodizedKinkFun d x := by
  simp [periodizedKinkFun_def]

/-- Continuity of `periodizedKinkFun d` on `ℝ^d`. -/
theorem continuous_periodizedKinkFun (d : ℕ) : Continuous (periodizedKinkFun d) := by
  unfold periodizedKinkFun
  have hc : Continuous (fun t : ℝ ↦ kinkFactor1D t) := continuous_kinkFactor1D; fun_prop

/-- Agreement of `periodizedKinkFun d` on `[0, 1]^d` with the paper's unperiodized formula. -/
theorem periodizedKinkFun_of_mem_unitCube {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ QMC.unitCube d) :
    periodizedKinkFun d x = ∏ j : Fin d,
      (((121 * Real.sqrt 33 / 100) * max (25 / 121 - (x j - 1 / 2) ^ 2) 0 : ℝ) : ℂ) := by
  rw [QMC.unitCube_def] at hx; rw [periodizedKinkFun_def, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun j _ ↦
    congrArg Complex.ofReal (kinkFactor1D_of_mem_Icc (hx j (mem_univ j)))

private lemma kinkFactor1D_eq_zero_of_Icc_left {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 22)) :
    kinkFactor1D t = 0 := by
  rw [kinkFactor1D_of_mem_Icc ⟨ht.1, ht.2.trans (by norm_num)⟩,
    max_eq_right (by nlinarith [ht.1, ht.2]), mul_zero]
private lemma kinkFactor1D_eq_zero_of_Icc_right {t : ℝ} (ht : t ∈ Icc (21 / 22 : ℝ) 1) :
    kinkFactor1D t = 0 := by
  rw [kinkFactor1D_of_mem_Icc ⟨(by norm_num : (0 : ℝ) ≤ 21 / 22).trans ht.1, ht.2⟩,
    max_eq_right (by nlinarith [ht.1, ht.2]), mul_zero]
private lemma kinkFactor1D_eq_quad_of_mem_support {t : ℝ} (ht : t ∈ Icc (1 / 22 : ℝ) (21 / 22)) :
    kinkFactor1D t = (121 * Real.sqrt 33 / 100) * (25 / 121 - (t - 1 / 2) ^ 2) := by
  rw [kinkFactor1D_of_mem_Icc ⟨(by norm_num : (0 : ℝ) ≤ 1 / 22).trans ht.1,
    ht.2.trans (by norm_num)⟩, max_eq_left (by nlinarith [ht.1, ht.2])]

private lemma integral_Icc_of_vanish_outside_support {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ϕ : ℝ → E} (hcont : Continuous ϕ)
    (hl : ∀ t ∈ Icc (0 : ℝ) (1 / 22), ϕ t = 0) (hr : ∀ t ∈ Icc (21 / 22 : ℝ) 1, ϕ t = 0) :
    ∫ t in Icc (0 : ℝ) 1, ϕ t = ∫ t in (1 / 22 : ℝ)..(21 / 22), ϕ t := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := 1 / 22) (c := 1)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (a := (1 / 22 : ℝ)) (b := 21 / 22) (c := 1)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have h1 : ∫ t in (0 : ℝ)..(1 / 22), ϕ t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht; exact hl t ht]; simp
  have h2 : ∫ t in (21 / 22 : ℝ)..1, ϕ t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht; exact hr t ht]; simp
  rw [h1, h2, zero_add, add_zero]

/-- Exact univariate `L²([0, 1])` normalization `∫_0^1 (kinkFactor1D t)^2 dt = 1`. -/
theorem integral_Icc_kinkFactor1D_sq : ∫ t in Icc (0 : ℝ) 1, (kinkFactor1D t) ^ 2 = 1 := by
  let c : ℝ := 121 * Real.sqrt 33 / 100
  rw [integral_Icc_of_vanish_outside_support (ϕ := fun t ↦ (kinkFactor1D t) ^ 2)
      (continuous_kinkFactor1D.pow 2) (fun t ht ↦ by simp [kinkFactor1D_eq_zero_of_Icc_left ht])
      (fun t ht ↦ by simp [kinkFactor1D_eq_zero_of_Icc_right ht]),
    intervalIntegral.integral_congr (g := fun t ↦ c ^ 2 * (25 / 121 - (t - 1 / 2) ^ 2) ^ 2)
      fun t ht ↦ by
        rw [uIcc_of_le (by norm_num)] at ht; rw [kinkFactor1D_eq_quad_of_mem_support ht, mul_pow]]
  let P : ℝ → ℝ := fun t ↦ c ^ 2 * ((25 / 121) ^ 2 * (t - 1 / 2) -
    (2 / 3) * (25 / 121) * (t - 1 / 2) ^ 3 + (1 / 5) * (t - 1 / 2) ^ 5)
  have hderiv : ∀ t ∈ uIcc (1 / 22 : ℝ) (21 / 22),
      HasDerivAt P (c ^ 2 * (25 / 121 - (t - 1 / 2) ^ 2) ^ 2) t := fun t _ ↦ by
    have hu : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t := (hasDerivAt_id t).sub_const (1 / 2)
    exact ((((hu.const_mul ((25 / 121 : ℝ) ^ 2)).sub
      ((hu.pow 3).const_mul ((2 / 3 : ℝ) * (25 / 121)))).add
      ((hu.pow 5).const_mul (1 / 5 : ℝ))).const_mul (c ^ 2)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous fun t : ℝ ↦
    c ^ 2 * (25 / 121 - (t - 1 / 2) ^ 2) ^ 2).intervalIntegrable _ _)]
  dsimp only [P]; rw [show c ^ 2 = 121 ^ 2 * 33 / 100 ^ 2 by
    dsimp only [c]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]]; norm_num

/-- Unit multivariate `L²` normalization `∫_{[0, 1]^d} ‖periodizedKinkFun d x‖^2 dx = 1`. -/
theorem integral_unitCube_norm_periodizedKinkFun_sq (d : ℕ) :
    ∫ x in QMC.unitCube d, ‖periodizedKinkFun d x‖ ^ 2 = 1 := by
  simp_rw [periodizedKinkFun_def]
  rw [integral_unitCube_norm_prod_sq d kinkFactor1D, integral_Icc_kinkFactor1D_sq, one_pow]

/-- Exact `k`-th univariate Fourier coefficient of `kinkFactor1D` on `[0, 1]`. -/
noncomputable def kinkCoeff1D (k : ℤ) : ℂ :=
  if k = 0 then ((4 / 3 * (121 * Real.sqrt 33 / 100) * (5 / 11) ^ 3 : ℝ) : ℂ)
  else (((121 * Real.sqrt 33 / 100) * (-1 : ℝ) ^ k *
    (4 * Real.sin (2 * Real.pi * (5 / 11) * (k : ℝ)) / (2 * Real.pi * (k : ℝ)) ^ 3 -
      (5 / 11) * Real.cos (2 * Real.pi * (5 / 11) * (k : ℝ)) /
        (Real.pi * (k : ℝ)) ^ 2) : ℝ) : ℂ)
lemma kinkCoeff1D_def (k : ℤ) : kinkCoeff1D k =
    if k = 0 then ((4 / 3 * (121 * Real.sqrt 33 / 100) * (5 / 11) ^ 3 : ℝ) : ℂ)
    else (((121 * Real.sqrt 33 / 100) * (-1 : ℝ) ^ k *
      (4 * Real.sin (2 * Real.pi * (5 / 11) * (k : ℝ)) / (2 * Real.pi * (k : ℝ)) ^ 3 -
        (5 / 11) * Real.cos (2 * Real.pi * (5 / 11) * (k : ℝ)) /
          (Real.pi * (k : ℝ)) ^ 2) : ℝ) : ℂ) := rfl
@[simp, grind =] lemma kinkCoeff1D_zero :
    kinkCoeff1D 0 = ((4 / 3 * (121 * Real.sqrt 33 / 100) * (5 / 11) ^ 3 : ℝ) : ℂ) := rfl
lemma kinkCoeff1D_of_ne_zero {k : ℤ} (hk : k ≠ 0) :
    kinkCoeff1D k = (((121 * Real.sqrt 33 / 100) * (-1 : ℝ) ^ k *
      (4 * Real.sin (2 * Real.pi * (5 / 11) * (k : ℝ)) / (2 * Real.pi * (k : ℝ)) ^ 3 -
        (5 / 11) * Real.cos (2 * Real.pi * (5 / 11) * (k : ℝ)) /
          (Real.pi * (k : ℝ)) ^ 2) : ℝ) : ℂ) := by simp [kinkCoeff1D_def, hk]
@[simp, grind =] lemma kinkCoeff1D_neg (k : ℤ) : kinkCoeff1D (-k) = kinkCoeff1D k := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [kinkCoeff1D_of_ne_zero (neg_ne_zero.mpr hk), kinkCoeff1D_of_ne_zero hk]; congr 1
    have hzpow : (-1 : ℝ) ^ (-k) = (-1 : ℝ) ^ k := by
      rw [zpow_neg, ← inv_zpow, show (-1 : ℝ)⁻¹ = -1 by norm_num]
    rw [Int.cast_neg, hzpow, show 2 * Real.pi * (5 / 11) * -(k : ℝ) =
      -(2 * Real.pi * (5 / 11) * (k : ℝ)) by ring, Real.sin_neg, Real.cos_neg]; ring

private lemma exp_neg_pi_mul_I_int (k : ℤ) :
    Complex.exp (-Real.pi * Complex.I * (k : ℂ)) = ((-1 : ℝ) ^ k : ℂ) := by
  rw [show -Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (-(Real.pi * Complex.I)) by ring,
    Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; simp

/-- Exact univariate Fourier integral `∫_0^1 kinkFactor1D(t) exp(-2πi k t) dt = kinkCoeff1D k`. -/
theorem integral_Icc_kinkFactor1D_mul_exp (k : ℤ) :
    ∫ t in Icc (0 : ℝ) 1,
      (kinkFactor1D t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
        kinkCoeff1D k := by
  let c : ℝ := 121 * Real.sqrt 33 / 100
  rw [integral_Icc_of_vanish_outside_support
    (ϕ := fun t ↦ (kinkFactor1D t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)))
    ((Complex.continuous_ofReal.comp continuous_kinkFactor1D).mul (by fun_prop))
    (fun t ht ↦ by simp [kinkFactor1D_eq_zero_of_Icc_left ht])
    (fun t ht ↦ by simp [kinkFactor1D_eq_zero_of_Icc_right ht])]
  by_cases hk : k = 0
  · subst hk; rw [kinkCoeff1D_zero, intervalIntegral.integral_congr
      (g := fun t ↦ ((c * (25 / 121 - (t - 1 / 2) ^ 2) : ℝ) : ℂ)) fun t ht ↦ by
        rw [uIcc_of_le (by norm_num)] at ht; simp [c, kinkFactor1D_eq_quad_of_mem_support ht],
      intervalIntegral.integral_ofReal]; congr 1
    let Q : ℝ → ℝ := fun t ↦ c * ((25 / 121) * (t - 1 / 2) - (1 / 3) * (t - 1 / 2) ^ 3)
    have hd0 : ∀ t ∈ uIcc (1 / 22 : ℝ) (21 / 22),
        HasDerivAt Q (c * (25 / 121 - (t - 1 / 2) ^ 2)) t := fun t _ ↦ by
      have hu : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t := (hasDerivAt_id t).sub_const (1 / 2)
      exact (((hu.const_mul (25 / 121 : ℝ)).sub
        ((hu.pow 3).const_mul (1 / 3 : ℝ))).const_mul c).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd0 ((by fun_prop : Continuous fun t : ℝ ↦
      c * (25 / 121 - (t - 1 / 2) ^ 2)).intervalIntegrable _ _)]
    dsimp only [Q, c]; ring
  · rw [kinkCoeff1D_of_ne_zero hk]
    let ω : ℂ := -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hk0 : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hω : ω ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi0) Complex.I_ne_zero) hk0
    rw [intervalIntegral.integral_congr
      (g := fun t ↦ ((c * (25 / 121) + (-c) * (t - 1 / 2) ^ 2 : ℝ) : ℂ) * Complex.exp (ω * (t : ℂ)))
      (fun t ht ↦ by
        rw [uIcc_of_le (by norm_num)] at ht
        dsimp only [ω, c]; rw [kinkFactor1D_eq_quad_of_mem_support ht]; push_cast; ring),
      integral_shifted_quad_mul_exp (1 / 22) (21 / 22) (c * (25 / 121)) (-c) hω]
    let θ : ℝ := 2 * Real.pi * (5 / 11) * (k : ℝ)
    have hexp_hi : Complex.exp (ω * ((21 / 22 : ℝ) : ℂ)) =
        ((-1 : ℝ) ^ k : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) := by
      rw [show ω * ((21 / 22 : ℝ) : ℂ) = (-Real.pi * Complex.I * (k : ℂ)) +
        (-(θ : ℂ) * Complex.I) by dsimp only [ω, θ]; push_cast; ring,
        Complex.exp_add, exp_neg_pi_mul_I_int]
    have hexp_lo : Complex.exp (ω * ((1 / 22 : ℝ) : ℂ)) =
        ((-1 : ℝ) ^ k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [show ω * ((1 / 22 : ℝ) : ℂ) = (-Real.pi * Complex.I * (k : ℂ)) +
        ((θ : ℂ) * Complex.I) by dsimp only [ω, θ]; push_cast; ring,
        Complex.exp_add, exp_neg_pi_mul_I_int]
    have hcos : Complex.exp (-(θ : ℂ) * Complex.I) + Complex.exp ((θ : ℂ) * Complex.I) =
        2 * (Real.cos θ : ℂ) := by rw [Complex.ofReal_cos, Complex.cos]; ring_nf
    have hsin : Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I) =
        -2 * Complex.I * (Real.sin θ : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]; field_simp [Complex.I_ne_zero]; ring_nf
      rw [Complex.I_sq]; ring
    rw [hexp_hi, hexp_lo]
    have halg : (((-1 : ℝ) ^ k : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)) *
          ((((c * (25 / 121) : ℝ) : ℂ) + ((-c : ℝ) : ℂ) * (((21 / 22 : ℝ) : ℂ) - 1 / 2) ^ 2) / ω -
            2 * ((-c : ℝ) : ℂ) * (((21 / 22 : ℝ) : ℂ) - 1 / 2) / ω ^ 2 +
            2 * ((-c : ℝ) : ℂ) / ω ^ 3) -
        (((-1 : ℝ) ^ k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          ((((c * (25 / 121) : ℝ) : ℂ) + ((-c : ℝ) : ℂ) * (((1 / 22 : ℝ) : ℂ) - 1 / 2) ^ 2) / ω -
            2 * ((-c : ℝ) : ℂ) * (((1 / 22 : ℝ) : ℂ) - 1 / 2) / ω ^ 2 +
            2 * ((-c : ℝ) : ℂ) / ω ^ 3) =
        (c : ℂ) * ((-1 : ℝ) ^ k : ℂ) *
          ((10 / 11 : ℂ) / ω ^ 2 *
            (Complex.exp (-(θ : ℂ) * Complex.I) + Complex.exp ((θ : ℂ) * Complex.I)) -
          (2 : ℂ) / ω ^ 3 *
            (Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I))) := by
      push_cast; ring
    have hω2 : ω ^ 2 = -4 * ((Real.pi : ℂ) * (k : ℂ)) ^ 2 := by
      dsimp only [ω]; ring_nf; rw [Complex.I_sq]; ring
    have hω3 : ω ^ 3 = Complex.I * (2 * (Real.pi : ℂ) * (k : ℂ)) ^ 3 := by
      dsimp only [ω]
      calc (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ^ 3
          = -8 * (Real.pi : ℂ) ^ 3 * (k : ℂ) ^ 3 * (Complex.I ^ 2 * Complex.I) := by ring
        _ = Complex.I * (2 * (Real.pi : ℂ) * (k : ℂ)) ^ 3 := by rw [Complex.I_sq]; ring
    rw [halg, hcos, hsin, hω2, hω3]
    dsimp only [c, θ]; push_cast; field_simp [hpi0, hk0, Complex.I_ne_zero]; ring

/-- Tensor-product multivariate Fourier coefficients of `periodizedKinkFun d`. -/
theorem fourierCoeffCube_periodizedKinkFun (d : ℕ) (h : Fin d → ℤ) :
    QMC.fourierCoeffCube (periodizedKinkFun d) h = ∏ j : Fin d, kinkCoeff1D (h j) := by
  change QMC.fourierCoeffCube (fun x ↦ ((∏ j : Fin d, kinkFactor1D (x j) : ℝ) : ℂ)) h = _
  rw [fourierCoeffCube_prod d kinkFactor1D h]
  exact Finset.prod_congr rfl fun j _ ↦ integral_Icc_kinkFactor1D_mul_exp (h j)

private lemma norm_kinkCoeff1D_le {k : ℤ} (hk : k ≠ 0) :
    ‖kinkCoeff1D k‖ ≤ (2 * (121 * Real.sqrt 33 / 100)) * |(k : ℝ)| ^ (-2 : ℝ) := by
  let c : ℝ := 121 * Real.sqrt 33 / 100
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hk_pos : (0 : ℝ) < |(k : ℝ)| := zero_lt_one.trans_le hk_abs
  have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hrpow : 1 / |(k : ℝ)| ^ 2 = |(k : ℝ)| ^ (-2 : ℝ) := by
    rw [one_div, Real.rpow_neg hk_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  rw [kinkCoeff1D_of_ne_zero hk, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg hc_nn, abs_zpow, abs_neg, abs_one, one_zpow, mul_one]
  have ht1 : |4 * Real.sin (2 * Real.pi * (5 / 11) * (k : ℝ)) / (2 * Real.pi * (k : ℝ)) ^ 3| ≤
      |(k : ℝ)| ^ (-2 : ℝ) := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      show |(2 * Real.pi * (k : ℝ)) ^ 3| = (2 * Real.pi * |(k : ℝ)|) ^ 3 by
        rw [abs_pow, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]]
    have hnum : 4 * |Real.sin (2 * Real.pi * (5 / 11) * (k : ℝ))| ≤ 4 := by
      linarith [Real.abs_sin_le_one (2 * Real.pi * (5 / 11) * (k : ℝ))]
    have hden : 4 * |(k : ℝ)| ^ 2 ≤ (2 * Real.pi * |(k : ℝ)|) ^ 3 := by
      have hp3 : (1 : ℝ) ≤ Real.pi ^ 3 := one_le_pow₀ hpi1
      calc 4 * |(k : ℝ)| ^ 2 ≤ 8 * Real.pi ^ 3 * (|(k : ℝ)| ^ 2 * 1) := by nlinarith
        _ ≤ 8 * Real.pi ^ 3 * (|(k : ℝ)| ^ 2 * |(k : ℝ)|) := by gcongr
        _ = (2 * Real.pi * |(k : ℝ)|) ^ 3 := by ring
    exact (div_le_div₀ (by norm_num) hnum (by positivity) hden).trans_eq
      ((by field_simp [hk_pos.ne'] : 4 / (4 * |(k : ℝ)| ^ 2) = 1 / |(k : ℝ)| ^ 2).trans hrpow)
  have ht2 : |(5 / 11 : ℝ) * Real.cos (2 * Real.pi * (5 / 11) * (k : ℝ)) /
      (Real.pi * (k : ℝ)) ^ 2| ≤ |(k : ℝ)| ^ (-2 : ℝ) := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 11),
      show |(Real.pi * (k : ℝ)) ^ 2| = (Real.pi * |(k : ℝ)|) ^ 2 by
        rw [abs_pow, abs_mul, abs_of_pos Real.pi_pos]]
    have hnum : (5 / 11 : ℝ) * |Real.cos (2 * Real.pi * (5 / 11) * (k : ℝ))| ≤ 1 := by
      linarith [Real.abs_cos_le_one (2 * Real.pi * (5 / 11) * (k : ℝ))]
    have hden : |(k : ℝ)| ^ 2 ≤ (Real.pi * |(k : ℝ)|) ^ 2 := by
      have hp2 : (1 : ℝ) ≤ Real.pi ^ 2 := one_le_pow₀ hpi1
      rw [mul_pow]; nlinarith [sq_nonneg |(k : ℝ)|]
    exact (div_le_div₀ zero_le_one hnum (by positivity) hden).trans_eq hrpow
  have htri := (abs_sub _ _).trans (add_le_add ht1 ht2)
  dsimp only [c] at hc_nn ⊢; nlinarith

private lemma summable_norm_kinkCoeff1D : Summable fun k : ℤ ↦ ‖kinkCoeff1D k‖ :=
  summable_int_of_abs_rpow_le (fun _ ↦ norm_nonneg _) (by norm_num : (1 : ℝ) < 2)
    fun _ hk ↦ norm_kinkCoeff1D_le hk

/-- Weighted Korobov Fourier-series summability of `periodizedKinkFun d` for `α ∈ (1 / 2, 3 / 2)`
and `∀ j, 0 < γ j`. -/
theorem summable_kinkFun_korobovProdWeight {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hα₁ : 1 / 2 < α) (hα₂ : α < 3 / 2) (hγ : ∀ j, 0 < γ j) :
    Summable fun h : Fin d → ℤ ↦
      ‖QMC.fourierCoeffCube (periodizedKinkFun d) h‖ ^ 2 * QMC.korobovProdWeight α γ h := by
  simp_rw [fourierCoeffCube_periodizedKinkFun]
  exact summable_prod_korobovProdWeight_of_bound hα₁ (by linarith : 1 < 2 * (2 : ℝ) - 2 * α) hγ
    fun _ hk ↦ norm_kinkCoeff1D_le hk

/-- Divergence of the weighted Korobov series of `periodizedKinkFun d` whenever `1 ≤ d`,
`3 / 2 ≤ α`, and `∀ j, 0 < γ j`. -/
theorem not_summable_kinkFun_korobovProdWeight {d : ℕ} (hd : 1 ≤ d) {α : ℝ} {γ : Fin d → ℝ}
    (hα : 3 / 2 ≤ α) (hγ : ∀ j, 0 < γ j) :
    ¬ Summable fun h : Fin d → ℤ ↦
      ‖QMC.fourierCoeffCube (periodizedKinkFun d) h‖ ^ 2 * QMC.korobovProdWeight α γ h := by
  simp_rw [fourierCoeffCube_periodizedKinkFun]
  have hc0_ne : kinkCoeff1D 0 ≠ 0 := by
    rw [kinkCoeff1D_zero]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  let c : ℝ := 121 * Real.sqrt 33 / 100
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  refine not_summable_prod_korobovProdWeight_of_arith hd hγ hc0_ne (s := 11) (r := 1) (q := 2)
    (by omega) (by omega) (by norm_num; linarith)
    (C₀ := c * (5 / 11) / (121 * Real.pi ^ 2)) (by positivity) fun m ↦ ?_
  let km : ℤ := (11 : ℤ) * ((m : ℤ) + (1 : ℤ))
  have hkm_cast : (km : ℝ) = 11 * ((m : ℝ) + 1) := by dsimp only [km]; push_cast; ring
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsin0 : Real.sin (2 * Real.pi * (5 / 11) * (km : ℝ)) = 0 := by
    rw [show 2 * Real.pi * (5 / 11) * (km : ℝ) = ((10 * (m + 1) : ℕ) : ℝ) * Real.pi by
      rw [hkm_cast]; push_cast; ring]; exact Real.sin_nat_mul_pi _
  have hcos1 : Real.cos (2 * Real.pi * (5 / 11) * (km : ℝ)) = 1 := by
    rw [show 2 * Real.pi * (5 / 11) * (km : ℝ) = ((5 * (m + 1) : ℕ) : ℝ) * (2 * Real.pi) by
      rw [hkm_cast]; push_cast; ring]; exact Real.cos_nat_mul_two_pi _
  change c * (5 / 11) / (121 * Real.pi ^ 2) / ((m : ℝ) + (1 : ℕ)) ^ 2 ≤ ‖kinkCoeff1D km‖
  rw [Nat.cast_one, kinkCoeff1D_of_ne_zero (by dsimp only [km]; omega), hsin0, hcos1,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hc_pos, abs_zpow, abs_neg,
    abs_one, one_zpow, mul_one, hkm_cast,
    show 4 * (0 : ℝ) / (2 * Real.pi * (11 * ((m : ℝ) + 1))) ^ 3 -
      5 / 11 * 1 / (Real.pi * (11 * ((m : ℝ) + 1))) ^ 2 =
      -((5 / 11) / (121 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2)) by ring,
    abs_neg, abs_of_pos (by positivity)]
  exact le_of_eq (by dsimp only [c]; field_simp [Real.pi_ne_zero, hm_pos.ne'])

/-- Exact `α < 3 / 2` characterization of weighted Korobov membership for `periodizedKinkFun d`
(`d ≥ 1`, `1 / 2 < α`, `γ_j > 0`). -/
theorem summable_kinkFun_korobovProdWeight_iff {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα₁ : 1 / 2 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j) :
    (Summable fun h : Fin d → ℤ ↦
      ‖QMC.fourierCoeffCube (periodizedKinkFun d) h‖ ^ 2 * QMC.korobovProdWeight α γ h) ↔
      α < 3 / 2 :=
  ⟨fun hs ↦ not_le.mp fun hge ↦ not_summable_kinkFun_korobovProdWeight hd hge hγ hs,
    fun hα₂ ↦ summable_kinkFun_korobovProdWeight hα₁ hα₂ hγ⟩

/-- Canonical element of `QMC.KorobovSpace d α γ` representing `f₁` for `α ∈ (1 / 2, 3 / 2)`. -/
noncomputable def periodizedKinkKorobov {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hα₁ : 1 / 2 < α) (hα₂ : α < 3 / 2) (hγ : ∀ j, 0 < γ j) : QMC.KorobovSpace d α γ :=
  QMC.KorobovSpace.ofCoeff (fun h ↦ ∏ j : Fin d, kinkCoeff1D (h j)) <|
    (summable_kinkFun_korobovProdWeight hα₁ hα₂ hγ).congr fun _ ↦ by
      rw [fourierCoeffCube_periodizedKinkFun]
lemma periodizedKinkKorobov_def {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hα₁ : 1 / 2 < α) (hα₂ : α < 3 / 2) (hγ : ∀ j, 0 < γ j) :
    periodizedKinkKorobov hα₁ hα₂ hγ =
      QMC.KorobovSpace.ofCoeff (fun h ↦ ∏ j : Fin d, kinkCoeff1D (h j))
        ((summable_kinkFun_korobovProdWeight hα₁ hα₂ hγ).congr fun _ ↦ by
          rw [fourierCoeffCube_periodizedKinkFun]) := rfl
@[simp, grind =] lemma coeff_periodizedKinkKorobov {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hα₁ : 1 / 2 < α) (hα₂ : α < 3 / 2) (hγ : ∀ j, 0 < γ j) (h : Fin d → ℤ) :
    (periodizedKinkKorobov hα₁ hα₂ hγ).coeff h = ∏ j : Fin d, kinkCoeff1D (h j) :=
  QMC.KorobovSpace.coeff_ofCoeff _ _ h

/-- Pointwise identity `periodizedKinkKorobov hα₁ hα₂ hγ x = periodizedKinkFun d x` on `ℝ^d`. -/
@[simp, grind =] theorem periodizedKinkKorobov_apply {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hα₁ : 1 / 2 < α) (hα₂ : α < 3 / 2) (hγ : ∀ j, 0 < γ j) (x : Fin d → ℝ) :
    periodizedKinkKorobov hα₁ hα₂ hγ x = periodizedKinkFun d x :=
  ofCoeff_prod_apply continuous_kinkFactor1D periodic_kinkFactor1D
    integral_Icc_kinkFactor1D_mul_exp summable_norm_kinkCoeff1D _ x

/-- Unit `L²([0, 1]^d)` norm `‖toL2 (periodizedKinkKorobov hα₁ hα₂ hγ)‖ = 1`. -/
theorem norm_toL2_periodizedKinkKorobov {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hα₁ : 1 / 2 < α) (hα₂ : α < 3 / 2) (hγ : ∀ j, 0 < γ j) :
    ‖QMC.KorobovSpace.toL2 (periodizedKinkKorobov hα₁ hα₂ hγ)‖ = 1 := by
  have hsq := norm_toL2_sq_eq_integral_unitCube hα₁ hγ (periodizedKinkKorobov hα₁ hα₂ hγ)
  simp_rw [periodizedKinkKorobov_apply] at hsq
  rw [integral_unitCube_norm_periodizedKinkFun_sq] at hsq
  nlinarith [norm_nonneg (QMC.KorobovSpace.toL2 (periodizedKinkKorobov hα₁ hα₂ hγ))]

/-- Sharp Korobov norm lower bound `1 ≤ ‖periodizedKinkKorobov hα₁ hα₂ hγ‖`. -/
theorem one_le_norm_periodizedKinkKorobov {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hα₁ : 1 / 2 < α) (hα₂ : α < 3 / 2) (hγ : ∀ j, 0 < γ j) :
    1 ≤ ‖periodizedKinkKorobov hα₁ hα₂ hγ‖ := by
  rw [← norm_toL2_periodizedKinkKorobov hα₁ hα₂ hγ]; exact QMC.KorobovSpace.norm_toL2_le _

/-- Strict positivity `0 < ‖periodizedKinkKorobov hα₁ hα₂ hγ‖` of the Korobov norm of `f₁`. -/
theorem norm_periodizedKinkKorobov_pos {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hα₁ : 1 / 2 < α) (hα₂ : α < 3 / 2) (hγ : ∀ j, 0 < γ j) :
    0 < ‖periodizedKinkKorobov hα₁ hα₂ hγ‖ :=
  zero_lt_one.trans_le (one_le_norm_periodizedKinkKorobov hα₁ hα₂ hγ)

/-- Exact analytical `L²([0, 1]^d)` Parseval error decomposition for `periodizedKinkFun d` against
any trigonometric polynomial `QMC.trigPoly A c`. -/
theorem integral_unitCube_norm_periodizedKinkFun_sub_trigPoly_sq (d : ℕ)
    (A : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    ∫ x in QMC.unitCube d, ‖periodizedKinkFun d x - QMC.trigPoly A c x‖ ^ 2 =
      1 - (∑ h ∈ A, ‖∏ j : Fin d, kinkCoeff1D (h j)‖ ^ 2) +
        ∑ h ∈ A, ‖c h - ∏ j : Fin d, kinkCoeff1D (h j)‖ ^ 2 := by
  let f := periodizedKinkKorobov (d := d) (α := 1) (γ := fun _ ↦ 1)
    (by norm_num) (by norm_num) (fun _ ↦ zero_lt_one)
  rw [integral_unitCube_sub_trigPoly_sq_of_korobov f (fun x ↦ periodizedKinkKorobov_apply _ _ _ x)
    (fun h ↦ coeff_periodizedKinkKorobov _ _ _ h) A c, norm_toL2_periodizedKinkKorobov, one_pow]

/-! ### 3. Second test function `f₂`: periodized smooth sine function -/

/-- Univariate factor `({t} - 1 / 2)^2 sin(2π {t} - π)` of `f₂` on `ℝ`. -/
noncomputable def smoothSinFactor1D (t : ℝ) : ℝ :=
  (Int.fract t - 1 / 2) ^ 2 * Real.sin (2 * Real.pi * Int.fract t - Real.pi)
lemma smoothSinFactor1D_def (t : ℝ) : smoothSinFactor1D t =
    (Int.fract t - 1 / 2) ^ 2 * Real.sin (2 * Real.pi * Int.fract t - Real.pi) := rfl
@[simp, grind =] lemma smoothSinFactor1D_fract (t : ℝ) :
    smoothSinFactor1D (Int.fract t) = smoothSinFactor1D t := by
  simp [smoothSinFactor1D_def, Int.fract_fract]
@[simp, grind =] lemma smoothSinFactor1D_add_one (t : ℝ) :
    smoothSinFactor1D (t + 1) = smoothSinFactor1D t := by
  simp [smoothSinFactor1D_def, Int.fract_add_one]

/-- `smoothSinFactor1D` is `1`-periodic on `ℝ`. -/
theorem periodic_smoothSinFactor1D : Function.Periodic smoothSinFactor1D 1 :=
  smoothSinFactor1D_add_one

private lemma smoothSinBase_zero_eq_one :
    ((0 : ℝ) - 1 / 2) ^ 2 * Real.sin (2 * Real.pi * 0 - Real.pi) =
      ((1 : ℝ) - 1 / 2) ^ 2 * Real.sin (2 * Real.pi * 1 - Real.pi) := by
  simp [show 2 * Real.pi - Real.pi = Real.pi by ring]

/-- On `[0, 1]`, `smoothSinFactor1D` agrees with `(t - 1 / 2)^2 sin(2π t - π)`. -/
theorem smoothSinFactor1D_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    smoothSinFactor1D t = (t - 1 / 2) ^ 2 * Real.sin (2 * Real.pi * t - Real.pi) :=
  comp_fract_of_mem_Icc (G := fun u ↦ (u - 1 / 2) ^ 2 * Real.sin (2 * Real.pi * u - Real.pi))
    smoothSinBase_zero_eq_one ht

/-- Continuity of `smoothSinFactor1D` on all of `ℝ`. -/
theorem continuous_smoothSinFactor1D : Continuous smoothSinFactor1D :=
  continuous_comp_fract (G := fun u ↦ (u - 1 / 2) ^ 2 * Real.sin (2 * Real.pi * u - Real.pi))
    (by fun_prop) smoothSinBase_zero_eq_one

/-- Multivariate periodized smooth sine test function `f₂` on `ℝ^d`. -/
noncomputable def periodizedSmoothSinFun (d : ℕ) (x : Fin d → ℝ) : ℂ :=
  ((∏ j : Fin d, smoothSinFactor1D (x j) : ℝ) : ℂ)
lemma periodizedSmoothSinFun_def (d : ℕ) (x : Fin d → ℝ) :
    periodizedSmoothSinFun d x = ((∏ j : Fin d, smoothSinFactor1D (x j) : ℝ) : ℂ) := rfl
@[simp] lemma periodizedSmoothSinFun_fract (d : ℕ) (x : Fin d → ℝ) :
    periodizedSmoothSinFun d (fun j ↦ Int.fract (x j)) = periodizedSmoothSinFun d x := by
  simp [periodizedSmoothSinFun_def]

/-- Continuity of `periodizedSmoothSinFun d` on `ℝ^d`. -/
theorem continuous_periodizedSmoothSinFun (d : ℕ) : Continuous (periodizedSmoothSinFun d) := by
  unfold periodizedSmoothSinFun
  have hc : Continuous (fun t : ℝ ↦ smoothSinFactor1D t) := continuous_smoothSinFactor1D; fun_prop

/-- Agreement of `periodizedSmoothSinFun d` on `[0, 1]^d` with the paper's unperiodized formula. -/
theorem periodizedSmoothSinFun_of_mem_unitCube {d : ℕ} {x : Fin d → ℝ}
    (hx : x ∈ QMC.unitCube d) :
    periodizedSmoothSinFun d x =
      ∏ j : Fin d, (((x j - 1 / 2) ^ 2 * Real.sin (2 * Real.pi * x j - Real.pi) : ℝ) : ℂ) := by
  rw [QMC.unitCube_def] at hx; rw [periodizedSmoothSinFun_def, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun j _ ↦
    congrArg Complex.ofReal (smoothSinFactor1D_of_mem_Icc (hx j (mem_univ j)))

/-- Exact squared univariate `L²([0, 1])` norm
`∫_0^1 (smoothSinFactor1D t)^2 dt = 1 / 160 - (2 π^2 - 3) / (64 π^4)`. -/
theorem integral_Icc_smoothSinFactor1D_sq :
    ∫ t in Icc (0 : ℝ) 1, (smoothSinFactor1D t) ^ 2 =
      1 / 160 - (2 * Real.pi ^ 2 - 3) / (64 * Real.pi ^ 4) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let ω : ℝ := 4 * Real.pi
  let g : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * (t - 1 / 2) ^ 4 - (1 / 2 : ℝ) * ((t - 1 / 2) ^ 4 * Real.cos (ω * (t - 1 / 2)))
  have hcongr : ∫ t in (0 : ℝ)..1, (smoothSinFactor1D t) ^ 2 = ∫ t in (0 : ℝ)..1, g t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht; rw [smoothSinFactor1D_of_mem_Icc ht, mul_pow, ← pow_mul,
      show 2 * Real.pi * t - Real.pi = 2 * Real.pi * (t - 1 / 2) by ring, Real.sin_sq]
    dsimp only [g, ω]
    rw [show 4 * Real.pi * (t - 1 / 2) = 2 * (2 * Real.pi * (t - 1 / 2)) by ring, Real.cos_two_mul]
    ring
  let A : ℝ → ℝ := fun t ↦ (1 / 10 : ℝ) * (t - 1 / 2) ^ 5 - (1 / 2 : ℝ) *
    ((((t - 1 / 2) ^ 4 / ω - 12 * (t - 1 / 2) ^ 2 / ω ^ 3 + 24 / ω ^ 5) *
        Real.sin (ω * (t - 1 / 2))) +
      ((4 * (t - 1 / 2) ^ 3 / ω ^ 2 - 24 * (t - 1 / 2) / ω ^ 4) * Real.cos (ω * (t - 1 / 2))))
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt A (g t) t := fun t _ ↦ by
    have hu : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t := (hasDerivAt_id t).sub_const (1 / 2)
    have hθ : HasDerivAt (fun s : ℝ ↦ ω * (s - 1 / 2)) ω t := by
      simpa [mul_one] using hu.const_mul ω
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * (s - 1 / 2)))
        (Real.cos (ω * (t - 1 / 2)) * ω) t := (Real.hasDerivAt_sin _).comp t hθ
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * (s - 1 / 2)))
        (-Real.sin (ω * (t - 1 / 2)) * ω) t := (Real.hasDerivAt_cos _).comp t hθ
    have hp1 : HasDerivAt
        (fun s : ℝ ↦ (s - 1 / 2) ^ 4 / ω - 12 * (s - 1 / 2) ^ 2 / ω ^ 3 + 24 / ω ^ 5)
        (4 * (t - 1 / 2) ^ 3 / ω - 24 * (t - 1 / 2) / ω ^ 3) t :=
      ((((hu.pow 4).div_const ω).sub
        (((hu.pow 2).const_mul 12).div_const (ω ^ 3))).add_const (24 / ω ^ 5)).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun s : ℝ ↦ 4 * (s - 1 / 2) ^ 3 / ω ^ 2 - 24 * (s - 1 / 2) / ω ^ 4)
        (12 * (t - 1 / 2) ^ 2 / ω ^ 2 - 24 / ω ^ 4) t :=
      ((((hu.pow 3).const_mul 4).div_const (ω ^ 2)).sub
        ((hu.const_mul 24).div_const (ω ^ 4))).congr_deriv (by ring)
    exact ((((hu.pow 5).const_mul (1 / 10 : ℝ)).sub
      (((hp1.mul hsin).add (hp2.mul hcos)).const_mul (1 / 2 : ℝ)))).congr_deriv
      (by dsimp only [g, ω]; field_simp [Real.pi_ne_zero]; ring)
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous g).intervalIntegrable _ _)]
  dsimp only [A, ω]
  rw [show 4 * Real.pi * ((1 : ℝ) - 1 / 2) = 2 * Real.pi by ring,
    show 4 * Real.pi * ((0 : ℝ) - 1 / 2) = -(2 * Real.pi) by ring,
    Real.sin_two_pi, Real.sin_neg, Real.sin_two_pi, Real.cos_two_pi, Real.cos_neg, Real.cos_two_pi]
  field_simp [Real.pi_ne_zero]; ring

private lemma smoothSinNormSq1D_pos :
    0 < 1 / 160 - (2 * Real.pi ^ 2 - 3) / (64 * Real.pi ^ 4) := by
  rw [show 1 / 160 - (2 * Real.pi ^ 2 - 3) / (64 * Real.pi ^ 4) =
    (2 * (Real.pi ^ 2 - 5 / 2) ^ 2 + 5 / 2) / (320 * Real.pi ^ 4) by
      field_simp [Real.pi_ne_zero]; ring]; positivity

/-- Strict positivity `0 < ∫_0^1 (smoothSinFactor1D t)^2 dt`. -/
theorem integral_Icc_smoothSinFactor1D_sq_pos :
    0 < ∫ t in Icc (0 : ℝ) 1, (smoothSinFactor1D t) ^ 2 := by
  rw [integral_Icc_smoothSinFactor1D_sq]; exact smoothSinNormSq1D_pos

/-- Exact squared multivariate `L²([0, 1]^d)` norm of `periodizedSmoothSinFun d`. -/
theorem integral_unitCube_norm_periodizedSmoothSinFun_sq (d : ℕ) :
    ∫ x in QMC.unitCube d, ‖periodizedSmoothSinFun d x‖ ^ 2 =
      (1 / 160 - (2 * Real.pi ^ 2 - 3) / (64 * Real.pi ^ 4)) ^ d := by
  simp_rw [periodizedSmoothSinFun_def]
  rw [integral_unitCube_norm_prod_sq d smoothSinFactor1D, integral_Icc_smoothSinFactor1D_sq]

/-- Strict positivity `0 < ∫_{[0, 1]^d} ‖periodizedSmoothSinFun d x‖^2 dx` for all `d : ℕ`. -/
theorem integral_unitCube_norm_periodizedSmoothSinFun_sq_pos (d : ℕ) :
    0 < ∫ x in QMC.unitCube d, ‖periodizedSmoothSinFun d x‖ ^ 2 := by
  rw [integral_unitCube_norm_periodizedSmoothSinFun_sq]; exact pow_pos smoothSinNormSq1D_pos d

/-- Exact `k`-th univariate Fourier coefficient of `smoothSinFactor1D` on `[0, 1]`. -/
noncomputable def smoothSinCoeff1D (k : ℤ) : ℂ :=
  if k = 0 then 0
  else if |k| = 1 then
    (k : ℂ) * (3 - 2 * (Real.pi : ℂ) ^ 2) / (48 * Complex.I * (Real.pi : ℂ) ^ 2)
  else Complex.I * (1 / (2 * (Real.pi : ℂ) * ((k : ℂ) - 1)) ^ 2 -
    1 / (2 * (Real.pi : ℂ) * ((k : ℂ) + 1)) ^ 2)
lemma smoothSinCoeff1D_def (k : ℤ) : smoothSinCoeff1D k =
    if k = 0 then 0
    else if |k| = 1 then
      (k : ℂ) * (3 - 2 * (Real.pi : ℂ) ^ 2) / (48 * Complex.I * (Real.pi : ℂ) ^ 2)
    else Complex.I * (1 / (2 * (Real.pi : ℂ) * ((k : ℂ) - 1)) ^ 2 -
      1 / (2 * (Real.pi : ℂ) * ((k : ℂ) + 1)) ^ 2) := rfl
@[simp, grind =] lemma smoothSinCoeff1D_zero : smoothSinCoeff1D 0 = 0 := rfl
@[simp, grind =] lemma smoothSinCoeff1D_one :
    smoothSinCoeff1D 1 = (3 - 2 * (Real.pi : ℂ) ^ 2) / (48 * Complex.I * (Real.pi : ℂ) ^ 2) := by
  simp [smoothSinCoeff1D_def]
/-- Evaluation of `smoothSinCoeff1D` at frequency `k = -1`. -/
lemma smoothSinCoeff1D_neg_one : smoothSinCoeff1D (-1) =
    -(3 - 2 * (Real.pi : ℂ) ^ 2) / (48 * Complex.I * (Real.pi : ℂ) ^ 2) := by
  simp [smoothSinCoeff1D_def]
lemma smoothSinCoeff1D_of_abs_eq_one {k : ℤ} (hk : |k| = 1) : smoothSinCoeff1D k =
    (k : ℂ) * (3 - 2 * (Real.pi : ℂ) ^ 2) / (48 * Complex.I * (Real.pi : ℂ) ^ 2) := by
  have hk0 : k ≠ 0 := by intro h; subst h; norm_num at hk
  simp [smoothSinCoeff1D_def, hk0, hk]
lemma smoothSinCoeff1D_of_two_le_abs {k : ℤ} (hk : 2 ≤ |k|) : smoothSinCoeff1D k =
    Complex.I * (1 / (2 * (Real.pi : ℂ) * ((k : ℂ) - 1)) ^ 2 -
      1 / (2 * (Real.pi : ℂ) * ((k : ℂ) + 1)) ^ 2) := by
  rw [← Int.natCast_natAbs] at hk
  simp [smoothSinCoeff1D_def, show k ≠ 0 by omega,
    show |k| ≠ 1 by rw [← Int.natCast_natAbs]; omega]
@[simp, grind =] lemma smoothSinCoeff1D_neg (k : ℤ) :
    smoothSinCoeff1D (-k) = -smoothSinCoeff1D k := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hk1 : |k| = 1
    · rw [smoothSinCoeff1D_of_abs_eq_one (by simpa using hk1), smoothSinCoeff1D_of_abs_eq_one hk1]
      push_cast; ring
    · have hk2 : 2 ≤ |k| := by rw [← Int.natCast_natAbs] at hk1 ⊢; omega
      rw [smoothSinCoeff1D_of_two_le_abs (by simpa using hk2), smoothSinCoeff1D_of_two_le_abs hk2]
      push_cast
      rw [show (2 * (Real.pi : ℂ) * (-(k : ℂ) - 1)) ^ 2 =
          (2 * (Real.pi : ℂ) * ((k : ℂ) + 1)) ^ 2 by ring,
        show (2 * (Real.pi : ℂ) * (-(k : ℂ) + 1)) ^ 2 =
          (2 * (Real.pi : ℂ) * ((k : ℂ) - 1)) ^ 2 by ring]; ring

private lemma integral_quad_mul_exp_int (m : ℤ) :
    ∫ t in (0 : ℝ)..1,
      ((t - 1 / 2 : ℝ) : ℂ) ^ 2 * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) =
        if m = 0 then (1 / 12 : ℂ) else 2 / (2 * (Real.pi : ℂ) * (m : ℂ)) ^ 2 := by
  by_cases hm : m = 0
  · subst hm; simp only [↓reduceIte, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    simp_rw [show ∀ t : ℝ, ((t - 1 / 2 : ℝ) : ℂ) ^ 2 = (((t - 1 / 2) ^ 2 : ℝ) : ℂ) from
      fun _ ↦ by push_cast; rfl]
    rw [intervalIntegral.integral_ofReal]
    have hd0 : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 3 / 3) ((t - 1 / 2) ^ 2) t := fun t _ ↦ by
      have hu : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t := (hasDerivAt_id t).sub_const (1 / 2)
      exact ((hu.pow 3).div_const 3).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd0
      ((by fun_prop : Continuous fun t : ℝ ↦ (t - 1 / 2) ^ 2).intervalIntegrable _ _)]
    push_cast; norm_num
  · simp only [hm, ↓reduceIte]
    let ω : ℂ := -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)
    have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hm)
    rw [intervalIntegral.integral_congr
      (g := fun t ↦ (((0 : ℝ) + 1 * (t - 1 / 2) ^ 2 : ℝ) : ℂ) * Complex.exp (ω * (t : ℂ)))
      (fun t _ ↦ by dsimp only [ω]; push_cast; ring),
      integral_shifted_quad_mul_exp 0 1 0 1 hω]
    have hexp1 : Complex.exp (ω * ((1 : ℝ) : ℂ)) = 1 := by
      dsimp only [ω]; rw [Complex.ofReal_one, mul_one,
        show -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) =
          ((-m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (-m)
    have hω2 : ω ^ 2 = -(2 * (Real.pi : ℂ) * (m : ℂ)) ^ 2 := by
      dsimp only [ω]; ring_nf; rw [Complex.I_sq]; ring
    have hsub : Complex.exp (ω * ((1 : ℝ) : ℂ)) *
          (((0 : ℝ) + (1 : ℝ) * (((1 : ℝ) : ℂ) - 1 / 2) ^ 2) / ω -
            2 * (1 : ℝ) * (((1 : ℝ) : ℂ) - 1 / 2) / ω ^ 2 + 2 * (1 : ℝ) / ω ^ 3) -
        Complex.exp (ω * ((0 : ℝ) : ℂ)) *
          (((0 : ℝ) + (1 : ℝ) * (((0 : ℝ) : ℂ) - 1 / 2) ^ 2) / ω -
            2 * (1 : ℝ) * (((0 : ℝ) : ℂ) - 1 / 2) / ω ^ 2 + 2 * (1 : ℝ) / ω ^ 3) =
        -(2 : ℂ) / ω ^ 2 := by
      rw [hexp1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_one]; ring
    rw [hsub, hω2]; ring

/-- Exact univariate Fourier integral
`∫_0^1 smoothSinFactor1D(t) exp(-2πi k t) dt = smoothSinCoeff1D k`. -/
theorem integral_Icc_smoothSinFactor1D_mul_exp (k : ℤ) :
    ∫ t in Icc (0 : ℝ) 1,
      (smoothSinFactor1D t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
        smoothSinCoeff1D k := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let qPlus : ℝ → ℂ := fun t ↦ ((t - 1 / 2 : ℝ) : ℂ) ^ 2 *
    Complex.exp (-2 * Real.pi * Complex.I * ((k + 1 : ℤ) : ℂ) * (t : ℂ))
  let qMinus : ℝ → ℂ := fun t ↦ ((t - 1 / 2 : ℝ) : ℂ) ^ 2 *
    Complex.exp (-2 * Real.pi * Complex.I * ((k - 1 : ℤ) : ℂ) * (t : ℂ))
  have hsplit : ∫ t in (0 : ℝ)..1,
      (smoothSinFactor1D t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
      (1 / (2 * Complex.I)) * ((∫ t in (0 : ℝ)..1, qPlus t) - ∫ t in (0 : ℝ)..1, qMinus t) := by
    rw [← intervalIntegral.integral_sub ((by fun_prop : Continuous qPlus).intervalIntegrable _ _)
      ((by fun_prop : Continuous qMinus).intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht; rw [smoothSinFactor1D_of_mem_Icc ht,
      show 2 * Real.pi * t - Real.pi = -(Real.pi - 2 * Real.pi * t) by ring]
    have hsin : (Real.sin (-(Real.pi - 2 * Real.pi * t)) : ℂ) =
        (Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ)) -
          Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) / (2 * Complex.I) := by
      rw [Real.sin_neg, Real.sin_pi_sub, Complex.ofReal_neg, Complex.ofReal_sin, Complex.sin]
      push_cast; field_simp [Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring
    have hp : Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * ((k + 1 : ℤ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hm : Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * ((k - 1 : ℤ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [Complex.ofReal_mul, Complex.ofReal_pow, hsin]
    calc ((t - 1 / 2 : ℝ) : ℂ) ^ 2 *
          ((Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ)) -
            Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) / (2 * Complex.I)) *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))
        = (1 / (2 * Complex.I)) * (((t - 1 / 2 : ℝ) : ℂ) ^ 2 *
            (Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) -
          ((t - 1 / 2 : ℝ) : ℂ) ^ 2 *
            (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)))) := by ring
      _ = (1 / (2 * Complex.I)) * (qPlus t - qMinus t) := by dsimp only [qPlus, qMinus]; rw [hp, hm]
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hsplit, integral_quad_mul_exp_int (k + 1), integral_quad_mul_exp_int (k - 1)]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hk1 : k = 1
    · subst hk1
      simp only [smoothSinCoeff1D_one, show (1 + 1 : ℤ) ≠ 0 by omega, sub_self, ↓reduceIte]
      push_cast; field_simp [hpi0, Complex.I_ne_zero]; ring
    · by_cases hkm1 : k = -1
      · subst hkm1; simp only [smoothSinCoeff1D_neg_one, neg_add_cancel,
          show (-1 - 1 : ℤ) ≠ 0 by omega, ↓reduceIte]
        push_cast; field_simp [hpi0, Complex.I_ne_zero]; ring
      · have hk2 : 2 ≤ |k| := by rw [← Int.natCast_natAbs]; omega
        have hkp : k + 1 ≠ 0 := by omega
        have hkm : k - 1 ≠ 0 := by omega
        have hkpC : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast hkp
        have hkmC : (k : ℂ) - 1 ≠ 0 := by exact_mod_cast hkm
        rw [smoothSinCoeff1D_of_two_le_abs hk2]
        simp only [hkp, hkm, ↓reduceIte, Int.cast_add, Int.cast_sub, Int.cast_one]
        field_simp [hpi0, hkpC, hkmC, Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring

/-- Tensor-product multivariate Fourier coefficients of `periodizedSmoothSinFun d`. -/
theorem fourierCoeffCube_periodizedSmoothSinFun (d : ℕ) (h : Fin d → ℤ) :
    QMC.fourierCoeffCube (periodizedSmoothSinFun d) h = ∏ j : Fin d, smoothSinCoeff1D (h j) := by
  change QMC.fourierCoeffCube (fun x ↦ ((∏ j : Fin d, smoothSinFactor1D (x j) : ℝ) : ℂ)) h = _
  rw [fourierCoeffCube_prod d smoothSinFactor1D h]
  exact Finset.prod_congr rfl fun j _ ↦ integral_Icc_smoothSinFactor1D_mul_exp (h j)

private lemma norm_smoothSinCoeff1D_of_two_le_abs {k : ℤ} (hk : 2 ≤ |k|) :
    ‖smoothSinCoeff1D k‖ = |(k : ℝ)| / (Real.pi ^ 2 * ((k : ℝ) ^ 2 - 1) ^ 2) := by
  have hk_abs : (2 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk
  have hsq_gt : (1 : ℝ) < (k : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith
  have hkmC : (k : ℂ) - 1 ≠ 0 := by
    rw [← Int.natCast_natAbs] at hk; exact_mod_cast (by omega : k - 1 ≠ 0)
  have hkpC : (k : ℂ) + 1 ≠ 0 := by
    rw [← Int.natCast_natAbs] at hk; exact_mod_cast (by omega : k + 1 ≠ 0)
  have hsqC : (k : ℂ) ^ 2 - 1 ≠ 0 := by
    rw [show (k : ℂ) ^ 2 - 1 = ((k : ℂ) - 1) * ((k : ℂ) + 1) by ring]; exact mul_ne_zero hkmC hkpC
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [smoothSinCoeff1D_of_two_le_abs hk]
  have hsimp : (1 : ℂ) / (2 * (Real.pi : ℂ) * ((k : ℂ) - 1)) ^ 2 -
      1 / (2 * (Real.pi : ℂ) * ((k : ℂ) + 1)) ^ 2 =
      (((k : ℝ) / (Real.pi ^ 2 * ((k : ℝ) ^ 2 - 1) ^ 2) : ℝ) : ℂ) := by
    push_cast; field_simp [hpiC, hkmC, hkpC, hsqC]; ring
  rw [hsimp, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (mul_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos (sub_pos.mpr hsq_gt)))]

private lemma norm_smoothSinCoeff1D_le {k : ℤ} (hk : k ≠ 0) :
    ‖smoothSinCoeff1D k‖ ≤ (4 / Real.pi ^ 2) * |(k : ℝ)| ^ (-3 : ℝ) := by
  by_cases hk1 : |k| = 1
  · rw [smoothSinCoeff1D_of_abs_eq_one hk1, norm_div, norm_mul, norm_mul, norm_mul,
      show ‖(48 : ℂ)‖ = (48 : ℝ) by norm_num, Complex.norm_I, mul_one,
      show ‖(k : ℂ)‖ = |(k : ℝ)| by simp,
      show |(k : ℝ)| = 1 by exact_mod_cast hk1, Real.one_rpow, mul_one, one_mul]
    have h1 : ‖(3 : ℂ) - 2 * (Real.pi : ℂ) ^ 2‖ = 2 * Real.pi ^ 2 - 3 := by
      rw [show (3 : ℂ) - 2 * (Real.pi : ℂ) ^ 2 = ((3 - 2 * Real.pi ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by nlinarith [Real.pi_gt_three])]; ring
    have h2 : ‖((Real.pi : ℂ) ^ 2)‖ = Real.pi ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    rw [h1, h2, div_le_div_iff₀ (by positivity) (by positivity)]
    have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    nlinarith [sq_nonneg Real.pi]
  · have hk2 : 2 ≤ |k| := by rw [← Int.natCast_natAbs] at hk1 ⊢; omega
    have hk_abs : (2 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk2
    have hk_pos : (0 : ℝ) < |(k : ℝ)| := by linarith
    rw [norm_smoothSinCoeff1D_of_two_le_abs hk2]
    have hden : (1 / 4 : ℝ) * Real.pi ^ 2 * |(k : ℝ)| ^ 4 ≤
        Real.pi ^ 2 * ((k : ℝ) ^ 2 - 1) ^ 2 := by
      have hsq : (1 / 2 : ℝ) * |(k : ℝ)| ^ 2 ≤ (k : ℝ) ^ 2 - 1 := by
        have h4 : (4 : ℝ) ≤ |(k : ℝ)| ^ 2 := by nlinarith
        rw [sq_abs] at h4 ⊢; linarith
      have hsq2 := pow_le_pow_left₀ (by positivity) hsq 2
      nlinarith [sq_pos_of_pos Real.pi_pos]
    calc |(k : ℝ)| / (Real.pi ^ 2 * ((k : ℝ) ^ 2 - 1) ^ 2)
        ≤ |(k : ℝ)| / ((1 / 4 : ℝ) * Real.pi ^ 2 * |(k : ℝ)| ^ 4) :=
          div_le_div_of_nonneg_left hk_pos.le (by positivity) hden
      _ = (4 / Real.pi ^ 2) * (1 / |(k : ℝ)| ^ 3) := by field_simp [Real.pi_ne_zero, hk_pos.ne']
      _ = (4 / Real.pi ^ 2) * |(k : ℝ)| ^ (-3 : ℝ) := by
          rw [one_div, Real.rpow_neg hk_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]

private lemma summable_norm_smoothSinCoeff1D : Summable fun k : ℤ ↦ ‖smoothSinCoeff1D k‖ :=
  summable_int_of_abs_rpow_le (fun _ ↦ norm_nonneg _) (by norm_num : (1 : ℝ) < 3)
    fun _ hk ↦ norm_smoothSinCoeff1D_le hk

/-- Weighted Korobov Fourier-series summability of `periodizedSmoothSinFun d` for
`α ∈ (1 / 2, 5 / 2)` and `∀ j, 0 < γ j`. -/
theorem summable_smoothSinFun_korobovProdWeight {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hα₁ : 1 / 2 < α) (hα₂ : α < 5 / 2) (hγ : ∀ j, 0 < γ j) :
    Summable fun h : Fin d → ℤ ↦
      ‖QMC.fourierCoeffCube (periodizedSmoothSinFun d) h‖ ^ 2 * QMC.korobovProdWeight α γ h := by
  simp_rw [fourierCoeffCube_periodizedSmoothSinFun]
  exact summable_prod_korobovProdWeight_of_bound hα₁ (by linarith : 1 < 2 * (3 : ℝ) - 2 * α) hγ
    fun _ hk ↦ norm_smoothSinCoeff1D_le hk

/-- Divergence of the weighted Korobov series of `periodizedSmoothSinFun d` whenever `1 ≤ d`,
`5 / 2 ≤ α`, and `∀ j, 0 < γ j`. -/
theorem not_summable_smoothSinFun_korobovProdWeight {d : ℕ} (hd : 1 ≤ d) {α : ℝ} {γ : Fin d → ℝ}
    (hα : 5 / 2 ≤ α) (hγ : ∀ j, 0 < γ j) :
    ¬ Summable fun h : Fin d → ℤ ↦
      ‖QMC.fourierCoeffCube (periodizedSmoothSinFun d) h‖ ^ 2 * QMC.korobovProdWeight α γ h := by
  simp_rw [fourierCoeffCube_periodizedSmoothSinFun]
  have hc1_ne : smoothSinCoeff1D 1 ≠ 0 := by
    rw [smoothSinCoeff1D_one]
    have hnum_ne : (3 : ℂ) - 2 * (Real.pi : ℂ) ^ 2 ≠ 0 := by
      rw [show (3 : ℂ) - 2 * (Real.pi : ℂ) ^ 2 = ((3 - 2 * Real.pi ^ 2 : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_ne_zero.mpr (by nlinarith [Real.pi_gt_three])
    exact div_ne_zero hnum_ne (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  refine not_summable_prod_korobovProdWeight_of_arith hd hγ hc1_ne (s := 1) (r := 2) (q := 3)
    (by omega) (by omega) (by norm_num; linarith) (C₀ := 1 / Real.pi ^ 2) (by positivity) fun m ↦ ?_
  let km : ℤ := (1 : ℤ) * ((m : ℤ) + (2 : ℤ))
  have hkm2 : 2 ≤ |km| := by rw [← Int.natCast_natAbs]; dsimp only [km]; omega
  have hkm_cast : (km : ℝ) = (m : ℝ) + 2 := by dsimp only [km]; push_cast; ring
  have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  change (1 / Real.pi ^ 2) / ((m : ℝ) + (2 : ℕ)) ^ 3 ≤ ‖smoothSinCoeff1D km‖
  rw [Nat.cast_ofNat, norm_smoothSinCoeff1D_of_two_le_abs hkm2, hkm_cast, abs_of_pos hm_pos]
  have hden_le : Real.pi ^ 2 * (((m : ℝ) + 2) ^ 2 - 1) ^ 2 ≤ Real.pi ^ 2 * ((m : ℝ) + 2) ^ 4 := by
    have hsq_le := pow_le_pow_left₀ (by nlinarith)
      (by linarith : ((m : ℝ) + 2) ^ 2 - 1 ≤ ((m : ℝ) + 2) ^ 2) 2
    nlinarith [sq_pos_of_pos Real.pi_pos]
  calc (1 / Real.pi ^ 2) / ((m : ℝ) + 2) ^ 3
      = ((m : ℝ) + 2) / (Real.pi ^ 2 * ((m : ℝ) + 2) ^ 4) := by
        field_simp [Real.pi_ne_zero, hm_pos.ne']
    _ ≤ ((m : ℝ) + 2) / (Real.pi ^ 2 * (((m : ℝ) + 2) ^ 2 - 1) ^ 2) :=
        div_le_div_of_nonneg_left hm_pos.le
          (mul_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos (by nlinarith))) hden_le

/-- Exact `α < 5 / 2` characterization of weighted Korobov membership for `periodizedSmoothSinFun d`
(`d ≥ 1`, `1 / 2 < α`, `γ_j > 0`). -/
theorem summable_smoothSinFun_korobovProdWeight_iff {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα₁ : 1 / 2 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j) :
    (Summable fun h : Fin d → ℤ ↦
      ‖QMC.fourierCoeffCube (periodizedSmoothSinFun d) h‖ ^ 2 * QMC.korobovProdWeight α γ h) ↔
      α < 5 / 2 :=
  ⟨fun hs ↦ not_le.mp fun hge ↦ not_summable_smoothSinFun_korobovProdWeight hd hge hγ hs,
    fun hα₂ ↦ summable_smoothSinFun_korobovProdWeight hα₁ hα₂ hγ⟩

/-- Canonical element of `QMC.KorobovSpace d α γ` representing `f₂` for `α ∈ (1 / 2, 5 / 2)`. -/
noncomputable def periodizedSmoothSinKorobov {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hα₁ : 1 / 2 < α) (hα₂ : α < 5 / 2) (hγ : ∀ j, 0 < γ j) : QMC.KorobovSpace d α γ :=
  QMC.KorobovSpace.ofCoeff (fun h ↦ ∏ j : Fin d, smoothSinCoeff1D (h j)) <|
    (summable_smoothSinFun_korobovProdWeight hα₁ hα₂ hγ).congr fun _ ↦ by
      rw [fourierCoeffCube_periodizedSmoothSinFun]
lemma periodizedSmoothSinKorobov_def {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hα₁ : 1 / 2 < α) (hα₂ : α < 5 / 2) (hγ : ∀ j, 0 < γ j) :
    periodizedSmoothSinKorobov hα₁ hα₂ hγ =
      QMC.KorobovSpace.ofCoeff (fun h ↦ ∏ j : Fin d, smoothSinCoeff1D (h j))
        ((summable_smoothSinFun_korobovProdWeight hα₁ hα₂ hγ).congr fun _ ↦ by
          rw [fourierCoeffCube_periodizedSmoothSinFun]) := rfl
@[simp, grind =] lemma coeff_periodizedSmoothSinKorobov {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hα₁ : 1 / 2 < α) (hα₂ : α < 5 / 2) (hγ : ∀ j, 0 < γ j) (h : Fin d → ℤ) :
    (periodizedSmoothSinKorobov hα₁ hα₂ hγ).coeff h = ∏ j : Fin d, smoothSinCoeff1D (h j) :=
  QMC.KorobovSpace.coeff_ofCoeff _ _ h

/-- Pointwise identity `periodizedSmoothSinKorobov hα₁ hα₂ hγ x = periodizedSmoothSinFun d x` on
`ℝ^d`. -/
@[simp, grind =] theorem periodizedSmoothSinKorobov_apply {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hα₁ : 1 / 2 < α) (hα₂ : α < 5 / 2) (hγ : ∀ j, 0 < γ j) (x : Fin d → ℝ) :
    periodizedSmoothSinKorobov hα₁ hα₂ hγ x = periodizedSmoothSinFun d x :=
  ofCoeff_prod_apply continuous_smoothSinFactor1D periodic_smoothSinFactor1D
    integral_Icc_smoothSinFactor1D_mul_exp summable_norm_smoothSinCoeff1D _ x

/-- Exact squared `L²([0, 1]^d)` norm of `periodizedSmoothSinKorobov hα₁ hα₂ hγ`. -/
theorem norm_toL2_periodizedSmoothSinKorobov_sq {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hα₁ : 1 / 2 < α) (hα₂ : α < 5 / 2) (hγ : ∀ j, 0 < γ j) :
    ‖QMC.KorobovSpace.toL2 (periodizedSmoothSinKorobov hα₁ hα₂ hγ)‖ ^ 2 =
      (1 / 160 - (2 * Real.pi ^ 2 - 3) / (64 * Real.pi ^ 4)) ^ d := by
  have hsq := norm_toL2_sq_eq_integral_unitCube hα₁ hγ (periodizedSmoothSinKorobov hα₁ hα₂ hγ)
  simp_rw [periodizedSmoothSinKorobov_apply] at hsq
  rwa [integral_unitCube_norm_periodizedSmoothSinFun_sq] at hsq

/-- Strict positivity `0 < ‖periodizedSmoothSinKorobov hα₁ hα₂ hγ‖` of the Korobov norm of `f₂`. -/
theorem norm_periodizedSmoothSinKorobov_pos {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    (hα₁ : 1 / 2 < α) (hα₂ : α < 5 / 2) (hγ : ∀ j, 0 < γ j) :
    0 < ‖periodizedSmoothSinKorobov hα₁ hα₂ hγ‖ := by
  have htoL2_pos : 0 < ‖QMC.KorobovSpace.toL2 (periodizedSmoothSinKorobov hα₁ hα₂ hγ)‖ := by
    have hsq_pos : 0 < ‖QMC.KorobovSpace.toL2 (periodizedSmoothSinKorobov hα₁ hα₂ hγ)‖ ^ 2 := by
      rw [norm_toL2_periodizedSmoothSinKorobov_sq]; exact pow_pos smoothSinNormSq1D_pos d
    nlinarith [norm_nonneg (QMC.KorobovSpace.toL2 (periodizedSmoothSinKorobov hα₁ hα₂ hγ))]
  exact htoL2_pos.trans_le (QMC.KorobovSpace.norm_toL2_le _)

/-- Exact analytical `L²([0, 1]^d)` Parseval error decomposition for `periodizedSmoothSinFun d`
against any trigonometric polynomial `QMC.trigPoly A c`. -/
theorem integral_unitCube_norm_periodizedSmoothSinFun_sub_trigPoly_sq (d : ℕ)
    (A : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    ∫ x in QMC.unitCube d, ‖periodizedSmoothSinFun d x - QMC.trigPoly A c x‖ ^ 2 =
      (1 / 160 - (2 * Real.pi ^ 2 - 3) / (64 * Real.pi ^ 4)) ^ d -
        (∑ h ∈ A, ‖∏ j : Fin d, smoothSinCoeff1D (h j)‖ ^ 2) +
        ∑ h ∈ A, ‖c h - ∏ j : Fin d, smoothSinCoeff1D (h j)‖ ^ 2 := by
  let f := periodizedSmoothSinKorobov (d := d) (α := 1) (γ := fun _ ↦ 1)
    (by norm_num) (by norm_num) (fun _ ↦ zero_lt_one)
  rw [integral_unitCube_sub_trigPoly_sq_of_korobov f
      (fun x ↦ periodizedSmoothSinKorobov_apply _ _ _ x)
      (fun h ↦ coeff_periodizedSmoothSinKorobov _ _ _ h) A c,
    norm_toL2_periodizedSmoothSinKorobov_sq]

end Papers.arxiv_2501_15331
