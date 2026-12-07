module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Yserentant, "The regularity of
   electronic wave functions in Barron spaces", arXiv:2502.17950,
   https://arxiv.org/abs/2502.17950, DOI: https://doi.org/10.1051/m2an/2026015. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2502_17950.Fourier

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Riesz Potential Pairing and 3D Coulomb Kernel Estimates

This module formalizes Section 2 and the Gamma-ratio bound `(4.13)` of
Harry Yserentant, *The regularity of electronic wave functions in Barron spaces*
(`arXiv:2502.17950`, ESAIM: M2AN 60, 2026, 689–699).

## Main declarations

* `Papers.arxiv_2502_17950.rieszGammaInv`: the Riesz Fourier constant `1 / γ(α)` from `(2.2)`.
* `Papers.arxiv_2502_17950.riesz_fourier_pairing`: Lemma 2.1, pairing `‖x‖^(-α)` with a
  Schwartz function against `‖ω‖^(-(n - α))` and its unitary Fourier transform.
* `Papers.arxiv_2502_17950.rieszPotMul`,
  `Papers.arxiv_2502_17950.unitaryFourier_rieszPotMul`: Eq. `(2.3)` and Lemma 2.2, the
  convolution representation of the unitary Fourier transform of `‖x‖^(-α) u(x)`.
* `Papers.arxiv_2502_17950.coulomb3D`, `Papers.arxiv_2502_17950.coulombKernelOp`,
  `Papers.arxiv_2502_17950.unitaryFourier_coulomb3D_mul`: the 3D Coulomb potential `‖x‖⁻¹`,
  its momentum-space integral operator `K`, and the identity `F (V u) = K (F u)`.
* `Papers.arxiv_2502_17950.kappa`, `Papers.arxiv_2502_17950.coulombKernelOp_weightedL1_bound`:
  Lemma 2.3, the weighted `L¹` bound for `K` with constant `κ(ϑ)`.
* `Papers.arxiv_2502_17950.kappa_eq_four_div_pi`,
  `Papers.arxiv_2502_17950.kappa_isBigO_sub_one`,
  `Papers.arxiv_2502_17950.kappa_two_sub_le`: Eq. `(2.11)` asymptotics as `ϑ → 1⁺` and the
  upper bound `(4.13)` `κ(2 - s) ≤ 2 / (1 - s)` for `0 ≤ s < 1`.

## Source correspondence

* `paper.tex` (Section 2):
  * Lemma 2.1, eqs. `(2.1)`–`(2.2)`: `rieszGammaInv`, `riesz_fourier_pairing`.
  * Eq. `(2.3)`, Lemma 2.2, eq. `(2.4)`: `rieszPotMul`, `integrable_rieszPotMul`,
    `unitaryFourier_rieszPotMul`.
  * Eqs. `(2.5)`–`(2.8)`: `coulomb3D`, `coulombKernelOp`, `integrable_coulomb3D_mul`,
    `unitaryFourier_coulomb3D_mul`, `continuous_coulombKernelOp`.
  * Lemma 2.3, eqs. `(2.9)`–`(2.10)`: `kappa`, `integral_inv_norm_sq_mul_weight`,
    `integral_coulomb_kernel_weight_le`, `coulombKernelOp_weightedL1_bound`.
  * Eq. `(2.11)`: `kappa_eq_four_div_pi`, `kappa_isBigO_sub_one`, `strictMonoOn_kappa_q`,
    `kappa_q_one_and_two`.
  * Eq. `(4.13)`: `kappa_two_sub_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17950

open Asymptotics Filter MeasureTheory Metric Module Real Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace SchwartzMap

/-! ### Riesz Constant `(2.2)` -/

/-- The reciprocal Riesz potential constant `π^(-n/2) * 2^(-α) * Γ((n - α)/2) / Γ(α/2)`. -/
def rieszGammaInv (n : ℕ) (α : ℝ) : ℝ :=
  (Real.sqrt π)⁻¹ ^ n * (2 ^ α)⁻¹ * (Real.Gamma (((n : ℝ) - α) / 2) / Real.Gamma (α / 2))

/-- Definition unfolding lemma for `rieszGammaInv`. -/
theorem rieszGammaInv_def (n : ℕ) (α : ℝ) :
    rieszGammaInv n α =
      (Real.sqrt π)⁻¹ ^ n * (2 ^ α)⁻¹ *
        (Real.Gamma (((n : ℝ) - α) / 2) / Real.Gamma (α / 2)) := by
  rw [rieszGammaInv]

/-- Positivity of `rieszGammaInv n α` for `0 < α < n`. -/
theorem rieszGammaInv_pos {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hαn : α < n) :
    0 < rieszGammaInv n α := by
  rw [rieszGammaInv_def]
  have hβ : 0 < ((n : ℝ) - α) / 2 := by linarith
  have hα2 : 0 < α / 2 := by linarith
  have hΓβ : 0 < Real.Gamma (((n : ℝ) - α) / 2) := Real.Gamma_pos_of_pos hβ
  have hΓα : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos hα2
  positivity

/-- In dimension `n = 3` and exponent `α = 1`, `rieszGammaInv 3 1 = (2 * π ^ 2)⁻¹`. -/
theorem rieszGammaInv_three_one : rieszGammaInv 3 1 = (2 * π ^ 2)⁻¹ := by
  rw [rieszGammaInv_def]
  have harg : ((3 : ℝ) - 1) / 2 = 1 := by norm_num
  have hsq : Real.sqrt π ^ 2 = π := Real.sq_sqrt pi_pos.le
  rw [Nat.cast_ofNat, harg, Real.Gamma_one, Real.Gamma_one_half_eq, Real.rpow_one]
  have hpow4 : Real.sqrt π ^ 4 = π ^ 2 := by
    calc Real.sqrt π ^ 4 = (Real.sqrt π ^ 2) ^ 2 := by ring
      _ = π ^ 2 := by rw [hsq]
  have hpi_ne : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
  field_simp [hpi_ne]
  exact hpow4.symm

/-! ### Lemma 2.1: Riesz Potential Fourier Pairing -/

section RieszPairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For `0 < α < finrank ℝ E`, `x ↦ ‖x‖^(-α) * φ(x)` is integrable for every Schwartz function
`φ : 𝓢(E, ℂ)`. -/
theorem integrable_inv_norm_rpow_mul_schwartz {α : ℝ} (hα0 : 0 < α)
    (hαn : α < (Module.finrank ℝ E : ℝ)) (φ : 𝓢(E, ℂ)) :
    Integrable (fun x : E ↦ ((‖x‖ ^ α : ℝ)⁻¹ : ℂ) * φ x) volume := by
  have hmeas : AEStronglyMeasurable (fun x : E ↦ ((‖x‖ ^ α : ℝ)⁻¹ : ℂ) * φ x) volume := by
    refine Measurable.aestronglyMeasurable ?_
    exact ((Complex.continuous_ofReal.measurable.comp
      (continuous_norm.measurable.pow_const α)).inv).mul φ.continuous.measurable
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : E) 1), integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hball : IntegrableOn (fun x : E ↦ ‖x‖ ^ (-α) * SchwartzMap.seminorm ℝ 0 0 φ)
        (ball (0 : E) 1) volume :=
      (TauCeti.integrableOn_norm_rpow_ball (E := E) (mu := volume) (by linarith)).mul_const _
    refine hball.mono' hmeas.restrict ?_
    filter_upwards with x
    rw [norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (rpow_nonneg (norm_nonneg x) α),
      ← Real.rpow_neg (norm_nonneg x) α]
    exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ φ x)
      (rpow_nonneg (norm_nonneg x) (-α))
  · have hφ_on : IntegrableOn (fun x : E ↦ ‖φ x‖) (ball (0 : E) 1)ᶜ volume :=
      (φ.integrable (μ := volume)).norm.integrableOn
    refine hφ_on.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    have hx1 : 1 ≤ ‖x‖ := by
      simpa [Metric.mem_ball, dist_zero_right] using hx
    have hpow : 1 ≤ ‖x‖ ^ α := Real.one_le_rpow hx1 hα0.le
    rw [norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (rpow_nonneg (norm_nonneg x) α)]
    calc (‖x‖ ^ α)⁻¹ * ‖φ x‖ ≤ 1 * ‖φ x‖ :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hpow) (norm_nonneg _)
      _ = ‖φ x‖ := one_mul _

/-- Integrability of the real isotropic Gaussian `x ↦ exp (-t * ‖x‖^2)` on `E` for `t > 0`. -/
private theorem integrable_exp_neg_mul_norm_sq [Nontrivial E] {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : E ↦ Real.exp (-t * ‖x‖ ^ 2)) volume := by
  rw [MeasureTheory.integrable_fun_norm_addHaar (μ := volume)
    (f := fun y : ℝ ↦ Real.exp (-t * y ^ 2))]
  have hs : (-1 : ℝ) < ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E - 1)]
  have h1 := integrableOn_rpow_mul_exp_neg_mul_sq ht hs
  refine IntegrableOn.congr_fun h1 (fun y _ ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul, Real.rpow_natCast]

/-- Integrability of the complex isotropic Gaussian `x ↦ exp (-t * ‖x‖^2)` on `E` for `t > 0`. -/
private theorem integrable_cexp_neg_mul_norm_sq [Nontrivial E] {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : E ↦ Complex.exp (-(t : ℂ) * (‖x‖ ^ 2 : ℂ))) volume := by
  refine (integrable_exp_neg_mul_norm_sq (E := E) ht).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
  · exact (Complex.continuous_exp.comp (continuous_const.mul
      ((Complex.continuous_ofReal.comp continuous_norm).pow 2))).aestronglyMeasurable
  · rw [Complex.norm_exp]
    have hre : (-(t : ℂ) * (‖x‖ ^ 2 : ℂ)).re = -t * ‖x‖ ^ 2 := by
      have : -(t : ℂ) * (‖x‖ ^ 2 : ℂ) = ((-t * ‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hre]

/-- Parseval identity for the isotropic Gaussian paired with a Schwartz function `φ`:
`∫ x, exp (-t * ‖x‖^2) * φ x = ∫ ω, (2*t)^(-n/2) * exp (-‖ω‖^2/(4*t)) * unitaryFourier φ ω`. -/
private theorem integral_cexp_neg_mul_norm_sq_mul [Nontrivial E] {t : ℝ} (ht : 0 < t)
    (φ : 𝓢(E, ℂ)) :
    ∫ x : E, Complex.exp (-(t : ℂ) * (‖x‖ ^ 2 : ℂ)) * φ x =
      ∫ ω : E, (((2 * t) ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ) *
        Complex.exp (-((‖ω‖ ^ 2 / (4 * t) : ℝ) : ℂ)) * unitaryFourier φ ω := by
  let g : E → ℂ := fun x ↦ Complex.exp (-(t : ℂ) * (‖x‖ ^ 2 : ℂ))
  let h : E → ℂ := fun ω ↦
    (((2 * t) ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ) *
      Complex.exp (-((‖ω‖ ^ 2 / (4 * t) : ℝ) : ℂ))
  have hg_cont : Continuous g :=
    Complex.continuous_exp.comp (continuous_const.mul
      ((Complex.continuous_ofReal.comp continuous_norm).pow 2))
  have hg_int : Integrable g volume := integrable_cexp_neg_mul_norm_sq ht
  have huf : unitaryFourier g = h := funext (unitaryFourier_cexp_neg_mul_norm_sq ht)
  have hh_int : Integrable h volume := by
    have h4t : 0 < (4 * t)⁻¹ := by positivity
    refine ((integrable_cexp_neg_mul_norm_sq (E := E) h4t).const_mul
      (((2 * t) ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ)).congr
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [h]
    congr 2
    push_cast
    ring
  have hinv : unitaryFourierInv h = g := by
    rw [← huf]
    exact unitaryFourierInv_unitaryFourier hg_cont hg_int (huf ▸ hh_int)
  have huf_h : ∀ x : E, unitaryFourier h x = g x := fun x ↦ by
    have hneg : unitaryFourier h x = unitaryFourierInv h (-x) := by
      rw [unitaryFourierInv_eq_unitaryFourier_neg, neg_neg]
    rw [hneg, hinv]
    simp [g]
  have hswap := integral_unitaryFourier_mul_eq hh_int φ.integrable
  calc ∫ x : E, g x * φ x
      = ∫ x : E, unitaryFourier h x * φ x := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [huf_h x]
    _ = ∫ ω : E, h ω * unitaryFourier φ ω := hswap

/-- Schwinger integral identity for `r > 0` and `α > 0`:
`∫ t in Ioi 0, t ^ (α / 2 - 1) * exp (-t * r ^ 2) = Gamma (α / 2) * (r ^ α)⁻¹`. -/
private theorem integral_schwinger_spatial {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    ∫ t : ℝ in Ioi 0, t ^ (α / 2 - 1) * Real.exp (-t * r ^ 2) =
      Real.Gamma (α / 2) * (r ^ α)⁻¹ := by
  have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := α / 2) (r := r ^ 2)
    (by linarith) (sq_pos_of_pos hr)
  have hcongr : ∫ t : ℝ in Ioi 0, t ^ (α / 2 - 1) * Real.exp (-t * r ^ 2) =
      ∫ t : ℝ in Ioi 0, t ^ (α / 2 - 1) * Real.exp (-(r ^ 2 * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    ring_nf
  rw [hcongr, h1, one_div, Real.inv_rpow (sq_nonneg r), ← Real.rpow_natCast r 2,
    ← Real.rpow_mul hr.le, mul_comm]
  congr 2
  push_cast
  ring

/-- Dual Schwinger integral identity for `0 < α < n` and `r > 0`:
`∫ t in Ioi 0, t ^ (α / 2 - 1) * (2 * t) ^ (-n / 2) * exp (-r ^ 2 / (4 * t))
  = (√2) ^ n * (2 ^ α)⁻¹ * Gamma ((n - α) / 2) * (r ^ (n - α))⁻¹`. -/
private theorem integral_schwinger_freq {n : ℕ} {α r : ℝ} (hαn : α < (n : ℝ)) (hr : 0 < r) :
    ∫ t : ℝ in Ioi 0,
        t ^ (α / 2 - 1) * (2 * t) ^ (-((n : ℝ) / 2)) * Real.exp (-(r ^ 2 / (4 * t))) =
      Real.sqrt 2 ^ n * (2 ^ α)⁻¹ * Real.Gamma (((n : ℝ) - α) / 2) *
        (r ^ ((n : ℝ) - α))⁻¹ := by
  have hβ : 0 < ((n : ℝ) - α) / 2 := by linarith
  have hr4 : 0 < r ^ 2 / 4 := by positivity
  have hcongr :
      ∫ t : ℝ in Ioi 0,
          t ^ (α / 2 - 1) * (2 * t) ^ (-((n : ℝ) / 2)) * Real.exp (-(r ^ 2 / (4 * t))) =
        (2 : ℝ) ^ (-((n : ℝ) / 2)) *
          ∫ t : ℝ in Ioi 0,
            t ^ (-(((n : ℝ) - α) / 2 + 1)) * Real.exp (-((r ^ 2 / 4) / t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [Real.mul_rpow zero_le_two ht.le, div_div, mul_comm (4 : ℝ) t,
      show t ^ (α / 2 - 1) * ((2 : ℝ) ^ (-((n : ℝ) / 2)) * t ^ (-((n : ℝ) / 2))) =
        (2 : ℝ) ^ (-((n : ℝ) / 2)) * (t ^ (α / 2 - 1) * t ^ (-((n : ℝ) / 2))) by ring,
      ← Real.rpow_add ht, mul_assoc]
    congr 3
    ring
  rw [hcongr, TauCeti.integral_rpow_mul_exp_neg_div_Ioi hβ hr4]
  have hbase : (1 / (r ^ 2 / 4)) ^ (((n : ℝ) - α) / 2) =
      (2 : ℝ) ^ ((n : ℝ) - α) * (r ^ ((n : ℝ) - α))⁻¹ := by
    rw [one_div_div, div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow (sq_nonneg r), ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    have h4 : (4 : ℝ) ^ (((n : ℝ) - α) / 2) = (2 : ℝ) ^ ((n : ℝ) - α) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
      congr 1
      ring
    rw [h4]
    congr 2
    push_cast
    ring
  rw [hbase]
  have h2pow : (2 : ℝ) ^ (-((n : ℝ) / 2)) * (2 : ℝ) ^ ((n : ℝ) - α) =
      Real.sqrt 2 ^ n * (2 ^ α)⁻¹ := by
    rw [← Real.rpow_add two_pos, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two, ← Real.rpow_add two_pos]
    congr 1
    ring
  calc (2 : ℝ) ^ (-((n : ℝ) / 2)) *
        ((2 : ℝ) ^ ((n : ℝ) - α) * (r ^ ((n : ℝ) - α))⁻¹ * Real.Gamma (((n : ℝ) - α) / 2))
      = ((2 : ℝ) ^ (-((n : ℝ) / 2)) * (2 : ℝ) ^ ((n : ℝ) - α)) *
          Real.Gamma (((n : ℝ) - α) / 2) * (r ^ ((n : ℝ) - α))⁻¹ := by ring
    _ = Real.sqrt 2 ^ n * (2 ^ α)⁻¹ * Real.Gamma (((n : ℝ) - α) / 2) *
          (r ^ ((n : ℝ) - α))⁻¹ := by rw [h2pow]

/-- Integrability of the dual Schwinger integrand on `Ioi 0` for `α < n` and `r > 0`. -/
private theorem integrableOn_schwinger_freq {n : ℕ} {α r : ℝ} (hαn : α < (n : ℝ)) (hr : 0 < r) :
    IntegrableOn
      (fun t : ℝ ↦
        t ^ (α / 2 - 1) * (2 * t) ^ (-((n : ℝ) / 2)) * Real.exp (-(r ^ 2 / (4 * t))))
      (Ioi 0) := by
  have hβ : 0 < ((n : ℝ) - α) / 2 := by linarith
  have hr4 : 0 < r ^ 2 / 4 := by positivity
  refine IntegrableOn.congr_fun
    ((TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi hβ hr4).const_mul ((2 : ℝ) ^ (-((n : ℝ) / 2))))
    (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  rw [Real.mul_rpow zero_le_two ht.le, div_div, mul_comm (4 : ℝ) t,
    show t ^ (α / 2 - 1) * ((2 : ℝ) ^ (-((n : ℝ) / 2)) * t ^ (-((n : ℝ) / 2))) =
      (2 : ℝ) ^ (-((n : ℝ) / 2)) * (t ^ (α / 2 - 1) * t ^ (-((n : ℝ) / 2))) by ring,
    ← Real.rpow_add ht, mul_assoc]
  congr 3
  ring

/-- Riesz potential Fourier pairing: for `0 < α < finrank ℝ E` and any Schwartz function
`φ : 𝓢(E, ℂ)`, `∫ x, ‖x‖^(-α) * φ x` equals
`(√(2π))^n * rieszGammaInv n α * ∫ ω, ‖ω‖^(-(n - α)) * unitaryFourier φ ω`. -/
theorem riesz_fourier_pairing {α : ℝ} (hα0 : 0 < α) (hαn : α < (Module.finrank ℝ E : ℝ))
    (φ : 𝓢(E, ℂ)) :
    ∫ x : E, ((‖x‖ ^ α : ℝ)⁻¹ : ℂ) * φ x =
      (((Real.sqrt (2 * π)) ^ Module.finrank ℝ E *
        rieszGammaInv (Module.finrank ℝ E) α : ℝ) : ℂ) *
        ∫ ω : E, ((‖ω‖ ^ ((Module.finrank ℝ E : ℝ) - α) : ℝ)⁻¹ : ℂ) *
          unitaryFourier φ ω := by
  set n : ℕ := Module.finrank ℝ E
  have hdim_pos : 0 < n := by
    have : (0 : ℝ) < (n : ℝ) := lt_trans hα0 hαn
    exact_mod_cast this
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hdim_pos
  have hae_ne : ∀ᵐ x : E ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp [measure_singleton]
  let μt : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ × E → ℂ := fun p ↦
    ((p.1 ^ (α / 2 - 1) : ℝ) : ℂ) * Complex.exp (-(p.1 : ℂ) * (‖p.2‖ ^ 2 : ℂ)) * φ p.2
  let G : ℝ × E → ℂ := fun p ↦
    ((p.1 ^ (α / 2 - 1) * (2 * p.1) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) *
      Complex.exp (-((‖p.2‖ ^ 2 / (4 * p.1) : ℝ) : ℂ)) * unitaryFourier φ p.2
  have hF_norm (t : ℝ) (ht : 0 < t) (x : E) :
      ‖F (t, x)‖ = t ^ (α / 2 - 1) * Real.exp (-t * ‖x‖ ^ 2) * ‖φ x‖ := by
    dsimp only [F]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (rpow_nonneg ht.le _),
      Complex.norm_exp]
    have hre : (-(t : ℂ) * (‖x‖ ^ 2 : ℂ)).re = -t * ‖x‖ ^ 2 := by
      have : -(t : ℂ) * (‖x‖ ^ 2 : ℂ) = ((-t * ‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hre]
  have hF_meas : AEStronglyMeasurable F (μt.prod volume) := by
    refine Measurable.aestronglyMeasurable ?_
    have h1 : Measurable (fun p : ℝ × E ↦ ((p.1 ^ (α / 2 - 1) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (measurable_fst.pow_const _)
    have h2 : Measurable (fun p : ℝ × E ↦ Complex.exp (-(p.1 : ℂ) * (‖p.2‖ ^ 2 : ℂ))) :=
      Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp measurable_fst).neg.mul
          ((Complex.continuous_ofReal.measurable.comp
            (continuous_norm.measurable.comp measurable_snd)).pow_const 2))
    exact (h1.mul h2).mul (φ.continuous.measurable.comp measurable_snd)
  have hF_int : Integrable F (μt.prod volume) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [hae_ne] with x hx
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hreal : IntegrableOn (fun t : ℝ ↦ t ^ (α / 2 - 1) * Real.exp (-t * ‖x‖ ^ 2) * ‖φ x‖)
          (Ioi 0) := by
        refine IntegrableOn.congr_fun
          ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := α / 2) (r := ‖x‖ ^ 2)
            (by linarith) (sq_pos_of_pos hxpos)).mul_const ‖φ x‖)
          (fun t _ ↦ by ring_nf) measurableSet_Ioi
      have hm : AEStronglyMeasurable (fun t : ℝ ↦ F (t, x)) μt := by
        dsimp only [F]
        refine Measurable.aestronglyMeasurable ?_
        have h1 : Measurable (fun t : ℝ ↦ ((t ^ (α / 2 - 1) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const _)
        have h2 : Measurable (fun t : ℝ ↦ Complex.exp (-(t : ℂ) * (‖x‖ ^ 2 : ℂ))) :=
          Complex.continuous_exp.measurable.comp
            (Complex.continuous_ofReal.measurable.neg.mul measurable_const)
        exact (h1.mul h2).mul measurable_const
      refine hreal.mono' hm ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      exact (hF_norm t ht x).le
    · have hint_x : Integrable (fun x : E ↦
          Real.Gamma (α / 2) * ‖((‖x‖ ^ α : ℝ)⁻¹ : ℂ) * φ x‖) volume :=
        (integrable_inv_norm_rpow_mul_schwartz hα0 hαn φ).norm.const_mul _
      refine hint_x.congr ?_
      filter_upwards [hae_ne] with x hx
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have h1 : ∫ t : ℝ, ‖F (t, x)‖ ∂μt =
          ∫ t : ℝ in Ioi 0, t ^ (α / 2 - 1) * Real.exp (-t * ‖x‖ ^ 2) * ‖φ x‖ :=
        setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hF_norm t ht x
      rw [h1, integral_mul_const, integral_schwinger_spatial hα0 hxpos,
        norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (rpow_nonneg (norm_nonneg x) α), mul_assoc]
  have hG_norm (t : ℝ) (ht : 0 < t) (ω : E) :
      ‖G (t, ω)‖ = t ^ (α / 2 - 1) * (2 * t) ^ (-((n : ℝ) / 2)) *
        Real.exp (-(‖ω‖ ^ 2 / (4 * t))) * ‖unitaryFourier φ ω‖ := by
    dsimp only [G]
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (rpow_nonneg ht.le _) (rpow_nonneg (by positivity) _)),
      Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
  have huf_cont : Continuous (unitaryFourier φ) := continuous_unitaryFourier φ.integrable
  have hG_meas : AEStronglyMeasurable G (μt.prod volume) := by
    refine Measurable.aestronglyMeasurable ?_
    have h1 : Measurable (fun p : ℝ × E ↦
        ((p.1 ^ (α / 2 - 1) * (2 * p.1) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        ((measurable_fst.pow_const _).mul
          ((measurable_const.mul measurable_fst).pow_const _))
    have h2 : Measurable (fun p : ℝ × E ↦ Complex.exp (-((‖p.2‖ ^ 2 / (4 * p.1) : ℝ) : ℂ))) :=
      Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp
          (((continuous_norm.measurable.comp measurable_snd).pow_const 2).div
            (measurable_const.mul measurable_fst))).neg)
    exact (h1.mul h2).mul (huf_cont.measurable.comp measurable_snd)
  have hG_int : Integrable G (μt.prod volume) := by
    rw [integrable_prod_iff' hG_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [hae_ne] with ω hω
      have hωpos : 0 < ‖ω‖ := norm_pos_iff.mpr hω
      have hreal : IntegrableOn
          (fun t : ℝ ↦ t ^ (α / 2 - 1) * (2 * t) ^ (-((n : ℝ) / 2)) *
            Real.exp (-(‖ω‖ ^ 2 / (4 * t))) * ‖unitaryFourier φ ω‖) (Ioi 0) :=
        (integrableOn_schwinger_freq hαn hωpos).mul_const ‖unitaryFourier φ ω‖
      have hm : AEStronglyMeasurable (fun t : ℝ ↦ G (t, ω)) μt := by
        dsimp only [G]
        refine Measurable.aestronglyMeasurable ?_
        have h1 : Measurable (fun t : ℝ ↦
            ((t ^ (α / 2 - 1) * (2 * t) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp
            ((measurable_id.pow_const _).mul
              ((measurable_const.mul measurable_id).pow_const _))
        have h2 : Measurable (fun t : ℝ ↦ Complex.exp (-((‖ω‖ ^ 2 / (4 * t) : ℝ) : ℂ))) :=
          Complex.continuous_exp.measurable.comp
            ((Complex.continuous_ofReal.measurable.comp
              (measurable_const.div (measurable_const.mul measurable_id))).neg)
        exact (h1.mul h2).mul measurable_const
      refine hreal.mono' hm ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      exact (hG_norm t ht ω).le
    · let cG : ℝ := Real.sqrt 2 ^ n * (2 ^ α)⁻¹ * Real.Gamma (((n : ℝ) - α) / 2)
      have hint_ω : Integrable (fun ω : E ↦
          cG * ‖((‖ω‖ ^ ((n : ℝ) - α) : ℝ)⁻¹ : ℂ) * unitaryFourierSchwartzCLM E φ ω‖) volume :=
        (integrable_inv_norm_rpow_mul_schwartz (α := (n : ℝ) - α) (by linarith) (by linarith)
          (unitaryFourierSchwartzCLM E φ)).norm.const_mul cG
      refine hint_ω.congr ?_
      filter_upwards [hae_ne] with ω hω
      have hωpos : 0 < ‖ω‖ := norm_pos_iff.mpr hω
      have h1 : ∫ t : ℝ, ‖G (t, ω)‖ ∂μt =
          ∫ t : ℝ in Ioi 0, t ^ (α / 2 - 1) * (2 * t) ^ (-((n : ℝ) / 2)) *
            Real.exp (-(‖ω‖ ^ 2 / (4 * t))) * ‖unitaryFourier φ ω‖ :=
        setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hG_norm t ht ω
      rw [h1, integral_mul_const, integral_schwinger_freq hαn hωpos,
        unitaryFourierSchwartzCLM_apply, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (rpow_nonneg (norm_nonneg ω) _)]
      dsimp only [cG]
      ring
  have hLHS : ∫ p : ℝ × E, F p ∂(μt.prod volume) =
      (Real.Gamma (α / 2) : ℂ) * ∫ x : E, ((‖x‖ ^ α : ℝ)⁻¹ : ℂ) * φ x := by
    rw [integral_prod_symm F hF_int, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae_ne] with x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hinner : ∫ t : ℝ, F (t, x) ∂μt =
        ((∫ t : ℝ in Ioi 0, t ^ (α / 2 - 1) * Real.exp (-t * ‖x‖ ^ 2) : ℝ) : ℂ) * φ x := by
      have hrew : ∀ t : ℝ, F (t, x) =
          (((t ^ (α / 2 - 1) * Real.exp (-t * ‖x‖ ^ 2) : ℝ) : ℂ)) * φ x := fun t ↦ by
        dsimp only [F]
        congr 1
        rw [Complex.ofReal_mul, Complex.ofReal_exp]
        congr 2
        push_cast
        ring
      simp_rw [hrew]
      rw [integral_mul_const]
      congr 1
      exact integral_ofReal
    rw [hinner, integral_schwinger_spatial hα0 hxpos, Complex.ofReal_mul, Complex.ofReal_inv,
      mul_assoc]
  have hRHS : ∫ p : ℝ × E, G p ∂(μt.prod volume) =
      ((Real.sqrt 2 ^ n * (2 ^ α)⁻¹ * Real.Gamma (((n : ℝ) - α) / 2) : ℝ) : ℂ) *
        ∫ ω : E, ((‖ω‖ ^ ((n : ℝ) - α) : ℝ)⁻¹ : ℂ) * unitaryFourier φ ω := by
    rw [integral_prod_symm G hG_int, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae_ne] with ω hω
    have hωpos : 0 < ‖ω‖ := norm_pos_iff.mpr hω
    have hinner : ∫ t : ℝ, G (t, ω) ∂μt =
        ((∫ t : ℝ in Ioi 0,
          t ^ (α / 2 - 1) * (2 * t) ^ (-((n : ℝ) / 2)) *
            Real.exp (-(‖ω‖ ^ 2 / (4 * t))) : ℝ) : ℂ) * unitaryFourier φ ω := by
      have hrew : ∀ t : ℝ, G (t, ω) =
          (((t ^ (α / 2 - 1) * (2 * t) ^ (-((n : ℝ) / 2)) *
            Real.exp (-(‖ω‖ ^ 2 / (4 * t))) : ℝ) : ℂ)) * unitaryFourier φ ω := fun t ↦ by
        dsimp only [G]
        congr 1
        rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
      simp_rw [hrew]
      rw [integral_mul_const]
      congr 1
      exact integral_ofReal
    rw [hinner, integral_schwinger_freq hαn hωpos, Complex.ofReal_mul, Complex.ofReal_inv,
      mul_assoc]
  have hFG : ∫ p : ℝ × E, F p ∂(μt.prod volume) = ∫ p : ℝ × E, G p ∂(μt.prod volume) := by
    rw [integral_prod F hF_int, integral_prod G hG_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hF_t : ∫ x : E, F (t, x) =
        ((t ^ (α / 2 - 1) : ℝ) : ℂ) *
          ∫ x : E, Complex.exp (-(t : ℂ) * (‖x‖ ^ 2 : ℂ)) * φ x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [F]
      ring
    have hG_t : ∫ ω : E, G (t, ω) =
        ((t ^ (α / 2 - 1) : ℝ) : ℂ) *
          ∫ ω : E, (((2 * t) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) *
            Complex.exp (-((‖ω‖ ^ 2 / (4 * t) : ℝ) : ℂ)) * unitaryFourier φ ω := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [G]
      rw [Complex.ofReal_mul]
      ring
    rw [hF_t, hG_t, integral_cexp_neg_mul_norm_sq_mul ht φ]
  have hEq : (Real.Gamma (α / 2) : ℂ) * ∫ x : E, ((‖x‖ ^ α : ℝ)⁻¹ : ℂ) * φ x =
      ((Real.sqrt 2 ^ n * (2 ^ α)⁻¹ * Real.Gamma (((n : ℝ) - α) / 2) : ℝ) : ℂ) *
        ∫ ω : E, ((‖ω‖ ^ ((n : ℝ) - α) : ℝ)⁻¹ : ℂ) * unitaryFourier φ ω :=
    hLHS.symm.trans (hFG.trans hRHS)
  have hΓα : (Real.Gamma (α / 2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.Gamma_pos_of_pos (by linarith : 0 < α / 2)).ne'
  have hconst : Real.sqrt (2 * π) ^ n * rieszGammaInv n α =
      Real.sqrt 2 ^ n * (2 ^ α)⁻¹ * Real.Gamma (((n : ℝ) - α) / 2) / Real.Gamma (α / 2) := by
    rw [rieszGammaInv_def, Real.sqrt_mul zero_le_two, mul_pow, inv_pow]
    have hpi_ne : Real.sqrt π ^ n ≠ 0 := pow_ne_zero n (Real.sqrt_pos.mpr pi_pos).ne'
    field_simp [hpi_ne]
  have hmul := congrArg (fun z : ℂ ↦ (Real.Gamma (α / 2) : ℂ)⁻¹ * z) hEq
  rw [← mul_assoc, inv_mul_cancel₀ hΓα, one_mul, ← mul_assoc] at hmul
  rw [hmul, hconst]
  congr 1
  rw [Complex.ofReal_div]
  ring

end RieszPairing

/-! ### Equation `(2.3)` and Lemma 2.2: Fourier Transform of Riesz Potential Multiplication -/

/-- Multiplication operator by the Riesz potential `x ↦ ‖x‖^(-α)`. -/
def rieszPotMul {E : Type*} [NormedAddCommGroup E] (α : ℝ) (u : E → ℂ) (x : E) : ℂ :=
  ((‖x‖ ^ α : ℝ)⁻¹ : ℂ) * u x

/-- Definition unfolding lemma for `rieszPotMul`. -/
theorem rieszPotMul_def {E : Type*} [NormedAddCommGroup E] (α : ℝ) (u : E → ℂ) (x : E) :
    rieszPotMul α u x = ((‖x‖ ^ α : ℝ)⁻¹ : ℂ) * u x := by
  rw [rieszPotMul]

section RieszFourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For `0 < α < finrank ℝ E` and `u : 𝓢(E, ℂ)`, `rieszPotMul α u` is integrable. -/
theorem integrable_rieszPotMul {α : ℝ} (hα0 : 0 < α) (hαn : α < (Module.finrank ℝ E : ℝ))
    (u : 𝓢(E, ℂ)) : Integrable (rieszPotMul α u) volume :=
  integrable_inv_norm_rpow_mul_schwartz hα0 hαn u

/-- Iterated derivative of `t ↦ exp (-I * t)` on `ℝ`. -/
private theorem iteratedDeriv_cexp_neg_I_mul (n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ))) =
      fun t : ℝ ↦ (-Complex.I) ^ n * Complex.exp (-Complex.I * (t : ℂ)) := by
  induction n with
  | zero =>
    ext t
    simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext t
    have h1 : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)))
        ((-Complex.I) * Complex.exp (-Complex.I * (t : ℂ))) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -Complex.I * (s : ℂ)) (-Complex.I) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I)
      simpa [mul_comm] using hlin.cexp
    have h2 := h1.const_mul ((-Complex.I) ^ n)
    rw [h2.deriv, pow_succ]
    ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The plane wave `x ↦ exp (-I * ⟪ω, x⟫)` has temperate growth on `E`. -/
private theorem hasTemperateGrowth_cexp_neg_I_inner (ω : E) :
    Function.HasTemperateGrowth (fun x : E ↦ Complex.exp (-Complex.I * (⟪ω, x⟫ : ℂ))) := by
  have hg : Function.HasTemperateGrowth (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ))) := by
    refine ⟨?_, fun n ↦ ⟨0, 1, fun t ↦ ?_⟩⟩
    · exact (Complex.contDiff_exp.restrict_scalars (𝕜' := ℂ) ℝ).comp
        (contDiff_const.mul Complex.ofRealCLM.contDiff)
    · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_cexp_neg_I_mul,
        norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul,
        Complex.norm_exp, show (-Complex.I * (t : ℂ)).re = 0 by simp, Real.exp_zero,
        pow_zero, mul_one]
  exact hg.comp (Function.hasTemperateGrowth_inner_right ω)

/-- Unitary Fourier transform of multiplication by the Riesz potential: for
`0 < α < finrank ℝ E` and `u : 𝓢(E, ℂ)`, `unitaryFourier (rieszPotMul α u) ω` equals
`rieszGammaInv n α * ∫ η, ‖ω - η‖^(-(n - α)) * unitaryFourier u η`. -/
theorem unitaryFourier_rieszPotMul {α : ℝ} (hα0 : 0 < α) (hαn : α < (Module.finrank ℝ E : ℝ))
    (u : 𝓢(E, ℂ)) (ω : E) :
    unitaryFourier (rieszPotMul α u) ω =
      (rieszGammaInv (Module.finrank ℝ E) α : ℂ) *
        ∫ η : E, ((‖ω - η‖ ^ ((Module.finrank ℝ E : ℝ) - α) : ℝ)⁻¹ : ℂ) *
          unitaryFourier u η := by
  have htg := hasTemperateGrowth_cexp_neg_I_inner ω
  let φ : 𝓢(E, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun x : E ↦ Complex.exp (-Complex.I * (⟪ω, x⟫ : ℂ))) u
  have hφ_apply : ∀ x : E, φ x = Complex.exp (-Complex.I * (⟪ω, x⟫ : ℂ)) * u x := fun x ↦ by
    simpa [φ, smul_eq_mul] using SchwartzMap.smulLeftCLM_apply_apply htg u x
  have hpair := riesz_fourier_pairing hα0 hαn φ
  rw [unitaryFourier_eq_integral]
  have hint_eq : ∫ x : E, Complex.exp (-Complex.I * (⟪ω, x⟫ : ℂ)) * rieszPotMul α u x =
      ∫ x : E, ((‖x‖ ^ α : ℝ)⁻¹ : ℂ) * φ x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [rieszPotMul_def, hφ_apply]
    ring
  rw [hint_eq, hpair, ← mul_assoc]
  have hpref : (((2 * π) ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ) *
      (((Real.sqrt (2 * π)) ^ Module.finrank ℝ E *
        rieszGammaInv (Module.finrank ℝ E) α : ℝ) : ℂ) =
      (rieszGammaInv (Module.finrank ℝ E) α : ℂ) := by
    norm_cast
    rw [← mul_assoc]
    have h1 : (2 * π) ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
        Real.sqrt (2 * π) ^ Module.finrank ℝ E = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul two_pi_pos.le,
        ← Real.rpow_add two_pi_pos]
      have hexp : -((Module.finrank ℝ E : ℝ) / 2) +
          (1 / 2 : ℝ) * (Module.finrank ℝ E : ℝ) = 0 := by ring
      rw [hexp, Real.rpow_zero]
    rw [h1, one_mul]
  rw [hpref]
  congr 1
  have huf_φ : ∀ ξ : E, unitaryFourier φ ξ = unitaryFourier u (ξ + ω) := fun ξ ↦ by
    have hfn : (φ : E → ℂ) = fun x ↦ Complex.exp (-Complex.I * (⟪ω, x⟫ : ℂ)) * u x :=
      funext hφ_apply
    rw [hfn]
    exact unitaryFourier_mul_cexp_neg_inner u ω ξ
  have hshift := integral_add_right_eq_self (μ := (volume : Measure E))
    (fun η : E ↦ ((‖ω - η‖ ^ ((Module.finrank ℝ E : ℝ) - α) : ℝ)⁻¹ : ℂ) * unitaryFourier u η) ω
  rw [← hshift]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [huf_φ ξ]
  have hnorm : ‖ω - (ξ + ω)‖ = ‖ξ‖ := by
    rw [add_comm ξ ω, sub_add_cancel_left, norm_neg]
  rw [hnorm]

end RieszFourier

/-! ### Equations `(2.5)`–`(2.8)`: 3D Coulomb Potential and Momentum-Space Kernel Operator -/

/-- The three-dimensional Coulomb potential `V(x) = ‖x‖⁻¹` on `Vec3`. -/
def coulomb3D (x : Vec3) : ℝ :=
  ‖x‖⁻¹

/-- Definition unfolding lemma for `coulomb3D`. -/
theorem coulomb3D_def (x : Vec3) : coulomb3D x = ‖x‖⁻¹ := by
  rw [coulomb3D]

/-- The three-dimensional momentum-space Coulomb integral operator
`K f ω = (2 * π ^ 2)⁻¹ * ∫ η, ‖ω - η‖⁻² * f η`. -/
def coulombKernelOp (f : Vec3 → ℂ) (ω : Vec3) : ℂ :=
  (((2 * π ^ 2)⁻¹ : ℝ) : ℂ) * ∫ η : Vec3, (((‖ω - η‖ ^ 2)⁻¹ : ℝ) : ℂ) * f η

/-- Definition unfolding lemma for `coulombKernelOp`. -/
theorem coulombKernelOp_def (f : Vec3 → ℂ) (ω : Vec3) :
    coulombKernelOp f ω =
      (((2 * π ^ 2)⁻¹ : ℝ) : ℂ) * ∫ η : Vec3, (((‖ω - η‖ ^ 2)⁻¹ : ℝ) : ℂ) * f η := by
  rw [coulombKernelOp]

/-- The product of the 3D Coulomb potential with any Schwartz function `u : 𝓢(Vec3, ℂ)` is
integrable. -/
theorem integrable_coulomb3D_mul (u : 𝓢(Vec3, ℂ)) :
    Integrable (fun x : Vec3 ↦ (coulomb3D x : ℂ) * u x) volume := by
  have h := integrable_rieszPotMul (E := Vec3) (α := 1) one_pos (by rw [finrank_vec3]; norm_num) u
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [rieszPotMul_def, coulomb3D_def, Real.rpow_one, Complex.ofReal_inv]

/-- For every Schwartz function `u : 𝓢(Vec3, ℂ)`,
`unitaryFourier (coulomb3D * u) = coulombKernelOp (unitaryFourier u)`. -/
theorem unitaryFourier_coulomb3D_mul (u : 𝓢(Vec3, ℂ)) (ω : Vec3) :
    unitaryFourier (fun x : Vec3 ↦ (coulomb3D x : ℂ) * u x) ω =
      coulombKernelOp (unitaryFourier u) ω := by
  have hfn : (fun x : Vec3 ↦ (coulomb3D x : ℂ) * u x) = rieszPotMul 1 u := by
    ext x
    rw [rieszPotMul_def, coulomb3D_def, Real.rpow_one, Complex.ofReal_inv]
  rw [hfn, unitaryFourier_rieszPotMul (E := Vec3) (α := 1) one_pos
    (by rw [finrank_vec3]; norm_num) u ω, finrank_vec3, rieszGammaInv_three_one,
    coulombKernelOp_def]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  dsimp only
  have hexp : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  rw [hexp, Real.rpow_two, Complex.ofReal_inv]

/-- For every Schwartz function `f : 𝓢(Vec3, ℂ)`, `coulombKernelOp f` is continuous. -/
theorem continuous_coulombKernelOp (f : 𝓢(Vec3, ℂ)) : Continuous (coulombKernelOp f) := by
  let u : 𝓢(Vec3, ℂ) := unitaryFourierInvSchwartzCLM Vec3 f
  have huf : unitaryFourier u = (f : Vec3 → ℂ) := by
    ext ω
    rw [← unitaryFourierSchwartzCLM_apply]
    simp [u]
  have heq : coulombKernelOp f = unitaryFourier (fun x : Vec3 ↦ (coulomb3D x : ℂ) * u x) := by
    ext ω
    rw [unitaryFourier_coulomb3D_mul u ω, huf]
  rw [heq]
  exact continuous_unitaryFourier (integrable_coulomb3D_mul u)

/-! ### Lemma 2.3: Weighted `L¹` Estimate for the 3D Coulomb Kernel Operator -/

/-- The weighted `L¹` operator bound constant `κ(ϑ) = 2 Γ((ϑ - 1)/2) / (√π Γ(ϑ/2))`. -/
def kappa (ϑ : ℝ) : ℝ :=
  2 * Real.Gamma ((ϑ - 1) / 2) / (Real.sqrt π * Real.Gamma (ϑ / 2))

/-- Definition unfolding lemma for `kappa`. -/
theorem kappa_def (ϑ : ℝ) :
    kappa ϑ = 2 * Real.Gamma ((ϑ - 1) / 2) / (Real.sqrt π * Real.Gamma (ϑ / 2)) := by
  rw [kappa]

/-- Positivity of `kappa ϑ` for `1 < ϑ`. -/
theorem kappa_pos {ϑ : ℝ} (hϑ : 1 < ϑ) : 0 < kappa ϑ := by
  rw [kappa_def]
  have h1 : 0 < Real.Gamma ((ϑ - 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma (ϑ / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hpi : 0 < Real.sqrt π := Real.sqrt_pos.mpr pi_pos
  positivity

/-- Value of `kappa` at `ϑ = 2`: `kappa 2 = 2`. -/
theorem kappa_two : kappa 2 = 2 := by
  rw [kappa_def]
  have h1 : ((2 : ℝ) - 1) / 2 = 1 / 2 := by norm_num
  have h2 : (2 : ℝ) / 2 = 1 := by norm_num
  rw [h1, h2, Real.Gamma_one_half_eq, Real.Gamma_one, mul_one]
  have hpi : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
  field_simp [hpi]

/-- Radial Beta-function integral `∫ r in Ioi 0, (1 + r ^ 2) ^ (-ϑ / 2)` for `1 < ϑ`. -/
private theorem integral_one_add_sq_rpow_Ioi {ϑ : ℝ} (hϑ : 1 < ϑ) :
    IntegrableOn (fun r : ℝ ↦ (1 + r ^ 2) ^ (-ϑ / 2)) (Ioi 0) volume ∧
      ∫ r : ℝ in Ioi 0, (1 + r ^ 2) ^ (-ϑ / 2) =
        (1 / 2) * (Real.sqrt π * Real.Gamma ((ϑ - 1) / 2) / Real.Gamma (ϑ / 2)) := by
  let h : ℝ → ℝ := fun r ↦ r ^ 2 / (1 + r ^ 2)
  let h' : ℝ → ℝ := fun r ↦ 2 * r / (1 + r ^ 2) ^ 2
  let g : ℝ → ℝ := fun t ↦ t ^ ((1 : ℝ) / 2 - 1) * (1 - t) ^ ((ϑ - 1) / 2 - 1)
  have hh_img : h '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext t
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hrpos : 0 < r := hr
      refine ⟨by dsimp only [h]; positivity, ?_⟩
      dsimp only [h]
      rw [div_lt_one (by positivity)]
      linarith
    · rintro ⟨ht0, ht1⟩
      have h1mt : 0 < 1 - t := sub_pos.mpr ht1
      refine ⟨Real.sqrt (t / (1 - t)), Real.sqrt_pos.mpr (div_pos ht0 h1mt), ?_⟩
      dsimp only [h]
      rw [Real.sq_sqrt (div_nonneg ht0.le h1mt.le)]
      field_simp [h1mt.ne']
      ring
  have hh_inj : InjOn h (Ioi (0 : ℝ)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    dsimp only [h] at heq
    have hd1 : 1 + r₁ ^ 2 ≠ 0 := by positivity
    have hd2 : 1 + r₂ ^ 2 ≠ 0 := by positivity
    rw [div_eq_div_iff hd1 hd2] at heq
    have hr1 : 0 < r₁ := hr₁
    have hr2 : 0 < r₂ := hr₂
    nlinarith
  have hh_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt h (h' r) (Ioi 0) r := by
    intro r _
    have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hd2 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * r) r :=
      hd1.const_add (1 : ℝ)
    have hdiv := hd1.div hd2 (by positivity : 1 + r ^ 2 ≠ 0)
    have hval : (2 * r * (1 + r ^ 2) - r ^ 2 * (2 * r)) / (1 + r ^ 2) ^ 2 = h' r := by
      dsimp only [h']
      ring
    rw [hval] at hdiv
    exact hdiv.hasDerivWithinAt
  have hjac_eq : ∀ r ∈ Ioi (0 : ℝ), |h' r| • g (h r) = 2 * (1 + r ^ 2) ^ (-ϑ / 2) := by
    intro r (hr : 0 < r)
    have hden : 0 < 1 + r ^ 2 := by positivity
    have h1mh : 1 - h r = (1 + r ^ 2)⁻¹ := by
      dsimp only [h]
      field_simp [hden.ne']
      ring
    have habs : |h' r| = 2 * r / (1 + r ^ 2) ^ 2 := abs_of_pos (by dsimp only [h']; positivity)
    rw [smul_eq_mul, habs]
    dsimp only [g]
    rw [h1mh]
    have hpow1 : (h r) ^ ((1 : ℝ) / 2 - 1) = r⁻¹ * (1 + r ^ 2) ^ ((1 : ℝ) / 2) := by
      dsimp only [h]
      have hr2 : (r ^ 2) ^ ((1 : ℝ) / 2 - 1) = r⁻¹ := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le,
          show (2 : ℕ) * ((1 : ℝ) / 2 - 1) = -1 by norm_num, Real.rpow_neg_one]
      have hd : (1 + r ^ 2) ^ ((1 : ℝ) / 2 - 1) = ((1 + r ^ 2) ^ ((1 : ℝ) / 2))⁻¹ := by
        rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg hden.le]
      rw [Real.div_rpow (sq_nonneg r) hden.le, hr2, hd, div_inv_eq_mul]
    have hpow2 : ((1 + r ^ 2)⁻¹) ^ ((ϑ - 1) / 2 - 1) =
        (1 + r ^ 2) ^ (-((ϑ - 1) / 2 - 1)) := by
      rw [Real.inv_rpow hden.le, ← Real.rpow_neg hden.le]
    have hpow3 : ((1 + r ^ 2) ^ 2)⁻¹ = (1 + r ^ 2) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_natCast (1 + r ^ 2) 2, ← Real.rpow_neg hden.le]
      norm_num
    rw [hpow1, hpow2, div_eq_mul_inv, hpow3]
    calc 2 * r * (1 + r ^ 2) ^ (-(2 : ℝ)) *
          (r⁻¹ * (1 + r ^ 2) ^ ((1 : ℝ) / 2) * (1 + r ^ 2) ^ (-((ϑ - 1) / 2 - 1)))
        = 2 * (r * r⁻¹) * ((1 + r ^ 2) ^ (-(2 : ℝ)) *
            ((1 + r ^ 2) ^ ((1 : ℝ) / 2) * (1 + r ^ 2) ^ (-((ϑ - 1) / 2 - 1)))) := by ring
      _ = 2 * 1 * (1 + r ^ 2) ^ (-(2 : ℝ) + ((1 : ℝ) / 2 + -((ϑ - 1) / 2 - 1))) := by
            rw [mul_inv_cancel₀ hr.ne', ← Real.rpow_add hden, ← Real.rpow_add hden]
      _ = 2 * (1 + r ^ 2) ^ (-ϑ / 2) := by
            rw [mul_one]
            congr 2
            ring
  let u : ℂ := ((1 / 2 : ℝ) : ℂ)
  let v : ℂ := (((ϑ - 1) / 2 : ℝ) : ℂ)
  have hu : 0 < u.re := by simp [u]
  have hv : 0 < v.re := by simp [v]; linarith
  have hbeta_pt : ∀ t ∈ Ioo (0 : ℝ) 1,
      (t : ℂ) ^ (u - 1) * (1 - (t : ℂ)) ^ (v - 1) = (g t : ℂ) := by
    intro t ht
    dsimp only [g, u, v]
    have ht0 : 0 ≤ t := ht.1.le
    have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    rw [Complex.ofReal_mul, Complex.ofReal_cpow ht0, Complex.ofReal_cpow h1t0,
      Complex.ofReal_sub, Complex.ofReal_one]
    push_cast
    rfl
  have hconv_Ioo : IntegrableOn (fun t : ℝ ↦ (g t : ℂ)) (Ioo 0 1) volume := by
    have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent hu hv)
    exact IntegrableOn.congr_fun h1 hbeta_pt measurableSet_Ioo
  have hg_int : IntegrableOn g (Ioo 0 1) volume :=
    Complex.reCLM.integrable_comp hconv_Ioo
  have hg_val : ∫ t : ℝ in Ioo 0 1, g t =
      Real.sqrt π * Real.Gamma ((ϑ - 1) / 2) / Real.Gamma (ϑ / 2) := by
    have hbeta_c : ((∫ t : ℝ in Ioo 0 1, g t : ℝ) : ℂ) = Complex.betaIntegral u v := by
      have hof : ∫ t : ℝ in Ioo 0 1, (g t : ℂ) = ((∫ t : ℝ in Ioo 0 1, g t : ℝ) : ℂ) :=
        integral_ofReal
      rw [← hof, Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact (setIntegral_congr_fun measurableSet_Ioo hbeta_pt).symm
    have hgam := Complex.Gamma_mul_Gamma_eq_betaIntegral hu hv
    rw [← hbeta_c] at hgam
    have huv : u + v = ((ϑ / 2 : ℝ) : ℂ) := by
      dsimp only [u, v]
      push_cast
      ring
    rw [huv, show u = ((1 / 2 : ℝ) : ℂ) from rfl, show v = (((ϑ - 1) / 2 : ℝ) : ℂ) from rfl,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at hgam
    have hgam_r : Real.Gamma (1 / 2) * Real.Gamma ((ϑ - 1) / 2) =
        Real.Gamma (ϑ / 2) * ∫ t : ℝ in Ioo 0 1, g t := by
      exact_mod_cast hgam
    rw [Real.Gamma_one_half_eq] at hgam_r
    have hΓpos : Real.Gamma (ϑ / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [hΓpos]
    linarith
  have h2int : IntegrableOn (fun r : ℝ ↦ 2 * (1 + r ^ 2) ^ (-ϑ / 2)) (Ioi 0) volume := by
    have h1 := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi hh_deriv hh_inj g).mp (hh_img.symm ▸ hg_int)
    exact IntegrableOn.congr_fun h1 hjac_eq measurableSet_Ioi
  have hint : IntegrableOn (fun r : ℝ ↦ (1 + r ^ 2) ^ (-ϑ / 2)) (Ioi 0) volume := by
    refine IntegrableOn.congr_fun (h2int.const_mul (2 : ℝ)⁻¹) (fun r _ ↦ ?_) measurableSet_Ioi
    ring
  have hval : ∫ r : ℝ in Ioi 0, (1 + r ^ 2) ^ (-ϑ / 2) =
      (1 / 2) * (Real.sqrt π * Real.Gamma ((ϑ - 1) / 2) / Real.Gamma (ϑ / 2)) := by
    have h1 := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi hh_deriv hh_inj g
    rw [hh_img, hg_val, setIntegral_congr_fun measurableSet_Ioi hjac_eq, integral_const_mul] at h1
    linarith
  exact ⟨hint, hval⟩

/-- Exact 3D weighted Coulomb-kernel integral at the origin: for `1 < ϑ`,
`∫ ω : Vec3, (‖ω‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) = π ^ 2 * kappa ϑ`. -/
theorem integral_inv_norm_sq_mul_weight {ϑ : ℝ} (hϑ : 1 < ϑ) :
    Integrable (fun ω : Vec3 ↦ (‖ω‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) volume ∧
      ∫ ω : Vec3, (‖ω‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) = π ^ 2 * kappa ϑ := by
  have : Nontrivial Vec3 := Module.nontrivial_of_finrank_pos (by rw [finrank_vec3]; norm_num)
  obtain ⟨hrad_int, hrad_val⟩ := integral_one_add_sq_rpow_Ioi hϑ
  have hrad_congr : ∀ r ∈ Ioi (0 : ℝ),
      r ^ (Module.finrank ℝ Vec3 - 1) • ((r ^ 2)⁻¹ * (1 + r ^ 2) ^ (-ϑ / 2)) =
        (1 + r ^ 2) ^ (-ϑ / 2) := by
    intro r (hr : 0 < r)
    rw [finrank_vec3, smul_eq_mul, show 3 - 1 = 2 by rfl, ← mul_assoc,
      mul_inv_cancel₀ (sq_pos_of_pos hr).ne', one_mul]
  have hint : Integrable (fun ω : Vec3 ↦ (‖ω‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) volume := by
    rw [MeasureTheory.integrable_fun_norm_addHaar (μ := (volume : Measure Vec3))
      (f := fun r : ℝ ↦ (r ^ 2)⁻¹ * (1 + r ^ 2) ^ (-ϑ / 2))]
    exact IntegrableOn.congr_fun hrad_int (fun r hr ↦ (hrad_congr r hr).symm) measurableSet_Ioi
  have hvol : (volume : Measure Vec3).real (ball (0 : Vec3) 1) = π * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have hval : ∫ ω : Vec3, (‖ω‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) = π ^ 2 * kappa ϑ := by
    rw [MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure Vec3))
      (f := fun r : ℝ ↦ (r ^ 2)⁻¹ * (1 + r ^ 2) ^ (-ϑ / 2)),
      setIntegral_congr_fun measurableSet_Ioi hrad_congr, hrad_val, finrank_vec3, hvol,
      nsmul_eq_mul, smul_eq_mul, kappa_def]
    have hsq : Real.sqrt π ^ 2 = π := Real.sq_sqrt pi_pos.le
    have hpi : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
    have hΓ : Real.Gamma (ϑ / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [hpi, hΓ]
    push_cast
    nlinarith [hsq]
  exact ⟨hint, hval⟩

/-- Uniform weighted integral bound for the shifted 3D Coulomb kernel: for `1 < ϑ` and every
`η : Vec3`, `∫ ω : Vec3, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) ≤ 2 * π ^ 2 * kappa ϑ`. -/
theorem integral_coulomb_kernel_weight_le {ϑ : ℝ} (hϑ : 1 < ϑ) (η : Vec3) :
    Integrable (fun ω : Vec3 ↦ (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) volume ∧
      ∫ ω : Vec3, (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) ≤ 2 * π ^ 2 * kappa ϑ := by
  let f : Vec3 → ℝ := fun ω ↦ (‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)
  let w : Vec3 → ℝ := fun ω ↦ (‖ω‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)
  obtain ⟨hw_int, hw_eq⟩ := integral_inv_norm_sq_mul_weight hϑ
  have hw_nonneg : ∀ ω : Vec3, 0 ≤ w ω := fun ω ↦ by dsimp only [w]; positivity
  have hf_nonneg : ∀ ω : Vec3, 0 ≤ f ω := fun ω ↦ by dsimp only [f]; positivity
  have hf_meas : AEStronglyMeasurable f volume := by
    refine Measurable.aestronglyMeasurable ?_
    have h1 : Measurable (fun ω : Vec3 ↦ (‖ω - η‖ ^ 2)⁻¹) :=
      ((continuous_norm.comp (continuous_id.sub continuous_const)).measurable.pow_const 2).inv
    have h2 : Measurable (fun ω : Vec3 ↦ (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) :=
      (measurable_const.add (continuous_norm.measurable.pow_const 2)).pow_const _
    exact h1.mul h2
  let Ω₁ : Set Vec3 := {ω : Vec3 | ‖ω‖ ≤ ‖ω - η‖}
  have hΩ₁ : MeasurableSet Ω₁ :=
    measurableSet_le continuous_norm.measurable
      (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
  have hae_ne : ∀ᵐ ω : Vec3 ∂volume, ω ≠ 0 := by
    rw [ae_iff]
    simp [measure_singleton]
  have hle1 : ∀ᵐ ω : Vec3 ∂(volume.restrict Ω₁), f ω ≤ w ω := by
    filter_upwards [ae_restrict_of_ae hae_ne, ae_restrict_mem hΩ₁] with ω hω0 hω1
    have hω1' : ‖ω‖ ≤ ‖ω - η‖ := hω1
    have hpos : 0 < ‖ω‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hω0)
    have hsq : ‖ω‖ ^ 2 ≤ ‖ω - η‖ ^ 2 := by nlinarith [norm_nonneg ω, norm_nonneg (ω - η)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hpos hsq) (by positivity)
  have hle2 : ∀ᵐ ω : Vec3 ∂(volume.restrict Ω₁ᶜ), f ω ≤ w (ω - η) := by
    filter_upwards [ae_restrict_mem hΩ₁.compl] with ω hω2
    have hlt : ‖ω - η‖ < ‖ω‖ := lt_of_not_ge hω2
    have h1 : 1 + ‖ω - η‖ ^ 2 ≤ 1 + ‖ω‖ ^ 2 := by
      nlinarith [norm_nonneg ω, norm_nonneg (ω - η)]
    have hpow : (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) ≤ (1 + ‖ω - η‖ ^ 2) ^ (-ϑ / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hf_on1 : IntegrableOn f Ω₁ volume := by
    refine hw_int.integrableOn.mono' hf_meas.restrict ?_
    filter_upwards [hle1] with ω hω
    rw [Real.norm_of_nonneg (hf_nonneg ω)]
    exact hω
  have hw_shift_int : Integrable (fun ω : Vec3 ↦ w (ω - η)) volume := hw_int.comp_sub_right η
  have hf_on2 : IntegrableOn f Ω₁ᶜ volume := by
    refine hw_shift_int.integrableOn.mono' hf_meas.restrict ?_
    filter_upwards [hle2] with ω hω
    rw [Real.norm_of_nonneg (hf_nonneg ω)]
    exact hω
  have hf_int : Integrable f volume := by
    rw [← integrableOn_univ, ← union_compl_self Ω₁]
    exact hf_on1.union hf_on2
  have hI1 : ∫ ω : Vec3 in Ω₁, f ω ≤ π ^ 2 * kappa ϑ := by
    calc ∫ ω : Vec3 in Ω₁, f ω
        ≤ ∫ ω : Vec3 in Ω₁, w ω := integral_mono_ae hf_on1 hw_int.integrableOn hle1
      _ ≤ ∫ ω : Vec3, w ω := setIntegral_le_integral hw_int (Eventually.of_forall hw_nonneg)
      _ = π ^ 2 * kappa ϑ := hw_eq
  have hI2 : ∫ ω : Vec3 in Ω₁ᶜ, f ω ≤ π ^ 2 * kappa ϑ := by
    calc ∫ ω : Vec3 in Ω₁ᶜ, f ω
        ≤ ∫ ω : Vec3 in Ω₁ᶜ, w (ω - η) :=
          integral_mono_ae hf_on2 hw_shift_int.integrableOn hle2
      _ ≤ ∫ ω : Vec3, w (ω - η) :=
          setIntegral_le_integral hw_shift_int (Eventually.of_forall fun ω ↦ hw_nonneg (ω - η))
      _ = ∫ ω : Vec3, w ω := integral_sub_right_eq_self w η
      _ = π ^ 2 * kappa ϑ := hw_eq
  have hsum : ∫ ω : Vec3, f ω ≤ 2 * π ^ 2 * kappa ϑ := by
    rw [← integral_add_compl hΩ₁ hf_int]
    linarith
  exact ⟨hf_int, hsum⟩

/-- Tonelli weighted `lintegral` bound for `coulombKernelOp`: for `1 < ϑ` and any
`AEStronglyMeasurable` function `f : Vec3 → ℂ`,
`∫⁻ ω, ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖coulombKernelOp f ω‖ₑ` is at most
`ofReal (kappa ϑ) * ∫⁻ η, ‖f η‖ₑ`. -/
theorem lintegral_weight_mul_enorm_coulombKernelOp_le {ϑ : ℝ} (hϑ : 1 < ϑ) {f : Vec3 → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    ∫⁻ ω : Vec3, ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖coulombKernelOp f ω‖ₑ ≤
      ENNReal.ofReal (kappa ϑ) * ∫⁻ η : Vec3, ‖f η‖ₑ := by
  have henorm_ofReal : ∀ {r : ℝ}, 0 ≤ r → ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := fun {r} hr ↦ by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]
  have hpt : ∀ ω : Vec3,
      ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖coulombKernelOp f ω‖ₑ ≤
        ENNReal.ofReal ((2 * π ^ 2)⁻¹) *
          ∫⁻ η : Vec3,
            ENNReal.ofReal ((‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖f η‖ₑ := by
    intro ω
    rw [coulombKernelOp_def, eNorm_mul, henorm_ofReal (by positivity)]
    calc ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) *
          (ENNReal.ofReal ((2 * π ^ 2)⁻¹) *
            ‖∫ η : Vec3, (((‖ω - η‖ ^ 2)⁻¹ : ℝ) : ℂ) * f η‖ₑ)
        ≤ ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) *
            (ENNReal.ofReal ((2 * π ^ 2)⁻¹) *
              ∫⁻ η : Vec3, ‖(((‖ω - η‖ ^ 2)⁻¹ : ℝ) : ℂ) * f η‖ₑ) := by
          gcongr
          exact eNorm_integral_le_lintegral_eNorm _
      _ = ENNReal.ofReal ((2 * π ^ 2)⁻¹) *
            (ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) *
              ∫⁻ η : Vec3, ENNReal.ofReal ((‖ω - η‖ ^ 2)⁻¹) * ‖f η‖ₑ) := by
          rw [← mul_assoc, mul_comm (ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2))), mul_assoc]
          congr 2
          refine lintegral_congr fun η ↦ ?_
          rw [eNorm_mul, henorm_ofReal (by positivity)]
      _ = ENNReal.ofReal ((2 * π ^ 2)⁻¹) *
            ∫⁻ η : Vec3,
              ENNReal.ofReal ((‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖f η‖ₑ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          refine lintegral_congr fun η ↦ ?_
          rw [← mul_assoc, ENNReal.ofReal_mul (by positivity),
            mul_comm (ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)))]
  have hmeas_prod : AEMeasurable
      (fun p : Vec3 × Vec3 ↦
        ENNReal.ofReal ((‖p.1 - p.2‖ ^ 2)⁻¹ * (1 + ‖p.1‖ ^ 2) ^ (-ϑ / 2)) * ‖f p.2‖ₑ)
      (volume.prod volume) := by
    have hker : Measurable (fun p : Vec3 × Vec3 ↦
        ENNReal.ofReal ((‖p.1 - p.2‖ ^ 2)⁻¹ * (1 + ‖p.1‖ ^ 2) ^ (-ϑ / 2))) := by
      refine ENNReal.measurable_ofReal.comp ?_
      have h1 : Measurable (fun p : Vec3 × Vec3 ↦ (‖p.1 - p.2‖ ^ 2)⁻¹) :=
        ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const 2).inv
      have h2 : Measurable (fun p : Vec3 × Vec3 ↦ (1 + ‖p.1‖ ^ 2) ^ (-ϑ / 2)) :=
        Measurable.pow_const
          (measurable_const.add ((continuous_norm.comp continuous_fst).measurable.pow_const 2)) _
      exact h1.mul h2
    exact hker.aemeasurable.mul
      (hf.eNorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  calc ∫⁻ ω : Vec3, ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖coulombKernelOp f ω‖ₑ
      ≤ ∫⁻ ω : Vec3, ENNReal.ofReal ((2 * π ^ 2)⁻¹) *
          ∫⁻ η : Vec3,
            ENNReal.ofReal ((‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖f η‖ₑ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal ((2 * π ^ 2)⁻¹) *
          ∫⁻ ω : Vec3, ∫⁻ η : Vec3,
            ENNReal.ofReal ((‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖f η‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ((2 * π ^ 2)⁻¹) *
          ∫⁻ η : Vec3, ∫⁻ ω : Vec3,
            ENNReal.ofReal ((‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖f η‖ₑ := by
        rw [lintegral_lintegral_swap hmeas_prod]
    _ = ENNReal.ofReal ((2 * π ^ 2)⁻¹) *
          ∫⁻ η : Vec3,
            (∫⁻ ω : Vec3, ENNReal.ofReal ((‖ω - η‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2))) *
              ‖f η‖ₑ := by
        congr 1
        refine lintegral_congr fun η ↦ ?_
        exact lintegral_mul_const'' _ (by
          refine (ENNReal.measurable_ofReal.comp ?_).aemeasurable
          have h1 : Measurable (fun ω : Vec3 ↦ (‖ω - η‖ ^ 2)⁻¹) :=
            ((continuous_norm.comp (continuous_id.sub continuous_const)).measurable.pow_const 2).inv
          have h2 : Measurable (fun ω : Vec3 ↦ (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) :=
            (measurable_const.add (continuous_norm.measurable.pow_const 2)).pow_const _
          exact h1.mul h2)
    _ ≤ ENNReal.ofReal ((2 * π ^ 2)⁻¹) *
          ∫⁻ η : Vec3, ENNReal.ofReal (2 * π ^ 2 * kappa ϑ) * ‖f η‖ₑ := by
        gcongr with η
        obtain ⟨hint, hle⟩ := integral_coulomb_kernel_weight_le hϑ η
        rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity)]
        exact ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal ((2 * π ^ 2)⁻¹) *
          (ENNReal.ofReal (2 * π ^ 2 * kappa ϑ) * ∫⁻ η : Vec3, ‖f η‖ₑ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (kappa ϑ) * ∫⁻ η : Vec3, ‖f η‖ₑ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have hpi2 : (2 * π ^ 2 : ℝ) ≠ 0 := by positivity
        field_simp [hpi2]

/-- Weighted `L¹` bound for `coulombKernelOp` on any integrable function `f : Vec3 → ℂ`:
for `1 < ϑ`, `ω ↦ (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖` is integrable with
integral at most `kappa ϑ * ∫ ω, ‖f ω‖`. -/
theorem coulombKernelOp_weightedL1_bound_of_integrable {ϑ : ℝ} (hϑ : 1 < ϑ) {f : Vec3 → ℂ}
    (hf : Integrable f volume) :
    Integrable (fun ω : Vec3 ↦ (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖) volume ∧
      ∫ ω : Vec3, (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖ ≤
        kappa ϑ * ∫ ω : Vec3, ‖f ω‖ := by
  have hK_meas : AEStronglyMeasurable
      (fun p : Vec3 × Vec3 ↦ (((‖p.1 - p.2‖ ^ 2)⁻¹ : ℝ) : ℂ) * f p.2)
      (volume.prod volume) := by
    have h1 : Measurable (fun p : Vec3 × Vec3 ↦ (((‖p.1 - p.2‖ ^ 2)⁻¹ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const 2).inv)
    exact h1.aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hKf_meas : AEStronglyMeasurable (coulombKernelOp f) volume := by
    have h1 : AEStronglyMeasurable
        (fun ω : Vec3 ↦ ∫ η : Vec3, (((‖ω - η‖ ^ 2)⁻¹ : ℝ) : ℂ) * f η) volume :=
      hK_meas.integral_prod_right'
    have h2 : coulombKernelOp f = fun ω : Vec3 ↦
        (((2 * π ^ 2)⁻¹ : ℝ) : ℂ) * ∫ η : Vec3, (((‖ω - η‖ ^ 2)⁻¹ : ℝ) : ℂ) * f η :=
      funext (coulombKernelOp_def f)
    rw [h2]
    exact h1.const_mul (((2 * π ^ 2)⁻¹ : ℝ) : ℂ)
  have hw_meas : AEStronglyMeasurable
      (fun ω : Vec3 ↦ (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖) volume :=
    ((measurable_const.add (continuous_norm.measurable.pow_const 2)).pow_const
      _).aestronglyMeasurable.mul hKf_meas.norm
  have hlin := lintegral_weight_mul_enorm_coulombKernelOp_le hϑ hf.aestronglyMeasurable
  have henorm_eq : ∀ ω : Vec3,
      ‖(1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖‖ₑ =
        ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖coulombKernelOp f ω‖ₑ := fun ω ↦ by
    rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_mul (by positivity), ofReal_norm]
  have hfin : HasFiniteIntegral
      (fun ω : Vec3 ↦ (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖) volume := by
    rw [hasFiniteIntegral_iff_eNorm]
    simp_rw [henorm_eq]
    exact lt_of_le_of_lt hlin (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)
  have hint : Integrable
      (fun ω : Vec3 ↦ (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖) volume :=
    ⟨hw_meas, hfin⟩
  have hle : ∫ ω : Vec3, (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖ ≤
      kappa ϑ * ∫ ω : Vec3, ‖f ω‖ := by
    have hnonneg_rhs : 0 ≤ kappa ϑ * ∫ ω : Vec3, ‖f ω‖ :=
      mul_nonneg (kappa_pos hϑ).le (integral_nonneg fun _ ↦ norm_nonneg _)
    rw [← ENNReal.ofReal_le_ofReal_iff hnonneg_rhs,
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity),
      ENNReal.ofReal_mul (kappa_pos hϑ).le,
      ofReal_integral_eq_lintegral_ofReal hf.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    calc ∫⁻ ω : Vec3, ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖)
        = ∫⁻ ω : Vec3, ENNReal.ofReal ((1 + ‖ω‖ ^ 2) ^ (-ϑ / 2)) * ‖coulombKernelOp f ω‖ₑ := by
          refine lintegral_congr fun ω ↦ ?_
          rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
      _ ≤ ENNReal.ofReal (kappa ϑ) * ∫⁻ η : Vec3, ‖f η‖ₑ := hlin
      _ = ENNReal.ofReal (kappa ϑ) * ∫⁻ η : Vec3, ENNReal.ofReal ‖f η‖ := by
          congr 1
          refine lintegral_congr fun η ↦ (ofReal_norm (f η)).symm
  exact ⟨hint, hle⟩

/-- Weighted `L¹` estimate for the 3D Coulomb kernel operator: for `1 < ϑ` and every Schwartz
function `f : 𝓢(Vec3, ℂ)`,
`∫ ω, (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖ ≤ kappa ϑ * ∫ ω, ‖f ω‖`. -/
theorem coulombKernelOp_weightedL1_bound {ϑ : ℝ} (hϑ : 1 < ϑ) (f : 𝓢(Vec3, ℂ)) :
    Integrable (fun ω : Vec3 ↦ (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖) volume ∧
      ∫ ω : Vec3, (1 + ‖ω‖ ^ 2) ^ (-ϑ / 2) * ‖coulombKernelOp f ω‖ ≤
        kappa ϑ * ∫ ω : Vec3, ‖f ω‖ :=
  coulombKernelOp_weightedL1_bound_of_integrable hϑ f.integrable

/-! ### Equations `(2.11)` and `(4.13)`: Asymptotics and Monotonicity of `kappa` -/

/-- Algebraic Gamma-ratio identity for `1 < ϑ`:
`kappa ϑ = (4 / π) * (ϑ - 1)⁻¹ * (Gamma (1 / 2) * Gamma ((ϑ + 1) / 2) / Gamma (ϑ / 2))`. -/
theorem kappa_eq_four_div_pi {ϑ : ℝ} (hϑ : 1 < ϑ) :
    kappa ϑ =
      (4 / π) * (ϑ - 1)⁻¹ *
        (Real.Gamma (1 / 2) * Real.Gamma ((ϑ + 1) / 2) / Real.Gamma (ϑ / 2)) := by
  rw [kappa_def]
  have h1 : (ϑ - 1) / 2 ≠ 0 := by linarith
  have hrec := Real.Gamma_add_one h1
  have harg : (ϑ - 1) / 2 + 1 = (ϑ + 1) / 2 := by ring
  rw [harg] at hrec
  rw [hrec, Real.Gamma_one_half_eq]
  have hsq : Real.sqrt π ^ 2 = π := Real.sq_sqrt pi_pos.le
  have hpi : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
  have hΓ : Real.Gamma (ϑ / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsub : ϑ - 1 ≠ 0 := by linarith
  field_simp [hpi, hΓ, hsub, pi_pos.ne']
  nlinarith [hsq]

/-- Helper for `kappa` asymptotics: `ϑ ↦ Gamma (1 / 2) * Gamma ((ϑ + 1) / 2) / Gamma (ϑ / 2)` is
differentiable at `ϑ = 1`. -/
private theorem differentiableAt_kappa_factor_one :
    DifferentiableAt ℝ
      (fun ϑ : ℝ ↦ Real.Gamma (1 / 2) * Real.Gamma ((ϑ + 1) / 2) / Real.Gamma (ϑ / 2)) 1 := by
  have hnum : DifferentiableAt ℝ (fun ϑ : ℝ ↦ Real.Gamma ((ϑ + 1) / 2)) 1 := by
    have hG : DifferentiableAt ℝ Real.Gamma (((1 : ℝ) + 1) / 2) := by
      refine Real.differentiableAt_Gamma fun m ↦ ?_
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hlin : DifferentiableAt ℝ (fun ϑ : ℝ ↦ (ϑ + 1) / 2) 1 :=
      (differentiableAt_id.add (differentiableAt_const 1)).div_const 2
    exact DifferentiableAt.comp (f := fun ϑ : ℝ ↦ (ϑ + 1) / 2) (g := Real.Gamma) 1 hG hlin
  have hden : DifferentiableAt ℝ (fun ϑ : ℝ ↦ Real.Gamma (ϑ / 2)) 1 := by
    have hG : DifferentiableAt ℝ Real.Gamma ((1 : ℝ) / 2) := by
      refine Real.differentiableAt_Gamma fun m ↦ ?_
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hlin : DifferentiableAt ℝ (fun ϑ : ℝ ↦ ϑ / 2) 1 := differentiableAt_id.div_const 2
    exact DifferentiableAt.comp (f := fun ϑ : ℝ ↦ ϑ / 2) (g := Real.Gamma) 1 hG hlin
  have hden_ne : Real.Gamma ((1 : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  exact ((differentiableAt_const _).mul hnum).div hden hden_ne

/-- Divergence of `kappa ϑ` to `+∞` as `ϑ → 1⁺`. -/
theorem tendsto_kappa_atTop : Tendsto kappa (𝓝[>] 1) atTop := by
  let g : ℝ → ℝ :=
    fun ϑ ↦ (4 / π) * (Real.Gamma (1 / 2) * Real.Gamma ((ϑ + 1) / 2) / Real.Gamma (ϑ / 2))
  have hg1 : g 1 = 4 / π := by
    dsimp only [g]
    have harg : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
    rw [harg, Real.Gamma_one, mul_one,
      div_self (Real.Gamma_pos_of_pos (by norm_num)).ne', mul_one]
  have hg_tend : Tendsto g (𝓝[>] 1) (𝓝 (4 / π)) := by
    have hcont : ContinuousAt g 1 :=
      (differentiableAt_kappa_factor_one.const_mul (4 / π)).continuousAt
    rw [← hg1]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun ϑ : ℝ ↦ (ϑ - 1)⁻¹) (𝓝[>] 1) atTop := by
    have hsub : Tendsto (fun ϑ : ℝ ↦ ϑ - 1) (𝓝[>] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h1 : ContinuousAt (fun ϑ : ℝ ↦ ϑ - 1) 1 :=
          (continuous_id.sub continuous_const).continuousAt
        simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ϑ (hϑ : 1 < ϑ)
        exact sub_pos.mpr hϑ
    exact tendsto_inv_nhdsGT_zero.comp hsub
  have hprod : Tendsto (fun ϑ : ℝ ↦ g ϑ * (ϑ - 1)⁻¹) (𝓝[>] 1) atTop :=
    Filter.Tendsto.pos_mul_atTop (by positivity : (0 : ℝ) < 4 / π) hg_tend hinv
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ϑ (hϑ : 1 < ϑ)
  rw [kappa_eq_four_div_pi hϑ]
  dsimp only [g]
  ring

/-- Asymptotic expansion as `ϑ → 1⁺`:
`kappa ϑ / ((4 / π) * (ϑ - 1)⁻¹) - 1 = O(ϑ - 1)`. -/
theorem kappa_isBigO_sub_one :
    (fun ϑ : ℝ ↦ kappa ϑ / ((4 / π) * (ϑ - 1)⁻¹) - 1) =O[𝓝[>] 1] (fun ϑ : ℝ ↦ ϑ - 1) := by
  let g : ℝ → ℝ :=
    fun ϑ ↦ Real.Gamma (1 / 2) * Real.Gamma ((ϑ + 1) / 2) / Real.Gamma (ϑ / 2)
  have hg1 : g 1 = 1 := by
    dsimp only [g]
    have harg : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
    rw [harg, Real.Gamma_one, mul_one, div_self (Real.Gamma_pos_of_pos (by norm_num)).ne']
  have hO : (fun ϑ : ℝ ↦ g ϑ - 1) =O[𝓝[>] 1] (fun ϑ : ℝ ↦ ϑ - 1) := by
    have h1 : (fun ϑ : ℝ ↦ g ϑ - g 1) =O[𝓝 1] (fun ϑ : ℝ ↦ ϑ - 1) :=
      differentiableAt_kappa_factor_one.isBigO_sub
    rw [hg1] at h1
    exact h1.mono nhdsWithin_le_nhds
  refine hO.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ϑ (hϑ : 1 < ϑ)
  rw [kappa_eq_four_div_pi hϑ]
  have hne : (4 / π) * (ϑ - 1)⁻¹ ≠ 0 := mul_ne_zero (by positivity) (inv_ne_zero (by linarith))
  rw [mul_div_cancel_left₀ _ hne]

/-- Strict log-convexity of `Real.Gamma` on `(0, ∞)` (multiplicative form), proved via strict
concavity of `Real.log` applied to Euler's Gamma integral. -/
private theorem gamma_mul_add_mul_lt_rpow_gamma_mul_rpow_gamma {s t a b : ℝ} (hs : 0 < s)
    (ht : 0 < t) (hst : s ≠ t) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    Real.Gamma (a * s + b * t) < Real.Gamma s ^ a * Real.Gamma t ^ b := by
  have hΓs : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  have hΓt : 0 < Real.Gamma t := Real.Gamma_pos_of_pos ht
  have hst_pos : 0 < a * s + b * t := by positivity
  let A : ℝ → ℝ := fun x ↦ Real.exp (-x) * x ^ (s - 1) / Real.Gamma s
  let B : ℝ → ℝ := fun x ↦ Real.exp (-x) * x ^ (t - 1) / Real.Gamma t
  let C : ℝ → ℝ := fun x ↦ A x ^ a * B x ^ b
  let D : ℝ → ℝ := fun x ↦ (a * A x + b * B x) - C x
  have hA_int : IntegrableOn A (Ioi 0) volume := (Real.GammaIntegral_convergent hs).div_const _
  have hB_int : IntegrableOn B (Ioi 0) volume := (Real.GammaIntegral_convergent ht).div_const _
  have hC_eq : ∀ x ∈ Ioi (0 : ℝ),
      C x = Real.exp (-x) * x ^ (a * s + b * t - 1) / (Real.Gamma s ^ a * Real.Gamma t ^ b) := by
    intro x (hx : 0 < x)
    have hexp : Real.exp (-x) ^ a * Real.exp (-x) ^ b = Real.exp (-x) := by
      rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      congr 1
      nlinarith
    have hxpow : (x ^ (s - 1)) ^ a * (x ^ (t - 1)) ^ b = x ^ (a * s + b * t - 1) := by
      rw [← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
      congr 1
      nlinarith
    dsimp only [C, A, B]
    rw [div_rpow (by positivity) hΓs.le, div_rpow (by positivity) hΓt.le,
      mul_rpow (Real.exp_pos _).le (rpow_nonneg hx.le _),
      mul_rpow (Real.exp_pos _).le (rpow_nonneg hx.le _)]
    calc (Real.exp (-x) ^ a * (x ^ (s - 1)) ^ a / Real.Gamma s ^ a) *
          (Real.exp (-x) ^ b * (x ^ (t - 1)) ^ b / Real.Gamma t ^ b)
        = (Real.exp (-x) ^ a * Real.exp (-x) ^ b) * ((x ^ (s - 1)) ^ a * (x ^ (t - 1)) ^ b) /
            (Real.Gamma s ^ a * Real.Gamma t ^ b) := by ring
      _ = _ := by rw [hexp, hxpow]
  have hC_int : IntegrableOn C (Ioi 0) volume :=
    IntegrableOn.congr_fun
      ((Real.GammaIntegral_convergent hst_pos).div_const (Real.Gamma s ^ a * Real.Gamma t ^ b))
      (fun x hx ↦ (hC_eq x hx).symm) measurableSet_Ioi
  have hD_int : IntegrableOn D (Ioi 0) volume :=
    ((hA_int.const_mul a).add (hB_int.const_mul b)).sub hC_int
  have hD_nonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ D x := fun x (hx : 0 < x) ↦ by
    have hAx : 0 < A x := by dsimp only [A]; positivity
    have hBx : 0 < B x := by dsimp only [B]; positivity
    have hle := Real.geom_mean_le_arith_mean2_weighted ha.le hb.le hAx.le hBx.le hab
    dsimp only [D, C]; linarith
  have hne : ∃ x₀ ∈ Ioi (0 : ℝ), A x₀ ≠ B x₀ := by
    by_cases h1 : A 1 = B 1
    · refine ⟨2, by norm_num, fun h2 ↦ ?_⟩
      have hΓeq : Real.Gamma s = Real.Gamma t := by
        have h1' : Real.exp (-1) / Real.Gamma s = Real.exp (-1) / Real.Gamma t := by
          simpa [A, B] using h1
        have hexp_ne : Real.exp (-1) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hexp_ne, hΓs.ne', hΓt.ne'] at h1'
        exact h1'.symm
      have h2eq : (2 : ℝ) ^ (s - 1) = (2 : ℝ) ^ (t - 1) := by
        have h2' : Real.exp (-2) * (2 : ℝ) ^ (s - 1) / Real.Gamma s =
            Real.exp (-2) * (2 : ℝ) ^ (t - 1) / Real.Gamma t := by simpa [A, B] using h2
        rw [hΓeq] at h2'
        have hexp_ne : Real.exp (-2) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hexp_ne, hΓt.ne'] at h2'; exact h2'
      exact hst (by
        linarith [(Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num)).mp h2eq])
    · exact ⟨1, by norm_num, h1⟩
  obtain ⟨x₀, hx₀, hAB⟩ := hne
  have hx₀_pos : 0 < x₀ := hx₀
  have hD_pos_x₀ : 0 < D x₀ := by
    have hAx : 0 < A x₀ := by dsimp only [A]; positivity
    have hBx : 0 < B x₀ := by dsimp only [B]; positivity
    have hlt := strictConcaveOn_log_Ioi.2 (mem_Ioi.mpr hAx) (mem_Ioi.mpr hBx) hAB ha hb hab
    simp only [smul_eq_mul] at hlt
    have hexp := Real.exp_lt_exp.mpr hlt
    rw [Real.exp_add, mul_comm a, mul_comm b, Real.exp_mul, Real.exp_mul, Real.exp_log hAx,
      Real.exp_log hBx, Real.exp_log (by positivity)] at hexp
    dsimp only [D, C]; linarith
  have hD_cont : ContinuousOn D (Ioi 0) := by
    have hA_cont : ContinuousOn A (Ioi 0) :=
      ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
        (continuousOn_of_forall_continuousAt fun x (hx : 0 < x) ↦
          Real.continuousAt_rpow_const _ _ (Or.inl hx.ne'))).div_const _
    have hB_cont : ContinuousOn B (Ioi 0) :=
      ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
        (continuousOn_of_forall_continuousAt fun x (hx : 0 < x) ↦
          Real.continuousAt_rpow_const _ _ (Or.inl hx.ne'))).div_const _
    have hC_cont : ContinuousOn C (Ioi 0) :=
      (continuousOn_of_forall_continuousAt fun x (hx : 0 < x) ↦
        (Real.continuousAt_rpow_const _ _ (Or.inl (by dsimp only [A]; positivity))).comp
          (hA_cont.continuousAt (Ioi_mem_nhds hx))).mul
        (continuousOn_of_forall_continuousAt fun x (hx : 0 < x) ↦
          (Real.continuousAt_rpow_const _ _ (Or.inl (by dsimp only [B]; positivity))).comp
            (hB_cont.continuousAt (Ioi_mem_nhds hx)))
    exact ((continuousOn_const.mul hA_cont).add (continuousOn_const.mul hB_cont)).sub hC_cont
  have hD_pos : 0 < ∫ x : ℝ in Ioi 0, D x := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hD_nonneg)) hD_int]
    have hmem : ∀ᶠ x in 𝓝 x₀, x ∈ Function.support D ∩ Ioi 0 :=
      ((hD_cont.continuousAt (Ioi_mem_nhds hx₀)).eventually (Ioi_mem_nhds hD_pos_x₀)).and
        (Ioi_mem_nhds hx₀) |>.mono fun x ⟨hxpos, hxIoi⟩ ↦ ⟨ne_of_gt hxpos, hxIoi⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hmem
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume x₀ hδ_pos)
      (measure_mono fun x hx ↦ hδ_sub (mem_ball_iff_norm.mp hx))
  have hA_val : ∫ x : ℝ in Ioi 0, A x = 1 := by
    dsimp only [A]; rw [integral_div, ← Real.Gamma_eq_integral hs, div_self hΓs.ne']
  have hB_val : ∫ x : ℝ in Ioi 0, B x = 1 := by
    dsimp only [B]; rw [integral_div, ← Real.Gamma_eq_integral ht, div_self hΓt.ne']
  have hC_val : ∫ x : ℝ in Ioi 0, C x =
      Real.Gamma (a * s + b * t) / (Real.Gamma s ^ a * Real.Gamma t ^ b) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hC_eq, integral_div,
      ← Real.Gamma_eq_integral hst_pos]
  have hD_val : ∫ x : ℝ in Ioi 0, D x =
      1 - Real.Gamma (a * s + b * t) / (Real.Gamma s ^ a * Real.Gamma t ^ b) := by
    have hlin : ∫ x : ℝ in Ioi 0, D x =
        (∫ x : ℝ in Ioi 0, a * A x + b * B x) - ∫ x : ℝ in Ioi 0, C x :=
      integral_sub ((hA_int.const_mul a).add (hB_int.const_mul b)) hC_int
    have hadd : ∫ x : ℝ in Ioi 0, a * A x + b * B x =
        (∫ x : ℝ in Ioi 0, a * A x) + ∫ x : ℝ in Ioi 0, b * B x :=
      integral_add (hA_int.const_mul a) (hB_int.const_mul b)
    rw [hlin, hadd, integral_const_mul, integral_const_mul, hA_val, hB_val, hC_val]; linarith
  rw [hD_val, sub_pos, div_lt_one (by positivity)] at hD_pos
  exact hD_pos

/-- Strict monotonicity of the Gamma ratio `ϑ ↦ Gamma ((ϑ + 1) / 2) / Gamma (ϑ / 2)` on
`(0, ∞)`, proved via strict log-convexity of `Real.Gamma`. -/
theorem strictMonoOn_gamma_ratio :
    StrictMonoOn (fun ϑ : ℝ ↦ Real.Gamma ((ϑ + 1) / 2) / Real.Gamma (ϑ / 2)) (Ioi 0) := by
  intro x hx y hy hlt
  let a : ℝ := x / 2
  let b : ℝ := y / 2
  have ha : 0 < a := by dsimp only [a]; linarith [mem_Ioi.mp hx]
  have hb : 0 < b := by dsimp only [b]; linarith [mem_Ioi.mp hy]
  have hab : a < b := by dsimp only [a, b]; linarith
  have hbh : 0 < b + 1 / 2 := by linarith
  have hne : a ≠ b + 1 / 2 := by linarith
  let t : ℝ := (1 / 2 : ℝ) / (b - a + 1 / 2)
  have hden : 0 < b - a + 1 / 2 := by linarith
  have ht0 : 0 < t := by dsimp only [t]; positivity
  have ht1 : 0 < 1 - t := by
    dsimp only [t]
    rw [sub_pos, div_lt_one hden]
    linarith
  have h1 := gamma_mul_add_mul_lt_rpow_gamma_mul_rpow_gamma ha hbh hne ht1 ht0 (by ring)
  have h2 := gamma_mul_add_mul_lt_rpow_gamma_mul_rpow_gamma ha hbh hne ht0 ht1 (by ring)
  have hpt1 : (1 - t) * a + t * (b + 1 / 2) = a + 1 / 2 := by
    dsimp only [t]
    field_simp [hden.ne']
    ring
  have hpt2 : t * a + (1 - t) * (b + 1 / 2) = b := by
    dsimp only [t]
    field_simp [hden.ne']
    ring
  rw [hpt1] at h1
  rw [hpt2] at h2
  have hprod : Real.Gamma (a + 1 / 2) * Real.Gamma b < Real.Gamma (b + 1 / 2) * Real.Gamma a := by
    calc Real.Gamma (a + 1 / 2) * Real.Gamma b
        < (Real.Gamma a ^ (1 - t) * Real.Gamma (b + 1 / 2) ^ t) *
            (Real.Gamma a ^ t * Real.Gamma (b + 1 / 2) ^ (1 - t)) := by
          exact mul_lt_mul h1 h2.le (Real.Gamma_pos_of_pos hb) (by positivity)
      _ = (Real.Gamma a ^ (1 - t) * Real.Gamma a ^ t) *
            (Real.Gamma (b + 1 / 2) ^ t * Real.Gamma (b + 1 / 2) ^ (1 - t)) := by ring
      _ = Real.Gamma (b + 1 / 2) * Real.Gamma a := by
          rw [← Real.rpow_add (Real.Gamma_pos_of_pos ha),
            ← Real.rpow_add (Real.Gamma_pos_of_pos hbh), sub_add_cancel, add_sub_cancel,
            Real.rpow_one, Real.rpow_one, mul_comm]
  have hxa : a + 1 / 2 = (x + 1) / 2 := by dsimp only [a]; ring
  have hyb : b + 1 / 2 = (y + 1) / 2 := by dsimp only [b]; ring
  rw [hxa, hyb] at hprod
  rw [div_lt_div_iff₀ (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb)]
  exact hprod

/-- Monotonicity of the Gamma ratio `ϑ ↦ Gamma ((ϑ + 1) / 2) / Gamma (ϑ / 2)` on `(0, ∞)`. -/
theorem monotoneOn_gamma_ratio :
    MonotoneOn (fun ϑ : ℝ ↦ Real.Gamma ((ϑ + 1) / 2) / Real.Gamma (ϑ / 2)) (Ioi 0) :=
  strictMonoOn_gamma_ratio.monotoneOn

/-- Strict monotonicity of the factor `q(ϑ) = Gamma (1 / 2) * Gamma ((ϑ + 1) / 2) / Gamma (ϑ / 2)`
from `(2.11)` on `(0, ∞)` (`paper.tex:498–502`). -/
theorem strictMonoOn_kappa_q :
    StrictMonoOn
      (fun ϑ : ℝ ↦ Real.Gamma (1 / 2) * Real.Gamma ((ϑ + 1) / 2) / Real.Gamma (ϑ / 2)) (Ioi 0) := by
  intro x hx y hy hxy
  have h := strictMonoOn_gamma_ratio hx hy hxy
  have hΓ : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  simpa only [mul_div_assoc] using mul_lt_mul_of_pos_left h hΓ

/-- Boundary values of `q(ϑ) = Gamma (1 / 2) * Gamma ((ϑ + 1) / 2) / Gamma (ϑ / 2)` from `(2.11)`
on `[1, 2]`: `q(1) = 1` and `q(2) = π / 2` (`paper.tex:501–502`). -/
theorem kappa_q_one_and_two :
    (Real.Gamma (1 / 2) * Real.Gamma ((1 + 1 : ℝ) / 2) / Real.Gamma ((1 : ℝ) / 2) = 1) ∧
      (Real.Gamma (1 / 2) * Real.Gamma ((2 + 1 : ℝ) / 2) / Real.Gamma ((2 : ℝ) / 2) = π / 2) := by
  constructor
  · rw [show (1 + 1 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, mul_one,
      div_self (Real.Gamma_pos_of_pos (by norm_num)).ne']
  · have h32 : (2 + 1 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
    have h22 : (2 : ℝ) / 2 = 1 := by norm_num
    rw [h32, h22, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq,
      Real.Gamma_one, div_one]
    have hsq : Real.sqrt π ^ 2 = π := Real.sq_sqrt pi_pos.le
    nlinarith [hsq]

/-- Explicit rational upper bound: for `0 ≤ s < 1`, `kappa (2 - s) ≤ 2 / (1 - s)`. -/
theorem kappa_two_sub_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    kappa (2 - s) ≤ 2 / (1 - s) := by
  have hϑ : 1 < 2 - s := by linarith
  rw [kappa_eq_four_div_pi hϑ]
  have hmono : Real.Gamma ((2 - s + 1) / 2) / Real.Gamma ((2 - s) / 2) ≤
      Real.Gamma ((2 + 1) / 2) / Real.Gamma (2 / 2) :=
    monotoneOn_gamma_ratio (by linarith : (0 : ℝ) < 2 - s) (by norm_num : (0 : ℝ) < 2)
      (by linarith)
  have hval2 : Real.Gamma ((2 + 1) / 2) / Real.Gamma (2 / 2) = Real.sqrt π / 2 := by
    have h32 : ((2 : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 := by norm_num
    have h22 : (2 : ℝ) / 2 = 1 := by norm_num
    rw [h32, h22, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
      Real.Gamma_one_half_eq, Real.Gamma_one, div_one]
    ring
  rw [hval2] at hmono
  have hsub : (2 - s) - 1 = 1 - s := by ring
  rw [hsub]
  have hfac : 0 ≤ (4 / π) * (1 - s)⁻¹ * Real.Gamma (1 / 2) := by
    have h1ms : 0 < 1 - s := by linarith
    have hΓ : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  calc (4 / π) * (1 - s)⁻¹ *
        (Real.Gamma (1 / 2) * Real.Gamma ((2 - s + 1) / 2) / Real.Gamma ((2 - s) / 2))
      = ((4 / π) * (1 - s)⁻¹ * Real.Gamma (1 / 2)) *
          (Real.Gamma ((2 - s + 1) / 2) / Real.Gamma ((2 - s) / 2)) := by ring
    _ ≤ ((4 / π) * (1 - s)⁻¹ * Real.Gamma (1 / 2)) * (Real.sqrt π / 2) :=
          mul_le_mul_of_nonneg_left hmono hfac
    _ = 2 / (1 - s) := by
          rw [Real.Gamma_one_half_eq]
          have hsq : Real.sqrt π ^ 2 = π := Real.sq_sqrt pi_pos.le
          have h1ms : 1 - s ≠ 0 := by linarith
          field_simp [pi_pos.ne', h1ms]
          nlinarith [hsq]

/-- `kappa` is antitone (nonincreasing) on `(1, ∞)`. -/
theorem antitoneOn_kappa : AntitoneOn kappa (Ioi 1) := by
  intro ϑ₁ hϑ₁ ϑ₂ hϑ₂ hle
  obtain ⟨hint₁, heq₁⟩ := integral_inv_norm_sq_mul_weight (mem_Ioi.mp hϑ₁)
  obtain ⟨hint₂, heq₂⟩ := integral_inv_norm_sq_mul_weight (mem_Ioi.mp hϑ₂)
  have hmono : ∫ ω : Vec3, (‖ω‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ₂ / 2) ≤
      ∫ ω : Vec3, (‖ω‖ ^ 2)⁻¹ * (1 + ‖ω‖ ^ 2) ^ (-ϑ₁ / 2) := by
    refine integral_mono hint₂ hint₁ fun ω ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ω‖]) (by linarith)
  rw [heq₁, heq₂] at hmono
  exact le_of_mul_le_mul_left hmono (sq_pos_of_pos pi_pos)

/-- For every `ϑ ≥ 2`, `kappa ϑ ≤ 2`. -/
theorem kappa_le_two {ϑ : ℝ} (hϑ : 2 ≤ ϑ) : kappa ϑ ≤ 2 := by
  have h2 : (2 : ℝ) ∈ Ioi 1 := by norm_num
  have h1 : ϑ ∈ Ioi (1 : ℝ) := mem_Ioi.mpr (by linarith)
  calc kappa ϑ ≤ kappa 2 := antitoneOn_kappa h2 h1 hϑ
    _ = 2 := kappa_two

end Papers.arxiv_2502_17950
