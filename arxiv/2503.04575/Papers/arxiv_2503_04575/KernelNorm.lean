module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin A. Rybakov, "On Approximate
   Representation of Fractional Brownian Motion", arXiv:2503.04575,
   https://arxiv.org/abs/2503.04575, DOI: https://doi.org/10.1007/s11009-025-10219-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04575.KernelCovariance

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fractional Brownian Motion Diagonal `L²` Norm, `L²([0, T]²)` Norm, and Prefactor Counterexample

Formalization under standard Lean axioms of the diagonal `L²` norm `‖k_H(t, ·)‖₂² = t^{2H}`, the
square-integrability and squared `L²([0, T]²)` norm `‖k_H‖²_{L²([0, T]²)} = T^{2H+1} / (2H + 1)`,
and the counterexample at `(H, T) = (1 / 4, 1)` showing that the literal unnormalized formula in
Section 2 of the preprint violates the squared-norm formula, from Konstantin A. Rybakov,
*On Approximate Representation of Fractional Brownian Motion* (`arXiv:2503.04575v3`,
`Rybakov_arXiv_v3.tex`).

## Main declarations

- **Diagonal `L²` norm**: `memLp_fbmKernel_diag`, `memLp_fbmKernel_diag_Icc`,
  `integrableOn_fbmKernel_sq_Ioo`, `integral_Ioo_fbmKernel_sq`.
- **2D `L²([0, T]²)` norm (Eq. (4))**: `memLp_fbmKernel_Icc_prod`,
  `integral_sq_fbmKernel_Icc_prod`.
- **Prefactor counterexample (`fbmKernelLiteral`)**: `integral_sq_fbmKernelLiteral_ne`.

## Source correspondence

Read against `Rybakov_arXiv_v3.tex` (`arXiv:2503.04575v3`):
Section 2 (squared `L²([0, T]²)` norm Eq. (4), lines 127–134; unlabelled
literal kernel display at line 106).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_04575

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

section NormHelpers

private lemma measurable_fbmKernel_right_norm {H : ℝ} (hH : 0 < H) (t : ℝ) :
    Measurable (fbmKernel H t) :=
  (measurable_fbmKernel hH).comp (measurable_const.prodMk measurable_id)

private lemma lintegral_fbmKernel_sq_Icc_prod {H T : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 ≤ T) :
    (∫⁻ p in (Set.Icc 0 T) ×ˢ (Set.Icc 0 T), ENNReal.ofReal (fbmKernel H p.1 p.2 ^ 2)) =
      ENNReal.ofReal (T ^ (2 * H + 1) / (2 * H + 1)) := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (fbmKernel H p.1 p.2 ^ 2)) :=
    ENNReal.continuous_ofReal.measurable.comp ((measurable_fbmKernel hH0).pow_const 2)
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hmeas.aemeasurable]
  have hinner : ∀ t ∈ Set.Icc 0 T,
      (∫⁻ τ in Set.Icc 0 T, ENNReal.ofReal (fbmKernel H t τ ^ 2)) =
        ENNReal.ofReal (t ^ (2 * H)) := by
    intro t ht
    have hind : (Set.Icc 0 T).indicator (fun τ ↦ ENNReal.ofReal (fbmKernel H t τ ^ 2)) =
        fun τ ↦ ENNReal.ofReal (fbmKernel H t τ * fbmKernel H t τ) := by
      ext τ
      by_cases hτ : τ ∈ Set.Icc 0 T
      · rw [Set.indicator_of_mem hτ, sq]
      · rw [Set.indicator_of_notMem hτ]
        have hnot : ¬ (0 < τ ∧ τ < t) := fun h ↦ hτ ⟨h.1.le, h.2.le.trans ht.2⟩
        have hker0 : fbmKernel H t τ = 0 := by
          simp only [fbmKernel_def]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
        rw [hker0, mul_zero, ENNReal.ofReal_zero]
    rw [← lintegral_indicator measurableSet_Icc, hind,
      lintegral_fbmKernel_mul_eq_of_le hH0 hH1 ht.1 ht.1 le_rfl, sub_self,
      Real.zero_rpow (by linarith), sub_zero]
    congr 1; ring
  rw [setLIntegral_congr_fun measurableSet_Icc hinner, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hpow_int : IntervalIntegrable (fun t : ℝ ↦ t ^ (2 * H)) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hpow_val : ∫ t in Set.Ioc 0 T, t ^ (2 * H) = T ^ (2 * H + 1) / (2 * H + 1) := by
    rw [← intervalIntegral.integral_of_le hT, integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), sub_zero]
  rw [← hpow_val]
  refine (ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hpow_int) ?_).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact Real.rpow_nonneg ht.1.le _

end NormHelpers

/-! ### Diagonal `L²` Norm, 2D `L²([0, T]²)` Norm, and Prefactor Counterexample -/

section NormTheorems

/-- `fbmKernel H t` lies in `L²(volume)` for `0 < H < 1`. -/
theorem memLp_fbmKernel_diag {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ) :
    MemLp (fbmKernel H t) 2 volume := by
  rw [memLp_two_iff_integrable_sq (measurable_fbmKernel_right_norm hH0 t).aestronglyMeasurable]
  simpa only [sq] using integrable_fbmKernel_mul hH0 hH1 t t

/-- `fbmKernel H t` lies in `L²([0, T])` for `0 < H < 1`. -/
theorem memLp_fbmKernel_diag_Icc {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (t T : ℝ) :
    MemLp (fbmKernel H t) 2 (volume.restrict (Set.Icc 0 T)) :=
  (memLp_fbmKernel_diag hH0 hH1 t).restrict (Set.Icc 0 T)

/-- `θ ↦ fbmKernel H t θ ^ 2` is integrable on `Set.Ioo 0 t` for `0 < H < 1`. -/
theorem integrableOn_fbmKernel_sq_Ioo {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ) :
    IntegrableOn (fun θ : ℝ ↦ fbmKernel H t θ ^ 2) (Set.Ioo 0 t) := by
  have hsq : (fun θ : ℝ ↦ fbmKernel H t θ ^ 2) = fun θ ↦ fbmKernel H t θ * fbmKernel H t θ := by
    ext θ; ring
  rw [hsq]
  exact (integrable_fbmKernel_mul hH0 hH1 t t).integrableOn

/-- Diagonal `L²` norm `∫ θ in Set.Ioo 0 t, k_H(t, θ)^2 dθ = t^{2H}` for `0 < H < 1` and
`0 ≤ t`. -/
theorem integral_Ioo_fbmKernel_sq {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) {t : ℝ} (ht : 0 ≤ t) :
    ∫ θ in Set.Ioo 0 t, fbmKernel H t θ ^ 2 = t ^ (2 * H) := by
  have hind : (Set.Ioo 0 t).indicator (fun θ ↦ fbmKernel H t θ ^ 2) =
      fun θ ↦ fbmKernel H t θ * fbmKernel H t θ := by
    ext θ
    by_cases hθ : θ ∈ Set.Ioo 0 t
    · rw [Set.indicator_of_mem hθ, sq]
    · rw [Set.indicator_of_notMem hθ]
      have hker0 : fbmKernel H t θ = 0 := by
        simp only [fbmKernel_def]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hθ
      rw [hker0, mul_zero]
  rw [← integral_indicator measurableSet_Ioo, hind, integral_fbmKernel_mul_eq hH0 hH1 ht ht,
    sub_self, abs_zero, Real.zero_rpow (by linarith)]
  ring

/-- `fun p : ℝ × ℝ ↦ fbmKernel H p.1 p.2` belongs to `L²([0, T]²)` for `0 < H < 1` and
`0 ≤ T`. -/
theorem memLp_fbmKernel_Icc_prod {H T : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 ≤ T) :
    MemLp (fun p : ℝ × ℝ ↦ fbmKernel H p.1 p.2) 2
      ((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (Set.Icc 0 T))) := by
  rw [memLp_two_iff_integrable_sq (measurable_fbmKernel hH0).aestronglyMeasurable]
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ fbmKernel H p.1 p.2 ^ 2)
      ((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (Set.Icc 0 T))) :=
    ((measurable_fbmKernel hH0).pow_const 2).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[(volume.restrict (Set.Icc 0 T)).prod (volume.restrict (Set.Icc 0 T))]
      fun p : ℝ × ℝ ↦ fbmKernel H p.1 p.2 ^ 2 :=
    Eventually.of_forall fun p ↦ sq_nonneg _
  refine ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).mpr ?_⟩
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod, lintegral_fbmKernel_sq_Icc_prod hH0 hH1 hT]
  exact ENNReal.ofReal_lt_top

/-- **Squared `L²([0, T]²)` norm of the Decreusefond–Üstünel kernel (Eq. (4))**:
for `0 < H < 1` and `0 ≤ T`,
`∫ p in (Set.Icc 0 T) ×ˢ (Set.Icc 0 T), k_H(p.1, p.2)^2 dp = T^{2H + 1} / (2H + 1)`. -/
theorem integral_sq_fbmKernel_Icc_prod {H T : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 ≤ T) :
    ∫ p in (Set.Icc 0 T) ×ˢ (Set.Icc 0 T), fbmKernel H p.1 p.2 ^ 2 =
      T ^ (2 * H + 1) / (2 * H + 1) := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ fbmKernel H p.1 p.2 ^ 2)
      (volume.restrict ((Set.Icc 0 T) ×ˢ (Set.Icc 0 T))) :=
    ((measurable_fbmKernel hH0).pow_const 2).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[volume.restrict ((Set.Icc 0 T) ×ˢ (Set.Icc 0 T))]
      fun p : ℝ × ℝ ↦ fbmKernel H p.1 p.2 ^ 2 :=
    Eventually.of_forall fun p ↦ sq_nonneg _
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas, lintegral_fbmKernel_sq_Icc_prod hH0 hH1 hT,
    ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg hT _) (by linarith))]

/-- **Prefactor counterexample for the literal display (`fbmKernelLiteral`)**: at `H = 1 / 4` and
`T = 1`, the literal kernel formula from Section 2 (line 106) of `Rybakov_arXiv_v3.tex` omitting
the `1 / Γ(H + 1 / 2)` prefactor violates Eq. (4) because `Γ(3 / 4) > 1`. -/
theorem integral_sq_fbmKernelLiteral_ne :
    ∫ p in (Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 1),
        fbmKernelLiteral (1 / 4) p.1 p.2 ^ 2 ≠
      (1 : ℝ) ^ (2 * (1 / 4 : ℝ) + 1) / (2 * (1 / 4 : ℝ) + 1) := by
  have hconv : Real.Gamma (5 / 4) ≤ 1 := by
    have h := Real.convexOn_Gamma.2 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
      (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    simp only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at h
    norm_num at h
    exact h
  have hG14_le : Real.Gamma (1 / 4) ≤ 4 := by
    have hrec : Real.Gamma (5 / 4) = (1 / 4 : ℝ) * Real.Gamma (1 / 4) := by
      rw [show (5 / 4 : ℝ) = (1 / 4 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    linarith
  have hrefl : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = Real.pi * Real.sqrt 2 := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 4)
    rw [show 1 - (1 / 4 : ℝ) = 3 / 4 by norm_num, show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring,
      Real.sin_pi_div_four] at h
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    calc Real.Gamma (1 / 4) * Real.Gamma (3 / 4)
        = Real.pi / (Real.sqrt 2 / 2) := h
      _ = Real.pi * Real.sqrt 2 := by field_simp [hsq2]; exact (Real.sq_sqrt zero_le_two).symm
  have hgt4 : (4 : ℝ) < Real.pi * Real.sqrt 2 := by
    have hsqrt_gt : (7 / 5 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    nlinarith [Real.pi_gt_three]
  have hG34_gt : (1 : ℝ) < Real.Gamma (3 / 4) := by
    have hG14_pos : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
    have hG34_pos : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
    nlinarith
  have hG34_sq : (1 : ℝ) < Real.Gamma (3 / 4) ^ 2 := by nlinarith
  have hrew : (fun p : ℝ × ℝ ↦ fbmKernelLiteral (1 / 4) p.1 p.2 ^ 2) =
      fun p ↦ Real.Gamma (3 / 4) ^ 2 * fbmKernel (1 / 4) p.1 p.2 ^ 2 := by
    ext p
    rw [fbmKernelLiteral_eq_gamma_mul (by norm_num) p.1 p.2,
      show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num, mul_pow]
  have hnorm := integral_sq_fbmKernel_Icc_prod (H := 1 / 4) (T := 1)
    (by norm_num) (by norm_num) zero_le_one
  rw [hrew, integral_const_mul, hnorm]
  norm_num
  exact ⟨by linarith, by linarith⟩

end NormTheorems

end Papers.arxiv_2503_04575
