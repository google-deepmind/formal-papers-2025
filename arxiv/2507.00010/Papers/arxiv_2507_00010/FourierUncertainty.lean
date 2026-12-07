module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Yin Peng, Bing-Zhao Li, "The 2p order
   Heisenberg-Pauli-Weyl uncertainty principles related to the offset linear canonical
   transform", arXiv:2507.00010 (v2), https://arxiv.org/abs/2507.00010. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00010.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Fourier-Domain HPW, HW, and SHW Uncertainty Principles (Section 2.3)

This module formalizes the Fourier-domain $2p$-order Heisenberg–Pauli–Weyl (HPW), $L^p$
Heisenberg–Weyl (HW), and $2p$-order Sharpened Heisenberg–Weyl (SHW) uncertainty principles from
Subsection 2.3 of Jia-Yin Peng and Bing-Zhao Li, *"The $2p$ order Heisenberg–Pauli–Weyl
uncertainty principles related to the offset linear canonical transform"*, `arXiv:2507.00010v2`:

1. **Fourier $2p$-order HPW uncertainty principle** (`\eqref{2.2.1}`):
   `fourier_hpw_2p` (general $C^p$ weight and signal), `schwartz_fourier_hpw_2p`, and the
   signal-level counterexample `lagrangeHpwSeries_sign_typo_counterexample` documenting the
   $(-1)^{q - 2p}$ vs $(-1)^{p - 2q}$ sign typo in `\eqref{75}`.
2. **Fourier $L^p$ HW uncertainty principle** (`\eqref{30}`, $p \ge 2$): `fourier_hw_lp`.
3. **Three-vector Gram bound and Fourier $2p$-order SHW uncertainty principle** (`\eqref{2}`,
   `\eqref{54}`): `gram_three_vec_nonneg_bound`, `shwAuxShift`, `shwAuxShift_def`,
   `shwLowerBoundNorm`, `shwLowerBoundNorm_def`, `re_integral_sq_add_shwAuxShift_sq_le`,
   `fourier_shw_2p`, and `schwartz_fourier_shw_2p`.

## Source correspondence

* Section 2.3 (`\eqref{2.2.1}`, `\eqref{75}`, `\eqref{30}`, `\eqref{2}`, `\eqref{54}`):
  `fourier_hpw_2p`, `schwartz_fourier_hpw_2p`, `lagrangeHpwSeries_sign_typo_counterexample`,
  `fourier_hw_lp`, `gram_three_vec_nonneg_bound`, `shwAuxShift`, `shwLowerBoundNorm`,
  `re_integral_sq_add_shwAuxShift_sq_le`, `fourier_shw_2p`, `schwartz_fourier_shw_2p`.

## Formalization Notes

* In equations defining $I_{qn}$ and $I_{qiz}$ within `\eqref{75}`, the sign factor is printed as
  $(-1)^{q - 2p}$ rather than $(-1)^{p - 2q}$ (`lagrangeHpwSeries_sign_typo_counterexample`, on
  $p = 2, \omega = 1, f(t) = e^{-t^2}$).
* The equality assertion following `\eqref{2}` (`tex:364-368`, claiming equality holds when
  $A^\star = \|u^\star\| x_0^\star - \|v^\star\| y_0^\star$ for unit-norm $h \in L^2$) is false in
  general and is refuted in
  `Papers.arxiv_2507_00010.fourier_and_olct_shw_equality_counterexample`.
-/

public section

noncomputable section

open Filter MeasureTheory SchwartzMap
open scoped ENNReal FourierTransform InnerProductSpace MatrixGroups RealInnerProductSpace Real
  Topology

namespace Papers.arxiv_2507_00010

section FourierUncertaintyPrinciples

/-- **Fourier $2p$-order HPW uncertainty principle (general $C^p$ form)** (`\eqref{2.2.1}`):
$$\left((\mu_{2p})_{\omega, |f|^2}\right)^{\frac{1}{2p}}
\left((\mu_{2p})_{|\hat{f}|^2}\right)^{\frac{1}{2p}}
\ge \frac{1}{2\pi \cdot 2^{1/p}} |E_{p, f}|^{1/p}.$$ -/
theorem fourier_hpw_2p {p : ℕ} (hp : 1 ≤ p) {ω : ℝ → ℝ} (hω : ContDiff ℝ p ω)
    (tₘ ξₘ : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ p f)
    (hf_int : ∀ k ≤ p, Integrable (iteratedDeriv k f) volume)
    (hf_memLp : ∀ k ≤ p, MemLp (iteratedDeriv k f) 2 volume)
    (hwt_int : Integrable (fun t : ℝ ↦ ω t ^ 2 * (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2) volume)
    (h_ibp_int : ∀ l ≤ p / 2, Integrable (fun t : ℝ ↦
      weightedPower ω p tₘ t *
        iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ ‖iteratedDeriv l (fun r : ℝ ↦
          Complex.exp (-((2 * Real.pi * ξₘ * r : ℝ) : ℂ) * Complex.I) * f r) s‖ ^ 2) t)
      volume)
    (h_bdry : ∀ l ≤ p / 2, ∀ r < p - 2 * l,
      Tendsto (fun t : ℝ ↦
        iteratedDeriv r (weightedPower ω p tₘ) t *
          iteratedDeriv (p - 2 * l - 1 - r) (fun s : ℝ ↦ ‖iteratedDeriv l (fun r : ℝ ↦
            Complex.exp (-((2 * Real.pi * ξₘ * r : ℝ) : ℂ) * Complex.I) * f r) s‖ ^ 2) t)
        atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦
        iteratedDeriv r (weightedPower ω p tₘ) t *
          iteratedDeriv (p - 2 * l - 1 - r) (fun s : ℝ ↦ ‖iteratedDeriv l (fun r : ℝ ↦
            Complex.exp (-((2 * Real.pi * ξₘ * r : ℝ) : ℂ) * Complex.I) * f r) s‖ ^ 2) t)
        atBot (𝓝 0))
    (hdiag : ∀ q ≤ p / 2, ∀ n ≤ q, Integrable (fun t : ℝ ↦
      iteratedDeriv (p - 2 * q) (weightedPower ω p tₘ) t * ‖iteratedDeriv n f t‖ ^ 2) volume)
    (hcross : ∀ q ≤ p / 2, ∀ i ≤ q, ∀ z ∈ Finset.Ioo i (q + 1), Integrable (fun t : ℝ ↦
      iteratedDeriv (p - 2 * q) (weightedPower ω p tₘ) t *
        (((-1 : ℂ) ^ ((q : ℂ) - ((i : ℂ) + (z : ℂ)) / 2) *
          iteratedDeriv i f t * starRingEnd ℂ (iteratedDeriv z f t)).re)) volume) :
    (|lagrangeHpwSeries ω p tₘ ξₘ f| / 2) ^ (1 / (p : ℝ)) ≤
      2 * Real.pi *
        (weightedMoment2p ω p tₘ f) ^ (1 / (2 * (p : ℝ))) *
        (momentP (2 * p) ξₘ (𝓕 f)) ^ (1 / (2 * (p : ℝ))) := by
  have hwp_eq : (fun s : ℝ ↦ ω s * (s - tₘ) ^ p) = weightedPower ω p tₘ :=
    funext fun s ↦ by rw [weightedPower_def, mul_comm]
  have h_rhs_int : ∀ l ≤ p / 2, Integrable (fun t : ℝ ↦
      iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ ω s * (s - tₘ) ^ p) t *
        ‖iteratedDeriv l (fun s : ℝ ↦
          Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t‖ ^ 2)
      volume :=
    fun _ hlp ↦ integrable_weighted_deriv_norm_sq_modulate hlp tₘ ξₘ hf hdiag hcross
  rw [lagrangeHpwSeries_eq_weightedHpwFunctional ω p tₘ ξₘ hf hdiag hcross,
    weightedMoment2p_def, ← moment2p_eq_momentP]
  refine fourier_weighted_hpw_uncertainty_rpow hp hω tₘ ξₘ hf hf_int hf_memLp hwt_int h_rhs_int
    ?_ ?_
  · simpa only [← hwp_eq] using h_ibp_int
  · simpa only [← hwp_eq] using h_bdry

/-- Schwartz-space specialization of `fourier_hpw_2p` (`\eqref{2.2.1}`). -/
theorem schwartz_fourier_hpw_2p {p : ℕ} (hp : 1 ≤ p) {ω : ℝ → ℝ}
    (hω : Function.HasTemperateGrowth ω) (tₘ ξₘ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    (|lagrangeHpwSeries ω p tₘ ξₘ f| / 2) ^ (1 / (p : ℝ)) ≤
      2 * Real.pi *
        (weightedMoment2p ω p tₘ f) ^ (1 / (2 * (p : ℝ))) *
        (momentP (2 * p) ξₘ (𝓕 (f : ℝ → ℂ))) ^ (1 / (2 * (p : ℝ))) := by
  rw [schwartz_lagrangeHpwSeries_eq_weightedHpwFunctional hω, weightedMoment2p_def,
    ← moment2p_eq_momentP]
  exact schwartz_fourier_weighted_hpw_uncertainty_rpow hp hω tₘ ξₘ f

/-- Signal-level counterexample showing that the sign $(-1)^{q - 2p}$ printed in `\eqref{75}` for
$I_{qn}$ and $I_{qiz}$ differs from the true integration-by-parts sign $(-1)^{p - 2q}$ derived in
Appendix A (`\eqref{792}`) and violates `\eqref{2.2.1}`: for $p = 2$, $\omega(t) = 1$,
$t_m = \xi_m = 0$, and $f(t) = e^{-t^2}$, the true `lagrangeHpwSeries` equals
$\frac{1}{2}\sqrt{\pi/2}$, the printed `(-1)^{q - 2p}` series equals $\frac{7}{2}\sqrt{\pi/2}$,
and the right-hand side of `\eqref{2.2.1}` using $E_{\mathrm{printed}}$ strictly exceeds the true
moment product. -/
theorem lagrangeHpwSeries_sign_typo_counterexample :
    let f : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)
    let IqnPrinted : ℕ → ℕ → ℝ := fun q n ↦
      (-1 : ℝ) ^ ((q : ℤ) - 2 * (2 : ℤ)) *
        ∫ t : ℝ, iteratedDeriv (2 - 2 * q) (weightedPower (fun _ ↦ 1) 2 0) t *
          ‖iteratedDeriv n f t‖ ^ 2
    let IqizPrinted : ℕ → ℕ → ℕ → ℝ := fun q i z ↦
      (-1 : ℝ) ^ ((q : ℤ) - 2 * (2 : ℤ)) *
        ∫ t : ℝ, iteratedDeriv (2 - 2 * q) (weightedPower (fun _ ↦ 1) 2 0) t *
          (((-1 : ℂ) ^ ((q : ℂ) - ((i : ℂ) + (z : ℂ)) / 2) *
            iteratedDeriv i f t * starRingEnd ℂ (iteratedDeriv z f t)).re)
    let Eprinted : ℝ :=
      ∑ q ∈ Finset.range (2 / 2 + 1),
        (-1 : ℝ) ^ q * (PaperLib.Nat.waringCoeff 2 q : ℝ) *
          ((∑ n ∈ Finset.range (q + 1),
              lagrangeDiagCoeff q n (2 * Real.pi * 0) * IqnPrinted q n) +
            2 * ∑ i ∈ Finset.range (q + 1), ∑ z ∈ Finset.Ioo i (q + 1),
              lagrangeCrossCoeff q i z (2 * Real.pi * 0) * IqizPrinted q i z)
    lagrangeHpwSeries (fun _ ↦ 1) 2 0 0 f = (1 / 2) * Real.sqrt (Real.pi / 2) ∧
      Eprinted = (7 / 2) * Real.sqrt (Real.pi / 2) ∧
      lagrangeHpwSeries (fun _ ↦ 1) 2 0 0 f ≠ Eprinted ∧
      2 * Real.pi *
          (weightedMoment2p (fun _ ↦ 1) 2 0 f) ^ (1 / (2 * (2 : ℝ))) *
          (momentP (2 * 2) 0 (𝓕 (f : ℝ → ℂ))) ^ (1 / (2 * (2 : ℝ))) <
        (|Eprinted| / 2) ^ (1 / (2 : ℝ)) := by
  intro f IqnPrinted IqizPrinted Eprinted
  have hf_coe : (f : ℝ → ℂ) = fun t : ℝ ↦ ((Real.exp (-t ^ 2) : ℝ) : ℂ) :=
    funext gaussian_one_apply
  have hwp_sq : weightedPower (fun _ ↦ 1) 2 0 = fun s : ℝ ↦ s ^ 2 := by
    ext s; simp [weightedPower_def]
  have hd2 : iteratedDeriv 2 (fun s : ℝ ↦ s ^ 2) = fun _ : ℝ ↦ (2 : ℝ) := by
    ext s
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by
      ext x; simp [(hasDerivAt_pow 2 x).deriv]
    rw [hd1]; simp
  have hnorm_sq_f : ∀ t : ℝ, ‖(f : ℝ → ℂ) t‖ ^ 2 = Real.exp (-2 * t ^ 2) := fun t ↦ by
    rw [hf_coe, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      ← Real.exp_nat_mul]
    ring_nf
  have hint_0 : ∫ t : ℝ, ‖(f : ℝ → ℂ) t‖ ^ 2 = Real.sqrt (Real.pi / 2) := by
    simp_rw [hnorm_sq_f]
    exact integral_gaussian 2
  have hint_d2_f :
      ∫ t : ℝ, iteratedDeriv 2 (weightedPower (fun _ ↦ 1) 2 0) t * ‖(f : ℝ → ℂ) t‖ ^ 2 =
        2 * Real.sqrt (Real.pi / 2) := by
    rw [hwp_sq, hd2, integral_const_mul, hint_0]
  have hint_t2_df :
      ∫ t : ℝ, t ^ 2 * ‖iteratedDeriv 1 (f : ℝ → ℂ) t‖ ^ 2 =
        (3 / 4) * Real.sqrt (Real.pi / 2) := by
    have h1 : ∀ t : ℝ,
        t ^ 2 * ‖iteratedDeriv 1 (f : ℝ → ℂ) t‖ ^ 2 = 4 * (t ^ 4 * Real.exp (-2 * t ^ 2)) := by
      intro t
      rw [hf_coe, iteratedDeriv_one, gaussian_deriv1_complex, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, mul_pow, mul_pow, ← Real.exp_nat_mul]
      ring_nf
    simp_rw [h1, integral_const_mul, gaussian_integral_pow4]
    ring
  have hw0 : PaperLib.Nat.waringCoeff 2 0 = 1 := by decide
  have hw1 : PaperLib.Nat.waringCoeff 2 1 = 2 := by decide
  have htrue_val : lagrangeHpwSeries (fun _ ↦ 1) 2 0 0 f = (1 / 2) * Real.sqrt (Real.pi / 2) := by
    rw [schwartz_lagrangeHpwSeries_eq_weightedHpwFunctional
      (Function.HasTemperateGrowth.const 1) 2 0 0 f, weightedHpwFunctional_def]
    have hr : Finset.range (2 / 2 + 1) = {0, 1} := by decide
    rw [hr, Finset.sum_insert (by decide), Finset.sum_singleton, hw0, hw1]
    have hz : ∀ t : ℝ,
        Complex.exp (-((2 * Real.pi * 0 * t : ℝ) : ℂ) * Complex.I) * (f : ℝ → ℂ) t =
          (f : ℝ → ℂ) t := fun t ↦ by simp
    have hfun : (fun s : ℝ ↦
        Complex.exp (-((2 * Real.pi * 0 * s : ℝ) : ℂ) * Complex.I) * (f : ℝ → ℂ) s) =
        (f : ℝ → ℂ) := funext hz
    have hwp1 : (fun s : ℝ ↦ (1 : ℝ) * (s - 0) ^ 2) = weightedPower (fun _ ↦ 1) 2 0 := by
      ext s; simp [weightedPower_def]
    simp_rw [hfun, hwp1]
    simp only [tsub_zero, Nat.cast_one, mul_one, Nat.sub_self, iteratedDeriv_zero,
      Nat.cast_ofNat]
    have h1eq : (∫ t : ℝ, weightedPower (fun _ ↦ 1) 2 0 t * ‖iteratedDeriv 1 (f : ℝ → ℂ) t‖ ^ 2) =
        ∫ t : ℝ, t ^ 2 * ‖iteratedDeriv 1 (f : ℝ → ℂ) t‖ ^ 2 := by
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      rw [hwp_sq]
    rw [hint_d2_f, h1eq, hint_t2_df]
    ring
  have hprinted_val : Eprinted = (7 / 2) * Real.sqrt (Real.pi / 2) := by
    dsimp only [Eprinted, IqnPrinted]
    have hr : Finset.range (2 / 2 + 1) = {0, 1} := by decide
    have hIoo0 : Finset.Ioo 0 (0 + 1) = ∅ := by decide
    have hIoo01 : Finset.Ioo 0 (1 + 1) = {1} := by decide
    have hIoo11 : Finset.Ioo 1 (1 + 1) = ∅ := by decide
    have hcross0 : lagrangeCrossCoeff 1 0 1 (2 * Real.pi * 0) = 0 := by
      simp [lagrangeCrossCoeff_def]
    have hdiag00 : lagrangeDiagCoeff 0 0 (2 * Real.pi * 0) = 1 := by
      simp [lagrangeDiagCoeff_def]
    have hdiag10 : lagrangeDiagCoeff 1 0 (2 * Real.pi * 0) = 0 := by
      simp [lagrangeDiagCoeff_def]
    have hdiag11 : lagrangeDiagCoeff 1 1 (2 * Real.pi * 0) = 1 := by
      simp [lagrangeDiagCoeff_def]
    rw [hr, Finset.sum_insert (by decide), Finset.sum_singleton]
    have hr0 : Finset.range (0 + 1) = {0} := by decide
    have hr1 : Finset.range (1 + 1) = {0, 1} := by decide
    rw [hr0, Finset.sum_singleton, Finset.sum_singleton, hIoo0, Finset.sum_empty,
      hr1, Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_singleton,
      hIoo01, hIoo11, Finset.sum_singleton, Finset.sum_empty,
      hdiag00, hdiag10, hdiag11, hcross0, hw0, hw1]
    simp only [pow_zero, Nat.cast_zero, Nat.cast_one, one_mul, mul_zero, add_zero, zero_mul,
      tsub_zero, iteratedDeriv_zero, Nat.sub_self, pow_one, Nat.cast_ofNat]
    have hsign0 : (-1 : ℝ) ^ ((0 : ℤ) - 2 * (2 : ℤ)) = 1 := by norm_num
    have hsign1 : (-1 : ℝ) ^ ((1 : ℤ) - 2 * (2 : ℤ)) = -1 := by norm_num
    have h1eq : (∫ t : ℝ, weightedPower (fun _ ↦ 1) 2 0 t * ‖iteratedDeriv 1 (f : ℝ → ℂ) t‖ ^ 2) =
        ∫ t : ℝ, t ^ 2 * ‖iteratedDeriv 1 (f : ℝ → ℂ) t‖ ^ 2 := by
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      rw [hwp_sq]
    rw [hsign0, hsign1, hint_d2_f, h1eq, hint_t2_df]
    ring
  have hpi_pos : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨htrue_val, hprinted_val, ?_, ?_⟩
  · rw [htrue_val, hprinted_val]
    intro heq
    linarith
  · have hwt_val : weightedMoment2p (fun _ ↦ 1) 2 0 f = (3 / 16) * Real.sqrt (Real.pi / 2) := by
      rw [weightedMoment2p_def]
      have h1 : ∫ t : ℝ, (1 : ℝ) ^ 2 * (t - 0) ^ (2 * 2) * ‖(f : ℝ → ℂ) t‖ ^ 2 =
          ∫ t : ℝ, t ^ 4 * Real.exp (-2 * t ^ 2) := by
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only
        rw [hnorm_sq_f]
        ring
      rw [h1, gaussian_integral_pow4]
    have hfreq_val :
        momentP (2 * 2) 0 (𝓕 (f : ℝ → ℂ)) =
          ((2 * Real.pi) ^ 4)⁻¹ * (3 * Real.sqrt (Real.pi / 2)) := by
      rw [← moment2p_eq_momentP]
      have hppr := schwartz_integral_sub_pow_mul_norm_fourier_sq 2 0 f
      have hmod1 : (fun s : ℝ ↦
          Complex.exp (-((2 * Real.pi * 0 * s : ℝ) : ℂ) * Complex.I) * (f : ℝ → ℂ) s) =
          fun s : ℝ ↦ ((Real.exp (-s ^ 2) : ℝ) : ℂ) := by
        ext s; simp [hf_coe]
      rw [hmod1, gaussian_integral_deriv2_norm_sq, show 2 * 2 = 4 from rfl] at hppr
      exact hppr
    rw [hwt_val, hfreq_val, hprinted_val]
    have hS_pos : 0 < (Real.sqrt (Real.pi / 2)) ^ (1 / (2 : ℝ)) :=
      Real.rpow_pos_of_pos hpi_pos _
    have hlhs_simp :
        2 * Real.pi *
            ((3 / 16 * Real.sqrt (Real.pi / 2)) ^ (1 / (2 * (2 : ℝ))) *
              (((2 * Real.pi) ^ 4)⁻¹ * (3 * Real.sqrt (Real.pi / 2))) ^ (1 / (2 * (2 : ℝ)))) =
          (9 / 16 : ℝ) ^ (1 / (4 : ℝ)) * (Real.sqrt (Real.pi / 2)) ^ (1 / (2 : ℝ)) := by
      have hpi2 : 0 < 2 * Real.pi := by positivity
      rw [Real.mul_rpow (by norm_num) hpi_pos.le,
        Real.mul_rpow (inv_nonneg.mpr (by positivity)) (by positivity),
        Real.mul_rpow (by norm_num) hpi_pos.le,
        Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 * Real.pi) 4,
        ← Real.rpow_mul hpi2.le,
        show ((4 : ℕ) : ℝ) * (1 / (2 * (2 : ℝ))) = 1 from by norm_num, Real.rpow_one]
      have hS2 : (Real.sqrt (Real.pi / 2)) ^ (1 / (2 * (2 : ℝ))) *
          (Real.sqrt (Real.pi / 2)) ^ (1 / (2 * (2 : ℝ))) =
          (Real.sqrt (Real.pi / 2)) ^ (1 / (2 : ℝ)) := by
        rw [← Real.rpow_add hpi_pos]
        norm_num
      have hC : (3 / 16 : ℝ) ^ (1 / (2 * (2 : ℝ))) * (3 : ℝ) ^ (1 / (2 * (2 : ℝ))) =
          (9 / 16 : ℝ) ^ (1 / (4 : ℝ)) := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]
        norm_num
      calc 2 * Real.pi *
            ((3 / 16 : ℝ) ^ (1 / (2 * (2 : ℝ))) *
                (Real.sqrt (Real.pi / 2)) ^ (1 / (2 * (2 : ℝ))) *
              ((2 * Real.pi)⁻¹ *
                ((3 : ℝ) ^ (1 / (2 * (2 : ℝ))) *
                  (Real.sqrt (Real.pi / 2)) ^ (1 / (2 * (2 : ℝ))))))
          = (2 * Real.pi * (2 * Real.pi)⁻¹) *
              ((3 / 16 : ℝ) ^ (1 / (2 * (2 : ℝ))) * (3 : ℝ) ^ (1 / (2 * (2 : ℝ)))) *
              ((Real.sqrt (Real.pi / 2)) ^ (1 / (2 * (2 : ℝ))) *
                (Real.sqrt (Real.pi / 2)) ^ (1 / (2 * (2 : ℝ)))) := by ring
        _ = (9 / 16 : ℝ) ^ (1 / (4 : ℝ)) * (Real.sqrt (Real.pi / 2)) ^ (1 / (2 : ℝ)) := by
            rw [mul_inv_cancel₀ hpi2.ne', one_mul, hC, hS2]
    have hrhs_simp :
        (|(7 / 2 : ℝ) * Real.sqrt (Real.pi / 2)| / 2) ^ (1 / (2 : ℝ)) =
          (7 / 4 : ℝ) ^ (1 / (2 : ℝ)) * (Real.sqrt (Real.pi / 2)) ^ (1 / (2 : ℝ)) := by
      rw [abs_of_pos (mul_pos (by norm_num) hpi_pos),
        show (7 / 2 * Real.sqrt (Real.pi / 2)) / 2 = (7 / 4) * Real.sqrt (Real.pi / 2) by ring,
        Real.mul_rpow (by norm_num) hpi_pos.le]
    rw [mul_assoc, hlhs_simp, hrhs_simp]
    refine mul_lt_mul_of_pos_right ?_ hS_pos
    have hc1 : (9 / 16 : ℝ) ^ (1 / (4 : ℝ)) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
    have hc2 : (1 : ℝ) < (7 / 4 : ℝ) ^ (1 / (2 : ℝ)) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    linarith

/-- **Fourier $L^p$ Heisenberg–Weyl (HW) uncertainty principle** (`\eqref{30}`, $p \ge 2$). -/
theorem fourier_hw_lp {p : ℕ} (hp : 2 ≤ p) (tₘ ξₘ : ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f)
    (hf_int : ∀ k ≤ 1, Integrable (iteratedDeriv k f) volume)
    (hf_memLp : ∀ k ≤ 1, MemLp (iteratedDeriv k f) 2 volume)
    (hf_mom : Integrable (fun t : ℝ ↦ |t - tₘ| ^ p * ‖f t‖ ^ 2) volume)
    (hF_mom : Integrable (fun ξ : ℝ ↦ |ξ - ξₘ| ^ p * ‖(𝓕 f) ξ‖ ^ 2) volume) :
    (4 * Real.pi)⁻¹ * (signalEnergy f) ^ ((2 : ℝ) / (p : ℝ)) ≤
      (momentP p tₘ f) ^ ((1 : ℝ) / (p : ℝ)) *
        (momentP p ξₘ (𝓕 f)) ^ ((1 : ℝ) / (p : ℝ)) := by
  rw [signalEnergy_def, momentP_def, momentP_def]
  exact fourier_hw_uncertainty hp tₘ ξₘ hf hf_int hf_memLp hf_mom hF_mom

/-- Three-vector Gram-determinant inequality in a real inner product space: if `‖H‖ = 1` and
`0 ≤ ⟪U, V⟫_ℝ`, `0 ≤ ⟪U, H⟫_ℝ`, `0 ≤ ⟪V, H⟫_ℝ`, then
`(‖U‖ * ⟪V, H⟫_ℝ - ‖V‖ * ⟪U, H⟫_ℝ) ^ 2 ≤ ‖U‖ ^ 2 * ‖V‖ ^ 2 - ⟪U, V⟫_ℝ ^ 2`. -/
theorem gram_three_vec_nonneg_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U V H : E) (hH : ‖H‖ = 1) (hUV_nn : 0 ≤ ⟪U, V⟫_ℝ) (hUH : 0 ≤ ⟪U, H⟫_ℝ)
    (hVH : 0 ≤ ⟪V, H⟫_ℝ) :
    (‖U‖ * ⟪V, H⟫_ℝ - ‖V‖ * ⟪U, H⟫_ℝ) ^ 2 ≤ ‖U‖ ^ 2 * ‖V‖ ^ 2 - ⟪U, V⟫_ℝ ^ 2 := by
  set Δ : ℝ := ‖U‖ ^ 2 * ‖V‖ ^ 2 - ⟪U, V⟫_ℝ ^ 2
  have hcs : |⟪U, V⟫_ℝ| ≤ ‖U‖ * ‖V‖ := abs_real_inner_le_norm U V
  have hUV_le : ⟪U, V⟫_ℝ ≤ ‖U‖ * ‖V‖ := le_trans (le_abs_self _) hcs
  have hΔ_nn : 0 ≤ Δ := by
    dsimp only [Δ]
    nlinarith [mul_nonneg (norm_nonneg U) (norm_nonneg V), abs_nonneg ⟪U, V⟫_ℝ,
      sq_abs ⟪U, V⟫_ℝ]
  rcases eq_or_lt_of_le hΔ_nn with hΔ0 | hΔ_pos
  · have hUV_eq : ⟪U, V⟫_ℝ = ‖U‖ * ‖V‖ := by
      have hsq : ⟪U, V⟫_ℝ ^ 2 = (‖U‖ * ‖V‖) ^ 2 := by
        dsimp only [Δ] at hΔ0
        linarith
      nlinarith [mul_nonneg (norm_nonneg U) (norm_nonneg V)]
    rcases eq_or_lt_of_le (norm_nonneg U) with hU0 | hU_pos
    · have hUz : U = 0 := norm_eq_zero.mp hU0.symm
      rw [hUz, norm_zero, inner_zero_left, zero_mul, mul_zero, sub_zero, sq, zero_mul, ← hΔ0]
    · have hVU_eq : ⟪V, U⟫_ℝ = ‖U‖ * ‖V‖ := (real_inner_comm U V).trans hUV_eq
      have hcol : ‖V - (‖V‖ / ‖U‖) • U‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          real_inner_self_eq_norm_sq, hUV_eq, hVU_eq, conj_trivial]
        field_simp [hU_pos.ne']
        ring
      have hV_eq : V = (‖V‖ / ‖U‖) • U := by
        rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hcol
        exact hcol
      have hshift0 : ‖U‖ * ⟪V, H⟫_ℝ - ‖V‖ * ⟪U, H⟫_ℝ = 0 := by
        nth_rw 1 [hV_eq]
        rw [inner_smul_left, conj_trivial]
        field_simp [hU_pos.ne']
        ring
      rw [hshift0, sq, zero_mul, ← hΔ0]
  · set α : ℝ := (‖V‖ ^ 2 * ⟪U, H⟫_ℝ - ⟪U, V⟫_ℝ * ⟪V, H⟫_ℝ) / Δ
    set β : ℝ := (‖U‖ ^ 2 * ⟪V, H⟫_ℝ - ⟪U, V⟫_ℝ * ⟪U, H⟫_ℝ) / Δ
    have hnorm_sq : 0 ≤ ‖H - α • U - β • V‖ ^ 2 := sq_nonneg _
    have hexpand : ‖H - α • U - β • V‖ ^ 2 =
        ‖H‖ ^ 2 - 2 * α * ⟪U, H⟫_ℝ - 2 * β * ⟪V, H⟫_ℝ +
          α ^ 2 * ‖U‖ ^ 2 + 2 * α * β * ⟪U, V⟫_ℝ + β ^ 2 * ‖V‖ ^ 2 := by
      simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, real_inner_comm H U, real_inner_comm H V, real_inner_comm V U,
        conj_trivial]
      ring
    have hgram : 0 ≤ Δ - (‖U‖ ^ 2 * ⟪V, H⟫_ℝ ^ 2 -
        2 * ⟪U, V⟫_ℝ * ⟪U, H⟫_ℝ * ⟪V, H⟫_ℝ + ‖V‖ ^ 2 * ⟪U, H⟫_ℝ ^ 2) := by
      have hmul_nonneg : 0 ≤ Δ * ‖H - α • U - β • V‖ ^ 2 := mul_nonneg hΔ_pos.le hnorm_sq
      rw [hexpand, hH, one_pow] at hmul_nonneg
      have hid : Δ * (1 - 2 * α * ⟪U, H⟫_ℝ - 2 * β * ⟪V, H⟫_ℝ +
          α ^ 2 * ‖U‖ ^ 2 + 2 * α * β * ⟪U, V⟫_ℝ + β ^ 2 * ‖V‖ ^ 2) =
          Δ - (‖U‖ ^ 2 * ⟪V, H⟫_ℝ ^ 2 -
            2 * ⟪U, V⟫_ℝ * ⟪U, H⟫_ℝ * ⟪V, H⟫_ℝ + ‖V‖ ^ 2 * ⟪U, H⟫_ℝ ^ 2) := by
        dsimp only [α, β]
        field_simp [hΔ_pos.ne']
        ring
      linarith
    have hcross : 0 ≤ 2 * (‖U‖ * ‖V‖ - ⟪U, V⟫_ℝ) * ⟪U, H⟫_ℝ * ⟪V, H⟫_ℝ := by
      have h1 : 0 ≤ ‖U‖ * ‖V‖ - ⟪U, V⟫_ℝ := sub_nonneg.mpr hUV_le
      positivity
    have hsplit : ‖U‖ ^ 2 * ⟪V, H⟫_ℝ ^ 2 -
        2 * ⟪U, V⟫_ℝ * ⟪U, H⟫_ℝ * ⟪V, H⟫_ℝ + ‖V‖ ^ 2 * ⟪U, H⟫_ℝ ^ 2 =
        (‖U‖ * ⟪V, H⟫_ℝ - ‖V‖ * ⟪U, H⟫_ℝ) ^ 2 +
          2 * (‖U‖ * ‖V‖ - ⟪U, V⟫_ℝ) * ⟪U, H⟫_ℝ * ⟪V, H⟫_ℝ := by
      ring
    linarith

/-- SHW shift functional $A^\star = \|u^\star\|_2 x_0^\star - \|v^\star\|_2 y_0^\star$ for
general complex $L^2$ signals (`\eqref{366}`). -/
@[expose]
def shwAuxShift (u v h : ℝ → ℂ) : ℝ :=
  Real.sqrt (∫ t : ℝ, ‖u t‖ ^ 2) * (∫ t : ℝ, ‖v t‖ * ‖h t‖) -
    Real.sqrt (∫ t : ℝ, ‖v t‖ ^ 2) * (∫ t : ℝ, ‖u t‖ * ‖h t‖)

/-- Definitional unfolding of `shwAuxShift`. -/
@[simp, grind =]
theorem shwAuxShift_def (u v h : ℝ → ℂ) :
    shwAuxShift u v h =
      Real.sqrt (∫ t : ℝ, ‖u t‖ ^ 2) * (∫ t : ℝ, ‖v t‖ * ‖h t‖) -
        Real.sqrt (∫ t : ℝ, ‖v t‖ ^ 2) * (∫ t : ℝ, ‖u t‖ * ‖h t‖) :=
  rfl

/-- Sharpened lower-bound quantity $|E_{p, f}^*| = \sqrt{E_{p, f}^2 + 4 A^2}$ (`\eqref{54}`). -/
@[expose]
def shwLowerBoundNorm (E A : ℝ) : ℝ :=
  Real.sqrt (E ^ 2 + 4 * A ^ 2)

/-- Definitional unfolding of `shwLowerBoundNorm`. -/
@[simp, grind =]
theorem shwLowerBoundNorm_def (E A : ℝ) :
    shwLowerBoundNorm E A = Real.sqrt (E ^ 2 + 4 * A ^ 2) :=
  rfl

private lemma lp_norm_sq_real_local (g : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ t : ℝ, (g t) ^ 2 := by
  have hre : ‖g‖ ^ 2 = ⟪g, g⟫_ℝ := (real_inner_self_eq_norm_sq g).symm
  rw [hre, L2.inner_def]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- Core $L^2(\mathbb{R})$ Cauchy–Schwarz + Gram-determinant inequality for the SHW uncertainty
principle: for any $u, v \in L^2(\mathbb{R}, \mathbb{C})$ and $h \in L^2(\mathbb{R}, \mathbb{C})$
with $\int \|h\|^2 = 1$,
$$\left(\mathrm{Re}\int_{\mathbb{R}} u(t)\overline{v(t)}\,\mathrm{d}t\right)^2 +
\mathrm{shwAuxShift}(u, v, h)^2 \le
\left(\int_{\mathbb{R}} \|u(t)\|^2\,\mathrm{d}t\right)
\left(\int_{\mathbb{R}} \|v(t)\|^2\,\mathrm{d}t\right).$$ -/
theorem re_integral_sq_add_shwAuxShift_sq_le {u v h : ℝ → ℂ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (hh : MemLp h 2 volume)
    (hh_unit : ∫ t : ℝ, ‖h t‖ ^ 2 = 1) :
    (∫ t : ℝ, (u t * starRingEnd ℂ (v t)).re) ^ 2 + shwAuxShift u v h ^ 2 ≤
      (∫ t : ℝ, ‖u t‖ ^ 2) * (∫ t : ℝ, ‖v t‖ ^ 2) := by
  have huR : MemLp (fun t : ℝ ↦ ‖u t‖) 2 volume := hu.norm
  have hvR : MemLp (fun t : ℝ ↦ ‖v t‖) 2 volume := hv.norm
  have hhR : MemLp (fun t : ℝ ↦ ‖h t‖) 2 volume := hh.norm
  let U : Lp ℝ 2 (volume : Measure ℝ) := huR.toLp (fun t ↦ ‖u t‖)
  let V : Lp ℝ 2 (volume : Measure ℝ) := hvR.toLp (fun t ↦ ‖v t‖)
  let H : Lp ℝ 2 (volume : Measure ℝ) := hhR.toLp (fun t ↦ ‖h t‖)
  have hU_sq : ‖U‖ ^ 2 = ∫ t : ℝ, ‖u t‖ ^ 2 := by
    rw [lp_norm_sq_real_local]
    exact integral_congr_ae (huR.coeFn_toLp.mono fun t ht ↦ by dsimp only; rw [ht])
  have hV_sq : ‖V‖ ^ 2 = ∫ t : ℝ, ‖v t‖ ^ 2 := by
    rw [lp_norm_sq_real_local]
    exact integral_congr_ae (hvR.coeFn_toLp.mono fun t ht ↦ by dsimp only; rw [ht])
  have hH_norm : ‖H‖ = 1 := by
    have hH_sq : ‖H‖ ^ 2 = 1 := by
      rw [lp_norm_sq_real_local]
      have hint : (fun t : ℝ ↦ (H t) ^ 2) =ᵐ[volume] fun t : ℝ ↦ ‖h t‖ ^ 2 :=
        hhR.coeFn_toLp.mono fun t ht ↦ by dsimp only; rw [ht]
      rw [integral_congr_ae hint, hh_unit]
    nlinarith [norm_nonneg H]
  have hUV_eq : ⟪U, V⟫_ℝ = ∫ t : ℝ, ‖u t‖ * ‖v t‖ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [huR.coeFn_toLp, hvR.coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hUH_eq : ⟪U, H⟫_ℝ = ∫ t : ℝ, ‖u t‖ * ‖h t‖ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [huR.coeFn_toLp, hhR.coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hVH_eq : ⟪V, H⟫_ℝ = ∫ t : ℝ, ‖v t‖ * ‖h t‖ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hvR.coeFn_toLp, hhR.coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hUV_nn : 0 ≤ ⟪U, V⟫_ℝ := by
    rw [hUV_eq]
    exact integral_nonneg fun t ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hUH_nn : 0 ≤ ⟪U, H⟫_ℝ := by
    rw [hUH_eq]
    exact integral_nonneg fun t ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hVH_nn : 0 ≤ ⟪V, H⟫_ℝ := by
    rw [hVH_eq]
    exact integral_nonneg fun t ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hgram := gram_three_vec_nonneg_bound U V H hH_norm hUV_nn hUH_nn hVH_nn
  have hU_norm : ‖U‖ = Real.sqrt (∫ t : ℝ, ‖u t‖ ^ 2) := by
    rw [← hU_sq, Real.sqrt_sq (norm_nonneg U)]
  have hV_norm : ‖V‖ = Real.sqrt (∫ t : ℝ, ‖v t‖ ^ 2) := by
    rw [← hV_sq, Real.sqrt_sq (norm_nonneg V)]
  have hshift_eq : shwAuxShift u v h = ‖U‖ * ⟪V, H⟫_ℝ - ‖V‖ * ⟪U, H⟫_ℝ := by
    rw [shwAuxShift_def, hU_norm, hV_norm, hVH_eq, hUH_eq]
  have hint_prod : Integrable (fun t : ℝ ↦ ‖u t * starRingEnd ℂ (v t)‖) volume := by
    refine (huR.integrable_mul hvR).congr (.of_forall fun t ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [norm_mul, Complex.norm_conj]
  have hint_c : Integrable (fun t : ℝ ↦ u t * starRingEnd ℂ (v t)) volume :=
    hint_prod.mono'
      (hu.aestronglyMeasurable.mul (continuous_star.comp_aestronglyMeasurable
        hv.aestronglyMeasurable))
      (.of_forall fun _ ↦ le_rfl)
  have hre_le : |∫ t : ℝ, (u t * starRingEnd ℂ (v t)).re| ≤ ⟪U, V⟫_ℝ := by
    rw [hUV_eq]
    have hre_int := integral_re hint_c
    simp only [RCLike.re_to_complex] at hre_int
    rw [hre_int]
    refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans_eq ?_)
    exact integral_congr_ae (.of_forall fun t ↦ by
      dsimp only; rw [norm_mul, Complex.norm_conj])
  have hre_sq : (∫ t : ℝ, (u t * starRingEnd ℂ (v t)).re) ^ 2 ≤ ⟪U, V⟫_ℝ ^ 2 := by
    rw [← sq_abs (∫ t : ℝ, (u t * starRingEnd ℂ (v t)).re)]
    exact pow_le_pow_left₀ (abs_nonneg _) hre_le 2
  rw [← hshift_eq, hU_sq, hV_sq] at hgram
  linarith

private lemma iteratedDeriv_cexp_const_mul_fu (c : ℂ) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) t =
      c ^ m * Complex.exp (c * (t : ℂ)) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ,
      show iteratedDeriv m (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) =
        fun s : ℝ ↦ c ^ m * Complex.exp (c * (s : ℂ)) from funext ih]
    have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) (c * 1) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_mul c
    rw [mul_one] at hlin
    rw [(hlin.cexp.const_mul (c ^ m)).deriv, pow_succ]
    ring

private lemma fourier_shw_2p_aux {p : ℕ} (hp : 1 ≤ p) (ω : ℝ → ℝ) (tₘ ξₘ : ℝ) (f : ℝ → ℂ)
    {h : ℝ → ℂ} (hh : MemLp h 2 volume) (hh_unit : ∫ t : ℝ, ‖h t‖ ^ 2 = 1)
    (hu_mem : MemLp (fun t : ℝ ↦ ((ω t * (t - tₘ) ^ p : ℝ) : ℂ) *
      (Complex.exp (-((2 * Real.pi * ξₘ * t : ℝ) : ℂ) * Complex.I) * f t)) 2 volume)
    (hv_mem : MemLp (iteratedDeriv p (fun s : ℝ ↦
      Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s)) 2 volume)
    (hE_eq : lagrangeHpwSeries ω p tₘ ξₘ f = weightedHpwFunctional ω p tₘ ξₘ f)
    (hibp : weightedHpwFunctional ω p tₘ ξₘ f = 2 * (∫ t : ℝ, (ω t : ℂ) * ((t : ℂ) - tₘ) ^ p *
      (Complex.exp (-((2 * Real.pi * ξₘ * t : ℝ) : ℂ) * Complex.I) * f t *
        starRingEnd ℂ (iteratedDeriv p (fun s : ℝ ↦
          Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t))).re)
    (hppr : ∫ ξ : ℝ, (ξ - ξₘ) ^ (2 * p) * ‖(𝓕 f) ξ‖ ^ 2 =
      ((2 * Real.pi) ^ (2 * p))⁻¹ *
        ∫ t : ℝ, ‖iteratedDeriv p (fun s : ℝ ↦
          Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t‖ ^ 2) :
    (shwLowerBoundNorm (lagrangeHpwSeries ω p tₘ ξₘ f)
      (shwAuxShift
        (fun t : ℝ ↦ ((ω t * (t - tₘ) ^ p : ℝ) : ℂ) *
          (Complex.exp (-((2 * Real.pi * ξₘ * t : ℝ) : ℂ) * Complex.I) * f t))
        (fun t : ℝ ↦ iteratedDeriv p (fun s : ℝ ↦
          Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t) h) / 2) ^
        (1 / (p : ℝ)) ≤
      2 * Real.pi *
        (weightedMoment2p ω p tₘ f) ^ (1 / (2 * (p : ℝ))) *
        (momentP (2 * p) ξₘ (𝓕 f)) ^ (1 / (2 * (p : ℝ))) := by
  let uVec : ℝ → ℂ := fun t : ℝ ↦ ((ω t * (t - tₘ) ^ p : ℝ) : ℂ) *
    (Complex.exp (-((2 * Real.pi * ξₘ * t : ℝ) : ℂ) * Complex.I) * f t)
  let vVec : ℝ → ℂ := iteratedDeriv p (fun s : ℝ ↦
    Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s)
  let shiftVal : ℝ := shwAuxShift uVec vVec h
  change (shwLowerBoundNorm (lagrangeHpwSeries ω p tₘ ξₘ f) shiftVal / 2) ^ (1 / (p : ℝ)) ≤ _
  have hgram := re_integral_sq_add_shwAuxShift_sq_le hu_mem hv_mem hh hh_unit
  have hint_uv : Integrable (fun t : ℝ ↦ uVec t * starRingEnd ℂ (vVec t)) volume := by
    refine (hu_mem.norm.integrable_mul hv_mem.norm).mono'
      (hu_mem.aestronglyMeasurable.mul (continuous_star.comp_aestronglyMeasurable
        hv_mem.aestronglyMeasurable))
      (.of_forall fun t ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [norm_mul, Complex.norm_conj]
  have hre_uv : (∫ t : ℝ, uVec t * starRingEnd ℂ (vVec t)).re =
      ∫ t : ℝ, (uVec t * starRingEnd ℂ (vVec t)).re := by
    have h1 := integral_re hint_uv
    simp only [RCLike.re_to_complex] at h1
    exact h1.symm
  have hE_int : lagrangeHpwSeries ω p tₘ ξₘ f =
      2 * ∫ t : ℝ, (uVec t * starRingEnd ℂ (vVec t)).re := by
    rw [hE_eq, hibp, ← hre_uv]
    congr 2
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [uVec, vVec]
    push_cast
    ring
  have hu_norm_sq : (∫ t : ℝ, ‖uVec t‖ ^ 2) = weightedMoment2p ω p tₘ f := by
    rw [weightedMoment2p_def]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [uVec]
    have hmod1 : ‖Complex.exp (-((2 * Real.pi * ξₘ * t : ℝ) : ℂ) * Complex.I)‖ = 1 := by
      rw [show (-((2 * Real.pi * ξₘ * t : ℝ) : ℂ)) * Complex.I =
        (((-(2 * Real.pi * ξₘ * t) : ℝ) : ℂ) * Complex.I) from by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, norm_mul, hmod1, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs, mul_pow, ← pow_mul, mul_comm p 2]
  have hv_norm_sq : (∫ t : ℝ, ‖vVec t‖ ^ 2) =
      (2 * Real.pi) ^ (2 * p) * momentP (2 * p) ξₘ (𝓕 f) := by
    rw [← moment2p_eq_momentP, hppr, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hsq_le :
      (shwLowerBoundNorm (lagrangeHpwSeries ω p tₘ ξₘ f) shiftVal / 2) ^ 2 ≤
        (2 * Real.pi) ^ (2 * p) *
          (weightedMoment2p ω p tₘ f * momentP (2 * p) ξₘ (𝓕 f)) := by
    rw [shwLowerBoundNorm_def, div_pow, Real.sq_sqrt (by positivity), hE_int]
    have h4 : ((2 * ∫ t : ℝ, (uVec t * starRingEnd ℂ (vVec t)).re) ^ 2 + 4 * shiftVal ^ 2) /
        2 ^ 2 =
        (∫ t : ℝ, (uVec t * starRingEnd ℂ (vVec t)).re) ^ 2 + shiftVal ^ 2 := by
      ring
    rw [h4]
    refine hgram.trans_eq ?_
    rw [hu_norm_sq, hv_norm_sq]
    ring
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have ht_nn : 0 ≤ weightedMoment2p ω p tₘ f := by
    rw [weightedMoment2p_def]
    exact integral_nonneg fun t ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (Even.pow_nonneg (even_two_mul p) (t - tₘ)))
        (sq_nonneg _)
  have hξ_nn : 0 ≤ momentP (2 * p) ξₘ (𝓕 f) := by
    rw [momentP_def]
    exact integral_nonneg fun ξ ↦ mul_nonneg (pow_nonneg (abs_nonneg _) _) (sq_nonneg _)
  have hlin_le :
      shwLowerBoundNorm (lagrangeHpwSeries ω p tₘ ξₘ f) shiftVal / 2 ≤
        (2 * Real.pi) ^ p *
          (weightedMoment2p ω p tₘ f ^ (1 / 2 : ℝ) *
            momentP (2 * p) ξₘ (𝓕 f) ^ (1 / 2 : ℝ)) := by
    have hrhs_sq :
        ((2 * Real.pi) ^ p *
          (weightedMoment2p ω p tₘ f ^ (1 / 2 : ℝ) *
            momentP (2 * p) ξₘ (𝓕 f) ^ (1 / 2 : ℝ))) ^ 2 =
          (2 * Real.pi) ^ (2 * p) *
            (weightedMoment2p ω p tₘ f * momentP (2 * p) ξₘ (𝓕 f)) := by
      have h1 : ((2 * Real.pi) ^ p) ^ 2 = (2 * Real.pi) ^ (2 * p) := by
        rw [← pow_mul, mul_comm p 2]
      have h2 : (weightedMoment2p ω p tₘ f ^ (1 / 2 : ℝ)) ^ 2 = weightedMoment2p ω p tₘ f := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht_nn,
          show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 from by norm_num, Real.rpow_one]
      have h3 : (momentP (2 * p) ξₘ (𝓕 f) ^ (1 / 2 : ℝ)) ^ 2 =
          momentP (2 * p) ξₘ (𝓕 f) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hξ_nn,
          show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 from by norm_num, Real.rpow_one]
      calc ((2 * Real.pi) ^ p *
            (weightedMoment2p ω p tₘ f ^ (1 / 2 : ℝ) *
              momentP (2 * p) ξₘ (𝓕 f) ^ (1 / 2 : ℝ))) ^ 2
          = ((2 * Real.pi) ^ p) ^ 2 *
              ((weightedMoment2p ω p tₘ f ^ (1 / 2 : ℝ)) ^ 2 *
                (momentP (2 * p) ξₘ (𝓕 f) ^ (1 / 2 : ℝ)) ^ 2) := by ring
        _ = (2 * Real.pi) ^ (2 * p) *
              (weightedMoment2p ω p tₘ f * momentP (2 * p) ξₘ (𝓕 f)) := by
            rw [h1, h2, h3]
    rw [← hrhs_sq] at hsq_le
    exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
  have hshw_nn : 0 ≤ shwLowerBoundNorm (lagrangeHpwSeries ω p tₘ ξₘ f) shiftVal / 2 := by
    rw [shwLowerBoundNorm_def]
    positivity
  have hrpow := Real.rpow_le_rpow hshw_nn hlin_le (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast (2 * Real.pi) p, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hp_pos.ne', Real.rpow_one,
    ← Real.rpow_mul ht_nn, ← Real.rpow_mul hξ_nn,
    show (1 / 2 : ℝ) * (1 / (p : ℝ)) = 1 / (2 * (p : ℝ)) from by ring, ← mul_assoc] at hrpow
  exact hrpow

/-- **Fourier $2p$-order Sharpened Heisenberg–Weyl (SHW) uncertainty principle (general $C^p$
form)** (`\eqref{2}`). -/
theorem fourier_shw_2p {p : ℕ} (hp : 1 ≤ p) {ω : ℝ → ℝ} (hω : ContDiff ℝ p ω)
    (tₘ ξₘ : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ p f)
    (hf_int : ∀ k ≤ p, Integrable (iteratedDeriv k f) volume)
    (hf_memLp : ∀ k ≤ p, MemLp (iteratedDeriv k f) 2 volume)
    (hwt_int : Integrable (fun t : ℝ ↦ ω t ^ 2 * (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2) volume)
    (h_ibp_int : ∀ l ≤ p / 2, Integrable (fun t : ℝ ↦
      weightedPower ω p tₘ t *
        iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ ‖iteratedDeriv l (fun r : ℝ ↦
          Complex.exp (-((2 * Real.pi * ξₘ * r : ℝ) : ℂ) * Complex.I) * f r) s‖ ^ 2) t)
      volume)
    (h_bdry : ∀ l ≤ p / 2, ∀ r < p - 2 * l,
      Tendsto (fun t : ℝ ↦
        iteratedDeriv r (weightedPower ω p tₘ) t *
          iteratedDeriv (p - 2 * l - 1 - r) (fun s : ℝ ↦ ‖iteratedDeriv l (fun r : ℝ ↦
            Complex.exp (-((2 * Real.pi * ξₘ * r : ℝ) : ℂ) * Complex.I) * f r) s‖ ^ 2) t)
        atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦
        iteratedDeriv r (weightedPower ω p tₘ) t *
          iteratedDeriv (p - 2 * l - 1 - r) (fun s : ℝ ↦ ‖iteratedDeriv l (fun r : ℝ ↦
            Complex.exp (-((2 * Real.pi * ξₘ * r : ℝ) : ℂ) * Complex.I) * f r) s‖ ^ 2) t)
        atBot (𝓝 0))
    (hdiag : ∀ q ≤ p / 2, ∀ n ≤ q, Integrable (fun t : ℝ ↦
      iteratedDeriv (p - 2 * q) (weightedPower ω p tₘ) t * ‖iteratedDeriv n f t‖ ^ 2) volume)
    (hcross : ∀ q ≤ p / 2, ∀ i ≤ q, ∀ z ∈ Finset.Ioo i (q + 1), Integrable (fun t : ℝ ↦
      iteratedDeriv (p - 2 * q) (weightedPower ω p tₘ) t *
        (((-1 : ℂ) ^ ((q : ℂ) - ((i : ℂ) + (z : ℂ)) / 2) *
          iteratedDeriv i f t * starRingEnd ℂ (iteratedDeriv z f t)).re)) volume)
    {h : ℝ → ℂ} (hh : MemLp h 2 volume) (hh_unit : ∫ t : ℝ, ‖h t‖ ^ 2 = 1) :
    let g : ℝ → ℂ := fun s : ℝ ↦
      Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s
    let uStar : ℝ → ℂ := fun t : ℝ ↦ ((ω t * (t - tₘ) ^ p : ℝ) : ℂ) * g t
    let vStar : ℝ → ℂ := fun t : ℝ ↦ iteratedDeriv p g t
    let AStar : ℝ := shwAuxShift uStar vStar h
    (shwLowerBoundNorm (lagrangeHpwSeries ω p tₘ ξₘ f) AStar / 2) ^ (1 / (p : ℝ)) ≤
      2 * Real.pi *
        (weightedMoment2p ω p tₘ f) ^ (1 / (2 * (p : ℝ))) *
        (momentP (2 * p) ξₘ (𝓕 f)) ^ (1 / (2 * (p : ℝ))) := by
  have hwp_eq : (fun s : ℝ ↦ ω s * (s - tₘ) ^ p) = weightedPower ω p tₘ :=
    funext fun s ↦ by rw [weightedPower_def, mul_comm]
  have hmod_cd := contDiff_modulate_real (2 * Real.pi * ξₘ) hf
  have hu_mem : MemLp (fun t : ℝ ↦ ((ω t * (t - tₘ) ^ p : ℝ) : ℂ) *
      (Complex.exp (-((2 * Real.pi * ξₘ * t : ℝ) : ℂ) * Complex.I) * f t)) 2 volume := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ ((ω t * (t - tₘ) ^ p : ℝ) : ℂ) *
        (Complex.exp (-((2 * Real.pi * ξₘ * t : ℝ) : ℂ) * Complex.I) * f t)) volume :=
      ((Complex.ofRealCLM.continuous.comp
          (hω.continuous.mul ((continuous_id.sub continuous_const).pow p))).aestronglyMeasurable.mul
        hmod_cd.continuous.aestronglyMeasurable)
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    refine hwt_int.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    have hmod1 : ‖Complex.exp (-((2 * Real.pi * ξₘ * t : ℝ) : ℂ) * Complex.I)‖ = 1 := by
      rw [show (-((2 * Real.pi * ξₘ * t : ℝ) : ℂ)) * Complex.I =
        (((-(2 * Real.pi * ξₘ * t) : ℝ) : ℂ) * Complex.I) from by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, norm_mul, hmod1, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs, mul_pow, ← pow_mul, mul_comm p 2]
  have hv_mem := memLp_iteratedDeriv_modulate_real (2 * Real.pi * ξₘ) hf hf_memLp p le_rfl
  have h_rhs_int : ∀ l ≤ p / 2, Integrable (fun t : ℝ ↦
      iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ ω s * (s - tₘ) ^ p) t *
        ‖iteratedDeriv l (fun s : ℝ ↦
          Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t‖ ^ 2)
      volume :=
    fun _ hlp ↦ integrable_weighted_deriv_norm_sq_modulate hlp tₘ ξₘ hf hdiag hcross
  have hibp := weightedHpwFunctional_eq_two_mul_re_integral hp hω tₘ ξₘ hf hwt_int hf_memLp
    h_rhs_int (by simpa only [← hwp_eq] using h_ibp_int)
    (by simpa only [← hwp_eq] using h_bdry)
  exact fourier_shw_2p_aux hp ω tₘ ξₘ f hh hh_unit hu_mem hv_mem
    (lagrangeHpwSeries_eq_weightedHpwFunctional ω p tₘ ξₘ hf hdiag hcross) hibp
    (identity4_fourier_ppr p ξₘ hf hf_int hf_memLp)

/-- **Fourier $2p$-order Sharpened Heisenberg–Weyl (SHW) uncertainty principle (Schwartz-space
specialization)** (`\eqref{2}`). -/
theorem schwartz_fourier_shw_2p {p : ℕ} (hp : 1 ≤ p) {ω : ℝ → ℝ}
    (hω : Function.HasTemperateGrowth ω) (tₘ ξₘ : ℝ) (f : 𝓢(ℝ, ℂ))
    {h : ℝ → ℂ} (hh : MemLp h 2 volume) (hh_unit : ∫ t : ℝ, ‖h t‖ ^ 2 = 1) :
    let g : ℝ → ℂ := fun s : ℝ ↦
      Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s
    let uStar : ℝ → ℂ := fun t : ℝ ↦ ((ω t * (t - tₘ) ^ p : ℝ) : ℂ) * g t
    let vStar : ℝ → ℂ := fun t : ℝ ↦ iteratedDeriv p g t
    let AStar : ℝ := shwAuxShift uStar vStar h
    (shwLowerBoundNorm (lagrangeHpwSeries ω p tₘ ξₘ f) AStar / 2) ^ (1 / (p : ℝ)) ≤
      2 * Real.pi *
        (weightedMoment2p ω p tₘ f) ^ (1 / (2 * (p : ℝ))) *
        (momentP (2 * p) ξₘ (𝓕 (f : ℝ → ℂ))) ^ (1 / (2 * (p : ℝ))) := by
  have hmod_tg : Function.HasTemperateGrowth
      (fun s : ℝ ↦ Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I)) := by
    have hlin : ContDiff ℝ (⊤ : ℕ∞)
        (fun s : ℝ ↦ -((2 * Real.pi * ξₘ : ℂ) * (s : ℂ)) * Complex.I) :=
      ((contDiff_const.mul Complex.ofRealCLM.contDiff).neg).mul contDiff_const
    have hcd : ContDiff ℝ (⊤ : ℕ∞)
        (fun s : ℝ ↦ Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I)) := by
      rw [show (fun s : ℝ ↦ Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I)) =
          Complex.exp ∘ fun s : ℝ ↦ -((2 * Real.pi * ξₘ : ℂ) * (s : ℂ)) * Complex.I from
        funext fun s ↦ by dsimp only [Function.comp_def]; push_cast; ring]
      exact Complex.contDiff_exp.comp hlin
    refine ⟨hcd, fun m ↦ ⟨0, |2 * Real.pi * ξₘ| ^ m + 1, fun x ↦ ?_⟩⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      show (fun s : ℝ ↦ Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I)) =
        fun s : ℝ ↦ Complex.exp ((-((2 * Real.pi * ξₘ : ℝ) : ℂ) * Complex.I) * (s : ℂ)) from
        funext fun s ↦ congrArg Complex.exp (by push_cast; ring),
      iteratedDeriv_cexp_const_mul_fu, norm_mul, norm_pow, norm_mul, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      show -((2 * Real.pi * ξₘ : ℝ) : ℂ) * Complex.I * (x : ℂ) =
        (((-(2 * Real.pi * ξₘ * x) : ℝ) : ℂ) * Complex.I) from by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, pow_zero, mul_one]
    linarith
  let gSch : 𝓢(ℝ, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ
      (fun s : ℝ ↦ Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I)) f
  have hg_coe : (gSch : ℝ → ℂ) = fun s : ℝ ↦
      Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s := funext fun s ↦ by
    dsimp only [gSch]
    rw [SchwartzMap.smulLeftCLM_apply_apply hmod_tg, smul_eq_mul]
  have hu_tg : Function.HasTemperateGrowth (fun t : ℝ ↦ ω t * (t - tₘ) ^ p) :=
    hω.mul ((Function.HasTemperateGrowth.id'.sub (Function.HasTemperateGrowth.const tₘ)).pow p)
  let ψ₁ : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ ω t * (t - tₘ) ^ p) gSch
  let ψ₂ : 𝓢(ℝ, ℂ) := (SchwartzMap.derivCLM ℝ ℂ)^[p] gSch
  have hψ₁_coe : (ψ₁ : ℝ → ℂ) = fun t : ℝ ↦ ((ω t * (t - tₘ) ^ p : ℝ) : ℂ) *
      (Complex.exp (-((2 * Real.pi * ξₘ * t : ℝ) : ℂ) * Complex.I) * f t) := funext fun t ↦ by
    dsimp only [ψ₁]
    rw [SchwartzMap.smulLeftCLM_apply_apply hu_tg, hg_coe, Complex.real_smul]
  have hiter_deriv : ∀ (m : ℕ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ),
      ((SchwartzMap.derivCLM ℝ ℂ)^[m] φ) x = iteratedDeriv m (φ : ℝ → ℂ) x := by
    intro m
    induction m with
    | zero => intro φ x; rfl
    | succ m ih =>
      intro φ x
      rw [Function.iterate_succ_apply, ih (SchwartzMap.derivCLM ℝ ℂ φ) x, iteratedDeriv_succ']
      rfl
  have hψ₂_coe : (ψ₂ : ℝ → ℂ) = iteratedDeriv p (fun s : ℝ ↦
      Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) := funext fun t ↦ by
    dsimp only [ψ₂]
    rw [hiter_deriv, hg_coe]
  exact fourier_shw_2p_aux hp ω tₘ ξₘ f hh hh_unit
    (hψ₁_coe ▸ ψ₁.memLp 2 volume) (hψ₂_coe ▸ ψ₂.memLp 2 volume)
    (schwartz_lagrangeHpwSeries_eq_weightedHpwFunctional hω p tₘ ξₘ f)
    (schwartz_weightedHpwFunctional_eq_two_mul_re_integral hp hω tₘ ξₘ f)
    (schwartz_integral_sub_pow_mul_norm_fourier_sq p ξₘ f)

end FourierUncertaintyPrinciples

end Papers.arxiv_2507_00010

end
