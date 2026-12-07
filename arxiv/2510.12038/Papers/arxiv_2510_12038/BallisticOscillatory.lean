module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Fouque, Tomoyuki Ichiba, Ka Lok
   Lam, "Feynman Formula for Discrete-time Quantum Walks", arXiv:2510.12038 (v2),
   https://arxiv.org/abs/2510.12038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12038.BallisticFourier

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Oscillatory Integral Decay and Stationary-Phase Moment Limits

This file formalizes the stationary-phase decay of non-diagonal oscillatory Fourier integrals and
the general moment convergence for basis-started homogeneous rotation quantum walks at `z = 1`
(`cos θ ≠ 0`, `sin θ ≠ 0`), proving every step under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.12038».tendsto_integral_exp_mul_dispPhase_zero`: decay to `0` of
  `∫_{-π}^π exp(σ i n ω(k)) Φ(k) dk` (`σ ≠ 0`) via integration by parts away from the
  stationary points `k ∈ {0, ±π}`.
* `Papers.«arxiv-2510.12038».tendsto_moment_rotQuantumWalk`: exact `m`-th moment convergence of
  `∑_x (x / n)^m ψ_n^{ξ₁}(x, 1) conj(ψ_n^{ξ₂}(x, 1))` to the diagonal dispersion-derivative
  integral over `[-π, π]`.

## Source correspondence

Supports the stationary-phase / Appendix Fourier proof of Section 3.3.2 Lemma 3.6
(`Section3.tex`, lines 270–294) of `arXiv:2510.12038v2`.
-/

public section

open scoped NNReal ENNReal ComplexConjugate Matrix ContDiff
open MeasureTheory Filter Topology

namespace Papers.arxiv_2510_12038

/-! ### Iterated differentiation expansion of `e^{σ i n ph(k)} f(k)` -/

private noncomputable def phasePolyTerm (σ : ℝ) (ph' : ℝ → ℝ) :
    ℕ → ℕ → (ℝ → ℂ) → (ℝ → ℂ)
  | 0, r, f => if r = 0 then f else 0
  | m + 1, r, f =>
    (fun k ↦ ((σ * ph' k : ℝ) : ℂ) * phasePolyTerm σ ph' m r f k) +
      if r = 0 then 0 else fun k ↦ -Complex.I * deriv (phasePolyTerm σ ph' m (r - 1) f) k

private lemma contDiff_phasePolyTerm {σ : ℝ} {ph' : ℝ → ℝ} (hph' : ContDiff ℝ ∞ ph')
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (m r : ℕ) :
    ContDiff ℝ ∞ (phasePolyTerm σ ph' m r f) := by
  induction m generalizing r with
  | zero =>
    dsimp only [phasePolyTerm]
    split_ifs
    · exact hf
    · exact contDiff_const
  | succ m ih =>
    dsimp only [phasePolyTerm]
    have hmul : ContDiff ℝ ∞ (fun k ↦ ((σ * ph' k : ℝ) : ℂ) * phasePolyTerm σ ph' m r f k) :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hph')).mul (ih r)
    split_ifs with hr
    · simpa using hmul
    · exact hmul.add (contDiff_const.mul ((ih (r - 1)).deriv' (n := ∞)))

private lemma phasePolyTerm_zero (σ : ℝ) (ph' : ℝ → ℝ) (f : ℝ → ℂ) (m : ℕ) (k : ℝ) :
    phasePolyTerm σ ph' m 0 f k = ((σ * ph' k : ℝ) : ℂ) ^ m * f k := by
  induction m with
  | zero => simp [phasePolyTerm]
  | succ m ih =>
    simp only [phasePolyTerm, ↓reduceIte, Pi.add_apply, Pi.zero_apply, add_zero, ih, pow_succ]
    ring

private lemma phasePolyTerm_eq_zero_of_gt (σ : ℝ) (ph' : ℝ → ℝ) (f : ℝ → ℂ) (m r : ℕ)
    (h : m < r) (k : ℝ) : phasePolyTerm σ ph' m r f k = 0 := by
  induction m generalizing r k with
  | zero =>
    have hr : r ≠ 0 := by omega
    simp [phasePolyTerm, hr]
  | succ m ih =>
    have hr : r ≠ 0 := by omega
    have h1 : phasePolyTerm σ ph' m r f k = 0 := ih r (by omega) k
    have h2 : phasePolyTerm σ ph' m (r - 1) f = 0 := funext fun t ↦ ih (r - 1) (by omega) t
    simp [phasePolyTerm, hr, h1, h2]

private lemma scaledDeriv_exp_mul {ph ph' : ℝ → ℝ} (hph : ∀ k, HasDerivAt ph (ph' k) k)
    {g : ℝ → ℂ} (hg : Differentiable ℝ g) (σ : ℝ) {n : ℕ} (hn : 1 ≤ n) (k : ℝ) :
    scaledDeriv n (fun t ↦ Complex.exp ((σ : ℂ) * Complex.I * (n : ℂ) * (ph t : ℂ)) * g t) k =
      Complex.exp ((σ : ℂ) * Complex.I * (n : ℂ) * (ph k : ℂ)) *
        (((σ * ph' k : ℝ) : ℂ) * g k + (1 / (n : ℂ)) * (-Complex.I * deriv g k)) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hphc : HasDerivAt (fun t : ℝ ↦ (ph t : ℂ)) (ph' k : ℂ) k := (hph k).ofReal_comp
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp ((σ : ℂ) * Complex.I * (n : ℂ) * (ph t : ℂ)))
      (Complex.exp ((σ : ℂ) * Complex.I * (n : ℂ) * (ph k : ℂ)) *
        ((σ : ℂ) * Complex.I * (n : ℂ) * (ph' k : ℂ))) k :=
    (hphc.const_mul ((σ : ℂ) * Complex.I * (n : ℂ))).cexp
  have hprod := hexp.fun_mul (hg k).hasDerivAt
  rw [scaledDeriv_def, hprod.deriv]
  push_cast
  field_simp [hn_ne]
  rw [show -(Complex.I * (Complex.I * (n : ℂ) * (σ : ℂ) * (ph' k : ℂ) * g k + deriv g k)) =
      -(Complex.I ^ 2) * ((n : ℂ) * (σ : ℂ) * (ph' k : ℂ) * g k) - Complex.I * deriv g k by ring,
    Complex.I_sq]
  ring

private lemma scaledDeriv_iter_exp_mul {ph ph' : ℝ → ℝ} (hph : ∀ k, HasDerivAt ph (ph' k) k)
    (hph' : ContDiff ℝ ∞ ph') {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (σ : ℝ) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (scaledDeriv n)^[m] (fun k ↦ Complex.exp ((σ : ℂ) * Complex.I * (n : ℂ) * (ph k : ℂ)) * f k) =
      fun k ↦ Complex.exp ((σ : ℂ) * Complex.I * (n : ℂ) * (ph k : ℂ)) *
        ∑ r ∈ Finset.range (m + 1), (1 / (n : ℂ)) ^ r * phasePolyTerm σ ph' m r f k := by
  induction m with
  | zero =>
    ext k; simp [phasePolyTerm]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    ext k
    let G : ℝ → ℂ := fun t ↦
      ∑ r ∈ Finset.range (m + 1), (1 / (n : ℂ)) ^ r * phasePolyTerm σ ph' m r f t
    have hdiff_r : ∀ r : ℕ, Differentiable ℝ (phasePolyTerm σ ph' m r f) :=
      fun r ↦ (contDiff_phasePolyTerm hph' hf m r).differentiable (by simp)
    have hG_diff : Differentiable ℝ G :=
      Differentiable.fun_sum fun r _ ↦ (hdiff_r r).const_mul _
    rw [scaledDeriv_exp_mul hph hG_diff σ hn k]
    congr 1
    have hderiv_G : deriv G k =
        ∑ r ∈ Finset.range (m + 1), (1 / (n : ℂ)) ^ r * deriv (phasePolyTerm σ ph' m r f) k := by
      have hhas : ∀ r ∈ Finset.range (m + 1),
          HasDerivAt (fun t ↦ (1 / (n : ℂ)) ^ r * phasePolyTerm σ ph' m r f t)
            ((1 / (n : ℂ)) ^ r * deriv (phasePolyTerm σ ph' m r f) k) k :=
        fun r _ ↦ (hdiff_r r k).hasDerivAt.const_mul _
      exact (HasDerivAt.fun_sum hhas).deriv
    rw [hderiv_G]
    dsimp only [G]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have hpart1 :
        ∑ r ∈ Finset.range (m + 2),
          (1 / (n : ℂ)) ^ r * (((σ * ph' k : ℝ) : ℂ) * phasePolyTerm σ ph' m r f k) =
        ∑ r ∈ Finset.range (m + 1),
          ((σ * ph' k : ℝ) : ℂ) * ((1 / (n : ℂ)) ^ r * phasePolyTerm σ ph' m r f k) := by
      rw [Finset.sum_range_succ, phasePolyTerm_eq_zero_of_gt σ ph' f m (m + 1) (by omega) k,
        mul_zero, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    have hpart2 :
        ∑ r ∈ Finset.range (m + 2),
          (1 / (n : ℂ)) ^ r *
            (if r = 0 then (0 : ℂ) else -Complex.I * deriv (phasePolyTerm σ ph' m (r - 1) f) k) =
        ∑ r ∈ Finset.range (m + 1),
          (1 / (n : ℂ)) *
            (-Complex.I * ((1 / (n : ℂ)) ^ r * deriv (phasePolyTerm σ ph' m r f) k)) := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, mul_zero, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [pow_succ]; ring
    simp only [phasePolyTerm, Pi.add_apply, apply_ite (fun h : ℝ → ℂ ↦ h k), Pi.zero_apply,
      mul_add, Finset.sum_add_distrib]
    rw [hpart1, hpart2]

private lemma scaledDeriv_iter_add {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (n m : ℕ) :
    (scaledDeriv n)^[m] (fun k ↦ f k + g k) =
      fun k ↦ (scaledDeriv n)^[m] f k + (scaledDeriv n)^[m] g k := by
  have hcd : ∀ (h : ℝ → ℂ), ContDiff ℝ ∞ h → ∀ j, ContDiff ℝ ∞ ((scaledDeriv n)^[j] h) := by
    intro h hh j
    induction j with
    | zero => exact hh
    | succ j ihj =>
      rw [Function.iterate_succ_apply']
      have hfn : scaledDeriv n ((scaledDeriv n)^[j] h) =
          fun k ↦ -(Complex.I / (n : ℂ)) * deriv ((scaledDeriv n)^[j] h) k :=
        funext (scaledDeriv_def n _)
      rw [hfn]
      exact contDiff_const.mul (ihj.deriv' (n := ∞))
  induction m with
  | zero => ext k; rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    ext k
    rw [scaledDeriv_def, scaledDeriv_def, scaledDeriv_def]
    have h1 := ((hcd f hf m).differentiable (by simp)) k
    have h2 := ((hcd g hg m).differentiable (by simp)) k
    rw [deriv_fun_add h1 h2, mul_add]

/-! ### Oscillatory integral decay via 1D integration by parts -/

private lemma tendsto_integral_exp_mul_dispPhase_on_Icc {θ : ℝ} (hsin : Real.sin θ ≠ 0)
    {σ : ℝ} (hσ : σ ≠ 0) {a b : ℝ} (hab : a ≤ b)
    (hderiv_ne : ∀ k ∈ Set.Icc a b, dispDeriv θ k ≠ 0)
    {Φ : ℝ → ℂ} (hΦ : ContDiff ℝ ∞ Φ) :
    Tendsto (fun n : ℕ ↦
      ∫ k in a..b, Complex.exp ((σ : ℂ) * Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) * Φ k)
      atTop (𝓝 0) := by
  let ψ : ℝ → ℂ := fun k ↦ Φ k / ((σ : ℂ) * Complex.I * (dispDeriv θ k : ℂ))
  have hden_ne : ∀ k ∈ Set.Icc a b, ((σ : ℂ) * Complex.I * (dispDeriv θ k : ℂ)) ≠ 0 :=
    fun k hk ↦ mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hσ) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (hderiv_ne k hk))
  have hden_cd : ContDiff ℝ ∞ (fun k : ℝ ↦ ((σ : ℂ) * Complex.I * (dispDeriv θ k : ℂ))) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_dispDeriv hsin))
  have hψ_diff : ∀ k ∈ Set.Icc a b, HasDerivAt ψ (deriv ψ k) k := fun k hk ↦ by
    have h1 := (hΦ.differentiable (by simp) k).hasDerivAt
    have h2 := (hden_cd.differentiable (by simp) k).hasDerivAt
    exact (h1.div h2 (hden_ne k hk)).differentiableAt.hasDerivAt
  have hψ'_cont : ContinuousOn (deriv ψ) (Set.Icc a b) := by
    have heq : Set.EqOn (deriv ψ)
        (fun k ↦ (deriv Φ k * ((σ : ℂ) * Complex.I * (dispDeriv θ k : ℂ)) -
            Φ k * deriv (fun t ↦ ((σ : ℂ) * Complex.I * (dispDeriv θ t : ℂ))) k) /
          ((σ : ℂ) * Complex.I * (dispDeriv θ k : ℂ)) ^ 2) (Set.Icc a b) := fun k hk ↦ by
      have h1 := (hΦ.differentiable (by simp) k).hasDerivAt
      have h2 := (hden_cd.differentiable (by simp) k).hasDerivAt
      exact (h1.div h2 (hden_ne k hk)).deriv
    refine ContinuousOn.congr ?_ heq
    have hcont1 : Continuous (deriv Φ) := (hΦ.deriv' (n := ∞)).continuous
    have hcont2 : Continuous (deriv (fun t ↦ ((σ : ℂ) * Complex.I * (dispDeriv θ t : ℂ)))) :=
      (hden_cd.deriv' (n := ∞)).continuous
    exact (((hcont1.mul hden_cd.continuous).sub (hΦ.continuous.mul hcont2)).continuousOn).div
      ((hden_cd.continuous.pow 2).continuousOn) (fun k hk ↦ pow_ne_zero 2 (hden_ne k hk))
  have hψ'_int : IntervalIntegrable (deriv ψ) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hψ'_cont.integrableOn_Icc
  let K : ℝ := ‖ψ b‖ + ‖ψ a‖ + ∫ k in a..b, ‖deriv ψ k‖
  have hbound : ∀ n : ℕ, 1 ≤ n →
      ‖∫ k in a..b, Complex.exp ((σ : ℂ) * Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) * Φ k‖ ≤
        K / (n : ℝ) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let u : ℝ → ℂ := fun k ↦ Complex.exp ((σ : ℂ) * Complex.I * (n : ℂ) * (dispPhase θ k : ℂ))
    let u' : ℝ → ℂ := fun k ↦
      u k * ((σ : ℂ) * Complex.I * (n : ℂ) * (dispDeriv θ k : ℂ))
    have hu : ∀ k ∈ Set.uIcc a b, HasDerivAt u (u' k) k := fun k _ ↦ by
      have hphc : HasDerivAt (fun t : ℝ ↦ (dispPhase θ t : ℂ)) (dispDeriv θ k : ℂ) k :=
        (hasDerivAt_dispPhase hsin k).ofReal_comp
      exact (hphc.const_mul ((σ : ℂ) * Complex.I * (n : ℂ))).cexp
    have hv : ∀ k ∈ Set.uIcc a b, HasDerivAt ψ (deriv ψ k) k := fun k hk ↦ by
      rw [Set.uIcc_of_le hab] at hk; exact hψ_diff k hk
    have hu'_cont : Continuous u' := by
      have hdisp_eq : dispPhase θ = fun k ↦ Real.arccos (Real.cos k * Real.cos θ) :=
        funext (dispPhase_def θ)
      have hdisp_cont : Continuous (dispPhase θ) := by rw [hdisp_eq]; fun_prop
      have hu_cont : Continuous u :=
        Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp hdisp_cont))
      exact hu_cont.mul (continuous_const.mul
        (Complex.continuous_ofReal.comp (contDiff_dispDeriv hsin).continuous))
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      (hu'_cont.intervalIntegrable a b) hψ'_int
    have heq_integrand :
        ∫ k in a..b, u k * Φ k = (1 / (n : ℂ)) * ∫ k in a..b, u' k * ψ k := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun k hk ↦ ?_
      rw [Set.uIcc_of_le hab] at hk
      dsimp only [u', ψ]
      have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
      have hdc : (dispDeriv θ k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hderiv_ne k hk)
      field_simp [hn_ne, hσc, Complex.I_ne_zero, hdc]
    have hibp' :
        ∫ k in a..b, u' k * ψ k = u b * ψ b - u a * ψ a - ∫ k in a..b, u k * deriv ψ k := by
      linear_combination hibp
    rw [heq_integrand, hibp', norm_mul, one_div, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    have hu_norm : ∀ k : ℝ, ‖u k‖ = 1 := fun k ↦ by
      dsimp only [u]
      rw [show (σ : ℂ) * Complex.I * (n : ℂ) * (dispPhase θ k : ℂ) =
          (((σ * (n : ℝ) * dispPhase θ k : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have htri : ‖u b * ψ b - u a * ψ a - ∫ k in a..b, u k * deriv ψ k‖ ≤
        ‖u b * ψ b‖ + ‖u a * ψ a‖ + ‖∫ k in a..b, u k * deriv ψ k‖ := by
      calc
        ‖u b * ψ b - u a * ψ a - ∫ k in a..b, u k * deriv ψ k‖
          ≤ ‖u b * ψ b - u a * ψ a‖ + ‖∫ k in a..b, u k * deriv ψ k‖ := norm_sub_le _ _
        _ ≤ (‖u b * ψ b‖ + ‖u a * ψ a‖) + ‖∫ k in a..b, u k * deriv ψ k‖ := by
            gcongr; exact norm_sub_le _ _
    have hint_le : ‖∫ k in a..b, u k * deriv ψ k‖ ≤ ∫ k in a..b, ‖deriv ψ k‖ := by
      have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hab
        (f := fun k ↦ u k * deriv ψ k)
      refine h1.trans_eq (intervalIntegral.integral_congr fun k _ ↦ ?_)
      rw [norm_mul, hu_norm k, one_mul]
    calc
      ‖u b * ψ b - u a * ψ a - ∫ k in a..b, u k * deriv ψ k‖
        ≤ ‖u b * ψ b‖ + ‖u a * ψ a‖ + ‖∫ k in a..b, u k * deriv ψ k‖ := htri
      _ = ‖ψ b‖ + ‖ψ a‖ + ‖∫ k in a..b, u k * deriv ψ k‖ := by
          rw [norm_mul, norm_mul, hu_norm b, hu_norm a, one_mul, one_mul]
      _ ≤ ‖ψ b‖ + ‖ψ a‖ + ∫ k in a..b, ‖deriv ψ k‖ := by linarith
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have hK : Tendsto (fun n : ℕ ↦ K / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hK) ε hε
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  rw [dist_zero_right]
  have hKn := hN n (le_trans (le_max_left N 1) hn)
  rw [Real.dist_eq, sub_zero] at hKn
  exact (hbound n (le_trans (le_max_right N 1) hn)).trans_lt (lt_of_le_of_lt (le_abs_self _) hKn)

/-- Oscillatory integral decay `∫_{-π}^π exp(σ i n ω(k)) Φ(k) dk → 0` for `σ ≠ 0` and smooth
amplitudes `Φ : ℝ → ℂ` when `cos θ ≠ 0` and `sin θ ≠ 0`. -/
theorem tendsto_integral_exp_mul_dispPhase_zero {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin θ ≠ 0) {σ : ℝ} (hσ : σ ≠ 0) {Φ : ℝ → ℂ} (hΦ : ContDiff ℝ ∞ Φ) :
    Tendsto (fun n : ℕ ↦
      ∫ k in (-Real.pi)..Real.pi,
        Complex.exp ((σ : ℂ) * Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) * Φ k)
      atTop (𝓝 0) := by
  obtain ⟨M0, hM0⟩ := (isCompact_Icc : IsCompact (Set.Icc (-Real.pi) Real.pi))
    |>.exists_bound_of_continuousOn hΦ.continuous.continuousOn
  set M : ℝ := max M0 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hΦ_le : ∀ k ∈ Set.Icc (-Real.pi) Real.pi, ‖Φ k‖ ≤ M :=
    fun k hk ↦ (hM0 k hk).trans (le_max_left _ _)
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  set δ : ℝ := min (Real.pi / 4) (ε / (16 * M))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_pi4 : δ ≤ Real.pi / 4 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / (16 * M) := min_le_right _ _
  have h_pos_ne : ∀ k ∈ Set.Icc δ (Real.pi - δ), dispDeriv θ k ≠ 0 := fun k hk ↦ by
    rw [dispDeriv_def]
    refine div_ne_zero (mul_ne_zero ?_ hcos) (dispDen_pos hsin k).ne'
    exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hδ_pos hk.1)
      (lt_of_le_of_lt hk.2 (by linarith))).ne'
  have h_neg_ne : ∀ k ∈ Set.Icc (-Real.pi + δ) (-δ), dispDeriv θ k ≠ 0 := fun k hk ↦ by
    rw [dispDeriv_def]
    refine div_ne_zero (mul_ne_zero ?_ hcos) (dispDen_pos hsin k).ne'
    have hsin_pos : 0 < Real.sin (-k) := Real.sin_pos_of_pos_of_lt_pi
      (by linarith [hk.2]) (by linarith [hk.1])
    rw [Real.sin_neg] at hsin_pos
    linarith
  have hT1 := tendsto_integral_exp_mul_dispPhase_on_Icc hsin hσ (a := δ) (b := Real.pi - δ)
    (by linarith [Real.pi_pos]) h_pos_ne hΦ
  have hT2 := tendsto_integral_exp_mul_dispPhase_on_Icc hsin hσ (a := -Real.pi + δ) (b := -δ)
    (by linarith [Real.pi_pos]) h_neg_ne hΦ
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hT1) (ε / 4) (by positivity)
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp hT2) (ε / 4) (by positivity)
  refine ⟨max N1 N2, fun n hn ↦ ?_⟩
  rw [dist_zero_right]
  let f : ℝ → ℂ := fun k ↦
    Complex.exp ((σ : ℂ) * Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) * Φ k
  have hf_cont : Continuous f := by
    have hdisp_eq : dispPhase θ = fun k ↦ Real.arccos (Real.cos k * Real.cos θ) :=
      funext (dispPhase_def θ)
    have hdisp_cont : Continuous (dispPhase θ) := by rw [hdisp_eq]; fun_prop
    exact (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp hdisp_cont))).mul hΦ.continuous
  have hf_norm : ∀ k ∈ Set.Icc (-Real.pi) Real.pi, ‖f k‖ ≤ M := fun k hk ↦ by
    dsimp only [f]
    rw [norm_mul, show (σ : ℂ) * Complex.I * (n : ℂ) * (dispPhase θ k : ℂ) =
        (((σ * (n : ℝ) * dispPhase θ k : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hΦ_le k hk
  have hshort : ∀ (u v : ℝ), -Real.pi ≤ u → u ≤ v → v ≤ Real.pi →
      ‖∫ k in u..v, f k‖ ≤ M * (v - u) := fun u v hu huv hv ↦ by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v) (C := M)
      (f := f) fun k hk ↦ by
        rw [Set.uIoc_of_le huv] at hk
        exact hf_norm k ⟨hu.trans hk.1.le, hk.2.trans hv⟩
    simpa [abs_of_nonneg (sub_nonneg.mpr huv), mul_comm] using h1
  have hsplit : ∫ k in (-Real.pi)..Real.pi, f k =
      ((∫ k in (-Real.pi)..(-Real.pi + δ), f k) + (∫ k in (-Real.pi + δ)..(-δ), f k)) +
        ((∫ k in (-δ)..δ, f k) + (∫ k in δ..(Real.pi - δ), f k) +
          (∫ k in (Real.pi - δ)..Real.pi, f k)) := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (-Real.pi) (-Real.pi + δ))
      (hf_cont.intervalIntegrable (μ := volume) (-Real.pi + δ) (-δ))).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (-δ) δ)
      (hf_cont.intervalIntegrable (μ := volume) δ (Real.pi - δ))).symm
    have h3 := (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (-δ) (Real.pi - δ))
      (hf_cont.intervalIntegrable (μ := volume) (Real.pi - δ) Real.pi)).symm
    have h4 := (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (-Real.pi) (-δ))
      (hf_cont.intervalIntegrable (μ := volume) (-δ) Real.pi)).symm
    rw [h4, h1, h3, h2]
  rw [hsplit]
  have hb1 : ‖∫ k in (-Real.pi)..(-Real.pi + δ), f k‖ ≤ M * δ := by
    simpa using hshort (-Real.pi) (-Real.pi + δ) le_rfl (by linarith) (by linarith [Real.pi_pos])
  have hb2 : ‖∫ k in (-δ)..δ, f k‖ ≤ M * (2 * δ) := by
    simpa [two_mul, sub_neg_eq_add] using hshort (-δ) δ (by linarith [Real.pi_pos]) (by linarith)
      (by linarith [Real.pi_pos])
  have hb3 : ‖∫ k in (Real.pi - δ)..Real.pi, f k‖ ≤ M * δ := by
    simpa using hshort (Real.pi - δ) Real.pi (by linarith [Real.pi_pos]) (by linarith) le_rfl
  have hm1 : ‖∫ k in δ..(Real.pi - δ), f k‖ < ε / 4 := by
    simpa [dist_zero_right] using hN1 n (le_trans (le_max_left _ _) hn)
  have hm2 : ‖∫ k in (-Real.pi + δ)..(-δ), f k‖ < ε / 4 := by
    simpa [dist_zero_right] using hN2 n (le_trans (le_max_right _ _) hn)
  have h4Md : 4 * M * δ ≤ ε / 4 := by
    calc
      4 * M * δ ≤ 4 * M * (ε / (16 * M)) := by gcongr
      _ = ε / 4 := by field_simp [hM_pos.ne']; ring
  calc
    ‖((∫ k in (-Real.pi)..(-Real.pi + δ), f k) + (∫ k in (-Real.pi + δ)..(-δ), f k)) +
        ((∫ k in (-δ)..δ, f k) + (∫ k in δ..(Real.pi - δ), f k) +
          (∫ k in (Real.pi - δ)..Real.pi, f k))‖
      ≤ (‖∫ k in (-Real.pi)..(-Real.pi + δ), f k‖ + ‖∫ k in (-Real.pi + δ)..(-δ), f k‖) +
          ((‖∫ k in (-δ)..δ, f k‖ + ‖∫ k in δ..(Real.pi - δ), f k‖) +
            ‖∫ k in (Real.pi - δ)..Real.pi, f k‖) := by
        refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) ?_)
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < M * δ + ε / 4 + (M * (2 * δ) + ε / 4 + M * δ) := by linarith
    _ = 4 * M * δ + ε / 2 := by ring
    _ ≤ ε / 4 + ε / 2 := by linarith
    _ < ε := by linarith

/-! ### General moment convergence for `(0, ξ₁), (0, ξ₂)` walk amplitudes -/

/-- General moment convergence for the `(0, ξ₁), (0, ξ₂)` Fourier walk entries at `z = 1`. -/
theorem tendsto_moment_rotQuantumWalk {θ : ℝ} (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0)
    (ξ₁ ξ₂ : ℤˣ) (m : ℕ) :
    Tendsto (fun n : ℕ ↦
      ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (((x : ℝ) / (n : ℝ)) ^ m : ℂ) *
          (rotQuantumWalk θ (basisVec 0 ξ₁) n (x, 1) *
            conj (rotQuantumWalk θ (basisVec 0 ξ₂) n (x, 1))))
      atTop
      (𝓝 ((1 / (2 * (Real.pi : ℂ))) *
        ∫ k in (-Real.pi)..Real.pi,
          (((dispDeriv θ k : ℂ) ^ m) *
              (walkProj θ 1 k 0 (fin2OfUnitsInt ξ₁) *
                conj (walkProj θ 1 k 0 (fin2OfUnitsInt ξ₂))) +
            ((-dispDeriv θ k : ℂ) ^ m) *
              (walkProj θ (-1) k 0 (fin2OfUnitsInt ξ₁) *
                conj (walkProj θ (-1) k 0 (fin2OfUnitsInt ξ₂)))))) := by
  let i₁ : Fin 2 := fin2OfUnitsInt ξ₁
  let i₂ : Fin 2 := fin2OfUnitsInt ξ₂
  let A₁ : ℝ → ℂ := fun k ↦ walkProj θ 1 k 0 i₁
  let B₁ : ℝ → ℂ := fun k ↦ walkProj θ (-1) k 0 i₁
  let A₂ : ℝ → ℂ := fun k ↦ walkProj θ 1 k 0 i₂
  let B₂ : ℝ → ℂ := fun k ↦ walkProj θ (-1) k 0 i₂
  have hA₁ : ContDiff ℝ ∞ A₁ := contDiff_walkProj_entry hsin 1 i₁
  have hB₁ : ContDiff ℝ ∞ B₁ := contDiff_walkProj_entry hsin (-1) i₁
  have hA₂ : ContDiff ℝ ∞ A₂ := contDiff_walkProj_entry hsin 1 i₂
  have hB₂ : ContDiff ℝ ∞ B₂ := contDiff_walkProj_entry hsin (-1) i₂
  have hph' : ContDiff ℝ ∞ (dispDeriv θ) := contDiff_dispDeriv hsin
  have hph_cd : ContDiff ℝ ∞ (dispPhase θ) := by
    have hdisp_eq : dispPhase θ = fun k ↦ Real.arccos (Real.cos k * Real.cos θ) :=
      funext (dispPhase_def θ)
    rw [hdisp_eq]
    refine contDiff_iff_contDiffAt.mpr fun k ↦ ?_
    have h1 : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.cos t * Real.cos θ) :=
      Real.contDiff_cos.mul contDiff_const
    have hlt := abs_cos_mul_cos_lt_one hsin k
    have harc : ContDiffAt ℝ ∞ Real.arccos (Real.cos k * Real.cos θ) :=
      Real.contDiffAt_arccos (by linarith [(abs_lt.mp hlt).1]) (by linarith [(abs_lt.mp hlt).2])
    have hcomp : ContDiffAt ℝ ∞ (Real.arccos ∘ fun t : ℝ ↦ Real.cos t * Real.cos θ) k :=
      harc.comp k h1.contDiffAt
    exact hcomp
  have hexp_cd : ∀ (σ : ℝ) (n : ℕ),
      ContDiff ℝ ∞
        (fun k : ℝ ↦ Complex.exp ((σ : ℂ) * Complex.I * (n : ℂ) * (dispPhase θ k : ℂ))) :=
    fun σ n ↦ Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hph_cd))
  let remP : ℕ → ℝ → ℂ := fun n k ↦
    ∑ r ∈ Finset.Ico 1 (m + 1), (1 / (n : ℂ)) ^ r * phasePolyTerm 1 (dispDeriv θ) m r A₁ k
  let remM : ℕ → ℝ → ℂ := fun n k ↦
    ∑ r ∈ Finset.Ico 1 (m + 1), (1 / (n : ℂ)) ^ r * phasePolyTerm (-1) (dispDeriv θ) m r B₁ k
  have hrem_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ k ∈ Set.Icc (-Real.pi) Real.pi,
      ‖remP n k‖ + ‖remM n k‖ ≤ C / (n : ℝ) := by
    have hP_r : ∀ r : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ k ∈ Set.Icc (-Real.pi) Real.pi,
        ‖phasePolyTerm 1 (dispDeriv θ) m r A₁ k‖ ≤ c := fun r ↦ by
      obtain ⟨c, hc⟩ := (isCompact_Icc : IsCompact (Set.Icc (-Real.pi) Real.pi))
        |>.exists_bound_of_continuousOn
          (contDiff_phasePolyTerm hph' hA₁ m r).continuous.continuousOn
      exact ⟨max c 0, le_max_right _ _, fun k hk ↦ (hc k hk).trans (le_max_left _ _)⟩
    have hM_r : ∀ r : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ k ∈ Set.Icc (-Real.pi) Real.pi,
        ‖phasePolyTerm (-1) (dispDeriv θ) m r B₁ k‖ ≤ c := fun r ↦ by
      obtain ⟨c, hc⟩ := (isCompact_Icc : IsCompact (Set.Icc (-Real.pi) Real.pi))
        |>.exists_bound_of_continuousOn
          (contDiff_phasePolyTerm hph' hB₁ m r).continuous.continuousOn
      exact ⟨max c 0, le_max_right _ _, fun k hk ↦ (hc k hk).trans (le_max_left _ _)⟩
    choose cP hcP0 hcP using hP_r
    choose cM hcM0 hcM using hM_r
    refine ⟨∑ r ∈ Finset.Ico 1 (m + 1), (cP r + cM r),
      Finset.sum_nonneg fun r _ ↦ add_nonneg (hcP0 r) (hcM0 r), fun n hn k hk ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hinv_pow : ∀ r ∈ Finset.Ico 1 (m + 1), ‖(1 / (n : ℂ)) ^ r‖ ≤ 1 / (n : ℝ) := fun r hr ↦ by
      rw [norm_pow, one_div, norm_inv, Complex.norm_natCast, one_div]
      have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
      have hle1 : ((n : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
      calc
        ((n : ℝ)⁻¹) ^ r ≤ ((n : ℝ)⁻¹) ^ 1 := pow_le_pow_of_le_one (by positivity) hle1 hr1
        _ = (n : ℝ)⁻¹ := pow_one _
    have hbP : ‖remP n k‖ ≤ (∑ r ∈ Finset.Ico 1 (m + 1), cP r) / (n : ℝ) := by
      rw [Finset.sum_div]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
      rw [norm_mul]
      calc
        ‖(1 / (n : ℂ)) ^ r‖ * ‖phasePolyTerm 1 (dispDeriv θ) m r A₁ k‖
          ≤ (1 / (n : ℝ)) * cP r :=
            mul_le_mul (hinv_pow r hr) (hcP r k hk) (norm_nonneg _) (by positivity)
        _ = cP r / (n : ℝ) := by ring
    have hbM : ‖remM n k‖ ≤ (∑ r ∈ Finset.Ico 1 (m + 1), cM r) / (n : ℝ) := by
      rw [Finset.sum_div]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
      rw [norm_mul]
      calc
        ‖(1 / (n : ℂ)) ^ r‖ * ‖phasePolyTerm (-1) (dispDeriv θ) m r B₁ k‖
          ≤ (1 / (n : ℝ)) * cM r :=
            mul_le_mul (hinv_pow r hr) (hcM r k hk) (norm_nonneg _) (by positivity)
        _ = cM r / (n : ℝ) := by ring
    rw [Finset.sum_add_distrib, add_div]
    exact add_le_add hbP hbM
  obtain ⟨Crem, hCrem0, hCrem⟩ := hrem_bound
  obtain ⟨M₂0, hM₂0⟩ := (isCompact_Icc : IsCompact (Set.Icc (-Real.pi) Real.pi))
    |>.exists_bound_of_continuousOn
      ((hA₂.continuous.norm.add hB₂.continuous.norm)).continuousOn
  set M₂ : ℝ := max M₂0 0
  have hM₂ : ∀ k ∈ Set.Icc (-Real.pi) Real.pi, ‖A₂ k‖ + ‖B₂ k‖ ≤ M₂ := fun k hk ↦ by
    have h := hM₂0 k hk
    dsimp only [Pi.add_apply] at h
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at h
    exact h.trans (le_max_left _ _)
  let lead : ℂ :=
    ∫ k in (-Real.pi)..Real.pi,
      (((dispDeriv θ k : ℂ) ^ m) * (A₁ k * conj (A₂ k)) +
        ((-dispDeriv θ k : ℂ) ^ m) * (B₁ k * conj (B₂ k)))
  let osc1 : ℕ → ℂ := fun n ↦
    ∫ k in (-Real.pi)..Real.pi,
      Complex.exp ((2 : ℂ) * Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) *
        (((dispDeriv θ k : ℂ) ^ m) * (A₁ k * conj (B₂ k)))
  let osc2 : ℕ → ℂ := fun n ↦
    ∫ k in (-Real.pi)..Real.pi,
      Complex.exp (((-2 : ℝ) : ℂ) * Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) *
        (((-dispDeriv θ k : ℂ) ^ m) * (B₁ k * conj (A₂ k)))
  let errInt : ℕ → ℂ := fun n ↦
    ∫ k in (-Real.pi)..Real.pi,
      (Complex.exp (Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) * remP n k +
        Complex.exp (-Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) * remM n k) *
      conj (((walkFourierMat θ k) ^ n) 0 i₂)
  have hconj_cd : ∀ {g : ℝ → ℂ}, ContDiff ℝ ∞ g → ContDiff ℝ ∞ (fun k ↦ conj (g k)) :=
    fun {g} hg ↦ Complex.conjCLE.contDiff.comp hg
  have hosc1 : Tendsto osc1 atTop (𝓝 0) :=
    tendsto_integral_exp_mul_dispPhase_zero hcos hsin (σ := 2) (by norm_num)
      (((Complex.ofRealCLM.contDiff.comp hph').pow m).mul (hA₁.mul (hconj_cd hB₂)))
  have hosc2 : Tendsto osc2 atTop (𝓝 0) :=
    tendsto_integral_exp_mul_dispPhase_zero hcos hsin (σ := -2) (by norm_num)
      ((((Complex.ofRealCLM.contDiff.comp hph').neg).pow m).mul (hB₁.mul (hconj_cd hA₂)))
  have herr : Tendsto errInt atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    have hK : Tendsto (fun n : ℕ ↦ (2 * Real.pi * M₂ * Crem) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hK) ε hε
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    rw [dist_zero_right]
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hle : ‖errInt n‖ ≤ (2 * Real.pi * M₂ * Crem) / (n : ℝ) := by
      have h1 : ‖errInt n‖ ≤ ((Crem / (n : ℝ)) * M₂) * |Real.pi - -Real.pi| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun k hk ↦ ?_
        rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hk
        have hk' : k ∈ Set.Icc (-Real.pi) Real.pi := ⟨hk.1.le, hk.2⟩
        rw [norm_mul, Complex.norm_conj]
        have hnorm_e1 : ‖Complex.exp (Complex.I * (n : ℂ) * (dispPhase θ k : ℂ))‖ = 1 := by
          rw [show Complex.I * (n : ℂ) * (dispPhase θ k : ℂ) =
              ((((n : ℝ) * dispPhase θ k : ℝ) : ℂ) * Complex.I) by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        have hnorm_e2 : ‖Complex.exp (-Complex.I * (n : ℂ) * (dispPhase θ k : ℂ))‖ = 1 := by
          rw [show -Complex.I * (n : ℂ) * (dispPhase θ k : ℂ) =
              (((-(n : ℝ) * dispPhase θ k : ℝ) : ℂ) * Complex.I) by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        have hleft : ‖Complex.exp (Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) * remP n k +
            Complex.exp (-Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) * remM n k‖ ≤
            Crem / (n : ℝ) := by
          calc
            _ ≤ ‖Complex.exp (Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) * remP n k‖ +
                  ‖Complex.exp (-Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) * remM n k‖ :=
                norm_add_le _ _
            _ = ‖remP n k‖ + ‖remM n k‖ := by
                rw [norm_mul, norm_mul, hnorm_e1, hnorm_e2, one_mul, one_mul]
            _ ≤ Crem / (n : ℝ) := hCrem n hn1 k hk'
        have hright : ‖((walkFourierMat θ k) ^ n) 0 i₂‖ ≤ M₂ := by
          rw [walkFourierMat_pow_eq_spectral hsin k n]
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          calc
            _ ≤ ‖Complex.exp (Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) * A₂ k‖ +
                  ‖Complex.exp (-Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) * B₂ k‖ :=
                norm_add_le _ _
            _ = ‖A₂ k‖ + ‖B₂ k‖ := by
                rw [norm_mul, norm_mul, hnorm_e1, hnorm_e2, one_mul, one_mul]
            _ ≤ M₂ := hM₂ k hk'
        exact mul_le_mul hleft hright (norm_nonneg _) (by positivity)
      have hlen : |Real.pi - -Real.pi| = 2 * Real.pi := by
        rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [hlen] at h1
      calc
        ‖errInt n‖ ≤ (Crem / (n : ℝ)) * M₂ * (2 * Real.pi) := h1
        _ = (2 * Real.pi * M₂ * Crem) / (n : ℝ) := by ring
    have hKn := hN n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq, sub_zero] at hKn
    exact hle.trans_lt (lt_of_le_of_lt (le_abs_self _) hKn)
  have hev : ∀ᶠ n : ℕ in atTop,
      (∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (((x : ℝ) / (n : ℝ)) ^ m : ℂ) *
          (rotQuantumWalk θ (basisVec 0 ξ₁) n (x, 1) *
            conj (rotQuantumWalk θ (basisVec 0 ξ₂) n (x, 1)))) =
      (1 / (2 * (Real.pi : ℂ))) * (lead + osc1 n + osc2 n + errInt n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [sum_moment_rotQuantumWalk_eq_integral θ ξ₁ ξ₂ hn m]
    congr 1
    have hfn : (fun t : ℝ ↦ ((walkFourierMat θ t) ^ n) 0 i₁) =
        fun t ↦ Complex.exp (((1 : ℝ) : ℂ) * Complex.I * (n : ℂ) * (dispPhase θ t : ℂ)) * A₁ t +
          Complex.exp (((-1 : ℝ) : ℂ) * Complex.I * (n : ℂ) * (dispPhase θ t : ℂ)) * B₁ t := by
      ext t
      rw [walkFourierMat_pow_eq_spectral hsin t n]
      simp [A₁, B₁]
    have hiter :
        (scaledDeriv n)^[m] (fun t ↦ ((walkFourierMat θ t) ^ n) 0 i₁) =
        fun k ↦
          (Complex.exp (Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) *
              ((dispDeriv θ k : ℂ) ^ m * A₁ k) +
            Complex.exp (-Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) *
              ((-dispDeriv θ k : ℂ) ^ m * B₁ k)) +
          (Complex.exp (Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) * remP n k +
            Complex.exp (-Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) * remM n k) := by
      rw [hfn, scaledDeriv_iter_add ((hexp_cd 1 n).mul hA₁) ((hexp_cd (-1) n).mul hB₁),
        scaledDeriv_iter_exp_mul (hasDerivAt_dispPhase hsin) hph' hA₁ 1 hn m,
        scaledDeriv_iter_exp_mul (hasDerivAt_dispPhase hsin) hph' hB₁ (-1) hn m]
      ext k
      have hsplit_sum : ∀ g : ℕ → ℂ,
          ∑ r ∈ Finset.range (m + 1), g r = g 0 + ∑ r ∈ Finset.Ico 1 (m + 1), g r := fun g ↦ by
        rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
      dsimp only
      rw [hsplit_sum, hsplit_sum]
      simp only [pow_zero, one_mul, phasePolyTerm_zero, Complex.ofReal_neg, Complex.ofReal_one,
        neg_mul, remP, remM]
      ring
    have hpoint : ∀ k : ℝ,
        ((scaledDeriv n)^[m] (fun t ↦ ((walkFourierMat θ t) ^ n) 0 i₁) k) *
          conj (((walkFourierMat θ k) ^ n) 0 i₂) =
        ((((dispDeriv θ k : ℂ) ^ m) * (A₁ k * conj (A₂ k)) +
            ((-dispDeriv θ k : ℂ) ^ m) * (B₁ k * conj (B₂ k))) +
          Complex.exp ((2 : ℂ) * Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) *
            (((dispDeriv θ k : ℂ) ^ m) * (A₁ k * conj (B₂ k))) +
          Complex.exp (((-2 : ℝ) : ℂ) * Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) *
            (((-dispDeriv θ k : ℂ) ^ m) * (B₁ k * conj (A₂ k)))) +
        (Complex.exp (Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) * remP n k +
          Complex.exp (-Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) * remM n k) *
        conj (((walkFourierMat θ k) ^ n) 0 i₂) := fun k ↦ by
      rw [hiter]
      dsimp only
      rw [add_mul]
      congr 1
      rw [walkFourierMat_pow_eq_spectral hsin k n]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, map_neg,
        ← Complex.exp_conj, Complex.conj_I, Complex.conj_natCast, Complex.conj_ofReal, neg_neg]
      have he_pm : Complex.exp (Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) *
          Complex.exp (-Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      have he_pp : Complex.exp (Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) *
          Complex.exp (Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) =
          Complex.exp ((2 : ℂ) * Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      have he_mm : Complex.exp (-Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) *
          Complex.exp (-Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) =
          Complex.exp (((-2 : ℝ) : ℂ) * Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc
        (Complex.exp (Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) *
              ((dispDeriv θ k : ℂ) ^ m * A₁ k) +
            Complex.exp (-Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) *
              ((-dispDeriv θ k : ℂ) ^ m * B₁ k)) *
          (Complex.exp (-Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) *
              conj (walkProj θ 1 k 0 i₂) +
            Complex.exp (Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) *
              conj (walkProj θ (-1) k 0 i₂))
          = (Complex.exp (Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) *
              Complex.exp (-Complex.I * (n : ℂ) * (dispPhase θ k : ℂ))) *
              (((dispDeriv θ k : ℂ) ^ m) * (A₁ k * conj (walkProj θ 1 k 0 i₂)) +
                ((-dispDeriv θ k : ℂ) ^ m) * (B₁ k * conj (walkProj θ (-1) k 0 i₂))) +
            (Complex.exp (Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) *
              Complex.exp (Complex.I * (n : ℂ) * (dispPhase θ k : ℂ))) *
              (((dispDeriv θ k : ℂ) ^ m) * (A₁ k * conj (walkProj θ (-1) k 0 i₂))) +
            (Complex.exp (-Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) *
              Complex.exp (-Complex.I * (n : ℂ) * (dispPhase θ k : ℂ))) *
              (((-dispDeriv θ k : ℂ) ^ m) * (B₁ k * conj (walkProj θ 1 k 0 i₂))) := by ring
        _ = _ := by rw [he_pm, one_mul, he_pp, he_mm]
    rw [intervalIntegral.integral_congr fun k _ ↦ hpoint k]
    have hi_lead : IntervalIntegrable
        (fun k ↦ ((dispDeriv θ k : ℂ) ^ m) * (A₁ k * conj (A₂ k)) +
          ((-dispDeriv θ k : ℂ) ^ m) * (B₁ k * conj (B₂ k))) volume (-Real.pi) Real.pi :=
      (((Complex.continuous_ofReal.comp hph'.continuous).pow m |>.mul
          (hA₁.continuous.mul (Complex.continuous_conj.comp hA₂.continuous))).add
        (((Complex.continuous_ofReal.comp hph'.continuous).neg.pow m).mul
          (hB₁.continuous.mul (Complex.continuous_conj.comp hB₂.continuous)))).intervalIntegrable
        _ _
    have hi_osc1 : IntervalIntegrable
        (fun k ↦ Complex.exp ((2 : ℂ) * Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) *
          (((dispDeriv θ k : ℂ) ^ m) * (A₁ k * conj (B₂ k)))) volume (-Real.pi) Real.pi :=
      ((hexp_cd 2 n).continuous.mul (((Complex.continuous_ofReal.comp hph'.continuous).pow m).mul
        (hA₁.continuous.mul (Complex.continuous_conj.comp hB₂.continuous)))).intervalIntegrable _ _
    have hi_osc2 : IntervalIntegrable
        (fun k ↦ Complex.exp (((-2 : ℝ) : ℂ) * Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) *
          (((-dispDeriv θ k : ℂ) ^ m) * (B₁ k * conj (A₂ k)))) volume (-Real.pi) Real.pi :=
      ((hexp_cd (-2) n).continuous.mul
        ((((Complex.continuous_ofReal.comp hph'.continuous).neg.pow m).mul
          (hB₁.continuous.mul
            (Complex.continuous_conj.comp hA₂.continuous))))).intervalIntegrable _ _
    have hi_err : IntervalIntegrable
        (fun k ↦ (Complex.exp (Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) * remP n k +
            Complex.exp (-Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) * remM n k) *
          conj (((walkFourierMat θ k) ^ n) 0 i₂)) volume (-Real.pi) Real.pi := by
      have htermP : ∀ r : ℕ, Continuous (phasePolyTerm 1 (dispDeriv θ) m r A₁) :=
        fun r ↦ (contDiff_phasePolyTerm hph' hA₁ m r).continuous
      have htermM : ∀ r : ℕ, Continuous (phasePolyTerm (-1) (dispDeriv θ) m r B₁) :=
        fun r ↦ (contDiff_phasePolyTerm hph' hB₁ m r).continuous
      have hremP_cont : Continuous (remP n) := by
        dsimp only [remP]; fun_prop
      have hremM_cont : Continuous (remM n) := by
        dsimp only [remM]; fun_prop
      have hW_cont : Continuous (fun k ↦ conj (((walkFourierMat θ k) ^ n) 0 i₂)) := by
        have heq : (fun k ↦ ((walkFourierMat θ k) ^ n) 0 i₂) =
            fun k ↦ Complex.exp (Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) * A₂ k +
              Complex.exp (-Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) * B₂ k := by
          ext k
          rw [walkFourierMat_pow_eq_spectral hsin k n]
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          rfl
        simp_rw [congrFun heq]
        exact Complex.continuous_conj.comp
          ((((hexp_cd 1 n).continuous.congr (fun k ↦ by simp)).mul hA₂.continuous).add
            (((hexp_cd (-1) n).continuous.congr (fun k ↦ by simp)).mul hB₂.continuous))
      have he1_cont :
          Continuous (fun k ↦ Complex.exp (Complex.I * (n : ℂ) * (dispPhase θ k : ℂ))) :=
        (hexp_cd 1 n).continuous.congr fun k ↦ by simp
      have he2_cont :
          Continuous (fun k ↦ Complex.exp (-Complex.I * (n : ℂ) * (dispPhase θ k : ℂ))) :=
        (hexp_cd (-1) n).continuous.congr fun k ↦ by simp
      exact (((he1_cont.mul hremP_cont).add (he2_cont.mul hremM_cont)).mul
        hW_cont).intervalIntegrable _ _
    rw [intervalIntegral.integral_add ((hi_lead.add hi_osc1).add hi_osc2) hi_err,
      intervalIntegral.integral_add (hi_lead.add hi_osc1) hi_osc2,
      intervalIntegral.integral_add hi_lead hi_osc1]
  have hlim : Tendsto (fun n : ℕ ↦ (1 / (2 * (Real.pi : ℂ))) * (lead + osc1 n + osc2 n + errInt n))
      atTop (𝓝 ((1 / (2 * (Real.pi : ℂ))) * lead)) := by
    have hsum : Tendsto (fun n : ℕ ↦ lead + osc1 n + osc2 n + errInt n) atTop (𝓝 lead) := by
      simpa using (((tendsto_const_nhds (x := lead)).add hosc1).add hosc2).add herr
    exact tendsto_const_nhds.mul hsum
  exact hlim.congr' (hev.mono fun n hn ↦ hn.symm)

end Papers.arxiv_2510_12038
