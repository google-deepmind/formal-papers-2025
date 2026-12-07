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

public import Papers.arxiv_2507_00010.ExampleBridges

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Source Statement Counterexamples for Section 3 of `arXiv:2507.00010v2`

This module formalizes compiling Lean counterexamples on canonical carriers for the statement
discrepancies in Section 3 of Jia-Yin Peng and Bing-Zhao Li, *"The $2p$ order
Heisenberg–Pauli–Weyl uncertainty principles related to the offset linear canonical
transform"*, `arXiv:2507.00010v2`:

1. **Chirp modulation and shifted frequency center in Theorem 3.2** (`\label{thm3.2}`,
   `\eqref{17}`, Appendix A `\eqref{28}`–`\eqref{80}`):
   `olct_hpw_2p_unmodulated_counterexample`.
2. **Derivative order in the Remark following Theorem 3.2** (`line 427`):
   `olct_remark_deriv_order_counterexample`.
3. **First-order bound and equality extremal in Corollary 1** (`\label{co1}`,
   `\eqref{70}`, `\eqref{72}`): `olct_hpw_order_one_sqrt_counterexample`,
   `olct_hpw_order_one_tau_offset_counterexample`,
   `olct_hpw_order_one_complex_c0_counterexample`, and
   `olct_hpw_order_one_omega_one_counterexample`.
4. **SHW equality assertion** (`\eqref{2}`, `\eqref{31}`):
   `fourier_and_olct_shw_equality_counterexample`.

## Main declarations

* `Papers.arxiv_2507_00010.olct_hpw_2p_unmodulated_counterexample`: counterexample at $p = 2$,
  $(a, b, c, d, \tau, \eta) = (4, 1, -1, 0, 0, 0)$, $\omega(t) = 1$, $t_m = \xi_m = 0$, and
  $f(t) = e^{-t^2 - 2 i t^2}$ showing that evaluating $E_{p, f}$ on the unmodulated signal $f$
  rather than `olctChirp A f` violates `\eqref{17}`.
* `Papers.arxiv_2507_00010.olct_remark_deriv_order_counterexample`: counterexample at $p = 1$,
  $M = \mathrm{Matrix.SpecialLinearGroup.fourierMatrix}$, $\tau = \eta = \xi_m = 0$, and
  $f(t) = e^{-t^2}$ showing that the derivative order in the Remark after Theorem 3.2 is
  $p = 1$, not $2p = 2$.
* `Papers.arxiv_2507_00010.olct_hpw_order_one_sqrt_counterexample`: counterexample showing that
  `\eqref{70}` requires $|E_{1, f}|$ rather than $\sqrt{E_{1, f}}$.
* `Papers.arxiv_2507_00010.olct_hpw_order_one_tau_offset_counterexample`,
  `Papers.arxiv_2507_00010.olct_hpw_order_one_complex_c0_counterexample`,
  `Papers.arxiv_2507_00010.olct_hpw_order_one_omega_one_counterexample`: counterexamples showing
  that `\eqref{72}` requires the spatial offset $-\tau$, $c_0 \in \mathbb{C}$, and $\omega = 1$.
* `Papers.arxiv_2507_00010.fourier_and_olct_shw_equality_counterexample`: counterexample on
  Example 1's Schwartz Gaussian showing that strict inequality holds for every unit-norm
  $h \in L^2(\mathbb{R})$ in both `\eqref{2}` and `\eqref{31}`.

## Source correspondence

* Theorem 3.2 (`\label{thm3.2}`, `\eqref{17}`) and Appendix A (`\eqref{28}`–`\eqref{80}`):
  `olct_hpw_2p_unmodulated_counterexample`.
* Remark following Theorem 3.2 (`line 427`): `olct_remark_deriv_order_counterexample`.
* Corollary 1 (`\label{co1}`, `\eqref{70}`, `\eqref{72}`):
  `olct_hpw_order_one_sqrt_counterexample`, `olct_hpw_order_one_tau_offset_counterexample`,
  `olct_hpw_order_one_complex_c0_counterexample`, `olct_hpw_order_one_omega_one_counterexample`.
* Theorem 3.4 / SHW (`\eqref{2}`, `\eqref{31}`):
  `fourier_and_olct_shw_equality_counterexample`.

## Formalization Notes

* Documents the Section 3 discrepancies listed in `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory SchwartzMap
open scoped ENNReal FourierTransform InnerProductSpace MatrixGroups RealInnerProductSpace Real
  Topology

namespace Papers.arxiv_2507_00010

section Section3Counterexamples

/-- Counterexample showing that in Theorem 3.2 (`\eqref{17}`) and Appendix A
(`\eqref{28}`–`\eqref{80}`), evaluating $E_{p, f}$ on the unmodulated signal $f$ rather than the
chirp-modulated signal $g = \mathrm{olctChirp}\,A\,f$ violates the inequality for $p = 2$:
for $(a, b, c, d, \tau, \eta) = (4, 1, -1, 0, 0, 0)$, $\omega(t) = 1$, $t_m = \xi_m = 0$, and
$f(t) = e^{-t^2 - 2 i t^2}$, the left-hand side equals $\sqrt{3/4}(\pi/2)^{1/4}$ whereas the
unmodulated right-hand side equals $(\sqrt{11}/2)(\pi/2)^{1/4}$. -/
theorem olct_hpw_2p_unmodulated_counterexample :
    let A : SL(2, ℝ) := ⟨Matrix.of ![![(4 : ℝ), 1], ![-1, 0]], by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      norm_num⟩
    let f : ℝ → ℂ := fun t : ℝ ↦
      ((Real.exp (-t ^ 2) : ℝ) : ℂ) * Complex.exp (-((2 * t ^ 2 : ℝ) : ℂ) * Complex.I)
    (|A 0 1| / (2 : ℝ) ^ (1 / (2 : ℝ))) *
        (|lagrangeHpwSeries (fun _ ↦ 1) 2 0 0 (olctChirp A f)|) ^ (1 / (2 : ℝ)) ≤
      (weightedMoment2p (fun _ ↦ 1) 2 0 f) ^ (1 / (2 * (2 : ℝ))) *
        (momentP (2 * 2) 0 (olct A 0 0 f)) ^ (1 / (2 * (2 : ℝ))) ∧
    (weightedMoment2p (fun _ ↦ 1) 2 0 f) ^ (1 / (2 * (2 : ℝ))) *
        (momentP (2 * 2) 0 (olct A 0 0 f)) ^ (1 / (2 * (2 : ℝ))) <
      (|A 0 1| / (2 : ℝ) ^ (1 / (2 : ℝ))) *
        (|lagrangeHpwSeries (fun _ ↦ 1) 2 0 0 f|) ^ (1 / (2 : ℝ)) := by
  intro A f
  let gSch : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)
  have hgSch_coe : (gSch : ℝ → ℂ) = fun t : ℝ ↦ ((Real.exp (-t ^ 2) : ℝ) : ℂ) :=
    funext gaussian_one_apply
  let fSch : 𝓢(ℝ, ℂ) := chirpMulCLE (-4) gSch
  have hfSch_coe : (fSch : ℝ → ℂ) = f := by
    ext t
    dsimp only [fSch, f]
    rw [chirpMulCLE_apply, hgSch_coe, mul_comm]
    congr 2
    congr 1
    push_cast
    ring
  have hb : A 0 1 = 1 := rfl
  have ha : A 0 0 = 4 := rfl
  have hchirp_eq : olctChirp A f = fun t : ℝ ↦ ((Real.exp (-t ^ 2) : ℝ) : ℂ) := by
    ext t
    rw [olctChirp_def, ha, hb]
    dsimp only [f]
    calc Complex.exp ((4 / (2 * 1) * t ^ 2 : ℝ) * Complex.I) *
          (((Real.exp (-t ^ 2) : ℝ) : ℂ) * Complex.exp (-((2 * t ^ 2 : ℝ) : ℂ) * Complex.I))
        = ((Real.exp (-t ^ 2) : ℝ) : ℂ) *
            (Complex.exp ((4 / (2 * 1) * t ^ 2 : ℝ) * Complex.I) *
              Complex.exp (-((2 * t ^ 2 : ℝ) : ℂ) * Complex.I)) := by ring
      _ = ((Real.exp (-t ^ 2) : ℝ) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]
          congr 2
          push_cast
          ring
      _ = ((Real.exp (-t ^ 2) : ℝ) : ℂ) := by simp
  have hshift0 : olctShiftFreq A 0 0 = 0 := by
    rw [olctShiftFreq_def, sub_self, zero_div]
  have htrue := olct_schwartz_hpw_2p (M := A) (by rw [hb]; norm_num) 0 0 (p := 2) (by norm_num)
    (Function.HasTemperateGrowth.const (1 : ℝ)) 0 0 fSch
  rw [hfSch_coe, hshift0] at htrue
  have hmod_eq : olctModChirp A 0 0 f = fun t : ℝ ↦ ((Real.exp (-t ^ 2) : ℝ) : ℂ) := by
    ext t
    rw [olctModChirp_def, sub_self, zero_div, zero_mul, Complex.ofReal_zero, neg_zero,
      zero_mul, Complex.exp_zero, one_mul, hchirp_eq]
  have hfreq_val : momentP (2 * 2) 0 (olct A 0 0 f) = 3 * Real.sqrt (Real.pi / 2) := by
    rw [← moment2p_eq_momentP, ← hfSch_coe,
      olct_schwartz_ppr_identity (by rw [hb]; norm_num) 0 0 0 2 fSch,
      hfSch_coe, hmod_eq, hb, one_pow, one_mul, gaussian_integral_deriv2_norm_sq]
  have hwt_val : weightedMoment2p (fun _ ↦ 1) 2 0 f = 3 / 16 * Real.sqrt (Real.pi / 2) := by
    rw [weightedMoment2p_def]
    have h1 : ∫ t : ℝ, (1 : ℝ) ^ 2 * (t - 0) ^ (2 * 2) * ‖f t‖ ^ 2 =
        ∫ t : ℝ, t ^ 4 * Real.exp (-2 * t ^ 2) := by
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only [f]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one, ← Real.exp_nat_mul]
      ring_nf
    rw [h1, gaussian_integral_pow4]
  have hE_unmod : lagrangeHpwSeries (fun _ ↦ 1) 2 0 0 f = -(11 / 2) * Real.sqrt (Real.pi / 2) := by
    rw [← hfSch_coe,
      schwartz_lagrangeHpwSeries_eq_weightedHpwFunctional
        (Function.HasTemperateGrowth.const 1) 2 0 0 fSch,
      weightedHpwFunctional_def, hfSch_coe]
    have hrange : Finset.range (2 / 2 + 1) = {0, 1} := by decide
    rw [hrange, Finset.sum_insert (by decide), Finset.sum_singleton]
    have hw0 : PaperLib.Nat.waringCoeff 2 0 = 1 := by decide
    have hw1 : PaperLib.Nat.waringCoeff 2 1 = 2 := by decide
    have hf1 : ∀ t : ℝ, iteratedDeriv 1 f t =
        (((-2 * t : ℝ) : ℂ) + -((4 * t : ℝ) : ℂ) * Complex.I) * f t := fun t ↦ by
      rw [iteratedDeriv_one]
      have hd1 : HasDerivAt (fun s : ℝ ↦ ((Real.exp (-s ^ 2) : ℝ) : ℂ))
          (((-2 * t * Real.exp (-t ^ 2) : ℝ) : ℂ)) t := by
        rw [← gaussian_deriv1_complex t]
        have hcd1 : ContDiff ℝ 1 (fun s : ℝ ↦ ((Real.exp (-s ^ 2) : ℝ) : ℂ)) :=
          Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_id.pow 2).neg)
        exact (hcd1.differentiable one_ne_zero t).hasDerivAt
      have hd2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (-((2 * s ^ 2 : ℝ) : ℂ) * Complex.I))
          ((-((4 * t : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-((2 * t ^ 2 : ℝ) : ℂ) * Complex.I)) t := by
        have hsub : HasDerivAt (fun x : ℝ ↦ -((2 * x ^ 2 : ℝ) : ℂ) * Complex.I)
            (-((4 * t : ℝ) : ℂ) * Complex.I) t := by
          have hp := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
            ((hasDerivAt_pow 2 t).const_mul 2)).neg.mul_const Complex.I
          refine hp.congr_deriv ?_
          rw [Complex.ofRealCLM_apply]
          push_cast
          ring
        convert hsub.cexp using 1
        ring
      dsimp only [f]
      change deriv ((fun s : ℝ ↦ ((Real.exp (-s ^ 2) : ℝ) : ℂ)) *
        fun s : ℝ ↦ Complex.exp (-((2 * s ^ 2 : ℝ) : ℂ) * Complex.I)) t = _
      rw [(hd1.mul hd2).deriv]
      push_cast
      ring
    have hint0 : ∫ t : ℝ, iteratedDeriv 2 (fun s : ℝ ↦ s ^ 2) t * ‖f t‖ ^ 2 =
        2 * Real.sqrt (Real.pi / 2) := by
      have hd2s : iteratedDeriv 2 (fun s : ℝ ↦ s ^ 2) = fun _ : ℝ ↦ (2 : ℝ) := by
        ext s
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by
          ext x
          simp [(hasDerivAt_pow 2 x).deriv]
        rw [hd1]
        simp
      rw [hd2s, integral_const_mul]
      have h1 : ∫ t : ℝ, ‖f t‖ ^ 2 = Real.sqrt (Real.pi / 2) := by
        have hpt : (fun t : ℝ ↦ ‖f t‖ ^ 2) = fun t : ℝ ↦ Real.exp (-2 * t ^ 2) := by
          ext t
          dsimp only [f]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
            ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one, ← Real.exp_nat_mul]
          ring_nf
        rw [hpt, integral_gaussian 2]
      rw [h1]
    have hint1 : ∫ t : ℝ, iteratedDeriv (2 - 2) (fun s : ℝ ↦ s ^ 2) t *
        ‖iteratedDeriv 1 (fun s : ℝ ↦ f s) t‖ ^ 2 = 15 / 4 * Real.sqrt (Real.pi / 2) := by
      have h1 : ∫ t : ℝ, iteratedDeriv (2 - 2) (fun s : ℝ ↦ s ^ 2) t *
          ‖iteratedDeriv 1 (fun s : ℝ ↦ f s) t‖ ^ 2 =
          20 * ∫ t : ℝ, t ^ 4 * Real.exp (-2 * t ^ 2) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        simp only [Nat.sub_self, iteratedDeriv_zero]
        rw [hf1, norm_mul]
        have hnorm_c : ‖((-2 * t : ℝ) : ℂ) + -((4 * t : ℝ) : ℂ) * Complex.I‖ ^ 2 = 20 * t ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.neg_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, neg_zero,
            add_zero, Complex.add_im, Complex.neg_im, Complex.mul_im]
          ring
        have hnorm_f : ‖f t‖ ^ 2 = Real.exp (-2 * t ^ 2) := by
          dsimp only [f]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
            ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one, ← Real.exp_nat_mul]
          ring_nf
        rw [mul_pow, hnorm_c, hnorm_f]
        ring_nf
      rw [h1, gaussian_integral_pow4]
      ring
    rw [hw0, hw1]
    simp only [Nat.cast_one, Nat.cast_ofNat, one_mul, mul_one, tsub_zero, iteratedDeriv_zero,
      mul_zero, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    rw [hint0, hint1]
    ring
  refine ⟨htrue, ?_⟩
  rw [hwt_val, hfreq_val, hE_unmod, hb, abs_one]
  have hpi_pos : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
  have hS_pos : 0 < (Real.sqrt (Real.pi / 2)) ^ (1 / (2 : ℝ)) := Real.rpow_pos_of_pos hpi_pos _
  have hlhs_simp :
      (3 / 16 * Real.sqrt (Real.pi / 2)) ^ (1 / (2 * (2 : ℝ))) *
          (3 * Real.sqrt (Real.pi / 2)) ^ (1 / (2 * (2 : ℝ))) =
        (9 / 16 : ℝ) ^ (1 / (4 : ℝ)) * (Real.sqrt (Real.pi / 2)) ^ (1 / (2 : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) hpi_pos.le, Real.mul_rpow (by norm_num) hpi_pos.le]
    have h1 : ((Real.sqrt (Real.pi / 2)) ^ (1 / (2 * (2 : ℝ)))) *
        ((Real.sqrt (Real.pi / 2)) ^ (1 / (2 * (2 : ℝ)))) =
        (Real.sqrt (Real.pi / 2)) ^ (1 / (2 : ℝ)) := by
      rw [← Real.rpow_add hpi_pos]
      norm_num
    have h2 : (3 / 16 : ℝ) ^ (1 / (2 * (2 : ℝ))) * (3 : ℝ) ^ (1 / (2 * (2 : ℝ))) =
        (9 / 16 : ℝ) ^ (1 / (4 : ℝ)) := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    calc ((3 / 16 : ℝ) ^ (1 / (2 * (2 : ℝ))) *
            (Real.sqrt (Real.pi / 2)) ^ (1 / (2 * (2 : ℝ)))) *
          ((3 : ℝ) ^ (1 / (2 * (2 : ℝ))) *
            (Real.sqrt (Real.pi / 2)) ^ (1 / (2 * (2 : ℝ))))
        = ((3 / 16 : ℝ) ^ (1 / (2 * (2 : ℝ))) * (3 : ℝ) ^ (1 / (2 * (2 : ℝ)))) *
            ((Real.sqrt (Real.pi / 2)) ^ (1 / (2 * (2 : ℝ))) *
              (Real.sqrt (Real.pi / 2)) ^ (1 / (2 * (2 : ℝ)))) := by ring
      _ = (9 / 16 : ℝ) ^ (1 / (4 : ℝ)) * (Real.sqrt (Real.pi / 2)) ^ (1 / (2 : ℝ)) := by
          rw [h2, h1]
  have hrhs_simp :
      (1 / (2 : ℝ) ^ (1 / (2 : ℝ))) *
          (|-(11 / 2) * Real.sqrt (Real.pi / 2)|) ^ (1 / (2 : ℝ)) =
        (11 / 4 : ℝ) ^ (1 / (2 : ℝ)) * (Real.sqrt (Real.pi / 2)) ^ (1 / (2 : ℝ)) := by
    rw [abs_mul, abs_of_neg (by norm_num : -(11 / 2 : ℝ) < 0), neg_neg, abs_of_pos hpi_pos,
      Real.mul_rpow (by norm_num) hpi_pos.le, ← mul_assoc, one_div_mul_eq_div,
      ← Real.div_rpow (by norm_num : (0 : ℝ) ≤ 11 / 2) (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [hlhs_simp, hrhs_simp]
  refine mul_lt_mul_of_pos_right ?_ hS_pos
  have hc1 : (9 / 16 : ℝ) ^ (1 / (4 : ℝ)) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hc2 : (1 : ℝ) < (11 / 4 : ℝ) ^ (1 / (2 : ℝ)) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  linarith

/-- Counterexample showing that in the Remark following Theorem 3.2 (`line 427`), the derivative
order in $(\mu_{2p})_{|O_f^J(\xi)|^2}$ must be $p$ rather than $2p$: for $p = 1$,
$M = \mathrm{Matrix.SpecialLinearGroup.fourierMatrix}$, $\tau = \eta = \xi_m = 0$, and
$f(t) = e^{-t^2}$, the true moment equals $\sqrt{\pi/2}$ whereas the $2p$-th derivative integral
equals $3\sqrt{\pi/2}$. -/
theorem olct_remark_deriv_order_counterexample :
    let gSch : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)
    let F : SL(2, ℝ) := Matrix.SpecialLinearGroup.fourierMatrix
    momentP 2 0 (olct F 0 0 gSch) = Real.sqrt (Real.pi / 2) ∧
      (F 0 1) ^ 2 *
          (∫ t : ℝ, ‖iteratedDeriv 2 (olctModChirp F 0 0 gSch) t‖ ^ 2) =
        3 * Real.sqrt (Real.pi / 2) ∧
      momentP 2 0 (olct F 0 0 gSch) ≠
        (F 0 1) ^ 2 *
          (∫ t : ℝ, ‖iteratedDeriv 2 (olctModChirp F 0 0 gSch) t‖ ^ 2) := by
  intro gSch F
  have hb : F 0 1 = 1 := Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one
  have ha : F 0 0 = 0 := Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_zero
  have hgSch_coe : (gSch : ℝ → ℂ) = fun t : ℝ ↦ ((Real.exp (-t ^ 2) : ℝ) : ℂ) :=
    funext gaussian_one_apply
  have hmod_eq : olctModChirp F 0 0 gSch =
      fun t : ℝ ↦ ((Real.exp (-t ^ 2) : ℝ) : ℂ) := by
    ext t
    rw [olctModChirp_def, olctChirp_def, ha, hb, hgSch_coe]
    simp
  have h1 : momentP 2 0 (olct F 0 0 gSch) = Real.sqrt (Real.pi / 2) := by
    conv_lhs => rw [show (2 : ℕ) = 2 * 1 from rfl, ← moment2p_eq_momentP]
    rw [olct_schwartz_ppr_identity (by rw [hb]; norm_num) 0 0 0 1 gSch,
      hb, one_pow, one_mul, hmod_eq]
    have hint : ∫ t : ℝ, ‖iteratedDeriv 1 (fun x : ℝ ↦ ((Real.exp (-x ^ 2) : ℝ) : ℂ)) t‖ ^ 2 =
        4 * ∫ t : ℝ, t ^ 2 * Real.exp (-2 * t ^ 2) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      rw [iteratedDeriv_one, gaussian_deriv1_complex, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        mul_pow, mul_pow, ← Real.exp_nat_mul]
      ring_nf
    rw [hint, show ∫ t : ℝ, t ^ 2 * Real.exp (-2 * t ^ 2) = Real.sqrt (Real.pi / 2) / 4 by
      simpa using gaussian_integral_sq_weighted 1 zero_lt_one]
    ring
  have h2 : (F 0 1) ^ 2 *
      (∫ t : ℝ, ‖iteratedDeriv 2 (olctModChirp F 0 0 gSch) t‖ ^ 2) =
      3 * Real.sqrt (Real.pi / 2) := by
    rw [hb, one_pow, one_mul, hmod_eq, gaussian_integral_deriv2_norm_sq]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  have hpos : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
  linarith

/-- Counterexample showing that in Corollary 1 (`\eqref{72}`), omitting the spatial offset $-\tau$
from the phase factor $\exp(i(\frac{\xi_m - \tau}{b} t - \frac{a}{2b} t^2))$ breaks equality
when $\tau \neq 0$: for $(a, b, c, d, \tau, \eta) = (1, 1, 0, 1, 1, 0)$, $\omega(t) = 1$,
$t_m = \xi_m = 0$, $c_0 = 1$, $c_p = 1$, the printed signal $f_{\mathrm{printed}}(t) =
e^{-t^2} e^{-i t^2 / 2}$ yields moment product $\frac{\sqrt{2}}{2} \sqrt{\pi/2} > \frac{1}{2}
\sqrt{\pi/2}$. -/
theorem olct_hpw_order_one_tau_offset_counterexample :
    let A : SL(2, ℝ) := ⟨Matrix.of ![![(1 : ℝ), 1], ![0, 1]], by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      norm_num⟩
    let fPrinted : ℝ → ℂ := fun t : ℝ ↦
      ((Real.exp (-t ^ 2) : ℝ) : ℂ) * Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ) * Complex.I)
    Real.sqrt (weightedMoment2p (fun _ ↦ 1) 1 0 fPrinted) *
        Real.sqrt (momentP 2 0 (olct A 1 0 fPrinted)) =
      (Real.sqrt 2 / 2) * Real.sqrt (Real.pi / 2) ∧
    (|A 0 1| / 2) *
        |∫ t : ℝ, deriv (fun s : ℝ ↦ (s - 0) * (1 : ℝ)) t * ‖fPrinted t‖ ^ 2| =
      (1 / 2) * Real.sqrt (Real.pi / 2) ∧
    Real.sqrt (weightedMoment2p (fun _ ↦ 1) 1 0 fPrinted) *
        Real.sqrt (momentP 2 0 (olct A 1 0 fPrinted)) ≠
      (|A 0 1| / 2) *
        |∫ t : ℝ, deriv (fun s : ℝ ↦ (s - 0) * (1 : ℝ)) t * ‖fPrinted t‖ ^ 2| := by
  intro A fPrinted
  let gSch : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)
  have hgSch_coe : ∀ t : ℝ, gSch t = ((Real.exp (-t ^ 2) : ℝ) : ℂ) := gaussian_one_apply
  let fSch : 𝓢(ℝ, ℂ) := chirpMulCLE (-1) gSch
  have hfSch_coe : (fSch : ℝ → ℂ) = fPrinted := by
    ext t
    dsimp only [fSch, fPrinted]
    rw [chirpMulCLE_apply, hgSch_coe, mul_comm]
    congr 2
    congr 1
    push_cast
    ring
  have hb : A 0 1 = 1 := rfl
  have ha : A 0 0 = 1 := rfl
  have hmod_eq : olctModChirp A 1 0 fPrinted = fun t : ℝ ↦
      Complex.exp ((t : ℂ) * Complex.I) * ((Real.exp (-t ^ 2) : ℝ) : ℂ) := by
    ext t
    rw [olctModChirp_def, olctChirp_def, ha, hb]
    dsimp only [fPrinted]
    calc Complex.exp (-((0 - 1) / 1 * t : ℝ) * Complex.I) *
          (Complex.exp ((1 / (2 * 1) * t ^ 2 : ℝ) * Complex.I) *
            (((Real.exp (-t ^ 2) : ℝ) : ℂ) * Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ) * Complex.I)))
        = (Complex.exp (-((0 - 1) / 1 * t : ℝ) * Complex.I) *
            (Complex.exp ((1 / (2 * 1) * t ^ 2 : ℝ) * Complex.I) *
              Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ) * Complex.I))) *
            ((Real.exp (-t ^ 2) : ℝ) : ℂ) := by ring
      _ = Complex.exp ((t : ℂ) * Complex.I) * ((Real.exp (-t ^ 2) : ℝ) : ℂ) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 2
          push_cast
          ring
  have hderiv1 : ∀ t : ℝ, iteratedDeriv 1 (olctModChirp A 1 0 fPrinted) t =
      Complex.exp ((t : ℂ) * Complex.I) *
        (((((-2 * t : ℝ) : ℂ) + Complex.I) * ((Real.exp (-t ^ 2) : ℝ) : ℂ))) := fun t ↦ by
    rw [hmod_eq, iteratedDeriv_one]
    have hd1 : HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := by
      have h1 : HasDerivAt (Complex.ofRealCLM ∘ fun s : ℝ ↦ s) (Complex.ofRealCLM 1) t :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
      have hfn : (Complex.ofRealCLM ∘ fun s : ℝ ↦ s) = fun s : ℝ ↦ (s : ℂ) := by
        ext s
        simp
      rw [hfn, Complex.ofRealCLM_apply, Complex.ofReal_one] at h1
      convert (h1.mul_const Complex.I).cexp using 1
      ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ ((Real.exp (-s ^ 2) : ℝ) : ℂ))
        (((-2 * t * Real.exp (-t ^ 2) : ℝ) : ℂ)) t := by
      rw [← gaussian_deriv1_complex t]
      have hcd1 : ContDiff ℝ 1 (fun s : ℝ ↦ ((Real.exp (-s ^ 2) : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_id.pow 2).neg)
      exact (hcd1.differentiable one_ne_zero t).hasDerivAt
    change deriv ((fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I)) *
      fun s : ℝ ↦ ((Real.exp (-s ^ 2) : ℝ) : ℂ)) t = _
    rw [(hd1.mul hd2).deriv]
    push_cast
    ring
  have hwt_val : weightedMoment2p (fun _ ↦ 1) 1 0 fPrinted = Real.sqrt (Real.pi / 2) / 4 := by
    rw [weightedMoment2p_def]
    have h1 : ∫ t : ℝ, (1 : ℝ) ^ 2 * (t - 0) ^ (2 * 1) * ‖fPrinted t‖ ^ 2 =
        ∫ t : ℝ, t ^ 2 * Real.exp (-2 * t ^ 2) := by
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only [fPrinted]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
      simp only [mul_one]
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [h1]
    simpa using gaussian_integral_sq_weighted 1 zero_lt_one
  have hfreq_val : momentP 2 0 (olct A 1 0 fPrinted) = 2 * Real.sqrt (Real.pi / 2) := by
    conv_lhs => rw [show (2 : ℕ) = 2 * 1 from rfl, ← moment2p_eq_momentP]
    rw [← hfSch_coe,
      olct_schwartz_ppr_identity (by rw [hb]; norm_num) 1 0 0 1 fSch,
      hfSch_coe, hb, one_pow, one_mul]
    have hi2 : Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-2 * t ^ 2)) volume := by
      refine (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (-1 : ℝ) < 2)).congr (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [Real.rpow_two]
    have hi0 : Integrable (fun t : ℝ ↦ Real.exp (-2 * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
    have h1 : ∫ t : ℝ, ‖iteratedDeriv 1 (olctModChirp A 1 0 fPrinted) t‖ ^ 2 =
        4 * (∫ t : ℝ, t ^ 2 * Real.exp (-2 * t ^ 2)) + (∫ t : ℝ, Real.exp (-2 * t ^ 2)) := by
      have hpt : (fun t : ℝ ↦ ‖iteratedDeriv 1 (olctModChirp A 1 0 fPrinted) t‖ ^ 2) =
          fun t : ℝ ↦ 4 * (t ^ 2 * Real.exp (-2 * t ^ 2)) + Real.exp (-2 * t ^ 2) := by
        ext t
        rw [hderiv1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
          ← Real.exp_nat_mul]
        have hnc : ‖((-2 * t : ℝ) : ℂ) + Complex.I‖ ^ 2 = 4 * t ^ 2 + 1 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero, Complex.add_im,
            Complex.ofReal_im, Complex.I_im, zero_add]
          ring
        rw [hnc]
        ring_nf
      rw [hpt, integral_add (hi2.const_mul 4) hi0, integral_const_mul]
    rw [h1, show ∫ t : ℝ, t ^ 2 * Real.exp (-2 * t ^ 2) = Real.sqrt (Real.pi / 2) / 4 by
      simpa using gaussian_integral_sq_weighted 1 zero_lt_one, integral_gaussian 2]
    ring
  have hrhs_val :
      (|A 0 1| / 2) *
          |∫ t : ℝ, deriv (fun s : ℝ ↦ (s - 0) * (1 : ℝ)) t * ‖fPrinted t‖ ^ 2| =
        (1 / 2) * Real.sqrt (Real.pi / 2) := by
    have hd : ∀ t : ℝ, deriv (fun s : ℝ ↦ (s - 0) * (1 : ℝ)) t = 1 := fun t ↦ by simp
    simp_rw [hd, one_mul]
    have hint : ∫ t : ℝ, ‖fPrinted t‖ ^ 2 = Real.sqrt (Real.pi / 2) := by
      have h1 : (fun t : ℝ ↦ ‖fPrinted t‖ ^ 2) = fun t : ℝ ↦ Real.exp (-2 * t ^ 2) := by
        ext t
        dsimp only [fPrinted]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one, ← Real.exp_nat_mul]
        ring_nf
      rw [h1, integral_gaussian 2]
    rw [hb, abs_one, hint, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
  have hpi_pos : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
  have hlhs_val :
      Real.sqrt (weightedMoment2p (fun _ ↦ 1) 1 0 fPrinted) *
          Real.sqrt (momentP 2 0 (olct A 1 0 fPrinted)) =
        (Real.sqrt 2 / 2) * Real.sqrt (Real.pi / 2) := by
    rw [hwt_val, hfreq_val, ← Real.sqrt_mul (by positivity)]
    have hprod : (Real.sqrt (Real.pi / 2) / 4) * (2 * Real.sqrt (Real.pi / 2)) =
        ((Real.sqrt 2 / 2) * Real.sqrt (Real.pi / 2)) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
      ring
    rw [hprod, Real.sqrt_sq (by positivity)]
  refine ⟨hlhs_val, hrhs_val, ?_⟩
  rw [hlhs_val, hrhs_val]
  intro heq
  have hc : Real.sqrt 2 / 2 = 1 / 2 := mul_right_cancel₀ hpi_pos.ne' heq
  have h2 : (2 : ℝ) = 1 := by
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hc
    rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
    linarith
  norm_num at h2

/-- Counterexample showing that in Corollary 1 (`\eqref{70}`), the lower bound requires
$|E_{1, f}|$ rather than $\sqrt{E_{1, f}}$: for $M = \mathrm{fourierMatrix}$,
$\omega(t) = 1$, $\tau = \eta = t_m = \xi_m = 0$, and the Schwartz Gaussian
$f(t) = \frac{1}{2} e^{-t^2}$, we have $0 < E_{1, f} = \frac{1}{4}\sqrt{\pi/2} < 1$, so the
moment product equals $\frac{|b|}{2}|E_{1, f}|$ while violating $\frac{|b|}{2}\sqrt{E_{1, f}}$. -/
theorem olct_hpw_order_one_sqrt_counterexample :
    let F : SL(2, ℝ) := Matrix.SpecialLinearGroup.fourierMatrix
    let f : 𝓢(ℝ, ℂ) :=
      ((1 / 2 : ℝ) : ℂ) • SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)
    let E₁ : ℝ := ∫ t : ℝ, deriv (fun s : ℝ ↦ (s - 0) * (1 : ℝ)) t * ‖f t‖ ^ 2
    0 < E₁ ∧
      E₁ < 1 ∧
      Real.sqrt (weightedMoment2p (fun _ ↦ 1) 1 0 f) *
          Real.sqrt (momentP 2 0 (olct F 0 0 f)) =
        (|F 0 1| / 2) * |E₁| ∧
      Real.sqrt (weightedMoment2p (fun _ ↦ 1) 1 0 f) *
          Real.sqrt (momentP 2 0 (olct F 0 0 f)) <
        (|F 0 1| / 2) * Real.sqrt E₁ := by
  intro F f E₁
  have hb : F 0 1 ≠ 0 := by
    rw [Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one]
    exact one_ne_zero
  have ha : F 0 0 = 0 := Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_zero
  have hb1 : F 0 1 = 1 := Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one
  have hf_coe : ∀ t : ℝ, (f : ℝ → ℂ) t = ((1 / 2 : ℝ) : ℂ) * ((Real.exp (-t ^ 2) : ℝ) : ℂ) :=
    fun t ↦ by
      dsimp only [f]
      rw [smul_apply, smul_eq_mul, gaussian_one_apply]
  have hE1_val : E₁ = 1 / 4 * Real.sqrt (Real.pi / 2) := by
    dsimp only [E₁]
    have hd : ∀ t : ℝ, deriv (fun s : ℝ ↦ (s - 0) * (1 : ℝ)) t = 1 := fun t ↦ by simp
    simp_rw [hd, one_mul]
    have hpt : (fun t : ℝ ↦ ‖(f : ℝ → ℂ) t‖ ^ 2) =
        fun t : ℝ ↦ (1 / 4 : ℝ) * Real.exp (-2 * t ^ 2) := funext fun t ↦ by
      rw [hf_coe, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos (by norm_num), abs_of_pos (Real.exp_pos _), mul_pow,
        ← Real.exp_nat_mul]
      ring_nf
    rw [hpt, integral_const_mul, integral_gaussian 2]
  have hE1_pos : 0 < E₁ := by
    rw [hE1_val]
    positivity
  have hE1_lt : E₁ < 1 := by
    rw [hE1_val]
    have hsqrt : Real.sqrt (Real.pi / 2) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [Real.pi_lt_four]
    linarith
  have heq : Real.sqrt (weightedMoment2p (fun _ ↦ 1) 1 0 f) *
      Real.sqrt (momentP 2 0 (olct F 0 0 f)) = (|F 0 1| / 2) * |E₁| := by
    refine (olct_schwartz_hpw_order_one_equality hb 0 0 0 0 f).mpr
      ⟨((1 / 2 : ℝ) : ℂ), 1, one_pos, fun t ↦ ?_⟩
    rw [hf_coe, ha, hb1]
    simp
  refine ⟨hE1_pos, hE1_lt, heq, ?_⟩
  rw [heq, abs_of_pos hE1_pos, hb1, abs_one]
  have hE1_sq_lt : E₁ ^ 2 < E₁ := by nlinarith
  have hlt_sqrt : E₁ < Real.sqrt E₁ := Real.lt_sqrt_of_sq_lt hE1_sq_lt
  linarith

/-- Counterexample showing that in Corollary 1 (`\eqref{72}`), equality extremals require complex
scale $c_0 \in \mathbb{C}$ rather than $c_0 \in \mathbb{R}$: for
$f(t) = i e^{-t^2} \in \mathcal{S}(\mathbb{R}, \mathbb{C})$, $M = \mathrm{fourierMatrix}$,
$\omega = 1$, and $\tau = \eta = t_m = \xi_m = 0$, exact equality holds in `\eqref{70}` with
$0 < E_{|f|^2}$, yet $f$ cannot match `\eqref{72}` for any real $c_0 \in \mathbb{R}$. -/
theorem olct_hpw_order_one_complex_c0_counterexample :
    let F : SL(2, ℝ) := Matrix.SpecialLinearGroup.fourierMatrix
    let f : 𝓢(ℝ, ℂ) :=
      Complex.I • SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)
    0 < signalEnergy f ∧
      Real.sqrt (weightedMoment2p (fun _ ↦ 1) 1 0 f) *
          Real.sqrt (momentP 2 0 (olct F 0 0 f)) =
        (|F 0 1| / 2) *
          |∫ t : ℝ, deriv (fun s : ℝ ↦ (s - 0) * (1 : ℝ)) t * ‖f t‖ ^ 2| ∧
      ¬ ∃ (c₀ cₚ : ℝ), 0 < cₚ ∧ ∀ t : ℝ, (f : ℝ → ℂ) t =
        (c₀ : ℂ) * ((Real.exp (-cₚ * (t - 0) ^ 2) : ℝ) : ℂ) *
          Complex.exp ((((0 : ℝ) / F 0 1 * t - F 0 0 / (2 * F 0 1) * t ^ 2 : ℝ) : ℂ) *
            Complex.I) := by
  intro F f
  have hb : F 0 1 ≠ 0 := by
    rw [Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one]
    exact one_ne_zero
  have ha : F 0 0 = 0 := Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_zero
  have hb1 : F 0 1 = 1 := Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one
  have hf_coe : ∀ t : ℝ, (f : ℝ → ℂ) t = Complex.I * ((Real.exp (-t ^ 2) : ℝ) : ℂ) := fun t ↦ by
    dsimp only [f]
    rw [smul_apply, smul_eq_mul, gaussian_one_apply]
  have hE_pos : 0 < signalEnergy (f : ℝ → ℂ) := by
    rw [signalEnergy_def]
    have hpt : (fun t : ℝ ↦ ‖(f : ℝ → ℂ) t‖ ^ 2) = fun t : ℝ ↦ Real.exp (-2 * t ^ 2) :=
      funext fun t ↦ by
        rw [hf_coe, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
        ring_nf
    rw [hpt, integral_gaussian 2]
    positivity
  have heq : Real.sqrt (weightedMoment2p (fun _ ↦ 1) 1 0 f) *
      Real.sqrt (momentP 2 0 (olct F 0 0 f)) =
      (|F 0 1| / 2) * |∫ t : ℝ, deriv (fun s : ℝ ↦ (s - 0) * (1 : ℝ)) t * ‖f t‖ ^ 2| := by
    refine (olct_schwartz_hpw_order_one_equality hb 0 0 0 0 f).mpr
      ⟨Complex.I, 1, one_pos, fun t ↦ ?_⟩
    rw [hf_coe, ha, hb1]
    simp
  refine ⟨hE_pos, heq, ?_⟩
  rintro ⟨c₀, cₚ, _, hpt⟩
  have h0 := hpt 0
  simp only [hf_coe, zero_pow two_ne_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one,
    mul_zero, zero_div, sub_self, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h0
  have him := congrArg Complex.im h0
  simp only [Complex.I_im, Complex.ofReal_im] at him
  norm_num at him

/-- Counterexample showing that Corollary 1's equality characterization (`\eqref{72}`) requires
$\omega = 1$: for $M = \mathrm{fourierMatrix}$, $\omega(t) = e^{-t}$, $\tau = \eta = t_m =
\xi_m = 0$, the real Gaussian $f(t) = e^{-t^2/2}$ has the exact form `\eqref{72}` with
$c_0 = 1$ and $c_p = 1/2 > 0$, yet strict inequality holds in `\eqref{70}`. -/
theorem olct_hpw_order_one_omega_one_counterexample :
    let F : SL(2, ℝ) := Matrix.SpecialLinearGroup.fourierMatrix
    let ω : ℝ → ℝ := exampleWeight 1
    let f : 𝓢(ℝ, ℂ) := exampleSignal 1 0 one_pos
    ContDiff ℝ 1 ω ∧
      (∀ t : ℝ, (f : ℝ → ℂ) t =
        ((1 : ℝ) : ℂ) * ((Real.exp (-(1 / 2 : ℝ) * (t - 0) ^ 2) : ℝ) : ℂ) *
          Complex.exp ((((0 : ℝ) / F 0 1 * t - F 0 0 / (2 * F 0 1) * t ^ 2 : ℝ) : ℂ) *
            Complex.I)) ∧
      (|F 0 1| / 2) *
          |∫ t : ℝ, deriv (fun s : ℝ ↦ (s - 0) * ω s) t * ‖f t‖ ^ 2| <
        Real.sqrt (weightedMoment2p ω 1 0 f) *
          Real.sqrt (momentP 2 0 (olct F 0 0 f)) := by
  intro F ω f
  have ha : F 0 0 = 0 := Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_zero
  have hb1 : F 0 1 = 1 := Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one
  have hω_cd : ContDiff ℝ 1 ω := by
    change ContDiff ℝ 1 fun t : ℝ ↦ Real.exp (-1 * t)
    fun_prop
  have hf_form : ∀ t : ℝ, (f : ℝ → ℂ) t =
      ((1 : ℝ) : ℂ) * ((Real.exp (-(1 / 2 : ℝ) * (t - 0) ^ 2) : ℝ) : ℂ) *
        Complex.exp ((((0 : ℝ) / F 0 1 * t - F 0 0 / (2 * F 0 1) * t ^ 2 : ℝ) : ℂ) *
          Complex.I) := fun t ↦ by
    dsimp only [f]
    rw [exampleSignal_apply, ha, hb1]
    simp only [Complex.ofReal_one, one_mul, sub_zero, zero_div, zero_mul, sub_self,
      Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one, ← Complex.ofReal_exp]
    congr 1
    ring
  have hL : (|F 0 1| / 2) *
      |∫ t : ℝ, deriv (fun s : ℝ ↦ (s - 0) * ω s) t * ‖f t‖ ^ 2| =
      Real.sqrt (tableBoundHPW 1 1) := by
    rw [hb1, show (fun s : ℝ ↦ (s - 0) * ω s) = fun s : ℝ ↦ s * exampleWeight 1 s from
      funext fun s ↦ by rw [sub_zero]]
    have hsq := exampleSignal_hpw_bound_sq 1 0 one_pos
    dsimp only at hsq
    have hsq' : (|1| / 2 * |∫ t : ℝ, deriv (fun s : ℝ ↦ s * exampleWeight 1 s) t * ‖f t‖ ^ 2|) ^ 2 =
        tableBoundHPW 1 1 := by
      rw [mul_pow, div_pow, sq_abs, sq_abs]
      linarith
    rw [← hsq', Real.sqrt_sq (by positivity)]
  have hwt : weightedMoment2p ω 1 0 f = ∫ t : ℝ, (exampleWeight 1 t) ^ 2 * t ^ 2 * ‖f t‖ ^ 2 := by
    rw [weightedMoment2p_def]
    exact integral_congr_ae (.of_forall fun t ↦ by simp [ω])
  have hfr : momentP 2 0 (olct F 0 0 f) = ∫ ξ : ℝ, ξ ^ 2 * ‖olct1DSchwartz F 0 0 f ξ‖ ^ 2 := by
    rw [momentP_def]
    exact integral_congr_ae (.of_forall fun ξ ↦ by simp [olct_schwartz_eq_olct1DSchwartz])
  have hwt_nn : 0 ≤ weightedMoment2p ω 1 0 f := by
    rw [hwt]; exact integral_nonneg fun _ ↦ by positivity
  have hR : Real.sqrt (weightedMoment2p ω 1 0 f) * Real.sqrt (momentP 2 0 (olct F 0 0 f)) =
      Real.sqrt (tableBoundSHW 1 1) := by
    rw [← Real.sqrt_mul hwt_nn, hwt, hfr]
    have hprod := exampleSignal_moment_prod (M := F) (by rw [hb1]; norm_num) 0 one_pos
    dsimp only at hprod
    rw [ha, hb1, zero_div] at hprod
    exact congrArg Real.sqrt hprod
  refine ⟨hω_cd, hf_form, ?_⟩
  rw [hL, hR]
  exact sqrt_tableBoundHPW_lt_sqrt_tableBoundSHW one_ne_zero one_pos

/-- Counterexample showing that in the SHW uncertainty principles (`\eqref{2}` and `\eqref{31}`),
choosing $A = \|u\|_2 x_0 - \|v\|_2 y_0$ for a unit-norm $h_0 \in L^2(\mathbb{R})$ fails in general
to saturate equality even for Example 1's Schwartz Gaussian $f(t) = e^{-t^2/2}$ with
$\omega(t) = e^{-t}$, $M = \mathrm{fourierMatrix}$, $p = 1$, and $\tau = \eta = t_m = \xi_m = 0$:
strict inequality holds for **every** $h_0 \in L^2(\mathbb{R})$ with $\|h_0\|_2 = 1$ in both
`\eqref{2}` and `\eqref{31}`. -/
theorem fourier_and_olct_shw_equality_counterexample
    {h₀ : ℝ → ℂ} (hh : MemLp h₀ 2 volume) (hh_unit : ∫ t : ℝ, ‖h₀ t‖ ^ 2 = 1) :
    let F : SL(2, ℝ) := Matrix.SpecialLinearGroup.fourierMatrix
    let ω : ℝ → ℝ := exampleWeight 1
    let f : 𝓢(ℝ, ℂ) := exampleSignal 1 0 one_pos
    let gF : ℝ → ℂ := fun s : ℝ ↦
      Complex.exp (-((2 * Real.pi * 0 * s : ℝ) : ℂ) * Complex.I) * f s
    let uStar : ℝ → ℂ := fun t : ℝ ↦ ((ω t * (t - 0) ^ 1 : ℝ) : ℂ) * gF t
    let vStar : ℝ → ℂ := fun t : ℝ ↦ iteratedDeriv 1 gF t
    let AStar : ℝ := shwAuxShift uStar vStar h₀
    let u : ℝ → ℂ := fun t : ℝ ↦ ((ω t * (t - 0) ^ 1 : ℝ) : ℂ) * olctModChirp F 0 0 f t
    let v : ℝ → ℂ := fun t : ℝ ↦ iteratedDeriv 1 (olctModChirp F 0 0 f) t
    let A : ℝ := shwAuxShift u v h₀
    (shwLowerBoundNorm (lagrangeHpwSeries ω 1 0 0 f) AStar / 2) ^ (1 / (1 : ℝ)) <
        2 * Real.pi *
          (weightedMoment2p ω 1 0 f) ^ (1 / (2 * (1 : ℝ))) *
          (momentP (2 * 1) 0 (𝓕 (f : ℝ → ℂ))) ^ (1 / (2 * (1 : ℝ))) ∧
      (|F 0 1| / (2 : ℝ) ^ (1 / (1 : ℝ))) *
          (shwLowerBoundNorm
            (lagrangeHpwSeries ω 1 0 (olctShiftFreq F 0 0) (olctChirp F f)) A) ^
            (1 / (1 : ℝ)) <
        (weightedMoment2p ω 1 0 f) ^ (1 / (2 * (1 : ℝ))) *
          (momentP (2 * 1) 0 (olct F 0 0 f)) ^ (1 / (2 * (1 : ℝ))) := by
  intro F ω f gF uStar vStar AStar u v A
  have ha : F 0 0 = 0 := Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_zero
  have hb1 : F 0 1 = 1 := Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one
  have h0_eq : F 0 0 / F 0 1 = 0 := by rw [ha, zero_div]
  let h : Lp ℂ 2 (volume : Measure ℝ) := hh.toLp h₀
  have hae : (h : ℝ → ℂ) =ᵐ[volume] h₀ := hh.coeFn_toLp
  have hh_norm : ‖h‖ = 1 := by
    have hsq : ‖h‖ ^ 2 = 1 := by
      have hre : ‖h‖ ^ 2 = RCLike.re ⟪h, h⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) h).symm
      have hint_eq : ∫ t : ℝ, ‖(h : ℝ → ℂ) t‖ ^ 2 = ∫ t : ℝ, ‖h₀ t‖ ^ 2 :=
        integral_congr_ae (hae.mono fun t ht ↦ by dsimp only; rw [ht])
      rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner h h),
        integral_congr_ae (Eventually.of_forall fun t ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (h t)),
        hint_eq, hh_unit]
    nlinarith [norm_nonneg h]
  have hchirp : olctChirp F (f : ℝ → ℂ) = f := by
    ext t
    rw [olctChirp_def, ha, zero_div, zero_mul, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_mul]
  have hmod : olctModChirp F 0 0 (f : ℝ → ℂ) = f := by
    ext t
    rw [olctModChirp_def, hchirp, sub_zero, zero_div, zero_mul, Complex.ofReal_zero,
      neg_zero, zero_mul, Complex.exp_zero, one_mul]
  have hgF : gF = f := funext fun s ↦ by dsimp only [gF]; simp
  have hlow_olct :
      (|F 0 1| / (2 : ℝ) ^ (1 / (1 : ℝ))) *
          (shwLowerBoundNorm
            (lagrangeHpwSeries ω 1 0 (olctShiftFreq F 0 0) (olctChirp F f)) A) ^
            (1 / (1 : ℝ)) =
        exampleShwBound 1 1 h := by
    have hlow := exampleSignal_shw_lower_bound_eq F one_pos hae
    have hsig : exampleSignal 1 (F 0 0 / F 0 1) one_pos = f := by rw [h0_eq]
    rw [hsig] at hlow
    conv_rhs at hlow => rw [hb1]
    exact hlow
  have hlow_ft :
      (shwLowerBoundNorm (lagrangeHpwSeries ω 1 0 0 f) AStar / 2) ^ (1 / (1 : ℝ)) =
        exampleShwBound 1 1 h := by
    have hshift0 : olctShiftFreq F 0 0 = 0 := by rw [olctShiftFreq_def, sub_zero, zero_div]
    have h1 := hlow_olct
    dsimp only [A, u, v] at h1
    rw [hb1, abs_one, hshift0, hchirp, hmod] at h1
    have hA_eq : AStar = shwAuxShift
        (fun t : ℝ ↦ ((ω t * (t - 0) ^ 1 : ℝ) : ℂ) * f t)
        (fun t : ℝ ↦ iteratedDeriv 1 (f : ℝ → ℂ) t) h₀ := by
      dsimp only [AStar, uStar, vStar]
      rw [hgF]
    rw [hA_eq, ← h1]
    simp [div_eq_mul_inv]
    ring
  have hwt : weightedMoment2p ω 1 0 f = ∫ t : ℝ, (exampleWeight 1 t) ^ 2 * t ^ 2 * ‖f t‖ ^ 2 := by
    rw [weightedMoment2p_def]
    exact integral_congr_ae (.of_forall fun t ↦ by simp [ω])
  have hwt_nn : 0 ≤ weightedMoment2p ω 1 0 f := by
    rw [hwt]; exact integral_nonneg fun _ ↦ by positivity
  have hfr : momentP (2 * 1) 0 (olct F 0 0 f) =
      ∫ ξ : ℝ, ξ ^ 2 * ‖olct1DSchwartz F 0 0 f ξ‖ ^ 2 := by
    rw [momentP_def]
    exact integral_congr_ae (.of_forall fun ξ ↦ by simp [olct_schwartz_eq_olct1DSchwartz])
  have hrhs_olct :
      (weightedMoment2p ω 1 0 f) ^ (1 / (2 * (1 : ℝ))) *
          (momentP (2 * 1) 0 (olct F 0 0 f)) ^ (1 / (2 * (1 : ℝ))) =
        Real.sqrt (tableBoundSHW 1 1) := by
    rw [show (1 / (2 * (1 : ℝ))) = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hwt_nn, hwt, hfr]
    have hprod := exampleSignal_moment_prod (M := F) (by rw [hb1]; norm_num) 0 one_pos
    dsimp only at hprod
    rw [h0_eq, hb1] at hprod
    exact congrArg Real.sqrt hprod
  have hrhs_ft :
      2 * Real.pi *
          (weightedMoment2p ω 1 0 f) ^ (1 / (2 * (1 : ℝ))) *
          (momentP (2 * 1) 0 (𝓕 (f : ℝ → ℂ))) ^ (1 / (2 * (1 : ℝ))) =
        Real.sqrt (tableBoundSHW 1 1) := by
    have hred := (olct_hpw_2p_fourier_reduction_eq (p := 1) le_rfl ω 0 0 f).2
    simp only [Nat.cast_one] at hred
    rw [← hred, mul_zero, hrhs_olct]
  have hlt := exampleShwBound_lt_sqrt_tableBoundSHW one_ne_zero one_pos hh_norm
  rw [hlow_ft, hrhs_ft, hlow_olct, hrhs_olct]
  exact ⟨hlt, hlt⟩

end Section3Counterexamples

end Papers.arxiv_2507_00010

end
