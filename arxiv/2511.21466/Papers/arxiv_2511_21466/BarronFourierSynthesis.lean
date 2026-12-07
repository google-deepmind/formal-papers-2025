module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William De Deyn, Michael Herty, Giovanni
   Samaey, "Mean-Field Model for Two-Layer Neural Networks Trained with Consensus-Based
   Optimization", arXiv:2511.21466 (v3), https://arxiv.org/abs/2511.21466. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2511_21466.BarronSpace

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Fourier Synthesis and ReLU–Taylor Integral Representation on $[0, 1]^d$

This module develops the radian Fourier synthesis, dominated-convergence gradient identity,
second-order ReLU–Taylor integral representation, and branch Barron-norm estimate used to prove the
Fourier upper bound on the Barron norm from Section 2 of De Deyn, Herty, and Samaey,
*Mean-Field Model for Two-Layer Neural Networks Trained with Consensus-Based Optimization*
(`arXiv:2511.21466v3`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `fourierSynth`, `integrable_fourierSynth_integrand`, `fourierSynth_eq_integral_re`,
  `hasGradientAt_fourierSynth`, `gradient_eq_of_eqOn_unitCube`.
* `relu_taylor_exp_re`, `fourierL1`, `fourierW`, `fourierB`, `fourierPhi`, `norm_le_fourierL1`,
  `barronNormOn_fourier_branch`.

## Source correspondence

* `main.tex`:
  * Section 2, Fourier bound (unnumbered display after `\eqref{intro:barron_norm}`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2511_21466

/-! ### Fourier Synthesis, Gradient, and ReLU–Taylor Branches -/

section FourierSynthesis

/-- Real-valued radian Fourier synthesis
$x \mapsto \mathrm{Re} \int_{\mathbb{R}^d} e^{i \langle \omega, x \rangle} G(\omega) \, d\omega$.
-/
def fourierSynth {d : ℕ} (G : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ ω : EuclideanSpace ℝ (Fin d), Complex.exp (Complex.I * (⟪ω, x⟫ : ℂ)) * G ω).re

theorem fourierSynth_def {d : ℕ} (G : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fourierSynth G x =
      (∫ ω : EuclideanSpace ℝ (Fin d), Complex.exp (Complex.I * (⟪ω, x⟫ : ℂ)) * G ω).re := rfl

private lemma norm_exp_I_mul_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I r

private lemma hasDerivAt_exp_I_mul_re (a : ℝ) (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Complex.exp (Complex.I * ((a * s : ℝ) : ℂ)) * c).re)
      ((Complex.I * (a : ℂ) * Complex.exp (Complex.I * ((a * t : ℝ) : ℂ)) * c).re) t := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ Complex.I * ((a * s : ℝ) : ℂ)) (Complex.I * (a : ℂ)) t :=
    ((by simpa using (hasDerivAt_id t).const_mul a :
      HasDerivAt (fun s : ℝ ↦ a * s) a t).ofReal_comp).const_mul Complex.I
  have hre : HasDerivAt (fun s : ℝ ↦ (Complex.exp (Complex.I * ((a * s : ℝ) : ℂ)) * c).re)
      ((Complex.exp (Complex.I * ((a * t : ℝ) : ℂ)) * (Complex.I * (a : ℂ)) * c).re) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd1.cexp.mul_const c)
  rwa [show Complex.exp (Complex.I * ((a * t : ℝ) : ℂ)) * (Complex.I * (a : ℂ)) * c =
      Complex.I * (a : ℂ) * Complex.exp (Complex.I * ((a * t : ℝ) : ℂ)) * c by ring] at hre

/-- Integrability of the Fourier synthesis integrand for integrable `G`. -/
theorem integrable_fourierSynth_integrand {d : ℕ} {G : EuclideanSpace ℝ (Fin d) → ℂ}
    (hG : Integrable G) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (Complex.I * (⟪ω, x⟫ : ℂ)) * G ω) := by
  refine hG.norm.mono' ?_ (ae_of_all _ fun ω ↦ by rw [norm_mul, norm_exp_I_mul_ofReal, one_mul])
  exact (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.inner continuous_const)))).aestronglyMeasurable.mul hG.aestronglyMeasurable

/-- Real part commutes with the Bochner integral in `fourierSynth`. -/
theorem fourierSynth_eq_integral_re {d : ℕ} {G : EuclideanSpace ℝ (Fin d) → ℂ}
    (hG : Integrable G) (x : EuclideanSpace ℝ (Fin d)) :
    fourierSynth G x =
      ∫ ω : EuclideanSpace ℝ (Fin d), (Complex.exp (Complex.I * (⟪ω, x⟫ : ℂ)) * G ω).re := by
  rw [fourierSynth_def]
  exact (Complex.reCLM.integral_comp_comm (integrable_fourierSynth_integrand hG x)).symm

/-- Differentiation under the integral sign for `fourierSynth G`. -/
theorem hasGradientAt_fourierSynth {d : ℕ} {G : EuclideanSpace ℝ (Fin d) → ℂ}
    (hG : Integrable G) (hG1 : Integrable (fun ω : EuclideanSpace ℝ (Fin d) ↦ ‖ω‖ * ‖G ω‖))
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fourierSynth G)
      (∫ ω : EuclideanSpace ℝ (Fin d),
        (Complex.I * Complex.exp (Complex.I * (⟪ω, x⟫ : ℂ)) * G ω).re • ω) x := by
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ω ↦ (Complex.exp (Complex.I * (⟪ω, y⟫ : ℂ)) * G ω).re
  let coeff : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ω ↦ (Complex.I * Complex.exp (Complex.I * (⟪ω, y⟫ : ℂ)) * G ω).re
  let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun y ω ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (coeff y ω • ω)
  have hF_eq : fourierSynth G = fun y ↦ ∫ ω, F y ω := funext (fourierSynth_eq_integral_re hG)
  have hdiff : ∀ ω y, HasFDerivAt (fun z ↦ F z ω) (F' y ω) y := fun ω y ↦ by
    have h1 := (hasDerivAt_exp_I_mul_re 1 (G ω) ⟪ω, y⟫).comp_hasFDerivAt y
      (innerSL ℝ ω).hasFDerivAt
    convert h1 using 1
    · ext z; simp [F]
    · ext v; simp [F', coeff, InnerProductSpace.toDual_apply_apply, mul_comm]
  have hcoeff_meas : AEStronglyMeasurable (coeff x) volume :=
    (Complex.continuous_re.comp ((continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_fst.inner continuous_const))))).mul continuous_snd)).comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk hG.aestronglyMeasurable)
  have hvec_meas : AEStronglyMeasurable (fun ω ↦ coeff x ω • ω) volume :=
    hcoeff_meas.smul aestronglyMeasurable_id
  have hF'_meas : AEStronglyMeasurable (F' x) volume :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp_aestronglyMeasurable
      hvec_meas
  have hcoeff_bd : ∀ ω y, |coeff y ω| ≤ ‖G ω‖ := fun ω y ↦
    (Complex.abs_re_le_norm _).trans (by
      rw [norm_mul, norm_mul, Complex.norm_I, norm_exp_I_mul_ofReal, one_mul, one_mul])
  have hbd : ∀ᵐ ω, ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))), ‖F' y ω‖ ≤ ‖ω‖ * ‖G ω‖ :=
    ae_of_all _ fun ω y _ ↦ by
      simp only [F', LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs]
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hcoeff_bd ω y) (norm_nonneg ω)
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) volume :=
    Filter.Eventually.of_forall fun y ↦
      Complex.reCLM.continuous.comp_aestronglyMeasurable
        (integrable_fourierSynth_integrand hG y).aestronglyMeasurable
  have hF_int : Integrable (F x) volume :=
    Complex.reCLM.integrable_comp (integrable_fourierSynth_integrand hG x)
  have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem hF_meas hF_int
    hF'_meas hbd hG1 (ae_of_all _ fun ω y _ ↦ hdiff ω y)
  have hvec_int : Integrable (fun ω ↦ coeff x ω • ω) volume :=
    hG1.mono' hvec_meas (ae_of_all _ fun ω ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left (hcoeff_bd ω x) (norm_nonneg ω))
  let toDualCLM := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap
  have hcomm := toDualCLM.integral_comp_comm hvec_int
  rw [hasGradientAt_iff_hasFDerivAt, hF_eq]
  change HasFDerivAt (fun y ↦ ∫ ω, F y ω) (toDualCLM (∫ ω, coeff x ω • ω)) x
  rw [← hcomm]; exact hfderiv

/-- Functions agreeing on `[0, 1]^d` and differentiable at `0` have equal gradients at `0`. -/
theorem gradient_eq_of_eqOn_unitCube {d : ℕ} {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₁ : DifferentiableAt ℝ g₁ 0) (hg₂ : DifferentiableAt ℝ g₂ 0)
    (heq : Set.EqOn g₁ g₂ (unitCube d)) : gradient g₁ 0 = gradient g₂ 0 := by
  ext j
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  have hline : HasDerivAt (fun t : ℝ ↦ t • e) e 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
  have hder : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, DifferentiableAt ℝ g 0 →
      HasDerivAt (fun t : ℝ ↦ g (t • e)) ⟪gradient g 0, e⟫ 0 := fun g hg ↦ by
    have hfd : HasFDerivAt g
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient g 0)) ((0 : ℝ) • e) := by
      rw [zero_smul]; exact hg.hasGradientAt.hasFDerivAt
    have hc := hfd.comp_hasDerivAt 0 hline
    rwa [InnerProductSpace.toDual_apply_apply] at hc
  have hev : (fun t : ℝ ↦ g₁ (t • e)) =ᶠ[𝓝[>] (0 : ℝ)] fun t ↦ g₂ (t • e) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    refine heq fun k ↦ ?_
    by_cases hkj : k = j
    · subst hkj; simp [e, ht.1.le, ht.2.le]
    · simp [e, hkj]
  have h0eq : g₁ ((0 : ℝ) • e) = g₂ ((0 : ℝ) • e) := by
    rw [zero_smul]; exact heq (zero_mem_unitCube d)
  have h1w := (hder g₁ hg₁).hasDerivWithinAt (s := Ioi 0)
  have h2w := (hder g₂ hg₂).hasDerivWithinAt (s := Ioi 0) |>.congr_of_eventuallyEq hev h0eq
  have heq_inner : ⟪gradient g₁ 0, e⟫ = ⟪gradient g₂ 0, e⟫ :=
    (h1w.derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ))).symm.trans
      (h2w.derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ)))
  rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right] at heq_inner
  simpa using heq_inner

private lemma relu_taylor_exp_re_nonneg (a : ℝ) (c : ℂ) {z u : ℝ}
    (hz0 : 0 ≤ z) (hzu : z ≤ u) (hu1 : u ≤ 1) :
    (∫ t in Icc (0 : ℝ) 1,
      (if t ≤ u then -(a ^ 2) * (Complex.exp (Complex.I * ((a * t : ℝ) : ℂ)) * c).re else 0) *
        Real.relu (z - t)) =
      ((Complex.exp (Complex.I * ((a * z : ℝ) : ℂ)) - 1 -
        Complex.I * ((a * z : ℝ) : ℂ)) * c).re := by
  let h : ℝ → ℝ := fun t ↦ (Complex.exp (Complex.I * ((a * t : ℝ) : ℂ)) * c).re
  let h' : ℝ → ℝ := fun t ↦
    (Complex.I * (a : ℂ) * Complex.exp (Complex.I * ((a * t : ℝ) : ℂ)) * c).re
  have hh_deriv : ∀ t, HasDerivAt h (h' t) t := hasDerivAt_exp_I_mul_re a c
  have hh'_deriv : ∀ t, HasDerivAt h' (-(a ^ 2) * h t) t := fun t ↦ by
    have hd := hasDerivAt_exp_I_mul_re a (Complex.I * (a : ℂ) * c) t
    have hfn : h' = fun s ↦ (Complex.exp (Complex.I * ((a * s : ℝ) : ℂ)) *
        (Complex.I * (a : ℂ) * c)).re := funext fun s ↦ by simp only [h']; congr 1; ring
    rw [hfn]; convert hd using 1
    have hmul : Complex.I * (a : ℂ) * Complex.exp (Complex.I * ((a * t : ℝ) : ℂ)) *
        (Complex.I * (a : ℂ) * c) =
        ((-(a ^ 2) : ℝ) : ℂ) * (Complex.exp (Complex.I * ((a * t : ℝ) : ℂ)) * c) := by
      push_cast
      linear_combination (a : ℂ) ^ 2 * Complex.exp (Complex.I * (a * t : ℂ)) * c * Complex.I_sq
    rw [hmul, Complex.re_ofReal_mul]
  have hu0 : 0 ≤ u := hz0.trans hzu
  have h1eq : (∫ t in Icc (0 : ℝ) 1, (if t ≤ u then -(a ^ 2) * h t else 0) * Real.relu (z - t)) =
      ∫ t in (0 : ℝ)..u, (-(a ^ 2) * h t) * Real.relu (z - t) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hu0,
      ← Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right hu1),
      ← MeasureTheory.setIntegral_indicator measurableSet_Ioc]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    by_cases htu : t ≤ u
    · rw [Set.indicator_of_mem (show t ∈ Ioc (0 : ℝ) u from ⟨ht.1, htu⟩)]
      simp only [htu, ↓reduceIte]
    · simp only [Set.indicator_of_notMem (fun h' : t ∈ Ioc (0 : ℝ) u ↦ htu h'.2),
        htu, ↓reduceIte, zero_mul]
  have hcont_h : Continuous h := continuous_iff_continuousAt.mpr fun t ↦ (hh_deriv t).continuousAt
  have hcont : Continuous (fun t ↦ (-(a ^ 2) * h t) * Real.relu (z - t)) :=
    (continuous_const.mul hcont_h).mul
      (Real.continuous_relu.comp (continuous_const.sub continuous_id))
  rw [h1eq, ← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 z) (hcont.intervalIntegrable z u)]
  have htail : ∫ t in z..u, (-(a ^ 2) * h t) * Real.relu (z - t) = 0 := by
    rw [← intervalIntegral.integral_zero (a := z) (b := u)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hzu] at ht; rw [Real.relu_of_nonpos (by linarith [ht.1]), mul_zero]
  rw [htail, add_zero]
  have hmain : ∫ t in (0 : ℝ)..z, (-(a ^ 2) * h t) * Real.relu (z - t) =
      ∫ t in (0 : ℝ)..z, (z - t) * (-(a ^ 2) * h t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hz0] at ht; rw [Real.relu_of_nonneg (by linarith [ht.2]), mul_comm]
  have hH : ∀ t ∈ Set.uIcc (0 : ℝ) z,
      HasDerivAt (fun s ↦ (z - s) * h' s + h s) ((z - t) * (-(a ^ 2) * h t)) t := fun t _ ↦ by
    have hd := (((hasDerivAt_const t z).sub (hasDerivAt_id t)).mul (hh'_deriv t)).add (hh_deriv t)
    convert hd using 1
    · ext s; simp
    · simp
  have hint_main : IntervalIntegrable (fun t ↦ (z - t) * (-(a ^ 2) * h t)) volume 0 z :=
    ((continuous_const.sub continuous_id).mul (continuous_const.mul hcont_h)).intervalIntegrable 0 z
  rw [hmain, intervalIntegral.integral_eq_sub_of_hasDerivAt hH hint_main]
  have hrhs : h z - h 0 - h' 0 * z =
      ((Complex.exp (Complex.I * ((a * z : ℝ) : ℂ)) - 1 -
        Complex.I * ((a * z : ℝ) : ℂ)) * c).re := by
    simp only [h, h', mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul]
    rw [show (Complex.exp (Complex.I * ((a * z : ℝ) : ℂ)) - 1 -
          Complex.I * ((a * z : ℝ) : ℂ)) * c =
        Complex.exp (Complex.I * ((a * z : ℝ) : ℂ)) * c - c - (z : ℂ) * (Complex.I * (a : ℂ) * c)
      by push_cast; ring]
    simp [mul_comm]
  linarith

/-- Two-sided ReLU–Taylor integral identity for $\mathrm{Re}(e^{i a z} - 1 - i a z) c$. -/
theorem relu_taylor_exp_re (a : ℝ) (c : ℂ) {z u_p u_m : ℝ}
    (hp1 : u_p ≤ 1) (hm1 : u_m ≤ 1) (hz_lo : -u_m ≤ z) (hz_hi : z ≤ u_p) :
    (∫ t in Icc (0 : ℝ) 1,
      (if t ≤ u_p then -(a ^ 2) * (Complex.exp (Complex.I * ((a * t : ℝ) : ℂ)) * c).re else 0) *
        Real.relu (z - t)) +
    (∫ t in Icc (0 : ℝ) 1,
      (if t ≤ u_m then -(a ^ 2) * (Complex.exp (Complex.I * (((-a) * t : ℝ) : ℂ)) * c).re
        else 0) * Real.relu (-z - t)) =
      ((Complex.exp (Complex.I * ((a * z : ℝ) : ℂ)) - 1 -
        Complex.I * ((a * z : ℝ) : ℂ)) * c).re := by
  rcases le_total 0 z with hz0 | hz0
  · have h2 : (∫ t in Icc (0 : ℝ) 1,
        (if t ≤ u_m then -(a ^ 2) * (Complex.exp (Complex.I * (((-a) * t : ℝ) : ℂ)) * c).re
          else 0) * Real.relu (-z - t)) = 0 :=
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
        rw [Real.relu_of_nonpos (by linarith [ht.1]), mul_zero]
    rw [h2, add_zero]; exact relu_taylor_exp_re_nonneg a c hz0 hz_hi hp1
  · have h1 : (∫ t in Icc (0 : ℝ) 1,
        (if t ≤ u_p then -(a ^ 2) * (Complex.exp (Complex.I * ((a * t : ℝ) : ℂ)) * c).re else 0) *
          Real.relu (z - t)) = 0 :=
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
        rw [Real.relu_of_nonpos (by linarith [ht.1]), mul_zero]
    rw [h1, zero_add]
    simpa only [neg_sq, neg_mul_neg] using
      relu_taylor_exp_re_nonneg (-a) c (z := -z) (u := u_m) (by linarith) (by linarith) hm1

/-- $\ell^1$-norm $\sum_{j=1}^d |\omega_j|$ on $\mathbb{R}^d$. -/
def fourierL1 {d : ℕ} (ω : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ j : Fin d, |ω.ofLp j|

theorem fourierL1_def {d : ℕ} (ω : EuclideanSpace ℝ (Fin d)) :
    fourierL1 ω = ∑ j : Fin d, |ω.ofLp j| := rfl

/-- Normalized direction vector $s \cdot \omega / \|\omega\|_1$ for the Fourier ReLU branch. -/
def fourierW {d : ℕ} (s : ℝ) (y : EuclideanSpace ℝ (Fin d) × ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  if fourierL1 y.1 = 0 then 0 else s • (fourierL1 y.1)⁻¹ • y.1

theorem fourierW_def {d : ℕ} (s : ℝ) (y : EuclideanSpace ℝ (Fin d) × ℝ) :
    fourierW s y = if fourierL1 y.1 = 0 then 0 else s • (fourierL1 y.1)⁻¹ • y.1 := rfl

/-- Negative threshold bias $-t$ for the Fourier ReLU branch. -/
def fourierB {d : ℕ} (y : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  if fourierL1 y.1 = 0 then 0 else -y.2

theorem fourierB_def {d : ℕ} (y : EuclideanSpace ℝ (Fin d) × ℝ) :
    fourierB y = if fourierL1 y.1 = 0 then 0 else -y.2 := rfl

/-- Integrand density of the positive/negative Fourier ReLU–Taylor branch. -/
def fourierPhi {d : ℕ} (G : EuclideanSpace ℝ (Fin d) → ℂ) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  if fourierL1 y.1 = 0 then 0
  else if y.2 ≤ u y.1 / fourierL1 y.1 then
    -(fourierL1 y.1 ^ 2) *
      (Complex.exp (Complex.I * ((s * fourierL1 y.1 * y.2 : ℝ) : ℂ)) * G y.1).re
  else 0

theorem fourierPhi_def {d : ℕ} (G : EuclideanSpace ℝ (Fin d) → ℂ) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d) × ℝ) :
    fourierPhi G s u y =
      if fourierL1 y.1 = 0 then 0
      else if y.2 ≤ u y.1 / fourierL1 y.1 then
        -(fourierL1 y.1 ^ 2) *
          (Complex.exp (Complex.I * ((s * fourierL1 y.1 * y.2 : ℝ) : ℂ)) * G y.1).re
      else 0 := rfl

/-- Euclidean norm is dominated by the $\ell^1$-norm on `EuclideanSpace ℝ (Fin d)`. -/
theorem norm_le_fourierL1 {d : ℕ} (ω : EuclideanSpace ℝ (Fin d)) : ‖ω‖ ≤ fourierL1 ω := by
  have h0 : 0 ≤ fourierL1 ω := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsq : ‖ω‖ ^ 2 ≤ fourierL1 ω ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin d, ‖ω.ofLp j‖ ^ 2
        = ∑ j : Fin d, |ω.ofLp j| * |ω.ofLp j| :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq]
      _ ≤ ∑ j : Fin d, |ω.ofLp j| * fourierL1 ω :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun k : Fin d ↦ |ω.ofLp k|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)) (abs_nonneg _)
      _ = fourierL1 ω ^ 2 := by rw [← Finset.sum_mul, fourierL1, sq]
  nlinarith [norm_nonneg ω]

/-- Barron membership and norm bound for a single Fourier ReLU–Taylor branch on `[0, 1]^d`. -/
theorem barronNormOn_fourier_branch {d : ℕ} {G : EuclideanSpace ℝ (Fin d) → ℂ}
    (hG0 : Integrable G)
    (hG2 : Integrable (fun ω : EuclideanSpace ℝ (Fin d) ↦ fourierL1 ω ^ 2 * ‖G ω‖))
    (s : ℝ) (hs : |s| = 1) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cont : Continuous u)
    (hu0 : ∀ ω, 0 ≤ u ω) (hu_le : ∀ ω, u ω ≤ fourierL1 ω) :
    let ν : Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
      volume.prod (volume.restrict (Icc (0 : ℝ) 1))
    let r : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ ∫ y, fourierPhi G s u y * Real.relu (⟪fourierW s y, x⟫ + fourierB y) ∂ν
    MemBarronOn (unitCube d) r ∧
      barronNormOn (unitCube d) r ≤
        2 * ∫ ω, (if fourierL1 ω = 0 then 0 else u ω / fourierL1 ω) *
          (fourierL1 ω ^ 2 * ‖G ω‖) ∧
      (∀ x ∈ unitCube d,
        Integrable (fun y ↦ fourierPhi G s u y * Real.relu (⟪fourierW s y, x⟫ + fourierB y)) ν) ∧
      Integrable (fun ω ↦
        (if fourierL1 ω = 0 then 0 else u ω / fourierL1 ω) * (fourierL1 ω ^ 2 * ‖G ω‖)) := by
  intro ν r
  have hl1_cont : Continuous (fourierL1 (d := d)) := continuous_finsetSum Finset.univ fun j _ ↦
    continuous_abs.comp ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))
  have hl1_nn : ∀ ω : EuclideanSpace ℝ (Fin d), 0 ≤ fourierL1 ω :=
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hw_meas : Measurable (fourierW (d := d) s) := Measurable.ite
    (measurableSet_eq_fun (hl1_cont.measurable.comp measurable_fst) measurable_const)
    measurable_const
    (((hl1_cont.measurable.comp measurable_fst).inv.smul measurable_fst).const_smul s)
  have hb_meas : Measurable (fourierB (d := d)) := Measurable.ite
    (measurableSet_eq_fun (hl1_cont.measurable.comp measurable_fst) measurable_const)
    measurable_const measurable_snd.neg
  have hb1 : ∀ y : EuclideanSpace ℝ (Fin d) × ℝ, y.2 ∈ Icc (0 : ℝ) 1 → |fourierB y| ≤ 1 := by
    intro y ht; dsimp only [fourierB]; split_ifs
    · simp
    · rw [abs_neg, abs_of_nonneg ht.1]; exact ht.2
  have hG_fst : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) × ℝ ↦ G y.1) ν :=
    hG0.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hS_meas : MeasurableSet
      {y : EuclideanSpace ℝ (Fin d) × ℝ | fourierL1 y.1 ≠ 0 ∧ y.2 ≤ u y.1 / fourierL1 y.1} :=
    (measurableSet_eq_fun (hl1_cont.measurable.comp measurable_fst) measurable_const).compl.inter
      (measurableSet_le measurable_snd
        ((hu_cont.measurable.comp measurable_fst).div (hl1_cont.measurable.comp measurable_fst)))
  have hφ_meas : AEStronglyMeasurable (fourierPhi G s u) ν := by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) × ℝ ↦
        Complex.exp (Complex.I * ((s * fourierL1 y.1 * y.2 : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.mul (hl1_cont.comp continuous_fst)).mul continuous_snd)))
    have h1 : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) × ℝ ↦
        -(fourierL1 y.1 ^ 2) *
          (Complex.exp (Complex.I * ((s * fourierL1 y.1 * y.2 : ℝ) : ℂ)) * G y.1).re) ν :=
      ((hl1_cont.pow 2).neg.comp continuous_fst).aestronglyMeasurable.mul
        (Complex.continuous_re.comp_aestronglyMeasurable (hcont.aestronglyMeasurable.mul hG_fst))
    have hEq : fourierPhi G s u =
        {y | fourierL1 y.1 ≠ 0 ∧ y.2 ≤ u y.1 / fourierL1 y.1}.indicator (fun y ↦
          -(fourierL1 y.1 ^ 2) *
            (Complex.exp (Complex.I * ((s * fourierL1 y.1 * y.2 : ℝ) : ℂ)) * G y.1).re) := by
      ext y; simp only [fourierPhi, Set.indicator_apply, Set.mem_ofPred_eq]
      by_cases h0 : fourierL1 y.1 = 0 <;> by_cases hle : y.2 ≤ u y.1 / fourierL1 y.1 <;>
        simp [h0, hle]
    rw [hEq]; exact h1.indicator hS_meas
  have hae_t : ∀ᵐ y : EuclideanSpace ℝ (Fin d) × ℝ ∂ν, y.2 ∈ Icc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  have hl1_w : ∀ y, fourierL1 (fourierW s y) ≤ 1 := fun y ↦ by
    dsimp only [fourierW]; split_ifs with h
    · simp [fourierL1]
    · have hpos : 0 < ∑ j : Fin d, |y.1.ofLp j| := by
        simpa only [fourierL1] using lt_of_le_of_ne (hl1_nn y.1) (Ne.symm h)
      rw [fourierL1] at h
      simp only [fourierL1, PiLp.smul_apply, smul_eq_mul, abs_mul, hs, one_mul,
        abs_of_pos (inv_pos.mpr hpos), ← Finset.mul_sum]
      exact (inv_mul_cancel₀ h).le
  have hdom_int :
      Integrable (fun y : EuclideanSpace ℝ (Fin d) × ℝ ↦ 2 * (fourierL1 y.1 ^ 2 * ‖G y.1‖)) ν :=
    (hG2.const_mul 2).comp_fst (μ := volume) (ν := volume.restrict (Icc (0 : ℝ) 1))
  have hφ_bd : ∀ y, |fourierPhi G s u y| ≤ fourierL1 y.1 ^ 2 * ‖G y.1‖ := fun y ↦ by
    dsimp only [fourierPhi]; split_ifs
    · rw [abs_zero]; positivity
    · rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
      refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (sq_nonneg _)
      rw [norm_mul, norm_exp_I_mul_ofReal, one_mul]
    · rw [abs_zero]; positivity
  have h2φ_int : Integrable (fun y ↦ 2 * |fourierPhi G s u y|) ν :=
    hdom_int.mono' (aestronglyMeasurable_const.mul hφ_meas.norm) (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hφ_bd y) (by norm_num))
  let Z : ℝ := ∫ y, 2 * |fourierPhi G s u y| ∂ν
  have hZ0 : 0 ≤ Z := integral_nonneg fun _ ↦ by positivity
  have hbarron : MemBarronOn (unitCube d) r ∧ barronNormOn (unitCube d) r ≤ Z := by
    rcases eq_or_lt_of_le hZ0 with hZz | hZpos
    · have hae0 : ∀ᵐ y ∂ν, 2 * |fourierPhi G s u y| = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) h2φ_int).mp hZz.symm
      have hr0 : Set.EqOn r 0 (unitCube d) := fun x _ ↦ by
        rw [show r x = ∫ y, fourierPhi G s u y * Real.relu (⟪fourierW s y, x⟫ + fourierB y) ∂ν
          from rfl, Pi.zero_apply]
        refine integral_eq_zero_of_ae (hae0.mono fun y hy ↦ ?_)
        have hφ0 : fourierPhi G s u y = 0 := abs_eq_zero.mp (by linarith)
        simp [hφ0]
      exact ⟨by rw [memBarronOn_def, barronENormOn_congr hr0]; exact memBarronOn_zero _,
        by rw [barronNormOn_congr hr0, barronNormOn_zero]; exact hZ0⟩
    · let p : EuclideanSpace ℝ (Fin d) × ℝ → ℝ≥0∞ :=
        fun y ↦ ENNReal.ofReal (2 * |fourierPhi G s u y| / Z)
      have hp_meas : AEMeasurable p ν :=
        (h2φ_int.div_const Z).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      let P : Measure (EuclideanSpace ℝ (Fin d) × ℝ) := ν.withDensity p
      have hP_prob : IsProbabilityMeasure P := ⟨by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal (h2φ_int.div_const Z)
            (ae_of_all _ fun _ ↦ by positivity),
          integral_div, div_self hZpos.ne', ENNReal.ofReal_one]⟩
      let φm := hφ_meas.mk (fourierPhi G s u)
      have hφm_meas : Measurable φm := hφ_meas.measurable_mk
      let sgn : ℝ → ℝ := fun t ↦ if t < 0 then -1 else 1
      have hsgn_abs : ∀ t : ℝ, |sgn t| = 1 := fun t ↦ by dsimp only [sgn]; split_ifs <;> norm_num
      have hsgn_mul : ∀ t : ℝ, sgn t * |t| = t := fun t ↦ by
        dsimp only [sgn]; split_ifs with h
        · rw [abs_of_neg h]; ring
        · rw [abs_of_nonneg (not_lt.mp h)]; ring
      let Θ : EuclideanSpace ℝ (Fin d) × ℝ → ParamSpace d := fun y ↦
        if φm y = 0 ∨ y.2 ∉ Icc (0 : ℝ) 1 then 0
        else paramMk (fourierW s y) (fourierB y) (sgn (φm y) * (Z / 2))
      have hΘ_meas : Measurable Θ := Measurable.ite
        ((measurableSet_eq_fun hφm_meas measurable_const).union
          (measurable_snd measurableSet_Icc).compl)
        measurable_const ((measurable_paramMk d).comp (hw_meas.prodMk (hb_meas.prodMk
          ((Measurable.ite (measurableSet_lt hφm_meas measurable_const)
            measurable_const measurable_const).mul measurable_const))))
      have hΘ_bd : ∀ y, ‖Θ y‖ ≤ 2 + Z / 2 := fun y ↦ by
        dsimp only [Θ]; split_ifs with h
        · simp; linarith
        · push Not at h
          calc ‖paramMk (fourierW s y) (fourierB y) (sgn (φm y) * (Z / 2))‖
              ≤ ‖fourierW s y‖ + |fourierB y| + |sgn (φm y) * (Z / 2)| := norm_paramMk_le _ _ _
            _ ≤ 1 + 1 + 1 * (Z / 2) := by
                rw [abs_mul, hsgn_abs, abs_of_pos (by linarith : 0 < Z / 2)]
                gcongr
                · exact (norm_le_fourierL1 (fourierW s y)).trans (hl1_w y)
                · exact hb1 y h.2
            _ = 2 + Z / 2 := by ring
      have hΘ_memLp : MemLp Θ 2 P :=
        MemLp.of_bound hΘ_meas.aestronglyMeasurable (2 + Z / 2) (ae_of_all _ hΘ_bd)
      obtain ⟨μ, hμ_eq⟩ := TauCeti.exists_coe_eq_map_of_memLp
        (ν := (⟨P, hP_prob⟩ : ProbabilityMeasure _)) hΘ_memLp
      have hcost_le : ∀ y, neuronBarronCost (Θ y) ≤ Z := fun y ↦ by
        dsimp only [Θ]; split_ifs with h
        · rw [neuronBarronCost_zero]; exact hZpos.le
        · push Not at h
          rw [neuronBarronCost_paramMk, abs_mul, hsgn_abs, one_mul,
            abs_of_pos (by linarith : 0 < Z / 2)]
          have hwl1 : ∑ j : Fin d, |(fourierW s y).ofLp j| ≤ 1 := hl1_w y
          have hc2 : (∑ j : Fin d, |(fourierW s y).ofLp j|) + |fourierB y| ≤ 2 := by
            linarith [hb1 y h.2]
          nlinarith
      have hsupp :
          ∀ θ ∈ ((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)).support,
          neuronBarronCost θ ≤ Z := by
        have hcl : IsClosed {θ : ParamSpace d | neuronBarronCost θ ≤ Z} :=
          isClosed_le (continuous_neuronBarronCost d) continuous_const
        have hsub : ((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)).support ⊆
            {θ : ParamSpace d | neuronBarronCost θ ≤ Z} := by
          refine Measure.support_subset_of_isClosed hcl ?_
          rw [hμ_eq, mem_ae_iff, Measure.map_apply hΘ_meas hcl.isOpen_compl.measurableSet]
          have : Θ ⁻¹' {θ : ParamSpace d | neuronBarronCost θ ≤ Z}ᶜ = ∅ :=
            Set.eq_empty_of_forall_notMem fun y hy ↦ hy (hcost_le y)
          simp [this]
        exact fun θ hθ ↦ hsub hθ
      have hrep : RepresentsOn (unitCube d) Real.relu μ r := fun x _ ↦ by
        rw [meanFieldNet_def, hμ_eq,
          integral_map hΘ_meas.aemeasurable
            (continuous_neuronEval_param Real.continuous_relu x).aestronglyMeasurable,
          ProbabilityMeasure.coe_mk,
          integral_withDensity_eq_integral_toReal_smul₀ hp_meas
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (by
          filter_upwards [hφ_meas.ae_eq_mk, hae_t] with y hy ht
          simp only [p, smul_eq_mul,
            ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * |fourierPhi G s u y| / Z)]
          dsimp only [Θ]; split_ifs with h
          · rw [neuronEval_zero_param, mul_zero]
            have hφ0 : φm y = 0 := h.resolve_right (not_not.mpr ht)
            dsimp only [φm] at hφ0
            rw [hy, hφ0, zero_mul]
          · rw [neuronEval_paramMk, hy]
            have hcancel : 2 * |φm y| / Z * (sgn (φm y) * (Z / 2)) = φm y := by
              calc 2 * |φm y| / Z * (sgn (φm y) * (Z / 2))
                  = (sgn (φm y) * |φm y|) * (Z / Z) := by ring
                _ = φm y := by rw [hsgn_mul, div_self hZpos.ne', mul_one]
            rw [← mul_assoc, hcancel])
      exact ⟨memBarronOn_of_representsOn hrep hsupp,
        barronNormOn_le_of_representsOn hrep hZ0 hsupp⟩
  let ubox : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun y ↦
    if fourierL1 y.1 = 0 then 0
    else if y.2 ≤ u y.1 / fourierL1 y.1 then 2 * (fourierL1 y.1 ^ 2 * ‖G y.1‖) else 0
  have hubox_int : Integrable ubox ν := by
    have hEq : ubox = {y | fourierL1 y.1 ≠ 0 ∧ y.2 ≤ u y.1 / fourierL1 y.1}.indicator
        (fun y ↦ 2 * (fourierL1 y.1 ^ 2 * ‖G y.1‖)) := by
      ext y; simp only [ubox, Set.indicator_apply, Set.mem_ofPred_eq]
      by_cases h0 : fourierL1 y.1 = 0 <;> by_cases hle : y.2 ≤ u y.1 / fourierL1 y.1 <;>
        simp [h0, hle]
    rw [hEq]; exact hdom_int.indicator hS_meas
  have hZ_le : Z ≤ 2 * ∫ ω,
      (if fourierL1 ω = 0 then 0 else u ω / fourierL1 ω) * (fourierL1 ω ^ 2 * ‖G ω‖) := by
    calc Z ≤ ∫ y, ubox y ∂ν := by
          refine integral_mono_ae h2φ_int hubox_int (ae_of_all _ fun y ↦ ?_)
          dsimp only [fourierPhi, ubox]; split_ifs
          · simp
          · have hre : |(Complex.exp (Complex.I * ((s * fourierL1 y.1 * y.2 : ℝ) : ℂ)) *
                G y.1).re| ≤ ‖G y.1‖ := (Complex.abs_re_le_norm _).trans (by
              rw [norm_mul, norm_exp_I_mul_ofReal, one_mul])
            rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
            nlinarith [sq_nonneg (fourierL1 y.1), norm_nonneg (G y.1)]
          · simp
      _ = ∫ ω, (∫ t in Icc (0 : ℝ) 1, ubox (ω, t)) := integral_prod ubox hubox_int
      _ = 2 * ∫ ω,
            (if fourierL1 ω = 0 then 0 else u ω / fourierL1 ω) * (fourierL1 ω ^ 2 * ‖G ω‖) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          dsimp only [ubox]; split_ifs with h
          · simp
          · have hpos : 0 < fourierL1 ω := lt_of_le_of_ne (hl1_nn ω) (Ne.symm h)
            have hu0' : 0 ≤ u ω / fourierL1 ω := div_nonneg (hu0 ω) hpos.le
            have hu1' : u ω / fourierL1 ω ≤ 1 := (div_le_one hpos).mpr (hu_le ω)
            have hstep : (∫ t in Ioc (0 : ℝ) 1,
                if t ≤ u ω / fourierL1 ω then 2 * (fourierL1 ω ^ 2 * ‖G ω‖) else 0) =
                ∫ t in Ioc (0 : ℝ) 1,
                  (Ioc (0 : ℝ) (u ω / fourierL1 ω)).indicator
                    (fun _ ↦ 2 * (fourierL1 ω ^ 2 * ‖G ω‖)) t :=
              MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
                by_cases htu : t ≤ u ω / fourierL1 ω
                · rw [Set.indicator_of_mem (show t ∈ Ioc (0 : ℝ) (u ω / fourierL1 ω) from
                      ⟨ht.1, htu⟩)]; simp [htu]
                · rw [Set.indicator_of_notMem (fun h' : t ∈ Ioc (0 : ℝ) (u ω / fourierL1 ω) ↦
                      htu h'.2)]; simp [htu]
            rw [MeasureTheory.integral_Icc_eq_integral_Ioc, hstep,
              MeasureTheory.setIntegral_indicator measurableSet_Ioc,
              Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right hu1'),
              setIntegral_const, Real.volume_real_Ioc_of_le hu0', sub_zero, smul_eq_mul]
            ring
  have hf_int : ∀ x ∈ unitCube d,
      Integrable (fun y ↦ fourierPhi G s u y * Real.relu (⟪fourierW s y, x⟫ + fourierB y)) ν :=
    fun x hx ↦ by
      refine h2φ_int.mono' (hφ_meas.mul (Real.continuous_relu.measurable.comp
        (((continuous_id.inner continuous_const).measurable.comp hw_meas).add
          hb_meas)).aestronglyMeasurable) ?_
      filter_upwards [hae_t] with y ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.relu_nonneg _)]
      have hrelu_le : Real.relu (⟪fourierW s y, x⟫ + fourierB y) ≤ 2 := by
        calc Real.relu (⟪fourierW s y, x⟫ + fourierB y)
            ≤ |⟪fourierW s y, x⟫| + |fourierB y| := (Real.relu_le_abs _).trans (abs_add_le _ _)
          _ ≤ fourierL1 (fourierW s y) + |fourierB y| := by
              gcongr
              rw [EuclideanSpace.inner_eq_star_dotProduct]
              simp only [star_trivial, dotProduct]
              calc |∑ j : Fin d, x.ofLp j * (fourierW s y).ofLp j|
                  ≤ ∑ j : Fin d, |(fourierW s y).ofLp j| * |x.ofLp j| :=
                    (Finset.abs_sum_le_sum_abs _ _).trans_eq
                      (Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, mul_comm])
                _ ≤ ∑ j : Fin d, |(fourierW s y).ofLp j| * 1 := Finset.sum_le_sum fun j _ ↦
                    mul_le_mul_of_nonneg_left (unitCube_abs_le_one hx j) (abs_nonneg _)
                _ = fourierL1 (fourierW s y) := by simp [fourierL1]
          _ ≤ 2 := by linarith [hl1_w y, hb1 y ht]
      nlinarith [abs_nonneg (fourierPhi G s u y)]
  have hu_int : Integrable (fun ω ↦
      (if fourierL1 ω = 0 then 0 else u ω / fourierL1 ω) * (fourierL1 ω ^ 2 * ‖G ω‖)) := by
    refine hG2.mono' ((Measurable.ite (measurableSet_eq_fun hl1_cont.measurable measurable_const)
      measurable_const (hu_cont.measurable.div hl1_cont.measurable)).aestronglyMeasurable.mul
      hG2.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    split_ifs with h
    · simp only [zero_mul, norm_zero]; positivity
    · have hpos : 0 < fourierL1 ω := lt_of_le_of_ne (hl1_nn ω) (Ne.symm h)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (hu0 ω) hpos.le)
        (mul_nonneg (sq_nonneg _) (norm_nonneg _)))]
      exact mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (norm_nonneg _))
        ((div_le_one hpos).mpr (hu_le ω))
  exact ⟨hbarron.1, hbarron.2.trans hZ_le, hf_int, hu_int⟩

end FourierSynthesis

end Papers.arxiv_2511_21466
