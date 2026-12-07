module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Vrabel, "Piecewise Linear
   Approximation and PID Control Optimization for Nonlinear Systems", arXiv:2501.00820,
   https://arxiv.org/abs/2501.00820. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Papers.arxiv_2501_00820.Preliminaries
import PaperLib.Analysis.LaplaceTransform.AbelianTheorem
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Complex.LaplaceTransform

/-!
# One-Sided Laplace Transform on Exponentially Bounded Functions

Formalizes the Section 5 Laplace-transform remark (`ms.tex`, lines 488–528) and the Section 7
uniform-convergence interchange (`ms.tex`, lines 767–768) from `arXiv:2501.00820`:
integrability and holomorphy on right half-planes `{s : ℂ | r < s.re}` under exponential growth
bounds `|g(t)| ≤ K exp(r t)`, linearity and constant evaluation, first- and higher-order derivative
rules via integration by parts, the Initial-Value Theorem along the positive real axis
(Equation (4)), and uniform convergence of Laplace transforms on right half-planes.

## Main declarations

- `laplaceTransform`, `integrableOn_laplace_of_expBound`, `differentiableOn_laplace_of_expBound`,
  `laplaceTransform_const`, `laplaceTransform_deriv`, `laplaceTransform_iteratedDeriv`,
  `tendsto_mul_laplaceTransform_atTop`, `tendstoUniformlyOn_laplaceTransform_halfPlane`,
  `tendsto_laplaceTransform_of_tendstoUniformlyOn`.

## Source correspondence

- `ms.tex`, Section 5 Remark 2 (lines 488–528), Equation (4), and Section 7 (lines 767–768).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Interval NNReal Topology

namespace Papers.arxiv_2501_00820

/-! ### 1. One-Sided Laplace Transform on Exponentially Bounded Functions -/

section LaplaceTransform

/-- One-sided Laplace transform `\mathcal{L}_-[g](s) = ∫_{0^-}^\infty g(t) e^{-s t} dt`. -/
@[expose] def laplaceTransform (g : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ici (0 : ℝ), (g t : ℂ) * Complex.exp (-s * t)

theorem laplaceTransform_def (g : ℝ → ℝ) (s : ℂ) :
    laplaceTransform g s = ∫ t in Ici (0 : ℝ), (g t : ℂ) * Complex.exp (-s * t) := rfl

theorem laplaceTransform_eq_Ioi (g : ℝ → ℝ) (s : ℂ) :
    laplaceTransform g s = ∫ t in Ioi (0 : ℝ), (g t : ℂ) * Complex.exp (-s * t) :=
  integral_Ici_eq_integral_Ioi

theorem laplaceTransform_congr_Ici {g₁ g₂ : ℝ → ℝ} (h : ∀ t ≥ 0, g₁ t = g₂ t) (s : ℂ) :
    laplaceTransform g₁ s = laplaceTransform g₂ s :=
  setIntegral_congr_fun measurableSet_Ici fun t ht ↦ by simp [h t ht]

private lemma cexp_neg_ofReal_mul (r t : ℝ) :
    Complex.exp (-(r : ℂ) * t) = ((Real.exp (-r * t) : ℝ) : ℂ) := by
  rw [show (-(r : ℂ) * (t : ℂ)) = ((-r * t : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]

private lemma laplace_shift_integrand (g : ℝ → ℝ) (r : ℝ) (s : ℂ) (t : ℝ) :
    (Complex.exp (-(r : ℂ) * t) * (g t : ℂ)) * Complex.exp (-(s - (r : ℂ)) * t) =
      (g t : ℂ) * Complex.exp (-s * t) := by
  calc (Complex.exp (-(r : ℂ) * t) * (g t : ℂ)) * Complex.exp (-(s - (r : ℂ)) * t)
      = (g t : ℂ) * (Complex.exp (-(r : ℂ) * t) * Complex.exp (-(s - (r : ℂ)) * t)) := by ring
    _ = (g t : ℂ) * Complex.exp (-(r : ℂ) * t + -(s - (r : ℂ)) * t) := by
        rw [← Complex.exp_add]
    _ = (g t : ℂ) * Complex.exp (-s * t) := by congr 2; ring

private lemma norm_exp_shift_mul_le {g : ℝ → ℝ} {r K : ℝ}
    (hK : ∀ t ≥ 0, |g t| ≤ K * Real.exp (r * t)) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    ‖Complex.exp (-(r : ℂ) * t) * (g t : ℂ)‖ ≤ K := by
  rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Complex.ofReal_re,
    Complex.norm_real, Real.norm_eq_abs]
  calc Real.exp (-r * t) * |g t| ≤ Real.exp (-r * t) * (K * Real.exp (r * t)) :=
        mul_le_mul_of_nonneg_left (hK t ht) (Real.exp_pos _).le
    _ = K * Real.exp (-r * t + r * t) := by rw [mul_left_comm, ← Real.exp_add]
    _ = K := by rw [← add_mul, neg_add_cancel, zero_mul, Real.exp_zero, mul_one]

/-- Exponential growth `|g(t)| ≤ K exp(r t)` on `[0, ∞)` ensures integrability of the Laplace
integrand on `[0, ∞)` whenever `r < s.re`. -/
theorem integrableOn_laplace_of_expBound {g : ℝ → ℝ} {r : ℝ} {s : ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ici 0)))
    (hbound : ∃ K : ℝ, ∀ t ≥ 0, |g t| ≤ K * Real.exp (r * t)) (hs : r < s.re) :
    IntegrableOn (fun t : ℝ ↦ (g t : ℂ) * Complex.exp (-s * t)) (Ici 0) := by
  obtain ⟨K, hK⟩ := hbound
  let f : ℝ → ℂ := fun t ↦ Complex.exp (-(r : ℂ) * t) * (g t : ℂ)
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ici 0)) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-(r : ℂ) * t)).aestronglyMeasurable.mul
      (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hg)
  have hint := TauCeti.integrableOn_mul_cexp_neg_mul hf_meas
    (fun t ht ↦ norm_exp_shift_mul_le hK ht) (by simp [sub_pos.mpr hs] : 0 < (s - (r : ℂ)).re)
  exact hint.congr_fun (fun t _ ↦ laplace_shift_integrand g r s t) measurableSet_Ici

/-- Holomorphy of the one-sided Laplace transform on `{s : ℂ | r < s.re}` under exponential
growth `|g(t)| ≤ K exp(r t)` on `[0, ∞)`. -/
theorem differentiableOn_laplace_of_expBound {g : ℝ → ℝ} {r : ℝ}
    (hbound : ∃ K : ℝ, ∀ t ≥ 0, |g t| ≤ K * Real.exp (r * t)) :
    DifferentiableOn ℂ (laplaceTransform g) {s : ℂ | r < s.re} := by
  obtain ⟨K, hK⟩ := hbound
  let f : ℝ → ℂ := fun t ↦ Complex.exp (-(r : ℂ) * t) * (g t : ℂ)
  have hdiff := TauCeti.differentiableOn_integral_mul_cexp_neg_mul (f := f) (M := K)
    fun t ht ↦ norm_exp_shift_mul_le hK ht
  have hsub : DifferentiableOn ℂ (fun s : ℂ ↦ s - (r : ℂ)) {s : ℂ | r < s.re} :=
    (differentiable_id.sub (differentiable_const _)).differentiableOn
  refine (hdiff.comp hsub fun s hs ↦ by simpa [sub_pos] using hs).congr fun s _ ↦ ?_
  exact setIntegral_congr_fun measurableSet_Ici fun t _ ↦ (laplace_shift_integrand g r s t).symm

/-- Integrability of the Laplace integrand for a function continuous on `[0, ∞)` with exponential
growth `|g(t)| ≤ K exp(r t)`. -/
theorem integrableOn_laplace_of_continuousOn {g : ℝ → ℝ} {r : ℝ} {s : ℂ}
    (hg : ContinuousOn g (Ici 0)) (hbound : ∃ K : ℝ, ∀ t ≥ 0, |g t| ≤ K * Real.exp (r * t))
    (hs : r < s.re) :
    IntegrableOn (fun t : ℝ ↦ (g t : ℂ) * Complex.exp (-s * t)) (Ici 0) :=
  integrableOn_laplace_of_expBound (hg.aestronglyMeasurable measurableSet_Ici) hbound hs

@[simp]
theorem laplaceTransform_zero (s : ℂ) : laplaceTransform (fun _ ↦ (0 : ℝ)) s = 0 := by
  simp [laplaceTransform]

/-- Laplace transform of a constant function `t ↦ b`: equals `b / s` for `0 < s.re`. -/
theorem laplaceTransform_const (b : ℝ) {s : ℂ} (hs : 0 < s.re) :
    laplaceTransform (fun _ ↦ b) s = (b : ℂ) / s := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  rw [laplaceTransform_eq_Ioi, integral_const_mul]
  let F : ℝ → ℂ := fun t ↦ (-s)⁻¹ * Complex.exp (-s * t)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (Complex.exp (-s * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -s * (x : ℂ)) (-s) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-s)
    convert h1.cexp.const_mul (-s)⁻¹ using 1
    field_simp [hs0]
  have hint_cexp : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t)) (Ioi 0) := by
    have h1 := (TauCeti.integrableOn_mul_cexp_neg_mul (f := fun _ : ℝ ↦ (1 : ℂ)) (M := 1)
      aestronglyMeasurable_const (fun _ _ ↦ by simp) hs).mono_set Ioi_subset_Ici_self
    simpa only [one_mul] using h1
  have htend : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun t : ℝ ↦ ‖F t‖) = fun t : ℝ ↦ ‖(-s)⁻¹‖ * Real.exp (-s.re * t) := by
      ext t; rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
    rw [hnorm]
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hs))).const_mul ‖(-s)⁻¹‖
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_cexp htend]
  simp [F, div_eq_mul_inv]

theorem laplaceTransform_add {g₁ g₂ : ℝ → ℝ} {s : ℂ}
    (h₁ : IntegrableOn (fun t : ℝ ↦ (g₁ t : ℂ) * Complex.exp (-s * t)) (Ici 0))
    (h₂ : IntegrableOn (fun t : ℝ ↦ (g₂ t : ℂ) * Complex.exp (-s * t)) (Ici 0)) :
    laplaceTransform (fun t ↦ g₁ t + g₂ t) s = laplaceTransform g₁ s + laplaceTransform g₂ s := by
  simp only [laplaceTransform]; rw [← integral_add h₁ h₂]
  exact setIntegral_congr_fun measurableSet_Ici fun t _ ↦ by push_cast; ring

theorem laplaceTransform_sub {g₁ g₂ : ℝ → ℝ} {s : ℂ}
    (h₁ : IntegrableOn (fun t : ℝ ↦ (g₁ t : ℂ) * Complex.exp (-s * t)) (Ici 0))
    (h₂ : IntegrableOn (fun t : ℝ ↦ (g₂ t : ℂ) * Complex.exp (-s * t)) (Ici 0)) :
    laplaceTransform (fun t ↦ g₁ t - g₂ t) s = laplaceTransform g₁ s - laplaceTransform g₂ s := by
  simp only [laplaceTransform]; rw [← integral_sub h₁ h₂]
  exact setIntegral_congr_fun measurableSet_Ici fun t _ ↦ by push_cast; ring

@[simp]
theorem laplaceTransform_neg (g : ℝ → ℝ) (s : ℂ) :
    laplaceTransform (fun t ↦ -g t) s = -laplaceTransform g s := by
  simp only [laplaceTransform, Complex.ofReal_neg, neg_mul, integral_neg]

@[simp]
theorem laplaceTransform_smul (c : ℝ) (g : ℝ → ℝ) (s : ℂ) :
    laplaceTransform (fun t ↦ c * g t) s = (c : ℂ) * laplaceTransform g s := by
  simp only [laplaceTransform, Complex.ofReal_mul, mul_assoc, integral_const_mul]

private lemma integrableOn_finset_sum' {ι : Type*} (I : Finset ι) (f : ι → ℝ → ℂ)
    (s : Set ℝ) (hf : ∀ i ∈ I, IntegrableOn (f i) s) :
    IntegrableOn (fun t ↦ ∑ i ∈ I, f i t) s := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert a I ha ih =>
    have heq : (fun t ↦ ∑ i ∈ insert a I, f i t) = f a + fun t ↦ ∑ i ∈ I, f i t :=
      funext fun t ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a I)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem laplaceTransform_sum {ι : Type*} (I : Finset ι) (g : ι → ℝ → ℝ) {s : ℂ}
    (hg : ∀ i ∈ I, IntegrableOn (fun t : ℝ ↦ (g i t : ℂ) * Complex.exp (-s * t)) (Ici 0)) :
    laplaceTransform (fun t ↦ ∑ i ∈ I, g i t) s = ∑ i ∈ I, laplaceTransform (g i) s := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert a I ha ih =>
    rw [Finset.sum_insert ha]; simp only [Finset.sum_insert ha]
    have hsum_int : IntegrableOn
        (fun t : ℝ ↦ ((∑ i ∈ I, g i t : ℝ) : ℂ) * Complex.exp (-s * t)) (Ici 0) := by
      have heq : (fun t : ℝ ↦ ((∑ i ∈ I, g i t : ℝ) : ℂ) * Complex.exp (-s * t)) =
          fun t : ℝ ↦ ∑ i ∈ I, (g i t : ℂ) * Complex.exp (-s * t) := by
        ext t; simp [Finset.sum_mul]
      rw [heq]
      exact integrableOn_finset_sum' I (fun i t ↦ (g i t : ℂ) * Complex.exp (-s * t)) (Ici 0)
        fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [← ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi),
      ← laplaceTransform_add (hg a (Finset.mem_insert_self a I)) hsum_int]

/-- **First-derivative rule for the Laplace transform** (`HasDerivAt` version):
`\mathcal{L}_-[y'](s) = s \mathcal{L}_-[y](s) - y(0)` for `r < s.re`. -/
theorem laplaceTransform_deriv_of_hasDerivAt {y y' : ℝ → ℝ} {r : ℝ} {s : ℂ}
    (hy_cont : ContinuousOn y (Ici 0))
    (hy_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt y (y' t) t)
    (hy'_meas : AEStronglyMeasurable y' (volume.restrict (Ici 0)))
    (hy_exp : ∃ K : ℝ, ∀ t ≥ 0, |y t| ≤ K * Real.exp (r * t))
    (hy'_exp : ∃ K' : ℝ, ∀ t ≥ 0, |y' t| ≤ K' * Real.exp (r * t))
    (hr : r < s.re) :
    laplaceTransform y' s = s * laplaceTransform y s - (y 0 : ℂ) := by
  rcases hy_exp with ⟨K, hK⟩
  have hy_int := integrableOn_laplace_of_continuousOn hy_cont ⟨K, hK⟩ hr
  have hy'_int := integrableOn_laplace_of_expBound hy'_meas hy'_exp hr
  have hibp : ∀ T : ℝ, 0 ≤ T →
      (∫ t in (0 : ℝ)..T, (y' t : ℂ) * Complex.exp (-s * t)) =
        s * (∫ t in (0 : ℝ)..T, (y t : ℂ) * Complex.exp (-s * t)) - (y 0 : ℂ) +
          (y T : ℂ) * Complex.exp (-s * T) := fun T hT ↦ by
    let u : ℝ → ℂ := fun t ↦ (y t : ℂ)
    let u' : ℝ → ℂ := fun t ↦ (y' t : ℂ)
    let v : ℝ → ℂ := fun t ↦ Complex.exp (-s * t)
    let v' : ℝ → ℂ := fun t ↦ -s * Complex.exp (-s * t)
    have hu_cont : ContinuousOn u [[(0 : ℝ), T]] :=
      (Complex.ofRealCLM.continuous.comp_continuousOn hy_cont).mono
        (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self)
    have hu_d : ∀ t ∈ Ioo (min (0 : ℝ) T) (max (0 : ℝ) T), HasDerivAt u (u' t) t := fun t ht ↦ by
      rw [min_eq_left hT, max_eq_right hT] at ht
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hy_deriv t ht.1)
    have hv_d : ∀ t ∈ Ioo (min (0 : ℝ) T) (max (0 : ℝ) T), HasDerivAt v (v' t) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -s * (x : ℂ)) (-s) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-s)
      simpa [v, v', mul_comm] using h1.cexp
    have hu'_int : IntervalIntegrable u' volume 0 T := by
      rw [← TauCeti.intervalIntegrable_mul_cexp_neg_mul_iff (f := u') s,
        intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      exact hy'_int.mono_set (fun _ hx ↦ hx.1.le)
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hu_cont (by fun_prop : Continuous v).continuousOn hu_d hv_d hu'_int
      ((by fun_prop : Continuous v').intervalIntegrable 0 T)
    have hlhs : (∫ x in (0 : ℝ)..T, u x * v' x) =
        -s * ∫ x in (0 : ℝ)..T, (y x : ℂ) * Complex.exp (-s * x) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by dsimp only [u, v']; ring
    rw [hlhs, (show u 0 * v 0 = (y 0 : ℂ) by simp [u, v])] at hparts
    dsimp only [u, u', v] at hparts
    rw [neg_mul, neg_eq_iff_eq_neg] at hparts
    change (∫ x in (0 : ℝ)..T, (y' x : ℂ) * Complex.exp (-s * x)) =
      s * (∫ x in (0 : ℝ)..T, (y x : ℂ) * Complex.exp (-s * x)) - (y 0 : ℂ) +
        (y T : ℂ) * Complex.exp (-s * T)
    rw [hparts]
    ring
  have ht_y : Tendsto (fun T : ℝ ↦ s * (∫ t in (0 : ℝ)..T, (y t : ℂ) * Complex.exp (-s * t)) -
      (y 0 : ℂ)) atTop (𝓝 (s * laplaceTransform y s - (y 0 : ℂ))) := by
    have h1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
      (hy_int.mono_set Ioi_subset_Ici_self) tendsto_id
    rw [← integral_Ici_eq_integral_Ioi] at h1
    exact (h1.const_mul s).sub_const (y 0 : ℂ)
  have ht_y' : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, (y' t : ℂ) * Complex.exp (-s * t))
      atTop (𝓝 (laplaceTransform y' s)) := by
    have h1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
      (hy'_int.mono_set Ioi_subset_Ici_self) tendsto_id
    rwa [← integral_Ici_eq_integral_Ioi] at h1
  have ht_bd : Tendsto (fun T : ℝ ↦ (y T : ℂ) * Complex.exp (-s * T)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun T : ℝ ↦ max K 0 * Real.exp (-(s.re - r) * T)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (sub_pos.mpr hr)))).const_mul
        (max K 0)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with T hT
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, Complex.re_mul_ofReal,
      Complex.neg_re]
    calc |y T| * Real.exp (-s.re * T)
        ≤ (max K 0 * Real.exp (r * T)) * Real.exp (-s.re * T) := by
          gcongr; exact (hK T hT).trans (mul_le_mul_of_nonneg_right (le_max_left K 0)
            (Real.exp_pos _).le)
      _ = max K 0 * Real.exp (-(s.re - r) * T) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hrhs := ht_y.add ht_bd
  rw [add_zero] at hrhs
  exact tendsto_nhds_unique_of_eventuallyEq ht_y' hrhs
    (Eventually.mono (Ici_mem_atTop 0) fun T hT ↦ hibp T hT)

/-- First-derivative rule for the Laplace transform of a globally `C¹` function `y : ℝ → ℝ`. -/
theorem laplaceTransform_deriv {y : ℝ → ℝ} {r : ℝ} {s : ℂ} (hy : ContDiff ℝ 1 y)
    (hy_exp : ∃ K : ℝ, ∀ t ≥ 0, |y t| ≤ K * Real.exp (r * t))
    (hy'_exp : ∃ K' : ℝ, ∀ t ≥ 0, |deriv y t| ≤ K' * Real.exp (r * t)) (hr : r < s.re) :
    laplaceTransform (deriv y) s = s * laplaceTransform y s - (y 0 : ℂ) :=
  laplaceTransform_deriv_of_hasDerivAt hy.continuous.continuousOn
    (fun t _ ↦ (hy.differentiable one_ne_zero t).hasDerivAt)
    (hy.continuous_deriv le_rfl).aestronglyMeasurable hy_exp hy'_exp hr

/-- **Higher-derivative rule for the Laplace transform**: for `y ∈ C^k` whose derivatives up to
order `k` are exponentially bounded of order `r`, and `r < s.re`,
`\mathcal{L}_-[y^(k)](s) = s^k \mathcal{L}_-[y](s) - ∑ j < k, s^(k - 1 - j) y^(j)(0)`. -/
theorem laplaceTransform_iteratedDeriv {y : ℝ → ℝ} {k : ℕ} {r : ℝ} {s : ℂ}
    (hy : ContDiff ℝ k y)
    (hy_exp : ∀ j ≤ k, ∃ K : ℝ, ∀ t ≥ 0, |iteratedDeriv j y t| ≤ K * Real.exp (r * t))
    (hr : r < s.re) :
    laplaceTransform (iteratedDeriv k y) s =
      s ^ k * laplaceTransform y s -
        ∑ j ∈ Finset.range k, s ^ (k - 1 - j) * ((iteratedDeriv j y 0 : ℝ) : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hy_k : ContDiff ℝ k y := hy.of_le (by exact_mod_cast Nat.le_succ k)
    have hih := ih hy_k (fun j hj ↦ hy_exp j (hj.trans (Nat.le_succ k)))
    have hcd1 : ContDiff ℝ 1 (iteratedDeriv k y) := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun t ↦ hy.differentiable_iteratedDeriv k
        (by exact_mod_cast Nat.lt_succ_self k) t, ?_⟩
      rw [← iteratedDeriv_succ]
      exact hy.continuous_iteratedDeriv (k + 1) (by exact_mod_cast le_rfl)
    have hstep := laplaceTransform_deriv hcd1 (hy_exp k (Nat.le_succ k))
      (by simpa [← iteratedDeriv_succ] using hy_exp (k + 1) le_rfl) hr
    rw [← iteratedDeriv_succ] at hstep
    rw [hstep, hih, Finset.sum_range_succ, pow_succ']
    have hsum : s * ∑ j ∈ Finset.range k,
        s ^ (k - 1 - j) * ((iteratedDeriv j y 0 : ℝ) : ℂ) =
        ∑ j ∈ Finset.range k, s ^ (k - j) * ((iteratedDeriv j y 0 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hexp : 1 + (k - 1 - j) = k - j := by omega
      calc s * (s ^ (k - 1 - j) * ((iteratedDeriv j y 0 : ℝ) : ℂ))
          = (s ^ 1 * s ^ (k - 1 - j)) * ((iteratedDeriv j y 0 : ℝ) : ℂ) := by ring
        _ = s ^ (k - j) * ((iteratedDeriv j y 0 : ℝ) : ℂ) := by rw [← pow_add, hexp]
    have hcongr : ∑ j ∈ Finset.range k,
        s ^ (k + 1 - 1 - j) * ((iteratedDeriv j y 0 : ℝ) : ℂ) =
        ∑ j ∈ Finset.range k, s ^ (k - j) * ((iteratedDeriv j y 0 : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun j _ ↦ by simp only [Nat.add_sub_cancel]
    rw [mul_sub, ← mul_assoc, hsum, ← hcongr]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    ring

/-- Higher-derivative Laplace rule under zero initial conditions `y^(j)(0) = 0` for `j < k`. -/
theorem laplaceTransform_iteratedDeriv_eq_pow_mul {y : ℝ → ℝ} {k : ℕ} {r : ℝ} {s : ℂ}
    (hy : ContDiff ℝ k y)
    (hy0 : ∀ j : ℕ, j < k → iteratedDeriv j y 0 = 0)
    (hy_exp : ∀ j ≤ k, ∃ K : ℝ, ∀ t ≥ 0, |iteratedDeriv j y t| ≤ K * Real.exp (r * t))
    (hr : r < s.re) :
    laplaceTransform (iteratedDeriv k y) s = s ^ k * laplaceTransform y s := by
  rw [laplaceTransform_iteratedDeriv hy hy_exp hr]
  have hzero : ∑ j ∈ Finset.range k,
      s ^ (k - 1 - j) * ((iteratedDeriv j y 0 : ℝ) : ℂ) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [hy0 j (Finset.mem_range.mp hj)]
  rw [hzero, sub_zero]

/-- Real **Initial-Value Theorem**: for an exponentially bounded measurable function `g` with right
limit `y₀` at `0⁺`, `σ ∫_{0}^∞ e^{-σ t} g(t) dt → y₀` as `σ → +∞`. -/
theorem tendsto_mul_integral_exp_neg_mul_Ioi_atTop {g : ℝ → ℝ} {r y₀ : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_bound : ∃ K : ℝ, ∀ t > 0, |g t| ≤ K * Real.exp (r * t))
    (hg_lim : Tendsto g (𝓝[>] 0) (𝓝 y₀)) :
    Tendsto (fun σ : ℝ ↦ σ * ∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * g t) atTop (𝓝 y₀) := by
  obtain ⟨K, hK⟩ := hg_bound
  let r₀ : ℝ := max r 0
  have hr₀_nn : 0 ≤ r₀ := le_max_right r 0
  have hrr₀ : r ≤ r₀ := le_max_left r 0
  let C : ℝ := max K 0 + |y₀|
  have hC_nn : 0 ≤ C := add_nonneg (le_max_right K 0) (abs_nonneg y₀)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_mem⟩ := Metric.mem_nhdsWithin_iff.mp
    (hg_lim (Metric.closedBall_mem_nhds y₀ (half_pos hε)))
  have htail_lim : Tendsto
      (fun σ : ℝ ↦ (σ / (σ - r₀)) * C * Real.exp (-(σ - r₀) * δ)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun σ : ℝ ↦ σ / (σ - r₀)) atTop (𝓝 1) := by
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := r₀)).div_atTop tendsto_id)
      rw [sub_zero] at hsub
      have hinv : Tendsto (fun σ : ℝ ↦ (1 - r₀ / σ)⁻¹) atTop (𝓝 1) := by
        simpa using hsub.inv₀ one_ne_zero
      refine hinv.congr' ?_
      filter_upwards [Ioi_mem_atTop (max r₀ 0)] with σ hσ
      have hσ0 : σ ≠ 0 := (lt_of_le_of_lt (le_max_right r₀ 0) hσ).ne'
      have hσr : σ - r₀ ≠ 0 := sub_ne_zero.mpr (lt_of_le_of_lt (le_max_left r₀ 0) hσ).ne'
      field_simp [hσ0, hσr]
    have hexp : Tendsto (fun σ : ℝ ↦ Real.exp (-(σ - r₀) * δ)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
        (tendsto_atTop_add_const_right atTop (-r₀) tendsto_id)).atBot_mul_const hδ)
    simpa using (hdiv.mul_const C).mul hexp
  obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.mp htail_lim (ε / 2) (half_pos hε)
  refine ⟨max S₀ (r₀ + 1), fun σ hσ ↦ ?_⟩
  have hσ_r₀ : r₀ + 1 ≤ σ := le_trans (le_max_right _ _) hσ
  have hσ_pos : 0 < σ := by linarith
  have hσ_diff : 0 < σ - r₀ := by linarith
  have htail_lt : (σ / (σ - r₀)) * C * Real.exp (-(σ - r₀) * δ) < ε / 2 := by
    have h := hS₀ σ (le_trans (le_max_left _ _) hσ)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t)) (Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_neg_mul_Ioi hσ_pos
  have hint_exp_diff : IntegrableOn (fun t : ℝ ↦ Real.exp (-(σ - r₀) * t)) (Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_neg_mul_Ioi hσ_diff
  have hint_g : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * g t) (Ioi 0) := by
    have hg_bound' : ∀ t > 0, |Real.exp (-r₀ * t) * g t| ≤ max K 0 := fun t ht ↦ by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-r₀ * t) * |g t|
          ≤ Real.exp (-r₀ * t) * (max K 0 * Real.exp (r₀ * t)) :=
            mul_le_mul_of_nonneg_left ((hK t ht).trans (mul_le_mul (le_max_left K 0)
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrr₀ ht.le))
              (Real.exp_pos _).le (le_max_right K 0))) (Real.exp_pos _).le
        _ = max K 0 := by
            rw [mul_left_comm, ← Real.exp_add, ← add_mul, neg_add_cancel, zero_mul, Real.exp_zero,
              mul_one]
    have hm : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-r₀ * t) * g t)
        (volume.restrict (Ioi 0)) :=
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-r₀ * t)).aestronglyMeasurable.mul hg_meas
    exact (integrableOn_exp_neg_mul_mul_of_bound hm hg_bound' hσ_diff).congr_fun
      (fun t _ ↦ by dsimp only; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring)
      measurableSet_Ioi
  have hint_sub : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * (g t - y₀)) (Ioi 0) :=
    (hint_g.sub (hint_exp.mul_const y₀)).congr_fun (fun _ _ ↦ by
      dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hdiff_eq : σ * (∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * g t) - y₀ =
      σ * ∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * (g t - y₀) := by
    have hy₀_eq : y₀ = σ * ∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * y₀ := by
      rw [MeasureTheory.integral_mul_const,
        show (∫ t in Ioi (0 : ℝ), Real.exp (-σ * t)) = 1 / σ from by
          simpa only [neg_mul] using integral_exp_neg_mul_Ioi hσ_pos]
      field_simp [hσ_pos.ne']
    have hsub_int : (∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * (g t - y₀)) =
        (∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * g t) -
          ∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * y₀ := by
      rw [← MeasureTheory.integral_sub hint_g (hint_exp.mul_const y₀)]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    rw [hsub_int, mul_sub, ← hy₀_eq]
  let tail : ℝ → ℝ := (Ici δ).indicator fun t ↦ C * Real.exp (-(σ - r₀) * t)
  have hint_tail : IntegrableOn tail (Ioi 0) :=
    (hint_exp_diff.const_mul C).indicator measurableSet_Ici
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      ‖Real.exp (-σ * t) * (g t - y₀)‖ ≤ (ε / 2) * Real.exp (-σ * t) + tail t := fun t ht ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    by_cases htδ : t < δ
    · have hball : t ∈ Metric.ball 0 δ := by
        simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht] using htδ
      have hmem : |g t - y₀| ≤ ε / 2 := by
        simpa [Metric.mem_closedBall, Real.dist_eq] using hδ_mem ⟨hball, ht⟩
      have htail0 : tail t = 0 := Set.indicator_of_notMem (not_le.mpr htδ) _
      rw [htail0, add_zero, mul_comm]
      exact mul_le_mul_of_nonneg_right hmem (Real.exp_pos _).le
    · push Not at htδ
      have hg_le : |g t - y₀| ≤ C * Real.exp (r₀ * t) := by
        have h1 : 1 ≤ Real.exp (r₀ * t) := Real.one_le_exp (mul_nonneg hr₀_nn ht.le)
        calc |g t - y₀| ≤ |g t| + |y₀| := abs_sub (g t) y₀
          _ ≤ max K 0 * Real.exp (r₀ * t) + |y₀| * Real.exp (r₀ * t) := by
              refine add_le_add ?_ (le_mul_of_one_le_right (abs_nonneg y₀) h1)
              exact (hK t ht).trans (mul_le_mul (le_max_left K 0)
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrr₀ ht.le))
                (Real.exp_pos _).le (le_max_right K 0))
          _ = C * Real.exp (r₀ * t) := by dsimp only [C]; ring
      have htail1 : tail t = C * Real.exp (-(σ - r₀) * t) := Set.indicator_of_mem htδ _
      rw [htail1]
      calc Real.exp (-σ * t) * |g t - y₀|
          ≤ Real.exp (-σ * t) * (C * Real.exp (r₀ * t)) :=
            mul_le_mul_of_nonneg_left hg_le (Real.exp_pos _).le
        _ = C * Real.exp (-(σ - r₀) * t) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ (ε / 2) * Real.exp (-σ * t) + C * Real.exp (-(σ - r₀) * t) :=
            le_add_of_nonneg_left (mul_nonneg (half_pos hε).le (Real.exp_pos _).le)
  have htail_val : ∫ t in Ioi (0 : ℝ), tail t = C * Real.exp (-(σ - r₀) * δ) / (σ - r₀) := by
    dsimp only [tail]
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ici,
      Set.inter_eq_self_of_subset_right (Ici_subset_Ioi.mpr hδ),
      MeasureTheory.integral_Ici_eq_integral_Ioi, MeasureTheory.integral_const_mul,
      integral_exp_mul_Ioi (a := -(σ - r₀)) (neg_lt_zero.mpr hσ_diff) δ]
    field_simp [hσ_diff.ne']
  have hint_bound : (∫ t in Ioi (0 : ℝ), ‖Real.exp (-σ * t) * (g t - y₀)‖) ≤
      (ε / 2) * (1 / σ) + C * Real.exp (-(σ - r₀) * δ) / (σ - r₀) := by
    rw [← show (∫ t in Ioi (0 : ℝ), Real.exp (-σ * t)) = 1 / σ from by
        simpa only [neg_mul] using integral_exp_neg_mul_Ioi hσ_pos,
      ← MeasureTheory.integral_const_mul, ← htail_val,
      ← MeasureTheory.integral_add (hint_exp.const_mul (ε / 2)) hint_tail]
    exact MeasureTheory.integral_mono_ae hint_sub.norm
      ((hint_exp.const_mul (ε / 2)).add hint_tail)
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hpt))
  rw [Real.dist_eq, hdiff_eq, abs_mul, abs_of_pos hσ_pos, ← Real.norm_eq_abs]
  have hnorm_le := mul_le_mul_of_nonneg_left
    ((MeasureTheory.norm_integral_le_integral_norm _).trans hint_bound) hσ_pos.le
  have hcancel : σ * ((ε / 2) * (1 / σ)) = ε / 2 := by field_simp [hσ_pos.ne']
  have htail_mul : σ * (C * Real.exp (-(σ - r₀) * δ) / (σ - r₀)) =
      (σ / (σ - r₀)) * C * Real.exp (-(σ - r₀) * δ) := by ring
  rw [mul_add, hcancel, htail_mul] at hnorm_le
  linarith

/-- **Complex Initial-Value Theorem** for the one-sided Laplace transform:
`\lim_{σ → +∞} σ \mathcal{L}_-[g](σ) = y₀` when `g(t) → y₀` as `t → 0⁺`. -/
theorem tendsto_mul_laplaceTransform_atTop {g : ℝ → ℝ} {r y₀ : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ici 0)))
    (hg_bound : ∃ K : ℝ, ∀ t ≥ 0, |g t| ≤ K * Real.exp (r * t))
    (hg_lim : Tendsto g (𝓝[>] 0) (𝓝 y₀)) :
    Tendsto (fun σ : ℝ ↦ (σ : ℂ) * laplaceTransform g (σ : ℂ)) atTop (𝓝 (y₀ : ℂ)) := by
  obtain ⟨K, hK⟩ := hg_bound
  have hreal := tendsto_mul_integral_exp_neg_mul_Ioi_atTop (hg_meas.mono_set Ioi_subset_Ici_self)
    ⟨K, fun t ht ↦ hK t ht.le⟩ hg_lim
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).congr' ?_
  filter_upwards [Ioi_mem_atTop r] with σ hσ
  have hint := (integrableOn_laplace_of_expBound hg_meas ⟨K, hK⟩
    (s := (σ : ℂ)) (by simpa using hσ)).mono_set Ioi_subset_Ici_self
  have hint_real : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * g t) (Ioi 0) := by
    refine (Complex.reCLM.integrableOn_comp hint).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    have heq : (g t : ℂ) * Complex.exp (-(σ : ℂ) * t) =
        ((Real.exp (-σ * t) * g t : ℝ) : ℂ) := by
      rw [show -(σ : ℂ) * (t : ℂ) = ((-σ * t : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, ← Complex.ofReal_mul, mul_comm]
    dsimp only [Function.comp_def, Complex.reCLM_apply]
    rw [heq, Complex.ofReal_re]
  have hcomm := Complex.ofRealCLM.integral_comp_comm hint_real
  simp only [Complex.ofRealCLM_apply] at hcomm
  simp only [laplaceTransform_eq_Ioi]
  dsimp only [Function.comp_apply]
  rw [Complex.ofReal_mul]
  congr 1
  rw [← hcomm]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [cexp_neg_ofReal_mul σ t]
  push_cast; ring

/-- Initial-Value Theorem specialized to functions right-continuous at `0`. -/
theorem tendsto_mul_laplaceTransform_atTop_of_continuousWithinAt {g : ℝ → ℝ} {r : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ici 0)))
    (hg_bound : ∃ K : ℝ, ∀ t ≥ 0, |g t| ≤ K * Real.exp (r * t))
    (hg_cont : ContinuousWithinAt g (Ici 0) 0) :
    Tendsto (fun σ : ℝ ↦ (σ : ℂ) * laplaceTransform g (σ : ℂ)) atTop (𝓝 (g 0 : ℂ)) :=
  tendsto_mul_laplaceTransform_atTop hg_meas hg_bound (hg_cont.mono Ioi_subset_Ici_self)

/-- **Interchange of uniform limit and one-sided Laplace transform** (`ms.tex`, lines 767–768):
if `g_h h → g` uniformly on every `[0, T]` (`T ≥ 0`) and `|g_h h t| ≤ K exp(r t)` uniformly in `h`
on `[0, ∞)`, then `laplaceTransform (g_h h) → laplaceTransform g` uniformly on every closed right
half-plane `{s : ℂ | r' ≤ s.re}` with `r < r'`. -/
theorem tendstoUniformlyOn_laplaceTransform_halfPlane {g_h : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    {r r' : ℝ} (hrr' : r < r')
    (hg_meas : ∀ h, AEStronglyMeasurable (g_h h) (volume.restrict (Ici 0)))
    (hg_bound : ∃ K : ℝ, ∀ h, ∀ t ≥ 0, |g_h h t| ≤ K * Real.exp (r * t))
    (hg_conv : ∀ T ≥ 0, TendstoUniformlyOn g_h g atTop (Icc 0 T)) :
    TendstoUniformlyOn (fun h s ↦ laplaceTransform (g_h h) s) (laplaceTransform g) atTop
      {s : ℂ | r' ≤ s.re} := by
  obtain ⟨K, hK⟩ := hg_bound
  let K₀ : ℝ := max K 0
  have hK₀_nn : 0 ≤ K₀ := le_max_right K 0
  have hK_le : ∀ h, ∀ t ≥ 0, |g_h h t| ≤ K₀ * Real.exp (r * t) := fun h t ht ↦
    (hK h t ht).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (Real.exp_pos _).le)
  have hg_pt : ∀ t ≥ 0, Tendsto (fun h ↦ g_h h t) atTop (𝓝 (g t)) := fun t ht ↦
    (hg_conv t ht).tendsto_at (right_mem_Icc.mpr ht)
  have hg_bound_lim : ∀ t ≥ 0, |g t| ≤ K₀ * Real.exp (r * t) := fun t ht ↦
    le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (hg_pt t ht))
      (Eventually.of_forall fun h ↦ hK_le h t ht)
  have hg_meas_lim : AEStronglyMeasurable g (volume.restrict (Ici 0)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hg_meas
      ((ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ hg_pt t ht)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hdiff : 0 < r' - r := sub_pos.mpr hrr'
  have htail_lim : Tendsto (fun T : ℝ ↦ (2 * K₀ / (r' - r)) * Real.exp (-(r' - r) * T))
      atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hdiff))).const_mul (2 * K₀ / (r' - r))
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp htail_lim (ε / 2) (half_pos hε)
  let T : ℝ := max T₀ 0
  have hT_nn : 0 ≤ T := le_max_right T₀ 0
  have htail_lt : (2 * K₀ / (r' - r)) * Real.exp (-(r' - r) * T) < ε / 2 := by
    have h := hT₀ T (le_max_left T₀ 0)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  let MT : ℝ := max 1 (Real.exp (-r' * T))
  have hMT_pos : 0 < MT := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ : ℝ := (ε / 2) / (MT * (T + 1))
  have hδ : 0 < δ := by positivity
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hg_conv T hT_nn)) δ hδ] with h hh s hs
  have hs_gt : r < s.re := hrr'.trans_le hs
  have hi_h := integrableOn_laplace_of_expBound (hg_meas h) ⟨K₀, hK_le h⟩ hs_gt
  have hi_g := integrableOn_laplace_of_expBound hg_meas_lim ⟨K₀, hg_bound_lim⟩ hs_gt
  have hi_sub : IntegrableOn
      (fun t : ℝ ↦ (g_h h t : ℂ) * Complex.exp (-s * t) - (g t : ℂ) * Complex.exp (-s * t))
      (Ici 0) := hi_h.sub hi_g
  rw [dist_eq_norm, norm_sub_rev, laplaceTransform_def, laplaceTransform_def,
    ← integral_sub hi_h hi_g]
  have hi_norm : IntegrableOn
      (fun t : ℝ ↦ ‖(g_h h t : ℂ) * Complex.exp (-s * t) - (g t : ℂ) * Complex.exp (-s * t)‖)
      (Ici 0) := hi_sub.norm
  have hnorm_le : ‖∫ t in Ici (0 : ℝ),
      ((g_h h t : ℂ) * Complex.exp (-s * t) - (g t : ℂ) * Complex.exp (-s * t))‖ ≤
      (∫ t in Icc (0 : ℝ) T, ‖(g_h h t : ℂ) * Complex.exp (-s * t) -
          (g t : ℂ) * Complex.exp (-s * t)‖) +
        ∫ t in Ioi T, ‖(g_h h t : ℂ) * Complex.exp (-s * t) -
          (g t : ℂ) * Complex.exp (-s * t)‖ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    rw [← Icc_union_Ioi_eq_Ici hT_nn]
    exact setIntegral_union (Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt.mpr hx1.2 hx2)
      measurableSet_Ioi (hi_norm.mono_set Icc_subset_Ici_self)
      (hi_norm.mono_set fun x hx ↦ hT_nn.trans hx.le)
  have hIcc_lt : (∫ t in Icc (0 : ℝ) T, ‖(g_h h t : ℂ) * Complex.exp (-s * t) -
      (g t : ℂ) * Complex.exp (-s * t)‖) < ε / 2 := by
    have hpt : ∀ t ∈ Icc (0 : ℝ) T,
        ‖(g_h h t : ℂ) * Complex.exp (-s * t) - (g t : ℂ) * Complex.exp (-s * t)‖ ≤ δ * MT := by
      intro t ht
      have heq : (g_h h t : ℂ) * Complex.exp (-s * t) - (g t : ℂ) * Complex.exp (-s * t) =
          ((g_h h t - g t : ℝ) : ℂ) * Complex.exp (-s * t) := by push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
        Complex.re_mul_ofReal, Complex.neg_re]
      have hd : |g_h h t - g t| ≤ δ := by
        have h1 := hh t ht; rw [Real.dist_eq, abs_sub_comm] at h1; exact h1.le
      have hexp1 : Real.exp (-s.re * t) ≤ Real.exp (-r' * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs) ht.1)
      have hexp2 : Real.exp (-r' * t) ≤ MT := by
        by_cases hr' : 0 ≤ r'
        · exact (Real.exp_le_one_iff.mpr (by nlinarith [ht.1])).trans (le_max_left _ _)
        · push Not at hr'
          exact (Real.exp_le_exp.mpr (by nlinarith [ht.2])).trans (le_max_right _ _)
      exact mul_le_mul hd (hexp1.trans hexp2) (Real.exp_pos _).le hδ.le
    have hmono := setIntegral_mono_on (hi_norm.mono_set Icc_subset_Ici_self)
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc hpt
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hT_nn, sub_zero] at hmono
    have hstrict : T * (δ * MT) < (T + 1) * (δ * MT) :=
      mul_lt_mul_of_pos_right (lt_add_one T) (mul_pos hδ hMT_pos)
    have heq_eps : (T + 1) * (δ * MT) = ε / 2 := by
      dsimp only [δ]; field_simp [hMT_pos.ne', (by linarith : T + 1 ≠ 0)]
    linarith
  have hIoi_lt : (∫ t in Ioi T, ‖(g_h h t : ℂ) * Complex.exp (-s * t) -
      (g t : ℂ) * Complex.exp (-s * t)‖) < ε / 2 := by
    have hi_exp : IntegrableOn (fun t : ℝ ↦ (2 * K₀) * Real.exp (-(r' - r) * t)) (Ioi T) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hdiff) T).const_mul (2 * K₀)
    have hmono : (∫ t in Ioi T, ‖(g_h h t : ℂ) * Complex.exp (-s * t) -
        (g t : ℂ) * Complex.exp (-s * t)‖) ≤
        ∫ t in Ioi T, (2 * K₀) * Real.exp (-(r' - r) * t) := by
      refine integral_mono_ae (hi_norm.mono_set fun x hx ↦ hT_nn.trans hx.le) hi_exp
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦ ?_))
      dsimp only
      have ht0 : 0 ≤ t := hT_nn.trans ht.le
      have heq : (g_h h t : ℂ) * Complex.exp (-s * t) - (g t : ℂ) * Complex.exp (-s * t) =
          ((g_h h t - g t : ℝ) : ℂ) * Complex.exp (-s * t) := by push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
        Complex.re_mul_ofReal, Complex.neg_re]
      have hg_diff : |g_h h t - g t| ≤ 2 * K₀ * Real.exp (r * t) := by
        calc |g_h h t - g t| ≤ |g_h h t| + |g t| := abs_sub _ _
          _ ≤ K₀ * Real.exp (r * t) + K₀ * Real.exp (r * t) :=
              add_le_add (hK_le h t ht0) (hg_bound_lim t ht0)
          _ = 2 * K₀ * Real.exp (r * t) := by ring
      have hexp : Real.exp (-s.re * t) ≤ Real.exp (-r' * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs) ht0)
      calc |g_h h t - g t| * Real.exp (-s.re * t)
          ≤ (2 * K₀ * Real.exp (r * t)) * Real.exp (-r' * t) :=
            mul_le_mul hg_diff hexp (Real.exp_pos _).le (by positivity)
        _ = (2 * K₀) * Real.exp (-(r' - r) * t) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hval : (∫ t in Ioi T, (2 * K₀) * Real.exp (-(r' - r) * t)) =
        (2 * K₀ / (r' - r)) * Real.exp (-(r' - r) * T) := by
      rw [MeasureTheory.integral_const_mul,
        integral_exp_mul_Ioi (neg_lt_zero.mpr hdiff) T, neg_div_neg_eq]
      ring
    linarith
  linarith

/-- Pointwise convergence of one-sided Laplace transforms at `r < s.re` under compact-interval
uniform convergence and uniform exponential growth. -/
theorem tendsto_laplaceTransform_of_tendstoUniformlyOn {g_h : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    {r : ℝ} {s : ℂ} (hs : r < s.re)
    (hg_meas : ∀ h, AEStronglyMeasurable (g_h h) (volume.restrict (Ici 0)))
    (hg_bound : ∃ K : ℝ, ∀ h, ∀ t ≥ 0, |g_h h t| ≤ K * Real.exp (r * t))
    (hg_conv : ∀ T ≥ 0, TendstoUniformlyOn g_h g atTop (Icc 0 T)) :
    Tendsto (fun h ↦ laplaceTransform (g_h h) s) atTop (𝓝 (laplaceTransform g s)) :=
  (tendstoUniformlyOn_laplaceTransform_halfPlane hs hg_meas hg_bound hg_conv).tendsto_at
    (le_refl s.re)

end LaplaceTransform

end Papers.arxiv_2501_00820

end
