module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Barker, Le Xuan Dong, Vu Trong
   Luong, Nguyen Duong Toan, "Traveling waves in nonclassical diffusion equations",
   arXiv:2510.22349, https://arxiv.org/abs/2510.22349. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22349.DelayedCharacteristic
public import Papers.arxiv_2510_22349.UpperLowerSolutions

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Exp.Decay


/-!
# Piecewise Integration-by-Parts Identity for Third-Order Operator

Evaluates `∫ s, greenKernel c lam₁ lam₂ lam₃ (t - s) * diffOp c D β ϕ s` for piecewise-`C^3`
functions with a first-derivative jump at `0`, establishing the `+D G(t)` jump coefficient.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_22349

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Interval Topology

private noncomputable def antiderivKernel (c D lam : ℝ) (ψ : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.exp (-lam * s) *
    (c * iteratedDeriv 2 ψ s + (c * lam + D) * deriv ψ s +
      (c * lam ^ 2 + D * lam - c) * ψ s)

private lemma hasDerivAt_antiderivKernel {c D β lam : ℝ}
    (hroot : charPolyReal c D β lam = 0) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (s : ℝ) :
    HasDerivAt (antiderivKernel c D lam ψ) (Real.exp (-lam * s) * diffOp c D β ψ s) s := by
  have hd0 : HasDerivAt ψ (deriv ψ s) s := (hψ.differentiable (by norm_num) s).hasDerivAt
  have hd1 : HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ s) s := by
    have hcd1 : ContDiff ℝ 2 (deriv ψ) := ((contDiff_succ_iff_deriv (n := (2 : ℕ))).1 hψ).2.2
    have h := (hcd1.differentiable (by norm_num) s).hasDerivAt
    have h2 : deriv (deriv ψ) s = iteratedDeriv 2 ψ s := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact h2 ▸ h
  have hd2 : HasDerivAt (iteratedDeriv 2 ψ) (iteratedDeriv 3 ψ s) s := by
    have h := (hψ.differentiable_iteratedDeriv 2 (by norm_num) s).hasDerivAt
    rw [← iteratedDeriv_succ] at h
    exact h
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-lam * x)) (-lam * Real.exp (-lam * s)) s := by
    simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-lam)).exp
  have hpoly : HasDerivAt
      (fun x : ℝ ↦ c * iteratedDeriv 2 ψ x + (c * lam + D) * deriv ψ x +
        (c * lam ^ 2 + D * lam - c) * ψ x)
      (c * iteratedDeriv 3 ψ s + (c * lam + D) * iteratedDeriv 2 ψ s +
        (c * lam ^ 2 + D * lam - c) * deriv ψ s) s :=
    ((hd2.const_mul c).add (hd1.const_mul (c * lam + D))).add
      (hd0.const_mul (c * lam ^ 2 + D * lam - c))
  refine (hexp.mul hpoly).congr_deriv ?_
  rw [diffOp_apply]
  have hβ : β = c * lam ^ 3 + D * lam ^ 2 - c * lam := by
    simp only [charPolyReal_apply] at hroot
    linarith
  rw [hβ]
  ring

private lemma continuous_diffOp (c D β : ℝ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) :
    Continuous (diffOp c D β ψ) := by
  have heq : diffOp c D β ψ = fun s ↦
      c * iteratedDeriv 3 ψ s + D * iteratedDeriv 2 ψ s - c * deriv ψ s - β * ψ s :=
    funext fun s ↦ diffOp_apply c D β ψ s
  rw [heq]
  exact (((hψ.continuous_iteratedDeriv 3 le_rfl |>.const_mul c).add
    (hψ.continuous_iteratedDeriv 2 (by norm_num) |>.const_mul D)).sub
    (hψ.continuous_iteratedDeriv 1 (by norm_num) |>.congr
      (fun _ ↦ congrFun iteratedDeriv_one _) |>.const_mul c)).sub
    (hψ.continuous.const_mul β)

private lemma abs_lin4_le {a₁ a₂ a₃ a₄ x₁ x₂ x₃ x₄ M : ℝ}
    (h1 : |x₁| ≤ M) (h2 : |x₂| ≤ M) (h3 : |x₃| ≤ M) (h4 : |x₄| ≤ M) :
    |a₁ * x₁ + a₂ * x₂ - a₃ * x₃ - a₄ * x₄| ≤ (|a₁| + |a₂| + |a₃| + |a₄|) * M := by
  calc |a₁ * x₁ + a₂ * x₂ - a₃ * x₃ - a₄ * x₄|
      ≤ |a₁ * x₁ + a₂ * x₂ - a₃ * x₃| + |a₄ * x₄| := abs_sub _ _
    _ ≤ |a₁ * x₁ + a₂ * x₂| + |a₃ * x₃| + |a₄ * x₄| := by gcongr; exact abs_sub _ _
    _ ≤ |a₁ * x₁| + |a₂ * x₂| + |a₃ * x₃| + |a₄ * x₄| := by gcongr; exact abs_add_le _ _
    _ = |a₁| * |x₁| + |a₂| * |x₂| + |a₃| * |x₃| + |a₄| * |x₄| := by simp only [abs_mul]
    _ ≤ |a₁| * M + |a₂| * M + |a₃| * M + |a₄| * M := by gcongr
    _ = (|a₁| + |a₂| + |a₃| + |a₄|) * M := by ring

private lemma abs_lin3_le {a₁ a₂ a₃ x₁ x₂ x₃ M : ℝ}
    (h1 : |x₁| ≤ M) (h2 : |x₂| ≤ M) (h3 : |x₃| ≤ M) :
    |a₁ * x₁ + a₂ * x₂ + a₃ * x₃| ≤ (|a₁| + |a₂| + |a₃|) * M := by
  calc |a₁ * x₁ + a₂ * x₂ + a₃ * x₃|
      ≤ |a₁ * x₁ + a₂ * x₂| + |a₃ * x₃| := abs_add_le _ _
    _ ≤ |a₁ * x₁| + |a₂ * x₂| + |a₃ * x₃| := by gcongr; exact abs_add_le _ _
    _ = |a₁| * |x₁| + |a₂| * |x₂| + |a₃| * |x₃| := by simp only [abs_mul]
    _ ≤ |a₁| * M + |a₂| * M + |a₃| * M := by gcongr
    _ = (|a₁| + |a₂| + |a₃|) * M := by ring

private lemma integral_Iic_exp_mul_diffOp {c D β lam b : ℝ} (hlam : lam < 0)
    (hroot : charPolyReal c D β lam = 0) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ)
    {M : ℝ} (hM : ∀ s ≤ b, |ψ s| ≤ M ∧ |deriv ψ s| ≤ M ∧
      |iteratedDeriv 2 ψ s| ≤ M ∧ |iteratedDeriv 3 ψ s| ≤ M) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * s) * diffOp c D β ψ s) (Set.Iic b) ∧
    ∫ s : ℝ in Set.Iic b, Real.exp (-lam * s) * diffOp c D β ψ s =
      antiderivKernel c D lam ψ b := by
  have ha : 0 < -lam := neg_pos.2 hlam
  let M' : ℝ := (|c| + |D| + |c| + |β|) * M
  have hint : IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * s) * diffOp c D β ψ s) (Set.Iic b) := by
    refine ((integrableOn_exp_mul_Iic ha b).const_mul M').mono'
      ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_diffOp c D β hψ)).continuousOn).aestronglyMeasurable measurableSet_Iic)
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ ?_)
    have hsb := hM s (Set.mem_Iic.1 hs)
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, diffOp_apply]
    have hL := abs_lin4_le hsb.2.2.2 hsb.2.2.1 hsb.2.1 hsb.1 (a₁ := c) (a₂ := D) (a₃ := c)
      (a₄ := β)
    calc Real.exp (-lam * s) *
          |c * iteratedDeriv 3 ψ s + D * iteratedDeriv 2 ψ s - c * deriv ψ s - β * ψ s|
        ≤ Real.exp (-lam * s) * M' := by gcongr
      _ = M' * Real.exp (-lam * s) := by ring
  refine ⟨hint, ?_⟩
  have htend_int : Filter.Tendsto
      (fun a : ℝ ↦ ∫ s in a..b, Real.exp (-lam * s) * diffOp c D β ψ s)
      Filter.atBot (nhds (∫ s in Set.Iic b, Real.exp (-lam * s) * diffOp c D β ψ s)) :=
    intervalIntegral_tendsto_integral_Iic b hint tendsto_id
  have htend_anti : Filter.Tendsto
      (fun a : ℝ ↦ antiderivKernel c D lam ψ b - antiderivKernel c D lam ψ a)
      Filter.atBot (nhds (antiderivKernel c D lam ψ b - 0)) := by
    refine tendsto_const_nhds.sub ((tendsto_zero_iff_abs_tendsto_zero _).2 ?_)
    let C : ℝ := (|c| + |c * lam + D| + |c * lam ^ 2 + D * lam - c|) * M
    have hle : ∀ᶠ a in Filter.atBot, |antiderivKernel c D lam ψ a| ≤ C * Real.exp (-lam * a) := by
      filter_upwards [eventually_le_atBot b] with a hab
      have haM := hM a hab
      dsimp [antiderivKernel]
      rw [abs_mul, Real.abs_exp]
      have hpoly := abs_lin3_le haM.2.2.1 haM.2.1 haM.1
        (a₁ := c) (a₂ := c * lam + D) (a₃ := c * lam ^ 2 + D * lam - c)
      calc Real.exp (-lam * a) * |c * iteratedDeriv 2 ψ a + (c * lam + D) * deriv ψ a +
            (c * lam ^ 2 + D * lam - c) * ψ a|
          ≤ Real.exp (-lam * a) * C := by gcongr
        _ = C * Real.exp (-lam * a) := by ring
    have hlim : Filter.Tendsto (fun a : ℝ ↦ C * Real.exp (-lam * a)) Filter.atBot (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot ha)).const_mul C
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) hle hlim
  have heq_ev : (fun a : ℝ ↦ ∫ s in a..b, Real.exp (-lam * s) * diffOp c D β ψ s) =ᶠ[Filter.atBot]
      fun a : ℝ ↦ antiderivKernel c D lam ψ b - antiderivKernel c D lam ψ a := by
    filter_upwards [eventually_le_atBot b] with a _
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_antiderivKernel hroot hψ x)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_diffOp c D β hψ)).intervalIntegrable _ _)
  simpa using tendsto_nhds_unique (htend_int.congr' heq_ev) htend_anti

private lemma integral_Ioi_exp_mul_diffOp {c D β lam a : ℝ} (hlam : 0 < lam)
    (hroot : charPolyReal c D β lam = 0) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ)
    {M : ℝ} (hM : ∀ s ≥ a, |ψ s| ≤ M ∧ |deriv ψ s| ≤ M ∧
      |iteratedDeriv 2 ψ s| ≤ M ∧ |iteratedDeriv 3 ψ s| ≤ M) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * s) * diffOp c D β ψ s) (Set.Ioi a) ∧
    ∫ s : ℝ in Set.Ioi a, Real.exp (-lam * s) * diffOp c D β ψ s =
      -antiderivKernel c D lam ψ a := by
  let M' : ℝ := (|c| + |D| + |c| + |β|) * M
  have hint : IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * s) * diffOp c D β ψ s) (Set.Ioi a) := by
    refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hlam) a).const_mul M').mono'
      ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_diffOp c D β hψ)).continuousOn).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ ?_)
    have hsa := hM s (Set.mem_Ioi.1 hs).le
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, diffOp_apply]
    have hL := abs_lin4_le hsa.2.2.2 hsa.2.2.1 hsa.2.1 hsa.1 (a₁ := c) (a₂ := D) (a₃ := c)
      (a₄ := β)
    calc Real.exp (-lam * s) *
          |c * iteratedDeriv 3 ψ s + D * iteratedDeriv 2 ψ s - c * deriv ψ s - β * ψ s|
        ≤ Real.exp (-lam * s) * M' := by gcongr
      _ = M' * Real.exp (-lam * s) := by ring
  refine ⟨hint, ?_⟩
  have htend_int : Filter.Tendsto
      (fun b : ℝ ↦ ∫ s in a..b, Real.exp (-lam * s) * diffOp c D β ψ s)
      Filter.atTop (nhds (∫ s in Set.Ioi a, Real.exp (-lam * s) * diffOp c D β ψ s)) :=
    intervalIntegral_tendsto_integral_Ioi a hint tendsto_id
  have htend_anti : Filter.Tendsto
      (fun b : ℝ ↦ antiderivKernel c D lam ψ b - antiderivKernel c D lam ψ a)
      Filter.atTop (nhds (0 - antiderivKernel c D lam ψ a)) := by
    refine Filter.Tendsto.sub ?_ tendsto_const_nhds
    rw [tendsto_zero_iff_abs_tendsto_zero]
    let C : ℝ := (|c| + |c * lam + D| + |c * lam ^ 2 + D * lam - c|) * M
    have hle : ∀ᶠ b in Filter.atTop, |antiderivKernel c D lam ψ b| ≤ C * Real.exp (-lam * b) := by
      filter_upwards [eventually_ge_atTop a] with b hab
      have hbM := hM b hab
      dsimp [antiderivKernel]
      rw [abs_mul, Real.abs_exp]
      have hpoly := abs_lin3_le hbM.2.2.1 hbM.2.1 hbM.1
        (a₁ := c) (a₂ := c * lam + D) (a₃ := c * lam ^ 2 + D * lam - c)
      calc Real.exp (-lam * b) * |c * iteratedDeriv 2 ψ b + (c * lam + D) * deriv ψ b +
            (c * lam ^ 2 + D * lam - c) * ψ b|
          ≤ Real.exp (-lam * b) * C := by gcongr
        _ = C * Real.exp (-lam * b) := by ring
    have hlim : Filter.Tendsto (fun b : ℝ ↦ C * Real.exp (-lam * b)) Filter.atTop (nhds 0) := by
      have hexp : Filter.Tendsto (fun b : ℝ ↦ Real.exp (-lam * b)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hlam))
      simpa using hexp.const_mul C
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) hle hlim
  have heq_ev : (fun b : ℝ ↦ ∫ s in a..b, Real.exp (-lam * s) * diffOp c D β ψ s) =ᶠ[Filter.atTop]
      fun b : ℝ ↦ antiderivKernel c D lam ψ b - antiderivKernel c D lam ψ a := by
    filter_upwards [eventually_ge_atTop a] with b _
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_antiderivKernel hroot hψ x)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_diffOp c D β hψ)).intervalIntegrable _ _)
  simpa using tendsto_nhds_unique (htend_int.congr' heq_ev) htend_anti

lemma deriv_greenKernel_formula {c lam₁ lam₂ lam₃ : ℝ}
    (hc : c ≠ 0) (h₁₂ : lam₁ ≠ lam₂) (h₁₃ : lam₁ ≠ lam₃) (h₂₃ : lam₂ ≠ lam₃) (ξ : ℝ) :
    deriv (greenKernel c lam₁ lam₂ lam₃) ξ =
      if ξ < 0 then lam₃ * greenCoeff₃ c lam₁ lam₂ lam₃ * Real.exp (lam₃ * ξ)
      else -(lam₁ * greenCoeff₁ c lam₁ lam₂ lam₃ * Real.exp (lam₁ * ξ) +
        lam₂ * greenCoeff₂ c lam₁ lam₂ lam₃ * Real.exp (lam₂ * ξ)) := by
  let A₁ := greenCoeff₁ c lam₁ lam₂ lam₃
  let A₂ := greenCoeff₂ c lam₁ lam₂ lam₃
  let A₃ := greenCoeff₃ c lam₁ lam₂ lam₃
  have hdiff := greenKernel_differentiable hc h₁₂ h₁₃ h₂₃ ξ
  rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
  · simp only [hlt, ↓reduceIte]
    have heq : greenKernel c lam₁ lam₂ lam₃ =ᶠ[nhds ξ] fun x ↦ A₃ * Real.exp (lam₃ * x) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun x hx ↦ by
        simp [greenKernel_apply, Set.mem_Iio.1 hx, A₃]
    have hd : HasDerivAt (fun x ↦ A₃ * Real.exp (lam₃ * x))
        (lam₃ * A₃ * Real.exp (lam₃ * ξ)) ξ := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        ((hasDerivAt_id ξ).const_mul lam₃).exp.const_mul A₃
    exact (hd.congr_of_eventuallyEq heq).deriv
  · simp only [lt_irrefl, ↓reduceIte, mul_zero, Real.exp_zero, mul_one]
    have hR : HasDerivWithinAt (greenKernel c lam₁ lam₂ lam₃)
        (-(lam₁ * A₁ + lam₂ * A₂)) (Set.Ici 0) 0 := by
      have hd : HasDerivAt (fun x ↦ -(A₁ * Real.exp (lam₁ * x) + A₂ * Real.exp (lam₂ * x)))
          (-(lam₁ * A₁ + lam₂ * A₂)) 0 := by
        have h1 : HasDerivAt (fun x ↦ A₁ * Real.exp (lam₁ * x)) (lam₁ * A₁) 0 := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using
            ((hasDerivAt_id (0 : ℝ)).const_mul lam₁).exp.const_mul A₁
        have h2 : HasDerivAt (fun x ↦ A₂ * Real.exp (lam₂ * x)) (lam₂ * A₂) 0 := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using
            ((hasDerivAt_id (0 : ℝ)).const_mul lam₂).exp.const_mul A₂
        exact (h1.add h2).neg
      exact hd.hasDerivWithinAt.congr
        (fun x hx ↦ by simp [greenKernel_apply, not_lt.2 (Set.mem_Ici.1 hx), A₁, A₂])
        (by simp [greenKernel_apply, A₁, A₂])
    exact (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hR.derivWithin (uniqueDiffWithinAt_Ici 0))
  · simp only [not_lt.2 hgt.le, ↓reduceIte]
    have heq : greenKernel c lam₁ lam₂ lam₃ =ᶠ[nhds ξ]
        fun x ↦ -(A₁ * Real.exp (lam₁ * x) + A₂ * Real.exp (lam₂ * x)) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun x hx ↦ by
        simp [greenKernel_apply, not_lt.2 (Set.mem_Ioi.1 hx).le, A₁, A₂]
    have hd : HasDerivAt (fun x ↦ -(A₁ * Real.exp (lam₁ * x) + A₂ * Real.exp (lam₂ * x)))
        (-(lam₁ * A₁ * Real.exp (lam₁ * ξ) + lam₂ * A₂ * Real.exp (lam₂ * ξ))) ξ := by
      have h1 : HasDerivAt (fun x ↦ A₁ * Real.exp (lam₁ * x))
          (lam₁ * A₁ * Real.exp (lam₁ * ξ)) ξ := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          ((hasDerivAt_id ξ).const_mul lam₁).exp.const_mul A₁
      have h2 : HasDerivAt (fun x ↦ A₂ * Real.exp (lam₂ * x))
          (lam₂ * A₂ * Real.exp (lam₂ * ξ)) ξ := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          ((hasDerivAt_id ξ).const_mul lam₂).exp.const_mul A₂
      exact (h1.add h2).neg
    exact (hd.congr_of_eventuallyEq heq).deriv

lemma integral_greenKernel_mul_diffOp_piecewise {c D β lam₁ lam₂ lam₃ : ℝ}
    (hc : 0 < c) (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃)
    (hr₁ : charPoly c D β (lam₁ : ℂ) = 0)
    (hr₂ : charPoly c D β (lam₂ : ℂ) = 0)
    (hr₃ : charPoly c D β (lam₃ : ℂ) = 0)
    {ϕL ϕR : ℝ → ℝ} (hL_cd : ContDiff ℝ 3 ϕL) (hR_cd : ContDiff ℝ 3 ϕR)
    (h0_val : ϕL 0 = ϕR 0) (h0_d2 : iteratedDeriv 2 ϕL 0 = iteratedDeriv 2 ϕR 0)
    {M : ℝ} (hML : ∀ s ≤ 0, |ϕL s| ≤ M ∧ |deriv ϕL s| ≤ M ∧
      |iteratedDeriv 2 ϕL s| ≤ M ∧ |iteratedDeriv 3 ϕL s| ≤ M)
    (hMR : ∀ s ≥ 0, |ϕR s| ≤ M ∧ |deriv ϕR s| ≤ M ∧
      |iteratedDeriv 2 ϕR s| ≤ M ∧ |iteratedDeriv 3 ϕR s| ≤ M) :
    let ϕ : ℝ → ℝ := fun s ↦ if s < 0 then ϕL s else ϕR s
    ∀ t : ℝ,
      Integrable (fun s : ℝ ↦ greenKernel c lam₁ lam₂ lam₃ (t - s) * diffOp c D β ϕ s) ∧
      ∫ s : ℝ, greenKernel c lam₁ lam₂ lam₃ (t - s) * diffOp c D β ϕ s =
        ϕ t + (c * deriv (greenKernel c lam₁ lam₂ lam₃) t +
          D * greenKernel c lam₁ lam₂ lam₃ t) * (deriv ϕL 0 - deriv ϕR 0) := by
  intro ϕ t
  have h₂₃ : lam₂ < lam₃ := h₂₀.trans h₀₃
  have h₁₃ : lam₁ < lam₃ := h₁₂.trans h₂₃
  have h₁₀ : lam₁ < 0 := h₁₂.trans h₂₀
  have hR₁ : charPolyReal c D β lam₁ = 0 :=
    Complex.ofReal_injective (by rw [← charPoly_ofReal, hr₁, Complex.ofReal_zero])
  have hR₂ : charPolyReal c D β lam₂ = 0 :=
    Complex.ofReal_injective (by rw [← charPoly_ofReal, hr₂, Complex.ofReal_zero])
  have hR₃ : charPolyReal c D β lam₃ = 0 :=
    Complex.ofReal_injective (by rw [← charPoly_ofReal, hr₃, Complex.ofReal_zero])
  let A₁ := greenCoeff₁ c lam₁ lam₂ lam₃
  let A₂ := greenCoeff₂ c lam₁ lam₂ lam₃
  let A₃ := greenCoeff₃ c lam₁ lam₂ lam₃
  have hsum0 : A₁ + A₂ + A₃ = 0 := greenCoeff_sum_zero hc.ne' h₁₂.ne h₁₃.ne h₂₃.ne
  have hsum1 : lam₁ * A₁ + lam₂ * A₂ + lam₃ * A₃ = 0 :=
    greenCoeff_mul_sum_zero hc.ne' h₁₂.ne h₁₃.ne h₂₃.ne
  have hsum2 : -(lam₁ ^ 2 * A₁ + lam₂ ^ 2 * A₂ + lam₃ ^ 2 * A₃) = 1 / c :=
    greenCoeff_sq_sum hc.ne' h₁₂.ne h₁₃.ne h₂₃.ne
  have hdiff_neg : ∀ s < 0, diffOp c D β ϕ s = diffOp c D β ϕL s := by
    intro s hs
    have heq : ϕ =ᶠ[nhds s] ϕL :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hs) fun x hx ↦ by simp [ϕ, Set.mem_Iio.1 hx]
    have hϕs : ϕ s = ϕL s := by simp [ϕ, hs]
    rw [diffOp_apply, diffOp_apply, heq.deriv_eq, heq.iteratedDeriv_eq 2,
      heq.iteratedDeriv_eq 3, hϕs]
  have hdiff_pos : ∀ s > 0, diffOp c D β ϕ s = diffOp c D β ϕR s := by
    intro s hs
    have heq : ϕ =ᶠ[nhds s] ϕR :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) fun x hx ↦ by
        simp [ϕ, not_lt.2 (Set.mem_Ioi.1 hx).le]
    have hϕs : ϕ s = ϕR s := by simp [ϕ, not_lt.2 hs.le]
    rw [diffOp_apply, diffOp_apply, heq.deriv_eq, heq.iteratedDeriv_eq 2,
      heq.iteratedDeriv_eq 3, hϕs]
  have hint_exp_neg : ∀ (b : ℝ) {lam : ℝ}, lam < 0 → charPolyReal c D β lam = 0 →
      ∀ {ψ : ℝ → ℝ}, ContDiff ℝ 3 ψ →
      (∀ s ≤ b, |ψ s| ≤ M ∧ |deriv ψ s| ≤ M ∧
        |iteratedDeriv 2 ψ s| ≤ M ∧ |iteratedDeriv 3 ψ s| ≤ M) →
      IntegrableOn (fun s : ℝ ↦ Real.exp (lam * (t - s)) * diffOp c D β ψ s) (Set.Iic b) ∧
      ∫ s : ℝ in Set.Iic b, Real.exp (lam * (t - s)) * diffOp c D β ψ s =
        Real.exp (lam * t) * antiderivKernel c D lam ψ b := by
    intro b lam hlam hroot ψ hψ hbM
    obtain ⟨hi, hv⟩ := integral_Iic_exp_mul_diffOp hlam hroot hψ hbM
    have heq : (fun s : ℝ ↦ Real.exp (lam * (t - s)) * diffOp c D β ψ s) =
        fun s : ℝ ↦ Real.exp (lam * t) * (Real.exp (-lam * s) * diffOp c D β ψ s) :=
      funext fun s ↦ by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
    rw [heq]
    exact ⟨hi.const_mul _, by rw [integral_const_mul, hv]⟩
  have hint_exp_pos : ∀ (a : ℝ) {lam : ℝ}, 0 < lam → charPolyReal c D β lam = 0 →
      ∀ {ψ : ℝ → ℝ}, ContDiff ℝ 3 ψ →
      (∀ s ≥ a, |ψ s| ≤ M ∧ |deriv ψ s| ≤ M ∧
        |iteratedDeriv 2 ψ s| ≤ M ∧ |iteratedDeriv 3 ψ s| ≤ M) →
      IntegrableOn (fun s : ℝ ↦ Real.exp (lam * (t - s)) * diffOp c D β ψ s) (Set.Ioi a) ∧
      ∫ s : ℝ in Set.Ioi a, Real.exp (lam * (t - s)) * diffOp c D β ψ s =
        -Real.exp (lam * t) * antiderivKernel c D lam ψ a := by
    intro a lam hlam hroot ψ hψ haM
    obtain ⟨hi, hv⟩ := integral_Ioi_exp_mul_diffOp hlam hroot hψ haM
    have heq : (fun s : ℝ ↦ Real.exp (lam * (t - s)) * diffOp c D β ψ s) =
        fun s : ℝ ↦ Real.exp (lam * t) * (Real.exp (-lam * s) * diffOp c D β ψ s) :=
      funext fun s ↦ by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
    rw [heq]
    exact ⟨hi.const_mul _, by rw [integral_const_mul, hv]; ring⟩
  have hint_exp_interval : ∀ (a b lam : ℝ), charPolyReal c D β lam = 0 →
      ∀ {ψ : ℝ → ℝ}, ContDiff ℝ 3 ψ →
      IntegrableOn (fun s : ℝ ↦ Real.exp (lam * (t - s)) * diffOp c D β ψ s) (Set.Ioc a b) ∧
      ∫ s : ℝ in a..b, Real.exp (lam * (t - s)) * diffOp c D β ψ s =
        Real.exp (lam * t) * (antiderivKernel c D lam ψ b - antiderivKernel c D lam ψ a) := by
    intro a b lam hroot ψ hψ
    have hcont : Continuous (fun s : ℝ ↦ Real.exp (-lam * s) * diffOp c D β ψ s) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_diffOp c D β hψ)
    have heq : (fun s : ℝ ↦ Real.exp (lam * (t - s)) * diffOp c D β ψ s) =
        fun s : ℝ ↦ Real.exp (lam * t) * (Real.exp (-lam * s) * diffOp c D β ψ s) :=
      funext fun s ↦ by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
    rw [heq]
    refine ⟨(hcont.integrableOn_Ioc).const_mul _, ?_⟩
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ hasDerivAt_antiderivKernel hroot hψ x) (hcont.intervalIntegrable a b)]
  have hcombine_at : ∀ (ψ : ℝ → ℝ) (x : ℝ),
      -A₁ * (Real.exp (lam₁ * x) * antiderivKernel c D lam₁ ψ x) -
      A₂ * (Real.exp (lam₂ * x) * antiderivKernel c D lam₂ ψ x) -
      A₃ * (Real.exp (lam₃ * x) * antiderivKernel c D lam₃ ψ x) = ψ x := by
    intro ψ x
    have he1 : Real.exp (lam₁ * x) * Real.exp (-lam₁ * x) = 1 := by
      rw [← Real.exp_add, show lam₁ * x + -lam₁ * x = 0 by ring, Real.exp_zero]
    have he2 : Real.exp (lam₂ * x) * Real.exp (-lam₂ * x) = 1 := by
      rw [← Real.exp_add, show lam₂ * x + -lam₂ * x = 0 by ring, Real.exp_zero]
    have he3 : Real.exp (lam₃ * x) * Real.exp (-lam₃ * x) = 1 := by
      rw [← Real.exp_add, show lam₃ * x + -lam₃ * x = 0 by ring, Real.exp_zero]
    have h1 : Real.exp (lam₁ * x) * antiderivKernel c D lam₁ ψ x =
        c * iteratedDeriv 2 ψ x + (c * lam₁ + D) * deriv ψ x +
          (c * lam₁ ^ 2 + D * lam₁ - c) * ψ x := by
      dsimp [antiderivKernel]
      rw [← mul_assoc, he1, one_mul]
    have h2 : Real.exp (lam₂ * x) * antiderivKernel c D lam₂ ψ x =
        c * iteratedDeriv 2 ψ x + (c * lam₂ + D) * deriv ψ x +
          (c * lam₂ ^ 2 + D * lam₂ - c) * ψ x := by
      dsimp [antiderivKernel]
      rw [← mul_assoc, he2, one_mul]
    have h3 : Real.exp (lam₃ * x) * antiderivKernel c D lam₃ ψ x =
        c * iteratedDeriv 2 ψ x + (c * lam₃ + D) * deriv ψ x +
          (c * lam₃ ^ 2 + D * lam₃ - c) * ψ x := by
      dsimp [antiderivKernel]
      rw [← mul_assoc, he3, one_mul]
    rw [h1, h2, h3]
    have hcne : c ≠ 0 := hc.ne'
    calc -A₁ * (c * iteratedDeriv 2 ψ x + (c * lam₁ + D) * deriv ψ x +
            (c * lam₁ ^ 2 + D * lam₁ - c) * ψ x) -
          A₂ * (c * iteratedDeriv 2 ψ x + (c * lam₂ + D) * deriv ψ x +
            (c * lam₂ ^ 2 + D * lam₂ - c) * ψ x) -
          A₃ * (c * iteratedDeriv 2 ψ x + (c * lam₃ + D) * deriv ψ x +
            (c * lam₃ ^ 2 + D * lam₃ - c) * ψ x)
        = -c * (A₁ + A₂ + A₃) * iteratedDeriv 2 ψ x -
          (c * (lam₁ * A₁ + lam₂ * A₂ + lam₃ * A₃) + D * (A₁ + A₂ + A₃)) * deriv ψ x +
          (c * -(lam₁ ^ 2 * A₁ + lam₂ ^ 2 * A₂ + lam₃ ^ 2 * A₃) -
            D * (lam₁ * A₁ + lam₂ * A₂ + lam₃ * A₃) + c * (A₁ + A₂ + A₃)) * ψ x := by ring
      _ = ψ x := by rw [hsum0, hsum1, hsum2]; field_simp; ring
  have hanti_diff0 : ∀ lam : ℝ,
      antiderivKernel c D lam ϕL 0 - antiderivKernel c D lam ϕR 0 =
        (c * lam + D) * (deriv ϕL 0 - deriv ϕR 0) := by
    intro lam
    dsimp [antiderivKernel]
    rw [h0_val, h0_d2, mul_zero, Real.exp_zero]
    ring
  let F : ℝ → ℝ := fun s ↦ greenKernel c lam₁ lam₂ lam₃ (t - s) * diffOp c D β ϕ s
  have hfinish_univ : IntegrableOn F (Set.Iio 0) → IntegrableOn F (Set.Ioi 0) →
      Integrable F ∧ ∫ s : ℝ, F s = (∫ s in Set.Iio 0, F s) + (∫ s in Set.Ioi 0, F s) := by
    intro hIio hIoi
    have hIic : IntegrableOn F (Set.Iic 0) := by
      rw [integrableOn_Iic_iff_integrableOn_Iio]
      exact hIio
    have hint_univ : Integrable F := by
      rw [← integrableOn_univ, ← Set.Iic_union_Ioi]
      exact hIic.union hIoi
    refine ⟨hint_univ, ?_⟩
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi,
      setIntegral_union (@Iic_disjoint_Ioi ℝ _ 0 0 le_rfl) measurableSet_Ioi hIic hIoi,
      integral_Iic_eq_integral_Iio]
  rcases le_or_gt t 0 with ht | ht
  · have hML_t : ∀ s ≤ t, |ϕL s| ≤ M ∧ |deriv ϕL s| ≤ M ∧
        |iteratedDeriv 2 ϕL s| ≤ M ∧ |iteratedDeriv 3 ϕL s| ≤ M := fun s hs ↦ hML s (hs.trans ht)
    obtain ⟨hi1, hv1⟩ := hint_exp_neg t h₁₀ hR₁ hL_cd hML_t
    obtain ⟨hi2, hv2⟩ := hint_exp_neg t h₂₀ hR₂ hL_cd hML_t
    obtain ⟨hi_mid, hv_mid⟩ := hint_exp_interval t 0 lam₃ hR₃ hL_cd
    obtain ⟨hi3, hv3⟩ := hint_exp_pos 0 h₀₃ hR₃ hR_cd hMR
    let g₁₂L : ℝ → ℝ := fun s ↦ -A₁ * (Real.exp (lam₁ * (t - s)) * diffOp c D β ϕL s) +
      -A₂ * (Real.exp (lam₂ * (t - s)) * diffOp c D β ϕL s)
    have hF_Iio_t_eq : Set.EqOn F g₁₂L (Set.Iio t) := fun s hs ↦ by
      have hts : 0 ≤ t - s := sub_nonneg.2 (Set.mem_Iio.1 hs).le
      dsimp only [F, g₁₂L]
      rw [hdiff_neg s ((Set.mem_Iio.1 hs).trans_le ht), greenKernel_apply]
      simp only [not_lt.2 hts, ↓reduceIte]; ring
    have hF_Iio_t_int : IntegrableOn F (Set.Iio t) := by
      have hg₁₂L_int : IntegrableOn g₁₂L (Set.Iio t) := by
        rw [← integrableOn_Iic_iff_integrableOn_Iio]
        exact (hi1.const_mul (-A₁)).add (hi2.const_mul (-A₂))
      exact hg₁₂L_int.congr_fun (fun s hs ↦ (hF_Iio_t_eq hs).symm) measurableSet_Iio
    have hF_Iio_t_val : (∫ s in Set.Iio t, F s) =
        -A₁ * (Real.exp (lam₁ * t) * antiderivKernel c D lam₁ ϕL t) -
        A₂ * (Real.exp (lam₂ * t) * antiderivKernel c D lam₂ ϕL t) := by
      rw [setIntegral_congr_fun measurableSet_Iio hF_Iio_t_eq, ← integral_Iic_eq_integral_Iio]
      dsimp [g₁₂L]
      rw [integral_add (hi1.const_mul (-A₁)) (hi2.const_mul (-A₂)),
        integral_const_mul, integral_const_mul, hv1, hv2]; ring
    let g₃L : ℝ → ℝ := fun s ↦ A₃ * (Real.exp (lam₃ * (t - s)) * diffOp c D β ϕL s)
    have hF_Ioo_eq : Set.EqOn F g₃L (Set.Ioo t 0) := fun s hs ↦ by
      dsimp only [F, g₃L]
      rw [hdiff_neg s hs.2, greenKernel_apply]
      simp only [sub_neg.2 hs.1, ↓reduceIte]; ring
    have hg₃L_int : IntegrableOn g₃L (Set.Ioo t 0) := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo]; exact hi_mid.const_mul A₃
    have hF_Ico_int : IntegrableOn F (Set.Ico t 0) := by
      rw [integrableOn_Ico_iff_integrableOn_Ioo]
      exact hg₃L_int.congr_fun (fun s hs ↦ (hF_Ioo_eq hs).symm) measurableSet_Ioo
    have hF_Ico_val : (∫ s in Set.Ico t 0, F s) = A₃ * (Real.exp (lam₃ * t) *
        (antiderivKernel c D lam₃ ϕL 0 - antiderivKernel c D lam₃ ϕL t)) := by
      rw [integral_Ico_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hF_Ioo_eq,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht]
      dsimp [g₃L]; rw [intervalIntegral.integral_const_mul, hv_mid]
    let g₃R : ℝ → ℝ := fun s ↦ A₃ * (Real.exp (lam₃ * (t - s)) * diffOp c D β ϕR s)
    have hF_Ioi_0_eq : Set.EqOn F g₃R (Set.Ioi 0) := fun s hs ↦ by
      dsimp only [F, g₃R]
      rw [hdiff_pos s (Set.mem_Ioi.1 hs), greenKernel_apply]
      simp only [sub_neg.2 (ht.trans_lt (Set.mem_Ioi.1 hs)), ↓reduceIte]; ring
    have hF_Ioi_0_int : IntegrableOn F (Set.Ioi 0) :=
      IntegrableOn.congr_fun (hi3.const_mul A₃) (fun s hs ↦ (hF_Ioi_0_eq hs).symm)
        measurableSet_Ioi
    have hF_Ioi_0_val : (∫ s in Set.Ioi 0, F s) =
        -A₃ * (Real.exp (lam₃ * t) * antiderivKernel c D lam₃ ϕR 0) := by
      rw [setIntegral_congr_fun measurableSet_Ioi hF_Ioi_0_eq]
      dsimp [g₃R]; rw [integral_const_mul, hv3]; ring
    have hF_Iio_0_int : IntegrableOn F (Set.Iio 0) := by
      rw [← Set.Iio_union_Ico_eq_Iio ht]; exact hF_Iio_t_int.union hF_Ico_int
    obtain ⟨hint_u, hval_u⟩ := hfinish_univ hF_Iio_0_int hF_Ioi_0_int
    refine ⟨hint_u, ?_⟩
    rw [hval_u, ← Set.Iio_union_Ico_eq_Iio ht, setIntegral_union
        (Set.disjoint_left.2 fun _ (hx1 : _ ∈ Set.Iio t) (hx2 : _ ∈ Set.Ico t 0) ↦
          not_le.2 hx1 hx2.1) measurableSet_Ico hF_Iio_t_int hF_Ico_int,
      hF_Iio_t_val, hF_Ico_val, hF_Ioi_0_val]
    have hsum_eq :
        (-A₁ * (Real.exp (lam₁ * t) * antiderivKernel c D lam₁ ϕL t) -
          A₂ * (Real.exp (lam₂ * t) * antiderivKernel c D lam₂ ϕL t)) +
        A₃ * (Real.exp (lam₃ * t) *
          (antiderivKernel c D lam₃ ϕL 0 - antiderivKernel c D lam₃ ϕL t)) +
        -A₃ * (Real.exp (lam₃ * t) * antiderivKernel c D lam₃ ϕR 0) =
        (-A₁ * (Real.exp (lam₁ * t) * antiderivKernel c D lam₁ ϕL t) -
          A₂ * (Real.exp (lam₂ * t) * antiderivKernel c D lam₂ ϕL t) -
          A₃ * (Real.exp (lam₃ * t) * antiderivKernel c D lam₃ ϕL t)) +
        A₃ * Real.exp (lam₃ * t) *
          (antiderivKernel c D lam₃ ϕL 0 - antiderivKernel c D lam₃ ϕR 0) := by ring
    rw [hsum_eq, hcombine_at ϕL t, hanti_diff0 lam₃]
    have hϕt : ϕL t = ϕ t := by
      rcases eq_or_lt_of_le ht with rfl | hlt
      · simp [ϕ, h0_val]
      · simp [ϕ, hlt]
    rw [hϕt]
    rcases eq_or_lt_of_le ht with rfl | hlt
    · rw [deriv_greenKernel_formula hc.ne' h₁₂.ne h₁₃.ne h₂₃.ne 0, greenKernel_apply]
      simp only [lt_irrefl, ↓reduceIte, mul_zero, Real.exp_zero, mul_one]
      have hA : -(lam₁ * A₁ + lam₂ * A₂) = lam₃ * A₃ := by linarith [hsum1]
      have hG0 : -(A₁ + A₂) = A₃ := by linarith [hsum0]
      change ϕ 0 + A₃ * ((c * lam₃ + D) * (deriv ϕL 0 - deriv ϕR 0)) =
        ϕ 0 + (c * -(lam₁ * A₁ + lam₂ * A₂) + D * -(A₁ + A₂)) * (deriv ϕL 0 - deriv ϕR 0)
      rw [hA, hG0]; ring
    · rw [deriv_greenKernel_formula hc.ne' h₁₂.ne h₁₃.ne h₂₃.ne t, greenKernel_apply]
      simp only [hlt, ↓reduceIte]; dsimp only [A₃]; ring
  · obtain ⟨hi1, hv1⟩ := hint_exp_neg 0 h₁₀ hR₁ hL_cd hML
    obtain ⟨hi2, hv2⟩ := hint_exp_neg 0 h₂₀ hR₂ hL_cd hML
    obtain ⟨hi_mid1, hv_mid1⟩ := hint_exp_interval 0 t lam₁ hR₁ hR_cd
    obtain ⟨hi_mid2, hv_mid2⟩ := hint_exp_interval 0 t lam₂ hR₂ hR_cd
    obtain ⟨hi3, hv3⟩ := hint_exp_pos t h₀₃ hR₃ hR_cd fun s hs ↦ hMR s (ht.le.trans hs)
    let g₁₂L : ℝ → ℝ := fun s ↦ -A₁ * (Real.exp (lam₁ * (t - s)) * diffOp c D β ϕL s) +
      -A₂ * (Real.exp (lam₂ * (t - s)) * diffOp c D β ϕL s)
    have hg₁₂L_int : IntegrableOn g₁₂L (Set.Iio 0) := by
      rw [← integrableOn_Iic_iff_integrableOn_Iio]
      exact (hi1.const_mul (-A₁)).add (hi2.const_mul (-A₂))
    have hF_Iio_0_eq : Set.EqOn F g₁₂L (Set.Iio 0) := fun s hs ↦ by
      have hts : 0 ≤ t - s := sub_nonneg.2 ((Set.mem_Iio.1 hs).le.trans ht.le)
      dsimp only [F, g₁₂L]
      rw [hdiff_neg s (Set.mem_Iio.1 hs), greenKernel_apply]
      simp only [not_lt.2 hts, ↓reduceIte]; ring
    have hF_Iio_0_int : IntegrableOn F (Set.Iio 0) :=
      hg₁₂L_int.congr_fun (fun s hs ↦ (hF_Iio_0_eq hs).symm) measurableSet_Iio
    have hF_Iio_0_val : (∫ s in Set.Iio 0, F s) =
        -A₁ * (Real.exp (lam₁ * t) * antiderivKernel c D lam₁ ϕL 0) -
        A₂ * (Real.exp (lam₂ * t) * antiderivKernel c D lam₂ ϕL 0) := by
      rw [setIntegral_congr_fun measurableSet_Iio hF_Iio_0_eq, ← integral_Iic_eq_integral_Iio]
      dsimp [g₁₂L]
      rw [integral_add (hi1.const_mul (-A₁)) (hi2.const_mul (-A₂)),
        integral_const_mul, integral_const_mul, hv1, hv2]; ring
    let g₁₂R : ℝ → ℝ := fun s ↦ -A₁ * (Real.exp (lam₁ * (t - s)) * diffOp c D β ϕR s) +
      -A₂ * (Real.exp (lam₂ * (t - s)) * diffOp c D β ϕR s)
    have hg₁₂R_int : IntegrableOn g₁₂R (Set.Ioo 0 t) := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (hi_mid1.const_mul (-A₁)).add (hi_mid2.const_mul (-A₂))
    have hF_Ioo_eq : Set.EqOn F g₁₂R (Set.Ioo 0 t) := fun s hs ↦ by
      dsimp only [F, g₁₂R]
      rw [hdiff_pos s hs.1, greenKernel_apply]
      simp only [not_lt.2 (sub_nonneg.2 hs.2.le), ↓reduceIte]; ring
    have hF_Ioo_int : IntegrableOn F (Set.Ioo 0 t) :=
      hg₁₂R_int.congr_fun (fun s hs ↦ (hF_Ioo_eq hs).symm) measurableSet_Ioo
    have hF_Ioo_val : (∫ s in Set.Ioo 0 t, F s) =
        -A₁ * (Real.exp (lam₁ * t) *
          (antiderivKernel c D lam₁ ϕR t - antiderivKernel c D lam₁ ϕR 0)) -
        A₂ * (Real.exp (lam₂ * t) *
          (antiderivKernel c D lam₂ ϕR t - antiderivKernel c D lam₂ ϕR 0)) := by
      rw [setIntegral_congr_fun measurableSet_Ioo hF_Ioo_eq, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht.le]
      dsimp [g₁₂R]
      rw [intervalIntegral.integral_add
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).2 (hi_mid1.const_mul (-A₁)))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).2 (hi_mid2.const_mul (-A₂))),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hv_mid1, hv_mid2]
      ring
    let g₃R : ℝ → ℝ := fun s ↦ A₃ * (Real.exp (lam₃ * (t - s)) * diffOp c D β ϕR s)
    have hF_Ioi_t_eq : Set.EqOn F g₃R (Set.Ioi t) := fun s hs ↦ by
      dsimp only [F, g₃R]
      rw [hdiff_pos s (ht.trans (Set.mem_Ioi.1 hs)), greenKernel_apply]
      simp only [sub_neg.2 (Set.mem_Ioi.1 hs), ↓reduceIte]; ring
    have hF_Ioi_t_int : IntegrableOn F (Set.Ioi t) :=
      IntegrableOn.congr_fun (hi3.const_mul A₃) (fun s hs ↦ (hF_Ioi_t_eq hs).symm)
        measurableSet_Ioi
    have hF_Ioi_t_val : (∫ s in Set.Ioi t, F s) =
        -A₃ * (Real.exp (lam₃ * t) * antiderivKernel c D lam₃ ϕR t) := by
      rw [setIntegral_congr_fun measurableSet_Ioi hF_Ioi_t_eq]
      dsimp [g₃R]; rw [integral_const_mul, hv3]; ring
    have hF_Ioi_t_Ici : IntegrableOn F (Set.Ici t) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]; exact hF_Ioi_t_int
    have hF_Ioi_0_int : IntegrableOn F (Set.Ioi 0) := by
      rw [← Set.Ioo_union_Ici_eq_Ioi ht]; exact hF_Ioo_int.union hF_Ioi_t_Ici
    obtain ⟨hint_u, hval_u⟩ := hfinish_univ hF_Iio_0_int hF_Ioi_0_int
    refine ⟨hint_u, ?_⟩
    rw [hval_u, ← Set.Ioo_union_Ici_eq_Ioi ht, setIntegral_union
        (Set.disjoint_left.2 fun _ (hx1 : _ ∈ Set.Ioo 0 t) (hx2 : _ ∈ Set.Ici t) ↦
          not_le.2 hx1.2 hx2) measurableSet_Ici hF_Ioo_int hF_Ioi_t_Ici,
      integral_Ici_eq_integral_Ioi, hF_Iio_0_val, hF_Ioo_val, hF_Ioi_t_val]
    have hsum_eq :
        (-A₁ * (Real.exp (lam₁ * t) * antiderivKernel c D lam₁ ϕL 0) -
          A₂ * (Real.exp (lam₂ * t) * antiderivKernel c D lam₂ ϕL 0)) +
        ((-A₁ * (Real.exp (lam₁ * t) *
            (antiderivKernel c D lam₁ ϕR t - antiderivKernel c D lam₁ ϕR 0)) -
          A₂ * (Real.exp (lam₂ * t) *
            (antiderivKernel c D lam₂ ϕR t - antiderivKernel c D lam₂ ϕR 0))) +
          -A₃ * (Real.exp (lam₃ * t) * antiderivKernel c D lam₃ ϕR t)) =
        (-A₁ * (Real.exp (lam₁ * t) * antiderivKernel c D lam₁ ϕR t) -
          A₂ * (Real.exp (lam₂ * t) * antiderivKernel c D lam₂ ϕR t) -
          A₃ * (Real.exp (lam₃ * t) * antiderivKernel c D lam₃ ϕR t)) +
        (-A₁ * Real.exp (lam₁ * t) *
            (antiderivKernel c D lam₁ ϕL 0 - antiderivKernel c D lam₁ ϕR 0) -
          A₂ * Real.exp (lam₂ * t) *
            (antiderivKernel c D lam₂ ϕL 0 - antiderivKernel c D lam₂ ϕR 0)) := by ring
    rw [hsum_eq, hcombine_at ϕR t, hanti_diff0 lam₁, hanti_diff0 lam₂]
    have hϕt : ϕR t = ϕ t := by simp [ϕ, not_lt.2 ht.le]
    rw [hϕt, deriv_greenKernel_formula hc.ne' h₁₂.ne h₁₃.ne h₂₃.ne t, greenKernel_apply]
    simp only [not_lt.2 ht.le, ↓reduceIte]; dsimp only [A₁, A₂]; ring

private lemma hasDerivAt_exp_comb (a r b q s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ a * Real.exp (r * x) + b * Real.exp (q * x))
      (a * r * Real.exp (r * s) + b * q * Real.exp (q * s)) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ a * Real.exp (r * x)) (a * r * Real.exp (r * s)) s := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      ((hasDerivAt_id s).const_mul r).exp.const_mul a
  have h2 : HasDerivAt (fun x : ℝ ↦ b * Real.exp (q * x)) (b * q * Real.exp (q * s)) s := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      ((hasDerivAt_id s).const_mul q).exp.const_mul b
  exact h1.add h2

private lemma deriv_exp_comb (a r b q : ℝ) :
    deriv (fun x : ℝ ↦ a * Real.exp (r * x) + b * Real.exp (q * x)) =
      fun x : ℝ ↦ a * r * Real.exp (r * x) + b * q * Real.exp (q * x) :=
  funext fun s ↦ (hasDerivAt_exp_comb a r b q s).deriv

private lemma iteratedDeriv2_exp_comb (a r b q : ℝ) :
    iteratedDeriv 2 (fun x : ℝ ↦ a * Real.exp (r * x) + b * Real.exp (q * x)) =
      fun x : ℝ ↦ a * r ^ 2 * Real.exp (r * x) + b * q ^ 2 * Real.exp (q * x) := by
  ext s
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_exp_comb]
  have h := (hasDerivAt_exp_comb (a * r) r (b * q) q s).deriv
  convert h using 1
  ring

private lemma iteratedDeriv3_exp_comb (a r b q : ℝ) :
    iteratedDeriv 3 (fun x : ℝ ↦ a * Real.exp (r * x) + b * Real.exp (q * x)) =
      fun x : ℝ ↦ a * r ^ 3 * Real.exp (r * x) + b * q ^ 3 * Real.exp (q * x) := by
  ext s
  rw [iteratedDeriv_succ, iteratedDeriv2_exp_comb]
  have h := (hasDerivAt_exp_comb (a * r ^ 2) r (b * q ^ 2) q s).deriv
  convert h using 1
  ring

private lemma contDiff_exp_comb (a r b q : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : ℝ ↦ a * Real.exp (r * x) + b * Real.exp (q * x)) := by
  fun_prop

/-- Concrete witness for Lemma 3.14 (lines 1444–1546): for
`(c, D, β) = (10, 17, 8)` with roots `-2 < -1/2 < 0 < 4/5` and piecewise-`C^3` `ϕ` having a
first-derivative jump at `0`, `∫ s, G(t - s) L(ϕ)(s) ds = ϕ(t) + (c G'(t) + D G(t)) (ϕ'(0^-) -
ϕ'(0^+))` (at `t = 0` equaling `307 / 364 ≠ -227 / 364`, the printed sign-flipped formula). -/
theorem erratum_piecewise_jump_sign :
    ∃ (c D β lam₁ lam₂ lam₃ : ℝ) (_hc : 0 < c) (_hD : 0 < D) (_hβ : 0 < β),
      lam₁ < lam₂ ∧ lam₂ < 0 ∧ 0 < lam₃ ∧
      charPoly c D β (lam₁ : ℂ) = 0 ∧
      charPoly c D β (lam₂ : ℂ) = 0 ∧
      charPoly c D β (lam₃ : ℂ) = 0 ∧
      ∃ (ϕL ϕR : ℝ → ℝ),
        ContDiff ℝ 3 ϕL ∧ ContDiff ℝ 3 ϕR ∧
        ϕL 0 = ϕR 0 ∧ iteratedDeriv 2 ϕL 0 = iteratedDeriv 2 ϕR 0 ∧
        deriv ϕL 0 ≠ deriv ϕR 0 ∧
        let ϕ : ℝ → ℝ := fun s ↦ if s < 0 then ϕL s else ϕR s
        let G : ℝ → ℝ := greenKernel c lam₁ lam₂ lam₃
        (∀ t : ℝ, (∫ s : ℝ, G (t - s) * diffOp c D β ϕ s) =
          ϕ t + (c * deriv G t + D * G t) * (deriv ϕL 0 - deriv ϕR 0)) ∧
        (∫ s : ℝ, G (0 - s) * diffOp c D β ϕ s) ≠
          -ϕ 0 + (c * deriv G 0 - D * G 0) * (deriv ϕL 0 - deriv ϕR 0) := by
  let ϕL : ℝ → ℝ := fun s ↦ 1 / 2 + (1 / 4) * Real.sin s
  let ϕR : ℝ → ℝ := fun s ↦ 1 / 2 - (1 / 4) * Real.sin s
  have hL_cd : ContDiff ℝ 3 ϕL := by unfold ϕL; fun_prop
  have hR_cd : ContDiff ℝ 3 ϕR := by unfold ϕR; fun_prop
  have hdL1 : deriv ϕL = fun s ↦ (1 / 4) * Real.cos s := funext fun s ↦
    ((hasDerivAt_const s (1 / 2 : ℝ)).add
      ((Real.hasDerivAt_sin s).const_mul (1 / 4 : ℝ))).deriv.trans (zero_add _)
  have hdR1 : deriv ϕR = fun s ↦ -(1 / 4) * Real.cos s := funext fun s ↦ by
    refine ((hasDerivAt_const s (1 / 2 : ℝ)).sub
      ((Real.hasDerivAt_sin s).const_mul (1 / 4 : ℝ))).deriv.trans ?_
    ring
  have hdL2 : iteratedDeriv 2 ϕL = fun s ↦ -(1 / 4) * Real.sin s := funext fun s ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdL1]
    refine ((Real.hasDerivAt_cos s).const_mul (1 / 4 : ℝ)).deriv.trans ?_
    ring
  have hdR2 : iteratedDeriv 2 ϕR = fun s ↦ (1 / 4) * Real.sin s := funext fun s ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdR1]
    refine ((Real.hasDerivAt_cos s).const_mul (-(1 / 4 : ℝ))).deriv.trans ?_
    ring
  have hdL3 : iteratedDeriv 3 ϕL = fun s ↦ -(1 / 4) * Real.cos s := funext fun s ↦ by
    rw [iteratedDeriv_succ, hdL2]
    exact ((Real.hasDerivAt_sin s).const_mul (-(1 / 4 : ℝ))).deriv
  have hdR3 : iteratedDeriv 3 ϕR = fun s ↦ (1 / 4) * Real.cos s := funext fun s ↦ by
    rw [iteratedDeriv_succ, hdR2]
    exact ((Real.hasDerivAt_sin s).const_mul (1 / 4 : ℝ)).deriv
  have hML : ∀ s ≤ 0, |ϕL s| ≤ (1 : ℝ) ∧ |deriv ϕL s| ≤ 1 ∧
      |iteratedDeriv 2 ϕL s| ≤ 1 ∧ |iteratedDeriv 3 ϕL s| ≤ 1 := by
    intro s _
    have hs := Real.abs_sin_le_one s
    have hc := Real.abs_cos_le_one s
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [ϕL]
      calc |1 / 2 + (1 / 4) * Real.sin s|
          ≤ |1 / 2| + |(1 / 4) * Real.sin s| := abs_add_le _ _
        _ = 1 / 2 + (1 / 4) * |Real.sin s| := by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        _ ≤ 1 / 2 + (1 / 4) * 1 := by gcongr
        _ ≤ 1 := by norm_num
    · rw [hdL1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith
    · rw [hdL2, abs_mul, abs_of_neg (by norm_num : (-(1 / 4 : ℝ)) < 0)]; linarith
    · rw [hdL3, abs_mul, abs_of_neg (by norm_num : (-(1 / 4 : ℝ)) < 0)]; linarith
  have hMR : ∀ s ≥ 0, |ϕR s| ≤ (1 : ℝ) ∧ |deriv ϕR s| ≤ 1 ∧
      |iteratedDeriv 2 ϕR s| ≤ 1 ∧ |iteratedDeriv 3 ϕR s| ≤ 1 := by
    intro s _
    have hs := Real.abs_sin_le_one s
    have hc := Real.abs_cos_le_one s
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [ϕR]
      calc |1 / 2 - (1 / 4) * Real.sin s|
          ≤ |1 / 2| + |(1 / 4) * Real.sin s| := abs_sub _ _
        _ = 1 / 2 + (1 / 4) * |Real.sin s| := by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        _ ≤ 1 / 2 + (1 / 4) * 1 := by gcongr
        _ ≤ 1 := by norm_num
    · rw [hdR1, abs_mul, abs_of_neg (by norm_num : (-(1 / 4 : ℝ)) < 0)]; linarith
    · rw [hdR2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith
    · rw [hdR3, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith
  have h0_val : ϕL 0 = ϕR 0 := by simp [ϕL, ϕR]
  have h0_d2 : iteratedDeriv 2 ϕL 0 = iteratedDeriv 2 ϕR 0 := by
    rw [hdL2, hdR2]
    simp
  have hd_diff : deriv ϕL 0 - deriv ϕR 0 = 1 / 2 := by
    rw [hdL1, hdR1]
    simp only [Real.cos_zero]
    norm_num
  have hr₁ : charPoly 10 17 8 (↑(-(2 : ℝ))) = 0 := by
    rw [charPoly_apply]; push_cast; norm_num
  have hr₂ : charPoly 10 17 8 (↑(-(1 / 2 : ℝ))) = 0 := by
    rw [charPoly_apply]; push_cast; norm_num
  have hr₃ : charPoly 10 17 8 (↑(4 / 5 : ℝ)) = 0 := by
    rw [charPoly_apply]; push_cast; norm_num
  have hint := integral_greenKernel_mul_diffOp_piecewise (by norm_num : (0 : ℝ) < 10)
    (by norm_num : (-2 : ℝ) < -(1 / 2)) (by norm_num : (-(1 / 2 : ℝ)) < 0)
    (by norm_num : (0 : ℝ) < 4 / 5) hr₁ hr₂ hr₃
    hL_cd hR_cd h0_val h0_d2 hML hMR
  refine ⟨10, 17, 8, -2, -(1 / 2), 4 / 5, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, hr₁, hr₂, hr₃,
    ϕL, ϕR, hL_cd, hR_cd, h0_val, h0_d2, ?_, fun t ↦ (hint t).2, ?_⟩
  · intro hEq
    linarith
  · rw [(hint 0).2, deriv_greenKernel_formula (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) 0, greenKernel_apply]
    simp only [lt_irrefl, ↓reduceIte, mul_zero, Real.exp_zero, mul_one,
      greenCoeff₁_apply, greenCoeff₂_apply, ϕL, ϕR, Real.sin_zero, hd_diff]
    norm_num

private noncomputable def ceCornerHistFun (ψ : HistorySpace 0) : ℝ :=
  let u := max (0 : ℝ) (min (1 / 20) (ψ ⟨0, by norm_num, le_rfl⟩))
  (1 / 1000 : ℝ) * u * (1 / 20 - u)

private lemma ceCornerHistFun_condC1 : CondC1 le_rfl (1 / 20) ceCornerHistFun := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · dsimp [ceCornerHistFun]
    norm_num
  · dsimp [ceCornerHistFun]
    norm_num
  · intro u hu0 hu1
    have hclamp : max (0 : ℝ) (min (1 / 20) u) = u := by
      rw [min_eq_right hu1.le, max_eq_right hu0.le]
    dsimp [ceCornerHistFun]
    rw [hclamp]
    have h1u : 0 < 1 / 20 - u := by linarith
    positivity

private lemma ceCornerHistFun_condC2 :
    CondC2 130 (by norm_num) le_rfl (1 / 20) 56 ceCornerHistFun := by
  refine ⟨⟨1 / 1000, by norm_num, LipschitzWith.of_dist_le_mul fun φ ψ ↦ ?_⟩, by norm_num, ?_⟩
  · set u := max (0 : ℝ) (min (1 / 20) (φ ⟨0, by norm_num, le_rfl⟩))
    set v := max (0 : ℝ) (min (1 / 20) (ψ ⟨0, by norm_num, le_rfl⟩))
    have hu0 : 0 ≤ u := le_max_left 0 _
    have hu1 : u ≤ 1 / 20 := max_le (by norm_num) (min_le_left (1 / 20) _)
    have hv0 : 0 ≤ v := le_max_left 0 _
    have hv1 : v ≤ 1 / 20 := max_le (by norm_num) (min_le_left (1 / 20) _)
    have huv : |u - v| ≤ dist φ ψ := by
      have h1 : |u - v| ≤ |φ ⟨0, by norm_num, le_rfl⟩ - ψ ⟨0, by norm_num, le_rfl⟩| := by
        have habs1 := neg_abs_le (φ ⟨0, by norm_num, le_rfl⟩ - ψ ⟨0, by norm_num, le_rfl⟩)
        have habs2 := le_abs_self (φ ⟨0, by norm_num, le_rfl⟩ - ψ ⟨0, by norm_num, le_rfl⟩)
        dsimp [u, v]
        rcases le_total (φ ⟨0, by norm_num, le_rfl⟩) 0 with hφ0 | hφ0 <;>
        rcases le_total (φ ⟨0, by norm_num, le_rfl⟩) (1 / 20) with hφ1 | hφ1 <;>
        rcases le_total (ψ ⟨0, by norm_num, le_rfl⟩) 0 with hψ0 | hψ0 <;>
        rcases le_total (ψ ⟨0, by norm_num, le_rfl⟩) (1 / 20) with hψ1 | hψ1 <;>
        simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right,
          hφ0, hφ1, hψ0, hψ1, (by norm_num : (0 : ℝ) ≤ 1 / 20)] <;>
        rw [abs_le] <;> constructor <;> linarith
      refine h1.trans ?_
      rw [dist_eq_norm, ← Real.norm_eq_abs]
      exact ContinuousMap.norm_coe_le_norm (φ - ψ) ⟨0, by norm_num, le_rfl⟩
    rw [Real.dist_eq]
    have hdiff : ceCornerHistFun φ - ceCornerHistFun ψ =
        (1 / 1000 : ℝ) * (u - v) * (1 / 20 - u - v) := by
      dsimp [ceCornerHistFun]
      ring
    rw [hdiff, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000)]
    have h1uv : |1 / 20 - u - v| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    calc (1 / 1000 : ℝ) * |u - v| * |1 / 20 - u - v|
        ≤ (1 / 1000 : ℝ) * dist φ ψ * 1 := by gcongr
      _ = ((1 / 1000 : NNReal) : ℝ) * dist φ ψ := by norm_num
  · intro φ ψ hord
    let z₀ : Set.Icc (-(130 * (0 : ℝ))) 0 := ⟨0, by norm_num, le_rfl⟩
    have hψ0 : 0 ≤ ψ z₀ := (hord z₀).1
    have hψφ : ψ z₀ ≤ φ z₀ := (hord z₀).2.1
    have hφ1 : φ z₀ ≤ 1 / 20 := (hord z₀).2.2
    have hφ_clamp : max (0 : ℝ) (min (1 / 20) (φ ⟨0, by norm_num, le_rfl⟩)) = φ z₀ := by
      rw [min_eq_right hφ1, max_eq_right (hψ0.trans hψφ)]
    have hψ_clamp : max (0 : ℝ) (min (1 / 20) (ψ ⟨0, by norm_num, le_rfl⟩)) = ψ z₀ := by
      rw [min_eq_right (hψφ.trans hφ1), max_eq_right hψ0]
    simp only [scaledReaction_apply, ceCornerHistFun, scaledHistory_apply, mul_zero,
      hφ_clamp, hψ_clamp]
    nlinarith

private lemma ceCornerGreen_pos_bounds (x : ℝ) (hx : 0 ≤ x) :
    0 < -greenKernel 130 (-(4 / 5)) (-(1 / 2)) (14 / 13) x ∧
    -greenKernel 130 (-(4 / 5)) (-(1 / 2)) (14 / 13) x ≤
      (2 / 123) * Real.exp (-(1 / 2) * x) := by
  have hG_neg : greenKernel 130 (-(4 / 5)) (-(1 / 2)) (14 / 13) x < 0 :=
    greenKernel_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num) x
  refine ⟨neg_pos.2 hG_neg, ?_⟩
  rw [greenKernel_apply]
  simp only [not_lt.2 hx, ↓reduceIte, greenCoeff₁_apply, greenCoeff₂_apply]
  have hp : 0 < Real.exp (-(4 / 5) * x) := Real.exp_pos _
  linarith

private lemma ceCornerGreen_neg_bounds (x : ℝ) (hx : x < 0) :
    0 < -greenKernel 130 (-(4 / 5)) (-(1 / 2)) (14 / 13) x ∧
    -greenKernel 130 (-(4 / 5)) (-(1 / 2)) (14 / 13) x ≤
      (13 / 5002) * Real.exp ((14 / 13) * x) := by
  have hG_neg : greenKernel 130 (-(4 / 5)) (-(1 / 2)) (14 / 13) x < 0 :=
    greenKernel_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num) x
  refine ⟨neg_pos.2 hG_neg, ?_⟩
  rw [greenKernel_apply]
  simp only [hx, ↓reduceIte, greenCoeff₃_apply]
  have hconst :
      -(-1 / (130 * (14 / 13 - -(4 / 5 : ℝ)) * (14 / 13 - -(1 / 2)))) = 13 / 5002 := by
    norm_num
  rw [← neg_mul, hconst]

private lemma ceCornerJump_lower_bound :
    (1 / 100 : ℝ) * Real.exp (-(7 / 4)) ≤
      (130 * deriv (greenKernel 130 (-(4 / 5)) (-(1 / 2)) (14 / 13)) (7 / 2) +
        29 * greenKernel 130 (-(4 / 5)) (-(1 / 2)) (14 / 13) (7 / 2)) *
      (35839 / 562500) := by
  have ht : (0 : ℝ) < 7 / 2 := by norm_num
  rw [deriv_greenKernel_formula (by norm_num) (by norm_num) (by norm_num) (by norm_num) (7 / 2),
    greenKernel_apply]
  simp only [not_lt.2 ht.le, ↓reduceIte, greenCoeff₁_apply, greenCoeff₂_apply]
  have hexp_split :
      Real.exp (-(4 / 5 : ℝ) * (7 / 2)) = Real.exp (-(21 / 20) : ℝ) * Real.exp (-(7 / 4)) := by
    rw [← Real.exp_add]; ring_nf
  have hexp_sum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 21 / 20) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hexp_sum
  have hexp_prod : Real.exp (-(21 / 20 : ℝ)) * Real.exp (21 / 20 : ℝ) = 1 := by
    rw [← Real.exp_add]; simp
  have hexp_pos : 0 < Real.exp (-(21 / 20 : ℝ)) := Real.exp_pos _
  have hexp_le : Real.exp (-(21 / 20 : ℝ)) ≤ 800 / 2081 := by
    nlinarith
  have hexp_base : 0 < Real.exp (-(7 / 4 : ℝ)) := Real.exp_pos _
  have hcoeff :
      130 * -(-(4 / 5) * (-1 / (130 * (-(4 / 5) - -(1 / 2)) * (-(4 / 5) - 14 / 13))) *
          Real.exp (-(4 / 5) * (7 / 2)) +
        -(1 / 2) * (-1 / (130 * (-(1 / 2) - -(4 / 5)) * (-(1 / 2) - 14 / 13))) *
          Real.exp (-(1 / 2) * (7 / 2))) +
      29 * -(-1 / (130 * (-(4 / 5) - -(1 / 2)) * (-(4 / 5) - 14 / 13)) *
          Real.exp (-(4 / 5) * (7 / 2)) +
        -1 / (130 * (-(1 / 2) - -(4 / 5)) * (-(1 / 2) - 14 / 13)) *
          Real.exp (-(1 / 2) * (7 / 2))) =
      (24 / 41) * Real.exp (-(7 / 4)) - (125 / 122) * Real.exp (-(4 / 5) * (7 / 2)) := by
    rw [show -(1 / 2 : ℝ) * (7 / 2) = -(7 / 4) by norm_num]
    ring
  rw [hcoeff, hexp_split]
  nlinarith

private noncomputable def ceCornerSupL (s : ℝ) : ℝ :=
  (1 / 25) * Real.exp ((89 / 100) * s) + 0 * Real.exp (0 * s)

private noncomputable def ceCornerSupR (s : ℝ) : ℝ :=
  (1 / 20) + (-(44228 / 1254375) * Real.exp (-(1 / 200) * s) +
    (126737 / 5017500) * Real.exp (-(28 / 25) * s))

private noncomputable def ceCornerSup (s : ℝ) : ℝ :=
  if s < 0 then ceCornerSupL s else ceCornerSupR s

private lemma ceCornerSup_derivs :
    ContDiff ℝ 3 ceCornerSupL ∧ ContDiff ℝ 3 ceCornerSupR ∧
    (deriv ceCornerSupL = fun s ↦ (89 / 2500) * Real.exp ((89 / 100) * s)) ∧
    (iteratedDeriv 2 ceCornerSupL = fun s ↦ (7921 / 250000) * Real.exp ((89 / 100) * s)) ∧
    (iteratedDeriv 3 ceCornerSupL = fun s ↦ (704969 / 25000000) * Real.exp ((89 / 100) * s)) ∧
    (deriv ceCornerSupR = fun s ↦
      (11057 / 62718750) * Real.exp (-(1 / 200) * s) +
        (-(887159 / 31359375)) * Real.exp (-(28 / 25) * s)) ∧
    (iteratedDeriv 2 ceCornerSupR = fun s ↦
      -(11057 / 12543750000) * Real.exp (-(1 / 200) * s) +
        (24840452 / 783984375) * Real.exp (-(28 / 25) * s)) ∧
    (iteratedDeriv 3 ceCornerSupR = fun s ↦
      (11057 / 2508750000000) * Real.exp (-(1 / 200) * s) +
        (-(695532656 / 19599609375)) * Real.exp (-(28 / 25) * s)) := by
  have hL_cd : ContDiff ℝ 3 ceCornerSupL := contDiff_exp_comb (1 / 25) (89 / 100) 0 0 3
  have hR_cd : ContDiff ℝ 3 ceCornerSupR :=
    contDiff_const.add
      (contDiff_exp_comb (-(44228 / 1254375)) (-(1 / 200)) (126737 / 5017500) (-(28 / 25)) 3)
  have hdL1 : deriv ceCornerSupL = fun s ↦ (89 / 2500) * Real.exp ((89 / 100) * s) :=
    funext fun s ↦ by
      have h := congrFun (deriv_exp_comb (1 / 25) (89 / 100) 0 0) s
      change deriv ceCornerSupL s = _ at h
      refine h.trans ?_
      ring
  have hdL2 : iteratedDeriv 2 ceCornerSupL =
      fun s ↦ (7921 / 250000) * Real.exp ((89 / 100) * s) :=
    funext fun s ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hdL1]
      have h := (hasDerivAt_exp_comb (89 / 2500) (89 / 100) 0 0 s).deriv
      simp only [zero_mul, add_zero] at h
      refine h.trans ?_
      ring
  have hdL3 : iteratedDeriv 3 ceCornerSupL =
      fun s ↦ (704969 / 25000000) * Real.exp ((89 / 100) * s) :=
    funext fun s ↦ by
      rw [iteratedDeriv_succ, hdL2]
      have h := (hasDerivAt_exp_comb (7921 / 250000) (89 / 100) 0 0 s).deriv
      simp only [zero_mul, add_zero] at h
      refine h.trans ?_
      ring
  have hdR1 : deriv ceCornerSupR = fun s ↦
      (11057 / 62718750) * Real.exp (-(1 / 200) * s) +
        (-(887159 / 31359375)) * Real.exp (-(28 / 25) * s) := funext fun s ↦ by
    have h := ((hasDerivAt_exp_comb (-(44228 / 1254375)) (-(1 / 200)) (126737 / 5017500)
      (-(28 / 25)) s).const_add (1 / 20 : ℝ)).deriv
    change deriv ceCornerSupR s = _ at h
    refine h.trans ?_
    ring
  have hdR2 : iteratedDeriv 2 ceCornerSupR = fun s ↦
      -(11057 / 12543750000) * Real.exp (-(1 / 200) * s) +
        (24840452 / 783984375) * Real.exp (-(28 / 25) * s) := funext fun s ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdR1]
    have h := (hasDerivAt_exp_comb (11057 / 62718750) (-(1 / 200)) (-(887159 / 31359375))
      (-(28 / 25)) s).deriv
    refine h.trans ?_
    ring
  have hdR3 : iteratedDeriv 3 ceCornerSupR = fun s ↦
      (11057 / 2508750000000) * Real.exp (-(1 / 200) * s) +
        (-(695532656 / 19599609375)) * Real.exp (-(28 / 25) * s) := funext fun s ↦ by
    rw [iteratedDeriv_succ, hdR2]
    have h := (hasDerivAt_exp_comb (-(11057 / 12543750000)) (-(1 / 200)) (24840452 / 783984375)
      (-(28 / 25)) s).deriv
    refine h.trans ?_
    ring
  exact ⟨hL_cd, hR_cd, hdL1, hdL2, hdL3, hdR1, hdR2, hdR3⟩

private lemma ceCornerSup_props :
    ceCornerSupL 0 = ceCornerSupR 0 ∧
    iteratedDeriv 2 ceCornerSupL 0 = iteratedDeriv 2 ceCornerSupR 0 ∧
    deriv ceCornerSupL 0 - deriv ceCornerSupR 0 = 35839 / 562500 ∧
    Continuous ceCornerSup ∧
    (∀ s : ℝ, 0 ≤ ceCornerSup s ∧ ceCornerSup s ≤ 1 / 20) ∧
    (∀ s ≤ 0, |ceCornerSupL s| ≤ (1 : ℝ) ∧ |deriv ceCornerSupL s| ≤ 1 ∧
      |iteratedDeriv 2 ceCornerSupL s| ≤ 1 ∧ |iteratedDeriv 3 ceCornerSupL s| ≤ 1) ∧
    (∀ s ≥ 0, |ceCornerSupR s| ≤ (1 : ℝ) ∧ |deriv ceCornerSupR s| ≤ 1 ∧
      |iteratedDeriv 2 ceCornerSupR s| ≤ 1 ∧ |iteratedDeriv 3 ceCornerSupR s| ≤ 1) := by
  obtain ⟨hL_cd, hR_cd, hdL1, hdL2, hdL3, hdR1, hdR2, hdR3⟩ := ceCornerSup_derivs
  have h0_val : ceCornerSupL 0 = ceCornerSupR 0 := by
    dsimp [ceCornerSupL, ceCornerSupR]
    norm_num
  have h0_d2 : iteratedDeriv 2 ceCornerSupL 0 = iteratedDeriv 2 ceCornerSupR 0 := by
    rw [hdL2, hdR2]
    norm_num
  have hjump : deriv ceCornerSupL 0 - deriv ceCornerSupR 0 = 35839 / 562500 := by
    rw [hdL1, hdR1]
    norm_num
  have hcont : Continuous ceCornerSup := by
    have heq : ceCornerSup = fun s ↦ if s ≤ 0 then ceCornerSupL s else ceCornerSupR s :=
      funext fun s ↦ by
        rcases lt_trichotomy s 0 with hlt | rfl | hgt
        · simp [ceCornerSup, hlt, hlt.le]
        · simp [ceCornerSup, h0_val]
        · simp [ceCornerSup, not_lt.2 hgt.le, not_le.2 hgt]
    rw [heq]
    exact Continuous.if_le hL_cd.continuous hR_cd.continuous continuous_id continuous_const
      fun s hs ↦ by rw [hs, h0_val]
  have hL_range : ∀ s ≤ 0, 0 ≤ ceCornerSupL s ∧ ceCornerSupL s ≤ 1 / 25 := by
    intro s hs
    have he1 : Real.exp ((89 / 100) * s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hp : 0 < Real.exp ((89 / 100) * s) := Real.exp_pos _
    dsimp [ceCornerSupL]
    simp only [zero_mul, add_zero]
    exact ⟨by linarith, by linarith⟩
  have hR_range : ∀ s ≥ 0, 0 ≤ ceCornerSupR s ∧ ceCornerSupR s ≤ 1 / 20 := by
    intro s hs
    have he1 : Real.exp (-(1 / 200) * s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have he2 : Real.exp (-(28 / 25) * s) ≤ Real.exp (-(1 / 200) * s) :=
      Real.exp_le_exp.2 (by linarith)
    have hp2 : 0 < Real.exp (-(28 / 25) * s) := Real.exp_pos _
    dsimp [ceCornerSupR]
    exact ⟨by linarith, by linarith⟩
  refine ⟨h0_val, h0_d2, hjump, hcont, ?_, ?_, ?_⟩
  · intro s
    rcases lt_or_ge s 0 with hlt | hge
    · simp only [ceCornerSup, hlt, ↓reduceIte]
      obtain ⟨hl, hu⟩ := hL_range s hlt.le
      exact ⟨hl, by linarith⟩
    · simp only [ceCornerSup, not_lt.2 hge, ↓reduceIte]
      exact hR_range s hge
  · intro s hs
    obtain ⟨hl, hu⟩ := hL_range s hs
    have he1 : Real.exp ((89 / 100) * s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hp : 0 < Real.exp ((89 / 100) * s) := Real.exp_pos _
    rw [hdL1, hdL2, hdL3]
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
      abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · intro s hs
    obtain ⟨hl, hu⟩ := hR_range s hs
    have he1 : Real.exp (-(1 / 200) * s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have he2 : Real.exp (-(28 / 25) * s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hp1 : 0 < Real.exp (-(1 / 200) * s) := Real.exp_pos _
    have hp2 : 0 < Real.exp (-(28 / 25) * s) := Real.exp_pos _
    rw [hdR1, hdR2, hdR3]
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
      abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

private noncomputable def ceCornerSupRes (s : ℝ) : ℝ :=
  diffOp 130 29 56 ceCornerSup s +
    H_op 130 56 (by norm_num) le_rfl ceCornerHistFun ceCornerSup ceCornerSup_props.2.2.2.1 s

private lemma ceCornerSup_residual_bounds :
    (∀ s : ℝ, s ≠ 0 → ceCornerSupRes s ≤ 0) ∧
    (∀ s < 0, -ceCornerSupRes s ≤ (108313 / 2500000) * Real.exp ((89 / 100) * s)) ∧
    (∀ s > 0, -ceCornerSupRes s ≤
      (5755909319 / 250875000000) * Real.exp (-(1 / 200) * s) +
        (65649766 / 3919921875) * Real.exp (-(28 / 25) * s)) := by
  obtain ⟨_, _, hdL1, hdL2, hdL3, hdR1, hdR2, hdR3⟩ := ceCornerSup_derivs
  have hbound := ceCornerSup_props.2.2.2.2.1
  have hclamp : ∀ s : ℝ, max (0 : ℝ) (min (1 / 20) (ceCornerSup s)) = ceCornerSup s := fun s ↦ by
    rw [min_eq_right (hbound s).2, max_eq_right (hbound s).1]
  have hL_eval : ∀ s < 0,
      ceCornerSupRes s =
        -(108313 / 2500000) * Real.exp ((89 / 100) * s) +
          (1 / 1000) * ceCornerSupL s * (1 / 20 - ceCornerSupL s) := by
    intro s hs
    have heq : ceCornerSup =ᶠ[nhds s] ceCornerSupL :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hs) fun x hx ↦ by
        simp [ceCornerSup, Set.mem_Iio.1 hx]
    have hϕs : ceCornerSup s = ceCornerSupL s := by simp [ceCornerSup, hs]
    have hce : ceCornerSupRes s =
        diffOp 130 29 56 ceCornerSup s +
          H_op 130 56 (by norm_num) le_rfl ceCornerHistFun ceCornerSup
            ceCornerSup_props.2.2.2.1 s := rfl
    rw [hce, diffOp_apply, H_op_apply, scaledReaction_apply, heq.deriv_eq,
      heq.iteratedDeriv_eq 2, heq.iteratedDeriv_eq 3, ceCornerHistFun,
      scaledHistory_apply, historySegment_apply]
    simp only [mul_zero, add_zero, hclamp]
    rw [hϕs, hdL1, hdL2, hdL3]
    dsimp [ceCornerSupL]
    simp only [zero_mul, add_zero]
    ring
  have hR_eval : ∀ s > 0,
      ceCornerSupRes s =
        -(5755909319 / 250875000000) * Real.exp (-(1 / 200) * s) -
          (65649766 / 3919921875) * Real.exp (-(28 / 25) * s) +
          (1 / 1000) * ceCornerSupR s * (1 / 20 - ceCornerSupR s) := by
    intro s hs
    have heq : ceCornerSup =ᶠ[nhds s] ceCornerSupR :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) fun x hx ↦ by
        simp [ceCornerSup, not_lt.2 (Set.mem_Ioi.1 hx).le]
    have hϕs : ceCornerSup s = ceCornerSupR s := by simp [ceCornerSup, not_lt.2 hs.le]
    have hce : ceCornerSupRes s =
        diffOp 130 29 56 ceCornerSup s +
          H_op 130 56 (by norm_num) le_rfl ceCornerHistFun ceCornerSup
            ceCornerSup_props.2.2.2.1 s := rfl
    rw [hce, diffOp_apply, H_op_apply, scaledReaction_apply, heq.deriv_eq,
      heq.iteratedDeriv_eq 2, heq.iteratedDeriv_eq 3, ceCornerHistFun,
      scaledHistory_apply, historySegment_apply]
    simp only [mul_zero, add_zero, hclamp]
    rw [hϕs, hdR1, hdR2, hdR3]
    dsimp [ceCornerSupR]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro s hs0
    rcases lt_or_gt_of_ne hs0 with hlt | hgt
    · rw [hL_eval s hlt]
      have hϕs : ceCornerSup s = ceCornerSupL s := by simp [ceCornerSup, hlt]
      have h0 : 0 ≤ ceCornerSupL s := hϕs ▸ (hbound s).1
      have h1 : ceCornerSupL s ≤ 1 / 20 := hϕs ▸ (hbound s).2
      have hf : (1 / 1000 : ℝ) * ceCornerSupL s * (1 / 20 - ceCornerSupL s) ≤
          (1 / 500000) * Real.exp ((89 / 100) * s) := by
        calc (1 / 1000 : ℝ) * ceCornerSupL s * (1 / 20 - ceCornerSupL s)
            ≤ (1 / 1000 : ℝ) * ceCornerSupL s * (1 / 20) := by gcongr; linarith
          _ = (1 / 500000) * Real.exp ((89 / 100) * s) := by
              dsimp [ceCornerSupL]; simp only [zero_mul, add_zero]; ring
      have hp : 0 < Real.exp ((89 / 100) * s) := Real.exp_pos _
      linarith
    · rw [hR_eval s hgt]
      have hϕs : ceCornerSup s = ceCornerSupR s := by simp [ceCornerSup, not_lt.2 hgt.le]
      have h0 : 0 ≤ ceCornerSupR s := hϕs ▸ (hbound s).1
      have h1 : ceCornerSupR s ≤ 1 / 20 := hϕs ▸ (hbound s).2
      have hp2 : 0 < Real.exp (-(28 / 25) * s) := Real.exp_pos _
      have hf : (1 / 1000 : ℝ) * ceCornerSupR s * (1 / 20 - ceCornerSupR s) ≤
          (11057 / 6271875000) * Real.exp (-(1 / 200) * s) := by
        calc (1 / 1000 : ℝ) * ceCornerSupR s * (1 / 20 - ceCornerSupR s)
            ≤ (1 / 1000 : ℝ) * (1 / 20) * (1 / 20 - ceCornerSupR s) := by gcongr
          _ ≤ (1 / 20000 : ℝ) * ((44228 / 1254375) * Real.exp (-(1 / 200) * s)) := by
              dsimp [ceCornerSupR]; linarith
          _ = (11057 / 6271875000) * Real.exp (-(1 / 200) * s) := by ring
      have hp1 : 0 < Real.exp (-(1 / 200) * s) := Real.exp_pos _
      linarith
  · intro s hs
    rw [hL_eval s hs]
    have hϕs : ceCornerSup s = ceCornerSupL s := by simp [ceCornerSup, hs]
    have h0 : 0 ≤ ceCornerSupL s := hϕs ▸ (hbound s).1
    have h1 : 0 ≤ 1 / 20 - ceCornerSupL s := sub_nonneg.2 (hϕs ▸ (hbound s).2)
    have hf0 : 0 ≤ (1 / 1000 : ℝ) * ceCornerSupL s * (1 / 20 - ceCornerSupL s) := by positivity
    linarith
  · intro s hs
    rw [hR_eval s hs]
    have hϕs : ceCornerSup s = ceCornerSupR s := by simp [ceCornerSup, not_lt.2 hs.le]
    have h0 : 0 ≤ ceCornerSupR s := hϕs ▸ (hbound s).1
    have h1 : 0 ≤ 1 / 20 - ceCornerSupR s := sub_nonneg.2 (hϕs ▸ (hbound s).2)
    have hf0 : 0 ≤ (1 / 1000 : ℝ) * ceCornerSupR s * (1 / 20 - ceCornerSupR s) := by positivity
    linarith

private lemma ceCornerSup_int_bound
    (hint : Integrable (fun s : ℝ ↦
      greenKernel 130 (-(4 / 5)) (-(1 / 2)) (14 / 13) (7 / 2 - s) * ceCornerSupRes s)) :
    (∫ s : ℝ, greenKernel 130 (-(4 / 5)) (-(1 / 2)) (14 / 13) (7 / 2 - s) * ceCornerSupRes s) ≤
      (1 / 1000 : ℝ) * Real.exp (-(7 / 4)) + (1 / 1000) := by
  let G : ℝ → ℝ := greenKernel 130 (-(4 / 5)) (-(1 / 2)) (14 / 13)
  let domL : ℝ → ℝ := fun s ↦
    (108313 / 153750000) * Real.exp (-(7 / 4)) * Real.exp ((139 / 100) * s)
  let domM1 : ℝ → ℝ := fun s ↦
    (131299532 / 482150390625) * Real.exp (-(7 / 4)) * Real.exp (-(31 / 50) * s)
  let domM0 : ℝ → ℝ := fun s ↦
    (5755909319 / 15428812500000) * Real.exp (-(7 / 4)) * Real.exp ((99 / 200) * s)
  let domR : ℝ → ℝ := fun s ↦
    (193493911 / 1875750000000) * Real.exp ((14 / 13) * (7 / 2 - s))
  let dom1 : ℝ → ℝ := fun s ↦ if s ≤ 0 then domL s else if s ≤ 7 / 2 then domM1 s else 0
  let dom2 : ℝ → ℝ := fun s ↦ if s ≤ 0 then 0 else if s ≤ 7 / 2 then domM0 s else domR s
  have hdomL_int : IntegrableOn domL (Set.Iic 0) :=
    (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 139 / 100) 0).const_mul _
  have hdomM1_cont : Continuous domM1 :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hdomM0_cont : Continuous domM0 :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hdom1_int : Integrable dom1 := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      ← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 7 / 2)]
    refine (hdomL_int.congr_fun (fun s hs ↦ by simp [dom1, Set.mem_Iic.1 hs])
      measurableSet_Iic).union ?_
    refine (hdomM1_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self |>.congr_fun
      (fun s hs ↦ by simp [dom1, not_le.2 (Set.mem_Ioc.1 hs).1, (Set.mem_Ioc.1 hs).2])
      measurableSet_Ioc).union ((integrableOn_zero (μ := volume) (s := Set.Ioi (7 / 2))).congr_fun
      (fun s hs ↦ by
        have hgt : (7 / 2 : ℝ) < s := Set.mem_Ioi.1 hs
        simp [dom1, not_le.2 (by linarith : (0 : ℝ) < s), not_le.2 hgt]) measurableSet_Ioi)
  have hdomR_eq : ∀ s : ℝ,
      domR s = (193493911 / 1875750000000 * Real.exp (49 / 13)) * Real.exp (-(14 / 13) * s) :=
    fun s ↦ by
      dsimp [domR]
      rw [show (14 / 13 : ℝ) * (7 / 2 - s) = 49 / 13 + -(14 / 13) * s by ring, Real.exp_add]
      ring
  have hdomR_int : IntegrableOn domR (Set.Ioi (7 / 2)) :=
    IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Ioi (by norm_num : -(14 / 13 : ℝ) < 0) (7 / 2)).const_mul _)
      (fun s _ ↦ (hdomR_eq s).symm) measurableSet_Ioi
  have hdom2_int : Integrable dom2 := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      ← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 7 / 2)]
    refine ((integrableOn_zero (μ := volume) (s := Set.Iic (0 : ℝ))).congr_fun
      (fun s hs ↦ by simp [dom2, Set.mem_Iic.1 hs]) measurableSet_Iic).union ?_
    refine (hdomM0_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self |>.congr_fun
      (fun s hs ↦ by simp [dom2, not_le.2 (Set.mem_Ioc.1 hs).1, (Set.mem_Ioc.1 hs).2])
      measurableSet_Ioc).union (hdomR_int.congr_fun (fun s hs ↦ by
      have hgt : (7 / 2 : ℝ) < s := Set.mem_Ioi.1 hs
      simp [dom2, not_le.2 (by linarith : (0 : ℝ) < s), not_le.2 hgt]) measurableSet_Ioi)
  have hae_ne0 : ∀ᵐ s : ℝ, s ≠ 0 :=
    MeasureTheory.ae_iff.2 (by simp)
  have hae_le : ∀ᵐ s : ℝ, G (7 / 2 - s) * ceCornerSupRes s ≤ dom1 s + dom2 s := by
    refine hae_ne0.mono fun s hs0 ↦ ?_
    have hR0 : 0 ≤ -ceCornerSupRes s := neg_nonneg.2 (ceCornerSup_residual_bounds.1 s hs0)
    have hGR : G (7 / 2 - s) * ceCornerSupRes s = (-G (7 / 2 - s)) * (-ceCornerSupRes s) := by ring
    rw [hGR]
    rcases lt_or_gt_of_ne hs0 with hlt | hgt
    · simp only [dom1, dom2, hlt.le, ↓reduceIte, add_zero, domL]
      obtain ⟨_, hG_ub⟩ := ceCornerGreen_pos_bounds (7 / 2 - s) (by linarith)
      have hR_ub := ceCornerSup_residual_bounds.2.1 s hlt
      calc (-G (7 / 2 - s)) * (-ceCornerSupRes s)
          ≤ ((2 / 123) * Real.exp (-(1 / 2) * (7 / 2 - s))) *
              ((108313 / 2500000) * Real.exp ((89 / 100) * s)) := by gcongr
        _ = (108313 / 153750000) * Real.exp (-(7 / 4)) *
              (Real.exp ((1 / 2) * s) * Real.exp ((89 / 100) * s)) := by
            rw [show -(1 / 2) * (7 / 2 - s) = -(7 / 4) + (1 / 2) * s by ring, Real.exp_add]; ring
        _ = (108313 / 153750000) * Real.exp (-(7 / 4)) * Real.exp ((139 / 100) * s) := by
            rw [← Real.exp_add]; ring_nf
    · have hR_ub := ceCornerSup_residual_bounds.2.2 s hgt
      rcases le_or_gt s (7 / 2) with hle | hgt2
      · simp only [dom1, dom2, not_le.2 hgt, ↓reduceIte, hle]
        obtain ⟨hG_pos, hG_ub⟩ := ceCornerGreen_pos_bounds (7 / 2 - s) (by linarith)
        have hexp_mul : Real.exp (-(1 / 2) * (7 / 2 - s)) =
            Real.exp (-(7 / 4)) * Real.exp ((1 / 2) * s) := by
          rw [show -(1 / 2) * (7 / 2 - s) = -(7 / 4) + (1 / 2) * s by ring, Real.exp_add]
        have hpart0 : (-G (7 / 2 - s)) *
            ((5755909319 / 250875000000) * Real.exp (-(1 / 200) * s)) ≤ domM0 s := by
          calc (-G (7 / 2 - s)) * ((5755909319 / 250875000000) * Real.exp (-(1 / 200) * s))
              ≤ ((2 / 123) * Real.exp (-(1 / 2) * (7 / 2 - s))) *
                  ((5755909319 / 250875000000) * Real.exp (-(1 / 200) * s)) := by gcongr
            _ = (5755909319 / 15428812500000) * Real.exp (-(7 / 4)) *
                  (Real.exp ((1 / 2) * s) * Real.exp (-(1 / 200) * s)) := by rw [hexp_mul]; ring
            _ = domM0 s := by dsimp [domM0]; rw [← Real.exp_add]; ring_nf
        have hpart1 : (-G (7 / 2 - s)) *
            ((65649766 / 3919921875) * Real.exp (-(28 / 25) * s)) ≤ domM1 s := by
          calc (-G (7 / 2 - s)) * ((65649766 / 3919921875) * Real.exp (-(28 / 25) * s))
              ≤ ((2 / 123) * Real.exp (-(1 / 2) * (7 / 2 - s))) *
                  ((65649766 / 3919921875) * Real.exp (-(28 / 25) * s)) := by gcongr
            _ = (131299532 / 482150390625) * Real.exp (-(7 / 4)) *
                  (Real.exp ((1 / 2) * s) * Real.exp (-(28 / 25) * s)) := by rw [hexp_mul]; ring
            _ = domM1 s := by dsimp [domM1]; rw [← Real.exp_add]; ring_nf
        have hmul_ub : (-G (7 / 2 - s)) * (-ceCornerSupRes s) ≤
            (-G (7 / 2 - s)) * ((5755909319 / 250875000000) * Real.exp (-(1 / 200) * s) +
              (65649766 / 3919921875) * Real.exp (-(28 / 25) * s)) :=
          mul_le_mul_of_nonneg_left hR_ub hG_pos.le
        linarith
      · simp only [dom1, dom2, not_le.2 hgt, not_le.2 hgt2, ↓reduceIte, zero_add]
        obtain ⟨hG_pos, hG_ub⟩ := ceCornerGreen_neg_bounds (7 / 2 - s) (by linarith)
        have he1 : Real.exp (-(1 / 200) * s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        have he2 : Real.exp (-(28 / 25) * s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        have hpos_rhs : 0 ≤ (5755909319 / 250875000000 : ℝ) * Real.exp (-(1 / 200) * s) +
            (65649766 / 3919921875) * Real.exp (-(28 / 25) * s) := by positivity
        calc (-G (7 / 2 - s)) * (-ceCornerSupRes s)
            ≤ (-G (7 / 2 - s)) * ((5755909319 / 250875000000) * Real.exp (-(1 / 200) * s) +
                (65649766 / 3919921875) * Real.exp (-(28 / 25) * s)) :=
              mul_le_mul_of_nonneg_left hR_ub hG_pos.le
          _ ≤ ((13 / 5002) * Real.exp ((14 / 13) * (7 / 2 - s))) *
                ((5755909319 / 250875000000) * 1 + (65649766 / 3919921875) * 1) := by gcongr
          _ = domR s := by dsimp [domR]; ring
  have hdom1_val : (∫ s : ℝ, dom1 s) ≤
      (314477827609 / 332413765312500 : ℝ) * Real.exp (-(7 / 4)) := by
    have hL_val : (∫ s in Set.Iic 0, dom1 s) =
        (108313 / 213712500) * Real.exp (-(7 / 4)) := by
      rw [setIntegral_congr_fun (g := domL) measurableSet_Iic
        (fun s hs ↦ by simp [dom1, Set.mem_Iic.1 hs])]
      dsimp [domL]
      rw [integral_const_mul, integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 139 / 100) 0,
        mul_zero, Real.exp_zero]
      ring_nf
    have hM_val : (∫ s in Set.Ioc 0 (7 / 2), dom1 s) ≤
        (262599064 / 597866484375) * Real.exp (-(7 / 4)) := by
      rw [setIntegral_congr_fun (g := domM1) measurableSet_Ioc
        (fun s hs ↦ by simp [dom1, not_le.2 (Set.mem_Ioc.1 hs).1, (Set.mem_Ioc.1 hs).2]),
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 7 / 2)]
      let ant : ℝ → ℝ := fun s ↦
        -(262599064 / 597866484375) * Real.exp (-(7 / 4)) * Real.exp (-(31 / 50) * s)
      have hant : ∀ s ∈ Set.uIcc (0 : ℝ) (7 / 2), HasDerivAt ant (domM1 s) s := fun s _ ↦ by
        refine (((hasDerivAt_id s).const_mul (-(31 / 50 : ℝ))).exp.const_mul
          (-(262599064 / 597866484375 : ℝ) * Real.exp (-(7 / 4)))).congr_deriv ?_
        dsimp [domM1]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hant
        (hdomM1_cont.intervalIntegrable 0 (7 / 2))]
      dsimp [ant]
      have hp : 0 < Real.exp (-(7 / 4)) * Real.exp (-(31 / 50) * (7 / 2 : ℝ)) := by positivity
      rw [mul_zero, Real.exp_zero, mul_one]; linarith
    have hR_val : (∫ s in Set.Ioi (7 / 2), dom1 s) = 0 := by
      rw [setIntegral_congr_fun (g := fun _ ↦ (0 : ℝ)) measurableSet_Ioi (fun s hs ↦ by
        have hgt : (7 / 2 : ℝ) < s := Set.mem_Ioi.1 hs
        simp [dom1, not_le.2 (by linarith : (0 : ℝ) < s), not_le.2 hgt]), integral_zero]
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (@Iic_disjoint_Ioi ℝ _ 0 0 le_rfl) measurableSet_Ioi
        hdom1_int.integrableOn hdom1_int.integrableOn,
      ← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 7 / 2),
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        hdom1_int.integrableOn hdom1_int.integrableOn, hL_val, hR_val, add_zero]
    have hp74 : 0 < Real.exp (-(7 / 4 : ℝ)) := Real.exp_pos _
    linarith
  have hdom2_val : (∫ s : ℝ, dom2 s) ≤ 4432233760298999 / 5217777526500000000 := by
    have hL_val : (∫ s in Set.Iic 0, dom2 s) = 0 := by
      rw [setIntegral_congr_fun (g := fun _ ↦ (0 : ℝ)) measurableSet_Iic
        (fun s hs ↦ by simp [dom2, Set.mem_Iic.1 hs]), integral_zero]
    have hM_val : (∫ s in Set.Ioc 0 (7 / 2), dom2 s) ≤ 5755909319 / 7637262187500 := by
      rw [setIntegral_congr_fun (g := domM0) measurableSet_Ioc
        (fun s hs ↦ by simp [dom2, not_le.2 (Set.mem_Ioc.1 hs).1, (Set.mem_Ioc.1 hs).2]),
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 7 / 2)]
      let ant : ℝ → ℝ := fun s ↦
        (5755909319 / 7637262187500) * Real.exp (-(7 / 4)) * Real.exp ((99 / 200) * s)
      have hant : ∀ s ∈ Set.uIcc (0 : ℝ) (7 / 2), HasDerivAt ant (domM0 s) s := fun s _ ↦ by
        refine (((hasDerivAt_id s).const_mul (99 / 200 : ℝ)).exp.const_mul
          ((5755909319 / 7637262187500 : ℝ) * Real.exp (-(7 / 4)))).congr_deriv ?_
        dsimp [domM0]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hant
        (hdomM0_cont.intervalIntegrable 0 (7 / 2))]
      dsimp [ant]
      have hexp_comb : Real.exp (-(7 / 4)) * Real.exp ((99 / 200) * (7 / 2 : ℝ)) ≤ 1 := by
        rw [← Real.exp_add]; exact Real.exp_le_one_iff.2 (by norm_num)
      have hp0 : 0 < Real.exp (-(7 / 4)) := Real.exp_pos _
      rw [mul_zero, Real.exp_zero, mul_one]; linarith
    have hR_val : (∫ s in Set.Ioi (7 / 2), dom2 s) = 2515420843 / 26260500000000 := by
      rw [setIntegral_congr_fun (g := domR) measurableSet_Ioi (fun s hs ↦ by
        have hgt : (7 / 2 : ℝ) < s := Set.mem_Ioi.1 hs
        simp [dom2, not_le.2 (by linarith : (0 : ℝ) < s), not_le.2 hgt]),
        setIntegral_congr_fun (g := fun s ↦
          (193493911 / 1875750000000 * Real.exp (49 / 13)) * Real.exp (-(14 / 13) * s))
          measurableSet_Ioi (fun s _ ↦ hdomR_eq s),
        integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(14 / 13 : ℝ) < 0) (7 / 2)]
      have hexp_cancel : Real.exp (49 / 13 : ℝ) * Real.exp (-(14 / 13) * (7 / 2)) = 1 := by
        rw [← Real.exp_add]; norm_num
      calc (193493911 / 1875750000000 * Real.exp (49 / 13)) *
            (-Real.exp (-(14 / 13) * (7 / 2)) / -(14 / 13))
          = (193493911 / 1875750000000 * (13 / 14)) *
              (Real.exp (49 / 13) * Real.exp (-(14 / 13) * (7 / 2))) := by ring
        _ = 2515420843 / 26260500000000 := by rw [hexp_cancel]; norm_num
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (@Iic_disjoint_Ioi ℝ _ 0 0 le_rfl) measurableSet_Ioi
        hdom2_int.integrableOn hdom2_int.integrableOn,
      ← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 7 / 2),
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        hdom2_int.integrableOn hdom2_int.integrableOn, hL_val, zero_add]
    linarith
  have htot : (∫ s : ℝ, dom1 s + dom2 s) ≤ (1 / 1000 : ℝ) * Real.exp (-(7 / 4)) + (1 / 1000) := by
    rw [integral_add hdom1_int hdom2_int]
    have hp74 : 0 < Real.exp (-(7 / 4 : ℝ)) := Real.exp_pos _
    linarith
  exact (integral_mono_ae hint (hdom1_int.add hdom2_int) hae_le).trans htot

/-- Concrete witness for lines 1550–1707: for `(c, D, β) = (130, 29, 56)` with roots
`-4/5 < -1/2 < 0 < 14/13`, a piecewise-`C^3` supersolution `overline_ϕ` with
`overline_ϕ'(0^+) < overline_ϕ'(0^-)` satisfies `overline_ϕ(t) < F(overline_ϕ)(t)` at `t = 7/2`. -/
theorem erratum_cornered_supersolution_exceeds_F :
    ∃ (c D β τ K : ℝ) (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) (hτ : 0 ≤ τ)
      (f : HistorySpace τ → ℝ) (_hC1 : CondC1 hτ K f) (_hC2 : CondC2 c hc hτ K β f)
      (hC3 : CondC3 c hc hτ K β f) (lam₁ lam₂ lam₃ : ℝ),
      lam₁ < lam₂ ∧ lam₂ < 0 ∧ 0 < lam₃ ∧
      charPoly c D β (lam₁ : ℂ) = 0 ∧
      charPoly c D β (lam₂ : ℂ) = 0 ∧
      charPoly c D β (lam₃ : ℂ) = 0 ∧
      ∃ (ϕL ϕR : ℝ → ℝ),
        ContDiff ℝ 3 ϕL ∧ ContDiff ℝ 3 ϕR ∧
        ϕL 0 = ϕR 0 ∧ iteratedDeriv 2 ϕL 0 = iteratedDeriv 2 ϕR 0 ∧
        deriv ϕR 0 < deriv ϕL 0 ∧
        let overline_ϕ : ℝ → ℝ := fun s ↦ if s < 0 then ϕL s else ϕR s
        ∃ (hcont : Continuous overline_ϕ)
          (hbound : ∀ s : ℝ, 0 ≤ overline_ϕ s ∧ overline_ϕ s ≤ K),
          (∀ s : ℝ, s ≠ 0 →
            c * iteratedDeriv 3 overline_ϕ s + D * iteratedDeriv 2 overline_ϕ s -
              c * deriv overline_ϕ s +
              scaledReaction c hc hτ f
                (historySegment (c * τ) (mul_nonneg hc.le hτ) overline_ϕ hcont s) ≤ 0) ∧
          ∃ t : ℝ, 0 < t ∧
            overline_ϕ t < F_op c D β hc hD hβ hτ K f hC3 overline_ϕ hcont hbound t := by
  obtain ⟨hL_cd, hR_cd, _⟩ := ceCornerSup_derivs
  obtain ⟨h0_val, h0_d2, hjump_val, hcont, hbound, hML, hMR⟩ := ceCornerSup_props
  have hr₁ : charPoly 130 29 56 (↑(-(4 / 5 : ℝ))) = 0 := by rw [charPoly_apply]; push_cast; norm_num
  have hr₂ : charPoly 130 29 56 (↑(-(1 / 2 : ℝ))) = 0 := by rw [charPoly_apply]; push_cast; norm_num
  have hr₃ : charPoly 130 29 56 (↑(14 / 13 : ℝ)) = 0 := by rw [charPoly_apply]; push_cast; norm_num
  have hint_piece := integral_greenKernel_mul_diffOp_piecewise (by norm_num : (0 : ℝ) < 130)
    (by norm_num : (-(4 / 5 : ℝ)) < -(1 / 2)) (by norm_num : (-(1 / 2 : ℝ)) < 0)
    (by norm_num : (0 : ℝ) < 14 / 13) hr₁ hr₂ hr₃ hL_cd hR_cd h0_val h0_d2 hML hMR
  rw [show (fun s : ℝ ↦ if s < 0 then ceCornerSupL s else ceCornerSupR s) = ceCornerSup from rfl]
    at hint_piece
  let G : ℝ → ℝ := greenKernel 130 (-(4 / 5)) (-(1 / 2)) (14 / 13)
  have hb : ∀ s : ℝ, ‖H_op 130 56 (by norm_num) le_rfl ceCornerHistFun
      ceCornerSup hcont s‖ ≤ 9 := by
    intro s
    rw [Real.norm_eq_abs, H_op_apply, scaledReaction_apply,
      ceCornerHistFun, scaledHistory_apply, historySegment_apply]
    simp only [mul_zero, add_zero]
    rw [min_eq_right (hbound s).2, max_eq_right (hbound s).1]
    have h0 : 0 ≤ ceCornerSup s := (hbound s).1
    have h1 : ceCornerSup s ≤ 1 / 20 := (hbound s).2
    rw [abs_of_nonneg (by nlinarith)]; nlinarith
  let H_b0 : B_mu 0 := ⟨H_op 130 56 (by norm_num) le_rfl ceCornerHistFun ceCornerSup hcont,
    by rw [H_op_def]; simp only [scaledReaction_def]; dsimp [ceCornerHistFun]; fun_prop,
    ⟨9, fun s ↦ by rw [neg_zero, zero_mul, Real.exp_zero, one_mul]; exact hb s⟩⟩
  have hF_val : F_op 130 29 56 (by norm_num) (by norm_num) (by norm_num) le_rfl (1 / 20)
      ceCornerHistFun (condC3_of_condC1_condC2 (by norm_num) le_rfl ceCornerHistFun_condC1
        ceCornerHistFun_condC2) ceCornerSup hcont hbound (7 / 2) =
      -(∫ s : ℝ, G (7 / 2 - s) * H_op 130 56 (by norm_num) le_rfl ceCornerHistFun
        ceCornerSup hcont s) := by
    have hμ : (0 : ℝ) < min (-(-(1 / 2 : ℝ))) (14 / 13) := by norm_num
    have hgap : (spectralGap_zero (by norm_num) (by norm_num) (by norm_num) :
        ∀ lam : ℂ, charPoly 130 29 56 lam = 0 → 0 < |lam.re|) =
        spectralGap_of_three_roots (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hr₁ hr₂ hr₃ hμ := Subsingleton.elim _ _
    rw [F_op_eq_neg_diffOpInvWeighted (by norm_num) (by norm_num) (by norm_num) le_rfl _ hcont
      hbound H_b0 (fun _ ↦ rfl) (7 / 2), hgap,
      diffOpInvWeighted_eq_greenConvolution (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hr₁ hr₂ hr₃ le_rfl hμ]
    rfl
  have hint_H : Integrable (fun s : ℝ ↦ G (7 / 2 - s) *
      H_op 130 56 (by norm_num) le_rfl ceCornerHistFun ceCornerSup hcont s) := by
    obtain ⟨γ, hγ, hk⟩ := greenKernel_exp_decay (by norm_num : (0 : ℝ) < 130)
      (by norm_num : (-(4 / 5 : ℝ)) < -(1 / 2)) (by norm_num : (-(1 / 2 : ℝ)) < 0)
      (by norm_num : (0 : ℝ) < 14 / 13)
    obtain ⟨C₀, _, hC₀⟩ := hk 0 (by norm_num : (0 : ℕ) ≤ 2)
    have hdomL : IntegrableOn (fun s : ℝ ↦ (9 * C₀ * Real.exp (-γ * (7 / 2))) * Real.exp (γ * s))
        (Set.Iic (7 / 2)) := (integrableOn_exp_mul_Iic hγ (7 / 2)).const_mul _
    have hdomR : IntegrableOn (fun s : ℝ ↦ (9 * C₀ * Real.exp (γ * (7 / 2))) * Real.exp (-γ * s))
        (Set.Ioi (7 / 2)) := (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hγ) (7 / 2)).const_mul _
    have hdomG_int : Integrable (fun s : ℝ ↦ (9 * C₀) * Real.exp (-γ * |7 / 2 - s|)) := by
      rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (7 / 2 : ℝ))]
      refine (hdomL.congr_fun (fun s hs ↦ ?_) measurableSet_Iic).union
        (hdomR.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi)
      · rw [abs_of_nonneg (sub_nonneg.2 (Set.mem_Iic.1 hs)),
          show -γ * (7 / 2 - s) = -γ * (7 / 2) + γ * s by ring, Real.exp_add]; ring
      · rw [abs_of_neg (sub_neg.2 (Set.mem_Ioi.1 hs)),
          show -γ * -(7 / 2 - s) = γ * (7 / 2) + -γ * s by ring, Real.exp_add]; ring
    refine hdomG_int.mono'
      ((greenKernel_continuous (by norm_num) (by norm_num) (by norm_num) (by norm_num)).comp
        (continuous_const.sub continuous_id) |>.mul H_b0.continuous_toFun).aestronglyMeasurable
      ((MeasureTheory.ae_iff.2 (by simp) : ∀ᵐ s : ℝ, s ≠ 7 / 2).mono fun s hs_ne ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hG_dec := hC₀ (7 / 2 - s) (sub_ne_zero.2 (Ne.symm hs_ne))
    rw [iteratedDeriv_zero] at hG_dec
    have hHs : |H_op 130 56 (by norm_num) le_rfl ceCornerHistFun ceCornerSup hcont s| ≤ 9 := by
      simpa [Real.norm_eq_abs] using hb s
    calc |G (7 / 2 - s)| * |H_op 130 56 (by norm_num) le_rfl ceCornerHistFun ceCornerSup hcont s|
        ≤ (C₀ * Real.exp (-γ * |7 / 2 - s|)) * 9 := by gcongr
      _ = (9 * C₀) * Real.exp (-γ * |7 / 2 - s|) := by ring
  have hadd : (fun s : ℝ ↦ G (7 / 2 - s) * ceCornerSupRes s) =
      (fun s : ℝ ↦ G (7 / 2 - s) * diffOp 130 29 56 ceCornerSup s) +
      (fun s : ℝ ↦ G (7 / 2 - s) * H_op 130 56 (by norm_num) le_rfl ceCornerHistFun
        ceCornerSup hcont s) := funext fun s ↦ by dsimp [ceCornerSupRes]; ring
  have hint_R_eq : (∫ s : ℝ, G (7 / 2 - s) * ceCornerSupRes s) =
      ceCornerSup (7 / 2) + (130 * deriv G (7 / 2) + 29 * G (7 / 2)) *
        (deriv ceCornerSupL 0 - deriv ceCornerSupR 0) -
        F_op 130 29 56 (by norm_num) (by norm_num) (by norm_num) le_rfl (1 / 20)
          ceCornerHistFun (condC3_of_condC1_condC2 (by norm_num) le_rfl ceCornerHistFun_condC1
            ceCornerHistFun_condC2) ceCornerSup hcont hbound (7 / 2) := by
    rw [hadd, Pi.add_def, integral_add (hint_piece (7 / 2)).1 hint_H, (hint_piece (7 / 2)).2,
      hF_val]
    ring
  have hint_R_le := ceCornerSup_int_bound (by rw [hadd]; exact (hint_piece (7 / 2)).1.add hint_H)
  have hjump_term : (1 / 100 : ℝ) * Real.exp (-(7 / 4)) ≤
      (130 * deriv G (7 / 2) + 29 * G (7 / 2)) * (deriv ceCornerSupL 0 - deriv ceCornerSupR 0) :=
    hjump_val ▸ ceCornerJump_lower_bound
  have hexp_step : (25 / 32 : ℝ) ≤ Real.exp (-(7 / 32)) := by
    linarith [Real.add_one_le_exp (-(7 / 32 : ℝ))]
  have hexp_lb : (25 / 32 : ℝ) ^ 8 ≤ Real.exp (-(7 / 4)) := by
    rw [show (-(7 / 4 : ℝ)) = ↑(8 : ℕ) * (-(7 / 32 : ℝ)) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) hexp_step 8
  refine ⟨130, 29, 56, 0, 1 / 20, by norm_num, by norm_num, by norm_num, le_rfl,
    ceCornerHistFun, ceCornerHistFun_condC1, ceCornerHistFun_condC2,
    condC3_of_condC1_condC2 (by norm_num) le_rfl ceCornerHistFun_condC1 ceCornerHistFun_condC2,
    -(4 / 5), -(1 / 2), 14 / 13, by norm_num, by norm_num, by norm_num, hr₁, hr₂, hr₃,
    ceCornerSupL, ceCornerSupR, hL_cd, hR_cd, h0_val, h0_d2, by linarith,
    hcont, hbound, fun s hs0 ↦ ?_, 7 / 2, by norm_num, ?_⟩
  · have h := ceCornerSup_residual_bounds.1 s hs0
    have hce : ceCornerSupRes s =
        diffOp 130 29 56 ceCornerSup s +
          H_op 130 56 (by norm_num) le_rfl ceCornerHistFun ceCornerSup
            ceCornerSup_props.2.2.2.1 s := rfl
    rw [hce, diffOp_apply, H_op_apply] at h
    change 130 * iteratedDeriv 3 ceCornerSup s + 29 * iteratedDeriv 2 ceCornerSup s -
        130 * deriv ceCornerSup s + scaledReaction 130 (by norm_num) le_rfl ceCornerHistFun
        (historySegment (130 * 0) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 130) le_rfl)
          ceCornerSup hcont s) ≤ 0
    linarith
  · change ceCornerSup (7 / 2) <
      F_op 130 29 56 (by norm_num) (by norm_num) (by norm_num) le_rfl (1 / 20)
        ceCornerHistFun (condC3_of_condC1_condC2 (by norm_num) le_rfl ceCornerHistFun_condC1
          ceCornerHistFun_condC2) ceCornerSup hcont hbound (7 / 2)
    have hpow : (1 / 1000 : ℝ) < (9 / 1000 : ℝ) * (25 / 32 : ℝ) ^ 8 := by norm_num
    linarith

end Papers.arxiv_2510_22349

end
