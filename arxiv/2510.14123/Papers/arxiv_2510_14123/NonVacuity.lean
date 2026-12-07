module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Carrillo, Young-Pil Choi, Dowan Koo,
   Oliver Tse, "Exponential and algebraic decay in Euler--alignment system with nonlocal
   interaction forces", arXiv:2510.14123, https://arxiv.org/abs/2510.14123v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2510_14123.Coulomb1DBounded
public import Papers.arxiv_2510_14123.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2510_14123.WassersteinBridge

/-!
# Non-Vacuity Witnesses for Euler--Alignment with Nonlocal Interaction Forces

Concrete, smooth, compactly supported, non-degenerate classical PDE solutions and ODI/weight
witnesses jointly inhabiting every hypothesis of the main theorems of José A. Carrillo, Young-Pil
Choi, Dowan Koo, and Oliver Tse, *Exponential and algebraic decay in Euler--alignment system with
nonlocal interaction forces* (`arXiv:2510.14123`).

## Main declarations

- `nonvacuity_eulerAlignment1D_convex_bounded`: smooth compactly supported 1D classical
  Euler--alignment solution with strictly positive initial support diameter jointly satisfying all
  hypotheses of Theorem 1.1(i) (`thm_1_1_i`) and Remark 1.2 (`remark_1_2`).
- `nonvacuity_eulerAlignment1D_coulomb`: smooth compactly supported 1D classical Euler--alignment
  solution for the Coulomb--quadratic force `W'(x) = x - sgn(x)` with strictly positive initial
  support diameter jointly satisfying all hypotheses of both Theorem 1.2(i) (`thm_1_2_i`) and
  Theorem 1.2(ii) (`thm_1_2_ii`).
- `nonvacuity_eulerAlignmentMultiD_convex`: smooth compactly supported multi-dimensional classical
  Euler--alignment solution in every dimension `d ≥ 1` with strictly positive initial support
  diameter jointly satisfying all hypotheses of both Theorem 1.3(i) and Theorem 1.3(ii).
- `nonvacuity_singular_1d_odi_and_weight`: genuinely singular radial weight `φ(r) = r^{-1/2}`
  satisfying `IsCommWeight1D` and two-sided local singular bounds, together with a positive `C¹`
  pair `(X, Y)` inhabiting all hypotheses of Lemma 4.2 (`lem_ODI_2`).
-/

open Filter MeasureTheory Set Topology

public section

namespace Papers.arxiv_2510_14123

/-! ### Section 1: Smooth even bump probability densities and calculus helpers -/

private lemma hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
  have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
  simpa [Function.comp_def] using h

private lemma hasFDerivAt_uncurry_2d {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f))
    {t x dt dx : ℝ} (h1 : HasDerivAt (fun s ↦ f s x) dt t) (h2 : HasDerivAt (f t) dx x) :
    HasFDerivAt (Function.uncurry f)
      (dt • ContinuousLinearMap.fst ℝ ℝ ℝ + dx • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, x) := by
  have hd := (hf.differentiable one_ne_zero (t, x)).hasFDerivAt
  have hv1 : fderiv ℝ (Function.uncurry f) (t, x) (1, 0) = dt := by
    have hp := (hasDerivAt_id t).hasFDerivAt.prodMk (hasDerivAt_const t x).hasFDerivAt
    have hc := (hd.comp t hp).hasDerivAt
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
      using hc.unique h1
  have hv2 : fderiv ℝ (Function.uncurry f) (t, x) (0, 1) = dx := by
    have hp := (hasDerivAt_const x t).hasFDerivAt.prodMk (hasDerivAt_id x).hasFDerivAt
    have hc := (hd.comp x hp).hasDerivAt
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
      using hc.unique h2
  have heq : fderiv ℝ (Function.uncurry f) (t, x) =
      dt • ContinuousLinearMap.fst ℝ ℝ ℝ + dx • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    ext
    · simp [hv1]
    · simp [hv2]
  rwa [← heq]

private lemma measurable_real_sign : Measurable Real.sign := by
  refine Monotone.measurable fun a b hab ↦ ?_
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · simp [Real.sign_of_neg ha, Real.sign_of_neg hb]
  · simp [Real.sign_of_neg ha]
  · simp [Real.sign_of_neg ha, Real.sign_of_pos hb]
  · linarith
  · simp
  · simp [Real.sign_of_pos hb]
  · linarith
  · linarith
  · simp [Real.sign_of_pos ha, Real.sign_of_pos hb]

private lemma integral_even_mul_id_eq_zero {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x) :
    ∫ x, f x * x = 0 := by
  have h : ∫ x : ℝ, f (-x) * (-x) = ∫ x : ℝ, f x * x := by
    simpa [neg_one_mul] using
      Measure.integral_comp_mul_left (g := fun x : ℝ ↦ f x * x) (-1 : ℝ)
  have h2 : ∫ x : ℝ, f (-x) * (-x) = -(∫ x : ℝ, f x * x) := by
    simp_rw [heven, mul_neg, integral_neg]
  linarith

private def bump1D : ContDiffBump (0 : ℝ) := ⟨4, 5, by norm_num, by norm_num⟩

private noncomputable def symBump1D (x : ℝ) : ℝ := bump1D x + bump1D (-x)

private lemma symBump1D_nonneg (x : ℝ) : 0 ≤ symBump1D x :=
  add_nonneg bump1D.nonneg bump1D.nonneg

private lemma symBump1D_neg (x : ℝ) : symBump1D (-x) = symBump1D x := by
  simp [symBump1D, add_comm]

private lemma symBump1D_contDiff : ContDiff ℝ 1 symBump1D :=
  (bump1D.contDiff (n := 1)).add ((bump1D.contDiff (n := 1)).comp contDiff_neg)

private lemma symBump1D_hasCompactSupport : HasCompactSupport symBump1D :=
  bump1D.hasCompactSupport.add (bump1D.hasCompactSupport.comp_homeomorph (Homeomorph.neg ℝ))

private lemma sixteen_le_integral_symBump1D : (16 : ℝ) ≤ ∫ y, symBump1D y := by
  have hint : Integrable symBump1D volume :=
    symBump1D_contDiff.continuous.integrable_of_hasCompactSupport symBump1D_hasCompactSupport
  have h1 : (16 : ℝ) = ∫ _ in Icc (-4 : ℝ) 4, (2 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  calc (16 : ℝ) = ∫ _ in Icc (-4 : ℝ) 4, (2 : ℝ) := h1
    _ ≤ ∫ y in Icc (-4 : ℝ) 4, symBump1D y := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
          hint.integrableOn measurableSet_Icc fun y hy ↦ ?_
        have hm1 : y ∈ Metric.closedBall (0 : ℝ) bump1D.rIn := by
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]; exact hy
        have hm2 : -y ∈ Metric.closedBall (0 : ℝ) bump1D.rIn := by
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_le]; exact hy
        simp [symBump1D, bump1D.one_of_mem_closedBall hm1, bump1D.one_of_mem_closedBall hm2]
        norm_num
    _ ≤ ∫ y, symBump1D y := setIntegral_le_integral hint (.of_forall symBump1D_nonneg)

private lemma integral_symBump1D_pos : 0 < ∫ y, symBump1D y :=
  lt_of_lt_of_le (by norm_num) sixteen_le_integral_symBump1D

private noncomputable def rho01D (x : ℝ) : ℝ := (∫ y, symBump1D y)⁻¹ * symBump1D x

private lemma rho01D_nonneg (x : ℝ) : 0 ≤ rho01D x :=
  mul_nonneg (inv_nonneg.mpr integral_symBump1D_pos.le) (symBump1D_nonneg x)

private lemma rho01D_le_quarter (x : ℝ) : rho01D x ≤ 1 / 4 := by
  have h1 : (∫ y, symBump1D y)⁻¹ ≤ 1 / 16 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) sixteen_le_integral_symBump1D
  have h2 : symBump1D x ≤ 2 := by
    have := bump1D.le_one (x := x); have := bump1D.le_one (x := -x); dsimp [symBump1D]; linarith
  calc rho01D x = (∫ y, symBump1D y)⁻¹ * symBump1D x := rfl
    _ ≤ (1 / 16 : ℝ) * 2 := mul_le_mul h1 h2 (symBump1D_nonneg x) (by norm_num)
    _ ≤ 1 / 4 := by norm_num

private lemma rho01D_contDiff : ContDiff ℝ 1 rho01D := contDiff_const.mul symBump1D_contDiff

private lemma rho01D_hasCompactSupport : HasCompactSupport rho01D :=
  symBump1D_hasCompactSupport.mul_left

private lemma rho01D_mass : ∫ x, rho01D x = 1 := by
  rw [show rho01D = fun x ↦ (∫ y, symBump1D y)⁻¹ * symBump1D x from rfl, integral_const_mul,
    inv_mul_cancel₀ integral_symBump1D_pos.ne']

private lemma rho01D_neg (x : ℝ) : rho01D (-x) = rho01D x := by simp only [rho01D, symBump1D_neg]

private lemma rho01D_eq_zero_of_le {x : ℝ} (hx : x ≤ -5) : rho01D x = 0 := by
  have hdist : bump1D.rOut ≤ dist x 0 := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    change (5 : ℝ) ≤ -x; linarith
  have hdist' : bump1D.rOut ≤ dist (-x) 0 := by simpa [dist_zero_right] using hdist
  simp [rho01D, symBump1D, bump1D.zero_of_le_dist hdist, bump1D.zero_of_le_dist hdist']

/-! ### Section 2: 1D `(λ, Λ)`-convex bounded witness (`thm_1_1_i`, `remark_1_2`) -/

private noncomputable def rhoConvex1D (t z : ℝ) : ℝ := Real.exp t * rho01D (Real.exp t * z)

private lemma rhoConvex1D_nonneg (t z : ℝ) : 0 ≤ rhoConvex1D t z :=
  mul_nonneg (Real.exp_pos t).le (rho01D_nonneg _)

private lemma rhoConvex1D_zero (z : ℝ) : rhoConvex1D 0 z = rho01D z := by simp [rhoConvex1D]

private lemma rhoConvex1D_neg (t z : ℝ) : rhoConvex1D t (-z) = rhoConvex1D t z := by
  simp only [rhoConvex1D, mul_neg, rho01D_neg]

private lemma rhoConvex1D_mass (t : ℝ) : ∫ z, rhoConvex1D t z = 1 := by
  simp only [rhoConvex1D, integral_const_mul]
  rw [Measure.integral_comp_mul_left (g := rho01D) (Real.exp t),
    abs_of_pos (inv_pos.mpr (Real.exp_pos t)), smul_eq_mul, rho01D_mass, mul_one,
    mul_inv_cancel₀ (Real.exp_pos t).ne']

private lemma rhoConvex1D_contDiff : ContDiff ℝ 1 (Function.uncurry rhoConvex1D) := by
  have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ Real.exp p.1) :=
    (Real.contDiff_exp (n := 1)).comp contDiff_fst
  exact h1.mul (rho01D_contDiff.comp (h1.mul contDiff_snd))

/-- Non-vacuity witness for Theorem 1.1(i) (`thm_1_1_i`) and Remark 1.2 (`remark_1_2`):
there exists a smooth, compactly supported, non-degenerate classical 1D Euler--alignment solution
`(ρ, u)` with odd `(λ, Λ)`-convex interaction force `W'` and bounded positive communication weight
`φ` satisfying all hypotheses of `thm_1_1_i` and `remark_1_2`, with strictly positive initial
support diameter. -/
theorem nonvacuity_eulerAlignment1D_convex_bounded :
    ∃ (W' φ : ℝ → ℝ) (ρ u : ℝ → ℝ → ℝ) (lam Lam R ψ_m ψ_M : ℝ),
      IsClassicalEulerAlignment1D W' φ ρ u ∧
      HasCompactSupport (ρ 0) ∧
      IsCommWeight1D φ ∧
      IsLambdaLambdaConvex1D W' lam Lam ∧
      (∀ r, W' (-r) = -W' r) ∧
      0 < R ∧ 0 < ψ_m ∧ ψ_m ≤ ψ_M ∧
      (∀ r ∈ Set.Ioc 0 R, ψ_m ≤ φ r ∧ φ r ≤ ψ_M) ∧
      0 < Metric.diam (densityMeasure (ρ 0)).support := by
  refine ⟨id, fun _ ↦ (2 : ℝ), rhoConvex1D, fun _ z ↦ -z, 1, 1, 1, 2, 2,
    ?_, ?_, ?_, ?_, fun _ ↦ rfl, by norm_num, by norm_num, le_rfl, fun _ _ ↦ ⟨le_rfl, le_rfl⟩, ?_⟩
  · have hρ₀_d : ∀ y, HasDerivAt rho01D (deriv rho01D y) y := fun y ↦
      (rho01D_contDiff.differentiable one_ne_zero y).hasDerivAt
    have hρ_t : ∀ t z, HasDerivAt (fun s ↦ rhoConvex1D s z)
        (Real.exp t * rho01D (Real.exp t * z) +
          Real.exp t * (deriv rho01D (Real.exp t * z) * (Real.exp t * z))) t := fun t z ↦ by
      have hexp := Real.hasDerivAt_exp t
      have hcomp := (hρ₀_d (Real.exp t * z)).comp t (hexp.mul_const z)
      have h := hexp.mul hcomp
      change HasDerivAt (fun s ↦ rhoConvex1D s z) _ t at h
      simpa only [Function.comp_def] using h
    have hρ_z : ∀ t z, HasDerivAt (rhoConvex1D t)
        (Real.exp t * (deriv rho01D (Real.exp t * z) * Real.exp t)) z := fun t z ↦ by
      have harg : HasDerivAt (fun y ↦ Real.exp t * y) (Real.exp t) z := by
        simpa using (hasDerivAt_id z).const_mul (Real.exp t)
      exact ((hρ₀_d (Real.exp t * z)).comp z harg).const_mul (Real.exp t)
    have hcont_eq : ∀ t ≥ 0, ∀ z,
        deriv (fun s ↦ rhoConvex1D s z) t +
          deriv (fun y ↦ rhoConvex1D t y * -y) z = 0 := fun t _ z ↦ by
      have hprod : HasDerivAt (fun y ↦ rhoConvex1D t y * -y)
          ((Real.exp t * (deriv rho01D (Real.exp t * z) * Real.exp t)) * (-z) +
            rhoConvex1D t z * (-1)) z := (hρ_z t z).mul (hasDerivAt_id z).neg
      rw [(hρ_t t z).deriv, hprod.deriv]; simp only [rhoConvex1D]; ring
    refine ⟨fun t _ z ↦ rhoConvex1D_nonneg t z, by simp only [rhoConvex1D_zero, rho01D_mass],
      rhoConvex1D_contDiff, contDiff_snd.neg, hcont_eq, ?_, ?_⟩
    · intro t _ z
      have hLHS1 : HasDerivAt (fun s ↦ rhoConvex1D s z * -z)
          ((Real.exp t * rho01D (Real.exp t * z) +
            Real.exp t * (deriv rho01D (Real.exp t * z) * (Real.exp t * z))) * -z) t :=
        (hρ_t t z).mul_const (-z)
      have hsq : HasDerivAt (fun y : ℝ ↦ (-y) ^ 2) (2 * z) z := by
        have h : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * z) z := by
          simpa using hasDerivAt_pow 2 z
        simpa only [neg_sq] using h
      have hLHS2 := (hρ_z t z).mul hsq
      change HasDerivAt (fun y ↦ rhoConvex1D t y * (-y) ^ 2) _ z at hLHS2
      rw [hLHS1.deriv, hLHS2.deriv]
      have hρt_c : Continuous (rhoConvex1D t) :=
        rhoConvex1D_contDiff.continuous.comp (continuous_const.prodMk continuous_id)
      have hρt_comp : HasCompactSupport (rhoConvex1D t) :=
        (rho01D_hasCompactSupport.comp_homeomorph
          (Homeomorph.mulLeft₀ (Real.exp t) (Real.exp_pos t).ne')).mul_left
      have hint_ρ : Integrable (rhoConvex1D t) volume :=
        hρt_c.integrable_of_hasCompactSupport hρt_comp
      have hint_yρ : Integrable (fun y ↦ rhoConvex1D t y * y) volume :=
        (hρt_c.mul continuous_id).integrable_of_hasCompactSupport hρt_comp.mul_right
      have hW_int : interactionForce1D id (densityMeasure (rhoConvex1D t)) z = z := by
        rw [interactionForce1D_apply,
          integral_densityMeasure_real (rhoConvex1D_nonneg t) hρt_c]
        have hsplit : (fun y ↦ rhoConvex1D t y * id (z - y)) =
            fun y ↦ rhoConvex1D t y * z - rhoConvex1D t y * y := by ext y; simp; ring
        rw [hsplit, integral_sub (hint_ρ.mul_const z) hint_yρ, integral_mul_const,
          rhoConvex1D_mass t, one_mul,
          integral_even_mul_id_eq_zero (rhoConvex1D_neg t), sub_zero]
      have hA_int : alignmentForce1D (fun _ ↦ 2) (densityMeasure (rhoConvex1D t))
          (fun y ↦ -y) z = -2 * z := by
        rw [alignmentForce1D_apply,
          integral_densityMeasure_real (rhoConvex1D_nonneg t) hρt_c]
        have hsplit : (fun y ↦ rhoConvex1D t y * (2 * (-z - -y))) =
            fun y ↦ (rhoConvex1D t y * y) * 2 - rhoConvex1D t y * (2 * z) := by ext y; ring
        rw [hsplit, integral_sub (hint_yρ.mul_const 2) (hint_ρ.mul_const (2 * z)),
          integral_mul_const, integral_mul_const,
          integral_even_mul_id_eq_zero (rhoConvex1D_neg t), rhoConvex1D_mass t]
        ring
      rw [hW_int, hA_int]; simp only [rhoConvex1D]; ring
    · refine ⟨fun t x ↦ Real.exp (-t) * x,
        ((Real.contDiff_exp (n := 1)).comp contDiff_fst.neg).mul contDiff_snd,
        fun x ↦ by simp,
        fun t _ y ↦ ⟨Real.exp t * y, by dsimp; rw [← mul_assoc, ← Real.exp_add]; simp⟩,
        fun t _ x ↦ by
          have h := (hasDerivAt_exp_neg t).mul_const x
          simpa [neg_mul] using h,
        fun t _ x ↦ ?_⟩
      have hηs : ∀ s, deriv (fun y ↦ Real.exp (-s) * y) x = Real.exp (-s) := fun s ↦
        (by simpa using (hasDerivAt_id x).const_mul (Real.exp (-s)) :
          HasDerivAt (fun y ↦ Real.exp (-s) * y) (Real.exp (-s)) x).deriv
      have hu : deriv (fun y : ℝ ↦ -y) (Real.exp (-t) * x) = -1 :=
        (hasDerivAt_id (Real.exp (-t) * x)).neg.deriv
      simp_rw [hηs, hu]
      simpa [neg_one_mul] using hasDerivAt_exp_neg t
  · rw [show rhoConvex1D 0 = rho01D from funext rhoConvex1D_zero]; exact rho01D_hasCompactSupport
  · rw [isCommWeight1D_iff, isCommWeight_iff]
    exact ⟨⟨fun _ _ ↦ by norm_num, fun _ _ _ _ _ ↦ le_rfl⟩, fun _ _ ↦ intervalIntegrable_const⟩
  · rw [isLambdaLambdaConvex1D_iff]
    exact ⟨by norm_num, le_rfl, fun _ _ _ ↦ ⟨by simp, by simp⟩⟩
  · rw [show rhoConvex1D 0 = rho01D from funext rhoConvex1D_zero]
    exact diam_support_densityMeasure_pos rho01D_nonneg rho01D_contDiff.continuous
      rho01D_mass rho01D_hasCompactSupport

/-! ### Section 3: 1D Coulomb--quadratic witness (`thm_1_2_i`, `thm_1_2_ii`) -/

private noncomputable def etaRef01D (x : ℝ) : ℝ := etaRef (densityMeasure rho01D) x

private lemma hasDerivAt_etaRef01D (x₀ : ℝ) : HasDerivAt etaRef01D (2 * rho01D x₀) x₀ := by
  have hρ_int : Integrable rho01D volume :=
    rho01D_contDiff.continuous.integrable_of_hasCompactSupport rho01D_hasCompactSupport
  set a : ℝ := min (-6) (x₀ - 1)
  have ha_le : a ≤ -6 := min_le_left _ _
  have ha_lt : a < x₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hzero_Iic : ∫ y in Iic a, rho01D y = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
      rho01D_eq_zero_of_le (le_trans hy (by linarith))
  have hev : (fun x ↦ ∫ y in Iic x, rho01D y) =ᶠ[nhds x₀] (fun x ↦ ∫ y in a..x, rho01D y) := by
    filter_upwards [Ioi_mem_nhds ha_lt] with x hx
    rw [intervalIntegral.integral_of_le hx.le, ← Iic_union_Ioc_eq_Iic hx.le,
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hρ_int.integrableOn hρ_int.integrableOn, hzero_Iic, zero_add]
  have hFTC : HasDerivAt (fun x ↦ ∫ y in a..x, rho01D y) (rho01D x₀) x₀ :=
    intervalIntegral.integral_hasDerivAt_right
      (rho01D_contDiff.continuous.intervalIntegrable a x₀)
      (rho01D_contDiff.continuous.stronglyMeasurableAtFilter volume (nhds x₀))
      rho01D_contDiff.continuous.continuousAt
  have hF_eq : etaRef01D = fun x ↦ 2 * (∫ y in Iic x, rho01D y) - 1 := by
    ext x; rw [etaRef01D, etaRef_apply, densityMeasure_real_Iic rho01D_nonneg hρ_int x]
  rw [hF_eq]
  exact ((hFTC.congr_of_eventuallyEq hev).const_mul 2).sub_const 1

private lemma contDiff_etaRef01D : ContDiff ℝ 1 etaRef01D := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_etaRef01D x).differentiableAt, ?_⟩
  rw [show deriv etaRef01D = fun x ↦ 2 * rho01D x from
    funext fun x ↦ (hasDerivAt_etaRef01D x).deriv]
  exact continuous_const.mul rho01D_contDiff.continuous

private noncomputable def etaCoulomb (t x : ℝ) : ℝ :=
  Real.exp (-t) * x + (1 - Real.exp (-t)) * etaRef01D x

private noncomputable def etaCoulombT (t x : ℝ) : ℝ := -Real.exp (-t) * (x - etaRef01D x)

private noncomputable def etaCoulombX (t x : ℝ) : ℝ :=
  Real.exp (-t) + (1 - Real.exp (-t)) * (2 * rho01D x)

private lemma etaCoulomb_contDiff : ContDiff ℝ 1 (Function.uncurry etaCoulomb) := by
  have he : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ Real.exp (-p.1)) :=
    (Real.contDiff_exp (n := 1)).comp contDiff_fst.neg
  exact (he.mul contDiff_snd).add
    ((contDiff_const.sub he).mul (contDiff_etaRef01D.comp contDiff_snd))

private lemma etaCoulombT_contDiff : ContDiff ℝ 1 (Function.uncurry etaCoulombT) :=
  ((Real.contDiff_exp (n := 1)).comp contDiff_fst.neg).neg.mul
    (contDiff_snd.sub (contDiff_etaRef01D.comp contDiff_snd))

private lemma etaCoulombX_contDiff : ContDiff ℝ 1 (Function.uncurry etaCoulombX) := by
  have he : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ Real.exp (-p.1)) :=
    (Real.contDiff_exp (n := 1)).comp contDiff_fst.neg
  exact he.add
    ((contDiff_const.sub he).mul (contDiff_const.mul (rho01D_contDiff.comp contDiff_snd)))

private lemma etaCoulombX_pos (t x : ℝ) : 0 < etaCoulombX t x := by
  have h1 := rho01D_nonneg x; have h2 := rho01D_le_quarter x; have he := Real.exp_pos (-t)
  have hrew : etaCoulombX t x = (1 - 2 * rho01D x) * Real.exp (-t) + 2 * rho01D x := by
    simp only [etaCoulombX]; ring
  rw [hrew]; nlinarith

private lemma hasDerivAt_etaCoulomb_t (t x : ℝ) :
    HasDerivAt (fun s ↦ etaCoulomb s x) (etaCoulombT t x) t := by
  have he := hasDerivAt_exp_neg t
  have h := (he.mul_const x).add ((he.const_sub 1).mul_const (etaRef01D x))
  change HasDerivAt (fun s ↦ etaCoulomb s x) _ t at h
  convert h using 1; simp only [etaCoulombT]; ring

private lemma hasDerivAt_etaCoulomb_x (t x : ℝ) :
    HasDerivAt (etaCoulomb t) (etaCoulombX t x) x := by
  have h := ((hasDerivAt_id x).const_mul (Real.exp (-t))).add
    ((hasDerivAt_etaRef01D x).const_mul (1 - Real.exp (-t)))
  change HasDerivAt (etaCoulomb t) _ x at h
  convert h using 1; simp only [etaCoulombX]; ring

private lemma strictMono_etaCoulomb (t : ℝ) : StrictMono (etaCoulomb t) :=
  strictMono_of_deriv_pos fun x ↦ (hasDerivAt_etaCoulomb_x t x).deriv ▸ etaCoulombX_pos t x

private lemma surjective_etaCoulomb (t : ℝ) : Function.Surjective (etaCoulomb t) := by
  have := isProbabilityMeasure_densityMeasure rho01D_nonneg rho01D_mass
  have hc : Continuous (etaCoulomb t) :=
    etaCoulomb_contDiff.continuous.comp (continuous_const.prodMk continuous_id)
  have hF_bd : ∀ x, |etaRef01D x| ≤ 1 := fun x ↦
    abs_le.mpr (etaRef_mem_Icc (μ₀ := densityMeasure rho01D) x)
  have hmul_bd : ∀ x, |(1 - Real.exp (-t)) * etaRef01D x| ≤ |1 - Real.exp (-t)| := fun x ↦ by
    rw [abs_mul]
    calc |1 - Real.exp (-t)| * |etaRef01D x| ≤ |1 - Real.exp (-t)| * 1 :=
          mul_le_mul_of_nonneg_left (hF_bd x) (abs_nonneg _)
      _ = |1 - Real.exp (-t)| := mul_one _
  have htop : Tendsto (etaCoulomb t) atTop atTop :=
    tendsto_atTop_mono
      (fun x ↦ by simp only [etaCoulomb, id_eq]; linarith [(abs_le.mp (hmul_bd x)).1])
      ((tendsto_id.const_mul_atTop (Real.exp_pos (-t))).atTop_add
        (tendsto_const_nhds (x := -|1 - Real.exp (-t)|)))
  have hbot : Tendsto (etaCoulomb t) atBot atBot :=
    tendsto_atBot_mono
      (fun x ↦ by simp only [etaCoulomb, id_eq]; linarith [(abs_le.mp (hmul_bd x)).2])
      ((tendsto_id.const_mul_atBot (Real.exp_pos (-t))).atBot_add
        (tendsto_const_nhds (x := |1 - Real.exp (-t)|)))
  exact hc.surjective htop hbot

private noncomputable def etaCoulombEquiv (t : ℝ) : ℝ ≃ ℝ :=
  Equiv.ofBijective (etaCoulomb t)
    ⟨(strictMono_etaCoulomb t).injective, surjective_etaCoulomb t⟩

private noncomputable def xiCoulomb (t z : ℝ) : ℝ := (etaCoulombEquiv t).symm z

private lemma xiCoulomb_etaCoulomb (t x : ℝ) : xiCoulomb t (etaCoulomb t x) = x :=
  (etaCoulombEquiv t).symm_apply_apply x

private lemma etaCoulomb_xiCoulomb (t z : ℝ) : etaCoulomb t (xiCoulomb t z) = z :=
  (etaCoulombEquiv t).apply_symm_apply z

private noncomputable def shearEquiv (a b : ℝ) (hb : b ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  { toFun := fun v ↦ (v.1, a * v.1 + b * v.2)
    invFun := fun w ↦ (w.1, (w.2 - a * w.1) / b)
    map_add' := fun u v ↦ Prod.ext rfl (by dsimp; ring)
    map_smul' := fun c v ↦ Prod.ext rfl (by dsimp; ring)
    left_inv := fun v ↦ Prod.ext rfl (by dsimp; field_simp [hb]; ring)
    right_inv := fun w ↦ Prod.ext rfl (by dsimp; field_simp [hb]; ring)
    continuous_toFun := continuous_fst.prodMk
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
    continuous_invFun := continuous_fst.prodMk
      ((continuous_snd.sub (continuous_const.mul continuous_fst)).div_const b) }

private lemma shearEquiv_symm_apply (a b : ℝ) (hb : b ≠ 0) (w : ℝ × ℝ) :
    (shearEquiv a b hb).symm w = (w.1, (w.2 - a * w.1) / b) := rfl

private lemma xiCoulomb_contDiff_and_derivs :
    ContDiff ℝ 1 (Function.uncurry xiCoulomb) ∧
      (∀ t z, HasDerivAt (fun s ↦ xiCoulomb s z)
        (-etaCoulombT t (xiCoulomb t z) / etaCoulombX t (xiCoulomb t z)) t) ∧
      (∀ t z, HasDerivAt (xiCoulomb t) (1 / etaCoulombX t (xiCoulomb t z)) z) := by
  let G : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, etaCoulomb p.1 p.2)
  let Ginv : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, xiCoulomb q.1 q.2)
  have hG_cd : ContDiff ℝ 1 G := contDiff_fst.prodMk etaCoulomb_contDiff
  have hG_inj : Function.Injective G := fun p₁ p₂ h ↦ by
    have h1 : p₁.1 = p₂.1 := by simpa [G] using congrArg Prod.fst h
    have h2 : etaCoulomb p₁.1 p₁.2 = etaCoulomb p₁.1 p₂.2 := by
      have hs : (G p₁).2 = (G p₂).2 := congrArg Prod.snd h
      dsimp [G] at hs; rwa [← h1] at hs
    exact Prod.ext h1 ((strictMono_etaCoulomb p₁.1).injective h2)
  have hGGinv : ∀ q, G (Ginv q) = q := fun q ↦ Prod.ext rfl (etaCoulomb_xiCoulomb q.1 q.2)
  have hGinv_loc : ∀ q : ℝ × ℝ,
      ContDiffAt ℝ 1 Ginv q ∧
      HasFDerivAt Ginv
        ((shearEquiv (etaCoulombT q.1 (xiCoulomb q.1 q.2))
          (etaCoulombX q.1 (xiCoulomb q.1 q.2))
          (etaCoulombX_pos q.1 (xiCoulomb q.1 q.2)).ne').symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q := by
    intro q
    set p₀ : ℝ × ℝ := Ginv q
    set L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      shearEquiv (etaCoulombT p₀.1 p₀.2) (etaCoulombX p₀.1 p₀.2) (etaCoulombX_pos p₀.1 p₀.2).ne'
    have hG_fd : HasFDerivAt G (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p₀ := by
      have hpair := (hasFDerivAt_fst (𝕜 := ℝ) (p := p₀)).prodMk
        (hasFDerivAt_uncurry_2d etaCoulomb_contDiff
          (hasDerivAt_etaCoulomb_t p₀.1 p₀.2) (hasDerivAt_etaCoulomb_x p₀.1 p₀.2))
      change HasFDerivAt G _ p₀ at hpair
      have hLeq : (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) =
          (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            (etaCoulombT p₀.1 p₀.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
              etaCoulombX p₀.1 p₀.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
        ext <;> simp [L, shearEquiv]
      rwa [hLeq]
    have hcd0 : ContDiffAt ℝ 1 G p₀ := hG_cd.contDiffAt
    have hG_strict : HasStrictFDerivAt G (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p₀ :=
      hcd0.hasStrictFDerivAt hG_fd one_ne_zero
    have hinv_eq : Ginv =ᶠ[nhds (G p₀)] hcd0.localInverse hG_fd one_ne_zero := by
      have hmem := hcd0.image_mem_toOpenPartialHomeomorph_target hG_fd one_ne_zero
      filter_upwards [(hcd0.toOpenPartialHomeomorph G hG_fd one_ne_zero).open_target.mem_nhds hmem]
        with r hr
      apply hG_inj
      rw [hGGinv r]
      exact ((hcd0.toOpenPartialHomeomorph G hG_fd one_ne_zero).right_inv hr).symm
    have hcd_inv : ContDiffAt ℝ 1 (hcd0.localInverse hG_fd one_ne_zero) (G p₀) :=
      hcd0.to_localInverse hG_fd one_ne_zero
    have hinv_eq2 : Ginv =ᶠ[nhds (G p₀)] hG_strict.localInverse G L p₀ := by
      have hmem := hG_strict.image_mem_toOpenPartialHomeomorph_target
      filter_upwards [(hG_strict.toOpenPartialHomeomorph G).open_target.mem_nhds hmem] with r hr
      apply hG_inj
      rw [hGGinv r]
      exact ((hG_strict.toOpenPartialHomeomorph G).right_inv hr).symm
    have hfd_inv : HasFDerivAt (hG_strict.localInverse G L p₀)
        (L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (G p₀) :=
      (hG_strict.to_localInverse).hasFDerivAt
    rw [hGGinv q] at hinv_eq hcd_inv hinv_eq2 hfd_inv
    exact ⟨hcd_inv.congr_of_eventuallyEq hinv_eq, hfd_inv.congr_of_eventuallyEq hinv_eq2⟩
  refine ⟨contDiff_snd.comp (contDiff_iff_contDiffAt.mpr fun q ↦ (hGinv_loc q).1), ?_, ?_⟩
  · intro t z
    have hfd := (hasFDerivAt_snd (𝕜 := ℝ) (p := Ginv (t, z))).comp (t, z) (hGinv_loc (t, z)).2
    have hp := (hasDerivAt_id t).hasFDerivAt.prodMk (hasDerivAt_const t z).hasFDerivAt
    have hd := (hfd.comp t hp).hasDerivAt
    change HasDerivAt (fun s ↦ xiCoulomb s z) _ t at hd
    convert hd using 1
    simp [shearEquiv_symm_apply]
  · intro t z
    have hfd := (hasFDerivAt_snd (𝕜 := ℝ) (p := Ginv (t, z))).comp (t, z) (hGinv_loc (t, z)).2
    have hp := (hasDerivAt_const z t).hasFDerivAt.prodMk (hasDerivAt_id z).hasFDerivAt
    have hd := (hfd.comp z hp).hasDerivAt
    change HasDerivAt (xiCoulomb t) _ z at hd
    convert hd using 1
    simp [shearEquiv_symm_apply]

private noncomputable def rhoCoulomb (t z : ℝ) : ℝ :=
  rho01D (xiCoulomb t z) / etaCoulombX t (xiCoulomb t z)

private noncomputable def uCoulomb (t z : ℝ) : ℝ := etaCoulombT t (xiCoulomb t z)

private lemma densityMeasure_rhoCoulomb_eq_map (t : ℝ) :
    densityMeasure (rhoCoulomb t) = (densityMeasure rho01D).map (etaCoulomb t) := by
  have hη_c : Continuous (etaCoulomb t) :=
    etaCoulomb_contDiff.continuous.comp (continuous_const.prodMk continuous_id)
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hη_c.measurable hs, densityMeasure_def, densityMeasure_def,
    withDensity_apply _ hs, withDensity_apply _ (hη_c.measurable hs)]
  have himg : etaCoulomb t '' (etaCoulomb t ⁻¹' s) = s :=
    Set.image_preimage_eq s (surjective_etaCoulomb t)
  have hcov : ∫⁻ z in s, ENNReal.ofReal (rhoCoulomb t z) =
      ∫⁻ x in etaCoulomb t ⁻¹' s,
        ENNReal.ofReal |etaCoulombX t x| * ENNReal.ofReal (rhoCoulomb t (etaCoulomb t x)) := by
    conv_lhs => rw [← himg]
    exact lintegral_image_eq_lintegral_abs_deriv_mul (hη_c.measurable hs)
      (fun x _ ↦ (hasDerivAt_etaCoulomb_x t x).hasDerivWithinAt)
      (strictMono_etaCoulomb t).injective.injOn _
  rw [hcov]
  refine setLIntegral_congr_fun (hη_c.measurable hs) fun x _ ↦ ?_
  have hxpos := etaCoulombX_pos t x
  rw [abs_of_pos hxpos, ← ENNReal.ofReal_mul hxpos.le]
  congr 1; simp only [rhoCoulomb, xiCoulomb_etaCoulomb]; exact mul_div_cancel₀ _ hxpos.ne'

private lemma rhoCoulomb_zero : rhoCoulomb 0 = rho01D := by
  ext z
  have h0 : xiCoulomb 0 z = z := by
    have : etaCoulomb 0 z = z := by simp [etaCoulomb]
    conv_lhs => rw [← this, xiCoulomb_etaCoulomb]
  simp [rhoCoulomb, etaCoulombX, h0]

private lemma continuous_uCoulomb (t : ℝ) : Continuous (uCoulomb t) :=
  (etaCoulombT_contDiff.comp (contDiff_fst.prodMk xiCoulomb_contDiff_and_derivs.1)).continuous.comp
    (continuous_const.prodMk continuous_id)

private lemma rhoCoulomb_isClassical_of_weight {φ : ℝ → ℝ}
    (halign : ∀ t ≥ 0, ∀ z, rhoCoulomb t z ≠ 0 →
      alignmentForce1D φ (densityMeasure (rhoCoulomb t)) (uCoulomb t) z = 2 * uCoulomb t z) :
    IsClassicalEulerAlignment1D coulombQuadDeriv φ rhoCoulomb uCoulomb := by
  obtain ⟨hξ_cd, hξ_t, hξ_z⟩ := xiCoulomb_contDiff_and_derivs
  have hρ₀_d : ∀ x, HasDerivAt rho01D (deriv rho01D x) x := fun x ↦
    (rho01D_contDiff.differentiable one_ne_zero x).hasDerivAt
  have hρ0_eq : rhoCoulomb 0 = rho01D := rhoCoulomb_zero
  have hρ_cd : ContDiff ℝ 1 (Function.uncurry rhoCoulomb) :=
    (rho01D_contDiff.comp hξ_cd).div
      (etaCoulombX_contDiff.comp (contDiff_fst.prodMk hξ_cd))
      fun p ↦ (etaCoulombX_pos p.1 (xiCoulomb p.1 p.2)).ne'
  have hu_cd : ContDiff ℝ 1 (Function.uncurry uCoulomb) :=
    etaCoulombT_contDiff.comp (contDiff_fst.prodMk hξ_cd)
  have hηx_t : ∀ t x, HasDerivAt (fun s ↦ etaCoulombX s x)
      (-Real.exp (-t) * (1 - 2 * rho01D x)) t := fun t x ↦ by
    have he := hasDerivAt_exp_neg t
    have h := he.add ((he.const_sub 1).mul_const (2 * rho01D x))
    change HasDerivAt (fun s ↦ etaCoulombX s x) _ t at h
    convert h using 1; ring
  have hηt_x : ∀ t x, HasDerivAt (etaCoulombT t)
      (-Real.exp (-t) * (1 - 2 * rho01D x)) x := fun t x ↦ by
    have h := ((hasDerivAt_id x).sub (hasDerivAt_etaRef01D x)).const_mul (-Real.exp (-t))
    change HasDerivAt (etaCoulombT t) _ x at h
    exact h
  have hηx_x : ∀ t x, HasDerivAt (etaCoulombX t)
      ((1 - Real.exp (-t)) * (2 * deriv rho01D x)) x := fun t x ↦
    (((hρ₀_d x).const_mul 2).const_mul (1 - Real.exp (-t))).const_add (Real.exp (-t))
  have hηt_t : ∀ t x, HasDerivAt (fun s ↦ etaCoulombT s x) (-etaCoulombT t x) t := fun t x ↦ by
    have h := (hasDerivAt_exp_neg t).neg.mul_const (x - etaRef01D x)
    change HasDerivAt (fun s ↦ etaCoulombT s x) _ t at h
    convert h using 1; simp only [etaCoulombT]; ring
  have hu_z : ∀ t z, HasDerivAt (uCoulomb t)
      ((-Real.exp (-t) * (1 - 2 * rho01D (xiCoulomb t z))) /
        etaCoulombX t (xiCoulomb t z)) z := fun t z ↦ by
    have h := (hηt_x t (xiCoulomb t z)).comp z (hξ_z t z)
    change HasDerivAt (uCoulomb t) _ z at h
    convert h using 1; ring
  have hu_t : ∀ t z, HasDerivAt (fun s ↦ uCoulomb s z)
      (-uCoulomb t z + (-Real.exp (-t) * (1 - 2 * rho01D (xiCoulomb t z))) *
        (-uCoulomb t z / etaCoulombX t (xiCoulomb t z))) t := fun t z ↦ by
    have hG := hasFDerivAt_uncurry_2d etaCoulombT_contDiff
      (hηt_t t (xiCoulomb t z)) (hηt_x t (xiCoulomb t z))
    have hc := (hG.comp t ((hasDerivAt_id t).hasFDerivAt.prodMk (hξ_t t z).hasFDerivAt)).hasDerivAt
    change HasDerivAt (fun s ↦ uCoulomb s z) _ t at hc
    convert hc using 1
    simp [uCoulomb]
  have hηx_comp_t : ∀ t z, HasDerivAt (fun s ↦ etaCoulombX s (xiCoulomb s z))
      ((-Real.exp (-t) * (1 - 2 * rho01D (xiCoulomb t z))) +
        ((1 - Real.exp (-t)) * (2 * deriv rho01D (xiCoulomb t z))) *
          (-uCoulomb t z / etaCoulombX t (xiCoulomb t z))) t := fun t z ↦ by
    have hG := hasFDerivAt_uncurry_2d etaCoulombX_contDiff
      (hηx_t t (xiCoulomb t z)) (hηx_x t (xiCoulomb t z))
    have hc := (hG.comp t ((hasDerivAt_id t).hasFDerivAt.prodMk (hξ_t t z).hasFDerivAt)).hasDerivAt
    change HasDerivAt (fun s ↦ etaCoulombX s (xiCoulomb s z)) _ t at hc
    convert hc using 1
    simp [uCoulomb]
  have hρ_t : ∀ t z, HasDerivAt (fun s ↦ rhoCoulomb s z)
      (((deriv rho01D (xiCoulomb t z) * (-uCoulomb t z / etaCoulombX t (xiCoulomb t z))) *
          etaCoulombX t (xiCoulomb t z) -
        rho01D (xiCoulomb t z) *
          ((-Real.exp (-t) * (1 - 2 * rho01D (xiCoulomb t z))) +
            ((1 - Real.exp (-t)) * (2 * deriv rho01D (xiCoulomb t z))) *
              (-uCoulomb t z / etaCoulombX t (xiCoulomb t z)))) /
        (etaCoulombX t (xiCoulomb t z)) ^ 2) t := fun t z ↦ by
    have hnum : HasDerivAt (fun s ↦ rho01D (xiCoulomb s z))
        (deriv rho01D (xiCoulomb t z) * (-uCoulomb t z / etaCoulombX t (xiCoulomb t z))) t := by
      simpa only [Function.comp_def, uCoulomb] using (hρ₀_d (xiCoulomb t z)).comp t (hξ_t t z)
    exact hnum.div (hηx_comp_t t z) (etaCoulombX_pos t _).ne'
  have hρ_z : ∀ t z, HasDerivAt (rhoCoulomb t)
      (((deriv rho01D (xiCoulomb t z) * (1 / etaCoulombX t (xiCoulomb t z))) *
          etaCoulombX t (xiCoulomb t z) -
        rho01D (xiCoulomb t z) *
          (((1 - Real.exp (-t)) * (2 * deriv rho01D (xiCoulomb t z))) *
            (1 / etaCoulombX t (xiCoulomb t z)))) /
        (etaCoulombX t (xiCoulomb t z)) ^ 2) z := fun t z ↦
    ((hρ₀_d (xiCoulomb t z)).comp z (hξ_z t z)).div
      ((hηx_x t (xiCoulomb t z)).comp z (hξ_z t z)) (etaCoulombX_pos t _).ne'
  have hcont_eq : ∀ t ≥ 0, ∀ z,
      deriv (fun s ↦ rhoCoulomb s z) t +
        deriv (fun y ↦ rhoCoulomb t y * uCoulomb t y) z = 0 := fun t _ z ↦ by
    have hprod := (hρ_z t z).mul (hu_z t z)
    change HasDerivAt (fun y ↦ rhoCoulomb t y * uCoulomb t y) _ z at hprod
    rw [(hρ_t t z).deriv, hprod.deriv]
    have hne : etaCoulombX t (xiCoulomb t z) ≠ 0 := (etaCoulombX_pos t _).ne'
    simp only [rhoCoulomb]; field_simp [hne]; ring
  refine ⟨fun t _ z ↦ div_nonneg (rho01D_nonneg _) (etaCoulombX_pos t _).le,
    by rw [hρ0_eq]; exact rho01D_mass, hρ_cd, hu_cd, hcont_eq, ?_, ?_⟩
  · intro t ht z
    have hLHS1 := (hρ_t t z).mul (hu_t t z)
    change HasDerivAt (fun s ↦ rhoCoulomb s z * uCoulomb s z) _ t at hLHS1
    have hLHS2 := (hρ_z t z).mul ((hu_z t z).pow 2)
    change HasDerivAt (fun y ↦ rhoCoulomb t y * uCoulomb t y ^ 2) _ z at hLHS2
    rw [hLHS1.deriv, hLHS2.deriv]
    have hLHS_eq :
        (((deriv rho01D (xiCoulomb t z) * (-uCoulomb t z / etaCoulombX t (xiCoulomb t z))) *
            etaCoulombX t (xiCoulomb t z) -
          rho01D (xiCoulomb t z) *
            ((-Real.exp (-t) * (1 - 2 * rho01D (xiCoulomb t z))) +
              ((1 - Real.exp (-t)) * (2 * deriv rho01D (xiCoulomb t z))) *
                (-uCoulomb t z / etaCoulombX t (xiCoulomb t z)))) /
          (etaCoulombX t (xiCoulomb t z)) ^ 2) * uCoulomb t z +
        rhoCoulomb t z *
          (-uCoulomb t z + (-Real.exp (-t) * (1 - 2 * rho01D (xiCoulomb t z))) *
            (-uCoulomb t z / etaCoulombX t (xiCoulomb t z))) +
        ((((deriv rho01D (xiCoulomb t z) * (1 / etaCoulombX t (xiCoulomb t z))) *
            etaCoulombX t (xiCoulomb t z) -
          rho01D (xiCoulomb t z) *
            (((1 - Real.exp (-t)) * (2 * deriv rho01D (xiCoulomb t z))) *
              (1 / etaCoulombX t (xiCoulomb t z)))) /
          (etaCoulombX t (xiCoulomb t z)) ^ 2) * (uCoulomb t ^ 2) z +
        rhoCoulomb t z *
          (↑(2 : ℕ) * uCoulomb t z ^ (2 - 1) *
            ((-Real.exp (-t) * (1 - 2 * rho01D (xiCoulomb t z))) /
              etaCoulombX t (xiCoulomb t z)))) =
        -rhoCoulomb t z * uCoulomb t z := by
      have hne : etaCoulombX t (xiCoulomb t z) ≠ 0 := (etaCoulombX_pos t _).ne'
      simp only [rhoCoulomb, Pi.pow_apply]; field_simp [hne]; ring
    rw [hLHS_eq]
    by_cases hρz : rhoCoulomb t z = 0
    · rw [hρz]; ring
    · set x : ℝ := xiCoulomb t z
      have hz_eq : z = etaCoulomb t x := (etaCoulomb_xiCoulomb t z).symm
      have := isProbabilityMeasure_densityMeasure rho01D_nonneg rho01D_mass
      have := noAtoms_densityMeasure rho01D
      have hη_c : Continuous (etaCoulomb t) :=
        etaCoulomb_contDiff.continuous.comp (continuous_const.prodMk continuous_id)
      have hS_comp : IsCompact (densityMeasure rho01D).support :=
        isCompact_support_densityMeasure rho01D_nonneg rho01D_contDiff.continuous
          rho01D_hasCompactSupport
      have hint_id : Integrable (fun y : ℝ ↦ y) (densityMeasure rho01D) := by
        obtain ⟨M, hM⟩ := hS_comp.exists_bound_of_continuousOn continuous_id.continuousOn
        have hae : ∀ᵐ y ∂densityMeasure rho01D, y ∈ (densityMeasure rho01D).support :=
          Measure.support_mem_ae
        exact (integrable_const (max M 0)).mono' continuous_id.aestronglyMeasurable
          (hae.mono fun y hy ↦ (hM y hy).trans (le_max_left _ _))
      have hint_F : Integrable etaRef01D (densityMeasure rho01D) :=
        (integrable_const (1 : ℝ)).mono' contDiff_etaRef01D.continuous.aestronglyMeasurable
          (.of_forall fun y ↦ by
            rw [Real.norm_eq_abs]
            exact abs_le.mpr (etaRef_mem_Icc (μ₀ := densityMeasure rho01D) y))
      have hint_id_zero : ∫ y, y ∂(densityMeasure rho01D) = 0 := by
        rw [integral_densityMeasure_real rho01D_nonneg rho01D_contDiff.continuous]
        exact integral_even_mul_id_eq_zero rho01D_neg
      have hint_F_zero : ∫ y, etaRef01D y ∂(densityMeasure rho01D) = 0 :=
        integral_etaRef_eq_zero (μ₀ := densityMeasure rho01D)
      have hint_η_zero : ∫ y, etaCoulomb t y ∂(densityMeasure rho01D) = 0 := by
        change ∫ y, (Real.exp (-t) * y + (1 - Real.exp (-t)) * etaRef01D y)
            ∂(densityMeasure rho01D) = 0
        rw [integral_add (hint_id.const_mul _) (hint_F.const_mul _),
          integral_const_mul, integral_const_mul, hint_id_zero, hint_F_zero]; ring
      have hW_int : interactionForce1D coulombQuadDeriv (densityMeasure (rhoCoulomb t)) z =
          -uCoulomb t z := by
        rw [interactionForce1D_apply, densityMeasure_rhoCoulomb_eq_map t]
        have hmeas_W : Measurable fun y : ℝ ↦ coulombQuadDeriv (z - y) := by
          simp only [coulombQuadDeriv_apply]
          exact (measurable_const.sub measurable_id).sub
            (measurable_real_sign.comp (measurable_const.sub measurable_id))
        rw [integral_map hη_c.measurable.aemeasurable hmeas_W.aestronglyMeasurable]
        have hsign : ∀ y, Real.sign (etaCoulomb t x - etaCoulomb t y) = Real.sign (x - y) := by
          intro y; rcases lt_trichotomy y x with hlt | rfl | hgt
          · rw [Real.sign_of_pos (sub_pos.mpr (strictMono_etaCoulomb t hlt)),
              Real.sign_of_pos (sub_pos.mpr hlt)]
          · simp
          · rw [Real.sign_of_neg (sub_neg.mpr (strictMono_etaCoulomb t hgt)),
              Real.sign_of_neg (sub_neg.mpr hgt)]
        simp_rw [hz_eq, coulombQuadDeriv_apply, hsign]
        have hint_η : Integrable (etaCoulomb t) (densityMeasure rho01D) :=
          (hint_id.const_mul _).add (hint_F.const_mul _)
        have hint_sub1 : Integrable (fun y ↦ etaCoulomb t x - etaCoulomb t y)
            (densityMeasure rho01D) := (integrable_const _).sub hint_η
        have hint_sgn : Integrable (fun y ↦ Real.sign (x - y)) (densityMeasure rho01D) :=
          (integrable_const (1 : ℝ)).mono'
            (measurable_real_sign.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
            (.of_forall fun y ↦ by
              rw [Real.norm_eq_abs]; rcases Real.sign_apply_eq (x - y) with h | h | h <;> simp [h])
        rw [integral_sub hint_sub1 hint_sgn,
          integral_sub (integrable_const (etaCoulomb t x)) hint_η,
          integral_const, probReal_univ, one_smul, hint_η_zero,
          integral_sign_sub_eq_etaRef (μ₀ := densityMeasure rho01D) x]
        rw [uCoulomb, xiCoulomb_etaCoulomb]
        simp only [etaCoulomb, etaRef01D, etaCoulombT]; ring
      rw [hW_int, halign t ht z hρz]; ring
  · refine ⟨etaCoulomb, etaCoulomb_contDiff, fun x ↦ by simp [etaCoulomb],
      fun t _ ↦ surjective_etaCoulomb t, fun t _ x ↦ ?_, fun t _ x ↦ ?_⟩
    · simpa [uCoulomb, xiCoulomb_etaCoulomb] using hasDerivAt_etaCoulomb_t t x
    · simp_rw [fun s ↦ (hasDerivAt_etaCoulomb_x s x).deriv]
      have hdu : deriv (uCoulomb t) (etaCoulomb t x) =
          (-Real.exp (-t) * (1 - 2 * rho01D x)) / etaCoulombX t x := by
        simpa [xiCoulomb_etaCoulomb] using (hu_z t (etaCoulomb t x)).deriv
      rw [hdu, div_mul_cancel₀ _ (etaCoulombX_pos t x).ne']; exact hηx_t t x

private lemma alignmentForce1D_rhoCoulomb_const2 (t : ℝ) (z : ℝ) :
    alignmentForce1D (fun _ ↦ (2 : ℝ)) (densityMeasure (rhoCoulomb t)) (uCoulomb t) z =
      2 * uCoulomb t z := by
  have := isProbabilityMeasure_densityMeasure rho01D_nonneg rho01D_mass
  have := noAtoms_densityMeasure rho01D
  have hη_c : Continuous (etaCoulomb t) :=
    etaCoulomb_contDiff.continuous.comp (continuous_const.prodMk continuous_id)
  have hu_c : Continuous (uCoulomb t) := continuous_uCoulomb t
  have hS_comp : IsCompact (densityMeasure rho01D).support :=
    isCompact_support_densityMeasure rho01D_nonneg rho01D_contDiff.continuous
      rho01D_hasCompactSupport
  have hint_id : Integrable (fun y : ℝ ↦ y) (densityMeasure rho01D) := by
    obtain ⟨M, hM⟩ := hS_comp.exists_bound_of_continuousOn continuous_id.continuousOn
    have hae : ∀ᵐ y ∂densityMeasure rho01D, y ∈ (densityMeasure rho01D).support :=
      Measure.support_mem_ae
    exact (integrable_const (max M 0)).mono' continuous_id.aestronglyMeasurable
      (hae.mono fun y hy ↦ (hM y hy).trans (le_max_left _ _))
  have hint_F : Integrable etaRef01D (densityMeasure rho01D) :=
    (integrable_const (1 : ℝ)).mono' contDiff_etaRef01D.continuous.aestronglyMeasurable
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr (etaRef_mem_Icc (μ₀ := densityMeasure rho01D) y))
  have hint_id_zero : ∫ y, y ∂(densityMeasure rho01D) = 0 := by
    rw [integral_densityMeasure_real rho01D_nonneg rho01D_contDiff.continuous]
    exact integral_even_mul_id_eq_zero rho01D_neg
  have hint_F_zero : ∫ y, etaRef01D y ∂(densityMeasure rho01D) = 0 :=
    integral_etaRef_eq_zero (μ₀ := densityMeasure rho01D)
  rw [alignmentForce1D_apply, densityMeasure_rhoCoulomb_eq_map t]
  have hA_c : Continuous fun y : ℝ ↦ (2 : ℝ) * (uCoulomb t z - uCoulomb t y) :=
    continuous_const.mul (continuous_const.sub hu_c)
  rw [integral_map hη_c.measurable.aemeasurable hA_c.aestronglyMeasurable]
  have hu_comp : ∀ y, uCoulomb t (etaCoulomb t y) = -Real.exp (-t) * (y - etaRef01D y) :=
    fun y ↦ by simp only [uCoulomb, xiCoulomb_etaCoulomb, etaCoulombT]
  simp_rw [hu_comp]
  have hint_u : Integrable (fun y ↦ -Real.exp (-t) * (y - etaRef01D y))
      (densityMeasure rho01D) := (hint_id.sub hint_F).const_mul _
  have hint_u_zero : ∫ y, (-Real.exp (-t) * (y - etaRef01D y))
      ∂(densityMeasure rho01D) = 0 := by
    rw [integral_const_mul, integral_sub hint_id hint_F, hint_id_zero, hint_F_zero]; ring
  rw [integral_const_mul, integral_sub (integrable_const _) hint_u,
    integral_const, probReal_univ, one_smul, hint_u_zero, sub_zero]

/-- Non-vacuity witness for Theorem 1.2(i) (`thm_1_2_i`) and Theorem 1.2(ii) (`thm_1_2_ii`):
there exists a smooth, compactly supported, non-degenerate classical 1D Euler--alignment solution
`(ρ, u)` for the Coulomb--quadratic force `coulombQuadDeriv` (`W'(x) = x - sgn(x)`) and a
globally positive communication weight `φ` jointly satisfying all hypotheses of both `thm_1_2_i`
and `thm_1_2_ii`, with strictly positive initial support diameter. -/
theorem nonvacuity_eulerAlignment1D_coulomb :
    ∃ (φ : ℝ → ℝ) (ρ u : ℝ → ℝ → ℝ) (R ψ_m ψ_M α B : ℝ),
      IsClassicalEulerAlignment1D coulombQuadDeriv φ ρ u ∧
      HasCompactSupport (ρ 0) ∧
      IsCommWeight1D φ ∧
      0 < R ∧ 0 < ψ_m ∧
      (∀ r ∈ Set.Ioc 0 R, ψ_m ≤ φ r) ∧
      (∀ r > 0, 0 < φ r) ∧
      (∀ r ≥ 0, φ r ≤ ψ_M) ∧
      0 < α ∧ α < 1 ∧ 0 < B ∧
      (∀ r ∈ Set.Ioc 0 R, φ r ≤ B * r ^ (-α)) ∧
      0 < Metric.diam (densityMeasure (ρ 0)).support := by
  refine ⟨fun _ ↦ (2 : ℝ), rhoCoulomb, uCoulomb, 1, 2, 2, 1 / 2, 2,
    rhoCoulomb_isClassical_of_weight fun t _ z _ ↦ alignmentForce1D_rhoCoulomb_const2 t z,
    by rw [rhoCoulomb_zero]; exact rho01D_hasCompactSupport, ?_,
    by norm_num, by norm_num, fun _ _ ↦ le_rfl, fun _ _ ↦ by norm_num, fun _ _ ↦ le_rfl,
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [isCommWeight1D_iff, isCommWeight_iff]
    exact ⟨⟨fun _ _ ↦ by norm_num, fun _ _ _ _ _ ↦ le_rfl⟩, fun _ _ ↦ intervalIntegrable_const⟩
  · intro r hr
    have h1 : (1 : ℝ) ≤ r ^ (-(1 / 2 : ℝ)) := by
      simpa using Real.rpow_le_rpow_of_nonpos hr.1 hr.2 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    linarith
  · rw [rhoCoulomb_zero]
    exact diam_support_densityMeasure_pos rho01D_nonneg rho01D_contDiff.continuous
      rho01D_mass rho01D_hasCompactSupport

/-- Non-vacuity witness for the compactly supported `R ≥ D̄` regime of Theorem 1.2 (`thm_1_2_i`,
`thm_1_2_ii`): `φ = 2 · 1_{(-∞, R₀]}` with `R₀ = coulombDiamBoundEulerian 2 ρ₀ u₀` vanishes for
`r > R₀` yet satisfies `coulombDiamBoundEulerian φ (ρ 0) (u 0) ≤ R₀` and every hypothesis of
both `thm_1_2_i` and `thm_1_2_ii`. -/
theorem nonvacuity_eulerAlignment1D_coulomb_compactSupport :
    ∃ (φ : ℝ → ℝ) (ρ u : ℝ → ℝ → ℝ) (R ψ_m ψ_M α B : ℝ),
      IsClassicalEulerAlignment1D coulombQuadDeriv φ ρ u ∧
      HasCompactSupport (ρ 0) ∧
      IsCommWeight1D φ ∧
      0 < R ∧ 0 < ψ_m ∧
      (∀ r ∈ Set.Ioc 0 R, ψ_m ≤ φ r) ∧
      coulombDiamBoundEulerian φ (ρ 0) (u 0) ≤ R ∧
      (∀ r ≥ 0, φ r ≤ ψ_M) ∧
      0 < α ∧ α < 1 ∧ 0 < B ∧
      (∀ r ∈ Set.Ioc 0 R, φ r ≤ B * r ^ (-α)) ∧
      φ (R + 1) = 0 ∧
      0 < Metric.diam (densityMeasure (ρ 0)).support := by
  let R₀ : ℝ := coulombDiamBoundEulerian (fun _ ↦ (2 : ℝ)) rho01D (uCoulomb 0)
  let φ₀ : ℝ → ℝ := Set.indicator (Set.Iic R₀) (fun _ ↦ (2 : ℝ))
  have hR₀_ge2 : 2 ≤ R₀ := two_le_coulombDiamBoundEulerian _ _ _
  have hR₀_pos : 0 < R₀ := by linarith
  have hφ₀_w : IsCommWeight1D φ₀ := by
    rw [isCommWeight1D_iff, isCommWeight_iff]
    refine ⟨⟨fun r _ ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) r, fun a _ b _ hab ↦ ?_⟩,
      fun R hR ↦ ?_⟩
    · dsimp only [φ₀]
      by_cases hb : b ≤ R₀
      · simp only [Set.indicator_of_mem (show a ∈ Set.Iic R₀ from hab.trans hb),
          Set.indicator_of_mem (show b ∈ Set.Iic R₀ from hb), le_rfl]
      · rw [Set.indicator_of_notMem (fun h : b ∈ Set.Iic R₀ ↦ hb h)]
        exact Set.indicator_nonneg (fun _ _ ↦ by norm_num) a
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp
        intervalIntegrable_const).indicator measurableSet_Iic
  set S : Set ℝ := (densityMeasure rho01D).support
  have hS_comp : IsCompact S :=
    isCompact_support_densityMeasure rho01D_nonneg rho01D_contDiff.continuous
      rho01D_hasCompactSupport
  let ω₂ : ℝ → ℝ :=
    auxOmega (fun _ ↦ (2 : ℝ)) (densityMeasure rho01D) (fun _ x ↦ x) (fun _ x ↦ uCoulomb 0 x) 0
  have hdiam_S : Metric.diam S ≤ R₀ := by
    have h1 : Metric.diam S - 2 ≤
        Real.sqrt ((Metric.diam S - 2) ^ 2 + Metric.diam (ω₂ '' S) ^ 2) := by
      calc Metric.diam S - 2
          ≤ |Metric.diam S - 2| := le_abs_self _
        _ = Real.sqrt ((Metric.diam S - 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((Metric.diam S - 2) ^ 2 + Metric.diam (ω₂ '' S) ^ 2) :=
            Real.sqrt_le_sqrt (by linarith [sq_nonneg (Metric.diam (ω₂ '' S))])
    have h2 := le_max_left (Real.sqrt ((Metric.diam S - 2) ^ 2 + Metric.diam (ω₂ '' S) ^ 2))
      (max (Metric.diam (ω₂ '' S)) (2 * psiPrimitive (fun _ ↦ (2 : ℝ)) 1 + 1) + 2)
    have hdef : R₀ = 2 + max (Real.sqrt ((Metric.diam S - 2) ^ 2 + Metric.diam (ω₂ '' S) ^ 2))
        (max (Metric.diam (ω₂ '' S)) (2 * psiPrimitive (fun _ ↦ (2 : ℝ)) 1 + 1) + 2) := by
      dsimp only [R₀, ω₂, S]
      rw [coulombDiamBoundEulerian_def, coulombDiamBound_def]
    linarith
  have hpsi_eq : ∀ a : ℝ, |a| ≤ R₀ → psiPrimitive φ₀ a = psiPrimitive (fun _ ↦ (2 : ℝ)) a := by
    intro a ha
    rw [psiPrimitive_apply, psiPrimitive_apply]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_mem : s ∈ Set.uIcc 0 a := hs
    have habs : |s| ≤ R₀ := by
      rcases le_total 0 a with h0a | ha0
      · rw [Set.uIcc_of_le h0a] at hs_mem; rw [abs_of_nonneg hs_mem.1]
        exact hs_mem.2.trans ((le_abs_self a).trans ha)
      · rw [Set.uIcc_of_ge ha0] at hs_mem; rw [abs_of_nonpos hs_mem.2]
        have hneg : -a ≤ R₀ := (neg_le_abs a).trans ha; linarith [hs_mem.1]
    simp only [φ₀, Set.indicator_of_mem (show |s| ∈ Set.Iic R₀ from habs)]
  have hDbar_eq : coulombDiamBoundEulerian φ₀ (rhoCoulomb 0) (uCoulomb 0) = R₀ := by
    rw [rhoCoulomb_zero]
    have hω_eq : ∀ x ∈ S,
        auxOmega φ₀ (densityMeasure rho01D) (fun _ x ↦ x) (fun _ x ↦ uCoulomb 0 x) 0 x =
          ω₂ x := fun x hx ↦ by
      simp only [ω₂, auxOmega_apply]; congr 1
      have hae_supp : ∀ᵐ y ∂densityMeasure rho01D, y ∈ S := Measure.support_mem_ae
      refine integral_congr_ae (hae_supp.mono fun y hy ↦ hpsi_eq (x - y) ?_)
      have hdist := Metric.dist_le_diam_of_mem hS_comp.isBounded hx hy
      rw [Real.dist_eq] at hdist; exact hdist.trans hdiam_S
    have himg : auxOmega φ₀ (densityMeasure rho01D) (fun _ x ↦ x) (fun _ x ↦ uCoulomb 0 x) 0 '' S =
        ω₂ '' S := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (hω_eq x hx).symm⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, hω_eq x hx⟩
    have h1_eq : psiPrimitive φ₀ 1 = psiPrimitive (fun _ ↦ (2 : ℝ)) 1 :=
      hpsi_eq 1 (by rw [abs_of_pos one_pos]; linarith)
    dsimp only [R₀]
    rw [coulombDiamBoundEulerian_def, coulombDiamBoundEulerian_def,
      coulombDiamBound_def, coulombDiamBound_def, himg, h1_eq]
  have halign : ∀ t ≥ 0, ∀ z, rhoCoulomb t z ≠ 0 →
      alignmentForce1D φ₀ (densityMeasure (rhoCoulomb t)) (uCoulomb t) z = 2 * uCoulomb t z := by
    intro t ht z hρz
    have hρ0_ne : rho01D (xiCoulomb t z) ≠ 0 := fun h0 ↦ by apply hρz; simp [rhoCoulomb, h0]
    have hx_supp : xiCoulomb t z ∈ S := by
      rw [show S = (densityMeasure rho01D).support from rfl,
        densityMeasure_support_eq_closure rho01D_nonneg rho01D_contDiff.continuous]
      exact subset_closure ((rho01D_nonneg _).lt_of_ne' hρ0_ne)
    set x : ℝ := xiCoulomb t z
    have hz_eq : z = etaCoulomb t x := (etaCoulomb_xiCoulomb t z).symm
    have := isProbabilityMeasure_densityMeasure rho01D_nonneg rho01D_mass
    have := noAtoms_densityMeasure rho01D
    have hη_c : Continuous (etaCoulomb t) :=
      etaCoulomb_contDiff.continuous.comp (continuous_const.prodMk continuous_id)
    have hu_c : Continuous (uCoulomb t) := continuous_uCoulomb t
    have hmeas_φ : Measurable (fun y : ℝ ↦ φ₀ |z - y| * (uCoulomb t z - uCoulomb t y)) := by
      have hφm : Measurable φ₀ := measurable_const.indicator measurableSet_Iic
      exact (hφm.comp (continuous_const.sub continuous_id).abs.measurable).mul
        (continuous_const.sub hu_c).measurable
    rw [alignmentForce1D_apply, densityMeasure_rhoCoulomb_eq_map t,
      integral_map hη_c.measurable.aemeasurable hmeas_φ.aestronglyMeasurable]
    have hae : (fun y ↦ φ₀ |z - etaCoulomb t y| * (uCoulomb t z - uCoulomb t (etaCoulomb t y))) =ᵐ[
        densityMeasure rho01D]
        (fun y ↦ (2 : ℝ) * (uCoulomb t z - uCoulomb t (etaCoulomb t y))) := by
      filter_upwards [Measure.support_mem_ae (μ := densityMeasure rho01D)] with y hy
      have hdist_xy : |x - y| ≤ R₀ := by
        have hd := Metric.dist_le_diam_of_mem hS_comp.isBounded hx_supp hy
        rw [Real.dist_eq] at hd; exact hd.trans hdiam_S
      have hdist_ref : |etaRef01D x - etaRef01D y| ≤ R₀ := by
        have hxI := Set.mem_Icc.mp (etaRef_mem_Icc (μ₀ := densityMeasure rho01D) x)
        have hyI := Set.mem_Icc.mp (etaRef_mem_Icc (μ₀ := densityMeasure rho01D) y)
        dsimp only [etaRef01D]; rw [abs_le]; constructor <;> linarith [hxI.1, hxI.2, hyI.1, hyI.2]
      have he_pos : 0 ≤ Real.exp (-t) := (Real.exp_pos (-t)).le
      have he_le1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hdiff_le : |z - etaCoulomb t y| ≤ R₀ := by
        rw [hz_eq]
        have hsub : etaCoulomb t x - etaCoulomb t y =
            Real.exp (-t) * (x - y) + (1 - Real.exp (-t)) * (etaRef01D x - etaRef01D y) := by
          simp only [etaCoulomb]; ring
        rw [hsub]
        calc |Real.exp (-t) * (x - y) + (1 - Real.exp (-t)) * (etaRef01D x - etaRef01D y)|
            ≤ |Real.exp (-t) * (x - y)| + |(1 - Real.exp (-t)) * (etaRef01D x - etaRef01D y)| :=
              abs_add_le _ _
          _ = Real.exp (-t) * |x - y| + (1 - Real.exp (-t)) * |etaRef01D x - etaRef01D y| := by
              rw [abs_mul, abs_mul, abs_of_nonneg he_pos, abs_of_nonneg (sub_nonneg.mpr he_le1)]
          _ ≤ Real.exp (-t) * R₀ + (1 - Real.exp (-t)) * R₀ :=
              add_le_add (mul_le_mul_of_nonneg_left hdist_xy he_pos)
                (mul_le_mul_of_nonneg_left hdist_ref (sub_nonneg.mpr he_le1))
          _ = R₀ := by ring
      rw [show φ₀ |z - etaCoulomb t y| = 2 from
        Set.indicator_of_mem (show |z - etaCoulomb t y| ∈ Set.Iic R₀ from hdiff_le) _]
    rw [integral_congr_ae hae]
    have h2 := alignmentForce1D_rhoCoulomb_const2 t z
    rw [alignmentForce1D_apply, densityMeasure_rhoCoulomb_eq_map t] at h2
    have hA_c : Continuous fun y : ℝ ↦ (2 : ℝ) * (uCoulomb t z - uCoulomb t y) :=
      continuous_const.mul (continuous_const.sub hu_c)
    rwa [integral_map hη_c.measurable.aemeasurable hA_c.aestronglyMeasurable] at h2
  refine ⟨φ₀, rhoCoulomb, uCoulomb, R₀, 2, 2, 1 / 2, 2 * R₀ ^ (1 / 2 : ℝ),
    rhoCoulomb_isClassical_of_weight halign,
    by rw [rhoCoulomb_zero]; exact rho01D_hasCompactSupport, hφ₀_w, hR₀_pos, by norm_num,
    fun r hr ↦ by dsimp only [φ₀]; rw [Set.indicator_of_mem (show r ∈ Set.Iic R₀ from hr.2)],
    hDbar_eq.le, fun r _ ↦ by
      dsimp only [φ₀]
      by_cases hr : r ≤ R₀
      · rw [Set.indicator_of_mem (show r ∈ Set.Iic R₀ from hr)]
      · rw [Set.indicator_of_notMem (fun h : r ∈ Set.Iic R₀ ↦ hr h)]; norm_num,
    by norm_num, by norm_num, by positivity, fun r hr ↦ ?_,
    by dsimp only [φ₀]; rw [Set.indicator_of_notMem (by simp : ¬ (R₀ + 1 ∈ Set.Iic R₀))], ?_⟩
  · dsimp only [φ₀]; rw [Set.indicator_of_mem (show r ∈ Set.Iic R₀ from hr.2)]
    have hpow : R₀ ^ (-(1 / 2 : ℝ)) ≤ r ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hr.1 hr.2 (by norm_num)
    calc (2 : ℝ) = 2 * (R₀ ^ (1 / 2 : ℝ) * R₀ ^ (-(1 / 2 : ℝ))) := by
          rw [← Real.rpow_add hR₀_pos]; norm_num
      _ ≤ 2 * (R₀ ^ (1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hR₀_pos.le _)) (by norm_num)
      _ = 2 * R₀ ^ (1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ)) := by ring
  · rw [rhoCoulomb_zero]
    exact diam_support_densityMeasure_pos rho01D_nonneg rho01D_contDiff.continuous
      rho01D_mass rho01D_hasCompactSupport

/-! ### Section 4: Multi-dimensional `(λ, Λ)`-convex witness (`thm_1_3_i`, `thm_1_3_ii`) -/

private def bumpMultiD (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def symBumpMultiD (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  bumpMultiD d x + bumpMultiD d (-x)

private lemma symBumpMultiD_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ symBumpMultiD d x :=
  add_nonneg (bumpMultiD d).nonneg (bumpMultiD d).nonneg

private lemma symBumpMultiD_neg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    symBumpMultiD d (-x) = symBumpMultiD d x := by simp [symBumpMultiD, add_comm]

private lemma symBumpMultiD_contDiff (d : ℕ) : ContDiff ℝ 1 (symBumpMultiD d) :=
  ((bumpMultiD d).contDiff (n := 1)).add (((bumpMultiD d).contDiff (n := 1)).comp contDiff_neg)

private lemma symBumpMultiD_hasCompactSupport (d : ℕ) : HasCompactSupport (symBumpMultiD d) :=
  (bumpMultiD d).hasCompactSupport.add
    ((bumpMultiD d).hasCompactSupport.comp_homeomorph (Homeomorph.neg _))

private lemma integral_symBumpMultiD_pos (d : ℕ) :
    0 < ∫ y : EuclideanSpace ℝ (Fin d), symBumpMultiD d y := by
  have hint : Integrable (symBumpMultiD d) volume :=
    (symBumpMultiD_contDiff d).continuous.integrable_of_hasCompactSupport
      (symBumpMultiD_hasCompactSupport d)
  have hball_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      measure_ball_lt_top.ne
  calc (0 : ℝ) < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := hball_pos
    _ = ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, (1 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, symBumpMultiD d y := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
          hint.integrableOn measurableSet_ball fun y hy ↦ ?_
        have h1 : bumpMultiD d y = 1 :=
          (bumpMultiD d).one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
        have h2 : 0 ≤ bumpMultiD d (-y) := (bumpMultiD d).nonneg
        dsimp [symBumpMultiD]; linarith
    _ ≤ ∫ y, symBumpMultiD d y := setIntegral_le_integral hint (.of_forall (symBumpMultiD_nonneg d))

private noncomputable def rho0MultiD (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ y : EuclideanSpace ℝ (Fin d), symBumpMultiD d y)⁻¹ * symBumpMultiD d x

private lemma rho0MultiD_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ rho0MultiD d x :=
  mul_nonneg (inv_nonneg.mpr (integral_symBumpMultiD_pos d).le) (symBumpMultiD_nonneg d x)

private lemma rho0MultiD_contDiff (d : ℕ) : ContDiff ℝ 1 (rho0MultiD d) :=
  contDiff_const.mul (symBumpMultiD_contDiff d)

private lemma rho0MultiD_hasCompactSupport (d : ℕ) : HasCompactSupport (rho0MultiD d) :=
  (symBumpMultiD_hasCompactSupport d).mul_left

private lemma rho0MultiD_mass (d : ℕ) : ∫ x : EuclideanSpace ℝ (Fin d), rho0MultiD d x = 1 := by
  rw [show rho0MultiD d = fun x ↦ (∫ y, symBumpMultiD d y)⁻¹ * symBumpMultiD d x from rfl,
    integral_const_mul, inv_mul_cancel₀ (integral_symBumpMultiD_pos d).ne']

private lemma rho0MultiD_neg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    rho0MultiD d (-x) = rho0MultiD d x := by simp only [rho0MultiD, symBumpMultiD_neg]

private noncomputable def rhoConvexMultiD (d : ℕ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp ((d : ℝ) * t) * rho0MultiD d (Real.exp t • z)

private lemma rhoConvexMultiD_nonneg (d : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ rhoConvexMultiD d t z :=
  mul_nonneg (Real.exp_pos _).le (rho0MultiD_nonneg d _)

private lemma rhoConvexMultiD_zero (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    rhoConvexMultiD d 0 z = rho0MultiD d z := by simp [rhoConvexMultiD]

private lemma rhoConvexMultiD_neg (d : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    rhoConvexMultiD d t (-z) = rhoConvexMultiD d t z := by
  simp only [rhoConvexMultiD, smul_neg, rho0MultiD_neg]

private lemma rhoConvexMultiD_mass (d : ℕ) (t : ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin d), rhoConvexMultiD d t z = 1 := by
  simp only [rhoConvexMultiD, integral_const_mul]
  rw [Measure.integral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (f := rho0MultiD d) (Real.exp t), finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.mpr (pow_pos (Real.exp_pos t) d)), ← Real.exp_nat_mul, smul_eq_mul,
    rho0MultiD_mass d, mul_one, mul_inv_cancel₀ (Real.exp_pos _).ne']

private lemma integral_even_smul_eq_zero {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (heven : ∀ x, f (-x) = f x) : ∫ x, f x • x = 0 := by
  have h : ∫ x, f (-x) • (-x) = ∫ x, f x • x := by
    have hs := Measure.integral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (f := fun x ↦ f x • x) (-1 : ℝ)
    simpa [neg_one_smul, abs_inv, abs_pow] using hs
  have h2 : ∫ x, f (-x) • (-x) = -(∫ x, f x • x) := by
    simp_rw [heven, smul_neg, integral_neg]
  have hadd : (∫ x, f x • x) + (∫ x, f x • x) = 0 := by
    calc (∫ x, f x • x) + (∫ x, f x • x) = (∫ x, f x • x) + -(∫ x, f x • x) := by rw [← h2, h]
      _ = 0 := add_neg_cancel _
  rw [← two_smul ℝ] at hadd
  exact (smul_eq_zero.mp hadd).resolve_left two_ne_zero

private lemma trace_smulRight_euclidean {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (L.smulRight z).toLinearMap = L z := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.smulRight_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ i : Fin d, L (b i) * (b.repr z) i = L (∑ i : Fin d, (b.repr z) i • b i) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul, smul_eq_mul, mul_comm]
  rw [hsum, b.sum_repr]

/-- Non-vacuity witness for Theorem 1.3(i) and Theorem 1.3(ii) in every dimension `d ≥ 1`:
there exists a smooth, compactly supported, non-degenerate classical multi-dimensional
Euler--alignment solution `(ρ, u)` with symmetric `C¹` `(λ, Λ)`-convex interaction potential `W`
and radial communication weight `φ` jointly satisfying all hypotheses of both `thm_1_3_i` and
`thm_1_3_ii`, with strictly positive initial support diameter. -/
theorem nonvacuity_eulerAlignmentMultiD_convex (d : ℕ) [NeZero d] :
    ∃ (W : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ → ℝ)
      (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
      (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (lam Lam ψ_m ψ_M α R B : ℝ),
      IsClassicalEulerAlignmentMultiD W φ ρ u ∧
      HasCompactSupport (ρ 0) ∧
      IsLambdaLambdaConvex W lam Lam ∧
      IsCommWeight φ ∧
      0 < ψ_m ∧ ψ_m ≤ ψ_M ∧
      (∀ r ≥ 0, ψ_m ≤ φ r) ∧
      (∀ r ≥ 0, φ r ≤ ψ_M) ∧
      (∀ r > 0, 0 < φ r) ∧
      0 < α ∧ α < 2 ∧ 0 < R ∧ 0 < B ∧
      (∀ r ∈ Set.Ioc 0 R, φ r ≤ B * r ^ (-α)) ∧
      0 < Metric.diam (densityMeasure (ρ 0)).support := by
  let E := EuclideanSpace ℝ (Fin d)
  let W : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hW_grad : ∀ x : E, gradient W x = x := fun x ↦ by
    have hfd : HasFDerivAt W (innerSL ℝ x) x := by
      have h1 := ((hasFDerivAt_id x).norm_sq).const_mul (1 / 2 : ℝ)
      change HasFDerivAt W _ x at h1
      convert h1 using 1
      ext v; simp
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hW_cd : ContDiff ℝ 1 W := contDiff_const.mul ((contDiff_id (n := 1)).norm_sq ℝ)
  have hW_conv : IsLambdaLambdaConvex W 1 1 := by
    rw [isLambdaLambdaConvex_iff]
    refine ⟨by norm_num, le_rfl, hW_cd, fun x ↦ by simp [W], fun x y ↦ ?_⟩
    rw [hW_grad x, hW_grad y, real_inner_self_eq_norm_sq, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  have hρ_cd : ContDiff ℝ 1 (Function.uncurry (rhoConvexMultiD d)) := by
    have h1 : ContDiff ℝ 1 (fun p : ℝ × E ↦ Real.exp ((d : ℝ) * p.1)) :=
      (Real.contDiff_exp (n := 1)).comp (contDiff_const.mul contDiff_fst)
    have h2 : ContDiff ℝ 1 (fun p : ℝ × E ↦ Real.exp p.1 • p.2) :=
      ((Real.contDiff_exp (n := 1)).comp contDiff_fst).smul contDiff_snd
    exact h1.mul ((rho0MultiD_contDiff d).comp h2)
  have hρ₀_fd : ∀ y : E, HasFDerivAt (rho0MultiD d) (fderiv ℝ (rho0MultiD d) y) y := fun y ↦
    ((rho0MultiD_contDiff d).differentiable one_ne_zero y).hasFDerivAt
  have hρ_t : ∀ (t : ℝ) (z : E), HasDerivAt (fun s ↦ rhoConvexMultiD d s z)
      ((d : ℝ) * Real.exp ((d : ℝ) * t) * rho0MultiD d (Real.exp t • z) +
        Real.exp ((d : ℝ) * t) * fderiv ℝ (rho0MultiD d) (Real.exp t • z) (Real.exp t • z)) t :=
    fun t z ↦ by
      have h1 : HasDerivAt (fun s ↦ Real.exp ((d : ℝ) * s))
          ((d : ℝ) * Real.exp ((d : ℝ) * t)) t := by
        have h := (Real.hasDerivAt_exp ((d : ℝ) * t)).comp t
          (by simpa using (hasDerivAt_id t).const_mul (d : ℝ))
        change HasDerivAt (fun s ↦ Real.exp ((d : ℝ) * s)) _ t at h
        convert h using 1; ring
      have h2 := (hρ₀_fd (Real.exp t • z)).comp_hasDerivAt t ((Real.hasDerivAt_exp t).smul_const z)
      have h := h1.mul h2
      change HasDerivAt (fun s ↦ rhoConvexMultiD d s z) _ t at h
      simpa only [Function.comp_def] using h
  have hρ_z : ∀ (t : ℝ) (z : E), HasFDerivAt (rhoConvexMultiD d t)
      ((Real.exp ((d : ℝ) * t) * Real.exp t) • fderiv ℝ (rho0MultiD d) (Real.exp t • z)) z :=
    fun t z ↦ by
      have h1 := ((hρ₀_fd (Real.exp t • z)).comp z
        ((hasFDerivAt_id z).const_smul (Real.exp t))).const_mul (Real.exp ((d : ℝ) * t))
      change HasFDerivAt (rhoConvexMultiD d t) _ z at h1
      convert h1 using 1
      ext v; simp [mul_assoc]
  have hρu_z : ∀ (t : ℝ) (z : E), HasFDerivAt (fun y : E ↦ rhoConvexMultiD d t y • (-y))
      (-((Real.exp ((d : ℝ) * t) * Real.exp t) •
          (fderiv ℝ (rho0MultiD d) (Real.exp t • z)).smulRight z) -
        rhoConvexMultiD d t z • ContinuousLinearMap.id ℝ E) z := fun t z ↦ by
    have h := (hρ_z t z).smul (hasFDerivAt_id z).neg
    change HasFDerivAt (fun y : E ↦ rhoConvexMultiD d t y • (-y)) _ z at h
    convert h using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [smul_neg, smul_smul]; abel
  have htr_id : LinearMap.trace ℝ E (ContinuousLinearMap.id ℝ E).toLinearMap = (d : ℝ) := by
    change LinearMap.trace ℝ E (LinearMap.id : E →ₗ[ℝ] E) = (d : ℝ)
    rw [LinearMap.trace_id, finrank_euclideanSpace_fin]
  refine ⟨W, fun _ ↦ (2 : ℝ), rhoConvexMultiD d, fun _ z ↦ -z, 1, 1, 2, 2, 1, 1, 2,
    ?_, ?_, hW_conv,
    by rw [isCommWeight_iff]; exact ⟨fun _ _ ↦ by norm_num, fun _ _ _ _ _ ↦ le_rfl⟩,
    by norm_num, le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · refine ⟨fun t _ z ↦ rhoConvexMultiD_nonneg d t z,
      by simp only [rhoConvexMultiD_zero, rho0MultiD_mass], hρ_cd, contDiff_snd.neg, ?_, ?_, ?_⟩
    · intro t _ z
      rw [(hρ_t t z).deriv, (hρu_z t z).fderiv]
      have htr : LinearMap.trace ℝ E
          ((-((Real.exp ((d : ℝ) * t) * Real.exp t) •
              (fderiv ℝ (rho0MultiD d) (Real.exp t • z)).smulRight z) -
            rhoConvexMultiD d t z • ContinuousLinearMap.id ℝ E).toLinearMap) =
          -(Real.exp ((d : ℝ) * t) * Real.exp t) *
            fderiv ℝ (rho0MultiD d) (Real.exp t • z) z -
          rhoConvexMultiD d t z * (d : ℝ) := by
        rw [ContinuousLinearMap.toLinearMap_sub, map_sub, ContinuousLinearMap.toLinearMap_neg,
          map_neg, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_smul,
          map_smul, map_smul, trace_smulRight_euclidean, htr_id, smul_eq_mul, smul_eq_mul]
        ring
      rw [htr]; simp only [rhoConvexMultiD, map_smul, smul_eq_mul]; ring
    · intro t _ z
      have hLHS1 := (hρ_t t z).smul_const (-z)
      have hu_fd : fderiv ℝ (fun y : E ↦ -y) z = -ContinuousLinearMap.id ℝ E := by
        have h : HasFDerivAt (fun y : E ↦ -y) (-ContinuousLinearMap.id ℝ E) z :=
          (hasFDerivAt_id z).neg
        exact h.fderiv
      have htr_u : LinearMap.trace ℝ E (fderiv ℝ (fun y : E ↦ -y) z).toLinearMap = -(d : ℝ) := by
        rw [hu_fd, ContinuousLinearMap.toLinearMap_neg, map_neg, htr_id]
      rw [hLHS1.deriv, (hρu_z t z).fderiv, htr_u]
      have hLHS :
          ((d : ℝ) * Real.exp ((d : ℝ) * t) * rho0MultiD d (Real.exp t • z) +
            Real.exp ((d : ℝ) * t) * fderiv ℝ (rho0MultiD d) (Real.exp t • z) (Real.exp t • z)) •
              (-z) +
          (-((Real.exp ((d : ℝ) * t) * Real.exp t) •
              (fderiv ℝ (rho0MultiD d) (Real.exp t • z)).smulRight z) -
            rhoConvexMultiD d t z • ContinuousLinearMap.id ℝ E) (-z) +
          (-(d : ℝ)) • (rhoConvexMultiD d t z • (-z)) =
          rhoConvexMultiD d t z • z := by
        have hmid :
            (-((Real.exp ((d : ℝ) * t) * Real.exp t) •
                (fderiv ℝ (rho0MultiD d) (Real.exp t • z)).smulRight z) -
              rhoConvexMultiD d t z • ContinuousLinearMap.id ℝ E) (-z) =
            (Real.exp ((d : ℝ) * t) * Real.exp t *
              fderiv ℝ (rho0MultiD d) (Real.exp t • z) z) • z +
            rhoConvexMultiD d t z • z := by
          simp only [sub_apply, neg_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
            map_neg, smul_smul]
          abel
        rw [hmid]
        simp only [map_smul, smul_eq_mul, rhoConvexMultiD]
        module
      rw [hLHS]
      have hρt_c : Continuous (rhoConvexMultiD d t) :=
        hρ_cd.continuous.comp (continuous_const.prodMk continuous_id)
      have hρt_comp : HasCompactSupport (rhoConvexMultiD d t) :=
        ((rho0MultiD_hasCompactSupport d).comp_homeomorph
          (Homeomorph.smulOfNeZero (Real.exp t) (Real.exp_pos t).ne')).mul_left
      have hint_ρ : Integrable (rhoConvexMultiD d t) volume :=
        hρt_c.integrable_of_hasCompactSupport hρt_comp
      have hint_yρ : Integrable (fun y : E ↦ rhoConvexMultiD d t y • y) volume :=
        (hρt_c.smul continuous_id).integrable_of_hasCompactSupport hρt_comp.smul_right
      have hW_int : interactionForceMultiD W (densityMeasure (rhoConvexMultiD d t)) z = z := by
        rw [interactionForceMultiD_apply,
          integral_densityMeasure (rhoConvexMultiD_nonneg d t) hρt_c]
        simp_rw [hW_grad, smul_sub]
        rw [integral_sub (hint_ρ.smul_const z) hint_yρ, integral_smul_const,
          rhoConvexMultiD_mass d t, one_smul,
          integral_even_smul_eq_zero (rhoConvexMultiD_neg d t), sub_zero]
      have hA_int : alignmentForceMultiD (fun _ ↦ 2) (densityMeasure (rhoConvexMultiD d t))
          (fun y ↦ -y) z = (-2 : ℝ) • z := by
        rw [alignmentForceMultiD_apply,
          integral_densityMeasure (rhoConvexMultiD_nonneg d t) hρt_c]
        have hsplit : (fun y : E ↦ rhoConvexMultiD d t y • ((2 : ℝ) • (-z - -y))) =
            fun y ↦ (2 : ℝ) • (rhoConvexMultiD d t y • y) -
              rhoConvexMultiD d t y • ((2 : ℝ) • z) :=
          funext fun y ↦ by simp only [smul_sub, smul_neg, smul_smul]; module
        have hint_2yρ : Integrable (fun y : E ↦ (2 : ℝ) • (rhoConvexMultiD d t y • y)) volume :=
          hint_yρ.smul (2 : ℝ)
        rw [hsplit, integral_sub hint_2yρ (hint_ρ.smul_const ((2 : ℝ) • z)),
          integral_smul, integral_smul_const,
          integral_even_smul_eq_zero (rhoConvexMultiD_neg d t),
          rhoConvexMultiD_mass d t]
        module
      rw [hW_int, hA_int]; module
    · refine ⟨fun t x ↦ Real.exp (-t) • x,
        ((Real.contDiff_exp (n := 1)).comp contDiff_fst.neg).smul contDiff_snd,
        fun x ↦ by simp, fun t _ ↦ ?_, fun t _ x ↦ ?_, fun t _ x ↦ ?_,
        fun T _ ↦ ?_, fun T _ ↦ ?_⟩
      · refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨Real.exp t • y, by
          dsimp; rw [smul_smul, ← Real.exp_add]; simp⟩⟩
        simpa [smul_smul, ← Real.exp_add] using congrArg (Real.exp t • ·) h
      · simpa [neg_smul] using (hasDerivAt_exp_neg t).smul_const x
      · have hηs : ∀ s, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-s) • y) x =
            Real.exp (-s) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := fun s ↦
          ((hasFDerivAt_id x).const_smul (Real.exp (-s))).fderiv
        have hu : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ -y) (Real.exp (-t) • x) =
            -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
          have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ -y)
              (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) (Real.exp (-t) • x) :=
            (hasFDerivAt_id _).neg
          exact h.fderiv
        dsimp only
        rw [show (fun s ↦ fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-s) • y) x) =
            fun s ↦ Real.exp (-s) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) from
          funext hηs, hηs t, hu]
        have h := (hasDerivAt_exp_neg t).smul_const
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
        convert h using 1
        refine ContinuousLinearMap.ext fun v ↦ ?_
        simp only [ContinuousLinearMap.comp_apply, smul_apply, neg_apply,
          ContinuousLinearMap.id_apply, neg_smul]
      · refine ⟨fun x ↦ 2 * ‖x‖ ^ 2, ?_, fun t ht x ↦ ?_⟩
        · rw [show rhoConvexMultiD d 0 = rho0MultiD d from funext (rhoConvexMultiD_zero d)]
          have := isProbabilityMeasure_densityMeasure (rho0MultiD_nonneg d) (rho0MultiD_mass d)
          have hS : IsCompact (densityMeasure (rho0MultiD d)).support :=
            isCompact_support_densityMeasure (rho0MultiD_nonneg d)
              (rho0MultiD_contDiff d).continuous (rho0MultiD_hasCompactSupport d)
          have hc : Continuous (fun x : E ↦ 2 * ‖x‖ ^ 2) :=
            continuous_const.mul (continuous_norm.pow 2)
          obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hc.continuousOn
          have hae : ∀ᵐ x ∂densityMeasure (rho0MultiD d),
              x ∈ (densityMeasure (rho0MultiD d)).support := Measure.support_mem_ae
          exact (integrable_const (max M 0)).mono' hc.aestronglyMeasurable
            (hae.mono fun x hx ↦ (hM x hx).trans (le_max_left _ _))
        · have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
          have he2 : Real.exp (-t) ^ 2 ≤ 1 := by nlinarith [Real.exp_pos (-t)]
          simp only [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-t)),
            mul_pow]
          nlinarith [sq_nonneg ‖x‖]
      · refine ⟨fun p ↦ (1 + 2 * ‖p.1‖) * (2 * (‖p.1‖ + ‖p.2‖)), ?_, fun t ht x y ↦ ?_⟩
        · rw [show rhoConvexMultiD d 0 = rho0MultiD d from funext (rhoConvexMultiD_zero d)]
          have := isProbabilityMeasure_densityMeasure (rho0MultiD_nonneg d) (rho0MultiD_mass d)
          have hS : IsCompact (densityMeasure (rho0MultiD d)).support :=
            isCompact_support_densityMeasure (rho0MultiD_nonneg d)
              (rho0MultiD_contDiff d).continuous (rho0MultiD_hasCompactSupport d)
          have hc : Continuous (fun p : E × E ↦ (1 + 2 * ‖p.1‖) * (2 * (‖p.1‖ + ‖p.2‖))) :=
            (continuous_const.add (continuous_const.mul (continuous_norm.comp continuous_fst))).mul
              (continuous_const.mul ((continuous_norm.comp continuous_fst).add
                (continuous_norm.comp continuous_snd)))
          obtain ⟨M, hM⟩ := (hS.prod hS).exists_bound_of_continuousOn hc.continuousOn
          have hae : ∀ᵐ p ∂((densityMeasure (rho0MultiD d)).prod (densityMeasure (rho0MultiD d))),
              p.1 ∈ (densityMeasure (rho0MultiD d)).support ∧
                p.2 ∈ (densityMeasure (rho0MultiD d)).support := by
            rw [Measure.ae_prod_iff_ae_ae
              (Measure.isClosed_support.prod Measure.isClosed_support).measurableSet]
            have hs : ∀ᵐ x ∂densityMeasure (rho0MultiD d),
                x ∈ (densityMeasure (rho0MultiD d)).support := Measure.support_mem_ae
            filter_upwards [hs] with x hx
            filter_upwards [hs] with y hy
            exact ⟨hx, hy⟩
          exact (integrable_const (max M 0)).mono' hc.aestronglyMeasurable
            (hae.mono fun p hp ↦ (hM p hp).trans (le_max_left _ _))
        · have he_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
          have he_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
          have h1 : ‖Real.exp (-t) • x‖ ≤ ‖x‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos he_pos]; nlinarith [norm_nonneg x]
          have h2 : ‖-(Real.exp (-t) • x) - -(Real.exp (-t) • y)‖ ≤ ‖x‖ + ‖y‖ := by
            calc ‖-(Real.exp (-t) • x) - -(Real.exp (-t) • y)‖
                = ‖Real.exp (-t) • (y - x)‖ := by rw [smul_sub]; congr 1; abel
              _ = Real.exp (-t) * ‖y - x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos he_pos]
              _ ≤ 1 * ‖y - x‖ := mul_le_mul_of_nonneg_right he_le (norm_nonneg _)
              _ = ‖y - x‖ := one_mul _
              _ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
              _ = ‖x‖ + ‖y‖ := add_comm _ _
          have h3 : 1 + ‖Real.exp (-t) • x‖ + ‖-(Real.exp (-t) • x)‖ ≤ 1 + 2 * ‖x‖ := by
            rw [norm_neg]; linarith
          exact mul_le_mul h3 (by linarith) (by positivity) (by positivity)
  · rw [show rhoConvexMultiD d 0 = rho0MultiD d from funext (rhoConvexMultiD_zero d)]
    exact rho0MultiD_hasCompactSupport d
  · intro r hr
    have h1 : (1 : ℝ) ≤ r ^ (-(1 : ℝ)) := by
      simpa using Real.rpow_le_rpow_of_nonpos hr.1 hr.2 (by norm_num : -(1 : ℝ) ≤ 0)
    linarith
  · rw [show rhoConvexMultiD d 0 = rho0MultiD d from funext (rhoConvexMultiD_zero d)]
    set i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
    set e₀ : E := EuclideanSpace.single i₀ (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 i₀
    set p : E := (1 / 2 : ℝ) • e₀
    have hp_norm : ‖p‖ = 1 / 2 := by
      rw [norm_smul, he₀_norm, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num
    have h0_pos : 0 < rho0MultiD d 0 := by
      have hb : bumpMultiD d 0 = 1 :=
        (bumpMultiD d).one_of_mem_closedBall (by simp [bumpMultiD, Metric.mem_closedBall])
      exact mul_pos (inv_pos.mpr (integral_symBumpMultiD_pos d))
        (by dsimp [symBumpMultiD]; rw [neg_zero, hb]; norm_num)
    have hp_pos : 0 < rho0MultiD d p := by
      have hmem : p ∈ Metric.closedBall (0 : E) (bumpMultiD d).rIn := by
        rw [Metric.mem_closedBall, dist_zero_right, hp_norm]; change (1 / 2 : ℝ) ≤ 1; norm_num
      have hb : bumpMultiD d p = 1 := (bumpMultiD d).one_of_mem_closedBall hmem
      exact mul_pos (inv_pos.mpr (integral_symBumpMultiD_pos d))
        (by dsimp [symBumpMultiD]; linarith [(bumpMultiD d).nonneg (x := -p)])
    have hsupp := densityMeasure_support_eq_closure (rho0MultiD_nonneg d)
      (rho0MultiD_contDiff d).continuous
    have h0_mem : (0 : E) ∈ (densityMeasure (rho0MultiD d)).support := by
      rw [hsupp]; exact subset_closure h0_pos
    have hp_mem : p ∈ (densityMeasure (rho0MultiD d)).support := by
      rw [hsupp]; exact subset_closure hp_pos
    have hbdd : Bornology.IsBounded (densityMeasure (rho0MultiD d)).support :=
      (isCompact_support_densityMeasure (rho0MultiD_nonneg d)
        (rho0MultiD_contDiff d).continuous (rho0MultiD_hasCompactSupport d)).isBounded
    calc (0 : ℝ) < 1 / 2 := by norm_num
      _ = dist p 0 := by rw [dist_zero_right, hp_norm]
      _ ≤ Metric.diam (densityMeasure (rho0MultiD d)).support :=
          Metric.dist_le_diam_of_mem hbdd hp_mem h0_mem

/-! ### Section 5: Genuinely singular weight and `lem_ODI_2` witness -/

/-- Non-vacuity witness for the singular communication-weight hypotheses (`thm_1_1_ii`,
`thm_1_2_ii`, `thm_1_3_ii`) and the 2D weakly singular ODI system (`lem_ODI_2`):
(a) the genuinely singular weight `φ(r) = r^{-1/2}` satisfies `IsCommWeight1D` and two-sided
    local singular bounds with `α = 1/2, A = B = R = 1`;
(b) the positive `C¹` pair `X(t) = (1 + t)^{-2}`, `Y(t) = 2 (1 + t)^{-1}` jointly satisfies every
    hypothesis of Lemma 4.2 (`lem_ODI_2`) with `α = 1/2, λ = 1, Λ = 4, c₁ = 5, c₂ = 2`. -/
theorem nonvacuity_singular_1d_odi_and_weight :
    (∃ (φ : ℝ → ℝ) (α R A B : ℝ),
      IsCommWeight1D φ ∧
      (∀ r > 0, 0 < φ r) ∧
      0 < α ∧ α < 1 ∧ α < 2 ∧ 0 < R ∧ 0 < A ∧ A ≤ B ∧
      ∀ r ∈ Set.Ioc 0 R, A * r ^ (-α) ≤ φ r ∧ φ r ≤ B * r ^ (-α)) ∧
    (∃ (α lam Lam c₁ c₂ : ℝ) (X Y X' Y' : ℝ → ℝ),
      0 < α ∧ α < 1 ∧ 0 < lam ∧ lam ≤ Lam ∧ 0 < c₂ ∧ c₂ ≤ c₁ ∧
      (∀ t ≥ 0, 0 < X t) ∧
      (∀ t ≥ 0, HasDerivAt X (X' t) t) ∧
      (∀ t ≥ 0, HasDerivAt Y (Y' t) t) ∧
      (∀ t ≥ 0, Y t - c₁ * X t ^ (1 - α) ≤ X' t) ∧
      (∀ t ≥ 0, X' t ≤ Y t - c₂ * X t ^ (1 - α)) ∧
      (∀ t ≥ 0, -Lam * X t ≤ Y' t) ∧
      (∀ t ≥ 0, Y' t ≤ -lam * X t)) := by
  constructor
  · refine ⟨fun r ↦ r ^ (-(1 / 2 : ℝ)), 1 / 2, 1, 1, 1, ?_, fun r hr ↦ Real.rpow_pos_of_pos hr _,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl,
      fun r _ ↦ by simp⟩
    rw [isCommWeight1D_iff, isCommWeight_iff]
    exact ⟨⟨fun r hr ↦ Real.rpow_nonneg hr _, fun r₁ hr₁ r₂ _ hle ↦
      Real.rpow_le_rpow_of_nonpos hr₁ hle (by norm_num)⟩,
      fun R _ ↦ intervalIntegral.intervalIntegrable_rpow' (by norm_num)⟩
  · refine ⟨1 / 2, 1, 4, 5, 2,
      fun t ↦ ((1 + t) ^ 2)⁻¹, fun t ↦ 2 * (1 + t)⁻¹,
      fun t ↦ -2 * ((1 + t) ^ 3)⁻¹, fun t ↦ -2 * ((1 + t) ^ 2)⁻¹,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      fun t ht ↦ inv_pos.mpr (pow_pos (by linarith : (0 : ℝ) < 1 + t) 2),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      have hne : 1 + t ≠ 0 := by linarith
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 2) (2 * (1 + t)) t := by
        have h := ((hasDerivAt_id t).const_add (1 : ℝ)).pow 2
        change HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 2) _ t at h
        convert h using 1; simp
      have h2 := h1.inv (pow_ne_zero 2 hne)
      change HasDerivAt (fun s : ℝ ↦ ((1 + s) ^ 2)⁻¹) _ t at h2
      convert h2 using 1; field_simp [hne]
    · intro t ht
      have hne : 1 + t ≠ 0 := by linarith
      have h1 := (((hasDerivAt_id t).const_add (1 : ℝ)).inv hne).const_mul (2 : ℝ)
      change HasDerivAt (fun s : ℝ ↦ 2 * (1 + s)⁻¹) _ t at h1
      convert h1 using 1; dsimp only [id_eq]; field_simp [hne]
    · intro t ht
      have hpos : 0 < 1 + t := by linarith
      have hpow : (((1 + t) ^ 2)⁻¹ : ℝ) ^ (1 - (1 / 2 : ℝ)) = (1 + t)⁻¹ := by
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, Real.inv_rpow (by positivity),
          ← Real.rpow_natCast (1 + t) 2, ← Real.rpow_mul hpos.le]; norm_num
      rw [hpow]
      have hdiv : ((1 + t) ^ 3)⁻¹ ≤ (1 + t)⁻¹ := by
        rw [inv_le_inv₀ (by positivity) hpos]; nlinarith
      have hinv_pos : 0 < (1 + t)⁻¹ := inv_pos.mpr hpos
      linarith
    · intro t ht
      have hpos : 0 < 1 + t := by linarith
      have hpow : (((1 + t) ^ 2)⁻¹ : ℝ) ^ (1 - (1 / 2 : ℝ)) = (1 + t)⁻¹ := by
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, Real.inv_rpow (by positivity),
          ← Real.rpow_natCast (1 + t) 2, ← Real.rpow_mul hpos.le]; norm_num
      rw [hpow]
      have hinv_pos : 0 < ((1 + t) ^ 3)⁻¹ := inv_pos.mpr (by positivity)
      linarith
    · intro t ht
      have hinv_pos : 0 < ((1 + t) ^ 2)⁻¹ := inv_pos.mpr (by positivity)
      linarith
    · intro t ht
      have hinv_pos : 0 < ((1 + t) ^ 2)⁻¹ := inv_pos.mpr (by positivity)
      linarith

end Papers.arxiv_2510_14123

end
