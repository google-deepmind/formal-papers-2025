module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Jiang, "The Axial Electric Potential
   and Length of a Torus Knot", arXiv:2503.01104, https://arxiv.org/abs/2503.01104v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Papers.arxiv_2503_01104.TorusKnotAndFields
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import TauCeti.Analysis.Contour.Winding.Number.Basic

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Contour.Winding.StarConvex

/-!
# Complex Branch Cuts and Quartic Branch Points of the Torus-Knot Length Integral

This module formalizes Section 3 and Sections 5.1--5.2 of Henry Jiang, *"The Axial Electric
Potential and Length of a Torus Knot"* (`arXiv:2503.01104v1`) under standard Lean axioms.

## Main declarations

* `nonnegRealRay`, `upperArg`, `sqrtUpper`: the branch of the complex square root with argument
  in `[0, π)` on the plane slit along `[0, ∞)`, satisfying `sqrtUpper z = I * Complex.sqrt (-z)`
  off `nonnegRealRay` and holomorphicity (`differentiableOn_sqrtUpper`) away from the cut.
* `HasCircleBranchPoint`, `HasSqrtBranchPointAt`, `HasSqrtBranchPointAtInfty`: single-valued
  circle-avoidance definitions of finite and infinite branch points, with proofs of
  `sqrt_branchPoint_zero`, `sqrt_branchPoint_infty`, and `not_sqrt_branchPoint_of_ne_zero`.
* `IsCompleteBranchCutSet`, `IsCompleteBranchCutSetWithInfty`: winding-number characterization of
  complete branch-cut sets for closed piecewise-$C^1$ loops, verified for `[0, ∞)` via
  star-convexity of `nonnegRealRayᶜ` at `-1`.
* `lengthQuartic`, `lengthBranchRadicand`, `lengthRootU`, `lengthRootV`, `branchM`, `branchN`,
  `branchInnerRoot`, `branchOuterRoot`: exact algebraic factorization `lengthQuartic_factor` and
  uniform bounds (`branchM_neg`, `neg_three_tenths_lt_branchM`, `branchN_pos`, `branchN_lt`,
  `norm_branchInnerRoot_lt_one`, `one_lt_norm_branchOuterRoot`) for all `k > 0`.
* `branchDiscriminant_typo_counterexample`, `branchRoot_no_swap_at_two`,
  `branchBraceTypo_counterexample`, `lengthQuartic_independent_pm_counterexample`: witnesses
  under standard Lean axioms for the algebraic and branch-selection errors in Section 5.2.

## Source correspondence

Corresponds to `Axial_Electric_Potential_And_Length.tex`
(Section 3, Figure 4, Section 5.1, Section 5.2, and Figure 8).

## Formalization Notes

* Section 5.2 writes `\pm \sqrt{-k^2 - 4ki + 3} \pm ik - 2` with independent signs
  (`lengthQuartic_independent_pm_counterexample`), `(k^2 + 3)^2 + (4k)^2`
  (`branchDiscriminant_typo_counterexample`), and misplaced braces and a spurious coordinate swap
  when `k > √3` (`branchBraceTypo_counterexample`, `branchRoot_no_swap_at_two`).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_01104

open Filter MeasureTheory Real Set Function Topology

/-! ### Section 3: Complex Square Root on the `[0, ∞)`-Slit Plane -/

/-- The nonnegative real ray `[0, ∞)` embedded in `ℂ`. -/
def nonnegRealRay : Set ℂ := {z : ℂ | ∃ r : ℝ, 0 ≤ r ∧ z = r}

theorem nonnegRealRay_def : nonnegRealRay = {z : ℂ | ∃ r : ℝ, 0 ≤ r ∧ z = r} := (rfl)

@[simp]
theorem mem_nonnegRealRay_iff {z : ℂ} : z ∈ nonnegRealRay ↔ 0 ≤ z.re ∧ z.im = 0 := by
  constructor
  · rintro ⟨r, hr, rfl⟩; exact ⟨hr, Complex.ofReal_im r⟩
  · rintro ⟨hre, him⟩; exact ⟨z.re, hre, Complex.ext rfl him⟩

theorem zero_mem_nonnegRealRay : (0 : ℂ) ∈ nonnegRealRay :=
  mem_nonnegRealRay_iff.mpr ⟨le_rfl, rfl⟩

theorem ofReal_mem_nonnegRealRay {r : ℝ} (hr : 0 ≤ r) : (r : ℂ) ∈ nonnegRealRay :=
  ⟨r, hr, rfl⟩

theorem neg_mem_slitPlane_iff_notMem_nonnegRealRay {z : ℂ} :
    -z ∈ Complex.slitPlane ↔ z ∉ nonnegRealRay := by
  rw [Complex.mem_slitPlane_iff, mem_nonnegRealRay_iff]
  simp only [Complex.neg_re, Complex.neg_im, neg_pos, neg_ne_zero]
  constructor
  · rintro (hre | him) ⟨h0, him0⟩ <;> [linarith; exact him him0]
  · intro hz
    by_cases him : z.im = 0
    · exact Or.inl (lt_of_not_ge fun h0 ↦ hz ⟨h0, him⟩)
    · exact Or.inr him

/-- The branch of the complex argument taking values in `[0, 2π)`. -/
def upperArg (z : ℂ) : ℝ := if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi

theorem upperArg_def (z : ℂ) :
    upperArg z = if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi := (rfl)

@[simp]
theorem upperArg_zero : upperArg 0 = 0 := by simp [upperArg, Complex.arg_zero]

theorem upperArg_nonneg (z : ℂ) : 0 ≤ upperArg z := by
  rw [upperArg_def]; split_ifs with h <;> linarith [Complex.neg_pi_lt_arg z]

theorem upperArg_lt_two_pi (z : ℂ) : upperArg z < 2 * Real.pi := by
  rw [upperArg_def]; split_ifs with h <;> linarith [Complex.arg_le_pi z, Real.pi_pos]

theorem norm_mul_exp_upperArg_mul_I (z : ℂ) :
    (‖z‖ : ℂ) * Complex.exp ((upperArg z : ℂ) * Complex.I) = z := by
  rw [upperArg_def]
  split_ifs with h
  · exact Complex.norm_mul_exp_arg_mul_I z
  · have hexp : Complex.exp (((z.arg + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((z.arg : ℂ) * Complex.I) := by
      push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]; exact Complex.norm_mul_exp_arg_mul_I z

/-- The square root of a complex number with argument in `[0, π)` (Definition 3.1). -/
def sqrtUpper (z : ℂ) : ℂ :=
  if z = 0 then 0
  else (Real.sqrt ‖z‖ : ℂ) * Complex.exp (((upperArg z / 2 : ℝ) : ℂ) * Complex.I)

theorem sqrtUpper_def (z : ℂ) :
    sqrtUpper z = if z = 0 then 0
      else (Real.sqrt ‖z‖ : ℂ) * Complex.exp (((upperArg z / 2 : ℝ) : ℂ) * Complex.I) := (rfl)

@[simp]
theorem sqrtUpper_zero : sqrtUpper 0 = 0 := by rw [sqrtUpper_def]; simp

@[simp]
theorem sqrtUpper_sq (z : ℂ) : sqrtUpper z ^ 2 = z := by
  rw [sqrtUpper_def]
  split_ifs with hz
  · simp [hz]
  · rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg z), ← Complex.exp_nat_mul]
    rw [show ((2 : ℕ) : ℂ) * (((upperArg z / 2 : ℝ) : ℂ) * Complex.I) =
        (upperArg z : ℂ) * Complex.I by push_cast; ring]
    exact norm_mul_exp_upperArg_mul_I z

theorem sqrtUpper_im_nonneg (z : ℂ) : 0 ≤ (sqrtUpper z).im := by
  rw [sqrtUpper_def]; split_ifs with hz
  · simp
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [upperArg_nonneg z]) (by linarith [upperArg_lt_two_pi z]))

theorem sqrtUpper_re_nonneg_of_im_eq_zero {z : ℂ} (him : (sqrtUpper z).im = 0) :
    0 ≤ (sqrtUpper z).re := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [sqrtUpper_def, ite_eq_right_iff.mpr fun h ↦ (hz h).elim] at him ⊢
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_im, zero_mul, add_zero] at him
    have hpos : 0 < Real.sqrt ‖z‖ := Real.sqrt_pos.mpr (norm_pos_iff.mpr hz)
    have hsin : Real.sin (upperArg z / 2) = 0 := (mul_eq_zero.mp him).resolve_left hpos.ne'
    have hhalf : upperArg z / 2 = 0 := by
      by_contra hne
      have hgt : 0 < upperArg z / 2 :=
        lt_of_le_of_ne (by linarith [upperArg_nonneg z]) (Ne.symm hne)
      exact (Real.sin_pos_of_pos_of_lt_pi hgt (by linarith [upperArg_lt_two_pi z])).ne' hsin
    rw [hhalf]; simp [Real.sqrt_nonneg]

/-- Uniqueness of `sqrtUpper`: any `w` with `w ^ 2 = z`, `0 ≤ w.im`, and `0 ≤ w.re` when
`w.im = 0` equals `sqrtUpper z`. -/
theorem sqrtUpper_eq_of_sq {z w : ℂ} (hsq : w ^ 2 = z) (him : 0 ≤ w.im)
    (hre : w.im = 0 → 0 ≤ w.re) : w = sqrtUpper z := by
  set s := sqrtUpper z
  have hprod : (w - s) * (w + s) = 0 := by linear_combination hsq - sqrtUpper_sq z
  rcases mul_eq_zero.mp hprod with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · have hw : w = -s := eq_neg_of_add_eq_zero_left hadd
    have hs_im : 0 ≤ s.im := sqrtUpper_im_nonneg z
    have him0 : s.im = 0 := by
      have : -s.im = w.im := by rw [hw]; simp
      linarith
    have hs_re : 0 ≤ s.re := sqrtUpper_re_nonneg_of_im_eq_zero him0
    have hw_re : 0 ≤ -s.re := by simpa [hw, him0] using hre
    have hs0 : s = 0 := Complex.ext (by simp only [Complex.zero_re]; linarith)
      (by simp only [Complex.zero_im]; exact him0)
    rw [hw, hs0, neg_zero]

theorem sqrtUpper_eq_I_mul_sqrt_neg {z : ℂ}
    (hz : z ∉ {t : ℂ | ∃ r : ℝ, 0 ≤ r ∧ t = r}) :
    sqrtUpper z = Complex.I * Complex.sqrt (-z) := by
  have hslit : -z ∈ Complex.slitPlane := neg_mem_slitPlane_iff_notMem_nonnegRealRay.mpr hz
  have hre_pos : 0 < (Complex.sqrt (-z)).re := (Complex.sqrt_re_pos_iff (-z)).mpr hslit
  symm
  refine sqrtUpper_eq_of_sq ?_ (by simp [hre_pos.le]) fun him ↦ ?_
  · rw [mul_pow, Complex.I_sq, Complex.sq_sqrt]; ring
  · exfalso; have him' : (Complex.sqrt (-z)).re = 0 := by simpa using him
    linarith

theorem differentiableOn_sqrtUpper : DifferentiableOn ℂ sqrtUpper nonnegRealRayᶜ := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.I * Complex.sqrt (-z)) nonnegRealRayᶜ :=
    (Complex.differentiableOn_sqrt.comp differentiable_neg.differentiableOn fun z hz ↦
      neg_mem_slitPlane_iff_notMem_nonnegRealRay.mpr hz).const_mul Complex.I
  exact hdiff.congr fun z hz ↦ sqrtUpper_eq_I_mul_sqrt_neg hz

theorem continuousOn_sqrtUpper : ContinuousOn sqrtUpper nonnegRealRayᶜ :=
  differentiableOn_sqrtUpper.continuousOn

theorem sqrtUpper_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) : sqrtUpper x = Real.sqrt x := by
  symm
  exact sqrtUpper_eq_of_sq (by rw [← Complex.ofReal_pow, Real.sq_sqrt hx]) (by simp)
    fun _ ↦ by simp [Real.sqrt_nonneg x]

theorem sqrtUpper_ofReal_nonpos {x : ℝ} (hx : x ≤ 0) :
    sqrtUpper x = Real.sqrt (-x) * Complex.I := by
  symm
  refine sqrtUpper_eq_of_sq ?_ (by simp [Real.sqrt_nonneg (-x)]) fun _ ↦ by simp
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (neg_nonneg.mpr hx)]
  push_cast; ring

/-! ### Branch Points and Complete Branch-Cut Sets -/

/-- `z₀` is a circle branch point for a relation `R : ℂ → ℂ → Prop` if no sufficiently small
circle around `z₀` carries a continuous closed selection `s` on `[0, 2π]` satisfying
`R (circleMap z₀ r t) (s t)` (generalizing Definition 3.2). -/
def HasCircleBranchPoint (R : ℂ → ℂ → Prop) (z₀ : ℂ) : Prop :=
  ∃ δ > 0, ∀ r ∈ Set.Ioo 0 δ, ¬ ∃ s : ℝ → ℂ,
    ContinuousOn s (Set.Icc 0 (2 * Real.pi)) ∧ s 0 = s (2 * Real.pi) ∧
      ∀ t ∈ Set.Icc 0 (2 * Real.pi), R (circleMap z₀ r t) (s t)

theorem hasCircleBranchPoint_def (R : ℂ → ℂ → Prop) (z₀ : ℂ) :
    HasCircleBranchPoint R z₀ =
      (∃ δ > 0, ∀ r ∈ Set.Ioo 0 δ, ¬ ∃ s : ℝ → ℂ,
        ContinuousOn s (Set.Icc 0 (2 * Real.pi)) ∧ s 0 = s (2 * Real.pi) ∧
          ∀ t ∈ Set.Icc 0 (2 * Real.pi), R (circleMap z₀ r t) (s t)) := (rfl)

/-- `F` has a square-root branch point at `z₀` if no sufficiently small circle around `z₀` admits
a continuous closed branch of `√(F z)` (Definition 3.2). -/
def HasSqrtBranchPointAt (F : ℂ → ℂ) (z₀ : ℂ) : Prop :=
  HasCircleBranchPoint (fun z w ↦ w ^ 2 = F z) z₀

theorem hasSqrtBranchPointAt_iff (F : ℂ → ℂ) (z₀ : ℂ) :
    HasSqrtBranchPointAt F z₀ ↔
      ∃ δ > 0, ∀ r ∈ Set.Ioo 0 δ, ¬ ∃ s : ℝ → ℂ,
        ContinuousOn s (Set.Icc 0 (2 * Real.pi)) ∧ s 0 = s (2 * Real.pi) ∧
          ∀ t ∈ Set.Icc 0 (2 * Real.pi), s t ^ 2 = F (circleMap z₀ r t) := Iff.rfl

/-- `F` has a square-root branch point at `∞` if `z ↦ F z⁻¹` has a square-root branch point
at `0` (Definition 3.3). -/
def HasSqrtBranchPointAtInfty (F : ℂ → ℂ) : Prop :=
  HasSqrtBranchPointAt (fun z ↦ F z⁻¹) 0

theorem hasSqrtBranchPointAtInfty_iff (F : ℂ → ℂ) :
    HasSqrtBranchPointAtInfty F ↔ HasSqrtBranchPointAt (fun z ↦ F z⁻¹) 0 := Iff.rfl

private lemma no_closed_sqrt_circle {R : ℝ} (hR : 0 < R) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ¬ ∃ s : ℝ → ℂ, ContinuousOn s (Set.Icc 0 (2 * Real.pi)) ∧ s 0 = s (2 * Real.pi) ∧
      ∀ t ∈ Set.Icc 0 (2 * Real.pi),
        s t ^ 2 = (R : ℂ) * Complex.exp (((σ * t : ℝ) : ℂ) * Complex.I) := by
  rintro ⟨s, hs_cont, hs_closed, hsq⟩
  let d : ℝ → ℂ := fun t ↦
    (Real.sqrt R : ℂ) * Complex.exp (((σ * t / 2 : ℝ) : ℂ) * Complex.I)
  have hd_cont : Continuous d := by fun_prop
  have hd_ne : ∀ t : ℝ, d t ≠ 0 := fun t ↦
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hR).ne') (Complex.exp_ne_zero _)
  let u : ℝ → ℂ := fun t ↦ s t / d t
  have hu_sq : ∀ t ∈ Set.Icc 0 (2 * Real.pi), u t ^ 2 = 1 := fun t ht ↦ by
    have hd_sq : d t ^ 2 = (R : ℂ) * Complex.exp (((σ * t : ℝ) : ℂ) * Complex.I) := by
      dsimp [d]; rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hR.le, ← Complex.exp_nat_mul]
      congr 2; push_cast; ring
    rw [div_pow, hsq t ht, hd_sq, div_self]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _)
  have hu_pm : ∀ t ∈ Set.Icc 0 (2 * Real.pi), u t = 1 ∨ u t = -1 := fun t ht ↦ by
    have hp : (u t - 1) * (u t + 1) = 0 := by linear_combination hu_sq t ht
    rcases mul_eq_zero.mp hp with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have hd2pi : d (2 * Real.pi) = -(Real.sqrt R : ℂ) := by
    dsimp [d]
    have hexp : Complex.exp (((σ * (2 * Real.pi) / 2 : ℝ) : ℂ) * Complex.I) = -1 := by
      rcases hσ with rfl | rfl
      · simp [Complex.exp_pi_mul_I]
      · have harg : ((((-1 : ℝ) * (2 * Real.pi) / 2 : ℝ) : ℂ) * Complex.I) =
            -((Real.pi : ℂ) * Complex.I) := by push_cast; ring
        rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [hexp, mul_neg_one]
  have hu2pi : u (2 * Real.pi) = -u 0 := by
    dsimp [u]; rw [hs_closed, show d 0 = (Real.sqrt R : ℂ) by simp [d], hd2pi, div_neg]
  have hre_cont : ContinuousOn (fun t ↦ (u t).re) (Set.Icc 0 (2 * Real.pi)) :=
    Complex.continuous_re.comp_continuousOn (hs_cont.div hd_cont.continuousOn fun t _ ↦ hd_ne t)
  have hzero : ∃ t ∈ Set.Icc 0 (2 * Real.pi), (u t).re = 0 := by
    rcases hu_pm 0 ⟨le_rfl, Real.two_pi_pos.le⟩ with h0 | h0
    · exact intermediate_value_Icc' Real.two_pi_pos.le hre_cont
        ⟨by simp [hu2pi, h0], by simp [h0]⟩
    · exact intermediate_value_Icc Real.two_pi_pos.le hre_cont
        ⟨by simp [h0], by simp [hu2pi, h0]⟩
  rcases hzero with ⟨t, ht, htre⟩
  rcases hu_pm t ht with h1 | h1 <;> simp [h1] at htre

theorem sqrt_branchPoint_zero : HasSqrtBranchPointAt id 0 := by
  refine ⟨1, zero_lt_one, fun r hr ↦ ?_⟩
  simpa [circleMap_zero] using no_closed_sqrt_circle hr.1 (Or.inl rfl)

theorem sqrt_branchPoint_infty : HasSqrtBranchPointAtInfty id := by
  refine ⟨1, zero_lt_one, fun r hr ↦ ?_⟩
  have hinv : ∀ t : ℝ, (circleMap 0 r t)⁻¹ =
      (r⁻¹ : ℂ) * Complex.exp ((((-1 : ℝ) * t : ℝ) : ℂ) * Complex.I) := fun t ↦ by
    rw [circleMap_zero, mul_inv_rev, ← Complex.exp_neg, ← Complex.ofReal_inv, mul_comm]
    congr 2; push_cast; ring
  simpa [hinv] using no_closed_sqrt_circle (inv_pos.mpr hr.1) (Or.inr rfl)

theorem not_sqrt_branchPoint_of_ne_zero {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    ¬ HasSqrtBranchPointAt id z₀ := by
  rintro ⟨δ, hδ, hno⟩
  set r := min (δ / 2) (‖z₀‖ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ) (half_pos (norm_pos_iff.mpr hz₀))
  have hr_lt : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hr_norm : r < ‖z₀‖ := (min_le_right _ _).trans_lt (half_lt_self (norm_pos_iff.mpr hz₀))
  let s : ℝ → ℂ := fun t ↦ Complex.sqrt (circleMap z₀ r t / z₀) * sqrtUpper z₀
  refine hno r ⟨hr_pos, hr_lt⟩ ⟨s, ?_, ?_, ?_⟩
  · have hmap : ∀ t : ℝ, circleMap z₀ r t / z₀ ∈ Complex.slitPlane := fun t ↦ by
      have hdiv : circleMap z₀ r t / z₀ = 1 + circleMap 0 r t / z₀ := by
        rw [← circleMap_sub_center z₀ r t]; field_simp [hz₀]; ring
      have hnorm : ‖circleMap 0 r t / z₀‖ < 1 := by
        rw [norm_div, norm_circleMap_zero, abs_of_pos hr_pos]
        exact (div_lt_one (norm_pos_iff.mpr hz₀)).mpr hr_norm
      rw [hdiv]; exact Complex.mem_slitPlane_of_norm_lt_one hnorm
    have hq_cont : Continuous fun t : ℝ ↦ circleMap z₀ r t / z₀ :=
      (continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)))).div_const z₀
    exact (Complex.continuousOn_sqrt.comp hq_cont.continuousOn fun t _ ↦ hmap t).mul
      continuousOn_const
  · have hper : circleMap z₀ r (2 * Real.pi) = circleMap z₀ r 0 := by
      simpa using periodic_circleMap z₀ r 0
    simp [s, hper]
  · intro t _; rw [mul_pow, Complex.sq_sqrt, sqrtUpper_sq, div_mul_cancel₀ _ hz₀]; rfl

/-- A set `cuts ⊆ ℂ` is a complete branch-cut set for a finite branch-point set `B : Finset ℂ`
(Definition 3.4) if `B ⊆ cuts`, every point of `cuts` lies in the connected component within
`cuts` of some branch point in `B`, and every closed piecewise-$C^1$ loop avoiding `cuts` has
equal winding number around all points of `B` (encloses either all or none of `B`). -/
def IsCompleteBranchCutSet (B : Finset ℂ) (cuts : Set ℂ) : Prop :=
  (↑B : Set ℂ) ⊆ cuts ∧
    (∀ c ∈ cuts, ∃ z ∈ B, c ∈ connectedComponentIn cuts z) ∧
    ∀ (γ : ℝ → ℂ) (a b : ℝ),
      TauCeti.IsPiecewiseC1On γ a b → γ a = γ b →
      (∀ t ∈ Set.uIcc a b, γ t ∉ cuts) →
      ∀ z₁ ∈ B, ∀ z₂ ∈ B,
        TauCeti.Contour.windingNumber γ a b z₁ = TauCeti.Contour.windingNumber γ a b z₂

theorem isCompleteBranchCutSet_iff (B : Finset ℂ) (cuts : Set ℂ) :
    IsCompleteBranchCutSet B cuts ↔
      (↑B : Set ℂ) ⊆ cuts ∧
        (∀ c ∈ cuts, ∃ z ∈ B, c ∈ connectedComponentIn cuts z) ∧
        ∀ (γ : ℝ → ℂ) (a b : ℝ),
          TauCeti.IsPiecewiseC1On γ a b → γ a = γ b →
          (∀ t ∈ Set.uIcc a b, γ t ∉ cuts) →
          ∀ z₁ ∈ B, ∀ z₂ ∈ B,
            TauCeti.Contour.windingNumber γ a b z₁ = TauCeti.Contour.windingNumber γ a b z₂ :=
  Iff.rfl

/-- A complete branch-cut set for finite branch points `B` together with `∞`: every closed
piecewise-$C^1$ loop avoiding `cuts` has winding number `0` around every point of `B` (enclosing
neither `B` nor `∞`). -/
def IsCompleteBranchCutSetWithInfty (B : Finset ℂ) (cuts : Set ℂ) : Prop :=
  IsCompleteBranchCutSet B cuts ∧
    ∀ (γ : ℝ → ℂ) (a b : ℝ),
      TauCeti.IsPiecewiseC1On γ a b → γ a = γ b →
      (∀ t ∈ Set.uIcc a b, γ t ∉ cuts) →
      ∀ z ∈ B, TauCeti.Contour.windingNumber γ a b z = 0

theorem isCompleteBranchCutSetWithInfty_iff (B : Finset ℂ) (cuts : Set ℂ) :
    IsCompleteBranchCutSetWithInfty B cuts ↔
      IsCompleteBranchCutSet B cuts ∧
        ∀ (γ : ℝ → ℂ) (a b : ℝ),
          TauCeti.IsPiecewiseC1On γ a b → γ a = γ b →
          (∀ t ∈ Set.uIcc a b, γ t ∉ cuts) →
          ∀ z ∈ B, TauCeti.Contour.windingNumber γ a b z = 0 :=
  Iff.rfl

theorem starConvex_neg_one_compl_nonnegRealRay : StarConvex ℝ (-1 : ℂ) nonnegRealRayᶜ := by
  intro z hz a b ha hb hab
  rw [Set.mem_compl_iff, mem_nonnegRealRay_iff]
  rintro ⟨hre, him⟩
  have hre' : 0 ≤ -a + b * z.re := by simpa [Complex.real_smul] using hre
  have him' : b * z.im = 0 := by simpa [Complex.real_smul] using him
  have hb_pos : 0 < b := by
    by_contra hb0
    have hbe0 : b = 0 := le_antisymm (not_lt.mp hb0) hb
    have ha1 : a = 1 := by linarith
    rw [hbe0, ha1, zero_mul, add_zero] at hre'; linarith
  have hzim : z.im = 0 := (mul_eq_zero.mp him').resolve_left hb_pos.ne'
  have hzre : 0 ≤ z.re := nonneg_of_mul_nonneg_right (by linarith) hb_pos
  exact hz (mem_nonnegRealRay_iff.mpr ⟨hzre, hzim⟩)

theorem isNullHomologous_compl_nonnegRealRay {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (havoid : ∀ t ∈ Set.uIcc a b, γ t ∉ nonnegRealRay) :
    TauCeti.Contour.IsNullHomologous γ a b nonnegRealRayᶜ :=
  TauCeti.Contour.isNullHomologous_of_starConvex
    starConvex_neg_one_compl_nonnegRealRay hγ hclosed fun t ht ↦ havoid t ht

theorem windingNumber_eq_zero_of_avoid_nonnegRealRay {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (havoid : ∀ t ∈ Set.uIcc a b, γ t ∉ nonnegRealRay) {w : ℂ} (hw : w ∈ nonnegRealRay) :
    TauCeti.Contour.windingNumber γ a b w = 0 :=
  (TauCeti.Contour.isNullHomologous_iff.mp
    (isNullHomologous_compl_nonnegRealRay hγ hclosed havoid)) w (not_not.mpr hw)

theorem isCompleteBranchCutSet_nonnegRealRay :
    IsCompleteBranchCutSet ({0} : Finset ℂ) nonnegRealRay := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz; rw [Finset.mem_coe, Finset.mem_singleton] at hz; rw [hz]
    exact zero_mem_nonnegRealRay
  · intro c hc
    have hconv : Convex ℝ nonnegRealRay := by
      rintro x ⟨r, hr, rfl⟩ y ⟨s, hs, rfl⟩ a b ha hb _
      exact ⟨a * r + b * s, add_nonneg (mul_nonneg ha hr) (mul_nonneg hb hs),
        by simp [Complex.real_smul]⟩
    exact ⟨0, Finset.mem_singleton_self 0,
      (hconv.isPreconnected.subset_connectedComponentIn zero_mem_nonnegRealRay subset_rfl) hc⟩
  · intro γ a b hγ hclosed havoid z₁ hz₁ z₂ hz₂
    rw [Finset.mem_singleton] at hz₁ hz₂; rw [hz₁, hz₂]

theorem isCompleteBranchCutSetWithInfty_nonnegRealRay :
    IsCompleteBranchCutSetWithInfty ({0} : Finset ℂ) nonnegRealRay := by
  refine ⟨isCompleteBranchCutSet_nonnegRealRay, fun γ a b hγ hclosed havoid z hz ↦ ?_⟩
  rw [Finset.mem_singleton] at hz; rw [hz]
  exact windingNumber_eq_zero_of_avoid_nonnegRealRay hγ hclosed havoid zero_mem_nonnegRealRay

/-! ### Sections 5.1--5.2: Length Quartic, Explicit Branch Points, Bounds, and Errata -/

/-- The quartic polynomial `4 k^2 w^2 + (w^2 + 4w + 1)^2` arising in the complexified
torus-knot length integral (`k = q / p`). -/
def lengthQuartic (k w : ℂ) : ℂ := 4 * k ^ 2 * w ^ 2 + (w ^ 2 + 4 * w + 1) ^ 2

theorem lengthQuartic_def (k w : ℂ) :
    lengthQuartic k w = 4 * k ^ 2 * w ^ 2 + (w ^ 2 + 4 * w + 1) ^ 2 := (rfl)

theorem lengthQuartic_eq_mul_quadratics (k w : ℂ) :
    lengthQuartic k w =
      (w ^ 2 + (4 + 2 * Complex.I * k) * w + 1) *
        (w ^ 2 + (4 - 2 * Complex.I * k) * w + 1) := by
  rw [lengthQuartic_def]
  linear_combination 4 * k ^ 2 * w ^ 2 * Complex.I_sq

theorem lengthQuartic_exp_mul_I (k u : ℝ) :
    lengthQuartic k (Complex.exp ((u : ℂ) * Complex.I)) =
      4 * Complex.exp ((2 * u : ℝ) * Complex.I) * ((k ^ 2 + (2 + Real.cos u) ^ 2 : ℝ) : ℂ) := by
  set w := Complex.exp ((u : ℂ) * Complex.I)
  have hwinv : w + w⁻¹ = (2 * Real.cos u : ℝ) := by
    have hw_inv : w⁻¹ = Complex.exp (((-u : ℝ) : ℂ) * Complex.I) := by
      dsimp [w]; rw [← Complex.exp_neg]; congr 1; push_cast; ring
    rw [hw_inv]; dsimp [w]; apply Complex.ext
    · rw [Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
        Real.cos_neg, Complex.ofReal_re]; ring
    · rw [Complex.add_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im,
        Real.sin_neg, Complex.ofReal_im]; ring
  have hw2 : Complex.exp ((2 * u : ℝ) * Complex.I) = w ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hne : w ≠ 0 := Complex.exp_ne_zero _
  have hmid : w ^ 2 + 4 * w + 1 = 2 * w * ((2 + Real.cos u : ℝ) : ℂ) := by
    calc
      w ^ 2 + 4 * w + 1 = w * (w + w⁻¹ + 4) := by field_simp [hne]; ring
      _ = 2 * w * ((2 + Real.cos u : ℝ) : ℂ) := by rw [hwinv]; push_cast; ring
  rw [lengthQuartic_def, hmid, hw2]; push_cast; ring

theorem torusKnotLength_eq_scaled_Icc_pi {p : ℝ} (hp : 0 < p) {q : ℤ} (hq : q ≠ 0) :
    torusKnotLength p q =
      p * ∫ u in -Real.pi..Real.pi, Real.sqrt (((q : ℝ) / p) ^ 2 + (2 + Real.cos u) ^ 2) := by
  rw [torusKnotLength_eq_reduced_Icc_pi p hq, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hsq : ((q : ℝ) ^ 2 + p ^ 2 * (2 + Real.cos u) ^ 2) =
      p ^ 2 * (((q : ℝ) / p) ^ 2 + (2 + Real.cos u) ^ 2) := by field_simp [hp.ne']
  rw [hsq, Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp.le]

/-- The radicand `(k ^ 2 + 1) * (k ^ 2 + 9)` appearing in the explicit branch-point
coordinates. -/
def lengthBranchRadicand (k : ℝ) : ℝ := (k ^ 2 + 1) * (k ^ 2 + 9)

theorem lengthBranchRadicand_def (k : ℝ) :
    lengthBranchRadicand k = (k ^ 2 + 1) * (k ^ 2 + 9) := (rfl)

theorem lengthBranchRadicand_eq_sum_sq (k : ℝ) :
    (k ^ 2 - 3) ^ 2 + (4 * k) ^ 2 = lengthBranchRadicand k := by
  rw [lengthBranchRadicand_def]; ring

theorem lengthBranchRadicand_pos (k : ℝ) : 0 < lengthBranchRadicand k := by
  rw [lengthBranchRadicand_def]; positivity

/-- The real half-root `u(k) = √((√((k^2 + 1)(k^2 + 9)) + 3 - k^2) / 2)`. -/
def lengthRootU (k : ℝ) : ℝ :=
  Real.sqrt ((Real.sqrt (lengthBranchRadicand k) + 3 - k ^ 2) / 2)

theorem lengthRootU_def (k : ℝ) :
    lengthRootU k = Real.sqrt ((Real.sqrt (lengthBranchRadicand k) + 3 - k ^ 2) / 2) := (rfl)

/-- The imaginary half-root `v(k) = √((√((k^2 + 1)(k^2 + 9)) - 3 + k^2) / 2)`. -/
def lengthRootV (k : ℝ) : ℝ :=
  Real.sqrt ((Real.sqrt (lengthBranchRadicand k) - 3 + k ^ 2) / 2)

theorem lengthRootV_def (k : ℝ) :
    lengthRootV k = Real.sqrt ((Real.sqrt (lengthBranchRadicand k) - 3 + k ^ 2) / 2) := (rfl)

private lemma sqrt_radicand_ge_abs_sub (k : ℝ) :
    |k ^ 2 - 3| ≤ Real.sqrt (lengthBranchRadicand k) := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [← lengthBranchRadicand_eq_sum_sq k]; linarith [sq_nonneg (4 * k)]

theorem lengthRootU_nonneg (k : ℝ) : 0 ≤ lengthRootU k := Real.sqrt_nonneg _

theorem lengthRootV_nonneg (k : ℝ) : 0 ≤ lengthRootV k := Real.sqrt_nonneg _

theorem lengthRootU_sq (k : ℝ) :
    lengthRootU k ^ 2 = (Real.sqrt (lengthBranchRadicand k) + 3 - k ^ 2) / 2 := by
  rw [lengthRootU_def, Real.sq_sqrt]
  have h := (abs_le.mp (sqrt_radicand_ge_abs_sub k)).2
  exact div_nonneg (by linarith) (by norm_num)

theorem lengthRootV_sq (k : ℝ) :
    lengthRootV k ^ 2 = (Real.sqrt (lengthBranchRadicand k) - 3 + k ^ 2) / 2 := by
  rw [lengthRootV_def, Real.sq_sqrt]
  have h := (abs_le.mp (sqrt_radicand_ge_abs_sub k)).1
  exact div_nonneg (by linarith) (by norm_num)

theorem lengthRootU_sq_sub_lengthRootV_sq (k : ℝ) :
    lengthRootU k ^ 2 - lengthRootV k ^ 2 = 3 - k ^ 2 := by
  rw [lengthRootU_sq, lengthRootV_sq]; ring

theorem two_mul_lengthRootU_mul_lengthRootV {k : ℝ} (hk : 0 < k) :
    2 * lengthRootU k * lengthRootV k = 4 * k := by
  have hprod : (lengthRootU k * lengthRootV k) ^ 2 = (2 * k) ^ 2 := by
    rw [mul_pow, lengthRootU_sq, lengthRootV_sq]
    have hs : Real.sqrt (lengthBranchRadicand k) ^ 2 = lengthBranchRadicand k :=
      Real.sq_sqrt (lengthBranchRadicand_pos k).le
    calc
      ((Real.sqrt (lengthBranchRadicand k) + 3 - k ^ 2) / 2) *
          ((Real.sqrt (lengthBranchRadicand k) - 3 + k ^ 2) / 2)
          = (Real.sqrt (lengthBranchRadicand k) ^ 2 - (k ^ 2 - 3) ^ 2) / 4 := by ring
      _ = (lengthBranchRadicand k - (k ^ 2 - 3) ^ 2) / 4 := by rw [hs]
      _ = (2 * k) ^ 2 := by rw [← lengthBranchRadicand_eq_sum_sq k]; ring
  have hsq : (2 * lengthRootU k * lengthRootV k) ^ 2 = (4 * k) ^ 2 := by
    linear_combination 4 * hprod
  have hnonneg : 0 ≤ 2 * lengthRootU k * lengthRootV k :=
    mul_nonneg (mul_nonneg (by norm_num) (lengthRootU_nonneg k)) (lengthRootV_nonneg k)
  nlinarith [hnonneg, hk]

theorem lengthRootU_sub_I_mul_lengthRootV_sq {k : ℝ} (hk : 0 < k) :
    (lengthRootU k - Complex.I * lengthRootV k) ^ 2 =
      3 - (k : ℂ) ^ 2 - 4 * (k : ℂ) * Complex.I := by
  have hc1 : ((lengthRootU k : ℂ) ^ 2 - (lengthRootV k : ℂ) ^ 2) = 3 - (k : ℂ) ^ 2 := by
    exact_mod_cast lengthRootU_sq_sub_lengthRootV_sq k
  have hc2 : 2 * (lengthRootU k : ℂ) * (lengthRootV k : ℂ) = 4 * (k : ℂ) := by
    exact_mod_cast two_mul_lengthRootU_mul_lengthRootV hk
  linear_combination hc1 - Complex.I * hc2 + (lengthRootV k : ℂ) ^ 2 * Complex.I_sq

theorem lengthRootU_add_I_mul_lengthRootV_sq {k : ℝ} (hk : 0 < k) :
    (lengthRootU k + Complex.I * lengthRootV k) ^ 2 =
      3 - (k : ℂ) ^ 2 + 4 * (k : ℂ) * Complex.I := by
  have hc1 : ((lengthRootU k : ℂ) ^ 2 - (lengthRootV k : ℂ) ^ 2) = 3 - (k : ℂ) ^ 2 := by
    exact_mod_cast lengthRootU_sq_sub_lengthRootV_sq k
  have hc2 : 2 * (lengthRootU k : ℂ) * (lengthRootV k : ℂ) = 4 * (k : ℂ) := by
    exact_mod_cast two_mul_lengthRootU_mul_lengthRootV hk
  linear_combination hc1 + Complex.I * hc2 + (lengthRootV k : ℂ) ^ 2 * Complex.I_sq

/-- Real part `m(k) = lengthRootU k - 2` of the inner branch points `m ± i n`. -/
def branchM (k : ℝ) : ℝ := lengthRootU k - 2

theorem branchM_def (k : ℝ) : branchM k = lengthRootU k - 2 := (rfl)

/-- Imaginary part `n(k) = lengthRootV k - k` of the inner branch points `m ± i n`. -/
def branchN (k : ℝ) : ℝ := lengthRootV k - k

theorem branchN_def (k : ℝ) : branchN k = lengthRootV k - k := (rfl)

/-- The upper-half-plane branch point `m(k) + n(k) * I` inside the unit disk. -/
def branchInnerRoot (k : ℝ) : ℂ := branchM k + branchN k * Complex.I

theorem branchInnerRoot_def (k : ℝ) :
    branchInnerRoot k = branchM k + branchN k * Complex.I := (rfl)

@[simp]
theorem branchInnerRoot_re (k : ℝ) : (branchInnerRoot k).re = branchM k := by
  simp [branchInnerRoot_def]

@[simp]
theorem branchInnerRoot_im (k : ℝ) : (branchInnerRoot k).im = branchN k := by
  simp [branchInnerRoot_def]

/-- The reciprocal branch point `(branchInnerRoot k)⁻¹` outside the unit disk. -/
def branchOuterRoot (k : ℝ) : ℂ := (branchInnerRoot k)⁻¹

theorem branchOuterRoot_def (k : ℝ) : branchOuterRoot k = (branchInnerRoot k)⁻¹ := (rfl)

private lemma k_sq_add_three_lt_sqrt_radicand {k : ℝ} (hk : 0 < k) :
    k ^ 2 + 3 < Real.sqrt (lengthBranchRadicand k) := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ k ^ 2 + 3)]
  refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
  rw [lengthBranchRadicand_def]; nlinarith [sq_pos_of_pos hk]

theorem sqrt_three_sub_two_lt_branchM {k : ℝ} (hk : 0 < k) : Real.sqrt 3 - 2 < branchM k := by
  have hlt := k_sq_add_three_lt_sqrt_radicand hk
  have hu2 : 3 < lengthRootU k ^ 2 := by rw [lengthRootU_sq]; linarith
  have hu : Real.sqrt 3 < lengthRootU k := by
    rw [← Real.sqrt_sq (lengthRootU_nonneg k)]; exact Real.sqrt_lt_sqrt (by norm_num) hu2
  rw [branchM_def]; linarith

theorem neg_three_tenths_lt_branchM {k : ℝ} (hk : 0 < k) : -(3 / 10 : ℝ) < branchM k := by
  have h3 : (17 / 10 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith [sqrt_three_sub_two_lt_branchM hk]

theorem branchM_neg (k : ℝ) : branchM k < 0 := by
  have hlt : Real.sqrt (lengthBranchRadicand k) < k ^ 2 + 5 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ k ^ 2 + 5)]
    refine Real.sqrt_lt_sqrt (lengthBranchRadicand_pos k).le ?_
    rw [lengthBranchRadicand_def]; ring_nf; linarith
  have hu2 : lengthRootU k ^ 2 < 4 := by rw [lengthRootU_sq]; linarith
  have hu : lengthRootU k < 2 := by nlinarith [lengthRootU_nonneg k]
  rw [branchM_def]; linarith

theorem branchN_pos {k : ℝ} (hk : 0 < k) : 0 < branchN k := by
  have hlt := k_sq_add_three_lt_sqrt_radicand hk
  have hv2 : k ^ 2 < lengthRootV k ^ 2 := by rw [lengthRootV_sq]; linarith
  have hv : k < lengthRootV k := by nlinarith [lengthRootV_nonneg k]
  rw [branchN_def]; linarith

theorem branchN_lt {k : ℝ} (hk : 0 < k) : branchN k < 3 / 20 := by
  have hrad : lengthBranchRadicand k < (k ^ 2 + 3 / 5 * k + 609 / 200) ^ 2 := by
    rw [lengthBranchRadicand_def]; nlinarith [sq_nonneg (48 * k - 71), hk]
  have hsqrt : Real.sqrt (lengthBranchRadicand k) < k ^ 2 + 3 / 5 * k + 609 / 200 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ k ^ 2 + 3 / 5 * k + 609 / 200)]
    exact Real.sqrt_lt_sqrt (lengthBranchRadicand_pos k).le hrad
  have hv2 : lengthRootV k ^ 2 < (k + 3 / 20) ^ 2 := by rw [lengthRootV_sq]; linarith
  have hv : lengthRootV k < k + 3 / 20 := by nlinarith [lengthRootV_nonneg k]
  rw [branchN_def]; linarith

theorem norm_branchInnerRoot_lt_one {k : ℝ} (hk : 0 < k) : ‖branchInnerRoot k‖ < 1 := by
  have hm_lo := neg_three_tenths_lt_branchM hk
  have hm_hi := branchM_neg k
  have hn_lo := branchN_pos hk
  have hn_hi := branchN_lt hk
  have hsq : ‖branchInnerRoot k‖ ^ 2 < 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, branchInnerRoot_re, branchInnerRoot_im]; nlinarith
  nlinarith [norm_nonneg (branchInnerRoot k)]

theorem one_lt_norm_branchOuterRoot {k : ℝ} (hk : 0 < k) : 1 < ‖branchOuterRoot k‖ := by
  have hne : branchInnerRoot k ≠ 0 := fun h ↦ by
    have := branchM_neg k
    have hre : (branchInnerRoot k).re = 0 := by rw [h]; simp
    rw [branchInnerRoot_re] at hre; linarith
  rw [branchOuterRoot_def, norm_inv]
  exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr hne, norm_branchInnerRoot_lt_one hk⟩

private lemma branchInnerRoot_quad {k : ℝ} (hk : 0 < k) :
    branchInnerRoot k ^ 2 + (4 + 2 * Complex.I * k) * branchInnerRoot k + 1 = 0 := by
  have hshift : branchInnerRoot k + (2 + Complex.I * k) =
      lengthRootU k + Complex.I * lengthRootV k := by
    rw [branchInnerRoot_def, branchM_def, branchN_def]; push_cast; ring
  have hsq := lengthRootU_add_I_mul_lengthRootV_sq hk
  linear_combination (branchInnerRoot k + (2 + Complex.I * k) +
    (lengthRootU k + Complex.I * lengthRootV k)) * hshift + hsq - (k : ℂ) ^ 2 * Complex.I_sq

theorem lengthQuartic_factor {k : ℝ} (hk : 0 < k) (w : ℂ) :
    lengthQuartic k w =
      (w - branchInnerRoot k) * (w - star (branchInnerRoot k)) *
        (w - branchOuterRoot k) * (w - star (branchOuterRoot k)) := by
  set z₁ := branchInnerRoot k; set z₂ := branchOuterRoot k
  have hz₁_ne : z₁ ≠ 0 := fun h ↦ by
    have hre : z₁.re = 0 := by rw [h]; simp
    rw [branchInnerRoot_re] at hre; linarith [branchM_neg k]
  have hsum : z₁ + z₂ = -(4 + 2 * Complex.I * k) := by
    change z₁ + z₁⁻¹ = -(4 + 2 * Complex.I * k)
    field_simp [hz₁_ne]; linear_combination branchInnerRoot_quad hk
  have hprod : z₁ * z₂ = 1 := mul_inv_cancel₀ hz₁_ne
  have hfac1 : (w - z₁) * (w - z₂) = w ^ 2 + (4 + 2 * Complex.I * k) * w + 1 := by
    linear_combination -w * hsum + hprod
  have hsum_star : star z₁ + star z₂ = -(4 - 2 * Complex.I * k) := by
    calc
      star z₁ + star z₂ = star (z₁ + z₂) := (star_add z₁ z₂).symm
      _ = -(4 - 2 * Complex.I * k) := by rw [hsum]; simp [Complex.conj_ofReal]; ring
  have hprod_star : star z₁ * star z₂ = 1 := by rw [← star_mul, mul_comm, hprod, star_one]
  have hfac2 : (w - star z₁) * (w - star z₂) = w ^ 2 + (4 - 2 * Complex.I * k) * w + 1 := by
    linear_combination -w * hsum_star + hprod_star
  rw [lengthQuartic_eq_mul_quadratics, ← hfac1, ← hfac2]; ring

theorem branchInnerRoot_isRoot {k : ℝ} (hk : 0 < k) :
    lengthQuartic k (branchInnerRoot k) = 0 ∧
      lengthQuartic k (star (branchInnerRoot k)) = 0 := by
  constructor <;> simp [lengthQuartic_factor hk]

theorem branchOuterRoot_isRoot {k : ℝ} (hk : 0 < k) :
    lengthQuartic k (branchOuterRoot k) = 0 ∧
      lengthQuartic k (star (branchOuterRoot k)) = 0 := by
  constructor <;> simp [lengthQuartic_factor hk]

theorem lengthQuartic_re_neg_of_eq_zero {k : ℝ} (hk : 0 < k) {w : ℂ}
    (hw : lengthQuartic k w = 0) : w.re < 0 := by
  rw [lengthQuartic_factor hk] at hw
  have hm := branchM_neg k
  have hns : 0 < Complex.normSq (branchInnerRoot k) := Complex.normSq_pos.mpr fun h0 ↦ by
    have hre : (branchInnerRoot k).re = 0 := by rw [h0]; simp
    rw [branchInnerRoot_re] at hre; linarith
  rcases mul_eq_zero.mp hw with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · rw [sub_eq_zero.mp h1, branchInnerRoot_re]; exact hm
      · rw [sub_eq_zero.mp h2, Complex.star_def, Complex.conj_re, branchInnerRoot_re]; exact hm
    · rw [sub_eq_zero.mp h3, branchOuterRoot_def, Complex.inv_re, branchInnerRoot_re]
      exact div_neg_of_neg_of_pos hm hns
  · rw [sub_eq_zero.mp h4, Complex.star_def, Complex.conj_re, branchOuterRoot_def,
      Complex.inv_re, branchInnerRoot_re]
    exact div_neg_of_neg_of_pos hm hns

/-! ### Section 5.2 Source Discrepancy Counterexamples -/

/-- Line 637 of the paper writes `(k^2 + 3)^2 + (4k)^2` instead of `(k^2 - 3)^2 + (4k)^2 =
(k^2 + 1)(k^2 + 9)`. -/
theorem branchDiscriminant_typo_counterexample :
    ((1 : ℝ) ^ 2 + 3) ^ 2 + (4 * 1) ^ 2 ≠ (1 ^ 2 + 1) * (1 ^ 2 + 9) := by norm_num

/-- Line 640 claims the real and imaginary parts of `branchInnerRoot k` swap when `k > √3`.
At `k = 2 > √3`, `branchInnerRoot 2` is a root of `lengthQuartic 2`, whereas the swapped
expression `(lengthRootV 2 - 2) + (lengthRootU 2 - 2) * I` is not. -/
theorem branchRoot_no_swap_at_two :
    Real.sqrt 3 < (2 : ℝ) ∧ lengthQuartic 2 (branchInnerRoot 2) = 0 ∧
      lengthQuartic 2
        (((lengthRootV 2 - 2 : ℝ) : ℂ) + ((lengthRootU 2 - 2 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
  refine ⟨?_, (branchInnerRoot_isRoot zero_lt_two).1, fun h0 ↦ ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · have hre := lengthQuartic_re_neg_of_eq_zero zero_lt_two h0
    have hpos : 0 < lengthRootV 2 - 2 := by simpa [branchN_def] using branchN_pos zero_lt_two
    have hre_eq :
        (((lengthRootV 2 - 2 : ℝ) : ℂ) + ((lengthRootU 2 - 2 : ℝ) : ℂ) * Complex.I).re =
          lengthRootV 2 - 2 := by simp
    linarith

/-- Line 640 also misplaces the closing brace of the inner square roots as
`\sqrt{(k^2 + 1)(k^2 + 9) \pm (3 - k^2)}`. At `k = 2`, the literal expression has real part
`√(√64 / 2) - 2 = 0` and is not a root of `lengthQuartic 2`. -/
theorem branchBraceTypo_counterexample :
    lengthQuartic 2
      ((Real.sqrt (Real.sqrt ((2 ^ 2 + 1) * (2 ^ 2 + 9) + 3 - 2 ^ 2) / 2) - 2 : ℝ) +
        (Real.sqrt (Real.sqrt ((2 ^ 2 + 1) * (2 ^ 2 + 9) - 3 + 2 ^ 2) / 2) - 2 : ℝ) *
          Complex.I) ≠ 0 := by
  intro h0
  have hre := lengthQuartic_re_neg_of_eq_zero zero_lt_two h0
  have h64 : Real.sqrt ((2 ^ 2 + 1) * (2 ^ 2 + 9) + 3 - 2 ^ 2 : ℝ) = 8 := by
    rw [show ((2 ^ 2 + 1) * (2 ^ 2 + 9) + 3 - 2 ^ 2 : ℝ) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h4 : Real.sqrt ((8 : ℝ) / 2) = 2 := by
    rw [show (8 : ℝ) / 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp [h64, h4] at hre

/-- Line 634 asserts the four roots are `\pm \sqrt{-k^2 - 4ki + 3} \pm ik - 2` with independent
`\pm` signs. At `k = 1`, `-2 - I + Complex.sqrt (3 - 1^2 - 4*I)` is not a root of
`lengthQuartic 1`. -/
theorem lengthQuartic_independent_pm_counterexample :
    lengthQuartic 1 (-2 - Complex.I * 1 + Complex.sqrt (3 - 1 ^ 2 - 4 * 1 * Complex.I)) ≠ 0 := by
  set s := Complex.sqrt (3 - (1 : ℂ) ^ 2 - 4 * 1 * Complex.I)
  have hs_sq : s ^ 2 = 2 - 4 * Complex.I := by dsimp [s]; rw [Complex.sq_sqrt]; ring
  have hfac1 : (-2 - Complex.I * 1 + s) ^ 2 + (4 + 2 * Complex.I * 1) * (-2 - Complex.I * 1 + s) +
      1 = -8 * Complex.I := by
    linear_combination hs_sq - Complex.I_sq
  have hfac2 : (-2 - Complex.I * 1 + s) ^ 2 + (4 - 2 * Complex.I * 1) * (-2 - Complex.I * 1 + s) +
      1 = -4 - 4 * Complex.I * s := by
    linear_combination hs_sq + 3 * Complex.I_sq
  rw [lengthQuartic_eq_mul_quadratics, hfac1, hfac2]
  intro h0
  rcases mul_eq_zero.mp h0 with h1 | h2
  · have : (-8 * Complex.I).im = 0 := by rw [h1]; simp
    norm_num at this
  · have hs_eq : s = Complex.I := by
      have his : Complex.I * s = -1 := by linear_combination -h2 / 4
      linear_combination -Complex.I * his + s * Complex.I_sq
    have him : (2 - 4 * Complex.I : ℂ).im = (-1 : ℂ).im :=
      congrArg Complex.im (by rw [← hs_sq, hs_eq, Complex.I_sq])
    norm_num at him

end Papers.arxiv_2503_01104
