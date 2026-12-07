module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Linde, "An improved bound for the
   ground state of a Schrödinger operator on a loop", arXiv:2504.20229 (v2),
   https://arxiv.org/abs/2504.20229. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.IntervalWirtinger
public import PaperLib.Geometry.MeanCurvatureBernstein.HopfUmlaufsatz
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_20229.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Curve Preliminaries: Tangent Angle, Inverse View, Critical Points, and Energy Projections

Formalization of Section 3 of Helmut Linde, *An improved bound for the ground state energy of a
Schrödinger operator on a loop* (`arXiv:2504.20229v2`) under standard Lean axioms:

* **Section 3.1 (`eq:closure_condition`)**: `exists_isTangentAngle_of_isSmoothStrictlyConvexLoop`
  constructs an oriented tangent-angle parametrization $\phi$ with $\phi' > 0$,
  $\phi(s + 2\pi) = \phi(s) + 2\pi$, $\phi'(s)^2 = \kappa(s)^2$, and vanishing closure integrals
  $\int_0^{2\pi} \cos \phi = \int_0^{2\pi} \sin \phi = 0$ via Hopf's Umlaufsatz.
* **Section 3.2 (`EqPhi`, `eq:DefOfG`, `eq:DefOfF`, `EqImparityOfF`)**: `IsTangentAngle.exists_inv`,
  `integral_oddComponent_mul_sin_eq_zero`, and `integral_oddComponent_mul_cos_eq_zero` construct the
  smooth inverse $\phi^{-1}$ and prove $\int_0^{2\pi} f(t)\sin t\,dt = 0$ and
  $\int_0^{2\pi} f(t)\cos t\,dt = 0$ for $f = \mathrm{oddComponent}(\phi^{-1})$.
* **Section 3.3 (`lem:upper_bound_variation_f`)**: `abs_oddComponent_lt_pi_div_two` and
  `upper_bound_variation_f` prove $|f(t)| < \pi/2$ and $V(f) \le 2\pi$.
* **Section 3.4 (`lem:CriticalPoints`)**: `isCriticalAngle_iff_oddComponent_eq_zero`,
  `exists_three_zeros_of_antiperiodic_fourier`, `at_least_three_critical_angles_in_half_period`, and
  `at_least_six_critical_points` prove $\phi$ has at least $6$ critical points in $[0, 2\pi)$.
* **Section 3.5 (`lem:bound_on_I_from_f`, `lem:facts_about_I`)**: `projH_sq_integral_pos`,
  `bound_on_I_from_f`, `one_le_energyProj_of_isCriticalAngle`, `energyProj_periodic_pi`,
  `continuous_dot3_vecV`, `continuous_energyProj`, and `facts_about_I` prove the Wirtinger bound
  $I(t) \ge (1 + 2|f(t)|/\pi)^{-2}$ and the monotonicity/constancy trichotomy for $I(t)$.

## Formalization Notes

None in this module.
-/

public section

open Real Set MeasureTheory Filter Topology intervalIntegral
open scoped ContDiff

namespace Papers.arxiv_2504_20229

/-! ### 0. Calculus & Periodicity Helpers -/

private lemma deriv_comp_add_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Differentiable ℝ f) (c s : ℝ) :
    deriv (fun t ↦ f (t + c)) s = deriv f (s + c) := by
  have hlin : HasDerivAt (fun t : ℝ ↦ t + c) 1 s := (hasDerivAt_id' s).add_const c
  have h := (hf (s + c)).hasDerivAt.scomp s hlin
  rw [one_smul] at h
  exact h.deriv

private lemma periodic_deriv_of_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {T : ℝ} (hf : Differentiable ℝ f) (hper : Function.Periodic f T) :
    Function.Periodic (deriv f) T := fun s ↦ by
  rw [← deriv_comp_add_const hf T s]
  exact congrArg (fun g : ℝ → E ↦ deriv g s) (funext hper)

private lemma integral_periodic_shift {f : ℝ → ℝ} {T : ℝ}
    (hper : Function.Periodic f T) (a : ℝ) :
    ∫ t in a..(a + T), f t = ∫ t in (0 : ℝ)..T, f t := by
  simpa [add_comm] using hper.intervalIntegral_add_eq a 0

private lemma integral_antiperiodic_two_pi_eq_zero {g : ℝ → ℝ}
    (hg : Continuous g) (hanti : ∀ t, g (t + Real.pi) = -g t) (a : ℝ) :
    ∫ t in a..(a + 2 * Real.pi), g t = 0 := by
  have h1 : IntervalIntegrable g volume a (a + Real.pi) := hg.intervalIntegrable _ _
  have h2 : IntervalIntegrable g volume (a + Real.pi) (a + 2 * Real.pi) :=
    hg.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hcomp := intervalIntegral.integral_comp_add_right g Real.pi (a := a) (b := a + Real.pi)
  have hlim : a + Real.pi + Real.pi = a + 2 * Real.pi := by ring
  rw [hlim] at hcomp
  rw [← hcomp]
  have heq : (fun t ↦ g (t + Real.pi)) = fun t ↦ -g t := funext hanti
  rw [heq, intervalIntegral.integral_neg, add_neg_cancel]

private lemma contDiff_one_ac_Icc {γ : ℝ → ℂ} {a b : ℝ} (hγ : ContDiff ℝ 1 γ) :
    AbsolutelyContinuousOnInterval γ a b := by
  have hd_cont : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hd_cont.continuousOn
  set K : NNReal := ⟨max C 0, le_max_right _ _⟩
  have hlip : LipschitzOnWith K γ (uIcc a b) :=
    Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun x _ ↦ hγ.differentiable one_ne_zero x)
      (fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hC x hx).trans (le_max_left _ _))
      (convex_uIcc a b)
  exact hlip.absolutelyContinuousOnInterval

/-! ### 1. From Smooth Strictly Convex Loop to Oriented Tangent Angle -/

private lemma contDiff_curvature {γ : ℝ → ℂ}
    (hcd : ContDiff ℝ (⊤ : ℕ∞) γ) (hunit : ∀ s, ‖deriv γ s‖ = 1) :
    ContDiff ℝ (⊤ : ℕ∞) (curvature γ) := by
  have hdγ : ContDiff ℝ (⊤ : ℕ∞) (deriv γ) := (contDiff_infty_iff_deriv.mp hcd).2
  have hddγ : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv γ)) := (contDiff_infty_iff_deriv.mp hdγ).2
  have heq : curvature γ =
      fun s ↦ Complex.imCLM (Complex.conjCLE (deriv γ s) * deriv (deriv γ) s) := by
    ext s
    rw [curvature_apply, TauCeti.angleDeriv_apply, hunit s, one_pow, div_one]
    rfl
  rw [heq]
  exact Complex.imCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp hdγ).mul hddγ)

private lemma periodic_curvature {γ : ℝ → ℂ}
    (hcd : ContDiff ℝ (⊤ : ℕ∞) γ) (hper : Function.Periodic γ (2 * Real.pi)) :
    Function.Periodic (curvature γ) (2 * Real.pi) := by
  have hγ1 : ContDiff ℝ 1 γ := hcd.of_le (by norm_num)
  have hdγ1 : ContDiff ℝ 1 (deriv γ) := ((contDiff_infty_iff_deriv.mp hcd).2).of_le (by norm_num)
  have hd_per : Function.Periodic (deriv γ) (2 * Real.pi) :=
    periodic_deriv_of_diff (hγ1.differentiable one_ne_zero) hper
  have hdd_per : Function.Periodic (deriv (deriv γ)) (2 * Real.pi) :=
    periodic_deriv_of_diff (hdγ1.differentiable one_ne_zero) hd_per
  intro s
  rw [curvature_apply, curvature_apply, TauCeti.angleDeriv_apply, TauCeti.angleDeriv_apply,
    hd_per s, hdd_per s]

private lemma curvature_strict_sign {κ : ℝ → ℝ} (hcont : Continuous κ) (hne : ∀ s, κ s ≠ 0) :
    (∀ s, 0 < κ s) ∨ (∀ s, κ s < 0) := by
  rcases lt_or_gt_of_ne (hne 0) with hneg0 | hpos0
  · right
    intro s
    by_contra hge
    have hle : 0 ≤ κ s := not_lt.mp hge
    rcases le_total 0 s with hs | hs
    · obtain ⟨c, _, hc⟩ := intermediate_value_Icc hs hcont.continuousOn ⟨hneg0.le, hle⟩
      exact hne c hc
    · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hs hcont.continuousOn ⟨hneg0.le, hle⟩
      exact hne c hc
  · left
    intro s
    by_contra hle
    have hge : κ s ≤ 0 := not_lt.mp hle
    rcases le_total 0 s with hs | hs
    · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hs hcont.continuousOn ⟨hge, hpos0.le⟩
      exact hne c hc
    · obtain ⟨c, _, hc⟩ := intermediate_value_Icc hs hcont.continuousOn ⟨hge, hpos0.le⟩
      exact hne c hc

private lemma exists_isTangentAngle_of_pos_curvature {γ : ℝ → ℂ}
    (hγ : IsSmoothStrictlyConvexLoop γ) (hpos : ∀ s, 0 < curvature γ s) :
    ∃ φ : ℝ → ℝ, IsTangentAngle φ ∧ ∀ s, deriv φ s ^ 2 = curvature γ s ^ 2 := by
  obtain ⟨hcd, hper, hunit, hinj, _⟩ := isSmoothStrictlyConvexLoop_iff.mp hγ
  have hγ2 : ContDiff ℝ 2 γ := hcd.of_le (by norm_num)
  have hγ1 : ContDiff ℝ 1 γ := hcd.of_le (by norm_num)
  have hdγ : ContDiff ℝ (⊤ : ℕ∞) (deriv γ) := (contDiff_infty_iff_deriv.mp hcd).2
  have hdγ1 : ContDiff ℝ 1 (deriv γ) := hdγ.of_le (by norm_num)
  have hκ_cd : ContDiff ℝ (⊤ : ℕ∞) (curvature γ) := contDiff_curvature hcd hunit
  have hκ_cont : Continuous (curvature γ) := hκ_cd.continuous
  have hκ_per : Function.Periodic (curvature γ) (2 * Real.pi) := periodic_curvature hcd hper
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hreg : ∀ s, deriv γ s ≠ 0 := fun s h0 ↦ by
    have := hunit s
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hturn := TauCeti.turningIntegral_eq_two_pi_mul_jordanSign h2pi_pos hγ2 hper hreg hinj
  have hturn_pos : 0 < TauCeti.turningIntegral γ 0 (2 * Real.pi) := by
    rw [TauCeti.turningIntegral_def,
      intervalIntegral.integral_congr fun s _ ↦ (curvature_apply γ s).symm]
    exact intervalIntegral.integral_pos h2pi_pos hκ_cont.continuousOn
      (fun s _ ↦ (hpos s).le) ⟨0, left_mem_Icc.mpr h2pi_pos.le, hpos 0⟩
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 (2 * Real.pi) := contDiff_one_ac_Icc hγ1
  have hcl : γ 0 = γ (2 * Real.pi) := by simpa using (hper 0).symm
  have hjs : TauCeti.Contour.jordanSign γ 0 (2 * Real.pi) = 1 := by
    rcases hγ_ac.jordanSign_eq_one_or_neg_one h2pi_pos hcl hinj with h1 | hn1
    · exact h1
    · exfalso
      rw [hn1, Int.cast_neg, Int.cast_one, mul_neg_one] at hturn
      linarith
  have hint_2pi : ∫ s in (0 : ℝ)..(2 * Real.pi), curvature γ s = 2 * Real.pi := by
    rw [intervalIntegral.integral_congr fun s _ ↦ curvature_apply γ s,
      ← TauCeti.turningIntegral_def, hturn, hjs, Int.cast_one, mul_one]
  set θ₀ : ℝ := Complex.arg (deriv γ 0)
  have hexp0 : Complex.exp (Complex.I * (θ₀ : ℂ)) = deriv γ 0 := by
    have h := Complex.norm_mul_exp_arg_mul_I (deriv γ 0)
    rw [hunit 0, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h
  let φ : ℝ → ℝ := fun s ↦ θ₀ + ∫ u in (0 : ℝ)..s, curvature γ u
  have hφ_deriv : ∀ s, HasDerivAt φ (curvature γ s) s := fun s ↦ by
    have hprim := intervalIntegral.integral_hasDerivAt_right
      (hκ_cont.intervalIntegrable 0 s)
      (hκ_cont.stronglyMeasurableAtFilter _ _)
      hκ_cont.continuousAt
    simpa [φ] using hprim.const_add θ₀
  have hφ_diff : Differentiable ℝ φ := fun s ↦ (hφ_deriv s).differentiableAt
  have hderiv_φ : deriv φ = curvature γ := funext fun s ↦ (hφ_deriv s).deriv
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
    contDiff_infty_iff_deriv.mpr ⟨hφ_diff, hderiv_φ ▸ hκ_cd⟩
  have hφ_per : ∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi := fun s ↦ by
    dsimp only [φ]
    have h1 : IntervalIntegrable (curvature γ) volume 0 s := hκ_cont.intervalIntegrable _ _
    have h2 : IntervalIntegrable (curvature γ) volume s (s + 2 * Real.pi) :=
      hκ_cont.intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
      integral_periodic_shift hκ_per s, hint_2pi]
    ring
  have hexp_φ : ∀ s, deriv γ s = Complex.exp (Complex.I * (φ s : ℂ)) := fun s ↦ by
    have hexp_int : Complex.exp (Complex.I * ((∫ u in (0 : ℝ)..s, curvature γ u : ℝ) : ℂ)) *
        ((‖deriv γ 0‖⁻¹ : ℝ) • deriv γ 0) = (‖deriv γ s‖⁻¹ : ℝ) • deriv γ s := by
      rcases le_total 0 s with hs | hs
      · have hfwd := TauCeti.exp_I_mul_integral_angleDeriv hs
          (fun t _ ↦ hdγ1.differentiable one_ne_zero t)
          (hdγ1.continuous_deriv le_rfl).continuousOn (fun t _ ↦ hreg t)
        rwa [intervalIntegral.integral_congr fun u _ ↦ (curvature_apply γ u).symm] at hfwd
      · have hback := TauCeti.exp_I_mul_integral_angleDeriv hs
          (fun t _ ↦ hdγ1.differentiable one_ne_zero t)
          (hdγ1.continuous_deriv le_rfl).continuousOn (fun t _ ↦ hreg t)
        rw [intervalIntegral.integral_congr fun u _ ↦ (curvature_apply γ u).symm] at hback
        have hmul := congrArg
          (Complex.exp (Complex.I * ((∫ u in (0 : ℝ)..s, curvature γ u : ℝ) : ℂ)) * ·) hback
        rw [← mul_assoc, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add,
          intervalIntegral.integral_symm 0 s, add_neg_cancel, Complex.ofReal_zero,
          mul_zero, Complex.exp_zero, one_mul] at hmul
        exact hmul.symm
    rw [hunit 0, hunit s, inv_one, one_smul, one_smul] at hexp_int
    dsimp only [φ]
    push_cast
    rw [mul_add, Complex.exp_add, hexp0, ← hexp_int, mul_comm]
  have hcos_φ : ∀ s, Real.cos (φ s) = (deriv γ s).re := fun s ↦ by
    rw [hexp_φ s, mul_comm Complex.I _, Complex.exp_ofReal_mul_I_re]
  have hsin_φ : ∀ s, Real.sin (φ s) = (deriv γ s).im := fun s ↦ by
    rw [hexp_φ s, mul_comm Complex.I _, Complex.exp_ofReal_mul_I_im]
  have hint_cos : ∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos (φ s) = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ (γ s).re) (f' := fun s ↦ (deriv γ s).re)
      (fun s _ ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
        ((hγ1.differentiable one_ne_zero s).hasDerivAt))
      ((Complex.continuous_re.comp (hγ1.continuous_deriv le_rfl)).intervalIntegrable
        0 (2 * Real.pi))
    have heq : (fun s ↦ Real.cos (φ s)) = fun s ↦ (deriv γ s).re := funext hcos_φ
    rw [heq, hftc, show γ (2 * Real.pi) = γ 0 by simpa using hper 0, sub_self]
  have hint_sin : ∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin (φ s) = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ (γ s).im) (f' := fun s ↦ (deriv γ s).im)
      (fun s _ ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivAt s
        ((hγ1.differentiable one_ne_zero s).hasDerivAt))
      ((Complex.continuous_im.comp (hγ1.continuous_deriv le_rfl)).intervalIntegrable
        0 (2 * Real.pi))
    have heq : (fun s ↦ Real.sin (φ s)) = fun s ↦ (deriv γ s).im := funext hsin_φ
    rw [heq, hftc, show γ (2 * Real.pi) = γ 0 by simpa using hper 0, sub_self]
  refine ⟨φ, isTangentAngle_iff.mpr ⟨hφ_cd, hφ_per, ?_, hint_cos, hint_sin⟩, ?_⟩
  · intro s; rw [hderiv_φ]; exact hpos s
  · intro s; rw [hderiv_φ]

private lemma isSmoothStrictlyConvexLoop_conj {γ : ℝ → ℂ}
    (hγ : IsSmoothStrictlyConvexLoop γ) :
    IsSmoothStrictlyConvexLoop (fun s ↦ starRingEnd ℂ (γ s)) ∧
      ∀ s, curvature (fun t ↦ starRingEnd ℂ (γ t)) s = -curvature γ s := by
  obtain ⟨hcd, hper, hunit, hinj, hne⟩ := isSmoothStrictlyConvexLoop_iff.mp hγ
  have hγ1 : ContDiff ℝ 1 γ := hcd.of_le (by norm_num)
  have hdγ1 : ContDiff ℝ 1 (deriv γ) := ((contDiff_infty_iff_deriv.mp hcd).2).of_le (by norm_num)
  let η : ℝ → ℂ := fun s ↦ starRingEnd ℂ (γ s)
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := Complex.conjCLE.contDiff.comp hcd
  have hη_per : Function.Periodic η (2 * Real.pi) := fun s ↦ by dsimp only [η]; rw [hper s]
  have hη_d : ∀ s, deriv η s = starRingEnd ℂ (deriv γ s) := fun s ↦
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      ((hγ1.differentiable one_ne_zero s).hasDerivAt)).deriv
  have hη_dd : ∀ s, deriv (deriv η) s = starRingEnd ℂ (deriv (deriv γ) s) := fun s ↦ by
    have heq : deriv η = fun t ↦ starRingEnd ℂ (deriv γ t) := funext hη_d
    rw [heq]
    exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      ((hdγ1.differentiable one_ne_zero s).hasDerivAt)).deriv
  have hη_unit : ∀ s, ‖deriv η s‖ = 1 := fun s ↦ by rw [hη_d, RCLike.norm_conj, hunit s]
  have hη_inj : Set.InjOn η (Ico 0 (2 * Real.pi)) := fun x hx y hy hxy ↦
    hinj hx hy (star_injective hxy)
  have hcurv_eq : ∀ s, curvature η s = -curvature γ s := fun s ↦ by
    rw [curvature_apply, curvature_apply, TauCeti.angleDeriv_apply, TauCeti.angleDeriv_apply,
      hη_unit s, hunit s, hη_d s, hη_dd s, starRingEnd_self_apply]
    simp only [one_pow, div_one]
    have hc := Complex.conj_im (starRingEnd ℂ (deriv γ s) * deriv (deriv γ) s)
    rw [map_mul, starRingEnd_self_apply] at hc
    linarith
  refine ⟨isSmoothStrictlyConvexLoop_iff.mpr ⟨hη_cd, hη_per, hη_unit, hη_inj, ?_⟩, hcurv_eq⟩
  intro s; rw [hcurv_eq s]; exact neg_ne_zero.mpr (hne s)

/-- Every smooth strictly convex closed planar loop of length `2π` admits an oriented tangent-angle
parametrization `φ : ℝ → ℝ` with `φ' > 0`, `φ(s + 2π) = φ(s) + 2π`, `φ'(s)^2 = κ(s)^2`, and
vanishing closure integrals `∫_0^{2π} cos(φ s) = ∫_0^{2π} sin(φ s) = 0`. -/
theorem exists_isTangentAngle_of_isSmoothStrictlyConvexLoop {γ : ℝ → ℂ}
    (hγ : IsSmoothStrictlyConvexLoop γ) :
    ∃ φ : ℝ → ℝ, IsTangentAngle φ ∧ ∀ s, deriv φ s ^ 2 = curvature γ s ^ 2 := by
  obtain ⟨hcd, _, hunit, _, hne⟩ := isSmoothStrictlyConvexLoop_iff.mp hγ
  have hκ_cont : Continuous (curvature γ) := (contDiff_curvature hcd hunit).continuous
  rcases curvature_strict_sign hκ_cont hne with hpos | hneg
  · exact exists_isTangentAngle_of_pos_curvature hγ hpos
  · obtain ⟨hη, hcurv_eq⟩ := isSmoothStrictlyConvexLoop_conj hγ
    obtain ⟨φ, hφ, hφ_sq⟩ := exists_isTangentAngle_of_pos_curvature hη fun s ↦ by
      rw [hcurv_eq s]; linarith [hneg s]
    refine ⟨φ, hφ, fun s ↦ ?_⟩
    rw [hφ_sq s, hcurv_eq s, neg_sq]

/-! ### 2. The `\phi^{-1}` View and Vanishing First Fourier Coefficients of `f` -/

private lemma isTangentAngle_strictMono {φ : ℝ → ℝ} (hφ : IsTangentAngle φ) : StrictMono φ :=
  strictMono_of_deriv_pos (isTangentAngle_iff.mp hφ).2.2.1

private lemma isTangentAngle_surjective {φ : ℝ → ℝ} (hφ : IsTangentAngle φ) :
    Function.Surjective φ := by
  obtain ⟨hcd, hper, _, _, _⟩ := isTangentAngle_iff.mp hφ
  have hcont : Continuous φ := hcd.continuous
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hshift : ∀ m : ℕ, ∀ x : ℝ,
      φ (x + (m : ℝ) * (2 * Real.pi)) = φ x + (m : ℝ) * (2 * Real.pi) := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih => intro x; rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hper, ih]; ring
  have hper_int : ∀ k : ℤ, φ ((k : ℝ) * (2 * Real.pi)) = φ 0 + (k : ℝ) * (2 * Real.pi) := by
    intro k
    rcases k with n | n
    · simpa using hshift n 0
    · have h0 := hshift (n + 1) (-((n + 1 : ℕ) : ℝ) * (2 * Real.pi))
      rw [show -((n + 1 : ℕ) : ℝ) * (2 * Real.pi) + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = 0 by ring]
        at h0
      simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one] at h0 ⊢
      linarith
  intro y
  set k : ℤ := ⌊(y - φ 0) / (2 * Real.pi)⌋
  have hk_le : (k : ℝ) ≤ (y - φ 0) / (2 * Real.pi) := Int.floor_le _
  have hlt_k1 : (y - φ 0) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ h2pi_pos] at hk_le
  rw [div_lt_iff₀ h2pi_pos] at hlt_k1
  set a : ℝ := (k : ℝ) * (2 * Real.pi)
  set b : ℝ := ((k + 1 : ℤ) : ℝ) * (2 * Real.pi)
  have hy_mem : y ∈ Icc (φ a) (φ b) := by
    rw [hper_int k, hper_int (k + 1)]; push_cast; exact ⟨by linarith, by linarith⟩
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc
    (by dsimp only [a, b]; push_cast; nlinarith [h2pi_pos] : a ≤ b) hcont.continuousOn hy_mem
  exact ⟨s, hs⟩

/-- Existence and smooth inverse properties of `φ⁻¹` for an oriented tangent-angle map `φ`. -/
theorem IsTangentAngle.exists_inv {φ : ℝ → ℝ} (hφ : IsTangentAngle φ) :
    ∃ φInv : ℝ → ℝ,
      ContDiff ℝ 1 φInv ∧
      (∀ t : ℝ, φ (φInv t) = t) ∧
      (∀ s : ℝ, φInv (φ s) = s) ∧
      (∀ t : ℝ, φInv (t + 2 * Real.pi) = φInv t + 2 * Real.pi) ∧
      (∀ t : ℝ, 0 < deriv φInv t) ∧
      (∫ t in (0 : ℝ)..(2 * Real.pi), deriv φInv t * Real.sin t = 0) ∧
      (∫ t in (0 : ℝ)..(2 * Real.pi), deriv φInv t * Real.cos t = 0) := by
  obtain ⟨hcd, hper_φ, hpos_φ, hcos_φ, hsin_φ⟩ := isTangentAngle_iff.mp hφ
  have hφ1 : ContDiff ℝ 1 φ := hcd.of_le (by norm_num)
  have hdiff_φ : Differentiable ℝ φ := hφ1.differentiable one_ne_zero
  have hd_cont_φ : Continuous (deriv φ) := hφ1.continuous_deriv le_rfl
  let e : ℝ ≃o ℝ :=
    (isTangentAngle_strictMono hφ).orderIsoOfSurjective φ (isTangentAngle_surjective hφ)
  let φInv : ℝ → ℝ := e.symm
  have hright : ∀ t, φ (φInv t) = t := fun t ↦ e.apply_symm_apply t
  have hleft : ∀ s, φInv (φ s) = s := fun s ↦ e.symm_apply_apply s
  have hcont_inv : Continuous φInv := e.toHomeomorph.symm.continuous
  have hderiv_inv : ∀ t, HasDerivAt φInv ((deriv φ (φInv t))⁻¹) t := fun t ↦
    (hdiff_φ (φInv t)).hasDerivAt.of_local_left_inverse
      hcont_inv.continuousAt (hpos_φ (φInv t)).ne' (Eventually.of_forall hright)
  have hderiv_eq : ∀ t, deriv φInv t = (deriv φ (φInv t))⁻¹ := fun t ↦ (hderiv_inv t).deriv
  have hcd_inv : ContDiff ℝ 1 φInv :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hderiv_inv t).differentiableAt, by
      have heq : deriv φInv = fun t ↦ (deriv φ (φInv t))⁻¹ := funext hderiv_eq
      rw [heq]
      exact (hd_cont_φ.comp hcont_inv).inv₀ fun t ↦ (hpos_φ (φInv t)).ne'⟩
  have hper_inv : ∀ t, φInv (t + 2 * Real.pi) = φInv t + 2 * Real.pi := fun t ↦ by
    apply e.injective
    change φ (φInv (t + 2 * Real.pi)) = φ (φInv t + 2 * Real.pi)
    rw [hright, hper_φ, hright]
  have hpos_inv : ∀ t, 0 < deriv φInv t := fun t ↦ by
    rw [hderiv_eq t]; exact inv_pos.mpr (hpos_φ (φInv t))
  have hd_per_inv : Function.Periodic (deriv φInv) (2 * Real.pi) := fun t ↦ by
    rw [← deriv_comp_add_const (fun s ↦ (hderiv_inv s).differentiableAt) (2 * Real.pi) t,
      show (fun s ↦ φInv (s + 2 * Real.pi)) = fun s ↦ φInv s + 2 * Real.pi from funext hper_inv,
      deriv_add_const]
  have hd_cont_inv : Continuous (deriv φInv) := hcd_inv.continuous_deriv le_rfl
  have hsin_inv : ∫ t in (0 : ℝ)..(2 * Real.pi), deriv φInv t * Real.sin t = 0 := by
    have hcov := intervalIntegral.integral_comp_mul_deriv
      (f := φ) (f' := deriv φ) (g := fun t ↦ deriv φInv t * Real.sin t)
      (a := 0) (b := 2 * Real.pi)
      (fun s _ ↦ (hdiff_φ s).hasDerivAt) hd_cont_φ.continuousOn
      (hd_cont_inv.mul Real.continuous_sin)
    have hcongr :
        ∫ x in (0 : ℝ)..(2 * Real.pi), ((fun t ↦ deriv φInv t * Real.sin t) ∘ φ) x * deriv φ x =
          ∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin (φ s) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        simp only [Function.comp_apply]
        rw [hderiv_eq (φ s), hleft s, mul_right_comm, inv_mul_cancel₀ (hpos_φ s).ne', one_mul]
    rw [hcongr, hsin_φ, ← zero_add (2 * Real.pi), hper_φ 0] at hcov
    have hper_prod : Function.Periodic (fun t ↦ deriv φInv t * Real.sin t) (2 * Real.pi) :=
      fun t ↦ by dsimp only; rw [hd_per_inv t, Real.sin_add_two_pi]
    rw [integral_periodic_shift hper_prod (φ 0)] at hcov
    exact hcov.symm
  have hcos_inv : ∫ t in (0 : ℝ)..(2 * Real.pi), deriv φInv t * Real.cos t = 0 := by
    have hcov := intervalIntegral.integral_comp_mul_deriv
      (f := φ) (f' := deriv φ) (g := fun t ↦ deriv φInv t * Real.cos t)
      (a := 0) (b := 2 * Real.pi)
      (fun s _ ↦ (hdiff_φ s).hasDerivAt) hd_cont_φ.continuousOn
      (hd_cont_inv.mul Real.continuous_cos)
    have hcongr :
        ∫ x in (0 : ℝ)..(2 * Real.pi), ((fun t ↦ deriv φInv t * Real.cos t) ∘ φ) x * deriv φ x =
          ∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos (φ s) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        simp only [Function.comp_apply]
        rw [hderiv_eq (φ s), hleft s, mul_right_comm, inv_mul_cancel₀ (hpos_φ s).ne', one_mul]
    rw [hcongr, hcos_φ, ← zero_add (2 * Real.pi), hper_φ 0] at hcov
    have hper_prod : Function.Periodic (fun t ↦ deriv φInv t * Real.cos t) (2 * Real.pi) :=
      fun t ↦ by dsimp only; rw [hd_per_inv t, Real.cos_add_two_pi]
    rw [integral_periodic_shift hper_prod (φ 0)] at hcov
    exact hcov.symm
  exact ⟨φInv, hcd_inv, hright, hleft, hper_inv, hpos_inv, hsin_inv, hcos_inv⟩

private lemma mod_pi_mem_Icc_zero_pi (x : ℝ) :
    x - (⌊x / Real.pi⌋ : ℝ) * Real.pi ∈ Icc (0 : ℝ) Real.pi := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h1 : (⌊x / Real.pi⌋ : ℝ) ≤ x / Real.pi := Int.floor_le _
  have h2 : x / Real.pi < (⌊x / Real.pi⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hpi] at h1
  rw [div_lt_iff₀ hpi] at h2
  exact ⟨by linarith, by linarith⟩

private lemma integral_pi_periodic_mul_sin_eq_zero {g : ℝ → ℝ}
    (hg : Continuous g) (hper : ∀ t, g (t + Real.pi) = g t) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), g t * Real.sin t = 0 := by
  simpa using integral_antiperiodic_two_pi_eq_zero (g := fun t ↦ g t * Real.sin t)
    (hg.mul Real.continuous_sin)
    (fun t ↦ by rw [hper t, Real.sin_add_pi]; ring) 0

private lemma integral_pi_periodic_mul_cos_eq_zero {g : ℝ → ℝ}
    (hg : Continuous g) (hper : ∀ t, g (t + Real.pi) = g t) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), g t * Real.cos t = 0 := by
  simpa using integral_antiperiodic_two_pi_eq_zero (g := fun t ↦ g t * Real.cos t)
    (hg.mul Real.continuous_cos)
    (fun t ↦ by rw [hper t, Real.cos_add_pi]; ring) 0

private lemma continuous_evenComponent_of_continuous {φInv : ℝ → ℝ} (hcont : Continuous φInv) :
    Continuous (evenComponent φInv) := by
  rw [evenComponent_def]
  exact (((hcont.sub continuous_id).add
    ((hcont.comp (continuous_id.add continuous_const)).sub
      (continuous_id.add continuous_const))).div_const 2)

/-- Vanishing first sine Fourier coefficient of `oddComponent φInv`. -/
theorem integral_oddComponent_mul_sin_eq_zero {φInv : ℝ → ℝ}
    (hcd : ContDiff ℝ 1 φInv)
    (hper : ∀ t : ℝ, φInv (t + 2 * Real.pi) = φInv t + 2 * Real.pi)
    (hcos : ∫ t in (0 : ℝ)..(2 * Real.pi), deriv φInv t * Real.cos t = 0) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), oddComponent φInv t * Real.sin t = 0 := by
  have hdiff : Differentiable ℝ φInv := hcd.differentiable one_ne_zero
  have hd_cont : Continuous (deriv φInv) := hcd.continuous_deriv le_rfl
  have hcont : Continuous φInv := hcd.continuous
  let h : ℝ → ℝ := fun t ↦ φInv t - t
  have hh_per : h (2 * Real.pi) = h 0 := by
    dsimp only [h]; have := hper 0; simp only [zero_add] at this; linarith
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := h) (u' := fun t ↦ deriv φInv t - 1)
    (v := fun t ↦ -Real.cos t) (v' := Real.sin)
    (a := 0) (b := 2 * Real.pi)
    (fun t _ ↦ (hdiff t).hasDerivAt.sub (hasDerivAt_id' t))
    (fun t _ ↦ (Real.hasDerivAt_cos t).fun_neg.congr_deriv (neg_neg (Real.sin t)))
    ((hd_cont.sub continuous_const).intervalIntegrable _ _)
    (Real.continuous_sin.intervalIntegrable _ _)
  rw [Real.cos_two_pi, Real.cos_zero, hh_per] at hibp
  have hint_cos0 : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ Real.hasDerivAt_sin t) (Real.continuous_cos.intervalIntegrable _ _),
      Real.sin_two_pi, Real.sin_zero, sub_self]
  have hint_h_sin : ∫ t in (0 : ℝ)..(2 * Real.pi), h t * Real.sin t = 0 := by
    have heq : (fun t ↦ (deriv φInv t - 1) * (-Real.cos t)) =
        fun t ↦ -(deriv φInv t * Real.cos t) + Real.cos t := by ext t; ring
    rw [heq, intervalIntegral.integral_add
          (f := fun t ↦ -(deriv φInv t * Real.cos t)) (g := Real.cos)
          ((hd_cont.mul Real.continuous_cos).neg.intervalIntegrable _ _)
          (Real.continuous_cos.intervalIntegrable _ _),
        intervalIntegral.integral_neg, hcos, hint_cos0] at hibp
    linarith
  have hg_cont : Continuous (evenComponent φInv) := continuous_evenComponent_of_continuous hcont
  have hf_sub : ∀ t, oddComponent φInv t * Real.sin t =
      h t * Real.sin t - evenComponent φInv t * Real.sin t := fun t ↦ by
    dsimp only [h]
    have hsum := evenComponent_add_oddComponent φInv t
    have : oddComponent φInv t = φInv t - t - evenComponent φInv t := by linarith
    rw [this]; ring
  rw [intervalIntegral.integral_congr fun t _ ↦ hf_sub t,
    intervalIntegral.integral_sub
      (f := fun t ↦ h t * Real.sin t) (g := fun t ↦ evenComponent φInv t * Real.sin t)
      (((hcont.sub continuous_id).mul Real.continuous_sin).intervalIntegrable _ _)
      ((hg_cont.mul Real.continuous_sin).intervalIntegrable _ _),
    hint_h_sin, integral_pi_periodic_mul_sin_eq_zero hg_cont (evenComponent_add_pi hper), sub_zero]

/-- Vanishing first cosine Fourier coefficient of `oddComponent φInv`. -/
theorem integral_oddComponent_mul_cos_eq_zero {φInv : ℝ → ℝ}
    (hcd : ContDiff ℝ 1 φInv)
    (hper : ∀ t : ℝ, φInv (t + 2 * Real.pi) = φInv t + 2 * Real.pi)
    (hsin : ∫ t in (0 : ℝ)..(2 * Real.pi), deriv φInv t * Real.sin t = 0) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), oddComponent φInv t * Real.cos t = 0 := by
  have hdiff : Differentiable ℝ φInv := hcd.differentiable one_ne_zero
  have hd_cont : Continuous (deriv φInv) := hcd.continuous_deriv le_rfl
  have hcont : Continuous φInv := hcd.continuous
  let h : ℝ → ℝ := fun t ↦ φInv t - t
  have hh_per : h (2 * Real.pi) = h 0 := by
    dsimp only [h]; have := hper 0; simp only [zero_add] at this; linarith
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := h) (u' := fun t ↦ deriv φInv t - 1)
    (v := Real.sin) (v' := Real.cos)
    (a := 0) (b := 2 * Real.pi)
    (fun t _ ↦ (hdiff t).hasDerivAt.sub (hasDerivAt_id' t))
    (fun t _ ↦ Real.hasDerivAt_sin t)
    ((hd_cont.sub continuous_const).intervalIntegrable _ _)
    (Real.continuous_cos.intervalIntegrable _ _)
  rw [Real.sin_two_pi, Real.sin_zero, hh_per] at hibp
  have hint_sin0 : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (Real.hasDerivAt_cos t).fun_neg.congr_deriv (neg_neg (Real.sin t)))
      (Real.continuous_sin.intervalIntegrable _ _),
      Real.cos_two_pi, Real.cos_zero, sub_self]
  have hint_h_cos : ∫ t in (0 : ℝ)..(2 * Real.pi), h t * Real.cos t = 0 := by
    have heq : (fun t ↦ (deriv φInv t - 1) * Real.sin t) =
        fun t ↦ deriv φInv t * Real.sin t - Real.sin t := by ext t; ring
    rw [heq, intervalIntegral.integral_sub
          (f := fun t ↦ deriv φInv t * Real.sin t) (g := Real.sin)
          ((hd_cont.mul Real.continuous_sin).intervalIntegrable _ _)
          (Real.continuous_sin.intervalIntegrable _ _),
        hsin, hint_sin0] at hibp
    linarith
  have hg_cont : Continuous (evenComponent φInv) := continuous_evenComponent_of_continuous hcont
  have hf_sub : ∀ t, oddComponent φInv t * Real.cos t =
      h t * Real.cos t - evenComponent φInv t * Real.cos t := fun t ↦ by
    dsimp only [h]
    have hsum := evenComponent_add_oddComponent φInv t
    have : oddComponent φInv t = φInv t - t - evenComponent φInv t := by linarith
    rw [this]; ring
  rw [intervalIntegral.integral_congr fun t _ ↦ hf_sub t,
    intervalIntegral.integral_sub
      (f := fun t ↦ h t * Real.cos t) (g := fun t ↦ evenComponent φInv t * Real.cos t)
      (((hcont.sub continuous_id).mul Real.continuous_cos).intervalIntegrable _ _)
      ((hg_cont.mul Real.continuous_cos).intervalIntegrable _ _),
    hint_h_cos, integral_pi_periodic_mul_cos_eq_zero hg_cont (evenComponent_add_pi hper), sub_zero]

/-! ### 3. Lemma 3.1: Upper Bound on the Total Variation of `f` -/

/-- Pointwise bound `|oddComponent φInv t| < π / 2` for a strictly increasing `2π`-shift map. -/
theorem abs_oddComponent_lt_pi_div_two {φInv : ℝ → ℝ}
    (hper : ∀ t : ℝ, φInv (t + 2 * Real.pi) = φInv t + 2 * Real.pi)
    (hpos : ∀ t : ℝ, 0 < deriv φInv t) (t : ℝ) :
    |oddComponent φInv t| < Real.pi / 2 := by
  have hmono : StrictMono φInv := strictMono_of_deriv_pos hpos
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h1 : φInv t < φInv (t + Real.pi) := hmono (by linarith)
  have h2 : φInv (t + Real.pi) < φInv t + 2 * Real.pi := by
    rw [← hper t]; exact hmono (by linarith)
  rw [oddComponent_eq_half_sub, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- The total variation of `oddComponent φInv` satisfies `totalVariation ≤ 2π`. -/
theorem upper_bound_variation_f {φInv : ℝ → ℝ}
    (hcd : ContDiff ℝ 1 φInv)
    (hper : ∀ t : ℝ, φInv (t + 2 * Real.pi) = φInv t + 2 * Real.pi)
    (hpos : ∀ t : ℝ, 0 < deriv φInv t) :
    totalVariation (oddComponent φInv) ≤ 2 * Real.pi := by
  have hdiff : Differentiable ℝ φInv := hcd.differentiable one_ne_zero
  have hd_cont : Continuous (deriv φInv) := hcd.continuous_deriv le_rfl
  have hg_deriv : ∀ t, HasDerivAt (evenComponent φInv)
      (((deriv φInv t - 1) + (deriv φInv (t + Real.pi) - 1)) / 2) t := fun t ↦ by
    rw [evenComponent_def]
    have h1 := (hdiff t).hasDerivAt.sub (hasDerivAt_id' t)
    have h2 := ((hdiff (t + Real.pi)).hasDerivAt.scomp t
      ((hasDerivAt_id' t).add_const Real.pi)).sub ((hasDerivAt_id' t).add_const Real.pi)
    rw [one_smul] at h2
    exact (h1.add h2).div_const 2
  have hf_deriv : ∀ t, HasDerivAt (oddComponent φInv)
      (((deriv φInv t - 1) - (deriv φInv (t + Real.pi) - 1)) / 2) t := fun t ↦ by
    rw [oddComponent_def]
    have h1 := (hdiff t).hasDerivAt.sub (hasDerivAt_id' t)
    have h2 := ((hdiff (t + Real.pi)).hasDerivAt.scomp t
      ((hasDerivAt_id' t).add_const Real.pi)).sub ((hasDerivAt_id' t).add_const Real.pi)
    rw [one_smul] at h2
    exact (h1.sub h2).div_const 2
  have hpt_le : ∀ t, |deriv (oddComponent φInv) t| ≤ 1 + deriv (evenComponent φInv) t := fun t ↦ by
    rw [(hf_deriv t).deriv, (hg_deriv t).deriv, abs_le]
    have hp1 : 0 < deriv φInv t := hpos t
    have hp2 : 0 < deriv φInv (t + Real.pi) := hpos (t + Real.pi)
    exact ⟨by linarith, by linarith⟩
  have hdg_cont : Continuous (deriv (evenComponent φInv)) := by
    have heq : deriv (evenComponent φInv) =
        fun t ↦ ((deriv φInv t - 1) + (deriv φInv (t + Real.pi) - 1)) / 2 :=
      funext fun t ↦ (hg_deriv t).deriv
    rw [heq]
    exact (((hd_cont.sub continuous_const).add
      ((hd_cont.comp (continuous_id.add continuous_const)).sub continuous_const)).div_const 2)
  have hdf_cont : Continuous (deriv (oddComponent φInv)) := by
    have heq : deriv (oddComponent φInv) =
        fun t ↦ ((deriv φInv t - 1) - (deriv φInv (t + Real.pi) - 1)) / 2 :=
      funext fun t ↦ (hf_deriv t).deriv
    rw [heq]
    exact (((hd_cont.sub continuous_const).sub
      ((hd_cont.comp (continuous_id.add continuous_const)).sub continuous_const)).div_const 2)
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [totalVariation_def]
  calc ∫ t in (0 : ℝ)..(2 * Real.pi), |deriv (oddComponent φInv) t|
      ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), (1 + deriv (evenComponent φInv) t) :=
        intervalIntegral.integral_mono_on h2pi_nn
          (hdf_cont.abs.intervalIntegrable _ _)
          ((continuous_const.add hdg_cont).intervalIntegrable _ _)
          fun t _ ↦ hpt_le t
    _ = (∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ)) +
          ∫ t in (0 : ℝ)..(2 * Real.pi), deriv (evenComponent φInv) t :=
        intervalIntegral.integral_add intervalIntegrable_const (hdg_cont.intervalIntegrable _ _)
    _ = 2 * Real.pi + (evenComponent φInv (2 * Real.pi) - evenComponent φInv 0) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t _ ↦ (hg_deriv t).congr_deriv (hg_deriv t).deriv.symm)
            (hdg_cont.intervalIntegrable _ _)]
    _ = 2 * Real.pi := by
        have hg_2pi : evenComponent φInv (2 * Real.pi) = evenComponent φInv 0 := by
          have h1 := evenComponent_add_pi hper Real.pi
          have h2 := evenComponent_add_pi hper 0
          rw [show Real.pi + Real.pi = 2 * Real.pi by ring] at h1
          rw [zero_add] at h2
          linarith
        rw [hg_2pi, sub_self, add_zero]

/-! ### 4. Critical Points, Critical Angles, and Lemma 3.3 -/

/-- Critical angles of `φ` are precisely the zeros of `oddComponent φInv`. -/
theorem isCriticalAngle_iff_oddComponent_eq_zero {φ φInv : ℝ → ℝ}
    (hright : ∀ t : ℝ, φ (φInv t) = t) (hleft : ∀ s : ℝ, φInv (φ s) = s) (t : ℝ) :
    IsCriticalAngle φ t ↔ oddComponent φInv t = 0 := by
  rw [isCriticalAngle_iff, oddComponent_eq_half_sub]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [isCriticalPoint_iff] at hs
    rw [hleft s, ← hs, hleft (s + Real.pi)]
    ring
  · intro h0
    refine ⟨φInv t, isCriticalPoint_iff.mpr ?_, hright t⟩
    have hdiff : φInv (t + Real.pi) = φInv t + Real.pi := by linarith
    rw [← hdiff, hright (t + Real.pi), hright t]

private lemma exists_zero_of_antiperiodic {f : ℝ → ℝ}
    (hf : Continuous f) (hanti : ∀ t, f (t + Real.pi) = -f t) (a : ℝ) :
    ∃ z ∈ Ico a (a + Real.pi), f z = 0 := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  rcases lt_trichotomy (f a) 0 with hneg | hzero | hpos
  · have hpos_b : 0 < f (a + Real.pi) := by rw [hanti a]; linarith
    obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc (by linarith : a ≤ a + Real.pi)
      hf.continuousOn ⟨hneg.le, hpos_b.le⟩
    have hne : z ≠ a + Real.pi := fun h ↦ by rw [h] at hz0; linarith
    exact ⟨z, ⟨hz_mem.1, lt_of_le_of_ne hz_mem.2 hne⟩, hz0⟩
  · exact ⟨a, ⟨le_rfl, by linarith⟩, hzero⟩
  · have hneg_b : f (a + Real.pi) < 0 := by rw [hanti a]; linarith
    obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' (by linarith : a ≤ a + Real.pi)
      hf.continuousOn ⟨hneg_b.le, hpos.le⟩
    have hne : z ≠ a + Real.pi := fun h ↦ by rw [h] at hz0; linarith
    exact ⟨z, ⟨hz_mem.1, lt_of_le_of_ne hz_mem.2 hne⟩, hz0⟩

private lemma integral_half_period_mul_sin_sub_eq_zero {f : ℝ → ℝ}
    (hf : Continuous f) (hanti : ∀ t, f (t + Real.pi) = -f t)
    (hsin : ∫ t in (0 : ℝ)..(2 * Real.pi), f t * Real.sin t = 0)
    (hcos : ∫ t in (0 : ℝ)..(2 * Real.pi), f t * Real.cos t = 0) (t₀ : ℝ) :
    ∫ t in t₀..(t₀ + Real.pi), f t * Real.sin (t - t₀) = 0 := by
  have hper : Function.Periodic (fun t ↦ f t * Real.sin (t - t₀)) (2 * Real.pi) := fun t ↦ by
    dsimp only
    have hf2 : f (t + 2 * Real.pi) = f t := by
      rw [show t + 2 * Real.pi = t + Real.pi + Real.pi by ring, hanti, hanti, neg_neg]
    have hs2 : Real.sin (t + 2 * Real.pi - t₀) = Real.sin (t - t₀) := by
      rw [show t + 2 * Real.pi - t₀ = (t - t₀) + 2 * Real.pi by ring, Real.sin_add_two_pi]
    rw [hf2, hs2]
  have h2pi0 : ∫ t in t₀..(t₀ + 2 * Real.pi), f t * Real.sin (t - t₀) = 0 := by
    rw [integral_periodic_shift hper t₀]
    have hexp : ∀ t, f t * Real.sin (t - t₀) =
        Real.cos t₀ * (f t * Real.sin t) - Real.sin t₀ * (f t * Real.cos t) := fun t ↦ by
      rw [Real.sin_sub]; ring
    rw [intervalIntegral.integral_congr fun t _ ↦ hexp t,
      intervalIntegral.integral_sub
        (f := fun t ↦ Real.cos t₀ * (f t * Real.sin t))
        (g := fun t ↦ Real.sin t₀ * (f t * Real.cos t))
        (((hf.mul Real.continuous_sin).const_mul _).intervalIntegrable _ _)
        (((hf.mul Real.continuous_cos).const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hsin, hcos, mul_zero, mul_zero, sub_zero]
  have h1 : IntervalIntegrable (fun t ↦ f t * Real.sin (t - t₀)) volume t₀ (t₀ + Real.pi) :=
    (hf.mul (Real.continuous_sin.comp (continuous_id.sub continuous_const))).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t ↦ f t * Real.sin (t - t₀)) volume
      (t₀ + Real.pi) (t₀ + 2 * Real.pi) :=
    (hf.mul (Real.continuous_sin.comp (continuous_id.sub continuous_const))).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2] at h2pi0
  have hcomp := intervalIntegral.integral_comp_add_right
    (fun t ↦ f t * Real.sin (t - t₀)) Real.pi (a := t₀) (b := t₀ + Real.pi)
  rw [show t₀ + Real.pi + Real.pi = t₀ + 2 * Real.pi by ring] at hcomp
  have heq : (fun t ↦ f (t + Real.pi) * Real.sin (t + Real.pi - t₀)) =
      fun t ↦ f t * Real.sin (t - t₀) := by
    ext t
    rw [hanti t, show t + Real.pi - t₀ = (t - t₀) + Real.pi by ring, Real.sin_add_pi]
    ring
  rw [← hcomp, heq] at h2pi0
  linarith

private lemma not_exists_strict_sign_on_half_period_except_one {f : ℝ → ℝ}
    (hf : Continuous f) (hanti : ∀ t, f (t + Real.pi) = -f t)
    (hsin : ∫ t in (0 : ℝ)..(2 * Real.pi), f t * Real.sin t = 0)
    (hcos : ∫ t in (0 : ℝ)..(2 * Real.pi), f t * Real.cos t = 0)
    (t₀ z : ℝ) (hz : f z = 0)
    (hsign : (∀ t ∈ Ioo t₀ (t₀ + Real.pi), t ≠ z → 0 < f t) ∨
      (∀ t ∈ Ioo t₀ (t₀ + Real.pi), t ≠ z → f t < 0)) : False := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hint0 := integral_half_period_mul_sin_sub_eq_zero hf hanti hsin hcos t₀
  have hsin_pos : ∀ t ∈ Ioo t₀ (t₀ + Real.pi), 0 < Real.sin (t - t₀) := fun t ht ↦
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  obtain ⟨w, hw_mem, hw_ne⟩ : ∃ w ∈ Ioo t₀ (t₀ + Real.pi), w ≠ z := by
    by_cases hmid : t₀ + Real.pi / 2 = z
    · exact ⟨t₀ + Real.pi / 4, ⟨by linarith, by linarith⟩, by linarith⟩
    · exact ⟨t₀ + Real.pi / 2, ⟨by linarith, by linarith⟩, hmid⟩
  have hcont_prod : Continuous (fun t ↦ f t * Real.sin (t - t₀)) :=
    hf.mul (Real.continuous_sin.comp (continuous_id.sub continuous_const))
  rcases hsign with hpos | hneg
  · have hpos_int := intervalIntegral.integral_pos (by linarith : t₀ < t₀ + Real.pi)
      hcont_prod.continuousOn
      (fun t ht ↦ by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · simp
        · by_cases htz : t = z
          · rw [htz, hz, zero_mul]
          · exact mul_nonneg (hpos t ⟨ht.1, hlt⟩ htz).le (hsin_pos t ⟨ht.1, hlt⟩).le)
      ⟨w, Ioo_subset_Icc_self hw_mem, mul_pos (hpos w hw_mem hw_ne) (hsin_pos w hw_mem)⟩
    linarith
  · have hpos_int := intervalIntegral.integral_pos (f := fun t ↦ -(f t * Real.sin (t - t₀)))
      (by linarith : t₀ < t₀ + Real.pi) hcont_prod.neg.continuousOn
      (fun t ht ↦ by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · simp
        · by_cases htz : t = z
          · simp [htz, hz]
          · have hm := mul_neg_of_neg_of_pos (hneg t ⟨ht.1, hlt⟩ htz) (hsin_pos t ⟨ht.1, hlt⟩)
            linarith)
      ⟨w, Ioo_subset_Icc_self hw_mem, by
        have hm := mul_neg_of_neg_of_pos (hneg w hw_mem hw_ne) (hsin_pos w hw_mem)
        linarith⟩
    rw [intervalIntegral.integral_neg] at hpos_int
    linarith

private lemma no_zero_implies_strict_sign_Ioo {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hno : ∀ t ∈ Ioo a b, f t ≠ 0) :
    (∀ t ∈ Ioo a b, 0 < f t) ∨ (∀ t ∈ Ioo a b, f t < 0) := by
  by_cases hemp : (Ioo a b).Nonempty
  · obtain ⟨c, hc⟩ := hemp
    rcases lt_or_gt_of_ne (hno c hc) with hnegc | hposc
    · right
      intro t ht
      by_contra hge
      have hle : 0 ≤ f t := not_lt.mp hge
      rcases le_total c t with hct | htc
      · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hct hf.continuousOn ⟨hnegc.le, hle⟩
        exact hno w ⟨hc.1.trans_le hw.1, hw.2.trans_lt ht.2⟩ hw0
      · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' htc hf.continuousOn ⟨hnegc.le, hle⟩
        exact hno w ⟨ht.1.trans_le hw.1, hw.2.trans_lt hc.2⟩ hw0
    · left
      intro t ht
      by_contra hle
      have hge : f t ≤ 0 := not_lt.mp hle
      rcases le_total c t with hct | htc
      · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hct hf.continuousOn ⟨hge, hposc.le⟩
        exact hno w ⟨hc.1.trans_le hw.1, hw.2.trans_lt ht.2⟩ hw0
      · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc htc hf.continuousOn ⟨hge, hposc.le⟩
        exact hno w ⟨ht.1.trans_le hw.1, hw.2.trans_lt hc.2⟩ hw0
  · left
    intro t ht
    exact False.elim (hemp ⟨t, ht⟩)

/-- Any continuous `π`-anti-periodic function orthogonal to `sin t` and `cos t` has at least
three distinct zeros in `[a, a + π)` for every `a : ℝ`. -/
theorem exists_three_zeros_of_antiperiodic_fourier {f : ℝ → ℝ}
    (hf : Continuous f) (hanti : ∀ t : ℝ, f (t + Real.pi) = -f t)
    (hsin : ∫ t in (0 : ℝ)..(2 * Real.pi), f t * Real.sin t = 0)
    (hcos : ∫ t in (0 : ℝ)..(2 * Real.pi), f t * Real.cos t = 0) (a : ℝ) :
    ∃ t₁ t₂ t₃ : ℝ,
      t₁ ∈ Ico a (a + Real.pi) ∧
      t₂ ∈ Ico a (a + Real.pi) ∧
      t₃ ∈ Ico a (a + Real.pi) ∧
      t₁ < t₂ ∧ t₂ < t₃ ∧
      f t₁ = 0 ∧ f t₂ = 0 ∧ f t₃ = 0 := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  obtain ⟨z₁, hz₁_mem, hz₁⟩ := exists_zero_of_antiperiodic hf hanti a
  have hz₁_pi : f (z₁ + Real.pi) = 0 := by rw [hanti z₁, hz₁, neg_zero]
  by_cases h2 : ∃ z₂ ∈ Ioo z₁ (z₁ + Real.pi), f z₂ = 0
  · obtain ⟨z₂, hz₂_mem, hz₂⟩ := h2
    by_cases h3 : ∃ z₃ ∈ Ioo z₁ (z₁ + Real.pi), z₃ ≠ z₂ ∧ f z₃ = 0
    · obtain ⟨z₃, hz₃_mem, hne23, hz₃⟩ := h3
      let fold : ℝ → ℝ := fun t ↦ if t < a + Real.pi then t else t - Real.pi
      have hfold_mem : ∀ t ∈ Ico z₁ (z₁ + Real.pi), fold t ∈ Ico a (a + Real.pi) := fun t ht ↦ by
        dsimp only [fold]; split_ifs with hlt
        · exact ⟨hz₁_mem.1.trans ht.1, hlt⟩
        · exact ⟨by linarith [not_lt.mp hlt], by linarith [ht.2, hz₁_mem.2]⟩
      have hfold_zero : ∀ t, f t = 0 → f (fold t) = 0 := fun t ht ↦ by
        dsimp only [fold]; split_ifs with hlt
        · exact ht
        · have h1 := hanti (t - Real.pi); rw [sub_add_cancel] at h1; linarith
      have hfold_inj : ∀ x ∈ Ico z₁ (z₁ + Real.pi), ∀ y ∈ Ico z₁ (z₁ + Real.pi),
          fold x = fold y → x = y := fun x hx y hy hxy ↦ by
        dsimp only [fold] at hxy; split_ifs at hxy with hx1 hy1 hy2
        · exact hxy
        · exfalso; linarith [hx.1, hy.2, hxy]
        · exfalso; linarith [hy.1, hx.2, hxy]
        · linarith
      set u₁ := fold z₁; set u₂ := fold z₂; set u₃ := fold z₃
      have hu₁_mem := hfold_mem z₁ ⟨le_rfl, by linarith [Real.pi_pos]⟩
      have hu₂_mem := hfold_mem z₂ ⟨hz₂_mem.1.le, hz₂_mem.2⟩
      have hu₃_mem := hfold_mem z₃ ⟨hz₃_mem.1.le, hz₃_mem.2⟩
      have hne12 : u₁ ≠ u₂ := fun h ↦ hz₂_mem.1.ne (hfold_inj z₁ ⟨le_rfl, by linarith [Real.pi_pos]⟩
        z₂ ⟨hz₂_mem.1.le, hz₂_mem.2⟩ h)
      have hne13 : u₁ ≠ u₃ := fun h ↦ hz₃_mem.1.ne (hfold_inj z₁ ⟨le_rfl, by linarith [Real.pi_pos]⟩
        z₃ ⟨hz₃_mem.1.le, hz₃_mem.2⟩ h)
      have hne23' : u₂ ≠ u₃ := fun h ↦ hne23 (hfold_inj z₂ ⟨hz₂_mem.1.le, hz₂_mem.2⟩ z₃
        ⟨hz₃_mem.1.le, hz₃_mem.2⟩ h).symm
      have hu₁0 := hfold_zero z₁ hz₁; have hu₂0 := hfold_zero z₂ hz₂; have hu₃0 := hfold_zero z₃ hz₃
      rcases lt_or_gt_of_ne hne12 with h12 | h21
      · rcases lt_or_gt_of_ne hne23' with h23 | h32
        · exact ⟨u₁, u₂, u₃, hu₁_mem, hu₂_mem, hu₃_mem, h12, h23, hu₁0, hu₂0, hu₃0⟩
        · rcases lt_or_gt_of_ne hne13 with h13 | h31
          · exact ⟨u₁, u₃, u₂, hu₁_mem, hu₃_mem, hu₂_mem, h13, h32, hu₁0, hu₃0, hu₂0⟩
          · exact ⟨u₃, u₁, u₂, hu₃_mem, hu₁_mem, hu₂_mem, h31, h12, hu₃0, hu₁0, hu₂0⟩
      · rcases lt_or_gt_of_ne hne13 with h13 | h31
        · exact ⟨u₂, u₁, u₃, hu₂_mem, hu₁_mem, hu₃_mem, h21, h13, hu₂0, hu₁0, hu₃0⟩
        · rcases lt_or_gt_of_ne hne23' with h23 | h32
          · exact ⟨u₂, u₃, u₁, hu₂_mem, hu₃_mem, hu₁_mem, h23, h31, hu₂0, hu₃0, hu₁0⟩
          · exact ⟨u₃, u₂, u₁, hu₃_mem, hu₂_mem, hu₁_mem, h32, h21, hu₃0, hu₂0, hu₁0⟩
    · exfalso
      push Not at h3
      have hsign_L := no_zero_implies_strict_sign_Ioo hf (a := z₁) (b := z₂)
        fun t ht ↦ h3 t ⟨ht.1, ht.2.trans hz₂_mem.2⟩ ht.2.ne
      have hsign_R := no_zero_implies_strict_sign_Ioo hf (a := z₂) (b := z₁ + Real.pi)
        fun t ht ↦ h3 t ⟨hz₂_mem.1.trans ht.1, ht.2⟩ ht.1.ne'
      rcases hsign_L with hposL | hnegL
      · rcases hsign_R with hposR | hnegR
        · exact not_exists_strict_sign_on_half_period_except_one hf hanti hsin hcos
            z₁ z₂ hz₂ (Or.inl fun t ht hne ↦
              (lt_or_gt_of_ne hne).elim (fun h ↦ hposL t ⟨ht.1, h⟩) (fun h ↦ hposR t ⟨h, ht.2⟩))
        · exact not_exists_strict_sign_on_half_period_except_one hf hanti hsin hcos
            z₂ (z₁ + Real.pi) hz₁_pi (Or.inr fun t ht hne ↦
              (lt_or_gt_of_ne hne).elim (fun h ↦ hnegR t ⟨ht.1, h⟩) fun h ↦ by
                have heq := hanti (t - Real.pi); rw [sub_add_cancel] at heq
                linarith [hposL (t - Real.pi) ⟨by linarith [ht.1], by linarith [ht.2]⟩])
      · rcases hsign_R with hposR | hnegR
        · exact not_exists_strict_sign_on_half_period_except_one hf hanti hsin hcos
            z₂ (z₁ + Real.pi) hz₁_pi (Or.inl fun t ht hne ↦
              (lt_or_gt_of_ne hne).elim (fun h ↦ hposR t ⟨ht.1, h⟩) fun h ↦ by
                have heq := hanti (t - Real.pi); rw [sub_add_cancel] at heq
                linarith [hnegL (t - Real.pi) ⟨by linarith [ht.1], by linarith [ht.2]⟩])
        · exact not_exists_strict_sign_on_half_period_except_one hf hanti hsin hcos
            z₁ z₂ hz₂ (Or.inr fun t ht hne ↦
              (lt_or_gt_of_ne hne).elim (fun h ↦ hnegL t ⟨ht.1, h⟩) (fun h ↦ hnegR t ⟨h, ht.2⟩))
  · exfalso
    push Not at h2
    rcases no_zero_implies_strict_sign_Ioo hf h2 with hpos | hneg
    · exact not_exists_strict_sign_on_half_period_except_one hf hanti hsin hcos
        z₁ z₁ hz₁ (Or.inl fun t ht _ ↦ hpos t ht)
    · exact not_exists_strict_sign_on_half_period_except_one hf hanti hsin hcos
        z₁ z₁ hz₁ (Or.inr fun t ht _ ↦ hneg t ht)

/-- Every oriented tangent-angle map `IsTangentAngle φ` has at least three distinct critical
angles in `[a, a + π)` for every `a : ℝ`. -/
theorem at_least_three_critical_angles_in_half_period {φ : ℝ → ℝ}
    (hφ : IsTangentAngle φ) (a : ℝ) :
    ∃ t₁ t₂ t₃ : ℝ,
      t₁ ∈ Ico a (a + Real.pi) ∧
      t₂ ∈ Ico a (a + Real.pi) ∧
      t₃ ∈ Ico a (a + Real.pi) ∧
      t₁ < t₂ ∧ t₂ < t₃ ∧
      IsCriticalAngle φ t₁ ∧ IsCriticalAngle φ t₂ ∧ IsCriticalAngle φ t₃ := by
  obtain ⟨φInv, hcd_inv, hright, hleft, hper_inv, _, hsin_inv, hcos_inv⟩ := hφ.exists_inv
  have hf_cont : Continuous (oddComponent φInv) := by
    rw [oddComponent_def]
    have hc := hcd_inv.continuous
    exact (((hc.sub continuous_id).sub
      ((hc.comp (continuous_id.add continuous_const)).sub
        (continuous_id.add continuous_const))).div_const 2)
  obtain ⟨t₁, t₂, t₃, hm1, hm2, hm3, h12, h23, hz1, hz2, hz3⟩ :=
    exists_three_zeros_of_antiperiodic_fourier hf_cont (oddComponent_add_pi hper_inv)
      (integral_oddComponent_mul_sin_eq_zero hcd_inv hper_inv hcos_inv)
      (integral_oddComponent_mul_cos_eq_zero hcd_inv hper_inv hsin_inv) a
  exact ⟨t₁, t₂, t₃, hm1, hm2, hm3, h12, h23,
    (isCriticalAngle_iff_oddComponent_eq_zero hright hleft t₁).mpr hz1,
    (isCriticalAngle_iff_oddComponent_eq_zero hright hleft t₂).mpr hz2,
    (isCriticalAngle_iff_oddComponent_eq_zero hright hleft t₃).mpr hz3⟩

private lemma isCriticalPoint_add_int_mul_pi {φ : ℝ → ℝ}
    (hper : ∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi)
    {s : ℝ} (hs : IsCriticalPoint φ s) (k : ℤ) :
    IsCriticalPoint φ (s + (k : ℝ) * Real.pi) ∧
      φ (s + (k : ℝ) * Real.pi) = φ s + (k : ℝ) * Real.pi := by
  have hstep1 : ∀ x, IsCriticalPoint φ x → IsCriticalPoint φ (x + Real.pi) := fun x hx ↦ by
    rw [isCriticalPoint_iff] at hx ⊢
    rw [show x + Real.pi + Real.pi = x + 2 * Real.pi by ring, hper x, hx]; ring
  have hstep_neg1 : ∀ x, IsCriticalPoint φ x → IsCriticalPoint φ (x - Real.pi) := fun x hx ↦ by
    rw [isCriticalPoint_iff] at hx ⊢
    have h := hper (x - Real.pi)
    rw [show x - Real.pi + 2 * Real.pi = x - Real.pi + Real.pi + Real.pi by ring,
      sub_add_cancel, hx] at h
    rw [sub_add_cancel]
    linarith
  induction k using Int.induction_on with
  | zero => simpa using hs
  | succ k ih =>
    push_cast at ih ⊢
    rw [show s + ((k : ℝ) + 1) * Real.pi = s + (k : ℝ) * Real.pi + Real.pi by ring]
    refine ⟨hstep1 _ ih.1, ?_⟩
    rw [isCriticalPoint_iff.mp ih.1, ih.2]; ring
  | pred k ih =>
    push_cast at ih ⊢
    rw [show s + (-(k : ℝ) - 1) * Real.pi = s + -(k : ℝ) * Real.pi - Real.pi by ring]
    refine ⟨hstep_neg1 _ ih.1, ?_⟩
    have hprev := isCriticalPoint_iff.mp (hstep_neg1 _ ih.1)
    rw [sub_add_cancel] at hprev
    linarith [ih.2]

/-- Every oriented tangent-angle map `IsTangentAngle φ` has at least six distinct critical
points in `[0, 2π)`. -/
theorem at_least_six_critical_points {φ : ℝ → ℝ} (hφ : IsTangentAngle φ) :
    ∃ S : Finset ℝ,
      6 ≤ S.card ∧ (∀ s ∈ S, s ∈ Ico (0 : ℝ) (2 * Real.pi) ∧ IsCriticalPoint φ s) := by
  obtain ⟨_, hper_φ, _, _, _⟩ := isTangentAngle_iff.mp hφ
  obtain ⟨t₁, t₂, t₃, hm1, hm2, hm3, h12, h23, hc1, hc2, hc3⟩ :=
    at_least_three_critical_angles_in_half_period hφ (φ 0)
  rw [isCriticalAngle_iff] at hc1 hc2 hc3
  obtain ⟨s₁, hcp1, hφs1⟩ := hc1
  obtain ⟨s₂, hcp2, hφs2⟩ := hc2
  obtain ⟨s₃, hcp3, hφs3⟩ := hc3
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  let red : ℝ → ℝ := fun s ↦ s - (⌊s / Real.pi⌋ : ℝ) * Real.pi
  have hred_mem : ∀ s, red s ∈ Ico (0 : ℝ) Real.pi := fun s ↦ by
    have h2 : s / Real.pi < (⌊s / Real.pi⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    rw [div_lt_iff₀ hpi] at h2
    exact ⟨(mod_pi_mem_Icc_zero_pi s).1, by dsimp only [red]; linarith⟩
  have hred_cp : ∀ s, IsCriticalPoint φ s → IsCriticalPoint φ (red s) := fun s hs ↦ by
    have h := (isCriticalPoint_add_int_mul_pi hper_φ hs (-⌊s / Real.pi⌋)).1
    rwa [show s + ((-⌊s / Real.pi⌋ : ℤ) : ℝ) * Real.pi = red s by dsimp only [red]; push_cast; ring]
      at h
  have hred_ne : ∀ a b, IsCriticalPoint φ a → IsCriticalPoint φ b →
      φ a ∈ Ico (φ 0) (φ 0 + Real.pi) → φ b ∈ Ico (φ 0) (φ 0 + Real.pi) →
      φ a ≠ φ b → red a ≠ red b := by
    intro a b ha hb hφa hφb hne heq
    have ha_eq : a = b + ((⌊a / Real.pi⌋ - ⌊b / Real.pi⌋ : ℤ) : ℝ) * Real.pi := by
      dsimp only [red] at heq; push_cast; linarith
    have hφ_eq := (isCriticalPoint_add_int_mul_pi hper_φ hb (⌊a / Real.pi⌋ - ⌊b / Real.pi⌋)).2
    rw [← ha_eq] at hφ_eq
    have hk_ne : (⌊a / Real.pi⌋ - ⌊b / Real.pi⌋ : ℤ) ≠ 0 := fun hk0 ↦ by
      rw [hk0, Int.cast_zero, zero_mul, add_zero] at hφ_eq; exact hne hφ_eq
    have habs_k : (1 : ℝ) ≤ |((⌊a / Real.pi⌋ - ⌊b / Real.pi⌋ : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk_ne
    have habs_φ : Real.pi ≤ |φ a - φ b| := by
      rw [show φ a - φ b = ((⌊a / Real.pi⌋ - ⌊b / Real.pi⌋ : ℤ) : ℝ) * Real.pi by linarith,
        abs_mul, abs_of_pos hpi]
      nlinarith
    have hlt_φ : |φ a - φ b| < Real.pi :=
      abs_lt.mpr ⟨by linarith [hφa.1, hφb.2], by linarith [hφa.2, hφb.1]⟩
    linarith
  set u₁ := red s₁; set u₂ := red s₂; set u₃ := red s₃
  have hu₁_mem := hred_mem s₁; have hu₂_mem := hred_mem s₂; have hu₃_mem := hred_mem s₃
  have hne12 : u₁ ≠ u₂ := hred_ne s₁ s₂ hcp1 hcp2 (hφs1 ▸ hm1) (hφs2 ▸ hm2) (by linarith)
  have hne13 : u₁ ≠ u₃ := hred_ne s₁ s₃ hcp1 hcp3 (hφs1 ▸ hm1) (hφs3 ▸ hm3) (by linarith)
  have hne23 : u₂ ≠ u₃ := hred_ne s₂ s₃ hcp2 hcp3 (hφs2 ▸ hm2) (hφs3 ▸ hm3) (by linarith)
  have hcp_shift : ∀ s, IsCriticalPoint φ s → IsCriticalPoint φ (s + Real.pi) := fun s hs ↦ by
    simpa using (isCriticalPoint_add_int_mul_pi hper_φ hs 1).1
  let S : Finset ℝ := {u₁, u₂, u₃, u₁ + Real.pi, u₂ + Real.pi, u₃ + Real.pi}
  have hcard : S.card = 6 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton]
    all_goals push Not
    all_goals repeat' constructor
    all_goals first | exact hne12 | exact hne13 | exact hne23 |
      exact fun h ↦ hne12 (add_right_cancel h) |
      exact fun h ↦ hne13 (add_right_cancel h) |
      exact fun h ↦ hne23 (add_right_cancel h) |
      linarith [hu₁_mem.1, hu₁_mem.2, hu₂_mem.1, hu₂_mem.2, hu₃_mem.1, hu₃_mem.2]
  refine ⟨S, by omega, fun s hs ↦ ?_⟩
  dsimp only [S] at hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨hu₁_mem.1, by linarith [hu₁_mem.2]⟩, hred_cp s₁ hcp1⟩
  · exact ⟨⟨hu₂_mem.1, by linarith [hu₂_mem.2]⟩, hred_cp s₂ hcp2⟩
  · exact ⟨⟨hu₃_mem.1, by linarith [hu₃_mem.2]⟩, hred_cp s₃ hcp3⟩
  · exact ⟨⟨by linarith [hu₁_mem.1], by linarith [hu₁_mem.2]⟩, hcp_shift u₁ (hred_cp s₁ hcp1)⟩
  · exact ⟨⟨by linarith [hu₂_mem.1], by linarith [hu₂_mem.2]⟩, hcp_shift u₂ (hred_cp s₂ hcp2)⟩
  · exact ⟨⟨by linarith [hu₃_mem.1], by linarith [hu₃_mem.2]⟩, hcp_shift u₃ (hred_cp s₃ hcp3)⟩

/-! ### 5. Lemma 3.4: Wirtinger Lower Bound on the Energy Projection `I(t)` -/

private lemma periodic_coordX {φ ψ : ℝ → ℝ}
    (hφ : ∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi)
    (hψ : Function.Periodic ψ (2 * Real.pi)) :
    Function.Periodic (coordX φ ψ) (2 * Real.pi) := fun s ↦ by
  rw [coordX_apply, coordX_apply, hψ s, hφ s, Real.cos_add_two_pi]

private lemma periodic_coordY {φ ψ : ℝ → ℝ}
    (hφ : ∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi)
    (hψ : Function.Periodic ψ (2 * Real.pi)) :
    Function.Periodic (coordY φ ψ) (2 * Real.pi) := fun s ↦ by
  rw [coordY_apply, coordY_apply, hψ s, hφ s, Real.sin_add_two_pi]

private lemma contDiff_coordX {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ) :
    ContDiff ℝ 1 (coordX φ ψ) := by
  rw [coordX_def]; exact hψ.mul (Real.contDiff_cos.comp hφ)

private lemma contDiff_coordY {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ) :
    ContDiff ℝ 1 (coordY φ ψ) := by
  rw [coordY_def]; exact hψ.mul (Real.contDiff_sin.comp hφ)

/-- Strict positivity of `∫_0^{2π} h_t(s)^2 ds` for `IsTangentAngle φ` and positive `ψ`. -/
theorem projH_sq_integral_pos {φ ψ : ℝ → ℝ}
    (hφ : IsTangentAngle φ) (hψ_cont : Continuous ψ) (hψ_pos : ∀ s : ℝ, 0 < ψ s) (t : ℝ) :
    0 < ∫ s in (0 : ℝ)..(2 * Real.pi), projH (coordX φ ψ) (coordY φ ψ) t s ^ 2 := by
  obtain ⟨hcd_φ, hper_φ, _, _, _⟩ := isTangentAngle_iff.mp hφ
  have hcont_φ : Continuous φ := hcd_φ.continuous
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hcont_h : Continuous (projH (coordX φ ψ) (coordY φ ψ) t) := by
    have heq : projH (coordX φ ψ) (coordY φ ψ) t = fun s ↦ ψ s * Real.sin (t - φ s) :=
      funext (projH_coordX_coordY φ ψ t)
    rw [heq]; exact hψ_cont.mul (Real.continuous_sin.comp (continuous_const.sub hcont_φ))
  have hex : ∃ s₀ ∈ Ioo (0 : ℝ) (2 * Real.pi), projH (coordX φ ψ) (coordY φ ψ) t s₀ ≠ 0 := by
    by_cases hsin0 : Real.sin (t - φ 0) = 0
    · by_cases hsinpi : Real.sin (t - φ Real.pi) = 0
      · have hmono : StrictMono φ := isTangentAngle_strictMono hφ
        have hlt1 : φ 0 < φ Real.pi := hmono hpi
        have hlt2 : φ Real.pi < φ 0 + 2 * Real.pi := by
          rw [← hper_φ 0, zero_add]; exact hmono (by linarith)
        rw [Real.sin_eq_zero_iff] at hsin0 hsinpi
        obtain ⟨k₀, hk₀⟩ := hsin0; obtain ⟨k₁, hk₁⟩ := hsinpi
        have hdiff_k : ((k₀ - k₁ : ℤ) : ℝ) * Real.pi = φ Real.pi - φ 0 := by push_cast; linarith
        have hk_int : k₀ - k₁ = 1 := by
          have hpos_k : (0 : ℤ) < k₀ - k₁ := Int.cast_pos.mp
            (pos_of_mul_pos_left (by linarith : (0 : ℝ) < ((k₀ - k₁ : ℤ) : ℝ) * Real.pi) hpi.le)
          have hlt_k : k₀ - k₁ < 2 := Int.cast_lt.mp (lt_of_mul_lt_mul_right
            (by linarith : ((k₀ - k₁ : ℤ) : ℝ) * Real.pi < (2 : ℝ) * Real.pi) hpi.le)
          omega
        have hk_r : ((k₀ - k₁ : ℤ) : ℝ) = 1 := by exact_mod_cast hk_int
        rw [hk_r] at hdiff_k
        have hmid_lt1 : φ 0 < φ (Real.pi / 2) := hmono (by linarith)
        have hmid_lt2 : φ (Real.pi / 2) < φ Real.pi := hmono (by linarith)
        refine ⟨Real.pi / 2, ⟨by linarith, by linarith⟩, ?_⟩
        rw [projH_coordX_coordY]
        refine mul_ne_zero (hψ_pos _).ne' fun h0 ↦ ?_
        rw [Real.sin_eq_zero_iff] at h0; obtain ⟨m, hm⟩ := h0
        have hm_r : ((k₀ - m : ℤ) : ℝ) * Real.pi = φ (Real.pi / 2) - φ 0 := by
          calc ((k₀ - m : ℤ) : ℝ) * Real.pi = (k₀ : ℝ) * Real.pi - (m : ℝ) * Real.pi := by
                push_cast; ring
            _ = φ (Real.pi / 2) - φ 0 := by linarith
        have hm_pos : (0 : ℤ) < k₀ - m := Int.cast_pos.mp
          (pos_of_mul_pos_left (by linarith [hmid_lt1, hm_r] :
            (0 : ℝ) < ((k₀ - m : ℤ) : ℝ) * Real.pi) hpi.le)
        have hm_lt : k₀ - m < 1 := by
          have h1 : ((k₀ - m : ℤ) : ℝ) * Real.pi < ((1 : ℤ) : ℝ) * Real.pi := by
            rw [Int.cast_one]; linarith [hdiff_k, hmid_lt2, hm_r]
          exact Int.cast_lt.mp (lt_of_mul_lt_mul_right h1 hpi.le)
        omega
      · refine ⟨Real.pi, ⟨hpi, by linarith⟩, ?_⟩
        rw [projH_coordX_coordY]; exact mul_ne_zero (hψ_pos Real.pi).ne' hsinpi
    · have hne0 : projH (coordX φ ψ) (coordY φ ψ) t 0 ≠ 0 := by
        rw [projH_coordX_coordY]; exact mul_ne_zero (hψ_pos 0).ne' hsin0
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_h.continuousAt
        (|projH (coordX φ ψ) (coordY φ ψ) t 0| / 2) (half_pos (abs_pos.mpr hne0))
      set s₀ : ℝ := min (δ / 2) Real.pi
      have hs₀_pos : 0 < s₀ := lt_min (half_pos hδ_pos) hpi
      have hs₀_lt : s₀ < 2 * Real.pi := (min_le_right _ _).trans_lt (by linarith)
      have hdist : dist s₀ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs₀_pos]
        exact (min_le_left _ _).trans_lt (by linarith)
      have hclose := hδ hdist
      rw [Real.dist_eq] at hclose
      refine ⟨s₀, ⟨hs₀_pos, hs₀_lt⟩, fun h0 ↦ ?_⟩
      rw [h0, zero_sub, abs_neg] at hclose
      linarith [abs_pos.mpr hne0]
  obtain ⟨s₀, hs₀_mem, hs₀_ne⟩ := hex
  exact intervalIntegral.integral_pos h2pi (hcont_h.pow 2).continuousOn
    (fun s _ ↦ sq_nonneg _) ⟨s₀, Ioo_subset_Icc_self hs₀_mem, sq_pos_of_ne_zero hs₀_ne⟩

/-- Wirtinger lower bound on the energy projection: `I(t) ≥ (1 + 2 |f(t)| / π) ^ (-2 : ℤ)` for
all `t : ℝ`, where `f = oddComponent φInv`. -/
theorem bound_on_I_from_f {φ φInv ψ : ℝ → ℝ}
    (hφ : IsTangentAngle φ) (hright : ∀ t : ℝ, φ (φInv t) = t)
    (hper_inv : ∀ t : ℝ, φInv (t + 2 * Real.pi) = φInv t + 2 * Real.pi)
    (hpos_inv : ∀ t : ℝ, 0 < deriv φInv t)
    (hψ : ContDiff ℝ 1 ψ) (hψ_per : Function.Periodic ψ (2 * Real.pi))
    (hψ_pos : ∀ s : ℝ, 0 < ψ s) (t : ℝ) :
    (1 + 2 * |oddComponent φInv t| / Real.pi) ^ (-2 : ℤ) ≤
      energyProj (coordX φ ψ) (coordY φ ψ) t := by
  obtain ⟨hcd_φ, hper_φ, _, _, _⟩ := isTangentAngle_iff.mp hφ
  have hφ1 : ContDiff ℝ 1 φ := hcd_φ.of_le (by norm_num)
  have hx_cd : ContDiff ℝ 1 (coordX φ ψ) := contDiff_coordX hφ1 hψ
  have hy_cd : ContDiff ℝ 1 (coordY φ ψ) := contDiff_coordY hφ1 hψ
  have hx_per : Function.Periodic (coordX φ ψ) (2 * Real.pi) := periodic_coordX hper_φ hψ_per
  have hy_per : Function.Periodic (coordY φ ψ) (2 * Real.pi) := periodic_coordY hper_φ hψ_per
  let h : ℝ → ℝ := projH (coordX φ ψ) (coordY φ ψ) t
  have hh_cd : ContDiff ℝ 1 h := by
    dsimp only [h]; rw [projH_def]; exact (hx_cd.mul contDiff_const).sub (hy_cd.mul contDiff_const)
  have hh_per : Function.Periodic h (2 * Real.pi) := fun s ↦ by
    dsimp only [h]; rw [projH_apply, projH_apply, hx_per s, hy_per s]
  have hdh_per : Function.Periodic (deriv h) (2 * Real.pi) :=
    periodic_deriv_of_diff (hh_cd.differentiable one_ne_zero) hh_per
  set a : ℝ := φInv t; set b : ℝ := φInv (t + Real.pi); set c : ℝ := φInv t + 2 * Real.pi
  have hmono_inv : StrictMono φInv := strictMono_of_deriv_pos hpos_inv
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hab : a < b := hmono_inv (by linarith)
  have hbc : b < c := by dsimp only [b, c]; rw [← hper_inv t]; exact hmono_inv (by linarith)
  have hha : h a = 0 := by
    dsimp only [h, a]; rw [projH_coordX_coordY, hright t, sub_self, Real.sin_zero, mul_zero]
  have hhb : h b = 0 := by
    dsimp only [h, b]; rw [projH_coordX_coordY, hright (t + Real.pi),
      show t - (t + Real.pi) = -Real.pi by ring, Real.sin_neg, Real.sin_pi, neg_zero, mul_zero]
  have hhc : h c = 0 := by change h (a + 2 * Real.pi) = 0; rw [hh_per a]; exact hha
  have hw1 := TauCeti.integral_sq_le_wirtinger_of_contDiffOn hab hh_cd.contDiffOn hha hhb
  have hw2 := TauCeti.integral_sq_le_wirtinger_of_contDiffOn hbc hh_cd.contDiffOn hhb hhc
  set M : ℝ := 1 + 2 * |oddComponent φInv t| / Real.pi
  have hM_mul : M * Real.pi = Real.pi + 2 * |oddComponent φInv t| := by
    dsimp only [M]; field_simp [hpi.ne']
  have hlen1 : (b - a) / Real.pi ≤ M := by
    rw [show b - a = Real.pi - 2 * oddComponent φInv t by
      dsimp only [a, b]; rw [oddComponent_eq_half_sub]; ring, div_le_iff₀ hpi, hM_mul]
    linarith [neg_abs_le (oddComponent φInv t)]
  have hlen2 : (c - b) / Real.pi ≤ M := by
    rw [show c - b = Real.pi + 2 * oddComponent φInv t by
      dsimp only [b, c]; rw [oddComponent_eq_half_sub]; ring, div_le_iff₀ hpi, hM_mul]
    linarith [le_abs_self (oddComponent φInv t)]
  have hsq1 : ((b - a) / Real.pi) ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hab.le) hpi.le) hlen1 2
  have hsq2 : ((c - b) / Real.pi) ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hbc.le) hpi.le) hlen2 2
  have hdh1_nn : 0 ≤ ∫ s in a..b, deriv h s ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  have hdh2_nn : 0 ≤ ∫ s in b..c, deriv h s ^ 2 :=
    intervalIntegral.integral_nonneg hbc.le fun _ _ ↦ sq_nonneg _
  have hhd_cont : Continuous (deriv h) := hh_cd.continuous_deriv le_rfl
  have hsum_ac : ∫ s in a..c, h s ^ 2 ≤ M ^ 2 * ∫ s in a..c, deriv h s ^ 2 := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      ((hh_cd.continuous.pow 2).intervalIntegrable a b)
      ((hh_cd.continuous.pow 2).intervalIntegrable b c)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      ((hhd_cont.pow 2).intervalIntegrable a b)
      ((hhd_cont.pow 2).intervalIntegrable b c)
    simp only [Pi.pow_apply] at h1 h2; rw [← h1, ← h2]; nlinarith
  have hden_pos : 0 < ∫ s in (0 : ℝ)..(2 * Real.pi), h s ^ 2 :=
    projH_sq_integral_pos hφ hψ.continuous hψ_pos t
  rw [energyProj_def]
  change (M ^ (2 : ℕ))⁻¹ ≤
    (∫ s in (0 : ℝ)..(2 * Real.pi), deriv h s ^ 2) / (∫ s in (0 : ℝ)..(2 * Real.pi), h s ^ 2)
  rw [← one_div, div_le_div_iff₀ (pow_pos (by positivity) 2) hden_pos, one_mul,
    mul_comm (∫ s in (0 : ℝ)..(2 * Real.pi), deriv h s ^ 2) (M ^ 2),
    ← integral_periodic_shift (fun s ↦ by rw [hh_per s]) a,
    ← integral_periodic_shift (fun s ↦ by rw [hdh_per s]) a]
  exact hsum_ac

/-- At any critical angle `t` of `φ`, `1 ≤ energyProj (coordX φ ψ) (coordY φ ψ) t`. -/
theorem one_le_energyProj_of_isCriticalAngle {φ ψ : ℝ → ℝ}
    (hφ : IsTangentAngle φ) (hψ : ContDiff ℝ 1 ψ)
    (hψ_per : Function.Periodic ψ (2 * Real.pi)) (hψ_pos : ∀ s : ℝ, 0 < ψ s)
    {t : ℝ} (ht : IsCriticalAngle φ t) :
    1 ≤ energyProj (coordX φ ψ) (coordY φ ψ) t := by
  obtain ⟨φInv, _, hright, hleft, hper_inv, hpos_inv, _, _⟩ := hφ.exists_inv
  have hf0 : oddComponent φInv t = 0 :=
    (isCriticalAngle_iff_oddComponent_eq_zero hright hleft t).mp ht
  have hb := bound_on_I_from_f hφ hright hper_inv hpos_inv hψ hψ_per hψ_pos t
  rw [hf0, abs_zero, mul_zero, zero_div, add_zero, one_zpow] at hb
  exact hb

/-! ### 6. Lemma 3.6: Periodicity, Continuity, Extrema, and Monotonicity of `I(t)` -/

/-- The energy projection `I(t) = energyProj x y t` is `π`-periodic. -/
theorem energyProj_periodic_pi (x y : ℝ → ℝ) :
    Function.Periodic (energyProj x y) Real.pi := by
  intro t
  rw [energyProj_def, energyProj_def]
  have hproj : ∀ s, projH x y (t + Real.pi) s = -projH x y t s := fun s ↦ by
    rw [projH_apply, projH_apply, Real.sin_add_pi, Real.cos_add_pi]; ring
  have hdproj : ∀ s, deriv (projH x y (t + Real.pi)) s = -deriv (projH x y t) s := fun s ↦ by
    rw [show projH x y (t + Real.pi) = fun u ↦ -projH x y t u from funext hproj, deriv.fun_neg]
  congr 1
  · exact intervalIntegral.integral_congr fun s _ ↦ by rw [hdproj s, neg_sq]
  · exact intervalIntegral.integral_congr fun s _ ↦ by rw [hproj s, neg_sq]

/-- Continuity of `t ↦ dot3 (vecV t) u` for any `u : ℝ × ℝ × ℝ`. -/
theorem continuous_dot3_vecV (u : ℝ × ℝ × ℝ) : Continuous (fun t ↦ dot3 (vecV t) u) := by
  have heq : (fun t ↦ dot3 (vecV t) u) =
      fun t ↦ Real.sin t ^ 2 * u.1 + (Real.sin t * Real.cos t) * u.2.1 +
        Real.cos t ^ 2 * u.2.2 := by ext t; rw [vecV_def, dot3_mk]
  rw [heq]
  exact (((Real.continuous_sin.pow 2).mul continuous_const).add
    ((Real.continuous_sin.mul Real.continuous_cos).mul continuous_const)).add
    ((Real.continuous_cos.pow 2).mul continuous_const)

/-- Continuity of `energyProj x y` when `x, y` are `C¹` and `dot3 (vecV t) (vecX x y) ≠ 0`. -/
theorem continuous_energyProj {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (hden : ∀ t : ℝ, dot3 (vecV t) (vecX x y) ≠ 0) :
    Continuous (energyProj x y) := by
  rw [show energyProj x y = fun t ↦ dot3 (vecV t) (vecXHat x y) / dot3 (vecV t) (vecX x y) from
    funext (energyProj_eq_dot3 hx hy)]
  exact (continuous_dot3_vecV (vecXHat x y)).div (continuous_dot3_vecV (vecX x y)) hden

private lemma dot3_vecV_zero_add_pi_div_two (u : ℝ × ℝ × ℝ) :
    dot3 (vecV 0) u + dot3 (vecV (Real.pi / 2)) u = dot3 vecN u := by
  rw [vecV_def, vecV_def, vecN_def, dot3_mk, dot3_mk, dot3_mk,
    Real.sin_zero, Real.cos_zero, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

private lemma dot3_vecV_eq_double_angle (u : ℝ × ℝ × ℝ) (t : ℝ) :
    dot3 (vecV t) u =
      (u.1 + u.2.2) / 2 + ((u.2.2 - u.1) / 2) * Real.cos (2 * t) +
        (u.2.1 / 2) * Real.sin (2 * t) := by
  rw [vecV_def, dot3_mk, Real.cos_two_mul, Real.sin_two_mul]
  have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  calc Real.sin t ^ 2 * u.1 + Real.sin t * Real.cos t * u.2.1 + Real.cos t ^ 2 * u.2.2
      = (u.1 + u.2.2) / 2 + (u.2.2 - u.1) / 2 * (2 * Real.cos t ^ 2 - 1) +
          u.2.1 / 2 * (2 * Real.sin t * Real.cos t) +
          u.1 * (Real.cos t ^ 2 + Real.sin t ^ 2 - 1) := by ring
    _ = (u.1 + u.2.2) / 2 + (u.2.2 - u.1) / 2 * (2 * Real.cos t ^ 2 - 1) +
          u.2.1 / 2 * (2 * Real.sin t * Real.cos t) := by rw [hcs]; ring

private lemma hasDerivAt_dot3_vecV (u : ℝ × ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ dot3 (vecV s) u)
      (u.2.1 * Real.cos (2 * t) - (u.2.2 - u.1) * Real.sin (2 * t)) t := by
  rw [show (fun s ↦ dot3 (vecV s) u) =
      fun s ↦ (u.1 + u.2.2) / 2 + ((u.2.2 - u.1) / 2) * Real.cos (2 * s) +
        (u.2.1 / 2) * Real.sin (2 * s) from funext (dot3_vecV_eq_double_angle u)]
  have h2t : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
    simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
  have hcos : HasDerivAt (fun s ↦ Real.cos (2 * s)) (-Real.sin (2 * t) * 2) t :=
    HasDerivAt.comp t (Real.hasDerivAt_cos (2 * t)) h2t
  have hsin : HasDerivAt (fun s ↦ Real.sin (2 * s)) (Real.cos (2 * t) * 2) t :=
    HasDerivAt.comp t (Real.hasDerivAt_sin (2 * t)) h2t
  refine (((hasDerivAt_const t ((u.1 + u.2.2) / 2)).fun_add
    (hcos.const_mul ((u.2.2 - u.1) / 2))).fun_add (hsin.const_mul (u.2.1 / 2))).congr_deriv ?_
  ring

private lemma hasDerivAt_energyProj {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (hden : ∀ t : ℝ, dot3 (vecV t) (vecX x y) ≠ 0) (t : ℝ) :
    HasDerivAt (energyProj x y)
      ((2 * (((vecXHat x y).2.1 * ((vecX x y).1 + (vecX x y).2.2) -
            (vecX x y).2.1 * ((vecXHat x y).1 + (vecXHat x y).2.2)) / 4 * Real.cos (2 * t) +
          (((vecX x y).2.2 - (vecX x y).1) * ((vecXHat x y).1 + (vecXHat x y).2.2) -
            ((vecXHat x y).2.2 - (vecXHat x y).1) * ((vecX x y).1 + (vecX x y).2.2)) / 4 *
              Real.sin (2 * t) +
          ((vecXHat x y).2.1 * ((vecX x y).2.2 - (vecX x y).1) -
            (vecX x y).2.1 * ((vecXHat x y).2.2 - (vecXHat x y).1)) / 4)) /
        dot3 (vecV t) (vecX x y) ^ 2) t := by
  rw [show energyProj x y = fun s ↦ dot3 (vecV s) (vecXHat x y) / dot3 (vecV s) (vecX x y) from
    funext (energyProj_eq_dot3 hx hy)]
  refine ((hasDerivAt_dot3_vecV (vecXHat x y) t).div
    (hasDerivAt_dot3_vecV (vecX x y) t) (hden t)).congr_deriv ?_
  congr 1
  rw [dot3_vecV_eq_double_angle (vecXHat x y) t, dot3_vecV_eq_double_angle (vecX x y) t]
  set X₁ := (vecX x y).1; set X₂ := (vecX x y).2.1; set X₃ := (vecX x y).2.2
  set H₁ := (vecXHat x y).1; set H₂ := (vecXHat x y).2.1; set H₃ := (vecXHat x y).2.2
  set c := Real.cos (2 * t); set s := Real.sin (2 * t)
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * t)
  calc (H₂ * c - (H₃ - H₁) * s) * ((X₁ + X₃) / 2 + (X₃ - X₁) / 2 * c + X₂ / 2 * s) -
        ((H₁ + H₃) / 2 + (H₃ - H₁) / 2 * c + H₂ / 2 * s) * (X₂ * c - (X₃ - X₁) * s)
      = 2 * ((H₂ * (X₁ + X₃) - X₂ * (H₁ + H₃)) / 4 * c +
          ((X₃ - X₁) * (H₁ + H₃) - (H₃ - H₁) * (X₁ + X₃)) / 4 * s +
          (H₂ * (X₃ - X₁) - X₂ * (H₃ - H₁)) / 4 * (c ^ 2 + s ^ 2)) := by ring
    _ = 2 * ((H₂ * (X₁ + X₃) - X₂ * (H₁ + H₃)) / 4 * c +
          ((X₃ - X₁) * (H₁ + H₃) - (H₃ - H₁) * (X₁ + X₃)) / 4 * s +
          (H₂ * (X₃ - X₁) - X₂ * (H₃ - H₁)) / 4) := by rw [hcs, mul_one]

private lemma linear_comb_cos_sin_eq_R_cos (α β : ℝ) :
    ∃ R θ₀ : ℝ, 0 ≤ R ∧ (R = 0 ↔ α = 0 ∧ β = 0) ∧
      ∀ u : ℝ, α * Real.cos u + β * Real.sin u = R * Real.cos (u - θ₀) := by
  let z : ℂ := ⟨α, β⟩
  set R : ℝ := ‖z‖; set θ₀ : ℝ := Complex.arg z
  have hz_polar := Complex.norm_mul_exp_arg_mul_I z
  have hre_z : R * Real.cos θ₀ = α := by
    have hre := congrArg Complex.re hz_polar
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hre
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one] at hre
    exact hre
  have him_z : R * Real.sin θ₀ = β := by
    have him := congrArg Complex.im hz_polar
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at him
    simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, mul_one] at him
    exact him
  refine ⟨R, θ₀, norm_nonneg z,
    by dsimp only [R, z]; rw [norm_eq_zero, Complex.ext_iff]; simp, fun u ↦ ?_⟩
  rw [Real.cos_sub]
  calc α * Real.cos u + β * Real.sin u
      = (R * Real.cos θ₀) * Real.cos u + (R * Real.sin θ₀) * Real.sin u := by rw [hre_z, him_z]
    _ = R * (Real.cos u * Real.cos θ₀ + Real.sin u * Real.sin θ₀) := by ring

/-- Dichotomy for `I = energyProj (coordX φ ψ) (coordY φ ψ)`: either `I` is constant with
`1 ≤ xyEnergy (coordX φ ψ) (coordY φ ψ)`, or there exist `tMin < tMax < tMin + π` such that `I` is
strictly increasing on `[tMin, tMax]` and strictly decreasing on `[tMax, tMin + π]`. -/
theorem facts_about_I {φ ψ : ℝ → ℝ}
    (hφ : IsTangentAngle φ) (hψ : ContDiff ℝ 1 ψ)
    (hψ_per : Function.Periodic ψ (2 * Real.pi)) (hψ_pos : ∀ s : ℝ, 0 < ψ s) :
    ((∀ t : ℝ, energyProj (coordX φ ψ) (coordY φ ψ) t =
        energyProj (coordX φ ψ) (coordY φ ψ) 0) ∧
      1 ≤ xyEnergy (coordX φ ψ) (coordY φ ψ)) ∨
    (∃ tMin tMax : ℝ,
      tMin < tMax ∧ tMax < tMin + Real.pi ∧
      StrictMonoOn (energyProj (coordX φ ψ) (coordY φ ψ)) (Icc tMin tMax) ∧
      StrictAntiOn (energyProj (coordX φ ψ) (coordY φ ψ)) (Icc tMax (tMin + Real.pi))) := by
  obtain ⟨hcd_φ, _, _, _, _⟩ := isTangentAngle_iff.mp hφ
  have hφ1 : ContDiff ℝ 1 φ := hcd_φ.of_le (by norm_num)
  let x : ℝ → ℝ := coordX φ ψ; let y : ℝ → ℝ := coordY φ ψ; let I : ℝ → ℝ := energyProj x y
  have hx_cd : ContDiff ℝ 1 x := contDiff_coordX hφ1 hψ
  have hy_cd : ContDiff ℝ 1 y := contDiff_coordY hφ1 hψ
  have hden_pos : ∀ t : ℝ, 0 < dot3 (vecV t) (vecX x y) := fun t ↦ by
    rw [dot3_vecV_vecX hx_cd.continuous hy_cd.continuous t]
    exact projH_sq_integral_pos hφ hψ.continuous hψ_pos t
  have hden_ne : ∀ t : ℝ, dot3 (vecV t) (vecX x y) ≠ 0 := fun t ↦ (hden_pos t).ne'
  have hI_cont : Continuous I := continuous_energyProj hx_cd hy_cd hden_ne
  have hI_per : Function.Periodic I Real.pi := energyProj_periodic_pi x y
  set X₁ := (vecX x y).1; set X₂ := (vecX x y).2.1; set X₃ := (vecX x y).2.2
  set H₁ := (vecXHat x y).1; set H₂ := (vecXHat x y).2.1; set H₃ := (vecXHat x y).2.2
  set α : ℝ := (H₂ * (X₁ + X₃) - X₂ * (H₁ + H₃)) / 4
  set β : ℝ := ((X₃ - X₁) * (H₁ + H₃) - (H₃ - H₁) * (X₁ + X₃)) / 4
  set γ : ℝ := (H₂ * (X₃ - X₁) - X₂ * (H₃ - H₁)) / 4
  have hI_deriv : ∀ t, HasDerivAt I
      ((2 * (α * Real.cos (2 * t) + β * Real.sin (2 * t) + γ)) /
        dot3 (vecV t) (vecX x y) ^ 2) t := hasDerivAt_energyProj hx_cd hy_cd hden_ne
  have hI_diff : Differentiable ℝ I := fun t ↦ (hI_deriv t).differentiableAt
  have hI_deriv_eq : ∀ t, deriv I t =
      (2 * (α * Real.cos (2 * t) + β * Real.sin (2 * t) + γ)) /
        dot3 (vecV t) (vecX x y) ^ 2 := fun t ↦ (hI_deriv t).deriv
  have hdI_cont : Continuous (deriv I) := by
    rw [show deriv I = fun t ↦
        (2 * (α * Real.cos (2 * t) + β * Real.sin (2 * t) + γ)) /
          dot3 (vecV t) (vecX x y) ^ 2 from funext hI_deriv_eq]
    exact (continuous_const.mul
      (((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
        (continuous_const.mul (Real.continuous_sin.comp
          (continuous_const.mul continuous_id)))).add continuous_const)).div
      ((continuous_dot3_vecV (vecX x y)).pow 2) (fun t ↦ pow_ne_zero 2 (hden_ne t))
  have hint_dI : ∫ t in (0 : ℝ)..Real.pi, deriv I t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hI_deriv t).congr_deriv (hI_deriv_eq t).symm) (hdI_cont.intervalIntegrable _ _),
      show I Real.pi = I 0 by simpa using hI_per 0, sub_self]
  obtain ⟨R, θ₀, hR_nn, _, hR_eq⟩ := linear_comb_cos_sin_eq_R_cos α β
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  rcases hR_nn.eq_or_lt with hR0 | hR_pos
  · have htrig0 : ∀ u, α * Real.cos u + β * Real.sin u = 0 := fun u ↦ by
      rw [hR_eq u, ← hR0, zero_mul]
    have hγ0 : γ = 0 := by
      by_contra hγne
      rcases lt_or_gt_of_ne hγne with hγ_neg | hγ_pos
      · have h2γ : 2 * γ < 0 := by linarith
        have hlt := intervalIntegral.integral_pos (f := fun t ↦ -deriv I t) hpi
          hdI_cont.neg.continuousOn
          (fun t _ ↦ by
            rw [hI_deriv_eq t, htrig0 (2 * t), zero_add]
            have hdiv := div_neg_of_neg_of_pos h2γ (sq_pos_of_pos (hden_pos t))
            linarith)
          ⟨0, left_mem_Icc.mpr hpi.le, by
            rw [hI_deriv_eq 0, mul_zero, htrig0 0, zero_add]
            have hdiv := div_neg_of_neg_of_pos h2γ (sq_pos_of_pos (hden_pos 0))
            linarith⟩
        rw [intervalIntegral.integral_neg] at hlt; linarith
      · have hlt := intervalIntegral.integral_pos hpi hdI_cont.continuousOn
          (fun t _ ↦ by
            rw [hI_deriv_eq t, htrig0 (2 * t), zero_add]
            exact div_nonneg (by linarith) (sq_nonneg _))
          ⟨0, left_mem_Icc.mpr hpi.le, by
            rw [hI_deriv_eq 0, mul_zero, htrig0 0, zero_add]
            exact div_pos (by linarith) (sq_pos_of_pos (hden_pos 0))⟩
        linarith
    have hI_const : ∀ t, I t = I 0 := fun t ↦ is_const_of_deriv_eq_zero hI_diff
      (fun s ↦ by rw [hI_deriv_eq s, htrig0 (2 * s), hγ0, add_zero, mul_zero, zero_div]) t 0
    have hE_eq : xyEnergy x y = I 0 := by
      rw [xyEnergy_eq_dot3 hx_cd hy_cd, ← dot3_vecV_zero_add_pi_div_two (vecXHat x y),
        ← dot3_vecV_zero_add_pi_div_two (vecX x y)]
      have h0 : dot3 (vecV 0) (vecXHat x y) = I 0 * dot3 (vecV 0) (vecX x y) := by
        dsimp only [I]; rw [energyProj_eq_dot3 hx_cd hy_cd 0, div_mul_cancel₀ _ (hden_ne 0)]
      have hh : dot3 (vecV (Real.pi / 2)) (vecXHat x y) =
          I 0 * dot3 (vecV (Real.pi / 2)) (vecX x y) := by
        rw [← hI_const (Real.pi / 2)]; dsimp only [I]
        rw [energyProj_eq_dot3 hx_cd hy_cd (Real.pi / 2), div_mul_cancel₀ _ (hden_ne _)]
      rw [h0, hh, ← mul_add, mul_div_cancel_right₀]; linarith [hden_pos 0, hden_pos (Real.pi / 2)]
    obtain ⟨t₁, _, _, _, _, _, _, _, hc1, _, _⟩ :=
      at_least_three_critical_angles_in_half_period hφ 0
    left; refine ⟨hI_const, ?_⟩; rw [hE_eq, ← hI_const t₁]
    exact one_le_energyProj_of_isCriticalAngle hφ hψ hψ_per hψ_pos hc1
  · have hγ_lt_R : |γ| < R := by
      by_contra hge; rw [not_lt, le_abs] at hge
      rcases hge with hR_le | hR_le_neg
      · set t₀ : ℝ := θ₀ / 2 - (⌊(θ₀ / 2) / Real.pi⌋ : ℝ) * Real.pi
        have hlt := intervalIntegral.integral_pos hpi hdI_cont.continuousOn
          (fun t _ ↦ by
            rw [hI_deriv_eq t, hR_eq (2 * t)]
            exact div_nonneg (by nlinarith [Real.neg_one_le_cos (2 * t - θ₀)]) (sq_nonneg _))
          ⟨t₀, mod_pi_mem_Icc_zero_pi (θ₀ / 2), by
            rw [hI_deriv_eq t₀, hR_eq (2 * t₀)]
            have hcos1 : Real.cos (2 * t₀ - θ₀) = 1 := by
              rw [show 2 * t₀ - θ₀ = (-(⌊(θ₀ / 2) / Real.pi⌋ : ℝ)) * (2 * Real.pi) by
                dsimp only [t₀]; ring, ← Int.cast_neg, Real.cos_int_mul_two_pi]
            rw [hcos1, mul_one]; exact div_pos (by linarith) (sq_pos_of_pos (hden_pos t₀))⟩
        linarith
      · set t₀ : ℝ := (θ₀ + Real.pi) / 2 - (⌊((θ₀ + Real.pi) / 2) / Real.pi⌋ : ℝ) * Real.pi
        have hlt := intervalIntegral.integral_pos (f := fun t ↦ -deriv I t) hpi
          hdI_cont.neg.continuousOn
          (fun t _ ↦ by
            rw [hI_deriv_eq t, hR_eq (2 * t)]
            have hdiv := div_nonpos_of_nonpos_of_nonneg
              (by nlinarith [Real.cos_le_one (2 * t - θ₀)] :
                2 * (R * Real.cos (2 * t - θ₀) + γ) ≤ 0)
              (sq_nonneg (dot3 (vecV t) (vecX x y)))
            linarith)
          ⟨t₀, mod_pi_mem_Icc_zero_pi ((θ₀ + Real.pi) / 2), by
            rw [hI_deriv_eq t₀, hR_eq (2 * t₀)]
            have hcos_m1 : Real.cos (2 * t₀ - θ₀) = -1 := by
              rw [show 2 * t₀ - θ₀ =
                  Real.pi + (-(⌊((θ₀ + Real.pi) / 2) / Real.pi⌋ : ℝ)) * (2 * Real.pi) by
                dsimp only [t₀]; ring, ← Int.cast_neg, Real.cos_add_int_mul_two_pi, Real.cos_pi]
            rw [hcos_m1, mul_neg_one]
            have hdiv := div_neg_of_neg_of_pos (by linarith : 2 * (-R + γ) < 0)
              (sq_pos_of_pos (hden_pos t₀))
            linarith⟩
        rw [intervalIntegral.integral_neg] at hlt; linarith
    have hγ_bounds := abs_lt.mp hγ_lt_R
    have hratio_gt : -1 < -γ / R := by rw [lt_div_iff₀ hR_pos]; linarith [hγ_bounds.2]
    have hratio_lt : -γ / R < 1 := by rw [div_lt_iff₀ hR_pos]; linarith [hγ_bounds.1]
    set φ₀ : ℝ := Real.arccos (-γ / R)
    have hφ₀_pos : 0 < φ₀ := Real.arccos_pos.mpr hratio_lt
    have hφ₀_lt_pi : φ₀ < Real.pi := Real.arccos_lt_pi.mpr hratio_gt
    have hcos_φ₀ : Real.cos φ₀ = -γ / R := Real.cos_arccos hratio_gt.le hratio_lt.le
    right; set tMin : ℝ := (θ₀ - φ₀) / 2; set tMax : ℝ := (θ₀ + φ₀) / 2
    refine ⟨tMin, tMax, by dsimp only [tMin, tMax]; linarith,
      by dsimp only [tMin, tMax]; linarith, ?_, ?_⟩
    · refine strictMonoOn_of_deriv_pos (convex_Icc tMin tMax) hI_cont.continuousOn fun t ht ↦ ?_
      rw [interior_Icc] at ht; rw [hI_deriv_eq t, hR_eq (2 * t)]
      have habs_lt : |2 * t - θ₀| < φ₀ := abs_lt.mpr
        ⟨by dsimp only [tMin] at ht; linarith [ht.1], by dsimp only [tMax] at ht; linarith [ht.2]⟩
      have hcos_gt : Real.cos φ₀ < Real.cos (2 * t - θ₀) := by
        rw [← Real.cos_abs (2 * t - θ₀)]
        exact Real.strictAntiOn_cos ⟨abs_nonneg _, habs_lt.le.trans hφ₀_lt_pi.le⟩
          ⟨hφ₀_pos.le, hφ₀_lt_pi.le⟩ habs_lt
      rw [hcos_φ₀] at hcos_gt
      exact div_pos (by have := (div_lt_iff₀ hR_pos).mp hcos_gt; linarith)
        (sq_pos_of_pos (hden_pos t))
    · refine strictAntiOn_of_deriv_neg (convex_Icc tMax (tMin + Real.pi))
        hI_cont.continuousOn fun t ht ↦ ?_
      rw [interior_Icc] at ht; rw [hI_deriv_eq t, hR_eq (2 * t)]
      have hu1 : φ₀ < 2 * t - θ₀ := by dsimp only [tMax] at ht; linarith [ht.1]
      have hu2 : 2 * t - θ₀ < 2 * Real.pi - φ₀ := by dsimp only [tMin] at ht; linarith [ht.2]
      have hcos_lt : Real.cos (2 * t - θ₀) < Real.cos φ₀ := by
        rcases le_total (2 * t - θ₀) Real.pi with hle_pi | hge_pi
        · exact Real.strictAntiOn_cos ⟨hφ₀_pos.le, hφ₀_lt_pi.le⟩
            ⟨hφ₀_pos.le.trans hu1.le, hle_pi⟩ hu1
        · rw [show 2 * t - θ₀ = 2 * Real.pi - (2 * Real.pi - (2 * t - θ₀)) by ring,
            Real.cos_two_pi_sub]
          exact Real.strictAntiOn_cos ⟨hφ₀_pos.le, hφ₀_lt_pi.le⟩ ⟨by linarith, by linarith⟩
            (by linarith)
      rw [hcos_φ₀] at hcos_lt
      exact div_neg_of_neg_of_pos (by have := (lt_div_iff₀ hR_pos).mp hcos_lt; linarith)
        (sq_pos_of_pos (hden_pos t))

end Papers.arxiv_2504_20229
