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

public import PaperLib.Geometry.PlanarCurve.SupportFunction
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Defs
public import Papers.arxiv_2504_20229.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2504_20229.CurvePrelims
import Papers.arxiv_2504_20229.GroundState
import Papers.arxiv_2504_20229.NumericalBound
import Papers.arxiv_2504_20229.ThreeAngles
import Papers.arxiv_2504_20229.TotalVariationBound
import Papers.arxiv_2504_20229.Witnesses

/-!
# Main Lower Bound for the Ground State Energy on a Strictly Convex Loop

This module completes the core proof of the main lower-bound theorems in Helmut Linde's paper
*An improved bound for the ground state energy of a Schrödinger operator on a loop*
(`arXiv:2504.20229v2`) under standard Lean axioms:

1. **Rotation invariance** (`isTangentAngle_sub_const`): shifting the tangent angle $\phi$ by a
   constant $\theta_0$ preserves `IsTangentAngle`, the potential $\phi'(s)^2$, and shifts the
   energy projection $I(t)$ and anti-periodic component $f(t)$ by $\theta_0$.
2. **Lemma 3.5 (`lem:EvenlyDistributedCriticalAngles`)**: `evenly_distributed_critical_angles`
   and `evenly_distributed_critical_angles_loop` show $\lambda_\Gamma \ge 1$ whenever every
   half-open interval of length $\pi / 2$ modulo $2\pi$ contains a critical angle.
3. **Lemma 4.3 (`lem:estimate_lambda_interval`)**: `estimate_lambda_interval` and
   `estimate_lambda_interval_loop` prove $\lambda_\Gamma \ge (1 + 2\delta/\pi)^{-2}$ from a
   finite $\pi / 2$-net on which $|f| \le \delta$.
4. **Section 4.3 & Theorem 2.1 (`theorem:main_results`)**: `main_result_tangentAngle` and
   `theorem_main_results` combine the normalized monotonicity structure of $I(t)$, the Dual Use
   Corollary (Estimate 1), and the Three Angles Lemma at $(\iota_1, \iota_2, \gamma)$
   (Estimate 2) to prove $\lambda_\Gamma > \inf_{(\tilde\nu, \Delta)} \max(B_1, B_2)$.
5. **Theorem 2.2 (`theorem:main_result2`) and Section 2 crude bound**: `theorem_main_result2`
   establishes $\lambda_\Gamma > 0.81$, `theorem_crude_bound` establishes
   $\lambda_\Gamma > (3 + 2\sqrt{2}) / 8$, `theorem_main_results_supportConvexCurve` bridges to
   canonical `Geometry.SupportConvexCurve` curves, and
   `exists_noncircular_oval_satisfying_main_theorems` certifies joint non-vacuity on a
   non-circular, non-centrally-symmetric oval.

## Main declarations

* `Papers.arxiv_2504_20229.isTangentAngle_sub_const`
* `Papers.arxiv_2504_20229.evenly_distributed_critical_angles`
* `Papers.arxiv_2504_20229.evenly_distributed_critical_angles_loop`
* `Papers.arxiv_2504_20229.estimate_lambda_interval`
* `Papers.arxiv_2504_20229.estimate_lambda_interval_loop`
* `Papers.arxiv_2504_20229.main_result_tangentAngle`
* `Papers.arxiv_2504_20229.theorem_main_results`
* `Papers.arxiv_2504_20229.theorem_main_result2`
* `Papers.arxiv_2504_20229.theorem_crude_bound`
* `Papers.arxiv_2504_20229.theorem_main_results_supportConvexCurve`
* `Papers.arxiv_2504_20229.exists_noncircular_oval_satisfying_main_theorems`

## Source correspondence

* `main.tex` (`arXiv:2504.20229v2`):
  * Section 2 (`theorem:main_results`, `eq:main_result`, `theorem:main_result2`, lines 76–124):
    `theorem_main_results`, `theorem_main_result2`, `theorem_crude_bound`.
  * Section 3.5 (`lem:EvenlyDistributedCriticalAngles`, lines 323–328):
    `evenly_distributed_critical_angles`, `evenly_distributed_critical_angles_loop`.
  * Section 4.2 (`lem:estimate_lambda_interval`, lines 467–476):
    `estimate_lambda_interval`, `estimate_lambda_interval_loop`.
  * Section 4.3 (`eq:bound_lambda_estimate_1`, `eq:lambda_estimate_1`,
    `eq:estimate_lambda_c_I_gamma`, `eq:lambda_estimate_2`, lines 478–629):
    `main_result_tangentAngle`.

## Formalization Notes

None in this module.
-/

public section

open Real Set MeasureTheory Filter Topology

namespace Papers.arxiv_2504_20229

/-! ### 1. Rotation Invariance and Ground State Setup -/

/-- Rotating an oriented tangent-angle parametrization $\phi$ by a constant angle $\theta_0$
preserves `IsTangentAngle`. -/
theorem isTangentAngle_sub_const {φ : ℝ → ℝ} (hφ : IsTangentAngle φ) (θ₀ : ℝ) :
    IsTangentAngle (fun s ↦ φ s - θ₀) := by
  obtain ⟨hcd, hper, hpos, hcos, hsin⟩ := isTangentAngle_iff.mp hφ
  have hcont : Continuous φ := hcd.continuous
  have hic : IntervalIntegrable (fun s ↦ Real.cos (φ s)) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp hcont).intervalIntegrable _ _
  have his : IntervalIntegrable (fun s ↦ Real.sin (φ s)) volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.comp hcont).intervalIntegrable _ _
  rw [isTangentAngle_iff]
  refine ⟨hcd.sub contDiff_const, fun s ↦ by rw [hper s]; ring,
    fun s ↦ by rw [deriv_sub_const]; exact hpos s, ?_, ?_⟩
  · have heq : (fun s ↦ Real.cos (φ s - θ₀)) =
        fun s ↦ Real.cos (φ s) * Real.cos θ₀ + Real.sin (φ s) * Real.sin θ₀ :=
      funext fun s ↦ Real.cos_sub (φ s) θ₀
    rw [heq, intervalIntegral.integral_add (hic.mul_const _) (his.mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      hcos, hsin, zero_mul, zero_mul, add_zero]
  · have heq : (fun s ↦ Real.sin (φ s - θ₀)) =
        fun s ↦ Real.sin (φ s) * Real.cos θ₀ - Real.cos (φ s) * Real.sin θ₀ :=
      funext fun s ↦ Real.sin_sub (φ s) θ₀
    rw [heq, intervalIntegral.integral_sub (his.mul_const _) (hic.mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      hsin, hcos, zero_mul, zero_mul, sub_zero]

private lemma energyProj_sub_const (φ ψ : ℝ → ℝ) (θ₀ t : ℝ) :
    energyProj (coordX (fun s ↦ φ s - θ₀) ψ) (coordY (fun s ↦ φ s - θ₀) ψ) t =
      energyProj (coordX φ ψ) (coordY φ ψ) (t + θ₀) := by
  have hproj :
      projH (coordX (fun s ↦ φ s - θ₀) ψ) (coordY (fun s ↦ φ s - θ₀) ψ) t =
        projH (coordX φ ψ) (coordY φ ψ) (t + θ₀) := by
    ext s
    rw [projH_coordX_coordY, projH_coordX_coordY]
    congr 2
    ring
  rw [energyProj_def, energyProj_def, hproj]

private lemma oddComponent_comp_add_const (φInv : ℝ → ℝ) (θ₀ t : ℝ) :
    oddComponent (fun u ↦ φInv (u + θ₀)) t = oddComponent φInv (t + θ₀) := by
  rw [oddComponent_eq_half_sub, oddComponent_eq_half_sub]
  have h : t + Real.pi + θ₀ = (t + θ₀) + Real.pi := by ring
  rw [h]

private lemma periodic_deriv_of_shift {φ : ℝ → ℝ}
    (hdiff : Differentiable ℝ φ) (hper : ∀ s : ℝ, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi) :
    Function.Periodic (deriv φ) (2 * Real.pi) := fun s ↦ by
  have h1 : HasDerivAt (fun u ↦ φ (u + 2 * Real.pi)) (deriv φ (s + 2 * Real.pi)) s := by
    have hc := (hdiff (s + 2 * Real.pi)).hasDerivAt.comp s ((hasDerivAt_id s).add_const _)
    simpa only [Function.comp_def, id_eq, mul_one] using hc
  have h2 : (fun u ↦ φ (u + 2 * Real.pi)) = fun u ↦ φ u + 2 * Real.pi := funext hper
  rw [← h1.deriv, h2, deriv_add_const]

private lemma exists_groundState_xy {φ : ℝ → ℝ} (hφ : IsTangentAngle φ) :
    ∃ ψ : ℝ → ℝ,
      ContDiff ℝ 1 ψ ∧
      Function.Periodic ψ (2 * Real.pi) ∧
      (∀ s : ℝ, 0 < ψ s) ∧
      ContDiff ℝ 1 (coordX φ ψ) ∧
      ContDiff ℝ 1 (coordY φ ψ) ∧
      (∀ t : ℝ, 0 < dot3 (vecV t) (vecX (coordX φ ψ) (coordY φ ψ))) ∧
      xyEnergy (coordX φ ψ) (coordY φ ψ) = groundStateEnergy (fun s ↦ deriv φ s ^ 2) := by
  obtain ⟨hcd, hper, _, _, _⟩ := isTangentAngle_iff.mp hφ
  have hφ1 : ContDiff ℝ 1 φ := hcd.of_le (by norm_num)
  have hφ_diff : Differentiable ℝ φ := hφ1.differentiable one_ne_zero
  have hd_cont : Continuous (deriv φ) := hφ1.continuous_deriv le_rfl
  have hd_per : Function.Periodic (deriv φ) (2 * Real.pi) :=
    periodic_deriv_of_shift hφ_diff hper
  have hV_cont : Continuous (fun s ↦ deriv φ s ^ 2) := hd_cont.pow 2
  have hV_per : Function.Periodic (fun s ↦ deriv φ s ^ 2) (2 * Real.pi) := fun s ↦ by
    dsimp only; rw [hd_per s]
  obtain ⟨ψ, heig, hψ_pos, _, hE_eq⟩ :=
    exists_pos_groundState hV_cont hV_per (fun s ↦ sq_nonneg _)
  obtain ⟨hψ2, hψ_per, _, _⟩ := isPeriodicEigenfunction_iff.mp heig
  have hψ1 : ContDiff ℝ 1 ψ := hψ2.of_le (by norm_num)
  have hx_cd : ContDiff ℝ 1 (coordX φ ψ) := by
    rw [coordX_def]; exact hψ1.mul (Real.contDiff_cos.comp hφ1)
  have hy_cd : ContDiff ℝ 1 (coordY φ ψ) := by
    rw [coordY_def]; exact hψ1.mul (Real.contDiff_sin.comp hφ1)
  have hdot_pos : ∀ t : ℝ, 0 < dot3 (vecV t) (vecX (coordX φ ψ) (coordY φ ψ)) := fun t ↦ by
    rw [dot3_vecV_vecX hx_cd.continuous hy_cd.continuous t]
    exact projH_sq_integral_pos hφ hψ1.continuous hψ_pos t
  refine ⟨ψ, hψ1, hψ_per, hψ_pos, hx_cd, hy_cd, hdot_pos, ?_⟩
  rw [xyEnergy_eq_energyFunctional hφ_diff (hψ1.differentiable one_ne_zero), hE_eq]

private lemma inv_eq_of_isTangentAngle {φ φInv φInv₀ : ℝ → ℝ}
    (hφ : IsTangentAngle φ) (h1 : ∀ t : ℝ, φ (φInv t) = t)
    (h2 : ∀ t : ℝ, φ (φInv₀ t) = t) : φInv = φInv₀ := by
  have hinj : Function.Injective φ :=
    (strictMono_of_deriv_pos (isTangentAngle_iff.mp hφ).2.2.1).injective
  ext t
  exact hinj ((h1 t).trans (h2 t).symm)

/-! ### 2. Loop Tangent-Angle Lifting Helpers -/

private lemma continuous_int_valued_eq_zero {h : ℝ → ℝ}
    (hcont : Continuous h) (h0 : h 0 = 0) (hint : ∀ s : ℝ, ∃ k : ℤ, h s = (k : ℝ)) :
    ∀ s : ℝ, h s = 0 := by
  intro s
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨k, hk⟩ := hint s
    have hk_le : k ≤ -1 := by
      have : (k : ℝ) < ((0 : ℤ) : ℝ) := by rw [Int.cast_zero]; exact hk ▸ hlt
      have : k < 0 := Int.cast_lt.mp this
      omega
    have hmem : (-1 / 2 : ℝ) ∈ Icc (h s) (h 0) := by
      rw [h0, hk]
      have : (k : ℝ) ≤ -1 := by exact_mod_cast hk_le
      exact ⟨by linarith, by norm_num⟩
    have hex : ∃ c : ℝ, h c = -1 / 2 := by
      rcases le_total 0 s with hs | hs
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hs hcont.continuousOn hmem
        exact ⟨c, hc⟩
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc hs hcont.continuousOn hmem
        exact ⟨c, hc⟩
    obtain ⟨c, hc⟩ := hex
    obtain ⟨m, hm⟩ := hint c
    have hm2 : (2 * m : ℤ) = -1 := by
      have : ((2 * m : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  · obtain ⟨k, hk⟩ := hint s
    have hk_ge : 1 ≤ k := by
      have : ((0 : ℤ) : ℝ) < (k : ℝ) := by rw [Int.cast_zero]; exact hk ▸ hgt
      have : 0 < k := Int.cast_lt.mp this
      omega
    have hmem : (1 / 2 : ℝ) ∈ Icc (h 0) (h s) := by
      rw [h0, hk]
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk_ge
      exact ⟨by norm_num, by linarith⟩
    have hex : ∃ c : ℝ, h c = 1 / 2 := by
      rcases le_total 0 s with hs | hs
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc hs hcont.continuousOn hmem
        exact ⟨c, hc⟩
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hs hcont.continuousOn hmem
        exact ⟨c, hc⟩
    obtain ⟨c, hc⟩ := hex
    obtain ⟨m, hm⟩ := hint c
    have hm2 : (2 * m : ℤ) = 1 := by
      have : ((2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega

private lemma deriv_loop_eq_exp_integral_curvature {γ : ℝ → ℂ}
    (hγ : IsSmoothStrictlyConvexLoop γ) (s : ℝ) :
    deriv γ s =
      Complex.exp (Complex.I * ((∫ u in (0 : ℝ)..s, curvature γ u : ℝ) : ℂ)) * deriv γ 0 := by
  obtain ⟨hcd, _, hunit, _, _⟩ := isSmoothStrictlyConvexLoop_iff.mp hγ
  have hdγ1 : ContDiff ℝ 1 (deriv γ) :=
    ((contDiff_infty_iff_deriv.mp hcd).2).of_le (by norm_num)
  have hreg : ∀ t : ℝ, deriv γ t ≠ 0 := fun t h0 ↦ by
    have := hunit t; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hexp :
      Complex.exp (Complex.I * ((∫ u in (0 : ℝ)..s, curvature γ u : ℝ) : ℂ)) *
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
  rw [hunit 0, hunit s, inv_one, one_smul, one_smul] at hexp
  exact hexp.symm

private lemma exp_I_mul_eq_iff (a b : ℝ) :
    Complex.exp (Complex.I * (a : ℂ)) = Complex.exp (Complex.I * (b : ℂ)) ↔
      ∃ k : ℤ, a = b + (k : ℝ) * (2 * Real.pi) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hre : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; rfl
    rw [← hre] at hk
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, mul_zero, zero_mul, add_zero,
      zero_add, one_mul, mul_one] at him
    exact him
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk]
    push_cast
    ring

private lemma curvature_sign_of_sq_eq {φ : ℝ → ℝ} {γ : ℝ → ℂ}
    (hγ : IsSmoothStrictlyConvexLoop γ) (hφ : IsTangentAngle φ)
    (hsq : ∀ s : ℝ, deriv φ s ^ 2 = curvature γ s ^ 2) :
    (∀ s : ℝ, deriv φ s = curvature γ s) ∨ (∀ s : ℝ, deriv φ s = -curvature γ s) := by
  obtain ⟨hcd, _, hunit, _, hne⟩ := isSmoothStrictlyConvexLoop_iff.mp hγ
  have hdγ : ContDiff ℝ (⊤ : ℕ∞) (deriv γ) := (contDiff_infty_iff_deriv.mp hcd).2
  have hddγ : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv γ)) := (contDiff_infty_iff_deriv.mp hdγ).2
  have hκ_cont : Continuous (curvature γ) := by
    have heq : curvature γ =
        fun s ↦ Complex.imCLM (Complex.conjCLE (deriv γ s) * deriv (deriv γ) s) := by
      ext s
      rw [curvature_apply, TauCeti.angleDeriv_apply, hunit s, one_pow, div_one]
      rfl
    rw [heq]
    exact Complex.imCLM.continuous.comp ((Complex.conjCLE.continuous.comp hdγ.continuous).mul
      hddγ.continuous)
  have hφ_pos : ∀ s : ℝ, 0 < deriv φ s := (isTangentAngle_iff.mp hφ).2.2.1
  have hκ_sign : (∀ s : ℝ, 0 < curvature γ s) ∨ (∀ s : ℝ, curvature γ s < 0) := by
    rcases lt_or_gt_of_ne (hne 0) with hneg0 | hpos0
    · right
      intro s
      by_contra hge
      have hle : 0 ≤ curvature γ s := not_lt.mp hge
      rcases le_total 0 s with hs | hs
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc hs hκ_cont.continuousOn ⟨hneg0.le, hle⟩
        exact hne c hc
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hs hκ_cont.continuousOn ⟨hneg0.le, hle⟩
        exact hne c hc
    · left
      intro s
      by_contra hle
      have hge : curvature γ s ≤ 0 := not_lt.mp hle
      rcases le_total 0 s with hs | hs
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hs hκ_cont.continuousOn ⟨hge, hpos0.le⟩
        exact hne c hc
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc hs hκ_cont.continuousOn ⟨hge, hpos0.le⟩
        exact hne c hc
  rcases hκ_sign with hpos | hneg
  · left; intro s; nlinarith [hsq s, hφ_pos s, hpos s]
  · right; intro s; nlinarith [hsq s, hφ_pos s, hneg s]

private lemma exists_tangentAngle_exp_of_loop {γ : ℝ → ℂ} (hγ : IsSmoothStrictlyConvexLoop γ) :
    ∃ φ : ℝ → ℝ, IsTangentAngle φ ∧ (∀ s : ℝ, deriv φ s ^ 2 = curvature γ s ^ 2) ∧
      ((∀ s : ℝ, deriv γ s = Complex.exp (Complex.I * (φ s : ℂ))) ∨
       (∀ s : ℝ, deriv γ s = Complex.exp (Complex.I * (-(φ s) : ℂ)))) := by
  obtain ⟨φ₀, hφ₀, hsq₀⟩ := exists_isTangentAngle_of_isSmoothStrictlyConvexLoop hγ
  have hφ₀1 : ContDiff ℝ 1 φ₀ := (isTangentAngle_iff.mp hφ₀).1.of_le (by norm_num)
  have hφ₀_diff : Differentiable ℝ φ₀ := hφ₀1.differentiable one_ne_zero
  have hdφ₀_cont : Continuous (deriv φ₀) := hφ₀1.continuous_deriv le_rfl
  have hunit0 : ‖deriv γ 0‖ = 1 := (isSmoothStrictlyConvexLoop_iff.mp hγ).2.2.1 0
  set θ₀ : ℝ := Complex.arg (deriv γ 0)
  have hexp0 : Complex.exp (Complex.I * (θ₀ : ℂ)) = deriv γ 0 := by
    have h := Complex.norm_mul_exp_arg_mul_I (deriv γ 0)
    rw [hunit0, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h
  rcases curvature_sign_of_sq_eq hγ hφ₀ hsq₀ with hpos | hneg
  · let φ : ℝ → ℝ := fun s ↦ φ₀ s - (φ₀ 0 - θ₀)
    have hφ : IsTangentAngle φ := isTangentAngle_sub_const hφ₀ (φ₀ 0 - θ₀)
    refine ⟨φ, hφ, fun s ↦ by dsimp only [φ]; rw [deriv_sub_const, hsq₀ s], Or.inl fun s ↦ ?_⟩
    have hint : ∫ u in (0 : ℝ)..s, curvature γ u = φ₀ s - φ₀ 0 := by
      rw [intervalIntegral.integral_congr fun u _ ↦ (hpos u).symm]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ (hφ₀_diff u).hasDerivAt) (hdφ₀_cont.intervalIntegrable 0 s)
    rw [deriv_loop_eq_exp_integral_curvature hγ s, hint, ← hexp0, ← Complex.exp_add]
    congr 1
    dsimp only [φ]
    push_cast
    ring
  · let φ : ℝ → ℝ := fun s ↦ φ₀ s - (φ₀ 0 + θ₀)
    have hφ : IsTangentAngle φ := isTangentAngle_sub_const hφ₀ (φ₀ 0 + θ₀)
    refine ⟨φ, hφ, fun s ↦ by dsimp only [φ]; rw [deriv_sub_const, hsq₀ s], Or.inr fun s ↦ ?_⟩
    have hint : ∫ u in (0 : ℝ)..s, curvature γ u = -(φ₀ s - φ₀ 0) := by
      have hcongr : ∫ u in (0 : ℝ)..s, curvature γ u = ∫ u in (0 : ℝ)..s, (-deriv φ₀ u) :=
        intervalIntegral.integral_congr fun u _ ↦ by linarith [hneg u]
      rw [hcongr, intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u _ ↦ (hφ₀_diff u).hasDerivAt) (hdφ₀_cont.intervalIntegrable 0 s)]
    rw [deriv_loop_eq_exp_integral_curvature hγ s, hint, ← hexp0, ← Complex.exp_add]
    congr 1
    dsimp only [φ]
    push_cast
    ring

/-! ### 3. Lemma 3.5: Evenly Distributed Critical Angles -/

/-- Tangent-angle form of the evenly distributed critical-angle lower bound: if every half-open
interval $[\theta, \theta + \pi/2)$ modulo $2\pi$ contains a critical angle of $\phi$, then the
ground state energy satisfies $\lambda_\Gamma \ge 1$. -/
theorem evenly_distributed_critical_angles {φ : ℝ → ℝ} (hφ : IsTangentAngle φ)
    (hcover : ∀ θ : ℝ, ∃ t : ℝ, IsCriticalAngle φ t ∧
      ∃ k : ℤ, t + k * (2 * Real.pi) ∈ Ico θ (θ + Real.pi / 2)) :
    1 ≤ groundStateEnergy (fun s ↦ deriv φ s ^ 2) := by
  obtain ⟨ψ, hψ1, hψ_per, hψ_pos, hx_cd, hy_cd, hdot_pos, hxy_eq⟩ := exists_groundState_xy hφ
  rw [← hxy_eq]
  refine le_xyEnergy_of_Ico_cover hx_cd hy_cd hdot_pos (C := {t : ℝ | IsCriticalAngle φ t})
    hcover ?_
  intro θ hθ
  exact one_le_energyProj_of_isCriticalAngle hφ hψ1 hψ_per hψ_pos hθ

private lemma isCriticalPoint_of_exp_neg {φ : ℝ → ℝ} (hφ : IsTangentAngle φ) {s : ℝ}
    (hexp : Complex.exp (Complex.I * (φ (s + Real.pi) : ℂ)) =
      -Complex.exp (Complex.I * (φ s : ℂ))) :
    IsCriticalPoint φ s := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hmono : StrictMono φ := strictMono_of_deriv_pos (isTangentAngle_iff.mp hφ).2.2.1
  have hper : ∀ u, φ (u + 2 * Real.pi) = φ u + 2 * Real.pi := (isTangentAngle_iff.mp hφ).2.1
  have hlt1 : φ s < φ (s + Real.pi) := hmono (by linarith)
  have hlt2 : φ (s + Real.pi) < φ s + 2 * Real.pi := by
    rw [← hper s]; exact hmono (by linarith)
  have hneg : -Complex.exp (Complex.I * (φ s : ℂ)) =
      Complex.exp (Complex.I * ((φ s + Real.pi : ℝ) : ℂ)) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ),
      Complex.exp_pi_mul_I]
    ring
  rw [hneg, exp_I_mul_eq_iff] at hexp
  obtain ⟨k, hk⟩ := hexp
  have hk_gt : (-1 : ℤ) < k := by
    have : ((-1 : ℤ) : ℝ) * (2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by push_cast; linarith
    exact Int.cast_lt.mp (lt_of_mul_lt_mul_right this (by positivity))
  have hk_lt : k < 1 := by
    have : (k : ℝ) * (2 * Real.pi) < ((1 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; linarith
    exact Int.cast_lt.mp (lt_of_mul_lt_mul_right this (by positivity))
  have hk0 : k = 0 := by omega
  rw [isCriticalPoint_iff, hk, hk0, Int.cast_zero, zero_mul, add_zero]

/-- Loop form of the evenly distributed critical-angle lower bound: if
$\gamma : \mathbb{R} \to \mathbb{C}$ is a smooth strictly convex closed loop of length $2\pi$ and
every interval $[\theta, \theta + \pi/2)$ modulo $2\pi$ contains a tangent angle at an
antipodal-tangent point $\gamma'(s + \pi) = -\gamma'(s)$, then $\lambda_\Gamma \ge 1$. -/
theorem evenly_distributed_critical_angles_loop {γ : ℝ → ℂ}
    (hγ : IsSmoothStrictlyConvexLoop γ)
    (hcover : ∀ θ : ℝ, ∃ s : ℝ, deriv γ (s + Real.pi) = -deriv γ s ∧
      ∃ t : ℝ, deriv γ s = Complex.exp (Complex.I * (t : ℂ)) ∧
      ∃ k : ℤ, t + k * (2 * Real.pi) ∈ Ico θ (θ + Real.pi / 2)) :
    1 ≤ loopGroundEnergy γ := by
  obtain ⟨φ, hφ, hcurv, horient⟩ := exists_tangentAngle_exp_of_loop hγ
  rw [loopGroundEnergy_def, show (fun s ↦ curvature γ s ^ 2) = fun s ↦ deriv φ s ^ 2 from
    funext fun s ↦ (hcurv s).symm]
  rcases horient with hpos | hneg
  · refine evenly_distributed_critical_angles hφ fun θ ↦ ?_
    obtain ⟨s, hant, t, ht, k, hk⟩ := hcover θ
    rw [hpos (s + Real.pi), hpos s] at hant
    have hcp : IsCriticalPoint φ s := isCriticalPoint_of_exp_neg hφ hant
    rw [hpos s, exp_I_mul_eq_iff] at ht
    obtain ⟨m, hm⟩ := ht
    refine ⟨φ s, isCriticalAngle_iff.mpr ⟨s, hcp, rfl⟩, k - m, ?_⟩
    have heq : φ s + ((k - m : ℤ) : ℝ) * (2 * Real.pi) = t + (k : ℝ) * (2 * Real.pi) := by
      push_cast; linarith
    rwa [heq]
  · obtain ⟨ψ, hψ1, hψ_per, hψ_pos, hx_cd, hy_cd, hdot_pos, hxy_eq⟩ := exists_groundState_xy hφ
    rw [← hxy_eq]
    refine le_xyEnergy_of_Icc_cover hx_cd hy_cd hdot_pos (C := {u : ℝ | IsCriticalAngle φ u})
      ?_ fun u hu ↦ one_le_energyProj_of_isCriticalAngle hφ hψ1 hψ_per hψ_pos hu
    intro a
    obtain ⟨s, hant, t, ht, k, hk⟩ := hcover (-(a + Real.pi / 2))
    have hant' : Complex.exp (Complex.I * (φ (s + Real.pi) : ℂ)) =
        -Complex.exp (Complex.I * (φ s : ℂ)) := by
      rw [hneg (s + Real.pi), hneg s] at hant
      have hconj := congrArg (starRingEnd ℂ) hant
      simp only [map_neg, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        neg_mul, mul_neg, neg_neg] at hconj
      exact hconj
    have hcp : IsCriticalPoint φ s := isCriticalPoint_of_exp_neg hφ hant'
    rw [hneg s, ← Complex.ofReal_neg, exp_I_mul_eq_iff] at ht
    obtain ⟨m, hm⟩ := ht
    refine ⟨φ s, isCriticalAngle_iff.mpr ⟨s, hcp, rfl⟩, 2 * (m - k), ?_⟩
    have heq : φ s + ((2 * (m - k) : ℤ) : ℝ) * Real.pi = -(t + (k : ℝ) * (2 * Real.pi)) := by
      push_cast; linarith
    rw [heq]
    exact ⟨by linarith [hk.2], by linarith [hk.1]⟩

/-! ### 4. Lemma 4.3: Finite $\pi/2$-Net Lower Bound -/

/-- Tangent-angle form of the finite $\pi/2$-net lower bound: if a finite set $S \subset \mathbb{R}$
meets every closed interval $[t, t + \pi/2]$ modulo $2\pi$ and satisfies $|f(s)| \le \delta$ on
$S$, then $\lambda_\Gamma \ge (1 + 2\delta/\pi)^{-2}$. -/
theorem estimate_lambda_interval {φ φInv : ℝ → ℝ} (hφ : IsTangentAngle φ)
    (hinv : ∀ t : ℝ, φ (φInv t) = t)
    {S : Finset ℝ} {δ : ℝ}
    (hcover : ∀ t : ℝ, ∃ s ∈ S, ∃ k : ℤ, s + k * (2 * Real.pi) ∈ Icc t (t + Real.pi / 2))
    (hbound : ∀ s ∈ S, |oddComponent φInv s| ≤ δ) :
    (1 + 2 * δ / Real.pi) ^ (-2 : ℤ) ≤ groundStateEnergy (fun s ↦ deriv φ s ^ 2) := by
  obtain ⟨φInv₀, _, hright₀, _, hper₀, hdpos₀, _, _⟩ := hφ.exists_inv
  have hinv_eq : φInv = φInv₀ := inv_eq_of_isTangentAngle hφ hinv hright₀
  obtain ⟨ψ, hψ1, hψ_per, hψ_pos, hx_cd, hy_cd, hdot_pos, hxy_eq⟩ := exists_groundState_xy hφ
  rw [← hxy_eq]
  refine le_xyEnergy_of_finset_Icc_cover_two_pi hx_cd hy_cd hdot_pos hcover fun s hs ↦ ?_
  have hI_ge := bound_on_I_from_f hφ (hinv_eq ▸ hright₀) (hinv_eq ▸ hper₀) (hinv_eq ▸ hdpos₀)
    hψ1 hψ_per hψ_pos s
  refine le_trans ?_ hI_ge
  have hpi : 0 < Real.pi := Real.pi_pos
  have hf_le : |oddComponent φInv s| ≤ δ := hbound s hs
  have h1_pos : 0 < 1 + 2 * |oddComponent φInv s| / Real.pi := by positivity
  have hle : 1 + 2 * |oddComponent φInv s| / Real.pi ≤ 1 + 2 * δ / Real.pi := by
    gcongr
  rw [zpow_neg, zpow_neg]
  norm_cast
  exact inv_anti₀ (pow_pos h1_pos 2) (pow_le_pow_left₀ h1_pos.le hle 2)

/-- Loop form of the finite $\pi/2$-net lower bound for a positively oriented smooth strictly
convex loop $\gamma$ with lifted tangent angle $\phi$ and inverse $\phi^{-1}$. -/
theorem estimate_lambda_interval_loop {γ : ℝ → ℂ} (hγ : IsSmoothStrictlyConvexLoop γ)
    {φ φInv : ℝ → ℝ} (hcont : Continuous φ)
    (htan : ∀ s : ℝ, deriv γ s = Complex.exp (Complex.I * (φ s : ℂ)))
    (hcurv : ∀ s : ℝ, 0 < curvature γ s)
    (hinv : ∀ t : ℝ, φ (φInv t) = t)
    {S : Finset ℝ} {δ : ℝ}
    (hcover : ∀ t : ℝ, ∃ s ∈ S, ∃ k : ℤ, s + k * (2 * Real.pi) ∈ Icc t (t + Real.pi / 2))
    (hbound : ∀ s ∈ S, |oddComponent φInv s| ≤ δ) :
    (1 + 2 * δ / Real.pi) ^ (-2 : ℤ) ≤ loopGroundEnergy γ := by
  obtain ⟨φ₀, hφ₀, hsq₀⟩ := exists_isTangentAngle_of_isSmoothStrictlyConvexLoop hγ
  have hφ₀1 : ContDiff ℝ 1 φ₀ := (isTangentAngle_iff.mp hφ₀).1.of_le (by norm_num)
  have hφ₀_diff : Differentiable ℝ φ₀ := hφ₀1.differentiable one_ne_zero
  have hdφ₀_cont : Continuous (deriv φ₀) := hφ₀1.continuous_deriv le_rfl
  have hpos_eq : ∀ s : ℝ, deriv φ₀ s = curvature γ s := fun s ↦ by
    nlinarith [hsq₀ s, (isTangentAngle_iff.mp hφ₀).2.2.1 s, hcurv s]
  have hshift_exp : ∀ s : ℝ,
      Complex.exp (Complex.I * (φ s : ℂ)) =
        Complex.exp (Complex.I * ((φ₀ s - (φ₀ 0 - φ 0) : ℝ) : ℂ)) := fun s ↦ by
    have hint : ∫ u in (0 : ℝ)..s, curvature γ u = φ₀ s - φ₀ 0 := by
      rw [intervalIntegral.integral_congr fun u _ ↦ (hpos_eq u).symm]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ (hφ₀_diff u).hasDerivAt) (hdφ₀_cont.intervalIntegrable 0 s)
    rw [← htan s, deriv_loop_eq_exp_integral_curvature hγ s, hint, htan 0, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let h : ℝ → ℝ := fun s ↦ (φ s - (φ₀ s - (φ₀ 0 - φ 0))) / (2 * Real.pi)
  have hh0 : h 0 = 0 := by dsimp only [h]; ring
  have hh_cont : Continuous h :=
    (hcont.sub (hφ₀1.continuous.sub continuous_const)).div_const _
  have hh_int : ∀ s : ℝ, ∃ k : ℤ, h s = (k : ℝ) := fun s ↦ by
    obtain ⟨k, hk⟩ := (exp_I_mul_eq_iff (φ s) (φ₀ s - (φ₀ 0 - φ 0))).mp (hshift_exp s)
    refine ⟨k, ?_⟩
    dsimp only [h]
    rw [hk]
    field_simp [h2pi_ne]
    ring
  have hφ_eq : φ = fun s ↦ φ₀ s - (φ₀ 0 - φ 0) := by
    ext s
    have hs0 := continuous_int_valued_eq_zero hh_cont hh0 hh_int s
    dsimp only [h] at hs0
    have hnum : φ s - (φ₀ s - (φ₀ 0 - φ 0)) = 0 := (div_eq_zero_iff.mp hs0).resolve_right h2pi_ne
    linarith
  have hφ : IsTangentAngle φ := hφ_eq ▸ isTangentAngle_sub_const hφ₀ (φ₀ 0 - φ 0)
  rw [loopGroundEnergy_def, show (fun s ↦ curvature γ s ^ 2) = fun s ↦ deriv φ s ^ 2 from
    funext fun s ↦ by rw [hφ_eq, deriv_sub_const, hsq₀ s]]
  exact estimate_lambda_interval hφ hinv hcover hbound

/-! ### 5. Section 4.3 Core Proof of Theorem 2.1 -/

private lemma bddBelow_max_B1_B2 :
    BddBelow ((fun p : ℝ × ℝ ↦ max (B1 p.1 p.2) (B2 p.1 p.2)) '' boundDomain) := by
  refine ⟨81 / 100, ?_⟩
  rintro _ ⟨⟨νt, Δ⟩, hp, rfl⟩
  rw [mem_boundDomain] at hp
  exact (max_B1_B2_gt_081 hp.1 hp.2).le

private lemma mainLowerBound_lt_one : mainLowerBound < 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hΔ : Real.pi / 4 ∈ Ioo 0 (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hp : ((1 : ℝ), Real.pi / 4) ∈ boundDomain := by
    rw [mem_boundDomain]
    exact ⟨⟨zero_le_one, le_rfl⟩, hΔ⟩
  have hG : 0 < G (Real.pi / 4) := G_pos hΔ
  have hF : 0 < F (Real.pi / 4) := F_pos hΔ
  have hu_gt : 1 < 1 + 2 * G (Real.pi / 4) := by linarith
  have hinv_lt : ((1 + 2 * G (Real.pi / 4)) ^ 2)⁻¹ < 1 :=
    (inv_lt_one₀ (by positivity)).mpr (by nlinarith)
  have hB1 : B1 1 (Real.pi / 4) < 1 := by
    rw [B1_eq_inv_sq, mul_one]
    exact hinv_lt
  have hB2 : B2 1 (Real.pi / 4) < 1 := by
    rw [B2_eq_inv_sq, ← F_def (Real.pi / 4)]
    have heq : 2 + 2 * 1 * G (Real.pi / 4) - 1 = 1 + 2 * G (Real.pi / 4) := by ring
    rw [heq]
    nlinarith
  have hle : mainLowerBound ≤ max (B1 1 (Real.pi / 4)) (B2 1 (Real.pi / 4)) := by
    rw [mainLowerBound_def]
    exact csInf_le bddBelow_max_B1_B2 ⟨(1, Real.pi / 4), hp, rfl⟩
  exact hle.trans_lt (max_lt hB1 hB2)

private lemma contDiff_one_ac_zero_two_pi {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    AbsolutelyContinuousOnInterval f 0 (2 * Real.pi) := by
  have hd_cont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hd_cont.continuousOn
  set K : NNReal := ⟨max C 0, le_max_right _ _⟩
  have hlip : LipschitzOnWith K f (uIcc 0 (2 * Real.pi)) :=
    Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun x _ ↦ hf.differentiable one_ne_zero x)
      (fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hC x hx).trans (le_max_left _ _))
      (convex_uIcc 0 (2 * Real.pi))
  exact hlip.absolutelyContinuousOnInterval

private lemma contDiff_oddComponent {φInv : ℝ → ℝ} (hcd : ContDiff ℝ 1 φInv) :
    ContDiff ℝ 1 (oddComponent φInv) := by
  rw [oddComponent_def]
  exact (((hcd.sub contDiff_id).sub
    ((hcd.comp (contDiff_id.add contDiff_const)).sub
      (contDiff_id.add contDiff_const))).div_const 2)

private lemma mainLowerBound_lt_of_normalized {φ φInv ψ : ℝ → ℝ} {lam tMax : ℝ}
    (hφ : IsTangentAngle φ)
    (hcd_inv : ContDiff ℝ 1 φInv)
    (hright : ∀ t : ℝ, φ (φInv t) = t)
    (hleft : ∀ s : ℝ, φInv (φ s) = s)
    (hper_inv : ∀ t : ℝ, φInv (t + 2 * Real.pi) = φInv t + 2 * Real.pi)
    (hpos_inv : ∀ t : ℝ, 0 < deriv φInv t)
    (hsin_inv : ∫ t in (0 : ℝ)..(2 * Real.pi), deriv φInv t * Real.sin t = 0)
    (hcos_inv : ∫ t in (0 : ℝ)..(2 * Real.pi), deriv φInv t * Real.cos t = 0)
    (hψ1 : ContDiff ℝ 1 ψ) (hψ_per : Function.Periodic ψ (2 * Real.pi))
    (hψ_pos : ∀ s : ℝ, 0 < ψ s)
    (hxy_eq : xyEnergy (coordX φ ψ) (coordY φ ψ) = lam)
    (hlam_lt : lam < 1)
    (htMax_pos : 0 < tMax) (htMax_lt : tMax < Real.pi / 2)
    (hI_mono : StrictMonoOn (energyProj (coordX φ ψ) (coordY φ ψ)) (Icc 0 tMax))
    (hI_anti : StrictAntiOn (energyProj (coordX φ ψ) (coordY φ ψ)) (Icc tMax (Real.pi / 2)))
    (hI0 : energyProj (coordX φ ψ) (coordY φ ψ) 0 = lam)
    (hIpi2 : energyProj (coordX φ ψ) (coordY φ ψ) (Real.pi / 2) = lam)
    (hI_le_lam : ∀ t ∈ Icc (Real.pi / 2) Real.pi,
      energyProj (coordX φ ψ) (coordY φ ψ) t ≤ lam)
    (hf_pos : ∀ t ∈ Icc (Real.pi / 2) Real.pi, 0 < oddComponent φInv t) :
    mainLowerBound < lam := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hφ1 : ContDiff ℝ 1 φ := (isTangentAngle_iff.mp hφ).1.of_le (by norm_num)
  let x : ℝ → ℝ := coordX φ ψ
  let y : ℝ → ℝ := coordY φ ψ
  let I : ℝ → ℝ := energyProj x y
  let f : ℝ → ℝ := oddComponent φInv
  have hx_cd : ContDiff ℝ 1 x := by
    dsimp only [x]; rw [coordX_def]; exact hψ1.mul (Real.contDiff_cos.comp hφ1)
  have hy_cd : ContDiff ℝ 1 y := by
    dsimp only [y]; rw [coordY_def]; exact hψ1.mul (Real.contDiff_sin.comp hφ1)
  have hdot_pos : ∀ t : ℝ, 0 < dot3 (vecV t) (vecX x y) := fun t ↦ by
    rw [dot3_vecV_vecX hx_cd.continuous hy_cd.continuous t]
    exact projH_sq_integral_pos hφ hψ1.continuous hψ_pos t
  have hI_cont : Continuous I := continuous_energyProj hx_cd hy_cd fun t ↦ (hdot_pos t).ne'
  have hf_cd : ContDiff ℝ 1 f := contDiff_oddComponent hcd_inv
  have hf_cont : Continuous f := hf_cd.continuous
  have hf_anti : ∀ t : ℝ, f (t + Real.pi) = -f t := oddComponent_add_pi hper_inv
  -- Step 1: Critical angles in `[0, π)` lie in `(0, π/2)`, forcing `1 < I tMax`.
  obtain ⟨c₁, c₂, c₃, hc₁_mem, hc₂_mem, hc₃_mem, hc₁₂, hc₂₃, hca₁, hca₂, hca₃⟩ :=
    at_least_three_critical_angles_in_half_period hφ 0
  have hca_lt_pi2 : ∀ c ∈ Ico (0 : ℝ) Real.pi, IsCriticalAngle φ c → c ∈ Ioo 0 (Real.pi / 2) := by
    intro c hc hca
    have hIc : 1 ≤ I c := one_le_energyProj_of_isCriticalAngle hφ hψ1 hψ_per hψ_pos hca
    have hc_pos : 0 < c := lt_of_le_of_ne hc.1 fun h0 ↦ by
      have : I c = lam := by rw [← h0]; exact hI0
      linarith
    have hc_lt : c < Real.pi / 2 := by
      by_contra hge
      have hle : I c ≤ lam := hI_le_lam c ⟨not_lt.mp hge, hc.2.le⟩
      linarith
    exact ⟨hc_pos, hc_lt⟩
  have hc₁_oo := hca_lt_pi2 c₁ (by simpa using hc₁_mem) hca₁
  have hc₂_oo := hca_lt_pi2 c₂ (by simpa using hc₂_mem) hca₂
  have hc₃_oo := hca_lt_pi2 c₃ (by simpa using hc₃_mem) hca₃
  have hI_tMax_gt : 1 < I tMax := by
    rcases lt_or_ge c₁ tMax with hlt | hge
    · have hIc1 : 1 ≤ I c₁ := one_le_energyProj_of_isCriticalAngle hφ hψ1 hψ_per hψ_pos hca₁
      have hltI : I c₁ < I tMax := hI_mono ⟨hc₁_oo.1.le, hlt.le⟩ ⟨htMax_pos.le, le_rfl⟩ hlt
      linarith
    · have hlt3 : tMax < c₃ := by linarith
      have hIc3 : 1 ≤ I c₃ := one_le_energyProj_of_isCriticalAngle hφ hψ1 hψ_per hψ_pos hca₃
      have hltI : I c₃ < I tMax := hI_anti ⟨le_rfl, htMax_lt.le⟩ ⟨hlt3.le, hc₃_oo.2.le⟩ hlt3
      linarith
  have hI0' : I 0 = lam := hI0
  have hIpi2' : I (Real.pi / 2) = lam := hIpi2
  -- Step 2: Obtain `0 < ι₁ < tMax < ι₂ < π/2` with `I ι₁ = I ι₂ = 1`.
  obtain ⟨ι₁, hι₁_mem, hIι₁⟩ := intermediate_value_Icc htMax_pos.le hI_cont.continuousOn
    (show (1 : ℝ) ∈ Icc (I 0) (I tMax) by rw [hI0']; exact ⟨hlam_lt.le, hI_tMax_gt.le⟩)
  have hι₁_pos : 0 < ι₁ := lt_of_le_of_ne hι₁_mem.1 fun h0 ↦ by
    rw [← h0, hI0'] at hIι₁; linarith
  have hι₁_lt : ι₁ < tMax := lt_of_le_of_ne hι₁_mem.2 fun h0 ↦ by
    rw [h0] at hIι₁; linarith
  obtain ⟨ι₂, hι₂_mem, hIι₂⟩ := intermediate_value_Icc' htMax_lt.le hI_cont.continuousOn
    (show (1 : ℝ) ∈ Icc (I (Real.pi / 2)) (I tMax) by
      rw [hIpi2']; exact ⟨hlam_lt.le, hI_tMax_gt.le⟩)
  have hι₂_gt : tMax < ι₂ := lt_of_le_of_ne hι₂_mem.1 fun h0 ↦ by
    rw [← h0] at hIι₂; linarith
  have hι₂_lt : ι₂ < Real.pi / 2 := lt_of_le_of_ne hι₂_mem.2 fun h0 ↦ by
    rw [h0, hIpi2'] at hIι₂; linarith
  -- Every zero of `f` in `[0, π)` lies in `[ι₁, ι₂]`.
  have hzero_mem_Icc : ∀ t ∈ Ico (0 : ℝ) Real.pi, f t = 0 → t ∈ Icc ι₁ ι₂ := by
    intro t ht hft
    have hIt : 1 ≤ I t := by
      have hb := bound_on_I_from_f hφ hright hper_inv hpos_inv hψ1 hψ_per hψ_pos t
      rw [show oddComponent φInv t = 0 from hft, abs_zero, mul_zero, zero_div, add_zero,
        one_zpow] at hb
      exact hb
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have hIt_lt : I t < I ι₁ :=
        hI_mono ⟨ht.1, (not_le.mp hlt).le.trans hι₁_lt.le⟩ ⟨hι₁_pos.le, hι₁_lt.le⟩ (not_le.mp hlt)
      linarith
    · by_contra hgt
      have hgt' : ι₂ < t := not_le.mp hgt
      rcases le_or_gt t (Real.pi / 2) with hle | hpi2
      · have hIt_lt : I t < I ι₂ :=
          hI_anti ⟨hι₂_gt.le, hι₂_lt.le⟩ ⟨hι₂_gt.le.trans hgt'.le, hle⟩ hgt'
        linarith
      · have hle_lam : I t ≤ lam := hI_le_lam t ⟨hpi2.le, ht.2.le⟩
        linarith
  -- Step 3: Smallest and largest zeros `τ₁ < τ₂` of `f` in `[ι₁, ι₂]`.
  let Z : Set ℝ := {t ∈ Icc ι₁ ι₂ | f t = 0}
  have hc₁_zero : f c₁ = 0 := (isCriticalAngle_iff_oddComponent_eq_zero hright hleft c₁).mp hca₁
  have hc₂_zero : f c₂ = 0 := (isCriticalAngle_iff_oddComponent_eq_zero hright hleft c₂).mp hca₂
  have hc₁_Z : c₁ ∈ Z := ⟨hzero_mem_Icc c₁ ⟨hc₁_oo.1.le, by linarith [hc₁_oo.2]⟩ hc₁_zero, hc₁_zero⟩
  have hc₂_Z : c₂ ∈ Z := ⟨hzero_mem_Icc c₂ ⟨hc₂_oo.1.le, by linarith [hc₂_oo.2]⟩ hc₂_zero, hc₂_zero⟩
  have hZ_closed : IsClosed Z := isClosed_Icc.inter (isClosed_eq hf_cont continuous_const)
  have hZ_ne : Z.Nonempty := ⟨c₁, hc₁_Z⟩
  have hZ_bddB : BddBelow Z := ⟨ι₁, fun _ h ↦ h.1.1⟩
  have hZ_bddA : BddAbove Z := ⟨ι₂, fun _ h ↦ h.1.2⟩
  set τ₁ : ℝ := sInf Z
  set τ₂ : ℝ := sSup Z
  have hτ₁_Z : τ₁ ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bddB
  have hτ₂_Z : τ₂ ∈ Z := hZ_closed.csSup_mem hZ_ne hZ_bddA
  have hτ₁_le_c₁ : τ₁ ≤ c₁ := csInf_le hZ_bddB hc₁_Z
  have hc₂_le_τ₂ : c₂ ≤ τ₂ := le_csSup hZ_bddA hc₂_Z
  have hτ_ord : 0 < τ₁ ∧ τ₁ < τ₂ ∧ τ₂ < Real.pi / 2 :=
    ⟨hι₁_pos.trans_le hτ₁_Z.1.1, by linarith, hτ₂_Z.1.2.trans_lt hι₂_lt⟩
  have hf0_neg : f 0 < 0 := by
    have h0 := hf_anti 0
    rw [zero_add] at h0
    have hpi_pos : 0 < f Real.pi := hf_pos Real.pi ⟨by linarith, le_rfl⟩
    linarith
  have hf_neg_left : ∀ t ∈ Ico 0 τ₁, f t < 0 := by
    intro t ht
    by_contra hge
    obtain ⟨z, hz_mem, hz0⟩ :=
      intermediate_value_Icc ht.1 hf_cont.continuousOn ⟨hf0_neg.le, not_lt.mp hge⟩
    have hz_Z : z ∈ Z :=
      ⟨hzero_mem_Icc z ⟨hz_mem.1, by linarith [hz_mem.2, ht.2, hτ_ord.2.1, hτ_ord.2.2]⟩ hz0, hz0⟩
    have hle : τ₁ ≤ z := csInf_le hZ_bddB hz_Z
    linarith [hz_mem.2, ht.2]
  have hf_pos_right : ∀ t ∈ Ioo τ₂ (Real.pi / 2), 0 < f t := by
    intro t ht
    have hpi2_pos : 0 < f (Real.pi / 2) := hf_pos (Real.pi / 2) ⟨le_rfl, by linarith⟩
    by_contra hle
    obtain ⟨z, hz_mem, hz0⟩ :=
      intermediate_value_Icc ht.2.le hf_cont.continuousOn ⟨not_lt.mp hle, hpi2_pos.le⟩
    have hz_lt : z < Real.pi / 2 := lt_of_le_of_ne hz_mem.2 fun hEq ↦ by
      rw [hEq] at hz0; linarith
    have hz_Z : z ∈ Z :=
      ⟨hzero_mem_Icc z ⟨by linarith [hτ_ord.1, hτ_ord.2.1, ht.1, hz_mem.1], by linarith⟩ hz0, hz0⟩
    have hle_z : z ≤ τ₂ := le_csSup hZ_bddA hz_Z
    linarith [hz_mem.1, ht.1]
  -- Step 4: Extremal values `δ`, `ν` on `[π/2, π]` and Dual Use Corollary.
  have hIcc_ne : (Icc (Real.pi / 2) Real.pi).Nonempty := ⟨Real.pi / 2, le_rfl, by linarith⟩
  obtain ⟨t_min, ht_min_mem, ht_min_le⟩ :=
    isCompact_Icc.exists_isMinOn hIcc_ne hf_cont.continuousOn
  obtain ⟨t_max, ht_max_mem, ht_max_ge⟩ :=
    isCompact_Icc.exists_isMaxOn hIcc_ne hf_cont.continuousOn
  set δ : ℝ := f t_min
  set ν : ℝ := f t_max - δ
  set Δ : ℝ := ι₂ - ι₁
  set νt : ℝ := 1 - 2 * ν / Real.pi
  have hδ_pos : 0 < δ := hf_pos t_min ht_min_mem
  have hge_δ : ∀ t ∈ Icc (Real.pi / 2) Real.pi, δ ≤ f t := fun t ht ↦ ht_min_le ht
  have hle_max : ∀ t ∈ Icc (Real.pi / 2) Real.pi, f t ≤ f t_max := fun t ht ↦ ht_max_ge ht
  have hSup_eq : sSup (f '' Icc (Real.pi / 2) Real.pi) = f t_max := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨f t_max, ⟨t_max, ht_max_mem, rfl⟩⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      exact hle_max t ht
    · refine le_csSup ⟨f t_max, ?_⟩ ⟨t_max, ht_max_mem, rfl⟩
      rintro _ ⟨t, ht, rfl⟩
      exact hle_max t ht
  have hν_nonneg : 0 ≤ ν := by
    dsimp only [ν]
    linarith [hle_max t_min ht_min_mem]
  have hf_max_lt : f t_max < Real.pi / 2 :=
    (abs_lt.mp (abs_oddComponent_lt_pi_div_two hper_inv hpos_inv t_max)).2
  have hν_lt : ν < Real.pi / 2 := by dsimp only [ν]; linarith
  have hνt_mem : νt ∈ Icc (0 : ℝ) 1 := by
    dsimp only [νt]
    refine ⟨?_, ?_⟩
    · have : 2 * ν / Real.pi < 1 := (div_lt_one hpi).mpr (by linarith)
      linarith
    · have : 0 ≤ 2 * ν / Real.pi := by positivity
      linarith
  have hΔ_mem : Δ ∈ Ioo (0 : ℝ) (Real.pi / 2) := by
    dsimp only [Δ]; exact ⟨by linarith, by linarith⟩
  have hdual : δ < (Real.pi - 2 * ν) * G Δ :=
    dual_use_corollary (contDiff_one_ac_zero_two_pi hf_cd) hf_anti
      (integral_oddComponent_mul_sin_eq_zero hcd_inv hper_inv hcos_inv)
      (integral_oddComponent_mul_cos_eq_zero hcd_inv hper_inv hsin_inv)
      hτ_ord hδ_pos hf_neg_left hτ₁_Z.2 hτ₂_Z.2 hf_pos_right hge_δ
      (by rw [hSup_eq]) (upper_bound_variation_f hcd_inv hper_inv hpos_inv)
      (by dsimp only [Δ]; linarith [hτ₁_Z.1.1, hτ₂_Z.1.2]) hΔ_mem.2.le
  -- Step 5: Estimate 1 (`B1 νt Δ < lam`).
  have hEst1 : B1 νt Δ < lam := by
    have hlt_arg : 1 + 2 * δ / Real.pi < 1 + 2 * νt * G Δ := by
      have heq : 2 * ((Real.pi - 2 * ν) * G Δ) / Real.pi = 2 * νt * G Δ := by
        dsimp only [νt]; field_simp [hpi.ne']
      have hdiv : 2 * δ / Real.pi < 2 * ((Real.pi - 2 * ν) * G Δ) / Real.pi := by
        gcongr
      linarith
    have hpos1 : 0 < 1 + 2 * δ / Real.pi := by positivity
    have hB1_lt : B1 νt Δ < (1 + 2 * δ / Real.pi) ^ (-2 : ℤ) := by
      rw [B1_eq_inv_sq, zpow_neg]
      norm_cast
      exact inv_strictAnti₀ (pow_pos hpos1 2) (by nlinarith only [hpos1, hlt_arg])
    have hI_tmin := bound_on_I_from_f hφ hright hper_inv hpos_inv hψ1 hψ_per hψ_pos t_min
    have habs_tmin : |oddComponent φInv t_min| = δ := abs_of_pos hδ_pos
    rw [habs_tmin] at hI_tmin
    exact hB1_lt.trans_le (hI_tmin.trans (hI_le_lam t_min ht_min_mem))
  -- Step 6: Estimate 2 (`B2 νt Δ < lam`).
  have hEst2 : B2 νt Δ < lam := by
    set γ₀ : ℝ := (ι₁ + ι₂) / 2 + Real.pi / 2
    have hγ₀_mem : γ₀ ∈ Icc (Real.pi / 2) Real.pi := by
      dsimp only [γ₀]; exact ⟨by linarith, by linarith⟩
    have hnc := notCongrModPi_midpoint_add_pi_div_two hΔ_mem.1 hΔ_mem.2
    have hIγ₀_lt : I γ₀ < 1 := (hI_le_lam γ₀ hγ₀_mem).trans_lt hlam_lt
    have hc_pos : 0 < threeAnglesC ι₁ ι₂ γ₀ :=
      threeAnglesC_midpoint_add_pi_div_two_pos hΔ_mem.1 hΔ_mem.2
    have htri := one_sub_threeAnglesC_lt_xyEnergy hx_cd hy_cd hnc.1 hnc.2.1 hnc.2.2
      (hdot_pos ι₁).ne' (hdot_pos ι₂).ne' (hdot_pos γ₀) (hdot_pos (γ₀ + Real.pi / 2))
      hIι₁ hIι₂ hIγ₀_lt hc_pos
    rw [hxy_eq, threeAnglesC_midpoint_add_pi_div_two hΔ_mem.1 hΔ_mem.2] at htri
    have htri' : 1 - (2 - (Real.cos (Δ / 2))⁻¹ ^ 2) * (1 - I γ₀) < lam := htri
    have hfγ₀_pos : 0 < f γ₀ := hf_pos γ₀ hγ₀_mem
    have hfγ₀_le : f γ₀ ≤ δ + ν := by
      have := hle_max γ₀ hγ₀_mem
      dsimp only [ν]
      linarith
    have harg_lt : 1 + 2 * |oddComponent φInv γ₀| / Real.pi < 2 + 2 * νt * G Δ - νt := by
      have habs : |oddComponent φInv γ₀| = f γ₀ := abs_of_pos hfγ₀_pos
      have heq : 1 + 2 * ((Real.pi - 2 * ν) * G Δ + ν) / Real.pi = 2 + 2 * νt * G Δ - νt := by
        dsimp only [νt]; field_simp [hpi.ne']; ring
      have hlt_num : f γ₀ < (Real.pi - 2 * ν) * G Δ + ν := by linarith only [hfγ₀_le, hdual]
      have hdiv : 2 * f γ₀ / Real.pi < 2 * ((Real.pi - 2 * ν) * G Δ + ν) / Real.pi := by
        gcongr
      rw [habs]
      linarith only [heq, hdiv]
    have hpos_arg : 0 < 1 + 2 * |oddComponent φInv γ₀| / Real.pi := by positivity
    have hIγ₀_ge := bound_on_I_from_f hφ hright hper_inv hpos_inv hψ1 hψ_per hψ_pos γ₀
    have hinv_lt : ((2 + 2 * νt * G Δ - νt) ^ 2)⁻¹ < I γ₀ := by
      refine lt_of_lt_of_le ?_ hIγ₀_ge
      rw [zpow_neg]
      norm_cast
      exact inv_strictAnti₀ (pow_pos hpos_arg 2) (by nlinarith only [hpos_arg, harg_lt])
    have hsec_pos : 0 < 2 - (Real.cos (Δ / 2))⁻¹ ^ 2 :=
      two_sub_inv_cos_sq_pos hΔ_mem.1.le hΔ_mem.2
    rw [B2_eq_inv_sq]
    nlinarith only [htri', hinv_lt, hsec_pos]
  -- Step 7: Combine Estimate 1 and Estimate 2.
  have hmem : (νt, Δ) ∈ boundDomain := by
    rw [mem_boundDomain]; exact ⟨hνt_mem, hΔ_mem⟩
  have hle_inf : mainLowerBound ≤ max (B1 νt Δ) (B2 νt Δ) := by
    rw [mainLowerBound_def]
    exact csInf_le bddBelow_max_B1_B2 ⟨(νt, Δ), hmem, rfl⟩
  exact hle_inf.trans_lt (max_lt hEst1 hEst2)

private lemma exists_balanced_rotation {I : ℝ → ℝ} {lam tMin tMax : ℝ}
    (hI_cont : Continuous I) (hI_per : Function.Periodic I Real.pi)
    (htMin_lt : tMin < tMax) (htMax_lt : tMax < tMin + Real.pi)
    (hmono : StrictMonoOn I (Icc tMin tMax))
    (hanti : StrictAntiOn I (Icc tMax (tMin + Real.pi)))
    (hlam_pair : ∀ t : ℝ, I t = I (t + Real.pi / 2) → lam = I t) :
    ∃ a : ℝ,
      tMin < a ∧ a < tMax ∧ tMax < a + Real.pi / 2 ∧ a + Real.pi / 2 < tMin + Real.pi ∧
      I a = lam ∧ I (a + Real.pi / 2) = lam ∧
      (∀ t ∈ Icc (a + Real.pi / 2) (a + Real.pi), I t ≤ lam) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let d : ℝ → ℝ := fun t ↦ I (t + Real.pi / 2) - I t
  have hd_cont : Continuous d :=
    (hI_cont.comp (continuous_id.add continuous_const)).sub hI_cont
  have hd_anti : d (Real.pi / 2) = -d 0 := by
    dsimp only [d]
    have h1 : Real.pi / 2 + Real.pi / 2 = 0 + Real.pi := by ring
    rw [h1, hI_per 0, zero_add]
    ring
  obtain ⟨tLam, _, htLam⟩ : ∃ t ∈ Icc (0 : ℝ) (Real.pi / 2), d t = 0 := by
    rcases le_total (d 0) 0 with hle | hge
    · exact intermediate_value_Icc (by linarith) hd_cont.continuousOn ⟨hle, by linarith⟩
    · exact intermediate_value_Icc' (by linarith) hd_cont.continuousOn ⟨by linarith, hge⟩
  have hI_eq : I tLam = I (tLam + Real.pi / 2) := by
    dsimp only [d] at htLam; linarith
  have hlam1 : I tLam = lam := (hlam_pair tLam hI_eq).symm
  have hlam2 : I (tLam + Real.pi / 2) = lam := by linarith
  -- Reduce `tLam` and `tLam + π/2` modulo `π` into `[tMin, tMin + π)`.
  let red : ℝ → ℝ := fun x ↦ x - (⌊(x - tMin) / Real.pi⌋ : ℤ) * Real.pi
  have hred_mem : ∀ x : ℝ, red x ∈ Ico tMin (tMin + Real.pi) := fun x ↦ by
    dsimp only [red]
    have h1 : (⌊(x - tMin) / Real.pi⌋ : ℝ) * Real.pi ≤ x - tMin :=
      (le_div_iff₀ hpi).mp (Int.floor_le _)
    have h2 : x - tMin < ((⌊(x - tMin) / Real.pi⌋ : ℝ) + 1) * Real.pi :=
      (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one _)
    exact ⟨by linarith, by linarith⟩
  have hred_I : ∀ x : ℝ, I (red x) = I x := fun x ↦ by
    set n : ℤ := ⌊(x - tMin) / Real.pi⌋
    have hx : x = red x + (n : ℝ) * Real.pi := by dsimp only [red, n]; ring
    conv_rhs => rw [hx]
    exact (hI_per.int_mul n (red x)).symm
  set u₁ : ℝ := red tLam
  set u₂ : ℝ := red (tLam + Real.pi / 2)
  have hu₁_mem := hred_mem tLam
  have hu₂_mem := hred_mem (tLam + Real.pi / 2)
  have hIu₁ : I u₁ = lam := (hred_I tLam).trans hlam1
  have hIu₂ : I u₂ = lam := (hred_I (tLam + Real.pi / 2)).trans hlam2
  set m : ℤ := ⌊(tLam - tMin) / Real.pi⌋ - ⌊(tLam + Real.pi / 2 - tMin) / Real.pi⌋
  have hdiff : u₂ - u₁ = Real.pi / 2 + (m : ℝ) * Real.pi := by
    dsimp only [u₁, u₂, red, m]; push_cast; ring
  have hm_lt : m < 1 := by
    have : (m : ℝ) * Real.pi < ((1 : ℤ) : ℝ) * Real.pi := by
      push_cast; linarith [hu₁_mem.1, hu₂_mem.2, hdiff]
    exact Int.cast_lt.mp (lt_of_mul_lt_mul_right this hpi.le)
  have hm_gt : -2 < m := by
    have : ((-2 : ℤ) : ℝ) * Real.pi < (m : ℝ) * Real.pi := by
      push_cast; linarith [hu₁_mem.2, hu₂_mem.1, hdiff]
    exact Int.cast_lt.mp (lt_of_mul_lt_mul_right this hpi.le)
  have ha_ex : ∃ a : ℝ, a ∈ Ico tMin (tMin + Real.pi) ∧
      a + Real.pi / 2 ∈ Ico tMin (tMin + Real.pi) ∧ I a = lam ∧ I (a + Real.pi / 2) = lam := by
    have hm_cases : m = 0 ∨ m = -1 := by omega
    rcases hm_cases with hm0 | hm1
    · have heq : u₂ = u₁ + Real.pi / 2 := by
        rw [hm0, Int.cast_zero, zero_mul, add_zero] at hdiff; linarith
      exact ⟨u₁, hu₁_mem, heq ▸ hu₂_mem, hIu₁, heq ▸ hIu₂⟩
    · have heq : u₁ = u₂ + Real.pi / 2 := by
        rw [hm1, Int.cast_neg, Int.cast_one, neg_one_mul] at hdiff; linarith
      exact ⟨u₂, hu₂_mem, heq ▸ hu₁_mem, hIu₂, heq ▸ hIu₁⟩
  obtain ⟨a, ha_mem, ha'_mem, hIa, hIa'⟩ := ha_ex
  have ha_gt : tMin < a := by
    refine lt_of_le_of_ne ha_mem.1 fun h0 ↦ ?_
    rcases le_or_gt (a + Real.pi / 2) tMax with hle | hgt
    · have := hmono ⟨le_rfl, htMin_lt.le⟩ ⟨by linarith, hle⟩ (by linarith : tMin < a + Real.pi / 2)
      linarith [h0 ▸ hIa]
    · have := hanti ⟨hgt.le, ha'_mem.2.le⟩ ⟨htMax_lt.le, le_rfl⟩ ha'_mem.2
      rw [hI_per tMin] at this
      linarith [h0 ▸ hIa]
  have ha_lt_tMax : a < tMax := by
    by_contra hge
    have := hanti ⟨not_lt.mp hge, ha_mem.2.le⟩ ⟨by linarith [not_lt.mp hge], ha'_mem.2.le⟩
      (by linarith : a < a + Real.pi / 2)
    linarith
  have htMax_lt_a' : tMax < a + Real.pi / 2 := by
    by_contra hle
    have := hmono ⟨ha_gt.le, ha_lt_tMax.le⟩ ⟨by linarith, not_lt.mp hle⟩
      (by linarith : a < a + Real.pi / 2)
    linarith
  refine ⟨a, ha_gt, ha_lt_tMax, htMax_lt_a', ha'_mem.2, hIa, hIa', fun t ht ↦ ?_⟩
  rcases le_or_gt t (tMin + Real.pi) with hle | hgt
  · have := hanti.antitoneOn ⟨htMax_lt_a'.le, ha'_mem.2.le⟩ ⟨by linarith [ht.1], hle⟩ ht.1
    linarith
  · have hsub : t - Real.pi ∈ Icc tMin a := ⟨by linarith, by linarith [ht.2]⟩
    have hIt : I t = I (t - Real.pi) := by
      have h1 := hI_per (t - Real.pi)
      rwa [sub_add_cancel] at h1
    rw [hIt]
    have := hmono.monotoneOn ⟨hsub.1, hsub.2.trans ha_lt_tMax.le⟩ ⟨ha_gt.le, ha_lt_tMax.le⟩ hsub.2
    linarith

/-- Tangent-angle form of the main lower bound: for every oriented tangent-angle parametrization
`φ` satisfying `IsTangentAngle φ`, the ground state energy of $-d^2/ds^2 + \phi'(s)^2$ is strictly
greater than `mainLowerBound`. -/
theorem main_result_tangentAngle {φ : ℝ → ℝ} (hφ : IsTangentAngle φ) :
    mainLowerBound < groundStateEnergy (fun s ↦ deriv φ s ^ 2) := by
  set lam : ℝ := groundStateEnergy (fun s ↦ deriv φ s ^ 2)
  by_cases h1 : 1 ≤ lam
  · exact mainLowerBound_lt_one.trans_le h1
  have hlam_lt : lam < 1 := not_le.mp h1
  obtain ⟨ψ, hψ1, hψ_per, hψ_pos, hx_cd, hy_cd, hdot_pos, hxy_eq⟩ := exists_groundState_xy hφ
  have hI_cont : Continuous (energyProj (coordX φ ψ) (coordY φ ψ)) :=
    continuous_energyProj hx_cd hy_cd fun t ↦ (hdot_pos t).ne'
  have hI_per : Function.Periodic (energyProj (coordX φ ψ) (coordY φ ψ)) Real.pi :=
    energyProj_periodic_pi _ _
  rcases facts_about_I hφ hψ1 hψ_per hψ_pos with
    ⟨_, hge1⟩ | ⟨tMin, tMax, htMin, htMax, hmono, hanti⟩
  · exfalso; linarith
  have hlam_pair : ∀ t : ℝ,
      energyProj (coordX φ ψ) (coordY φ ψ) t =
        energyProj (coordX φ ψ) (coordY φ ψ) (t + Real.pi / 2) →
      lam = energyProj (coordX φ ψ) (coordY φ ψ) t := fun t heq ↦ by
    rw [show lam = xyEnergy (coordX φ ψ) (coordY φ ψ) from hxy_eq.symm]
    exact two_angles_equal_I_corollary hx_cd hy_cd (hdot_pos t) (hdot_pos (t + Real.pi / 2)) heq
  obtain ⟨a, ha_gt, ha_lt, htMax_lt_a', ha'_lt, hIa, hIa', hI_le_lam⟩ :=
    exists_balanced_rotation hI_cont hI_per htMin htMax hmono hanti hlam_pair
  -- Rotate by `a` so that `I₁ 0 = I₁ (π/2) = lam` and `I₁ ≤ lam` on `[π/2, π]`.
  let φ₁ : ℝ → ℝ := fun s ↦ φ s - a
  have hφ₁ : IsTangentAngle φ₁ := isTangentAngle_sub_const hφ a
  obtain ⟨φInv₁, hcd_inv₁, hright₁, hleft₁, hper_inv₁, hpos_inv₁, hsin_inv₁, hcos_inv₁⟩ :=
    hφ₁.exists_inv
  have hI₁_eq : ∀ t : ℝ, energyProj (coordX φ₁ ψ) (coordY φ₁ ψ) t =
      energyProj (coordX φ ψ) (coordY φ ψ) (t + a) := fun t ↦ energyProj_sub_const φ ψ a t
  have hxy₁_eq : xyEnergy (coordX φ₁ ψ) (coordY φ₁ ψ) = lam := by
    have hφ₁_diff : Differentiable ℝ φ₁ :=
      ((isTangentAngle_iff.mp hφ₁).1.of_le (by norm_num)).differentiable one_ne_zero
    rw [xyEnergy_eq_energyFunctional hφ₁_diff (hψ1.differentiable one_ne_zero)]
    have hd_eq : (fun s ↦ deriv φ₁ s ^ 2) = fun s ↦ deriv φ s ^ 2 :=
      funext fun s ↦ by dsimp only [φ₁]; rw [deriv_sub_const]
    rw [hd_eq, ← xyEnergy_eq_energyFunctional
      (((isTangentAngle_iff.mp hφ).1.of_le (by norm_num)).differentiable one_ne_zero)
      (hψ1.differentiable one_ne_zero), hxy_eq]
  have hI₁_mono : StrictMonoOn (energyProj (coordX φ₁ ψ) (coordY φ₁ ψ)) (Icc 0 (tMax - a)) := by
    intro u hu v hv huv
    rw [hI₁_eq u, hI₁_eq v]
    exact hmono ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨by linarith [hv.1], by linarith [hv.2]⟩
      (by linarith)
  have hI₁_anti :
      StrictAntiOn (energyProj (coordX φ₁ ψ) (coordY φ₁ ψ)) (Icc (tMax - a) (Real.pi / 2)) := by
    intro u hu v hv huv
    rw [hI₁_eq u, hI₁_eq v]
    exact hanti ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨by linarith [hv.1], by linarith [hv.2]⟩
      (by linarith)
  have hI₁0 : energyProj (coordX φ₁ ψ) (coordY φ₁ ψ) 0 = lam := by
    rw [hI₁_eq 0, zero_add, hIa]
  have hI₁pi2 : energyProj (coordX φ₁ ψ) (coordY φ₁ ψ) (Real.pi / 2) = lam := by
    rw [hI₁_eq (Real.pi / 2), add_comm, hIa']
  have hI₁_le : ∀ t ∈ Icc (Real.pi / 2) Real.pi,
      energyProj (coordX φ₁ ψ) (coordY φ₁ ψ) t ≤ lam := fun t ht ↦ by
    rw [hI₁_eq t]
    exact hI_le_lam (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- `oddComponent φInv₁` never vanishes on `[π/2, π]`, so it has constant strict sign there.
  have hf₁_ne : ∀ t ∈ Icc (Real.pi / 2) Real.pi, oddComponent φInv₁ t ≠ 0 := fun t ht hf0 ↦ by
    have hb := bound_on_I_from_f hφ₁ hright₁ hper_inv₁ hpos_inv₁ hψ1 hψ_per hψ_pos t
    rw [hf0, abs_zero, mul_zero, zero_div, add_zero, one_zpow] at hb
    linarith [hI₁_le t ht]
  have hf₁_cont : Continuous (oddComponent φInv₁) := (contDiff_oddComponent hcd_inv₁).continuous
  rcases lt_or_gt_of_ne (hf₁_ne (Real.pi / 2) ⟨le_rfl, by linarith [Real.pi_pos]⟩) with
    hneg_pi2 | hpos_pi2
  · -- Rotate by an additional `π`: `I` is unchanged by `π`-periodicity, while `f` flips sign.
    have hf₁_neg : ∀ t ∈ Icc (Real.pi / 2) Real.pi, oddComponent φInv₁ t < 0 := by
      intro t ht
      by_contra hge
      obtain ⟨z, hz, hz0⟩ :=
        intermediate_value_Icc ht.1 hf₁_cont.continuousOn ⟨hneg_pi2.le, not_lt.mp hge⟩
      exact hf₁_ne z ⟨hz.1, hz.2.trans ht.2⟩ hz0
    let φ₂ : ℝ → ℝ := fun s ↦ φ₁ s - Real.pi
    have hφ₂ : IsTangentAngle φ₂ := isTangentAngle_sub_const hφ₁ Real.pi
    obtain ⟨φInv₂, hcd_inv₂, hright₂, hleft₂, hper_inv₂, hpos_inv₂, hsin_inv₂, hcos_inv₂⟩ :=
      hφ₂.exists_inv
    have hinv₂_eq : φInv₂ = fun t ↦ φInv₁ (t + Real.pi) :=
      inv_eq_of_isTangentAngle hφ₂ hright₂ fun t ↦ by
        dsimp only [φ₂]; rw [hright₁ (t + Real.pi)]; ring
    have hI₂_eq : ∀ t : ℝ, energyProj (coordX φ₂ ψ) (coordY φ₂ ψ) t =
        energyProj (coordX φ₁ ψ) (coordY φ₁ ψ) t := fun t ↦ by
      rw [energyProj_sub_const φ₁ ψ Real.pi t, energyProj_periodic_pi]
    have hxy₂_eq : xyEnergy (coordX φ₂ ψ) (coordY φ₂ ψ) = lam := by
      have hφ₂_diff : Differentiable ℝ φ₂ :=
        ((isTangentAngle_iff.mp hφ₂).1.of_le (by norm_num)).differentiable one_ne_zero
      rw [xyEnergy_eq_energyFunctional hφ₂_diff (hψ1.differentiable one_ne_zero)]
      have hd_eq : (fun s ↦ deriv φ₂ s ^ 2) = fun s ↦ deriv φ₁ s ^ 2 :=
        funext fun s ↦ by dsimp only [φ₂]; rw [deriv_sub_const]
      rw [hd_eq, ← xyEnergy_eq_energyFunctional
        (((isTangentAngle_iff.mp hφ₁).1.of_le (by norm_num)).differentiable one_ne_zero)
        (hψ1.differentiable one_ne_zero), hxy₁_eq]
    have hf₂_pos : ∀ t ∈ Icc (Real.pi / 2) Real.pi, 0 < oddComponent φInv₂ t := fun t ht ↦ by
      rw [hinv₂_eq, oddComponent_comp_add_const, oddComponent_add_pi hper_inv₁]
      linarith [hf₁_neg t ht]
    refine mainLowerBound_lt_of_normalized (tMax := tMax - a) hφ₂ hcd_inv₂ hright₂ hleft₂
      hper_inv₂ hpos_inv₂ hsin_inv₂ hcos_inv₂ hψ1 hψ_per hψ_pos hxy₂_eq hlam_lt
      (by linarith) (by linarith) ?_ ?_ ?_ ?_ ?_ hf₂_pos
    · intro u hu v hv huv; rw [hI₂_eq u, hI₂_eq v]; exact hI₁_mono hu hv huv
    · intro u hu v hv huv; rw [hI₂_eq u, hI₂_eq v]; exact hI₁_anti hu hv huv
    · rw [hI₂_eq 0]; exact hI₁0
    · rw [hI₂_eq (Real.pi / 2)]; exact hI₁pi2
    · intro t ht; rw [hI₂_eq t]; exact hI₁_le t ht
  · have hf₁_pos : ∀ t ∈ Icc (Real.pi / 2) Real.pi, 0 < oddComponent φInv₁ t := by
      intro t ht
      by_contra hle
      obtain ⟨z, hz, hz0⟩ :=
        intermediate_value_Icc' ht.1 hf₁_cont.continuousOn ⟨not_lt.mp hle, hpos_pi2.le⟩
      exact hf₁_ne z ⟨hz.1, hz.2.trans ht.2⟩ hz0
    exact mainLowerBound_lt_of_normalized (tMax := tMax - a) hφ₁ hcd_inv₁ hright₁ hleft₁
      hper_inv₁ hpos_inv₁ hsin_inv₁ hcos_inv₁ hψ1 hψ_per hψ_pos hxy₁_eq hlam_lt
      (by linarith) (by linarith) hI₁_mono hI₁_anti hI₁0 hI₁pi2 hI₁_le hf₁_pos

/-! ### 6. Main Paper Theorems (Theorem 2.1, Theorem 2.2, and Crude Bound) -/

/-- For every smooth, strictly convex, closed planar loop $\gamma$ of length $2\pi$, the ground
state energy $\lambda_\Gamma$ of $H_\Gamma = -d^2/ds^2 + \kappa(s)^2$ satisfies
$\lambda_\Gamma > \inf_{(\tilde\nu, \Delta) \in [0, 1] \times (0, \pi / 2)}
\max(B_1(\tilde\nu, \Delta), B_2(\tilde\nu, \Delta))$. -/
theorem theorem_main_results {γ : ℝ → ℂ} (hγ : IsSmoothStrictlyConvexLoop γ) :
    mainLowerBound < loopGroundEnergy γ := by
  obtain ⟨φ, hφ, hcurv⟩ := exists_isTangentAngle_of_isSmoothStrictlyConvexLoop hγ
  rw [loopGroundEnergy_def, show (fun s ↦ curvature γ s ^ 2) = fun s ↦ deriv φ s ^ 2 from
    funext fun s ↦ (hcurv s).symm]
  exact main_result_tangentAngle hφ

/-- For every smooth, strictly convex, closed planar loop $\gamma$ of length $2\pi$, the ground
state energy of $H_\Gamma = -d^2/ds^2 + \kappa(s)^2$ satisfies $\lambda_\Gamma > 0.81$. -/
theorem theorem_main_result2 {γ : ℝ → ℂ} (hγ : IsSmoothStrictlyConvexLoop γ) :
    (81 : ℝ) / 100 < loopGroundEnergy γ :=
  theorem_main_result2_of_main_result (theorem_main_results hγ)

/-- Crude $B_1$-only bound: for every smooth, strictly convex, closed planar loop $\gamma$ of
length $2\pi$, $\lambda_\Gamma > (3 + 2\sqrt{2}) / 8$. -/
theorem theorem_crude_bound {γ : ℝ → ℂ} (hγ : IsSmoothStrictlyConvexLoop γ) :
    (3 + 2 * Real.sqrt 2) / 8 < loopGroundEnergy γ :=
  crude_lower_bound.trans_lt (theorem_main_results hγ)

/-- Every smooth `Geometry.SupportConvexCurve` of perimeter `2π` admits an arc-length
parametrization `γ` satisfying `IsSmoothStrictlyConvexLoop γ` whose curvature agrees with
`C.curvature` and whose ground state energy satisfies both `mainLowerBound < loopGroundEnergy γ`
and `(81 : ℝ) / 100 < loopGroundEnergy γ`. -/
theorem theorem_main_results_supportConvexCurve
    (C : Geometry.SupportConvexCurve) (hcd : ContDiff ℝ (⊤ : ℕ∞) C.h)
    (hper : C.perimeter = 2 * Real.pi) :
    ∃ (γ : ℝ → ℂ) (φ : ℝ → ℝ),
      IsSmoothStrictlyConvexLoop γ ∧
      IsTangentAngle φ ∧
      (∀ s : ℝ, curvature γ s = C.curvature (φ s - Real.pi / 2)) ∧
      mainLowerBound < loopGroundEnergy γ ∧
      (81 : ℝ) / 100 < loopGroundEnergy γ := by
  obtain ⟨γ, φ, hγ, hφ, hcurv, _⟩ := exists_loop_of_supportConvexCurve C hcd hper
  exact ⟨γ, φ, hγ, hφ, hcurv, theorem_main_results hγ, theorem_main_result2 hγ⟩

/-- Joint intended-domain non-vacuity witness: there exists a non-circular,
non-centrally-symmetric smooth strictly convex closed loop of length `2π` with non-constant
curvature satisfying all hypotheses and conclusions of `theorem_main_results` and
`theorem_main_result2`. -/
theorem exists_noncircular_oval_satisfying_main_theorems :
    ∃ γ : ℝ → ℂ,
      IsSmoothStrictlyConvexLoop γ ∧
      (∃ s₁ s₂ : ℝ, curvature γ s₁ ≠ curvature γ s₂) ∧
      mainLowerBound < loopGroundEnergy γ ∧
      (81 : ℝ) / 100 < loopGroundEnergy γ := by
  obtain ⟨γ, hγ, hnc⟩ := exists_noncircular_smoothStrictlyConvexLoop
  exact ⟨γ, hγ, hnc, theorem_main_results hγ, theorem_main_result2 hγ⟩

end Papers.arxiv_2504_20229
