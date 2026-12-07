module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Yang, "Geometric flows and
   space-periodic solitons on the light-cone", arXiv:2502.06035v1,
   https://arxiv.org/abs/2502.06035, DOI: https://doi.org/10.1016/j.jde.2026.114666. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06035.Defs
public import Papers.arxiv_2502_06035.LightConeGeometry
public import Papers.arxiv_2502_06035.CubicElliptic
public import Papers.arxiv_2502_06035.LorentzSymmetries
public import Papers.arxiv_2502_06035.ProgressionAngle
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Solitons Rotating Around a Time-Like Axis

This module formalizes Section 4.1 (`Solitons rotating around a time-like axis`) of the source
paper—Proposition 4.4, Theorem 4.5, Remark 4.6 (including a counterexample to the printed sign
in Remark 4.6), the explicit global smooth time-like soliton construction, and the light-like /
Sturm-comparison non-closure lemmas—under standard Lean axioms. The main Remark 4.7 theorem and
Theorem 1.3 (closed soliton classification and existence) are proved in
`Papers.arxiv_2502_06035.ClosedSolitons`.

## Main declarations

* `Papers.arxiv_2502_06035.timelike_axis_iff_killingTimelike`,
  `Papers.arxiv_2502_06035.timelike_soliton_prop44`,
  `Papers.arxiv_2502_06035.timelike_soliton_axis_pos_of_periodic`: Proposition 4.4 (`μ > 0`,
  `ψ = -k_g / √μ`, and `k_g < 0` for solitons rotating around the time-like `x`-axis).
* `Papers.arxiv_2502_06035.timelike_solitonPeriod_eq_integral`,
  `Papers.arxiv_2502_06035.timelike_soliton_progressionAngle`: Theorem 4.5 (arc-length period
  `T`, progression angle `Λ^Θ = θ(s + T) - θ(s) = -√μ ∫_0^T k_g⁻¹ ds`, and rotational symmetry
  `r(s + T) = timelikeRotMatrix (progressionAngle lam μ) *ᵥ r(s)`).
* `Papers.arxiv_2502_06035.timelikeSolitonKg`, `Papers.arxiv_2502_06035.timelikeSolitonPsi`,
  `Papers.arxiv_2502_06035.timelikeSolitonTheta`,
  `Papers.arxiv_2502_06035.timelikeSolitonCurve`,
  `Papers.arxiv_2502_06035.timelikeSoliton_exists_global`,
  `Papers.arxiv_2502_06035.remark44_repaired_psi_solves_ode`,
  `Papers.arxiv_2502_06035.remark44_printed_sign_counterexample`: explicit global smooth
  time-like soliton construction, repaired Remark 4.6 `sn²` formula, and counterexample to the
  missing leading minus sign in the printed Remark 4.6 formula.
* `Papers.arxiv_2502_06035.not_periodic_lightlike_soliton`,
  `Papers.arxiv_2502_06035.spacelike_refl_frenet`,
  `Papers.arxiv_2502_06035.spacelike_sturm_absurd`: non-closure of light-like (`μ = 0`)
  periodic solitons and reflection / Sturm-comparison lemmas for space-like solitons.

## Source correspondence

* `cfc250204.tex` (`arXiv:2502.06035v1`): Section 4.1
  (`Solitons rotating around a time-like axis`, Proposition 4.4, Theorem 4.5, and Remark 4.6).
-/

public section

namespace Papers.arxiv_2502_06035

open Filter Matrix MeasureTheory Real Set TauCeti.Real
open scoped ContDiff Interval Topology

/-! ### Auxiliary private helpers -/

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma exists_globalMax_of_periodic {f : ℝ → ℝ} {P : ℝ} (hP : 0 < P)
    (hcont : Continuous f) (hper : Function.Periodic f P) :
    ∃ m : ℝ, ∀ s, f s ≤ f m := by
  obtain ⟨m, _, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hP.le) hcont.continuousOn
  refine ⟨m, fun s ↦ ?_⟩
  let n : ℤ := ⌊s / P⌋
  have hsub : s - n * P ∈ Icc 0 P := ⟨by
    have h1 : (n : ℝ) * P ≤ s :=
      (mul_le_mul_of_nonneg_right (Int.floor_le _) hP.le).trans_eq (div_mul_cancel₀ s hP.ne')
    linarith, by
    have h1 : s < ((n : ℝ) + 1) * P :=
      (div_mul_cancel₀ s hP.ne').symm.trans_lt (mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) hP)
    linarith⟩
  have hpeq : f (s - n * P) = f s := by
    simpa [sub_eq_add_neg, neg_mul] using hper.int_mul (-n) s
  rw [← hpeq]; exact hm hsub

private lemma not_hasDerivAt_pos_of_isLocalMax {f f' : ℝ → ℝ} {m c δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hc : 0 < c) (hf'0 : f' m = 0)
    (hfd : ∀ t ∈ Icc m (m + δ₀), HasDerivAt f (f' t) t)
    (hf'' : HasDerivAt f' c m) (hloc : IsLocalMax f m) : False := by
  have hev1 := (tendsto_order.mp hf''.tendsto_slope_zero_right).1 0 hc
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev1
  rcases hev1 with ⟨δ₁, hδ₁, hB1⟩
  rw [IsLocalMax, IsMaxFilter, Filter.Eventually, Metric.mem_nhds_iff] at hloc
  rcases hloc with ⟨δ₂, hδ₂, hB2⟩
  set δ := min (min δ₁ δ₂) δ₀
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hδ₀
  have hδ1 : δ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ2 : δ ≤ δ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ0 : δ ≤ δ₀ := min_le_right _ _
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f (show m < m + δ / 2 by linarith)
    (fun t ht ↦ (hfd t ⟨ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hfd t ⟨ht.1.le, by linarith [ht.2]⟩).differentiableAt.differentiableWithinAt)
  have hξ_mem : ξ - m ∈ Metric.ball (0 : ℝ) δ₁ ∩ Ioi 0 :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hξ.1)]
        linarith [hξ.2], sub_pos.mpr hξ.1⟩
  have hsl : 0 < (ξ - m)⁻¹ • (f' (m + (ξ - m)) - f' m) := hB1 hξ_mem
  rw [smul_eq_mul, add_sub_cancel, hf'0, sub_zero] at hsl
  have hf'ξ : 0 < f' ξ := pos_of_mul_pos_right hsl (inv_pos.mpr (sub_pos.mpr hξ.1)).le
  rw [(hfd ξ ⟨hξ.1.le, by linarith [hξ.2]⟩).deriv] at hslope
  have hmem2 : m + δ / 2 ∈ Metric.ball m δ₂ := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith
  have hle : f (m + δ / 2) ≤ f m := hB2 hmem2
  have hsl_le : (f (m + δ / 2) - f m) / (m + δ / 2 - m) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

private lemma second_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {m : ℝ}
    (hCD : ContDiff ℝ 2 f) (hloc : IsLocalMax f m) :
    deriv f m = 0 ∧ deriv (deriv f) m ≤ 0 := by
  refine ⟨hloc.deriv_eq_zero, ?_⟩
  by_contra hpos; push Not at hpos
  have hd1 : DifferentiableAt ℝ (deriv f) m :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hCD).2.2.differentiable (by norm_num) m
  exact not_hasDerivAt_pos_of_isLocalMax zero_lt_one hpos hloc.deriv_eq_zero
    (fun t _ ↦ (hCD.differentiable (by norm_num) t).hasDerivAt) hd1.hasDerivAt hloc

/-! ### 1. Proposition 4.4: time-like `x`-axis soliton conservation and sign determination -/

/-- Equivalence between the Killing axis equation `(k_g)_s r - k_g T = (b⁻¹ • e₀) ×_L r` and the
paper's equatorial relation `b • ((k_g)_s r - k_g T) = killingTimelike r`. -/
theorem timelike_axis_iff_killingTimelike {r T : ℝ → Fin 3 → ℝ} {kg : ℝ → ℝ} {b : ℝ}
    (hb : b ≠ 0) (s : ℝ) :
    deriv kg s • r s - kg s • T s = lorentzCross3 (b⁻¹ • vec3 1 0 0) (r s) ↔
      b • (deriv kg s • r s - kg s • T s) = killingTimelike (r s) := by
  rw [lorentzCross3_smul_left, ← killingTimelike_eq_cross]
  constructor <;> intro h
  · rw [h, smul_smul, mul_inv_cancel₀ hb, one_smul]
  · rw [← h, smul_smul, inv_mul_cancel₀ hb, one_smul]

/-- Proposition 4.4 (positive-scale form): if a positively oriented light-cone soliton rotates
around the time-like `x`-axis with axis `b⁻¹ • vec3 1 0 0` (`b > 0`), then `μ := b⁻¹ ^ 2 > 0`,
`k_g` solves the stationary KdV soliton ODE with parameter `μ`, `b⁻¹ = √μ`, `ψ = -k_g / √μ`, and
`k_g < 0` everywhere. -/
theorem timelike_soliton_prop44 {r T Y : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ} {b : ℝ}
    (hb : 0 < b) (hLift : HasPolarLift r ψ θ) (hLC : HasLightConeFrenet r T Y kg)
    (hCD : ContDiff ℝ 3 kg)
    (hAxis : ∀ s, deriv kg s • r s - kg s • T s = lorentzCross3 (b⁻¹ • vec3 1 0 0) (r s)) :
    let μ : ℝ := b⁻¹ ^ 2
    0 < μ ∧ (∃ lam : ℝ, SatisfiesSolitonCurvatureODE kg lam μ) ∧
      b⁻¹ = √μ ∧ (∀ s, ψ s = -kg s / √μ) ∧ (∀ s, kg s < 0) := by
  have hb_inv : 0 < b⁻¹ := inv_pos.mpr hb
  rcases hLift.soliton_axis_conservation hLC hCD hAxis with ⟨_, hpol, _, _, lam, hODE⟩
  have hinner : -lorentzInner3 (b⁻¹ • vec3 1 0 0) (b⁻¹ • vec3 1 0 0) = b⁻¹ ^ 2 := by
    simp only [lorentzInner3_apply, Pi.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two]; ring
  rw [hinner] at hODE
  have hsqrt : √(b⁻¹ ^ 2) = b⁻¹ := sqrt_sq hb_inv.le
  have hψ : ∀ s, ψ s = -kg s / √(b⁻¹ ^ 2) := fun s ↦ by
    have h := hpol s
    simp only [Pi.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two, mul_one, mul_zero,
      zero_mul, add_zero] at h
    rw [hsqrt]; exact eq_div_of_mul_eq hb_inv.ne' (by linarith)
  have hkg_neg : ∀ s, kg s < 0 := fun s ↦ by
    have h1 := hψ s; rw [hsqrt] at h1
    have h2 : ψ s * b⁻¹ = -kg s := (eq_div_iff hb_inv.ne').mp h1
    nlinarith [hLift.ψ_pos s]
  exact ⟨sq_pos_of_pos hb_inv, ⟨lam, hODE⟩, hsqrt.symm, hψ, hkg_neg⟩

/-- Proposition 4.4 (general periodic form): if a periodic light-cone soliton rotates around the
`x`-axis with arbitrary nonzero Killing generator `c • vec3 1 0 0` (`c ≠ 0`), then `c > 0`,
`μ := c ^ 2 > 0`, `k_g` solves the stationary KdV soliton ODE with parameter `μ`, `ψ = -k_g / √μ`,
and `k_g < 0` everywhere. -/
theorem timelike_soliton_axis_pos_of_periodic {r T Y : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ}
    {c P : ℝ} (hc : c ≠ 0) (hP : 0 < P) (hLift : HasPolarLift r ψ θ)
    (hLC : HasLightConeFrenet r T Y kg) (hCD : ContDiff ℝ 3 kg)
    (hper : Function.Periodic kg P)
    (hAxis : ∀ s, deriv kg s • r s - kg s • T s = lorentzCross3 (c • vec3 1 0 0) (r s)) :
    0 < c ∧ 0 < c ^ 2 ∧ (∃ lam : ℝ, SatisfiesSolitonCurvatureODE kg lam (c ^ 2)) ∧
      (∀ s, ψ s = -kg s / √(c ^ 2)) ∧ (∀ s, kg s < 0) := by
  rcases hLift.soliton_axis_conservation hLC hCD hAxis with ⟨_, hpol, _, _, lam, hODE⟩
  have hinner : -lorentzInner3 (c • vec3 1 0 0) (c • vec3 1 0 0) = c ^ 2 := by
    simp only [lorentzInner3_apply, Pi.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two]; ring
  rw [hinner] at hODE
  have hkg_eq : ∀ s, kg s = -(c * ψ s) := fun s ↦ by
    have h := hpol s
    simp only [Pi.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two, mul_one, mul_zero,
      zero_mul, add_zero] at h
    linarith
  have hc_pos : 0 < c := by
    by_contra hle; push Not at hle
    have hc_neg : c < 0 := lt_of_le_of_ne hle hc
    obtain ⟨m, hm_glob⟩ := exists_globalMax_of_periodic hP hCD.continuous hper
    obtain ⟨hdkg_m, hdd_le⟩ := second_deriv_nonpos_of_isLocalMax (hCD.of_le (by norm_num))
      (Filter.Eventually.of_forall hm_glob)
    have hode_all := satisfiesSolitonCurvatureODE_iff.mp hODE
    have h2 := hode_all.2.1 m
    have h1 := hode_all.2.2 m; rw [hdkg_m] at h1
    have hM_pos : 0 < kg m := by rw [hkg_eq m]; nlinarith [hLift.ψ_pos m]
    have hmu_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    nlinarith [sq_nonneg (kg m)]
  have hAxis' : ∀ s, deriv kg s • r s - kg s • T s =
      lorentzCross3 ((c⁻¹)⁻¹ • vec3 1 0 0) (r s) := by simpa [inv_inv] using hAxis
  obtain ⟨hmu, hode', _, hψ, hkg_neg⟩ :=
    timelike_soliton_prop44 (inv_pos.mpr hc_pos) hLift hLC hCD hAxis'
  simp only [inv_inv] at hmu hode' hψ
  exact ⟨hc_pos, hmu, hode', hψ, hkg_neg⟩

/-! ### 2. Theorem 4.5, explicit global time-like soliton, and Remark 4.6 -/

/-- Arc-length period identity for `μ > 0` and `HasThreeRealCubicRoots lam μ`:
`T = 2 ∫_{x₁}^{x₂} (x³ - λ x - μ)^{-1/2} dx`. -/
theorem timelike_solitonPeriod_eq_integral {lam μ : ℝ} (hroots : HasThreeRealCubicRoots lam μ) :
    solitonPeriod (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ) =
      2 * ∫ x in cubicRoot1 lam μ..cubicRoot2 lam μ, 1 / √(x ^ 3 - lam * x - μ) := by
  have h := solitonPeriod_eq_integral (cubicRoot_sum (lam := lam) (μ := μ))
    (cubicRoot1_lt_cubicRoot2 hroots) (cubicRoot2_lt_cubicRoot3 hroots)
  rw [cubicRoot_sum_mul hroots, neg_neg, cubicRoot_prod hroots] at h
  exact h

/-- Theorem 4.5 (`thm-ang`): for a non-constant periodic soliton rotating around the time-like
`x`-axis with `μ > 0`, `HasThreeRealCubicRoots lam μ`, and profile `ψ = -k_g / √μ`, the angular
increment over one fundamental curvature period `T = solitonPeriod x₁ x₂ x₃` equals the
progression angle `Λ^Θ(λ, μ) = -√μ ∫_0^T k_g⁻¹ ds = -2 √μ ∫_{x₁}^{x₂} (x √(x³ - λ x - μ))⁻¹ dx`,
and `r(s + T) = timelikeRotMatrix (progressionAngle lam μ) *ᵥ r(s)` for all `s`. -/
theorem timelike_soliton_progressionAngle {r : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ}
    {lam μ P : ℝ} (hμ : 0 < μ) (hP : 0 < P) (hLift : HasPolarLift r ψ θ)
    (hODE : SatisfiesSolitonCurvatureODE kg lam μ) (hper : Function.Periodic kg P)
    (hnc : ¬ ∃ c, ∀ s, kg s = c) (hψ : ∀ s, ψ s = -kg s / √μ) :
    HasThreeRealCubicRoots lam μ ∧
      let T₀ := solitonPeriod (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ)
      (∀ s, θ (s + T₀) - θ s = progressionAngle lam μ) ∧
      (∀ s, r (s + T₀) = (timelikeRotMatrix (progressionAngle lam μ)).mulVec (r s)) ∧
      progressionAngle lam μ = -√μ * ∫ t in (0 : ℝ)..T₀, (kg t)⁻¹ := by
  obtain ⟨hroots, s₀, hshift⟩ :=
    exists_translate_jacobiSolitonCurvature_of_periodic hODE hP hper hnc
  set x₁ := cubicRoot1 lam μ; set x₂ := cubicRoot2 lam μ; set x₃ := cubicRoot3 lam μ
  set T₀ := solitonPeriod x₁ x₂ x₃
  have h12 := cubicRoot1_lt_cubicRoot2 hroots; have h23 := cubicRoot2_lt_cubicRoot3 hroots
  have hper_j := periodic_jacobiSolitonCurvature h12 h23
  have hper_kg : Function.Periodic kg T₀ := fun s ↦ by
    rw [hshift (s + T₀), hshift s, show s + T₀ - s₀ = (s - s₀) + T₀ by ring, hper_j (s - s₀)]
  have hper_ψ : Function.Periodic ψ T₀ := fun s ↦ by rw [hψ (s + T₀), hψ s, hper_kg s]
  have hinv_cont : Continuous (fun t ↦ (ψ t)⁻¹) :=
    hLift.contDiff_ψ.continuous.inv₀ (fun t ↦ (hLift.ψ_pos t).ne')
  have hinv_j_per : Function.Periodic (fun t ↦ (jacobiSolitonCurvature x₁ x₂ x₃ t)⁻¹) T₀ :=
    fun t ↦ by dsimp only; rw [hper_j t]
  have hkg_int : ∀ s, ∫ t in s..(s + T₀), (kg t)⁻¹ =
      ∫ t in (0 : ℝ)..T₀, (jacobiSolitonCurvature x₁ x₂ x₃ t)⁻¹ := fun s ↦ by
    have h1 : ∫ t in s..(s + T₀), (kg t)⁻¹ =
        ∫ t in (s - s₀)..(s - s₀ + T₀), (jacobiSolitonCurvature x₁ x₂ x₃ t)⁻¹ := by
      have hsub := intervalIntegral.integral_comp_sub_right
        (f := fun u ↦ (jacobiSolitonCurvature x₁ x₂ x₃ u)⁻¹) (a := s) (b := s + T₀) s₀
      simpa [hshift, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hsub
    rw [h1]; exact hinv_j_per.intervalIntegral_add_eq (s - s₀) 0 |>.trans (by simp)
  have hprog : progressionAngle lam μ =
      -√μ * ∫ t in (0 : ℝ)..T₀, (jacobiSolitonCurvature x₁ x₂ x₃ t)⁻¹ :=
    progressionAngle_eq_period_integral hμ hroots
  have hθ_inc : ∀ s, θ (s + T₀) - θ s = progressionAngle lam μ := fun s ↦ by
    have hftc : ∫ t in s..(s + T₀), (ψ t)⁻¹ = θ (s + T₀) - θ s :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hLift.hasDerivAt_θ t)
        (hinv_cont.intervalIntegrable _ _)
    rw [← hftc, hprog]
    have hpsi_inv : ∀ t, (ψ t)⁻¹ = -√μ * (kg t)⁻¹ := fun t ↦ by rw [hψ t, inv_div, div_neg]; ring
    simp_rw [hpsi_inv, intervalIntegral.integral_const_mul, hkg_int s]
  have hr_rot : ∀ s, r (s + T₀) = (timelikeRotMatrix (progressionAngle lam μ)).mulVec (r s) := by
    intro s
    have hθs : θ (s + T₀) = θ s + progressionAngle lam μ := by linarith [hθ_inc s]
    rw [hLift.eq_polar (s + T₀), hLift.eq_polar s, hper_ψ s, hθs, timelikeRotMatrix_mulVec]
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [lightConePolar_zero, lightConePolar_one, lightConePolar_two,
        vec3_zero, vec3_one, vec3_two, cos_add, sin_add] <;> ring
  exact ⟨hroots, hθ_inc, hr_rot, by rw [hprog, ← hkg_int 0, zero_add]⟩

/-- Curvature profile `k_g(s) = x₁ + (x₂ - x₁) sn²(...)` of the explicit time-like soliton. -/
noncomputable def timelikeSolitonKg (lam μ s : ℝ) : ℝ :=
  jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ) s

theorem timelikeSolitonKg_def (lam μ : ℝ) :
    timelikeSolitonKg lam μ =
      jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ) := by rfl

@[simp, grind =] theorem timelikeSolitonKg_apply (lam μ s : ℝ) :
    timelikeSolitonKg lam μ s =
      jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ) s := by rfl

/-- Radial profile `ψ(s) = -k_g(s) / √μ` of the explicit time-like soliton (repaired Remark 4.6). -/
noncomputable def timelikeSolitonPsi (lam μ s : ℝ) : ℝ :=
  -timelikeSolitonKg lam μ s / √μ

theorem timelikeSolitonPsi_def (lam μ : ℝ) :
    timelikeSolitonPsi lam μ = fun s ↦ -timelikeSolitonKg lam μ s / √μ := by rfl

@[simp, grind =] theorem timelikeSolitonPsi_apply (lam μ s : ℝ) :
    timelikeSolitonPsi lam μ s = -timelikeSolitonKg lam μ s / √μ := by rfl

/-- Angular coordinate `θ(s) = ∫_0^s (ψ t)⁻¹ dt` of the explicit time-like soliton. -/
noncomputable def timelikeSolitonTheta (lam μ s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, (timelikeSolitonPsi lam μ t)⁻¹

theorem timelikeSolitonTheta_def (lam μ : ℝ) :
    timelikeSolitonTheta lam μ = fun s ↦ ∫ t in (0 : ℝ)..s, (timelikeSolitonPsi lam μ t)⁻¹ := by rfl

@[simp, grind =] theorem timelikeSolitonTheta_apply (lam μ s : ℝ) :
    timelikeSolitonTheta lam μ s = ∫ t in (0 : ℝ)..s, (timelikeSolitonPsi lam μ t)⁻¹ := by rfl

/-- Explicit global time-like soliton curve `r(s) = (ψ(s), ψ(s) cos θ(s), ψ(s) sin θ(s))`. -/
noncomputable def timelikeSolitonCurve (lam μ s : ℝ) : Fin 3 → ℝ :=
  lightConePolar (timelikeSolitonPsi lam μ s) (timelikeSolitonTheta lam μ s)

theorem timelikeSolitonCurve_def (lam μ : ℝ) :
    timelikeSolitonCurve lam μ =
      fun s ↦ lightConePolar (timelikeSolitonPsi lam μ s) (timelikeSolitonTheta lam μ s) := by rfl

@[simp, grind =] theorem timelikeSolitonCurve_apply (lam μ s : ℝ) (i : Fin 3) :
    timelikeSolitonCurve lam μ s i =
      lightConePolar (timelikeSolitonPsi lam μ s) (timelikeSolitonTheta lam μ s) i := by rfl

/-- Repaired Remark 4.6: for `μ > 0` and `HasThreeRealCubicRoots lam μ`, the positive profile
`ψ(s) = -(x₁ + (x₂ - x₁) sn²(...)) / √μ` satisfies `SatisfiesSolitonPsiODE`, `ψ(0) = -x₁ / √μ`,
`ψ'(0) = 0`, and `-x₂ / √μ ≤ ψ(s) ≤ -x₁ / √μ`. -/
theorem remark44_repaired_psi_solves_ode {lam μ : ℝ} (hμ : 0 < μ)
    (hroots : HasThreeRealCubicRoots lam μ) :
    SatisfiesSolitonPsiODE (timelikeSolitonKg lam μ) (timelikeSolitonPsi lam μ) ∧
      timelikeSolitonPsi lam μ 0 = -cubicRoot1 lam μ / √μ ∧
      deriv (timelikeSolitonPsi lam μ) 0 = 0 ∧
      ∀ s, -cubicRoot2 lam μ / √μ ≤ timelikeSolitonPsi lam μ s ∧
        timelikeSolitonPsi lam μ s ≤ -cubicRoot1 lam μ / √μ := by
  have h12 := cubicRoot1_lt_cubicRoot2 hroots; have h23 := cubicRoot2_lt_cubicRoot3 hroots
  have hsum : cubicRoot1 lam μ + cubicRoot2 lam μ + cubicRoot3 lam μ = 0 := cubicRoot_sum
  have hrt_pos : 0 < √μ := sqrt_pos.mpr hμ
  have hkg_cd : ContDiff ℝ (⊤ : ℕ∞) (timelikeSolitonKg lam μ) := by
    rw [timelikeSolitonKg_def]; exact contDiff_jacobiSolitonCurvature hsum h12 h23
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) (timelikeSolitonPsi lam μ) := by
    have hfun : timelikeSolitonPsi lam μ = fun s ↦ (-(√μ)⁻¹) * timelikeSolitonKg lam μ s := by
      ext s; simp only [timelikeSolitonPsi_apply]; ring
    rw [hfun]; exact contDiff_const.mul hkg_cd
  have hx2_neg : cubicRoot2 lam μ < 0 := cubicRoot2_neg_of_mu_pos hroots hμ
  have hbounds : ∀ s, -cubicRoot2 lam μ / √μ ≤ timelikeSolitonPsi lam μ s ∧
      timelikeSolitonPsi lam μ s ≤ -cubicRoot1 lam μ / √μ := fun s ↦ by
    have hmem := jacobiSolitonCurvature_mem_Icc (x₃ := cubicRoot3 lam μ) h12 s
    simp only [timelikeSolitonPsi_apply, timelikeSolitonKg_apply]
    exact ⟨div_le_div_of_nonneg_right (by linarith [hmem.2]) hrt_pos.le,
      div_le_div_of_nonneg_right (by linarith [hmem.1]) hrt_pos.le⟩
  have hψ_pos : ∀ s, 0 < timelikeSolitonPsi lam μ s := fun s ↦ by
    linarith [(hbounds s).1, div_pos (neg_pos.mpr hx2_neg) hrt_pos]
  have hderiv_ψ : ∀ s, deriv (timelikeSolitonPsi lam μ) s =
      -deriv (timelikeSolitonKg lam μ) s / √μ := fun s ↦ by
    have h1 : HasDerivAt (timelikeSolitonPsi lam μ)
      (-deriv (timelikeSolitonKg lam μ) s / √μ) s := by
      rw [timelikeSolitonPsi_def]
      exact ((hkg_cd.differentiable (by simp) s).hasDerivAt.neg).div_const (√μ)
    exact h1.deriv
  have hderiv2_ψ : ∀ s, deriv (deriv (timelikeSolitonPsi lam μ)) s =
      -deriv (deriv (timelikeSolitonKg lam μ)) s / √μ := fun s ↦ by
    have hd1_cd := (contDiff_infty_iff_deriv.mp hkg_cd).2
    have h1 : HasDerivAt (deriv (timelikeSolitonPsi lam μ))
        (-deriv (deriv (timelikeSolitonKg lam μ)) s / √μ) s := by
      rw [show deriv (timelikeSolitonPsi lam μ) = fun t ↦ -deriv (timelikeSolitonKg lam μ) t / √μ
        from funext hderiv_ψ]
      exact ((hd1_cd.differentiable (by simp) s).hasDerivAt.neg).div_const (√μ)
    exact h1.deriv
  refine ⟨satisfiesSolitonPsiODE_iff.mpr ⟨hψ_cd.of_le (by simp), hψ_pos, fun s ↦ ?_⟩,
    by simp [timelikeSolitonPsi_apply, timelikeSolitonKg_apply],
    by rw [hderiv_ψ 0, timelikeSolitonKg_def, deriv_jacobiSolitonCurvature_zero h12 h23,
        neg_zero, zero_div],
    hbounds⟩
  rw [hderiv2_ψ s, hderiv_ψ s, timelikeSolitonPsi_apply, timelikeSolitonKg_def]
  have hode_id := jacobiSolitonCurvature_ode_identity hsum h12 h23 s
  rw [cubicRoot_prod hroots] at hode_id
  have hkg_ne :
      jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ) s ≠ 0 :=
    ne_of_lt (lt_of_le_of_lt
      (jacobiSolitonCurvature_mem_Icc (x₃ := cubicRoot3 lam μ) h12 s).2 hx2_neg)
  have hsq : √μ ^ 2 = μ := sq_sqrt hμ.le
  field_simp [hrt_pos.ne', hkg_ne]; linear_combination -hode_id + hsq

/-- Counterexample for the printed formula in Remark 4.6 (`cfc250204.tex:919`): omitting the
leading minus sign in `(x₁ + (x₂ - x₁) sn²(...)) / √μ` yields a strictly negative value at
`s = 0` for every `μ > 0` and `HasThreeRealCubicRoots lam μ`, violating both `ψ > 0` and
`ψ(0) = -x₁ / √μ`. -/
theorem remark44_printed_sign_counterexample {lam μ : ℝ} (hμ : 0 < μ)
    (hroots : HasThreeRealCubicRoots lam μ) :
    let printedPsi : ℝ → ℝ := fun s ↦ timelikeSolitonKg lam μ s / √μ
    printedPsi 0 < 0 ∧ printedPsi 0 ≠ -cubicRoot1 lam μ / √μ := by
  have hrt_pos : 0 < √μ := sqrt_pos.mpr hμ
  have hx1_neg : cubicRoot1 lam μ < 0 := cubicRoot1_neg hroots
  have hval : timelikeSolitonKg lam μ 0 / √μ = cubicRoot1 lam μ / √μ := by
    simp [timelikeSolitonKg_apply]
  have hneg : cubicRoot1 lam μ / √μ < 0 := div_neg_of_neg_of_pos hx1_neg hrt_pos
  have hpos : 0 < -cubicRoot1 lam μ / √μ := div_pos (neg_pos.mpr hx1_neg) hrt_pos
  dsimp only; exact ⟨by rw [hval]; exact hneg, by rw [hval]; linarith⟩

/-- Explicit global smooth time-like soliton construction: for every `μ > 0` and
`HasThreeRealCubicRoots lam μ`, `timelikeSolitonCurve lam μ` is a `C^∞` light-cone soliton curve
rotating around the `x`-axis with Killing generator `√μ • vec3 1 0 0`, curvature
`timelikeSolitonKg lam μ`, polar lift `(timelikeSolitonPsi lam μ, timelikeSolitonTheta lam μ)`,
period-rotation identity `r(s + T) = timelikeRotMatrix (progressionAngle lam μ) *ᵥ r(s)`, and
radial bounds `-x₂ / √μ ≤ ψ(s) ≤ -x₁ / √μ`. -/
theorem timelikeSoliton_exists_global {lam μ : ℝ} (hμ : 0 < μ)
    (hroots : HasThreeRealCubicRoots lam μ) :
    let kg := timelikeSolitonKg lam μ
    let ψ := timelikeSolitonPsi lam μ
    let θ := timelikeSolitonTheta lam μ
    let r := timelikeSolitonCurve lam μ
    let T_vec : ℝ → Fin 3 → ℝ := fun s ↦
      vec3 (deriv ψ s) (deriv ψ s * cos (θ s) - sin (θ s))
        (deriv ψ s * sin (θ s) + cos (θ s))
    let Y_vec : ℝ → Fin 3 → ℝ := fun s ↦
      (2 * ψ s)⁻¹ • vec3 (-(1 + deriv ψ s ^ 2))
        ((1 - deriv ψ s ^ 2) * cos (θ s) + 2 * deriv ψ s * sin (θ s))
        (-(2 * deriv ψ s) * cos (θ s) + (1 - deriv ψ s ^ 2) * sin (θ s))
    let T₀ := solitonPeriod (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ)
    HasPolarLift r ψ θ ∧
      HasLightConeFrenet r T_vec Y_vec kg ∧
      IsLightConeSolitonCurve r T_vec Y_vec kg ∧
      (∀ s, deriv kg s • r s - kg s • T_vec s = lorentzCross3 (√μ • vec3 1 0 0) (r s)) ∧
      (∀ s, θ (s + T₀) - θ s = progressionAngle lam μ) ∧
      (∀ s, r (s + T₀) = (timelikeRotMatrix (progressionAngle lam μ)).mulVec (r s)) ∧
      θ 0 = 0 ∧ ψ 0 = -cubicRoot1 lam μ / √μ ∧ deriv ψ 0 = 0 ∧
      (∀ s, -cubicRoot2 lam μ / √μ ≤ ψ s ∧ ψ s ≤ -cubicRoot1 lam μ / √μ) := by
  set kg := timelikeSolitonKg lam μ; set ψ := timelikeSolitonPsi lam μ
  set θ := timelikeSolitonTheta lam μ; set r := timelikeSolitonCurve lam μ
  set T_vec : ℝ → Fin 3 → ℝ := fun s ↦
    vec3 (deriv ψ s) (deriv ψ s * cos (θ s) - sin (θ s)) (deriv ψ s * sin (θ s) + cos (θ s))
  set Y_vec : ℝ → Fin 3 → ℝ := fun s ↦
    (2 * ψ s)⁻¹ • vec3 (-(1 + deriv ψ s ^ 2))
      ((1 - deriv ψ s ^ 2) * cos (θ s) + 2 * deriv ψ s * sin (θ s))
      (-(2 * deriv ψ s) * cos (θ s) + (1 - deriv ψ s ^ 2) * sin (θ s))
  set T₀ := solitonPeriod (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ)
  have h12 := cubicRoot1_lt_cubicRoot2 hroots; have h23 := cubicRoot2_lt_cubicRoot3 hroots
  have hsum : cubicRoot1 lam μ + cubicRoot2 lam μ + cubicRoot3 lam μ = 0 := cubicRoot_sum
  have hrt_pos : 0 < √μ := sqrt_pos.mpr hμ
  obtain ⟨hode_ψ, hψ0, hdψ0, hbounds⟩ := remark44_repaired_psi_solves_ode hμ hroots
  have hode_ψ' := satisfiesSolitonPsiODE_iff.mp hode_ψ
  have hψ_pos : ∀ s, 0 < ψ s := hode_ψ'.2.1
  have hkg_cd : ContDiff ℝ (⊤ : ℕ∞) kg := by
    rw [show kg = _ from timelikeSolitonKg_def lam μ]
    exact contDiff_jacobiSolitonCurvature hsum h12 h23
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    have hfun : ψ = fun s ↦ (-(√μ)⁻¹) * kg s := by
      ext s; simp only [ψ, timelikeSolitonPsi_apply, kg]; ring
    rw [hfun]; exact contDiff_const.mul hkg_cd
  have hinv_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ (ψ s)⁻¹) := hψ_cd.inv (fun s ↦ (hψ_pos s).ne')
  have hθ_deriv : ∀ s, HasDerivAt θ ((ψ s)⁻¹) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hinv_cd.continuous.intervalIntegrable 0 s)
      (hinv_cd.continuous.stronglyMeasurableAtFilter _ _) hinv_cd.continuous.continuousAt
  have hθ_cd : ContDiff ℝ (⊤ : ℕ∞) θ := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun s ↦ (hθ_deriv s).differentiableAt, ?_⟩
    rw [show deriv θ = fun s ↦ (ψ s)⁻¹ from funext fun s ↦ (hθ_deriv s).deriv]; exact hinv_cd
  have hLift : HasPolarLift r ψ θ := ⟨hψ_cd, hθ_cd, hψ_pos, fun _ ↦ rfl, hθ_deriv⟩
  have hLC_raw := hasLightConeFrenet_of_polar_profile hψ_cd hψ_pos hθ_deriv
  have hkg_eq_raw : (fun s ↦ (deriv (deriv ψ) s - (deriv ψ s ^ 2 + 1) / (2 * ψ s)) / ψ s) = kg :=
    funext fun s ↦ (div_eq_iff (hψ_pos s).ne').mpr (by linarith [hode_ψ'.2.2 s])
  rw [hkg_eq_raw] at hLC_raw
  have hAxis : ∀ s, deriv kg s • r s - kg s • T_vec s =
      lorentzCross3 (√μ • vec3 1 0 0) (r s) := fun s ↦ by
    have hdψ : deriv ψ s = -deriv kg s / √μ := by
      have h1 : HasDerivAt ψ (-deriv kg s / √μ) s := by
        rw [show ψ = fun t ↦ -(kg t) / √μ from timelikeSolitonPsi_def lam μ]
        exact ((hkg_cd.differentiable (by simp) s).hasDerivAt.neg).div_const (√μ)
      exact h1.deriv
    have hkg_s : kg s = -(√μ * ψ s) := by
      rw [show ψ s = -kg s / √μ from timelikeSolitonPsi_apply lam μ s]; field_simp [hrt_pos.ne']
    have hd_kg_s : deriv kg s = -(√μ * deriv ψ s) := by rw [hdψ]; field_simp [hrt_pos.ne']
    rw [lorentzCross3_smul_left, ← killingTimelike_eq_cross]
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [r, T_vec, timelikeSolitonCurve_apply, killingTimelike_apply,
        lightConePolar_zero, lightConePolar_one, lightConePolar_two,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two] <;>
      rw [hkg_s, hd_kg_s] <;> ring
  have hdψ_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv ψ) := (contDiff_infty_iff_deriv.mp hψ_cd).2
  have hcos_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ cos (θ s)) := contDiff_cos.comp hθ_cd
  have hsin_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ sin (θ s)) := contDiff_sin.comp hθ_cd
  have hr_cd : ContDiff ℝ (⊤ : ℕ∞) r := by
    rw [contDiff_pi]; intro i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [r, timelikeSolitonCurve_apply, lightConePolar_zero, lightConePolar_one,
        lightConePolar_two]
    · exact hψ_cd
    · exact hψ_cd.mul hcos_cd
    · exact hψ_cd.mul hsin_cd
  have hT_cd : ContDiff ℝ (⊤ : ℕ∞) T_vec := by
    rw [contDiff_pi]; intro i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [T_vec, vec3_zero, vec3_one, vec3_two]
    · exact hdψ_cd
    · exact (hdψ_cd.mul hcos_cd).sub hsin_cd
    · exact (hdψ_cd.mul hsin_cd).add hcos_cd
  have hY_cd : ContDiff ℝ (⊤ : ℕ∞) Y_vec := by
    have h2ψ : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ (2 * ψ s)⁻¹) :=
      (contDiff_const.mul hψ_cd).inv (fun s ↦ by positivity [hψ_pos s])
    have hdψ2 : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ deriv ψ s ^ 2) := hdψ_cd.pow 2
    rw [contDiff_pi]; intro i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [Y_vec, Pi.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two]
    · exact h2ψ.mul (contDiff_const.add hdψ2).neg
    · exact h2ψ.mul
        (((contDiff_const.sub hdψ2).mul hcos_cd).add ((contDiff_const.mul hdψ_cd).mul hsin_cd))
    · exact h2ψ.mul ((((contDiff_const.mul hdψ_cd).neg).mul hcos_cd).add
        ((contDiff_const.sub hdψ2).mul hsin_cd))
  have hSol : IsLightConeSolitonCurve r T_vec Y_vec kg :=
    ⟨hr_cd, hT_cd, hY_cd, hkg_cd, hLC_raw, ⟨√μ • vec3 1 0 0, hAxis⟩⟩
  have hkg_ode : SatisfiesSolitonCurvatureODE kg lam μ := by
    rw [show kg = _ from timelikeSolitonKg_def lam μ]
    have h := satisfiesSolitonCurvatureODE_jacobiSolitonCurvature hsum h12 h23
    rwa [cubicRoot_sum_mul hroots, neg_neg, cubicRoot_prod hroots] at h
  have hper_kg : Function.Periodic kg T₀ := by
    rw [show kg = _ from timelikeSolitonKg_def lam μ]; exact periodic_jacobiSolitonCurvature h12 h23
  have hnc_kg : ¬ ∃ c, ∀ s, kg s = c := by
    rintro ⟨c, hc⟩
    have h0 := hc 0; have h2 := hc (T₀ / 2)
    simp only [kg, timelikeSolitonKg_apply, jacobiSolitonCurvature_zero] at h0
    have hh := jacobiSolitonCurvature_half_period h12 h23
    simp only [kg, timelikeSolitonKg_apply, T₀] at h2; linarith
  obtain ⟨_, hθ_inc, hr_rot, _⟩ := timelike_soliton_progressionAngle hμ
    (solitonPeriod_pos h12 h23) hLift hkg_ode hper_kg hnc_kg (fun _ ↦ rfl)
  exact ⟨hLift, hLC_raw, hSol, hAxis, hθ_inc, hr_rot,
    by simp [θ, timelikeSolitonTheta_apply], hψ0, hdψ0, hbounds⟩

/-! ### 3. Light-like non-closure and space-like reflection / Sturm lemmas -/

/-- Impossibility of a `T₀`-periodic light-like (`μ = 0`) soliton with curvature
`jacobiSolitonCurvature (-√lam) 0 (√lam)`. -/
theorem not_periodic_lightlike_soliton {lam b : ℝ} {r T Y : ℝ → Fin 3 → ℝ}
    (hlam : 0 < lam) (hb : 0 < b)
    (hLC : HasLightConeFrenet r T Y (jacobiSolitonCurvature (-√lam) 0 (√lam)))
    (hr_cd : ContDiff ℝ (⊤ : ℕ∞) r)
    (hCross : ∀ s, lorentzCross3 (r s) (T s) = -r s ∧ lorentzCross3 (Y s) (r s) = -T s)
    (hAxis : ∀ s, deriv (jacobiSolitonCurvature (-√lam) 0 (√lam)) s • r s -
      jacobiSolitonCurvature (-√lam) 0 (√lam) s • T s =
      lorentzCross3 (b⁻¹ • vec3 1 1 0) (r s))
    (hper_r : Function.Periodic r (solitonPeriod (-√lam) 0 (√lam))) : False := by
  set kg : ℝ → ℝ := jacobiSolitonCurvature (-√lam) 0 (√lam)
  set T₀ : ℝ := solitonPeriod (-√lam) 0 (√lam)
  have hrt : 0 < √lam := sqrt_pos.mpr hlam
  have h12 : -√lam < (0 : ℝ) := by linarith
  have h23 : (0 : ℝ) < √lam := hrt
  have hsum : -√lam + (0 : ℝ) + √lam = 0 := by ring
  have hT₀ : 0 < T₀ := solitonPeriod_pos h12 h23
  have hkg_cd : ContDiff ℝ (⊤ : ℕ∞) kg := contDiff_jacobiSolitonCurvature hsum h12 h23
  have hode_all := satisfiesSolitonCurvatureODE_iff.mp (by
    have h := satisfiesSolitonCurvatureODE_jacobiSolitonCurvature hsum h12 h23
    have hsm : -((-√lam) * (0 : ℝ) + (0 : ℝ) * √lam + √lam * (-√lam)) = lam := by
      rw [mul_zero, zero_mul, zero_add, zero_add, mul_neg, neg_neg, mul_self_sqrt hlam.le]
    have hpr : (-√lam) * (0 : ℝ) * √lam = 0 := by ring
    rwa [hsm, hpr] at h)
  obtain ⟨hvr, _, _⟩ := soliton_axis_inner_frame hLC (hkg_cd.of_le (by simp)) hCross hAxis
  have hr01 : ∀ s, r s 0 - r s 1 = -b * kg s := fun s ↦ by
    have h := hvr s
    simp only [lorentzInner3_apply, Pi.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two,
      mul_one, mul_zero, zero_mul, add_zero] at h
    have h2 := congrArg (b * ·) (show b⁻¹ * (r s 0 - r s 1) = -kg s by linarith)
    rw [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul] at h2; linarith
  have hcomp2 : ∀ s, deriv kg s * r s 2 - kg s * T s 2 = kg s := fun s ↦ by
    have hcr : lorentzCross3 (vec3 1 1 0) (r s) = -killingLightlike (r s) := by
      ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [lorentzCross3_zero, lorentzCross3_one, lorentzCross3_two, killingLightlike_apply]
    have h := congrArg (fun x : Fin 3 → ℝ ↦ x 2) (hAxis s)
    rw [lorentzCross3_smul_left, hcr] at h
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, killingLightlike_apply,
      vec3_two] at h
    rw [hr01 s] at h
    have hcancel : b⁻¹ * -(-b * kg s) = kg s := by field_simp [hb.ne']
    linarith
  have hkg_half : kg (T₀ / 2) = 0 := jacobiSolitonCurvature_half_period h12 h23
  have hdkg_half : deriv kg (T₀ / 2) = 0 := deriv_jacobiSolitonCurvature_half_period h12 h23
  have hddkg_half : deriv (deriv kg) (T₀ / 2) = -lam / 2 := by
    have h : deriv (deriv kg) (T₀ / 2) - 3 / 2 * kg (T₀ / 2) ^ 2 + lam / 2 = 0 :=
      hode_all.2.1 (T₀ / 2)
    rw [hkg_half] at h; linarith
  have hr2_half : r (T₀ / 2) 2 = 0 := by
    have hr := hr01 (T₀ / 2); rw [hkg_half] at hr
    have h01 : r (T₀ / 2) 0 = r (T₀ / 2) 1 := by linarith
    have hcone := (mem_rightLightCone_iff.mp (hLC.mem_rightLightCone (T₀ / 2))).2
    rw [lorentzInner3_apply, h01] at hcone; nlinarith
  have hdkg_cd := (contDiff_infty_iff_deriv.mp hkg_cd).2
  have hddkg_cd := (contDiff_infty_iff_deriv.mp hdkg_cd).2
  have hT2_half : T (T₀ / 2) 2 = 1 := by
    have hr2_d : ∀ s, HasDerivAt (fun t ↦ r t 2) (T s 2) s := fun s ↦
      (hasDerivAt_pi.mp (hLC.hasDerivAt_r s)) 2
    have hT2_d : ∀ s, HasDerivAt (fun t ↦ T t 2) (kg s * r s 2 - Y s 2) s := fun s ↦ by
      simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using
        (hasDerivAt_pi.mp (hLC.hasDerivAt_T s)) 2
    have hstep1 : ∀ s, deriv (deriv kg) s * r s 2 - kg s * (kg s * r s 2 - Y s 2) =
        deriv kg s := fun s ↦ by
      have hdL := (((hdkg_cd.differentiable (by simp) s).hasDerivAt).mul (hr2_d s)).sub
        (((hkg_cd.differentiable (by simp) s).hasDerivAt).mul (hT2_d s))
      have hdR : HasDerivAt (fun t ↦ deriv kg t * r t 2 - kg t * T t 2) (deriv kg s) s := by
        rw [show (fun t ↦ deriv kg t * r t 2 - kg t * T t 2) = kg from funext hcomp2]
        exact (hkg_cd.differentiable (by simp) s).hasDerivAt
      linarith [hdL.unique hdR]
    have hY2_d : HasDerivAt (fun t ↦ Y t 2) (-kg (T₀ / 2) * T (T₀ / 2) 2) (T₀ / 2) := by
      simpa only [Pi.smul_apply, smul_eq_mul] using (hasDerivAt_pi.mp (hLC.hasDerivAt_Y (T₀ / 2))) 2
    have hprod_d : HasDerivAt (fun t ↦ kg t * (kg t * r t 2 - Y t 2)) 0 (T₀ / 2) := by
      have h1 := ((hkg_cd.differentiable (by simp) (T₀ / 2)).hasDerivAt.mul
        (hr2_d (T₀ / 2))).sub hY2_d
      convert (hkg_cd.differentiable (by simp) (T₀ / 2)).hasDerivAt.mul h1 using 1
      simp [hkg_half, hdkg_half]
    have hL2 := (((hddkg_cd.differentiable (by simp) (T₀ / 2)).hasDerivAt).mul
      (hr2_d (T₀ / 2))).sub hprod_d
    have hR2 : HasDerivAt (fun t ↦ deriv (deriv kg) t * r t 2 - kg t * (kg t * r t 2 - Y t 2))
        (deriv (deriv kg) (T₀ / 2)) (T₀ / 2) := by
      rw [show (fun t ↦ deriv (deriv kg) t * r t 2 - kg t * (kg t * r t 2 - Y t 2)) =
        deriv kg from funext hstep1]
      exact (hdkg_cd.differentiable (by simp) (T₀ / 2)).hasDerivAt
    have heq := hL2.unique hR2
    rw [hr2_half, mul_zero, zero_add, sub_zero, hddkg_half] at heq
    exact mul_left_cancel₀ (show -lam / 2 ≠ 0 by linarith) (by linarith)
  let N : ℝ → ℝ := fun s ↦ 2 * deriv kg s + lam * r s 2
  let D : ℝ → ℝ := fun s ↦ lam * kg s
  let G : ℝ → ℝ := fun s ↦ N s / D s
  have hN_cd : ContDiff ℝ (⊤ : ℕ∞) N :=
    (contDiff_const.mul hdkg_cd).add (contDiff_const.mul ((contDiff_pi.mp hr_cd) 2))
  have hD_cd : ContDiff ℝ (⊤ : ℕ∞) D := contDiff_const.mul hkg_cd
  have hN_d : ∀ s, HasDerivAt N (2 * deriv (deriv kg) s + lam * T s 2) s := fun s ↦
    (((hdkg_cd.differentiable (by simp) s).hasDerivAt).const_mul 2).add
      (((hasDerivAt_pi.mp (hLC.hasDerivAt_r s)) 2).const_mul lam)
  have hD_d : ∀ s, HasDerivAt D (lam * deriv kg s) s := fun s ↦
    ((hkg_cd.differentiable (by simp) s).hasDerivAt).const_mul lam
  have hN_half : N (T₀ / 2) = 0 := by simp [N, hdkg_half, hr2_half]
  have hD_half : D (T₀ / 2) = 0 := by simp [D, hkg_half]
  have hdN_half : deriv N (T₀ / 2) = 0 := by rw [(hN_d (T₀ / 2)).deriv, hddkg_half, hT2_half]; ring
  have hdD_half : deriv D (T₀ / 2) = 0 := by rw [(hD_d (T₀ / 2)).deriv, hdkg_half, mul_zero]
  have hddD_half : deriv (deriv D) (T₀ / 2) = -(lam ^ 2 / 2) := by
    have h1 : HasDerivAt (deriv D) (lam * deriv (deriv kg) (T₀ / 2)) (T₀ / 2) := by
      rw [show deriv D = fun t ↦ lam * deriv kg t from funext fun t ↦ (hD_d t).deriv]
      exact ((hdkg_cd.differentiable (by simp) (T₀ / 2)).hasDerivAt).const_mul lam
    rw [h1.deriv, hddkg_half]; ring
  have hddD_ne : deriv (deriv D) (T₀ / 2) ≠ 0 := by rw [hddD_half]; nlinarith
  have hdN_cd := (contDiff_infty_iff_deriv.mp hN_cd).2
  have hdD_cd := (contDiff_infty_iff_deriv.mp hD_cd).2
  set L₀ : ℝ := deriv (deriv N) (T₀ / 2) / deriv (deriv D) (T₀ / 2)
  have hddD_ev : ∀ᶠ s in 𝓝[≠] (T₀ / 2), deriv (deriv D) s ≠ 0 :=
    (((contDiff_infty_iff_deriv.mp hdD_cd).2.continuous).continuousAt.eventually_ne
      hddD_ne).filter_mono nhdsWithin_le_nhds
  have hdD_ev : ∀ᶠ s in 𝓝[≠] (T₀ / 2), deriv D s ≠ 0 := by
    have hne_sl :=
      ((hdD_cd.differentiable (by simp) (T₀ / 2)).hasDerivAt.tendsto_slope_zero).eventually_ne
        hddD_ne
    have h0 : Tendsto (fun s : ℝ ↦ s - T₀ / 2) (𝓝 (T₀ / 2)) (𝓝 (0 : ℝ)) := by
      simpa [sub_self] using ((continuous_sub_right (T₀ / 2)).continuousAt (x := T₀ / 2)).tendsto
    have hmap : Tendsto (fun s : ℝ ↦ s - T₀ / 2) (𝓝[≠] (T₀ / 2)) (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (h0.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with s hs; exact sub_ne_zero.mpr hs)
    filter_upwards [hmap.eventually hne_sl] with s hs
    simp only [add_sub_cancel, hdD_half, sub_zero, smul_eq_mul] at hs
    exact right_ne_zero_of_mul hs
  have htend_d : Tendsto (fun s ↦ deriv N s / deriv D s) (𝓝[≠] (T₀ / 2)) (𝓝 L₀) :=
    deriv.lhopital_zero_nhdsNE
      (Filter.Eventually.of_forall fun s ↦ hdN_cd.differentiable (by simp) s) hddD_ev
      (hdN_cd.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans
        (by rw [hdN_half]))
      (hdD_cd.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans
        (by rw [hdD_half]))
      ((((contDiff_infty_iff_deriv.mp hdN_cd).2.continuous.continuousAt).div
        ((contDiff_infty_iff_deriv.mp hdD_cd).2.continuous.continuousAt) hddD_ne).tendsto.mono_left
        nhdsWithin_le_nhds)
  have htend_G : Tendsto G (𝓝[≠] (T₀ / 2)) (𝓝 L₀) :=
    deriv.lhopital_zero_nhdsNE
      (Filter.Eventually.of_forall fun s ↦ hN_cd.differentiable (by simp) s) hdD_ev
      (hN_cd.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans
        (by rw [hN_half]))
      (hD_cd.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans
        (by rw [hD_half]))
      htend_d
  have hG_deriv : ∀ s, kg s ≠ 0 → HasDerivAt G (kg s / lam) s := fun s hkg_ne ↦ by
    have h := (hN_d s).div (hD_d s) (mul_ne_zero hlam.ne' hkg_ne)
    convert h using 1
    have h1 := hode_all.2.1 s; have h2 := hode_all.2.2 s; have h3 := hcomp2 s
    simp only [N, D]; field_simp [hlam.ne', hkg_ne]
    linear_combination -2 * kg s * h1 + 2 * h2 + lam * h3
  have hkg_neg_L : ∀ s ∈ Ico 0 (T₀ / 2), kg s < 0 := fun s hs ↦ by
    rw [← hkg_half]
    exact strictMonoOn_jacobiSolitonCurvature h12 h23 ⟨hs.1, hs.2.le⟩ ⟨by linarith, le_rfl⟩ hs.2
  have hkg_neg_R : ∀ s ∈ Ioc (T₀ / 2) T₀, kg s < 0 := fun s hs ↦ by
    rw [← hkg_half]
    exact strictAntiOn_jacobiSolitonCurvature h12 h23 ⟨le_rfl, by linarith⟩ ⟨hs.1.le, hs.2⟩ hs.1
  have hint_cont : Continuous (fun t ↦ kg t / lam) := hkg_cd.continuous.div_const lam
  have hlim_L : L₀ - G 0 = ∫ t in (0 : ℝ)..(T₀ / 2), kg t / lam := by
    refine tendsto_nhds_unique
      (((htend_G.mono_left (nhdsWithin_mono _ fun _ h ↦ ne_of_lt h)).sub_const (G 0)).congr' ?_)
      ((intervalIntegral.continuous_primitive
        (fun a b ↦ hint_cont.intervalIntegrable a b) 0).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio (T₀ / 2))))
    filter_upwards [Ioo_mem_nhdsLT (half_pos hT₀)] with s hs
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
      rw [uIcc_of_le hs.1.le] at ht
      exact hG_deriv t (hkg_neg_L t ⟨ht.1, lt_of_le_of_lt ht.2 hs.2⟩).ne)
      (hint_cont.intervalIntegrable 0 s)).symm
  have hlim_R : G T₀ - L₀ = ∫ t in (T₀ / 2)..T₀, kg t / lam := by
    have h2 : Tendsto (fun s ↦ ∫ t in s..T₀, kg t / lam) (𝓝[>] (T₀ / 2))
        (𝓝 (∫ t in (T₀ / 2)..T₀, kg t / lam)) := by
      have hc := ((intervalIntegral.continuous_primitive
        (fun a b ↦ hint_cont.intervalIntegrable (μ := volume) a b) T₀).continuousAt
        (x := T₀ / 2)).tendsto.neg
      rw [intervalIntegral.integral_symm T₀ (T₀ / 2)]
      simpa only [intervalIntegral.integral_symm T₀] using hc.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique ((tendsto_const_nhds.sub
      (htend_G.mono_left (nhdsWithin_mono _ fun _ h ↦ ne_of_gt h))).congr' ?_) h2
    filter_upwards [Ioo_mem_nhdsGT (show T₀ / 2 < T₀ by linarith)] with s hs
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
      rw [uIcc_of_le hs.2.le] at ht
      exact hG_deriv t (hkg_neg_R t ⟨lt_of_lt_of_le hs.1 ht.1, ht.2⟩).ne)
      (hint_cont.intervalIntegrable s T₀)).symm
  have hper_kg := periodic_jacobiSolitonCurvature h12 h23
  have hGT0 : G T₀ = G 0 := by
    have hdkg_T0 : deriv kg T₀ = deriv kg 0 := by
      have h1 := ((hkg_cd.differentiable (by simp) (0 + T₀)).hasDerivAt).comp_add_const 0 T₀
      rw [show (fun t ↦ kg (t + T₀)) = kg from funext hper_kg, zero_add] at h1
      exact h1.deriv.symm
    have hr_T0 : r T₀ = r 0 := by simpa only [zero_add] using hper_r 0
    have hkg_T0 : kg T₀ = kg 0 := by have h := hper_kg 0; rwa [zero_add] at h
    simp only [G, N, D, hdkg_T0, hr_T0, hkg_T0]
  have hint_zero : ∫ t in (0 : ℝ)..T₀, kg t / lam = 0 := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_cont.intervalIntegrable (μ := volume) 0 (T₀ / 2))
      (hint_cont.intervalIntegrable (μ := volume) (T₀ / 2) T₀)
    linarith
  have hint_pos : 0 < ∫ t in (0 : ℝ)..T₀, -(kg t / lam) := by
    refine intervalIntegral.integral_pos hT₀ hint_cont.neg.continuousOn (fun t _ ↦
      neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
        (jacobiSolitonCurvature_mem_Icc (x₃ := √lam) h12 t).2 hlam.le))
      ⟨0, ⟨le_rfl, hT₀.le⟩, ?_⟩
    rw [show kg 0 = -√lam from jacobiSolitonCurvature_zero (-√lam) 0 (√lam)]
    exact neg_pos.mpr (div_neg_of_neg_of_pos (by linarith) hlam)
  rw [intervalIntegral.integral_neg, hint_zero, neg_zero] at hint_pos
  exact lt_irrefl 0 hint_pos

/-- Reflected light-cone Frenet frame for even curvature `kg (-s) = kg s`. -/
theorem spacelike_refl_frenet {r T Y : ℝ → Fin 3 → ℝ} {kg : ℝ → ℝ}
    (hLC : HasLightConeFrenet r T Y kg) (hkg_neg : ∀ s, kg (-s) = kg s) :
    HasLightConeFrenet
      (fun s ↦ vec3 (r (-s) 0) (-r (-s) 1) (r (-s) 2))
      (fun s ↦ vec3 (-T (-s) 0) (T (-s) 1) (-T (-s) 2))
      (fun s ↦ vec3 (Y (-s) 0) (-Y (-s) 1) (Y (-s) 2)) kg := by
  refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_,
    fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · rw [mem_rightLightCone_iff]; have h := mem_rightLightCone_iff.mp (hLC.mem_rightLightCone (-s))
    refine ⟨by simpa using h.1, ?_⟩
    have h2 := h.2; rw [lorentzInner3_apply] at h2 ⊢; simp; linarith
  · have h := hLC.inner_T_self (-s); rw [lorentzInner3_apply] at h ⊢; simp; linarith
  · have h := hLC.inner_Y_self (-s); rw [lorentzInner3_apply] at h ⊢; simp; linarith
  · have h := hLC.inner_r_T (-s); rw [lorentzInner3_apply] at h ⊢; simp; linarith
  · have h := hLC.inner_T_Y (-s); rw [lorentzInner3_apply] at h ⊢; simp; linarith
  · have h := hLC.inner_r_Y (-s); rw [lorentzInner3_apply] at h ⊢; simp; linarith
  · rw [hasDerivAt_pi]; intro i
    rcases fin3_cases i with rfl | rfl | rfl <;> simp only [vec3_zero, vec3_one, vec3_two]
    · exact ((hasDerivAt_pi.mp (hLC.hasDerivAt_r (-s))) 0).comp s (hasDerivAt_neg s)
        |>.congr_deriv (by ring)
    · exact (((hasDerivAt_pi.mp (hLC.hasDerivAt_r (-s))) 1).comp s (hasDerivAt_neg s)).neg
        |>.congr_deriv (by ring)
    · exact ((hasDerivAt_pi.mp (hLC.hasDerivAt_r (-s))) 2).comp s (hasDerivAt_neg s)
        |>.congr_deriv (by ring)
  · rw [hasDerivAt_pi]; intro i; have hkgn := hkg_neg s
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two]
    · exact (((hasDerivAt_pi.mp (hLC.hasDerivAt_T (-s))) 0).comp s (hasDerivAt_neg s)).neg
        |>.congr_deriv (by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; rw [hkgn]; ring)
    · exact ((hasDerivAt_pi.mp (hLC.hasDerivAt_T (-s))) 1).comp s (hasDerivAt_neg s)
        |>.congr_deriv (by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; rw [hkgn]; ring)
    · exact (((hasDerivAt_pi.mp (hLC.hasDerivAt_T (-s))) 2).comp s (hasDerivAt_neg s)).neg
        |>.congr_deriv (by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; rw [hkgn]; ring)
  · rw [hasDerivAt_pi]; intro i; have hkgn := hkg_neg s
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [Pi.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two]
    · exact ((hasDerivAt_pi.mp (hLC.hasDerivAt_Y (-s))) 0).comp s (hasDerivAt_neg s)
        |>.congr_deriv (by simp only [Pi.smul_apply, smul_eq_mul]; rw [hkgn]; ring)
    · exact (((hasDerivAt_pi.mp (hLC.hasDerivAt_Y (-s))) 1).comp s (hasDerivAt_neg s)).neg
        |>.congr_deriv (by simp only [Pi.smul_apply, smul_eq_mul]; rw [hkgn]; ring)
    · exact ((hasDerivAt_pi.mp (hLC.hasDerivAt_Y (-s))) 2).comp s (hasDerivAt_neg s)
        |>.congr_deriv (by simp only [Pi.smul_apply, smul_eq_mul]; rw [hkgn]; ring)

/-- Sturm comparison absurdity for a `C¹` function `f` solving `f'' = (kg / 2) f` on `[0, T₀/2]`
with `f 0 > 0`, `f' 0 = 0`, `f (T₀/2) = 0`, and `f > 0` on `[0, s₁]`. -/
theorem spacelike_sturm_absurd {x₁ x₂ x₃ s₁ : ℝ} (hsum : x₁ + x₂ + x₃ = 0)
    (h12 : x₁ < x₂) (h23 : x₂ < x₃) (hx2_pos : 0 < x₂)
    (hs₁_mem : s₁ ∈ Icc 0 (solitonPeriod x₁ x₂ x₃ / 2))
    (hs₁_eq : jacobiSolitonCurvature x₁ x₂ x₃ s₁ = 0)
    {f f' : ℝ → ℝ}
    (hf_d : ∀ s ∈ Icc 0 (solitonPeriod x₁ x₂ x₃ / 2), HasDerivAt f (f' s) s)
    (hf'_d : ∀ s ∈ Icc 0 (solitonPeriod x₁ x₂ x₃ / 2),
      HasDerivAt f' (jacobiSolitonCurvature x₁ x₂ x₃ s / 2 * f s) s)
    (hf0_pos : 0 < f 0) (hf'0 : f' 0 = 0) (hf_half : f (solitonPeriod x₁ x₂ x₃ / 2) = 0)
    (hf_pos_L : ∀ s ∈ Icc 0 s₁, 0 < f s) : False := by
  set T₀ := solitonPeriod x₁ x₂ x₃
  set kg := jacobiSolitonCurvature x₁ x₂ x₃
  have hT2 : 0 < T₀ / 2 := half_pos (solitonPeriod_pos h12 h23)
  set k := √((x₂ - x₁) / (x₃ - x₁)); set α := √(x₃ - x₁) / 2
  have hk_sq : k ^ 2 = (x₂ - x₁) / (x₃ - x₁) := sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hk_sq_lt : k ^ 2 < 1 := by rw [hk_sq]; exact (div_lt_one (by linarith)).mpr (by linarith)
  have hα_pos : 0 < α := half_pos (sqrt_pos.mpr (by linarith))
  have hα_sq : α ^ 2 = (x₃ - x₁) / 4 := by
    simp only [α, div_pow, sq_sqrt (show (0 : ℝ) ≤ x₃ - x₁ by linarith)]; ring
  have hαT2 : α * (T₀ / 2) = legendreK k := by
    simp only [α, T₀, solitonPeriod_apply, k]
    field_simp [(sqrt_pos.mpr (show 0 < x₃ - x₁ by linarith)).ne']; ring
  let y := fun s ↦ jacobiCn k (α * s)
  let y' := fun s ↦ -α * (jacobiSn k (α * s) * jacobiDn k (α * s))
  have hy_d : ∀ s, HasDerivAt y (y' s) s := fun s ↦ by
    have hl : HasDerivAt (fun t ↦ α * t) α s := by simpa using (hasDerivAt_id s).const_mul α
    exact ((hasDerivAt_jacobiCn hk_sq_lt (α * s)).comp s hl).congr_deriv
      (by simp only [y']; ring)
  have hy'_d : ∀ s, HasDerivAt y' ((kg s / 2 + x₂ / 4) * y s) s := fun s ↦ by
    have hl : HasDerivAt (fun t ↦ α * t) α s := by simpa using (hasDerivAt_id s).const_mul α
    have h1 := (((hasDerivAt_jacobiSn hk_sq_lt (α * s)).comp s hl).mul
      ((hasDerivAt_jacobiDn hk_sq_lt (α * s)).comp s hl)).const_mul (-α)
    have hdn2 := jacobiDn_sq hk_sq_lt.le (α * s)
    have hkg_eq : kg s = x₁ + (x₂ - x₁) * jacobiSn k (α * s) ^ 2 := jacobiSolitonCurvature_apply ..
    have hx3 : x₃ = -(x₁ + x₂) := by linarith
    have hcoeff : kg s / 2 + x₂ / 4 =
      -α ^ 2 * (jacobiDn k (α * s) ^ 2 - k ^ 2 * jacobiSn k (α * s) ^ 2) := by
      rw [hkg_eq, hdn2, hα_sq, hk_sq]; field_simp [show x₃ - x₁ ≠ 0 by linarith]
      rw [hx3]; ring
    rw [hcoeff]
    exact h1.congr_deriv (by
      simp only [Function.comp_def, y]; ring)
  have ham_mono : StrictMono (jacobiAm k) := strictMono_of_deriv_pos fun t ↦ by
    rw [(hasDerivAt_jacobiAm hk_sq_lt t).deriv]; exact jacobiDn_pos hk_sq_lt t
  have hy_nn : ∀ s ∈ Icc 0 (T₀ / 2), 0 ≤ y s := fun s hs ↦ by
    simp only [y, jacobiCn_def]
    exact cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos,
      (jacobiAm_zero k ▸ ham_mono.monotone (mul_nonneg hα_pos.le hs.1) : 0 ≤ jacobiAm k (α * s))],
      by rw [← jacobiAm_legendreK hk_sq_lt, ← hαT2]
         exact ham_mono.monotone (mul_le_mul_of_nonneg_left hs.2 hα_pos.le)⟩
  by_cases hnn : ∀ s ∈ Icc 0 (T₀ / 2), 0 ≤ f s
  · let W := fun s ↦ f' s * y s - f s * y' s
    have hW_d : ∀ s ∈ Icc 0 (T₀ / 2), HasDerivAt W (-(x₂ / 4) * f s * y s) s := fun s hs ↦ by
      convert ((hf'_d s hs).mul (hy_d s)).sub ((hf_d s hs).mul (hy'_d s)) using 1; ring
    have hW0 : W 0 = 0 := by simp [W, hf'0, y', jacobiSn_zero]
    have hW_h : W (T₀ / 2) = 0 := by
      simp [W, hf_half, y, hαT2, jacobiCn_def, jacobiAm_legendreK hk_sq_lt, cos_pi_div_two]
    have hW_anti : AntitoneOn W (Icc 0 (T₀ / 2)) :=
      antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun s hs ↦ (hW_d s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (hW_d s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs; rw [(hW_d s (Ioo_subset_Icc_self hs)).deriv]
          have hfy : 0 ≤ f s * y s :=
            mul_nonneg (hnn s (Ioo_subset_Icc_self hs)) (hy_nn s (Ioo_subset_Icc_self hs))
          nlinarith)
    have hW'0 : HasDerivAt W (-(x₂ / 4) * f 0 * 1) 0 := by
      simpa [y, jacobiCn_zero] using hW_d 0 ⟨le_rfl, hT2.le⟩
    rcases ((tendsto_order.mp hW'0.tendsto_slope_zero_right).2 0 (by nlinarith) |>.and
      (Ioo_mem_nhdsGT hT2)).exists with ⟨t, ht_sl, ht_ioo⟩
    simp only [zero_add, hW0, sub_zero, smul_eq_mul] at ht_sl
    have hWt : W t < 0 := by
      by_contra hge; push Not at hge
      nlinarith [mul_nonneg (inv_pos.mpr ht_ioo.1).le hge]
    linarith [hW_anti ⟨ht_ioo.1.le, ht_ioo.2.le⟩ ⟨hT2.le, le_rfl⟩ ht_ioo.2.le]
  · push Not at hnn; rcases hnn with ⟨s₀, hs₀_mem, hs₀_neg⟩
    have hs₀_in : s₀ ∈ Icc s₁ (T₀ / 2) := ⟨by
      by_contra hlt; push Not at hlt; linarith [hf_pos_L s₀ ⟨hs₀_mem.1, hlt.le⟩], hs₀_mem.2⟩
    obtain ⟨m, hm_mem, hm_min⟩ := isCompact_Icc.exists_isMinOn ⟨s₀, hs₀_in⟩
      (fun s hs ↦ (hf_d s ⟨le_trans hs₁_mem.1 hs.1, hs.2⟩).continuousAt.continuousWithinAt)
    have hfm_neg : f m < 0 := lt_of_le_of_lt (hm_min hs₀_in) hs₀_neg
    have hm_ioo : m ∈ Ioo s₁ (T₀ / 2) :=
      ⟨lt_of_le_of_ne hm_mem.1 (fun h ↦ by linarith [h ▸ hf_pos_L s₁ ⟨hs₁_mem.1, le_rfl⟩]),
       lt_of_le_of_ne hm_mem.2 (fun h ↦ by linarith [h ▸ hf_half])⟩
    have hm_half : m ∈ Icc 0 (T₀ / 2) := ⟨le_trans hs₁_mem.1 hm_mem.1, hm_mem.2⟩
    have hloc_min : IsLocalMin f m := hm_min.isLocalMin (Icc_mem_nhds hm_ioo.1 hm_ioo.2)
    have hf'm : f' m = 0 := by rw [← (hf_d m hm_half).deriv]; exact hloc_min.deriv_eq_zero
    have hkg_m : 0 < kg m := by
      rw [← hs₁_eq]; exact strictMonoOn_jacobiSolitonCurvature h12 h23 hs₁_mem hm_half hm_ioo.1
    exact not_hasDerivAt_pos_of_isLocalMax (sub_pos.mpr hm_ioo.2)
      (show 0 < -(kg m / 2 * f m) by nlinarith) (by simp [hf'm])
      (fun t ht ↦ (hf_d t ⟨by linarith [ht.1, hm_half.1], by linarith [ht.2]⟩).neg)
      (hf'_d m hm_half).neg hloc_min.neg

end Papers.arxiv_2502_06035
