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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Solitons Rotating Around a Light-Like Axis on the Minkowski Light-Cone

This module formalizes Section 4.2 ("Solitons rotating around a light-like axis") of the source
paper through Proposition 4.11 and Remarks 4.12–4.13, under standard Lean axioms. (Proposition 4.14
and Corollary 4.15 are formalized in `Papers.arxiv_2502_06035.LightlikeSolitonBounds`.)

## Main declarations

* Proposition 4.11: `lightlike_soliton_mu_zero_and_profile`,
  `lightlike_soliton_axis_pos_of_periodic`, `lightlike_profile_deriv_one`,
  `lightlike_profile_deriv_two`.
* `μ = 0` period and Remark 4.12: `solitonPeriod_mu_zero_eq`,
  `lightlike_zero_kg_point`, `lightlike_zero_kg_eq_point`.
* Explicit global `C^∞` `μ = 0` soliton and Remark 4.13: `lightlikeCurvature`, `lightlikeIntegral`,
  `lightlikePsi`, `lightlikeCurve`, `lightlikeTheta`, `isLightConeSolitonCurve_lightlikeCurve`,
  `lightlikeCurve_add_period`, `lightlikePsi_eq_legendrePi`.

## Source correspondence

* `cfc250204.tex` (`arXiv:2502.06035v1`): Section 4.2,
  Proposition 4.11, and Remarks 4.12–4.13.
-/

public section

namespace Papers.arxiv_2502_06035

open Filter Matrix MeasureTheory Real Set TauCeti.Real
open scoped Interval Topology

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

private lemma lorentzInner3_smul_lightlikeAxis (c : ℝ) :
    lorentzInner3 (c • vec3 1 1 0) (c • vec3 1 1 0) = 0 := by
  rw [lorentzInner3_smul_left, lorentzInner3_smul_right, lorentzInner3_apply]
  simp only [vec3_zero, vec3_one, vec3_two]; ring

private lemma cos_eq_one_of_mul_zero {c p : ℝ} (hp : 0 < p) (h : (1 - c) * p = 0) : c = 1 :=
  (mul_eq_zero.mp h).elim (fun h1 ↦ by linarith) (fun h2 ↦ absurd h2 hp.ne')

/-! ### 1. Proposition 4.11 and differentiated polar profile identities -/

/-- Equivalence between the light-like axis soliton equation with parameter `b ≠ 0` and the
ambient Killing field `killingLightlike`:
`(k_g)_s r - k_g T = (b⁻¹ • (1, 1, 0)) ×_L r ↔ (-b) • ((k_g)_s r - k_g T) = killingLightlike r`. -/
theorem lightlike_axis_iff_killingLightlike {r T : ℝ → Fin 3 → ℝ} {kg : ℝ → ℝ} {b : ℝ}
    (hb : b ≠ 0) (s : ℝ) :
    deriv kg s • r s - kg s • T s = lorentzCross3 (b⁻¹ • vec3 1 1 0) (r s) ↔
      (-b) • (deriv kg s • r s - kg s • T s) = killingLightlike (r s) := by
  have hkill : killingLightlike (r s) = -lorentzCross3 (vec3 1 1 0) (r s) := by
    rw [killingLightlike_eq_cross, show vec3 (-1) (-1) 0 = -vec3 1 1 0 by
      ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp, lorentzCross3_neg_left]
  rw [hkill, lorentzCross3_smul_left]
  constructor
  · intro h; rw [h, smul_smul, neg_mul, mul_inv_cancel₀ hb, neg_one_smul]
  · intro h
    have h' := congrArg (fun v ↦ (-b)⁻¹ • v) h
    rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hb), one_smul, smul_neg, inv_neg,
      neg_smul, neg_neg] at h'
    exact h'

/-- Proposition 4.11: if a soliton on `LC*` with polar lift `(ψ, θ)` and `C³`
curvature `k_g` rotates around the light-like axis `(1, 1, 0)` with parameter `b > 0`, then
`k_g` solves the stationary KdV soliton ODE with `μ = 0` and `(1 - cos θ) ψ = -b k_g`. -/
theorem lightlike_soliton_mu_zero_and_profile {r T Y : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ} {b : ℝ}
    (hb : 0 < b) (hLift : HasPolarLift r ψ θ) (hLC : HasLightConeFrenet r T Y kg)
    (hCD : ContDiff ℝ 3 kg)
    (hAxis : ∀ s, deriv kg s • r s - kg s • T s = lorentzCross3 (b⁻¹ • vec3 1 1 0) (r s)) :
    (∃ lam : ℝ, SatisfiesSolitonCurvatureODE kg lam 0) ∧
      ∀ s, (1 - cos (θ s)) * ψ s = -b * kg s := by
  obtain ⟨_, hpol, _, _, lam, hODE⟩ := hLift.soliton_axis_conservation hLC hCD hAxis
  rw [lorentzInner3_smul_lightlikeAxis, neg_zero] at hODE
  refine ⟨⟨lam, hODE⟩, fun s ↦ ?_⟩
  have hs := hpol s
  simp only [Pi.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two, mul_one, mul_zero,
    zero_mul, add_zero] at hs
  rw [← congrArg (-b * ·) hs]
  field_simp [hb.ne']; ring

/-- Sign determination for a light-like axis `c • (1, 1, 0)` (`c ≠ 0`): if `k_g` takes a strictly
negative value somewhere, then `c > 0`, `μ = 0`, and `(1 - cos θ) ψ = -(c⁻¹) k_g`. -/
theorem lightlike_soliton_axis_pos_of_neg_kg {r T Y : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hLift : HasPolarLift r ψ θ) (hLC : HasLightConeFrenet r T Y kg)
    (hCD : ContDiff ℝ 3 kg)
    (hAxis : ∀ s, deriv kg s • r s - kg s • T s = lorentzCross3 (c • vec3 1 1 0) (r s))
    (hneg : ∃ s₀, kg s₀ < 0) :
    0 < c ∧ (∃ lam : ℝ, SatisfiesSolitonCurvatureODE kg lam 0) ∧
      ∀ s, (1 - cos (θ s)) * ψ s = -(c⁻¹) * kg s := by
  obtain ⟨_, hpol, _, _, lam, hODE⟩ := hLift.soliton_axis_conservation hLC hCD hAxis
  rw [lorentzInner3_smul_lightlikeAxis, neg_zero] at hODE
  have hrel : ∀ s, -c * ((1 - cos (θ s)) * ψ s) = kg s := fun s ↦ by
    have hs := hpol s
    simp only [Pi.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two, mul_one, mul_zero,
      zero_mul, add_zero] at hs
    linarith
  rcases hneg with ⟨s₀, hs₀⟩
  have hnonneg : 0 ≤ (1 - cos (θ s₀)) * ψ s₀ :=
    mul_nonneg (by linarith [cos_le_one (θ s₀)]) (hLift.ψ_pos s₀).le
  have hc_pos : 0 < c := by
    by_contra hle; push Not at hle
    have h0 : 0 ≤ -c * ((1 - cos (θ s₀)) * ψ s₀) := mul_nonneg (by linarith) hnonneg
    linarith [hrel s₀]
  refine ⟨hc_pos, ⟨lam, hODE⟩, fun s ↦ ?_⟩
  rw [← congrArg (-(c⁻¹) * ·) (hrel s)]; field_simp [hc]

/-- Sign determination for a non-constant periodic soliton around the light-like axis
`c • (1, 1, 0)` (`c ≠ 0`): automatically `c > 0`, `μ = 0`, and `(1 - cos θ) ψ = -(c⁻¹) k_g`. -/
theorem lightlike_soliton_axis_pos_of_periodic {r T Y : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ} {c P : ℝ}
    (hc : c ≠ 0) (hP : 0 < P) (hLift : HasPolarLift r ψ θ) (hLC : HasLightConeFrenet r T Y kg)
    (hCD : ContDiff ℝ 3 kg) (hper : Function.Periodic kg P) (hnc : ¬ ∃ a, ∀ s, kg s = a)
    (hAxis : ∀ s, deriv kg s • r s - kg s • T s = lorentzCross3 (c • vec3 1 1 0) (r s)) :
    0 < c ∧ (∃ lam : ℝ, 0 < lam ∧ SatisfiesSolitonCurvatureODE kg lam 0) ∧
      ∀ s, (1 - cos (θ s)) * ψ s = -(c⁻¹) * kg s := by
  obtain ⟨_, _, _, _, lam, hODE⟩ := hLift.soliton_axis_conservation hLC hCD hAxis
  rw [lorentzInner3_smul_lightlikeAxis, neg_zero] at hODE
  obtain ⟨hroots, s₀, hs₀⟩ := exists_translate_jacobiSolitonCurvature_of_periodic hODE hP hper hnc
  have hlam : 0 < lam := (hasThreeRealCubicRoots_iff_disc.mp hroots).1
  have hkg_neg : kg s₀ < 0 := by
    rw [hs₀ s₀, sub_self, jacobiSolitonCurvature_zero]; exact cubicRoot1_neg hroots
  obtain ⟨hc_pos, _, hprof⟩ :=
    lightlike_soliton_axis_pos_of_neg_kg hc hLift hLC hCD hAxis ⟨s₀, hkg_neg⟩
  exact ⟨hc_pos, ⟨lam, hlam, hODE⟩, hprof⟩

/-- First differentiated polar profile identity (Section 4.2):
`sin θ + (1 - cos θ) ψ_s = -b (k_g)_s`. -/
theorem lightlike_profile_deriv_one {r : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ} {b : ℝ}
    (hLift : HasPolarLift r ψ θ) (hkg : Differentiable ℝ kg)
    (hprof : ∀ s, (1 - cos (θ s)) * ψ s = -b * kg s) (s : ℝ) :
    sin (θ s) + (1 - cos (θ s)) * deriv ψ s = -b * deriv kg s := by
  have hψd := (hLift.contDiff_ψ.differentiable (by simp) s).hasDerivAt
  have hcosd : HasDerivAt (fun t ↦ 1 - cos (θ t)) (sin (θ s) * (ψ s)⁻¹) s := by
    simpa [Function.comp_def] using
      ((hasDerivAt_cos (θ s)).comp s (hLift.hasDerivAt_θ s)).const_sub 1
  have hR : HasDerivAt (fun t ↦ (1 - cos (θ t)) * ψ t) (-b * deriv kg s) s := by
    convert (hkg s).hasDerivAt.const_mul (-b) using 1
    ext t; exact hprof t
  rw [← (hcosd.mul hψd).unique hR]
  field_simp [(hLift.ψ_pos s).ne']

/-- Second differentiated polar profile identity (Section 4.2):
`cos θ / ψ + (ψ_s / ψ) sin θ + (1 - cos θ) ψ_{ss} = -b (k_g)_{ss}`. -/
theorem lightlike_profile_deriv_two {r : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ} {b : ℝ}
    (hLift : HasPolarLift r ψ θ) (hkg : ContDiff ℝ 2 kg)
    (hprof : ∀ s, (1 - cos (θ s)) * ψ s = -b * kg s) (s : ℝ) :
    cos (θ s) / ψ s + deriv ψ s / ψ s * sin (θ s) + (1 - cos (θ s)) * deriv (deriv ψ) s =
      -b * deriv (deriv kg) s := by
  have hkg1 : Differentiable ℝ kg := hkg.differentiable (by norm_num)
  have hkg2 : Differentiable ℝ (deriv kg) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hkg).2.2.differentiable (by norm_num)
  have hψdd :=
    ((contDiff_infty_iff_deriv.mp hLift.contDiff_ψ).2.differentiable (by simp) s).hasDerivAt
  have hθd := hLift.hasDerivAt_θ s
  have hsind := (hasDerivAt_sin (θ s)).comp s hθd
  have hcosd : HasDerivAt (fun t ↦ 1 - cos (θ t)) (sin (θ s) * (ψ s)⁻¹) s := by
    simpa [Function.comp_def] using ((hasDerivAt_cos (θ s)).comp s hθd).const_sub 1
  have hR : HasDerivAt (fun t ↦ sin (θ t) + (1 - cos (θ t)) * deriv ψ t)
      (-b * deriv (deriv kg) s) s := by
    convert (hkg2 s).hasDerivAt.const_mul (-b) using 1
    ext t; exact lightlike_profile_deriv_one hLift hkg1 hprof t
  rw [← (hsind.add (hcosd.mul hψdd)).unique hR]; ring

/-! ### 2. `μ = 0` period formula and Remark 4.12 -/

/-- When `μ = 0`, the three-real-root condition `HasThreeRealCubicRoots lam 0` reduces to
`0 < lam`. -/
theorem hasThreeRealCubicRoots_mu_zero_iff {lam : ℝ} :
    HasThreeRealCubicRoots lam 0 ↔ 0 < lam := by
  rw [hasThreeRealCubicRoots_iff_disc]
  exact ⟨And.left, fun h ↦ ⟨h, by nlinarith [pow_pos h 3]⟩⟩

/-- Period formula in the `μ = 0` case (`λ > 0`):
`T = (4 / √(2 √λ)) K(√(1 / 2)) = 2 ∫_{-√λ}^{0} (x³ - λ x)^{-1/2} dx`. -/
theorem solitonPeriod_mu_zero_eq {lam : ℝ} (hlam : 0 < lam) :
    solitonPeriod (-√lam) 0 (√lam) = 4 / √(2 * √lam) * legendreK (√(1 / 2)) ∧
      solitonPeriod (-√lam) 0 (√lam) = 2 * ∫ x in (-√lam)..0, 1 / √(x ^ 3 - lam * x) := by
  have hrt : 0 < √lam := sqrt_pos.mpr hlam
  refine ⟨?_, ?_⟩
  · rw [solitonPeriod_apply, show √lam - -√lam = 2 * √lam by ring,
      show (0 - -√lam) / (2 * √lam) = 1 / 2 by field_simp [hrt.ne']; ring]
  · have hint := solitonPeriod_eq_integral (x₁ := -√lam) (x₂ := 0) (x₃ := √lam)
      (by ring) (by linarith) hrt
    rw [show -((-√lam) * 0 + 0 * √lam + √lam * (-√lam)) = lam by nlinarith [sq_sqrt hlam.le],
      show (-√lam) * 0 * √lam = 0 by ring] at hint
    simpa [sub_zero] using hint

/-- Remark 4.12: along a light-like soliton with `(1 - cos θ) ψ = -b k_g`
(`b > 0`, `λ > 0`, `μ = 0`), every point `s` where `k_g(s) = 0` satisfies `cos θ(s) = 1`
(so `θ(s) = 2 k π`), `sin θ(s) = 0`, `(k_g)_s(s) = 0`, `(k_g)_{ss}(s) = -λ / 2`,
`ψ(s) = 2 / (b λ)`, and `r(s) = lightConePolar (2 / (b λ)) 0`. -/
theorem lightlike_zero_kg_point {r : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ} {b lam s : ℝ}
    (hb : 0 < b) (hlam : 0 < lam) (hLift : HasPolarLift r ψ θ)
    (hODE : SatisfiesSolitonCurvatureODE kg lam 0)
    (hprof : ∀ t, (1 - cos (θ t)) * ψ t = -b * kg t) (hzero : kg s = 0) :
    cos (θ s) = 1 ∧ (∃ k : ℤ, θ s = 2 * k * π) ∧ sin (θ s) = 0 ∧
      deriv kg s = 0 ∧ deriv (deriv kg) s = -(lam / 2) ∧
      ψ s = 2 / (b * lam) ∧ r s = lightConePolar (2 / (b * lam)) 0 := by
  rcases satisfiesSolitonCurvatureODE_iff.mp hODE with ⟨hCD, hEq2, hEq1⟩
  have hψpos : 0 < ψ s := hLift.ψ_pos s
  have hcos1 : cos (θ s) = 1 :=
    cos_eq_one_of_mul_zero hψpos (by have hp := hprof s; rw [hzero, mul_zero] at hp; exact hp)
  have hkint : ∃ k : ℤ, θ s = 2 * k * π := by
    rcases (Real.cos_eq_one_iff (θ s)).mp hcos1 with ⟨k, hk⟩; exact ⟨k, by linarith⟩
  have hsin0 : sin (θ s) = 0 := by
    have hsq := sin_sq_add_cos_sq (θ s); rw [hcos1] at hsq; exact sq_eq_zero_iff.mp (by linarith)
  have hdkg0 : deriv kg s = 0 := by
    have h1 := hEq1 s; rw [hzero] at h1; exact sq_eq_zero_iff.mp (by linarith)
  have hddkg : deriv (deriv kg) s = -(lam / 2) := by have h2 := hEq2 s; rw [hzero] at h2; linarith
  have hψval : ψ s = 2 / (b * lam) := by
    have hd2 := lightlike_profile_deriv_two hLift hCD hprof s
    rw [hcos1, hsin0, hddkg] at hd2
    have hinv : 1 / ψ s = b * lam / 2 := by linarith
    field_simp [(mul_pos hb hlam).ne', hψpos.ne'] at hinv ⊢; linarith
  refine ⟨hcos1, hkint, hsin0, hdkg0, hddkg, hψval, ?_⟩
  rw [hLift.eq_polar s, hψval]
  ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [hcos1, hsin0]

/-- Remark 4.12 coincidence corollary: all zeros of `k_g` along a light-like soliton map to the
same point `vec3 (2 / (b * lam)) (2 / (b * lam)) 0` on `LC*`. -/
theorem lightlike_zero_kg_eq_point {r : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ} {b lam s₁ s₂ : ℝ}
    (hb : 0 < b) (hlam : 0 < lam) (hLift : HasPolarLift r ψ θ)
    (hODE : SatisfiesSolitonCurvatureODE kg lam 0)
    (hprof : ∀ t, (1 - cos (θ t)) * ψ t = -b * kg t) (h1 : kg s₁ = 0) (h2 : kg s₂ = 0) :
    r s₁ = r s₂ := by
  rw [(lightlike_zero_kg_point hb hlam hLift hODE hprof h1).2.2.2.2.2.2,
    (lightlike_zero_kg_point hb hlam hLift hODE hprof h2).2.2.2.2.2.2]

/-! ### 3. Explicit global smooth `μ = 0` soliton and Remark 4.13 -/

/-- The `μ = 0` Jacobi `sn²` curvature profile `k_g(s) = -√λ (1 - sn²((√(2√λ)/2) s, √(1/2)))`. -/
noncomputable def lightlikeCurvature (lam s : ℝ) : ℝ :=
  jacobiSolitonCurvature (-√lam) 0 (√lam) s

theorem lightlikeCurvature_def (lam : ℝ) :
    lightlikeCurvature lam = fun s ↦ jacobiSolitonCurvature (-√lam) 0 (√lam) s := by rfl

theorem lightlikeCurvature_apply (lam s : ℝ) :
    lightlikeCurvature lam s = jacobiSolitonCurvature (-√lam) 0 (√lam) s := by rfl

/-- Cumulative integral `H(s) = -(1 / (2 λ)) ∫₀ˢ k_g(t) dt` controlling the parabolic null
rotation along the explicit `μ = 0` soliton. -/
noncomputable def lightlikeIntegral (lam s : ℝ) : ℝ :=
  -(1 / (2 * lam)) * ∫ t in (0 : ℝ)..s, lightlikeCurvature lam t

theorem lightlikeIntegral_def (lam : ℝ) :
    lightlikeIntegral lam =
      fun s ↦ -(1 / (2 * lam)) * ∫ t in (0 : ℝ)..s, lightlikeCurvature lam t := by rfl

theorem lightlikeIntegral_apply (lam s : ℝ) :
    lightlikeIntegral lam s = -(1 / (2 * lam)) * ∫ t in (0 : ℝ)..s, lightlikeCurvature lam t := by
  rfl

/-- Globally smooth, strictly positive radial profile `ψ(s)` of the canonical `μ = 0` light-like
soliton with initial conditions `ψ(0) = √λ`, `ψ'(0) = 0`, `θ(0) = π`, and `b = 2`. -/
noncomputable def lightlikePsi (lam s : ℝ) : ℝ :=
  1 / lam - lightlikeCurvature lam s ^ 2 / lam ^ 2 -
    lightlikeCurvature lam s * (1 + lightlikeIntegral lam s ^ 2) -
    2 / lam * deriv (lightlikeCurvature lam) s * lightlikeIntegral lam s

theorem lightlikePsi_def (lam : ℝ) :
    lightlikePsi lam = fun s ↦ 1 / lam - lightlikeCurvature lam s ^ 2 / lam ^ 2 -
      lightlikeCurvature lam s * (1 + lightlikeIntegral lam s ^ 2) -
      2 / lam * deriv (lightlikeCurvature lam) s * lightlikeIntegral lam s := by rfl

theorem lightlikePsi_apply (lam s : ℝ) :
    lightlikePsi lam s = 1 / lam - lightlikeCurvature lam s ^ 2 / lam ^ 2 -
      lightlikeCurvature lam s * (1 + lightlikeIntegral lam s ^ 2) -
      2 / lam * deriv (lightlikeCurvature lam) s * lightlikeIntegral lam s := by rfl

/-- Explicit global smooth curve `r(s)` on `LC*` of the canonical `μ = 0` light-like soliton. -/
noncomputable def lightlikeCurve (lam s : ℝ) : Fin 3 → ℝ :=
  vec3 (lightlikePsi lam s) (lightlikePsi lam s + 2 * lightlikeCurvature lam s)
    (-2 * (lightlikeCurvature lam s * lightlikeIntegral lam s +
      deriv (lightlikeCurvature lam) s / lam))

theorem lightlikeCurve_def (lam : ℝ) :
    lightlikeCurve lam = fun s ↦ vec3 (lightlikePsi lam s)
      (lightlikePsi lam s + 2 * lightlikeCurvature lam s)
      (-2 * (lightlikeCurvature lam s * lightlikeIntegral lam s +
        deriv (lightlikeCurvature lam) s / lam)) := by rfl

theorem lightlikeCurve_apply (lam s : ℝ) (i : Fin 3) :
    lightlikeCurve lam s i = vec3 (lightlikePsi lam s)
      (lightlikePsi lam s + 2 * lightlikeCurvature lam s)
      (-2 * (lightlikeCurvature lam s * lightlikeIntegral lam s +
        deriv (lightlikeCurvature lam) s / lam)) i := by rfl

/-- Polar angle lift `θ(s) = π + ∫₀ˢ (ψ(t))⁻¹ dt` of the canonical `μ = 0` light-like soliton. -/
noncomputable def lightlikeTheta (lam s : ℝ) : ℝ :=
  π + ∫ t in (0 : ℝ)..s, (lightlikePsi lam t)⁻¹

theorem lightlikeTheta_def (lam : ℝ) :
    lightlikeTheta lam = fun s ↦ π + ∫ t in (0 : ℝ)..s, (lightlikePsi lam t)⁻¹ := by rfl

theorem lightlikeTheta_apply (lam s : ℝ) :
    lightlikeTheta lam s = π + ∫ t in (0 : ℝ)..s, (lightlikePsi lam t)⁻¹ := by rfl

/-- Smoothness (`C^∞`) of `lightlikeCurvature lam` for `λ > 0`. -/
theorem contDiff_lightlikeCurvature {lam : ℝ} (hlam : 0 < lam) :
    ContDiff ℝ (⊤ : ℕ∞) (lightlikeCurvature lam) :=
  contDiff_jacobiSolitonCurvature (by ring) (by linarith [sqrt_pos.mpr hlam]) (sqrt_pos.mpr hlam)

/-- `lightlikeCurvature lam` solves the stationary KdV soliton ODE with `(λ, 0)`. -/
theorem satisfiesSolitonCurvatureODE_lightlikeCurvature {lam : ℝ} (hlam : 0 < lam) :
    SatisfiesSolitonCurvatureODE (lightlikeCurvature lam) lam 0 := by
  have hrt : 0 < √lam := sqrt_pos.mpr hlam
  have h0 := satisfiesSolitonCurvatureODE_jacobiSolitonCurvature
    (x₁ := -√lam) (x₂ := 0) (x₃ := √lam) (by ring) (by linarith) hrt
  rw [show -((-√lam) * 0 + 0 * √lam + √lam * (-√lam)) = lam by nlinarith [sq_sqrt hlam.le],
    show (-√lam) * 0 * √lam = 0 by ring] at h0
  exact h0

/-- Periodicity of `lightlikeCurvature lam` with period `T = solitonPeriod (-√λ) 0 (√λ)`. -/
theorem periodic_lightlikeCurvature {lam : ℝ} (hlam : 0 < lam) :
    Function.Periodic (lightlikeCurvature lam) (solitonPeriod (-√lam) 0 (√lam)) :=
  periodic_jacobiSolitonCurvature (by linarith [sqrt_pos.mpr hlam]) (sqrt_pos.mpr hlam)

/-- Initial curvature value `lightlikeCurvature lam 0 = -√λ`. -/
theorem lightlikeCurvature_zero (lam : ℝ) : lightlikeCurvature lam 0 = -√lam :=
  jacobiSolitonCurvature_zero (-√lam) 0 (√lam)

/-- Initial curvature derivative `deriv (lightlikeCurvature lam) 0 = 0`. -/
theorem deriv_lightlikeCurvature_zero {lam : ℝ} (hlam : 0 < lam) :
    deriv (lightlikeCurvature lam) 0 = 0 :=
  deriv_jacobiSolitonCurvature_zero (by linarith [sqrt_pos.mpr hlam]) (sqrt_pos.mpr hlam)

/-- Nonpositivity `lightlikeCurvature lam s ≤ 0` for all `s ∈ ℝ`. -/
theorem lightlikeCurvature_nonpos {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    lightlikeCurvature lam s ≤ 0 :=
  (jacobiSolitonCurvature_mem_Icc (x₁ := -√lam) (x₂ := 0) (x₃ := √lam)
    (by linarith [sqrt_pos.mpr hlam]) s).2

/-- Exact characterization of zeros of `lightlikeCurvature lam`:
`k_g(s) = 0 ↔ ∃ n : ℤ, s = T / 2 + n * T`. -/
theorem lightlikeCurvature_eq_zero_iff {lam : ℝ} (hlam : 0 < lam) {s : ℝ} :
    lightlikeCurvature lam s = 0 ↔
      ∃ n : ℤ, s = solitonPeriod (-√lam) 0 (√lam) / 2 + n * solitonPeriod (-√lam) 0 (√lam) :=
  jacobiSolitonCurvature_eq_x2_iff (by linarith [sqrt_pos.mpr hlam]) (sqrt_pos.mpr hlam)

private lemma lightlikeCurvature_neg_on_half_period {lam s : ℝ} (hlam : 0 < lam)
    (hs0 : 0 ≤ s) (hsT : s < solitonPeriod (-√lam) 0 (√lam) / 2) :
    lightlikeCurvature lam s < 0 := by
  have hrt : 0 < √lam := sqrt_pos.mpr hlam
  have h12 : -√lam < (0 : ℝ) := by linarith
  have hmono := strictMonoOn_jacobiSolitonCurvature (x₁ := -√lam) (x₂ := 0) (x₃ := √lam) h12 hrt
  have hlt := hmono ⟨hs0, hsT.le⟩ ⟨by linarith [solitonPeriod_pos h12 hrt], le_rfl⟩ hsT
  rwa [jacobiSolitonCurvature_half_period h12 hrt] at hlt

private lemma hasDerivAt_deriv_lightlikeCurvature {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    HasDerivAt (deriv (lightlikeCurvature lam))
      ((3 / 2 : ℝ) * lightlikeCurvature lam s ^ 2 - lam / 2) s := by
  have hd := ((contDiff_infty_iff_deriv.mp (contDiff_lightlikeCurvature hlam)).2.differentiable
    (by simp) s).hasDerivAt
  have hode2 := (satisfiesSolitonCurvatureODE_iff.mp
    (satisfiesSolitonCurvatureODE_lightlikeCurvature hlam)).2.1 s
  convert hd using 1; linarith

/-- Derivative of `lightlikeIntegral lam`: `H'(s) = -k_g(s) / (2 λ)`. -/
theorem hasDerivAt_lightlikeIntegral {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    HasDerivAt (lightlikeIntegral lam) (-(lightlikeCurvature lam s) / (2 * lam)) s := by
  have hcont := (contDiff_lightlikeCurvature hlam).continuous
  have hint := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 s)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  convert hint.const_mul (-(1 / (2 * lam))) using 1
  · ext t; exact lightlikeIntegral_apply lam t
  · ring

/-- Smoothness (`C^∞`) of `lightlikeIntegral lam` for `λ > 0`. -/
theorem contDiff_lightlikeIntegral {lam : ℝ} (hlam : 0 < lam) :
    ContDiff ℝ (⊤ : ℕ∞) (lightlikeIntegral lam) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_lightlikeIntegral hlam s).differentiableAt, ?_⟩
  rw [show deriv (lightlikeIntegral lam) = fun s ↦ -(lightlikeCurvature lam s) / (2 * lam) from
    funext fun s ↦ (hasDerivAt_lightlikeIntegral hlam s).deriv]
  exact (contDiff_lightlikeCurvature hlam).neg.div_const (2 * lam)

/-- Initial value `lightlikeIntegral lam 0 = 0`. -/
theorem lightlikeIntegral_zero (lam : ℝ) : lightlikeIntegral lam 0 = 0 := by
  rw [lightlikeIntegral_apply, intervalIntegral.integral_same, mul_zero]

/-- Quasi-periodicity `H(s + T) = H(s) + H(T)` of `lightlikeIntegral lam`. -/
theorem lightlikeIntegral_add_period {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    lightlikeIntegral lam (s + solitonPeriod (-√lam) 0 (√lam)) =
      lightlikeIntegral lam s + lightlikeIntegral lam (solitonPeriod (-√lam) 0 (√lam)) := by
  set T := solitonPeriod (-√lam) 0 (√lam)
  let g : ℝ → ℝ := fun t ↦ lightlikeIntegral lam (t + T) - lightlikeIntegral lam t
  have hg_d : ∀ t, HasDerivAt g 0 t := fun t ↦ by
    have h1 : HasDerivAt (fun u ↦ lightlikeIntegral lam (u + T))
        (-(lightlikeCurvature lam (t + T)) / (2 * lam)) t := by
      simpa [Function.comp_def] using
        (hasDerivAt_lightlikeIntegral hlam (t + T)).comp t ((hasDerivAt_id' t).add_const T)
    convert h1.sub (hasDerivAt_lightlikeIntegral hlam t) using 1
    rw [periodic_lightlikeCurvature hlam t, sub_self]
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hg_d t).differentiableAt)
    (fun t ↦ (hg_d t).deriv) s 0
  simp only [g, zero_add, lightlikeIntegral_zero, sub_zero] at hconst
  linarith

/-- Positivity `H(T) > 0` of the parabolic rotation parameter `ω = lightlikeIntegral lam T`. -/
theorem lightlikeIntegral_period_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < lightlikeIntegral lam (solitonPeriod (-√lam) 0 (√lam)) := by
  set T := solitonPeriod (-√lam) 0 (√lam)
  have hT : 0 < T := solitonPeriod_pos (by linarith [sqrt_pos.mpr hlam]) (sqrt_pos.mpr hlam)
  have hpos_int : 0 < ∫ t in (0 : ℝ)..T, (-lightlikeCurvature lam t) :=
    intervalIntegral.integral_pos hT (contDiff_lightlikeCurvature hlam).continuous.neg.continuousOn
      (fun t _ ↦ neg_nonneg.mpr (lightlikeCurvature_nonpos hlam t))
      ⟨0, ⟨le_rfl, hT.le⟩, by rw [lightlikeCurvature_zero]; linarith [sqrt_pos.mpr hlam]⟩
  rw [lightlikeIntegral_apply, show -(1 / (2 * lam)) * ∫ t in (0 : ℝ)..T, lightlikeCurvature lam t =
      (1 / (2 * lam)) * ∫ t in (0 : ℝ)..T, (-lightlikeCurvature lam t) by
    rw [intervalIntegral.integral_neg]; ring]
  positivity

/-- Smoothness (`C^∞`) of `lightlikePsi lam` for `λ > 0`. -/
theorem contDiff_lightlikePsi {lam : ℝ} (hlam : 0 < lam) :
    ContDiff ℝ (⊤ : ℕ∞) (lightlikePsi lam) := by
  have hkg := contDiff_lightlikeCurvature hlam
  have hdkg := (contDiff_infty_iff_deriv.mp hkg).2
  have hH := contDiff_lightlikeIntegral hlam
  rw [show lightlikePsi lam = fun s ↦ 1 / lam - lightlikeCurvature lam s ^ 2 / lam ^ 2 -
      lightlikeCurvature lam s * (1 + lightlikeIntegral lam s ^ 2) -
      2 / lam * deriv (lightlikeCurvature lam) s * lightlikeIntegral lam s from
    funext fun s ↦ lightlikePsi_apply lam s]
  exact (((contDiff_const.sub ((hkg.pow 2).div_const (lam ^ 2))).sub
    (hkg.mul (contDiff_const.add (hH.pow 2)))).sub ((contDiff_const.mul hdkg).mul hH))

/-- Factored form of `lightlikePsi lam s` away from zeros of `lightlikeCurvature lam`:
`ψ(s) = -k_g(s) (1 + (H(s) + (k_g)_s(s) / (λ k_g(s)))²)`. -/
theorem lightlikePsi_eq_of_ne_zero {lam s : ℝ} (hlam : 0 < lam)
    (hkg : lightlikeCurvature lam s ≠ 0) :
    lightlikePsi lam s = -lightlikeCurvature lam s *
      (1 + (lightlikeIntegral lam s +
        deriv (lightlikeCurvature lam) s / (lam * lightlikeCurvature lam s)) ^ 2) := by
  have hode1 := (satisfiesSolitonCurvatureODE_iff.mp
    (satisfiesSolitonCurvatureODE_lightlikeCurvature hlam)).2.2 s
  rw [lightlikePsi_apply]; field_simp [hlam.ne', hkg]; linear_combination hode1

/-- Global strict positivity `0 < lightlikePsi lam s` for all `s ∈ ℝ`. -/
theorem lightlikePsi_pos {lam : ℝ} (hlam : 0 < lam) (s : ℝ) : 0 < lightlikePsi lam s := by
  rcases eq_or_lt_of_le (lightlikeCurvature_nonpos hlam s) with h0 | hneg
  · have hode1 := (satisfiesSolitonCurvatureODE_iff.mp
      (satisfiesSolitonCurvatureODE_lightlikeCurvature hlam)).2.2 s
    rw [h0] at hode1
    have hdkg0 : deriv (lightlikeCurvature lam) s = 0 := sq_eq_zero_iff.mp (by linarith)
    rw [lightlikePsi_apply, h0, hdkg0]; ring_nf; positivity
  · rw [lightlikePsi_eq_of_ne_zero hlam hneg.ne]
    exact mul_pos (by linarith) (by positivity)

/-- Initial value `lightlikePsi lam 0 = √λ` (i.e. `ψ(0) = -x₁`). -/
theorem lightlikePsi_zero {lam : ℝ} (hlam : 0 < lam) : lightlikePsi lam 0 = √lam := by
  rw [lightlikePsi_apply, lightlikeCurvature_zero, deriv_lightlikeCurvature_zero hlam,
    lightlikeIntegral_zero, neg_sq, sq_sqrt hlam.le]
  field_simp [hlam.ne']; ring

/-- Explicit first derivative of `lightlikePsi lam`. -/
theorem hasDerivAt_lightlikePsi {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    HasDerivAt (lightlikePsi lam)
      (-(lightlikeCurvature lam s * deriv (lightlikeCurvature lam) s) / lam ^ 2 -
        deriv (lightlikeCurvature lam) s * (1 + lightlikeIntegral lam s ^ 2) -
        2 / lam * lightlikeCurvature lam s ^ 2 * lightlikeIntegral lam s +
        lightlikeIntegral lam s) s := by
  have hkg_d := ((contDiff_lightlikeCurvature hlam).differentiable (by simp) s).hasDerivAt
  have hdkg_d := hasDerivAt_deriv_lightlikeCurvature hlam s
  have hH_d := hasDerivAt_lightlikeIntegral hlam s
  have ht1 : HasDerivAt (fun t ↦ 1 / lam - lightlikeCurvature lam t ^ 2 / lam ^ 2)
      (-(2 * lightlikeCurvature lam s * deriv (lightlikeCurvature lam) s / lam ^ 2)) s := by
    convert ((hkg_d.pow 2).div_const (lam ^ 2)).const_sub (1 / lam) using 1; ring
  have ht2 : HasDerivAt (fun t ↦ lightlikeCurvature lam t * (1 + lightlikeIntegral lam t ^ 2))
      (deriv (lightlikeCurvature lam) s * (1 + lightlikeIntegral lam s ^ 2) +
        lightlikeCurvature lam s * (2 * lightlikeIntegral lam s *
          (-(lightlikeCurvature lam s) / (2 * lam)))) s := by
    convert hkg_d.mul ((hH_d.pow 2).const_add 1) using 1
    simp only [Pi.pow_apply]; ring
  convert (ht1.sub ht2).sub ((hdkg_d.const_mul (2 / lam)).mul hH_d) using 1
  · ext t; exact lightlikePsi_apply lam t
  · field_simp [hlam.ne']; ring

/-- Initial radial derivative `deriv (lightlikePsi lam) 0 = 0`. -/
theorem deriv_lightlikePsi_zero {lam : ℝ} (hlam : 0 < lam) : deriv (lightlikePsi lam) 0 = 0 := by
  rw [(hasDerivAt_lightlikePsi hlam 0).deriv, deriv_lightlikeCurvature_zero hlam,
    lightlikeIntegral_zero]; ring

/-- `lightlikeCurve lam` lies in the right light-cone `LC*` for all `s ∈ ℝ`. -/
theorem lightlikeCurve_mem_rightLightCone {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    lightlikeCurve lam s ∈ rightLightCone := by
  rw [mem_rightLightCone_iff]
  refine ⟨by rw [lightlikeCurve_apply, vec3_zero]; exact lightlikePsi_pos hlam s, ?_⟩
  have hode1 := (satisfiesSolitonCurvatureODE_iff.mp
    (satisfiesSolitonCurvatureODE_lightlikeCurvature hlam)).2.2 s
  simp only [lorentzInner3_apply, lightlikeCurve_apply, vec3_zero, vec3_one, vec3_two,
    lightlikePsi_apply]
  field_simp [hlam.ne']
  linear_combination 4 * lam ^ 2 * hode1

/-- Derivative of `lightlikeTheta lam`: `θ'(s) = (ψ(s))⁻¹`. -/
theorem hasDerivAt_lightlikeTheta {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    HasDerivAt (lightlikeTheta lam) ((lightlikePsi lam s)⁻¹) s := by
  have hcont : Continuous (fun t ↦ (lightlikePsi lam t)⁻¹) :=
    (contDiff_lightlikePsi hlam).continuous.inv₀ fun t ↦ (lightlikePsi_pos hlam t).ne'
  have hint := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 s)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  convert hint.const_add π using 1
  ext t; exact lightlikeTheta_apply lam t

/-- Smoothness (`C^∞`) of `lightlikeTheta lam` for `λ > 0`. -/
theorem contDiff_lightlikeTheta {lam : ℝ} (hlam : 0 < lam) :
    ContDiff ℝ (⊤ : ℕ∞) (lightlikeTheta lam) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_lightlikeTheta hlam s).differentiableAt, ?_⟩
  rw [show deriv (lightlikeTheta lam) = fun s ↦ (lightlikePsi lam s)⁻¹ from
    funext fun s ↦ (hasDerivAt_lightlikeTheta hlam s).deriv]
  exact (contDiff_lightlikePsi hlam).inv fun s ↦ (lightlikePsi_pos hlam s).ne'

/-- Initial polar angle `lightlikeTheta lam 0 = π`. -/
theorem lightlikeTheta_zero (lam : ℝ) : lightlikeTheta lam 0 = π := by
  rw [lightlikeTheta_apply, intervalIntegral.integral_same, add_zero]

private lemma hasDerivAt_lightlikeCurve_two {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    HasDerivAt (fun t ↦ lightlikeCurve lam t 2)
      (-(2 * deriv (lightlikeCurvature lam) s * lightlikeIntegral lam s +
        2 / lam * lightlikeCurvature lam s ^ 2 - 1)) s := by
  have hkg_d := ((contDiff_lightlikeCurvature hlam).differentiable (by simp) s).hasDerivAt
  have h := ((hkg_d.mul (hasDerivAt_lightlikeIntegral hlam s)).add
    ((hasDerivAt_deriv_lightlikeCurvature hlam s).div_const lam)).const_mul (-2)
  convert h using 1
  · ext t; simp [lightlikeCurve_apply]
  · field_simp [hlam.ne']; ring

/-- Polar coordinate representation `lightlikeCurve lam s = lightConePolar (ψ s) (θ s)` for all
`s ∈ ℝ`. -/
theorem lightlikeCurve_eq_lightConePolar {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    lightlikeCurve lam s = lightConePolar (lightlikePsi lam s) (lightlikeTheta lam s) := by
  let ψ := lightlikePsi lam
  let θ := lightlikeTheta lam
  let u : ℝ → ℝ := fun t ↦ lightlikeCurve lam t 1 / ψ t
  let v : ℝ → ℝ := fun t ↦ lightlikeCurve lam t 2 / ψ t
  have hψne : ∀ t, ψ t ≠ 0 := fun t ↦ (lightlikePsi_pos hlam t).ne'
  have hψ_d : ∀ t, HasDerivAt ψ (deriv ψ t) t := fun t ↦
    (hasDerivAt_lightlikePsi hlam t).congr_deriv (hasDerivAt_lightlikePsi hlam t).deriv.symm
  have hu_d : ∀ t, HasDerivAt u (-(v t) / ψ t) t := fun t ↦ by
    have hkg_d := ((contDiff_lightlikeCurvature hlam).differentiable (by simp) t).hasDerivAt
    have hr1_d : HasDerivAt (fun x ↦ lightlikeCurve lam x 1)
        (deriv ψ t + 2 * deriv (lightlikeCurvature lam) t) t := by
      convert (hψ_d t).add (hkg_d.const_mul 2) using 1
      ext x; simp only [lightlikeCurve_apply, vec3_one, ψ]; rfl
    convert hr1_d.div (hψ_d t) (hψne t) using 1
    have hode1 := (satisfiesSolitonCurvatureODE_iff.mp
      (satisfiesSolitonCurvatureODE_lightlikeCurvature hlam)).2.2 t
    have hnum : (deriv ψ t + 2 * deriv (lightlikeCurvature lam) t) * ψ t -
        (ψ t + 2 * lightlikeCurvature lam t) * deriv ψ t =
        2 * (lightlikeCurvature lam t * lightlikeIntegral lam t +
          deriv (lightlikeCurvature lam) t / lam) := by
      rw [show (deriv ψ t + 2 * deriv (lightlikeCurvature lam) t) * ψ t -
          (ψ t + 2 * lightlikeCurvature lam t) * deriv ψ t =
          2 * (deriv (lightlikeCurvature lam) t * ψ t - lightlikeCurvature lam t * deriv ψ t) by
        ring, (hasDerivAt_lightlikePsi hlam t).deriv]
      simp only [ψ, lightlikePsi_apply]; field_simp [hlam.ne']
      linear_combination -2 * lam * lightlikeIntegral lam t * hode1
    simp only [v, lightlikeCurve_apply, vec3_one, vec3_two]
    rw [show (deriv ψ t + 2 * deriv (lightlikeCurvature lam) t) * lightlikePsi lam t -
        (lightlikePsi lam t + 2 * lightlikeCurvature lam t) * deriv (lightlikePsi lam) t =
        2 * (lightlikeCurvature lam t * lightlikeIntegral lam t +
          deriv (lightlikeCurvature lam) t / lam) from hnum]; ring
  have hv_d : ∀ t, HasDerivAt v (u t / ψ t) t := fun t ↦ by
    convert (hasDerivAt_lightlikeCurve_two hlam t).div (hψ_d t) (hψne t) using 1
    have hode1 := (satisfiesSolitonCurvatureODE_iff.mp
      (satisfiesSolitonCurvatureODE_lightlikeCurvature hlam)).2.2 t
    have hnum : -(2 * deriv (lightlikeCurvature lam) t * lightlikeIntegral lam t +
        2 / lam * lightlikeCurvature lam t ^ 2 - 1) * ψ t -
        -2 * (lightlikeCurvature lam t * lightlikeIntegral lam t +
          deriv (lightlikeCurvature lam) t / lam) * deriv ψ t =
        ψ t + 2 * lightlikeCurvature lam t := by
      rw [(hasDerivAt_lightlikePsi hlam t).deriv]; simp only [ψ, lightlikePsi_apply]
      field_simp [hlam.ne']
      linear_combination
        2 * (lam ^ 2 * lightlikeIntegral lam t ^ 2 - lightlikeCurvature lam t - lam ^ 2) * hode1
    simp only [u, lightlikeCurve_apply, vec3_one, vec3_two]
    rw [show -(2 * deriv (lightlikeCurvature lam) t * lightlikeIntegral lam t +
          2 / lam * lightlikeCurvature lam t ^ 2 - 1) * lightlikePsi lam t -
        -2 * (lightlikeCurvature lam t * lightlikeIntegral lam t +
          deriv (lightlikeCurvature lam) t / lam) * deriv (lightlikePsi lam) t =
        lightlikePsi lam t + 2 * lightlikeCurvature lam t from hnum]; ring
  let E : ℝ → ℝ := fun t ↦ (u t - cos (θ t)) ^ 2 + (v t - sin (θ t)) ^ 2
  have hE_d : ∀ t, HasDerivAt E 0 t := fun t ↦ by
    have hθd := hasDerivAt_lightlikeTheta hlam t
    convert (((hu_d t).sub ((hasDerivAt_cos (θ t)).comp t hθd)).pow 2).add
      (((hv_d t).sub ((hasDerivAt_sin (θ t)).comp t hθd)).pow 2) using 1
    · rfl
    · have hne := hψne t; dsimp only [Pi.sub_apply, Function.comp_apply, ψ] at hne ⊢
      field_simp; ring
  have hE0 : E 0 = 0 := by
    simp only [E, u, v, ψ, θ, lightlikeCurve_apply, vec3_one, vec3_two,
      lightlikePsi_zero hlam, lightlikeCurvature_zero, deriv_lightlikeCurvature_zero hlam,
      lightlikeIntegral_zero, lightlikeTheta_zero, cos_pi, sin_pi]
    have hrt := (sqrt_pos.mpr hlam).ne'; field_simp; ring
  have hEs : E s = 0 := by
    rw [is_const_of_deriv_eq_zero (fun t ↦ (hE_d t).differentiableAt)
      (fun t ↦ (hE_d t).deriv) s 0, hE0]
  have hu_eq : u s = cos (θ s) := by
    linarith [sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v s - sin (θ s)), hEs] :
      (u s - cos (θ s)) ^ 2 = 0)]
  have hv_eq : v s = sin (θ s) := by
    linarith [sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u s - cos (θ s)), hEs] :
      (v s - sin (θ s)) ^ 2 = 0)]
  ext i; rcases fin3_cases i with rfl | rfl | rfl
  · simp [lightlikeCurve_apply]
  · have h := congrArg (· * ψ s) hu_eq; simp only [u, div_mul_cancel₀ _ (hψne s)] at h
    rw [lightConePolar_one, h, mul_comm]
  · have h := congrArg (· * ψ s) hv_eq; simp only [v, div_mul_cancel₀ _ (hψne s)] at h
    rw [lightConePolar_two, h, mul_comm]

/-- `HasPolarLift` for the explicit global `μ = 0` light-like soliton. -/
theorem hasPolarLift_lightlikeCurve {lam : ℝ} (hlam : 0 < lam) :
    HasPolarLift (lightlikeCurve lam) (lightlikePsi lam) (lightlikeTheta lam) where
  contDiff_ψ := contDiff_lightlikePsi hlam
  contDiff_θ := contDiff_lightlikeTheta hlam
  ψ_pos := lightlikePsi_pos hlam
  eq_polar := lightlikeCurve_eq_lightConePolar hlam
  hasDerivAt_θ := hasDerivAt_lightlikeTheta hlam

/-- Polar profile relation `(1 - cos θ) ψ = -2 k_g` for the explicit `μ = 0` soliton. -/
theorem lightlikePsi_mul_one_sub_cos {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    (1 - cos (lightlikeTheta lam s)) * lightlikePsi lam s = -2 * lightlikeCurvature lam s := by
  have h1 := congrFun (lightlikeCurve_eq_lightConePolar hlam s) 1
  simp only [lightlikeCurve_apply, vec3_one, lightConePolar_one] at h1; linarith

/-- Half-angle sine-squared identity (Section 4.2, Remark 4.13):
`ψ(s) sin²((1/2) ∫₀ˢ ψ(t)⁻¹ dt + π/2) = -k_g(s)`. -/
theorem lightlikePsi_mul_sin_sq_half_angle {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    lightlikePsi lam s *
        sin ((1 / 2 : ℝ) * (∫ t in (0 : ℝ)..s, (lightlikePsi lam t)⁻¹) + π / 2) ^ 2 =
      -lightlikeCurvature lam s := by
  rw [show (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..s, (lightlikePsi lam t)⁻¹) + π / 2 =
      lightlikeTheta lam s / 2 by rw [lightlikeTheta_apply]; ring]
  have hcos : cos (lightlikeTheta lam s) = 1 - 2 * sin (lightlikeTheta lam s / 2) ^ 2 := by
    have h := cos_two_mul' (lightlikeTheta lam s / 2)
    rw [show 2 * (lightlikeTheta lam s / 2) = lightlikeTheta lam s by ring] at h
    linarith [sin_sq_add_cos_sq (lightlikeTheta lam s / 2)]
  have hp := lightlikePsi_mul_one_sub_cos hlam s; rw [hcos] at hp; linarith

/-- `lightlikePsi lam` solves the second-order radial soliton ODE
`SatisfiesSolitonPsiODE (lightlikeCurvature lam) (lightlikePsi lam)`. -/
theorem satisfiesSolitonPsiODE_lightlikePsi {lam : ℝ} (hlam : 0 < lam) :
    SatisfiesSolitonPsiODE (lightlikeCurvature lam) (lightlikePsi lam) := by
  rw [satisfiesSolitonPsiODE_iff]
  refine ⟨(contDiff_lightlikePsi hlam).of_le (by simp), lightlikePsi_pos hlam, fun s ↦ ?_⟩
  have hkg_d := ((contDiff_lightlikeCurvature hlam).differentiable (by simp) s).hasDerivAt
  have hdkg_d := hasDerivAt_deriv_lightlikeCurvature hlam s
  have hH_d := hasDerivAt_lightlikeIntegral hlam s
  have hψ'_eq : deriv (lightlikePsi lam) = fun t ↦
      -(lightlikeCurvature lam t * deriv (lightlikeCurvature lam) t) / lam ^ 2 -
        deriv (lightlikeCurvature lam) t * (1 + lightlikeIntegral lam t ^ 2) -
        2 / lam * lightlikeCurvature lam t ^ 2 * lightlikeIntegral lam t +
        lightlikeIntegral lam t := funext fun t ↦ (hasDerivAt_lightlikePsi hlam t).deriv
  have hdd_at : HasDerivAt (deriv (lightlikePsi lam))
      (-((deriv (lightlikeCurvature lam) s * deriv (lightlikeCurvature lam) s +
          lightlikeCurvature lam s * ((3 / 2 : ℝ) * lightlikeCurvature lam s ^ 2 - lam / 2)) /
            lam ^ 2) -
        (((3 / 2 : ℝ) * lightlikeCurvature lam s ^ 2 - lam / 2) *
            (1 + lightlikeIntegral lam s ^ 2) +
          deriv (lightlikeCurvature lam) s *
            (2 * lightlikeIntegral lam s * (-(lightlikeCurvature lam s) / (2 * lam)))) -
        (2 / lam * (2 * lightlikeCurvature lam s * deriv (lightlikeCurvature lam) s) *
            lightlikeIntegral lam s +
          2 / lam * lightlikeCurvature lam s ^ 2 * (-(lightlikeCurvature lam s) / (2 * lam))) +
        (-(lightlikeCurvature lam s) / (2 * lam))) s := by
    rw [hψ'_eq]
    convert ((((hkg_d.mul hdkg_d).neg).div_const (lam ^ 2)).sub
      (hdkg_d.mul ((hH_d.pow 2).const_add 1))).sub
      (((hkg_d.pow 2).const_mul (2 / lam)).mul hH_d) |>.add hH_d using 1
    simp only [Pi.pow_apply]; ring
  have hode1 := (satisfiesSolitonCurvatureODE_iff.mp
    (satisfiesSolitonCurvatureODE_lightlikeCurvature hlam)).2.2 s
  have hψpos := lightlikePsi_pos hlam s
  suffices hpoly : 2 * lightlikePsi lam s * deriv (deriv (lightlikePsi lam)) s -
      deriv (lightlikePsi lam) s ^ 2 - 1 = 2 * lightlikeCurvature lam s * lightlikePsi lam s ^ 2 by
    field_simp; linarith
  rw [hdd_at.deriv, (hasDerivAt_lightlikePsi hlam s).deriv, lightlikePsi_apply]
  field_simp [hlam.ne']
  set k := lightlikeCurvature lam s
  set kp := deriv (lightlikeCurvature lam) s
  set H := lightlikeIntegral lam s
  linear_combination
    (-(H ^ 4 * lam ^ 4) + 4 * H ^ 2 * k * lam ^ 2 - 2 * H ^ 2 * lam ^ 4 +
      4 * H * kp * lam + k ^ 2 - lam ^ 4 - 2 * lam) * hode1

/-- The explicit global `μ = 0` curve `lightlikeCurve lam` is a smooth light-cone soliton
(`IsLightConeSolitonCurve`) rotating around the light-like axis `(1/2) • (1, 1, 0)` (so `b = 2`). -/
theorem isLightConeSolitonCurve_lightlikeCurve {lam : ℝ} (hlam : 0 < lam) :
    let T : ℝ → Fin 3 → ℝ := fun s ↦
      vec3 (deriv (lightlikePsi lam) s)
        (deriv (lightlikePsi lam) s * cos (lightlikeTheta lam s) - sin (lightlikeTheta lam s))
        (deriv (lightlikePsi lam) s * sin (lightlikeTheta lam s) + cos (lightlikeTheta lam s))
    let Y : ℝ → Fin 3 → ℝ := fun s ↦
      (2 * lightlikePsi lam s)⁻¹ •
        vec3 (-(1 + deriv (lightlikePsi lam) s ^ 2))
          ((1 - deriv (lightlikePsi lam) s ^ 2) * cos (lightlikeTheta lam s) +
            2 * deriv (lightlikePsi lam) s * sin (lightlikeTheta lam s))
          (-(2 * deriv (lightlikePsi lam) s) * cos (lightlikeTheta lam s) +
            (1 - deriv (lightlikePsi lam) s ^ 2) * sin (lightlikeTheta lam s))
    IsLightConeSolitonCurve (lightlikeCurve lam) T Y (lightlikeCurvature lam) ∧
      ∀ s, deriv (lightlikeCurvature lam) s • lightlikeCurve lam s -
        lightlikeCurvature lam s • T s =
        lorentzCross3 ((1 / 2 : ℝ) • vec3 1 1 0) (lightlikeCurve lam s) := by
  intro T Y
  have hLift := hasPolarLift_lightlikeCurve hlam
  have hLC0 := hasLightConeFrenet_of_polar_profile hLift.contDiff_ψ hLift.ψ_pos hLift.hasDerivAt_θ
  have hkg_eq : (fun s ↦ (deriv (deriv (lightlikePsi lam)) s -
      (deriv (lightlikePsi lam) s ^ 2 + 1) / (2 * lightlikePsi lam s)) / lightlikePsi lam s) =
      lightlikeCurvature lam := by
    ext s
    have hpsi := (satisfiesSolitonPsiODE_iff.mp (satisfiesSolitonPsiODE_lightlikePsi hlam)).2.2 s
    have hψpos := lightlikePsi_pos hlam s; field_simp at hpsi ⊢; linarith
  have hr_eq : (fun s ↦ lightConePolar (lightlikePsi lam s) (lightlikeTheta lam s)) =
      lightlikeCurve lam := funext fun s ↦ (lightlikeCurve_eq_lightConePolar hlam s).symm
  rw [hr_eq, hkg_eq] at hLC0
  have hAxis : ∀ s, deriv (lightlikeCurvature lam) s • lightlikeCurve lam s -
      lightlikeCurvature lam s • T s =
      lorentzCross3 ((1 / 2 : ℝ) • vec3 1 1 0) (lightlikeCurve lam s) := fun s ↦ by
    have hT_eq : T s = vec3 (deriv (lightlikePsi lam) s)
        (deriv (lightlikePsi lam) s + 2 * deriv (lightlikeCurvature lam) s)
        (-(2 * deriv (lightlikeCurvature lam) s * lightlikeIntegral lam s +
          2 / lam * lightlikeCurvature lam s ^ 2 - 1)) := by
      have hkg_d := ((contDiff_lightlikeCurvature hlam).differentiable (by simp) s).hasDerivAt
      have hψ_d :=
        (hasDerivAt_lightlikePsi hlam s).congr_deriv (hasDerivAt_lightlikePsi hlam s).deriv.symm
      have hr_d : HasDerivAt (lightlikeCurve lam)
          (vec3 (deriv (lightlikePsi lam) s)
            (deriv (lightlikePsi lam) s + 2 * deriv (lightlikeCurvature lam) s)
            (-(2 * deriv (lightlikeCurvature lam) s * lightlikeIntegral lam s +
              2 / lam * lightlikeCurvature lam s ^ 2 - 1))) s := by
        rw [hasDerivAt_pi]; intro i; rcases fin3_cases i with rfl | rfl | rfl
        · convert hψ_d using 1
          · ext t; rw [lightlikeCurve_apply, vec3_zero]
          · simp only [vec3_zero]
        · convert hψ_d.add (hkg_d.const_mul 2) using 1
          · ext t; rw [lightlikeCurve_apply, vec3_one]; rfl
          · simp only [vec3_one]
        · simpa only [vec3_two] using hasDerivAt_lightlikeCurve_two hlam s
      exact (hLC0.hasDerivAt_r s).unique hr_d
    have hode1 := (satisfiesSolitonCurvatureODE_iff.mp
      (satisfiesSolitonCurvatureODE_lightlikeCurvature hlam)).2.2 s
    have hdψ := (hasDerivAt_lightlikePsi hlam s).deriv
    rw [hT_eq]; ext i; rcases fin3_cases i with rfl | rfl | rfl
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lorentzCross3_zero,
        lightlikeCurve_apply, vec3_zero, vec3_one, vec3_two]
      rw [hdψ, lightlikePsi_apply]; field_simp [hlam.ne']
      linear_combination -4 * lam * lightlikeIntegral lam s * hode1
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lorentzCross3_one,
        lightlikeCurve_apply, vec3_zero, vec3_one, vec3_two]
      rw [hdψ, lightlikePsi_apply]; field_simp [hlam.ne']
      linear_combination -4 * lam * lightlikeIntegral lam s * hode1
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lorentzCross3_two,
        lightlikeCurve_apply, vec3_zero, vec3_one, vec3_two]
      field_simp [hlam.ne']; linear_combination -4 * hode1
  have hψ_cd := hLift.contDiff_ψ
  have hdψ_cd := (contDiff_infty_iff_deriv.mp hψ_cd).2
  have hcos_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ cos (lightlikeTheta lam s)) :=
    contDiff_cos.comp hLift.contDiff_θ
  have hsin_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ sin (lightlikeTheta lam s)) :=
    contDiff_sin.comp hLift.contDiff_θ
  have hT_cd : ContDiff ℝ (⊤ : ℕ∞) T := by
    rw [contDiff_pi]; intro i; rcases fin3_cases i with rfl | rfl | rfl
    · simpa [T] using hdψ_cd
    · simpa [T] using (hdψ_cd.mul hcos_cd).sub hsin_cd
    · simpa [T] using (hdψ_cd.mul hsin_cd).add hcos_cd
  have hY_cd : ContDiff ℝ (⊤ : ℕ∞) Y := by
    have hinv : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ (2 * lightlikePsi lam s)⁻¹) :=
      (contDiff_const.mul hψ_cd).inv fun s ↦ mul_ne_zero two_ne_zero (lightlikePsi_pos hlam s).ne'
    rw [contDiff_pi]; intro i; rcases fin3_cases i with rfl | rfl | rfl
    · simpa [Y] using hinv.mul (contDiff_const.add (hdψ_cd.pow 2)).neg
    · simpa [Y] using hinv.mul (((contDiff_const.sub (hdψ_cd.pow 2)).mul hcos_cd).add
        ((contDiff_const.mul hdψ_cd).mul hsin_cd))
    · simpa [Y] using hinv.mul ((((contDiff_const.mul hdψ_cd).neg).mul hcos_cd).add
        ((contDiff_const.sub (hdψ_cd.pow 2)).mul hsin_cd))
  have hr_cd : ContDiff ℝ (⊤ : ℕ∞) (lightlikeCurve lam) := by
    rw [← hr_eq, contDiff_pi]; intro i; rcases fin3_cases i with rfl | rfl | rfl
    · simpa only [lightConePolar_zero] using hψ_cd
    · simpa only [lightConePolar_one] using hψ_cd.mul hcos_cd
    · simpa only [lightConePolar_two] using hψ_cd.mul hsin_cd
  exact ⟨⟨hr_cd, hT_cd, hY_cd, contDiff_lightlikeCurvature hlam, hLC0,
    ⟨(1 / 2 : ℝ) • vec3 1 1 0, hAxis⟩⟩, hAxis⟩

/-- Parabolic Lorentz periodicity of the explicit global `μ = 0` soliton:
`r(s + T) = lightlikeRotMatrix (H(T)) *ᵥ r(s)` for all `s ∈ ℝ`, with `ω = H(T) > 0`. -/
theorem lightlikeCurve_add_period {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    lightlikeCurve lam (s + solitonPeriod (-√lam) 0 (√lam)) =
      (lightlikeRotMatrix (lightlikeIntegral lam (solitonPeriod (-√lam) 0 (√lam)))).mulVec
        (lightlikeCurve lam s) := by
  set T := solitonPeriod (-√lam) 0 (√lam)
  set ω := lightlikeIntegral lam T
  have hkg_per : lightlikeCurvature lam (s + T) = lightlikeCurvature lam s :=
    periodic_lightlikeCurvature hlam s
  have hdkg_per : deriv (lightlikeCurvature lam) (s + T) = deriv (lightlikeCurvature lam) s := by
    have h1 : HasDerivAt (fun t ↦ lightlikeCurvature lam (t + T))
        (deriv (lightlikeCurvature lam) (s + T)) s := by
      simpa [Function.comp_def] using
        ((contDiff_lightlikeCurvature hlam).differentiable (by simp) (s + T)).hasDerivAt.comp s
          ((hasDerivAt_id' s).add_const T)
    have h2 : HasDerivAt (fun t ↦ lightlikeCurvature lam (t + T))
        (deriv (lightlikeCurvature lam) s) s := by
      convert ((contDiff_lightlikeCurvature hlam).differentiable (by simp) s).hasDerivAt using 1
      ext t; exact periodic_lightlikeCurvature hlam t
    exact h1.unique h2
  have hH_per : lightlikeIntegral lam (s + T) = lightlikeIntegral lam s + ω :=
    lightlikeIntegral_add_period hlam s
  ext i
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp only [lightlikeRotMatrix_mulVec, lightlikeCurve_apply, vec3_zero, vec3_one, vec3_two,
      lightlikePsi_apply, hkg_per, hdkg_per, hH_per] <;> ring

/-- Integral identity on `[0, T / 2)`:
`H(s) + (k_g)_s(s) / (λ k_g(s)) = (1 / 2) ∫₀ˢ (k_g(t))⁻¹ dt`. -/
theorem lightlikeIntegral_add_deriv_div_eq_half_integral_inv {lam s : ℝ} (hlam : 0 < lam)
    (hs0 : 0 ≤ s) (hsT : s < solitonPeriod (-√lam) 0 (√lam) / 2) :
    lightlikeIntegral lam s +
        deriv (lightlikeCurvature lam) s / (lam * lightlikeCurvature lam s) =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..s, (lightlikeCurvature lam t)⁻¹ := by
  have hkg_neg : ∀ t ∈ Icc (0 : ℝ) s, lightlikeCurvature lam t < 0 := fun t ht ↦
    lightlikeCurvature_neg_on_half_period hlam ht.1 (lt_of_le_of_lt ht.2 hsT)
  let F : ℝ → ℝ := fun t ↦
    lightlikeIntegral lam t + deriv (lightlikeCurvature lam) t / (lam * lightlikeCurvature lam t)
  have hF_d : ∀ t ∈ uIcc (0 : ℝ) s,
      HasDerivAt F ((1 / 2 : ℝ) * (lightlikeCurvature lam t)⁻¹) t := by
    intro t ht; rw [uIcc_of_le hs0] at ht
    have hk_ne : lightlikeCurvature lam t ≠ 0 := (hkg_neg t ht).ne
    have hkg_d := ((contDiff_lightlikeCurvature hlam).differentiable (by simp) t).hasDerivAt
    have hq := (hasDerivAt_deriv_lightlikeCurvature hlam t).div (hkg_d.const_mul lam)
      (mul_ne_zero hlam.ne' hk_ne)
    convert (hasDerivAt_lightlikeIntegral hlam t).add hq using 1
    have hode1 := (satisfiesSolitonCurvatureODE_iff.mp
      (satisfiesSolitonCurvatureODE_lightlikeCurvature hlam)).2.2 t
    field_simp [hlam.ne', hk_ne]; linear_combination 2 * hode1
  have hcont : ContinuousOn (fun t ↦ (1 / 2 : ℝ) * (lightlikeCurvature lam t)⁻¹) (uIcc 0 s) := by
    rw [uIcc_of_le hs0]
    exact continuousOn_const.mul ((contDiff_lightlikeCurvature hlam).continuous.continuousOn.inv₀
      fun t ht ↦ (hkg_neg t ht).ne)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_d hcont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hftc
  have hF0 : F 0 = 0 := by simp [F, lightlikeIntegral_zero, deriv_lightlikeCurvature_zero hlam]
  linarith

/-- Remark 4.13 (first explicit formula, for `0 ≤ s < T / 2`):
`ψ(s) = -(1 + (1 / 4) (∫₀ˢ (k_g(t))⁻¹ dt)²) k_g(s)`. -/
theorem lightlikePsi_eq_integral_inv_kg {lam s : ℝ} (hlam : 0 < lam)
    (hs0 : 0 ≤ s) (hsT : s < solitonPeriod (-√lam) 0 (√lam) / 2) :
    lightlikePsi lam s =
      -(1 + (1 / 4 : ℝ) * (∫ t in (0 : ℝ)..s, (lightlikeCurvature lam t)⁻¹) ^ 2) *
        lightlikeCurvature lam s := by
  rw [lightlikePsi_eq_of_ne_zero hlam (lightlikeCurvature_neg_on_half_period hlam hs0 hsT).ne,
    lightlikeIntegral_add_deriv_div_eq_half_integral_inv hlam hs0 hsT]; ring

private lemma lightlike_jacobi_params {lam : ℝ} (hlam : 0 < lam) :
    √((0 - -√lam) / (√lam - -√lam)) = √(1 / 2) ∧
      √(√lam - -√lam) / 2 = √(√lam) / √2 ∧
      √(√lam) / √2 = √(2 * √lam) / 2 := by
  have hrt : 0 < √lam := sqrt_pos.mpr hlam
  have h1 : √((0 - -√lam) / (√lam - -√lam)) = √(1 / 2) := by
    congr 1; field_simp [hrt.ne']; ring
  have h3 : √(√lam) / √2 = √(2 * √lam) / 2 := by
    have hpos1 : 0 < √(√lam) / √2 := by positivity
    have hpos2 : 0 < √(2 * √lam) / 2 := by positivity
    have hsq : (√(√lam) / √2) ^ 2 = (√(2 * √lam) / 2) ^ 2 := by
      rw [div_pow, div_pow, sq_sqrt hrt.le, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * √lam)]; ring
    nlinarith
  exact ⟨h1, by rw [h3]; congr 2; ring, h3⟩

private lemma hasDerivAt_legendrePi_one {k φ : ℝ} (hk : k ^ 2 < 1)
    (hφ : φ ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (fun ψ ↦ legendrePi ψ k 1)
      ((1 - 1 * sin φ ^ 2)⁻¹ * (1 - k ^ 2 * sin φ ^ 2) ^ (-1 / 2 : ℝ)) φ := by
  let g : ℝ → ℝ := fun θ ↦ (1 - 1 * sin θ ^ 2)⁻¹ * (1 - k ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ)
  have h1 : ContinuousOn (fun θ ↦ (1 - 1 * sin θ ^ 2)⁻¹) (Ioo (-(π / 2)) (π / 2)) :=
    (continuousOn_const.sub (continuousOn_const.mul (continuous_sin.pow 2).continuousOn)).inv₀
      fun θ hθ ↦ by
        change 1 - 1 * sin θ ^ 2 ≠ 0
        have hsq : 1 - 1 * sin θ ^ 2 = cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
        rw [hsq]; exact pow_ne_zero 2 (cos_pos_of_mem_Ioo hθ).ne'
  have hcontOn : ContinuousOn g (Ioo (-(π / 2)) (π / 2)) :=
    h1.mul (continuous_legendreF_integrand hk).continuousOn
  have hsub : uIcc (0 : ℝ) φ ⊆ Ioo (-(π / 2)) (π / 2) := fun θ hθ ↦ by
    rcases le_total 0 φ with h0 | h0
    · rw [uIcc_of_le h0] at hθ; exact ⟨by linarith [hφ.1, hθ.1, pi_pos], lt_of_le_of_lt hθ.2 hφ.2⟩
    · rw [uIcc_of_ge h0] at hθ; exact ⟨lt_of_lt_of_le hφ.1 hθ.1, by linarith [hφ.2, hθ.2, pi_pos]⟩
  convert intervalIntegral.integral_hasDerivAt_right (hcontOn.mono hsub).intervalIntegrable
    (hcontOn.stronglyMeasurableAtFilter isOpen_Ioo φ hφ)
    (hcontOn.continuousAt (isOpen_Ioo.mem_nhds hφ)) using 1
  ext ψ; exact legendrePi_def ψ k 1

/-- Elliptic integral of the third kind evaluation on `[0, T / 2)`:
`∫₀ˢ (k_g(t))⁻¹ dt = (2 / ((-√λ) √(2 √λ))) Π(am((√(√λ) / √2) s, √(1/2)), √(1/2), 1)`. -/
theorem integral_inv_lightlikeCurvature_eq_legendrePi {lam s : ℝ} (hlam : 0 < lam)
    (hs0 : 0 ≤ s) (hsT : s < solitonPeriod (-√lam) 0 (√lam) / 2) :
    ∫ t in (0 : ℝ)..s, (lightlikeCurvature lam t)⁻¹ =
      (2 / ((-√lam) * √(2 * √lam))) *
        legendrePi (jacobiAm (√(1 / 2)) (√(√lam) / √2 * s)) (√(1 / 2)) 1 := by
  set k := √(1 / 2 : ℝ)
  set α := √(√lam) / √2
  have hrt : 0 < √lam := sqrt_pos.mpr hlam
  have hk_lt : k ^ 2 < 1 := by rw [sq_sqrt (by norm_num)]; norm_num
  have hα_pos : 0 < α := by positivity
  obtain ⟨hmod_eq, hfreq_eq, hα_eq⟩ := lightlike_jacobi_params hlam
  have hαT : α * (solitonPeriod (-√lam) 0 (√lam) / 2) = legendreK k := by
    rw [solitonPeriod_apply, hmod_eq, show √lam - -√lam = 2 * √lam by ring,
      show α = √(2 * √lam) / 2 from hα_eq]
    have h2 : 0 < √(2 * √lam) := by positivity
    field_simp; ring
  have ham_mem : ∀ t ∈ Icc (0 : ℝ) s, jacobiAm k (α * t) ∈ Ioo (-(π / 2)) (π / 2) := fun t ht ↦
    ⟨by have h0 : 0 ≤ jacobiAm k (α * t) := by
          rw [← jacobiAm_zero k]; exact (strictMono_jacobiAm k).monotone (mul_nonneg hα_pos.le ht.1)
        linarith [pi_pos],
     by rw [← jacobiAm_legendreK hk_lt, ← hαT]
        exact strictMono_jacobiAm k (mul_lt_mul_of_pos_left (lt_of_le_of_lt ht.2 hsT) hα_pos)⟩
  let G : ℝ → ℝ := fun t ↦ (2 / ((-√lam) * √(2 * √lam))) * legendrePi (jacobiAm k (α * t)) k 1
  have hG_d : ∀ t ∈ uIcc (0 : ℝ) s, HasDerivAt G ((lightlikeCurvature lam t)⁻¹) t := by
    intro t ht; rw [uIcc_of_le hs0] at ht
    have ham_d : HasDerivAt (fun u ↦ jacobiAm k (α * u)) (jacobiDn k (α * t) * α) t :=
      (hasDerivAt_jacobiAm hk_lt (α * t)).comp t (by simpa using (hasDerivAt_id' t).const_mul α)
    convert (((hasDerivAt_legendrePi_one hk_lt (ham_mem t ht)).comp t ham_d).const_mul
      (2 / ((-√lam) * √(2 * √lam)))) using 1
    · rfl
    · rw [lightlikeCurvature_apply, jacobiSolitonCurvature_apply, hmod_eq, hfreq_eq,
        show (1 - k ^ 2 * sin (jacobiAm k (α * t)) ^ 2) ^ (-1 / 2 : ℝ) = (jacobiDn k (α * t))⁻¹ by
          rw [legendreF_integrand_eq_inv_sqrt, ← jacobiSn_def, ← jacobiDn_def],
        ← jacobiSn_def, show -√lam + (0 - -√lam) * jacobiSn k (α * t) ^ 2 =
          (-√lam) * (1 - jacobiSn k (α * t) ^ 2) by ring]
      have hdn_ne : jacobiDn k (α * t) ≠ 0 := (jacobiDn_pos hk_lt (α * t)).ne'
      have h2 : √(2 * √lam) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
      have h1sn : 1 - jacobiSn k (α * t) ^ 2 ≠ 0 := by
        have hsq : 1 - jacobiSn k (α * t) ^ 2 = cos (jacobiAm k (α * t)) ^ 2 := by
          rw [jacobiSn_def]; linarith [sin_sq_add_cos_sq (jacobiAm k (α * t))]
        rw [hsq]; exact pow_ne_zero 2 (cos_pos_of_mem_Ioo (ham_mem t ht)).ne'
      rw [show √(√lam) / √2 * t = α * t from rfl, show α = √(2 * √lam) / 2 from hα_eq]
      field_simp
      rw [mul_comm (1 - _),
        div_mul_cancel_left₀ (by
          convert hdn_ne using 2
          rw [show α = √(2 * √lam) / 2 from hα_eq, mul_comm 2]; ring), one_div]
  have hcont : ContinuousOn (fun t ↦ (lightlikeCurvature lam t)⁻¹) (uIcc 0 s) := by
    rw [uIcc_of_le hs0]
    exact (contDiff_lightlikeCurvature hlam).continuous.continuousOn.inv₀
      fun t ht ↦ (lightlikeCurvature_neg_on_half_period hlam ht.1 (lt_of_le_of_lt ht.2 hsT)).ne
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_d hcont.intervalIntegrable
  have hG0 : G 0 = 0 := by simp [G, jacobiAm_zero, legendrePi_zero]
  rw [hG0, sub_zero] at hftc; exact hftc

/-- Remark 4.13 (`Π` formula for `0 ≤ s < T / 2`, with `x₁ = -√λ`):
`ψ(s) = -(1 - (1 / (2 x₁³)) Π(am((√(-x₁) / √2) s, √(1/2)), √(1/2), 1)²) * x₁ (1 - sn²(...))`. -/
theorem lightlikePsi_eq_legendrePi {lam s : ℝ} (hlam : 0 < lam)
    (hs0 : 0 ≤ s) (hsT : s < solitonPeriod (-√lam) 0 (√lam) / 2) :
    let x₁ := -√lam
    lightlikePsi lam s =
      -(1 - 1 / (2 * x₁ ^ 3) *
          legendrePi (jacobiAm (√(1 / 2)) (√(-x₁) / √2 * s)) (√(1 / 2)) 1 ^ 2) *
        (x₁ * (1 - jacobiSn (√(1 / 2)) (√(-x₁) / √2 * s) ^ 2)) := by
  intro x₁
  have hrt : 0 < √lam := sqrt_pos.mpr hlam
  obtain ⟨hmod_eq, hfreq_eq, _⟩ := lightlike_jacobi_params hlam
  have hneg : -x₁ = √lam := by simp [x₁]
  have hkg_eq : lightlikeCurvature lam s =
      x₁ * (1 - jacobiSn (√(1 / 2)) (√(-x₁) / √2 * s) ^ 2) := by
    rw [lightlikeCurvature_apply, jacobiSolitonCurvature_apply, hmod_eq, hfreq_eq]
    simp only [x₁, neg_neg]; ring
  rw [lightlikePsi_eq_integral_inv_kg hlam hs0 hsT,
    integral_inv_lightlikeCurvature_eq_legendrePi hlam hs0 hsT, hkg_eq, hneg]
  have hcoeff : (1 / 4 : ℝ) * (2 / ((-√lam) * √(2 * √lam))) ^ 2 = -(1 / (2 * x₁ ^ 3)) := by
    simp only [x₁]; rw [div_pow, mul_pow, sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * √lam)]
    field_simp; ring
  rw [mul_pow, ← mul_assoc (1 / 4 : ℝ), hcoeff]; ring

end Papers.arxiv_2502_06035
