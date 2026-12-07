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

public import Papers.arxiv_2502_06035.LightlikeSolitons
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Asymptotic Bounds and Angular Cycles of Light-Like Solitons on the Light-Cone

This module formalizes Proposition 4.14 and Corollary 4.15 in Section 4.2 of the source paper on
solitons rotating around a light-like
axis on the Minkowski light-cone `LC*`, under standard Lean axioms.

## Main declarations

* Parabolic rotation iteration and classification: `lightlike_rot_iterate`,
  `lightlike_psi_add_nat_mul_period`, `spacelikeRotMatrix_conj_lightlikeRotMatrix`,
  `lightlike_periodic_soliton_rotation`.
* Proposition 4.14: `lightlike_soliton_psi_unbounded_and_sInf_zero`,
  `lightlike_periodic_soliton_unbounded_and_sInf_zero`, `lightlikePsi_unbounded_and_sInf_zero`.
* Corollary 4.15: `lightlike_soliton_angle_cycle_trig`,
  `lightlike_soliton_angle_cycle_bounds_and_limit`, `lightlike_periodic_soliton_cor_4_11`,
  `lightlikeTheta_cor_4_11`.

## Source correspondence

* `cfc250204.tex` (`arXiv:2502.06035v1`): Section 4.2,
  Proposition 4.14, and Corollary 4.15.
-/

public section

namespace Papers.arxiv_2502_06035

open Filter Matrix MeasureTheory Real Set TauCeti.Real
open scoped ContDiff Interval Topology

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

private lemma cos_eq_one_of_mul_zero {c p : ℝ} (hp : 0 < p) (h : (1 - c) * p = 0) : c = 1 :=
  (mul_eq_zero.mp h).elim (fun h1 ↦ by linarith) (fun h2 ↦ absurd h2 hp.ne')

/-! ### 4. Proposition 4.14 -/

/-- Iterated parabolic Lorentz rotation along `r(s + T) = lightlikeRotMatrix rot *ᵥ r(s)`:
`r(s + n T) = lightlikeRotMatrix (n * rot) *ᵥ r(s)` for all `n : ℕ`. -/
theorem lightlike_rot_iterate {r : ℝ → Fin 3 → ℝ} {T rot : ℝ}
    (hrot : ∀ s, r (s + T) = (lightlikeRotMatrix rot).mulVec (r s)) (n : ℕ) (s : ℝ) :
    r (s + n * T) = (lightlikeRotMatrix (n * rot)).mulVec (r s) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show s + ((k + 1 : ℕ) : ℝ) * T = (s + k * T) + T by push_cast; ring,
      hrot, ih, lightlikeRotMatrix_mulVec_mulVec]
    congr 2; push_cast; ring

/-- Radial transformation law over `n` parabolic rotation cycles:
`ψ(s + n T) = (1 + (n * rot)² / 2 - (n * rot)² / 2 cos θ(s) + (n * rot) sin θ(s)) ψ(s)`. -/
theorem lightlike_psi_add_nat_mul_period {r : ℝ → Fin 3 → ℝ} {ψ θ : ℝ → ℝ} {T rot : ℝ}
    (hLift : HasPolarLift r ψ θ)
    (hrot : ∀ s, r (s + T) = (lightlikeRotMatrix rot).mulVec (r s)) (n : ℕ) (s : ℝ) :
    ψ (s + n * T) =
      (1 + (n * rot) ^ 2 / 2 - (n * rot) ^ 2 / 2 * cos (θ s) + (n * rot) * sin (θ s)) * ψ s := by
  have h0 := congrFun (lightlike_rot_iterate hrot n s) 0
  rw [hLift.eq_polar (s + n * T), hLift.eq_polar s, lightlikeRotMatrix_mulVec] at h0
  simp only [lightConePolar_zero, lightConePolar_one, lightConePolar_two, vec3_zero] at h0; linarith

/-- Conjugation law `spacelikeRotMatrix (-w) * lightlikeRotMatrix rot * spacelikeRotMatrix w =
lightlikeRotMatrix (exp (-w) * rot)`. -/
theorem spacelikeRotMatrix_conj_lightlikeRotMatrix (w rot : ℝ) :
    spacelikeRotMatrix (-w) * lightlikeRotMatrix rot * spacelikeRotMatrix w =
      lightlikeRotMatrix (exp (-w) * rot) := by
  have hexp : cosh w - sinh w = exp (-w) := by rw [cosh_eq, sinh_eq]; ring
  have hc2 : cosh w ^ 2 = 1 + sinh w ^ 2 := by linarith [cosh_sq_sub_sinh_sq w]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, spacelikeRotMatrix_def,
      lightlikeRotMatrix_def, Matrix.of_apply, cosh_neg, sinh_neg] <;>
    (try rw [← hexp]) <;> ring_nf <;> simp only [hc2] <;> ring

/-- Classification and exact parabolic rotation parameter for any non-constant periodic soliton
rotating around the light-like axis `(1, 1, 0)`: every such soliton has curvature parameter
`λ > 0`, shifts by `lightlikeRotMatrix ((2 / b) * H(T))` over one curvature period `T`, and
satisfies `rot = (2 / b) * H(T) > 0`. -/
theorem lightlike_periodic_soliton_rotation {r T Y : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ} {b P : ℝ}
    (hb : 0 < b) (hP : 0 < P) (hLift : HasPolarLift r ψ θ) (hLC : HasLightConeFrenet r T Y kg)
    (hCD : ContDiff ℝ 3 kg) (hper : Function.Periodic kg P) (hnc : ¬ ∃ a, ∀ s, kg s = a)
    (hAxis : ∀ s, deriv kg s • r s - kg s • T s = lorentzCross3 (b⁻¹ • vec3 1 1 0) (r s)) :
    ∃ (lam s₀ : ℝ), 0 < lam ∧
      (∀ s, kg s = lightlikeCurvature lam (s - s₀)) ∧
      let T₀ := solitonPeriod (-√lam) 0 (√lam)
      let rot := (2 / b) * lightlikeIntegral lam T₀
      0 < rot ∧ ∀ s, r (s + T₀) = (lightlikeRotMatrix rot).mulVec (r s) := by
  obtain ⟨⟨lam, hODE⟩, hprof⟩ := lightlike_soliton_mu_zero_and_profile hb hLift hLC hCD hAxis
  obtain ⟨hroots, s₀, hs₀⟩ := exists_translate_jacobiSolitonCurvature_of_periodic hODE hP hper hnc
  have hlam : 0 < lam := (hasThreeRealCubicRoots_iff_disc.mp hroots).1
  obtain ⟨hr1, hr2, hr3⟩ := cubicRoot_of_mu_zero hroots
  have hkg_eq : ∀ s, kg s = lightlikeCurvature lam (s - s₀) := fun s ↦ by
    rw [hs₀ s, hr1, hr2, hr3, lightlikeCurvature_apply]
  refine ⟨lam, s₀, hlam, hkg_eq, ?_⟩
  set T₀ := solitonPeriod (-√lam) 0 (√lam)
  set ω₀ := lightlikeIntegral lam T₀
  have hω₀ : 0 < ω₀ := lightlikeIntegral_period_pos hlam
  refine ⟨mul_pos (div_pos two_pos hb) hω₀, ?_⟩
  let r₁ : ℝ → Fin 3 → ℝ := fun t ↦ r (t + s₀)
  let T₁ : ℝ → Fin 3 → ℝ := fun t ↦ T (t + s₀)
  let Y₁ : ℝ → Fin 3 → ℝ := fun t ↦ Y (t + s₀)
  have hsh : ∀ {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ} {t : ℝ},
      HasDerivAt f f' (t + s₀) → HasDerivAt (fun u ↦ f (u + s₀)) f' t := fun {_ _ t} h ↦ by
    simpa [Function.comp_def] using h.scomp t ((hasDerivAt_id' t).add_const s₀)
  have hLC₁ : HasLightConeFrenet r₁ T₁ Y₁ (lightlikeCurvature lam) :=
    { mem_rightLightCone := fun t ↦ hLC.mem_rightLightCone (t + s₀)
      inner_T_self := fun t ↦ hLC.inner_T_self (t + s₀)
      inner_Y_self := fun t ↦ hLC.inner_Y_self (t + s₀)
      inner_r_T := fun t ↦ hLC.inner_r_T (t + s₀)
      inner_T_Y := fun t ↦ hLC.inner_T_Y (t + s₀)
      inner_r_Y := fun t ↦ hLC.inner_r_Y (t + s₀)
      hasDerivAt_r := fun t ↦ hsh (hLC.hasDerivAt_r (t + s₀))
      hasDerivAt_T := fun t ↦ by
        have h := hLC.hasDerivAt_T (t + s₀); rw [hkg_eq, add_sub_cancel_right] at h; exact hsh h
      hasDerivAt_Y := fun t ↦ by
        have h := hLC.hasDerivAt_Y (t + s₀); rw [hkg_eq, add_sub_cancel_right] at h; exact hsh h }
  set w := Real.log (b / 2)
  have hew : cosh w + sinh w = b / 2 := by
    rw [cosh_eq, sinh_eq, show (exp w + exp (-w)) / 2 + (exp w - exp (-w)) / 2 = exp w by ring,
      exp_log (div_pos hb zero_lt_two)]
  have hSw := isProperOrthochronousLorentz_spacelikeRotMatrix w
  have hSw_axis : (spacelikeRotMatrix w).mulVec (b⁻¹ • vec3 1 1 0) = (1 / 2 : ℝ) • vec3 1 1 0 := by
    rw [Matrix.mulVec_smul, spacelikeRotMatrix_mulVec]
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [Pi.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two]
    · rw [show b⁻¹ * (cosh w * 1 + sinh w * 1) = b⁻¹ * (cosh w + sinh w) by ring, hew]
      field_simp
    · rw [show b⁻¹ * (sinh w * 1 + cosh w * 1) = b⁻¹ * (cosh w + sinh w) by ring, hew]
      field_simp
    · ring
  let r₂ : ℝ → Fin 3 → ℝ := fun t ↦ (spacelikeRotMatrix w).mulVec (r₁ t)
  let T₂ : ℝ → Fin 3 → ℝ := fun t ↦ (spacelikeRotMatrix w).mulVec (T₁ t)
  have hLC₂ := hSw.hasLightConeFrenet hLC₁
  have hAxis₂ : ∀ t, deriv (lightlikeCurvature lam) t • r₂ t - lightlikeCurvature lam t • T₂ t =
      lorentzCross3 ((1 / 2 : ℝ) • vec3 1 1 0) (r₂ t) := fun t ↦ by
    have h1 : HasDerivAt (fun u ↦ kg (u + s₀)) (deriv kg (t + s₀)) t := by
      simpa [Function.comp_def] using
        ((hCD.differentiable (by norm_num) (t + s₀)).hasDerivAt).comp t
          ((hasDerivAt_id' t).add_const s₀)
    have h2 : HasDerivAt (fun u ↦ kg (u + s₀)) (deriv (lightlikeCurvature lam) t) t := by
      convert ((contDiff_lightlikeCurvature hlam).differentiable (by simp) t).hasDerivAt using 1
      ext u; rw [hkg_eq (u + s₀), add_sub_cancel_right]
    have hA := hSw.soliton_axis (v := b⁻¹ • vec3 1 1 0) hAxis (t + s₀)
    rwa [hSw_axis, h1.unique h2, hkg_eq (t + s₀), add_sub_cancel_right] at hA
  have hr₂_diff : r₂ 0 0 - r₂ 0 1 = 2 * √lam := by
    have hp := hprof s₀; rw [hkg_eq s₀, sub_self, lightlikeCurvature_zero] at hp
    have h01 : r₁ 0 0 - r₁ 0 1 = b * √lam := by
      simp only [r₁, zero_add, hLift.eq_polar s₀, lightConePolar_zero, lightConePolar_one]; linarith
    have hew' : cosh w - sinh w = (b / 2)⁻¹ := by
      rw [cosh_eq, sinh_eq, show (exp w + exp (-w)) / 2 - (exp w - exp (-w)) / 2 = exp (-w) by ring,
        exp_neg, exp_log (div_pos hb zero_lt_two)]
    simp only [r₂, spacelikeRotMatrix_mulVec, vec3_zero, vec3_one]
    rw [show (cosh w * r₁ 0 0 + sinh w * r₁ 0 1) - (sinh w * r₁ 0 0 + cosh w * r₁ 0 1) =
        (cosh w - sinh w) * (r₁ 0 0 - r₁ 0 1) by ring, hew', h01]; field_simp
  set u := -(r₂ 0 2) / (2 * √lam)
  have hLu := isProperOrthochronousLorentz_lightlikeRotMatrix u
  let M : Matrix (Fin 3) (Fin 3) ℝ := lightlikeRotMatrix u * spacelikeRotMatrix w
  let r₃ : ℝ → Fin 3 → ℝ := fun t ↦ (lightlikeRotMatrix u).mulVec (r₂ t)
  let T₃ : ℝ → Fin 3 → ℝ := fun t ↦ (lightlikeRotMatrix u).mulVec (T₂ t)
  have hLC₃ := hLu.hasLightConeFrenet hLC₂
  have hAxis₃ : ∀ t, deriv (lightlikeCurvature lam) t • r₃ t - lightlikeCurvature lam t • T₃ t =
      lorentzCross3 ((1 / 2 : ℝ) • vec3 1 1 0) (r₃ t) := fun t ↦ by
    have h := hLu.soliton_axis hAxis₂ t
    rwa [Matrix.mulVec_smul, lightlikeRotMatrix_mulVec_axis] at h
  have hrt : 0 < √lam := sqrt_pos.mpr hlam
  have hr₃0 : r₃ 0 = lightlikeCurve lam 0 := by
    have hr3_2 : r₃ 0 2 = 0 := by
      simp only [r₃, lightlikeRotMatrix_mulVec, vec3_two, u]
      rw [show -(r₂ 0 2) / (2 * √lam) * r₂ 0 0 - -(r₂ 0 2) / (2 * √lam) * r₂ 0 1 =
          -(r₂ 0 2) / (2 * √lam) * (r₂ 0 0 - r₂ 0 1) by ring, hr₂_diff]; field_simp; ring
    have hr3_diff : r₃ 0 0 - r₃ 0 1 = 2 * √lam := by
      simp only [r₃, lightlikeRotMatrix_mulVec, vec3_zero, vec3_one]; linarith [hr₂_diff]
    have hnull0 := (mem_rightLightCone_iff.mp (hLC₃.mem_rightLightCone 0)).2
    rw [lorentzInner3_apply] at hnull0
    have hnull : -(r₃ 0 0 * r₃ 0 0) + r₃ 0 1 * r₃ 0 1 + r₃ 0 2 * r₃ 0 2 = 0 := by
      simpa only [r₃, r₂, neg_mul] using hnull0
    rw [hr3_2] at hnull
    have hsum : r₃ 0 0 + r₃ 0 1 = 0 :=
      (mul_eq_zero.mp (by linarith : (r₃ 0 0 - r₃ 0 1) * (r₃ 0 0 + r₃ 0 1) = 0)).resolve_left
        (by rw [hr3_diff]; positivity)
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [lightlikeCurve_apply, vec3_zero, vec3_one, vec3_two, lightlikePsi_zero hlam,
        lightlikeCurvature_zero, deriv_lightlikeCurvature_zero hlam, lightlikeIntegral_zero]
    · linarith
    · linarith
    · rw [hr3_2]; ring
  obtain ⟨hSol_exp, hAxis_exp⟩ := isLightConeSolitonCurve_lightlikeCurve hlam
  let T_exp : ℝ → Fin 3 → ℝ := fun s ↦
    vec3 (deriv (lightlikePsi lam) s)
      (deriv (lightlikePsi lam) s * cos (lightlikeTheta lam s) - sin (lightlikeTheta lam s))
      (deriv (lightlikePsi lam) s * sin (lightlikeTheta lam s) + cos (lightlikeTheta lam s))
  let Y_exp : ℝ → Fin 3 → ℝ := fun s ↦
    (2 * lightlikePsi lam s)⁻¹ •
      vec3 (-(1 + deriv (lightlikePsi lam) s ^ 2))
        ((1 - deriv (lightlikePsi lam) s ^ 2) * cos (lightlikeTheta lam s) +
          2 * deriv (lightlikePsi lam) s * sin (lightlikeTheta lam s))
        (-(2 * deriv (lightlikePsi lam) s) * cos (lightlikeTheta lam s) +
          (1 - deriv (lightlikePsi lam) s ^ 2) * sin (lightlikeTheta lam s))
  have hT₃0 : T₃ 0 = T_exp 0 := by
    have h1 := hAxis₃ 0; have h2 := hAxis_exp 0
    rw [hr₃0, deriv_lightlikeCurvature_zero hlam, lightlikeCurvature_zero] at h1
    rw [deriv_lightlikeCurvature_zero hlam, lightlikeCurvature_zero] at h2
    have hsm : √lam • T₃ 0 = √lam • T_exp 0 := by
      rw [show √lam • T₃ 0 = lorentzCross3 ((1 / 2 : ℝ) • vec3 1 1 0) (lightlikeCurve lam 0) by
        simpa using h1]; symm; simpa [T_exp] using h2
    ext i; exact mul_left_cancel₀ hrt.ne' (congrFun hsm i)
  have hY₃0 : (lightlikeRotMatrix u).mulVec ((spacelikeRotMatrix w).mulVec (Y₁ 0)) = Y_exp 0 := by
    refine (existsUnique_lightConeNullNormal (hLC₃.mem_rightLightCone 0)
      (hLC₃.inner_T_self 0) (hLC₃.inner_r_T 0)).unique
      ⟨hLC₃.inner_Y_self 0, hLC₃.inner_T_Y 0, hLC₃.inner_r_Y 0⟩ ?_
    change lorentzInner3 (Y_exp 0) (Y_exp 0) = 0 ∧
      lorentzInner3 (T₃ 0) (Y_exp 0) = 0 ∧ lorentzInner3 (r₃ 0) (Y_exp 0) = 1
    rw [hr₃0, hT₃0]
    exact ⟨hSol_exp.frenet.inner_Y_self 0, hSol_exp.frenet.inner_T_Y 0, hSol_exp.frenet.inner_r_Y 0⟩
  obtain ⟨hr₃_eq, _, _⟩ := hasLightConeFrenet_unique hLC₃ hSol_exp.frenet
    (contDiff_lightlikeCurvature hlam).continuous hr₃0 hT₃0 hY₃0
  intro s
  have hMr : ∀ t, M.mulVec (r₁ t) = lightlikeCurve lam t := fun t ↦ by
    rw [← Matrix.mulVec_mulVec]; exact congrFun hr₃_eq t
  let Minv : Matrix (Fin 3) (Fin 3) ℝ := spacelikeRotMatrix (-w) * lightlikeRotMatrix (-u)
  have hMinvM : Minv * M = 1 := by
    simp only [Minv, M, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (lightlikeRotMatrix (-u)), lightlikeRotMatrix_mul, neg_add_cancel,
      lightlikeRotMatrix_zero, Matrix.one_mul, spacelikeRotMatrix_mul, neg_add_cancel,
      spacelikeRotMatrix_zero]
  have hconj : Minv * lightlikeRotMatrix ω₀ * M = lightlikeRotMatrix ((2 / b) * ω₀) := by
    have hmid : lightlikeRotMatrix (-u) * lightlikeRotMatrix ω₀ * lightlikeRotMatrix u =
        lightlikeRotMatrix ω₀ := by
      rw [lightlikeRotMatrix_mul, lightlikeRotMatrix_mul, show -u + ω₀ + u = ω₀ by ring]
    calc Minv * lightlikeRotMatrix ω₀ * M
        = spacelikeRotMatrix (-w) *
            (lightlikeRotMatrix (-u) * lightlikeRotMatrix ω₀ * lightlikeRotMatrix u) *
            spacelikeRotMatrix w := by simp [Minv, M, Matrix.mul_assoc]
      _ = lightlikeRotMatrix (exp (-w) * ω₀) := by
            rw [hmid, spacelikeRotMatrix_conj_lightlikeRotMatrix]
      _ = lightlikeRotMatrix ((2 / b) * ω₀) := by
            congr 1; rw [exp_neg, exp_log (div_pos hb zero_lt_two)]; field_simp
  have hr_from : ∀ t, r₁ t = Minv.mulVec (lightlikeCurve lam t) := fun t ↦ by
    rw [← hMr t, Matrix.mulVec_mulVec, hMinvM, Matrix.one_mulVec]
  calc r (s + T₀) = r₁ (s - s₀ + T₀) := by simp only [r₁]; congr 1; ring
    _ = Minv.mulVec (lightlikeCurve lam (s - s₀ + T₀)) := hr_from (s - s₀ + T₀)
    _ = Minv.mulVec ((lightlikeRotMatrix ω₀).mulVec (M.mulVec (r₁ (s - s₀)))) := by
          rw [lightlikeCurve_add_period hlam, ← hMr (s - s₀)]
    _ = (lightlikeRotMatrix ((2 / b) * ω₀)).mulVec (r s) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hconj]
          simp only [r₁, sub_add_cancel]

/-- Proposition 4.14 (`prop-b-lignt`, abstract parabolic-rotation form): for any
light-cone curve with polar lift `(ψ, θ)` and nontrivial parabolic rotation symmetry
`r(s + T) = lightlikeRotMatrix rot *ᵥ r(s)` (`rot ≠ 0`) whose angle attains both `cos θ = 1` and
`cos θ ≠ 1`, the radial profile `ψ` is unbounded above and satisfies `sInf (Set.range ψ) = 0`. -/
theorem lightlike_soliton_psi_unbounded_and_sInf_zero {r : ℝ → Fin 3 → ℝ} {ψ θ : ℝ → ℝ}
    {T rot : ℝ} (hLift : HasPolarLift r ψ θ) (hω : rot ≠ 0)
    (hrot : ∀ s, r (s + T) = (lightlikeRotMatrix rot).mulVec (r s))
    (hzero : ∃ s₁, cos (θ s₁) = 1) (hneg : ∃ s₀, cos (θ s₀) ≠ 1) :
    ¬ BddAbove (Set.range ψ) ∧ sInf (Set.range ψ) = 0 := by
  constructor
  · rcases hneg with ⟨s₀, hs₀⟩
    have h1c : 0 < 1 - cos (θ s₀) :=
      lt_of_le_of_ne (by linarith [cos_le_one (θ s₀)]) (Ne.symm (sub_ne_zero.mpr (Ne.symm hs₀)))
    have hlead : 0 < (1 - cos (θ s₀)) / 2 * rot ^ 2 := mul_pos (by linarith) (sq_pos_of_ne_zero hω)
    rintro ⟨M, hM⟩
    have hnat : ∀ n : ℕ,
        ((1 - cos (θ s₀)) / 2 * rot ^ 2 * (n : ℝ) ^ 2 + (rot * sin (θ s₀)) * (n : ℝ) + 1) *
          ψ s₀ ≤ M :=
      fun n ↦ by
        have hle : ψ (s₀ + n * T) ≤ M := hM ⟨s₀ + n * T, rfl⟩
        rw [lightlike_psi_add_nat_mul_period hLift hrot n s₀] at hle; linarith
    have htop : Tendsto (fun n : ℕ ↦
        ((1 - cos (θ s₀)) / 2 * rot ^ 2 * (n : ℝ) ^ 2 + (rot * sin (θ s₀)) * (n : ℝ) + 1) *
          ψ s₀)
        atTop atTop :=
      ((((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_atTop₀
          (((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hlead).atTop_add
            (tendsto_const_nhds (x := rot * sin (θ s₀))))).atTop_add
          (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const (hLift.ψ_pos s₀)).congr fun n ↦ by
        ring
    rcases (tendsto_atTop.mp htop (M + 1)).exists with ⟨n, hn⟩; linarith [hnat n]
  · refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (le_csInf ⟨ψ 0, 0, rfl⟩ (by rintro y ⟨s, rfl⟩; exact (hLift.ψ_pos s).le))
    rw [zero_add]
    rcases hzero with ⟨s₁, hs₁⟩
    have hsin₁ : sin (θ s₁) = 0 := by
      have hsq := sin_sq_add_cos_sq (θ s₁); rw [hs₁] at hsq; exact sq_eq_zero_iff.mp (by linarith)
    have hθ_mono : StrictMono θ := strictMono_of_deriv_pos fun s ↦ by
      rw [(hLift.hasDerivAt_θ s).deriv]; exact inv_pos.mpr (hLift.ψ_pos s)
    obtain ⟨sm, _, hsm_max⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by linarith : s₁ - 1 ≤ s₁ + 1)) hLift.contDiff_ψ.continuous.continuousOn
    set M := ψ sm
    set δ := min (θ s₁ - θ (s₁ - 1)) (θ (s₁ + 1) - θ s₁)
    have hδ_pos : 0 < δ := lt_min (sub_pos.mpr (hθ_mono (by linarith : s₁ - 1 < s₁)))
      (sub_pos.mpr (hθ_mono (by linarith : s₁ < s₁ + 1)))
    have hlim_ang : Tendsto (fun n : ℕ ↦ |(-arctan (2 / ((n : ℝ) * rot)))|) atTop (𝓝 0) := by
      have hfn : (fun n : ℕ ↦ |(n : ℝ) * rot|) = fun n : ℕ ↦ |rot| * (n : ℝ) := funext fun n ↦ by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n), mul_comm]
      have hmul : Tendsto (fun n : ℕ ↦ |(n : ℝ) * rot|) atTop atTop :=
        hfn ▸ tendsto_natCast_atTop_atTop.const_mul_atTop (abs_pos.mpr hω)
      have hdiv : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) * rot)) atTop (𝓝 0) := by
        have hnorm : (fun n : ℕ ↦ ‖2 / ((n : ℝ) * rot)‖) = fun n : ℕ ↦ 2 / |(n : ℝ) * rot| :=
          funext fun n ↦ by simp [Real.norm_eq_abs]
        rw [tendsto_zero_iff_norm_tendsto_zero, hnorm]
        exact tendsto_const_nhds.div_atTop hmul
      rw [← abs_zero]
      exact (continuous_abs.tendsto 0).comp
        (by simpa [arctan_zero] using ((continuous_arctan.tendsto 0).comp hdiv).neg)
    have hlim_val :
        Tendsto (fun n : ℕ ↦ (1 / (1 + ((n : ℝ) * rot) ^ 2 / 2)) * M) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ ↦ (rot ^ 2 / 2) * (n : ℝ) ^ 2) atTop atTop :=
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
      have hden : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) * rot) ^ 2 / 2) atTop atTop :=
        ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop hsq).congr fun n ↦ by ring
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden).mul_const M
    rcases (((tendsto_order.mp hlim_ang).2 δ hδ_pos).and
      ((tendsto_order.mp hlim_val).2 ε hε) |>.and (eventually_ge_atTop 1)).exists with
      ⟨n, ⟨hα_lt, hval_lt⟩, hn1⟩
    set u := (n : ℝ) * rot
    have hu_ne : u ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hω
    set α := -arctan (2 / u)
    have hα_mem : θ s₁ + α ∈ Icc (θ (s₁ - 1)) (θ (s₁ + 1)) := by
      rcases abs_lt.mp hα_lt with ⟨hlo, hhi⟩
      exact ⟨by linarith [min_le_left (θ s₁ - θ (s₁ - 1)) (θ (s₁ + 1) - θ s₁)],
        by linarith [min_le_right (θ s₁ - θ (s₁ - 1)) (θ (s₁ + 1) - θ s₁)]⟩
    obtain ⟨sn, hsn_mem, hθ_sn⟩ := intermediate_value_Icc (by linarith : s₁ - 1 ≤ s₁ + 1)
      hLift.contDiff_θ.continuous.continuousOn hα_mem
    have hcos_sn : cos (θ sn) = (√(1 + (2 / u) ^ 2))⁻¹ := by
      rw [hθ_sn, cos_add, hs₁, hsin₁, one_mul, zero_mul, sub_zero, cos_neg, cos_arctan]; ring
    have hsin_sn : sin (θ sn) = -(2 / u) / √(1 + (2 / u) ^ 2) := by
      rw [hθ_sn, sin_add, hs₁, hsin₁, zero_mul, zero_add, one_mul, sin_neg, sin_arctan]; ring
    have hsqrt_eq : √(1 + (2 / u) ^ 2) = √(u ^ 2 + 4) / |u| := by
      rw [show 1 + (2 / u) ^ 2 = (u ^ 2 + 4) / u ^ 2 by field_simp; ring,
        sqrt_div (by positivity), sqrt_sq_eq_abs]
    have hf_eq : 1 + u ^ 2 / 2 - u ^ 2 / 2 * cos (θ sn) + u * sin (θ sn) =
        1 / (1 + u ^ 2 / 2 + |u| / 2 * √(u ^ 2 + 4)) := by
      rw [hcos_sn, hsin_sn, hsqrt_eq]
      have hrad : 0 < √(u ^ 2 + 4) := sqrt_pos.mpr (by positivity)
      have habs : 0 < |u| := abs_pos.mpr hu_ne
      have hden : 0 < 1 + u ^ 2 / 2 + |u| / 2 * √(u ^ 2 + 4) := by positivity
      have hrad_sq : √(u ^ 2 + 4) ^ 2 = u ^ 2 + 4 := sq_sqrt (by positivity)
      have h1 : 1 + u ^ 2 / 2 - u ^ 2 / 2 * (√(u ^ 2 + 4) / |u|)⁻¹ +
          u * (-(2 / u) / (√(u ^ 2 + 4) / |u|)) = 1 + u ^ 2 / 2 - |u| / 2 * √(u ^ 2 + 4) := by
        field_simp [hu_ne, hrad.ne', habs.ne']
        nlinarith [hrad_sq, sq_abs u]
      rw [h1]
      have hprod : (1 + u ^ 2 / 2 - |u| / 2 * √(u ^ 2 + 4)) *
          (1 + u ^ 2 / 2 + |u| / 2 * √(u ^ 2 + 4)) = 1 := by
        rw [show (1 + u ^ 2 / 2 - |u| / 2 * √(u ^ 2 + 4)) *
              (1 + u ^ 2 / 2 + |u| / 2 * √(u ^ 2 + 4)) =
            (1 + u ^ 2 / 2) ^ 2 - (|u| ^ 2 / 4) * √(u ^ 2 + 4) ^ 2 by ring, sq_abs, hrad_sq]
        ring
      field_simp [hden.ne']; linarith
    have hf_le : 1 + u ^ 2 / 2 - u ^ 2 / 2 * cos (θ sn) + u * sin (θ sn) ≤ 1 / (1 + u ^ 2 / 2) := by
      rw [hf_eq]; exact one_div_le_one_div_of_le (by positivity)
        (le_add_of_nonneg_right (by positivity))
    have hψ_le : ψ (sn + n * T) ≤ (1 / (1 + u ^ 2 / 2)) * M := by
      rw [lightlike_psi_add_nat_mul_period hLift hrot n sn]
      exact mul_le_mul hf_le (hsm_max hsn_mem) (hLift.ψ_pos sn).le (by positivity)
    exact le_trans (csInf_le ⟨0, by rintro y ⟨s, rfl⟩; exact (hLift.ψ_pos s).le⟩ ⟨sn + n * T, rfl⟩)
      (le_trans hψ_le hval_lt.le)

/-- Proposition 4.14 for any non-constant periodic soliton rotating
around the light-like axis `(1, 1, 0)`: `ψ` is unbounded above and has infimum `0`. -/
theorem lightlike_periodic_soliton_unbounded_and_sInf_zero {r T Y : ℝ → Fin 3 → ℝ}
    {kg ψ θ : ℝ → ℝ} {b P : ℝ} (hb : 0 < b) (hP : 0 < P)
    (hLift : HasPolarLift r ψ θ) (hLC : HasLightConeFrenet r T Y kg)
    (hCD : ContDiff ℝ 3 kg) (hper : Function.Periodic kg P) (hnc : ¬ ∃ a, ∀ s, kg s = a)
    (hAxis : ∀ s, deriv kg s • r s - kg s • T s = lorentzCross3 (b⁻¹ • vec3 1 1 0) (r s)) :
    ¬ BddAbove (Set.range ψ) ∧ sInf (Set.range ψ) = 0 := by
  obtain ⟨_, hprof⟩ := lightlike_soliton_mu_zero_and_profile hb hLift hLC hCD hAxis
  obtain ⟨lam, s₀, hlam, hkg_eq, hω_pos, hrot⟩ :=
    lightlike_periodic_soliton_rotation hb hP hLift hLC hCD hper hnc hAxis
  set T₀ := solitonPeriod (-√lam) 0 (√lam)
  have hzero : ∃ s₁, cos (θ s₁) = 1 := by
    refine ⟨s₀ + T₀ / 2, cos_eq_one_of_mul_zero (hLift.ψ_pos (s₀ + T₀ / 2)) ?_⟩
    have hkg0 : kg (s₀ + T₀ / 2) = 0 := by
      rw [hkg_eq, add_sub_cancel_left, lightlikeCurvature_apply]
      exact jacobiSolitonCurvature_half_period (by linarith [sqrt_pos.mpr hlam]) (sqrt_pos.mpr hlam)
    have hp := hprof (s₀ + T₀ / 2); rw [hkg0, mul_zero] at hp; exact hp
  have hneg : ∃ s₁, cos (θ s₁) ≠ 1 := ⟨s₀, fun hc1 ↦ by
    have hp := hprof s₀; rw [hkg_eq s₀, sub_self, lightlikeCurvature_zero, hc1] at hp
    nlinarith [sqrt_pos.mpr hlam]⟩
  exact lightlike_soliton_psi_unbounded_and_sInf_zero hLift hω_pos.ne' hrot hzero hneg

/-- Proposition 4.14 specialized to the explicit global `μ = 0` soliton `lightlikePsi lam`. -/
theorem lightlikePsi_unbounded_and_sInf_zero {lam : ℝ} (hlam : 0 < lam) :
    ¬ BddAbove (Set.range (lightlikePsi lam)) ∧ sInf (Set.range (lightlikePsi lam)) = 0 := by
  set T₀ := solitonPeriod (-√lam) 0 (√lam)
  have hzero : ∃ s₁, cos (lightlikeTheta lam s₁) = 1 := by
    refine ⟨T₀ / 2, cos_eq_one_of_mul_zero (lightlikePsi_pos hlam (T₀ / 2)) ?_⟩
    have hp := lightlikePsi_mul_one_sub_cos hlam (T₀ / 2)
    have hkg0 : lightlikeCurvature lam (T₀ / 2) = 0 := by
      rw [lightlikeCurvature_apply]
      exact jacobiSolitonCurvature_half_period (by linarith [sqrt_pos.mpr hlam]) (sqrt_pos.mpr hlam)
    rw [hkg0, mul_zero] at hp; exact hp
  exact lightlike_soliton_psi_unbounded_and_sInf_zero (hasPolarLift_lightlikeCurve hlam)
    (lightlikeIntegral_period_pos hlam).ne' (lightlikeCurve_add_period hlam) hzero
    ⟨0, by rw [lightlikeTheta_zero, cos_pi]; norm_num⟩

/-! ### 5. Corollary 4.15 -/

/-- Trigonometric values of `θ(n T)` when `θ(0) = π` and
`r(s + T) = lightlikeRotMatrix rot *ᵥ r(s)`:
`sin θ(n T) = 2 (n * rot) / (1 + (n * rot)²)` and
`cos θ(n T) = ((n * rot)² - 1) / (1 + (n * rot)²)`. -/
theorem lightlike_soliton_angle_cycle_trig {r : ℝ → Fin 3 → ℝ} {ψ θ : ℝ → ℝ} {T rot : ℝ}
    (hLift : HasPolarLift r ψ θ) (hθ0 : θ 0 = π)
    (hrot : ∀ s, r (s + T) = (lightlikeRotMatrix rot).mulVec (r s)) (n : ℕ) :
    sin (θ (n * T)) = 2 * (n * rot) / (1 + (n * rot) ^ 2) ∧
      cos (θ (n * T)) = ((n * rot) ^ 2 - 1) / (1 + (n * rot) ^ 2) := by
  have hvec := lightlike_rot_iterate hrot n 0
  rw [zero_add, hLift.eq_polar (n * T), hLift.eq_polar 0, hθ0, lightlikeRotMatrix_mulVec] at hvec
  have h0 := congrFun hvec 0; have h1 := congrFun hvec 1; have h2 := congrFun hvec 2
  simp only [lightConePolar_zero, lightConePolar_one, lightConePolar_two, vec3_zero, vec3_one,
    vec3_two, cos_pi, sin_pi] at h0 h1 h2
  have hψ0 : 0 < ψ 0 := hLift.ψ_pos 0
  have hden : 0 < 1 + (n * rot) ^ 2 := by positivity
  have hψn : ψ (n * T) = (1 + (n * rot) ^ 2) * ψ 0 := by linarith
  refine ⟨?_, ?_⟩
  · have hsin : ψ (n * T) * sin (θ (n * T)) = 2 * (n * rot) * ψ 0 := by linarith
    rw [hψn] at hsin; field_simp [hden.ne']; nlinarith [hψ0]
  · have hcos : ψ (n * T) * cos (θ (n * T)) = ((n * rot) ^ 2 - 1) * ψ 0 := by linarith
    rw [hψn] at hcos; field_simp [hden.ne']; nlinarith [hψ0]

private lemma sin_cos_two_mul_arctan {x : ℝ} :
    sin (2 * arctan x) = 2 * x / (1 + x ^ 2) ∧
      cos (2 * arctan x) = (1 - x ^ 2) / (1 + x ^ 2) := by
  have hden : 0 < 1 + x ^ 2 := by positivity
  have hrad : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := sq_sqrt hden.le
  have hrad_ne : √(1 + x ^ 2) ≠ 0 := (sqrt_pos.mpr hden).ne'
  refine ⟨?_, ?_⟩
  · rw [sin_two_mul, sin_arctan, cos_arctan]; field_simp [hrad_ne, hden.ne']; rw [hrad]
  · rw [cos_two_mul, cos_arctan]; field_simp [hrad_ne, hden.ne']; nlinarith [hrad]

private lemma lightlike_angle_crossing_ind {θ : ℝ → ℝ} {T z₀ : ℝ}
    (hcont : Continuous θ) (hmono : StrictMono θ) (hθ0 : θ 0 = π) (hz₀ : z₀ ∈ Ioo 0 T)
    (hcross : ∀ s, cos (θ s) = 1 ↔ ∃ k : ℤ, s = z₀ + k * T) :
    ∀ n : ℕ, θ (z₀ + n * T) = 2 * (n + 1 : ℕ) * π ∧
      θ ((n + 1 : ℕ) * T) ∈ Ioo (2 * (n + 1 : ℕ) * π) (2 * (n + 2 : ℕ) * π) := by
  have hno_cross : ∀ {a b : ℝ} {m : ℤ}, a < b → θ a < 2 * ((m : ℝ) + 1) * π →
      (∀ s ∈ Ioo a b, cos (θ s) ≠ 1) → ∀ s ∈ Ioo a b, θ s < 2 * ((m : ℝ) + 1) * π := by
    intro a b m _ ha hne s hs
    by_contra hge; push Not at hge
    obtain ⟨t, ht, hθt⟩ := intermediate_value_Icc hs.1.le hcont.continuousOn ⟨ha.le, hge⟩
    have ha_lt : a < t := (eq_or_lt_of_le ht.1).elim (fun h ↦ by subst h; linarith) id
    exact hne t ⟨ha_lt, lt_of_le_of_lt ht.2 hs.2⟩
      ((Real.cos_eq_one_iff (θ t)).mpr ⟨m + 1, by rw [hθt]; push_cast; ring⟩)
  have hstep_at : ∀ {a b : ℝ} {m : ℤ}, a < b → 2 * (m : ℝ) * π < θ a →
      θ a < 2 * ((m : ℝ) + 1) * π → cos (θ b) = 1 → (∀ s ∈ Ioo a b, cos (θ s) ≠ 1) →
      θ b = 2 * ((m : ℝ) + 1) * π := by
    intro a b m hab hlo hhi hcb hne
    have hle : θ b ≤ 2 * ((m : ℝ) + 1) * π := by
      by_contra hgt; push Not at hgt
      obtain ⟨t, ht, hθt⟩ := intermediate_value_Icc hab.le hcont.continuousOn ⟨hhi.le, hgt.le⟩
      have ha_lt : a < t := (eq_or_lt_of_le ht.1).elim (fun h ↦ by subst h; linarith) id
      have ht_lt : t < b := (eq_or_lt_of_le ht.2).elim (fun h ↦ by subst h; linarith) id
      exact hne t ⟨ha_lt, ht_lt⟩
        ((Real.cos_eq_one_iff (θ t)).mpr ⟨m + 1, by rw [hθt]; push_cast; ring⟩)
    rcases (Real.cos_eq_one_iff (θ b)).mp hcb with ⟨k, hk⟩
    have hgt : 2 * (m : ℝ) * π < θ b := lt_trans hlo (hmono hab)
    have hk_int1 : m < k := by exact_mod_cast (by nlinarith [pi_pos, hk] : (m : ℝ) < k)
    have hk_int2 : k ≤ m + 1 := by exact_mod_cast (by nlinarith [pi_pos, hk] : (k : ℝ) ≤ m + 1)
    have hkeq : k = m + 1 := by omega
    rw [← hk, hkeq]; push_cast; ring
  have hT_pos : 0 < T := lt_trans hz₀.1 hz₀.2
  have hno_between : ∀ (n : ℕ) (s : ℝ), s ∈ Ioo (z₀ + n * T) (z₀ + (n + 1 : ℕ) * T) →
      cos (θ s) ≠ 1 := fun n s hs hc ↦ by
    rcases (hcross s).mp hc with ⟨k, rfl⟩
    have hi1 : (n : ℤ) < k := by exact_mod_cast (by nlinarith [hs.1, hT_pos] : (n : ℝ) < k)
    have hi2 : k < (n : ℤ) + 1 := by
      push_cast at hs; exact_mod_cast (by nlinarith [hs.2, hT_pos] : (k : ℝ) < n + 1)
    omega
  have hz_eq : ∀ n : ℕ, θ (z₀ + n * T) = 2 * (n + 1 : ℕ) * π := fun n ↦ by
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hne0 : ∀ s ∈ Ioo 0 z₀, cos (θ s) ≠ 1 := fun s hs hc ↦ by
        rcases (hcross s).mp hc with ⟨k, rfl⟩
        have hi1 : k < 0 := by exact_mod_cast (by nlinarith [hs.2, hT_pos] : (k : ℝ) < 0)
        have hi2 : -1 < k := by exact_mod_cast (by nlinarith [hs.1, hz₀.2, hT_pos] : (-1 : ℝ) < k)
        omega
      have h0 := hstep_at (m := 0) hz₀.1 (by rw [hθ0]; push_cast; linarith [pi_pos])
        (by rw [hθ0]; push_cast; linarith [pi_pos]) ((hcross z₀).mpr ⟨0, by ring⟩) hne0
      push_cast at h0 ⊢; linarith
    | succ k ih =>
      have hmid : z₀ + k * T < z₀ + k * T + T / 2 := by linarith
      have hmid_lt : z₀ + k * T + T / 2 < z₀ + (k + 1 : ℕ) * T := by push_cast; linarith
      have hθmid_lo : 2 * (((k + 1 : ℕ) : ℤ) : ℝ) * π < θ (z₀ + k * T + T / 2) := by
        push_cast at ih ⊢; rw [← ih]; exact hmono hmid
      have hθmid_hi : θ (z₀ + k * T + T / 2) < 2 * ((((k + 1 : ℕ) : ℤ) : ℝ) + 1) * π :=
        hno_cross (m := (k + 1 : ℕ)) (by push_cast; linarith)
          (by rw [ih]; push_cast; linarith [pi_pos]) (hno_between k) _ ⟨hmid, hmid_lt⟩
      have hstep := hstep_at (m := (k + 1 : ℕ)) hmid_lt hθmid_lo hθmid_hi
        ((hcross _).mpr ⟨(k + 1 : ℕ), by push_cast; ring⟩)
        (fun s hs ↦ hno_between k s ⟨lt_trans hmid hs.1, hs.2⟩)
      push_cast at hstep ⊢; linarith
  intro n
  refine ⟨hz_eq n, by rw [← hz_eq n]; exact hmono (by push_cast; linarith [hz₀.2]), ?_⟩
  have hlt := hno_cross (m := (n + 1 : ℕ)) (a := z₀ + n * T) (b := z₀ + (n + 1 : ℕ) * T)
    (by push_cast; linarith) (by rw [hz_eq n]; push_cast; linarith [pi_pos]) (hno_between n)
    (((n + 1 : ℕ) : ℝ) * T) ⟨by push_cast; linarith [hz₀.2], by push_cast; linarith [hz₀.1]⟩
  push_cast at hlt ⊢; linarith

/-- Corollary 4.15: when a light-like soliton satisfies `θ(0) = π`,
`r(s + T) = lightlikeRotMatrix rot *ᵥ r(s)` (`rot > 0`), and `cos θ(s) = 1` occurs precisely once
per period at `z₀ + ℤ T` (`z₀ ∈ (0, T)`), then for every `n ≥ 1`,
`2 n π < θ(n T) < (2 n + 1) π`, `θ(n T) - 2 n π = 2 arctan (1 / (n * rot))`, the sequence
`n ↦ θ(n T) - 2 n π` is strictly decreasing on `ℕ`, and it converges to `0` as `n → ∞`. -/
theorem lightlike_soliton_angle_cycle_bounds_and_limit {r : ℝ → Fin 3 → ℝ} {ψ θ : ℝ → ℝ}
    {T rot z₀ : ℝ} (hLift : HasPolarLift r ψ θ) (hθ0 : θ 0 = π) (hω : 0 < rot)
    (hz₀ : z₀ ∈ Ioo 0 T)
    (hrot : ∀ s, r (s + T) = (lightlikeRotMatrix rot).mulVec (r s))
    (hcross : ∀ s, cos (θ s) = 1 ↔ ∃ k : ℤ, s = z₀ + k * T) :
    (∀ n : ℕ, 1 ≤ n → 2 * n * π < θ (n * T) ∧ θ (n * T) < (2 * n + 1) * π) ∧
      (∀ n : ℕ, 1 ≤ n → θ (n * T) - 2 * n * π = 2 * arctan (1 / (n * rot))) ∧
      StrictAnti (fun n : ℕ ↦ θ (n * T) - 2 * n * π) ∧
      Tendsto (fun n : ℕ ↦ θ (n * T) - 2 * n * π) atTop (𝓝 0) := by
  have hθ_mono : StrictMono θ := strictMono_of_deriv_pos fun s ↦ by
    rw [(hLift.hasDerivAt_θ s).deriv]; exact inv_pos.mpr (hLift.ψ_pos s)
  have hcross_ind := lightlike_angle_crossing_ind hLift.contDiff_θ.continuous hθ_mono hθ0 hz₀ hcross
  have hbounds : ∀ n : ℕ, 1 ≤ n → 2 * n * π < θ (n * T) ∧ θ (n * T) < (2 * n + 1) * π := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hmem := (hcross_ind k).2
    refine ⟨hmem.1, ?_⟩
    have hsin_pos : 0 < sin (θ ((k + 1 : ℕ) * T)) := by
      rw [(lightlike_soliton_angle_cycle_trig hLift hθ0 hrot (k + 1)).1]
      have hk : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      positivity
    set φ := θ ((k + 1 : ℕ) * T) - 2 * (k + 1 : ℕ) * π
    have hφ_sin : 0 < sin φ := by
      rw [show θ ((k + 1 : ℕ) * T) = φ + ((k + 1 : ℕ) : ℤ) * (2 * π) by
        simp only [φ]; push_cast; ring, sin_add_int_mul_two_pi] at hsin_pos
      exact hsin_pos
    have hφ_lt_2pi : φ < 2 * π := by simp only [φ]; have h := hmem.2; push_cast at h ⊢; linarith
    by_contra hge; push Not at hge
    have hsn : 0 ≤ sin (φ - π) := sin_nonneg_of_nonneg_of_le_pi (by simp only [φ]; linarith)
      (by linarith)
    rw [sin_sub_pi] at hsn; linarith
  have hφ_mem : ∀ {n : ℕ}, 1 ≤ n → θ (n * T) - 2 * n * π ∈ Icc 0 π := fun hn ↦ by
    have hbd := hbounds _ hn; exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩
  have harctan_eq : ∀ n : ℕ, 1 ≤ n → θ (n * T) - 2 * n * π = 2 * arctan (1 / (n * rot)) := by
    intro n hn
    set φ := θ (n * T) - 2 * n * π
    set α := 2 * arctan (1 / (n * rot))
    have hnw : 0 < (n : ℝ) * rot := mul_pos (Nat.cast_pos.mpr (by omega)) hω
    have hα_mem : α ∈ Icc 0 π := ⟨by simp only [α]; linarith [arctan_pos.mpr (one_div_pos.mpr hnw)],
      by simp only [α]; linarith [arctan_lt_pi_div_two (1 / ((n : ℝ) * rot))]⟩
    have hcos_eq : cos φ = cos α := by
      have h1 : cos φ = cos (θ (n * T)) := by
        rw [show θ (n * T) = φ + (n : ℤ) * (2 * π) by simp only [φ]; push_cast; ring,
          cos_add_int_mul_two_pi]
      rw [h1, (lightlike_soliton_angle_cycle_trig hLift hθ0 hrot n).2,
        show α = 2 * arctan (1 / ((n : ℝ) * rot)) from rfl, sin_cos_two_mul_arctan.2]
      field_simp [hnw.ne']; ring
    exact injOn_cos (hφ_mem hn) hα_mem hcos_eq
  have hanti : StrictAnti (fun n : ℕ ↦ θ (n * T) - 2 * n * π) := fun m n hmn ↦ by
    dsimp only
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Nat.cast_zero, zero_mul, mul_zero, zero_mul, sub_zero, hθ0, harctan_eq n hmn]
      linarith [arctan_lt_pi_div_two (1 / ((n : ℝ) * rot))]
    · rw [harctan_eq m hm, harctan_eq n (le_trans hm hmn.le)]
      have hlt : 1 / ((n : ℝ) * rot) < 1 / ((m : ℝ) * rot) :=
        one_div_lt_one_div_of_lt (mul_pos (Nat.cast_pos.mpr hm) hω)
          (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hmn) hω)
      linarith [arctan_strictMono hlt]
  have hlim : Tendsto (fun n : ℕ ↦ θ (n * T) - 2 * n * π) atTop (𝓝 0) := by
    have hev : (fun n : ℕ ↦ θ (n * T) - 2 * n * π) =ᶠ[atTop]
        fun n : ℕ ↦ 2 * arctan (1 / ((n : ℝ) * rot)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn; exact harctan_eq n hn
    refine Tendsto.congr' hev.symm ?_
    have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) * rot)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hω)
    simpa [arctan_zero] using ((continuous_arctan.tendsto 0).comp hdiv).const_mul 2
  exact ⟨hbounds, harctan_eq, hanti, hlim⟩

/-- Corollary 4.15 for any non-constant periodic soliton rotating around
the light-like axis `(1, 1, 0)` with initial angle `θ(0) = π`. -/
theorem lightlike_periodic_soliton_cor_4_11 {r T Y : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ} {b P : ℝ}
    (hb : 0 < b) (hP : 0 < P) (hLift : HasPolarLift r ψ θ) (hLC : HasLightConeFrenet r T Y kg)
    (hCD : ContDiff ℝ 3 kg) (hper : Function.Periodic kg P) (hnc : ¬ ∃ a, ∀ s, kg s = a)
    (hAxis : ∀ s, deriv kg s • r s - kg s • T s = lorentzCross3 (b⁻¹ • vec3 1 1 0) (r s))
    (hθ0 : θ 0 = π) :
    ∃ (lam : ℝ), 0 < lam ∧
      let T₀ := solitonPeriod (-√lam) 0 (√lam)
      let rot := (2 / b) * lightlikeIntegral lam T₀
      0 < rot ∧
        (∀ n : ℕ, sin (θ (n * T₀)) = 2 * (n * rot) / (1 + (n * rot) ^ 2) ∧
          cos (θ (n * T₀)) = ((n * rot) ^ 2 - 1) / (1 + (n * rot) ^ 2)) ∧
        (∀ n : ℕ, 1 ≤ n → 2 * n * π < θ (n * T₀) ∧ θ (n * T₀) < (2 * n + 1) * π) ∧
        StrictAnti (fun n : ℕ ↦ θ (n * T₀) - 2 * n * π) ∧
        Tendsto (fun n : ℕ ↦ θ (n * T₀) - 2 * n * π) atTop (𝓝 0) := by
  obtain ⟨_, hprof⟩ := lightlike_soliton_mu_zero_and_profile hb hLift hLC hCD hAxis
  obtain ⟨lam, s₀, hlam, hkg_eq, hω_pos, hrot⟩ :=
    lightlike_periodic_soliton_rotation hb hP hLift hLC hCD hper hnc hAxis
  set T₀ := solitonPeriod (-√lam) 0 (√lam)
  have hT₀_pos : 0 < T₀ := solitonPeriod_pos (by linarith [sqrt_pos.mpr hlam]) (sqrt_pos.mpr hlam)
  set p := s₀ + T₀ / 2
  set m₀ : ℤ := ⌊p / T₀⌋
  set z₀ := p - m₀ * T₀
  have hz₀_ge : 0 ≤ z₀ := by linarith [(le_div_iff₀ hT₀_pos).mp (Int.floor_le (p / T₀))]
  have hz₀_lt : z₀ < T₀ := by linarith [(div_lt_iff₀ hT₀_pos).mp (Int.lt_floor_add_one (p / T₀))]
  have hcross : ∀ s, cos (θ s) = 1 ↔ ∃ k : ℤ, s = z₀ + k * T₀ := fun s ↦ by
    have h1 : cos (θ s) = 1 ↔ kg s = 0 := ⟨fun hc ↦ by have := hprof s; rw [hc] at this; nlinarith,
      fun hk ↦ cos_eq_one_of_mul_zero (hLift.ψ_pos s)
        (by have := hprof s; rw [hk, mul_zero] at this; exact this)⟩
    rw [h1, hkg_eq, lightlikeCurvature_eq_zero_iff hlam]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k + m₀, by simp only [z₀, p]; push_cast; linarith⟩,
      fun ⟨k, hk⟩ ↦ ⟨k - m₀, by simp only [z₀, p] at hk; push_cast; linarith⟩⟩
  have hz₀_pos : 0 < z₀ := (eq_or_lt_of_le hz₀_ge).elim (fun h0 ↦ by
    exfalso; have hc0 : cos (θ 0) = 1 := (hcross 0).mpr ⟨0, by push_cast; linarith⟩
    rw [hθ0, cos_pi] at hc0; norm_num at hc0) id
  obtain ⟨hbd, _, hanti, hlim⟩ := lightlike_soliton_angle_cycle_bounds_and_limit
    hLift hθ0 hω_pos ⟨hz₀_pos, hz₀_lt⟩ hrot hcross
  exact ⟨lam, hlam, hω_pos, fun n ↦ lightlike_soliton_angle_cycle_trig hLift hθ0 hrot n,
    hbd, hanti, hlim⟩

/-- Corollary 4.15 specialized to the explicit global `μ = 0` soliton `lightlikeTheta lam`. -/
theorem lightlikeTheta_cor_4_11 {lam : ℝ} (hlam : 0 < lam) :
    let T₀ := solitonPeriod (-√lam) 0 (√lam)
    let rot := lightlikeIntegral lam T₀
    (∀ n : ℕ, sin (lightlikeTheta lam (n * T₀)) = 2 * (n * rot) / (1 + (n * rot) ^ 2) ∧
      cos (lightlikeTheta lam (n * T₀)) = ((n * rot) ^ 2 - 1) / (1 + (n * rot) ^ 2)) ∧
      (∀ n : ℕ, 1 ≤ n →
        2 * n * π < lightlikeTheta lam (n * T₀) ∧
          lightlikeTheta lam (n * T₀) < (2 * n + 1) * π) ∧
      (∀ n : ℕ, 1 ≤ n →
        lightlikeTheta lam (n * T₀) - 2 * n * π = 2 * arctan (1 / (n * rot))) ∧
      StrictAnti (fun n : ℕ ↦ lightlikeTheta lam (n * T₀) - 2 * n * π) ∧
      Tendsto (fun n : ℕ ↦ lightlikeTheta lam (n * T₀) - 2 * n * π) atTop (𝓝 0) := by
  intro T₀ rot
  have hLift := hasPolarLift_lightlikeCurve hlam
  have hT₀ : 0 < T₀ := solitonPeriod_pos (by linarith [sqrt_pos.mpr hlam]) (sqrt_pos.mpr hlam)
  have hcross : ∀ s, cos (lightlikeTheta lam s) = 1 ↔ ∃ k : ℤ, s = T₀ / 2 + k * T₀ := fun s ↦ by
    have h1 : cos (lightlikeTheta lam s) = 1 ↔ lightlikeCurvature lam s = 0 :=
      ⟨fun hc ↦ by have := lightlikePsi_mul_one_sub_cos hlam s; rw [hc] at this; linarith,
       fun hk ↦ cos_eq_one_of_mul_zero (lightlikePsi_pos hlam s)
         (by have := lightlikePsi_mul_one_sub_cos hlam s; rw [hk, mul_zero] at this; exact this)⟩
    rw [h1, lightlikeCurvature_eq_zero_iff hlam]
  obtain ⟨hbd, harc, hanti, hlim⟩ := lightlike_soliton_angle_cycle_bounds_and_limit
    hLift (lightlikeTheta_zero lam) (lightlikeIntegral_period_pos hlam)
    ⟨by linarith, by linarith⟩ (lightlikeCurve_add_period hlam) hcross
  exact ⟨fun n ↦ lightlike_soliton_angle_cycle_trig hLift (lightlikeTheta_zero lam)
      (lightlikeCurve_add_period hlam) n, hbd, harc, hanti, hlim⟩

end Papers.arxiv_2502_06035
