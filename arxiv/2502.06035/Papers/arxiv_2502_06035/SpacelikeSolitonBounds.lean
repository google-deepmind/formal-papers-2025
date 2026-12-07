module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Yang, "Geometric flows and
   space-periodic solitons on the light-cone", arXiv:2502.06035v1,
   https://arxiv.org/abs/2502.06035, DOI: https://doi.org/10.1016/j.jde.2026.114666. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06035.SpacelikeSolitonAux
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Order.Bounds.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Proposition 4.19 and Corollary 4.20 for Space-Like Light-Cone Solitons

This module completes Section 4.3 of the source paper on solitons rotating around the space-like
`z`-axis on the right Minkowski light-cone:

* `Papers.arxiv_2502_06035.spacelike_periodic_soliton_rotation`,
  `Papers.arxiv_2502_06035.spacelike_soliton_prop413`,
  `Papers.arxiv_2502_06035.spacelikeSolitonPsi_unbounded_and_inf_zero`: Proposition 4.19,
  proving that for every nonconstant periodic soliton rotating around
  the space-like `z`-axis, `ψ` is unbounded above and has infimum `0`.
* `Papers.arxiv_2502_06035.spacelike_soliton_trig_mul_period`,
  `Papers.arxiv_2502_06035.spacelike_soliton_cor414_of_rot`,
  `Papers.arxiv_2502_06035.spacelike_soliton_cor414`,
  `Papers.arxiv_2502_06035.spacelikeSolitonTheta_cor414`: Corollary 4.20,
  proving `sin θ(nT) = 1 / cosh(nω)`, `cos θ(nT) = sinh(nω) / cosh(nω)`, the exact formula
  `θ(nT) - 2nπ = arcsin (1 / cosh(nω))`, the strict bounds `2nπ < θ(nT) < (4n + 1)π / 2` for
  `n ≥ 1`, strict monotonic decrease of `θ(nT) - 2nπ`, and convergence to `0` as `n → ∞`.

## Source correspondence

* `cfc250204.tex` (`arXiv:2502.06035v1`): Section 4.3, lines
  1232–1255 (Proposition 4.19 `prop-b-space` and Corollary 4.20 `cor-space`).
-/

public section

namespace Papers.arxiv_2502_06035

open Filter Matrix Real Set TauCeti.Real
open scoped Interval Topology

/-! ### 1. Proposition 4.19: unboundedness and infimum zero of `ψ` -/

private lemma hasLightConeFrenet_shift {r T Y : ℝ → Fin 3 → ℝ} {kg : ℝ → ℝ}
    (hLC : HasLightConeFrenet r T Y kg) (s₀ : ℝ) :
    HasLightConeFrenet (fun s ↦ r (s + s₀)) (fun s ↦ T (s + s₀)) (fun s ↦ Y (s + s₀))
      (fun s ↦ kg (s + s₀)) where
  mem_rightLightCone s := hLC.mem_rightLightCone (s + s₀)
  inner_T_self s := hLC.inner_T_self (s + s₀)
  inner_Y_self s := hLC.inner_Y_self (s + s₀)
  inner_r_T s := hLC.inner_r_T (s + s₀)
  inner_T_Y s := hLC.inner_T_Y (s + s₀)
  inner_r_Y s := hLC.inner_r_Y (s + s₀)
  hasDerivAt_r s := (hLC.hasDerivAt_r (s + s₀)).comp_add_const s s₀
  hasDerivAt_T s := (hLC.hasDerivAt_T (s + s₀)).comp_add_const s s₀
  hasDerivAt_Y s := (hLC.hasDerivAt_Y (s + s₀)).comp_add_const s s₀

private lemma hasLightConeFrenet_reflect_z_neg {r T Y : ℝ → Fin 3 → ℝ} {kg : ℝ → ℝ}
    (hLC : HasLightConeFrenet r T Y kg) (s₀ : ℝ) :
    let refl : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun v ↦ vec3 (v 0) (v 1) (-v 2)
    HasLightConeFrenet (fun s ↦ refl (r (s₀ - s))) (fun s ↦ -(refl (T (s₀ - s))))
      (fun s ↦ refl (Y (s₀ - s))) (fun s ↦ kg (s₀ - s)) := by
  intro refl
  have hrefl_inner : ∀ u v : Fin 3 → ℝ, lorentzInner3 (refl u) (refl v) = lorentzInner3 u v := by
    intro u v
    simp only [refl, lorentzInner3_apply, vec3_zero, vec3_one, vec3_two]; ring
  have hrefl_hasDeriv : ∀ (f f' : ℝ → Fin 3 → ℝ) (s : ℝ),
      HasDerivAt f (f' (s₀ - s)) (s₀ - s) →
      HasDerivAt (fun t ↦ refl (f (s₀ - t))) (-(refl (f' (s₀ - s)))) s := by
    intro f f' s hf
    have hcomp : HasDerivAt (fun t ↦ f (s₀ - t)) (-(f' (s₀ - s))) s := by
      have h := hf.scomp s ((hasDerivAt_id' s).const_sub s₀)
      simpa only [Function.comp_def, neg_one_smul] using h
    let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -1]
    have hD : ∀ v : Fin 3 → ℝ, D.mulVec v = refl v := fun v ↦ by
      ext i; fin_cases i <;> simp [D, refl, Matrix.mulVec_diagonal]
    have hm := hasDerivAt_mulVec D hcomp
    have hm' : HasDerivAt (fun t ↦ refl (f (s₀ - t))) (D.mulVec (-(f' (s₀ - s)))) s := by
      simpa only [hD] using hm
    refine hm'.congr_deriv ?_
    rw [Matrix.mulVec_neg, hD]
  refine
    { mem_rightLightCone := fun s ↦ by
        rw [mem_rightLightCone_iff]
        have h := mem_rightLightCone_iff.mp (hLC.mem_rightLightCone (s₀ - s))
        exact ⟨by simpa [refl, vec3_zero] using h.1, by rw [hrefl_inner]; exact h.2⟩
      inner_T_self := fun s ↦ by
        rw [lorentzInner3_neg_left, lorentzInner3_neg_right, neg_neg, hrefl_inner]
        exact hLC.inner_T_self (s₀ - s)
      inner_Y_self := fun s ↦ by rw [hrefl_inner]; exact hLC.inner_Y_self (s₀ - s)
      inner_r_T := fun s ↦ by
        rw [lorentzInner3_neg_right, hrefl_inner, hLC.inner_r_T (s₀ - s), neg_zero]
      inner_T_Y := fun s ↦ by
        rw [lorentzInner3_neg_left, hrefl_inner, hLC.inner_T_Y (s₀ - s), neg_zero]
      inner_r_Y := fun s ↦ by rw [hrefl_inner]; exact hLC.inner_r_Y (s₀ - s)
      hasDerivAt_r := fun s ↦ hrefl_hasDeriv r T s (hLC.hasDerivAt_r (s₀ - s))
      hasDerivAt_T := fun s ↦ by
        have h := (hrefl_hasDeriv T (fun t ↦ kg t • r t - Y t) s (hLC.hasDerivAt_T (s₀ - s))).neg
        refine h.congr_deriv ?_
        ext i; fin_cases i
        · simp [refl]
        · simp [refl]
        · simp [refl]; ring
      hasDerivAt_Y := fun s ↦ by
        have h := hrefl_hasDeriv Y (fun t ↦ -kg t • T t) s (hLC.hasDerivAt_Y (s₀ - s))
        refine h.congr_deriv ?_
        ext i; fin_cases i
        · simp [refl]
        · simp [refl]
        · simp [refl] }

private lemma spacelike_match_canonical_of_neg_axis {r T Y : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ}
    {lam μ s₀ : ℝ} (hμ : μ < 0) (hroots : HasThreeRealCubicRoots lam μ)
    (hLift : HasPolarLift r ψ θ) (hLC : HasLightConeFrenet r T Y kg)
    (hkg_eq : ∀ s, kg s = jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
      (cubicRoot3 lam μ) (s - s₀))
    (hsin : ∀ s, ψ s * sin (θ s) = -kg s / √(-μ))
    (hmumd : ∀ s, cos (θ s) + deriv ψ s * sin (θ s) = -deriv kg s / √(-μ)) :
    ∃ α : ℝ, ∀ s,
      (spacelikeRotMatrix α).mulVec (r (s + s₀)) = spacelikeSolitonCurve lam μ s := by
  set x₁ := cubicRoot1 lam μ; set x₂ := cubicRoot2 lam μ; set x₃ := cubicRoot3 lam μ
  set kg₀ := jacobiSolitonCurvature x₁ x₂ x₃
  have hx1_neg : x₁ < 0 := cubicRoot1_neg hroots
  have h12 : x₁ < x₂ := cubicRoot1_lt_cubicRoot2 hroots
  have h23 : x₂ < x₃ := cubicRoot2_lt_cubicRoot3 hroots
  have hrt_pos : 0 < √(-μ) := sqrt_pos.mpr (neg_pos.mpr hμ)
  have hkg_s0 : kg s₀ = x₁ := by
    rw [hkg_eq s₀, sub_self]; exact jacobiSolitonCurvature_zero x₁ x₂ x₃
  have hdkg_s0 : deriv kg s₀ = 0 := by
    have hfun : kg = fun s ↦ kg₀ (s - s₀) := funext hkg_eq
    have hd0 : HasDerivAt kg₀ 0 0 := by
      have hd := (hasDerivAt_jacobiSolitonCurvature h12 h23 0).differentiableAt.hasDerivAt
      rwa [deriv_jacobiSolitonCurvature_zero h12 h23] at hd
    have hcomp : HasDerivAt kg 0 s₀ := by
      rw [hfun]
      have hd0' : HasDerivAt kg₀ 0 (s₀ - s₀) := by rwa [sub_self]
      exact hd0'.comp_sub_const s₀ s₀
    exact hcomp.deriv
  have hsin_s0_pos : 0 < sin (θ s₀) := by
    have h := hsin s₀; rw [hkg_s0] at h
    have hψ_pos := hLift.ψ_pos s₀
    have hpos : 0 < -x₁ / √(-μ) := div_pos (neg_pos.mpr hx1_neg) hrt_pos
    nlinarith
  set u := cos (θ s₀)
  have hu2 : 1 - u ^ 2 = sin (θ s₀) ^ 2 := by
    have := sin_sq_add_cos_sq (θ s₀); dsimp only [u]; linarith
  have h1mu : 0 < 1 - u := by
    have h1 : u ^ 2 < 1 := by nlinarith [sq_pos_of_pos hsin_s0_pos]
    nlinarith
  have h1pu : 0 < 1 + u := by
    have h1 : u ^ 2 < 1 := by nlinarith [sq_pos_of_pos hsin_s0_pos]
    nlinarith
  set e := √((1 - u) / (1 + u))
  have he_pos : 0 < e := sqrt_pos.mpr (div_pos h1mu h1pu)
  set α := log e
  have he_sq : e ^ 2 = (1 - u) / (1 + u) := sq_sqrt (div_pos h1mu h1pu).le
  have hch_sh : cosh α = (sin (θ s₀))⁻¹ ∧ sinh α = -u / sin (θ s₀) := by
    have he_mul : e * (1 + u) = sin (θ s₀) := by
      have h1 : (e * (1 + u)) ^ 2 = sin (θ s₀) ^ 2 := by
        rw [mul_pow, he_sq]; field_simp [h1pu.ne']; linarith [hu2]
      have hpos : 0 ≤ e * (1 + u) := by positivity
      nlinarith
    have hinv_e : e⁻¹ * (1 - u) = sin (θ s₀) := by
      have h1 : e * (e⁻¹ * (1 - u)) = e * sin (θ s₀) := by
        rw [← mul_assoc, mul_inv_cancel₀ he_pos.ne', one_mul]
        have h2 : (e * sin (θ s₀)) ^ 2 = (1 - u) ^ 2 := by
          rw [mul_pow, he_sq, ← hu2]; field_simp [h1pu.ne']; ring
        have hpos : 0 ≤ e * sin (θ s₀) := by positivity
        nlinarith
      exact mul_left_cancel₀ he_pos.ne' h1
    rw [cosh_eq, sinh_eq, exp_neg, exp_log he_pos]
    constructor
    · field_simp [he_pos.ne', hsin_s0_pos.ne']
      have he2_1 : (e ^ 2 + 1) * (1 + u) = 2 := by
        rw [he_sq]; field_simp [h1pu.ne']; ring
      have hsin2 : sin (θ s₀) * (e ^ 2 + 1) = 2 * e := by
        calc sin (θ s₀) * (e ^ 2 + 1) = e * ((1 + u) * (e ^ 2 + 1)) := by
              rw [← he_mul]; ring
          _ = 2 * e := by rw [mul_comm (1 + u), he2_1]; ring
      nlinarith
    · field_simp [he_pos.ne', hsin_s0_pos.ne']
      have he2_m : (e ^ 2 - 1) * (1 + u) = -2 * u := by
        rw [he_sq]; field_simp [h1pu.ne']; ring
      have hsin2 : sin (θ s₀) * (e ^ 2 - 1) = -2 * u * e := by
        calc sin (θ s₀) * (e ^ 2 - 1) = e * ((1 + u) * (e ^ 2 - 1)) := by
              rw [← he_mul]; ring
          _ = -2 * u * e := by rw [mul_comm (1 + u), he2_m]; ring
      nlinarith
  obtain ⟨_, hLift_c, hLC_c, _, _, _, hθ0_c, hψ0_c, hdψ0_c, _⟩ :=
    spacelikeSoliton_exists_global hμ hroots
  have hLC_shift := hasLightConeFrenet_shift hLC s₀
  have hkg_shift : (fun s ↦ kg (s + s₀)) = kg₀ := funext fun s ↦ by
    rw [hkg_eq (s + s₀), add_sub_cancel_right]
  rw [hkg_shift] at hLC_shift
  have hLC_rot := (isProperOrthochronousLorentz_spacelikeRotMatrix α).hasLightConeFrenet hLC_shift
  have hfin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := fun i ↦ by fin_cases i <;> simp
  have hr0_eq : (spacelikeRotMatrix α).mulVec (r (0 + s₀)) = spacelikeSolitonCurve lam μ 0 := by
    rw [zero_add, hLift.eq_polar s₀, spacelikeRotMatrix_mulVec, hLift_c.eq_polar 0,
      hθ0_c, hψ0_c]
    have hψs0 := hsin s₀; rw [hkg_s0] at hψs0
    ext i; rcases hfin3 i with rfl | rfl | rfl
    · simp only [vec3_zero, lightConePolar_zero, lightConePolar_one, hch_sh.1, hch_sh.2]
      have hc : cos (θ s₀) = u := rfl
      have hcalc : (sin (θ s₀))⁻¹ * ψ s₀ + -u / sin (θ s₀) * (ψ s₀ * u) = ψ s₀ * sin (θ s₀) := by
        field_simp [hsin_s0_pos.ne']; linear_combination ψ s₀ * hu2
      rw [hc, hcalc, hψs0]
    · simp only [vec3_one, lightConePolar_zero, lightConePolar_one, cos_pi_div_two, mul_zero,
        hch_sh.1, hch_sh.2]
      field_simp [hsin_s0_pos.ne']; ring
    · simp only [vec3_two, lightConePolar_two, sin_pi_div_two, mul_one]
      rw [hψs0]
  have hT0_eq : (spacelikeRotMatrix α).mulVec (T (0 + s₀)) =
      vec3 (deriv (spacelikeSolitonPsi lam μ) 0)
        (deriv (spacelikeSolitonPsi lam μ) 0 * cos (spacelikeSolitonTheta lam μ 0) -
          sin (spacelikeSolitonTheta lam μ 0))
        (deriv (spacelikeSolitonPsi lam μ) 0 * sin (spacelikeSolitonTheta lam μ 0) +
          cos (spacelikeSolitonTheta lam μ 0)) := by
    rw [zero_add, hLift.tangent_eq hLC s₀, spacelikeRotMatrix_mulVec, hdψ0_c, hθ0_c]
    have hm := hmumd s₀; rw [hdkg_s0, neg_zero, zero_div] at hm
    ext i; rcases hfin3 i with rfl | rfl | rfl
    · simp only [vec3_zero, vec3_one, hch_sh.1, hch_sh.2]
      have hc : cos (θ s₀) = u := rfl
      rw [hc] at hm ⊢
      field_simp [hsin_s0_pos.ne']
      linear_combination deriv ψ s₀ * hu2 + sin (θ s₀) * hm
    · simp only [vec3_one, vec3_zero, cos_pi_div_two, sin_pi_div_two, mul_zero, zero_sub,
        hch_sh.1, hch_sh.2]
      have hc : cos (θ s₀) = u := rfl
      rw [hc] at hm ⊢
      field_simp [hsin_s0_pos.ne']
      ring
    · simp only [vec3_two, sin_pi_div_two, cos_pi_div_two, mul_one, mul_zero, add_zero]
      linarith
  have hY0_eq : (spacelikeRotMatrix α).mulVec (Y (0 + s₀)) =
      (2 * spacelikeSolitonPsi lam μ 0)⁻¹ • vec3 (-(1 + deriv (spacelikeSolitonPsi lam μ) 0 ^ 2))
        ((1 - deriv (spacelikeSolitonPsi lam μ) 0 ^ 2) * cos (spacelikeSolitonTheta lam μ 0) +
          2 * deriv (spacelikeSolitonPsi lam μ) 0 * sin (spacelikeSolitonTheta lam μ 0))
        (-(2 * deriv (spacelikeSolitonPsi lam μ) 0) * cos (spacelikeSolitonTheta lam μ 0) +
          (1 - deriv (spacelikeSolitonPsi lam μ) 0 ^ 2) * sin (spacelikeSolitonTheta lam μ 0)) := by
    have huniq := existsUnique_lightConeNullNormal (hLC_c.mem_rightLightCone 0)
      (hLC_c.inner_T_self 0) (hLC_c.inner_r_T 0)
    have h1 := hLC_rot.inner_T_Y 0; rw [hT0_eq] at h1
    have h2 := hLC_rot.inner_r_Y 0; rw [hr0_eq] at h2
    exact huniq.unique ⟨hLC_rot.inner_Y_self 0, h1, h2⟩
      ⟨hLC_c.inner_Y_self 0, hLC_c.inner_T_Y 0, hLC_c.inner_r_Y 0⟩
  have hkg_cont : Continuous kg₀ :=
    (contDiff_jacobiSolitonCurvature cubicRoot_sum h12 h23).continuous
  obtain ⟨hr_eq, _, _⟩ := hasLightConeFrenet_unique hLC_rot hLC_c hkg_cont hr0_eq hT0_eq hY0_eq
  exact ⟨α, fun s ↦ congrFun hr_eq s⟩

/-- Exact hyperbolic boost periodicity for any nonconstant periodic soliton rotating around the
space-like `z`-axis with generator `c • vec3 0 0 1` (`c ≠ 0`): setting `μ = -c² < 0`, there exist
`lam` with `HasThreeRealCubicRoots lam μ` and `s₀ : ℝ` such that `k_g` is the `s₀`-translate of
`jacobiSolitonCurvature x₁ x₂ x₃`, and over the fundamental period `T₀ = solitonPeriod x₁ x₂ x₃`,
`r(s + T₀) = spacelikeRotMatrix w *ᵥ r(s)` with `w = spacelikeSolitonBoost lam μ > 0` when `c < 0`
and `w = -spacelikeSolitonBoost lam μ < 0` when `0 < c`. -/
theorem spacelike_periodic_soliton_rotation {r T Y : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ}
    {c P : ℝ} (hc : c ≠ 0) (hLift : HasPolarLift r ψ θ) (hLC : HasLightConeFrenet r T Y kg)
    (hCD : ContDiff ℝ 3 kg) (hP : 0 < P) (hper : Function.Periodic kg P)
    (hnc : ¬ ∃ c₀, ∀ s, kg s = c₀)
    (hAxis : ∀ s, deriv kg s • r s - kg s • T s = lorentzCross3 (c • vec3 0 0 1) (r s)) :
    let μ := -(c ^ 2)
    ∃ lam s₀ : ℝ, HasThreeRealCubicRoots lam μ ∧
      (∀ s, kg s = jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
        (cubicRoot3 lam μ) (s - s₀)) ∧
      let T₀ := solitonPeriod (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ)
      let w := if c < 0 then spacelikeSolitonBoost lam μ else -spacelikeSolitonBoost lam μ
      w ≠ 0 ∧ (c < 0 → 0 < w) ∧
        ∀ s, r (s + T₀) = (spacelikeRotMatrix w).mulVec (r s) := by
  intro μ
  obtain ⟨hμ, ⟨lam, hODE⟩, hsin, hmumd⟩ :=
    spacelike_soliton_axis_conservation hc hLift hLC hCD hAxis
  obtain ⟨hroots, s₀, hkg_eq⟩ :=
    exists_translate_jacobiSolitonCurvature_of_periodic hODE hP hper hnc
  refine ⟨lam, s₀, hroots, hkg_eq, ?_⟩
  set T₀ := solitonPeriod (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ)
  set w0 := spacelikeSolitonBoost lam μ
  have hw0_pos : 0 < w0 := spacelikeSolitonBoost_pos hμ hroots
  have hrt_eq : √(-μ) = |c| := by
    dsimp only [μ]; rw [neg_neg, sqrt_sq_eq_abs]
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hsqrt : √(-μ) = -c := by rw [hrt_eq, abs_of_neg hc_neg]
    have hsin' : ∀ s, ψ s * sin (θ s) = -kg s / √(-μ) := fun s ↦ by
      rw [hsin s, hsqrt]; ring
    have hmumd' : ∀ s, cos (θ s) + deriv ψ s * sin (θ s) = -deriv kg s / √(-μ) := fun s ↦ by
      rw [hmumd s, hsqrt]; ring
    obtain ⟨α, hα⟩ := spacelike_match_canonical_of_neg_axis hμ hroots hLift hLC hkg_eq hsin' hmumd'
    have hrot : ∀ s, r (s + T₀) = (spacelikeRotMatrix w0).mulVec (r s) := fun s ↦ by
      have h1 := hα (s - s₀ + T₀)
      have h2 := hα (s - s₀)
      rw [show s - s₀ + T₀ + s₀ = s + T₀ by ring] at h1
      rw [sub_add_cancel] at h2
      have h3 := congrArg ((spacelikeRotMatrix (-α)).mulVec) h1
      rw [spacelikeRotMatrix_mulVec_mulVec, neg_add_cancel, spacelikeRotMatrix_zero,
        Matrix.one_mulVec, spacelikeSolitonCurve_add_period hμ hroots, ← h2,
        spacelikeRotMatrix_mulVec_mulVec, spacelikeRotMatrix_mulVec_mulVec] at h3
      rw [h3]; congr 2; ring
    have hw_eq : (if c < 0 then w0 else -w0) = w0 := ite_eq_left_iff.mpr (fun h ↦ (h hc_neg).elim)
    rw [hw_eq]
    exact ⟨hw0_pos.ne', fun _ ↦ hw0_pos, hrot⟩
  · have hsqrt : √(-μ) = c := by rw [hrt_eq, abs_of_pos hc_pos]
    let refl : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun v ↦ vec3 (v 0) (v 1) (-v 2)
    let r' : ℝ → Fin 3 → ℝ := fun s ↦ refl (r (s₀ - s))
    let T' : ℝ → Fin 3 → ℝ := fun s ↦ -(refl (T (s₀ - s)))
    let Y' : ℝ → Fin 3 → ℝ := fun s ↦ refl (Y (s₀ - s))
    let ψ' : ℝ → ℝ := fun s ↦ ψ (s₀ - s)
    let θ' : ℝ → ℝ := fun s ↦ -θ (s₀ - s)
    let kg' : ℝ → ℝ := fun s ↦ kg (s₀ - s)
    have hLift' : HasPolarLift r' ψ' θ' :=
      { contDiff_ψ := hLift.contDiff_ψ.comp (contDiff_const.sub contDiff_id)
        contDiff_θ := (hLift.contDiff_θ.comp (contDiff_const.sub contDiff_id)).neg
        ψ_pos := fun s ↦ hLift.ψ_pos (s₀ - s)
        eq_polar := fun s ↦ by
          ext i; fin_cases i
          · simp [r', refl, ψ', hLift.eq_polar]
          · simp [r', refl, ψ', θ', hLift.eq_polar]
          · simp [r', refl, ψ', θ', hLift.eq_polar]
        hasDerivAt_θ := fun s ↦ by
          have h := ((hLift.hasDerivAt_θ (s₀ - s)).comp s ((hasDerivAt_id' s).const_sub s₀)).neg
          refine h.congr_deriv ?_
          simp only [ψ']; ring }
    have hLC' : HasLightConeFrenet r' T' Y' kg' := hasLightConeFrenet_reflect_z_neg hLC s₀
    have hkg'_eq : ∀ s, kg' s = jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
        (cubicRoot3 lam μ) (s - 0) := fun s ↦ by
      change kg (s₀ - s) = jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
        (cubicRoot3 lam μ) (s - 0)
      rw [hkg_eq (s₀ - s), sub_zero, show s₀ - s - s₀ = -s by ring, jacobiSolitonCurvature_neg]
    have hsin' : ∀ s, ψ' s * sin (θ' s) = -kg' s / √(-μ) := fun s ↦ by
      simp only [ψ', θ', kg', sin_neg, mul_neg, hsin (s₀ - s), hsqrt, neg_div]
    have hmumd' : ∀ s, cos (θ' s) + deriv ψ' s * sin (θ' s) = -deriv kg' s / √(-μ) := fun s ↦ by
      have hdψ' : deriv ψ' s = -deriv ψ (s₀ - s) := by
        have h := ((hLift.contDiff_ψ.differentiable (by simp) (s₀ - s)).hasDerivAt.comp s
          ((hasDerivAt_id' s).const_sub s₀))
        simpa [ψ', Function.comp_def] using h.deriv
      have hdkg' : deriv kg' s = -deriv kg (s₀ - s) := by
        have h := ((hCD.differentiable (by norm_num) (s₀ - s)).hasDerivAt.comp s
          ((hasDerivAt_id' s).const_sub s₀))
        simpa [kg', Function.comp_def] using h.deriv
      have hm := hmumd (s₀ - s)
      simp only [θ', cos_neg, sin_neg, hdψ', hdkg', hsqrt]
      rw [neg_neg]; linarith
    obtain ⟨α, hα⟩ := spacelike_match_canonical_of_neg_axis hμ hroots hLift' hLC' hkg'_eq
      hsin' hmumd'
    have hrot' : ∀ s, r' (s + T₀) = (spacelikeRotMatrix w0).mulVec (r' s) := fun s ↦ by
      have h1 := hα (s + T₀); have h2 := hα s
      simp only [add_zero] at h1 h2
      have h3 := congrArg ((spacelikeRotMatrix (-α)).mulVec) h1
      rw [spacelikeRotMatrix_mulVec_mulVec, neg_add_cancel, spacelikeRotMatrix_zero,
        Matrix.one_mulVec, spacelikeSolitonCurve_add_period hμ hroots, ← h2,
        spacelikeRotMatrix_mulVec_mulVec, spacelikeRotMatrix_mulVec_mulVec] at h3
      rw [h3]; congr 2; ring
    have hrefl_comm : ∀ w v, (spacelikeRotMatrix w).mulVec (refl v) =
        refl ((spacelikeRotMatrix w).mulVec v) := fun w v ↦ by
      ext i; fin_cases i
      · simp [refl, spacelikeRotMatrix_mulVec]
      · simp [refl, spacelikeRotMatrix_mulVec]
      · simp [refl, spacelikeRotMatrix_mulVec]
    have hrefl_invol : ∀ v, refl (refl v) = v := fun v ↦ by
      ext i; fin_cases i <;> simp [refl]
    have hrot : ∀ s, r (s + T₀) = (spacelikeRotMatrix (-w0)).mulVec (r s) := fun s ↦ by
      have h := hrot' (s₀ - s - T₀)
      dsimp only [r'] at h
      rw [show s₀ - (s₀ - s - T₀ + T₀) = s by ring,
        show s₀ - (s₀ - s - T₀) = s + T₀ by ring, hrefl_comm] at h
      have h1 := congrArg refl h
      rw [hrefl_invol, hrefl_invol] at h1
      have h2 := congrArg ((spacelikeRotMatrix (-w0)).mulVec) h1
      rw [spacelikeRotMatrix_mulVec_mulVec, neg_add_cancel, spacelikeRotMatrix_zero,
        Matrix.one_mulVec] at h2
      exact h2.symm
    have hw_eq : (if c < 0 then w0 else -w0) = -w0 :=
      ite_eq_right_iff.mpr (fun h ↦ (not_lt_of_ge hc_pos.le h).elim)
    rw [hw_eq]
    exact ⟨neg_ne_zero.mpr hw0_pos.ne', fun h ↦ (not_lt_of_ge hc_pos.le h).elim, hrot⟩

/-- Proposition 4.19: for every nonconstant periodic light-cone soliton
rotating around the space-like `z`-axis, the radial function `ψ` is unbounded above and has
infimum `0`. -/
theorem spacelike_soliton_prop413 {r T Y : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ}
    {c P : ℝ} (hc : c ≠ 0) (hLift : HasPolarLift r ψ θ) (hLC : HasLightConeFrenet r T Y kg)
    (hCD : ContDiff ℝ 3 kg) (hP : 0 < P) (hper : Function.Periodic kg P)
    (hnc : ¬ ∃ c₀, ∀ s, kg s = c₀)
    (hAxis : ∀ s, deriv kg s • r s - kg s • T s = lorentzCross3 (c • vec3 0 0 1) (r s)) :
    ¬ BddAbove (Set.range ψ) ∧ IsGLB (Set.range ψ) 0 ∧ sInf (Set.range ψ) = 0 := by
  obtain ⟨hμ, _, hsin, hmumd⟩ := spacelike_soliton_axis_conservation hc hLift hLC hCD hAxis
  obtain ⟨lam, s₀, hroots, hkg_eq, hw_ne, _, hrot⟩ :=
    spacelike_periodic_soliton_rotation hc hLift hLC hCD hP hper hnc hAxis
  set x₁ := cubicRoot1 lam (-(c ^ 2))
  set x₂ := cubicRoot2 lam (-(c ^ 2))
  set x₃ := cubicRoot3 lam (-(c ^ 2))
  set T₀ := solitonPeriod x₁ x₂ x₃
  have hx1_neg : x₁ < 0 := cubicRoot1_neg hroots
  have hx2_pos : 0 < x₂ := cubicRoot2_pos_of_mu_neg hroots hμ
  have h12 : x₁ < x₂ := cubicRoot1_lt_cubicRoot2 hroots
  have h23 : x₂ < x₃ := cubicRoot2_lt_cubicRoot3 hroots
  have hT₀_pos : 0 < T₀ := solitonPeriod_pos h12 h23
  have hkg_cont : Continuous kg := hCD.continuous
  have hkg0 : kg s₀ = x₁ := by
    rw [hkg_eq s₀, sub_self]; exact jacobiSolitonCurvature_zero x₁ x₂ x₃
  have hkg_half : kg (s₀ + T₀ / 2) = x₂ := by
    rw [hkg_eq, add_sub_cancel_left]; exact jacobiSolitonCurvature_half_period h12 h23
  have hkg_full : kg (s₀ + T₀) = x₁ := by
    rw [hkg_eq, add_sub_cancel_left]
    have hp := periodic_jacobiSolitonCurvature h12 h23 0
    rwa [zero_add, jacobiSolitonCurvature_zero] at hp
  obtain ⟨u₁, hu₁, hkg_u1⟩ := intermediate_value_Icc (by linarith : s₀ ≤ s₀ + T₀ / 2)
    hkg_cont.continuousOn (show (0 : ℝ) ∈ Icc (kg s₀) (kg (s₀ + T₀ / 2)) by
      rw [hkg0, hkg_half]; exact ⟨hx1_neg.le, hx2_pos.le⟩)
  obtain ⟨u₂, hu₂, hkg_u2⟩ := intermediate_value_Icc' (by linarith : s₀ + T₀ / 2 ≤ s₀ + T₀)
    hkg_cont.continuousOn (show (0 : ℝ) ∈ Icc (kg (s₀ + T₀)) (kg (s₀ + T₀ / 2)) by
      rw [hkg_full, hkg_half]; exact ⟨hx1_neg.le, hx2_pos.le⟩)
  have hsin_u1 : sin (θ u₁) = 0 := by
    have h := hsin u₁; rw [hkg_u1, zero_div] at h
    exact (mul_eq_zero.mp h).resolve_left (hLift.ψ_pos u₁).ne'
  have hsin_u2 : sin (θ u₂) = 0 := by
    have h := hsin u₂; rw [hkg_u2, zero_div] at h
    exact (mul_eq_zero.mp h).resolve_left (hLift.ψ_pos u₂).ne'
  have hcos_pm : ∀ u, sin (θ u) = 0 → cos (θ u) = 1 ∨ cos (θ u) = -1 := fun u hu ↦ by
    have h := sin_sq_add_cos_sq (θ u); rw [hu] at h
    rcases sq_eq_one_iff.mp (by linarith : cos (θ u) ^ 2 = 1) with h1 | h2
    exacts [Or.inl h1, Or.inr h2]
  have hdkg_u1_pos : 0 < deriv kg u₁ := by
    have hmono := strictMonoOn_jacobiSolitonCurvature h12 h23
    have hu1_lt : u₁ < s₀ + T₀ / 2 := lt_of_le_of_ne hu₁.2 (fun h ↦ by
      rw [h, hkg_half] at hkg_u1; linarith)
    have hderiv_nonneg : 0 ≤ deriv kg u₁ := by
      refine ge_of_tendsto (hCD.differentiable (by simp) u₁).hasDerivAt.tendsto_slope_zero_right ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hu1_lt)] with δ hδ
      have h1 : (u₁ - s₀) ∈ Icc 0 (T₀ / 2) := ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩
      have h2 : (u₁ + δ - s₀) ∈ Icc 0 (T₀ / 2) :=
        ⟨by linarith [hu₁.1, hδ.1], by linarith [hu₁.2, hδ.2]⟩
      have hst : kg u₁ < kg (u₁ + δ) := by
        rw [hkg_eq u₁, hkg_eq (u₁ + δ)]
        exact hmono h1 h2 (by linarith [hδ.1])
      change 0 ≤ δ⁻¹ • (kg (u₁ + δ) - kg u₁)
      rw [smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hδ.1.le) (sub_nonneg.mpr hst.le)
    have hne : deriv kg u₁ ≠ 0 := by
      intro h0
      have hm := hmumd u₁; rw [hsin_u1, mul_zero, add_zero, h0, zero_div] at hm
      rcases hcos_pm u₁ hsin_u1 with h1 | h1 <;> linarith
    exact lt_of_le_of_ne hderiv_nonneg hne.symm
  have hdkg_u2_neg : deriv kg u₂ < 0 := by
    have hanti := strictAntiOn_jacobiSolitonCurvature h12 h23
    have hu2_lt : u₂ < s₀ + T₀ := lt_of_le_of_ne hu₂.2 (fun h ↦ by
      rw [h, hkg_full] at hkg_u2; linarith)
    have hderiv_nonpos : deriv kg u₂ ≤ 0 := by
      refine le_of_tendsto (hCD.differentiable (by simp) u₂).hasDerivAt.tendsto_slope_zero_right ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hu2_lt)] with δ hδ
      have h1 : (u₂ - s₀) ∈ Icc (T₀ / 2) T₀ := ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩
      have h2 : (u₂ + δ - s₀) ∈ Icc (T₀ / 2) T₀ :=
        ⟨by linarith [hu₂.1, hδ.1], by linarith [hu₂.2, hδ.2]⟩
      have hst : kg (u₂ + δ) < kg u₂ := by
        rw [hkg_eq u₂, hkg_eq (u₂ + δ)]
        exact hanti h1 h2 (by linarith [hδ.1])
      change δ⁻¹ • (kg (u₂ + δ) - kg u₂) ≤ 0
      rw [smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hδ.1.le) (sub_nonpos.mpr hst.le)
    have hne : deriv kg u₂ ≠ 0 := by
      intro h0
      have hm := hmumd u₂; rw [hsin_u2, mul_zero, add_zero, h0, zero_div] at hm
      rcases hcos_pm u₂ hsin_u2 with h1 | h1 <;> linarith
    exact lt_of_le_of_ne hderiv_nonpos hne
  have hcos_u1 : cos (θ u₁) = deriv kg u₁ / c := by
    have hm := hmumd u₁; rw [hsin_u1, mul_zero, add_zero] at hm; exact hm
  have hcos_u2 : cos (θ u₂) = deriv kg u₂ / c := by
    have hm := hmumd u₂; rw [hsin_u2, mul_zero, add_zero] at hm; exact hm
  have hneg_cos : ∃ s₁, cos (θ s₁) = -1 := by
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · refine ⟨u₁, ?_⟩
      have hlt : cos (θ u₁) < 0 := hcos_u1 ▸ div_neg_of_pos_of_neg hdkg_u1_pos hc_neg
      rcases hcos_pm u₁ hsin_u1 with h1 | h1 <;> linarith
    · refine ⟨u₂, ?_⟩
      have hlt : cos (θ u₂) < 0 := hcos_u2 ▸ div_neg_of_neg_of_pos hdkg_u2_neg hc_pos
      rcases hcos_pm u₂ hsin_u2 with h1 | h1 <;> linarith
  have hpos_cos : ∃ s₂, cos (θ s₂) = 1 := by
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · refine ⟨u₂, ?_⟩
      have hgt : 0 < cos (θ u₂) := hcos_u2 ▸ div_pos_of_neg_of_neg hdkg_u2_neg hc_neg
      rcases hcos_pm u₂ hsin_u2 with h1 | h1 <;> linarith
    · refine ⟨u₁, ?_⟩
      have hgt : 0 < cos (θ u₁) := hcos_u1 ▸ div_pos hdkg_u1_pos hc_pos
      rcases hcos_pm u₁ hsin_u1 with h1 | h1 <;> linarith
  exact spacelike_soliton_unbounded_and_inf_zero_of_rot hLift hw_ne hrot hneg_cos hpos_cos

/-- Specialization of Proposition 4.19 to the explicit canonical global `μ < 0` soliton radial
profile `spacelikeSolitonPsi lam μ`. -/
theorem spacelikeSolitonPsi_unbounded_and_inf_zero {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) :
    ¬ BddAbove (Set.range (spacelikeSolitonPsi lam μ)) ∧
      IsGLB (Set.range (spacelikeSolitonPsi lam μ)) 0 ∧
      sInf (Set.range (spacelikeSolitonPsi lam μ)) = 0 := by
  obtain ⟨_, hLift, hLC, hSol, hAxis, _, _, _, _, _⟩ := spacelikeSoliton_exists_global hμ hroots
  have h12 : cubicRoot1 lam μ < cubicRoot2 lam μ := cubicRoot1_lt_cubicRoot2 hroots
  have h23 : cubicRoot2 lam μ < cubicRoot3 lam μ := cubicRoot2_lt_cubicRoot3 hroots
  have hnc : ¬ ∃ c₀, ∀ s, jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
      (cubicRoot3 lam μ) s = c₀ := by
    rintro ⟨c₀, hc₀⟩
    have h0 := hc₀ 0; rw [jacobiSolitonCurvature_zero] at h0
    have h1 := hc₀ (solitonPeriod (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ) / 2)
    rw [jacobiSolitonCurvature_half_period h12 h23] at h1
    linarith
  exact spacelike_soliton_prop413 (neg_ne_zero.mpr (sqrt_pos.mpr (neg_pos.mpr hμ)).ne')
    hLift hLC (hSol.contDiff_kg.of_le (by simp)) (solitonPeriod_pos h12 h23)
    (periodic_jacobiSolitonCurvature h12 h23) hnc hAxis

/-! ### 2. Corollary 4.20: period-end angles `θ(nT)` -/

/-- Exact trigonometric values at integer multiples of the period when `θ(0) = π / 2`:
`sin θ(nT) = 1 / cosh (n w)` and `cos θ(nT) = sinh (n w) / cosh (n w)`. -/
theorem spacelike_soliton_trig_mul_period {r : ℝ → Fin 3 → ℝ} {ψ θ : ℝ → ℝ} {T w : ℝ}
    (hLift : HasPolarLift r ψ θ) (hθ0 : θ 0 = π / 2)
    (hrot : ∀ s, r (s + T) = (spacelikeRotMatrix w).mulVec (r s)) (n : ℕ) :
    sin (θ ((n : ℝ) * T)) = 1 / cosh ((n : ℝ) * w) ∧
      cos (θ ((n : ℝ) * T)) = sinh ((n : ℝ) * w) / cosh ((n : ℝ) * w) := by
  have hit := spacelike_soliton_iterate_polar hLift hrot n 0
  rw [zero_add, hθ0, cos_pi_div_two, sin_pi_div_two, mul_zero, add_zero, one_mul] at hit
  have hψ0_ne : ψ 0 ≠ 0 := (hLift.ψ_pos 0).ne'
  have hch_ne : cosh ((n : ℝ) * w) ≠ 0 := (cosh_pos _).ne'
  refine ⟨?_, ?_⟩
  · have h := hit.2.2; rw [hit.1] at h
    have h1 : (cosh ((n : ℝ) * w) * sin (θ ((n : ℝ) * T))) * ψ 0 = 1 * ψ 0 := by linarith
    have h2 : cosh ((n : ℝ) * w) * sin (θ ((n : ℝ) * T)) = 1 :=
      mul_right_cancel₀ hψ0_ne h1
    exact (eq_div_iff hch_ne).mpr (by linarith)
  · have h := hit.2.1; rw [hit.1] at h
    have h1 : (cosh ((n : ℝ) * w) * cos (θ ((n : ℝ) * T))) * ψ 0 =
        sinh ((n : ℝ) * w) * ψ 0 := by linarith
    have h2 : cosh ((n : ℝ) * w) * cos (θ ((n : ℝ) * T)) = sinh ((n : ℝ) * w) :=
      mul_right_cancel₀ hψ0_ne h1
    exact (eq_div_iff hch_ne).mpr (by linarith)

private lemma spacelike_theta_step {θ : ℝ → ℝ} {a b s₁ s₂ : ℝ} {n : ℕ}
    (hθ_cont : Continuous θ) (hθ_mono : StrictMono θ)
    (hs1 : s₁ ∈ Ioo a b) (hs2 : s₂ ∈ Ioo s₁ b)
    (hpos1 : ∀ s ∈ Ico a s₁, 0 < sin (θ s)) (hzero1 : sin (θ s₁) = 0)
    (hneg : ∀ s ∈ Ioo s₁ s₂, sin (θ s) < 0) (hzero2 : sin (θ s₂) = 0)
    (hpos2 : ∀ s ∈ Ioc s₂ b, 0 < sin (θ s))
    (ha : θ a ∈ Ioo (2 * (n : ℝ) * π) ((2 * (n : ℝ) + 1) * π)) :
    θ b ∈ Ioo (2 * ((n + 1 : ℕ) : ℝ) * π) ((2 * ((n + 1 : ℕ) : ℝ) + 1) * π) := by
  have hθ_s1 : θ s₁ = (2 * (n : ℝ) + 1) * π := by
    have hgt : 2 * (n : ℝ) * π < θ s₁ := lt_trans ha.1 (hθ_mono hs1.1)
    have hle : θ s₁ ≤ (2 * (n : ℝ) + 1) * π := by
      by_contra hnot; push Not at hnot
      have hmem : (2 * (n : ℝ) + 1) * π ∈ Icc (θ a) (θ s₁) := ⟨ha.2.le, hnot.le⟩
      obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc hs1.1.le hθ_cont.continuousOn hmem
      have hu_lt : u < s₁ := lt_of_le_of_ne hu.2 (fun h ↦ by subst h; linarith)
      have hsu := hpos1 u ⟨hu.1, hu_lt⟩
      rw [hu_eq, show (2 * (n : ℝ) + 1) * π = ((2 * n + 1 : ℤ) : ℝ) * π by push_cast; ring,
        sin_int_mul_pi] at hsu
      exact lt_irrefl 0 hsu
    rcases eq_or_lt_of_le hle with h | hlt
    · exact h
    · exfalso
      have hpos : 0 < sin (θ s₁) := by
        rw [show θ s₁ = (θ s₁ - 2 * (n : ℝ) * π) + (n : ℝ) * (2 * π) by ring,
          sin_add_nat_mul_two_pi]
        exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      linarith
  have hθ_s2 : θ s₂ = (2 * (n : ℝ) + 2) * π := by
    have hgt : (2 * (n : ℝ) + 1) * π < θ s₂ := hθ_s1 ▸ hθ_mono hs2.1
    have hle : θ s₂ ≤ (2 * (n : ℝ) + 2) * π := by
      by_contra hnot; push Not at hnot
      have hmem : (2 * (n : ℝ) + 2) * π ∈ Icc (θ s₁) (θ s₂) :=
        ⟨by rw [hθ_s1]; linarith [pi_pos], hnot.le⟩
      obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc hs2.1.le hθ_cont.continuousOn hmem
      have hu_gt : s₁ < u :=
        lt_of_le_of_ne hu.1 (fun h ↦ by subst h; rw [hθ_s1] at hu_eq; linarith [pi_pos])
      have hu_lt : u < s₂ := lt_of_le_of_ne hu.2 (fun h ↦ by subst h; linarith)
      have hsu := hneg u ⟨hu_gt, hu_lt⟩
      rw [hu_eq, show (2 * (n : ℝ) + 2) * π = ((2 * n + 2 : ℤ) : ℝ) * π by push_cast; ring,
        sin_int_mul_pi] at hsu
      exact lt_irrefl 0 hsu
    rcases eq_or_lt_of_le hle with h | hlt
    · exact h
    · exfalso
      have hneg_s : sin (θ s₂) < 0 := by
        have h1 : sin (θ s₂) = -sin (θ s₂ - (2 * (n : ℝ) + 1) * π) := by
          have harg : θ s₂ = (θ s₂ - (2 * (n : ℝ) + 1) * π + π) + (n : ℝ) * (2 * π) := by ring
          rw [harg, sin_add_nat_mul_two_pi, sin_add_pi]
          ring_nf
        rw [h1]
        exact neg_lt_zero.mpr (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      linarith
  have hgt_b : 2 * ((n + 1 : ℕ) : ℝ) * π < θ b := by
    have : 2 * ((n + 1 : ℕ) : ℝ) * π = (2 * (n : ℝ) + 2) * π := by push_cast; ring
    rw [this, ← hθ_s2]; exact hθ_mono hs2.2
  have hlt_b : θ b < (2 * ((n + 1 : ℕ) : ℝ) + 1) * π := by
    by_contra hnot; push Not at hnot
    have hmem : (2 * ((n + 1 : ℕ) : ℝ) + 1) * π ∈ Icc (θ s₂) (θ b) :=
      ⟨by rw [hθ_s2]; push_cast; linarith [pi_pos], hnot⟩
    obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc hs2.2.le hθ_cont.continuousOn hmem
    have hu_gt : s₂ < u := lt_of_le_of_ne hu.1 (fun h ↦ by
      subst h; rw [hθ_s2] at hu_eq; push_cast at hu_eq; linarith [pi_pos])
    have hsu := hpos2 u ⟨hu_gt, hu.2⟩
    rw [hu_eq, show (2 * ((n + 1 : ℕ) : ℝ) + 1) * π = ((2 * (n + 1) + 1 : ℤ) : ℝ) * π by
      push_cast; ring, sin_int_mul_pi] at hsu
    exact lt_irrefl 0 hsu
  exact ⟨hgt_b, hlt_b⟩

/-- General Corollary 4.20 mechanism: given hyperbolic boost periodicity with `w > 0`,
`θ(0) = π / 2`, and two sign-change zeros `0 < s₁ < s₂ < T` of `sin ∘ θ` in `[0, T]`, for every
`n : ℕ`, `θ(nT) - 2nπ = arcsin (1 / cosh (n w))`, hence `2nπ < θ(nT) < (4n + 1)π / 2` for
`n ≥ 1`, `n ↦ θ(nT) - 2nπ` is strictly decreasing on `ℕ`, and `θ(nT) - 2nπ → 0` as `n → ∞`. -/
theorem spacelike_soliton_cor414_of_rot {r : ℝ → Fin 3 → ℝ} {ψ θ : ℝ → ℝ} {T w s₁ s₂ : ℝ}
    (hLift : HasPolarLift r ψ θ) (hθ0 : θ 0 = π / 2) (hw : 0 < w)
    (hrot : ∀ s, r (s + T) = (spacelikeRotMatrix w).mulVec (r s))
    (hs1 : s₁ ∈ Ioo 0 T) (hs2 : s₂ ∈ Ioo s₁ T)
    (hpos1 : ∀ s ∈ Ico 0 s₁, 0 < sin (θ s)) (hzero1 : sin (θ s₁) = 0)
    (hneg : ∀ s ∈ Ioo s₁ s₂, sin (θ s) < 0) (hzero2 : sin (θ s₂) = 0)
    (hpos2 : ∀ s ∈ Ioc s₂ T, 0 < sin (θ s)) :
    (∀ n : ℕ, θ ((n : ℝ) * T) - 2 * (n : ℝ) * π = arcsin (1 / cosh ((n : ℝ) * w))) ∧
      (∀ n : ℕ, 0 < n →
        2 * (n : ℝ) * π < θ ((n : ℝ) * T) ∧ θ ((n : ℝ) * T) < (4 * (n : ℝ) + 1) * π / 2) ∧
      StrictAnti (fun n : ℕ ↦ θ ((n : ℝ) * T) - 2 * (n : ℝ) * π) ∧
      Tendsto (fun n : ℕ ↦ θ ((n : ℝ) * T) - 2 * (n : ℝ) * π) atTop (𝓝 0) := by
  have hθ_cont : Continuous θ := hLift.contDiff_θ.continuous
  have hθ_mono : StrictMono θ :=
    strictMono_of_deriv_pos fun s ↦ by
      rw [(hLift.hasDerivAt_θ s).deriv]; exact inv_pos.mpr (hLift.ψ_pos s)
  have hsin_same_sign : ∀ (n : ℕ) (s : ℝ),
      ψ (s + (n : ℝ) * T) * sin (θ (s + (n : ℝ) * T)) = sin (θ s) * ψ s := fun n s ↦
    (spacelike_soliton_iterate_polar hLift hrot n s).2.2
  have hband : ∀ n : ℕ, θ ((n : ℝ) * T) ∈ Ioo (2 * (n : ℝ) * π) ((2 * (n : ℝ) + 1) * π) := by
    intro n; induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, hθ0]
      exact ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    | succ k ih =>
      exact spacelike_theta_step hθ_cont hθ_mono
        (a := (k : ℝ) * T) (b := ((k + 1 : ℕ) : ℝ) * T)
        (s₁ := s₁ + (k : ℝ) * T) (s₂ := s₂ + (k : ℝ) * T) (n := k)
        ⟨by linarith [hs1.1], by push_cast; linarith [hs1.2]⟩
        ⟨by linarith [hs2.1], by push_cast; linarith [hs2.2]⟩
        (fun s hs ↦ by
          have h := hsin_same_sign k (s - (k : ℝ) * T)
          rw [sub_add_cancel] at h
          have hp := hpos1 (s - (k : ℝ) * T) ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hψ1 := hLift.ψ_pos s; have hψ2 := hLift.ψ_pos (s - (k : ℝ) * T)
          nlinarith)
        (by
          have h := hsin_same_sign k s₁
          rw [hzero1, zero_mul] at h
          exact (mul_eq_zero.mp h).resolve_left (hLift.ψ_pos _).ne')
        (fun s hs ↦ by
          have h := hsin_same_sign k (s - (k : ℝ) * T)
          rw [sub_add_cancel] at h
          have hn := hneg (s - (k : ℝ) * T) ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hψ1 := hLift.ψ_pos s; have hψ2 := hLift.ψ_pos (s - (k : ℝ) * T)
          nlinarith)
        (by
          have h := hsin_same_sign k s₂
          rw [hzero2, zero_mul] at h
          exact (mul_eq_zero.mp h).resolve_left (hLift.ψ_pos _).ne')
        (fun s hs ↦ by
          have h := hsin_same_sign k (s - (k : ℝ) * T)
          rw [sub_add_cancel] at h
          have hp := hpos2 (s - (k : ℝ) * T)
            ⟨by linarith [hs.1], by push_cast at hs; linarith [hs.2]⟩
          have hψ1 := hLift.ψ_pos s; have hψ2 := hLift.ψ_pos (s - (k : ℝ) * T)
          nlinarith)
        ih
  have hexact : ∀ n : ℕ, θ ((n : ℝ) * T) - 2 * (n : ℝ) * π = arcsin (1 / cosh ((n : ℝ) * w)) := by
    intro n
    have htrig := spacelike_soliton_trig_mul_period hLift hθ0 hrot n
    have hb := hband n
    have hcos_nn : 0 ≤ cos (θ ((n : ℝ) * T) - 2 * (n : ℝ) * π) := by
      rw [show θ ((n : ℝ) * T) - 2 * (n : ℝ) * π = θ ((n : ℝ) * T) - (n : ℝ) * (2 * π) by ring,
        cos_sub_nat_mul_two_pi, htrig.2]
      exact div_nonneg (sinh_nonneg_iff.mpr (mul_nonneg (Nat.cast_nonneg n) hw.le))
        (cosh_pos _).le
    have hle_half : θ ((n : ℝ) * T) - 2 * (n : ℝ) * π ≤ π / 2 := by
      by_contra hnot; push Not at hnot
      have hneg_c : cos (θ ((n : ℝ) * T) - 2 * (n : ℝ) * π) < 0 :=
        cos_neg_of_pi_div_two_lt_of_lt hnot (by linarith [hb.2])
      linarith
    have hsin_eq : sin (θ ((n : ℝ) * T) - 2 * (n : ℝ) * π) = 1 / cosh ((n : ℝ) * w) := by
      rw [show θ ((n : ℝ) * T) - 2 * (n : ℝ) * π = θ ((n : ℝ) * T) - (n : ℝ) * (2 * π) by ring,
        sin_sub_nat_mul_two_pi, htrig.1]
    rw [← hsin_eq, arcsin_sin (by linarith [hb.1, pi_pos]) hle_half]
  have hbounds : ∀ n : ℕ, 0 < n →
      2 * (n : ℝ) * π < θ ((n : ℝ) * T) ∧ θ ((n : ℝ) * T) < (4 * (n : ℝ) + 1) * π / 2 := by
    intro n hn
    have hnw_pos : 0 < (n : ℝ) * w := mul_pos (Nat.cast_pos.mpr hn) hw
    have hch_gt1 : 1 < cosh ((n : ℝ) * w) := one_lt_cosh.mpr hnw_pos.ne'
    have hinv_pos : 0 < 1 / cosh ((n : ℝ) * w) := div_pos one_pos (cosh_pos _)
    have hinv_lt1 : 1 / cosh ((n : ℝ) * w) < 1 := (div_lt_one (cosh_pos _)).mpr hch_gt1
    have h1 : 0 < arcsin (1 / cosh ((n : ℝ) * w)) := arcsin_pos.mpr hinv_pos
    have h2 : arcsin (1 / cosh ((n : ℝ) * w)) < π / 2 := arcsin_lt_pi_div_two.mpr hinv_lt1
    have heq := hexact n
    exact ⟨by linarith, by linarith⟩
  have hanti : StrictAnti (fun n : ℕ ↦ θ ((n : ℝ) * T) - 2 * (n : ℝ) * π) := by
    intro m n hmn
    dsimp only
    rw [hexact m, hexact n]
    have hmw_lt : (m : ℝ) * w < (n : ℝ) * w :=
      mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hmn) hw
    have hch_lt : cosh ((m : ℝ) * w) < cosh ((n : ℝ) * w) :=
      cosh_lt_cosh.mpr (by
        rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg m) hw.le),
          abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hw.le)]
        exact hmw_lt)
    have hdiv_lt : 1 / cosh ((n : ℝ) * w) < 1 / cosh ((m : ℝ) * w) :=
      one_div_lt_one_div_of_lt (cosh_pos _) hch_lt
    exact arcsin_lt_arcsin (by linarith [div_pos one_pos (cosh_pos ((n : ℝ) * w))]) hdiv_lt
      ((div_le_one (cosh_pos _)).mpr (one_le_cosh _))
  have htend : Tendsto (fun n : ℕ ↦ θ ((n : ℝ) * T) - 2 * (n : ℝ) * π) atTop (𝓝 0) := by
    rw [show (fun n : ℕ ↦ θ ((n : ℝ) * T) - 2 * (n : ℝ) * π) =
        fun n : ℕ ↦ arcsin (1 / cosh ((n : ℝ) * w)) from funext hexact]
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * w) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hw
    have h2 : Tendsto (fun n : ℕ ↦ cosh ((n : ℝ) * w)) atTop atTop :=
      tendsto_cosh_atTop.comp h1
    have h3 : Tendsto (fun n : ℕ ↦ 1 / cosh ((n : ℝ) * w)) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h2
    have h4 : Tendsto (fun n : ℕ ↦ arcsin (1 / cosh ((n : ℝ) * w))) atTop (𝓝 (arcsin 0)) :=
      (continuous_arcsin.tendsto 0).comp h3
    rwa [arcsin_zero] at h4
  exact ⟨hexact, hbounds, hanti, htend⟩

private lemma jacobiSolitonCurvature_sign_pattern {lam μ s₀ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ)
    (hneg0 : jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
      (cubicRoot3 lam μ) (-s₀) < 0) :
    let x₁ := cubicRoot1 lam μ; let x₂ := cubicRoot2 lam μ; let x₃ := cubicRoot3 lam μ
    let T₀ := solitonPeriod x₁ x₂ x₃
    let kg : ℝ → ℝ := fun s ↦ jacobiSolitonCurvature x₁ x₂ x₃ (s - s₀)
    ∃ s₁ ∈ Ioo 0 T₀, ∃ s₂ ∈ Ioo s₁ T₀,
      (∀ s ∈ Ico 0 s₁, kg s < 0) ∧ kg s₁ = 0 ∧
      (∀ s ∈ Ioo s₁ s₂, 0 < kg s) ∧ kg s₂ = 0 ∧
      (∀ s ∈ Ioc s₂ T₀, kg s < 0) := by
  intro x₁ x₂ x₃ T₀ kg
  have hx1_neg : x₁ < 0 := cubicRoot1_neg hroots
  have h12 : x₁ < x₂ := cubicRoot1_lt_cubicRoot2 hroots
  have h23 : x₂ < x₃ := cubicRoot2_lt_cubicRoot3 hroots
  have hT₀_pos : 0 < T₀ := solitonPeriod_pos h12 h23
  have hper := periodic_jacobiSolitonCurvature h12 h23
  have hmono := strictMonoOn_jacobiSolitonCurvature h12 h23
  have hanti := strictAntiOn_jacobiSolitonCurvature h12 h23
  have hprops := spacelike_first_zero_props hμ hroots
  set z₁ := spacelikeFirstZero lam μ
  have hz1_pos : 0 < z₁ := hprops.2.2.2.1
  have hz1_lt : z₁ < T₀ / 2 := hprops.2.2.2.2.1
  have hkg_z1 : jacobiSolitonCurvature x₁ x₂ x₃ z₁ = 0 := by
    rw [jacobiSolitonCurvature_apply, jacobiSn_def]
    have hrt_pos : 0 < √(x₃ - x₁) := sqrt_pos.mpr (by linarith)
    have harg : √(x₃ - x₁) / 2 * z₁ =
        legendreF (arcsin √(-x₁ / (x₂ - x₁))) √((x₂ - x₁) / (x₃ - x₁)) := by
      change √(x₃ - x₁) / 2 * spacelikeFirstZero lam μ =
        legendreF (arcsin √(-x₁ / (x₂ - x₁))) √((x₂ - x₁) / (x₃ - x₁))
      rw [spacelikeFirstZero_apply]
      dsimp only [x₁, x₂, x₃] at hrt_pos ⊢
      field_simp [hrt_pos.ne']
    rw [harg, jacobiAm_legendreF (solitonModulus_sq_lt_one h12 h23), hprops.2.2.1,
      sq_sqrt (div_pos (neg_pos.mpr hx1_neg) (sub_pos.mpr h12)).le]
    field_simp [(sub_pos.mpr h12).ne']; ring
  have hkg_z2 : jacobiSolitonCurvature x₁ x₂ x₃ (T₀ - z₁) = 0 := by
    rw [show T₀ - z₁ = -z₁ + T₀ by ring, hper (-z₁), jacobiSolitonCurvature_neg, hkg_z1]
  have hkg_neg_Ioo : ∀ u ∈ Ioo (-z₁) z₁, jacobiSolitonCurvature x₁ x₂ x₃ u < 0 := fun u hu ↦ by
    rcases le_or_gt 0 u with hu0 | hu0
    · exact hkg_z1 ▸ hmono ⟨hu0, by linarith [hu.2, hz1_lt]⟩ ⟨hz1_pos.le, hz1_lt.le⟩ hu.2
    · rw [← jacobiSolitonCurvature_neg]
      exact hkg_z1 ▸ hmono ⟨by linarith, by linarith [hu.1, hz1_lt]⟩
        ⟨hz1_pos.le, hz1_lt.le⟩ (by linarith [hu.1])
  have hkg_pos_Ioo : ∀ u ∈ Ioo z₁ (T₀ - z₁), 0 < jacobiSolitonCurvature x₁ x₂ x₃ u := fun u hu ↦ by
    rcases le_or_gt u (T₀ / 2) with hu_le | hu_gt
    · exact hkg_z1 ▸ hmono ⟨hz1_pos.le, hz1_lt.le⟩ ⟨by linarith [hu.1, hz1_pos], hu_le⟩ hu.1
    · exact hkg_z2 ▸ hanti ⟨hu_gt.le, by linarith [hu.2, hz1_pos]⟩
        ⟨by linarith [hz1_lt], by linarith [hz1_pos]⟩ hu.2
  set m : ℤ := ⌊(-s₀ + T₀ / 2) / T₀⌋
  set u₀ : ℝ := -s₀ - (m : ℝ) * T₀
  have hu0_lo : -(T₀ / 2) ≤ u₀ := by
    have h1 := Int.floor_le ((-s₀ + T₀ / 2) / T₀)
    have h2 : (m : ℝ) * T₀ ≤ -s₀ + T₀ / 2 := (le_div_iff₀ hT₀_pos).mp h1
    dsimp only [u₀]; linarith
  have hu0_hi : u₀ < T₀ / 2 := by
    have h1 := Int.lt_floor_add_one ((-s₀ + T₀ / 2) / T₀)
    have h2 : -s₀ + T₀ / 2 < ((m : ℝ) + 1) * T₀ := (div_lt_iff₀ hT₀_pos).mp h1
    dsimp only [u₀]; linarith
  have hkg_u0_eq : ∀ s, kg s = jacobiSolitonCurvature x₁ x₂ x₃ (s + u₀) := fun s ↦ by
    dsimp only [kg, u₀]
    rw [show s - s₀ = (s + (-s₀ - (m : ℝ) * T₀)) + (m : ℝ) * T₀ by ring]
    exact hper.int_mul m _
  have hu0_neg : jacobiSolitonCurvature x₁ x₂ x₃ u₀ < 0 := by
    have h := hkg_u0_eq 0; rw [zero_add] at h
    dsimp only [kg] at h; rw [zero_sub] at h; linarith
  have hu0_mem : u₀ ∈ Ioo (-z₁) z₁ := by
    constructor
    · by_contra hnot; push Not at hnot
      have hpos : 0 ≤ jacobiSolitonCurvature x₁ x₂ x₃ (-u₀) := by
        rw [← hkg_z1]
        exact hmono.monotoneOn ⟨hz1_pos.le, hz1_lt.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
      rw [jacobiSolitonCurvature_neg] at hpos; linarith
    · by_contra hnot; push Not at hnot
      have hpos : 0 ≤ jacobiSolitonCurvature x₁ x₂ x₃ u₀ := by
        rw [← hkg_z1]
        exact hmono.monotoneOn ⟨hz1_pos.le, hz1_lt.le⟩ ⟨by linarith, hu0_hi.le⟩ hnot
      linarith
  refine ⟨z₁ - u₀, ⟨by linarith [hu0_mem.2], by linarith [hu0_mem.1, hz1_lt]⟩,
    T₀ - z₁ - u₀, ⟨by linarith [hz1_lt], by linarith [hu0_mem.1]⟩,
    fun s hs ↦ ?_, ?_, fun s hs ↦ ?_, ?_, fun s hs ↦ ?_⟩
  · rw [hkg_u0_eq s]; exact hkg_neg_Ioo (s + u₀) ⟨by linarith [hs.1, hu0_mem.1], by linarith [hs.2]⟩
  · rw [hkg_u0_eq, sub_add_cancel, hkg_z1]
  · rw [hkg_u0_eq s]; exact hkg_pos_Ioo (s + u₀) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · rw [hkg_u0_eq, sub_add_cancel, hkg_z2]
  · rw [hkg_u0_eq s, show s + u₀ = (s + u₀ - T₀) + T₀ by ring, hper]
    exact hkg_neg_Ioo (s + u₀ - T₀) ⟨by linarith [hs.1], by linarith [hs.2, hu0_mem.2]⟩

private def SpacelikeCor414Props (θ : ℝ → ℝ) (T₀ w : ℝ) : Prop :=
  (∀ n : ℕ, sin (θ ((n : ℝ) * T₀)) = 1 / cosh ((n : ℝ) * w) ∧
    cos (θ ((n : ℝ) * T₀)) = sinh ((n : ℝ) * w) / cosh ((n : ℝ) * w)) ∧
    (∀ n : ℕ, θ ((n : ℝ) * T₀) - 2 * (n : ℝ) * π = arcsin (1 / cosh ((n : ℝ) * w))) ∧
    (∀ n : ℕ, 0 < n →
      2 * (n : ℝ) * π < θ ((n : ℝ) * T₀) ∧ θ ((n : ℝ) * T₀) < (4 * (n : ℝ) + 1) * π / 2) ∧
    StrictAnti (fun n : ℕ ↦ θ ((n : ℝ) * T₀) - 2 * (n : ℝ) * π) ∧
    Tendsto (fun n : ℕ ↦ θ ((n : ℝ) * T₀) - 2 * (n : ℝ) * π) atTop (𝓝 0)

private lemma spacelike_cor414_of_shift {r : ℝ → Fin 3 → ℝ} {ψ θ : ℝ → ℝ} {lam μ s₀ : ℝ}
    (hμ : μ < 0) (hroots : HasThreeRealCubicRoots lam μ)
    (hLift : HasPolarLift r ψ θ) (hθ0 : θ 0 = π / 2)
    (hw_pos : 0 < spacelikeSolitonBoost lam μ)
    (hrot : ∀ s, r (s + solitonPeriod (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ)) =
      (spacelikeRotMatrix (spacelikeSolitonBoost lam μ)).mulVec (r s))
    (hsin : ∀ s, ψ s * sin (θ s) = -jacobiSolitonCurvature (cubicRoot1 lam μ)
      (cubicRoot2 lam μ) (cubicRoot3 lam μ) (s - s₀) / √(-μ))
    (hneg0 : jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
      (cubicRoot3 lam μ) (-s₀) < 0) :
    SpacelikeCor414Props θ
      (solitonPeriod (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ))
      (spacelikeSolitonBoost lam μ) := by
  set T₀ := solitonPeriod (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ)
  set w := spacelikeSolitonBoost lam μ
  obtain ⟨s₁, hs1, s₂, hs2, hpos1, hzero1, hneg, hzero2, hpos2⟩ :=
    jacobiSolitonCurvature_sign_pattern hμ hroots hneg0
  have hrt_pos : 0 < √(-μ) := sqrt_pos.mpr (neg_pos.mpr hμ)
  have hzero1' : jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
      (cubicRoot3 lam μ) (s₁ - s₀) = 0 := hzero1
  have hzero2' : jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
      (cubicRoot3 lam μ) (s₂ - s₀) = 0 := hzero2
  have hcor := spacelike_soliton_cor414_of_rot hLift hθ0 hw_pos hrot hs1 hs2
    (fun s hs ↦ by
      have h := hsin s; have hψ := hLift.ψ_pos s
      have hp : 0 < -jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
          (cubicRoot3 lam μ) (s - s₀) / √(-μ) := div_pos (neg_pos.mpr (hpos1 s hs)) hrt_pos
      nlinarith)
    (by
      have h := hsin s₁; rw [hzero1', neg_zero, zero_div] at h
      exact (mul_eq_zero.mp h).resolve_left (hLift.ψ_pos s₁).ne')
    (fun s hs ↦ by
      have h := hsin s; have hψ := hLift.ψ_pos s
      have hn : -jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
          (cubicRoot3 lam μ) (s - s₀) / √(-μ) < 0 :=
        div_neg_of_neg_of_pos (neg_lt_zero.mpr (hneg s hs)) hrt_pos
      nlinarith)
    (by
      have h := hsin s₂; rw [hzero2', neg_zero, zero_div] at h
      exact (mul_eq_zero.mp h).resolve_left (hLift.ψ_pos s₂).ne')
    (fun s hs ↦ by
      have h := hsin s; have hψ := hLift.ψ_pos s
      have hp : 0 < -jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
          (cubicRoot3 lam μ) (s - s₀) / √(-μ) := div_pos (neg_pos.mpr (hpos2 s hs)) hrt_pos
      nlinarith)
  exact ⟨spacelike_soliton_trig_mul_period hLift hθ0 hrot, hcor⟩

/-- Corollary 4.20: for every nonconstant periodic light-cone soliton
rotating around the space-like `z`-axis with generator `(-√(-μ)) • vec3 0 0 1` (`μ < 0`) and
initial angle `θ(0) = π / 2`, setting `T₀ = solitonPeriod x₁ x₂ x₃` and
`w = spacelikeSolitonBoost lam μ > 0`:
1. `sin θ(nT₀) = 1 / cosh (n w)` and `cos θ(nT₀) = sinh (n w) / cosh (n w)` for all `n : ℕ`;
2. `θ(nT₀) - 2nπ = arcsin (1 / cosh (n w))` for all `n : ℕ`;
3. `2nπ < θ(nT₀) < (4n + 1)π / 2` for all positive integers `n ≥ 1`;
4. `n ↦ θ(nT₀) - 2nπ` is strictly decreasing on `ℕ` and converges to `0` as `n → ∞`. -/
theorem spacelike_soliton_cor414 {r T Y : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ}
    {μ P : ℝ} (hμ : μ < 0) (hLift : HasPolarLift r ψ θ) (hLC : HasLightConeFrenet r T Y kg)
    (hCD : ContDiff ℝ 3 kg) (hP : 0 < P) (hper : Function.Periodic kg P)
    (hnc : ¬ ∃ c₀, ∀ s, kg s = c₀) (hθ0 : θ 0 = π / 2)
    (hAxis : ∀ s, deriv kg s • r s - kg s • T s =
      lorentzCross3 ((-√(-μ)) • vec3 0 0 1) (r s)) :
    ∃ lam : ℝ, ∃ _ : HasThreeRealCubicRoots lam μ,
      let T₀ := solitonPeriod (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ)
      let w := spacelikeSolitonBoost lam μ
      0 < w ∧
        (∀ n : ℕ, sin (θ ((n : ℝ) * T₀)) = 1 / cosh ((n : ℝ) * w) ∧
          cos (θ ((n : ℝ) * T₀)) = sinh ((n : ℝ) * w) / cosh ((n : ℝ) * w)) ∧
        (∀ n : ℕ, θ ((n : ℝ) * T₀) - 2 * (n : ℝ) * π = arcsin (1 / cosh ((n : ℝ) * w))) ∧
        (∀ n : ℕ, 0 < n →
          2 * (n : ℝ) * π < θ ((n : ℝ) * T₀) ∧ θ ((n : ℝ) * T₀) < (4 * (n : ℝ) + 1) * π / 2) ∧
        StrictAnti (fun n : ℕ ↦ θ ((n : ℝ) * T₀) - 2 * (n : ℝ) * π) ∧
        Tendsto (fun n : ℕ ↦ θ ((n : ℝ) * T₀) - 2 * (n : ℝ) * π) atTop (𝓝 0) := by
  have hrt_pos : 0 < √(-μ) := sqrt_pos.mpr (neg_pos.mpr hμ)
  have hc_neg : -√(-μ) < 0 := neg_lt_zero.mpr hrt_pos
  have hμ_eq : -((-√(-μ)) ^ 2) = μ := by rw [neg_sq, sq_sqrt (neg_pos.mpr hμ).le, neg_neg]
  obtain ⟨_, hsin, _, _⟩ := spacelike_soliton_prop412 hμ hLift hLC hCD hAxis
  obtain ⟨lam, s₀, hroots', hkg_eq', _, hw_pos', hrot'⟩ :=
    spacelike_periodic_soliton_rotation hc_neg.ne hLift hLC hCD hP hper hnc hAxis
  rw [hμ_eq] at hroots' hkg_eq' hw_pos' hrot'
  have hw_eq : (if -√(-μ) < 0 then spacelikeSolitonBoost lam μ else -spacelikeSolitonBoost lam μ) =
      spacelikeSolitonBoost lam μ := ite_eq_left_iff.mpr (fun h ↦ (h hc_neg).elim)
  rw [hw_eq] at hw_pos' hrot'
  have hw_pos : 0 < spacelikeSolitonBoost lam μ := hw_pos' hc_neg
  have hkg0_neg : jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
      (cubicRoot3 lam μ) (-s₀) < 0 := by
    have h0 := hsin 0; rw [hθ0, sin_pi_div_two, mul_one, hkg_eq' 0, zero_sub] at h0
    have hψ0 := hLift.ψ_pos 0
    have hpos : 0 < -jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
        (cubicRoot3 lam μ) (-s₀) / √(-μ) := by linarith
    have hpos' := (div_pos_iff_of_pos_right hrt_pos).mp hpos
    linarith
  have hsin_of_kg : ∀ s, ψ s * sin (θ s) = -jacobiSolitonCurvature (cubicRoot1 lam μ)
      (cubicRoot2 lam μ) (cubicRoot3 lam μ) (s - s₀) / √(-μ) := fun s ↦ by
    rw [hsin s, hkg_eq' s]
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    spacelike_cor414_of_shift hμ hroots' hLift hθ0 hw_pos hrot' hsin_of_kg hkg0_neg
  exact ⟨lam, hroots', hw_pos, h1, h2, h3, h4, h5⟩

/-- Specialization of Corollary 4.20 to the explicit canonical global `μ < 0` soliton angle
`spacelikeSolitonTheta lam μ`. -/
theorem spacelikeSolitonTheta_cor414 {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) :
    let T₀ := solitonPeriod (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ)
    let w := spacelikeSolitonBoost lam μ
    let θ := spacelikeSolitonTheta lam μ
    (∀ n : ℕ, sin (θ ((n : ℝ) * T₀)) = 1 / cosh ((n : ℝ) * w) ∧
      cos (θ ((n : ℝ) * T₀)) = sinh ((n : ℝ) * w) / cosh ((n : ℝ) * w)) ∧
      (∀ n : ℕ, θ ((n : ℝ) * T₀) - 2 * (n : ℝ) * π = arcsin (1 / cosh ((n : ℝ) * w))) ∧
      (∀ n : ℕ, 0 < n →
        2 * (n : ℝ) * π < θ ((n : ℝ) * T₀) ∧ θ ((n : ℝ) * T₀) < (4 * (n : ℝ) + 1) * π / 2) ∧
      StrictAnti (fun n : ℕ ↦ θ ((n : ℝ) * T₀) - 2 * (n : ℝ) * π) ∧
      Tendsto (fun n : ℕ ↦ θ ((n : ℝ) * T₀) - 2 * (n : ℝ) * π) atTop (𝓝 0) := by
  have hkg0_neg : jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
      (cubicRoot3 lam μ) (-0) < 0 := by
    rw [neg_zero, jacobiSolitonCurvature_zero]; exact cubicRoot1_neg hroots
  exact spacelike_cor414_of_shift hμ hroots (hasPolarLift_spacelikeSolitonCurve hμ hroots)
    (spacelikeSolitonTheta_zero lam μ) (spacelikeSolitonBoost_pos hμ hroots)
    (spacelikeSolitonCurve_add_period hμ hroots)
    (fun s ↦ by rw [sub_zero]; exact spacelikeSolitonPsi_mul_sin_theta hμ hroots s) hkg0_neg

end Papers.arxiv_2502_06035
