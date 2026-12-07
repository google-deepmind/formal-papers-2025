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

public import Papers.arxiv_2502_06035.Defs
import Papers.arxiv_2502_06035.LightConeGeometry
import Papers.arxiv_2502_06035.CubicElliptic
import Papers.arxiv_2502_06035.LorentzSymmetries
import Papers.arxiv_2502_06035.TimelikeSolitons
import Papers.arxiv_2502_06035.LightlikeSolitons
import Papers.arxiv_2502_06035.LightlikeSolitonBounds
import Papers.arxiv_2502_06035.SpacelikeSolitons
import Papers.arxiv_2502_06035.SpacelikeSolitonBounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Solutions of the Soliton Nonlinear ODEs (Theorem 1.4 and Corollary 1.5)

Formalization of Theorem 1.4 (`thm-ode`, Section 4.4 `subsec-ode`) and
Corollary 1.5 (`cfc250204.tex:402-413`) in Yun Yang, *Geometric flows and space-periodic solitons
on the light-cone* (`arXiv:2502.06035v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2502_06035

open Filter Matrix MeasureTheory Real Set TauCeti.Real
open scoped ContDiff Interval Topology
private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
private lemma hasDerivAt_integral_inv {ψ : ℝ → ℝ} (hc : Continuous ψ)
    (hpos : ∀ s, 0 < ψ s) (s : ℝ) : HasDerivAt (fun t ↦ ∫ τ in (0 : ℝ)..t, (ψ τ)⁻¹) ((ψ s)⁻¹) s :=
  let h := hc.inv₀ fun t ↦ (hpos t).ne'
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 s)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt
private lemma contDiff_infty_of_hasDerivAt_inv {ψ θ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hpos : ∀ t, 0 < ψ t) (hθ : ∀ t, HasDerivAt θ ((ψ t)⁻¹) t) : ContDiff ℝ (⊤ : ℕ∞) θ :=
  contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hθ t).differentiableAt, by
    rw [show deriv θ = fun t ↦ (ψ t)⁻¹ from funext fun t ↦ (hθ t).deriv]
    exact hψ.inv fun t ↦ (hpos t).ne'⟩
private lemma exists_angle_unit {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ α : ℝ, cos α = a ∧ sin α = b := by
  have hlo : -1 ≤ a := by nlinarith [sq_nonneg b]
  have hhi : a ≤ 1 := by nlinarith [sq_nonneg b]
  have hsq : sin (arccos a) ^ 2 = b ^ 2 := by rw [sin_arccos, sq_sqrt (by nlinarith)]; linarith
  have hnn := sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg a) (arccos_le_pi a)
  rcases le_or_gt 0 b with hb | hb
  · exact ⟨arccos a, cos_arccos hlo hhi, by nlinarith [sq_nonneg (sin (arccos a) - b)]⟩
  · exact ⟨-arccos a, by rw [cos_neg, cos_arccos hlo hhi],
      by rw [sin_neg]; nlinarith [sq_nonneg (sin (arccos a) + b)]⟩
private lemma cos_eq_one_exists_int {x : ℝ} (h : cos x = 1) : ∃ k : ℤ, x = k * (2 * π) := by
  rcases (Real.cos_eq_one_iff x).mp h with ⟨k, rfl⟩; exact ⟨k, rfl⟩
private lemma abs_linear_trig_le (c₂ c₃ θ : ℝ) :
    |c₂ * cos θ + c₃ * sin θ| ≤ √(c₂ ^ 2 + c₃ ^ 2) := by
  rw [← abs_of_nonneg (sqrt_nonneg _), ← sq_le_sq, sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (c₂ * sin θ - c₃ * cos θ), sin_sq_add_cos_sq θ]
private lemma contDiff_infty_of_deriv2_step {g : ℝ → ℝ} (hcd : ContDiff ℝ 2 g)
    (hstep_dd : ∀ k : ℕ, ContDiff ℝ (k + 2 : ℕ) g → ContDiff ℝ (k + 1 : ℕ) (deriv g) →
      ContDiff ℝ (k + 1 : ℕ) (deriv (deriv g))) : ContDiff ℝ (⊤ : ℕ∞) g := by
  have hstep : ∀ k : ℕ, ContDiff ℝ (k + 2 : ℕ) g := fun k ↦ by
    induction k with
    | zero => simpa using hcd
    | succ k ih =>
      have hd1 : ContDiff ℝ (k + 1 : ℕ) (deriv g) :=
        (contDiff_succ_iff_deriv.mp (by exact_mod_cast ih : ContDiff ℝ ((k + 1 : ℕ) + 1) g)).2.2
      exact_mod_cast (contDiff_succ_iff_deriv.mpr ⟨ih.differentiable (by simp), by simp,
        contDiff_succ_iff_deriv.mpr ⟨hd1.differentiable (by simp), by simp,
          hstep_dd k ih hd1⟩⟩ : ContDiff ℝ ((k + 2 : ℕ) + 1) g)
  exact contDiff_infty.mpr fun n ↦ (hstep n).of_le (by norm_cast; omega)
private lemma exp_mul_le_of_deriv_le {s s' w w' : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b)
    (hs : ∀ t, HasDerivAt s (s' t) t) (hw : ∀ t, HasDerivAt w (w' t) t)
    (hbd : ∀ t ∈ Icc a b, w' t ≤ K * s' t * w t) :
    exp (-K * s b) * w b ≤ exp (-K * s a) * w a := by
  have hg : ∀ t, HasDerivAt (fun τ ↦ exp (-K * s τ) * w τ)
      (exp (-K * s t) * (w' t - K * s' t * w t)) t := fun t ↦ by
    convert (((hs t).const_mul (-K)).exp).mul (hw t) using 1; ring
  exact antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun t _ ↦ (hg t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hg t).differentiableAt.differentiableWithinAt) (fun t ht ↦ by
      rw [(hg t).deriv]; exact mul_nonpos_of_nonneg_of_nonpos
        (exp_pos _).le (by linarith [hbd t (interior_subset ht)]))
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
private lemma gronwall_zero_of_abs_deriv_le {w w' : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b)
    (hw_nn : ∀ t, 0 ≤ w t) (hw : ∀ t, HasDerivAt w (w' t) t)
    (hbd : ∀ t ∈ Icc a b, |w' t| ≤ K * w t) : (w a = 0 → w b = 0) ∧ (w b = 0 → w a = 0) :=
  ⟨fun ha ↦ by
    have h := exp_mul_le_of_deriv_le hab hasDerivAt_id' hw
      fun τ hτ ↦ by simpa [mul_one] using (abs_le.mp (hbd τ hτ)).2
    rw [ha, mul_zero] at h; nlinarith [exp_pos (-K * b), hw_nn b],
   fun hb ↦ by
    have h := exp_mul_le_of_deriv_le (K := -K) hab hasDerivAt_id' (fun τ ↦ (hw τ).neg)
      fun τ hτ ↦ by simp only [Pi.neg_apply]; linarith [(abs_le.mp (hbd τ hτ)).1]
    simp only [neg_neg, Pi.neg_apply, hb, neg_zero, mul_zero] at h
    nlinarith [exp_pos (K * a), hw_nn a]⟩
private lemma lightlike_parity {lam : ℝ} (hlam : 0 < lam) :
    (∀ t, lightlikeCurvature lam (-t) = lightlikeCurvature lam t) ∧
    (∀ t, deriv (lightlikeCurvature lam) (-t) = -deriv (lightlikeCurvature lam) t) ∧
    (∀ t, lightlikeIntegral lam (-t) = -lightlikeIntegral lam t) := by
  have hkg : ∀ t, lightlikeCurvature lam (-t) = lightlikeCurvature lam t := fun t ↦ by
    simp only [lightlikeCurvature_apply]; exact jacobiSolitonCurvature_neg _ _ _ t
  refine ⟨hkg, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hd := (contDiff_lightlikeCurvature hlam).differentiable (by simp)
    have h1 : HasDerivAt (lightlikeCurvature lam) (-deriv (lightlikeCurvature lam) (-t)) t := by
      convert (hd (-t)).hasDerivAt.comp t (hasDerivAt_neg t) using 1
      · ext τ; exact (hkg τ).symm
      · ring
    linarith [h1.unique (hd t).hasDerivAt]
  · have hd : ∀ τ, HasDerivAt (fun x ↦ lightlikeIntegral lam (-x) + lightlikeIntegral lam x) 0 τ :=
      fun τ ↦ by
        convert ((hasDerivAt_lightlikeIntegral hlam (-τ)).comp τ (hasDerivAt_neg τ)).add
          (hasDerivAt_lightlikeIntegral hlam τ) using 1
        · ext x; rfl
        · rw [hkg τ]; ring
    have hc := is_const_of_deriv_eq_zero (fun τ ↦ (hd τ).differentiableAt)
      (fun τ ↦ (hd τ).deriv) t 0
    simp only [neg_zero, lightlikeIntegral_zero, add_zero] at hc; linarith

/-! ### 1. Theorem 1.4 and Section 4.4 substitution -/

/-- Forward Theorem 1.4: if `x₁ + x₂ + x₃ = 0`, `x₁ < x₂ < x₃`,
`-c₁² + c₂² + c₃² = -x₁ x₂ x₃`, and `ψ > 0` (`C²`) satisfies
`(-c₁ + c₂ cos θ(s) + c₃ sin θ(s)) ψ(s) = f(s)` with `θ(s) = ∫₀ˢ (ψ t)⁻¹ dt`, then `ψ` solves
`ψ_{ss} - (ψ_s² + 1) / (2 ψ) - f(s) ψ = 0`. -/
theorem thm14_forward_solution {x₁ x₂ x₃ c₁ c₂ c₃ : ℝ} {ψ : ℝ → ℝ}
    (hsum : x₁ + x₂ + x₃ = 0) (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (hc : -(c₁ ^ 2) + c₂ ^ 2 + c₃ ^ 2 = -(x₁ * x₂ * x₃))
    (hψ_cd : ContDiff ℝ 2 ψ) (hψ_pos : ∀ s, 0 < ψ s)
    (hsol : ∀ s, (-c₁ + c₂ * cos (∫ t in (0 : ℝ)..s, (ψ t)⁻¹) +
        c₃ * sin (∫ t in (0 : ℝ)..s, (ψ t)⁻¹)) * ψ s =
      jacobiSolitonCurvature x₁ x₂ x₃ s) :
    SatisfiesSolitonPsiODE (jacobiSolitonCurvature x₁ x₂ x₃) ψ := by
  rw [satisfiesSolitonPsiODE_iff]; refine ⟨hψ_cd, hψ_pos, ?_⟩
  set f := jacobiSolitonCurvature x₁ x₂ x₃; set θ : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, (ψ τ)⁻¹
  set P : ℝ → ℝ := fun t ↦ -c₁ + c₂ * cos (θ t) + c₃ * sin (θ t)
  set Q : ℝ → ℝ := fun t ↦ -c₂ * sin (θ t) + c₃ * cos (θ t)
  set E : ℝ → ℝ := fun t ↦ deriv (deriv ψ) t - (deriv ψ t ^ 2 + 1) / (2 * ψ t) - f t * ψ t
  have hθ_d := hasDerivAt_integral_inv hψ_cd.continuous hψ_pos
  have hP_d : ∀ t, HasDerivAt P (Q t * (ψ t)⁻¹) t := fun t ↦ by
    convert ((((hasDerivAt_cos (θ t)).comp t (hθ_d t)).const_mul c₂).const_add (-c₁)).fun_add
      (((hasDerivAt_sin (θ t)).comp t (hθ_d t)).const_mul c₃) using 1
    · ext τ; simp only [P, Function.comp_apply]
    · simp only [Q]; ring
  have hψd := hψ_cd.differentiable (by norm_num)
  have hψd_cd : ContDiff ℝ 1 (deriv ψ) := ((contDiff_succ_iff_deriv (n := 1)).mp hψ_cd).2.2
  have hfp_eq : ∀ t, deriv f t = Q t + P t * deriv ψ t := fun t ↦ by
    rw [(by convert (hP_d t).mul (hψd t).hasDerivAt using 1; ext τ; exact (hsol τ).symm :
      HasDerivAt f (Q t * (ψ t)⁻¹ * ψ t + P t * deriv ψ t) t).deriv]
    field_simp [(hψ_pos t).ne']
  have hfpp_eq : ∀ t, deriv (deriv f) t = -(c₂ * cos (θ t) + c₃ * sin (θ t)) * (ψ t)⁻¹ +
      Q t * (ψ t)⁻¹ * deriv ψ t + P t * deriv (deriv ψ) t := fun t ↦ by
    have hQ_d : HasDerivAt Q (-(c₂ * cos (θ t) + c₃ * sin (θ t)) * (ψ t)⁻¹) t := by
      convert (((hasDerivAt_sin (θ t)).comp t (hθ_d t)).const_mul (-c₂)).fun_add
        (((hasDerivAt_cos (θ t)).comp t (hθ_d t)).const_mul c₃) using 1
      · ext τ; simp only [Q, Function.comp_apply]
      · ring
    rw [(by convert hQ_d.fun_add ((hP_d t).mul (hψd_cd.differentiable (by norm_num) t).hasDerivAt)
        using 1; ext τ; exact hfp_eq τ :
      HasDerivAt (deriv f) (-(c₂ * cos (θ t) + c₃ * sin (θ t)) * (ψ t)⁻¹ +
        (Q t * (ψ t)⁻¹ * deriv ψ t + P t * deriv (deriv ψ) t)) t).deriv]; ring
  have hE_zero : ∀ t, P t ≠ 0 → E t = 0 := fun t hPt ↦ by
    have hode := jacobiSolitonCurvature_ode_identity hsum h12 h23 t
    change 2 * f t * deriv (deriv f) t - deriv f t ^ 2 - 2 * f t ^ 3 = x₁ * x₂ * x₃ at hode
    have hnorm : Q t ^ 2 + (P t + c₁) ^ 2 = c₂ ^ 2 + c₃ ^ 2 := by
      simp only [P, Q]; linear_combination (c₂ ^ 2 + c₃ ^ 2) * sin_sq_add_cos_sq (θ t)
    have hident : P t ^ 2 * (2 * ψ t * deriv (deriv ψ) t - deriv ψ t ^ 2 - 1 - 2 * f t * ψ t ^ 2) =
        2 * f t * deriv (deriv f) t - deriv f t ^ 2 - 2 * f t ^ 3 - x₁ * x₂ * x₃ := by
      rw [hfpp_eq t, hfp_eq t, ← hsol t]
      change P t ^ 2 * (2 * ψ t * deriv (deriv ψ) t - deriv ψ t ^ 2 - 1 -
          2 * (P t * ψ t) * ψ t ^ 2) =
        2 * (P t * ψ t) * (-(c₂ * cos (θ t) + c₃ * sin (θ t)) * (ψ t)⁻¹ +
          Q t * (ψ t)⁻¹ * deriv ψ t + P t * deriv (deriv ψ) t) -
        (Q t + P t * deriv ψ t) ^ 2 - 2 * (P t * ψ t) ^ 3 - x₁ * x₂ * x₃
      field_simp [(hψ_pos t).ne']; linear_combination hnorm + hc
    have hfac := (mul_eq_zero.mp (by linarith : P t ^ 2 *
      (2 * ψ t * deriv (deriv ψ) t - deriv ψ t ^ 2 - 1 - 2 * f t * ψ t ^ 2) = 0)).resolve_left
      (pow_ne_zero 2 hPt)
    change deriv (deriv ψ) t - (deriv ψ t ^ 2 + 1) / (2 * ψ t) - f t * ψ t = 0
    field_simp [(hψ_pos t).ne']; linarith
  have hE_cont : Continuous E :=
    (((contDiff_succ_iff_deriv (n := 0)).mp hψd_cd).2.2.continuous.sub
      (((hψd_cd.continuous.pow 2).add continuous_const).div (continuous_const.mul hψ_cd.continuous)
        fun t ↦ mul_ne_zero two_ne_zero (hψ_pos t).ne')).sub
      ((contDiff_jacobiSolitonCurvature hsum h12 h23).continuous.mul hψ_cd.continuous)
  intro s; by_contra hne
  obtain ⟨δ, hδ, hcl⟩ := Metric.continuousAt_iff.mp hE_cont.continuousAt (|E s| / 2)
    (half_pos (abs_pos.mpr hne))
  obtain ⟨t, ht, hPt⟩ : ∃ t, |t - s| < δ ∧ P t ≠ 0 := by
    by_contra hall; push Not at hall
    have hf0 : f =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds s hδ] with t ht
      rw [← hsol t]; change P t * ψ t = 0; rw [hall t (by simpa [Real.dist_eq] using ht), zero_mul]
    have h1 : deriv f =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_eventuallyEq_nhds.mpr hf0] with t ht; rw [ht.deriv_eq, deriv_const]
    have hode2 := (satisfiesSolitonCurvatureODE_iff.mp
      (satisfiesSolitonCurvatureODE_jacobiSolitonCurvature hsum h12 h23)).2.1 s
    have hlam :=
      (hasThreeRealCubicRoots_iff_disc.mp (cubicRoots_of_ordered_sum_zero h12 h23 hsum).1).1
    change deriv (deriv f) s - (3 / 2 : ℝ) * f s ^ 2 +
      (-(x₁ * x₂ + x₂ * x₃ + x₃ * x₁)) / 2 = 0 at hode2
    rw [h1.deriv_eq, deriv_const, hf0.self_of_nhds] at hode2; linarith
  have hlt := hcl (by simpa [Real.dist_eq] using ht)
  rw [Real.dist_eq, hE_zero t hPt, zero_sub, abs_neg] at hlt; linarith [abs_pos.mpr hne]

/-- Global existence part of Theorem 1.4: for any `x₁ < x₂ < x₃` with
`x₁ + x₂ + x₃ = 0`, there exist `c₁, c₂, c₃` with `-c₁² + c₂² + c₃² = -x₁ x₂ x₃` and a global
`C^∞` positive solution `ψ` of `SatisfiesSolitonPsiODE` realizing
`(-c₁ + c₂ cos θ(s) + c₃ sin θ(s)) ψ(s) = f(s)`. -/
theorem thm14_exists_global_solution {x₁ x₂ x₃ : ℝ}
    (hsum : x₁ + x₂ + x₃ = 0) (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    ∃ (c₁ c₂ c₃ : ℝ) (ψ : ℝ → ℝ), -(c₁ ^ 2) + c₂ ^ 2 + c₃ ^ 2 = -(x₁ * x₂ * x₃) ∧
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ s, 0 < ψ s) ∧
      SatisfiesSolitonPsiODE (jacobiSolitonCurvature x₁ x₂ x₃) ψ ∧
      ∀ s, (-c₁ + c₂ * cos (∫ t in (0 : ℝ)..s, (ψ t)⁻¹) +
          c₃ * sin (∫ t in (0 : ℝ)..s, (ψ t)⁻¹)) * ψ s = jacobiSolitonCurvature x₁ x₂ x₃ s := by
  set lam := -(x₁ * x₂ + x₂ * x₃ + x₃ * x₁); set μ := x₁ * x₂ * x₃
  obtain ⟨hroots, hr1, hr2, hr3⟩ := cubicRoots_of_ordered_sum_zero h12 h23 hsum
  have hf_eq : jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ) =
      jacobiSolitonCurvature x₁ x₂ x₃ := by rw [hr1, hr2, hr3]
  rcases lt_trichotomy μ 0 with hμ_neg | hμ_zero | hμ_pos
  · refine ⟨0, -√(-μ), 0, spacelikeSolitonPsi lam μ,
      by rw [zero_pow two_ne_zero, neg_zero, zero_add, add_zero, neg_sq, sq_sqrt (by linarith)],
      contDiff_spacelikeSolitonPsi hμ_neg hroots, spacelikeSolitonPsi_pos hμ_neg hroots,
      by rw [← hf_eq]; exact satisfiesSolitonPsiODE_spacelikeSolitonPsi hμ_neg hroots, fun s ↦ ?_⟩
    have hsin := spacelikeSolitonPsi_mul_sin_theta hμ_neg hroots s
    rw [hf_eq, spacelikeSolitonTheta_apply, add_comm (π / 2), sin_add_pi_div_two] at hsin
    rw [show (-0 + -√(-μ) * cos (∫ t in (0 : ℝ)..s, (spacelikeSolitonPsi lam μ t)⁻¹) +
        0 * sin (∫ t in (0 : ℝ)..s, (spacelikeSolitonPsi lam μ t)⁻¹)) *
        spacelikeSolitonPsi lam μ s = -√(-μ) * (spacelikeSolitonPsi lam μ s *
        cos (∫ t in (0 : ℝ)..s, (spacelikeSolitonPsi lam μ t)⁻¹)) by ring, hsin]
    field_simp [(sqrt_pos.mpr (by linarith : 0 < -μ)).ne']
  · have hroots0 : HasThreeRealCubicRoots lam 0 := by rwa [← hμ_zero]
    have hlam : 0 < lam := (hasThreeRealCubicRoots_iff_disc.mp hroots0).1
    obtain ⟨h01, h02, h03⟩ := cubicRoot_of_mu_zero hroots0
    have hf_light : lightlikeCurvature lam = jacobiSolitonCurvature x₁ x₂ x₃ := by
      ext s; rw [lightlikeCurvature_apply, ← congrFun hf_eq s, hμ_zero, h01, h02, h03]
    refine ⟨1 / 2, -(1 / 2), 0, lightlikePsi lam, by rw [hμ_zero]; ring,
      contDiff_lightlikePsi hlam, lightlikePsi_pos hlam,
      by rw [← hf_light]; exact satisfiesSolitonPsiODE_lightlikePsi hlam, fun s ↦ ?_⟩
    have hprof := lightlikePsi_mul_one_sub_cos hlam s
    rw [hf_light, lightlikeTheta_apply, add_comm π, cos_add_pi] at hprof; linarith
  · obtain ⟨hLift, _⟩ := timelikeSoliton_exists_global hμ_pos hroots
    have hkg_eq : timelikeSolitonKg lam μ = jacobiSolitonCurvature x₁ x₂ x₃ := by
      rw [timelikeSolitonKg_def, hf_eq]
    refine ⟨√μ, 0, 0, timelikeSolitonPsi lam μ, by rw [sq_sqrt hμ_pos.le]; ring, hLift.contDiff_ψ,
      hLift.ψ_pos, by rw [← hkg_eq]; exact (remark44_repaired_psi_solves_ode hμ_pos hroots).1,
      fun s ↦ by simp only [zero_mul, add_zero, timelikeSolitonPsi_apply, hkg_eq]
                 field_simp [(sqrt_pos.mpr hμ_pos).ne']⟩

/-- Converse Theorem 1.4: every global positive `C²` solution `ψ` of
`ψ_{ss} - (ψ_s² + 1) / (2 ψ) - f(s) ψ = 0` for `f = jacobiSolitonCurvature x₁ x₂ x₃` admits
constants `c₁, c₂, c₃` with `-c₁² + c₂² + c₃² = -x₁ x₂ x₃` such that
`(-c₁ + c₂ cos θ(s) + c₃ sin θ(s)) ψ(s) = f(s)` with `θ(s) = ∫₀ˢ (ψ t)⁻¹ dt`. -/
theorem thm14_converse_representation {x₁ x₂ x₃ : ℝ} {ψ : ℝ → ℝ}
    (hsum : x₁ + x₂ + x₃ = 0) (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (hψ : SatisfiesSolitonPsiODE (jacobiSolitonCurvature x₁ x₂ x₃) ψ) :
    ∃ c₁ c₂ c₃ : ℝ, -(c₁ ^ 2) + c₂ ^ 2 + c₃ ^ 2 = -(x₁ * x₂ * x₃) ∧
      ∀ s, (-c₁ + c₂ * cos (∫ t in (0 : ℝ)..s, (ψ t)⁻¹) +
          c₃ * sin (∫ t in (0 : ℝ)..s, (ψ t)⁻¹)) * ψ s = jacobiSolitonCurvature x₁ x₂ x₃ s := by
  set f := jacobiSolitonCurvature x₁ x₂ x₃
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_jacobiSolitonCurvature hsum h12 h23
  rcases satisfiesSolitonPsiODE_iff.mp hψ with ⟨hψ_cd, hψ_pos, hψ_ode⟩
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := contDiff_infty_of_deriv2_step hψ_cd fun k ih hd1 ↦ by
    rw [show deriv (deriv ψ) = fun s ↦ (deriv ψ s ^ 2 + 1) / (2 * ψ s) + f s * ψ s from
      funext fun s ↦ by linarith [hψ_ode s] ]
    have hψ1 : ContDiff ℝ (k + 1 : ℕ) ψ := ih.of_le (by norm_cast; omega)
    exact (((hd1.pow 2).add contDiff_const).div (contDiff_const.mul hψ1)
      fun s ↦ mul_ne_zero two_ne_zero (hψ_pos s).ne').add ((hf_smooth.of_le (by simp)).mul hψ1)
  set θ : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, (ψ t)⁻¹
  have hθ_d := hasDerivAt_integral_inv hψ_smooth.continuous hψ_pos
  have hLC0 := hasLightConeFrenet_of_polar_profile hψ_smooth hψ_pos hθ_d
  rw [show (fun s ↦ (deriv (deriv ψ) s - (deriv ψ s ^ 2 + 1) / (2 * ψ s)) / ψ s) = f from
    funext fun s ↦ by have h0 := hψ_ode s; field_simp [(hψ_pos s).ne'] at h0 ⊢; linarith] at hLC0
  have hLift : HasPolarLift (fun s ↦ lightConePolar (ψ s) (θ s)) ψ θ :=
    ⟨hψ_smooth, contDiff_infty_of_hasDerivAt_inv hψ_smooth hψ_pos hθ_d, hψ_pos, fun _ ↦ rfl, hθ_d⟩
  obtain ⟨_, hvv, _, hpol, _⟩ := hLift.soliton_axis_of_curvatureODE hLC0
    (satisfiesSolitonCurvatureODE_jacobiSolitonCurvature hsum h12 h23)
  exact ⟨_, _, _, by rw [lorentzInner3_apply] at hvv; linarith, fun s ↦ hpol s⟩

/-- Section 4.4 substitution (`subsec-ode`, `cfc250204.tex:1270-1277`): substituting
`ψ(s) = f(s) G(θ(s))` with `θ'(s) = ψ(s)⁻¹` at a point `s₀` where `f(s₀) ≠ 0` yields
`G_{θθ} - 3 G_θ² / (2 G) - G / 2 + G³ (x₁ x₂ x₃) / 2 = 0` at `θ₀ = θ(s₀)`. -/
theorem thm14_section44_G_ode {x₁ x₂ x₃ s₀ : ℝ} {ψ θ G : ℝ → ℝ}
    (hsum : x₁ + x₂ + x₃ = 0) (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (hψ : SatisfiesSolitonPsiODE (jacobiSolitonCurvature x₁ x₂ x₃) ψ)
    (hθ : ∀ s, HasDerivAt θ ((ψ s)⁻¹) s) (hG_cd : ContDiffAt ℝ 2 G (θ s₀))
    (hrel : ∀ᶠ s in 𝓝 s₀, ψ s = jacobiSolitonCurvature x₁ x₂ x₃ s * G (θ s))
    (hf0 : jacobiSolitonCurvature x₁ x₂ x₃ s₀ ≠ 0) :
    deriv (deriv G) (θ s₀) - 3 * deriv G (θ s₀) ^ 2 / (2 * G (θ s₀)) -
        G (θ s₀) / 2 + G (θ s₀) ^ 3 * (x₁ * x₂ * x₃) / 2 = 0 := by
  set f := jacobiSolitonCurvature x₁ x₂ x₃
  rcases satisfiesSolitonPsiODE_iff.mp hψ with ⟨_, hψ_pos, hψ_ode⟩
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_jacobiSolitonCurvature hsum h12 h23
  have hθ_cont : Continuous θ := continuous_iff_continuousAt.mpr fun s ↦ (hθ s).continuousAt
  have hψ0_eq : ψ s₀ = f s₀ * G (θ s₀) := hrel.self_of_nhds
  have hG0_ne : G (θ s₀) ≠ 0 := fun h0 ↦ (hψ_pos s₀).ne' (by rw [hψ0_eq, h0, mul_zero])
  have hψ'_ev : ∀ᶠ s in 𝓝 s₀, deriv ψ s = deriv f s * G (θ s) + deriv G (θ s) / G (θ s) := by
    filter_upwards [eventually_eventuallyEq_nhds.mpr hrel,
      (hθ_cont.continuousAt.eventually (hG_cd.eventually (by simp))).mono
        fun s hs ↦ hs.differentiableAt (by norm_num),
      hf_smooth.continuous.continuousAt.eventually_ne hf0,
      (hG_cd.continuousAt.comp hθ_cont.continuousAt).eventually_ne hG0_ne, hrel]
      with s hs_eq hGd hfs hGs hs_val
    have hmul := ((hf_smooth.differentiable (by simp) s).hasDerivAt.mul
      (hGd.hasDerivAt.comp s (hθ s))).congr_of_eventuallyEq hs_eq
    rw [hmul.deriv, hs_val]; simp only [Function.comp_apply]; field_simp [hfs, hGs]
  have hdG_diff : DifferentiableAt ℝ (deriv G) (θ s₀) :=
    (hG_cd.derivWithin (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
  have hG0_d := (hG_cd.differentiableAt (by norm_num)).hasDerivAt.comp s₀ (hθ s₀)
  have hfd2 := ((contDiff_infty_iff_deriv.mp hf_smooth).2.differentiable (by simp) s₀).hasDerivAt
  have hψ''_d := ((hfd2.mul hG0_d).add
    ((hdG_diff.hasDerivAt.comp s₀ (hθ s₀)).div hG0_d hG0_ne)).congr_of_eventuallyEq hψ'_ev
  have hf_ode := jacobiSolitonCurvature_ode_identity hsum h12 h23 s₀
  change 2 * f s₀ * deriv (deriv f) s₀ - deriv f s₀ ^ 2 - 2 * f s₀ ^ 3 = x₁ * x₂ * x₃ at hf_ode
  have hode_s₀ := hψ_ode s₀
  rw [hψ''_d.deriv, hψ'_ev.self_of_nhds, hψ0_eq] at hode_s₀
  simp only [Function.comp_apply] at hode_s₀
  field_simp [hf0, hG0_ne, mul_ne_zero two_ne_zero hG0_ne, mul_ne_zero hf0 hG0_ne] at hode_s₀ ⊢
  linear_combination -(G (θ s₀) ^ 4) * hf_ode + hode_s₀

/-! ### 2. Polar ODE ↔ Transformed `u` ODE and Global Witnesses -/

/-- Exact equivalence between the transformed ODE
`u_{θθ} + (2 u⁵)⁻¹ (-c₁ + c₂ cos θ + c₃ sin θ) + u / 4 = 0` and the polar soliton ODE
`2 ψ_{θθ} ψ - 3 ψ_θ² - 2 ψ⁵ (-c₁ + c₂ cos θ + c₃ sin θ) - ψ² = 0` under `ψ = u⁻²`. -/
theorem satisfiesPolarSolitonODE_iff_transformedUODE {c₁ c₂ c₃ : ℝ} {u : ℝ → ℝ} :
    SatisfiesTransformedUODE c₁ c₂ c₃ u ↔
      (∀ θ, 0 < u θ) ∧ SatisfiesPolarSolitonODE c₁ c₂ c₃ (fun θ ↦ (u θ)⁻¹ ^ 2) := by
  rw [satisfiesTransformedUODE_iff, satisfiesPolarSolitonODE_iff]
  have halg : ∀ (hcd : ContDiff ℝ 2 u) (hpos : ∀ θ, 0 < u θ) (θ : ℝ),
      2 * deriv (deriv (fun t ↦ (u t)⁻¹ ^ 2)) θ * ((u θ)⁻¹ ^ 2) -
        3 * deriv (fun t ↦ (u t)⁻¹ ^ 2) θ ^ 2 -
        2 * ((u θ)⁻¹ ^ 2) ^ 5 * (-c₁ + c₂ * cos θ + c₃ * sin θ) - ((u θ)⁻¹ ^ 2) ^ 2 =
      -4 * (u θ)⁻¹ ^ 5 * (deriv (deriv u) θ +
        (-c₁ + c₂ * cos θ + c₃ * sin θ) / (2 * u θ ^ 5) + u θ / 4) := fun hcd hpos θ ↦ by
    have hud := hcd.differentiable (by norm_num)
    have hudd := ((contDiff_succ_iff_deriv (n := 1)).mp hcd).2.2.differentiable (by norm_num)
    have hψ'_eq : deriv (fun τ ↦ (u τ)⁻¹ ^ 2) = fun t ↦ -2 * deriv u t / u t ^ 3 :=
      funext fun t ↦ (by
        convert ((hud t).hasDerivAt.inv (hpos t).ne').pow 2 using 1
        simp only [Pi.inv_apply, inv_pow]; field_simp [(hpos t).ne']; ring :
        HasDerivAt (fun τ ↦ (u τ)⁻¹ ^ 2) (-2 * deriv u t / u t ^ 3) t).deriv
    have hψ''_d : HasDerivAt (deriv (fun τ ↦ (u τ)⁻¹ ^ 2))
        (((-2 * deriv (deriv u) θ) * u θ ^ 3 - (-2 * deriv u θ) * (3 * u θ ^ 2 * deriv u θ)) /
          (u θ ^ 3) ^ 2) θ := by
      rw [hψ'_eq]; exact ((hudd θ).hasDerivAt.const_mul (-2)).div
        (by convert (hud θ).hasDerivAt.pow 3 using 1) (pow_ne_zero 3 (hpos θ).ne')
    rw [hψ''_d.deriv, hψ'_eq]; field_simp [(hpos θ).ne']; ring
  refine ⟨fun ⟨hcd, hpos, hode⟩ ↦ ⟨hpos, (hcd.inv fun θ ↦ (hpos θ).ne').pow 2,
      fun θ ↦ pow_pos (inv_pos.mpr (hpos θ)) 2, fun θ ↦ by rw [halg hcd hpos θ, hode θ, mul_zero]⟩,
    fun ⟨hpos, hψ_cd, _, hψ_ode⟩ ↦ ?_⟩
  have hu_cd : ContDiff ℝ 2 u := by
    have hu_eq : u = fun θ ↦ √(((u θ)⁻¹ ^ 2)⁻¹) :=
      funext fun θ ↦ by rw [inv_pow, inv_inv, sqrt_sq (hpos θ).le]
    rw [hu_eq]
    exact (hψ_cd.inv fun τ ↦ pow_ne_zero 2 (inv_ne_zero (hpos τ).ne')).sqrt
      fun θ ↦ inv_ne_zero (pow_ne_zero 2 (inv_ne_zero (hpos θ).ne'))
  exact ⟨hu_cd, hpos, fun θ ↦ (mul_eq_zero.mp ((halg hu_cd hpos θ).symm.trans
    (hψ_ode θ))).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 5
      (inv_ne_zero (hpos θ).ne')))⟩
private lemma satisfiesTransformedUODE_of_soliton_polar {c₁ c₂ c₃ : ℝ} {f ψ₀ θ₀ : ℝ → ℝ}
    (hψ₀_cd : ContDiff ℝ (⊤ : ℕ∞) ψ₀) (hψ₀_pos : ∀ s, 0 < ψ₀ s)
    (hθ₀_d : ∀ s, HasDerivAt θ₀ ((ψ₀ s)⁻¹) s) (hθ₀_surj : Function.Surjective θ₀)
    (hode : SatisfiesSolitonPsiODE f ψ₀)
    (hrel : ∀ s, (-c₁ + c₂ * cos (θ₀ s) + c₃ * sin (θ₀ s)) * ψ₀ s = f s) :
    ∃ u : ℝ → ℝ, SatisfiesTransformedUODE c₁ c₂ c₃ u ∧ ∀ s, u (θ₀ s) = (√(ψ₀ s))⁻¹ := by
  let e : ℝ ≃o ℝ := (strictMono_of_deriv_pos fun s ↦ by
    rw [(hθ₀_d s).deriv]; exact inv_pos.mpr (hψ₀_pos s)).orderIsoOfSurjective θ₀ hθ₀_surj
  set s₀ : ℝ → ℝ := fun θ ↦ e.symm θ
  have hright : ∀ θ, θ₀ (s₀ θ) = θ := e.apply_symm_apply
  have hleft : ∀ s, s₀ (θ₀ s) = s := e.symm_apply_apply
  have hs₀_d : ∀ θ, HasDerivAt s₀ (ψ₀ (s₀ θ)) θ := fun θ ↦ by
    simpa [inv_inv] using (hθ₀_d (s₀ θ)).of_local_left_inverse e.symm.continuous.continuousAt
      (inv_ne_zero (hψ₀_pos (s₀ θ)).ne') (Filter.Eventually.of_forall hright)
  have hs₀_eq : deriv s₀ = fun θ ↦ ψ₀ (s₀ θ) := funext fun θ ↦ (hs₀_d θ).deriv
  have hs₀_cd1 : ContDiff ℝ 1 s₀ := (contDiff_succ_iff_deriv (n := 0)).mpr
    ⟨fun θ ↦ (hs₀_d θ).differentiableAt, by simp,
      contDiff_zero.mpr (by rw [hs₀_eq]; exact hψ₀_cd.continuous.comp e.symm.continuous)⟩
  have hs₀_cd2 : ContDiff ℝ 2 s₀ := (contDiff_succ_iff_deriv (n := 1)).mpr
    ⟨fun θ ↦ (hs₀_d θ).differentiableAt, by simp,
      by rw [hs₀_eq]; exact (hψ₀_cd.of_le (by simp)).comp hs₀_cd1⟩
  set ψ : ℝ → ℝ := fun θ ↦ ψ₀ (s₀ θ); set u : ℝ → ℝ := fun θ ↦ (√(ψ θ))⁻¹
  have hψ'_eq : deriv ψ = fun θ ↦ deriv ψ₀ (s₀ θ) * ψ₀ (s₀ θ) := funext fun θ ↦
    ((hψ₀_cd.differentiable (by simp) (s₀ θ)).hasDerivAt.comp θ (hs₀_d θ)).deriv
  have hψ''_d : ∀ θ, HasDerivAt (deriv ψ)
      ((deriv (deriv ψ₀) (s₀ θ) * ψ₀ (s₀ θ) + deriv ψ₀ (s₀ θ) ^ 2) * ψ₀ (s₀ θ)) θ := fun θ ↦ by
    rw [hψ'_eq]
    convert (((contDiff_infty_iff_deriv.mp hψ₀_cd).2.differentiable (by simp)
      (s₀ θ)).hasDerivAt.comp θ (hs₀_d θ)).mul
      ((hψ₀_cd.differentiable (by simp) (s₀ θ)).hasDerivAt.comp θ (hs₀_d θ)) using 1
    · ext τ; rfl
    · simp only [Function.comp_apply]; ring
  have hpol : SatisfiesPolarSolitonODE c₁ c₂ c₃ ψ := satisfiesPolarSolitonODE_iff.mpr
    ⟨(hψ₀_cd.of_le (by simp)).comp hs₀_cd2, fun θ ↦ hψ₀_pos (s₀ θ), fun θ ↦ by
      rw [(hψ''_d θ).deriv, hψ'_eq]
      have hode_s := (satisfiesSolitonPsiODE_iff.mp hode).2.2 (s₀ θ)
      have hrel_s := hrel (s₀ θ); rw [hright θ] at hrel_s
      have hmul : 2 * ψ₀ (s₀ θ) * deriv (deriv ψ₀) (s₀ θ) - deriv ψ₀ (s₀ θ) ^ 2 - 1 -
          2 * f (s₀ θ) * ψ₀ (s₀ θ) ^ 2 = 0 := by
        field_simp [(hψ₀_pos (s₀ θ)).ne'] at hode_s; linarith
      dsimp only [ψ]; linear_combination ψ₀ (s₀ θ) ^ 2 * hmul - 2 * ψ₀ (s₀ θ) ^ 4 * hrel_s⟩
  refine ⟨u, satisfiesPolarSolitonODE_iff_transformedUODE.mpr
    ⟨fun θ ↦ inv_pos.mpr (sqrt_pos.mpr (hψ₀_pos (s₀ θ))), ?_⟩,
    fun s ↦ by simp only [u, ψ, hleft s]⟩
  rwa [show (fun θ ↦ (u θ)⁻¹ ^ 2) = ψ from funext fun θ ↦ by
    simp only [u, inv_inv]; exact sq_sqrt (hψ₀_pos (s₀ θ)).le]
private lemma surjective_lightlikeTheta {lam : ℝ} (hlam : 0 < lam) :
    Function.Surjective (lightlikeTheta lam) := by
  obtain ⟨hkg, hdkg, hH⟩ := lightlike_parity hlam
  have hθ_sym : ∀ s, lightlikeTheta lam (-s) + lightlikeTheta lam s = 2 * π := fun s ↦ by
    have hd : ∀ τ, HasDerivAt (fun x ↦ lightlikeTheta lam (-x) + lightlikeTheta lam x) 0 τ :=
      fun τ ↦ by
        convert ((hasDerivAt_lightlikeTheta hlam (-τ)).comp τ (hasDerivAt_neg τ)).add
          (hasDerivAt_lightlikeTheta hlam τ) using 1
        · ext x; rfl
        · rw [show lightlikePsi lam (-τ) = lightlikePsi lam τ by
            simp only [lightlikePsi_apply, hkg τ, hdkg τ, hH τ]; ring]; ring
    rw [is_const_of_deriv_eq_zero (fun τ ↦ (hd τ).differentiableAt) (fun τ ↦ (hd τ).deriv) s 0,
      neg_zero, lightlikeTheta_zero]; ring
  have hθ_mono : StrictMono (lightlikeTheta lam) := strictMono_of_deriv_pos fun s ↦ by
    rw [(hasDerivAt_lightlikeTheta hlam s).deriv]; exact inv_pos.mpr (lightlikePsi_pos hlam s)
  have hub : ∀ y : ℝ, ∃ s, y < lightlikeTheta lam s := fun y ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (y / (2 * π)))
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun h ↦ by
      have : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn; rw [h] at this; norm_num at this
    refine ⟨(n : ℝ) * solitonPeriod (-√lam) 0 (√lam),
      lt_trans ?_ ((lightlikeTheta_cor_4_11 hlam).2.1 n hn1).1⟩
    nlinarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp ((le_max_right _ _).trans_lt hn)]
  intro y; obtain ⟨b, hb⟩ := hub y; obtain ⟨a', ha'⟩ := hub (2 * π - y)
  have ha : lightlikeTheta lam (-a') < y := by linarith [hθ_sym a']
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc (hθ_mono.le_iff_le.mp (lt_trans ha hb).le)
    (contDiff_lightlikeTheta hlam).continuous.continuousOn ⟨ha.le, hb.le⟩
  exact ⟨s, hs⟩

private lemma surjective_spacelikeSolitonTheta {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) :
    Function.Surjective (spacelikeSolitonTheta lam μ) := by
  have hθ_mono : StrictMono (spacelikeSolitonTheta lam μ) := strictMono_of_deriv_pos fun s ↦ by
    rw [(hasDerivAt_spacelikeSolitonTheta hμ hroots s).deriv]
    exact inv_pos.mpr (spacelikeSolitonPsi_pos hμ hroots s)
  set x₁ := cubicRoot1 lam μ; set x₂ := cubicRoot2 lam μ; set x₃ := cubicRoot3 lam μ
  set T₀ := solitonPeriod x₁ x₂ x₃
  have h12 := cubicRoot1_lt_cubicRoot2 hroots; have h23 := cubicRoot2_lt_cubicRoot3 hroots
  have hT₀ : 0 < T₀ := solitonPeriod_pos h12 h23
  have hzero_in : ∀ k : ℤ, ∃ z ∈ Ioo ((k : ℝ) * T₀) ((k : ℝ) * T₀ + T₀ / 2),
      ∃ j : ℤ, spacelikeSolitonTheta lam μ z = j * π := fun k ↦ by
    have ha : jacobiSolitonCurvature x₁ x₂ x₃ ((k : ℝ) * T₀) = x₁ := by
      have hp := (periodic_jacobiSolitonCurvature h12 h23).int_mul k 0
      rw [zero_add] at hp; exact hp.trans (jacobiSolitonCurvature_zero x₁ x₂ x₃)
    have hb : jacobiSolitonCurvature x₁ x₂ x₃ ((k : ℝ) * T₀ + T₀ / 2) = x₂ := by
      have hp := (periodic_jacobiSolitonCurvature h12 h23).int_mul k (T₀ / 2)
      rw [add_comm] at hp; exact hp.trans (jacobiSolitonCurvature_half_period h12 h23)
    obtain ⟨z, hz, hkz⟩ := intermediate_value_Icc
      (by linarith : (k : ℝ) * T₀ ≤ (k : ℝ) * T₀ + T₀ / 2)
      (contDiff_jacobiSolitonCurvature cubicRoot_sum h12 h23).continuous.continuousOn
      (by rw [ha, hb]; exact ⟨(cubicRoot1_neg hroots).le, (cubicRoot2_pos_of_mu_neg hroots hμ).le⟩)
    have hsin := spacelikeSolitonPsi_mul_sin_theta hμ hroots z; rw [hkz, neg_zero, zero_div] at hsin
    obtain ⟨j, hj⟩ := sin_eq_zero_iff.mp
      ((mul_eq_zero.mp hsin).resolve_left (spacelikeSolitonPsi_pos hμ hroots z).ne')
    exact ⟨z, ⟨lt_of_le_of_ne hz.1 fun h0 ↦ by
        rw [← h0, ha] at hkz; linarith [cubicRoot1_neg hroots],
      lt_of_le_of_ne hz.2 fun h0 ↦ by
        rw [h0, hb] at hkz; linarith [cubicRoot2_pos_of_mu_neg hroots hμ]⟩, ⟨j, hj.symm⟩⟩
  let z : ℤ → ℝ := fun k ↦ (hzero_in k).choose
  let j : ℤ → ℤ := fun k ↦ (hzero_in k).choose_spec.2.choose
  have hstep : ∀ k : ℤ, j k + 1 ≤ j (k + 1) := fun k ↦ by
    have hθ := hθ_mono (show z k < z (k + 1) by
      dsimp only [z]; have := (hzero_in k).choose_spec.1.2
      have := (hzero_in (k + 1)).choose_spec.1.1; push_cast at *; linarith)
    rw [(hzero_in k).choose_spec.2.choose_spec, (hzero_in (k + 1)).choose_spec.2.choose_spec] at hθ
    have : j k < j (k + 1) := by exact_mod_cast (mul_lt_mul_iff_left₀ pi_pos).mp hθ
    omega
  have hj_neg : ∀ n : ℕ, j (-(n : ℤ)) ≤ j 0 - n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hstep (-(n + 1 : ℤ))
      rw [show (-(n + 1 : ℤ)) + 1 = -(n : ℤ) by ring] at h1; push_cast; omega
  intro y; obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (|y| / π + |(j 0 : ℝ)| + 1))
  have hn1 : 0 < n := Nat.pos_of_ne_zero fun h ↦ by
    have : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn; rw [h] at this; norm_num at this
  have hπn : |y| + |(j 0 : ℝ)| * π < n * π := by
    have hgt : |y| / π < (n : ℝ) - |(j 0 : ℝ)| - 1 := by linarith [(le_max_right _ _).trans_lt hn]
    nlinarith [(div_lt_iff₀ pi_pos).mp hgt, pi_pos]
  have ha : spacelikeSolitonTheta lam μ (z (-(n : ℤ))) < y := by
    have hle : (j (-(n : ℤ)) : ℝ) ≤ (j 0 : ℝ) - n := by exact_mod_cast hj_neg n
    rw [(hzero_in _).choose_spec.2.choose_spec]
    nlinarith [pi_pos, neg_abs_le y, le_abs_self (j 0 : ℝ)]
  have hb : y < spacelikeSolitonTheta lam μ ((n : ℝ) * T₀) := lt_trans
    (by nlinarith [le_abs_self y, abs_nonneg (j 0 : ℝ), pi_pos, hπn])
    ((spacelikeSolitonTheta_cor414 hμ hroots).2.2.1 n hn1).1
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc (hθ_mono.le_iff_le.mp (lt_trans ha hb).le)
    (contDiff_spacelikeSolitonTheta hμ hroots).continuous.continuousOn ⟨ha.le, hb.le⟩
  exact ⟨s, hs⟩

/-- Non-degenerate unconditional witnesses establishing that `SatisfiesTransformedUODE c₁ c₂ c₃ u`
is inhabited in all three causal regimes (`-c₁² + c₂² + c₃² < 0`, `= 0`, `> 0`). -/
theorem transformedUODE_exists_witness :
    (∃ (c₁ c₂ c₃ : ℝ) (u : ℝ → ℝ), -(c₁ ^ 2) + c₂ ^ 2 + c₃ ^ 2 < 0 ∧
        SatisfiesTransformedUODE c₁ c₂ c₃ u) ∧
      (∃ (c₁ c₂ c₃ : ℝ) (u : ℝ → ℝ), (c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) ∧
        -(c₁ ^ 2) + c₂ ^ 2 + c₃ ^ 2 = 0 ∧ SatisfiesTransformedUODE c₁ c₂ c₃ u) ∧
      (∃ (c₁ c₂ c₃ : ℝ) (u : ℝ → ℝ), 0 < -(c₁ ^ 2) + c₂ ^ 2 + c₃ ^ 2 ∧
        SatisfiesTransformedUODE c₁ c₂ c₃ u) := by
  refine ⟨⟨1 / 2, 0, 0, fun _ ↦ 1, by norm_num, satisfiesTransformedUODE_iff.mpr
    ⟨contDiff_const, fun _ ↦ one_pos, fun θ ↦ by
      rw [show deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ _,
        deriv_const]; norm_num⟩⟩, ?_, ?_⟩
  · obtain ⟨u, hu, _⟩ := satisfiesTransformedUODE_of_soliton_polar (c₁ := 1 / 2) (c₂ := 1 / 2)
      (c₃ := 0) (f := lightlikeCurvature 1) (contDiff_lightlikePsi one_pos)
      (lightlikePsi_pos one_pos) (hasDerivAt_lightlikeTheta one_pos)
      (surjective_lightlikeTheta one_pos) (satisfiesSolitonPsiODE_lightlikePsi one_pos)
      (fun s ↦ by linarith [lightlikePsi_mul_one_sub_cos one_pos s])
    exact ⟨1 / 2, 1 / 2, 0, u, Or.inl (by norm_num), by norm_num, hu⟩
  · have hroots : HasThreeRealCubicRoots 4 (-1) :=
      hasThreeRealCubicRoots_iff_disc.mpr ⟨by norm_num, by norm_num⟩
    obtain ⟨u, hu, _⟩ := satisfiesTransformedUODE_of_soliton_polar (c₁ := 0) (c₂ := 0) (c₃ := -1)
      (f := jacobiSolitonCurvature (cubicRoot1 4 (-1)) (cubicRoot2 4 (-1)) (cubicRoot3 4 (-1)))
      (contDiff_spacelikeSolitonPsi (by norm_num) hroots)
      (spacelikeSolitonPsi_pos (by norm_num) hroots)
      (hasDerivAt_spacelikeSolitonTheta (by norm_num) hroots)
      (surjective_spacelikeSolitonTheta (by norm_num) hroots)
      (satisfiesSolitonPsiODE_spacelikeSolitonPsi (by norm_num) hroots) fun s ↦ by
        have h := spacelikeSolitonPsi_mul_sin_theta (by norm_num : (-1 : ℝ) < 0) hroots s
        simp only [neg_neg, sqrt_one, div_one] at h; linarith
    exact ⟨0, 0, -1, u, by norm_num, hu⟩

/-! ### 3. Corollary 1.5 (`cfc250204.tex:402-413`) -/

private lemma contDiff_infty_of_transformedUODE {c₁ c₂ c₃ : ℝ} {u : ℝ → ℝ}
    (hu : SatisfiesTransformedUODE c₁ c₂ c₃ u) : ContDiff ℝ (⊤ : ℕ∞) u := by
  rcases satisfiesTransformedUODE_iff.mp hu with ⟨hcd, hpos, hode⟩
  exact contDiff_infty_of_deriv2_step hcd fun k ih _ ↦ by
    have hdd : deriv (deriv u) = fun θ ↦
        -((-c₁ + c₂ * cos θ + c₃ * sin θ) / (2 * u θ ^ 5)) - u θ / 4 :=
      funext fun θ ↦ by linarith [hode θ]
    rw [hdd]; have hu1 : ContDiff ℝ (k + 1 : ℕ) u := ih.of_le (by norm_cast; omega)
    exact (((contDiff_const.add (contDiff_const.mul (contDiff_cos.of_le le_top))).add
      (contDiff_const.mul (contDiff_sin.of_le le_top))).div (contDiff_const.mul (hu1.pow 5))
      fun θ ↦ mul_ne_zero two_ne_zero (pow_ne_zero 5 (hpos θ).ne')).neg.sub (hu1.div_const 4)

private lemma no_positive_concave_solution {c₁ c₂ c₃ : ℝ} {u : ℝ → ℝ}
    (hP : ∀ θ, 0 ≤ -c₁ + c₂ * cos θ + c₃ * sin θ) :
    ¬ SatisfiesTransformedUODE c₁ c₂ c₃ u := fun hu ↦ by
  have hu_cd := contDiff_infty_of_transformedUODE hu
  rcases satisfiesTransformedUODE_iff.mp hu with ⟨_, hpos, hode⟩
  have hdd_neg : ∀ θ, deriv (deriv u) θ < 0 := fun θ ↦ by
    have : 0 ≤ (-c₁ + c₂ * cos θ + c₃ * sin θ) / (2 * u θ ^ 5) :=
      div_nonneg (hP θ) (by have := hpos θ; positivity)
    linarith [hode θ, hpos θ]
  have hdu_cd := (contDiff_infty_iff_deriv.mp hu_cd).2
  have hdu_anti := antitone_of_deriv_nonpos (hdu_cd.differentiable (by simp)) fun θ ↦ (hdd_neg θ).le
  have hdu_diff := hu_cd.differentiable (by simp)
  rcases lt_or_ge (deriv u 0) 0 with hneg | hnn
  · set b := -u 0 / deriv u 0 + 1
    have hb : 0 < b := add_pos (div_pos_of_neg_of_neg (neg_lt_zero.mpr (hpos 0)) hneg) one_pos
    obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope u (deriv u) hb hu_cd.continuous.continuousOn
      fun x _ ↦ (hdu_diff x).hasDerivAt
    have hmul : deriv u 0 * b = -u 0 + deriv u 0 := by simp only [b]; field_simp [hneg.ne]
    have hle : (u b - u 0) / b ≤ deriv u 0 := by
      have h1 := hdu_anti hc.1.le
      rw [hs] at h1
      simpa only [sub_zero] using h1
    nlinarith [(div_le_iff₀ hb).mp hle, hpos b]
  · obtain ⟨c₀, _, hsc₀⟩ := exists_hasDerivAt_eq_slope (deriv u) (deriv (deriv u))
      (by norm_num : (-1 : ℝ) < 0) hdu_cd.continuous.continuousOn
      fun x _ ↦ (hdu_cd.differentiable (by simp) x).hasDerivAt
    have hpos1 : 0 < deriv u (-1) := by have := hdd_neg c₀; rw [hsc₀] at this; linarith
    set a := -1 - (u (-1) / deriv u (-1) + 1); have ha : a < -1 := by
      linarith [div_pos (hpos (-1)) hpos1]
    obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope u (deriv u) ha hu_cd.continuous.continuousOn
      fun x _ ↦ (hdu_diff x).hasDerivAt
    have hmul : deriv u (-1) * (-1 - a) = u (-1) + deriv u (-1) := by
      simp only [a]; field_simp [hpos1.ne']; ring
    nlinarith [(le_div_iff₀ (by linarith : 0 < -1 - a)).mp (hs ▸ hdu_anti hc.2.le), hpos a]

private lemma transformedUODE_first_integral {c₁ c₂ c₃ : ℝ} {u : ℝ → ℝ}
    (hu : SatisfiesTransformedUODE c₁ c₂ c₃ u) :
    let ψ : ℝ → ℝ := fun θ ↦ (u θ)⁻¹ ^ 2; let v : Fin 3 → ℝ := vec3 c₁ c₂ c₃
    let kg : ℝ → ℝ := fun θ ↦ ψ θ * (-c₁ + c₂ * cos θ + c₃ * sin θ)
    ∃ lam : ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ θ, 0 < ψ θ) ∧ (∀ θ, polarCurvature ψ θ = kg θ) ∧
      (∀ θ, lorentzInner3 v (lightConePolar (ψ θ) θ) = kg θ) ∧
      (∀ θ, HasDerivAt kg (ψ θ * lorentzInner3 v (polarTangent ψ θ)) θ) ∧
      (∀ θ, lorentzInner3 v (polarNullNormal ψ θ) = (lam - kg θ ^ 2) / 2) ∧
      (∀ θ, HasDerivAt (fun τ ↦ lorentzInner3 v (polarTangent ψ τ))
        (ψ θ * ((3 / 2 : ℝ) * kg θ ^ 2 - lam / 2)) θ) ∧
      (∀ θ, lorentzInner3 v (polarTangent ψ θ) ^ 2 =
        kg θ ^ 3 - lam * kg θ - (c₁ ^ 2 - c₂ ^ 2 - c₃ ^ 2)) := by
  have hu_cd := contDiff_infty_of_transformedUODE hu
  obtain ⟨hu_pos, hpol⟩ := satisfiesPolarSolitonODE_iff_transformedUODE.mp hu
  rcases satisfiesPolarSolitonODE_iff.mp hpol with ⟨_, hψ_pos, hψ_ode⟩
  set ψ : ℝ → ℝ := fun θ ↦ (u θ)⁻¹ ^ 2; set v : Fin 3 → ℝ := vec3 c₁ c₂ c₃
  set kg : ℝ → ℝ := fun θ ↦ ψ θ * (-c₁ + c₂ * cos θ + c₃ * sin θ)
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := (hu_cd.inv fun θ ↦ (hu_pos θ).ne').pow 2
  have hψd := hψ_cd.differentiable (by simp)
  have hψdd := (contDiff_infty_iff_deriv.mp hψ_cd).2.differentiable (by simp)
  have hkg_eq : ∀ θ, polarCurvature ψ θ = kg θ := fun θ ↦ by
    rw [polarCurvature_apply, div_eq_iff (mul_ne_zero two_ne_zero (pow_ne_zero 4 (hψ_pos θ).ne'))]
    dsimp only [kg]; linear_combination hψ_ode θ
  have hvr : ∀ θ, lorentzInner3 v (lightConePolar (ψ θ) θ) = kg θ := fun θ ↦ by
    simp only [v, kg, lorentzInner3_apply, vec3_zero, vec3_one, vec3_two,
      lightConePolar_zero, lightConePolar_one, lightConePolar_two]; ring
  have hkg_d : ∀ θ, HasDerivAt kg (ψ θ * lorentzInner3 v (polarTangent ψ θ)) θ := fun θ ↦ by
    have hd := hasDerivAt_lorentzInner3 (hasDerivAt_const θ v)
      (hasDerivAt_lightConePolar_polarTangent (hψd θ) (hψ_pos θ).ne')
    rw [lorentzInner3_zero_left, zero_add, lorentzInner3_smul_right] at hd
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ (hvr τ).symm)
  have hconst_d : ∀ θ, HasDerivAt
      (fun τ ↦ lorentzInner3 v (polarNullNormal ψ τ) + kg τ ^ 2 / 2) 0 θ := fun θ ↦ by
    have hYd := polarNullNormal_hasDerivAt (hψd θ) (hψdd θ) (hψ_pos θ).ne'; rw [hkg_eq θ] at hYd
    have hd := hasDerivAt_lorentzInner3 (hasDerivAt_const θ v) hYd
    rw [lorentzInner3_zero_left, zero_add, lorentzInner3_smul_right] at hd
    convert hd.add (((hkg_d θ).pow 2).div_const (2 : ℝ)) using 1; ring
  set lam := 2 * (lorentzInner3 v (polarNullNormal ψ 0) + kg 0 ^ 2 / 2)
  have hvY : ∀ θ, lorentzInner3 v (polarNullNormal ψ θ) = (lam - kg θ ^ 2) / 2 := fun θ ↦ by
    have := is_const_of_deriv_eq_zero (fun τ ↦ (hconst_d τ).differentiableAt)
      (fun τ ↦ (hconst_d τ).deriv) θ 0
    simp only [lam]; linarith
  have hvT_d : ∀ θ, HasDerivAt (fun τ ↦ lorentzInner3 v (polarTangent ψ τ))
      (ψ θ * ((3 / 2 : ℝ) * kg θ ^ 2 - lam / 2)) θ := fun θ ↦ by
    have hTd := polarTangent_hasDerivAt (hψd θ) (hψdd θ) (hψ_pos θ).ne'; rw [hkg_eq θ] at hTd
    have hd := hasDerivAt_lorentzInner3 (hasDerivAt_const θ v) hTd
    rw [lorentzInner3_zero_left, zero_add, lorentzInner3_smul_right, lorentzInner3_sub_right,
      lorentzInner3_smul_right, hvr θ, hvY θ] at hd; convert hd using 1; ring
  have hvT_sq : ∀ θ, lorentzInner3 v (polarTangent ψ θ) ^ 2 =
      kg θ ^ 3 - lam * kg θ - (c₁ ^ 2 - c₂ ^ 2 - c₃ ^ 2) := fun θ ↦ by
    have ho := polarFrame_inner_relations (ψ := ψ) (θ := θ) (hψ_pos θ).ne'
    have hnorm := lightConeFrame_inner_self
      (mem_rightLightCone_iff.mp (lightConePolar_mem_rightLightCone (hψ_pos θ) θ)).2
      ho.1 ho.2.1 ho.2.2.1 ho.2.2.2.1 ho.2.2.2.2 v
    rw [hvr θ, hvY θ, show lorentzInner3 v v = -(c₁ ^ 2) + c₂ ^ 2 + c₃ ^ 2 by
      simp only [v, lorentzInner3_apply, vec3_zero, vec3_one, vec3_two]; ring] at hnorm; linarith
  exact ⟨lam, hψ_cd, hψ_pos, hkg_eq, hvr, hkg_d, hvY, hvT_d, hvT_sq⟩

/-- Corollary 1.5 (time-like case, `cfc250204.tex:408`): if `-c₁² + c₂² + c₃² < 0`, every global
positive `C²` solution `u` of `u_{θθ} + (2 u⁵)⁻¹ (-c₁ + c₂ cos θ + c₃ sin θ) + u / 4 = 0` is
bounded above and below by positive constants `0 < D₁ ≤ u(θ) ≤ D₂`. -/
theorem cor15_bounded_of_neg_norm {c₁ c₂ c₃ : ℝ} {u : ℝ → ℝ}
    (hneg : -(c₁ ^ 2) + c₂ ^ 2 + c₃ ^ 2 < 0) (hu : SatisfiesTransformedUODE c₁ c₂ c₃ u) :
    ∃ D₁ D₂ : ℝ, 0 < D₁ ∧ ∀ θ, D₁ ≤ u θ ∧ u θ ≤ D₂ := by
  obtain ⟨lam, _, hψ_pos, _, _, _, _, _, hvT_sq⟩ := transformedUODE_first_integral hu
  have hu_pos : ∀ θ, 0 < u θ := (satisfiesTransformedUODE_iff.mp hu).2.1
  set ψ : ℝ → ℝ := fun θ ↦ (u θ)⁻¹ ^ 2; set μ := c₁ ^ 2 - c₂ ^ 2 - c₃ ^ 2
  set kg : ℝ → ℝ := fun θ ↦ ψ θ * (-c₁ + c₂ * cos θ + c₃ * sin θ); set ρ := √(c₂ ^ 2 + c₃ ^ 2)
  have hμ : 0 < μ := by simp only [μ]; linarith
  have hρ_sq : ρ ^ 2 = c₂ ^ 2 + c₃ ^ 2 := sq_sqrt (by positivity)
  have hc1_pos : 0 < c₁ := by
    by_contra hle; push Not at hle
    have h1 := sq_lt_sq.mp (show ρ ^ 2 < (-c₁) ^ 2 by rw [hρ_sq]; linarith)
    rw [abs_of_nonneg (sqrt_nonneg _), abs_of_nonneg (by linarith)] at h1
    exact no_positive_concave_solution
      (fun θ ↦ by linarith [(abs_le.mp (abs_linear_trig_le c₂ c₃ θ)).1]) hu
  have hρ_lt : ρ < c₁ := by
    have h1 := sq_lt_sq.mp (show ρ ^ 2 < c₁ ^ 2 by rw [hρ_sq]; linarith)
    rwa [abs_of_nonneg (sqrt_nonneg _), abs_of_pos hc1_pos] at h1
  set δ := min (1 : ℝ) (μ / (2 * (|lam| + 1))); set M := max (1 : ℝ) (|lam| + 1)
  have hδ : 0 < δ := lt_min one_pos (div_pos hμ (by positivity))
  have hc1ρ : 0 < c₁ + ρ := by linarith [sqrt_nonneg (c₂ ^ 2 + c₃ ^ 2)]
  have hψ_bd : ∀ θ, δ / (c₁ + ρ) ≤ ψ θ ∧ ψ θ ≤ M / (c₁ - ρ) := fun θ ↦ by
    have hP_bd := abs_le.mp (abs_linear_trig_le c₂ c₃ θ)
    have hkg_neg : kg θ < 0 := mul_neg_of_pos_of_neg (hψ_pos θ) (by linarith)
    have hcub : 0 ≤ kg θ ^ 3 - lam * kg θ - μ := by rw [← hvT_sq θ]; exact sq_nonneg _
    have hlo : -M ≤ kg θ := by
      by_contra hlt; push Not at hlt
      have hsq : |lam| + 1 < kg θ ^ 2 := by
        nlinarith [le_max_left (1 : ℝ) (|lam| + 1), le_max_right (1 : ℝ) (|lam| + 1)]
      have := mul_neg_of_neg_of_pos hkg_neg (show 0 < kg θ ^ 2 - lam by linarith [le_abs_self lam])
      linarith [show kg θ ^ 3 - lam * kg θ = kg θ * (kg θ ^ 2 - lam) by ring]
    have hhi : kg θ ≤ -δ := by
      by_contra hgt; push Not at hgt
      have h1 : |lam * kg θ| ≤ (|lam| + 1) * (μ / (2 * (|lam| + 1))) := by
        rw [abs_mul, abs_of_neg hkg_neg]
        have h2 := mul_le_mul_of_nonneg_left (le_trans (by linarith : -kg θ ≤ δ)
          (min_le_right _ _)) (abs_nonneg lam)
        nlinarith [div_nonneg hμ.le (by positivity : (0 : ℝ) ≤ 2 * (|lam| + 1))]
      have h4 : (|lam| + 1) * (μ / (2 * (|lam| + 1))) = μ / 2 := by
        field_simp [(by positivity : (0 : ℝ) < |lam| + 1).ne']
      nlinarith [neg_le_abs (lam * kg θ), sq_pos_of_neg hkg_neg]
    have heq : ψ θ * (-(-c₁ + c₂ * cos θ + c₃ * sin θ)) = -kg θ := by simp only [kg]; ring
    exact ⟨(div_le_iff₀ hc1ρ).mpr (by nlinarith [hψ_pos θ]),
      (le_div_iff₀ (by linarith : 0 < c₁ - ρ)).mpr (by nlinarith [hψ_pos θ])⟩
  refine ⟨(√(M / (c₁ - ρ)))⁻¹, (√(δ / (c₁ + ρ)))⁻¹,
    inv_pos.mpr (sqrt_pos.mpr (div_pos (one_pos.trans_le (le_max_left _ _)) (by linarith))),
    fun θ ↦ ?_⟩
  rw [show u θ = (√(ψ θ))⁻¹ by
    simp only [ψ]; rw [inv_pow, sqrt_inv, sqrt_sq (hu_pos θ).le, inv_inv] ]
  exact ⟨inv_anti₀ (sqrt_pos.mpr (hψ_pos θ)) (sqrt_le_sqrt (hψ_bd θ).2),
    inv_anti₀ (sqrt_pos.mpr (div_pos hδ hc1ρ)) (sqrt_le_sqrt (hψ_bd θ).1)⟩

private lemma abs_quad_gronwall_le {a b x y M₁ M₂ : ℝ} (hx : |x| ≤ M₁) (hy : |y| ≤ M₂) :
    |2 * a * b * (1 + (3 / 2 : ℝ) * (x + y))| ≤
      (1 + (3 / 2 : ℝ) * (M₁ + M₂)) * (a ^ 2 + b ^ 2) := by
  have h1 := abs_add_le (1 : ℝ) ((3 / 2 : ℝ) * (x + y)); have h2 := abs_add_le x y
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_of_pos one_pos] at h1
  have hprod : |2 * a * b| ≤ a ^ 2 + b ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos]; nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  rw [abs_mul]
  exact (mul_le_mul hprod (show |1 + (3 / 2 : ℝ) * (x + y)| ≤ 1 + (3 / 2 : ℝ) * (M₁ + M₂) by
    linarith) (abs_nonneg _) (by positivity)).trans (by rw [mul_comm])

private lemma solitonCurvatureODE_unique_of_bounded {y₁ y₂ : ℝ → ℝ} {lam M : ℝ}
    (hy₁ : ContDiff ℝ 2 y₁) (hy₂ : ContDiff ℝ 2 y₂)
    (hode₁ : ∀ t, deriv (deriv y₁) t = (3 / 2 : ℝ) * y₁ t ^ 2 - lam / 2)
    (hode₂ : ∀ t, deriv (deriv y₂) t = (3 / 2 : ℝ) * y₂ t ^ 2 - lam / 2)
    (hb₁ : ∀ t, |y₁ t| ≤ M) (hb₂ : ∀ t, |y₂ t| ≤ M)
    (h0 : y₁ 0 = y₂ 0) (hd0 : deriv y₁ 0 = deriv y₂ 0) : ∀ t, y₁ t = y₂ t := by
  set w : ℝ → ℝ := fun t ↦ (y₁ t - y₂ t) ^ 2 + (deriv y₁ t - deriv y₂ t) ^ 2
  have hdd : ∀ (y : ℝ → ℝ), ContDiff ℝ 2 y →
      (∀ t, deriv (deriv y) t = (3 / 2 : ℝ) * y t ^ 2 - lam / 2) →
      ∀ t, HasDerivAt (deriv y) ((3 / 2 : ℝ) * y t ^ 2 - lam / 2) t := fun y hy ho t ↦ by
    rw [← ho t]; exact (((contDiff_succ_iff_deriv (n := 1)).mp hy).2.2.differentiable
      (by norm_num) t).hasDerivAt
  have hw_d : ∀ t, HasDerivAt w
      (2 * (y₁ t - y₂ t) * (deriv y₁ t - deriv y₂ t) * (1 + (3 / 2 : ℝ) * (y₁ t + y₂ t))) t :=
    fun t ↦ by
      convert (((hy₁.differentiable (by norm_num) t).hasDerivAt.sub
        (hy₂.differentiable (by norm_num) t).hasDerivAt).pow 2).add
        (((hdd y₁ hy₁ hode₁ t).sub (hdd y₂ hy₂ hode₂ t)).pow 2) using 1
      simp only [Pi.sub_apply]; ring
  have hw0 : w 0 = 0 := by simp [w, h0, hd0]
  intro t
  have hwt0 : w t = 0 := by
    rcases le_total 0 t with ht | ht
    · exact (gronwall_zero_of_abs_deriv_le ht (fun τ ↦ by positivity) hw_d
        fun τ _ ↦ abs_quad_gronwall_le (hb₁ τ) (hb₂ τ)).1 hw0
    · exact (gronwall_zero_of_abs_deriv_le ht (fun τ ↦ by positivity) hw_d
        fun τ _ ↦ abs_quad_gronwall_le (hb₁ τ) (hb₂ τ)).2 hw0
  linarith [sq_eq_zero_iff.mp (show (y₁ t - y₂ t) ^ 2 = 0 by
    nlinarith [sq_nonneg (deriv y₁ t - deriv y₂ t)])]

private lemma gronwall_stationary_point_absurd {ψ kg z : ℝ → ℝ} {a θs xs : ℝ}
    (ha : a ≤ θs) (hψ_c : Continuous ψ) (hψ_pos : ∀ τ, 0 < ψ τ) (hkg_c : Continuous kg)
    (hkg_d : ∀ τ, HasDerivAt kg (ψ τ * z τ) τ)
    (hz_d : ∀ τ, HasDerivAt z (ψ τ * ((3 / 2 : ℝ) * (kg τ ^ 2 - xs ^ 2))) τ)
    (hxs : 0 < xs) (hkg_s : kg θs = xs) (hz_s : z θs = 0) (hkg_a : kg a < 0) : False := by
  obtain ⟨b₁, _, hb₁⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha) hψ_c.continuousOn
  obtain ⟨b₂, _, hb₂⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha) hkg_c.abs.continuousOn
  set w : ℝ → ℝ := fun τ ↦ (kg τ - xs) ^ 2 + z τ ^ 2
  have hw_d : ∀ τ, HasDerivAt w
      (ψ τ * (2 * (kg τ - xs) * z τ * (1 + (3 / 2 : ℝ) * (kg τ + xs)))) τ := fun τ ↦ by
    convert (((hkg_d τ).sub_const xs).pow 2).add ((hz_d τ).pow 2) using 1; ring
  have hw0 : w a = 0 :=
    (gronwall_zero_of_abs_deriv_le (K := ψ b₁ * (1 + (3 / 2 : ℝ) * (|kg b₂| + xs)))
      ha (fun τ ↦ by positivity) hw_d fun τ hτ ↦ by
        rw [abs_mul, abs_of_pos (hψ_pos τ)]
        exact (mul_le_mul (hb₁ hτ) (abs_quad_gronwall_le (hb₂ hτ) (by rw [abs_of_pos hxs]))
          (abs_nonneg _) (hψ_pos b₁).le).trans_eq (by ring)).2
      (by simp only [w, hkg_s, hz_s, sub_self]; ring)
  linarith [sq_eq_zero_iff.mp (show (kg a - xs) ^ 2 = 0 by nlinarith [sq_nonneg (z a)])]

private lemma neg_mu_three_roots {lam μ a α b : ℝ} {ψ kg z : ℝ → ℝ}
    (hψ_c : Continuous ψ) (hψ_pos : ∀ θ, 0 < ψ θ) (hkg_c : Continuous kg)
    (hkg_d : ∀ θ, HasDerivAt kg (ψ θ * z θ) θ)
    (hz_d : ∀ θ, HasDerivAt z (ψ θ * ((3 / 2 : ℝ) * kg θ ^ 2 - lam / 2)) θ)
    (hz_sq : ∀ θ, z θ ^ 2 = kg θ ^ 3 - lam * kg θ - μ)
    (ha : a ≤ α) (hb : α ≤ b) (hka : kg a < 0) (hkα : 0 < kg α) (hkb : kg b < 0) :
    HasThreeRealCubicRoots lam μ ∧ ∃ θz, kg θz = 0 := by
  obtain ⟨θz, _, hkgz⟩ := intermediate_value_Icc ha hkg_c.continuousOn ⟨hka.le, hkα.le⟩
  obtain ⟨θs, hθs_mem, hθs_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (ha.trans hb))
    hkg_c.continuousOn
  have hx_pos : 0 < kg θs := hkα.trans_le (hθs_max ⟨ha, hb⟩)
  have hloc : IsLocalMax kg θs := hθs_max.isLocalMax (Icc_mem_nhds
    (lt_of_le_of_ne hθs_mem.1 fun h0 ↦ by rw [← h0] at hx_pos; linarith)
    (lt_of_le_of_ne hθs_mem.2 fun h0 ↦ by rw [h0] at hx_pos; linarith))
  have hz0 : z θs = 0 :=
    (mul_eq_zero.mp ((hkg_d θs).deriv.symm.trans hloc.deriv_eq_zero)).resolve_left (hψ_pos θs).ne'
  have hroot : μ = kg θs ^ 3 - lam * kg θs := by
    have := hz_sq θs; rw [hz0, zero_pow two_ne_zero] at this; linarith
  have h3x_le : 3 * kg θs ^ 2 ≤ lam := by
    by_contra hgt; push Not at hgt
    set x := max (kg θs / 2) (kg θs - (3 * kg θs ^ 2 - lam) / (6 * kg θs))
    have hstep : 0 < (3 * kg θs ^ 2 - lam) / (6 * kg θs) := div_pos (by linarith) (by linarith)
    have hx_lt : x < kg θs := max_lt (by linarith) (by linarith)
    have hx_mem : x ∈ Icc (kg θz) (kg θs) := by
      rw [hkgz]; exact ⟨(lt_of_lt_of_le (by linarith) (le_max_left _ _)).le, hx_lt.le⟩
    obtain ⟨τ, hτ⟩ : ∃ τ, kg τ = x := by
      rcases le_total θz θs with hle | hle
      · obtain ⟨τ, _, hτ⟩ := intermediate_value_Icc hle hkg_c.continuousOn hx_mem; exact ⟨τ, hτ⟩
      · obtain ⟨τ, _, hτ⟩ := intermediate_value_Icc' hle hkg_c.continuousOn hx_mem; exact ⟨τ, hτ⟩
    have hnn : 0 ≤ (x - kg θs) * (x ^ 2 + kg θs * x + kg θs ^ 2 - lam) := by
      rw [show (x - kg θs) * (x ^ 2 + kg θs * x + kg θs ^ 2 - lam) = x ^ 3 - lam * x - μ by
        rw [hroot]; ring, ← hτ, ← hz_sq τ]; exact sq_nonneg _
    have hq_pos : 0 < x ^ 2 + kg θs * x + kg θs ^ 2 - lam := by
      have hge := le_max_right (kg θs / 2) (kg θs - (3 * kg θs ^ 2 - lam) / (6 * kg θs))
      have hdiff : (3 * kg θs ^ 2 - lam) / (6 * kg θs) * (3 * kg θs) =
          (3 * kg θs ^ 2 - lam) / 2 := by field_simp [hx_pos.ne']; ring
      nlinarith [sq_nonneg (kg θs - x)]
    linarith [mul_neg_of_neg_of_pos (show x - kg θs < 0 by linarith) hq_pos]
  have h3x_lt : 3 * kg θs ^ 2 < lam := lt_of_le_of_ne h3x_le fun heq ↦
    gronwall_stationary_point_absurd hθs_mem.1 hψ_c hψ_pos hkg_c hkg_d
      (fun τ ↦ by convert hz_d τ using 1; rw [← heq]; ring) hx_pos rfl hz0 hka
  have hid : 4 * lam ^ 3 - 27 * μ ^ 2 = (lam - 3 * kg θs ^ 2) ^ 2 * (4 * lam - 3 * kg θs ^ 2) := by
    rw [hroot]; ring
  exact ⟨hasThreeRealCubicRoots_iff_disc.mpr ⟨by nlinarith [sq_pos_of_pos hx_pos],
    by nlinarith [sq_pos_of_pos (show 0 < lam - 3 * kg θs ^ 2 by linarith)]⟩, ⟨θz, hkgz⟩⟩

private lemma transformedUODE_three_roots_and_kg_bounds {c₁ c₂ c₃ lam : ℝ} {u ψ kg z : ℝ → ℝ}
    (hne : c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) (hnn : 0 ≤ -(c₁ ^ 2) + c₂ ^ 2 + c₃ ^ 2)
    (hu : SatisfiesTransformedUODE c₁ c₂ c₃ u) (hψ_c : Continuous ψ) (hψ_pos : ∀ θ, 0 < ψ θ)
    (hkg_def : ∀ θ, kg θ = ψ θ * (-c₁ + c₂ * cos θ + c₃ * sin θ))
    (hkg_d : ∀ θ, HasDerivAt kg (ψ θ * z θ) θ)
    (hz_d : ∀ θ, HasDerivAt z (ψ θ * ((3 / 2 : ℝ) * kg θ ^ 2 - lam / 2)) θ)
    (hz_sq : ∀ θ, z θ ^ 2 = kg θ ^ 3 - lam * kg θ - (c₁ ^ 2 - c₂ ^ 2 - c₃ ^ 2)) :
    let μ := c₁ ^ 2 - c₂ ^ 2 - c₃ ^ 2
    HasThreeRealCubicRoots lam μ ∧ (μ = 0 → 0 < c₁) ∧
      ∀ θ, kg θ ∈ Icc (cubicRoot1 lam μ) (cubicRoot2 lam μ) := by
  set μ := c₁ ^ 2 - c₂ ^ 2 - c₃ ^ 2
  have hcub : ∀ θ, 0 ≤ kg θ ^ 3 - lam * kg θ - μ := fun θ ↦ by rw [← hz_sq θ]; exact sq_nonneg _
  rcases eq_or_lt_of_le hnn with hzero | hpos_norm
  · have hμ0 : μ = 0 := by simp only [μ]; linarith
    have hc1_pos : 0 < c₁ := by
      have hc1_ne : c₁ ≠ 0 := fun h0 ↦ by
        rcases hne with h | h | h
        · exact h h0
        · exact h (sq_eq_zero_iff.mp (by rw [h0] at hzero; nlinarith [sq_nonneg c₃]))
        · exact h (sq_eq_zero_iff.mp (by rw [h0] at hzero; nlinarith [sq_nonneg c₂]))
      by_contra hle; push Not at hle
      have hρ_eq : √(c₂ ^ 2 + c₃ ^ 2) = -c₁ :=
        (sq_eq_sq₀ (sqrt_nonneg _) (by linarith)).mp (by rw [sq_sqrt (by positivity)]; linarith)
      exact no_positive_concave_solution
        (fun θ ↦ by linarith [(abs_le.mp (abs_linear_trig_le c₂ c₃ θ)).1]) hu
    have hρ_eq : √(c₂ ^ 2 + c₃ ^ 2) = c₁ :=
      (sq_eq_sq₀ (sqrt_nonneg _) hc1_pos.le).mp (by rw [sq_sqrt (by positivity)]; linarith)
    have hkg_np : ∀ θ, kg θ ≤ 0 := fun θ ↦ by
      rw [hkg_def θ]; exact mul_nonpos_of_nonneg_of_nonpos (hψ_pos θ).le
        (by linarith [(abs_le.mp (abs_linear_trig_le c₂ c₃ θ)).2])
    obtain ⟨θ₁, hθ₁⟩ : ∃ θ₁, kg θ₁ < 0 := by
      by_cases h0 : -c₁ + c₂ * cos 0 + c₃ * sin 0 < 0
      · exact ⟨0, by rw [hkg_def 0]; exact mul_neg_of_pos_of_neg (hψ_pos 0) h0⟩
      · refine ⟨π, by rw [hkg_def π]; refine mul_neg_of_pos_of_neg (hψ_pos π) ?_
                      simp only [cos_zero, sin_zero, cos_pi, sin_pi] at h0 ⊢; linarith⟩
    have hlam : 0 < lam := by
      have h1 := hcub θ₁; rw [hμ0, sub_zero] at h1
      have := nonpos_of_mul_nonneg_right (show 0 ≤ kg θ₁ * (kg θ₁ ^ 2 - lam) by linarith) hθ₁
      nlinarith [sq_pos_of_neg hθ₁]
    have hroots : HasThreeRealCubicRoots lam μ := by
      rw [hμ0]; exact hasThreeRealCubicRoots_iff_disc.mpr ⟨hlam, by nlinarith [sq_pos_of_pos hlam]⟩
    refine ⟨hroots, fun _ ↦ hc1_pos, fun θ ↦ ?_⟩
    have hr := cubicRoot_of_mu_zero (by rwa [hμ0] at hroots)
    rw [hμ0, hr.1, hr.2.1]; refine ⟨?_, hkg_np θ⟩
    rcases eq_or_lt_of_le (hkg_np θ) with h0 | hlt
    · rw [h0]; linarith [sqrt_pos.mpr hlam]
    · have h1 := hcub θ; rw [hμ0, sub_zero] at h1
      have := nonpos_of_mul_nonneg_right (show 0 ≤ kg θ * (kg θ ^ 2 - lam) by linarith) hlt
      have hab : |kg θ| ≤ √lam := by
        rw [← sqrt_sq (abs_nonneg _), sq_abs]; exact sqrt_le_sqrt (by linarith)
      rw [abs_of_neg hlt] at hab; linarith
  · set ρ := √(c₂ ^ 2 + c₃ ^ 2); have hρ_sq : ρ ^ 2 = c₂ ^ 2 + c₃ ^ 2 := sq_sqrt (by positivity)
    have hρ_pos : 0 < ρ := sqrt_pos.mpr (by nlinarith [sq_nonneg c₁])
    have hc1_lt : |c₁| < ρ := by
      rw [← abs_of_pos hρ_pos]; exact sq_lt_sq.mp (by rw [hρ_sq]; linarith)
    obtain ⟨α, hαc, hαs⟩ := exists_angle_unit (a := c₂ / ρ) (b := c₃ / ρ) (by
      field_simp [hρ_pos.ne']; linarith [hρ_sq])
    have hdot : c₂ * cos α + c₃ * sin α = ρ := by rw [hαc, hαs]; field_simp [hρ_pos.ne']; linarith
    have hkg_c : Continuous kg := by
      rw [show kg = fun θ ↦ ψ θ * (-c₁ + c₂ * cos θ + c₃ * sin θ) from funext hkg_def]; fun_prop
    obtain ⟨hroots, ⟨θz, hkgz⟩⟩ := neg_mu_three_roots hψ_c hψ_pos hkg_c hkg_d hz_d hz_sq
      (by linarith [pi_pos] : α - π ≤ α) (by linarith [pi_pos] : α ≤ α + π)
      (by rw [hkg_def, cos_sub_pi, sin_sub_pi]
          exact mul_neg_of_pos_of_neg (hψ_pos _) (by linarith [(abs_lt.mp hc1_lt).1]))
      (by rw [hkg_def]; exact mul_pos (hψ_pos α) (by linarith [(abs_lt.mp hc1_lt).2]))
      (by rw [hkg_def, cos_add_pi, sin_add_pi]
          exact mul_neg_of_pos_of_neg (hψ_pos _) (by linarith [(abs_lt.mp hc1_lt).1]))
    have hμ : μ < 0 := by simp only [μ]; linarith
    refine ⟨hroots, fun h0 ↦ absurd h0 hμ.ne, fun θ ↦ ?_⟩
    set x₁ := cubicRoot1 lam μ; set x₂ := cubicRoot2 lam μ; set x₃ := cubicRoot3 lam μ
    have h12 := cubicRoot1_lt_cubicRoot2 hroots; have h23 := cubicRoot2_lt_cubicRoot3 hroots
    refine ⟨by by_contra hlt; push Not at hlt
               have h1 := hcub θ; rw [cubic_factor hroots] at h1
               linarith [mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
                 (show kg θ - x₁ < 0 by linarith) (show kg θ - x₂ < 0 by linarith))
                 (show kg θ - x₃ < 0 by linarith)], ?_⟩
    by_contra hgt; push Not at hgt
    set y := (x₂ + min (kg θ) x₃) / 2; have hmin := lt_min hgt h23
    have hy_mem : y ∈ Icc (kg θz) (kg θ) := by
      rw [hkgz]
      exact ⟨by simp only [y]; linarith [cubicRoot2_pos_of_mu_neg hroots hμ],
        by simp only [y]; linarith [min_le_left (kg θ) x₃]⟩
    obtain ⟨τ, hτ⟩ : ∃ τ, kg τ = y := by
      rcases le_total θz θ with hle | hle
      · obtain ⟨τ, _, hτ⟩ := intermediate_value_Icc hle hkg_c.continuousOn hy_mem; exact ⟨τ, hτ⟩
      · obtain ⟨τ, _, hτ⟩ := intermediate_value_Icc' hle hkg_c.continuousOn hy_mem; exact ⟨τ, hτ⟩
    have h1 := hcub τ; rw [hτ, cubic_factor hroots] at h1
    linarith [mul_neg_of_pos_of_neg (mul_pos (show 0 < y - x₁ by simp only [y]; linarith)
      (show 0 < y - x₂ by simp only [y]; linarith))
      (show y - x₃ < 0 by simp only [y]; linarith [min_le_right (kg θ) x₃])]

private lemma surjective_arcLength_of_bounded_kg {ψ kg : ℝ → ℝ} {M : ℝ}
    (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_pos : ∀ θ, 0 < ψ θ) (hM : 0 ≤ M)
    (hkg_eq : ∀ θ, polarCurvature ψ θ = kg θ) (hkg_bd : ∀ θ, |kg θ| ≤ M) :
    Function.Surjective (fun θ ↦ ∫ τ in (0 : ℝ)..θ, ψ τ) := by
  set s : ℝ → ℝ := fun θ ↦ ∫ τ in (0 : ℝ)..θ, ψ τ; set r := fun θ ↦ lightConePolar (ψ θ) θ
  set T := polarTangent ψ; set Y := polarNullNormal ψ; set K := 2 * (1 + M)
  set N : ℝ → ℝ := fun θ ↦ ∑ i : Fin 3, (r θ i ^ 2 + T θ i ^ 2 + Y θ i ^ 2)
  have hψd := hψ_cd.differentiable (by simp)
  have hψdd := (contDiff_infty_iff_deriv.mp hψ_cd).2.differentiable (by simp)
  have hs_d : ∀ θ, HasDerivAt s (ψ θ) θ := fun θ ↦
    intervalIntegral.integral_hasDerivAt_right (hψ_cd.continuous.intervalIntegrable 0 θ)
      (hψ_cd.continuous.stronglyMeasurableAtFilter _ _) hψ_cd.continuous.continuousAt
  have hs_mono : StrictMono s :=
    strictMono_of_deriv_pos fun θ ↦ by rw [(hs_d θ).deriv]; exact hψ_pos θ
  have hN_d : ∀ θ, HasDerivAt N (2 * ψ θ * (1 + kg θ) *
      ∑ i : Fin 3, (r θ i * T θ i - T θ i * Y θ i)) θ := fun θ ↦ by
    have hr := hasDerivAt_lightConePolar_polarTangent (hψd θ) (hψ_pos θ).ne'
    have hT := polarTangent_hasDerivAt (hψd θ) (hψdd θ) (hψ_pos θ).ne'
    have hY := polarNullNormal_hasDerivAt (hψd θ) (hψdd θ) (hψ_pos θ).ne'
    rw [hkg_eq θ] at hT hY
    convert HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (by
      convert (((hasDerivAt_pi.mp hr i).pow 2).add ((hasDerivAt_pi.mp hT i).pow 2)).add
        ((hasDerivAt_pi.mp hY i).pow 2) using 1
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring :
      HasDerivAt (fun τ ↦ r τ i ^ 2 + T τ i ^ 2 + Y τ i ^ 2)
        (2 * ψ θ * (1 + kg θ) * (r θ i * T θ i - T θ i * Y θ i)) θ) using 1
    rw [Finset.mul_sum]
  have hN_bd : ∀ θ, |2 * ψ θ * (1 + kg θ) * ∑ i : Fin 3, (r θ i * T θ i - T θ i * Y θ i)| ≤
      K * ψ θ * N θ := fun θ ↦ by
    have hsum : |∑ i : Fin 3, (r θ i * T θ i - T θ i * Y θ i)| ≤ N θ :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        have h1 := abs_sub (r θ i * T θ i) (T θ i * Y θ i); rw [abs_mul, abs_mul] at h1
        nlinarith [sq_nonneg (|r θ i| - |T θ i|), sq_nonneg (|T θ i| - |Y θ i|),
          sq_abs (r θ i), sq_abs (T θ i), sq_abs (Y θ i)])
    have h1k : |1 + kg θ| ≤ 1 + M := by
      have := abs_add_le (1 : ℝ) (kg θ); rw [abs_of_pos one_pos] at this; linarith [hkg_bd θ]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (hψ_pos θ)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h1k (by linarith [hψ_pos θ])) hsum (abs_nonneg _)
      (mul_nonneg (by linarith [hψ_pos θ]) (by linarith))).trans_eq (by simp only [K]; ring)
  have hψ_lb : ∀ θ, 1 ≤ ψ θ * (1 + N θ) := fun θ ↦ by
    have ho := polarFrame_inner_relations (ψ := ψ) (θ := θ) (hψ_pos θ).ne'
    have hY0 := ho.2.1; have hrY := ho.2.2.2.2; rw [lorentzInner3_apply] at hY0 hrY
    simp only [lightConePolar_zero, lightConePolar_one, lightConePolar_two] at hrY
    have htrig := abs_linear_trig_le (Y θ 1) (Y θ 2) θ
    rw [show Y θ 1 ^ 2 + Y θ 2 ^ 2 = Y θ 0 ^ 2 by linarith, sqrt_sq_eq_abs] at htrig
    have hY0_le : Y θ 0 ^ 2 ≤ N θ := by
      rw [show N θ = ∑ i : Fin 3, (r θ i ^ 2 + T θ i ^ 2 + Y θ i ^ 2) from rfl, Fin.sum_univ_three]
      nlinarith [sq_nonneg (r θ 0), sq_nonneg (T θ 0), sq_nonneg (r θ 1), sq_nonneg (T θ 1),
        sq_nonneg (Y θ 1), sq_nonneg (r θ 2), sq_nonneg (T θ 2), sq_nonneg (Y θ 2)]
    nlinarith [(abs_le.mp htrig).2, neg_abs_le (Y θ 0), sq_nonneg (1 - |Y θ 0|), sq_abs (Y θ 0),
      hψ_pos θ]
  have hs0 : s 0 = 0 := intervalIntegral.integral_same
  have hN_bound : ∀ (R θ : ℝ), |s θ| ≤ R → N θ ≤ N 0 * exp (K * R) := fun R θ hR ↦ by
    have h1 : N θ ≤ N 0 * exp (K * |s θ|) := by
      rcases le_total 0 θ with hθ | hθ
      · have hle := exp_mul_le_of_deriv_le hθ hs_d hN_d fun τ _ ↦ (abs_le.mp (hN_bd τ)).2
        simp only [hs0, mul_zero, exp_zero, one_mul] at hle
        have hm := mul_le_mul_of_nonneg_right hle (exp_pos (K * s θ)).le
        rwa [mul_right_comm, ← exp_add, show -K * s θ + K * s θ = 0 by ring, exp_zero, one_mul,
          ← abs_of_nonneg (show 0 ≤ s θ from hs0 ▸ hs_mono.monotone hθ)] at hm
      · have hle := exp_mul_le_of_deriv_le (K := -K) hθ hs_d (fun τ ↦ (hN_d τ).neg)
          fun τ _ ↦ by simp only [Pi.neg_apply]; linarith [(abs_le.mp (hN_bd τ)).1]
        simp only [hs0, neg_neg, mul_zero, exp_zero, one_mul, Pi.neg_apply] at hle
        have hm := mul_le_mul_of_nonneg_right (show exp (K * s θ) * N θ ≤ N 0 by linarith)
          (exp_pos (-K * s θ)).le
        rwa [mul_right_comm, ← exp_add, show K * s θ + -K * s θ = 0 by ring, exp_zero, one_mul,
          show -K * s θ = K * (-s θ) by ring,
          ← abs_of_nonpos (show s θ ≤ 0 from hs0 ▸ hs_mono.monotone hθ)] at hm
    exact h1.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hR
      (by positivity))) (Finset.sum_nonneg fun _ _ ↦ by positivity))
  have hseg : ∀ (a b R : ℝ), a ≤ b → (∀ τ ∈ Icc a b, |s τ| ≤ R) →
      (b - a) * (1 + N 0 * exp (K * R))⁻¹ ≤ s b - s a := fun a b R hab hR ↦ by
    set C := N 0 * exp (K * R); have hC1 : 0 < 1 + C := by positivity
    have hint : ∫ _ in a..b, (1 + C)⁻¹ ≤ ∫ τ in a..b, ψ τ :=
      intervalIntegral.integral_mono_on hab intervalIntegrable_const
        (hψ_cd.continuous.intervalIntegrable a b) fun τ hτ ↦ by
          rw [inv_le_iff_one_le_mul₀ hC1]
          exact (hψ_lb τ).trans (mul_le_mul_of_nonneg_left
            (by linarith [hN_bound R τ (hR τ hτ)]) (hψ_pos τ).le)
    rwa [intervalIntegral.integral_const, smul_eq_mul, ← intervalIntegral.integral_interval_sub_left
      (hψ_cd.continuous.intervalIntegrable 0 b) (hψ_cd.continuous.intervalIntegrable 0 a)] at hint
  have hbd : ∀ S : ℝ, (∃ θ, S < s θ) ∧ (∃ θ, s θ < S) := fun S ↦ ⟨by
    by_contra h; push Not at h; set R := max S 0; set C := N 0 * exp (K * R)
    set θ₁ := (1 + C) * (R + 1); have hC1 : 0 < 1 + C := by positivity
    have h1 := hseg 0 θ₁ R (by positivity) fun τ hτ ↦ abs_le.mpr
      ⟨by linarith [hs0 ▸ hs_mono.monotone hτ.1, le_max_right S 0], (h τ).trans (le_max_left _ _)⟩
    rw [show (θ₁ - 0) * (1 + C)⁻¹ = R + 1 by simp only [θ₁, sub_zero]; field_simp [hC1.ne'],
      hs0, sub_zero] at h1; linarith [h θ₁, le_max_left S 0], by
    by_contra h; push Not at h; set R := max (-S) 0; set C := N 0 * exp (K * R)
    set θ₁ := -((1 + C) * (R + 1)); have hC1 : 0 < 1 + C := by positivity
    have h1 := hseg θ₁ 0 R (by simp only [θ₁]; nlinarith [le_max_right (-S) 0]) fun τ hτ ↦
      abs_le.mpr ⟨by linarith [h τ, le_max_left (-S) 0],
        by linarith [hs0 ▸ hs_mono.monotone hτ.2, le_max_right (-S) 0]⟩
    rw [show (0 - θ₁) * (1 + C)⁻¹ = R + 1 by
      simp only [θ₁, zero_sub, neg_neg]; field_simp [hC1.ne'], hs0, zero_sub] at h1
    linarith [h θ₁, le_max_left (-S) 0]⟩
  intro y; obtain ⟨⟨b, hb⟩, ⟨a, ha⟩⟩ := hbd y
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc (hs_mono.le_iff_le.mp (lt_trans ha hb).le)
    (continuous_iff_continuousAt.mpr fun τ ↦ (hs_d τ).continuousAt).continuousOn ⟨ha.le, hb.le⟩
  exact ⟨θ, hθ⟩

private lemma transformedUODE_global_soliton_lift {c₁ c₂ c₃ : ℝ} {u : ℝ → ℝ}
    (hne : c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) (hnn : 0 ≤ -(c₁ ^ 2) + c₂ ^ 2 + c₃ ^ 2)
    (hu : SatisfiesTransformedUODE c₁ c₂ c₃ u) :
    let ψ : ℝ → ℝ := fun θ ↦ (u θ)⁻¹ ^ 2; let v : Fin 3 → ℝ := vec3 c₁ c₂ c₃
    let μ := c₁ ^ 2 - c₂ ^ 2 - c₃ ^ 2
    ∃ (lam T₀ t₀ : ℝ) (s θh ψh kh : ℝ → ℝ) (rh Th Yh : ℝ → Fin 3 → ℝ),
      0 < T₀ ∧ HasThreeRealCubicRoots lam μ ∧ (μ = 0 → 0 < c₁) ∧
      (∀ θ, θh (s θ) = θ) ∧ (∀ t, ψh t = ψ (θh t)) ∧
      HasPolarLift rh ψh θh ∧ HasLightConeFrenet rh Th Yh kh ∧ ContDiff ℝ 3 kh ∧
      (∀ t, kh t = jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
        (cubicRoot3 lam μ) (t + t₀)) ∧
      Function.Periodic kh T₀ ∧ (¬ ∃ a, ∀ t, kh t = a) ∧
      ∀ t, deriv kh t • rh t - kh t • Th t = lorentzCross3 v (rh t) := by
  obtain ⟨lam, hψ_cd, hψ_pos, hkg_eq, hvr, hkg_d, _, hvT_d, hvT_sq⟩ :=
    transformedUODE_first_integral hu
  set ψ : ℝ → ℝ := fun θ ↦ (u θ)⁻¹ ^ 2; set v : Fin 3 → ℝ := vec3 c₁ c₂ c₃
  set kg : ℝ → ℝ := fun θ ↦ ψ θ * (-c₁ + c₂ * cos θ + c₃ * sin θ); set μ := c₁ ^ 2 - c₂ ^ 2 - c₃ ^ 2
  obtain ⟨hroots, hc1_pos, hkg_Icc⟩ := transformedUODE_three_roots_and_kg_bounds hne hnn hu
    hψ_cd.continuous hψ_pos (fun _ ↦ rfl) hkg_d hvT_d hvT_sq
  set x₁ := cubicRoot1 lam μ; set x₂ := cubicRoot2 lam μ; set x₃ := cubicRoot3 lam μ
  set T₀ := solitonPeriod x₁ x₂ x₃; set M := max |x₁| |x₂|
  have h12 := cubicRoot1_lt_cubicRoot2 hroots; have h23 := cubicRoot2_lt_cubicRoot3 hroots
  have hT₀ : 0 < T₀ := solitonPeriod_pos h12 h23
  have hkg_bd : ∀ θ, |kg θ| ≤ M := fun θ ↦ abs_le.mpr
    ⟨by linarith [(hkg_Icc θ).1, neg_abs_le x₁, le_max_left |x₁| |x₂|],
     by linarith [(hkg_Icc θ).2, le_abs_self x₂, le_max_right |x₁| |x₂|]⟩
  set s : ℝ → ℝ := fun θ ↦ ∫ τ in (0 : ℝ)..θ, ψ τ
  have hs_d : ∀ θ, HasDerivAt s (ψ θ) θ := fun θ ↦
    intervalIntegral.integral_hasDerivAt_right (hψ_cd.continuous.intervalIntegrable 0 θ)
      (hψ_cd.continuous.stronglyMeasurableAtFilter _ _) hψ_cd.continuous.continuousAt
  let e : ℝ ≃o ℝ := (strictMono_of_deriv_pos fun θ ↦ by
    rw [(hs_d θ).deriv]; exact hψ_pos θ).orderIsoOfSurjective s
    (surjective_arcLength_of_bounded_kg hψ_cd hψ_pos
      (le_trans (abs_nonneg x₁) (le_max_left _ _)) hkg_eq hkg_bd)
  set θh : ℝ → ℝ := fun t ↦ e.symm t
  have hθh_d : ∀ t, HasDerivAt θh ((ψ (θh t))⁻¹) t := fun t ↦
    (hs_d (θh t)).of_local_left_inverse e.symm.continuous.continuousAt (hψ_pos (θh t)).ne'
      (Filter.Eventually.of_forall e.apply_symm_apply)
  have hθh_cd : ContDiff ℝ (⊤ : ℕ∞) θh := contDiff_infty.mpr fun n ↦ by
    induction n with
    | zero => exact contDiff_zero.mpr e.symm.continuous
    | succ n ih =>
      refine (contDiff_succ_iff_deriv (n := n)).mpr
        ⟨fun t ↦ (hθh_d t).differentiableAt, by simp, ?_⟩
      rw [show deriv θh = fun t ↦ (ψ (θh t))⁻¹ from funext fun t ↦ (hθh_d t).deriv]
      exact ((hψ_cd.of_le (by simp)).comp ih).inv fun t ↦ (hψ_pos (θh t)).ne'
  set ψh := fun t ↦ ψ (θh t); set rh := fun t ↦ lightConePolar (ψh t) (θh t)
  set Th := fun t ↦ polarTangent ψ (θh t); set Yh := fun t ↦ polarNullNormal ψ (θh t)
  set kh := fun t ↦ kg (θh t)
  have hψd := hψ_cd.differentiable (by simp)
  have hψdd := (contDiff_infty_iff_deriv.mp hψ_cd).2.differentiable (by simp)
  let ho (t : ℝ) := polarFrame_inner_relations (ψ := ψ) (θ := θh t) (hψ_pos _).ne'
  have hLC : HasLightConeFrenet rh Th Yh kh :=
    ⟨fun t ↦ lightConePolar_mem_rightLightCone (hψ_pos (θh t)) (θh t),
      fun t ↦ (ho t).1, fun t ↦ (ho t).2.1, fun t ↦ (ho t).2.2.1, fun t ↦ (ho t).2.2.2.1,
      fun t ↦ (ho t).2.2.2.2, fun t ↦ by
        convert (hasDerivAt_lightConePolar_polarTangent (hψd (θh t))
          (hψ_pos _).ne').scomp t (hθh_d t) using 1
        · ext τ; rfl
        · rw [smul_smul, inv_mul_cancel₀ (hψ_pos _).ne', one_smul],
      fun t ↦ by
        have h := (polarTangent_hasDerivAt (hψd (θh t)) (hψdd (θh t))
          (hψ_pos _).ne').scomp t (hθh_d t)
        rw [hkg_eq (θh t)] at h; convert h using 1
        · ext τ; rfl
        · rw [smul_smul, inv_mul_cancel₀ (hψ_pos _).ne', one_smul],
      fun t ↦ by
        have h := (polarNullNormal_hasDerivAt (hψd (θh t)) (hψdd (θh t))
          (hψ_pos _).ne').scomp t (hθh_d t)
        rw [hkg_eq (θh t)] at h; convert h using 1
        · ext τ; rfl
        · rw [smul_smul]; congr 1; simp only [kh]; field_simp [(hψ_pos _).ne']⟩
  have hkh_d : ∀ t, HasDerivAt kh (lorentzInner3 v (Th t)) t := fun t ↦ by
    convert (hkg_d (θh t)).comp t (hθh_d t) using 1
    · ext τ; rfl
    · simp only [Th]; field_simp [(hψ_pos _).ne']
  have hkh_dd : ∀ t, HasDerivAt (deriv kh) ((3 / 2 : ℝ) * kh t ^ 2 - lam / 2) t := fun t ↦ by
    rw [show deriv kh = fun τ ↦ lorentzInner3 v (Th τ) from funext fun τ ↦ (hkh_d τ).deriv]
    convert (hvT_d (θh t)).comp t (hθh_d t) using 1
    · ext τ; rfl
    · simp only [kh]; field_simp [(hψ_pos _).ne']
  have hkh_cd_inf : ContDiff ℝ (⊤ : ℕ∞) kh :=
    (hψ_cd.mul ((contDiff_const.add (contDiff_const.mul contDiff_cos)).add
      (contDiff_const.mul contDiff_sin))).comp hθh_cd
  have hAxis : ∀ t, deriv kh t • rh t - kh t • Th t = lorentzCross3 v (rh t) := fun t ↦ by
    have hc := polarFrame_cross_relations (ψ := ψ) (θ := θh t) (hψ_pos _).ne'
    have hcr := lightConeFrame_cross_right (mem_rightLightCone_iff.mp (hLC.mem_rightLightCone t)).2
      (hLC.inner_T_self t) (hLC.inner_Y_self t) (hLC.inner_r_T t) (hLC.inner_T_Y t)
      (hLC.inner_r_Y t) hc.1 hc.2.2 v
    rw [hvr (θh t), ← (hkh_d t).deriv] at hcr; exact hcr.symm
  set f := jacobiSolitonCurvature x₁ x₂ x₃
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_jacobiSolitonCurvature cubicRoot_sum h12 h23
  have hf_ode : SatisfiesSolitonCurvatureODE f lam μ := by
    have h0 := satisfiesSolitonCurvatureODE_jacobiSolitonCurvature (x₁ := x₁) (x₂ := x₂) (x₃ := x₃)
      cubicRoot_sum h12 h23
    rwa [show -(x₁ * x₂ + x₂ * x₃ + x₃ * x₁) = lam by linarith [cubicRoot_sum_mul hroots],
      show x₁ * x₂ * x₃ = μ from cubicRoot_prod hroots] at h0
  rcases satisfiesSolitonCurvatureODE_iff.mp hf_ode with ⟨hf_cd2, hf_2, hf_1⟩
  obtain ⟨a, _, hfa⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ T₀ / 2)
    hf_cd.continuous.continuousOn (by
      dsimp only [f]; rw [jacobiSolitonCurvature_zero, jacobiSolitonCurvature_half_period h12 h23]
      exact hkg_Icc (θh 0))
  obtain ⟨t₀, ht0_val, ht0_der⟩ : ∃ t₀, f t₀ = kh 0 ∧ deriv f t₀ = deriv kh 0 := by
    have hdfa_sq : deriv f a ^ 2 = deriv kh 0 ^ 2 := by
      have h1 := hf_1 a; have h2 := hvT_sq (θh 0); rw [(hkh_d 0).deriv]
      change deriv f a ^ 2 = lorentzInner3 v (polarTangent ψ (θh 0)) ^ 2
      rw [h2]; change f a = kg (θh 0) at hfa; rw [← hfa]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdfa_sq with hpos | hneg
    · exact ⟨a, hfa, hpos⟩
    · refine ⟨-a, (jacobiSolitonCurvature_neg x₁ x₂ x₃ a).trans hfa, ?_⟩
      have hd : HasDerivAt f (-deriv f (-a)) a := by
        convert (hf_cd.differentiable (by simp) (-a)).hasDerivAt.comp a (hasDerivAt_neg a) using 1
        · ext τ; exact (jacobiSolitonCurvature_neg x₁ x₂ x₃ τ).symm
        · ring
      linarith [hd.unique (hf_cd.differentiable (by simp) a).hasDerivAt]
  have hkh_eq_f : ∀ t, kh t = f (t + t₀) := by
    set g : ℝ → ℝ := fun t ↦ f (t + t₀)
    have hg_d1 : ∀ t, deriv g t = deriv f (t + t₀) := fun t ↦ by
      have h : HasDerivAt g (deriv f (t + t₀)) t := by
        simpa [g, Function.comp_def, mul_one] using
          (hf_cd.differentiable (by simp) (t + t₀)).hasDerivAt.comp t
            ((hasDerivAt_id' t).add_const t₀)
      exact h.deriv
    exact solitonCurvatureODE_unique_of_bounded (hkh_cd_inf.of_le (by simp))
      (hf_cd2.comp (contDiff_id.add contDiff_const)) (fun t ↦ (hkh_dd t).deriv) (fun t ↦ by
        rw [show deriv g = fun τ ↦ deriv f (τ + t₀) from funext hg_d1]
        have hd : HasDerivAt (fun τ ↦ deriv f (τ + t₀)) (deriv (deriv f) (t + t₀)) t := by
          simpa [Function.comp_def, mul_one] using
            ((contDiff_infty_iff_deriv.mp hf_cd).2.differentiable (by simp)
              (t + t₀)).hasDerivAt.comp t ((hasDerivAt_id' t).add_const t₀)
        rw [hd.deriv]; linarith [hf_2 (t + t₀)])
      (fun t ↦ hkg_bd (θh t)) (fun t ↦ abs_le.mpr
        ⟨by linarith [(jacobiSolitonCurvature_mem_Icc (x₃ := x₃) h12 (t + t₀)).1, neg_abs_le x₁,
            le_max_left |x₁| |x₂|],
         by linarith [(jacobiSolitonCurvature_mem_Icc (x₃ := x₃) h12 (t + t₀)).2, le_abs_self x₂,
            le_max_right |x₁| |x₂|]⟩)
      (by simp only [zero_add]; exact ht0_val.symm)
      (by rw [hg_d1 0, zero_add]; exact ht0_der.symm)
  refine ⟨lam, T₀, t₀, s, θh, ψh, kh, rh, Th, Yh, hT₀, hroots, hc1_pos, e.symm_apply_apply,
    fun _ ↦ rfl, ⟨hψ_cd.comp hθh_cd, hθh_cd, fun t ↦ hψ_pos (θh t), fun _ ↦ rfl, hθh_d⟩,
    hLC, hkh_cd_inf.of_le (by simp), hkh_eq_f, fun t ↦ by
      rw [hkh_eq_f, hkh_eq_f, show t + T₀ + t₀ = t + t₀ + T₀ by ring]
      exact periodic_jacobiSolitonCurvature h12 h23 (t + t₀),
    fun ⟨a, ha⟩ ↦ by
      have h1 := ha (-t₀); have h2 := ha (T₀ / 2 - t₀)
      rw [hkh_eq_f, neg_add_cancel] at h1; rw [hkh_eq_f, sub_add_cancel] at h2
      dsimp only [f] at h1 h2
      rw [jacobiSolitonCurvature_zero] at h1; rw [jacobiSolitonCurvature_half_period h12 h23] at h2
      linarith, hAxis⟩

private lemma unbounded_and_sInf_zero_of_shifted_curvature
    {r₁ T₁ Y₁ r₂ T₂ Y₂ : ℝ → Fin 3 → ℝ} {ψ₁ θ₁ ψ₂ θ₂ kg₁ kg₂ : ℝ → ℝ} {t₀ : ℝ}
    (hLift₁ : HasPolarLift r₁ ψ₁ θ₁) (hLC₁ : HasLightConeFrenet r₁ T₁ Y₁ kg₁)
    (hLift₂ : HasPolarLift r₂ ψ₂ θ₂) (hLC₂ : HasLightConeFrenet r₂ T₂ Y₂ kg₂)
    (hkg₂_c : Continuous kg₂) (hshift : ∀ t, kg₂ t = kg₁ (t + t₀))
    (hunb : ¬ BddAbove (Set.range ψ₁)) (hinf : sInf (Set.range ψ₁) = 0) :
    ¬ BddAbove (Set.range ψ₂) ∧ sInf (Set.range ψ₂) = 0 := by
  have hsh : ∀ {f f' : ℝ → Fin 3 → ℝ}, (∀ s, HasDerivAt f (f' s) s) →
      ∀ t, HasDerivAt (fun τ ↦ f (τ + t₀)) (f' (t + t₀)) t := by
    intro f f' hf t; rw [hasDerivAt_pi]; intro i
    convert ((hasDerivAt_pi.mp (hf (t + t₀))) i).comp t ((hasDerivAt_id' t).add_const t₀) using 1
    · ext x; simp [add_comm]
    · ring
  have hLC₁' : HasLightConeFrenet (fun t ↦ r₁ (t + t₀)) (fun t ↦ T₁ (t + t₀))
      (fun t ↦ Y₁ (t + t₀)) kg₂ :=
    ⟨fun t ↦ hLC₁.mem_rightLightCone (t + t₀), fun t ↦ hLC₁.inner_T_self (t + t₀),
      fun t ↦ hLC₁.inner_Y_self (t + t₀), fun t ↦ hLC₁.inner_r_T (t + t₀),
      fun t ↦ hLC₁.inner_T_Y (t + t₀), fun t ↦ hLC₁.inner_r_Y (t + t₀), hsh hLC₁.hasDerivAt_r,
      fun t ↦ by rw [hshift t]; exact hsh hLC₁.hasDerivAt_T t,
      fun t ↦ by rw [hshift t]; exact hsh hLC₁.hasDerivAt_Y t⟩
  obtain ⟨A, ⟨hA, hAr, hAT, hAY⟩, _⟩ := existsUnique_lorentz_of_frames
    (hLC₁.mem_rightLightCone t₀) (hLC₁.inner_T_self t₀) (hLC₁.inner_Y_self t₀)
    (hLC₁.inner_r_T t₀) (hLC₁.inner_T_Y t₀) (hLC₁.inner_r_Y t₀) (hLift₁.frame_cross hLC₁ t₀).1
    (hLC₂.mem_rightLightCone 0) (hLC₂.inner_T_self 0) (hLC₂.inner_Y_self 0)
    (hLC₂.inner_r_T 0) (hLC₂.inner_T_Y 0) (hLC₂.inner_r_Y 0) (hLift₂.frame_cross hLC₂ 0).1
  have hr_eq : ∀ t, A.mulVec (r₁ (t + t₀)) = r₂ t := fun t ↦
    congrFun (hasLightConeFrenet_unique (s₀ := 0) (hA.hasLightConeFrenet hLC₁') hLC₂ hkg₂_c
      (by simpa [zero_add] using hAr) (by simpa [zero_add] using hAT)
      (by simpa [zero_add] using hAY)).1 t
  set g : ℝ → ℝ := fun φ ↦ (A.mulVec (lightConePolar 1 φ)) 0
  have hg_c : Continuous g := by
    simp only [g, Matrix.mulVec, dotProduct, Fin.sum_univ_three, lightConePolar_zero,
      lightConePolar_one, lightConePolar_two, one_mul]; fun_prop
  have hg_pos : ∀ φ, 0 < g φ := fun φ ↦
    (mem_rightLightCone_iff.mp
      (hA.preserves_cone _ (lightConePolar_mem_rightLightCone one_pos φ))).1
  obtain ⟨φm, _, hφm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by positivity : (0 : ℝ) ≤ 2 * π)) hg_c.continuousOn
  obtain ⟨φM, _, hφM⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by positivity : (0 : ℝ) ≤ 2 * π)) hg_c.continuousOn
  have hcmp : ∀ t, g φm * ψ₁ (t + t₀) ≤ ψ₂ t ∧ ψ₂ t ≤ g φM * ψ₁ (t + t₀) := fun t ↦ by
    have hmul : ψ₂ t = g (θ₁ (t + t₀)) * ψ₁ (t + t₀) := by
      have h0 := congrFun (hr_eq t) 0
      rw [hLift₁.eq_polar (t + t₀), hLift₂.eq_polar t, lightConePolar_zero,
        show lightConePolar (ψ₁ (t + t₀)) (θ₁ (t + t₀)) = ψ₁ (t + t₀) •
          lightConePolar 1 (θ₁ (t + t₀)) by
            ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp,
        Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at h0; linarith
    set k : ℤ := ⌊θ₁ (t + t₀) / (2 * π)⌋; have h2π : 0 < 2 * π := by positivity
    have hmem : θ₁ (t + t₀) - k * (2 * π) ∈ Icc 0 (2 * π) :=
      ⟨by nlinarith [(le_div_iff₀ h2π).mp (Int.floor_le (θ₁ (t + t₀) / (2 * π)))],
       by nlinarith [(div_lt_iff₀ h2π).mp (Int.lt_floor_add_one (θ₁ (t + t₀) / (2 * π)))]⟩
    have hg_eq : g (θ₁ (t + t₀)) = g (θ₁ (t + t₀) - k * (2 * π)) := by
      have hper : Function.Periodic g (2 * π) := fun φ ↦ by
        simp only [g, lightConePolar_def, cos_add_two_pi, sin_add_two_pi]
      have := hper.int_mul k (θ₁ (t + t₀) - k * (2 * π)); rwa [sub_add_cancel] at this
    rw [hmul, hg_eq]
    exact ⟨mul_le_mul_of_nonneg_right (hφm hmem) (hLift₁.ψ_pos _).le,
      mul_le_mul_of_nonneg_right (hφM hmem) (hLift₁.ψ_pos _).le⟩
  have hbdd₂ : BddBelow (Set.range ψ₂) := ⟨0, fun _ ⟨t, ht⟩ ↦ ht ▸ (hLift₂.ψ_pos t).le⟩
  refine ⟨fun ⟨B, hB⟩ ↦ hunb ⟨B / g φm, fun _ ⟨s, hs⟩ ↦ hs ▸ (le_div_iff₀ (hg_pos φm)).mpr (by
      have := (hcmp (s - t₀)).1; rw [sub_add_cancel] at this; linarith [hB ⟨s - t₀, rfl⟩])⟩,
    le_antisymm ?_ (le_csInf (Set.range_nonempty ψ₂) fun _ ⟨t, ht⟩ ↦ ht ▸ (hLift₂.ψ_pos t).le)⟩
  by_contra hpos; push Not at hpos
  have hle : sInf (Set.range ψ₂) / g φM ≤ sInf (Set.range ψ₁) :=
    le_csInf (Set.range_nonempty ψ₁) fun _ ⟨s, hs⟩ ↦ hs ▸ (div_le_iff₀ (hg_pos φM)).mpr (by
      have h1 := (hcmp (s - t₀)).2; rw [sub_add_cancel] at h1
      linarith [csInf_le hbdd₂ ⟨s - t₀, rfl⟩])
  rw [hinf] at hle; linarith [div_pos hpos (hg_pos φM)]

/-- Corollary 1.5 (light-like and space-like cases, `cfc250204.tex:409`): if
`(c₁, c₂, c₃) ≠ (0, 0, 0)` and `-c₁² + c₂² + c₃² ≥ 0`, every global positive `C²` solution `u`
of `u_{θθ} + (2 u⁵)⁻¹ (-c₁ + c₂ cos θ + c₃ sin θ) + u / 4 = 0` is unbounded above and satisfies
`sInf (Set.range u) = 0`. -/
theorem cor15_unbounded_and_inf_zero_of_nonneg_norm {c₁ c₂ c₃ : ℝ} {u : ℝ → ℝ}
    (hne : c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) (hnn : 0 ≤ -(c₁ ^ 2) + c₂ ^ 2 + c₃ ^ 2)
    (hu : SatisfiesTransformedUODE c₁ c₂ c₃ u) :
    ¬ BddAbove (Set.range u) ∧ sInf (Set.range u) = 0 := by
  obtain ⟨lam, _, t₀, s, θh, ψh, kh, rh, Th, Yh, _, hroots, _, hθh_left, hψh_eq, hLift, hLC,
    hkh_cd3, hkh_eq_f, _, _, _⟩ := transformedUODE_global_soliton_lift hne hnn hu
  set ψ : ℝ → ℝ := fun θ ↦ (u θ)⁻¹ ^ 2; set μ := c₁ ^ 2 - c₂ ^ 2 - c₃ ^ 2
  have hψh_unb_inf : ¬ BddAbove (Set.range ψh) ∧ sInf (Set.range ψh) = 0 := by
    rcases eq_or_lt_of_le hnn with hzero | hpos_norm
    · have hμ0 : μ = 0 := by simp only [μ]; linarith
      have hroots0 : HasThreeRealCubicRoots lam 0 := by rwa [← hμ0]
      have hlam : 0 < lam := (hasThreeRealCubicRoots_iff_disc.mp hroots0).1
      obtain ⟨h01, h02, h03⟩ := cubicRoot_of_mu_zero hroots0
      exact unbounded_and_sInf_zero_of_shifted_curvature (hasPolarLift_lightlikeCurve hlam)
        (isLightConeSolitonCurve_lightlikeCurve hlam).1.frenet hLift hLC hkh_cd3.continuous
        (fun t ↦ by rw [hkh_eq_f t, lightlikeCurvature_apply, hμ0, h01, h02, h03])
        (lightlikePsi_unbounded_and_sInf_zero hlam).1 (lightlikePsi_unbounded_and_sInf_zero hlam).2
    · have hμ : μ < 0 := by simp only [μ]; linarith
      obtain ⟨_, hLift_c, hLC_c, _⟩ := spacelikeSoliton_exists_global hμ hroots
      obtain ⟨hunb, _, hinf⟩ := spacelikeSolitonPsi_unbounded_and_inf_zero hμ hroots
      exact unbounded_and_sInf_zero_of_shifted_curvature hLift_c hLC_c hLift hLC hkh_cd3.continuous
        hkh_eq_f hunb hinf
  rw [show Set.range ψh = Set.range ψ from Set.ext fun _ ↦
    ⟨fun ⟨t, ht⟩ ↦ ⟨θh t, (hψh_eq t).symm.trans ht⟩,
     fun ⟨θ, hθ⟩ ↦ ⟨s θ, by rw [hψh_eq, hθh_left θ]; exact hθ⟩⟩] at hψh_unb_inf
  have hu_pos : ∀ θ, 0 < u θ := (satisfiesTransformedUODE_iff.mp hu).2.1
  refine ⟨fun ⟨B, hB⟩ ↦ ?_, le_antisymm ?_
      (le_csInf (Set.range_nonempty u) fun _ ⟨θ, hθ⟩ ↦ hθ ▸ (hu_pos θ).le)⟩
  · have hB_pos : 0 < B := (hu_pos 0).trans_le (hB ⟨0, rfl⟩)
    have hlb : B⁻¹ ^ 2 ≤ sInf (Set.range ψ) := le_csInf (Set.range_nonempty ψ) fun _ ⟨θ, hθ⟩ ↦
      hθ ▸ pow_le_pow_left₀ (inv_pos.mpr hB_pos).le (inv_anti₀ (hu_pos θ) (hB ⟨θ, rfl⟩)) 2
    rw [hψh_unb_inf.2] at hlb; nlinarith [pow_pos (inv_pos.mpr hB_pos) 2]
  · by_contra hgt; push Not at hgt
    have hu_bdd : BddBelow (Set.range u) := ⟨0, fun _ ⟨τ, hτ⟩ ↦ hτ ▸ (hu_pos τ).le⟩
    exact hψh_unb_inf.1 ⟨(sInf (Set.range u))⁻¹ ^ 2, fun _ ⟨θ, hθ⟩ ↦ hθ ▸
      pow_le_pow_left₀ (inv_pos.mpr (hu_pos θ)).le (inv_anti₀ hgt (csInf_le hu_bdd ⟨θ, rfl⟩)) 2⟩

/-- Repaired Corollary 1.5 fixed point (`cfc250204.tex:411-412`): when `(c₁, c₂, c₃) ≠ (0, 0, 0)`
and `-c₁² + c₂² + c₃² = 0`, any `θ₀` satisfying `c₁ cos θ₀ = c₂` and `c₁ sin θ₀ = c₃` yields
`u(θ₀ + 2π) = u(θ₀)`. -/
theorem cor15_fixed_point_repaired {c₁ c₂ c₃ θ₀ : ℝ} {u : ℝ → ℝ}
    (hne : c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) (hzero : -(c₁ ^ 2) + c₂ ^ 2 + c₃ ^ 2 = 0)
    (hu : SatisfiesTransformedUODE c₁ c₂ c₃ u)
    (hc2 : c₁ * cos θ₀ = c₂) (hc3 : c₁ * sin θ₀ = c₃) : u (θ₀ + 2 * π) = u θ₀ := by
  obtain ⟨_, T₀, _, s, θh, ψh, kh, rh, Th, Yh, hT₀, _, hc1_pos, hθh_left, hψh_eq, hLift, hLC,
    hkh_cd3, _, hper, hnc, hAxis⟩ := transformedUODE_global_soliton_lift hne hzero.ge hu
  have hc1 : 0 < c₁ := hc1_pos (by linarith)
  set R := timelikeRotMatrix (-θ₀); have hR := isProperOrthochronousLorentz_timelikeRotMatrix (-θ₀)
  have hLiftR : HasPolarLift (fun t ↦ R.mulVec (rh t)) ψh (fun t ↦ θh t - θ₀) :=
    ⟨hLift.contDiff_ψ, hLift.contDiff_θ.sub contDiff_const, hLift.ψ_pos, fun t ↦ by
      rw [hLift.eq_polar t, timelikeRotMatrix_mulVec]; ext i
      rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [lightConePolar_zero, lightConePolar_one, lightConePolar_two, cos_sub, sin_sub] <;>
        ring,
      fun t ↦ (hLift.hasDerivAt_θ t).sub_const θ₀⟩
  have hAxisR : ∀ t, deriv kh t • R.mulVec (rh t) - kh t • R.mulVec (Th t) =
      lorentzCross3 ((c₁⁻¹)⁻¹ • vec3 1 1 0) (R.mulVec (rh t)) := fun t ↦ by
    rw [show (c₁⁻¹)⁻¹ • vec3 1 1 0 = R.mulVec (vec3 c₁ c₂ c₃) by
      rw [timelikeRotMatrix_mulVec, inv_inv]; ext i; rcases fin3_cases i with rfl | rfl | rfl
      · simp
      · simp only [Pi.smul_apply, smul_eq_mul, vec3_one, vec3_two, cos_neg, sin_neg, ← hc2, ← hc3]
        linear_combination -(c₁ * sin_sq_add_cos_sq θ₀)
      · simp only [Pi.smul_apply, smul_eq_mul, vec3_one, vec3_two, cos_neg, sin_neg, ← hc2, ← hc3]
        ring]; exact hR.soliton_axis hAxis t
  obtain ⟨_, hprof⟩ := lightlike_soliton_mu_zero_and_profile (inv_pos.mpr hc1) hLiftR
    (hR.hasLightConeFrenet hLC) hkh_cd3 hAxisR
  obtain ⟨lam, sc, hlam, hkh_eq, _, hrot⟩ := lightlike_periodic_soliton_rotation (inv_pos.mpr hc1)
    hT₀ hLiftR (hR.hasLightConeFrenet hLC) hkh_cd3 hper hnc hAxisR
  set T₁ := solitonPeriod (-√lam) 0 (√lam); set t₀ := s θ₀
  have hT₁ : 0 < T₁ := solitonPeriod_pos (by linarith [sqrt_pos.mpr hlam]) (sqrt_pos.mpr hlam)
  have hθR0 : θh t₀ - θ₀ = 0 := by simp only [t₀, hθh_left θ₀, sub_self]
  have hψ_eq_T : ψh (t₀ + T₁) = ψh t₀ := by
    have h0 := congrFun (show R.mulVec (rh (t₀ + T₁)) = R.mulVec (rh t₀) by
      rw [hrot t₀, hLiftR.eq_polar t₀, hθR0, lightlikeRotMatrix_mulVec]
      ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [lightConePolar_zero, lightConePolar_one, lightConePolar_two] <;> ring) 0
    simpa only [hLiftR.eq_polar, lightConePolar_zero] using h0
  have hcos_iff : ∀ t, cos (θh t - θ₀) = 1 ↔ ∃ n : ℤ, t - sc = T₁ / 2 + n * T₁ := fun t ↦ by
    rw [← lightlikeCurvature_eq_zero_iff hlam, ← hkh_eq t]
    exact ⟨fun hc ↦ by have := hprof t; rw [hc] at this; nlinarith [inv_pos.mpr hc1],
      fun hk ↦ by have := hprof t; rw [hk, mul_zero] at this
                  linarith [(mul_eq_zero.mp this).resolve_right (hLift.ψ_pos t).ne']⟩
  obtain ⟨n₀, hn₀⟩ := (hcos_iff t₀).mp (by rw [hθR0, cos_zero])
  have hθR_mono : StrictMono (fun t ↦ θh t - θ₀) := strictMono_of_deriv_pos fun t ↦ by
    rw [(hLiftR.hasDerivAt_θ t).deriv]; exact inv_pos.mpr (hLift.ψ_pos t)
  obtain ⟨k, hk⟩ := cos_eq_one_exists_int
    ((hcos_iff (t₀ + T₁)).mpr ⟨n₀ + 1, by push_cast; linarith⟩)
  have hk_eq : k = 1 := le_antisymm (by
    by_contra hgt; push Not at hgt
    have h2π_lt : 2 * π < θh (t₀ + T₁) - θ₀ := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : (2 : ℤ) ≤ k)
      nlinarith [pi_pos]
    obtain ⟨t₁, ht₁, hθ1⟩ := intermediate_value_Icc (by linarith : t₀ ≤ t₀ + T₁)
      hLiftR.contDiff_θ.continuous.continuousOn (by rw [hθR0]; exact ⟨by positivity, h2π_lt.le⟩)
    dsimp only at hθ1; obtain ⟨m, hm⟩ := (hcos_iff t₁).mp (by rw [hθ1, cos_two_pi])
    have ht1_gt : t₀ < t₁ :=
      lt_of_le_of_ne ht₁.1 fun h0 ↦ by rw [← h0, hθR0] at hθ1; linarith [pi_pos]
    have ht1_lt : t₁ < t₀ + T₁ := lt_of_le_of_ne ht₁.2 fun h0 ↦ by rw [h0] at hθ1; linarith
    have h1 : n₀ < m := by exact_mod_cast (show (n₀ : ℝ) < m by nlinarith)
    have h2 : m < n₀ + 1 := by exact_mod_cast (show (m : ℝ) < n₀ + 1 by nlinarith)
    omega) (Int.add_one_le_iff.mpr (by
      have : (0 : ℝ) < θh (t₀ + T₁) - θ₀ := by rw [← hθR0]; exact hθR_mono (by linarith)
      exact_mod_cast (show (0 : ℝ) < k by nlinarith [pi_pos])))
  have hθh_T : θh (t₀ + T₁) = θ₀ + 2 * π := by rw [hk_eq] at hk; push_cast at hk; linarith
  have hu_pos : ∀ θ, 0 < u θ := (satisfiesTransformedUODE_iff.mp hu).2.1
  exact inv_injective ((sq_eq_sq₀ (inv_pos.mpr (hu_pos _)).le (inv_pos.mpr (hu_pos _)).le).mp (by
    have h1 := hψh_eq (t₀ + T₁); rw [hθh_T] at h1
    have h0 := hψh_eq t₀; rw [show θh t₀ = θ₀ from hθh_left θ₀] at h0
    exact h1.symm.trans (hψ_eq_T.trans h0)))

/-- Counterexample refuting the printed swapped fixed-point condition `c₁ sin θ₀ = c₂`,
`c₁ cos θ₀ = c₃` in Corollary 1.5 (`cfc250204.tex:412`): for `c₁ = 1/2, c₂ = 1/2, c₃ = 0` and
a scaled light-like soliton with parabolic shift `W₀ ≥ 3`, every `θ₀` satisfying
`c₁ sin θ₀ = c₂` and `c₁ cos θ₀ = c₃` has `u(θ₀ + 2π) ≠ u(θ₀)`. -/
theorem cor15_printed_fixed_point_counterexample :
    ∃ (c₁ c₂ c₃ : ℝ) (u : ℝ → ℝ),
      (c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) ∧ -(c₁ ^ 2) + c₂ ^ 2 + c₃ ^ 2 = 0 ∧
      SatisfiesTransformedUODE c₁ c₂ c₃ u ∧
      ∀ θ₀ : ℝ, c₁ * sin θ₀ = c₂ → c₁ * cos θ₀ = c₃ → u (θ₀ + 2 * π) ≠ u θ₀ := by
  set T₁ := solitonPeriod (-1) 0 1; set ω₁ := lightlikeIntegral 1 T₁
  have hω₁ : 0 < ω₁ := by simpa [T₁, ω₁, sqrt_one] using lightlikeIntegral_period_pos one_pos
  set a : ℝ := min 1 (ω₁ / 3); have ha_pos : 0 < a := lt_min one_pos (by linarith)
  set lam : ℝ := a ^ 4; have hlam : 0 < lam := pow_pos ha_pos 4
  have hsqrt_lam : √lam = a ^ 2 := by
    rw [show lam = (a ^ 2) ^ 2 by simp only [lam]; ring, sqrt_sq (sq_nonneg a)]
  have hsqrt_2lam : √(2 * √lam) = √2 * a := by
    rw [hsqrt_lam, sqrt_mul (by norm_num), sqrt_sq ha_pos.le]
  set T := solitonPeriod (-√lam) 0 (√lam); set W₀ := lightlikeIntegral lam T
  have hT_pos : 0 < T := solitonPeriod_pos (by linarith [sqrt_pos.mpr hlam]) (sqrt_pos.mpr hlam)
  have hW_ge : 3 ≤ W₀ := by
    have hhalf : √lam / (2 * √lam) = 1 / 2 := by field_simp [(sqrt_pos.mpr hlam).ne']
    have h2 : √lam + √lam = 2 * √lam := by ring
    have hT_scale : T = a⁻¹ * T₁ := by
      simp only [T, T₁, solitonPeriod_apply, sub_neg_eq_add, zero_add, h2, show (1 : ℝ) + 1 = 2 by
        norm_num, hsqrt_2lam, hhalf]; field_simp [ha_pos.ne', (sqrt_pos.mpr two_pos).ne']
    have hkg_scale : (fun t ↦ lightlikeCurvature lam t) =
        fun t ↦ a ^ 2 * lightlikeCurvature 1 (a * t) := funext fun t ↦ by
      simp only [lightlikeCurvature_apply, jacobiSolitonCurvature_apply, sub_neg_eq_add, zero_add,
        sqrt_one]
      rw [h2, show (1 : ℝ) + 1 = 2 by norm_num, hsqrt_2lam, hhalf, hsqrt_lam,
        show √2 * a / 2 * t = √2 / 2 * (a * t) by ring]; ring
    have hW_eq : W₀ = ω₁ / a ^ 3 := by
      simp only [W₀, lightlikeIntegral_apply, hT_scale, hkg_scale,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (f := lightlikeCurvature 1) ha_pos.ne',
        mul_zero, mul_inv_cancel_left₀ ha_pos.ne', smul_eq_mul]
      rw [show -(1 / (2 * lam)) * (a ^ 2 * (a⁻¹ * ∫ x in (0 : ℝ)..T₁, lightlikeCurvature 1 x)) =
          (-(1 / 2) * ∫ x in (0 : ℝ)..T₁, lightlikeCurvature 1 x) / a ^ 3 by
        simp only [lam]; field_simp [ha_pos.ne'],
        show -(1 / 2 : ℝ) * ∫ x in (0 : ℝ)..T₁, lightlikeCurvature 1 x = ω₁ by
          simp only [ω₁, lightlikeIntegral_apply]; ring]
    rw [hW_eq, le_div_iff₀ (pow_pos ha_pos 3)]
    nlinarith [min_le_left (1 : ℝ) (ω₁ / 3), min_le_right (1 : ℝ) (ω₁ / 3), sq_nonneg a]
  obtain ⟨u, hu, hu_val⟩ := satisfiesTransformedUODE_of_soliton_polar (c₁ := 1 / 2) (c₂ := 1 / 2)
    (c₃ := 0) (f := lightlikeCurvature lam) (contDiff_lightlikePsi hlam) (lightlikePsi_pos hlam)
    (hasDerivAt_lightlikeTheta hlam) (surjective_lightlikeTheta hlam)
    (satisfiesSolitonPsiODE_lightlikePsi hlam)
    (fun s ↦ by linarith [lightlikePsi_mul_one_sub_cos hlam s])
  refine ⟨1 / 2, 1 / 2, 0, u, Or.inl (by norm_num), by norm_num, hu, fun θ₀ hsin0 hcos0 heq ↦ ?_⟩
  have hs0 : sin θ₀ = 1 := by linarith
  have hc0 : cos θ₀ = 0 := by linarith
  obtain ⟨s₀, hs₀⟩ := surjective_lightlikeTheta hlam θ₀
  obtain ⟨s₁, hs₁⟩ := surjective_lightlikeTheta hlam (θ₀ + 2 * π)
  have hs0_lt_s1 : s₀ < s₁ := (strictMono_of_deriv_pos fun s ↦ by
    rw [(hasDerivAt_lightlikeTheta hlam s).deriv]
    exact inv_pos.mpr (lightlikePsi_pos hlam s)).lt_iff_lt.mp (by rw [hs₀, hs₁]; linarith [pi_pos])
  have hkg_eq : lightlikeCurvature lam s₁ = lightlikeCurvature lam s₀ := by
    have hψ_eq : lightlikePsi lam s₁ = lightlikePsi lam s₀ := by
      have h1 := hu_val s₁; rw [hs₁, heq, ← hs₀, hu_val s₀] at h1
      have h2 := congrArg (· ^ 2) (inv_injective h1)
      rw [sq_sqrt (lightlikePsi_pos hlam s₀).le, sq_sqrt (lightlikePsi_pos hlam s₁).le] at h2
      exact h2.symm
    have h1 := lightlikePsi_mul_one_sub_cos hlam s₁; rw [hs₁, cos_add_two_pi, hc0] at h1
    have h0 := lightlikePsi_mul_one_sub_cos hlam s₀; rw [hs₀, hc0] at h0; linarith
  set n₀ : ℤ := ⌊(s₀ + T / 2) / T⌋; set t₀ := s₀ - n₀ * T
  set n₁ : ℤ := ⌊(s₁ + T / 2) / T⌋; set t₁ := s₁ - n₁ * T
  have ht_Ioo : ∀ (s : ℝ) (n : ℤ), n = ⌊(s + T / 2) / T⌋ → cos (lightlikeTheta lam s) = 0 →
      s - n * T ∈ Ioo (-T / 2) (T / 2) := fun s n hn hcs ↦ by
    have hlo := (le_div_iff₀ hT_pos).mp (hn ▸ Int.floor_le ((s + T / 2) / T))
    have hhi := (div_lt_iff₀ hT_pos).mp (hn ▸ Int.lt_floor_add_one ((s + T / 2) / T))
    refine ⟨lt_of_le_of_ne (by linarith) fun h0 ↦ ?_, by linarith⟩
    have hp := lightlikePsi_mul_one_sub_cos hlam s
    rw [hcs, (lightlikeCurvature_eq_zero_iff hlam).mpr ⟨n - 1, by push_cast; linarith⟩,
      mul_zero, sub_zero, one_mul] at hp; exact (lightlikePsi_pos hlam s).ne' hp
  have ht₀_mem := ht_Ioo s₀ n₀ rfl (by rw [hs₀]; exact hc0)
  have ht₁_mem := ht_Ioo s₁ n₁ rfl (by rw [hs₁, cos_add_two_pi]; exact hc0)
  set q : (Fin 3 → ℝ) → ℝ := fun v ↦ v 2 / (v 0 - v 1)
  have hqt : ∀ (s : ℝ) (n : ℤ), s - n * T ∈ Ioo (-T / 2) (T / 2) →
      cos (lightlikeTheta lam s) = 0 → sin (lightlikeTheta lam s) = 1 →
      q (lightlikeCurve lam (s - n * T)) = 1 - n * W₀ := fun s n ht hcs hss ↦ by
    have hq1 : q (lightlikeCurve lam s) = 1 := by
      simp only [q, lightlikeCurve_eq_lightConePolar hlam s, lightConePolar_zero,
        lightConePolar_one, lightConePolar_two, hcs, hss, mul_zero, sub_zero, mul_one]
      exact div_self (lightlikePsi_pos hlam s).ne'
    have hne01 : lightlikeCurve lam (s - n * T) 0 - lightlikeCurve lam (s - n * T) 1 ≠ 0 := by
      intro h0; simp only [lightlikeCurve_apply, vec3_zero, vec3_one] at h0
      obtain ⟨k, hk⟩ := (lightlikeCurvature_eq_zero_iff hlam).mp (by linarith)
      have h1 : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by nlinarith [ht.1])
      have h2 : k < 0 := by exact_mod_cast (show (k : ℝ) < 0 by nlinarith [ht.2])
      omega
    have hci : lightlikeCurve lam ((s - n * T) + n * T) =
        (lightlikeRotMatrix (n * W₀)).mulVec (lightlikeCurve lam (s - n * T)) := by
      cases n with
      | ofNat k =>
        simpa only [Int.ofNat_eq_natCast, Int.cast_natCast, T, W₀] using
          lightlike_rot_iterate (lightlikeCurve_add_period hlam) k (s - k * T)
      | negSucc k =>
        have h := lightlike_rot_iterate (lightlikeCurve_add_period hlam) (k + 1)
          ((s - (Int.negSucc k : ℝ) * T) + (Int.negSucc k : ℝ) * T)
        rw [show (s - (Int.negSucc k : ℝ) * T) + (Int.negSucc k : ℝ) * T + ((k + 1 : ℕ) : ℝ) * T =
            s - (Int.negSucc k : ℝ) * T by simp [Int.cast_negSucc]; ring] at h
        have hinv := congrArg ((lightlikeRotMatrix (-(((k + 1 : ℕ) : ℝ) * W₀))).mulVec) h
        rw [lightlikeRotMatrix_mulVec_mulVec, neg_add_cancel, lightlikeRotMatrix_zero,
          Matrix.one_mulVec] at hinv
        rw [← hinv]; congr 2; simp [Int.cast_negSucc]; ring
    have hq_rot : q ((lightlikeRotMatrix (n * W₀)).mulVec (lightlikeCurve lam (s - n * T))) =
        q (lightlikeCurve lam (s - n * T)) + n * W₀ := by
      set v := lightlikeCurve lam (s - n * T); set W := (n : ℝ) * W₀
      simp only [q, lightlikeRotMatrix_mulVec, vec3_zero, vec3_one, vec3_two]
      rw [show (1 + W ^ 2 / 2) * v 0 - W ^ 2 / 2 * v 1 + W * v 2 -
          (W ^ 2 / 2 * v 0 + (1 - W ^ 2 / 2) * v 1 + W * v 2) = v 0 - v 1 by ring]
      field_simp [hne01]; ring
    rw [show s = (s - n * T) + n * T by ring, hci, hq_rot] at hq1; linarith
  have hqt0 : q (lightlikeCurve lam t₀) = 1 - n₀ * W₀ :=
    hqt s₀ n₀ ht₀_mem (by rw [hs₀]; exact hc0) (by rw [hs₀]; exact hs0)
  have hqt1 : q (lightlikeCurve lam t₁) = 1 - n₁ * W₀ :=
    hqt s₁ n₁ ht₁_mem (by rw [hs₁, cos_add_two_pi]; exact hc0)
      (by rw [hs₁, sin_add_two_pi]; exact hs0)
  obtain ⟨hkg_e, hdkg_o, hH_o⟩ := lightlike_parity hlam
  have habs_eq : |t₁| = |t₀| := by
    have hkg_abs : ∀ τ, lightlikeCurvature lam |τ| = lightlikeCurvature lam τ := fun τ ↦ by
      rcases le_or_gt 0 τ with h | h <;> [rw [abs_of_nonneg h]; (rw [abs_of_neg h]; exact hkg_e τ)]
    have hkgt : lightlikeCurvature lam |t₁| = lightlikeCurvature lam |t₀| := by
      rw [hkg_abs, hkg_abs]
      have h1 := (periodic_lightlikeCurvature hlam).int_mul n₁ t₁
      have h0 := (periodic_lightlikeCurvature hlam).int_mul n₀ t₀
      rw [show t₁ + n₁ * T = s₁ by simp only [t₁]; ring] at h1
      rw [show t₀ + n₀ * T = s₀ by simp only [t₀]; ring] at h0; linarith
    exact (strictMonoOn_jacobiSolitonCurvature (x₁ := -√lam) (x₂ := 0) (x₃ := √lam)
      (by linarith [sqrt_pos.mpr hlam]) (sqrt_pos.mpr hlam)).injOn
      ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [ht₁_mem.1], ht₁_mem.2.le⟩⟩
      ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [ht₀_mem.1], ht₀_mem.2.le⟩⟩
      (by simpa only [lightlikeCurvature_apply] using hkgt)
  rcases abs_eq_abs.mp habs_eq with hsame | hopp
  · rw [hsame] at hqt1; have hn_eq : (n₀ : ℝ) = n₁ := by nlinarith
    simp only [t₀, t₁] at hsame; rw [hn_eq] at hsame; linarith
  · have hq_odd : q (lightlikeCurve lam (-t₀)) = -q (lightlikeCurve lam t₀) := by
      simp only [q, lightlikeCurve_apply, vec3_zero, vec3_one, vec3_two, hkg_e, hH_o, hdkg_o]; ring
    rw [hopp, hq_odd] at hqt1
    have hsum : ((n₀ + n₁ : ℤ) : ℝ) * W₀ = 2 := by push_cast; linarith
    rcases le_or_gt (n₀ + n₁) 0 with hle | hpos
    · have : ((n₀ + n₁ : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hle
      exact absurd hsum (ne_of_lt (by nlinarith))
    · have : (1 : ℝ) ≤ ((n₀ + n₁ : ℤ) : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hpos
      exact absurd hsum (ne_of_gt (by nlinarith))

end Papers.arxiv_2502_06035
