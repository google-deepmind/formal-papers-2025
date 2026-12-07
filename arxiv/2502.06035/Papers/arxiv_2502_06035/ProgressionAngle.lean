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
public import Papers.arxiv_2502_06035.CubicElliptic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytic Theory of the Soliton Progression Angle

This module establishes the elliptic-integral representations, asymptotic limits, strict
monotonicity, exact range, and unique-preimage theorem for the progression angle
`Λ^Θ(λ, μ) = progressionAngle lam μ` of space-periodic third-order curvature-flow solitons on the
three-dimensional Minkowski light-cone under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_06035.progressionAngle_eq_legendrePic`: complete elliptic integral of the
  third kind formula `Λ^Θ = (4 √μ / (-x₁ √(x₃ - x₁))) Π(π/2, (x₂ - x₁)/(-x₁), √((x₂-x₁)/(x₃-x₁)))`.
* `Papers.arxiv_2502_06035.progressionAngle_eq_period_integral`: arc-length period integral
  representation `Λ^Θ = -√μ ∫_0^T (k_g(s))⁻¹ ds` along the Jacobi `sn²` soliton curvature.
* `Papers.arxiv_2502_06035.strictMonoOn_progressionAngle`,
  `Papers.arxiv_2502_06035.continuousOn_progressionAngle`: strict monotonicity and continuity of
  `λ ↦ Λ^Θ(λ, μ)` on `(3 (μ / 2)^{2/3}, ∞)` via an exact `v ↔ v⁻¹` symmetrized integral
  representation.
* `Papers.arxiv_2502_06035.tendsto_progressionAngle_threshold`,
  `Papers.arxiv_2502_06035.tendsto_progressionAngle_atTop`: boundary limits
  `Λ^Θ → 2 √(2 / 3) π` as `λ → 3 (μ / 2)^{2/3}⁺` and `Λ^Θ → 2 π` as `λ → +∞`.
* `Papers.arxiv_2502_06035.progressionAngle_mem_Ioo`,
  `Papers.arxiv_2502_06035.existsUnique_lam_of_progressionAngle_mem_Ioo`: exact range
  `(2 √(2 / 3) π, 2 π)` and unique solvability of `Λ^Θ(λ, μ) = α` for every
  `α ∈ (2 √(2 / 3) π, 2 π)`.

## Source correspondence

* `cfc250204.tex` (`arXiv:2502.06035v1`): Section 4.1 Theorem 4.5
  (`thm-ang`, equations (4.1)–(4.2)), the complete Legendre third-kind elliptic
  integral representation, Proposition 4.8 (`prop-lim`), and the monotonicity and range
  `2 √(2 / 3) π < Λ^Θ(λ) < 2 π`.
-/

public section

namespace Papers.arxiv_2502_06035

open Filter MeasureTheory Real Set TauCeti.Real
open scoped Interval Topology

/-! ### 1. Legendre `Π` and period-integral formulas for `progressionAngle` -/

/-- Complete elliptic integral of the third kind representation of the progression angle
`Λ^Θ(λ, μ) = (4 √μ / (-x₁ √(x₃ - x₁))) Π(π/2, (x₂ - x₁)/(-x₁), √((x₂ - x₁)/(x₃ - x₁)))`. -/
theorem progressionAngle_eq_legendrePic {lam μ : ℝ} (hμ : 0 < μ)
    (h : HasThreeRealCubicRoots lam μ) :
    progressionAngle lam μ =
      (4 * √μ) / (-cubicRoot1 lam μ * √(cubicRoot3 lam μ - cubicRoot1 lam μ)) *
        legendrePic
          (√((cubicRoot2 lam μ - cubicRoot1 lam μ) / (cubicRoot3 lam μ - cubicRoot1 lam μ)))
          ((cubicRoot2 lam μ - cubicRoot1 lam μ) / (-cubicRoot1 lam μ)) := by
  set x₁ := cubicRoot1 lam μ
  set x₂ := cubicRoot2 lam μ
  set x₃ := cubicRoot3 lam μ
  have h12 : x₁ < x₂ := cubicRoot1_lt_cubicRoot2 h
  have h23 : x₂ < x₃ := cubicRoot2_lt_cubicRoot3 h
  have h13 : x₁ < x₃ := cubicRoot1_lt_cubicRoot3 h
  have hx1_neg : x₁ < 0 := cubicRoot1_neg h
  have hx2_neg : x₂ < 0 := cubicRoot2_neg_of_mu_pos h hμ
  set k := √((x₂ - x₁) / (x₃ - x₁))
  set α2 := (x₂ - x₁) / (-x₁)
  have hk_sq : k ^ 2 = (x₂ - x₁) / (x₃ - x₁) :=
    sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hrt : 0 < √(x₃ - x₁) := sqrt_pos.mpr (by linarith)
  set g : ℝ → ℝ := fun θ ↦ x₁ + (x₂ - x₁) * sin θ ^ 2
  have hg_img : g '' Ioo 0 (π / 2) = Ioo x₁ x₂ := by
    ext x
    constructor
    · rintro ⟨θ, ⟨hθ0, hθpi⟩, rfl⟩
      have hs0 : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
      have hs1 : sin θ < 1 := by
        rw [← sin_pi_div_two]
        exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (le_refl _) hθpi
      have hsq0 : 0 < sin θ ^ 2 := sq_pos_of_pos hs0
      have hsq1 : sin θ ^ 2 < 1 := by nlinarith
      exact ⟨by simp only [g]; nlinarith, by simp only [g]; nlinarith⟩
    · rintro ⟨hx1, hx2⟩
      set t := √((x - x₁) / (x₂ - x₁))
      have ht_sq : t ^ 2 = (x - x₁) / (x₂ - x₁) :=
        sq_sqrt (div_nonneg (by linarith) (by linarith))
      have ht0 : 0 < t := sqrt_pos.mpr (div_pos (by linarith) (by linarith))
      have ht1 : t < 1 := by
        have : t ^ 2 < 1 := by rw [ht_sq, div_lt_one (by linarith)]; linarith
        nlinarith
      refine ⟨arcsin t, ⟨arcsin_pos.mpr ht0, arcsin_lt_pi_div_two.mpr ht1⟩, ?_⟩
      simp only [g, sin_arcsin (by linarith : -1 ≤ t) ht1.le]
      rw [ht_sq]; field_simp [show x₂ - x₁ ≠ 0 by linarith]; ring
  have hg_inj : InjOn g (Ioo 0 (π / 2)) := by
    intro a ha b hb hab
    have hsin : sin a ^ 2 = sin b ^ 2 := by simp only [g] at hab; nlinarith
    have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2, pi_pos])
    have hsb : 0 < sin b := sin_pos_of_pos_of_lt_pi hb.1 (by linarith [hb.2, pi_pos])
    have hseq : sin a = sin b := by nlinarith
    exact strictMonoOn_sin.injOn ⟨by linarith [ha.1, pi_pos], ha.2.le⟩
      ⟨by linarith [hb.1, pi_pos], hb.2.le⟩ hseq
  have hg_deriv : ∀ θ ∈ Ioo 0 (π / 2),
      HasDerivWithinAt g (2 * (x₂ - x₁) * sin θ * cos θ) (Ioo 0 (π / 2)) θ := fun θ _ ↦ by
    convert ((((hasDerivAt_sin θ).pow 2).const_mul (x₂ - x₁)).const_add x₁).hasDerivWithinAt
      using 1
    ring
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hg_deriv hg_inj
    (fun x ↦ 1 / (x * √(x ^ 3 - lam * x - μ)))
  rw [hg_img] at hcov
  have hcongr : ∫ θ in Ioo 0 (π / 2),
      |2 * (x₂ - x₁) * sin θ * cos θ| • (1 / (g θ * √(g θ ^ 3 - lam * g θ - μ))) =
      ∫ θ in Ioo 0 (π / 2),
        (2 / (x₁ * √(x₃ - x₁))) *
          ((1 - α2 * sin θ ^ 2)⁻¹ * (1 - k ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])
    have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    have hdx : 0 < x₂ - x₁ := by linarith
    have h31 : 0 < x₃ - x₁ := by linarith
    have habs : |2 * (x₂ - x₁) * sin θ * cos θ| = 2 * (x₂ - x₁) * sin θ * cos θ :=
      abs_of_pos (by positivity)
    have hpoly : g θ ^ 3 - lam * g θ - μ =
        ((x₂ - x₁) * sin θ * cos θ) ^ 2 * ((x₃ - x₁) * (1 - k ^ 2 * sin θ ^ 2)) := by
      rw [cubic_factor h (g θ)]
      have hcos2 : 1 - sin θ ^ 2 = cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
      simp only [g]; rw [hk_sq]; field_simp [h31.ne']
      linear_combination
        (x₂ - x₁) ^ 2 * sin θ ^ 2 * (x₃ - x₁ - (x₂ - x₁) * sin θ ^ 2) * hcos2
    have hrad : √(g θ ^ 3 - lam * g θ - μ) =
        (x₂ - x₁) * sin θ * cos θ * (√(x₃ - x₁) * √(1 - k ^ 2 * sin θ ^ 2)) := by
      rw [hpoly, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity), sqrt_mul h31.le]
    have h1k : 0 < 1 - k ^ 2 * sin θ ^ 2 := by
      nlinarith [solitonModulus_sq_lt_one h12 h23, sin_sq_le_one θ, sq_nonneg (sin θ),
        sq_nonneg k]
    have hg_eq : g θ = x₁ * (1 - α2 * sin θ ^ 2) := by
      simp only [g, α2]; field_simp [hx1_neg.ne]; ring
    have h1α : 0 < 1 - α2 * sin θ ^ 2 := by
      have hα_lt : α2 < 1 := by simp only [α2]; rw [div_lt_one (by linarith)]; linarith
      have hα_pos : 0 < α2 := div_pos hdx (by linarith)
      nlinarith [sin_sq_le_one θ]
    rw [smul_eq_mul, habs, hrad, hg_eq, legendreF_integrand_eq_inv_sqrt]
    have hsc : (x₂ - x₁) * sin θ * cos θ ≠ 0 := by positivity
    have hsq1k : √(1 - k ^ 2 * sin θ ^ 2) ≠ 0 := (sqrt_pos.mpr h1k).ne'
    field_simp [hsc, hrt.ne', hsq1k, hx1_neg.ne, h1α.ne']
  rw [progressionAngle_apply, intervalIntegral.integral_of_le h12.le,
    integral_Ioc_eq_integral_Ioo, hcov, hcongr, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 2),
    ← legendrePi_def, ← legendrePic_def]
  field_simp [hx1_neg.ne, hrt.ne']
  ring

/-- Period-integral representation `Λ^Θ = -√μ ∫_0^T (k_g(s))⁻¹ ds` of the progression angle
along the Jacobi `sn²` soliton curvature profile `k_g`. -/
theorem progressionAngle_eq_period_integral {lam μ : ℝ} (hμ : 0 < μ)
    (h : HasThreeRealCubicRoots lam μ) :
    progressionAngle lam μ =
      -√μ * ∫ s in (0 : ℝ)..solitonPeriod (cubicRoot1 lam μ) (cubicRoot2 lam μ)
        (cubicRoot3 lam μ),
        (jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
          (cubicRoot3 lam μ) s)⁻¹ := by
  set x₁ := cubicRoot1 lam μ
  set x₂ := cubicRoot2 lam μ
  set x₃ := cubicRoot3 lam μ
  set T := solitonPeriod x₁ x₂ x₃
  set kg := jacobiSolitonCurvature x₁ x₂ x₃
  have h12 : x₁ < x₂ := cubicRoot1_lt_cubicRoot2 h
  have h23 : x₂ < x₃ := cubicRoot2_lt_cubicRoot3 h
  have h13 : x₁ < x₃ := cubicRoot1_lt_cubicRoot3 h
  have hx1_neg : x₁ < 0 := cubicRoot1_neg h
  have hx2_neg : x₂ < 0 := cubicRoot2_neg_of_mu_pos h hμ
  set k := √((x₂ - x₁) / (x₃ - x₁))
  set α2 := (x₂ - x₁) / (-x₁)
  set ω := √(x₃ - x₁) / 2
  have hk_sq : k ^ 2 < 1 := solitonModulus_sq_lt_one h12 h23
  have hα_lt : α2 < 1 := by simp only [α2]; rw [div_lt_one (by linarith)]; linarith
  have hrt : 0 < √(x₃ - x₁) := sqrt_pos.mpr (by linarith)
  have hω : 0 < ω := by positivity
  have hkg_neg : ∀ s, kg s < 0 := fun s ↦
    lt_of_le_of_lt (jacobiSolitonCurvature_mem_Icc h12 s).2 hx2_neg
  have hkg_cont : Continuous (fun s ↦ (kg s)⁻¹) := by
    refine Continuous.inv₀ ?_ (fun s ↦ (hkg_neg s).ne)
    have : kg = fun s ↦ x₁ + (x₂ - x₁) * jacobiSn k (ω * s) ^ 2 := by
      ext s; exact jacobiSolitonCurvature_apply x₁ x₂ x₃ s
    rw [this]
    exact continuous_const.add (continuous_const.mul
      (((continuous_jacobiSn k).comp (continuous_const.mul continuous_id)).pow 2))
  have hhalf_eq : ∫ s in (T / 2)..T, (kg s)⁻¹ = ∫ s in (0 : ℝ)..(T / 2), (kg s)⁻¹ := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun s ↦ (kg s)⁻¹) T
      (a := (0 : ℝ)) (b := T / 2)
    rw [sub_zero, show T - T / 2 = T / 2 by ring] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    congr 1
    have hper : kg (-s + T) = kg (-s) := periodic_jacobiSolitonCurvature h12 h23 (-s)
    rw [show T - s = -s + T by ring, hper]
    exact jacobiSolitonCurvature_neg x₁ x₂ x₃ s
  have hsplit : ∫ s in (0 : ℝ)..T, (kg s)⁻¹ = 2 * ∫ s in (0 : ℝ)..(T / 2), (kg s)⁻¹ := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hkg_cont.intervalIntegrable (μ := volume) 0 (T / 2))
      (hkg_cont.intervalIntegrable (μ := volume) (T / 2) T)
    rw [← hadj, hhalf_eq]; ring
  set Φ : ℝ → ℝ := fun s ↦ jacobiAm k (ω * s)
  set Φ' : ℝ → ℝ := fun s ↦ ω * jacobiDn k (ω * s)
  set F : ℝ → ℝ := fun φ ↦ (1 - α2 * sin φ ^ 2)⁻¹ * (1 - k ^ 2 * sin φ ^ 2) ^ (-1 / 2 : ℝ)
  have hΦ_deriv : ∀ s ∈ uIcc (0 : ℝ) (T / 2), HasDerivAt Φ (Φ' s) s := fun s _ ↦ by
    have h1 := (hasDerivAt_jacobiAm hk_sq (ω * s)).comp s ((hasDerivAt_id s).const_mul ω)
    convert h1 using 1
    · ext t; rfl
    · dsimp only [Φ']; ring
  have hΦ'_cont : ContinuousOn Φ' (uIcc (0 : ℝ) (T / 2)) := by
    have : Continuous Φ' := by
      change Continuous fun s ↦ ω * jacobiDn k (ω * s)
      exact continuous_const.mul ((continuous_jacobiDn k).comp (continuous_const.mul continuous_id))
    exact this.continuousOn
  have hF_cont : Continuous F := continuous_legendrePi_integrand hk_sq hα_lt
  have hsub := intervalIntegral.integral_comp_mul_deriv hΦ_deriv hΦ'_cont hF_cont
  have hΦ0 : Φ 0 = 0 := by simp only [Φ, mul_zero, jacobiAm_zero]
  have hΦT : Φ (T / 2) = π / 2 := by
    have hωT : ω * (T / 2) = legendreK k := by
      simp only [ω, T, solitonPeriod_apply, k]
      field_simp [hrt.ne']; ring
    simp only [Φ, hωT, jacobiAm_legendreK hk_sq]
  rw [hΦ0, hΦT, ← legendrePi_def, ← legendrePic_def] at hsub
  dsimp only [Function.comp_apply] at hsub
  have hintegrand : ∫ s in (0 : ℝ)..(T / 2), (kg s)⁻¹ =
      (1 / (x₁ * ω)) * ∫ s in (0 : ℝ)..(T / 2), F (Φ s) * Φ' s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hsn : jacobiSn k (ω * s) = sin (Φ s) := jacobiSn_def k (ω * s)
    have hdn : jacobiDn k (ω * s) = √(1 - k ^ 2 * sin (Φ s) ^ 2) := by
      rw [jacobiDn_def, hsn]
    have hdn_pos : 0 < √(1 - k ^ 2 * sin (Φ s) ^ 2) := by
      rw [← hdn]; exact jacobiDn_pos hk_sq (ω * s)
    have hkg_eq : kg s = x₁ * (1 - α2 * sin (Φ s) ^ 2) := by
      simp only [kg, jacobiSolitonCurvature_apply, k, ω, hsn, α2]
      field_simp [hx1_neg.ne]; ring
    have h1α_ne : 1 - α2 * sin (Φ s) ^ 2 ≠ 0 := by
      intro h0
      have := hkg_neg s
      rw [hkg_eq, h0, mul_zero] at this
      exact lt_irrefl 0 this
    simp only [F, Φ', legendreF_integrand_eq_inv_sqrt, hdn]
    rw [hkg_eq]
    field_simp [hx1_neg.ne, hω.ne', h1α_ne, hdn_pos.ne']
    rw [div_self (by rw [mul_comm]; exact hdn_pos.ne')]
  rw [hsplit, hintegrand, hsub, progressionAngle_eq_legendrePic hμ h]
  simp only [ω, k, α2, x₁, x₂, x₃]
  field_simp [hx1_neg.ne, hrt.ne']
  ring

/-! ### 2. Symmetrized `v ↔ v⁻¹` integral kernel and its elementary properties -/

/-- Symmetrized squared integrand kernel for the `v ↔ v⁻¹` representation of `Λ^Θ`. -/
private noncomputable def symmKernelSq (c s : ℝ) : ℝ :=
  let u := 2 + (c - 2) * s
  let D := c ^ 2 + c * u + 1
  c * (u ^ 2 - 2 + c * u + 2 * √D) / ((u + 2) * D)

/-- Symmetrized integral representation `4 ∫_0^{π/2} √(symmKernelSq c (sin² φ)) dφ` of `Λ^Θ`. -/
private noncomputable def symmAngle (c : ℝ) : ℝ :=
  4 * ∫ φ in (0 : ℝ)..(π / 2), √(symmKernelSq c (sin φ ^ 2))

private lemma pos_add_of_sq_lt {a b : ℝ} (ha : 0 < a) (h : b ^ 2 < a ^ 2) : 0 < a + b := by
  nlinarith

private lemma sqrt_lt_one_of_lt {x : ℝ} (hx : x < 1) : √x < 1 :=
  (sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr (by linarith)

private lemma symmKernelSq_two (s : ℝ) : symmKernelSq 2 s = 2 / 3 := by
  simp only [symmKernelSq]
  have h9 : √(2 ^ 2 + 2 * (2 + (2 - 2) * s) + 1 : ℝ) = 3 := by
    rw [show (2 ^ 2 + 2 * (2 + (2 - 2) * s) + 1 : ℝ) = 3 ^ 2 by ring]
    exact sqrt_sq (by norm_num)
  rw [h9]; norm_num

private lemma symmKernelSq_pos {c s : ℝ} (hc : 2 ≤ c) (hs : 0 ≤ s) :
    0 < symmKernelSq c s := by
  simp only [symmKernelSq]
  have hu : 2 ≤ 2 + (c - 2) * s := by nlinarith
  have hD : 0 < c ^ 2 + c * (2 + (c - 2) * s) + 1 := by nlinarith
  have hnum : 0 < (2 + (c - 2) * s) ^ 2 - 2 + c * (2 + (c - 2) * s) +
      2 * √(c ^ 2 + c * (2 + (c - 2) * s) + 1) := by
    have := sqrt_nonneg (c ^ 2 + c * (2 + (c - 2) * s) + 1)
    nlinarith
  positivity

private lemma symmKernelSq_lt_one {c s : ℝ} (hc : 2 < c) (hs : 0 ≤ s) :
    symmKernelSq c s < 1 := by
  simp only [symmKernelSq]
  set u := 2 + (c - 2) * s
  set D := c ^ 2 + c * u + 1
  have hu : 2 ≤ u := by simp only [u]; nlinarith
  have hD : c ^ 2 < D := by simp only [D]; nlinarith
  have hD_pos : 0 < D := by nlinarith
  have hrt_gt : c < √D := by
    rw [← sqrt_sq (by linarith : 0 ≤ c)]
    exact sqrt_lt_sqrt (sq_nonneg c) hD
  rw [div_lt_one (by positivity)]
  have hdiff : (u + 2) * D - c * (u ^ 2 - 2 + c * u + 2 * √D) =
      2 * √D * (√D - c) + u + 2 * c := by
    have hsq : √D ^ 2 = D := sq_sqrt hD_pos.le
    calc (u + 2) * D - c * (u ^ 2 - 2 + c * u + 2 * √D)
        = 2 * D - 2 * c * √D + u + 2 * c := by simp only [D]; ring
      _ = 2 * √D * (√D - c) + u + 2 * c := by linear_combination 2 * hsq.symm
  have hpos : 0 < 2 * √D * (√D - c) + u + 2 * c := by
    have := sqrt_pos.mpr hD_pos
    nlinarith
  linarith

private lemma one_sub_three_div_le_symmKernelSq {c s : ℝ} (hc : 2 < c) (hs : 0 ≤ s) :
    1 - 3 / c ≤ symmKernelSq c s := by
  simp only [symmKernelSq]
  set u := 2 + (c - 2) * s
  set D := c ^ 2 + c * u + 1
  have hu : 2 ≤ u := by simp only [u]; nlinarith
  have hD_ge : c ^ 2 ≤ D := by simp only [D]; nlinarith
  have hD_pos : 0 < D := by nlinarith
  have hrt_ge : c ≤ √D := by
    rw [← sqrt_sq (by linarith : 0 ≤ c)]
    exact sqrt_le_sqrt hD_ge
  have hdiff : 1 - c * (u ^ 2 - 2 + c * u + 2 * √D) / ((u + 2) * D) =
      (2 * (D - c * √D) + u + 2 * c) / ((u + 2) * D) := by
    have hden : (u + 2) * D ≠ 0 := by positivity
    rw [one_sub_div hden]; congr 1; simp only [D]; ring
  suffices hle : (2 * (D - c * √D) + u + 2 * c) / ((u + 2) * D) ≤ 3 / c by linarith
  have hnum_le : 2 * (D - c * √D) + u + 2 * c ≤ 3 * c * (u + 2) := by
    have h1 : D - c * √D ≤ c * u + 1 := by simp only [D]; nlinarith
    nlinarith
  calc (2 * (D - c * √D) + u + 2 * c) / ((u + 2) * D)
      ≤ (3 * c * (u + 2)) / ((u + 2) * D) := by gcongr
    _ ≤ (3 * c * (u + 2)) / ((u + 2) * c ^ 2) := by gcongr
    _ = 3 / c := by field_simp [show (0 : ℝ) < c by linarith, show (0 : ℝ) < u + 2 by linarith]

private lemma continuousOn_symmKernelSq_left {s : ℝ} (hs : 0 ≤ s) :
    ContinuousOn (fun c ↦ symmKernelSq c s) (Ici 2) := by
  simp only [symmKernelSq]
  refine ContinuousOn.div ?_ ?_ fun c hc ↦ ?_
  · fun_prop
  · fun_prop
  · have hc2 : 2 ≤ c := hc
    have hu : 2 ≤ 2 + (c - 2) * s := by nlinarith
    have hD : 0 < c ^ 2 + c * (2 + (c - 2) * s) + 1 := by nlinarith
    positivity

private lemma continuous_sqrt_symmKernelSq_sin_sq {c : ℝ} (hc : 2 ≤ c) :
    Continuous fun φ ↦ √(symmKernelSq c (sin φ ^ 2)) := by
  refine Continuous.sqrt ?_
  simp only [symmKernelSq]
  refine Continuous.div ?_ ?_ fun φ ↦ ?_
  · fun_prop
  · fun_prop
  · have hs : 0 ≤ sin φ ^ 2 := sq_nonneg _
    have hu : 2 ≤ 2 + (c - 2) * sin φ ^ 2 := by nlinarith
    have hD : 0 < c ^ 2 + c * (2 + (c - 2) * sin φ ^ 2) + 1 := by nlinarith
    positivity

private lemma deriv_symmKernelSq_pos {c s : ℝ} (hc : 2 < c) (hs : 0 ≤ s) :
    0 < deriv (fun x ↦ symmKernelSq x s) c := by
  set d := c - 2
  have hd : 0 < d := by simp only [d]; linarith
  have hc_eq : c = 2 + d := by simp only [d]; ring
  set u := 2 + d * s
  set D := c ^ 2 + c * u + 1
  set D' := 2 * c + u + c * s
  have hu_pos : 0 < u + 2 := by simp only [u]; nlinarith
  have hD_pos : 0 < D := by simp only [D, u]; nlinarith
  have hrt_pos : 0 < √D := sqrt_pos.mpr hD_pos
  have hu_deriv : HasDerivAt (fun x ↦ 2 + (x - 2) * s) s c := by
    have h1 : HasDerivAt (fun x ↦ (x - 2) * s) (1 * s) c :=
      ((hasDerivAt_id c).sub_const 2).mul_const s
    simpa only [one_mul] using h1.const_add 2
  have hD_deriv : HasDerivAt (fun x ↦ x ^ 2 + x * (2 + (x - 2) * s) + 1) D' c := by
    have h1 := ((hasDerivAt_pow 2 c).add ((hasDerivAt_id c).mul hu_deriv)).add_const 1
    convert h1 using 1
    · ext x; rfl
    · simp only [D', u, d, id_eq]; norm_num; ring
  have hrt_deriv : HasDerivAt (fun x ↦ √(x ^ 2 + x * (2 + (x - 2) * s) + 1))
      (D' / (2 * √D)) c := hD_deriv.sqrt hD_pos.ne'
  set N := c * (u ^ 2 - 2 + c * u + 2 * √D)
  set N' := (u ^ 2 - 2 + c * u + 2 * √D) + c * (2 * u * s + u + c * s + D' / √D)
  have hN_deriv : HasDerivAt
      (fun x ↦ x * ((2 + (x - 2) * s) ^ 2 - 2 + x * (2 + (x - 2) * s) +
        2 * √(x ^ 2 + x * (2 + (x - 2) * s) + 1))) N' c := by
    have hinner : HasDerivAt
        (fun x ↦ (2 + (x - 2) * s) ^ 2 - 2 + x * (2 + (x - 2) * s) +
          2 * √(x ^ 2 + x * (2 + (x - 2) * s) + 1))
        (2 * u * s + u + c * s + D' / √D) c := by
      have h1 := (((hu_deriv.pow 2).sub_const 2).add ((hasDerivAt_id c).mul hu_deriv)).add
        (hrt_deriv.const_mul 2)
      convert h1 using 1
      · ext x; rfl
      · simp only [u, d, id_eq]; norm_num; field_simp [hrt_pos.ne']; ring
    have h2 := (hasDerivAt_id c).mul hinner
    convert h2 using 1
    · ext x; rfl
    · simp only [N', u, d, D, id_eq]; ring
  set M := (u + 2) * D
  set M' := s * D + (u + 2) * D'
  have hM_deriv : HasDerivAt
      (fun x ↦ ((2 + (x - 2) * s) + 2) * (x ^ 2 + x * (2 + (x - 2) * s) + 1)) M' c := by
    convert (hu_deriv.add_const 2).mul hD_deriv using 1
  have hM_ne : M ≠ 0 := by positivity
  have hf_deriv : HasDerivAt (fun x ↦ symmKernelSq x s) ((N' * M - N * M') / M ^ 2) c := by
    convert hN_deriv.div hM_deriv hM_ne using 1
    ext x; rfl
  rw [hf_deriv.deriv]
  set P := 2 * (d ^ 4 * s ^ 3 + 2 * d ^ 4 * s ^ 2 + d ^ 4 * s + 5 * d ^ 3 * s ^ 3 +
    19 * d ^ 3 * s ^ 2 + 14 * d ^ 3 * s + 5 * d ^ 2 * s ^ 3 + 58 * d ^ 2 * s ^ 2 +
    75 * d ^ 2 * s + 4 * d ^ 2 + 48 * d * s ^ 2 + 168 * d * s + 24 * d + 114 * s + 36)
  set Q := -2 * D * (d ^ 3 * s ^ 2 + d ^ 3 * s + 5 * d ^ 2 * s ^ 2 + 7 * d ^ 2 * s +
    6 * d * s ^ 2 + 22 * d * s - 4 * d + 26 * s - 12)
  have hnum_eq : √D * (N' * M - N * M') = P * √D + Q := by
    have hsq : √D * √D = D := mul_self_sqrt hD_pos.le
    have hA : ((u ^ 2 - 2 + c * u) + c * (2 * u * s + u + c * s)) * M -
        c * (u ^ 2 - 2 + c * u) * M' = P := by
      simp only [P, M, M', D', D, u, hc_eq]; ring
    have hB : (2 * D + c * D') * M - 2 * c * D * M' = Q := by
      simp only [Q, M, M', D', D, u, hc_eq]; ring
    have hsplit : √D * (N' * M - N * M') =
        (((u ^ 2 - 2 + c * u) + c * (2 * u * s + u + c * s)) * M -
          c * (u ^ 2 - 2 + c * u) * M') * √D +
        ((2 * D + c * D') * M - 2 * c * D * M') := by
      simp only [N', N]
      field_simp [hrt_pos.ne']
      linear_combination (2 * M - 2 * c * M') * hsq
    rw [hsplit, hA, hB]
  have hP_pos : 0 < P := by simp only [P]; positivity
  have hPQ_pos : 0 < P * √D + Q := by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · have hQ_pos : 0 < Q := by simp only [Q]; nlinarith
      exact add_pos (mul_pos hP_pos hrt_pos) hQ_pos
    · have hR : P ^ 2 * D - Q ^ 2 =
          4 * s * (d * s + 4) ^ 2 * (d * s + d + 4) * D *
            (d ^ 5 * s ^ 2 + 2 * d ^ 5 * s + d ^ 5 + 10 * d ^ 4 * s ^ 2 + 24 * d ^ 4 * s +
              14 * d ^ 4 + 35 * d ^ 3 * s ^ 2 + 114 * d ^ 3 * s + 83 * d ^ 3 +
              50 * d ^ 2 * s ^ 2 + 262 * d ^ 2 * s + 252 * d ^ 2 + 25 * d * s ^ 2 +
              279 * d * s + 378 * d + 108 * s + 216) := by
        simp only [P, Q, D, u, hc_eq]; ring
      have hR_pos : 0 < P ^ 2 * D - Q ^ 2 := by rw [hR]; positivity
      have hPsq : (P * √D) ^ 2 = P ^ 2 * D := by rw [mul_pow, sq_sqrt hD_pos.le]
      have hsq_gt : Q ^ 2 < (P * √D) ^ 2 := by linarith
      exact pos_add_of_sq_lt (mul_pos hP_pos hrt_pos) hsq_gt
  have hnm_pos : 0 < N' * M - N * M' :=
    pos_of_mul_pos_right (hnum_eq.symm ▸ hPQ_pos) hrt_pos.le
  exact div_pos hnm_pos (sq_pos_of_pos (by positivity))

private lemma strictMonoOn_symmKernelSq {s : ℝ} (hs : 0 ≤ s) :
    StrictMonoOn (fun c ↦ symmKernelSq c s) (Ici 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 2) (continuousOn_symmKernelSq_left hs) fun c hc ↦ ?_
  rw [interior_Ici] at hc
  exact deriv_symmKernelSq_pos hc hs

private lemma symmAngle_two : symmAngle 2 = 2 * √(2 / 3) * π := by
  simp only [symmAngle, symmKernelSq_two, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

private lemma strictMonoOn_symmAngle : StrictMonoOn symmAngle (Ici 2) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  simp only [symmAngle]
  gcongr
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by positivity : (0 : ℝ) < π / 2)
    (continuous_sqrt_symmKernelSq_sin_sq hc₁).continuousOn
    (continuous_sqrt_symmKernelSq_sin_sq hc₂).continuousOn
    (fun φ _ ↦ sqrt_le_sqrt (strictMonoOn_symmKernelSq (sq_nonneg _) hc₁ hc₂ hlt).le)
    ⟨0, ⟨le_refl 0, by positivity⟩, ?_⟩
  exact sqrt_lt_sqrt (symmKernelSq_pos hc₁ (sq_nonneg _)).le
    (strictMonoOn_symmKernelSq (sq_nonneg _) hc₁ hc₂ hlt)

private lemma symmAngle_lt_two_pi {c : ℝ} (hc : 2 < c) : symmAngle c < 2 * π := by
  simp only [symmAngle]
  have hlt : ∫ φ in (0 : ℝ)..(π / 2), √(symmKernelSq c (sin φ ^ 2)) <
      ∫ _ in (0 : ℝ)..(π / 2), (1 : ℝ) := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by positivity : (0 : ℝ) < π / 2)
      (continuous_sqrt_symmKernelSq_sin_sq hc.le).continuousOn
      continuousOn_const
      (fun φ _ ↦ (sqrt_lt_one_of_lt (symmKernelSq_lt_one hc (sq_nonneg _))).le)
      ⟨0, ⟨le_refl 0, by positivity⟩,
        sqrt_lt_one_of_lt (symmKernelSq_lt_one hc (sq_nonneg _))⟩
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hlt
  linarith

private lemma continuousOn_symmAngle : ContinuousOn symmAngle (Ici 2) := by
  have heq : symmAngle = fun c ↦
      4 * ∫ φ in Ioc (0 : ℝ) (π / 2), √(symmKernelSq c (sin φ ^ 2)) := by
    ext c
    simp only [symmAngle, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 2)]
  rw [heq]
  refine continuousOn_const.mul ?_
  refine MeasureTheory.continuousOn_of_dominated
    (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ ?_ ?_
  · intro c hc
    exact (continuous_sqrt_symmKernelSq_sin_sq hc).aestronglyMeasurable
  · intro c hc
    refine Eventually.of_forall fun φ ↦ ?_
    rw [Real.norm_of_nonneg (sqrt_nonneg _)]
    rcases eq_or_lt_of_le (hc : 2 ≤ c) with rfl | hc_gt
    · rw [symmKernelSq_two]
      exact (sqrt_lt_one_of_lt (by norm_num)).le
    · exact (sqrt_lt_one_of_lt (symmKernelSq_lt_one hc_gt (sq_nonneg _))).le
  · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  · refine Eventually.of_forall fun φ ↦ ?_
    exact (continuousOn_symmKernelSq_left (sq_nonneg _)).sqrt

private lemma tendsto_symmAngle_nhdsGT_two :
    Tendsto symmAngle (𝓝[>] 2) (𝓝 (2 * √(2 / 3) * π)) := by
  rw [← symmAngle_two]
  exact (continuousOn_symmAngle 2 (le_refl 2)).mono_left (nhdsWithin_mono 2 Ioi_subset_Ici_self)

private lemma tendsto_symmAngle_atTop : Tendsto symmAngle atTop (𝓝 (2 * π)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds ?_ ?_
    (g := fun c ↦ 2 * π * √(1 - 3 / c)) (h := fun _ ↦ 2 * π)
  · have h3 : Tendsto (fun c : ℝ ↦ 1 - 3 / c) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    have h4 : Tendsto (fun c : ℝ ↦ √(1 - 3 / c)) atTop (𝓝 (√(1 - 0))) :=
      (continuous_sqrt.continuousAt.tendsto).comp h3
    simpa only [sub_zero, sqrt_one, mul_one] using (tendsto_const_nhds (x := 2 * π)).mul h4
  · filter_upwards [eventually_gt_atTop (3 : ℝ)] with c hc
    have hc2 : 2 < c := by linarith
    simp only [symmAngle]
    have hle : ∫ _ in (0 : ℝ)..(π / 2), √(1 - 3 / c) ≤
        ∫ φ in (0 : ℝ)..(π / 2), √(symmKernelSq c (sin φ ^ 2)) := by
      refine intervalIntegral.integral_mono_on (by positivity)
        continuousOn_const.intervalIntegrable
        ((continuous_sqrt_symmKernelSq_sin_sq hc2.le).intervalIntegrable 0 (π / 2)) fun φ _ ↦ ?_
      exact sqrt_le_sqrt (one_sub_three_div_le_symmKernelSq hc2 (sq_nonneg _))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    linarith
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with c hc
    exact (symmAngle_lt_two_pi hc).le

/-! ### 3. Exact `v ↔ v⁻¹` symmetrization identity `Λ^Θ(λ, μ) = symmAngle (√r + (√r)⁻¹)` -/

private noncomputable def symmU (c φ : ℝ) : ℝ :=
  2 + (c - 2) * sin φ ^ 2

private noncomputable def symmW (c φ : ℝ) : ℝ :=
  √(c - 2) * sin φ * √(symmU c φ + 2)

private noncomputable def symmVPlus (c φ : ℝ) : ℝ :=
  (symmU c φ + symmW c φ) / 2

private noncomputable def symmVMinus (c φ : ℝ) : ℝ :=
  (symmU c φ - symmW c φ) / 2

private lemma symmU_ge_two {c : ℝ} (hc : 2 < c) (φ : ℝ) : 2 ≤ symmU c φ := by
  simp only [symmU]; nlinarith [sq_nonneg (sin φ)]

private lemma symmW_sq {c : ℝ} (hc : 2 < c) (φ : ℝ) :
    symmW c φ ^ 2 = symmU c φ ^ 2 - 4 := by
  simp only [symmW]
  rw [mul_pow, mul_pow, sq_sqrt (by linarith), sq_sqrt (by linarith [symmU_ge_two hc φ])]
  simp only [symmU]; ring

private lemma symmVPlus_mul_symmVMinus {c : ℝ} (hc : 2 < c) (φ : ℝ) :
    symmVPlus c φ * symmVMinus c φ = 1 := by
  simp only [symmVPlus, symmVMinus]; linear_combination -symmW_sq hc φ / 4

private lemma symmVPlus_add_symmVMinus (c φ : ℝ) :
    symmVPlus c φ + symmVMinus c φ = symmU c φ := by
  simp only [symmVPlus, symmVMinus]; ring

private lemma symmVPlus_pos {c φ : ℝ} (hc : 2 < c) (hφ : φ ∈ Icc (0 : ℝ) (π / 2)) :
    0 < symmVPlus c φ := by
  have hs : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, pi_pos])
  have hw : 0 ≤ symmW c φ := by simp only [symmW]; positivity
  simp only [symmVPlus]; linarith [symmU_ge_two hc φ]

private lemma symmVMinus_pos {c φ : ℝ} (hc : 2 < c) (hφ : φ ∈ Icc (0 : ℝ) (π / 2)) :
    0 < symmVMinus c φ := by
  have hP := symmVPlus_pos hc hφ
  have hmul := symmVPlus_mul_symmVMinus hc φ
  nlinarith

private lemma hasDerivAt_symmU (c φ : ℝ) :
    HasDerivAt (symmU c) (2 * (c - 2) * sin φ * cos φ) φ := by
  convert ((((hasDerivAt_sin φ).pow 2).const_mul (c - 2)).const_add 2) using 1
  · ext x; rfl
  · norm_num; ring

private lemma hasDerivAt_symmW {c : ℝ} (hc : 2 < c) (φ : ℝ) :
    HasDerivAt (symmW c) (2 * √(c - 2) * symmU c φ * cos φ / √(symmU c φ + 2)) φ := by
  have hu2 : 0 < symmU c φ + 2 := by linarith [symmU_ge_two hc φ]
  have h1 := ((hasDerivAt_sin φ).const_mul (√(c - 2))).mul
    (((hasDerivAt_symmU c φ).add_const 2).sqrt hu2.ne')
  convert h1 using 1
  · ext x; rfl
  · have hrt : √(symmU c φ + 2) ≠ 0 := (sqrt_pos.mpr hu2).ne'
    have hsq : √(symmU c φ + 2) ^ 2 = symmU c φ + 2 := sq_sqrt hu2.le
    field_simp [hrt]
    have hsu : (c - 2) * sin φ ^ 2 = symmU c φ - 2 := by simp only [symmU]; ring
    linear_combination -cos φ * hsq - cos φ * hsu

private lemma hasDerivAt_symmVPlus {c : ℝ} (hc : 2 < c) (φ : ℝ) :
    HasDerivAt (symmVPlus c)
      (2 * √(c - 2) * cos φ * symmVPlus c φ / √(symmU c φ + 2)) φ := by
  have hu2 : 0 < symmU c φ + 2 := by linarith [symmU_ge_two hc φ]
  convert ((hasDerivAt_symmU c φ).add (hasDerivAt_symmW hc φ)).div_const 2 using 1
  · ext x; rfl
  · have hrt : √(symmU c φ + 2) ≠ 0 := (sqrt_pos.mpr hu2).ne'
    have hsqc : √(c - 2) ^ 2 = c - 2 := sq_sqrt (by linarith)
    simp only [symmVPlus, symmW]
    field_simp [hrt]
    linear_combination sin φ * cos φ * √(symmU c φ + 2) * hsqc

private lemma hasDerivAt_symmVMinus {c : ℝ} (hc : 2 < c) (φ : ℝ) :
    HasDerivAt (symmVMinus c)
      (-2 * √(c - 2) * cos φ * symmVMinus c φ / √(symmU c φ + 2)) φ := by
  have hu2 : 0 < symmU c φ + 2 := by linarith [symmU_ge_two hc φ]
  convert ((hasDerivAt_symmU c φ).sub (hasDerivAt_symmW hc φ)).div_const 2 using 1
  · ext x; rfl
  · have hrt : √(symmU c φ + 2) ≠ 0 := (sqrt_pos.mpr hu2).ne'
    have hsqc : √(c - 2) ^ 2 = c - 2 := sq_sqrt (by linarith)
    simp only [symmVMinus, symmW]
    field_simp [hrt]
    linear_combination sin φ * cos φ * √(symmU c φ + 2) * hsqc

private lemma symmKernelSq_combine {c φ : ℝ} (hc : 2 < c) (hφ : φ ∈ Icc (0 : ℝ) (π / 2)) :
    √c / (√(symmU c φ + 2) * √(symmVPlus c φ ^ 2 + c * symmVPlus c φ)) +
      √c / (√(symmU c φ + 2) * √(symmVMinus c φ ^ 2 + c * symmVMinus c φ)) =
      √(symmKernelSq c (sin φ ^ 2)) := by
  have hvP : 0 < symmVPlus c φ := symmVPlus_pos hc hφ
  have hvM : 0 < symmVMinus c φ := symmVMinus_pos hc hφ
  have hu2 : 0 < symmU c φ + 2 := by linarith [symmU_ge_two hc φ]
  set A := √(symmVPlus c φ ^ 2 + c * symmVPlus c φ)
  set B := √(symmVMinus c φ ^ 2 + c * symmVMinus c φ)
  set D := c ^ 2 + c * symmU c φ + 1
  have hA : 0 < A := sqrt_pos.mpr (by positivity)
  have hB : 0 < B := sqrt_pos.mpr (by positivity)
  have hD : 0 < D := by simp only [D]; nlinarith [symmU_ge_two hc φ]
  have hmul := symmVPlus_mul_symmVMinus hc φ
  have hadd := symmVPlus_add_symmVMinus c φ
  have hAB : A * B = √D := by
    rw [← sqrt_mul (by positivity)]
    congr 1; simp only [D]
    linear_combination (symmVPlus c φ * symmVMinus c φ +
      c * (symmVPlus c φ + symmVMinus c φ) + c ^ 2 + 1) * hmul + c * hadd
  have hAaddB : A + B = √(symmU c φ ^ 2 - 2 + c * symmU c φ + 2 * √D) := by
    have hsq : (A + B) ^ 2 = symmU c φ ^ 2 - 2 + c * symmU c φ + 2 * √D := by
      have hA2 : A ^ 2 = symmVPlus c φ ^ 2 + c * symmVPlus c φ := sq_sqrt (by positivity)
      have hB2 : B ^ 2 = symmVMinus c φ ^ 2 + c * symmVMinus c φ := sq_sqrt (by positivity)
      calc (A + B) ^ 2 = A ^ 2 + B ^ 2 + 2 * (A * B) := by ring
        _ = symmVPlus c φ ^ 2 + symmVMinus c φ ^ 2 +
            c * (symmVPlus c φ + symmVMinus c φ) + 2 * √D := by rw [hA2, hB2, hAB]; ring
        _ = symmU c φ ^ 2 - 2 + c * symmU c φ + 2 * √D := by
            linear_combination (symmVPlus c φ + symmVMinus c φ + symmU c φ) * hadd -
              2 * hmul + c * hadd
    rw [← hsq, sqrt_sq (by positivity)]
  have hsymm : √(symmKernelSq c (sin φ ^ 2)) =
      √c * (A + B) / (√(symmU c φ + 2) * (A * B)) := by
    simp only [symmKernelSq]
    change √(c * (symmU c φ ^ 2 - 2 + c * symmU c φ + 2 * √D) / ((symmU c φ + 2) * D)) = _
    have hnum_nn : 0 ≤ c * (symmU c φ ^ 2 - 2 + c * symmU c φ + 2 * √D) := by
      nlinarith [symmU_ge_two hc φ, sqrt_nonneg D]
    rw [sqrt_div hnum_nn, sqrt_mul (by linarith), sqrt_mul hu2.le, hAB, hAaddB]
  rw [hsymm]
  have hu_rt : √(symmU c φ + 2) ≠ 0 := (sqrt_pos.mpr hu2).ne'
  field_simp [hu_rt, hA.ne', hB.ne']
  ring

private lemma progressionAngle_eq_symmAngle {lam μ : ℝ} (hμ : 0 < μ)
    (h : HasThreeRealCubicRoots lam μ) :
    progressionAngle lam μ =
      symmAngle (√(cubicRoot2 lam μ / cubicRoot1 lam μ) +
        (√(cubicRoot2 lam μ / cubicRoot1 lam μ))⁻¹) := by
  set x₁ := cubicRoot1 lam μ
  set x₂ := cubicRoot2 lam μ
  set x₃ := cubicRoot3 lam μ
  have hx1_neg : x₁ < 0 := cubicRoot1_neg h
  have hx1_pos : 0 < -x₁ := by linarith
  have hsum : x₁ + x₂ + x₃ = 0 := cubicRoot_sum
  have hprod : x₁ * x₂ * x₃ = μ := cubicRoot_prod h
  set r := x₂ / x₁
  have hr : r ∈ Ioo 0 1 := cubicRoot2_div_cubicRoot1_mem_Ioo hμ h
  set p := √r
  have hp_pos : 0 < p := sqrt_pos.mpr hr.1
  have hp_lt : p < 1 := sqrt_lt_one_of_lt hr.2
  have hp_sq : p ^ 2 = r := sq_sqrt hr.1.le
  set c := p + p⁻¹
  have hc2 : 2 < c := by
    have : 0 < (1 - p) ^ 2 := sq_pos_of_pos (by linarith)
    have hmul : 2 * p < p ^ 2 + 1 := by nlinarith
    have hc_eq : c = (p ^ 2 + 1) / p := by simp only [c]; field_simp [hp_pos.ne']
    rw [hc_eq, lt_div_iff₀ hp_pos]; linarith
  have hc_mul_p : c * p = p ^ 2 + 1 := by simp only [c]; field_simp [hp_pos.ne']
  have hx2_eq : x₂ = p ^ 2 * x₁ := by
    rw [hp_sq]; simp only [r]; field_simp [hx1_neg.ne]
  have hx3_eq : x₃ = -(c * p * x₁) := by rw [hc_mul_p]; linarith
  have hmu_eq : μ = (-x₁) ^ 3 * p ^ 3 * c := by rw [← hprod, hx2_eq, hx3_eq]; ring
  have hmu_sqrt : √μ = (-x₁) * √(-x₁) * (p * √p) * √c := by
    rw [hmu_eq,
      show (-x₁) ^ 3 * p ^ 3 * c = ((-x₁) ^ 2 * (-x₁)) * (p ^ 2 * p) * c by ring,
      sqrt_mul (by positivity), sqrt_mul (by positivity), sqrt_mul (sq_nonneg _),
      sqrt_mul (sq_nonneg _), sqrt_sq hx1_pos.le, sqrt_sq hp_pos.le]
  set x₀ := p * x₁
  have hx10 : x₁ < x₀ := by simp only [x₀]; nlinarith
  have hx02 : x₀ < x₂ := by rw [hx2_eq]; simp only [x₀]; nlinarith
  have hcub : ∀ {φ v : ℝ}, v ^ 2 + 1 = symmU c φ * v →
      (x₁ * p * v) ^ 3 - lam * (x₁ * p * v) - μ =
        (-x₁) ^ 3 * p ^ 3 * (c - 2) * cos φ ^ 2 * (v ^ 2 + c * v) := by
    intro φ v hv
    rw [cubic_factor h (x₁ * p * v)]
    change (x₁ * p * v - x₁) * (x₁ * p * v - x₂) * (x₁ * p * v - x₃) = _
    rw [hx2_eq, hx3_eq]
    have hcu : c - symmU c φ = (c - 2) * cos φ ^ 2 := by
      simp only [symmU]; linear_combination -(c - 2) * sin_sq_add_cos_sq φ
    linear_combination
      (-x₁) ^ 3 * p ^ 2 * (v + c) * (-v * hc_mul_p - p * hv + p * v * hcu)
  have hvP_quad : ∀ φ, symmVPlus c φ ^ 2 + 1 = symmU c φ * symmVPlus c φ := fun φ ↦ by
    have h1 := symmVPlus_mul_symmVMinus hc2 φ
    have h2 := symmVPlus_add_symmVMinus c φ
    linear_combination -h1 + symmVPlus c φ * h2
  have hvM_quad : ∀ φ, symmVMinus c φ ^ 2 + 1 = symmU c φ * symmVMinus c φ := fun φ ↦ by
    have h1 := symmVPlus_mul_symmVMinus hc2 φ
    have h2 := symmVPlus_add_symmVMinus c φ
    linear_combination -h1 + symmVMinus c φ * h2
  set f : ℝ → ℝ := fun x ↦ 1 / (x * √(x ^ 3 - lam * x - μ))
  let gP : ℝ → ℝ := fun φ ↦ x₁ * p * symmVPlus c φ
  let gP' : ℝ → ℝ := fun φ ↦ x₁ * p * (2 * √(c - 2) * cos φ * symmVPlus c φ / √(symmU c φ + 2))
  let gM : ℝ → ℝ := fun φ ↦ x₁ * p * symmVMinus c φ
  let gM' : ℝ → ℝ := fun φ ↦ x₁ * p * (-2 * √(c - 2) * cos φ * symmVMinus c φ / √(symmU c φ + 2))
  have hgP_deriv : ∀ φ, HasDerivAt gP (gP' φ) φ := fun φ ↦
    (hasDerivAt_symmVPlus hc2 φ).const_mul (x₁ * p)
  have hgM_deriv : ∀ φ, HasDerivAt gM (gM' φ) φ := fun φ ↦
    (hasDerivAt_symmVMinus hc2 φ).const_mul (x₁ * p)
  have hgP0 : gP 0 = x₀ := by
    simp only [gP, symmVPlus, symmU, symmW, sin_zero, x₀]; norm_num; ring
  have hgM0 : gM 0 = x₀ := by
    simp only [gM, symmVMinus, symmU, symmW, sin_zero, x₀]; norm_num; ring
  have hw_pi2 : symmW c (π / 2) = p⁻¹ - p := by
    have hu_pi2 : symmU c (π / 2) = c := by simp only [symmU, sin_pi_div_two]; ring
    have hsq : symmW c (π / 2) ^ 2 = (p⁻¹ - p) ^ 2 := by
      rw [symmW_sq hc2, hu_pi2]; simp only [c]; field_simp [hp_pos.ne']; ring
    have hw_nn : 0 ≤ symmW c (π / 2) := by simp only [symmW, sin_pi_div_two]; positivity
    have hdiff_nn : 0 ≤ p⁻¹ - p := by
      rw [sub_nonneg]; exact le_trans hp_lt.le ((one_le_inv₀ hp_pos).mpr hp_lt.le)
    nlinarith
  have hgP_pi2 : gP (π / 2) = x₁ := by
    have hu_pi2 : symmU c (π / 2) = c := by simp only [symmU, sin_pi_div_two]; ring
    simp only [gP, symmVPlus, hu_pi2, hw_pi2, c]; field_simp [hp_pos.ne']; ring
  have hgM_pi2 : gM (π / 2) = x₂ := by
    have hu_pi2 : symmU c (π / 2) = c := by simp only [symmU, sin_pi_div_two]; ring
    rw [hx2_eq]; simp only [gM, symmVMinus, hu_pi2, hw_pi2, c]; ring
  let hP : ℝ → ℝ := fun φ ↦
    (2 * √c / √μ) / (√(symmU c φ + 2) * √(symmVPlus c φ ^ 2 + c * symmVPlus c φ))
  let hM : ℝ → ℝ := fun φ ↦
    -(2 * √c / √μ) / (√(symmU c φ + 2) * √(symmVMinus c φ ^ 2 + c * symmVMinus c φ))
  have hP_cont : ContinuousOn hP (Icc 0 (π / 2)) := by
    refine continuousOn_const.div ?_ fun φ hφ ↦ ?_
    · have hcont : Continuous
          fun φ ↦ √(symmU c φ + 2) * √(symmVPlus c φ ^ 2 + c * symmVPlus c φ) := by
        simp only [symmVPlus, symmW, symmU]; fun_prop
      exact hcont.continuousOn
    · have := symmVPlus_pos hc2 hφ; have := symmU_ge_two hc2 φ; positivity
  have hM_cont : ContinuousOn hM (Icc 0 (π / 2)) := by
    refine continuousOn_const.div ?_ fun φ hφ ↦ ?_
    · have hcont : Continuous
          fun φ ↦ √(symmU c φ + 2) * √(symmVMinus c φ ^ 2 + c * symmVMinus c φ) := by
        simp only [symmVMinus, symmW, symmU]; fun_prop
      exact hcont.continuousOn
    · have := symmVMinus_pos hc2 hφ; have := symmU_ge_two hc2 φ; positivity
  have hP_eq : ∀ φ ∈ Ioo (0 : ℝ) (π / 2), gP' φ • f (gP φ) = hP φ := fun φ hφ ↦ by
    have hcos : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, pi_pos], hφ.2⟩
    have hv : 0 < symmVPlus c φ := symmVPlus_pos hc2 ⟨hφ.1.le, hφ.2.le⟩
    have hrad : √(gP φ ^ 3 - lam * gP φ - μ) =
        (-x₁) * √(-x₁) * (p * √p) * √(c - 2) * cos φ *
          √(symmVPlus c φ ^ 2 + c * symmVPlus c φ) := by
      simp only [gP]; rw [hcub (hvP_quad φ)]
      have hc2_pos : 0 < c - 2 := by linarith
      rw [show (-x₁) ^ 3 * p ^ 3 * (c - 2) * cos φ ^ 2 * (symmVPlus c φ ^ 2 + c * symmVPlus c φ) =
          ((-x₁) ^ 2 * (-x₁)) * (p ^ 2 * p) * (c - 2) * cos φ ^ 2 *
            (symmVPlus c φ ^ 2 + c * symmVPlus c φ) by ring,
        sqrt_mul (by positivity), sqrt_mul (by positivity), sqrt_mul (by positivity),
        sqrt_mul (by positivity), sqrt_mul (sq_nonneg _), sqrt_mul (sq_nonneg _),
        sqrt_sq hx1_pos.le, sqrt_sq hp_pos.le, sqrt_sq hcos.le]
    simp only [smul_eq_mul, f, hrad, gP', gP, hP, hmu_sqrt]
    have h1 : √(-x₁) ≠ 0 := (sqrt_pos.mpr hx1_pos).ne'
    have h2 : √p ≠ 0 := (sqrt_pos.mpr hp_pos).ne'
    have h3 : √(c - 2) ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
    have h4 : √c ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
    have h5 : √(symmU c φ + 2) ≠ 0 := (sqrt_pos.mpr (by linarith [symmU_ge_two hc2 φ])).ne'
    have h6 : √(symmVPlus c φ ^ 2 + c * symmVPlus c φ) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
    field_simp [hx1_neg.ne, hp_pos.ne', hcos.ne', hv.ne', h1, h2, h3, h4, h5, h6]
  have hM_eq : ∀ φ ∈ Ioo (0 : ℝ) (π / 2), gM' φ • f (gM φ) = hM φ := fun φ hφ ↦ by
    have hcos : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, pi_pos], hφ.2⟩
    have hv : 0 < symmVMinus c φ := symmVMinus_pos hc2 ⟨hφ.1.le, hφ.2.le⟩
    have hrad : √(gM φ ^ 3 - lam * gM φ - μ) =
        (-x₁) * √(-x₁) * (p * √p) * √(c - 2) * cos φ *
          √(symmVMinus c φ ^ 2 + c * symmVMinus c φ) := by
      simp only [gM]; rw [hcub (hvM_quad φ)]
      have hc2_pos : 0 < c - 2 := by linarith
      rw [show (-x₁) ^ 3 * p ^ 3 * (c - 2) * cos φ ^ 2 *
            (symmVMinus c φ ^ 2 + c * symmVMinus c φ) =
          ((-x₁) ^ 2 * (-x₁)) * (p ^ 2 * p) * (c - 2) * cos φ ^ 2 *
            (symmVMinus c φ ^ 2 + c * symmVMinus c φ) by ring,
        sqrt_mul (by positivity), sqrt_mul (by positivity), sqrt_mul (by positivity),
        sqrt_mul (by positivity), sqrt_mul (sq_nonneg _), sqrt_mul (sq_nonneg _),
        sqrt_sq hx1_pos.le, sqrt_sq hp_pos.le, sqrt_sq hcos.le]
    simp only [smul_eq_mul, f, hrad, gM', gM, hM, hmu_sqrt]
    have h1 : √(-x₁) ≠ 0 := (sqrt_pos.mpr hx1_pos).ne'
    have h2 : √p ≠ 0 := (sqrt_pos.mpr hp_pos).ne'
    have h3 : √(c - 2) ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
    have h4 : √c ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
    have h5 : √(symmU c φ + 2) ≠ 0 := (sqrt_pos.mpr (by linarith [symmU_ge_two hc2 φ])).ne'
    have h6 : √(symmVMinus c φ ^ 2 + c * symmVMinus c φ) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
    field_simp [hx1_neg.ne, hp_pos.ne', hcos.ne', hv.ne', h1, h2, h3, h4, h5, h6]
  have hgP'_nonpos : ∀ φ ∈ Ioo (0 : ℝ) (π / 2), gP' φ ≤ 0 := fun φ hφ ↦ by
    have hcos : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, pi_pos], hφ.2⟩
    have hv : 0 < symmVPlus c φ := symmVPlus_pos hc2 ⟨hφ.1.le, hφ.2.le⟩
    have hpos : 0 < p * (2 * √(c - 2) * cos φ * symmVPlus c φ / √(symmU c φ + 2)) := by
      have := symmU_ge_two hc2 φ; positivity
    change x₁ * p * (2 * √(c - 2) * cos φ * symmVPlus c φ / √(symmU c φ + 2)) ≤ 0
    rw [mul_assoc]; nlinarith
  have hgM'_nonneg : ∀ φ ∈ Ioo (0 : ℝ) (π / 2), 0 ≤ gM' φ := fun φ hφ ↦ by
    have hcos : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, pi_pos], hφ.2⟩
    have hv : 0 < symmVMinus c φ := symmVMinus_pos hc2 ⟨hφ.1.le, hφ.2.le⟩
    have hpos : 0 < p * (2 * √(c - 2) * cos φ * symmVMinus c φ / √(symmU c φ + 2)) := by
      have := symmU_ge_two hc2 φ; positivity
    have heq : gM' φ =
        (-x₁) * (p * (2 * √(c - 2) * cos φ * symmVMinus c φ / √(symmU c φ + 2))) := by
      simp only [gM']; ring
    rw [heq]; positivity
  have hgP_cont : ContinuousOn gP (Icc 0 (π / 2)) :=
    (continuous_iff_continuousAt.mpr fun φ ↦ (hgP_deriv φ).continuousAt).continuousOn
  have hgM_cont : ContinuousOn gM (Icc 0 (π / 2)) :=
    (continuous_iff_continuousAt.mpr fun φ ↦ (hgM_deriv φ).continuousAt).continuousOn
  have hcovP := integral_Icc_deriv_smul_of_deriv_nonpos (g := f) hgP_cont
    (fun φ _ ↦ hgP_deriv φ) hgP'_nonpos (by positivity)
  rw [hgP_pi2, hgP0] at hcovP
  have hcovM := integral_Icc_deriv_smul_of_deriv_nonneg (g := f) hgM_cont
    (fun φ _ ↦ hgM_deriv φ) hgM'_nonneg (by positivity)
  rw [hgM0, hgM_pi2] at hcovM
  have hint_x10 : IntervalIntegrable f volume x₁ x₀ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx10.le,
      ← integrableOn_Icc_iff_integrableOn_Ioc, ← hgP_pi2, ← hgP0]
    refine (integrableOn_Icc_deriv_smul_iff_of_deriv_nonpos hgP_cont (fun φ _ ↦ hgP_deriv φ)
      hgP'_nonpos (by positivity)).mp ?_
    have h1 : IntegrableOn hP (Ioo 0 (π / 2)) :=
      (hP_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have h2 : IntegrableOn (fun φ ↦ gP' φ • f (gP φ)) (Ioo 0 (π / 2)) :=
      h1.congr_fun (fun φ hφ ↦ (hP_eq φ hφ).symm) measurableSet_Ioo
    exact (integrableOn_congr_set_ae Ioo_ae_eq_Icc).mp h2
  have hint_x02 : IntervalIntegrable f volume x₀ x₂ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx02.le,
      ← integrableOn_Icc_iff_integrableOn_Ioc, ← hgM0, ← hgM_pi2]
    refine (integrableOn_Icc_deriv_smul_iff_of_deriv_nonneg hgM_cont (fun φ _ ↦ hgM_deriv φ)
      hgM'_nonneg (by positivity)).mp ?_
    have h1 : IntegrableOn hM (Ioo 0 (π / 2)) :=
      (hM_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have h2 : IntegrableOn (fun φ ↦ gM' φ • f (gM φ)) (Ioo 0 (π / 2)) :=
      h1.congr_fun (fun φ hφ ↦ (hM_eq φ hφ).symm) measurableSet_Ioo
    exact (integrableOn_congr_set_ae Ioo_ae_eq_Icc).mp h2
  have hI1 : ∫ x in x₁..x₀, f x = -∫ φ in (0 : ℝ)..(π / 2), hP φ := by
    rw [intervalIntegral.integral_of_le hx10.le, ← integral_Icc_eq_integral_Ioc,
      show ∫ x in Icc x₁ x₀, f x = -∫ φ in Icc (0 : ℝ) (π / 2), gP' φ • f (gP φ) by linarith,
      integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hP_eq,
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 2)]
  have hI2 : ∫ x in x₀..x₂, f x = ∫ φ in (0 : ℝ)..(π / 2), hM φ := by
    rw [intervalIntegral.integral_of_le hx02.le, ← integral_Icc_eq_integral_Ioc, ← hcovM,
      integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hM_eq,
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 2)]
  rw [progressionAngle_apply]
  change -2 * √μ * (∫ x in x₁..x₂, f x) = symmAngle c
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_x10 hint_x02, hI1, hI2,
    show -2 * √μ * ((-∫ φ in (0 : ℝ)..(π / 2), hP φ) + ∫ φ in (0 : ℝ)..(π / 2), hM φ) =
      (2 * √μ) * (∫ φ in (0 : ℝ)..(π / 2), hP φ) +
        (-2 * √μ) * (∫ φ in (0 : ℝ)..(π / 2), hM φ) by ring,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add
      ((hP_cont.const_mul _).intervalIntegrable_of_Icc (by positivity))
      ((hM_cont.const_mul _).intervalIntegrable_of_Icc (by positivity)),
    symmAngle, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
  rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 2)] at hφ
  rw [← symmKernelSq_combine hc2 hφ]
  simp only [hP, hM]
  have hmu_rt : √μ ≠ 0 := (sqrt_pos.mpr hμ).ne'
  field_simp [hmu_rt]
  ring

/-! ### 4. Monotonicity, continuity, limits (Proposition 4.8), and unique preimage -/

private lemma symmParam_gt_two {r : ℝ} (hr : r ∈ Ioo 0 1) : 2 < √r + (√r)⁻¹ := by
  have hp0 : 0 < √r := sqrt_pos.mpr hr.1
  have hp1 : √r < 1 := sqrt_lt_one_of_lt hr.2
  have : 0 < (1 - √r) ^ 2 := sq_pos_of_pos (by linarith)
  rw [show √r + (√r)⁻¹ = (√r ^ 2 + 1) / √r by field_simp [hp0.ne'], lt_div_iff₀ hp0]
  nlinarith

private lemma strictAntiOn_symmParam : StrictAntiOn (fun r : ℝ ↦ √r + (√r)⁻¹) (Ioo 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hp1 : 0 < √r₁ := sqrt_pos.mpr hr₁.1
  have hp2 : 0 < √r₂ := sqrt_pos.mpr hr₂.1
  have hp1_lt : √r₁ < 1 := sqrt_lt_one_of_lt hr₁.2
  have hp2_lt : √r₂ < 1 := sqrt_lt_one_of_lt hr₂.2
  have hplt : √r₁ < √r₂ := sqrt_lt_sqrt hr₁.1.le hlt
  have hdiff : (√r₁ + (√r₁)⁻¹) - (√r₂ + (√r₂)⁻¹) =
      (√r₂ - √r₁) * (1 - √r₁ * √r₂) / (√r₁ * √r₂) := by
    field_simp [hp1.ne', hp2.ne']; ring
  have hpos : 0 < (√r₂ - √r₁) * (1 - √r₁ * √r₂) / (√r₁ * √r₂) := by
    have : 0 < 1 - √r₁ * √r₂ := by nlinarith
    positivity
  linarith

/-- Strict monotonicity of the progression angle `λ ↦ Λ^Θ(λ, μ)` on `(3 (μ / 2)^{2/3}, ∞)`
for every `μ > 0`. -/
theorem strictMonoOn_progressionAngle {μ : ℝ} (hμ : 0 < μ) :
    StrictMonoOn (fun lam ↦ progressionAngle lam μ) (Ioi (3 * ((μ / 2) ^ 2) ^ (1 / 3 : ℝ))) := by
  intro lam₁ h₁ lam₂ h₂ hlt
  have h₁' : HasThreeRealCubicRoots lam₁ μ := hasThreeRealCubicRoots_iff.mpr h₁
  have h₂' : HasThreeRealCubicRoots lam₂ μ := hasThreeRealCubicRoots_iff.mpr h₂
  change progressionAngle lam₁ μ < progressionAngle lam₂ μ
  rw [progressionAngle_eq_symmAngle hμ h₁', progressionAngle_eq_symmAngle hμ h₂']
  have hr₁ := cubicRoot2_div_cubicRoot1_mem_Ioo hμ h₁'
  have hr₂ := cubicRoot2_div_cubicRoot1_mem_Ioo hμ h₂'
  have hr_lt := strictAntiOn_cubicRoot2_div_cubicRoot1 hμ h₁' h₂' hlt
  have hc_lt := strictAntiOn_symmParam hr₂ hr₁ hr_lt
  exact strictMonoOn_symmAngle (symmParam_gt_two hr₁).le (symmParam_gt_two hr₂).le hc_lt

/-- Continuity of the progression angle `λ ↦ Λ^Θ(λ, μ)` on `(3 (μ / 2)^{2/3}, ∞)` for `μ > 0`. -/
theorem continuousOn_progressionAngle {μ : ℝ} (hμ : 0 < μ) :
    ContinuousOn (fun lam ↦ progressionAngle lam μ) (Ioi (3 * ((μ / 2) ^ 2) ^ (1 / 3 : ℝ))) := by
  set S := Ioi (3 * ((μ / 2) ^ 2) ^ (1 / 3 : ℝ))
  have hS : S = {lam | HasThreeRealCubicRoots lam μ} := by
    ext lam; simp [S, hasThreeRealCubicRoots_iff]
  have hr_cont : ContinuousOn (fun lam ↦ cubicRoot2 lam μ / cubicRoot1 lam μ) S := by
    rw [hS]
    exact (continuousOn_cubicRoot2 μ).div (continuousOn_cubicRoot1 μ)
      fun lam hlam ↦ (cubicRoot1_neg hlam).ne
  have hc_cont : ContinuousOn
      (fun lam ↦ √(cubicRoot2 lam μ / cubicRoot1 lam μ) +
        (√(cubicRoot2 lam μ / cubicRoot1 lam μ))⁻¹) S := by
    refine (continuous_sqrt.continuousOn.comp hr_cont (mapsTo_univ _ _)).add ?_
    refine (continuous_sqrt.continuousOn.comp hr_cont (mapsTo_univ _ _)).inv₀ fun lam hlam ↦ ?_
    have hlam' : HasThreeRealCubicRoots lam μ := hasThreeRealCubicRoots_iff.mpr hlam
    exact (sqrt_pos.mpr (cubicRoot2_div_cubicRoot1_mem_Ioo hμ hlam').1).ne'
  have hsymm_cont : ContinuousOn
      (fun lam ↦ symmAngle (√(cubicRoot2 lam μ / cubicRoot1 lam μ) +
        (√(cubicRoot2 lam μ / cubicRoot1 lam μ))⁻¹)) S :=
    continuousOn_symmAngle.comp hc_cont fun lam hlam ↦
      (symmParam_gt_two (cubicRoot2_div_cubicRoot1_mem_Ioo hμ
        (hasThreeRealCubicRoots_iff.mpr hlam))).le
  exact hsymm_cont.congr fun lam hlam ↦
    progressionAngle_eq_symmAngle hμ (hasThreeRealCubicRoots_iff.mpr hlam)

/-- Proposition 4.8 (1): For `μ > 0`, as `λ → 3 (μ / 2)^{2/3}⁺`,
`Λ^Θ(λ, μ) → 2 √(2 / 3) π`. -/
theorem tendsto_progressionAngle_threshold {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun lam ↦ progressionAngle lam μ)
      (𝓝[>] (3 * ((μ / 2) ^ 2) ^ (1 / 3 : ℝ))) (𝓝 (2 * √(2 / 3) * π)) := by
  set lam₀ := 3 * ((μ / 2) ^ 2) ^ (1 / 3 : ℝ)
  set c : ℝ → ℝ := fun lam ↦
    √(cubicRoot2 lam μ / cubicRoot1 lam μ) + (√(cubicRoot2 lam μ / cubicRoot1 lam μ))⁻¹
  have hc_tendsto : Tendsto c (𝓝[>] lam₀) (𝓝[>] 2) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : ContinuousAt (fun r : ℝ ↦ √r + (√r)⁻¹) 1 := by
        have h1 := continuous_sqrt.continuousAt (x := (1 : ℝ))
        exact h1.add (h1.inv₀ (by norm_num))
      have h2 : √(1 : ℝ) + (√(1 : ℝ))⁻¹ = 2 := by norm_num
      rw [← h2]
      exact hcont.tendsto.comp (tendsto_cubicRoot2_div_cubicRoot1_threshold hμ)
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      exact symmParam_gt_two
        (cubicRoot2_div_cubicRoot1_mem_Ioo hμ (hasThreeRealCubicRoots_iff.mpr hlam))
  refine (tendsto_symmAngle_nhdsGT_two.comp hc_tendsto).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  exact (progressionAngle_eq_symmAngle hμ (hasThreeRealCubicRoots_iff.mpr hlam)).symm

/-- Proposition 4.8 (2): For `μ > 0`, as `λ → +∞`, `Λ^Θ(λ, μ) → 2 π`. -/
theorem tendsto_progressionAngle_atTop {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun lam ↦ progressionAngle lam μ) atTop (𝓝 (2 * π)) := by
  set lam₀ := 3 * ((μ / 2) ^ 2) ^ (1 / 3 : ℝ)
  set c : ℝ → ℝ := fun lam ↦
    √(cubicRoot2 lam μ / cubicRoot1 lam μ) + (√(cubicRoot2 lam μ / cubicRoot1 lam μ))⁻¹
  have hsqrt_tendsto : Tendsto (fun lam ↦ √(cubicRoot2 lam μ / cubicRoot1 lam μ))
      atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun lam ↦ √(cubicRoot2 lam μ / cubicRoot1 lam μ)) atTop (𝓝 (√0)) :=
        (continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp
          (tendsto_cubicRoot2_div_cubicRoot1_atTop μ)
      simpa only [sqrt_zero] using h0
    · filter_upwards [eventually_gt_atTop lam₀] with lam hlam
      exact sqrt_pos.mpr
        (cubicRoot2_div_cubicRoot1_mem_Ioo hμ (hasThreeRealCubicRoots_iff.mpr hlam)).1
  have hinv_tendsto : Tendsto (fun lam ↦ (√(cubicRoot2 lam μ / cubicRoot1 lam μ))⁻¹)
      atTop atTop := tendsto_inv_nhdsGT_zero.comp hsqrt_tendsto
  have hc_tendsto : Tendsto c atTop atTop := by
    refine tendsto_atTop_mono (fun lam ↦ ?_) hinv_tendsto
    simp only [c]; linarith [sqrt_nonneg (cubicRoot2 lam μ / cubicRoot1 lam μ)]
  refine (tendsto_symmAngle_atTop.comp hc_tendsto).congr' ?_
  filter_upwards [eventually_gt_atTop lam₀] with lam hlam
  exact (progressionAngle_eq_symmAngle hμ (hasThreeRealCubicRoots_iff.mpr hlam)).symm

/-- Exact range of the progression angle: for `μ > 0` and `λ > 3 (μ / 2)^{2/3}`,
`2 √(2 / 3) π < Λ^Θ(λ, μ) < 2 π`. -/
theorem progressionAngle_mem_Ioo {lam μ : ℝ} (hμ : 0 < μ)
    (h : HasThreeRealCubicRoots lam μ) :
    2 * √(2 / 3) * π < progressionAngle lam μ ∧ progressionAngle lam μ < 2 * π := by
  rw [progressionAngle_eq_symmAngle hμ h]
  have hc : 2 < √(cubicRoot2 lam μ / cubicRoot1 lam μ) +
      (√(cubicRoot2 lam μ / cubicRoot1 lam μ))⁻¹ :=
    symmParam_gt_two (cubicRoot2_div_cubicRoot1_mem_Ioo hμ h)
  refine ⟨?_, symmAngle_lt_two_pi hc⟩
  rw [← symmAngle_two]
  exact strictMonoOn_symmAngle (le_refl 2) hc.le hc

/-- Unique solvability of `Λ^Θ(λ, μ) = α`: for every `μ > 0` and `α ∈ (2 √(2 / 3) π, 2 π)`,
there is a unique `λ` satisfying `HasThreeRealCubicRoots lam μ` and
`progressionAngle lam μ = α`. -/
theorem existsUnique_lam_of_progressionAngle_mem_Ioo {μ α : ℝ} (hμ : 0 < μ)
    (hα1 : 2 * √(2 / 3) * π < α) (hα2 : α < 2 * π) :
    ∃! lam : ℝ, HasThreeRealCubicRoots lam μ ∧ progressionAngle lam μ = α := by
  set lam₀ := 3 * ((μ / 2) ^ 2) ^ (1 / 3 : ℝ)
  have ha_ex : ∃ a, lam₀ < a ∧ progressionAngle a μ < α := by
    have hev : ∀ᶠ lam in 𝓝[>] lam₀, progressionAngle lam μ < α :=
      (tendsto_progressionAngle_threshold hμ).eventually (Iio_mem_nhds hα1)
    rcases (hev.and self_mem_nhdsWithin).exists with ⟨a, ha_lt, ha_mem⟩
    exact ⟨a, ha_mem, ha_lt⟩
  rcases ha_ex with ⟨a, ha0, ha_lt⟩
  have hb_ex : ∃ b, a < b ∧ α < progressionAngle b μ := by
    have hev : ∀ᶠ lam in atTop, α < progressionAngle lam μ :=
      (tendsto_progressionAngle_atTop hμ).eventually (Ioi_mem_nhds hα2)
    rcases (hev.and (eventually_gt_atTop a)).exists with ⟨b, hb_gt, hab⟩
    exact ⟨b, hab, hb_gt⟩
  rcases hb_ex with ⟨b, hab, hb_gt⟩
  have hsub : Icc a b ⊆ Ioi lam₀ := fun x hx ↦ lt_of_lt_of_le ha0 hx.1
  have hcont : ContinuousOn (fun lam ↦ progressionAngle lam μ) (Icc a b) :=
    (continuousOn_progressionAngle hμ).mono hsub
  have hmem : α ∈ (fun lam ↦ progressionAngle lam μ) '' Icc a b :=
    intermediate_value_Icc hab.le hcont ⟨ha_lt.le, hb_gt.le⟩
  rcases hmem with ⟨lam, hlam_Icc, hlam_eq⟩
  refine ⟨lam, ⟨hasThreeRealCubicRoots_iff.mpr (hsub hlam_Icc), hlam_eq⟩,
    fun lam' ⟨hlam', hlam'_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_progressionAngle hμ).injOn
    (hasThreeRealCubicRoots_iff.mp hlam') (hsub hlam_Icc) (hlam'_eq.trans hlam_eq.symm)

end Papers.arxiv_2502_06035
