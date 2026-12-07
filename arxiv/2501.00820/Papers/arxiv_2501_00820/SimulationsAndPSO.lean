module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Vrabel, "Piecewise Linear
   Approximation and PID Control Optimization for Nonlinear Systems", arXiv:2501.00820,
   https://arxiv.org/abs/2501.00820. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.OneDimDistribution
public import PaperLib.Optimization.GlobalOptimization.ParticleSwarm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Distribution.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

/-!
# Gaussian Delta/Doublet Approximations and Box-Constrained PSO

Formalizes the analytical and PSO components of Section 8 of `arXiv:2501.00820`
(`ms.tex`, lines 773–827, 884–886, 1095–1105, 1128, 1200–1207) under standard Lean axioms:
Gaussian delta and doublet approximations (`σ → 0⁺`) in classical, test-function, and Schwartz
senses, finite-horizon `ITAE + α·ISO` performance indices, and box-constrained 30-particle PSO
on `[0, 10]³` (Example 1) and `[0, 100]³` (Example 2).

## Source correspondence

- `ms.tex`, Section 8:
  - Gaussian delta/doublet (`773–800`): `gaussianDelta`, `gaussianDoublet`,
    `hasDerivAt_gaussianDelta`, `integral_gaussianDelta`, `integral_gaussianDoublet`,
    `tendsto_integral_gaussianDelta_mul`, `tendsto_integral_gaussianDoublet_mul_of_bounded`,
    `tendsto_integral_gaussianDelta_schwartz`, `tendsto_integral_gaussianDoublet_schwartz`.
  - ITAE + ISO & PSO (`802–827, 884–886, 1095–1105, 1128, 1200–1207`): `unitStep`, `itaeHorizon`,
    `isoHorizon`, `costItaeIso`, `pidBox`, `pidSearchBox`, `ex2PidSearchBox`,
    `hilbertProjection_pidSearchBox_eq`, `hilbertProjection_ex2PidSearchBox_eq`,
    `pidSwarmTrajectory_pos_mem`, `ex2PidSwarmTrajectory_pos_mem`, `pidSwarmBestVal_antitone`,
    `pidSwarm_costItaeIso_thirty_witness`, `ex2PidSwarm_costItaeIso_thirty_witness`.
-/

public section

noncomputable section

open Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped Distributions NNReal Real RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2501_00820

/-! ### Part 1: Gaussian Approximation to Dirac Delta and Doublet -/

section GaussianApproximation

/-- Gaussian approximation `δ_σ(t) = (σ √(2π))⁻¹ exp(-t² / (2σ²))` to the Dirac delta. -/
@[expose] def gaussianDelta (σ t : ℝ) : ℝ :=
  (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / (2 * σ ^ 2))

theorem gaussianDelta_def (σ t : ℝ) :
    gaussianDelta σ t = (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := rfl

/-- Gaussian approximation `δ'_σ(t) = -(t / σ²) δ_σ(t)` to the Dirac doublet. -/
@[expose] def gaussianDoublet (σ t : ℝ) : ℝ := -(t / σ ^ 2) * gaussianDelta σ t

theorem gaussianDoublet_def (σ t : ℝ) :
    gaussianDoublet σ t = -(t / σ ^ 2) * gaussianDelta σ t := rfl

theorem gaussianDelta_pos {σ : ℝ} (hσ : 0 < σ) (t : ℝ) : 0 < gaussianDelta σ t :=
  mul_pos (inv_pos.mpr (mul_pos hσ (Real.sqrt_pos.mpr (by positivity)))) (Real.exp_pos _)

theorem gaussianDelta_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ) : 0 ≤ gaussianDelta σ t := by
  rcases hσ.eq_or_lt with rfl | hpos
  · simp [gaussianDelta]
  · exact (gaussianDelta_pos hpos t).le

theorem gaussianDelta_even (σ t : ℝ) : gaussianDelta σ (-t) = gaussianDelta σ t := by
  simp [gaussianDelta]

theorem gaussianDoublet_odd (σ t : ℝ) : gaussianDoublet σ (-t) = -gaussianDoublet σ t := by
  simp [gaussianDoublet, gaussianDelta_even]; ring

theorem contDiff_gaussianDelta (σ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (gaussianDelta σ) :=
  contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_id.pow 2).neg.div_const (2 * σ ^ 2)))

/-- For `σ ≠ 0`, `HasDerivAt (gaussianDelta σ) (gaussianDoublet σ t) t`. -/
theorem hasDerivAt_gaussianDelta {σ : ℝ} (hσ : σ ≠ 0) (t : ℝ) :
    HasDerivAt (gaussianDelta σ) (gaussianDoublet σ t) t := by
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have harg : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / (2 * σ ^ 2)) (-(t / σ ^ 2)) t := by
    convert (hpow.neg.div_const (2 * σ ^ 2)) using 1; field_simp [hσ]
  have hd : HasDerivAt (fun x : ℝ ↦ (σ * Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-x ^ 2 / (2 * σ ^ 2))) (gaussianDoublet σ t) t := by
    convert harg.exp.const_mul (σ * Real.sqrt (2 * Real.pi))⁻¹ using 1
    simp [gaussianDoublet, gaussianDelta]; ring
  change HasDerivAt (fun x : ℝ ↦ (σ * Real.sqrt (2 * Real.pi))⁻¹ *
    Real.exp (-x ^ 2 / (2 * σ ^ 2))) (gaussianDoublet σ t) t
  exact hd

theorem deriv_gaussianDelta {σ : ℝ} (hσ : σ ≠ 0) (t : ℝ) :
    deriv (gaussianDelta σ) t = gaussianDoublet σ t :=
  (hasDerivAt_gaussianDelta hσ t).deriv

private lemma gaussianDelta_eq_exp_mul (σ t : ℝ) :
    gaussianDelta σ t =
      (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(2 * σ ^ 2)⁻¹ * t ^ 2) := by
  unfold gaussianDelta; congr 2; ring

theorem integrable_gaussianDelta {σ : ℝ} (hσ : σ ≠ 0) : Integrable (gaussianDelta σ) volume := by
  rw [show gaussianDelta σ = fun t ↦
      (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(2 * σ ^ 2)⁻¹ * t ^ 2) from
    funext (gaussianDelta_eq_exp_mul σ)]
  exact (integrable_exp_neg_mul_sq (inv_pos.mpr (by positivity))).const_mul _

theorem integrable_mul_gaussianDelta {σ : ℝ} (hσ : σ ≠ 0) :
    Integrable (fun t : ℝ ↦ t * gaussianDelta σ t) volume := by
  rw [show (fun t : ℝ ↦ t * gaussianDelta σ t) = fun t ↦
      (σ * Real.sqrt (2 * Real.pi))⁻¹ * (t * Real.exp (-(2 * σ ^ 2)⁻¹ * t ^ 2)) by
    ext t; rw [gaussianDelta_eq_exp_mul]; ring]
  exact (integrable_mul_exp_neg_mul_sq (inv_pos.mpr (by positivity))).const_mul _

theorem integrable_sq_mul_gaussianDelta {σ : ℝ} (hσ : σ ≠ 0) :
    Integrable (fun t : ℝ ↦ t ^ 2 * gaussianDelta σ t) volume := by
  rw [show (fun t : ℝ ↦ t ^ 2 * gaussianDelta σ t) = fun t ↦
      (σ * Real.sqrt (2 * Real.pi))⁻¹ * (t ^ (2 : ℝ) * Real.exp (-(2 * σ ^ 2)⁻¹ * t ^ 2)) by
    ext t; rw [gaussianDelta_eq_exp_mul, Real.rpow_two]; ring]
  exact (integrable_rpow_mul_exp_neg_mul_sq (inv_pos.mpr (by positivity)) (s := 2)
    (by norm_num)).const_mul _

theorem integrable_gaussianDoublet (σ : ℝ) : Integrable (gaussianDoublet σ) volume := by
  by_cases hσ : σ = 0
  · subst hσ; rw [show gaussianDoublet 0 = 0 by ext t; simp [gaussianDoublet, gaussianDelta]]
    exact integrable_zero ℝ ℝ volume
  · rw [show gaussianDoublet σ = fun t ↦ -(σ ^ 2)⁻¹ * (t * gaussianDelta σ t) by
      ext t; simp [gaussianDoublet]; ring]
    exact (integrable_mul_gaussianDelta hσ).const_mul _

/-- For `σ > 0`, `∫ t : ℝ, gaussianDelta σ t = 1`. -/
theorem integral_gaussianDelta {σ : ℝ} (hσ : 0 < σ) : ∫ t : ℝ, gaussianDelta σ t = 1 := by
  rw [show gaussianDelta σ = fun t ↦
      (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(2 * σ ^ 2)⁻¹ * t ^ 2) from
    funext (gaussianDelta_eq_exp_mul σ), integral_const_mul, integral_gaussian ((2 * σ ^ 2)⁻¹),
    div_inv_eq_mul, show Real.pi * (2 * σ ^ 2) = σ ^ 2 * (2 * Real.pi) by ring,
    Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  exact inv_mul_cancel₀ (mul_ne_zero hσ.ne' (Real.sqrt_pos.mpr (by positivity)).ne')

/-- Second moment of `gaussianDelta σ` equals `σ ^ 2` for `σ > 0`. -/
theorem integral_sq_mul_gaussianDelta {σ : ℝ} (hσ : 0 < σ) :
    ∫ t : ℝ, t ^ 2 * gaussianDelta σ t = σ ^ 2 := by
  let g' : ℝ → ℝ := fun t ↦ gaussianDelta σ t - (σ ^ 2)⁻¹ * (t ^ 2 * gaussianDelta σ t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ s * gaussianDelta σ s) (g' t) t := fun t ↦
    (show 1 * gaussianDelta σ t + t * gaussianDoublet σ t = g' t by
      simp only [g', gaussianDoublet]; ring) ▸
      ((hasDerivAt_id t).mul (hasDerivAt_gaussianDelta hσ.ne' t))
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hg_deriv
    ((integrable_gaussianDelta hσ.ne').sub ((integrable_sq_mul_gaussianDelta hσ.ne').const_mul _))
    (integrable_mul_gaussianDelta hσ.ne')
  rw [integral_sub (integrable_gaussianDelta hσ.ne')
      ((integrable_sq_mul_gaussianDelta hσ.ne').const_mul _),
    integral_const_mul, integral_gaussianDelta hσ] at hzero
  have hmul : (σ ^ 2)⁻¹ * ∫ t : ℝ, t ^ 2 * gaussianDelta σ t = 1 := by linarith
  calc ∫ t : ℝ, t ^ 2 * gaussianDelta σ t
      = σ ^ 2 * ((σ ^ 2)⁻¹ * ∫ t : ℝ, t ^ 2 * gaussianDelta σ t) := by
          rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hσ.ne'), one_mul]
    _ = σ ^ 2 := by rw [hmul, mul_one]

/-- For every `σ : ℝ`, `∫ t : ℝ, gaussianDoublet σ t = 0`. -/
theorem integral_gaussianDoublet (σ : ℝ) : ∫ t : ℝ, gaussianDoublet σ t = 0 := by
  have hodd : ∫ t : ℝ, gaussianDoublet σ t = -∫ t : ℝ, gaussianDoublet σ t := by
    calc ∫ t : ℝ, gaussianDoublet σ t
        = ∫ t : ℝ, gaussianDoublet σ (-t) := (integral_neg_eq_self _ volume).symm
      _ = ∫ t : ℝ, -gaussianDoublet σ t :=
          integral_congr_ae (Eventually.of_forall fun t ↦ gaussianDoublet_odd σ t)
      _ = -∫ t : ℝ, gaussianDoublet σ t := integral_neg _
  linarith

private lemma integrable_gaussianDelta_mul_bounded {σ M : ℝ} (hσ : 0 < σ) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφb : ∀ t : ℝ, |φ t| ≤ M) :
    Integrable (fun t : ℝ ↦ gaussianDelta σ t * φ t) volume :=
  ((integrable_gaussianDelta hσ.ne').const_mul M).mono'
    ((contDiff_gaussianDelta σ).continuous.mul hφc).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianDelta_nonneg hσ.le t), mul_comm]
      exact mul_le_mul_of_nonneg_right (hφb t) (gaussianDelta_nonneg hσ.le t))

/-- Weak Dirac-delta convergence on bounded continuous functions `φ : ℝ → ℝ`. -/
theorem tendsto_integral_gaussianDelta_mul {φ : ℝ → ℝ} (hφc : Continuous φ)
    {M : ℝ} (hφb : ∀ t : ℝ, |φ t| ≤ M) :
    Tendsto (fun σ : ℝ ↦ ∫ t : ℝ, gaussianDelta σ t * φ t) (𝓝[>] 0) (𝓝 (φ 0)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuousAt_iff.mp (hφc.continuousAt (x := 0)) (ε / 2) (half_pos hε)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hφb 0)
  let C : ℝ := 2 * (M + 1) / δ ^ 2; have hC : 0 < C := by positivity
  refine ⟨Real.sqrt (ε / (4 * C)), Real.sqrt_pos.mpr (by positivity), fun {σ} hσ_pos hσ_lt ↦ ?_⟩
  rw [Real.dist_eq]
  have hσ_sq : σ ^ 2 < ε / (4 * C) :=
    (pow_lt_pow_left₀ (by simpa [Real.dist_eq, abs_of_pos hσ_pos] using hσ_lt)
      hσ_pos.le (by norm_num)).trans_eq (Real.sq_sqrt (by positivity))
  have hφ_int := integrable_gaussianDelta_mul_bounded hσ_pos hφc hφb
  have h0_int := (integrable_gaussianDelta hσ_pos.ne').mul_const (φ 0)
  have hdiff_int : Integrable (fun t : ℝ ↦ gaussianDelta σ t * (φ t - φ 0)) volume := by
    rw [show (fun t : ℝ ↦ gaussianDelta σ t * (φ t - φ 0)) =
        fun t ↦ gaussianDelta σ t * φ t - gaussianDelta σ t * φ 0 from funext fun t ↦ by ring]
    exact hφ_int.sub h0_int
  have hdiff_eq : (∫ t : ℝ, gaussianDelta σ t * φ t) - φ 0 =
      ∫ t : ℝ, gaussianDelta σ t * (φ t - φ 0) := by
    have h0eq : φ 0 = ∫ t : ℝ, gaussianDelta σ t * φ 0 := by
      rw [integral_mul_const, integral_gaussianDelta hσ_pos, one_mul]
    conv_lhs => rhs; rw [h0eq]
    rw [← integral_sub hφ_int h0_int]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
  have hpt : ∀ t : ℝ, |gaussianDelta σ t * (φ t - φ 0)| ≤
      (ε / 2) * gaussianDelta σ t + C * (t ^ 2 * gaussianDelta σ t) := fun t ↦ by
    have hg0 := gaussianDelta_nonneg hσ_pos.le t; rw [abs_mul, abs_of_nonneg hg0]
    have hphi : |φ t - φ 0| ≤ ε / 2 + C * t ^ 2 := by
      by_cases ht : |t| < δ
      · have hd := hcont (by simpa [Real.dist_eq] using ht)
        rw [Real.dist_eq] at hd; linarith [mul_nonneg hC.le (sq_nonneg t)]
      · push Not at ht
        have h1 : 1 ≤ t ^ 2 / δ ^ 2 := by
          rw [one_le_div (sq_pos_of_pos hδ)]; simpa [sq_abs] using pow_le_pow_left₀ hδ.le ht 2
        have h2 : |φ t - φ 0| ≤ 2 * (M + 1) := by linarith [abs_sub (φ t) (φ 0), hφb t, hφb 0]
        have h3 : 2 * (M + 1) ≤ C * t ^ 2 := by
          calc 2 * (M + 1) = (2 * (M + 1)) * 1 := by ring
            _ ≤ (2 * (M + 1)) * (t ^ 2 / δ ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = C * t ^ 2 := by simp only [C]; ring
        linarith
    calc gaussianDelta σ t * |φ t - φ 0|
        ≤ gaussianDelta σ t * (ε / 2 + C * t ^ 2) := mul_le_mul_of_nonneg_left hphi hg0
      _ = (ε / 2) * gaussianDelta σ t + C * (t ^ 2 * gaussianDelta σ t) := by ring
  have hbound : |∫ t : ℝ, gaussianDelta σ t * (φ t - φ 0)| ≤ ε / 2 + C * σ ^ 2 := by
    refine abs_integral_le_integral_abs.trans ((integral_mono hdiff_int.abs
      (((integrable_gaussianDelta hσ_pos.ne').const_mul _).add
        ((integrable_sq_mul_gaussianDelta hσ_pos.ne').const_mul C)) hpt).trans_eq ?_)
    simp only [Pi.add_apply]
    rw [integral_add ((integrable_gaussianDelta hσ_pos.ne').const_mul _)
      ((integrable_sq_mul_gaussianDelta hσ_pos.ne').const_mul _),
      integral_const_mul, integral_const_mul, integral_gaussianDelta hσ_pos,
      integral_sq_mul_gaussianDelta hσ_pos, mul_one]
  rw [hdiff_eq]
  linarith [(mul_lt_mul_of_pos_left hσ_sq hC).trans_eq (by field_simp [hC.ne'] :
    C * (ε / (4 * C)) = ε / 4)]

/-- Weak Dirac-delta convergence for compactly supported continuous functions. -/
theorem tendsto_integral_gaussianDelta_mul_of_hasCompactSupport {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφcs : HasCompactSupport φ) :
    Tendsto (fun σ : ℝ ↦ ∫ t : ℝ, gaussianDelta σ t * φ t) (𝓝[>] 0) (𝓝 (φ 0)) := by
  obtain ⟨M, hM⟩ := hφc.norm.bddAbove_range_of_hasCompactSupport (hφcs.comp_left norm_zero)
  exact tendsto_integral_gaussianDelta_mul hφc fun t ↦
    by simpa [Real.norm_eq_abs] using hM (mem_range_self t)

/-- Weak Dirac-delta convergence for real test functions `φ ∈ 𝓓((⊤ : Opens ℝ), ℝ)`. -/
theorem tendsto_integral_gaussianDelta_mul_testFunction (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Tendsto (fun σ : ℝ ↦ ∫ t : ℝ, gaussianDelta σ t * φ t) (𝓝[>] 0) (𝓝 (Distribution.delta 0 φ)) :=
  tendsto_integral_gaussianDelta_mul_of_hasCompactSupport φ.contDiff.continuous φ.hasCompactSupport

/-- Weak Dirac-doublet convergence for bounded `C¹` functions with bounded derivative. -/
theorem tendsto_integral_gaussianDoublet_mul_of_bounded {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {M M' : ℝ} (hφb : ∀ t : ℝ, |φ t| ≤ M) (hdφb : ∀ t : ℝ, |deriv φ t| ≤ M') :
    Tendsto (fun σ : ℝ ↦ ∫ t : ℝ, gaussianDoublet σ t * φ t) (𝓝[>] 0) (𝓝 (-deriv φ 0)) := by
  have hd_cont : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hEq : ∀ σ ∈ Ioi (0 : ℝ),
      ∫ t : ℝ, gaussianDoublet σ t * φ t = -∫ t : ℝ, gaussianDelta σ t * deriv φ t := by
    intro σ hσ
    have hgd_c : Continuous (gaussianDoublet σ) :=
      ((continuous_id.div_const (σ ^ 2)).neg).mul (contDiff_gaussianDelta σ).continuous
    have hu'v : Integrable (fun t : ℝ ↦ gaussianDoublet σ t * φ t) volume :=
      ((integrable_gaussianDoublet σ).abs.const_mul M).mono'
        (hgd_c.mul hφ.continuous).aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hφb t) (abs_nonneg _))
    linarith [integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun t _ ↦ hasDerivAt_gaussianDelta hσ.ne' t)
      (fun t _ ↦ (hφ.differentiable one_ne_zero t).hasDerivAt)
      (integrable_gaussianDelta_mul_bounded hσ hd_cont hdφb) hu'v
      (integrable_gaussianDelta_mul_bounded hσ hφ.continuous hφb)]
  exact (tendsto_integral_gaussianDelta_mul hd_cont hdφb).neg.congr'
    (Eventually.mono self_mem_nhdsWithin fun σ hσ ↦ (hEq σ hσ).symm)

/-- Weak Dirac-doublet convergence for compactly supported `C¹` functions. -/
theorem tendsto_integral_gaussianDoublet_mul_of_hasCompactSupport {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφcs : HasCompactSupport φ) :
    Tendsto (fun σ : ℝ ↦ ∫ t : ℝ, gaussianDoublet σ t * φ t) (𝓝[>] 0) (𝓝 (-deriv φ 0)) := by
  obtain ⟨M, hM⟩ :=
    hφ.continuous.norm.bddAbove_range_of_hasCompactSupport (hφcs.comp_left norm_zero)
  obtain ⟨M', hM'⟩ := (hφ.continuous_deriv le_rfl).norm.bddAbove_range_of_hasCompactSupport
    (hφcs.deriv.comp_left norm_zero)
  exact tendsto_integral_gaussianDoublet_mul_of_bounded hφ
    (fun t ↦ by simpa [Real.norm_eq_abs] using hM (mem_range_self t))
    (fun t ↦ by simpa [Real.norm_eq_abs] using hM' (mem_range_self t))

/-- Weak Dirac-doublet convergence for real test functions `φ ∈ 𝓓((⊤ : Opens ℝ), ℝ)`. -/
theorem tendsto_integral_gaussianDoublet_mul_testFunction (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Tendsto (fun σ : ℝ ↦ ∫ t : ℝ, gaussianDoublet σ t * φ t) (𝓝[>] 0)
      (𝓝 ((∂_{(1 : ℝ)} (Distribution.delta (0 : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ))) φ)) := by
  have hval : (∂_{(1 : ℝ)} (Distribution.delta (0 : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ))) φ = -deriv φ 0 := by
    rw [Distribution.lineDerivOp_apply_apply, Distribution.delta_apply]
    change -(∂_{(1 : ℝ)} φ 0) = -deriv φ 0
    rw [TestFunction.lineDerivOp_one_apply_eq_deriv]
  rw [hval]
  exact tendsto_integral_gaussianDoublet_mul_of_hasCompactSupport
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport

private lemma integral_ofReal_mul_schwartz_split {g : ℝ → ℝ} (hg_c : Continuous g)
    (hg_int : Integrable g volume) (φ : 𝓢(ℝ, ℂ)) :
    ∫ t : ℝ, (g t : ℂ) * φ t =
      (∫ t : ℝ, g t * (φ t).re : ℝ) + Complex.I * (∫ t : ℝ, g t * (φ t).im : ℝ) := by
  have hpart : ∀ (L : ℂ →L[ℝ] ℝ), ‖L‖ ≤ 1 → Integrable (fun t : ℝ ↦ g t * L (φ t)) volume :=
    fun L hL ↦ (hg_int.abs.const_mul ((SchwartzMap.seminorm ℝ 0 0) φ)).mono'
      (hg_c.mul (L.continuous.comp φ.continuous)).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        have hLt : |L (φ t)| ≤ (SchwartzMap.seminorm ℝ 0 0) φ :=
          (L.le_opNorm (φ t)).trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans
            (by simpa using φ.norm_le_seminorm ℝ t))
        exact mul_le_mul_of_nonneg_right hLt (abs_nonneg _))
  have hre := hpart Complex.reCLM (Complex.reCLM.opNorm_le_bound zero_le_one fun z ↦ by
    simpa using Complex.abs_re_le_norm z)
  have him := hpart Complex.imCLM (Complex.imCLM.opNorm_le_bound zero_le_one fun z ↦ by
    simpa using Complex.abs_im_le_norm z)
  have hfun : (fun t : ℝ ↦ (g t : ℂ) * φ t) = fun t : ℝ ↦
      Complex.ofRealCLM (g t * Complex.reCLM (φ t)) +
        (Complex.I • Complex.ofRealCLM) (g t * Complex.imCLM (φ t)) := by
    ext t
    simp only [Complex.ofRealCLM_apply, smul_apply, smul_eq_mul, Complex.reCLM_apply,
      Complex.imCLM_apply]
    conv_lhs => rw [← Complex.re_add_im (φ t)]
    push_cast; ring
  rw [hfun, integral_add (Complex.ofRealCLM.integrable_comp hre)
      ((Complex.I • Complex.ofRealCLM).integrable_comp him),
    Complex.ofRealCLM.integral_comp_comm hre,
    (Complex.I • Complex.ofRealCLM).integral_comp_comm him]
  simp [smul_eq_mul]

/-- Weak Dirac-delta convergence on complex Schwartz space `𝓢(ℝ, ℂ)`. -/
theorem tendsto_integral_gaussianDelta_schwartz (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun σ : ℝ ↦ ∫ t : ℝ, (gaussianDelta σ t : ℂ) * φ t) (𝓝[>] 0)
      (𝓝 (TemperedDistribution.delta (0 : ℝ) φ)) := by
  have htre := tendsto_integral_gaussianDelta_mul (Complex.continuous_re.comp φ.continuous)
    fun t ↦ (Complex.abs_re_le_norm (φ t)).trans (φ.norm_le_seminorm ℝ t)
  have htim := tendsto_integral_gaussianDelta_mul (Complex.continuous_im.comp φ.continuous)
    fun t ↦ (Complex.abs_im_le_norm (φ t)).trans (φ.norm_le_seminorm ℝ t)
  have hcomb := (Complex.continuous_ofReal.continuousAt.tendsto.comp htre).add
    ((tendsto_const_nhds (x := Complex.I)).mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp htim))
  dsimp only [Function.comp_apply] at hcomb
  rw [show ((φ 0).re : ℂ) + Complex.I * ((φ 0).im : ℂ) = TemperedDistribution.delta (0 : ℝ) φ by
    rw [TemperedDistribution.delta_apply]; simpa [mul_comm] using Complex.re_add_im (φ 0)] at hcomb
  exact hcomb.congr' (Eventually.mono self_mem_nhdsWithin fun σ hσ ↦
    (integral_ofReal_mul_schwartz_split (contDiff_gaussianDelta σ).continuous
      (integrable_gaussianDelta hσ.ne') φ).symm)

/-- Weak Dirac-doublet convergence on complex Schwartz space `𝓢(ℝ, ℂ)`. -/
theorem tendsto_integral_gaussianDoublet_schwartz (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun σ : ℝ ↦ ∫ t : ℝ, (gaussianDoublet σ t : ℂ) * φ t) (𝓝[>] 0)
      (𝓝 ((∂_{(1 : ℝ)} (TemperedDistribution.delta (0 : ℝ))) φ)) := by
  have hd_re : ∀ t : ℝ, deriv (Complex.reCLM ∘ φ) t = (∂_{(1 : ℝ)} φ t).re := fun t ↦ by
    have hd : HasDerivAt φ (∂_{(1 : ℝ)} φ t) t := by
      simpa [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
        using φ.hasDerivAt t
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd).deriv
  have hd_im : ∀ t : ℝ, deriv (Complex.imCLM ∘ φ) t = (∂_{(1 : ℝ)} φ t).im := fun t ↦ by
    have hd : HasDerivAt φ (∂_{(1 : ℝ)} φ t) t := by
      simpa [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
        using φ.hasDerivAt t
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd).deriv
  have htre := tendsto_integral_gaussianDoublet_mul_of_bounded
    ((Complex.reCLM.contDiff.comp (φ.smooth (⊤ : ℕ∞))).of_le (by simp))
    (fun t ↦ (Complex.abs_re_le_norm (φ t)).trans (φ.norm_le_seminorm ℝ t))
    (fun t ↦ by
      rw [hd_re t]; exact (Complex.abs_re_le_norm _).trans ((∂_{(1 : ℝ)} φ).norm_le_seminorm ℝ t))
  have htim := tendsto_integral_gaussianDoublet_mul_of_bounded
    ((Complex.imCLM.contDiff.comp (φ.smooth (⊤ : ℕ∞))).of_le (by simp))
    (fun t ↦ (Complex.abs_im_le_norm (φ t)).trans (φ.norm_le_seminorm ℝ t))
    (fun t ↦ by
      rw [hd_im t]; exact (Complex.abs_im_le_norm _).trans ((∂_{(1 : ℝ)} φ).norm_le_seminorm ℝ t))
  have hcomb := (Complex.continuous_ofReal.continuousAt.tendsto.comp htre).add
    ((tendsto_const_nhds (x := Complex.I)).mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp htim))
  dsimp only [Function.comp_apply] at hcomb
  have hlim : ((-deriv (Complex.reCLM ∘ φ) 0 : ℝ) : ℂ) +
      Complex.I * ((-deriv (Complex.imCLM ∘ φ) 0 : ℝ) : ℂ) =
      (∂_{(1 : ℝ)} (TemperedDistribution.delta (0 : ℝ))) φ := by
    rw [TemperedDistribution.lineDerivOp_apply_apply, map_neg, TemperedDistribution.delta_apply,
      hd_re 0, hd_im 0]
    push_cast; conv_rhs => rw [← Complex.re_add_im (∂_{(1 : ℝ)} φ 0)]
    ring
  rw [← hlim]
  refine hcomb.congr' (Eventually.of_forall fun σ ↦ ?_)
  have hgd_c : Continuous (gaussianDoublet σ) :=
    ((continuous_id.div_const (σ ^ 2)).neg).mul (contDiff_gaussianDelta σ).continuous
  exact (integral_ofReal_mul_schwartz_split hgd_c (integrable_gaussianDoublet σ) φ).symm

/-- Concrete simulation parameter `σ = 1 / 100` (`0.01`). -/
theorem gaussian_one_hundredth_props :
    (∫ t : ℝ, gaussianDelta (1 / 100) t = 1) ∧
    (∫ t : ℝ, gaussianDoublet (1 / 100) t = 0) ∧
    (∀ t : ℝ, HasDerivAt (gaussianDelta (1 / 100)) (gaussianDoublet (1 / 100) t) t) ∧
    gaussianDelta (1 / 100) 0 = 100 / Real.sqrt (2 * Real.pi) ∧
    gaussianDoublet (1 / 100) 0 = 0 := by
  refine ⟨integral_gaussianDelta (by norm_num), integral_gaussianDoublet (1 / 100),
    fun t ↦ hasDerivAt_gaussianDelta (by norm_num) t, ?_, ?_⟩
  · unfold gaussianDelta; norm_num; ring
  · unfold gaussianDoublet; norm_num

end GaussianApproximation

/-! ### Part 2: Finite-Horizon ITAE + ISO Cost Functional and Box-Constrained PSO -/

section ItaeIsoAndPso

open PaperLib

/-- The unit step function `η(t) = 1` for `0 ≤ t` and `0` for `t < 0`. -/
@[expose] def unitStep (t : ℝ) : ℝ := if 0 ≤ t then 1 else 0

theorem unitStep_def (t : ℝ) : unitStep t = if 0 ≤ t then 1 else 0 := rfl

@[simp, grind =] theorem unitStep_of_nonneg {t : ℝ} (ht : 0 ≤ t) : unitStep t = 1 :=
  ite_eq_left ht

@[simp, grind =] theorem unitStep_of_neg {t : ℝ} (ht : t < 0) : unitStep t = 0 :=
  ite_eq_right (not_le.mpr ht)

theorem unitStep_nonneg (t : ℝ) : 0 ≤ unitStep t := by unfold unitStep; split_ifs <;> norm_num

theorem unitStep_le_one (t : ℝ) : unitStep t ≤ 1 := by unfold unitStep; split_ifs <;> norm_num

theorem monotone_unitStep : Monotone unitStep := fun _ _ h ↦ by
  unfold unitStep; split_ifs <;> linarith

theorem intervalIntegrable_unitStep (a b : ℝ) : IntervalIntegrable unitStep volume a b :=
  monotone_unitStep.intervalIntegrable

/-- Finite-horizon Integral of Time-weighted Absolute Error (ITAE) over `[0, T]`. -/
def itaeHorizon (T : ℝ) (r y : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..T, t * |r t - y t|

/-- Finite-horizon Integral of Squared Overshoot (ISO) over `[0, T]`. -/
def isoHorizon (T : ℝ) (r y : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..T, (max (0 : ℝ) (y t - r t)) ^ 2

/-- Combined finite-horizon ITAE + ISO cost functional `J = ITAE + α · ISO`. -/
def costItaeIso (T α : ℝ) (r y : ℝ → ℝ) : ℝ := itaeHorizon T r y + α * isoHorizon T r y

theorem costItaeIso_eq_integral {T : ℝ} (α : ℝ) {r y : ℝ → ℝ}
    (h1 : IntervalIntegrable (fun t ↦ t * |r t - y t|) volume 0 T)
    (h2 : IntervalIntegrable (fun t ↦ (max (0 : ℝ) (y t - r t)) ^ 2) volume 0 T) :
    costItaeIso T α r y =
      ∫ t in (0 : ℝ)..T, (t * |r t - y t| + α * (max (0 : ℝ) (y t - r t)) ^ 2) := by
  rw [costItaeIso, itaeHorizon, isoHorizon, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add h1 (h2.const_mul α)]

theorem itaeHorizon_nonneg {T : ℝ} (hT : 0 ≤ T) (r y : ℝ → ℝ) : 0 ≤ itaeHorizon T r y :=
  intervalIntegral.integral_nonneg hT fun _ ht ↦ mul_nonneg ht.1 (abs_nonneg _)

theorem isoHorizon_nonneg {T : ℝ} (hT : 0 ≤ T) (r y : ℝ → ℝ) : 0 ≤ isoHorizon T r y :=
  intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _

theorem costItaeIso_nonneg {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α) (r y : ℝ → ℝ) :
    0 ≤ costItaeIso T α r y :=
  add_nonneg (itaeHorizon_nonneg hT r y) (mul_nonneg hα (isoHorizon_nonneg hT r y))

theorem costItaeIso_eq_zero_of_eqOn {T : ℝ} (hT : 0 ≤ T) (α : ℝ) {r y : ℝ → ℝ}
    (heq : EqOn y r (Icc 0 T)) : costItaeIso T α r y = 0 := by
  have hi : itaeHorizon T r y = 0 := by
    unfold itaeHorizon; rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
      rw [uIcc_of_le hT] at ht; simp [heq ht], intervalIntegral.integral_zero]
  have hs : isoHorizon T r y = 0 := by
    unfold isoHorizon; rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
      rw [uIcc_of_le hT] at ht; simp [heq ht], intervalIntegral.integral_zero]
  rw [costItaeIso, hi, hs, mul_zero, add_zero]

theorem itaeHorizon_mono_horizon {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT : T₁ ≤ T₂) {r y : ℝ → ℝ}
    (hint : IntervalIntegrable (fun t ↦ t * |r t - y t|) volume 0 T₂) :
    itaeHorizon T₁ r y ≤ itaeHorizon T₂ r y := by
  have hmem : T₁ ∈ uIcc 0 T₂ := by rw [uIcc_of_le (hT₁.trans hT)]; exact ⟨hT₁, hT⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (uIcc_subset_uIcc_left hmem)) (hint.mono_set (uIcc_subset_uIcc_right hmem))
  have hpos : 0 ≤ ∫ t in T₁..T₂, t * |r t - y t| :=
    intervalIntegral.integral_nonneg hT fun t ht ↦ mul_nonneg (hT₁.trans ht.1) (abs_nonneg _)
  change (∫ t in (0 : ℝ)..T₁, t * |r t - y t|) ≤ ∫ t in (0 : ℝ)..T₂, t * |r t - y t|; linarith

theorem isoHorizon_mono_horizon {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT : T₁ ≤ T₂) {r y : ℝ → ℝ}
    (hint : IntervalIntegrable (fun t ↦ (max (0 : ℝ) (y t - r t)) ^ 2) volume 0 T₂) :
    isoHorizon T₁ r y ≤ isoHorizon T₂ r y := by
  have hmem : T₁ ∈ uIcc 0 T₂ := by rw [uIcc_of_le (hT₁.trans hT)]; exact ⟨hT₁, hT⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (uIcc_subset_uIcc_left hmem)) (hint.mono_set (uIcc_subset_uIcc_right hmem))
  have hpos : 0 ≤ ∫ t in T₁..T₂, (max (0 : ℝ) (y t - r t)) ^ 2 :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
  change (∫ t in (0 : ℝ)..T₁, (max (0 : ℝ) (y t - r t)) ^ 2) ≤
    ∫ t in (0 : ℝ)..T₂, (max (0 : ℝ) (y t - r t)) ^ 2; linarith

theorem costItaeIso_mono_alpha {T α₁ α₂ : ℝ} (hT : 0 ≤ T) (hα : α₁ ≤ α₂) (r y : ℝ → ℝ) :
    costItaeIso T α₁ r y ≤ costItaeIso T α₂ r y := by
  unfold costItaeIso; linarith [mul_le_mul_of_nonneg_right hα (isoHorizon_nonneg hT r y)]

theorem isoHorizon_mono_response {T : ℝ} (hT : 0 ≤ T) {r y₁ y₂ : ℝ → ℝ}
    (hle : ∀ t ∈ Icc 0 T, y₁ t ≤ y₂ t)
    (h1 : IntervalIntegrable (fun t ↦ (max (0 : ℝ) (y₁ t - r t)) ^ 2) volume 0 T)
    (h2 : IntervalIntegrable (fun t ↦ (max (0 : ℝ) (y₂ t - r t)) ^ 2) volume 0 T) :
    isoHorizon T r y₁ ≤ isoHorizon T r y₂ :=
  intervalIntegral.integral_mono_on hT h1 h2 fun t ht ↦
    pow_le_pow_left₀ (le_max_left _ _) (max_le_max_left 0 (sub_le_sub_right (hle t ht) _)) 2

theorem costItaeIso_convex {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α) (r y₁ y₂ : ℝ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hi1 : IntervalIntegrable (fun t ↦ t * |r t - y₁ t|) volume 0 T)
    (hi2 : IntervalIntegrable (fun t ↦ t * |r t - y₂ t|) volume 0 T)
    (hi12 : IntervalIntegrable (fun t ↦ t * |r t - (a * y₁ t + b * y₂ t)|) volume 0 T)
    (hs1 : IntervalIntegrable (fun t ↦ (max (0 : ℝ) (y₁ t - r t)) ^ 2) volume 0 T)
    (hs2 : IntervalIntegrable (fun t ↦ (max (0 : ℝ) (y₂ t - r t)) ^ 2) volume 0 T)
    (hs12 : IntervalIntegrable (fun t ↦ (max (0 : ℝ) (a * y₁ t + b * y₂ t - r t)) ^ 2)
      volume 0 T) :
    costItaeIso T α r (fun t ↦ a * y₁ t + b * y₂ t) ≤
      a * costItaeIso T α r y₁ + b * costItaeIso T α r y₂ := by
  have hitae : itaeHorizon T r (fun t ↦ a * y₁ t + b * y₂ t) ≤
      a * itaeHorizon T r y₁ + b * itaeHorizon T r y₂ := by
    unfold itaeHorizon
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi1.const_mul a) (hi2.const_mul b)]
    refine intervalIntegral.integral_mono_on hT hi12 ((hi1.const_mul a).add (hi2.const_mul b))
      fun t ht ↦ ?_
    have hsplit : r t - (a * y₁ t + b * y₂ t) = a * (r t - y₁ t) + b * (r t - y₂ t) := by
      calc r t - (a * y₁ t + b * y₂ t)
          = (a + b) * r t - (a * y₁ t + b * y₂ t) := by rw [hab, one_mul]
        _ = a * (r t - y₁ t) + b * (r t - y₂ t) := by ring
    have habs : |r t - (a * y₁ t + b * y₂ t)| ≤ a * |r t - y₁ t| + b * |r t - y₂ t| := by
      rw [hsplit]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    nlinarith [ht.1]
  have hiso : isoHorizon T r (fun t ↦ a * y₁ t + b * y₂ t) ≤
      a * isoHorizon T r y₁ + b * isoHorizon T r y₂ := by
    unfold isoHorizon
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hs1.const_mul a) (hs2.const_mul b)]
    refine intervalIntegral.integral_mono_on hT hs12 ((hs1.const_mul a).add (hs2.const_mul b))
      fun t _ ↦ ?_
    set m₁ : ℝ := max 0 (y₁ t - r t); set m₂ : ℝ := max 0 (y₂ t - r t)
    have hlin : a * y₁ t + b * y₂ t - r t = a * (y₁ t - r t) + b * (y₂ t - r t) := by
      calc a * y₁ t + b * y₂ t - r t = a * y₁ t + b * y₂ t - (a + b) * r t := by rw [hab, one_mul]
        _ = a * (y₁ t - r t) + b * (y₂ t - r t) := by ring
    have hmax : max (0 : ℝ) (a * y₁ t + b * y₂ t - r t) ≤ a * m₁ + b * m₂ :=
      max_le (add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _)))
        (hlin ▸ add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))
    have hdiff : a * m₁ ^ 2 + b * m₂ ^ 2 - (a * m₁ + b * m₂) ^ 2 = a * b * (m₁ - m₂) ^ 2 := by
      calc a * m₁ ^ 2 + b * m₂ ^ 2 - (a * m₁ + b * m₂) ^ 2
          = a * (1 - a) * m₁ ^ 2 + b * (1 - b) * m₂ ^ 2 - 2 * a * b * m₁ * m₂ := by ring
        _ = a * b * m₁ ^ 2 + b * a * m₂ ^ 2 - 2 * a * b * m₁ * m₂ := by
            rw [show 1 - a = b by linarith, show 1 - b = a by linarith]
        _ = a * b * (m₁ - m₂) ^ 2 := by ring
    linarith [pow_le_pow_left₀ (le_max_left _ _) hmax 2,
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (m₁ - m₂))]
  unfold costItaeIso; nlinarith

/-- Strict positivity of `itaeHorizon` when continuous `r, y` differ at `t₀ ∈ Ioo 0 T`. -/
theorem itaeHorizon_pos_of_ne {T : ℝ} (hT : 0 < T) {r y : ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) (hne : y t₀ ≠ r t₀) : 0 < itaeHorizon T r y := by
  let f : ℝ → ℝ := fun t ↦ t * |r t - y t|
  have hf_c : ContinuousOn f (Icc 0 T) := continuousOn_id.mul (hr.sub hy).abs
  have hf_int : IntervalIntegrable f volume 0 T := hf_c.intervalIntegrable_of_Icc hT.le
  have hf_pos : 0 < f t₀ := mul_pos ht₀.1 (abs_pos.mpr (sub_ne_zero.mpr hne.symm))
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.mp isOpen_Ioo t₀ ht₀
  obtain ⟨δ₂, hδ₂, hcont⟩ := Metric.continuousAt_iff.mp
    (hf_c.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)) (f t₀ / 2) (half_pos hf_pos)
  let δ : ℝ := min δ₁ δ₂ / 2; have hδ : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
  have hIcc_0T : Icc (t₀ - δ) (t₀ + δ) ⊆ Icc 0 T := Set.Subset.trans (fun t (ht : t ∈ Icc _ _) ↦
    hsub₁ (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hle : δ < δ₁ := (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _)
      constructor <;> linarith [ht.1, ht.2])) Ioo_subset_Icc_self
  have hlow : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), f t₀ / 2 ≤ f t := fun t ht ↦ by
    have hle : δ < δ₂ := (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _)
    have hd := hcont (x := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    rw [Real.dist_eq, abs_lt] at hd; linarith
  have ha0T : t₀ - δ ∈ uIcc 0 T := by
    rw [uIcc_of_le hT.le]; exact hIcc_0T ⟨by linarith, by linarith⟩
  have hb0T : t₀ + δ ∈ uIcc 0 T := by
    rw [uIcc_of_le hT.le]; exact hIcc_0T ⟨by linarith, by linarith⟩
  have h1 := hf_int.mono_set (uIcc_subset_uIcc_left ha0T)
  have h2 : IntervalIntegrable f volume (t₀ - δ) (t₀ + δ) :=
    (hf_c.mono hIcc_0T).intervalIntegrable_of_Icc (by linarith : t₀ - δ ≤ t₀ + δ)
  have h3 := hf_int.mono_set (uIcc_subset_uIcc_right hb0T)
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3
  have ha0 : 0 ≤ t₀ - δ := (hIcc_0T ⟨by linarith, by linarith⟩).1
  have hn1 : 0 ≤ ∫ t in (0 : ℝ)..(t₀ - δ), f t :=
    intervalIntegral.integral_nonneg ha0 fun t ht ↦ mul_nonneg ht.1 (abs_nonneg _)
  have hn3 : 0 ≤ ∫ t in (t₀ + δ)..T, f t :=
    intervalIntegral.integral_nonneg (hIcc_0T ⟨by linarith, by linarith⟩).2 fun t ht ↦
      mul_nonneg (ha0.trans (by linarith [ht.1])) (abs_nonneg _)
  have hmid : (2 * δ) * (f t₀ / 2) ≤ ∫ t in (t₀ - δ)..(t₀ + δ), f t := by
    rw [show (2 * δ) * (f t₀ / 2) = ∫ _ in (t₀ - δ)..(t₀ + δ), (f t₀ / 2) by
      simp only [intervalIntegral.integral_const, smul_eq_mul]; ring]
    exact intervalIntegral.integral_mono_on (by linarith)
      (continuousOn_const.intervalIntegrable_of_Icc (by linarith)) h2 hlow
  change 0 < ∫ t in (0 : ℝ)..T, f t
  linarith [hsplit1, hsplit2, hn1, hn3, hmid, show (0 : ℝ) < (2 * δ) * (f t₀ / 2) by positivity]

/-- General box-constrained PID parameter search space `[0, B]³ ⊂ EuclideanSpace ℝ (Fin 3)`. -/
def pidBox (B : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {K | ∀ i : Fin 3, K i ∈ Set.Icc (0 : ℝ) B}

@[simp, grind =] theorem mem_pidBox_iff {B : ℝ} {K : EuclideanSpace ℝ (Fin 3)} :
    K ∈ pidBox B ↔ ∀ i : Fin 3, 0 ≤ K i ∧ K i ≤ B := Iff.rfl

theorem pidBox_nonempty {B : ℝ} (hB : 0 ≤ B) : (pidBox B).Nonempty :=
  ⟨!₂[0, 0, 0], fun i ↦ by fin_cases i <;> exact ⟨le_rfl, hB⟩⟩

theorem pidBox_isComplete (B : ℝ) : IsComplete (pidBox B) := by
  have heq : pidBox B = ⋂ i : Fin 3, (fun K : EuclideanSpace ℝ (Fin 3) ↦ K i) ⁻¹'
      Set.Icc (0 : ℝ) B := by ext K; simp [pidBox]
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)).isComplete

theorem pidBox_convex (B : ℝ) : Convex ℝ (pidBox B) := fun _ hx _ hy _ _ ha hb hab i ↦
  convex_Icc (0 : ℝ) B (hx i) (hy i) ha hb hab

private lemma pidBoxClamp_ineq {B t y : ℝ} (hB : 0 ≤ B) (hy : y ∈ Set.Icc (0 : ℝ) B) :
    (t - max 0 (min B t)) * (y - max 0 (min B t)) ≤ 0 := by
  rcases le_total t 0 with ht0 | ht0
  · rw [min_eq_right (ht0.trans hB), max_eq_left ht0]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht0) (sub_nonneg.mpr hy.1)
  · rcases le_total t B with htB | htB
    · rw [min_eq_right htB, max_eq_right ht0, sub_self, zero_mul]
    · rw [min_eq_left htB, max_eq_right hB]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr htB) (sub_nonpos.mpr hy.2)

/-- Exact coordinatewise clamping formula for `GameTheory.hilbertProjection` onto `pidBox B`. -/
theorem hilbertProjection_pidBox_eq {B : ℝ} (hB : 0 ≤ B) (z : EuclideanSpace ℝ (Fin 3)) :
    GameTheory.hilbertProjection (pidBox B) (pidBox_nonempty hB)
        (pidBox_isComplete B) (pidBox_convex B) z =
      !₂[max 0 (min B (z 0)), max 0 (min B (z 1)), max 0 (min B (z 2))] := by
  symm; rw [GameTheory.eq_hilbertProjection_iff]
  refine ⟨fun i ↦ ?_, fun y hy ↦ ?_⟩
  · fin_cases i <;> exact ⟨le_max_left _ _, max_le hB (min_le_left _ _)⟩
  · rw [PiLp.inner_apply, Fin.sum_univ_three]
    change (y 0 - max 0 (min B (z 0))) * (z 0 - max 0 (min B (z 0))) +
        (y 1 - max 0 (min B (z 1))) * (z 1 - max 0 (min B (z 1))) +
        (y 2 - max 0 (min B (z 2))) * (z 2 - max 0 (min B (z 2))) ≤ 0
    linarith [pidBoxClamp_ineq hB (t := z 0) (hy 0),
      pidBoxClamp_ineq hB (t := z 1) (hy 1),
      pidBoxClamp_ineq hB (t := z 2) (hy 2)]

/-- Example 1 box-constrained PID parameter search space `[0, 10]³ ⊂ EuclideanSpace ℝ (Fin 3)`
(`ms.tex`, line 886). -/
def pidSearchBox : Set (EuclideanSpace ℝ (Fin 3)) :=
  pidBox 10

@[simp, grind =] theorem mem_pidSearchBox_iff {K : EuclideanSpace ℝ (Fin 3)} :
    K ∈ pidSearchBox ↔ ∀ i : Fin 3, 0 ≤ K i ∧ K i ≤ 10 := Iff.rfl

theorem pidSearchBox_nonempty : pidSearchBox.Nonempty :=
  pidBox_nonempty (by norm_num)

theorem pidSearchBox_isComplete : IsComplete pidSearchBox :=
  pidBox_isComplete 10

theorem pidSearchBox_convex : Convex ℝ pidSearchBox :=
  pidBox_convex 10

/-- Exact coordinatewise clamping formula for `GameTheory.hilbertProjection` onto
`pidSearchBox`. -/
theorem hilbertProjection_pidSearchBox_eq (z : EuclideanSpace ℝ (Fin 3)) :
    GameTheory.hilbertProjection pidSearchBox pidSearchBox_nonempty
        pidSearchBox_isComplete pidSearchBox_convex z =
      !₂[max 0 (min 10 (z 0)), max 0 (min 10 (z 1)), max 0 (min 10 (z 2))] :=
  hilbertProjection_pidBox_eq (by norm_num) z

/-- Example 2 box-constrained PID parameter search space `[0, 100]³ ⊂ EuclideanSpace ℝ (Fin 3)`
(`ms.tex`, lines 1097, 1205). -/
def ex2PidSearchBox : Set (EuclideanSpace ℝ (Fin 3)) :=
  pidBox 100

@[simp, grind =] theorem mem_ex2PidSearchBox_iff {K : EuclideanSpace ℝ (Fin 3)} :
    K ∈ ex2PidSearchBox ↔ ∀ i : Fin 3, 0 ≤ K i ∧ K i ≤ 100 := Iff.rfl

theorem ex2PidSearchBox_nonempty : ex2PidSearchBox.Nonempty :=
  pidBox_nonempty (by norm_num)

theorem ex2PidSearchBox_isComplete : IsComplete ex2PidSearchBox :=
  pidBox_isComplete 100

theorem ex2PidSearchBox_convex : Convex ℝ ex2PidSearchBox :=
  pidBox_convex 100

/-- Exact coordinatewise clamping formula for `GameTheory.hilbertProjection` onto
`ex2PidSearchBox`. -/
theorem hilbertProjection_ex2PidSearchBox_eq (z : EuclideanSpace ℝ (Fin 3)) :
    GameTheory.hilbertProjection ex2PidSearchBox ex2PidSearchBox_nonempty
        ex2PidSearchBox_isComplete ex2PidSearchBox_convex z =
      !₂[max 0 (min 100 (z 0)), max 0 (min 100 (z 1)), max 0 (min 100 (z 2))] :=
  hilbertProjection_pidBox_eq (by norm_num) z

/-- Closed-loop PID tuning gains `(2.4, 4.0, 0.25)` in Example 1 (`ms.tex`, line 862). -/
def ex1ClosedLoopGains : EuclideanSpace ℝ (Fin 3) := !₂[12 / 5, 4, 1 / 4]

/-- PSO-tuned PID gains `(3.72, 10.0, 0)` in Example 1 (`ms.tex`, line 884). -/
def ex1PsoGains : EuclideanSpace ℝ (Fin 3) := !₂[93 / 25, 10, 0]

/-- PSO-tuned PID gains `(13.5927, 65.1469, 0.0)` in Example 2
(`ms.tex`, lines 1095, 1104, 1128). -/
def ex2PsoGains : EuclideanSpace ℝ (Fin 3) := !₂[135927 / 10000, 651469 / 10000, 0]

theorem ex1ClosedLoopGains_mem : ex1ClosedLoopGains ∈ pidSearchBox := by
  intro i; fin_cases i <;> simp [ex1ClosedLoopGains] <;> norm_num

theorem ex1PsoGains_mem : ex1PsoGains ∈ pidSearchBox := by
  intro i; fin_cases i <;> simp [ex1PsoGains]; norm_num

theorem ex2PsoGains_mem : ex2PsoGains ∈ ex2PidSearchBox := by
  intro i; fin_cases i <;> simp [ex2PsoGains] <;> norm_num

/-- Hilbert-projected PSO trajectory on Example 1's `pidSearchBox = [0, 10]³`. -/
def pidSwarmTrajectory {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (c : ParticleSwarm.SwarmCoeffs ι)
    (X₀ V₀ : ι → EuclideanSpace ℝ (Fin 3)) :
    ℕ → ParticleSwarm.SwarmState ι (EuclideanSpace ℝ (Fin 3)) :=
  ParticleSwarm.hilbertSwarmTrajectory f pidSearchBox pidSearchBox_nonempty
    pidSearchBox_isComplete pidSearchBox_convex c X₀ V₀

/-- Global-best objective value along `pidSwarmTrajectory`. -/
def pidSwarmBestVal {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (c : ParticleSwarm.SwarmCoeffs ι)
    (X₀ V₀ : ι → EuclideanSpace ℝ (Fin 3)) (k : ℕ) : ℝ :=
  ParticleSwarm.swarmBestVal f
    (GameTheory.hilbertProjection pidSearchBox pidSearchBox_nonempty
      pidSearchBox_isComplete pidSearchBox_convex)
    c X₀ V₀ k

theorem pidSwarmTrajectory_pos_mem_succ {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (c : ParticleSwarm.SwarmCoeffs ι)
    (X₀ V₀ : ι → EuclideanSpace ℝ (Fin 3)) (k : ℕ) (i : ι) :
    (pidSwarmTrajectory f c X₀ V₀ (k + 1)).pos i ∈ pidSearchBox :=
  ParticleSwarm.hilbertSwarmTrajectory_pos_mem_succ f pidSearchBox_nonempty
    pidSearchBox_isComplete pidSearchBox_convex c X₀ V₀ k i

theorem pidSwarmTrajectory_pos_mem {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (c : ParticleSwarm.SwarmCoeffs ι)
    {X₀ : ι → EuclideanSpace ℝ (Fin 3)} (hX₀ : ∀ i, X₀ i ∈ pidSearchBox)
    (V₀ : ι → EuclideanSpace ℝ (Fin 3)) (k : ℕ) (i : ι) :
    (pidSwarmTrajectory f c X₀ V₀ k).pos i ∈ pidSearchBox :=
  ParticleSwarm.hilbertSwarmTrajectory_pos_mem f pidSearchBox_nonempty
    pidSearchBox_isComplete pidSearchBox_convex c hX₀ V₀ k i

theorem pidSwarmBestVal_antitone {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (c : ParticleSwarm.SwarmCoeffs ι)
    (X₀ V₀ : ι → EuclideanSpace ℝ (Fin 3)) :
    Antitone (pidSwarmBestVal f c X₀ V₀) :=
  ParticleSwarm.swarmBestVal_antitone f _ c X₀ V₀

/-- Hilbert-projected PSO trajectory on Example 2's `ex2PidSearchBox = [0, 100]³`. -/
def ex2PidSwarmTrajectory {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (c : ParticleSwarm.SwarmCoeffs ι)
    (X₀ V₀ : ι → EuclideanSpace ℝ (Fin 3)) :
    ℕ → ParticleSwarm.SwarmState ι (EuclideanSpace ℝ (Fin 3)) :=
  ParticleSwarm.hilbertSwarmTrajectory f ex2PidSearchBox ex2PidSearchBox_nonempty
    ex2PidSearchBox_isComplete ex2PidSearchBox_convex c X₀ V₀

/-- Global-best objective value along `ex2PidSwarmTrajectory`. -/
def ex2PidSwarmBestVal {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (c : ParticleSwarm.SwarmCoeffs ι)
    (X₀ V₀ : ι → EuclideanSpace ℝ (Fin 3)) (k : ℕ) : ℝ :=
  ParticleSwarm.swarmBestVal f
    (GameTheory.hilbertProjection ex2PidSearchBox ex2PidSearchBox_nonempty
      ex2PidSearchBox_isComplete ex2PidSearchBox_convex)
    c X₀ V₀ k

theorem ex2PidSwarmTrajectory_pos_mem_succ {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (c : ParticleSwarm.SwarmCoeffs ι)
    (X₀ V₀ : ι → EuclideanSpace ℝ (Fin 3)) (k : ℕ) (i : ι) :
    (ex2PidSwarmTrajectory f c X₀ V₀ (k + 1)).pos i ∈ ex2PidSearchBox :=
  ParticleSwarm.hilbertSwarmTrajectory_pos_mem_succ f ex2PidSearchBox_nonempty
    ex2PidSearchBox_isComplete ex2PidSearchBox_convex c X₀ V₀ k i

theorem ex2PidSwarmTrajectory_pos_mem {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (c : ParticleSwarm.SwarmCoeffs ι)
    {X₀ : ι → EuclideanSpace ℝ (Fin 3)} (hX₀ : ∀ i, X₀ i ∈ ex2PidSearchBox)
    (V₀ : ι → EuclideanSpace ℝ (Fin 3)) (k : ℕ) (i : ι) :
    (ex2PidSwarmTrajectory f c X₀ V₀ k).pos i ∈ ex2PidSearchBox :=
  ParticleSwarm.hilbertSwarmTrajectory_pos_mem f ex2PidSearchBox_nonempty
    ex2PidSearchBox_isComplete ex2PidSearchBox_convex c hX₀ V₀ k i

theorem ex2PidSwarmBestVal_antitone {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (c : ParticleSwarm.SwarmCoeffs ι)
    (X₀ V₀ : ι → EuclideanSpace ℝ (Fin 3)) :
    Antitone (ex2PidSwarmBestVal f c X₀ V₀) :=
  ParticleSwarm.swarmBestVal_antitone f _ c X₀ V₀

/-- Concrete 30-particle admissible coefficient schedule for PID tuning. -/
def pidSwarmSampleCoeffs : ParticleSwarm.SwarmCoeffs (Fin 30) where
  inertia _ := 1 / 2
  cognitive := 3 / 2
  social := 2
  cogRand _ i := ((i : ℕ) : ℝ) / 30
  socRand _ i := (1 + ((i : ℕ) : ℝ)) / 31

theorem hasAdmissibleCoeffs_pidSwarmSampleCoeffs :
    ParticleSwarm.HasAdmissibleCoeffs pidSwarmSampleCoeffs := by
  refine ⟨fun _ ↦ ⟨by norm_num [pidSwarmSampleCoeffs], by norm_num [pidSwarmSampleCoeffs]⟩,
    by norm_num [pidSwarmSampleCoeffs], by norm_num [pidSwarmSampleCoeffs],
    fun _ i ↦ ⟨by change 0 ≤ ((i : ℕ) : ℝ) / 30; positivity, ?_⟩,
    fun _ i ↦ ⟨by change 0 ≤ (1 + ((i : ℕ) : ℝ)) / 31; positivity, ?_⟩⟩
  · change ((i : ℕ) : ℝ) / 30 ≤ 1
    have hi : ((i : ℕ) : ℝ) ≤ 30 := by exact_mod_cast i.isLt.le
    linarith
  · change (1 + ((i : ℕ) : ℝ)) / 31 ≤ 1
    have hi : ((i : ℕ) : ℝ) + 1 ≤ 31 := by
      exact_mod_cast (Nat.succ_le_of_lt i.isLt).trans (by decide : 30 ≤ 31)
    linarith

/-- Concrete 30-particle initial grid inside Example 1's `pidSearchBox = [0, 10]³`. -/
def pidSwarmSampleX0 : Fin 30 → EuclideanSpace ℝ (Fin 3) :=
  fun i ↦ !₂[((i : ℕ) : ℝ) / 3, 1 + ((i : ℕ) : ℝ) / 4, ((i : ℕ) : ℝ) / 6]

theorem pidSwarmSampleX0_mem (i : Fin 30) : pidSwarmSampleX0 i ∈ pidSearchBox := by
  have hi : ((i : ℕ) : ℝ) ≤ 29 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  intro j; fin_cases j <;> simp [pidSwarmSampleX0] <;> constructor <;> linarith

/-- Concrete 30-particle initial grid inside Example 2's `ex2PidSearchBox = [0, 100]³`. -/
def ex2PidSwarmSampleX0 : Fin 30 → EuclideanSpace ℝ (Fin 3) :=
  fun i ↦ !₂[3 * ((i : ℕ) : ℝ), 1 + 3 * ((i : ℕ) : ℝ), 2 * ((i : ℕ) : ℝ)]

theorem ex2PidSwarmSampleX0_mem (i : Fin 30) : ex2PidSwarmSampleX0 i ∈ ex2PidSearchBox := by
  have hi : ((i : ℕ) : ℝ) ≤ 29 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  intro j; fin_cases j
  · exact ⟨by simp [ex2PidSwarmSampleX0], by simp [ex2PidSwarmSampleX0]; linarith⟩
  · exact ⟨by dsimp [ex2PidSwarmSampleX0]; positivity, by simp [ex2PidSwarmSampleX0]; linarith⟩
  · exact ⟨by simp [ex2PidSwarmSampleX0], by simp [ex2PidSwarmSampleX0]; linarith⟩

/-- Feasibility, monotone descent, and stopping at iteration `5` for swarm size `30`
with ITAE + ISO objective on Example 1's `[0, 10]³` (`ms.tex`, lines 884–886). -/
theorem pidSwarm_costItaeIso_thirty_witness (T α : ℝ)
    (resp : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (V₀ : Fin 30 → EuclideanSpace ℝ (Fin 3))
    (k : ℕ) (i : Fin 30) :
    let obj : EuclideanSpace ℝ (Fin 3) → ℝ := fun K ↦ costItaeIso T α unitStep (resp K)
    (pidSwarmTrajectory obj pidSwarmSampleCoeffs pidSwarmSampleX0 V₀ k).pos i ∈ pidSearchBox ∧
    Antitone (pidSwarmBestVal obj pidSwarmSampleCoeffs pidSwarmSampleX0 V₀) ∧
    ParticleSwarm.IsTerminated 5 5
      (pidSwarmBestVal obj pidSwarmSampleCoeffs pidSwarmSampleX0 V₀) 5 :=
  ⟨pidSwarmTrajectory_pos_mem _ pidSwarmSampleCoeffs pidSwarmSampleX0_mem V₀ k i,
    pidSwarmBestVal_antitone _ pidSwarmSampleCoeffs pidSwarmSampleX0 V₀,
    ParticleSwarm.isTerminated_self 5 5 _⟩

/-- Feasibility, monotone descent, and stopping at iteration `10` for swarm size `30`
with ITAE + ISO objective on Example 2's `[0, 100]³` (`ms.tex`, lines 1095–1097, 1202–1207). -/
theorem ex2PidSwarm_costItaeIso_thirty_witness (T α : ℝ)
    (resp : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (V₀ : Fin 30 → EuclideanSpace ℝ (Fin 3))
    (k : ℕ) (i : Fin 30) :
    let obj : EuclideanSpace ℝ (Fin 3) → ℝ := fun K ↦ costItaeIso T α unitStep (resp K)
    (ex2PidSwarmTrajectory obj pidSwarmSampleCoeffs ex2PidSwarmSampleX0 V₀ k).pos i ∈
      ex2PidSearchBox ∧
    Antitone (ex2PidSwarmBestVal obj pidSwarmSampleCoeffs ex2PidSwarmSampleX0 V₀) ∧
    ParticleSwarm.IsTerminated 5 10
      (ex2PidSwarmBestVal obj pidSwarmSampleCoeffs ex2PidSwarmSampleX0 V₀) 10 :=
  ⟨ex2PidSwarmTrajectory_pos_mem _ pidSwarmSampleCoeffs ex2PidSwarmSampleX0_mem V₀ k i,
    ex2PidSwarmBestVal_antitone _ pidSwarmSampleCoeffs ex2PidSwarmSampleX0 V₀,
    ParticleSwarm.isTerminated_self 5 10 _⟩

end ItaeIsoAndPso

end Papers.arxiv_2501_00820
