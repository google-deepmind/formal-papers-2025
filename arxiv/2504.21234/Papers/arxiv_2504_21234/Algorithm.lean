module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyao Cui, Qunsong Zeng, Zhanwei Wang,
   Kaibin Huang, "Realizing Quantum Wireless Sensing Without Extra Reference Sources:
   Architecture, Algorithm, and Sensitivity Maximization", arXiv:2504.21234 (v2),
   https://arxiv.org/abs/2504.21234. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2504_21234.Defs
public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import PaperLib.InformationTheory.FisherInformation.Multivariate.CramerRao
public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Self-Heterodyne Quantum Wireless Sensing: Two-Stage NLS Algorithm and CRLB Analysis

Formalizes Section IV and Appendix A of Cui, Zeng, Wang, and Huang (`arXiv:2504.21234v2`),
covering the NLS formulation `(eq:P0)`, optimal amplitude `(eq:h_opt)`, compressed objective
`(eq:P1)`, double-angle identity + sign erratum in `(1063)–(1067)`, Riemann–Lebesgue asymptotics
`(eq:approx)`, coarse equivalence `(eq:P2)` ↔ `(eq:P3)` via `(eq:phi)`, Newton refinement
`(eq:Newton)`, multi-target extensions `(eq:ybar2)–(eq:P0)`, the $3 \times 3$ self-heterodyne FIM
`(eq:FIM)`, Proposition 1 asymptotic delay CRLB, Cramér–Rao Loewner connection, and efficiency.
-/

public section

namespace Papers.arxiv_2504_21234

open Filter MeasureTheory
open scoped ENNReal Topology FourierTransform Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### Section IV-A & IV-B: NLS Formulation, Compression, and Double-Angle Asymptotics -/

/-- Nonlinear least-squares objective in `(eq:P0)`. -/
noncomputable def nlsObjective (ybar ϱ : ℝ → ℝ) (T h ω φ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (ybar t - ϱ t * h * Real.cos (ω * t + φ)) ^ 2

lemma nlsObjective_def (ybar ϱ : ℝ → ℝ) (T h ω φ : ℝ) : nlsObjective ybar ϱ T h ω φ =
    ∫ t in (0 : ℝ)..T, (ybar t - ϱ t * h * Real.cos (ω * t + φ)) ^ 2 := by rfl

/-- Optimal nuisance amplitude $\hat{h}(\hat{\omega}, \hat{\varphi})$ from `(eq:h_opt)`. -/
noncomputable def optAmplitude (ybar ϱ : ℝ → ℝ) (T ω φ : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.cos (ω * t + φ)) /
    (∫ t in (0 : ℝ)..T, (ϱ t * Real.cos (ω * t + φ)) ^ 2)

lemma optAmplitude_def (ybar ϱ : ℝ → ℝ) (T ω φ : ℝ) : optAmplitude ybar ϱ T ω φ =
    (∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.cos (ω * t + φ)) /
      (∫ t in (0 : ℝ)..T, (ϱ t * Real.cos (ω * t + φ)) ^ 2) := by rfl

/-- Compressed NLS objective $Q(\hat{\omega}, \hat{\varphi})$ from `(eq:P1)`. -/
noncomputable def compressedObjectiveQ (ybar ϱ : ℝ → ℝ) (T ω φ : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.cos (ω * t + φ)) ^ 2 /
    (∫ t in (0 : ℝ)..T, (ϱ t * Real.cos (ω * t + φ)) ^ 2)

lemma compressedObjectiveQ_def (ybar ϱ : ℝ → ℝ) (T ω φ : ℝ) : compressedObjectiveQ ybar ϱ T ω φ =
    (∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.cos (ω * t + φ)) ^ 2 /
      (∫ t in (0 : ℝ)..T, (ϱ t * Real.cos (ω * t + φ)) ^ 2) := by rfl

/-- Exact completing-the-square identity for `nlsObjective` with respect to `h`. -/
theorem nlsObjective_eq_completing_square (ybar ϱ : ℝ → ℝ) (T h ω φ : ℝ)
    (hy2 : IntervalIntegrable (fun t ↦ ybar t ^ 2) volume 0 T)
    (hs2 : IntervalIntegrable (fun t ↦ (ϱ t * Real.cos (ω * t + φ)) ^ 2) volume 0 T)
    (hys : IntervalIntegrable (fun t ↦ ybar t * ϱ t * Real.cos (ω * t + φ)) volume 0 T)
    (hden : ∫ t in (0 : ℝ)..T, (ϱ t * Real.cos (ω * t + φ)) ^ 2 ≠ 0) :
    nlsObjective ybar ϱ T h ω φ =
      (∫ t in (0 : ℝ)..T, ybar t ^ 2) - compressedObjectiveQ ybar ϱ T ω φ +
        (∫ t in (0 : ℝ)..T, (ϱ t * Real.cos (ω * t + φ)) ^ 2) *
          (h - optAmplitude ybar ϱ T ω φ) ^ 2 := by
  have hexp : (fun t ↦ (ybar t - ϱ t * h * Real.cos (ω * t + φ)) ^ 2) = fun t ↦ ybar t ^ 2 -
      2 * h * (ybar t * ϱ t * Real.cos (ω * t + φ)) + h ^ 2 * (ϱ t * Real.cos (ω * t + φ)) ^ 2 :=
    funext fun t ↦ by ring
  rw [nlsObjective_def, hexp,
    intervalIntegral.integral_add (hy2.sub (hys.const_mul (2 * h))) (hs2.const_mul (h ^ 2)),
    intervalIntegral.integral_sub hy2 (hys.const_mul (2 * h)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    compressedObjectiveQ_def, optAmplitude_def]
  set I0 := ∫ t in (0 : ℝ)..T, ybar t ^ 2
  set I1 := ∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.cos (ω * t + φ)
  set I2 := ∫ t in (0 : ℝ)..T, (ϱ t * Real.cos (ω * t + φ)) ^ 2
  have hden' : I2 ≠ 0 := hden
  field_simp; ring

/-- Global quadratic optimality of `optAmplitude` in `(eq:P0)` → `(eq:P1)`. -/
theorem nlsObjective_quadratic_min (ybar ϱ : ℝ → ℝ) (T h ω φ : ℝ)
    (hy2 : IntervalIntegrable (fun t ↦ ybar t ^ 2) volume 0 T)
    (hs2 : IntervalIntegrable (fun t ↦ (ϱ t * Real.cos (ω * t + φ)) ^ 2) volume 0 T)
    (hys : IntervalIntegrable (fun t ↦ ybar t * ϱ t * Real.cos (ω * t + φ)) volume 0 T)
    (hden : 0 < ∫ t in (0 : ℝ)..T, (ϱ t * Real.cos (ω * t + φ)) ^ 2) :
    nlsObjective ybar ϱ T (optAmplitude ybar ϱ T ω φ) ω φ =
        (∫ t in (0 : ℝ)..T, ybar t ^ 2) - compressedObjectiveQ ybar ϱ T ω φ ∧
      nlsObjective ybar ϱ T (optAmplitude ybar ϱ T ω φ) ω φ ≤
        nlsObjective ybar ϱ T h ω φ ∧
      (h ≠ optAmplitude ybar ϱ T ω φ →
        nlsObjective ybar ϱ T (optAmplitude ybar ϱ T ω φ) ω φ <
          nlsObjective ybar ϱ T h ω φ) := by
  have hmin := nlsObjective_eq_completing_square ybar ϱ T
    (optAmplitude ybar ϱ T ω φ) ω φ hy2 hs2 hys hden.ne'
  have hval := nlsObjective_eq_completing_square ybar ϱ T h ω φ hy2 hs2 hys hden.ne'
  simp only [sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at hmin
  refine ⟨hmin, ?_, fun hne ↦ ?_⟩
  · rw [hmin, hval]; exact le_add_of_nonneg_right (mul_nonneg hden.le (sq_nonneg _))
  · rw [hmin, hval]
    exact lt_add_of_pos_right _ (mul_pos hden (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))

private lemma intervalIntegrable_mul_cos {g : ℝ → ℝ} {a b ω φ : ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t ↦ g t * Real.cos (ω * t + φ)) volume a b :=
  hg.mul_continuousOn (Real.continuous_cos.comp (by fun_prop)).continuousOn

private lemma intervalIntegrable_mul_sin {g : ℝ → ℝ} {a b ω φ : ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t ↦ g t * Real.sin (ω * t + φ)) volume a b :=
  hg.mul_continuousOn (Real.continuous_sin.comp (by fun_prop)).continuousOn

private lemma intervalIntegrable_ofReal {g : ℝ → ℝ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) : IntervalIntegrable (fun t ↦ (g t : ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp hg.1, Complex.ofRealCLM.integrable_comp hg.2⟩

/-- Exact double-angle identity for `∫ t in 0..T, (ϱ t * cos (ω * t + φ)) ^ 2` (correcting the
minus-sign typo in eq. `(1065)`). -/
theorem integral_sq_mul_cos_sq (ϱ : ℝ → ℝ) (T ω φ : ℝ)
    (hϱ : IntervalIntegrable (fun t ↦ ϱ t ^ 2) volume 0 T) :
    ∫ t in (0 : ℝ)..T, (ϱ t * Real.cos (ω * t + φ)) ^ 2 =
      ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ϱ t ^ 2) +
        ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * Real.cos (2 * ω * t + 2 * φ)) := by
  have hpt : (fun t ↦ (ϱ t * Real.cos (ω * t + φ)) ^ 2) = fun t ↦
      (1 / 2 : ℝ) * ϱ t ^ 2 + (1 / 2 : ℝ) * (ϱ t ^ 2 * Real.cos (2 * ω * t + 2 * φ)) :=
    funext fun t ↦ by
      rw [mul_pow, show Real.cos (ω * t + φ) ^ 2 = (1 / 2 : ℝ) + (1 / 2 : ℝ) *
          Real.cos (2 * ω * t + 2 * φ) by
        rw [show 2 * ω * t + 2 * φ = 2 * (ω * t + φ) by ring, Real.cos_two_mul]; ring]
      ring
  rw [hpt, intervalIntegral.integral_add (hϱ.const_mul _)
      ((intervalIntegrable_mul_cos hϱ).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Counterexample to eq. `(1063)–(1067)`: with `ϱ ≡ 1`, `T = π / 4`, `ω = 1`, `φ = 0`, the
exact integral is `π/8 + 1/4` whereas the minus-sign expression evaluates to `π/8 - 1/4`. -/
theorem erratum_coarseCosSq_sign_discrepancy :
    ∃ (ϱ : ℝ → ℝ) (T ω φ : ℝ),
      0 < T ∧ 0 < ω ∧ Continuous ϱ ∧ (∀ t, 0 < ϱ t) ∧
      ∫ t in (0 : ℝ)..T, (ϱ t * Real.cos (ω * t + φ)) ^ 2 ≠
        ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ϱ t ^ 2) -
          ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * Real.cos (2 * ω * t + 2 * φ)) := by
  refine ⟨fun _ ↦ 1, Real.pi / 4, 1, 0, by positivity, one_pos, continuous_const,
    fun _ ↦ one_pos, ?_⟩
  have hid := integral_sq_mul_cos_sq (fun _ ↦ 1) (Real.pi / 4) 1 0 intervalIntegrable_const
  have hcos : ∫ t in (0 : ℝ)..(Real.pi / 4), ((1 : ℝ) ^ 2) * Real.cos (2 * 1 * t + 2 * 0) =
      1 / 2 := by
    have hderiv : ∀ t ∈ Set.uIcc 0 (Real.pi / 4), HasDerivAt (fun x ↦ Real.sin (2 * x) / 2)
        (((1 : ℝ) ^ 2) * Real.cos (2 * 1 * t + 2 * 0)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      have h := ((Real.hasDerivAt_sin (2 * t)).comp t h1).div_const 2
      exact h.congr_deriv (by ring_nf)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (intervalIntegrable_mul_cos intervalIntegrable_const)]
    simp [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  rw [hid, hcos]; linarith

/-! ### Riemann–Lebesgue Asymptotics for Oscillatory Integrals -/

private lemma tendsto_integral_mul_exp_zero_cocompact {g : ℝ → ℝ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) :
    Tendsto (fun ω : ℝ ↦ ∫ t in a..b, (g t : ℂ) * Complex.exp ((ω * t : ℝ) * Complex.I))
      (cocompact ℝ) (𝓝 0) := by
  wlog hab : a ≤ b generalizing a b
  · have hsub := this hg.symm (le_of_not_ge hab)
    have hneg : (fun ω : ℝ ↦ ∫ t in a..b, (g t : ℂ) * Complex.exp ((ω * t : ℝ) * Complex.I)) =
        fun ω ↦ -(∫ t in b..a, (g t : ℂ) * Complex.exp ((ω * t : ℝ) * Complex.I)) :=
      funext fun _ ↦ intervalIntegral.integral_symm _ _
    rw [hneg]; simpa only [neg_zero] using hsub.neg
  let f : ℝ → ℂ := Set.indicator (Set.Ioc a b) (fun t ↦ (g t : ℂ))
  let e : ℝ ≃ₜ ℝ := (Homeomorph.neg ℝ).trans
    (Homeomorph.mulRight₀ (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne'))
  refine ((Real.tendsto_integral_exp_smul_cocompact f).comp
    e.toCocompactMap.cocompact_tendsto').congr fun ω ↦ ?_
  change ∫ v : ℝ, 𝐞 (-(v * e ω)) • f v =
    ∫ t in a..b, (g t : ℂ) * Complex.exp ((ω * t : ℝ) * Complex.I)
  have he_val : e ω = -(ω / (2 * Real.pi)) := by dsimp [e]; ring
  have hint_eq : (fun v : ℝ ↦ 𝐞 (-(v * e ω)) • f v) = Set.indicator (Set.Ioc a b)
      (fun t ↦ (g t : ℂ) * Complex.exp ((ω * t : ℝ) * Complex.I)) := funext fun v ↦ by
    rw [he_val, Circle.smul_def, Real.fourierChar_apply,
      show 2 * Real.pi * -(v * -(ω / (2 * Real.pi))) = ω * v by field_simp [Real.two_pi_pos.ne']]
    by_cases hv : v ∈ Set.Ioc a b
    · simp only [f, Set.indicator_of_mem hv, smul_eq_mul, mul_comm]
    · simp only [f, Set.indicator_of_notMem hv, smul_zero]
  rw [hint_eq, integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hab]

private lemma intervalIntegrable_mul_exp {g : ℝ → ℝ} {a b ω : ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t ↦ (g t : ℂ) * Complex.exp ((ω * t : ℝ) * Complex.I)) volume a b :=
  (intervalIntegrable_ofReal hg).mul_continuousOn (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
      continuous_const)).continuousOn

/-- Riemann–Lebesgue vanishing of `∫ t in a..b, g t * cos (ω * t)` as `|ω| → ∞`. -/
lemma tendsto_integral_mul_cos_zero_cocompact {g : ℝ → ℝ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) :
    Tendsto (fun ω : ℝ ↦ ∫ t in a..b, g t * Real.cos (ω * t)) (cocompact ℝ) (𝓝 0) := by
  refine ((Complex.continuous_re.tendsto 0).comp
    (tendsto_integral_mul_exp_zero_cocompact hg)).congr fun ω ↦ ?_
  dsimp only [Function.comp_apply]
  have hi := intervalIntegral.intervalIntegral_re (intervalIntegrable_mul_exp hg (ω := ω))
  rw [← RCLike.re_to_complex, ← hi]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [RCLike.re_to_complex, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Riemann–Lebesgue vanishing of `∫ t in a..b, g t * sin (ω * t)` as `|ω| → ∞`. -/
lemma tendsto_integral_mul_sin_zero_cocompact {g : ℝ → ℝ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) :
    Tendsto (fun ω : ℝ ↦ ∫ t in a..b, g t * Real.sin (ω * t)) (cocompact ℝ) (𝓝 0) := by
  refine ((Complex.continuous_im.tendsto 0).comp
    (tendsto_integral_mul_exp_zero_cocompact hg)).congr fun ω ↦ ?_
  dsimp only [Function.comp_apply]
  have hi := intervalIntegral.intervalIntegral_im (intervalIntegrable_mul_exp hg (ω := ω))
  rw [← RCLike.im_to_complex, ← hi]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [RCLike.im_to_complex, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Riemann–Lebesgue vanishing of `∫ t in a..b, g t * cos (ω * t + φ)` as `|ω| → ∞`. -/
theorem tendsto_integral_mul_cos_cocompact {g : ℝ → ℝ} {a b : ℝ} (φ : ℝ)
    (hg : IntervalIntegrable g volume a b) :
    Tendsto (fun ω : ℝ ↦ ∫ t in a..b, g t * Real.cos (ω * t + φ)) (cocompact ℝ) (𝓝 0) := by
  have heq : (fun ω : ℝ ↦ ∫ t in a..b, g t * Real.cos (ω * t + φ)) = fun ω : ℝ ↦
      Real.cos φ * (∫ t in a..b, g t * Real.cos (ω * t)) -
        Real.sin φ * (∫ t in a..b, g t * Real.sin (ω * t)) := funext fun ω ↦ by
    have hpt : (fun t ↦ g t * Real.cos (ω * t + φ)) = fun t ↦
        Real.cos φ * (g t * Real.cos (ω * t)) - Real.sin φ * (g t * Real.sin (ω * t)) :=
      funext fun t ↦ by rw [Real.cos_add]; ring
    have hc := (intervalIntegrable_mul_cos (ω := ω) (φ := 0) hg).const_mul (Real.cos φ)
    have hs := (intervalIntegrable_mul_sin (ω := ω) (φ := 0) hg).const_mul (Real.sin φ)
    rw [hpt, intervalIntegral.integral_sub (by simpa using hc) (by simpa using hs),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [heq]
  simpa only [mul_zero, sub_zero] using
    ((tendsto_integral_mul_cos_zero_cocompact hg).const_mul (Real.cos φ)).sub
      ((tendsto_integral_mul_sin_zero_cocompact hg).const_mul (Real.sin φ))

/-- Riemann–Lebesgue vanishing of `∫ t in a..b, g t * sin (ω * t + φ)` as `|ω| → ∞`. -/
theorem tendsto_integral_mul_sin_cocompact {g : ℝ → ℝ} {a b : ℝ} (φ : ℝ)
    (hg : IntervalIntegrable g volume a b) :
    Tendsto (fun ω : ℝ ↦ ∫ t in a..b, g t * Real.sin (ω * t + φ)) (cocompact ℝ) (𝓝 0) := by
  have heq : (fun ω : ℝ ↦ ∫ t in a..b, g t * Real.sin (ω * t + φ)) = fun ω : ℝ ↦
      Real.cos φ * (∫ t in a..b, g t * Real.sin (ω * t)) +
        Real.sin φ * (∫ t in a..b, g t * Real.cos (ω * t)) := funext fun ω ↦ by
    have hpt : (fun t ↦ g t * Real.sin (ω * t + φ)) = fun t ↦
        Real.cos φ * (g t * Real.sin (ω * t)) + Real.sin φ * (g t * Real.cos (ω * t)) :=
      funext fun t ↦ by rw [Real.sin_add]; ring
    have hc := (intervalIntegrable_mul_cos (ω := ω) (φ := 0) hg).const_mul (Real.sin φ)
    have hs := (intervalIntegrable_mul_sin (ω := ω) (φ := 0) hg).const_mul (Real.cos φ)
    rw [hpt, intervalIntegral.integral_add (by simpa using hs) (by simpa using hc),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [heq]
  simpa only [mul_zero, add_zero] using
    ((tendsto_integral_mul_sin_zero_cocompact hg).const_mul (Real.cos φ)).add
      ((tendsto_integral_mul_cos_zero_cocompact hg).const_mul (Real.sin φ))

/-- One-sided (`ω → +∞`) specialization of `tendsto_integral_mul_cos_cocompact`. -/
theorem tendsto_integral_mul_cos_atTop {g : ℝ → ℝ} {a b : ℝ} (φ : ℝ)
    (hg : IntervalIntegrable g volume a b) :
    Tendsto (fun ω : ℝ ↦ ∫ t in a..b, g t * Real.cos (ω * t + φ)) atTop (𝓝 0) :=
  (tendsto_integral_mul_cos_cocompact φ hg).mono_left atTop_le_cocompact

/-- Rigorous justification of `(eq:approx)`: as `|ω| → ∞`, the compressed NLS denominator
converges to `(1 / 2) * ∫_0^T ϱ(t)^2 dt`. -/
theorem tendsto_compressedDenom (ϱ : ℝ → ℝ) (T φ : ℝ)
    (hϱ : IntervalIntegrable (fun t ↦ ϱ t ^ 2) volume 0 T) :
    Tendsto (fun ω : ℝ ↦ ∫ t in (0 : ℝ)..T, (ϱ t * Real.cos (ω * t + φ)) ^ 2)
      (cocompact ℝ) (𝓝 ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ϱ t ^ 2)) := by
  have heq : (fun ω : ℝ ↦ ∫ t in (0 : ℝ)..T, (ϱ t * Real.cos (ω * t + φ)) ^ 2) = fun ω ↦
      ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ϱ t ^ 2) +
        ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * Real.cos (2 * ω * t + 2 * φ)) :=
    funext fun ω ↦ integral_sq_mul_cos_sq ϱ T ω φ hϱ
  rw [heq]
  let e : ℝ ≃ₜ ℝ := Homeomorph.mulRight₀ (2 : ℝ) two_ne_zero
  have hosc : Tendsto (fun ω : ℝ ↦ ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * Real.cos (2 * ω * t + 2 * φ))
      (cocompact ℝ) (𝓝 0) :=
    ((tendsto_integral_mul_cos_cocompact (2 * φ) hϱ).comp
      e.toCocompactMap.cocompact_tendsto').congr fun ω ↦ by
        change ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * Real.cos (e ω * t + 2 * φ) = _
        dsimp [e]; congr 1; ext t; congr 2; ring
  have hc : Tendsto (fun _ : ℝ ↦ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ϱ t ^ 2)
      (cocompact ℝ) (𝓝 ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ϱ t ^ 2)) := tendsto_const_nhds
  simpa only [mul_zero, add_zero] using hc.add (hosc.const_mul (1 / 2 : ℝ))

/-! ### Coarse Estimation Stage `(eq:P2)` ↔ `(eq:P3)`, Newton Step, and Multi-Target Model -/

/-- Coarse estimation objective from `(eq:P2)`. -/
noncomputable def coarseObjectiveP2 (ybar ϱ : ℝ → ℝ) (T ω φ : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.cos (ω * t + φ)) ^ 2

lemma coarseObjectiveP2_def (ybar ϱ : ℝ → ℝ) (T ω φ : ℝ) : coarseObjectiveP2 ybar ϱ T ω φ =
    (∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.cos (ω * t + φ)) ^ 2 := by rfl

/-- Fourier spectrum objective from `(eq:P3)`. -/
noncomputable def coarseSpectrumObj (ybar ϱ : ℝ → ℝ) (T ω : ℝ) : ℝ :=
  ‖∫ t in (0 : ℝ)..T, (ybar t * ϱ t : ℂ) * Complex.exp (Complex.I * (ω * t : ℂ))‖ ^ 2

lemma coarseSpectrumObj_def (ybar ϱ : ℝ → ℝ) (T ω : ℝ) : coarseSpectrumObj ybar ϱ T ω =
    ‖∫ t in (0 : ℝ)..T, (ybar t * ϱ t : ℂ) * Complex.exp (Complex.I * (ω * t : ℂ))‖ ^ 2 := by
  rfl

private lemma coarseObjectiveP2_eq_trig (ybar ϱ : ℝ → ℝ) (T ω φ : ℝ)
    (hyϱ : IntervalIntegrable (fun t ↦ ybar t * ϱ t) volume 0 T) :
    coarseObjectiveP2 ybar ϱ T ω φ =
      ((∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.cos (ω * t)) * Real.cos φ -
        (∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.sin (ω * t)) * Real.sin φ) ^ 2 := by
  have hpt : (fun t ↦ ybar t * ϱ t * Real.cos (ω * t + φ)) = fun t ↦
      Real.cos φ * (ybar t * ϱ t * Real.cos (ω * t)) -
        Real.sin φ * (ybar t * ϱ t * Real.sin (ω * t)) := funext fun t ↦ by
    rw [Real.cos_add]; ring
  have hc := (intervalIntegrable_mul_cos (ω := ω) (φ := 0) hyϱ).const_mul (Real.cos φ)
  have hs := (intervalIntegrable_mul_sin (ω := ω) (φ := 0) hyϱ).const_mul (Real.sin φ)
  rw [coarseObjectiveP2_def, hpt,
    intervalIntegral.integral_sub (by simpa using hc) (by simpa using hs),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring

private lemma coarseSpectrumObj_eq_sum_sq (ybar ϱ : ℝ → ℝ) (T ω : ℝ)
    (hyϱ : IntervalIntegrable (fun t ↦ ybar t * ϱ t) volume 0 T) :
    coarseSpectrumObj ybar ϱ T ω =
      (∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.cos (ω * t)) ^ 2 +
        (∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.sin (ω * t)) ^ 2 := by
  have hc : IntervalIntegrable (fun t ↦ ybar t * ϱ t * Real.cos (ω * t)) volume 0 T := by
    simpa using intervalIntegrable_mul_cos (ω := ω) (φ := 0) hyϱ
  have hs : IntervalIntegrable (fun t ↦ ybar t * ϱ t * Real.sin (ω * t)) volume 0 T := by
    simpa using intervalIntegrable_mul_sin (ω := ω) (φ := 0) hyϱ
  have hsplit : (fun t ↦ (ybar t * ϱ t : ℂ) * Complex.exp (Complex.I * (ω * t : ℂ))) =
      fun t ↦ ((ybar t * ϱ t * Real.cos (ω * t) : ℝ) : ℂ) +
        ((ybar t * ϱ t * Real.sin (ω * t) : ℝ) : ℂ) * Complex.I := funext fun t ↦ by
    rw [mul_comm Complex.I, ← Complex.ofReal_mul, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]; ring
  rw [coarseSpectrumObj_def, hsplit,
    intervalIntegral.integral_add (intervalIntegrable_ofReal hc)
      ((intervalIntegrable_ofReal hs).mul_const Complex.I),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [← sq]

/-- Upper bound `coarseObjectiveP2 ≤ coarseSpectrumObj` for all `φ`. -/
theorem coarseObjectiveP2_le_coarseSpectrumObj (ybar ϱ : ℝ → ℝ) (T ω φ : ℝ)
    (hyϱ : IntervalIntegrable (fun t ↦ ybar t * ϱ t) volume 0 T) :
    coarseObjectiveP2 ybar ϱ T ω φ ≤ coarseSpectrumObj ybar ϱ T ω := by
  rw [coarseObjectiveP2_eq_trig ybar ϱ T ω φ hyϱ, coarseSpectrumObj_eq_sum_sq ybar ϱ T ω hyϱ]
  set A := ∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.cos (ω * t)
  set B := ∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.sin (ω * t)
  have hid : (A * Real.cos φ - B * Real.sin φ) ^ 2 + (A * Real.sin φ + B * Real.cos φ) ^ 2 =
      (A ^ 2 + B ^ 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
  rw [Real.cos_sq_add_sin_sq, mul_one] at hid
  linarith [sq_nonneg (A * Real.sin φ + B * Real.cos φ)]

/-- Exact phase-alignment condition `(eq:phi)`: `coarseObjectiveP2 = coarseSpectrumObj` iff
`A * sin φ + B * cos φ = 0`. -/
theorem coarseObjectiveP2_eq_coarseSpectrumObj_iff (ybar ϱ : ℝ → ℝ) (T ω φ : ℝ)
    (hyϱ : IntervalIntegrable (fun t ↦ ybar t * ϱ t) volume 0 T) :
    coarseObjectiveP2 ybar ϱ T ω φ = coarseSpectrumObj ybar ϱ T ω ↔
      (∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.cos (ω * t)) * Real.sin φ +
        (∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.sin (ω * t)) * Real.cos φ = 0 := by
  rw [coarseObjectiveP2_eq_trig ybar ϱ T ω φ hyϱ, coarseSpectrumObj_eq_sum_sq ybar ϱ T ω hyϱ]
  set A := ∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.cos (ω * t)
  set B := ∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.sin (ω * t)
  have hid : (A * Real.cos φ - B * Real.sin φ) ^ 2 + (A * Real.sin φ + B * Real.cos φ) ^ 2 =
      (A ^ 2 + B ^ 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
  rw [Real.cos_sq_add_sin_sq, mul_one] at hid
  exact ⟨fun h ↦ sq_eq_zero_iff.mp (by linarith),
    fun h ↦ by rw [h, zero_pow two_ne_zero, add_zero] at hid; exact hid⟩

/-- Existence of an optimal phase `φ` matching `(eq:phi)` (`tan φ = -B / A` whenever `A ≠ 0`)
with `A cos φ - B sin φ ≥ 0`, attaining `coarseSpectrumObj`. -/
theorem exists_phase_attaining_coarseSpectrumObj (ybar ϱ : ℝ → ℝ) (T ω : ℝ)
    (hyϱ : IntervalIntegrable (fun t ↦ ybar t * ϱ t) volume 0 T) :
    ∃ φ : ℝ,
      coarseObjectiveP2 ybar ϱ T ω φ = coarseSpectrumObj ybar ϱ T ω ∧
      0 ≤ (∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.cos (ω * t)) * Real.cos φ -
        (∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.sin (ω * t)) * Real.sin φ ∧
      ((∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.cos (ω * t)) ≠ 0 → Real.tan φ =
        -(∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.sin (ω * t)) /
          (∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.cos (ω * t))) := by
  set A := ∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.cos (ω * t)
  set B := ∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.sin (ω * t)
  set z : ℂ := (A : ℂ) + (B : ℂ) * Complex.I
  let φ : ℝ := -Complex.arg z
  have hmul : z * Complex.exp (Complex.I * (φ : ℂ)) = (‖z‖ : ℂ) := by
    calc z * Complex.exp (Complex.I * (φ : ℂ))
        = (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) *
            Complex.exp (-((Complex.arg z : ℂ) * Complex.I)) := by
          conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
          dsimp [φ]; simp [mul_comm]
      _ = (‖z‖ : ℂ) := by
          rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hre : A * Real.cos φ - B * Real.sin φ = ‖z‖ := by
    have h := congrArg Complex.re hmul
    rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I] at h
    simpa [z, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im] using h
  have him : A * Real.sin φ + B * Real.cos φ = 0 := by
    have h := congrArg Complex.im hmul
    rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I] at h
    simpa [z, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im] using h
  refine ⟨φ, (coarseObjectiveP2_eq_coarseSpectrumObj_iff ybar ϱ T ω φ hyϱ).mpr him,
    hre ▸ norm_nonneg z, fun hA ↦ ?_⟩
  have hcos : Real.cos φ ≠ 0 := fun hc ↦ by
    rw [hc, mul_zero, add_zero, mul_eq_zero] at him
    rcases him with hA0 | hs
    · exact hA hA0
    · have := Real.cos_sq_add_sin_sq φ; rw [hc, hs] at this; norm_num at this
  rw [Real.tan_eq_sin_div_cos, div_eq_iff hcos]; field_simp [hA]; linarith

/-- Explicit `Real.arctan (-B / A)` from `(eq:phi)` attains `coarseSpectrumObj` when `A ≠ 0`. -/
theorem coarseObjectiveP2_arctan_attains (ybar ϱ : ℝ → ℝ) (T ω : ℝ)
    (hyϱ : IntervalIntegrable (fun t ↦ ybar t * ϱ t) volume 0 T)
    (hA : ∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.cos (ω * t) ≠ 0) :
    let A := ∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.cos (ω * t)
    let B := ∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.sin (ω * t)
    coarseObjectiveP2 ybar ϱ T ω (Real.arctan (-B / A)) = coarseSpectrumObj ybar ϱ T ω := by
  dsimp only
  set A := ∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.cos (ω * t)
  set B := ∫ t in (0 : ℝ)..T, ybar t * ϱ t * Real.sin (ω * t)
  rw [coarseObjectiveP2_eq_coarseSpectrumObj_iff ybar ϱ T ω (Real.arctan (-B / A)) hyϱ]
  have hsin : Real.sin (Real.arctan (-B / A)) = (-B / A) * Real.cos (Real.arctan (-B / A)) :=
    (div_eq_iff (Real.cos_arctan_pos _).ne').mp
      (by rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan])
  rw [hsin]; field_simp [hA]; ring

/-- Exact equivalence `(eq:P2)` ↔ `(eq:P3)` via `⨆ φ`. -/
theorem iSup_coarseObjectiveP2_eq_coarseSpectrumObj (ybar ϱ : ℝ → ℝ) (T ω : ℝ)
    (hyϱ : IntervalIntegrable (fun t ↦ ybar t * ϱ t) volume 0 T) :
    ⨆ φ : ℝ, coarseObjectiveP2 ybar ϱ T ω φ = coarseSpectrumObj ybar ϱ T ω := by
  refine le_antisymm
    (ciSup_le fun φ ↦ coarseObjectiveP2_le_coarseSpectrumObj ybar ϱ T ω φ hyϱ) ?_
  obtain ⟨φ₀, hφ₀, _, _⟩ := exists_phase_attaining_coarseSpectrumObj ybar ϱ T ω hyϱ
  exact hφ₀ ▸ le_ciSup ⟨coarseSpectrumObj ybar ϱ T ω, Set.forall_mem_range.mpr
    fun φ ↦ coarseObjectiveP2_le_coarseSpectrumObj ybar ϱ T ω φ hyϱ⟩ φ₀

/-- Gradient $\nabla Q(\hat{\omega}, \hat{\varphi})$ of `compressedObjectiveQ`. -/
noncomputable def compressedObjectiveGrad (ybar ϱ : ℝ → ℝ) (T : ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![deriv (fun ω ↦ compressedObjectiveQ ybar ϱ T ω (p 1)) (p 0),
    deriv (fun φ ↦ compressedObjectiveQ ybar ϱ T (p 0) φ) (p 1)]

lemma compressedObjectiveGrad_def (ybar ϱ : ℝ → ℝ) (T : ℝ) (p : Fin 2 → ℝ) :
    compressedObjectiveGrad ybar ϱ T p =
      ![deriv (fun ω ↦ compressedObjectiveQ ybar ϱ T ω (p 1)) (p 0),
        deriv (fun φ ↦ compressedObjectiveQ ybar ϱ T (p 0) φ) (p 1)] := by rfl

/-- Hessian matrix $\nabla^2 Q(\hat{\omega}, \hat{\varphi})$ used in `(eq:Newton)`. -/
noncomputable def compressedObjectiveHessian (ybar ϱ : ℝ → ℝ) (T : ℝ) (p : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![
    ![deriv (fun ω ↦ deriv (fun ω' ↦ compressedObjectiveQ ybar ϱ T ω' (p 1)) ω) (p 0),
      deriv (fun φ ↦ deriv (fun ω ↦ compressedObjectiveQ ybar ϱ T ω φ) (p 0)) (p 1)],
    ![deriv (fun ω ↦ deriv (fun φ ↦ compressedObjectiveQ ybar ϱ T ω φ) (p 1)) (p 0),
      deriv (fun φ ↦ deriv (fun φ' ↦ compressedObjectiveQ ybar ϱ T (p 0) φ') φ) (p 1)]]

lemma compressedObjectiveHessian_def (ybar ϱ : ℝ → ℝ) (T : ℝ) (p : Fin 2 → ℝ) :
    compressedObjectiveHessian ybar ϱ T p = Matrix.of ![
      ![deriv (fun ω ↦ deriv (fun ω' ↦ compressedObjectiveQ ybar ϱ T ω' (p 1)) ω) (p 0),
        deriv (fun φ ↦ deriv (fun ω ↦ compressedObjectiveQ ybar ϱ T ω φ) (p 0)) (p 1)],
      ![deriv (fun ω ↦ deriv (fun φ ↦ compressedObjectiveQ ybar ϱ T ω φ) (p 1)) (p 0),
        deriv (fun φ ↦ deriv (fun φ' ↦ compressedObjectiveQ ybar ϱ T (p 0) φ') φ) (p 1)]] := by
  rfl

/-- Newton refinement step `p - H(Q)⁻¹ *ᵥ ∇Q(p)` (correcting the `+` sign printed in
`(eq:Newton)` so Newton's step targets stationary points of concave quadratics). -/
noncomputable def newtonRefinementStep (ybar ϱ : ℝ → ℝ) (T : ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  p - (compressedObjectiveHessian ybar ϱ T p)⁻¹ *ᵥ compressedObjectiveGrad ybar ϱ T p

lemma newtonRefinementStep_def (ybar ϱ : ℝ → ℝ) (T : ℝ) (p : Fin 2 → ℝ) :
    newtonRefinementStep ybar ϱ T p =
      p - (compressedObjectiveHessian ybar ϱ T p)⁻¹ *ᵥ compressedObjectiveGrad ybar ϱ T p := by
  rfl

/-- Delay estimate $\hat{\tau} = \hat{\omega} / \alpha + \tau'$ and range estimate
$\hat{L} = \frac{1}{2} c \hat{\tau}$. -/
noncomputable def estimatedDelayFromBeat (s : LfmLink) (ωHat τ' : ℝ) : ℝ :=
  ωHat / s.alpha + τ'

lemma estimatedDelayFromBeat_def (s : LfmLink) (ωHat τ' : ℝ) :
    estimatedDelayFromBeat s ωHat τ' = ωHat / s.alpha + τ' := by rfl

/-- Range estimate $\hat{L} = \frac{1}{2} c \hat{\tau}$ from delay estimate $\hat{\tau}$. -/
noncomputable def estimatedRangeFromDelay (s : LfmLink) (τHat : ℝ) : ℝ :=
  (1 / 2 : ℝ) * s.speedOfLight * τHat

lemma estimatedRangeFromDelay_def (s : LfmLink) (τHat : ℝ) :
    estimatedRangeFromDelay s τHat = (1 / 2 : ℝ) * s.speedOfLight * τHat := by rfl

/-- On `f(p) = c₀ - (1/2) pᵀ A p` (`A.PosDef`), `p - H⁻¹ ∇f(p)` jumps directly to the maximizer
`0`, whereas `p + H⁻¹ ∇f(p) = 2 p` strictly decreases `f` for `p ≠ 0`. -/
theorem newtonStep_concave_quadratic_exact (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosDef)
    (c₀ : ℝ) (p : Fin 2 → ℝ) :
    let f : (Fin 2 → ℝ) → ℝ := fun q ↦ c₀ - (1 / 2 : ℝ) * (q ⬝ᵥ A *ᵥ q)
    let g : Fin 2 → ℝ := -(A *ᵥ p)
    let H : Matrix (Fin 2) (Fin 2) ℝ := -A
    p - H⁻¹ *ᵥ g = 0 ∧ f (p - H⁻¹ *ᵥ g) = c₀ ∧ (p ≠ 0 → f (p + H⁻¹ *ᵥ g) < f p) := by
  dsimp only
  have hunit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hneg : (-A)⁻¹ = -A⁻¹ :=
    Matrix.inv_eq_left_inv (by rw [neg_mul_neg, Matrix.nonsing_inv_mul A hunit])
  have hstep : (-A)⁻¹ *ᵥ (-(A *ᵥ p)) = p := by
    rw [hneg, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec]
  rw [hstep, sub_self]
  refine ⟨rfl, by simp, fun hp ↦ ?_⟩
  have htwo : p + p = (2 : ℝ) • p := by ext i; simp [two_mul]
  rw [htwo, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  linarith [show 0 < p ⬝ᵥ A *ᵥ p by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hp]

/-! ### Section IV-D: Multi-Target Self-Heterodyne Signal and NLS Extension -/

/-- Multi-target optical readout voltage $y(t)$ from `(eq:ybar2)`. -/
noncomputable def multiTargetReadoutVoltage {M : ℕ} (r : RydbergReceiver)
    (s : LfmLink) (Ptx Ωr Δr τ' t : ℝ) (h τ : Fin M → ℝ) (noise : ℝ) : ℝ :=
  piReadout r Ωr Δr + (r.mu34 / r.hbar) * upsilonGain r Ωr Δr *
    (∑ m : Fin M, sensingFieldAmp s Ptx (h m) * Real.cos (selfHetPhaseDiff s (τ m) τ' t)) +
    noise

lemma multiTargetReadoutVoltage_def {M : ℕ} (r : RydbergReceiver)
    (s : LfmLink) (Ptx Ωr Δr τ' t : ℝ) (h τ : Fin M → ℝ) (noise : ℝ) :
    multiTargetReadoutVoltage r s Ptx Ωr Δr τ' t h τ noise =
      piReadout r Ωr Δr + (r.mu34 / r.hbar) * upsilonGain r Ωr Δr *
        (∑ m : Fin M, sensingFieldAmp s Ptx (h m) * Real.cos (selfHetPhaseDiff s (τ m) τ' t)) +
      noise := by rfl

/-- Multi-tone normalized signal from `(1228)`. -/
noncomputable def multiTargetNormalizedSignal {M : ℕ} (ϱ : ℝ → ℝ) (h ω φ : Fin M → ℝ) (t : ℝ) :
    ℝ :=
  ϱ t * ∑ m : Fin M, h m * Real.cos (ω m * t + φ m)

lemma multiTargetNormalizedSignal_def {M : ℕ} (ϱ : ℝ → ℝ) (h ω φ : Fin M → ℝ) (t : ℝ) :
    multiTargetNormalizedSignal ϱ h ω φ t =
      ϱ t * ∑ m : Fin M, h m * Real.cos (ω m * t + φ m) := by rfl

/-- Normalization equivalence between `(eq:ybar2)` and `(1228)`. -/
theorem multiTargetReadoutVoltage_normalized_eq {M : ℕ} (r : RydbergReceiver)
    (s : LfmLink) (Ptx Ωr Δr τ' t : ℝ) (h τ : Fin M → ℝ) (noise : ℝ)
    (hP : 0 ≤ Ptx) (hZ : 0 ≤ s.vacuumImpedance) (hG : 0 ≤ s.txGainTarget)
    (hh : ∀ m, 0 ≤ h m) (hhb : r.hbar ≠ 0)
    (hσ : 0 < totalNoiseSpectralDensity r Ωr Δr) :
    (multiTargetReadoutVoltage r s Ptx Ωr Δr τ' t h τ noise - piReadout r Ωr Δr) /
        Real.sqrt (totalNoiseSpectralDensity r Ωr Δr) =
      multiTargetNormalizedSignal (fun _ ↦ normalizedGain r s Ptx Ωr Δr)
        h (fun m ↦ selfHetBeatFreq s (τ m) τ') (fun m ↦ selfHetPhaseOffset s (τ m) τ') t +
        noise / Real.sqrt (totalNoiseSpectralDensity r Ωr Δr) := by
  have hσs := (Real.sqrt_pos.mpr hσ).ne'
  rw [multiTargetReadoutVoltage_def, multiTargetNormalizedSignal_def, normalizedGain_def]
  have hterm : ∀ m : Fin M,
      sensingFieldAmp s Ptx (h m) * Real.cos (selfHetPhaseDiff s (τ m) τ' t) =
        Real.sqrt (2 * s.vacuumImpedance * Ptx * s.txGainTarget) *
          (h m * Real.cos (selfHetBeatFreq s (τ m) τ' * t +
            selfHetPhaseOffset s (τ m) τ')) := fun m ↦ by
    rw [sensingFieldAmp_def, selfHetPhaseDiff_eq,
      show 2 * s.vacuumImpedance * Ptx * s.txGainTarget * h m ^ 2 =
        (2 * s.vacuumImpedance * Ptx * s.txGainTarget) * h m ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (hh m),
      show -(selfHetBeatFreq s (τ m) τ') * t - selfHetPhaseOffset s (τ m) τ' =
        -(selfHetBeatFreq s (τ m) τ' * t + selfHetPhaseOffset s (τ m) τ') by ring,
      Real.cos_neg]
    ring
  simp_rw [hterm, ← Finset.mul_sum]; field_simp [hhb, hσs]; simp_rw [mul_comm _ t]; ring

/-- Multi-target NLS objective from Section IV-D `(eq:P0)`. -/
noncomputable def multiTargetNLSObjective {M : ℕ} (ybar ϱ : ℝ → ℝ) (T : ℝ)
    (h ω φ : Fin M → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (ybar t - ϱ t * ∑ m : Fin M, h m * Real.cos (ω m * t + φ m)) ^ 2

lemma multiTargetNLSObjective_def {M : ℕ} (ybar ϱ : ℝ → ℝ) (T : ℝ) (h ω φ : Fin M → ℝ) :
    multiTargetNLSObjective ybar ϱ T h ω φ = ∫ t in (0 : ℝ)..T,
      (ybar t - ϱ t * ∑ m : Fin M, h m * Real.cos (ω m * t + φ m)) ^ 2 := by rfl

theorem multiTargetNLSObjective_fin_one (ybar ϱ : ℝ → ℝ) (T : ℝ) (h ω φ : Fin 1 → ℝ) :
    multiTargetNLSObjective ybar ϱ T h ω φ = nlsObjective ybar ϱ T (h 0) (ω 0) (φ 0) := by
  rw [multiTargetNLSObjective_def, nlsObjective_def]
  simp only [Fin.sum_univ_one]
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

/-- Multi-target coarse spectrum objective summing `coarseSpectrumObj` over `m : Fin M`. -/
noncomputable def multiTargetCoarseSpectrumObj {M : ℕ} (ybar ϱ : ℝ → ℝ) (T : ℝ) (ω : Fin M → ℝ) :
    ℝ :=
  ∑ m : Fin M, coarseSpectrumObj ybar ϱ T (ω m)

lemma multiTargetCoarseSpectrumObj_def {M : ℕ} (ybar ϱ : ℝ → ℝ) (T : ℝ) (ω : Fin M → ℝ) :
    multiTargetCoarseSpectrumObj ybar ϱ T ω = ∑ m : Fin M, coarseSpectrumObj ybar ϱ T (ω m) := by
  rfl

lemma multiTargetCoarseSpectrumObj_nonneg {M : ℕ} (ybar ϱ : ℝ → ℝ) (T : ℝ) (ω : Fin M → ℝ) :
    0 ≤ multiTargetCoarseSpectrumObj ybar ϱ T ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem multiTargetCoarseSpectrumObj_fin_one (ybar ϱ : ℝ → ℝ) (T : ℝ) (ω : Fin 1 → ℝ) :
    multiTargetCoarseSpectrumObj ybar ϱ T ω = coarseSpectrumObj ybar ϱ T (ω 0) := by
  simp [multiTargetCoarseSpectrumObj_def]

/-! ### Section IV-C & Appendix A: Fisher Information Matrix and Proposition 1 -/

/-- Instantaneous score derivative $\partial \mu / \partial \kappa_i$ for `(h, ω, φ)`. -/
noncomputable def selfHetScoreComp (ϱ : ℝ → ℝ) (h ω φ : ℝ) (i : Fin 3) (t : ℝ) : ℝ :=
  match i with
  | 0 => ϱ t * Real.cos (ω * t + φ)
  | 1 => -(h * ϱ t * t * Real.sin (ω * t + φ))
  | 2 => -(h * ϱ t * Real.sin (ω * t + φ))

@[simp] lemma selfHetScoreComp_zero (ϱ : ℝ → ℝ) (h ω φ t : ℝ) :
    selfHetScoreComp ϱ h ω φ 0 t = ϱ t * Real.cos (ω * t + φ) := by rfl

@[simp] lemma selfHetScoreComp_one (ϱ : ℝ → ℝ) (h ω φ t : ℝ) :
    selfHetScoreComp ϱ h ω φ 1 t = -(h * ϱ t * t * Real.sin (ω * t + φ)) := by rfl

@[simp] lemma selfHetScoreComp_two (ϱ : ℝ → ℝ) (h ω φ t : ℝ) :
    selfHetScoreComp ϱ h ω φ 2 t = -(h * ϱ t * Real.sin (ω * t + φ)) := by rfl

/-- Exact $3 \times 3$ self-heterodyne Fisher Information Matrix from Appendix A `(eq:FIM)`. -/
noncomputable def selfHetFIM (ϱ : ℝ → ℝ) (T h ω φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * Real.cos (ω * t + φ) ^ 2
    | 1, 1 => h ^ 2 * ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * t ^ 2 * Real.sin (ω * t + φ) ^ 2
    | 2, 2 => h ^ 2 * ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * Real.sin (ω * t + φ) ^ 2
    | 1, 2 => h ^ 2 * ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * t * Real.sin (ω * t + φ) ^ 2
    | 2, 1 => h ^ 2 * ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * t * Real.sin (ω * t + φ) ^ 2
    | 0, 2 => -(h / 2) * ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * Real.sin (2 * ω * t + 2 * φ)
    | 2, 0 => -(h / 2) * ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * Real.sin (2 * ω * t + 2 * φ)
    | 0, 1 => -(h / 2) * ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * t * Real.sin (2 * ω * t + 2 * φ)
    | 1, 0 => -(h / 2) * ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * t * Real.sin (2 * ω * t + 2 * φ)

lemma selfHetFIM_apply (ϱ : ℝ → ℝ) (T h ω φ : ℝ) (i j : Fin 3) :
    selfHetFIM ϱ T h ω φ i j = match i, j with
      | 0, 0 => ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * Real.cos (ω * t + φ) ^ 2
      | 1, 1 => h ^ 2 * ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * t ^ 2 * Real.sin (ω * t + φ) ^ 2
      | 2, 2 => h ^ 2 * ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * Real.sin (ω * t + φ) ^ 2
      | 1, 2 => h ^ 2 * ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * t * Real.sin (ω * t + φ) ^ 2
      | 2, 1 => h ^ 2 * ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * t * Real.sin (ω * t + φ) ^ 2
      | 0, 2 => -(h / 2) * ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * Real.sin (2 * ω * t + 2 * φ)
      | 2, 0 => -(h / 2) * ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * Real.sin (2 * ω * t + 2 * φ)
      | 0, 1 => -(h / 2) * ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * t * Real.sin (2 * ω * t + 2 * φ)
      | 1, 0 => -(h / 2) * ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * t * Real.sin (2 * ω * t + 2 * φ) := by
  rfl

theorem isSymm_selfHetFIM (ϱ : ℝ → ℝ) (T h ω φ : ℝ) : (selfHetFIM ϱ T h ω φ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem isHermitian_selfHetFIM (ϱ : ℝ → ℝ) (T h ω φ : ℝ) : (selfHetFIM ϱ T h ω φ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_selfHetFIM ϱ T h ω φ)

/-- Exact score-Gram representation of `(eq:FIM)`. -/
theorem selfHetFIM_eq_scoreGram (ϱ : ℝ → ℝ) (T h ω φ : ℝ) (i j : Fin 3) :
    selfHetFIM ϱ T h ω φ i j =
      ∫ t in (0 : ℝ)..T, selfHetScoreComp ϱ h ω φ i t * selfHetScoreComp ϱ h ω φ j t := by
  have hsin2 : ∀ t, 2 * Real.sin (ω * t + φ) * Real.cos (ω * t + φ) =
      Real.sin (2 * ω * t + 2 * φ) := fun t ↦ by
    rw [show 2 * ω * t + 2 * φ = 2 * (ω * t + φ) by ring, Real.sin_two_mul]
  have hsc : ∀ (k : Fin 3) (t : ℝ), selfHetScoreComp ϱ h ω φ k t = match k with
      | 0 => ϱ t * Real.cos (ω * t + φ) | 1 => -(h * ϱ t * t * Real.sin (ω * t + φ))
      | 2 => -(h * ϱ t * Real.sin (ω * t + φ)) := fun k t ↦ by fin_cases k <;> rfl
  rw [selfHetFIM_apply]
  fin_cases i <;> fin_cases j <;> simp_rw [hsc]
  · exact intervalIntegral.integral_congr fun t _ ↦ by ring
  all_goals
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by first | (rw [← hsin2]; ring) | ring

private noncomputable def scoreTrig (h ω φ : ℝ) (i : Fin 3) (t : ℝ) : ℝ :=
  match i with
  | 0 => Real.cos (ω * t + φ)
  | 1 => -(h * t * Real.sin (ω * t + φ))
  | 2 => -(h * Real.sin (ω * t + φ))

private lemma intervalIntegrable_scoreGram_prod (ϱ : ℝ → ℝ) (T h ω φ : ℝ)
    (hϱ : IntervalIntegrable (fun t ↦ ϱ t ^ 2) volume 0 T) (i j : Fin 3) :
    IntervalIntegrable
      (fun t ↦ selfHetScoreComp ϱ h ω φ i t * selfHetScoreComp ϱ h ω φ j t) volume 0 T := by
  have hpt : (fun t ↦ selfHetScoreComp ϱ h ω φ i t * selfHetScoreComp ϱ h ω φ j t) =
      fun t ↦ ϱ t ^ 2 * (scoreTrig h ω φ i t * scoreTrig h ω φ j t) := funext fun t ↦ by
    fin_cases i <;> fin_cases j <;> simp [scoreTrig] <;> ring
  have hc : ∀ k : Fin 3, Continuous (scoreTrig h ω φ k) := fun k ↦ by
    fin_cases k
    · change Continuous (fun t ↦ Real.cos (ω * t + φ)); fun_prop
    · change Continuous (fun t ↦ -(h * t * Real.sin (ω * t + φ))); fun_prop
    · change Continuous (fun t ↦ -(h * Real.sin (ω * t + φ))); fun_prop
  rw [hpt]; exact hϱ.mul_continuousOn ((hc i).mul (hc j)).continuousOn

private lemma dotProduct_mulVec_selfHetFIM_eq_integral (ϱ : ℝ → ℝ) (T h ω φ : ℝ)
    (hϱ : IntervalIntegrable (fun t ↦ ϱ t ^ 2) volume 0 T) (x : Fin 3 → ℝ) :
    x ⬝ᵥ (selfHetFIM ϱ T h ω φ *ᵥ x) =
      ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * (x 0 * Real.cos (ω * t + φ) -
        h * (x 1 * t + x 2) * Real.sin (ω * t + φ)) ^ 2 := by
  have hint : ∀ i j : Fin 3, IntervalIntegrable
      (fun t ↦ x i * x j * (selfHetScoreComp ϱ h ω φ i t * selfHetScoreComp ϱ h ω φ j t))
      volume 0 T := fun i j ↦
    (intervalIntegrable_scoreGram_prod ϱ T h ω φ hϱ i j).const_mul (x i * x j)
  calc x ⬝ᵥ (selfHetFIM ϱ T h ω φ *ᵥ x)
      = ∑ i : Fin 3, ∫ t in (0 : ℝ)..T, ∑ j : Fin 3,
          x i * x j * (selfHetScoreComp ϱ h ω φ i t * selfHetScoreComp ϱ h ω φ j t) := by
        simp only [dotProduct, Matrix.mulVec, selfHetFIM_eq_scoreGram, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hstep : ∑ j : Fin 3, x i * ((∫ t in (0 : ℝ)..T,
            selfHetScoreComp ϱ h ω φ i t * selfHetScoreComp ϱ h ω φ j t) * x j) =
            ∑ j : Fin 3, ∫ t in (0 : ℝ)..T,
              x i * x j * (selfHetScoreComp ϱ h ω φ i t * selfHetScoreComp ϱ h ω φ j t) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [mul_left_comm, mul_comm, ← intervalIntegral.integral_const_mul]
        rw [hstep, ← intervalIntegral.integral_finsetSum (fun j _ ↦ hint i j)]
    _ = ∫ t in (0 : ℝ)..T, ∑ i : Fin 3, ∑ j : Fin 3,
          x i * x j * (selfHetScoreComp ϱ h ω φ i t * selfHetScoreComp ϱ h ω φ j t) :=
        (intervalIntegral.integral_finsetSum
          fun i _ ↦ IntervalIntegrable.sum Finset.univ fun j _ ↦ hint i j).symm
    _ = _ := intervalIntegral.integral_congr fun t _ ↦ by
        simp only [Fin.sum_univ_three, selfHetScoreComp_zero, selfHetScoreComp_one,
          selfHetScoreComp_two]; ring

/-- For `0 ≤ T` and square-integrable `ϱ`, `selfHetFIM` is positive semidefinite. -/
theorem posSemidef_selfHetFIM (ϱ : ℝ → ℝ) (T h ω φ : ℝ) (hT : 0 ≤ T)
    (hϱ : IntervalIntegrable (fun t ↦ ϱ t ^ 2) volume 0 T) :
    (selfHetFIM ϱ T h ω φ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_selfHetFIM ϱ T h ω φ)
    fun x ↦ ?_
  rw [star_trivial, dotProduct_mulVec_selfHetFIM_eq_integral ϱ T h ω φ hϱ x]
  exact intervalIntegral.integral_nonneg hT fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma exists_nonzero_open_subinterval_of_continuousOn {ϱ : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hcont : ContinuousOn ϱ (Set.Icc 0 T)) (hne : ∃ t₀ ∈ Set.Icc 0 T, ϱ t₀ ≠ 0) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ T ∧ ∀ t ∈ Set.Ioo a b, ϱ t ≠ 0 := by
  obtain ⟨t₀, ht₀, hϱ0⟩ := hne
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousWithinAt_iff.mp (hcont t₀ ht₀) |ϱ t₀| (abs_pos.mpr hϱ0)
  have hsub : ∀ t ∈ Set.Icc 0 T, |t - t₀| < δ → ϱ t ≠ 0 := fun t ht hd hz ↦ by
    have := hball ht (by simpa [Real.dist_eq] using hd)
    rw [hz, Real.dist_eq, zero_sub, abs_neg] at this; exact lt_irrefl _ this
  rcases eq_or_lt_of_le ht₀.2 with hT0 | hlt
  · refine ⟨max 0 (T - δ / 2), T, le_max_left _ _, max_lt hT (by linarith), le_rfl,
      fun t ⟨ht1, ht2⟩ ↦ hsub t ⟨(le_max_left _ _).trans ht1.le, ht2.le⟩ ?_⟩
    rw [hT0, abs_of_neg (sub_neg.mpr ht2), neg_sub]; linarith [(le_max_right _ _).trans_lt ht1]
  · refine ⟨t₀, min T (t₀ + δ / 2), ht₀.1, lt_min hlt (by linarith), min_le_left _ _,
      fun t ⟨ht1, ht2⟩ ↦ hsub t ⟨ht₀.1.trans ht1.le, ht2.le.trans (min_le_left _ _)⟩ ?_⟩
    rw [abs_of_pos (sub_pos.mpr ht1)]
    exact (sub_lt_iff_lt_add'.mpr (ht2.trans_le (min_le_right _ _))).trans_le (by linarith)

/-- For `0 < T`, `h ≠ 0`, `ω ≠ 0`, and nontrivial continuous `ϱ` on `[0, T]`, `selfHetFIM` is
strictly positive definite. -/
theorem posDef_selfHetFIM (ϱ : ℝ → ℝ) (T h ω φ : ℝ) (hT : 0 < T) (hh : h ≠ 0) (hω : ω ≠ 0)
    (hcont : ContinuousOn ϱ (Set.Icc 0 T)) (hne : ∃ t₀ ∈ Set.Icc 0 T, ϱ t₀ ≠ 0) :
    (selfHetFIM ϱ T h ω φ).PosDef := by
  have hϱ2 := (hcont.pow 2).intervalIntegrable_of_Icc (μ := volume) hT.le
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_selfHetFIM ϱ T h ω φ) fun x hx ↦ ?_
  rw [star_trivial]; by_contra hle
  have hnn : 0 ≤ x ⬝ᵥ (selfHetFIM ϱ T h ω φ *ᵥ x) := by
    rw [dotProduct_mulVec_selfHetFIM_eq_integral ϱ T h ω φ hϱ2 x]
    exact intervalIntegral.integral_nonneg hT.le fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hquad : ∫ t in (0 : ℝ)..T, ϱ t ^ 2 *
      (x 0 * Real.cos (ω * t + φ) - h * (x 1 * t + x 2) * Real.sin (ω * t + φ)) ^ 2 = 0 := by
    rw [← dotProduct_mulVec_selfHetFIM_eq_integral ϱ T h ω φ hϱ2 x]
    exact le_antisymm (not_lt.mp hle) hnn
  let g : ℝ → ℝ := fun t ↦ x 0 * Real.cos (ω * t + φ) - h * (x 1 * t + x 2) * Real.sin (ω * t + φ)
  have hf_cont : ContinuousOn (fun t ↦ ϱ t ^ 2 * g t ^ 2) (Set.Icc 0 T) :=
    (hcont.pow 2).mul ((by dsimp [g]; fun_prop : Continuous g).pow 2).continuousOn
  have hzero_Icc : ∀ t ∈ Set.Icc 0 T, ϱ t ^ 2 * g t ^ 2 = 0 := fun t ht ↦ by
    by_contra hne0
    have hpos_int := intervalIntegral.integral_pos hT hf_cont
      (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      ⟨t, ht, lt_of_le_of_ne (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hne0)⟩
    linarith
  obtain ⟨a, b, ha0, hab, hbT, hϱ_ab⟩ :=
    exists_nonzero_open_subinterval_of_continuousOn hT hcont hne
  have hg_ab : ∀ t ∈ Set.Ioo a b, g t = 0 := fun t ht ↦ by
    rcases mul_eq_zero.mp (hzero_Icc t ⟨ha0.trans ht.1.le, ht.2.le.trans hbT⟩) with h1 | h2
    · exact False.elim (hϱ_ab t ht (sq_eq_zero_iff.mp h1))
    · exact sq_eq_zero_iff.mp h2
  refine hx ?_
  let g' : ℝ → ℝ := fun t ↦ -(x 0 * ω + h * x 1) * Real.sin (ω * t + φ) -
    h * ω * (x 1 * t + x 2) * Real.cos (ω * t + φ)
  let g'' : ℝ → ℝ := fun t ↦ -(x 0 * ω + 2 * h * x 1) * ω * Real.cos (ω * t + φ) +
    h * ω ^ 2 * (x 1 * t + x 2) * Real.sin (ω * t + φ)
  have hu : ∀ t, HasDerivAt (fun u : ℝ ↦ ω * u + φ) ω t := fun t ↦ by
    simpa using ((hasDerivAt_id t).const_mul ω).add_const φ
  have hc_d : ∀ t, HasDerivAt (fun u ↦ Real.cos (ω * u + φ)) (-Real.sin (ω * t + φ) * ω) t :=
    fun t ↦ (hu t).cos
  have hs_d : ∀ t, HasDerivAt (fun u ↦ Real.sin (ω * u + φ)) (Real.cos (ω * t + φ) * ω) t :=
    fun t ↦ (hu t).sin
  have hlin1 : ∀ t, HasDerivAt (fun u ↦ h * (x 1 * u + x 2)) (h * x 1) t := fun t ↦
    ((((hasDerivAt_id t).const_mul (x 1)).add_const (x 2)).const_mul h).congr_deriv (by ring)
  have hlin2 : ∀ t, HasDerivAt (fun u ↦ h * ω * (x 1 * u + x 2)) (h * ω * x 1) t := fun t ↦
    ((((hasDerivAt_id t).const_mul (x 1)).add_const (x 2)).const_mul (h * ω)).congr_deriv
      (by ring)
  have h_ev : ∀ {f f' : ℝ → ℝ}, (∀ t, HasDerivAt f (f' t) t) →
      (∀ t ∈ Set.Ioo a b, f t = 0) → ∀ t ∈ Set.Ioo a b, f' t = 0 := fun {f f'} hd hf t ht ↦ by
    have h0 := Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hf : f =ᶠ[𝓝 t] fun _ ↦ 0)
    rwa [(hd t).deriv, deriv_const] at h0
  have hg'_ab : ∀ t ∈ Set.Ioo a b, g' t = 0 := h_ev
    (fun t ↦ (((hc_d t).const_mul (x 0)).sub ((hlin1 t).mul (hs_d t))).congr_deriv
      (by dsimp [g']; ring)) hg_ab
  have hg''_ab : ∀ t ∈ Set.Ioo a b, g'' t = 0 := h_ev
    (fun t ↦ (((hs_d t).const_mul (-(x 0 * ω + h * x 1))).sub
      ((hlin2 t).mul (hc_d t))).congr_deriv (by dsimp [g'']; ring)) hg'_ab
  let tm : ℝ := (a + b) / 2
  have htm : tm ∈ Set.Ioo a b := ⟨by dsimp [tm]; linarith, by dsimp [tm]; linarith⟩
  have hcos_ex : ∃ t₁ ∈ Set.Ioo a b, Real.cos (ω * t₁ + φ) ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hsin0 : Real.sin (ω * tm + φ) = 0 := by
      have hcd := h_ev hc_d hnone tm htm
      rw [neg_mul, neg_eq_zero, mul_eq_zero] at hcd
      exact hcd.resolve_right hω
    have hcs := Real.cos_sq_add_sin_sq (ω * tm + φ)
    rw [hnone tm htm, hsin0] at hcs; norm_num at hcs
  obtain ⟨t₁, ht₁, hcos_t₁⟩ := hcos_ex
  have hx1 : x 1 = 0 := by
    have heq0 : -2 * ω * h * x 1 * Real.cos (ω * t₁ + φ) = 0 := by
      calc -2 * ω * h * x 1 * Real.cos (ω * t₁ + φ) = g'' t₁ + ω ^ 2 * g t₁ := by
            dsimp [g, g'']; ring
        _ = 0 := by rw [hg''_ab t₁ ht₁, hg_ab t₁ ht₁]; ring
    rcases mul_eq_zero.mp heq0 with hl | hc0
    · rcases mul_eq_zero.mp hl with hl2 | hx10
      · exact False.elim (by
          rcases mul_eq_zero.mp hl2 with h1 | h2
          · exact hω (by linarith)
          · exact hh h2)
      · exact hx10
    · exact False.elim (hcos_t₁ hc0)
  have hg_m : x 0 * Real.cos (ω * tm + φ) - h * x 2 * Real.sin (ω * tm + φ) = 0 := by
    simpa [g, hx1] using hg_ab tm htm
  have hg'_m : x 0 * Real.sin (ω * tm + φ) + h * x 2 * Real.cos (ω * tm + φ) = 0 := by
    have h0 := hg'_ab tm htm
    rw [show g' tm = -ω * (x 0 * Real.sin (ω * tm + φ) + h * x 2 * Real.cos (ω * tm + φ)) by
      dsimp [g']; rw [hx1]; ring, mul_eq_zero] at h0
    exact h0.resolve_left (neg_ne_zero.mpr hω)
  have hsq : x 0 ^ 2 + (h * x 2) ^ 2 = 0 := by
    have hc : (x 0 * Real.cos (ω * tm + φ) - h * x 2 * Real.sin (ω * tm + φ)) ^ 2 +
        (x 0 * Real.sin (ω * tm + φ) + h * x 2 * Real.cos (ω * tm + φ)) ^ 2 =
        (x 0 ^ 2 + (h * x 2) ^ 2) *
          (Real.cos (ω * tm + φ) ^ 2 + Real.sin (ω * tm + φ) ^ 2) := by ring
    rw [hg_m, hg'_m, Real.cos_sq_add_sin_sq, mul_one] at hc; linarith
  have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (h * x 2)]
  have hx2 : x 2 = 0 := by
    have hmul : h * x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (h * x 2)]
    exact (mul_eq_zero.mp hmul).resolve_left hh
  ext i; fin_cases i <;> assumption

/-- Zeroth, first, and second moments $\bar{\varrho}_0, \bar{\varrho}_1, \bar{\varrho}_2$
from Proposition 1. -/
noncomputable def varrhoMoment0 (ϱ : ℝ → ℝ) (T : ℝ) : ℝ := ∫ t in (0 : ℝ)..T, ϱ t ^ 2
lemma varrhoMoment0_def (ϱ : ℝ → ℝ) (T : ℝ) : varrhoMoment0 ϱ T = ∫ t in (0 : ℝ)..T, ϱ t ^ 2 := by
  rfl

/-- First moment $\bar{\varrho}_1 = \int_0^T \varrho^2(t) t\,\mathrm{d}t$ from Proposition 1. -/
noncomputable def varrhoMoment1 (ϱ : ℝ → ℝ) (T : ℝ) : ℝ := ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * t
lemma varrhoMoment1_def (ϱ : ℝ → ℝ) (T : ℝ) :
    varrhoMoment1 ϱ T = ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * t := by rfl

/-- Second moment $\bar{\varrho}_2 = \int_0^T \varrho^2(t) t^2\,\mathrm{d}t$ from Proposition 1. -/
noncomputable def varrhoMoment2 (ϱ : ℝ → ℝ) (T : ℝ) : ℝ := ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * t ^ 2
lemma varrhoMoment2_def (ϱ : ℝ → ℝ) (T : ℝ) :
    varrhoMoment2 ϱ T = ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * t ^ 2 := by rfl

/-- Asymptotic Fisher Information Matrix as $|\omega| \to \infty$ from Appendix A `(1690)`. -/
noncomputable def selfHetAsympFIM (ϱ : ℝ → ℝ) (T h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![(1 / 2 : ℝ) * varrhoMoment0 ϱ T, 0, 0],
    ![0, (h ^ 2 / 2) * varrhoMoment2 ϱ T, (h ^ 2 / 2) * varrhoMoment1 ϱ T],
    ![0, (h ^ 2 / 2) * varrhoMoment1 ϱ T, (h ^ 2 / 2) * varrhoMoment0 ϱ T]]

lemma selfHetAsympFIM_apply (ϱ : ℝ → ℝ) (T h : ℝ) (i j : Fin 3) :
    selfHetAsympFIM ϱ T h i j = match i, j with
      | 0, 0 => (1 / 2 : ℝ) * varrhoMoment0 ϱ T | 1, 1 => (h ^ 2 / 2) * varrhoMoment2 ϱ T
      | 2, 2 => (h ^ 2 / 2) * varrhoMoment0 ϱ T | 1, 2 => (h ^ 2 / 2) * varrhoMoment1 ϱ T
      | 2, 1 => (h ^ 2 / 2) * varrhoMoment1 ϱ T | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> rfl

theorem isSymm_selfHetAsympFIM (ϱ : ℝ → ℝ) (T h : ℝ) : (selfHetAsympFIM ϱ T h).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem isHermitian_selfHetAsympFIM (ϱ : ℝ → ℝ) (T h : ℝ) : (selfHetAsympFIM ϱ T h).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_selfHetAsympFIM ϱ T h)

/-- Entrywise Riemann–Lebesgue convergence of `selfHetFIM` to `selfHetAsympFIM`. -/
theorem tendsto_selfHetFIM (ϱ : ℝ → ℝ) (T h φ : ℝ)
    (hϱ : IntervalIntegrable (fun t ↦ ϱ t ^ 2) volume 0 T) (i j : Fin 3) :
    Tendsto (fun ω : ℝ ↦ selfHetFIM ϱ T h ω φ i j) (cocompact ℝ)
      (𝓝 (selfHetAsympFIM ϱ T h i j)) := by
  have hϱ1 : IntervalIntegrable (fun t ↦ ϱ t ^ 2 * t) volume 0 T :=
    hϱ.mul_continuousOn continuousOn_id
  have hϱ2 : IntervalIntegrable (fun t ↦ ϱ t ^ 2 * t ^ 2) volume 0 T :=
    hϱ.mul_continuousOn (continuous_pow 2).continuousOn
  let e2 : ℝ ≃ₜ ℝ := Homeomorph.mulRight₀ (2 : ℝ) two_ne_zero
  have hcos : ∀ {g : ℝ → ℝ}, IntervalIntegrable g volume 0 T →
      Tendsto (fun ω ↦ ∫ t in (0 : ℝ)..T, g t * Real.cos (2 * ω * t + 2 * φ))
        (cocompact ℝ) (𝓝 0) := fun {g} hg ↦
    ((tendsto_integral_mul_cos_cocompact (2 * φ) hg).comp
      e2.toCocompactMap.cocompact_tendsto').congr fun ω ↦ by
        change ∫ t in (0 : ℝ)..T, g t * Real.cos (e2 ω * t + 2 * φ) = _
        dsimp [e2]; congr 1; ext t; congr 2; ring
  have hsin : ∀ {g : ℝ → ℝ}, IntervalIntegrable g volume 0 T →
      Tendsto (fun ω ↦ ∫ t in (0 : ℝ)..T, g t * Real.sin (2 * ω * t + 2 * φ))
        (cocompact ℝ) (𝓝 0) := fun {g} hg ↦
    ((tendsto_integral_mul_sin_cocompact (2 * φ) hg).comp
      e2.toCocompactMap.cocompact_tendsto').congr fun ω ↦ by
        change ∫ t in (0 : ℝ)..T, g t * Real.sin (e2 ω * t + 2 * φ) = _
        dsimp [e2]; congr 1; ext t; congr 2; ring
  have hsin_lim : ∀ {g : ℝ → ℝ}, IntervalIntegrable g volume 0 T →
      Tendsto (fun ω ↦ h ^ 2 * ∫ t in (0 : ℝ)..T, g t * Real.sin (ω * t + φ) ^ 2)
        (cocompact ℝ) (𝓝 ((h ^ 2 / 2) * ∫ t in (0 : ℝ)..T, g t)) := fun {g} hg ↦ by
    have heq : (fun ω ↦ h ^ 2 * ∫ t in (0 : ℝ)..T, g t * Real.sin (ω * t + φ) ^ 2) =
        fun ω ↦ ((h ^ 2 / 2) * ∫ t in (0 : ℝ)..T, g t) -
          ((h ^ 2 / 2) * ∫ t in (0 : ℝ)..T, g t * Real.cos (2 * ω * t + 2 * φ)) :=
      funext fun ω ↦ by
        have hpt : (fun t ↦ g t * Real.sin (ω * t + φ) ^ 2) = fun t ↦
            (1 / 2 : ℝ) * g t - (1 / 2 : ℝ) * (g t * Real.cos (2 * ω * t + 2 * φ)) :=
          funext fun t ↦ by
            rw [show 2 * ω * t + 2 * φ = 2 * (ω * t + φ) by ring, Real.sin_sq_eq_half_sub]; ring
        rw [hpt, intervalIntegral.integral_sub (hg.const_mul _)
            ((intervalIntegrable_mul_cos hg).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
    rw [heq]
    have hc : Tendsto (fun _ : ℝ ↦ (h ^ 2 / 2) * ∫ t in (0 : ℝ)..T, g t)
        (cocompact ℝ) (𝓝 ((h ^ 2 / 2) * ∫ t in (0 : ℝ)..T, g t)) := tendsto_const_nhds
    simpa only [mul_zero, sub_zero] using hc.sub ((hcos hg).const_mul (h ^ 2 / 2))
  fin_cases i <;> fin_cases j
  · have h00 : (fun ω ↦ ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * Real.cos (ω * t + φ) ^ 2) = fun ω ↦
        ((1 / 2 : ℝ) * varrhoMoment0 ϱ T) +
          ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * Real.cos (2 * ω * t + 2 * φ)) :=
      funext fun ω ↦ by simpa only [varrhoMoment0_def, mul_pow] using
        integral_sq_mul_cos_sq ϱ T ω φ hϱ
    change Tendsto (fun ω ↦ ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * Real.cos (ω * t + φ) ^ 2)
      (cocompact ℝ) (𝓝 ((1 / 2 : ℝ) * varrhoMoment0 ϱ T))
    rw [h00]
    have hc : Tendsto (fun _ : ℝ ↦ (1 / 2 : ℝ) * varrhoMoment0 ϱ T)
        (cocompact ℝ) (𝓝 ((1 / 2 : ℝ) * varrhoMoment0 ϱ T)) := tendsto_const_nhds
    simpa only [mul_zero, add_zero] using hc.add ((hcos hϱ).const_mul (1 / 2))
  · change Tendsto (fun ω ↦ -(h / 2) *
      ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * t * Real.sin (2 * ω * t + 2 * φ)) (cocompact ℝ) (𝓝 0)
    simpa only [mul_zero] using (hsin hϱ1).const_mul (-(h / 2))
  · change Tendsto (fun ω ↦ -(h / 2) * ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * Real.sin (2 * ω * t + 2 * φ))
      (cocompact ℝ) (𝓝 0)
    simpa only [mul_zero] using (hsin hϱ).const_mul (-(h / 2))
  · change Tendsto (fun ω ↦ -(h / 2) *
      ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * t * Real.sin (2 * ω * t + 2 * φ)) (cocompact ℝ) (𝓝 0)
    simpa only [mul_zero] using (hsin hϱ1).const_mul (-(h / 2))
  · change Tendsto (fun ω ↦ h ^ 2 * ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * t ^ 2 * Real.sin (ω * t + φ) ^ 2)
      (cocompact ℝ) (𝓝 ((h ^ 2 / 2) * varrhoMoment2 ϱ T))
    simpa only [varrhoMoment2_def] using hsin_lim hϱ2
  · change Tendsto (fun ω ↦ h ^ 2 * ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * t * Real.sin (ω * t + φ) ^ 2)
      (cocompact ℝ) (𝓝 ((h ^ 2 / 2) * varrhoMoment1 ϱ T))
    simpa only [varrhoMoment1_def] using hsin_lim hϱ1
  · change Tendsto (fun ω ↦ -(h / 2) * ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * Real.sin (2 * ω * t + 2 * φ))
      (cocompact ℝ) (𝓝 0)
    simpa only [mul_zero] using (hsin hϱ).const_mul (-(h / 2))
  · change Tendsto (fun ω ↦ h ^ 2 * ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * t * Real.sin (ω * t + φ) ^ 2)
      (cocompact ℝ) (𝓝 ((h ^ 2 / 2) * varrhoMoment1 ϱ T))
    simpa only [varrhoMoment1_def] using hsin_lim hϱ1
  · change Tendsto (fun ω ↦ h ^ 2 * ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * Real.sin (ω * t + φ) ^ 2)
      (cocompact ℝ) (𝓝 ((h ^ 2 / 2) * varrhoMoment0 ϱ T))
    simpa only [varrhoMoment0_def] using hsin_lim hϱ

private lemma varrho_affine_integral_eq (ϱ : ℝ → ℝ) (T a b : ℝ)
    (hϱ : IntervalIntegrable (fun t ↦ ϱ t ^ 2) volume 0 T) :
    ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * (a * t + b) ^ 2 =
      a ^ 2 * varrhoMoment2 ϱ T + 2 * a * b * varrhoMoment1 ϱ T + b ^ 2 * varrhoMoment0 ϱ T := by
  have hϱ1 : IntervalIntegrable (fun t ↦ ϱ t ^ 2 * t) volume 0 T :=
    hϱ.mul_continuousOn continuousOn_id
  have hϱ2 : IntervalIntegrable (fun t ↦ ϱ t ^ 2 * t ^ 2) volume 0 T :=
    hϱ.mul_continuousOn (continuous_pow 2).continuousOn
  have hpt : (fun t ↦ ϱ t ^ 2 * (a * t + b) ^ 2) = fun t ↦
      a ^ 2 * (ϱ t ^ 2 * t ^ 2) + 2 * a * b * (ϱ t ^ 2 * t) + b ^ 2 * ϱ t ^ 2 :=
    funext fun t ↦ by ring
  rw [hpt, intervalIntegral.integral_add
      ((hϱ2.const_mul (a ^ 2)).add (hϱ1.const_mul (2 * a * b))) (hϱ.const_mul (b ^ 2)),
    intervalIntegral.integral_add (hϱ2.const_mul (a ^ 2)) (hϱ1.const_mul (2 * a * b)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, varrhoMoment0_def, varrhoMoment1_def, varrhoMoment2_def]

private lemma varrho_affine_integral_pos {ϱ : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hcont : ContinuousOn ϱ (Set.Icc 0 T))
    (hne : ∃ t₀ ∈ Set.Icc 0 T, ϱ t₀ ≠ 0) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    0 < ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * (a * t + b) ^ 2 := by
  obtain ⟨u, v, hu0, huv, hvT, hϱ_uv⟩ :=
    exists_nonzero_open_subinterval_of_continuousOn hT hcont hne
  let t₁ : ℝ := u + (v - u) / 3; let t₂ : ℝ := u + 2 * (v - u) / 3
  have ht₁ : t₁ ∈ Set.Ioo u v := ⟨by dsimp [t₁]; linarith, by dsimp [t₁]; linarith⟩
  have ht₂ : t₂ ∈ Set.Ioo u v := ⟨by dsimp [t₂]; linarith, by dsimp [t₂]; linarith⟩
  have hlin : a * t₁ + b ≠ 0 ∨ a * t₂ + b ≠ 0 := by
    by_contra hboth; push Not at hboth
    have hdiff : a * (t₂ - t₁) = 0 := by linear_combination hboth.2 - hboth.1
    have htne : t₂ - t₁ ≠ 0 := by dsimp [t₁, t₂]; linarith
    have ha0 : a = 0 := (mul_eq_zero.mp hdiff).resolve_right htne
    rcases hab with ha | hb
    · exact ha ha0
    · exact hb (by rw [ha0, zero_mul, zero_add] at hboth; exact hboth.1)
  have hc : ContinuousOn (fun t ↦ ϱ t ^ 2 * (a * t + b) ^ 2) (Set.Icc 0 T) :=
    (hcont.pow 2).mul (by fun_prop : Continuous fun t ↦ (a * t + b) ^ 2).continuousOn
  have hpos : ∀ {t : ℝ}, t ∈ Set.Ioo u v → a * t + b ≠ 0 →
      0 < ∫ s in (0 : ℝ)..T, ϱ s ^ 2 * (a * s + b) ^ 2 := fun {t} ht hnz ↦
    intervalIntegral.integral_pos hT hc (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      ⟨t, ⟨hu0.trans ht.1.le, ht.2.le.trans hvT⟩,
        mul_pos (sq_pos_of_ne_zero (hϱ_uv t ht)) (sq_pos_of_ne_zero hnz)⟩
  rcases hlin with h1 | h2
  · exact hpos ht₁ h1
  · exact hpos ht₂ h2

/-- Strict Cauchy–Schwarz variance inequality for `varrhoMoment0/1/2`. -/
theorem cauchySchwarz_varrhoMoment (ϱ : ℝ → ℝ) (T : ℝ) (hT : 0 < T)
    (hcont : ContinuousOn ϱ (Set.Icc 0 T)) (hne : ∃ t₀ ∈ Set.Icc 0 T, ϱ t₀ ≠ 0) :
    0 < varrhoMoment0 ϱ T ∧
      0 < varrhoMoment0 ϱ T * varrhoMoment2 ϱ T - varrhoMoment1 ϱ T ^ 2 := by
  have hϱ2 := (hcont.pow 2).intervalIntegrable_of_Icc (μ := volume) hT.le
  obtain ⟨t₀, ht₀, hϱ0⟩ := hne
  have hr0 : 0 < varrhoMoment0 ϱ T := intervalIntegral.integral_pos hT (hcont.pow 2)
    (fun _ _ ↦ sq_nonneg _) ⟨t₀, ht₀, sq_pos_of_ne_zero hϱ0⟩
  have haff := varrho_affine_integral_pos hT hcont ⟨t₀, ht₀, hϱ0⟩
    (Or.inl hr0.ne' : varrhoMoment0 ϱ T ≠ 0 ∨ -varrhoMoment1 ϱ T ≠ 0)
  rw [varrho_affine_integral_eq ϱ T (varrhoMoment0 ϱ T) (-varrhoMoment1 ϱ T) hϱ2,
    show varrhoMoment0 ϱ T ^ 2 * varrhoMoment2 ϱ T +
        2 * varrhoMoment0 ϱ T * (-varrhoMoment1 ϱ T) * varrhoMoment1 ϱ T +
        (-varrhoMoment1 ϱ T) ^ 2 * varrhoMoment0 ϱ T =
      varrhoMoment0 ϱ T * (varrhoMoment0 ϱ T * varrhoMoment2 ϱ T - varrhoMoment1 ϱ T ^ 2) by
        ring] at haff
  exact ⟨hr0, (mul_pos_iff_of_pos_left hr0).mp haff⟩

theorem det_selfHetAsympFIM (ϱ : ℝ → ℝ) (T h : ℝ) : (selfHetAsympFIM ϱ T h).det =
    (1 / 8 : ℝ) * h ^ 4 * varrhoMoment0 ϱ T *
      (varrhoMoment0 ϱ T * varrhoMoment2 ϱ T - varrhoMoment1 ϱ T ^ 2) := by
  rw [Matrix.det_fin_three]; simp only [selfHetAsympFIM_apply]; ring

theorem det_selfHetAsympFIM_pos (ϱ : ℝ → ℝ) (T h : ℝ) (hT : 0 < T) (hh : h ≠ 0)
    (hcont : ContinuousOn ϱ (Set.Icc 0 T)) (hne : ∃ t₀ ∈ Set.Icc 0 T, ϱ t₀ ≠ 0) :
    0 < (selfHetAsympFIM ϱ T h).det := by
  obtain ⟨hr0, hcs⟩ := cauchySchwarz_varrhoMoment ϱ T hT hcont hne
  rw [det_selfHetAsympFIM, show h ^ 4 = (h ^ 2) ^ 2 by ring]
  have hh2 := sq_pos_of_ne_zero hh
  positivity

theorem posDef_selfHetAsympFIM (ϱ : ℝ → ℝ) (T h : ℝ) (hT : 0 < T) (hh : h ≠ 0)
    (hcont : ContinuousOn ϱ (Set.Icc 0 T)) (hne : ∃ t₀ ∈ Set.Icc 0 T, ϱ t₀ ≠ 0) :
    (selfHetAsympFIM ϱ T h).PosDef := by
  have hϱ2 := (hcont.pow 2).intervalIntegrable_of_Icc (μ := volume) hT.le
  obtain ⟨hr0, _⟩ := cauchySchwarz_varrhoMoment ϱ T hT hcont hne
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_selfHetAsympFIM ϱ T h) fun x hx ↦ ?_
  rw [star_trivial]
  have hq : x ⬝ᵥ (selfHetAsympFIM ϱ T h *ᵥ x) = (1 / 2 : ℝ) * x 0 ^ 2 * varrhoMoment0 ϱ T +
      (h ^ 2 / 2) * ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * (x 1 * t + x 2) ^ 2 := by
    rw [varrho_affine_integral_eq ϱ T (x 1) (x 2) hϱ2]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, selfHetAsympFIM_apply]; ring
  rw [hq]
  have hh2 : 0 < h ^ 2 / 2 := div_pos (sq_pos_of_ne_zero hh) two_pos
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..T, ϱ t ^ 2 * (x 1 * t + x 2) ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  by_cases hx0 : x 0 = 0
  · have h12 : x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hx (funext fun i ↦ by fin_cases i <;> simp [hx0, hboth.1, hboth.2])
    linarith [mul_pos hh2 (varrho_affine_integral_pos hT hcont hne h12),
      show (1 / 2 : ℝ) * x 0 ^ 2 * varrhoMoment0 ϱ T = 0 by simp [hx0]]
  · have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    linarith [mul_pos (mul_pos hhalf (sq_pos_of_ne_zero hx0)) hr0, mul_nonneg hh2.le hint_nn]

/-- For large `|ω|`, `selfHetFIM` is eventually `PosDef` via `HermitianInverse`. -/
theorem eventually_posDef_selfHetFIM (ϱ : ℝ → ℝ) (T h φ : ℝ) (hT : 0 < T) (hh : h ≠ 0)
    (hcont : ContinuousOn ϱ (Set.Icc 0 T)) (hne : ∃ t₀ ∈ Set.Icc 0 T, ϱ t₀ ≠ 0) :
    ∀ᶠ ω : ℝ in cocompact ℝ, (selfHetFIM ϱ T h ω φ).PosDef := by
  have hϱ2 := (hcont.pow 2).intervalIntegrable_of_Icc (μ := volume) hT.le
  have hpd := posDef_selfHetAsympFIM ϱ T h hT hh hcont hne
  let ε : ℝ := hpd.isHermitian.minEigenvalue / 6
  have hε : 0 < ε := div_pos hpd.minEigenvalue_pos (by norm_num)
  have hall : ∀ᶠ ω : ℝ in cocompact ℝ,
      ∀ i j : Fin 3, |selfHetAsympFIM ϱ T h i j - selfHetFIM ϱ T h ω φ i j| ≤ ε := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    filter_upwards [(Metric.tendsto_nhds.mp (tendsto_selfHetFIM ϱ T h φ hϱ2 i j)) ε hε]
      with ω hω
    rw [Real.dist_eq, abs_sub_comm] at hω; exact hω.le
  filter_upwards [hall] with ω hω
  have hnorm : ‖selfHetAsympFIM ϱ T h - selfHetFIM ϱ T h ω φ‖ ≤
      (1 / 2 : ℝ) * hpd.isHermitian.minEigenvalue := by
    have hcard := Matrix.l2_opNorm_le_card_mul_of_entry_le
      (A := selfHetAsympFIM ϱ T h - selfHetFIM ϱ T h ω φ) hε.le
      fun i j ↦ by simpa only [Matrix.sub_apply, Real.norm_eq_abs] using hω i j
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hcard; dsimp [ε] at hcard; linarith
  exact hpd.posDef_of_l2_opNorm_sub_le (isHermitian_selfHetFIM ϱ T h ω φ) (by norm_num) hnorm

/-- Explicit inverse of the asymptotic FIM from Appendix A `(1712)`. -/
noncomputable def selfHetAsympFIMInv (ϱ : ℝ → ℝ) (T h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let r0 := varrhoMoment0 ϱ T; let r1 := varrhoMoment1 ϱ T
  let r2 := varrhoMoment2 ϱ T; let d := r0 * r2 - r1 ^ 2
  Matrix.of ![![2 / r0, 0, 0], ![0, 2 * r0 / (h ^ 2 * d), -2 * r1 / (h ^ 2 * d)],
    ![0, -2 * r1 / (h ^ 2 * d), 2 * r2 / (h ^ 2 * d)]]

lemma selfHetAsympFIMInv_apply (ϱ : ℝ → ℝ) (T h : ℝ) (i j : Fin 3) :
    selfHetAsympFIMInv ϱ T h i j =
      let r0 := varrhoMoment0 ϱ T; let r1 := varrhoMoment1 ϱ T
      let r2 := varrhoMoment2 ϱ T; let d := r0 * r2 - r1 ^ 2
      match i, j with
      | 0, 0 => 2 / r0 | 1, 1 => 2 * r0 / (h ^ 2 * d) | 1, 2 => -2 * r1 / (h ^ 2 * d)
      | 2, 1 => -2 * r1 / (h ^ 2 * d) | 2, 2 => 2 * r2 / (h ^ 2 * d) | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Exact inverse identity matching Appendix A `(1712)`. -/
theorem selfHetAsympFIM_inv (ϱ : ℝ → ℝ) (T h : ℝ) (hT : 0 < T) (hh : h ≠ 0)
    (hcont : ContinuousOn ϱ (Set.Icc 0 T)) (hne : ∃ t₀ ∈ Set.Icc 0 T, ϱ t₀ ≠ 0) :
    (selfHetAsympFIM ϱ T h)⁻¹ = selfHetAsympFIMInv ϱ T h := by
  obtain ⟨hr0, hcs⟩ := cauchySchwarz_varrhoMoment ϱ T hT hcont hne
  refine Matrix.inv_eq_left_inv (Matrix.ext fun i j ↦ ?_)
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, selfHetAsympFIMInv_apply, selfHetAsympFIM_apply]
  · field_simp [hr0.ne']
  · field_simp [hh, hcs.ne']; ring
  · field_simp [hh, hcs.ne']; ring
  · field_simp [hh, hcs.ne']; ring
  · field_simp [hh, hcs.ne']; ring

theorem selfHetAsympFIM_inv_1_1 (ϱ : ℝ → ℝ) (T h : ℝ) (hT : 0 < T) (hh : h ≠ 0)
    (hcont : ContinuousOn ϱ (Set.Icc 0 T)) (hne : ∃ t₀ ∈ Set.Icc 0 T, ϱ t₀ ≠ 0) :
    (selfHetAsympFIM ϱ T h)⁻¹ 1 1 = 2 * varrhoMoment0 ϱ T /
      (h ^ 2 * (varrhoMoment0 ϱ T * varrhoMoment2 ϱ T - varrhoMoment1 ϱ T ^ 2)) := by
  rw [selfHetAsympFIM_inv ϱ T h hT hh hcont hne]; rfl

private lemma tendsto_matrix_det {n : Type*} [Fintype n] [DecidableEq n] {α : Type*}
    {F : Filter α} {A : α → Matrix n n ℝ} {B : Matrix n n ℝ}
    (hA : ∀ i j, Tendsto (fun x ↦ A x i j) F (𝓝 (B i j))) :
    Tendsto (fun x ↦ (A x).det) F (𝓝 B.det) := by
  simp_rw [Matrix.det_apply']
  exact tendsto_finsetSum _ fun σ _ ↦ (tendsto_finsetProd _ fun i _ ↦ hA (σ i) i).const_mul _

/-- Entrywise convergence `(selfHetFIM ϱ T h ω φ)⁻¹ i j → (selfHetAsympFIM ϱ T h)⁻¹ i j`. -/
theorem tendsto_selfHetFIM_inv (ϱ : ℝ → ℝ) (T h φ : ℝ) (hT : 0 < T) (hh : h ≠ 0)
    (hcont : ContinuousOn ϱ (Set.Icc 0 T)) (hne : ∃ t₀ ∈ Set.Icc 0 T, ϱ t₀ ≠ 0) (i j : Fin 3) :
    Tendsto (fun ω : ℝ ↦ (selfHetFIM ϱ T h ω φ)⁻¹ i j) (cocompact ℝ)
      (𝓝 ((selfHetAsympFIM ϱ T h)⁻¹ i j)) := by
  have hϱ2 := (hcont.pow 2).intervalIntegrable_of_Icc (μ := volume) hT.le
  have hdetB := det_selfHetAsympFIM_pos ϱ T h hT hh hcont hne
  have hent := tendsto_selfHetFIM ϱ T h φ hϱ2
  have hadj : Tendsto (fun ω ↦ (selfHetFIM ϱ T h ω φ).adjugate i j) (cocompact ℝ)
      (𝓝 ((selfHetAsympFIM ϱ T h).adjugate i j)) := by
    simp_rw [Matrix.adjugate_apply]
    refine tendsto_matrix_det fun r c ↦ ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact tendsto_const_nhds
    · exact hent r c
  have hinv_form : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, M⁻¹ i j = (M.det)⁻¹ * M.adjugate i j :=
    fun M ↦ by rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  simp_rw [hinv_form]
  exact ((tendsto_matrix_det hent).inv₀ hdetB.ne').mul hadj

/-- **Proposition 1 (`proposition1`, `(eq:CRLB_R)`)**: asymptotic delay CRLB as `|ω| → ∞` (with
strict positivity of the limiting Cramér–Rao bound). -/
theorem proposition1_crlb_tau (ϱ : ℝ → ℝ) (T h φ α : ℝ) (hT : 0 < T) (hh : h ≠ 0)
    (hα : α ≠ 0) (hcont : ContinuousOn ϱ (Set.Icc 0 T))
    (hne : ∃ t₀ ∈ Set.Icc 0 T, ϱ t₀ ≠ 0) :
    Tendsto (fun ω : ℝ ↦ ((selfHetFIM ϱ T h ω φ)⁻¹ 1 1) / α ^ 2) (cocompact ℝ)
      (𝓝 (2 * varrhoMoment0 ϱ T /
        (α ^ 2 * h ^ 2 *
          (varrhoMoment0 ϱ T * varrhoMoment2 ϱ T - varrhoMoment1 ϱ T ^ 2)))) ∧
    0 < 2 * varrhoMoment0 ϱ T /
      (α ^ 2 * h ^ 2 *
        (varrhoMoment0 ϱ T * varrhoMoment2 ϱ T - varrhoMoment1 ϱ T ^ 2)) := by
  have hlim := (tendsto_selfHetFIM_inv ϱ T h φ hT hh hcont hne 1 1).div_const (α ^ 2)
  rw [selfHetAsympFIM_inv_1_1 ϱ T h hT hh hcont hne, div_div,
    show h ^ 2 * (varrhoMoment0 ϱ T * varrhoMoment2 ϱ T - varrhoMoment1 ϱ T ^ 2) * α ^ 2 =
      α ^ 2 * h ^ 2 * (varrhoMoment0 ϱ T * varrhoMoment2 ϱ T - varrhoMoment1 ϱ T ^ 2) by
      ring] at hlim
  obtain ⟨hr0, hcs⟩ := cauchySchwarz_varrhoMoment ϱ T hT hcont hne
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  exact ⟨hlim, by positivity⟩

/-! ### Connection to Multivariate Cramér–Rao Loewner Bound & Finite Efficiency Witness -/

/-- Direct Cramér–Rao bound for $\hat{\tau} = \hat{\omega} / \alpha + \tau'$ via
`InformationTheory.dotProduct_mulVec_fisherMatrix_inv_le_integral`, including strict positivity
of the lower bound. -/
theorem cramerRao_tau_selfHet {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : (Fin 3 → ℝ) →L[ℝ] Lp ℝ 2 μ}
    (ϱ : ℝ → ℝ) (T h ω φ α τ' : ℝ) (hα : α ≠ 0)
    (hS : InformationTheory.fisherMatrix S = selfHetFIM ϱ T h ω φ)
    (hPD : (selfHetFIM ϱ T h ω φ).PosDef)
    (h_hat ω_hat φ_hat : Ω → ℝ)
    (hh_lp : MemLp h_hat 2 μ) (hω_lp : MemLp ω_hat 2 μ) (hφ_lp : MemLp φ_hat 2 μ)
    (hcov : ∀ (v w : Fin 3 → ℝ),
      w ⬝ᵥ v = ∫ x, (w ⬝ᵥ (![h_hat x, ω_hat x, φ_hat x] -
        fun a ↦ ∫ y, ![h_hat y, ω_hat y, φ_hat y] a ∂μ)) * (S v) x ∂μ) :
    let τ_hat : Ω → ℝ := fun x ↦ ω_hat x / α + τ'
    0 < ((selfHetFIM ϱ T h ω φ)⁻¹ 1 1) / α ^ 2 ∧
    ((selfHetFIM ϱ T h ω φ)⁻¹ 1 1) / α ^ 2 ≤ ∫ x, (τ_hat x - ∫ y, τ_hat y ∂μ) ^ 2 ∂μ := by
  dsimp only
  let κ_hat : Ω → (Fin 3 → ℝ) := fun x ↦ ![h_hat x, ω_hat x, φ_hat x]
  have hκ_lp : ∀ a : Fin 3, MemLp (fun x ↦ κ_hat x a) 2 μ := fun a ↦ by
    fin_cases a <;> assumption
  let w : Fin 3 → ℝ := Pi.single 1 α⁻¹
  have hcov' : ∀ (v w' : Fin 3 → ℝ), w' ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) =
      ∫ x, (w' ⬝ᵥ (κ_hat x - fun a ↦ ∫ y, κ_hat y a ∂μ)) * (S v) x ∂μ := fun v w' ↦ by
    rw [Matrix.one_mulVec]; exact hcov v w'
  have hcr := InformationTheory.dotProduct_mulVec_fisherMatrix_inv_le_integral
    (hS ▸ hPD) hκ_lp hcov' w
  have hlhs : w ⬝ᵥ (((1 : Matrix (Fin 3) (Fin 3) ℝ) * (InformationTheory.fisherMatrix S)⁻¹ *
      (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) *ᵥ w) = ((selfHetFIM ϱ T h ω φ)⁻¹ 1 1) / α ^ 2 := by
    rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hS]
    simp [w, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
  have hτ_mean : ∫ y, (ω_hat y / α + τ') ∂μ = (∫ y, ω_hat y ∂μ) / α + τ' := by
    rw [integral_add ((hω_lp.integrable one_le_two).div_const α) (integrable_const τ'),
      integral_div, integral_const, probReal_univ, one_smul]
  have hrhs : ∫ x, (w ⬝ᵥ (κ_hat x - fun a ↦ ∫ y, κ_hat y a ∂μ)) ^ 2 ∂μ =
      ∫ x, (ω_hat x / α + τ' - ∫ y, (ω_hat y / α + τ') ∂μ) ^ 2 ∂μ :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      rw [hτ_mean]; simp [w, κ_hat, dotProduct, Fin.sum_univ_three]; ring)
  have hwne : w ≠ 0 := fun hw ↦ inv_ne_zero hα (by simpa [w] using congrFun hw 1)
  have hpos : 0 < ((selfHetFIM ϱ T h ω φ)⁻¹ 1 1) / α ^ 2 := by
    rw [show ((selfHetFIM ϱ T h ω φ)⁻¹ 1 1) / α ^ 2 =
        w ⬝ᵥ ((selfHetFIM ϱ T h ω φ)⁻¹ *ᵥ w) by
      simp [w, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring]
    simpa only [star_trivial] using hPD.inv.dotProduct_mulVec_pos hwne
  exact ⟨hpos, by rwa [hlhs, hrhs] at hcr⟩

/-- Specialization discharging `(selfHetFIM ...).PosDef` for `0 < T`, `h ≠ 0`, `ω ≠ 0`, and
nontrivial continuous `ϱ` on `[0, T]`. -/
theorem cramerRao_tau_selfHet_of_continuous {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : (Fin 3 → ℝ) →L[ℝ] Lp ℝ 2 μ}
    (ϱ : ℝ → ℝ) (T h ω φ α τ' : ℝ)
    (hT : 0 < T) (hh : h ≠ 0) (hω : ω ≠ 0) (hα : α ≠ 0)
    (hcont : ContinuousOn ϱ (Set.Icc 0 T)) (hne : ∃ t₀ ∈ Set.Icc 0 T, ϱ t₀ ≠ 0)
    (hS : InformationTheory.fisherMatrix S = selfHetFIM ϱ T h ω φ)
    (h_hat ω_hat φ_hat : Ω → ℝ)
    (hh_lp : MemLp h_hat 2 μ) (hω_lp : MemLp ω_hat 2 μ) (hφ_lp : MemLp φ_hat 2 μ)
    (hcov : ∀ (v w : Fin 3 → ℝ),
      w ⬝ᵥ v = ∫ x, (w ⬝ᵥ (![h_hat x, ω_hat x, φ_hat x] -
        fun a ↦ ∫ y, ![h_hat y, ω_hat y, φ_hat y] a ∂μ)) * (S v) x ∂μ) :
    let τ_hat : Ω → ℝ := fun x ↦ ω_hat x / α + τ'
    0 < ((selfHetFIM ϱ T h ω φ)⁻¹ 1 1) / α ^ 2 ∧
    ((selfHetFIM ϱ T h ω φ)⁻¹ 1 1) / α ^ 2 ≤ ∫ x, (τ_hat x - ∫ y, τ_hat y ∂μ) ^ 2 ∂μ :=
  cramerRao_tau_selfHet ϱ T h ω φ α τ' hα hS
    (posDef_selfHetFIM ϱ T h ω φ hT hh hω hcont hne) h_hat ω_hat φ_hat hh_lp hω_lp hφ_lp hcov

private noncomputable def unifFin4 : Measure (Fin 4) := (4⁻¹ : ℝ≥0∞) • Measure.count

private lemma isProbabilityMeasure_unifFin4 : IsProbabilityMeasure unifFin4 := by
  refine ⟨?_⟩
  rw [unifFin4, smul_apply, Measure.count_univ, smul_eq_mul]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat,
    ENat.toENNReal_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private lemma integral_unifFin4 (f : Fin 4 → ℝ) :
    ∫ x, f x ∂unifFin4 = 4⁻¹ * ∑ x : Fin 4, f x := by
  have : IsProbabilityMeasure unifFin4 := isProbabilityMeasure_unifFin4
  rw [integral_fintype Integrable.of_finite]
  simp_rw [show ∀ x : Fin 4, unifFin4.real {x} • f x = 4⁻¹ * f x from
    fun x ↦ by simp [unifFin4, Measure.real, smul_apply], ← Finset.mul_sum]

private def radFin4 (k : Fin 3) (x : Fin 4) : ℝ :=
  match k, x with
  | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => -1 | 0, 3 => -1
  | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => 1 | 1, 3 => -1
  | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 1

private lemma exists_gram_factor {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.PosDef) :
    ∃ L : Matrix (Fin 3) (Fin 3) ℝ, Lᵀ * L = M := by
  let U : Matrix (Fin 3) (Fin 3) ℝ := hM.1.eigenvectorUnitary
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun i ↦ Real.sqrt (hM.1.eigenvalues i)
  refine ⟨D * Uᵀ, ?_⟩
  have hD : Dᵀ * D = Matrix.diagonal hM.1.eigenvalues := by
    simp only [D, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact Real.mul_self_sqrt (hM.posSemidef.eigenvalues_nonneg i)
  have hspec := hM.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  calc (D * Uᵀ)ᵀ * (D * Uᵀ) = U * (Dᵀ * D) * Uᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = M := by simpa [U, hD, Matrix.star_eq_conjTranspose, Function.comp] using hspec.symm

/-- Non-vacuous finite-measure efficiency witness for `cramerRao_tau_selfHet` on
`selfHetFIM (fun _ ↦ 1) 1 1 1 0`. -/
theorem exists_selfHet_cramerRao_equality_fin4 :
    ∃ (μ : Measure (Fin 4)) (_ : IsProbabilityMeasure μ)
      (S : (Fin 3 → ℝ) →L[ℝ] Lp ℝ 2 μ) (h_hat ω_hat φ_hat : Fin 4 → ℝ),
      let M := selfHetFIM (fun _ ↦ 1) 1 1 1 0
      M.PosDef ∧ InformationTheory.fisherMatrix S = M ∧
      MemLp h_hat 2 μ ∧ MemLp ω_hat 2 μ ∧ MemLp φ_hat 2 μ ∧
      (∀ v w : Fin 3 → ℝ, w ⬝ᵥ v = ∫ x, (w ⬝ᵥ (![h_hat x, ω_hat x, φ_hat x] -
        fun a ↦ ∫ y, ![h_hat y, ω_hat y, φ_hat y] a ∂μ)) * (S v) x ∂μ) ∧
      (∫ x, ω_hat x ∂μ = 1) ∧
      (∫ x, (ω_hat x - ∫ y, ω_hat y ∂μ) ^ 2 ∂μ = M⁻¹ 1 1) := by
  have hprob := isProbabilityMeasure_unifFin4
  let M := selfHetFIM (fun _ ↦ 1) 1 1 1 0
  have hM : M.PosDef := posDef_selfHetFIM (fun _ ↦ 1) 1 1 1 0 one_pos one_ne_zero one_ne_zero
    continuousOn_const ⟨0, ⟨le_rfl, zero_le_one⟩, one_ne_zero⟩
  obtain ⟨L, hLM⟩ := exists_gram_factor hM
  let s : Fin 3 → Fin 4 → ℝ := fun j x ↦ ∑ k : Fin 3, L k j * radFin4 k x
  let g : Fin 3 → Lp ℝ 2 unifFin4 := fun j ↦ (MemLp.of_discrete (p := 2)).toLp (s j)
  let S : (Fin 3 → ℝ) →L[ℝ] Lp ℝ 2 unifFin4 :=
    ∑ j : Fin 3, (ContinuousLinearMap.proj (R := ℝ) j).smulRight (g j)
  have hs_ae : ∀ v : Fin 3 → ℝ, ∀ᵐ x ∂unifFin4, (S v) x = ∑ j : Fin 3, v j * s j x := fun v ↦ by
    have hsum : S v = v 0 • g 0 + v 1 • g 1 + v 2 • g 2 := by
      simp [S, Fin.sum_univ_three, add_assoc]
    have hg : ∀ j : Fin 3, ∀ᵐ x ∂unifFin4, (v j • g j) x = v j * s j x := fun j ↦ by
      filter_upwards [Lp.coeFn_smul (v j) (g j),
        (MemLp.of_discrete (p := 2) (μ := unifFin4) (f := s j)).coeFn_toLp] with x h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    filter_upwards [Lp.coeFn_add (v 0 • g 0 + v 1 • g 1) (v 2 • g 2),
      Lp.coeFn_add (v 0 • g 0) (v 1 • g 1), hg 0, hg 1, hg 2] with x ha1 ha2 h0 h1 h2
    rw [hsum, ha1, Pi.add_apply, ha2, Pi.add_apply, h0, h1, h2, Fin.sum_univ_three]
  have hrad_mean : ∀ k : Fin 3, ∫ x, radFin4 k x ∂unifFin4 = 0 := fun k ↦ by
    rw [integral_unifFin4, Fin.sum_univ_four]; fin_cases k <;> norm_num [radFin4]
  have hrad_orth : ∀ k l : Fin 3,
      ∫ x, radFin4 k x * radFin4 l x ∂unifFin4 = if k = l then 1 else 0 := fun k l ↦ by
    rw [integral_unifFin4, Fin.sum_univ_four]; fin_cases k <;> fin_cases l <;> norm_num [radFin4]
  have hs_mean : ∀ j : Fin 3, ∫ x, s j x ∂unifFin4 = 0 := fun j ↦ by
    simp_rw [s, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), integral_const_mul,
      hrad_mean, mul_zero, Finset.sum_const_zero]
  have hs_gram : ∀ i j : Fin 3, ∫ x, s i x * s j x ∂unifFin4 = M i j := fun i j ↦ by
    have hpt : (fun x ↦ s i x * s j x) = fun x ↦
        ∑ k : Fin 3, ∑ l : Fin 3, (L k i * L l j) * (radFin4 k x * radFin4 l x) :=
      funext fun x ↦ by simp [s, Fin.sum_univ_three]; ring
    rw [hpt, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    simp_rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), integral_const_mul, hrad_orth]
    rw [← hLM, Matrix.mul_apply]; simp [Matrix.transpose_apply, Fin.sum_univ_three]
  have hFIM : InformationTheory.fisherMatrix S = M := by
    ext i j; rw [InformationTheory.fisherMatrix_apply_eq_integral, ← hs_gram i j]
    exact integral_congr_ae (by
      filter_upwards [hs_ae (Pi.single i 1), hs_ae (Pi.single j 1)] with x h1 h2
      rw [h1, h2]; simp [Pi.single_apply])
  let κ_hat : Fin 4 → (Fin 3 → ℝ) := fun x a ↦ ∑ j : Fin 3, M⁻¹ a j * s j x + ![1, 1, 0] a
  have hκ_mean : ∀ a : Fin 3, ∫ y, κ_hat y a ∂unifFin4 = ![1, 1, 0] a := fun a ↦ by
    have h1 : ∫ y, (∑ j : Fin 3, M⁻¹ a j * s j y) ∂unifFin4 = 0 := by
      simp_rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), integral_const_mul,
        hs_mean, mul_zero, Finset.sum_const_zero]
    rw [show (fun y ↦ κ_hat y a) = fun y ↦ (∑ j : Fin 3, M⁻¹ a j * s j y) + ![1, 1, 0] a from
        rfl, integral_add Integrable.of_finite Integrable.of_finite, h1, zero_add,
      integral_const, probReal_univ, one_smul]
  have hunitM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hcov : ∀ v w : Fin 3 → ℝ,
      w ⬝ᵥ v = ∫ x, (w ⬝ᵥ (![κ_hat x 0, κ_hat x 1, κ_hat x 2] -
        fun a ↦ ∫ y, ![κ_hat y 0, κ_hat y 1, κ_hat y 2] a ∂unifFin4)) * (S v) x ∂unifFin4 := by
    intro v w
    have hvec : ∀ x, ![κ_hat x 0, κ_hat x 1, κ_hat x 2] = κ_hat x :=
      fun x ↦ funext fun a ↦ by fin_cases a <;> rfl
    simp_rw [hvec, hκ_mean]
    have hcongr : ∫ x, (w ⬝ᵥ (κ_hat x - ![1, 1, 0])) * (S v) x ∂unifFin4 =
        ∫ x, ∑ a : Fin 3, ∑ b : Fin 3, ∑ l : Fin 3,
          w a * M⁻¹ a b * v l * (s b x * s l x) ∂unifFin4 := integral_congr_ae (by
      filter_upwards [hs_ae v] with x hxv
      simp only [hxv, dotProduct, Pi.sub_apply, κ_hat, add_sub_cancel_right, Fin.sum_univ_three]
      ring)
    rw [hcongr]
    simp only [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), integral_const_mul, hs_gram]
    calc w ⬝ᵥ v = ∑ a : Fin 3, ∑ l : Fin 3, w a * (1 : Matrix (Fin 3) (Fin 3) ℝ) a l * v l := by
          simp [dotProduct, Matrix.one_apply, Fin.sum_univ_three]
      _ = ∑ a : Fin 3, ∑ l : Fin 3, w a * (M⁻¹ * M) a l * v l := by
          rw [Matrix.nonsing_inv_mul M hunitM]
      _ = _ := by simp only [Matrix.mul_apply, Fin.sum_univ_three]; ring
  have hω_mean : ∫ x, κ_hat x 1 ∂unifFin4 = 1 := by simpa using hκ_mean 1
  have hω_var : ∫ x, (κ_hat x 1 - ∫ y, κ_hat y 1 ∂unifFin4) ^ 2 ∂unifFin4 = M⁻¹ 1 1 := by
    rw [hω_mean]
    have hpt : (fun x ↦ (κ_hat x 1 - 1) ^ 2) =
        fun x ↦ ∑ j : Fin 3, ∑ l : Fin 3, (M⁻¹ 1 j * M⁻¹ 1 l) * (s j x * s l x) :=
      funext fun x ↦ by
        rw [show κ_hat x 1 - 1 = ∑ j : Fin 3, M⁻¹ 1 j * s j x by simp [κ_hat], sq]
        simp [Fin.sum_univ_three]; ring
    rw [hpt, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    simp_rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), integral_const_mul, hs_gram]
    have hsym_inv := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).inv
    calc ∑ j : Fin 3, ∑ l : Fin 3, M⁻¹ 1 j * M⁻¹ 1 l * M j l
        = ∑ j : Fin 3, M⁻¹ 1 j * (M * M⁻¹) j 1 := Finset.sum_congr rfl fun j _ ↦ by
          rw [Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by
            rw [show M⁻¹ 1 l = M⁻¹ l 1 from congrFun (congrFun hsym_inv l) 1]; ring
      _ = ∑ j : Fin 3, M⁻¹ 1 j * (1 : Matrix (Fin 3) (Fin 3) ℝ) j 1 := by
          rw [Matrix.mul_nonsing_inv M hunitM]
      _ = M⁻¹ 1 1 := by simp [Matrix.one_apply]
  exact ⟨unifFin4, hprob, S, (fun x ↦ κ_hat x 0), (fun x ↦ κ_hat x 1), (fun x ↦ κ_hat x 2),
    hM, hFIM, MemLp.of_discrete, MemLp.of_discrete, MemLp.of_discrete, hcov, hω_mean, hω_var⟩

end Papers.arxiv_2504_21234
