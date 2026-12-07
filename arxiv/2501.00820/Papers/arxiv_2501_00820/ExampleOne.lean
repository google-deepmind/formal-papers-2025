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
public import PaperLib.Analysis.ODE.DistributionalDampedJump
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2501_00820.SimulationsAndPSO

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.Distribution.LineDeriv
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

/-!
# Example 1: Linear First-Order PID Control and Distributional Step Responses

Formalizes Example 1 and Remark 4 of Section 8 of `arXiv:2501.00820`
(`ms.tex`, lines 828–1022) under standard Lean axioms: closed-loop PID transfer functions,
initial-value jump (`K_d / (1 + K_d)`), closed-form damped harmonic step response and Laplace
transform, causal distributional solutions in `𝓓𝓢`, and
`ODE.IsDistributionalDampedSecondOrderSol`, plus non-causal raw-solution failure.

## Source correspondence

- `ms.tex`, Section 8 (`ms.tex` lines 828–1022):
  - `closedLoopStepTF_unitGain_eq`, `tendsto_mul_closedLoopStepTF_atTop`,
    `postInit_riseSlope_eq`, `ex1StepSol`, `laplace_ex1StepSol`,
    `ex1TrueDist_distributional_ode`, `ex1StepDist_not_distributional_ode`,
    `ex1TrueTempered_distributional_ode`, `ex1TrueTempered1D_distributional_ode`,
    `isDistributionalDampedSecondOrderSol_ex1PsoTrueFun`.
-/

public section

noncomputable section

open Complex Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped Distributions NNReal Real RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2501_00820

/-! ### Part 3: Example 1 — Linear First-Order PID Control and Distributional Responses -/

section ExampleOne

/-- First-order plant transfer function `G(s) = b / (s + a)`. -/
def firstOrderPlantTF (a b s : ℂ) : ℂ := b / (s + a)

/-- PID controller transfer function `C(s) = K_p + K_i / s + K_d s`. -/
def pidControllerTF (Kp Ki Kd s : ℂ) : ℂ := Kp + Ki / s + Kd * s

/-- Closed-loop unit step response transform `Y(s) = (C(s) G(s) / (1 + C(s) G(s))) / s`. -/
def closedLoopStepTF (a b Kp Ki Kd s : ℂ) : ℂ :=
  ((pidControllerTF Kp Ki Kd s * firstOrderPlantTF a b s) /
    (1 + pidControllerTF Kp Ki Kd s * firstOrderPlantTF a b s)) / s

/-- Rational simplification of `closedLoopStepTF` for unit-gain first-order plants `b = 1`. -/
theorem closedLoopStepTF_unitGain_eq {a Kp Ki Kd s : ℂ} (hs : s ≠ 0) (hsa : s + a ≠ 0)
    (hden : (1 + Kd) * s ^ 2 + (a + Kp) * s + Ki ≠ 0) :
    closedLoopStepTF a 1 Kp Ki Kd s =
      (Kd * s ^ 2 + Kp * s + Ki) / ((1 + Kd) * s ^ 3 + (a + Kp) * s ^ 2 + Ki * s) := by
  unfold closedLoopStepTF pidControllerTF firstOrderPlantTF
  have h1 : 1 + (Kp + Ki / s + Kd * s) * (1 / (s + a)) =
      ((1 + Kd) * s ^ 2 + (a + Kp) * s + Ki) / (s * (s + a)) := by
    field_simp [hs, hsa]; ring
  have h1ne : 1 + (Kp + Ki / s + Kd * s) * (1 / (s + a)) ≠ 0 := by
    rw [h1]; exact div_ne_zero hden (mul_ne_zero hs hsa)
  have hden3 : (1 + Kd) * s ^ 3 + (a + Kp) * s ^ 2 + Ki * s ≠ 0 := by
    rw [show (1 + Kd) * s ^ 3 + (a + Kp) * s ^ 2 + Ki * s =
        s * ((1 + Kd) * s ^ 2 + (a + Kp) * s + Ki) by ring]
    exact mul_ne_zero hs hden
  field_simp [hs, hsa, h1ne, hden3]; ring

/-- Closed-loop unit-step Laplace transform for Example 1 (`a = 2, b = 1`, closed-loop tuning). -/
def ex1StepTF (s : ℂ) : ℂ := closedLoopStepTF 2 1 (12 / 5) 4 (1 / 4) s

theorem ex1StepTF_eq {s : ℂ} (hs : s ≠ 0) (hs2 : s + 2 ≠ 0)
    (hden : (5 / 4 : ℂ) * s ^ 2 + (22 / 5) * s + 4 ≠ 0) :
    ex1StepTF s =
      ((1 / 4 : ℂ) * s ^ 2 + (12 / 5) * s + 4) /
        ((5 / 4 : ℂ) * s ^ 3 + (22 / 5) * s ^ 2 + 4 * s) := by
  unfold ex1StepTF
  have h := closedLoopStepTF_unitGain_eq (a := 2) (Kp := 12 / 5) (Ki := 4) (Kd := 1 / 4)
    hs hs2 (by convert hden using 2; norm_num)
  convert h using 2; norm_num

/-- Real Initial Value Theorem limit `σ Y(σ) → K_d / (1 + K_d)` as `σ → ∞`. -/
theorem tendsto_mul_closedLoopStepTF_real_atTop {a Kp Ki Kd : ℝ} (hKd : 1 + Kd ≠ 0) :
    Tendsto (fun σ : ℝ ↦ σ * ((Kd * σ ^ 2 + Kp * σ + Ki) /
        ((1 + Kd) * σ ^ 3 + (a + Kp) * σ ^ 2 + Ki * σ)))
      atTop (𝓝 (Kd / (1 + Kd))) := by
  have hnum : Tendsto (fun σ : ℝ ↦ Kd + Kp / σ + Ki / σ ^ 2) atTop (𝓝 (Kd + 0 + 0)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).add
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num)))
  have hden : Tendsto (fun σ : ℝ ↦ (1 + Kd) + (a + Kp) / σ + Ki / σ ^ 2)
      atTop (𝓝 ((1 + Kd) + 0 + 0)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).add
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num)))
  have hdiv : Tendsto (fun σ : ℝ ↦ (Kd + Kp / σ + Ki / σ ^ 2) /
      ((1 + Kd) + (a + Kp) / σ + Ki / σ ^ 2)) atTop (𝓝 (Kd / (1 + Kd))) := by
    simpa [Pi.div_def] using hnum.div hden (by simpa using hKd)
  exact hdiv.congr' (Eventually.mono (Ioi_mem_atTop 0) fun σ hσ ↦ by field_simp [hσ.ne'])

/-- Complex Initial Value Theorem limit along the positive real axis. -/
theorem tendsto_mul_closedLoopStepTF_atTop {a Kp Ki Kd : ℝ} (hKd : 1 + Kd ≠ 0) :
    Tendsto (fun σ : ℝ ↦ (σ : ℂ) * (((Kd : ℂ) * (σ : ℂ) ^ 2 + Kp * (σ : ℂ) + Ki) /
        ((1 + Kd) * (σ : ℂ) ^ 3 + (a + Kp) * (σ : ℂ) ^ 2 + Ki * (σ : ℂ))))
      atTop (𝓝 ((Kd / (1 + Kd) : ℝ) : ℂ)) :=
  (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_mul_closedLoopStepTF_real_atTop (a := a) (Kp := Kp) (Ki := Ki) hKd)).congr'
    (Eventually.of_forall fun σ ↦ by simp only [Function.comp_apply]; push_cast; rfl)

/-- Post-initial derivative jump `y'(0⁺) = (K_p - a K_d) / (1 + K_d)²`. -/
theorem postInit_riseSlope_eq {a Kp Kd y0 dy0 : ℝ} (hKd : 1 + Kd ≠ 0)
    (hy0 : y0 = Kd / (1 + Kd)) (hode : (1 + Kd) * dy0 + (a + Kp) * y0 = Kp) :
    dy0 = (Kp - a * Kd) / (1 + Kd) ^ 2 := by
  rw [hy0] at hode; field_simp [hKd] at hode ⊢; linarith

/-- Exact post-initial values `(y(0⁺), y'(0⁺))` for closed-loop and PSO gains in Example 1. -/
theorem ex1_postInit_values :
    ((1 / 4 : ℝ) / (1 + 1 / 4 : ℝ) = 1 / 5) ∧
    (((12 / 5 : ℝ) - 2 * (1 / 4)) / (1 + 1 / 4) ^ 2 = 152 / 125) ∧
    ((5 / 4 : ℝ) * (152 / 125) + (22 / 5) * (1 / 5) = 12 / 5) ∧
    ((0 : ℝ) / (1 + 0 : ℝ) = 0) ∧
    (((93 / 25 : ℝ) - 2 * (0 : ℝ)) / (1 + 0) ^ 2 = 93 / 25) := by norm_num

/-- Rise-angle estimate for Example 1 PSO slope `3.72`: `arctan (3.72)` lies within `0.001` rad
strictly below `5π / 12` (`75°`). -/
theorem ex1Pso_riseAngle_bounds :
    0 < 5 * Real.pi / 12 - Real.arctan (93 / 25) ∧
    5 * Real.pi / 12 - Real.arctan (93 / 25) < 1 / 1000 := by
  have htan : Real.tan (5 * Real.pi / 12) = 2 + Real.sqrt 3 := by
    rw [show 5 * Real.pi / 12 = Real.pi / 4 + Real.pi / 6 by ring,
      Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add, Real.sin_pi_div_four,
      Real.cos_pi_div_four, Real.sin_pi_div_six, Real.cos_pi_div_six]
    have hs : 1 < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hden : Real.sqrt 2 / 2 * (Real.sqrt 3 / 2) - Real.sqrt 2 / 2 * (1 / 2) ≠ 0 := by
      nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    field_simp [hden]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have harctan : Real.arctan (2 + Real.sqrt 3) = 5 * Real.pi / 12 := by
    rw [← htan, Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hsq_low : (172 / 100 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsq_hi : Real.sqrt 3 < 17321 / 10000 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hlt : (93 / 25 : ℝ) < 2 + Real.sqrt 3 := by linarith
  have hpos : 0 < 5 * Real.pi / 12 - Real.arctan (93 / 25) := by
    rw [← harctan, sub_pos]; exact Real.arctan_strictMono hlt
  have hC : ∀ x ∈ interior (Icc (93 / 25 : ℝ) (2 + Real.sqrt 3)), deriv Real.arctan x ≤ 1 / 14 :=
    fun x hx ↦ by
      rw [(Real.hasDerivAt_arctan x).deriv, div_le_iff₀ (by positivity)]
      nlinarith [(interior_subset hx).1]
  have hmvt := (convex_Icc (93 / 25) (2 + Real.sqrt 3)).image_sub_le_mul_sub_of_deriv_le
    Real.continuous_arctan.continuousOn
    (fun x _ ↦ (Real.hasDerivAt_arctan x).differentiableAt.differentiableWithinAt)
    hC (93 / 25) (left_mem_Icc.mpr hlt.le) (2 + Real.sqrt 3) (right_mem_Icc.mpr hlt.le) hlt.le
  rw [harctan] at hmvt
  exact ⟨hpos, lt_of_le_of_lt hmvt (by linarith)⟩

/-- Generic damped second-order unit-step trajectory
`1 - exp(-a₀ t) (A cos(w₀ t) + B sin(w₀ t))`. -/
def dampedHarmonicStep (a₀ w₀ A B t : ℝ) : ℝ :=
  1 - Real.exp (-a₀ * t) * (A * Real.cos (w₀ * t) + B * Real.sin (w₀ * t))

private lemma contDiff_dampedHarmonicStep (a₀ w₀ A B : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (dampedHarmonicStep a₀ w₀ A B) := by
  unfold dampedHarmonicStep
  exact contDiff_const.sub ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul
    ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))))

private lemma hasDerivAt_dampedHarmonicStep (a₀ w₀ A B t : ℝ) :
    HasDerivAt (dampedHarmonicStep a₀ w₀ A B)
      (Real.exp (-a₀ * t) * ((a₀ * A - w₀ * B) * Real.cos (w₀ * t) +
        (a₀ * B + w₀ * A) * Real.sin (w₀ * t))) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-a₀ * s)) (-a₀ * Real.exp (-a₀ * t)) t := by
    convert ((hasDerivAt_id' t).const_mul (-a₀)).exp using 1; ring
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (w₀ * s)) (-w₀ * Real.sin (w₀ * t)) t := by
    convert ((hasDerivAt_id' t).const_mul w₀).cos using 1; ring
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (w₀ * s)) (w₀ * Real.cos (w₀ * t)) t := by
    convert ((hasDerivAt_id' t).const_mul w₀).sin using 1; ring
  have htot := (hasDerivAt_const t (1 : ℝ)).sub
    (hexp.mul ((hcos.const_mul A).add (hsin.const_mul B)))
  change HasDerivAt (dampedHarmonicStep a₀ w₀ A B) _ t at htot
  convert htot using 1; simp only [Pi.add_apply]; ring

private lemma dampedHarmonicStep_ode (a₀ w₀ A B t : ℝ) :
    deriv (deriv (dampedHarmonicStep a₀ w₀ A B)) t +
      (2 * a₀) * deriv (dampedHarmonicStep a₀ w₀ A B) t +
      (a₀ ^ 2 + w₀ ^ 2) * dampedHarmonicStep a₀ w₀ A B t = a₀ ^ 2 + w₀ ^ 2 := by
  have hd : deriv (dampedHarmonicStep a₀ w₀ A B) = fun s ↦
      Real.exp (-a₀ * s) * ((a₀ * A - w₀ * B) * Real.cos (w₀ * s) +
        (a₀ * B + w₀ * A) * Real.sin (w₀ * s)) :=
    funext fun s ↦ (hasDerivAt_dampedHarmonicStep a₀ w₀ A B s).deriv
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-a₀ * s)) (-a₀ * Real.exp (-a₀ * t)) t := by
    convert ((hasDerivAt_id' t).const_mul (-a₀)).exp using 1; ring
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (w₀ * s)) (-w₀ * Real.sin (w₀ * t)) t := by
    convert ((hasDerivAt_id' t).const_mul w₀).cos using 1; ring
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (w₀ * s)) (w₀ * Real.cos (w₀ * t)) t := by
    convert ((hasDerivAt_id' t).const_mul w₀).sin using 1; ring
  have hdd := (hexp.mul ((hcos.const_mul (a₀ * A - w₀ * B)).add
    (hsin.const_mul (a₀ * B + w₀ * A)))).deriv
  simp only [Pi.add_apply] at hdd
  change deriv (fun s : ℝ ↦ Real.exp (-a₀ * s) * ((a₀ * A - w₀ * B) * Real.cos (w₀ * s) +
    (a₀ * B + w₀ * A) * Real.sin (w₀ * s))) t = _ at hdd
  rw [hd, hdd]; simp only [dampedHarmonicStep]; ring

private lemma complex_sq_add_sq_ne_zero {z : ℂ} (hz : 0 < z.re) (w : ℝ) :
    z ^ 2 + (w : ℂ) ^ 2 ≠ 0 := by
  intro h0; have him := congrArg Complex.im h0; have hre := congrArg Complex.re h0
  simp only [Complex.add_im, Complex.add_re, Complex.zero_im, Complex.zero_re,
    sq, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at him hre
  have hzim : z.im = 0 := by nlinarith
  rw [hzim] at hre; nlinarith [sq_pos_of_pos hz, sq_nonneg w]

private lemma cexp_neg_mul_trig_laplace {z : ℂ} (hz : 0 < z.re) (w : ℝ) :
    (IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * t) * Complex.cos (w * t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) * Complex.cos (w * t) =
        z / (z ^ 2 + (w : ℂ) ^ 2)) ∧
    (IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * t) * Complex.sin (w * t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) * Complex.sin (w * t) =
        (w : ℂ) / (z ^ 2 + (w : ℂ) ^ 2)) := by
  let a₁ : ℂ := -z + (w : ℂ) * Complex.I; let a₂ : ℂ := -z - (w : ℂ) * Complex.I
  have ha₁ : a₁.re < 0 := by simp [a₁]; linarith
  have ha₂ : a₂.re < 0 := by simp [a₂]; linarith
  have h1 := integrableOn_exp_mul_complex_Ioi ha₁ 0
  have h2 := integrableOn_exp_mul_complex_Ioi ha₂ 0
  have hn1 : a₁ ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at ha₁; exact lt_irrefl 0 ha₁
  have hn2 : a₂ ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at ha₂; exact lt_irrefl 0 ha₂
  have hd := complex_sq_add_sq_ne_zero hz w
  have he_neg : ∀ θ : ℂ, Complex.exp (-θ * Complex.I) = Complex.cos θ - Complex.sin θ * Complex.I :=
    fun θ ↦ by simpa [neg_mul, Complex.cos_neg, Complex.sin_neg, sub_eq_add_neg] using
      Complex.exp_mul_I (-θ)
  have hfun_c : (fun t : ℝ ↦ Complex.exp (-z * t) * Complex.cos (w * t)) = fun t : ℝ ↦
      (1 / 2 : ℂ) * Complex.exp (a₁ * t) + (1 / 2 : ℂ) * Complex.exp (a₂ * t) := by
    ext t; have hcos : Complex.cos ((w : ℂ) * t) = (Complex.exp ((w : ℂ) * t * Complex.I) +
        Complex.exp (-((w : ℂ) * t) * Complex.I)) / 2 := by
      rw [Complex.exp_mul_I, he_neg]; ring
    rw [hcos, show a₁ * (t : ℂ) = -z * t + (w : ℂ) * t * Complex.I by simp [a₁]; ring,
      show a₂ * (t : ℂ) = -z * t + -((w : ℂ) * t) * Complex.I by simp [a₂]; ring,
      Complex.exp_add, Complex.exp_add]; ring
  have hfun_s : (fun t : ℝ ↦ Complex.exp (-z * t) * Complex.sin (w * t)) = fun t : ℝ ↦
      (1 / (2 * Complex.I) : ℂ) * Complex.exp (a₁ * t) -
        (1 / (2 * Complex.I) : ℂ) * Complex.exp (a₂ * t) := by
    ext t; have hsin : Complex.sin ((w : ℂ) * t) = (Complex.exp ((w : ℂ) * t * Complex.I) -
        Complex.exp (-((w : ℂ) * t) * Complex.I)) / (2 * Complex.I) := by
      rw [Complex.exp_mul_I, he_neg]; field_simp [Complex.I_ne_zero]; ring
    rw [hsin, show a₁ * (t : ℂ) = -z * t + (w : ℂ) * t * Complex.I by simp [a₁]; ring,
      show a₂ * (t : ℂ) = -z * t + -((w : ℂ) * t) * Complex.I by simp [a₂]; ring,
      Complex.exp_add, Complex.exp_add]; ring
  have hic : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * t) * Complex.cos (w * t)) (Ioi 0) :=
    ((h1.const_mul _).add (h2.const_mul _)).congr (ae_of_all _ fun t ↦ (congrFun hfun_c t).symm)
  have his : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * t) * Complex.sin (w * t)) (Ioi 0) :=
    ((h1.const_mul _).sub (h2.const_mul _)).congr (ae_of_all _ fun t ↦ (congrFun hfun_s t).symm)
  refine ⟨⟨hic, ?_⟩, ⟨his, ?_⟩⟩
  · rw [hfun_c, integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul,
      integral_const_mul, integral_exp_mul_complex_Ioi ha₁ 0, integral_exp_mul_complex_Ioi ha₂ 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    field_simp [hd, hn1, hn2]; simp only [a₁, a₂]; ring_nf; simp [Complex.I_sq]
  · rw [hfun_s, integral_sub (h1.const_mul _) (h2.const_mul _), integral_const_mul,
      integral_const_mul, integral_exp_mul_complex_Ioi ha₁ 0, integral_exp_mul_complex_Ioi ha₂ 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    field_simp [hd, hn1, hn2, Complex.I_ne_zero]; simp only [a₁, a₂]; ring_nf
    rw [show (Complex.I ^ 3 : ℂ) = -Complex.I by linear_combination Complex.I * Complex.I_sq]; ring

/-- Exact closed-form unit-step solution for Example 1 (`a = 2, b = 1`,
gains `(2.4, 4.0, 0.25)`). -/
def ex1StepSol (t : ℝ) : ℝ := dampedHarmonicStep (44 / 25) (8 / 25) (4 / 5) (3 / 5) t

theorem ex1StepSol_def (t : ℝ) :
    ex1StepSol t =
      1 - (4 / 5) * Real.exp (-(44 / 25) * t) * Real.cos ((8 / 25) * t) -
        (3 / 5) * Real.exp (-(44 / 25) * t) * Real.sin ((8 / 25) * t) := by
  unfold ex1StepSol dampedHarmonicStep; ring

theorem contDiff_ex1StepSol : ContDiff ℝ (⊤ : ℕ∞) ex1StepSol :=
  contDiff_dampedHarmonicStep _ _ _ _

theorem ex1StepSol_zero : ex1StepSol 0 = 1 / 5 := by rw [ex1StepSol_def]; norm_num

theorem deriv_ex1StepSol_zero : deriv ex1StepSol 0 = 152 / 125 := by
  have h := (hasDerivAt_dampedHarmonicStep (44 / 25) (8 / 25) (4 / 5) (3 / 5) 0).deriv
  change deriv ex1StepSol 0 = _ at h; rw [h]; norm_num

theorem ex1StepSol_ode (t : ℝ) :
    (5 / 4) * deriv (deriv ex1StepSol) t + (22 / 5) * deriv ex1StepSol t +
      4 * ex1StepSol t = 4 := by
  have h := dampedHarmonicStep_ode (44 / 25) (8 / 25) (4 / 5) (3 / 5) t
  change deriv (deriv ex1StepSol) t + (2 * (44 / 25)) * deriv ex1StepSol t +
      ((44 / 25) ^ 2 + (8 / 25) ^ 2) * ex1StepSol t = (44 / 25) ^ 2 + (8 / 25) ^ 2 at h
  linarith

theorem ex1StepSol_bounded_Ici {t : ℝ} (ht : 0 ≤ t) : |ex1StepSol t| ≤ 12 / 5 := by
  rw [ex1StepSol_def]
  have hexp : Real.exp (-(44 / 25) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ht)
  have h1 : |(4 / 5 : ℝ) * Real.exp (-(44 / 25) * t) * Real.cos ((8 / 25) * t)| ≤ 4 / 5 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_pos (Real.exp_pos _)]
    calc _ ≤ (4 / 5 : ℝ) * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hexp (by norm_num))
          (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
      _ = 4 / 5 := by norm_num
  have h2 : |(3 / 5 : ℝ) * Real.exp (-(44 / 25) * t) * Real.sin ((8 / 25) * t)| ≤ 3 / 5 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_pos (Real.exp_pos _)]
    calc _ ≤ (3 / 5 : ℝ) * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hexp (by norm_num))
          (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)
      _ = 3 / 5 := by norm_num
  have h3 := abs_sub (1 : ℝ) ((4 / 5) * Real.exp (-(44 / 25) * t) * Real.cos ((8 / 25) * t))
  have h4 := abs_sub (1 - (4 / 5) * Real.exp (-(44 / 25) * t) * Real.cos ((8 / 25) * t))
    ((3 / 5) * Real.exp (-(44 / 25) * t) * Real.sin ((8 / 25) * t))
  rw [show |(1 : ℝ)| = 1 by norm_num] at h3; linarith

/-- Exact complex Laplace transform of `ex1StepSol` on the right half-plane `0 < s.re`. -/
theorem laplace_ex1StepSol {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * (ex1StepSol t : ℂ) = ex1StepTF s := by
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hs2 : s + 2 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
  have hzre : 0 < (s + 44 / 25 : ℂ).re := by simp; linarith
  have hden_ne := complex_sq_add_sq_ne_zero hzre (8 / 25)
  have hden_tf : (5 / 4 : ℂ) * s ^ 2 + (22 / 5) * s + 4 ≠ 0 := by
    rw [show (5 / 4 : ℂ) * s ^ 2 + (22 / 5) * s + 4 =
        (5 / 4 : ℂ) * ((s + 44 / 25) ^ 2 + ((8 / 25 : ℝ) : ℂ) ^ 2) by push_cast; ring]
    exact mul_ne_zero (by norm_num) hden_ne
  rw [ex1StepTF_eq hs0 hs2 hden_tf]
  have h1_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t)) (Ioi (0 : ℝ)) := by
    simpa [neg_mul] using integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0
  obtain ⟨⟨hcos_i, hcos_v⟩, ⟨hsin_i, hsin_v⟩⟩ := cexp_neg_mul_trig_laplace hzre (8 / 25)
  let f1 : ℝ → ℂ := fun t ↦ Complex.exp (-s * t)
  let f2 : ℝ → ℂ := fun t ↦
    ((4 / 5 : ℝ) : ℂ) * (Complex.exp (-(s + 44 / 25) * t) * Complex.cos ((8 / 25 : ℝ) * t))
  let f3 : ℝ → ℂ := fun t ↦
    ((3 / 5 : ℝ) : ℂ) * (Complex.exp (-(s + 44 / 25) * t) * Complex.sin ((8 / 25 : ℝ) * t))
  have hfun : (fun t : ℝ ↦ Complex.exp (-s * t) * (ex1StepSol t : ℂ)) =
      fun t : ℝ ↦ (f1 t - f2 t) - f3 t := by
    ext t; simp only [f1, f2, f3, ex1StepSol_def]; push_cast
    rw [show -(s + 44 / 25) * (t : ℂ) = -s * t + ((-(44 / 25 : ℂ)) * t) by ring, Complex.exp_add]
    ring
  have hi2 := hcos_i.const_mul ((4 / 5 : ℝ) : ℂ)
  have hi3 := hsin_i.const_mul ((3 / 5 : ℝ) : ℂ)
  have hsub1 : ∫ t in Ioi (0 : ℝ), (f1 t - f2 t) - f3 t =
      (∫ t in Ioi (0 : ℝ), f1 t - f2 t) - ∫ t in Ioi (0 : ℝ), f3 t :=
    integral_sub (h1_int.sub hi2) hi3
  have hsub2 : ∫ t in Ioi (0 : ℝ), f1 t - f2 t =
      (∫ t in Ioi (0 : ℝ), f1 t) - ∫ t in Ioi (0 : ℝ), f2 t :=
    integral_sub h1_int hi2
  have h_exp : ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) = 1 / s := by
    rw [show (fun t : ℝ ↦ Complex.exp (-s * t)) = fun t : ℝ ↦ Complex.exp ((-s) * t) by
        ext; ring,
      integral_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]; ring
  rw [hfun, hsub1, hsub2]
  simp only [f1, f2, f3, integral_const_mul, hcos_v, hsin_v, h_exp]
  have hden3 : (5 / 4 : ℂ) * s ^ 3 + (22 / 5) * s ^ 2 + 4 * s ≠ 0 := by
    rw [show (5 / 4 : ℂ) * s ^ 3 + (22 / 5) * s ^ 2 + 4 * s =
        s * ((5 / 4 : ℂ) * s ^ 2 + (22 / 5) * s + 4) by ring]
    exact mul_ne_zero hs0 hden_tf
  push_cast at hden_ne hden3 ⊢
  field_simp [hs0, hden_ne, hden3]
  have hdenA : (s * 25 + 44) ^ 2 + (8 : ℂ) ^ 2 ≠ 0 := by
    rw [show (s * 25 + 44) ^ 2 + (8 : ℂ) ^ 2 = 625 * ((s + 44 / 25) ^ 2 + (8 / 25) ^ 2) by ring]
    exact mul_ne_zero (by norm_num) hden_ne
  have hdenB : s * (s * 5 ^ 2 + 4 * 22) + (4 : ℂ) ^ 2 * 5 ≠ 0 := by
    rw [show s * (s * 5 ^ 2 + 4 * 22) + (4 : ℂ) ^ 2 * 5 =
        20 * (5 / 4 * s ^ 2 + 22 / 5 * s + 4) by ring]
    exact mul_ne_zero (by norm_num) hden_tf
  field_simp [hdenA, hdenB]
  have h80 : (80 : ℂ) + s * 88 + s ^ 2 * 25 ≠ 0 := by
    rw [show (80 : ℂ) + s * 88 + s ^ 2 * 25 = 20 * (5 / 4 * s ^ 2 + 22 / 5 * s + 4) by ring]
    exact mul_ne_zero (by norm_num) hden_tf
  apply mul_right_cancel₀ h80
  linear_combination
    -(s * 1360000 + s ^ 2 * 828000 + s ^ 3 * 205000 + s ^ 4 * 15625 + 800000) *
      inv_mul_cancel₀ h80

private lemma tendsto_atTop_of_hasCompactSupport {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine tendsto_const_nhds.congr' (Eventually.mono (Ioi_mem_atTop R) fun t ht ↦ ?_)
  have hnt : t ∉ tsupport f := fun hm ↦ by
    have hb := hR hm; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos] at hb
    · linarith
    · linarith [abs_nonneg t]
  exact (image_eq_zero_of_notMem_tsupport hnt).symm

private lemma integral_Ioi_mul_deriv_of_compact {u v : ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hv_cs : HasCompactSupport v) :
    ∫ t in Ioi (0 : ℝ), u t * deriv v t = -u 0 * v 0 - ∫ t in Ioi (0 : ℝ), deriv u t * v t := by
  have hi1 : IntegrableOn (fun t ↦ deriv u t * v t) (Ioi 0) :=
    ((hu.continuous_deriv (by simp)).mul hv.continuous).integrable_of_hasCompactSupport
      hv_cs.mul_left |>.integrableOn
  have hi2 : IntegrableOn (fun t ↦ u t * deriv v t) (Ioi 0) :=
    (hu.continuous.mul (hv.continuous_deriv (by simp))).integrable_of_hasCompactSupport
      hv_cs.deriv.mul_left |>.integrableOn
  have h := integral_Ioi_deriv_mul_eq_sub
    (fun t _ ↦ (hu.differentiable (by simp) t).hasDerivAt)
    (fun t _ ↦ (hv.differentiable (by simp) t).hasDerivAt) (hi1.add hi2)
    ((hu.continuous.continuousAt.mul hv.continuous.continuousAt).continuousWithinAt.tendsto)
    (by simpa using tendsto_atTop_of_hasCompactSupport hv_cs.mul_left)
  simp only [Pi.mul_apply] at h; rw [integral_add hi1 hi2] at h; linarith

private lemma integral_mul_deriv_of_compact {u v : ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hv_cs : HasCompactSupport v) :
    ∫ t : ℝ, u t * deriv v t = -∫ t : ℝ, deriv u t * v t := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun t _ ↦ (hu.differentiable (by simp) t).hasDerivAt)
    (fun t _ ↦ (hv.differentiable (by simp) t).hasDerivAt)
    ((hu.continuous.mul (hv.continuous_deriv (by simp))).integrable_of_hasCompactSupport
      hv_cs.deriv.mul_left)
    (((hu.continuous_deriv (by simp)).mul hv.continuous).integrable_of_hasCompactSupport
      hv_cs.mul_left)
    ((hu.continuous.mul hv.continuous).integrable_of_hasCompactSupport hv_cs.mul_left)
  linarith

/-- Smooth-multiplier Leibniz rule on classical distributions `𝓓'((⊤ : Opens ℝ), ℝ)`. -/
theorem distribution_lineDerivOp_smulLeftCLM {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (T : 𝓓'((⊤ : Opens ℝ), ℝ)) :
    ∂_{(1 : ℝ)} (Distribution.smulLeftCLM hg T) =
      Distribution.smulLeftCLM ((contDiff_infty_iff_deriv.mp hg).2) T +
        Distribution.smulLeftCLM hg (∂_{(1 : ℝ)} T) := by
  ext φ
  rw [add_apply, Distribution.lineDerivOp_apply_apply, Distribution.smulLeftCLM_apply,
    Distribution.smulLeftCLM_apply, Distribution.smulLeftCLM_apply,
    Distribution.lineDerivOp_apply_apply, map_neg, map_neg, ← map_neg T, ← map_add T]
  congr 1; ext t
  have hleib : deriv (fun x ↦ g x * φ x) t = deriv g t * φ t + g t * deriv φ t :=
    ((hg.differentiable (by simp) t).hasDerivAt.mul
      ((φ.contDiff.differentiable (by simp) t).hasDerivAt)).deriv
  rw [neg_apply, add_apply, neg_apply]
  simp only [TestFunction.smulLeftCLM_apply, smul_eq_mul,
    TestFunction.lineDerivOp_one_apply_eq_deriv]
  have hfn : (⇑(TestFunction.smulLeftCLM hg φ) : ℝ → ℝ) = fun x ↦ g x * φ x := by
    ext x; simp [TestFunction.smulLeftCLM_apply, smul_eq_mul]
  rw [hfn, hleib]; ring

/-- Smooth multiplication of `Distribution.delta 0` by `g : ℝ → ℝ`: `g · δ₀ = g(0) • δ₀`. -/
theorem distribution_smulLeftCLM_delta_zero {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    Distribution.smulLeftCLM hg (Distribution.delta (0 : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ)) =
      g 0 • Distribution.delta (0 : ℝ) := by
  ext φ; simp [Distribution.smulLeftCLM_apply, smul_eq_mul]

/-- Smooth multiplication of `Distribution.deltaDeriv 0 1`:
`g · δ₀' = g(0) • δ₀' - g'(0) • δ₀`. -/
theorem distribution_smulLeftCLM_deltaDeriv_one {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    Distribution.smulLeftCLM hg (Distribution.deltaDeriv (0 : ℝ) 1 : 𝓓'((⊤ : Opens ℝ), ℝ)) =
      g 0 • Distribution.deltaDeriv (0 : ℝ) 1 - deriv g 0 • Distribution.delta (0 : ℝ) := by
  ext φ
  have hleib : deriv (fun x ↦ g x * φ x) 0 = deriv g 0 * φ 0 + g 0 * deriv φ 0 :=
    ((hg.differentiable (by simp) 0).hasDerivAt.mul
      ((φ.contDiff.differentiable (by simp) 0).hasDerivAt)).deriv
  have hfn : (⇑(TestFunction.smulLeftCLM hg φ) : ℝ → ℝ) = fun x ↦ g x * φ x := by
    ext x; simp [TestFunction.smulLeftCLM_apply, smul_eq_mul]
  simp only [sub_apply, smul_apply, Distribution.smulLeftCLM_apply, Distribution.deltaDeriv_apply,
    Distribution.delta_apply, smul_eq_mul, iteratedDeriv_one, hfn, hleib]; ring

/-- Classical Heaviside distribution on `ℝ` in `𝓓'((⊤ : Opens ℝ), ℝ)`. -/
def heavisideClass : 𝓓'((⊤ : Opens ℝ), ℝ) := Distribution.ofFun (⊤ : Opens ℝ) unitStep volume ⊤

@[simp] theorem lineDerivOp_heavisideClass :
    ∂_{(1 : ℝ)} heavisideClass = Distribution.delta (0 : ℝ) := by
  ext φ
  have hloc : LocallyIntegrableOn unitStep (⊤ : Opens ℝ) volume :=
    (Monotone.locallyIntegrable monotone_unitStep).locallyIntegrableOn _
  rw [Distribution.lineDerivOp_apply_apply, map_neg, heavisideClass, Distribution.ofFun_apply hloc,
    Distribution.delta_apply]
  have h0 : ∫ x : ℝ, (∂_{(1 : ℝ)} φ) x • unitStep x =
      ∫ x in Ioi (0 : ℝ), deriv (φ : ℝ → ℝ) x := by
    rw [← integral_indicator measurableSet_Ioi]; refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [unitStep_of_neg hlt, smul_zero, Set.indicator_of_notMem (Set.notMem_Ioi.mpr hlt.le)]
    · rw [Set.indicator_of_mem hgt, unitStep_of_nonneg hgt.le, smul_eq_mul, mul_one,
        TestFunction.lineDerivOp_one_apply_eq_deriv]
  have hint_d : IntegrableOn (deriv (φ : ℝ → ℝ)) (Ioi (0 : ℝ)) :=
    (φ.contDiff.continuous_deriv (by simp)).integrable_of_hasCompactSupport
      φ.hasCompactSupport.deriv |>.integrableOn
  rw [h0, integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ ↦ (φ.contDiff.differentiable (by simp) t).hasDerivAt) hint_d
    (tendsto_atTop_of_hasCompactSupport φ.hasCompactSupport)]
  ring

/-- Second distributional derivative of `heavisideClass` equals `Distribution.deltaDeriv 0 1`. -/
theorem lineDerivOp_two_heavisideClass :
    ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} heavisideClass) = Distribution.deltaDeriv (0 : ℝ) 1 := by
  rw [lineDerivOp_heavisideClass]; ext φ
  rw [Distribution.lineDerivOp_apply_apply, Distribution.delta_apply, Distribution.deltaDeriv_apply,
    iteratedDeriv_one]
  change -(∂_{(1 : ℝ)} φ 0) = (-1 : ℝ) ^ 1 * deriv (⇑φ) 0
  rw [TestFunction.lineDerivOp_one_apply_eq_deriv]; ring

/-- Causal step response `y_true(t) = ex1StepSol t · η(t)` for Example 1. -/
def ex1TrueFun (t : ℝ) : ℝ := ex1StepSol t * unitStep t

/-- Classical distribution `ex1TrueFun` in `𝓓'((⊤ : Opens ℝ), ℝ)`. -/
def ex1TrueDist : 𝓓'((⊤ : Opens ℝ), ℝ) := Distribution.ofFun (⊤ : Opens ℝ) ex1TrueFun volume ⊤

theorem ex1TrueDist_eq_smulLeftCLM :
    ex1TrueDist = Distribution.smulLeftCLM contDiff_ex1StepSol heavisideClass := by
  have hloc_u : LocallyIntegrableOn unitStep (⊤ : Opens ℝ) volume :=
    (Monotone.locallyIntegrable monotone_unitStep).locallyIntegrableOn _
  have hloc_y : LocallyIntegrableOn ex1TrueFun (⊤ : Opens ℝ) volume :=
    ((locallyIntegrableOn_univ.mp hloc_u).continuous_mul contDiff_ex1StepSol.continuous |>.congr
      (Eventually.of_forall fun t ↦ by simp [ex1TrueFun])).locallyIntegrableOn _
  ext φ
  rw [ex1TrueDist, Distribution.ofFun_apply hloc_y, Distribution.smulLeftCLM_apply,
    heavisideClass, Distribution.ofFun_apply hloc_u]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp [TestFunction.smulLeftCLM_apply, ex1TrueFun, smul_eq_mul]; ring

/-- Exact distributional closed-loop ODE satisfied by `ex1TrueDist` in `𝓓'((⊤ : Opens ℝ), ℝ)`. -/
theorem ex1TrueDist_distributional_ode :
    (5 / 4 : ℝ) • ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ex1TrueDist) +
      (22 / 5 : ℝ) • ∂_{(1 : ℝ)} ex1TrueDist + (4 : ℝ) • ex1TrueDist =
    (1 / 4 : ℝ) • Distribution.deltaDeriv (0 : ℝ) 1 +
      (12 / 5 : ℝ) • Distribution.delta (0 : ℝ) + (4 : ℝ) • heavisideClass := by
  have hy' := (contDiff_infty_iff_deriv.mp contDiff_ex1StepSol).2
  have hy'' := (contDiff_infty_iff_deriv.mp hy').2
  have h1 : ∂_{(1 : ℝ)} ex1TrueDist =
      Distribution.smulLeftCLM hy' heavisideClass + (1 / 5 : ℝ) • Distribution.delta (0 : ℝ) := by
    rw [ex1TrueDist_eq_smulLeftCLM, distribution_lineDerivOp_smulLeftCLM contDiff_ex1StepSol,
      lineDerivOp_heavisideClass, distribution_smulLeftCLM_delta_zero contDiff_ex1StepSol,
      ex1StepSol_zero]
  have h2 : ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ex1TrueDist) =
      Distribution.smulLeftCLM hy'' heavisideClass +
        (152 / 125 : ℝ) • Distribution.delta (0 : ℝ) +
        (1 / 5 : ℝ) • Distribution.deltaDeriv (0 : ℝ) 1 := by
    rw [h1, LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_smul,
      distribution_lineDerivOp_smulLeftCLM hy', lineDerivOp_heavisideClass,
      distribution_smulLeftCLM_delta_zero hy', deriv_ex1StepSol_zero,
      show ∂_{(1 : ℝ)} (Distribution.delta (0 : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ)) =
        Distribution.deltaDeriv (0 : ℝ) 1 by
          rw [← lineDerivOp_heavisideClass, lineDerivOp_two_heavisideClass]]
  have hode_smul : (5 / 4 : ℝ) • Distribution.smulLeftCLM hy'' heavisideClass +
      (22 / 5 : ℝ) • Distribution.smulLeftCLM hy' heavisideClass +
      (4 : ℝ) • Distribution.smulLeftCLM contDiff_ex1StepSol heavisideClass =
      (4 : ℝ) • heavisideClass := by
    ext φ
    have hsum : (5 / 4 : ℝ) • TestFunction.smulLeftCLM hy'' φ +
        (22 / 5 : ℝ) • TestFunction.smulLeftCLM hy' φ +
        (4 : ℝ) • TestFunction.smulLeftCLM contDiff_ex1StepSol φ = (4 : ℝ) • φ := by
      ext t
      simp only [add_apply, smul_apply, TestFunction.smulLeftCLM_apply, smul_eq_mul]
      linear_combination (φ t) * ex1StepSol_ode t
    calc ((5 / 4 : ℝ) • Distribution.smulLeftCLM hy'' heavisideClass +
          (22 / 5 : ℝ) • Distribution.smulLeftCLM hy' heavisideClass +
          (4 : ℝ) • Distribution.smulLeftCLM contDiff_ex1StepSol heavisideClass) φ
        = heavisideClass ((5 / 4 : ℝ) • TestFunction.smulLeftCLM hy'' φ +
            (22 / 5 : ℝ) • TestFunction.smulLeftCLM hy' φ +
            (4 : ℝ) • TestFunction.smulLeftCLM contDiff_ex1StepSol φ) := by
          simp only [add_apply, smul_apply, Distribution.smulLeftCLM_apply, map_add, map_smul]
      _ = heavisideClass ((4 : ℝ) • φ) := by rw [hsum]
      _ = ((4 : ℝ) • heavisideClass) φ := by simp [smul_apply, map_smul]
  rw [h2, h1, ex1TrueDist_eq_smulLeftCLM]
  ext φ
  have hsmul := congrArg (fun T : 𝓓'((⊤ : Opens ℝ), ℝ) ↦ T φ) hode_smul
  simp only [add_apply, smul_apply, smul_eq_mul] at hsmul ⊢; linear_combination hsmul

/-- Raw smooth solution `ex1StepSol` fails both `y(0) = 0` and the causal distributional ODE. -/
theorem ex1StepDist_not_distributional_ode :
    ex1StepSol 0 ≠ 0 ∧
    let u := Distribution.ofFun (⊤ : Opens ℝ) ex1StepSol volume ⊤
    (5 / 4 : ℝ) • ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} u) + (22 / 5 : ℝ) • ∂_{(1 : ℝ)} u + (4 : ℝ) • u ≠
      (1 / 4 : ℝ) • Distribution.deltaDeriv (0 : ℝ) 1 +
        (12 / 5 : ℝ) • Distribution.delta (0 : ℝ) + (4 : ℝ) • heavisideClass := by
  refine ⟨by rw [ex1StepSol_zero]; norm_num, fun heq ↦ ?_⟩
  obtain ⟨χ, hχ01, hχ1, hχsupp⟩ := TestFunction.exists_cutoff_tsupport_subset
    (Ω := (⊤ : Opens ℝ)) (n := (⊤ : ℕ∞)) (K := Icc (-7 / 4 : ℝ) (-5 / 4))
    (W := Ioo (-2 : ℝ) (-1)) isCompact_Icc isOpen_Ioo
    (Icc_subset_Ioo (by norm_num) (by norm_num)) (subset_univ _)
  have hnot0 : (0 : ℝ) ∉ tsupport χ := fun h0 ↦ by have := hχsupp h0; norm_num at this
  have hχ0 : χ 0 = 0 := image_eq_zero_of_notMem_tsupport hnot0
  have hdχ0 : deriv (χ : ℝ → ℝ) 0 = 0 := by
    have hev : (χ : ℝ → ℝ) =ᶠ[𝓝 (0 : ℝ)] 0 := by
      filter_upwards [(isClosed_tsupport (f := (χ : ℝ → ℝ))).isOpen_compl.mem_nhds hnot0]
        with t ht
      exact image_eq_zero_of_notMem_tsupport ht
    simpa using hev.deriv_eq
  have hloc_u : LocallyIntegrableOn ex1StepSol (⊤ : Opens ℝ) volume :=
    contDiff_ex1StepSol.continuous.locallyIntegrable.locallyIntegrableOn _
  have hloc_step : LocallyIntegrableOn unitStep (⊤ : Opens ℝ) volume :=
    (Monotone.locallyIntegrable monotone_unitStep).locallyIntegrableOn _
  have hy' := (contDiff_infty_iff_deriv.mp contDiff_ex1StepSol).2
  have hy'' := (contDiff_infty_iff_deriv.mp hy').2
  have hχ' : ContDiff ℝ (⊤ : ℕ∞) (deriv (χ : ℝ → ℝ)) := (contDiff_infty_iff_deriv.mp χ.contDiff).2
  have hLHS : ((5 / 4 : ℝ) • ∂_{(1 : ℝ)} (∂_{(1 : ℝ)}
        (Distribution.ofFun (⊤ : Opens ℝ) ex1StepSol volume ⊤)) +
      (22 / 5 : ℝ) • ∂_{(1 : ℝ)} (Distribution.ofFun (⊤ : Opens ℝ) ex1StepSol volume ⊤) +
      (4 : ℝ) • Distribution.ofFun (⊤ : Opens ℝ) ex1StepSol volume ⊤) χ =
      ∫ t : ℝ, χ t * 4 := by
    simp only [add_apply, smul_apply, Distribution.lineDerivOp_apply_apply, map_neg,
      Distribution.ofFun_apply hloc_u, smul_eq_mul, neg_apply,
      TestFunction.lineDerivOp_one_apply_eq_deriv]
    have hd1 : ⇑(∂_{(1 : ℝ)} χ : 𝓓((⊤ : Opens ℝ), ℝ)) = fun t ↦ deriv (⇑χ) t :=
      funext (TestFunction.lineDerivOp_one_apply_eq_deriv χ)
    have hibp1 := integral_mul_deriv_of_compact contDiff_ex1StepSol χ.contDiff χ.hasCompactSupport
    have hibp2a := integral_mul_deriv_of_compact contDiff_ex1StepSol hχ' χ.hasCompactSupport.deriv
    have hibp2b := integral_mul_deriv_of_compact hy' χ.contDiff χ.hasCompactSupport
    rw [hd1, show (fun x ↦ -deriv (fun t ↦ deriv (⇑χ) t) x * ex1StepSol x) =
        fun t ↦ -(ex1StepSol t * deriv (deriv (χ : ℝ → ℝ)) t) by ext t; ring,
      show (fun x ↦ -deriv (⇑χ) x * ex1StepSol x) =
        fun t ↦ -(ex1StepSol t * deriv (χ : ℝ → ℝ) t) by ext t; ring,
      integral_neg, integral_neg, hibp2a, hibp2b, hibp1]
    have hi := fun g (hg : Continuous g) ↦
      (χ.contDiff.continuous.mul hg).integrable_of_hasCompactSupport
        (μ := volume) χ.hasCompactSupport.mul_right
    have hsw : ∀ (f : ℝ → ℝ), ∫ t : ℝ, f t * χ t = ∫ t : ℝ, χ t * f t := fun _ ↦
      integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
    have h12 : (∫ t : ℝ, (5 / 4 : ℝ) * (χ t * deriv (deriv ex1StepSol) t)) +
        (∫ t : ℝ, (22 / 5 : ℝ) * (χ t * deriv ex1StepSol t)) =
        ∫ t : ℝ, (5 / 4 : ℝ) * (χ t * deriv (deriv ex1StepSol) t) +
          (22 / 5 : ℝ) * (χ t * deriv ex1StepSol t) :=
      (integral_add ((hi _ hy''.continuous).const_mul _) ((hi _ hy'.continuous).const_mul _)).symm
    have h123 : (∫ t : ℝ, (5 / 4 : ℝ) * (χ t * deriv (deriv ex1StepSol) t) +
          (22 / 5 : ℝ) * (χ t * deriv ex1StepSol t)) +
        (∫ t : ℝ, (4 : ℝ) * (χ t * ex1StepSol t)) =
        ∫ t : ℝ, (5 / 4 : ℝ) * (χ t * deriv (deriv ex1StepSol) t) +
          (22 / 5 : ℝ) * (χ t * deriv ex1StepSol t) + 4 * (χ t * ex1StepSol t) :=
      (integral_add
        ((hi _ hy''.continuous).const_mul _ |>.add ((hi _ hy'.continuous).const_mul _))
        ((hi _ contDiff_ex1StepSol.continuous).const_mul _)).symm
    rw [hsw _, hsw _,
      show (5 / 4 : ℝ) * -(-(-(-∫ t : ℝ, χ t * deriv (deriv ex1StepSol) t))) +
        (22 / 5) * -(-∫ t : ℝ, χ t * deriv ex1StepSol t) +
        4 * ∫ t : ℝ, χ t * ex1StepSol t =
        ((∫ t : ℝ, (5 / 4 : ℝ) * (χ t * deriv (deriv ex1StepSol) t)) +
          (∫ t : ℝ, (22 / 5 : ℝ) * (χ t * deriv ex1StepSol t))) +
          (∫ t : ℝ, (4 : ℝ) * (χ t * ex1StepSol t)) by
        rw [integral_const_mul, integral_const_mul, integral_const_mul]; ring,
      h12, h123]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by
      linear_combination (χ t) * ex1StepSol_ode t)
  have hRHS : ((1 / 4 : ℝ) • (Distribution.deltaDeriv (0 : ℝ) 1 : 𝓓'((⊤ : Opens ℝ), ℝ)) +
      (12 / 5 : ℝ) • (Distribution.delta (0 : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ)) +
      (4 : ℝ) • heavisideClass) χ = 0 := by
    simp only [add_apply, smul_apply, Distribution.deltaDeriv_apply, Distribution.delta_apply,
      heavisideClass, Distribution.ofFun_apply hloc_step, smul_eq_mul, iteratedDeriv_one, hdχ0, hχ0]
    rw [integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ by
      rcases lt_or_ge t 0 with ht | ht
      · simp [unitStep_of_neg ht]
      · simp [image_eq_zero_of_notMem_tsupport (fun hm ↦ by have := (hχsupp hm).2; linarith)])]
    ring
  have hval := congrArg (fun T : 𝓓'((⊤ : Opens ℝ), ℝ) ↦ T χ) heq
  rw [hLHS, hRHS] at hval
  have hint : Integrable (fun t : ℝ ↦ χ t * (4 : ℝ)) volume :=
    (χ.contDiff.continuous.mul continuous_const).integrable_of_hasCompactSupport
      χ.hasCompactSupport.mul_right
  have hge := setIntegral_le_integral hint (Eventually.of_forall fun t ↦
    mul_nonneg (hχ01 t).1 (by norm_num)) (s := Icc (-7 / 4 : ℝ) (-5 / 4))
  rw [setIntegral_congr_fun measurableSet_Icc (fun t ht ↦ by
      rw [Eventually.self_of_nhds (mem_nhdsSet_iff_forall.mp hχ1 t ht), one_mul]),
    setIntegral_const, smul_eq_mul, Real.volume_real_Icc] at hge
  norm_num at hge; linarith

/-- Tempered multiplication of `TemperedDistribution.delta 0` by `g : ℝ → ℂ` of temperate
growth: `g · δ₀ = g(0) • δ₀`. -/
theorem tempered_smulLeftCLM_delta_zero {g : ℝ → ℂ} (hg : g.HasTemperateGrowth) :
    TemperedDistribution.smulLeftCLM ℂ g (TemperedDistribution.delta (0 : ℝ)) =
      g 0 • TemperedDistribution.delta (0 : ℝ) := by
  ext φ; simp [SchwartzMap.smulLeftCLM_apply_apply hg]

/-- Tempered multiplication of `∂₁ (TemperedDistribution.delta 0)` by `g : ℝ → ℂ` of
temperate growth: `g · δ₀' = g(0) • δ₀' - g'(0) • δ₀`. -/
theorem tempered_smulLeftCLM_deriv_delta_zero {g : ℝ → ℂ} (hg : g.HasTemperateGrowth) :
    TemperedDistribution.smulLeftCLM ℂ g (∂_{(1 : ℝ)} (TemperedDistribution.delta (0 : ℝ))) =
      g 0 • ∂_{(1 : ℝ)} (TemperedDistribution.delta (0 : ℝ)) -
        deriv g 0 • TemperedDistribution.delta (0 : ℝ) := by
  ext φ
  have hleib : deriv (fun t : ℝ ↦ g t * φ t) 0 = deriv g 0 * φ 0 + g 0 * deriv (φ : ℝ → ℂ) 0 :=
    ((hg.1.differentiable (by simp) 0).hasDerivAt.mul
      ((φ.smooth 1).differentiable (by simp) 0).hasDerivAt).deriv
  simp only [sub_apply, smul_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    TemperedDistribution.lineDerivOp_apply_apply, map_neg, TemperedDistribution.delta_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv, smul_eq_mul]
  have hfn : (⇑(SchwartzMap.smulLeftCLM ℂ g φ) : ℝ → ℂ) = fun t ↦ g t * φ t := by
    ext t; simp [SchwartzMap.smulLeftCLM_apply hg]
  rw [hfn, hleib]; ring

/-- Complex causal step response of Example 1 (`t ↦ (ex1StepSol t : ℂ)` on `t ≥ 0`). -/
def ex1TrueFunC (t : ℝ) : ℂ := if 0 ≤ t then (ex1StepSol t : ℂ) else 0

theorem memLp_ex1TrueFunC : MemLp ex1TrueFunC ⊤ volume := by
  refine memLp_top_of_bound (Measurable.ite measurableSet_Ici
    (Complex.continuous_ofReal.comp contDiff_ex1StepSol.continuous).measurable
    measurable_const).aestronglyMeasurable (12 / 5) (Eventually.of_forall fun t ↦ ?_)
  unfold ex1TrueFunC; split_ifs with ht
  · rw [Complex.norm_real, Real.norm_eq_abs]; exact ex1StepSol_bounded_Ici ht
  · norm_num

/-- Causal Example 1 response `y_true(t) = ex1StepSol t · η(t)` as a tempered distribution in
`𝓢'(ℝ, ℂ)`. -/
def ex1TrueTempered : 𝓢'(ℝ, ℂ) := (memLp_ex1TrueFunC.toLp ex1TrueFunC : 𝓢'(ℝ, ℂ))

theorem ex1TrueTempered_apply (φ : 𝓢(ℝ, ℂ)) :
    ex1TrueTempered φ = ∫ t in Ioi (0 : ℝ), (ex1StepSol t : ℂ) * φ t := by
  rw [ex1TrueTempered, MeasureTheory.Lp.toTemperedDistribution_apply]
  calc ∫ t : ℝ, φ t • memLp_ex1TrueFunC.toLp ex1TrueFunC t
      = ∫ t : ℝ, (Ioi (0 : ℝ)).indicator (fun s ↦ (ex1StepSol s : ℂ) * φ s) t := by
          refine integral_congr_ae ?_
          filter_upwards [memLp_ex1TrueFunC.coeFn_toLp, Measure.ae_ne volume (0 : ℝ)] with t ht hne
          rw [ht, smul_eq_mul]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp [ex1TrueFunC, not_le.mpr hlt, Set.indicator_of_notMem (Set.notMem_Ioi.mpr hlt.le)]
          · simp [ex1TrueFunC, hgt.le, Set.indicator_of_mem (Set.mem_Ioi.mpr hgt), mul_comm]
    _ = ∫ t in Ioi (0 : ℝ), (ex1StepSol t : ℂ) * φ t := integral_indicator measurableSet_Ioi

/-- Exact tempered distributional ODE satisfied by `ex1TrueTempered` in `𝓢'(ℝ, ℂ)`. -/
theorem ex1TrueTempered_distributional_ode :
    (5 / 4 : ℂ) • ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ex1TrueTempered) +
      (22 / 5 : ℂ) • ∂_{(1 : ℝ)} ex1TrueTempered + (4 : ℂ) • ex1TrueTempered =
    (1 / 4 : ℂ) • ∂_{(1 : ℝ)} (TemperedDistribution.delta (0 : ℝ)) +
      (12 / 5 : ℂ) • TemperedDistribution.delta (0 : ℝ) +
      (4 : ℂ) • TemperedDistribution.heavisideReal := by
  ext φ
  have hy'_b : ∀ t : ℝ, 0 ≤ t → |deriv ex1StepSol t| ≤ 3 := fun t ht ↦ by
    have hd := (hasDerivAt_dampedHarmonicStep (44 / 25) (8 / 25) (4 / 5) (3 / 5) t).deriv
    change deriv ex1StepSol t = _ at hd; rw [hd]
    have hexp : Real.exp (-(44 / 25) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ht)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have htri : |((44 / 25 : ℝ) * (4 / 5) - (8 / 25) * (3 / 5)) * Real.cos ((8 / 25) * t) +
        ((44 / 25) * (3 / 5) + (8 / 25) * (4 / 5)) * Real.sin ((8 / 25) * t)| ≤ 3 := by
      have h1 : |(152 / 125 : ℝ) * Real.cos ((8 / 25) * t)| ≤ 152 / 125 := by
        rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith [Real.abs_cos_le_one ((8 / 25) * t)]
      have h2 : |(164 / 125 : ℝ) * Real.sin ((8 / 25) * t)| ≤ 164 / 125 := by
        rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith [Real.abs_sin_le_one ((8 / 25) * t)]
      have h3 := abs_add_le ((152 / 125 : ℝ) * Real.cos ((8 / 25) * t))
        ((164 / 125 : ℝ) * Real.sin ((8 / 25) * t))
      have heq : ((44 / 25 : ℝ) * (4 / 5) - (8 / 25) * (3 / 5)) * Real.cos ((8 / 25) * t) +
          ((44 / 25) * (3 / 5) + (8 / 25) * (4 / 5)) * Real.sin ((8 / 25) * t) =
          (152 / 125 : ℝ) * Real.cos ((8 / 25) * t) +
            (164 / 125 : ℝ) * Real.sin ((8 / 25) * t) := by ring
      rw [heq]; linarith
    exact (mul_le_mul hexp htri (abs_nonneg _) zero_le_one).trans_eq (one_mul 3)
  have hy''_b : ∀ t : ℝ, 0 ≤ t → |deriv (deriv ex1StepSol) t| ≤ 22 := fun t ht ↦ by
    have h := ex1StepSol_ode t
    rw [abs_le]; constructor <;>
      linarith [abs_le.mp (ex1StepSol_bounded_Ici ht), abs_le.mp (hy'_b t ht)]
  have hibp : ∀ (u : ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (M : ℝ) (hM : ∀ t, 0 ≤ t → |u t| ≤ M)
      (M' : ℝ) (hM' : ∀ t, 0 ≤ t → |deriv u t| ≤ M') (ψ : 𝓢(ℝ, ℂ)),
      ∫ t in Ioi (0 : ℝ), (u t : ℂ) * (∂_{(1 : ℝ)} ψ) t =
        -(u 0 : ℂ) * ψ 0 - ∫ t in Ioi (0 : ℝ), ((deriv u t : ℝ) : ℂ) * ψ t :=
    fun u hu M hM M' hM' ψ ↦ by
      have hiu : ∀ χ : 𝓢(ℝ, ℂ), IntegrableOn (fun t : ℝ ↦ (u t : ℂ) * χ t) (Ioi 0) := fun χ ↦
        (χ.integrable.norm.const_mul M).integrableOn.mono'
          (((Complex.continuous_ofReal.comp hu.continuous).mul χ.continuous).aestronglyMeasurable)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right (hM t ht.le) (norm_nonneg _))
      have hidu : IntegrableOn (fun t : ℝ ↦ ((deriv u t : ℝ) : ℂ) * ψ t) (Ioi 0) :=
        (ψ.integrable.norm.const_mul M').integrableOn.mono'
          (((Complex.continuous_ofReal.comp (hu.continuous_deriv (by simp))).mul
            ψ.continuous).aestronglyMeasurable)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right (hM' t ht.le) (norm_nonneg _))
      have htot := integral_Ioi_deriv_mul_eq_sub
        (fun t _ ↦ Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
          (hu.differentiable (by simp) t).hasDerivAt)
        (fun t _ ↦ by
          simpa [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
            using ψ.hasDerivAt t)
        (hidu.add (hiu (∂_{(1 : ℝ)} ψ)))
        ((Complex.continuous_ofReal.comp hu.continuous).continuousAt.mul
          ψ.continuous.continuousAt).continuousWithinAt.tendsto
        (squeeze_zero_norm'
          (Eventually.mono (Ici_mem_atTop 0) fun t ht ↦ by
            change ‖(u t : ℂ) * ψ t‖ ≤ M * ‖ψ t‖
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _))
          (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp
            (ψ.tendsto_cocompact.mono_left atTop_le_cocompact)).const_mul M))
      simp only [Function.comp_apply, Pi.mul_apply, Complex.ofRealCLM_apply] at htot
      rw [integral_add hidu (hiu (∂_{(1 : ℝ)} ψ))] at htot; linear_combination htot
  have hy' := (contDiff_infty_iff_deriv.mp contDiff_ex1StepSol).2
  have hibp_step := hibp ex1StepSol contDiff_ex1StepSol (12 / 5)
    (fun _ ht ↦ ex1StepSol_bounded_Ici ht) 3 hy'_b
  have hibp_deriv := hibp (deriv ex1StepSol) hy' 3 hy'_b 22 hy''_b
  simp only [add_apply, smul_apply, TemperedDistribution.lineDerivOp_apply_apply, map_neg,
    ex1TrueTempered_apply, TemperedDistribution.delta_apply,
    TemperedDistribution.heavisideReal_apply, smul_eq_mul]
  rw [hibp_step (∂_{(1 : ℝ)} φ), hibp_deriv φ, hibp_step φ, ex1StepSol_zero, deriv_ex1StepSol_zero]
  have hiu : ∀ (u : ℝ → ℝ) (hc : Continuous u) (M : ℝ) (hM : ∀ t, 0 ≤ t → |u t| ≤ M),
      IntegrableOn (fun t : ℝ ↦ (u t : ℂ) * φ t) (Ioi 0) := fun u hc M hM ↦
    (φ.integrable.norm.const_mul M).integrableOn.mono'
      (((Complex.continuous_ofReal.comp hc).mul φ.continuous).aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hM t ht.le) (norm_nonneg _))
  have i1 :=
    (hiu _ ((contDiff_infty_iff_deriv.mp hy').2.continuous) 22 hy''_b).const_mul (5 / 4 : ℂ)
  have i2 := (hiu _ hy'.continuous 3 hy'_b).const_mul (22 / 5 : ℂ)
  have i3 := (hiu _ contDiff_ex1StepSol.continuous (12 / 5)
    (fun _ ht ↦ ex1StepSol_bounded_Ici ht)).const_mul (4 : ℂ)
  have h12 : (∫ t in Ioi (0 : ℝ), (5 / 4 : ℂ) * (((deriv (deriv ex1StepSol) t : ℝ) : ℂ) * φ t)) +
      (∫ t in Ioi (0 : ℝ), (22 / 5 : ℂ) * (((deriv ex1StepSol t : ℝ) : ℂ) * φ t)) =
      ∫ t in Ioi (0 : ℝ), (5 / 4 : ℂ) * (((deriv (deriv ex1StepSol) t : ℝ) : ℂ) * φ t) +
        (22 / 5 : ℂ) * (((deriv ex1StepSol t : ℝ) : ℂ) * φ t) :=
    (integral_add i1 i2).symm
  have h123 : (∫ t in Ioi (0 : ℝ), (5 / 4 : ℂ) * (((deriv (deriv ex1StepSol) t : ℝ) : ℂ) * φ t) +
        (22 / 5 : ℂ) * (((deriv ex1StepSol t : ℝ) : ℂ) * φ t)) +
      (∫ t in Ioi (0 : ℝ), (4 : ℂ) * ((ex1StepSol t : ℂ) * φ t)) =
      ∫ t in Ioi (0 : ℝ), (5 / 4 : ℂ) * (((deriv (deriv ex1StepSol) t : ℝ) : ℂ) * φ t) +
        (22 / 5 : ℂ) * (((deriv ex1StepSol t : ℝ) : ℂ) * φ t) +
        (4 : ℂ) * ((ex1StepSol t : ℂ) * φ t) :=
    (integral_add (i1.add i2) i3).symm
  have hsum : (5 / 4 : ℂ) * (∫ t in Ioi (0 : ℝ), ((deriv (deriv ex1StepSol) t : ℝ) : ℂ) * φ t) +
      (22 / 5 : ℂ) * (∫ t in Ioi (0 : ℝ), ((deriv ex1StepSol t : ℝ) : ℂ) * φ t) +
      (4 : ℂ) * (∫ t in Ioi (0 : ℝ), (ex1StepSol t : ℂ) * φ t) =
      (4 : ℂ) * (∫ t in Ioi (0 : ℝ), φ t) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      h12, h123]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have h := congrArg Complex.ofReal (ex1StepSol_ode t); push_cast at h
    linear_combination (φ t) * h
  push_cast at hsum ⊢; linear_combination hsum

/-- Equivalent formulation on `EuclideanSpace ℝ (Fin 1)` via `diracDeriv1D` and `heaviside1D`. -/
theorem ex1TrueTempered1D_distributional_ode :
    let T := TemperedDistribution.realToFin1CLE ex1TrueTempered
    let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    (5 / 4 : ℂ) • ∂_{v} (∂_{v} T) + (22 / 5 : ℂ) • ∂_{v} T + (4 : ℂ) • T =
      (1 / 4 : ℂ) • TemperedDistribution.diracDeriv1D 1 +
        (12 / 5 : ℂ) • TemperedDistribution.diracDeriv1D 0 +
        (4 : ℂ) • TemperedDistribution.heaviside1D := by
  have hmap := congrArg TemperedDistribution.realToFin1CLE ex1TrueTempered_distributional_ode
  simp only [map_add, map_smul] at hmap
  have h0 : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by ext i; simp
  rw [← TemperedDistribution.lineDerivOp_realToFin1CLE,
    ← TemperedDistribution.lineDerivOp_realToFin1CLE,
    ← TemperedDistribution.lineDerivOp_realToFin1CLE,
    TemperedDistribution.realToFin1CLE_delta, h0, ← TemperedDistribution.diracDeriv1D_zero,
    ← TemperedDistribution.diracDeriv1D_succ, ← TemperedDistribution.heaviside1D_def] at hmap
  exact hmap

/-- Smooth step-response trajectory for Example 1 PSO gains `(3.72, 10.0, 0)`. -/
def ex1PsoStepSol (t : ℝ) : ℝ :=
  dampedHarmonicStep (143 / 50) (Real.sqrt (4551 / 2500)) 1
    ((143 / 50 - 93 / 25) / Real.sqrt (4551 / 2500)) t

/-- Continuous causal PSO response `u_pso(t) = ex1PsoStepSol t · η(t)` (`K_d = 0`). -/
def ex1PsoTrueFun (t : ℝ) : ℝ := ex1PsoStepSol t * unitStep t

theorem ex1PsoStepSol_zero : ex1PsoStepSol 0 = 0 := by
  unfold ex1PsoStepSol dampedHarmonicStep; norm_num

theorem deriv_ex1PsoStepSol_zero : deriv ex1PsoStepSol 0 = 93 / 25 := by
  have hω : Real.sqrt (4551 / 2500) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h := (hasDerivAt_dampedHarmonicStep (143 / 50) (Real.sqrt (4551 / 2500)) 1
    ((143 / 50 - 93 / 25) / Real.sqrt (4551 / 2500)) 0).deriv
  change deriv ex1PsoStepSol 0 = _ at h; rw [h]
  simp only [mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, mul_one, one_mul, add_zero]
  field_simp [hω]; ring

private lemma contDiff_ex1PsoStepSol : ContDiff ℝ (⊤ : ℕ∞) ex1PsoStepSol :=
  contDiff_dampedHarmonicStep _ _ _ _

theorem continuous_ex1PsoTrueFun : Continuous ex1PsoTrueFun := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (Eventually.mono (Iio_mem_nhds hlt) fun s hs ↦ by simp [ex1PsoTrueFun, unitStep_of_neg hs])
  · rw [continuousAt_iff_continuous_left'_right']
    refine ⟨?_, ?_⟩
    · change Tendsto ex1PsoTrueFun (𝓝[Iio 0] 0) (𝓝 (ex1PsoTrueFun 0))
      rw [show ex1PsoTrueFun 0 = 0 by simp [ex1PsoTrueFun, ex1PsoStepSol_zero]]
      exact ((continuousAt_const (y := (0 : ℝ))).mono_left nhdsWithin_le_nhds).congr'
        (Eventually.mono (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Iio 0)) fun s hs ↦ by
          simp [ex1PsoTrueFun, unitStep_of_neg hs])
    · change Tendsto ex1PsoTrueFun (𝓝[Ioi 0] 0) (𝓝 (ex1PsoTrueFun 0))
      rw [show ex1PsoTrueFun 0 = ex1PsoStepSol 0 by simp [ex1PsoTrueFun]]
      exact (contDiff_ex1PsoStepSol.continuous.continuousAt.mono_left nhdsWithin_le_nhds).congr'
        (Eventually.mono (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)) fun s hs ↦ by
          simp [ex1PsoTrueFun, unitStep_of_nonneg (le_of_lt hs)])
  · exact contDiff_ex1PsoStepSol.continuous.continuousAt.congr
      (Eventually.mono (Ioi_mem_nhds hgt) fun s hs ↦ by
        simp [ex1PsoTrueFun, unitStep_of_nonneg (le_of_lt hs)])

/-- The continuous causal PSO response `ex1PsoTrueFun` solves
`-u'' - (143/25) u' = (10 u - 10 η) - (93/25) δ₀` in `ODE.IsDistributionalDampedSecondOrderSol`. -/
theorem isDistributionalDampedSecondOrderSol_ex1PsoTrueFun :
    ODE.IsDistributionalDampedSecondOrderSol (143 / 25)
      (fun s ↦ 10 * ex1PsoTrueFun s - 10 * unitStep s)
      (ENNReal.ofReal (93 / 25) • Measure.dirac 0) ex1PsoTrueFun := by
  have hc_u := continuous_ex1PsoTrueFun
  have hg_loc : LocallyIntegrable (fun s ↦ 10 * ex1PsoTrueFun s - 10 * unitStep s) volume :=
    (continuous_const.mul hc_u).locallyIntegrable.sub
      (Monotone.locallyIntegrable fun _ _ h ↦
        mul_le_mul_of_nonneg_left (monotone_unitStep h) (by norm_num))
  refine ⟨Continuous.locallyIntegrable hc_u, hg_loc, ⟨fun _ ↦ ⟨univ, univ_mem, by simp⟩⟩,
    fun φ hφ hφ_cs ↦ ?_⟩
  have hsq : Real.sqrt (4551 / 2500) ^ 2 = 4551 / 2500 := Real.sq_sqrt (by norm_num)
  have hode : ∀ s : ℝ, deriv (deriv ex1PsoStepSol) s + (143 / 25) * deriv ex1PsoStepSol s +
      10 * ex1PsoStepSol s = 10 := fun s ↦ by
    have h := dampedHarmonicStep_ode (143 / 50) (Real.sqrt (4551 / 2500)) 1
      ((143 / 50 - 93 / 25) / Real.sqrt (4551 / 2500)) s
    change deriv (deriv ex1PsoStepSol) s + (2 * (143 / 50)) * deriv ex1PsoStepSol s +
      ((143 / 50) ^ 2 + Real.sqrt (4551 / 2500) ^ 2) * ex1PsoStepSol s =
      (143 / 50) ^ 2 + Real.sqrt (4551 / 2500) ^ 2 at h
    rw [hsq] at h; linarith
  have hφ_inf : ContDiff ℝ (⊤ : ℕ∞) φ := by simpa using hφ
  have hφ' : ContDiff ℝ (⊤ : ℕ∞) (deriv φ) := (contDiff_infty_iff_deriv.mp hφ_inf).2
  have hdy := (contDiff_infty_iff_deriv.mp contDiff_ex1PsoStepSol).2
  have hsplit_lhs : ∫ s : ℝ, ex1PsoTrueFun s * ((143 / 25) * deriv φ s - deriv (deriv φ) s) =
      ∫ s in Ioi (0 : ℝ), ex1PsoStepSol s * ((143 / 25) * deriv φ s - deriv (deriv φ) s) := by
    rw [← integral_indicator measurableSet_Ioi]; refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with s hs
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · simp [ex1PsoTrueFun, unitStep_of_neg hlt, Set.indicator_of_notMem (Set.notMem_Ioi.mpr hlt.le)]
    · rw [ex1PsoTrueFun, unitStep_of_nonneg hgt.le, mul_one,
        Set.indicator_of_mem (Set.mem_Ioi.mpr hgt)]
  have hsplit_rhs : ∫ s : ℝ, (10 * ex1PsoTrueFun s - 10 * unitStep s) * φ s =
      ∫ s in Ioi (0 : ℝ), (10 * ex1PsoStepSol s - 10) * φ s := by
    rw [← integral_indicator measurableSet_Ioi]; refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with s hs
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · simp [ex1PsoTrueFun, unitStep_of_neg hlt, Set.indicator_of_notMem (Set.notMem_Ioi.mpr hlt.le)]
    · rw [ex1PsoTrueFun, unitStep_of_nonneg hgt.le, mul_one, mul_one,
        Set.indicator_of_mem (Set.mem_Ioi.mpr hgt)]
  have hibp1 := integral_Ioi_mul_deriv_of_compact contDiff_ex1PsoStepSol hφ_inf hφ_cs
  have hibp2a := integral_Ioi_mul_deriv_of_compact contDiff_ex1PsoStepSol hφ' hφ_cs.deriv
  have hibp2b := integral_Ioi_mul_deriv_of_compact hdy hφ_inf hφ_cs
  have hi_l1 :=
    (contDiff_ex1PsoStepSol.continuous.mul hφ'.continuous).integrable_of_hasCompactSupport
      (μ := volume) hφ_cs.deriv.mul_left |>.integrableOn (s := Ioi 0)
  have hi_l2 := (contDiff_ex1PsoStepSol.continuous.mul
    (hφ'.continuous_deriv (by simp))).integrable_of_hasCompactSupport
    (μ := volume) hφ_cs.deriv.deriv.mul_left |>.integrableOn (s := Ioi 0)
  have hsub_lhs : ∫ s in Ioi (0 : ℝ), ex1PsoStepSol s * ((143 / 25) * deriv φ s -
        deriv (deriv φ) s) =
      (143 / 25) * (∫ s in Ioi (0 : ℝ), ex1PsoStepSol s * deriv φ s) -
        ∫ s in Ioi (0 : ℝ), ex1PsoStepSol s * deriv (deriv φ) s := by
    have hsplit : (∫ s in Ioi (0 : ℝ), (143 / 25) * (ex1PsoStepSol s * deriv φ s)) -
        ∫ s in Ioi (0 : ℝ), ex1PsoStepSol s * deriv (deriv φ) s =
        ∫ s in Ioi (0 : ℝ), (143 / 25) * (ex1PsoStepSol s * deriv φ s) -
          ex1PsoStepSol s * deriv (deriv φ) s :=
      (integral_sub (hi_l1.const_mul _) hi_l2).symm
    rw [show (fun s ↦ ex1PsoStepSol s * ((143 / 25) * deriv φ s - deriv (deriv φ) s)) =
        fun s ↦ (143 / 25) * (ex1PsoStepSol s * deriv φ s) -
          ex1PsoStepSol s * deriv (deriv φ) s from funext fun _ ↦ by ring, ← hsplit,
      integral_const_mul]
  have hi_dy := (hdy.continuous.mul hφ.continuous).integrable_of_hasCompactSupport
    (μ := volume) hφ_cs.mul_left |>.integrableOn (s := Ioi 0)
  have hi_ddy :=
    ((hdy.continuous_deriv (by simp)).mul hφ.continuous).integrable_of_hasCompactSupport
      (μ := volume) hφ_cs.mul_left |>.integrableOn (s := Ioi 0)
  have hsum_ode : -(∫ s in Ioi (0 : ℝ), deriv (deriv ex1PsoStepSol) s * φ s) -
      (143 / 25) * ∫ s in Ioi (0 : ℝ), deriv ex1PsoStepSol s * φ s =
      ∫ s in Ioi (0 : ℝ), (10 * ex1PsoStepSol s - 10) * φ s := by
    have hsplit : (∫ s in Ioi (0 : ℝ), -(deriv (deriv ex1PsoStepSol) s * φ s)) -
        ∫ s in Ioi (0 : ℝ), (143 / 25) * (deriv ex1PsoStepSol s * φ s) =
        ∫ s in Ioi (0 : ℝ), -(deriv (deriv ex1PsoStepSol) s * φ s) -
          (143 / 25) * (deriv ex1PsoStepSol s * φ s) :=
      (integral_sub hi_ddy.neg (hi_dy.const_mul _)).symm
    rw [← integral_neg, ← integral_const_mul, hsplit]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
      have h := hode s; linear_combination -(φ s) * h
  have hdirac : ∫ s : ℝ, φ s ∂(ENNReal.ofReal (93 / 25) • Measure.dirac (0 : ℝ)) =
      (93 / 25) * φ 0 := by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
  change (∫ s : ℝ, ex1PsoTrueFun s * ((143 / 25) * deriv φ s - deriv (deriv φ) s)) =
    (∫ s : ℝ, (10 * ex1PsoTrueFun s - 10 * unitStep s) * φ s) -
      ∫ s : ℝ, φ s ∂(ENNReal.ofReal (93 / 25) • Measure.dirac (0 : ℝ))
  rw [hsplit_lhs, hsplit_rhs, hsub_lhs, hibp1, hibp2a, hibp2b, ex1PsoStepSol_zero,
    deriv_ex1PsoStepSol_zero, hdirac]
  linarith

theorem ex1PsoTrueFun_deriv_jump_eq :
    HasDerivWithinAt ex1PsoTrueFun 0 (Iic 0) 0 ∧
    HasDerivWithinAt ex1PsoTrueFun (93 / 25) (Ici 0) 0 ∧
    (93 / 25 : ℝ) - 0 = ((ENNReal.ofReal (93 / 25) • Measure.dirac (0 : ℝ)) {0}).toReal := by
  have hL : HasDerivWithinAt ex1PsoTrueFun 0 (Iic 0) 0 :=
    (hasDerivWithinAt_const 0 (Iic 0) (0 : ℝ)).congr (fun s hs ↦ by
      rcases lt_or_eq_of_le hs with h | rfl
      · simp [ex1PsoTrueFun, unitStep_of_neg h]
      · simp [ex1PsoTrueFun, ex1PsoStepSol_zero]) (by simp [ex1PsoTrueFun, ex1PsoStepSol_zero])
  have hR : HasDerivWithinAt ex1PsoTrueFun (93 / 25) (Ici 0) 0 := by
    have hd : HasDerivAt ex1PsoStepSol (93 / 25) 0 := by
      have h := hasDerivAt_dampedHarmonicStep (143 / 50) (Real.sqrt (4551 / 2500)) 1
        ((143 / 50 - 93 / 25) / Real.sqrt (4551 / 2500)) 0
      have hω : Real.sqrt (4551 / 2500) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      change HasDerivAt ex1PsoStepSol _ 0 at h
      convert h using 1
      simp only [mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, mul_one, one_mul, add_zero]
      field_simp [hω]; ring
    exact hd.hasDerivWithinAt.congr (fun s hs ↦ by simp [ex1PsoTrueFun, unitStep_of_nonneg hs])
      (by simp [ex1PsoTrueFun])
  exact ⟨hL, hR, isDistributionalDampedSecondOrderSol_ex1PsoTrueFun.deriv_jump_eq
    continuous_ex1PsoTrueFun hL hR⟩

end ExampleOne

end Papers.arxiv_2501_00820
