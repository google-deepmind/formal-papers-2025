module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Partohaghighi, Roummel Marcia,
   YangQuan Chen, "More Optimal Fractional-Order Stochastic Gradient Descent for Non-Convex
   Optimization Problems", arXiv:2505.02985 (v1), https://arxiv.org/abs/2505.02985. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02985.Convergence
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Section V Autoregressive $\mathrm{AR}(p)$ Model and Stochastic Non-Vacuity Witness

Formalization of Section V (Eq. (41), lines 921–924) and the full
stochastic intended-domain non-vacuity witness for `arXiv:2505.02985v1`, proved under standard
Lean axioms:

1. **Autoregressive $\mathrm{AR}(p)$ System Identification Model** (Section V,
   Eq. (41)): `arOutput`, quadratic regret loss `arLoss`, nonnegativity `arLoss_nonneg`, noiseless
   zero regret `arLoss_true_param_noiseless`, Fréchet gradient `arLossGrad`, noiseless gradient
   vanishing `arLossGrad_true_param_noiseless`, exact $\|\phi(k)\|^2$-smoothness
   `hasLipschitzGrad_arLoss`, concrete $\mathrm{AR}(2)$ true parameters $(1.5, -0.7)$
   (`ar2TrueParams`), and the Section V adaptive exponent containment bounds
   `ar2_adaptiveFracOrder_mem_Icc` and `ar2_twoSedAdaptiveFracOrder_mem_Icc`.
2. **Full Stochastic Intended-Domain Non-Vacuity Witness**
   (`exists_intended_domain_nonconvex_2sedfosgd_witness`): constructs a genuine multi-layer
   non-convex objective $f(\theta) = \frac{1}{2}(1 - \cos \theta_{0,0}) + \frac{1}{2}(1 - \cos
   \theta_{1,0})$ on `LayerEuclideanSpace (fun _ : Fin 2 ↦ 1)` together with the infinite product
   coin-flip probability space `(ℕ → Bool, Measure.infinitePi ...)`, natural cylindrical filtration
   `ℱ`, causal noisy stochastic gradients with strictly positive variance $1 / 4 \le \sigma^2$,
   and the online 2SED-adapted `twoSedFosgdAdaptiveTrajectory` jointly satisfying every hypothesis
   and conclusion of Lemma 1, Proposition 5.1, Lemma 2, and Theorem 3.

## Main declarations

- `Papers.arxiv_2505_02985.arOutput`, `Papers.arxiv_2505_02985.arLoss`,
  `Papers.arxiv_2505_02985.arLoss_nonneg`,
  `Papers.arxiv_2505_02985.arLoss_true_param_noiseless`,
  `Papers.arxiv_2505_02985.arLossGrad`,
  `Papers.arxiv_2505_02985.arLossGrad_true_param_noiseless`,
  `Papers.arxiv_2505_02985.hasLipschitzGrad_arLoss`,
  `Papers.arxiv_2505_02985.ar2TrueParams`,
  `Papers.arxiv_2505_02985.ar2_adaptiveFracOrder_mem_Icc`,
  `Papers.arxiv_2505_02985.ar2_twoSedAdaptiveFracOrder_mem_Icc`.
- `Papers.arxiv_2505_02985.exists_intended_domain_nonconvex_2sedfosgd_witness`.

## Source correspondence

- `nonconvex-cdc25.tex`, Section V (lines 917–925, Eq. (41)).
  Empirical simulation plots (Figures 1–6) are experimental figures
  rather than mathematical theorems.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_02985

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace Topology

/-! ### Section V: Autoregressive $\mathrm{AR}(p)$ System Identification Model -/

section AutoregressiveModel

/-- Autoregressive $\mathrm{AR}(p)$ output equation
$y(k) = \sum_{i=1}^p a_i y(k - i) + \xi(k) = \langle \phi(k), a \rangle + \xi(k)$
(Section V, Eq. (41), lines 920–924). -/
@[nolint defsWithUnderscore]
def arOutput {p : ℕ} (a φ : EuclideanSpace ℝ (Fin p)) (ξ_k : ℝ) : ℝ := ⟪φ, a⟫ + ξ_k

/-- Definitional expansion of `arOutput`. -/
theorem arOutput_def {p : ℕ} (a φ : EuclideanSpace ℝ (Fin p)) (ξ_k : ℝ) :
    arOutput a φ ξ_k = ⟪φ, a⟫ + ξ_k := by rfl

/-- Instantaneous quadratic regret (loss) function
$J_k(\hat{\theta}) = \frac{1}{2} (y(k) - \phi(k)^\top \hat{\theta})^2$ for the $\mathrm{AR}(p)$
system identification task (Section V, line 924). -/
@[nolint defsWithUnderscore]
def arLoss {p : ℕ} (y_k : ℝ) (φ θ_hat : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / 2 : ℝ) * (y_k - ⟪φ, θ_hat⟫) ^ 2

/-- Definitional expansion of `arLoss`. -/
theorem arLoss_def {p : ℕ} (y_k : ℝ) (φ θ_hat : EuclideanSpace ℝ (Fin p)) :
    arLoss y_k φ θ_hat = (1 / 2 : ℝ) * (y_k - ⟪φ, θ_hat⟫) ^ 2 := by rfl

/-- Nonnegativity of the $\mathrm{AR}(p)$ loss function $J_k(\hat{\theta}) \ge 0$. -/
theorem arLoss_nonneg {p : ℕ} (y_k : ℝ) (φ θ_hat : EuclideanSpace ℝ (Fin p)) :
    0 ≤ arLoss y_k φ θ_hat := by rw [arLoss_def]; positivity

/-- In the noiseless case $\xi(k) = 0$, the true parameter $\hat{\theta} = a$ achieves zero
regret $J_k(a) = 0$. -/
@[simp, grind =]
theorem arLoss_true_param_noiseless {p : ℕ} (a φ : EuclideanSpace ℝ (Fin p)) :
    arLoss (arOutput a φ 0) φ a = 0 := by simp [arLoss, arOutput]

/-- Gradient of the $\mathrm{AR}(p)$ quadratic loss:
$\nabla J_k(\hat{\theta}) = (\langle \phi(k), \hat{\theta} \rangle - y(k)) \phi(k)$
(Section V, line 924). -/
@[nolint defsWithUnderscore]
def arLossGrad {p : ℕ} (y_k : ℝ) (φ θ_hat : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) := (⟪φ, θ_hat⟫ - y_k) • φ

/-- Definitional expansion of `arLossGrad`. -/
theorem arLossGrad_def {p : ℕ} (y_k : ℝ) (φ θ_hat : EuclideanSpace ℝ (Fin p)) :
    arLossGrad y_k φ θ_hat = (⟪φ, θ_hat⟫ - y_k) • φ := by rfl

/-- The $\mathrm{AR}(p)$ loss $J_k$ is $\|\phi(k)\|^2$-smooth with exact Fréchet gradient
`arLossGrad y_k φ`. -/
theorem hasLipschitzGrad_arLoss {p : ℕ} (y_k : ℝ) (φ : EuclideanSpace ℝ (Fin p)) :
    TauCeti.HasLipschitzGrad (‖φ‖ ^ 2) (arLoss y_k φ) (arLossGrad y_k φ) := by
  refine ⟨sq_nonneg ‖φ‖, fun θ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩
  · have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin p) ↦ y_k - ⟪φ, x⟫)
        (-(innerSL ℝ φ)) θ := ((innerSL ℝ φ).hasFDerivAt (x := θ)).const_sub y_k
    have hsq : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2) (y_k - ⟪φ, θ⟫) (y_k - ⟪φ, θ⟫) := by
      convert (hasDerivAt_pow 2 (y_k - ⟪φ, θ⟫)).const_mul (1 / 2 : ℝ) using 1; ring
    have hcomp := hsq.comp_hasFDerivAt θ hlin
    change HasFDerivAt (arLoss y_k φ) ((y_k - ⟪φ, θ⟫) • (-(innerSL ℝ φ))) θ at hcomp
    refine hcomp.congr_fderiv ?_
    ext v; simp only [smul_apply, neg_apply, innerSL_apply_apply,
      arLossGrad_def, real_inner_smul_left, smul_eq_mul]; ring
  · rw [arLossGrad_def, arLossGrad_def, ← sub_smul,
      show (⟪φ, θ₁⟫ - y_k) - (⟪φ, θ₂⟫ - y_k) = ⟪φ, θ₁ - θ₂⟫ by rw [inner_sub_right]; ring,
      norm_smul, Real.norm_eq_abs]
    calc |⟪φ, θ₁ - θ₂⟫| * ‖φ‖
        ≤ (‖φ‖ * ‖θ₁ - θ₂‖) * ‖φ‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm φ (θ₁ - θ₂)) (norm_nonneg φ)
      _ = ‖φ‖ ^ 2 * ‖θ₁ - θ₂‖ := by ring

/-- Concrete $\mathrm{AR}(2)$ true parameter vector $(a_1, a_2) = (1.5, -0.7)$ studied in the
Section V Gaussian and $\alpha$-stable experiments (line 924). -/
@[nolint defsWithUnderscore]
def ar2TrueParams : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, -7 / 10]

/-- First coordinate $a_1 = 1.5$ of `ar2TrueParams`. -/
@[simp, grind =] theorem ar2TrueParams_zero : ar2TrueParams 0 = 3 / 2 := by rfl

/-- Second coordinate $a_2 = -0.7$ of `ar2TrueParams`. -/
@[simp, grind =] theorem ar2TrueParams_one : ar2TrueParams 1 = -7 / 10 := by rfl

/-- Experimental adaptive exponent hyperparameters $\alpha_0 = 0.98$, $\beta = 0.01$ from
Section V (line 924) guarantee $\alpha_t^{(\ell)} \in [0.97, 0.98] \subseteq (0, 1]$ for all
$0 \le d_{\mathrm{cur}} \le d_{\max}$ with $d_{\max} > 0$. -/
theorem ar2_adaptiveFracOrder_mem_Icc {dCur dMax : ℝ} (h0 : 0 ≤ dCur) (hle : dCur ≤ dMax)
    (hMax : 0 < dMax) :
    adaptiveFracOrder (98 / 100) (1 / 100) dCur dMax ∈ Set.Icc (97 / 100 : ℝ) (98 / 100) ∧
      adaptiveFracOrder (98 / 100) (1 / 100) dCur dMax ∈ Set.Ioc (0 : ℝ) 1 := by
  have hIcc := adaptiveFracOrder_mem_Icc (α₀ := 98 / 100) (β := 1 / 100)
    (by norm_num) h0 hle hMax
  rw [show (98 / 100 : ℝ) - 1 / 100 = 97 / 100 by norm_num] at hIcc
  exact ⟨hIcc, ⟨by linarith [hIcc.1], by linarith [hIcc.2]⟩⟩

/-- In the noiseless case $\xi(k) = 0$, the Fréchet gradient of the $\mathrm{AR}(p)$ loss
vanishes at the true parameter $\hat{\theta} = a$. -/
@[simp, grind =]
theorem arLossGrad_true_param_noiseless {p : ℕ} (a φ : EuclideanSpace ℝ (Fin p)) :
    arLossGrad (arOutput a φ 0) φ a = 0 := by simp [arLossGrad, arOutput]

/-- With the experimental adaptive exponent hyperparameters $\alpha_0 = 0.98$ and $\beta = 0.01$,
the online 2SED-adapted fractional order `twoSedAdaptiveFracOrder` lies in
$[0.97, 0.98] \subseteq (0, 1]$ for all iterations and layers. -/
theorem ar2_twoSedAdaptiveFracOrder_mem_Icc {K : ℕ} {d : Fin K → ℕ}
    (hd_pos : 0 < ∑ k : Fin K, d k) {γ ζ ε ξ G σ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) (hξ : 0 < ξ)
    (hGσ : 0 < G ^ 2 + σ ^ 2) (g : ℕ → LayerEuclideanSpace d)
    (hg_bound : ∀ t j, ‖g t j‖ ≤ Real.sqrt (σ ^ 2 + G ^ 2)) (t : ℕ) (j : Fin K) :
    twoSedAdaptiveFracOrder (98 / 100) (1 / 100) γ ζ ε ξ G σ g t j ∈
        Set.Icc (97 / 100 : ℝ) (98 / 100) ∧
      twoSedAdaptiveFracOrder (98 / 100) (1 / 100) γ ζ ε ξ G σ g t j ∈ Set.Ioc (0 : ℝ) 1 := by
  have hIcc := twoSedAdaptiveFracOrder_mem_Icc hd_pos (α₀ := 98 / 100) (β := 1 / 100)
    (by norm_num) hγ0 hγ1 hζ0 hζ1 hε0 hε1 hξ hGσ g hg_bound t j
  rw [show (98 / 100 : ℝ) - 1 / 100 = 97 / 100 by norm_num] at hIcc
  exact ⟨hIcc, ⟨by linarith [hIcc.1], by linarith [hIcc.2]⟩⟩

end AutoregressiveModel

/-! ### Full Stochastic Intended-Domain Non-Vacuity Witness -/

section StochasticNonVacuityWitness

private abbrev WitnessSpace : Type := LayerEuclideanSpace (fun _ : Fin 2 ↦ 1)

private def witnessCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_witnessCoinMeasure : IsProbabilityMeasure witnessCoinMeasure :=
  ⟨by
    simp only [witnessCoinMeasure, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩

private def witnessObj (θ : WitnessSpace) : ℝ :=
  (1 / 2 : ℝ) * (1 - Real.cos (θ 0 0)) + (1 / 2 : ℝ) * (1 - Real.cos (θ 1 0))

private def witnessGradF (θ : WitnessSpace) : WitnessSpace :=
  WithLp.toLp 2 fun j : Fin 2 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 2 : ℝ) * Real.sin (θ j 0)

private def witnessNoiseVec (b : Bool) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ if b then (1 / 2 : ℝ) else -(1 / 2 : ℝ)

private def witnessNoise (t : ℕ) (ω : ℕ → Bool) : WitnessSpace :=
  WithLp.toLp 2 fun _ : Fin 2 ↦ witnessNoiseVec (ω t)

private def witnessStochGrad (ω : ℕ → Bool) (t : ℕ) : WitnessSpace :=
  witnessGradF (twoSedFosgdAdaptiveTrajectory (1 / 2) (3 / 4) 1 (98 / 100) (1 / 100)
    (1 / 2) (1 / 2) (1 / 2) 1 1 1 0
    (fun s ↦ if _h : s < t then witnessStochGrad ω s else 0) t) + witnessNoise t ω
termination_by t

private lemma witnessStochGrad_eq (ω : ℕ → Bool) (t : ℕ) :
    witnessStochGrad ω t =
      witnessGradF (twoSedFosgdAdaptiveTrajectory (1 / 2) (3 / 4) 1 (98 / 100) (1 / 100)
        (1 / 2) (1 / 2) (1 / 2) 1 1 1 0 (witnessStochGrad ω) t) + witnessNoise t ω := by
  rw [witnessStochGrad]
  congr 2
  exact twoSedFosgdAdaptiveTrajectory_congr (1 / 2) (3 / 4) 1 (98 / 100) (1 / 100)
    (1 / 2) (1 / 2) (1 / 2) 1 1 1 0 t fun s hs ↦ by simp [hs]

private lemma witnessGradF_layer_norm (θ : WitnessSpace) (j : Fin 2) :
    ‖witnessGradF θ j‖ = (1 / 2 : ℝ) * |Real.sin (θ j 0)| := by
  have hsq : ‖witnessGradF θ j‖ ^ 2 = ((1 / 2 : ℝ) * |Real.sin (θ j 0)|) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
    simp only [witnessGradF, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  nlinarith [norm_nonneg (witnessGradF θ j), abs_nonneg (Real.sin (θ j 0))]

private lemma witnessNoiseVec_norm (b : Bool) : ‖witnessNoiseVec b‖ = 1 / 2 := by
  have hsq : ‖witnessNoiseVec b‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
    cases b <;> norm_num [witnessNoiseVec]
  nlinarith [norm_nonneg (witnessNoiseVec b)]

private lemma hasLipschitzGrad_witnessObj : TauCeti.HasLipschitzGrad 1 witnessObj witnessGradF := by
  let proj : Fin 2 → WitnessSpace →L[ℝ] ℝ := fun j ↦
    (EuclideanSpace.proj (0 : Fin 1)).comp
      (PiLp.proj 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) j)
  refine ⟨zero_le_one, fun θ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩
  · have hterm : ∀ j : Fin 2, HasFDerivAt
        (fun x : WitnessSpace ↦ (1 / 2 : ℝ) * (1 - Real.cos (proj j x)))
        (((1 / 2 : ℝ) * Real.sin (proj j θ)) • proj j) θ := fun j ↦ by
      have hd1 := (Real.hasDerivAt_cos (proj j θ)).comp_hasFDerivAt θ (proj j).hasFDerivAt
      have hd2 := (hd1.const_sub (1 : ℝ)).const_mul (1 / 2 : ℝ)
      refine hd2.congr_fderiv ?_
      ext v; simp; ring
    have hsum := (hterm 0).add (hterm 1)
    refine hsum.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
    change (1 / 2 : ℝ) * Real.sin (θ 0 0) * v 0 0 + (1 / 2 : ℝ) * Real.sin (θ 1 0) * v 1 0 =
      v 0 0 * ((1 / 2 : ℝ) * Real.sin (θ 0 0)) + v 1 0 * ((1 / 2 : ℝ) * Real.sin (θ 1 0))
    ring
  · have hsin : ∀ j : Fin 2, |Real.sin (θ₁ j 0) - Real.sin (θ₂ j 0)| ≤ |θ₁ j 0 - θ₂ j 0| :=
      fun j ↦ by
        have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := Real.sin) (f' := Real.cos) (s := Set.univ)
          (fun u _ ↦ (Real.hasDerivAt_sin u).hasDerivWithinAt)
          (fun u _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one u)
          convex_univ (Set.mem_univ (θ₂ j 0)) (Set.mem_univ (θ₁ j 0))
        simpa [Real.norm_eq_abs] using h
    have hsq : ‖witnessGradF θ₁ - witnessGradF θ₂‖ ^ 2 ≤ ‖θ₁ - θ₂‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Fin.sum_univ_one]
      have h1 : ‖(witnessGradF θ₁ - witnessGradF θ₂) j 0‖ =
          (1 / 2 : ℝ) * |Real.sin (θ₁ j 0) - Real.sin (θ₂ j 0)| := by
        change |(1 / 2 : ℝ) * Real.sin (θ₁ j 0) - (1 / 2 : ℝ) * Real.sin (θ₂ j 0)| = _
        rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h2 : ‖(θ₁ - θ₂) j 0‖ = |θ₁ j 0 - θ₂ j 0| := rfl
      rw [h1, h2]
      have hj := hsin j
      nlinarith [abs_nonneg (Real.sin (θ₁ j 0) - Real.sin (θ₂ j 0)),
        abs_nonneg (θ₁ j 0 - θ₂ j 0)]
    rw [one_mul]
    nlinarith [norm_nonneg (witnessGradF θ₁ - witnessGradF θ₂), norm_nonneg (θ₁ - θ₂)]

private lemma witnessGradF_norm_le_one (θ : WitnessSpace) : ‖witnessGradF θ‖ ≤ 1 := by
  have hsq : ‖witnessGradF θ‖ ^ 2 ≤ 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, witnessGradF_layer_norm, witnessGradF_layer_norm]
    have h0 : |Real.sin (θ 0 0)| ≤ 1 := Real.abs_sin_le_one _
    have h1 : |Real.sin (θ 1 0)| ≤ 1 := Real.abs_sin_le_one _
    nlinarith [abs_nonneg (Real.sin (θ 0 0)), abs_nonneg (Real.sin (θ 1 0))]
  nlinarith [norm_nonneg (witnessGradF θ)]

private lemma witnessStochGrad_layer_norm_le (ω : ℕ → Bool) (t : ℕ) (j : Fin 2) :
    ‖witnessStochGrad ω t j‖ ≤ Real.sqrt ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) := by
  rw [witnessStochGrad_eq]
  set x := twoSedFosgdAdaptiveTrajectory (1 / 2) (3 / 4) 1 (98 / 100) (1 / 100)
    (1 / 2) (1 / 2) (1 / 2) 1 1 1 0 (witnessStochGrad ω) t
  have htri : ‖(witnessGradF x + witnessNoise t ω) j‖ ≤
      ‖witnessGradF x j‖ + ‖witnessNoise t ω j‖ :=
    norm_add_le (witnessGradF x j) (witnessNoise t ω j)
  have h1 : ‖witnessGradF x j‖ ≤ 1 / 2 := by
    rw [witnessGradF_layer_norm]; linarith [Real.abs_sin_le_one (x j 0)]
  have h2 : ‖witnessNoise t ω j‖ = 1 / 2 := witnessNoiseVec_norm (ω t)
  have hsqrt : (1 : ℝ) ≤ Real.sqrt ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  linarith

private lemma stronglyMeasurable_witnessStochGrad :
    let mCoord : ℕ → MeasurableSpace (ℕ → Bool) := fun n ↦
      MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω n) inferInstance
    let ℱ : ℕ → MeasurableSpace (ℕ → Bool) := fun t ↦ ⨆ n ∈ Set.Iio t, mCoord n
    ∀ t : ℕ, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ witnessStochGrad ω t) := by
  intro mCoord ℱ t
  have hℱ_mono : Monotone ℱ := fun a b hab ↦
    biSup_mono fun n hn ↦ lt_of_lt_of_le hn hab
  induction t using Nat.strongRecOn with
  | ind t ih =>
    let g_trunc : ℕ → (ℕ → Bool) → WitnessSpace := fun s ω ↦
      if h : s < t then witnessStochGrad ω s else 0
    have hg_trunc : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g_trunc s) := fun s ↦ by
      by_cases hs : s < t
      · simp only [g_trunc, hs, ↓reduceDIte]
        exact ih s hs
      · simp only [g_trunc, hs, ↓reduceDIte]
        exact stronglyMeasurable_const
    have hθ_meas : StronglyMeasurable[ℱ t] (fun ω ↦
        twoSedFosgdAdaptiveTrajectory (1 / 2) (3 / 4) 1 (98 / 100) (1 / 100)
          (1 / 2) (1 / 2) (1 / 2) 1 1 1 0 (fun s ↦ g_trunc s ω) t) :=
      stronglyMeasurable_twoSedFosgdAdaptiveTrajectory hℱ_mono (1 / 2) (3 / 4) 1 (98 / 100)
        (1 / 100) (1 / 2) (1 / 2) (1 / 2) 1 1 1 0 g_trunc hg_trunc t
    have hgrad_cont : Continuous witnessGradF := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
          continuous_const.mul (Real.continuous_sin.comp
            ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp
              (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) j)))))
    have h1 : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦
        witnessGradF (twoSedFosgdAdaptiveTrajectory (1 / 2) (3 / 4) 1 (98 / 100) (1 / 100)
          (1 / 2) (1 / 2) (1 / 2) 1 1 1 0 (fun s ↦ g_trunc s ω) t)) :=
      (hgrad_cont.comp_stronglyMeasurable hθ_meas).mono (hℱ_mono (Nat.le_succ t))
    have hm_le : mCoord t ≤ ℱ (t + 1) :=
      le_iSup₂_of_le t (Set.mem_Iio.mpr (Nat.lt_succ_self t)) le_rfl
    have h2 : StronglyMeasurable[ℱ (t + 1)] (witnessNoise t) := by
      have hcoord : Measurable[mCoord t] (fun ω : ℕ → Bool ↦ ω t) := comap_measurable _
      have hfn : Measurable (fun b : Bool ↦ WithLp.toLp 2 fun _ : Fin 2 ↦ witnessNoiseVec b) :=
        measurable_of_countable _
      exact ((hfn.comp hcoord).stronglyMeasurable).mono hm_le
    have heq : (fun ω ↦ witnessStochGrad ω t) = fun ω ↦
        witnessGradF (twoSedFosgdAdaptiveTrajectory (1 / 2) (3 / 4) 1 (98 / 100) (1 / 100)
          (1 / 2) (1 / 2) (1 / 2) 1 1 1 0 (fun s ↦ g_trunc s ω) t) + witnessNoise t ω :=
      funext fun ω ↦ by rw [witnessStochGrad]
    rw [heq]
    exact h1.add h2

/-- **Full Stochastic Intended-Domain Non-Vacuity Theorem**:
Exhibits a concrete 2-layer non-convex $L$-smooth bounded-gradient objective on
`LayerEuclideanSpace (fun _ : Fin 2 ↦ 1)` together with the infinite product probability space
`Measure.infinitePi` of independent fair coins, its canonical filtration `ℱ`, genuinely noisy
adapted stochastic gradients (strictly positive variance $1 / 4 \le \sigma^2 = 1$, conditionally
unbiased under `MeasureTheory.condExp`), and the online 2SED-adapted
`twoSedFosgdAdaptiveTrajectory`, simultaneously verifying every hypothesis of Lemma 1,
Proposition 5.1, Lemma 2, and Theorem 3, plus both the $\mathcal{O}(1 / T^{1 - \rho})$
convergence rate and $\min_{1 \le s \le T} \mathbb{E}[\|\nabla f(\theta^s)\|^2] \to 0$. -/
theorem exists_intended_domain_nonconvex_2sedfosgd_witness :
    let d : Fin 2 → ℕ := fun _ ↦ 1
    let mCoord : ℕ → MeasurableSpace (ℕ → Bool) := fun n ↦
      MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω n) inferInstance
    let ℱ : ℕ → MeasurableSpace (ℕ → Bool) := fun t ↦ ⨆ n ∈ Set.Iio t, mCoord n
    ∃ (P : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure P)
      (f : LayerEuclideanSpace d → ℝ)
      (gradF : LayerEuclideanSpace d → LayerEuclideanSpace d)
      (L G σ f_min μ₀ ρ δ α₀ β γ ζ ε ξ : ℝ)
      (θ₀ : LayerEuclideanSpace d) (g : ℕ → (ℕ → Bool) → LayerEuclideanSpace d),
      Monotone ℱ ∧ (∀ t, ℱ t ≤ (inferInstance : MeasurableSpace (ℕ → Bool))) ∧
      0 < ∑ k : Fin 2, d k ∧ 0 < L ∧ 0 < G ∧ 0 < σ ∧ 0 < G ^ 2 + σ ^ 2 ∧
      0 < μ₀ ∧ 1 / 2 < ρ ∧ ρ < 1 ∧ 0 < δ ∧ 0 < β ∧ 0 < α₀ - β ∧ α₀ ≤ 1 ∧
      0 ≤ γ ∧ γ ≤ 1 ∧ 0 ≤ ζ ∧ ζ < 1 ∧ 0 < ε ∧ ε < 1 ∧ 0 < ξ ∧
      TauCeti.HasLipschitzGrad L f gradF ∧ (∀ θ, ‖gradF θ‖ ≤ G) ∧ (∀ θ, f_min ≤ f θ) ∧
      (∃ θ₁ θ₂, gradF θ₁ = 0 ∧ gradF θ₂ ≠ 0) ∧
      (∃ x y, (1 / 2 : ℝ) * f x + (1 / 2) * f y < f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) ∧
      (∀ s, StronglyMeasurable[ℱ (s + 1)] (g s)) ∧
      (∀ t ω j, ‖g t ω j‖ ≤ Real.sqrt (σ ^ 2 + G ^ 2)) ∧
      (let θ := fun t ω ↦
        twoSedFosgdAdaptiveTrajectory μ₀ ρ δ α₀ β γ ζ ε ξ G σ θ₀ (fun s ↦ g s ω) t
      (∀ t ≥ 1, ∀ j : Fin 2, P[fun ω ↦ g t ω j | ℱ t] =ᵐ[P] fun ω ↦ gradF (θ t ω) j) ∧
      (∀ t j, (∫ ω, ‖g t ω j - gradF (θ t ω) j‖ ^ 2 ∂P) = 1 / 4) ∧
      (∃ R_Delta > 0,
        R_Delta = μ₀ * ((δ + R_Delta) ^ (1 - (α₀ - β)) / cGamma) * Real.sqrt (σ ^ 2 + G ^ 2)) ∧
      ((fun T : ℕ ↦ minExpectedGradNormSq (fun t ↦ ∫ ω, ‖gradF (θ t ω)‖ ^ 2 ∂P) T) =O[atTop]
        (fun T : ℕ ↦ (1 : ℝ) / (T : ℝ) ^ (1 - ρ))) ∧
      Tendsto (fun T : ℕ ↦ minExpectedGradNormSq (fun t ↦ ∫ ω, ‖gradF (θ t ω)‖ ^ 2 ∂P) T)
        atTop (𝓝 0)) := by
  intro d mCoord ℱ
  have hcoin : IsProbabilityMeasure witnessCoinMeasure := isProbabilityMeasure_witnessCoinMeasure
  let P : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ witnessCoinMeasure
  have hP : IsProbabilityMeasure P := by
    have : ∀ _ : ℕ, IsProbabilityMeasure witnessCoinMeasure := fun _ ↦ hcoin
    infer_instance
  have hℱ_mono : Monotone ℱ := fun a b hab ↦ biSup_mono fun n hn ↦ lt_of_lt_of_le hn hab
  have hm_le : ∀ n, mCoord n ≤ (inferInstance : MeasurableSpace (ℕ → Bool)) := fun n ↦
    (measurable_pi_apply n).comap_le
  have hℱ_le : ∀ t, ℱ t ≤ (inferInstance : MeasurableSpace (ℕ → Bool)) := fun t ↦
    iSup₂_le fun n _ ↦ hm_le n
  have hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (fun ω ↦ witnessStochGrad ω s) :=
    stronglyMeasurable_witnessStochGrad
  have hindep_all : iIndep mCoord P := by
    have : ∀ _ : ℕ, IsProbabilityMeasure witnessCoinMeasure := fun _ ↦ hcoin
    exact ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ witnessCoinMeasure)
      (X := fun _ : ℕ ↦ (id : Bool → Bool)) (fun _ ↦ measurable_id)
  have hnoise_mean : ∀ t : ℕ, (∫ ω, witnessNoiseVec (ω t) ∂P) = 0 := fun t ↦ by
    have : ∀ _ : ℕ, IsProbabilityMeasure witnessCoinMeasure := fun _ ↦ hcoin
    have hmap : P.map (fun ω : ℕ → Bool ↦ ω t) = witnessCoinMeasure :=
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ witnessCoinMeasure) t
    have hint_map := integral_map (μ := P) (measurable_pi_apply t).aemeasurable
      (measurable_of_countable witnessNoiseVec).aestronglyMeasurable
    rw [hmap] at hint_map
    rw [← hint_map]
    have hfin1 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
    have hfin2 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
    rw [witnessCoinMeasure, integral_add_measure .of_finite .of_finite, integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]
    ext i
    simp [witnessNoiseVec]
  let θ : ℕ → (ℕ → Bool) → WitnessSpace := fun t ω ↦
    twoSedFosgdAdaptiveTrajectory (1 / 2) (3 / 4) 1 (98 / 100) (1 / 100)
      (1 / 2) (1 / 2) (1 / 2) 1 1 1 0 (witnessStochGrad ω) t
  have hcond : ∀ t ≥ 1, ∀ j : Fin 2,
      P[fun ω ↦ witnessStochGrad ω t j | ℱ t] =ᵐ[P] fun ω ↦ witnessGradF (θ t ω) j := by
    intro t _ j
    have hθ_meas : StronglyMeasurable[ℱ t] (θ t) :=
      stronglyMeasurable_twoSedFosgdAdaptiveTrajectory hℱ_mono (1 / 2) (3 / 4) 1 (98 / 100)
        (1 / 100) (1 / 2) (1 / 2) (1 / 2) 1 1 1 0 (fun s ω ↦ witnessStochGrad ω s) hg_meas t
    have hgrad_cont : Continuous (fun x : WitnessSpace ↦ witnessGradF x j) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
        continuous_const.mul (Real.continuous_sin.comp
          ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp
            (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) j))))
    have h1_meas : StronglyMeasurable[ℱ t] (fun ω ↦ witnessGradF (θ t ω) j) :=
      hgrad_cont.comp_stronglyMeasurable hθ_meas
    have h1_int : Integrable (fun ω ↦ witnessGradF (θ t ω) j) P :=
      (integrable_const (1 : ℝ)).mono' (h1_meas.mono (hℱ_le t)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦
          (PiLp.norm_apply_le (witnessGradF (θ t ω)) j).trans (witnessGradF_norm_le_one _))
    have h2_meas_m : StronglyMeasurable[mCoord t] (fun ω ↦ witnessNoiseVec (ω t)) :=
      ((measurable_of_countable witnessNoiseVec).comp (comap_measurable _)).stronglyMeasurable
    have h2_int : Integrable (fun ω ↦ witnessNoiseVec (ω t)) P :=
      (integrable_const (1 / 2 : ℝ)).mono' (h2_meas_m.mono (hm_le t)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ (witnessNoiseVec_norm (ω t)).le)
    have hindep_t : Indep (mCoord t) (ℱ t) P := by
      have hdisj : Disjoint ({t} : Set ℕ) (Set.Iio t) := by
        simp only [Set.disjoint_singleton_left, Set.mem_Iio, lt_self_iff_false, not_false_eq_true]
      have hsup := ProbabilityTheory.indep_iSup_of_disjoint hm_le hindep_all hdisj
      simpa [ℱ] using hsup
    have hce_noise : P[fun ω ↦ witnessNoiseVec (ω t) | ℱ t] =ᵐ[P] fun _ ↦ 0 := by
      have h := MeasureTheory.condExp_indep_eq (hm_le t) (hℱ_le t) h2_meas_m hindep_t
      filter_upwards [h] with ω hω
      rw [hω, hnoise_mean t]
    have hce_grad : P[fun ω ↦ witnessGradF (θ t ω) j | ℱ t] = fun ω ↦ witnessGradF (θ t ω) j :=
      condExp_of_stronglyMeasurable (hℱ_le t) h1_meas h1_int
    have hfun : (fun ω ↦ witnessStochGrad ω t j) =
        fun ω ↦ witnessGradF (θ t ω) j + witnessNoiseVec (ω t) :=
      funext fun ω ↦ by rw [witnessStochGrad_eq]; rfl
    rw [hfun]
    filter_upwards [condExp_add h1_int h2_int (ℱ t), hce_noise] with ω hadd hzero
    change P[fun ω ↦ witnessGradF (θ t ω) j + witnessNoiseVec (ω t) | ℱ t] ω =
      P[fun ω ↦ witnessGradF (θ t ω) j | ℱ t] ω + P[fun ω ↦ witnessNoiseVec (ω t) | ℱ t] ω at hadd
    rw [hadd, congrFun hce_grad ω, hzero, add_zero]
  have hvar : ∀ t j, (∫ ω, ‖witnessStochGrad ω t j - witnessGradF (θ t ω) j‖ ^ 2 ∂P) = 1 / 4 := by
    intro t j
    have hfun : (fun ω ↦ ‖witnessStochGrad ω t j - witnessGradF (θ t ω) j‖ ^ 2) =
        fun _ ↦ (1 / 4 : ℝ) := funext fun ω ↦ by
      rw [witnessStochGrad_eq]
      change ‖witnessGradF (θ t ω) j + witnessNoiseVec (ω t) - witnessGradF (θ t ω) j‖ ^ 2 = _
      rw [add_sub_cancel_left, witnessNoiseVec_norm]; norm_num
    rw [hfun, integral_const]; simp [Measure.real, measure_univ]
  have hBigO := main_conv_nonconvex_isBigO P ℱ hℱ_mono hℱ_le (K := 2) (d := d)
    (by norm_num [d]) hasLipschitzGrad_witnessObj witnessGradF_norm_le_one (f_min := 0)
    (fun θ ↦ by dsimp [witnessObj]; linarith [Real.cos_le_one (θ 0 0), Real.cos_le_one (θ 1 0)])
    (G := 1) (σ := 1) (by norm_num) (μ₀ := 1 / 2) (by norm_num) (ρ := 3 / 4) (by norm_num)
    (δ := 1) (by norm_num) (α₀ := 98 / 100) (β := 1 / 100) (by norm_num) (by norm_num)
    (by norm_num) (γ := 1 / 2) (by norm_num) (by norm_num) (ζ := 1 / 2) (by norm_num)
    (by norm_num) (ε := 1 / 2) (by norm_num) (by norm_num) (ξ := 1) (by norm_num)
    0 (fun s ω ↦ witnessStochGrad ω s) hg_meas (fun t ω j ↦ witnessStochGrad_layer_norm_le ω t j)
    hcond
  have hLim := tendsto_minExpectedGradNormSq_zero P ℱ hℱ_mono hℱ_le (K := 2) (d := d)
    (by norm_num [d]) hasLipschitzGrad_witnessObj witnessGradF_norm_le_one (f_min := 0)
    (fun θ ↦ by dsimp [witnessObj]; linarith [Real.cos_le_one (θ 0 0), Real.cos_le_one (θ 1 0)])
    (G := 1) (σ := 1) (by norm_num) (μ₀ := 1 / 2) (by norm_num) (ρ := 3 / 4) (by norm_num)
    (by norm_num) (δ := 1) (by norm_num) (α₀ := 98 / 100) (β := 1 / 100) (by norm_num)
    (by norm_num) (by norm_num) (γ := 1 / 2) (by norm_num) (by norm_num) (ζ := 1 / 2)
    (by norm_num) (by norm_num) (ε := 1 / 2) (by norm_num) (by norm_num) (ξ := 1) (by norm_num)
    0 (fun s ω ↦ witnessStochGrad ω s) hg_meas (fun t ω j ↦ witnessStochGrad_layer_norm_le ω t j)
    hcond
  refine ⟨P, hP, witnessObj, witnessGradF, 1, 1, 1, 0, 1 / 2, 3 / 4, 1, 98 / 100, 1 / 100,
    1 / 2, 1 / 2, 1 / 2, 1, 0, fun s ω ↦ witnessStochGrad ω s,
    hℱ_mono, hℱ_le, by norm_num [d], by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hasLipschitzGrad_witnessObj, witnessGradF_norm_le_one,
    fun x ↦ by dsimp [witnessObj]; linarith [Real.cos_le_one (x 0 0), Real.cos_le_one (x 1 0)],
    ?_, ?_, hg_meas, fun t ω j ↦ witnessStochGrad_layer_norm_le ω t j,
    hcond, hvar,
    exists_selfConsistent_RDelta (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    hBigO, hLim⟩
  · refine ⟨0, WithLp.toLp 2 fun _ : Fin 2 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ Real.pi / 2, ?_, ?_⟩
    · ext j i; simp [witnessGradF]
    · intro hzero
      have h0 : witnessGradF
          (WithLp.toLp 2 fun _ : Fin 2 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ Real.pi / 2) 0 0 = 0 := by
        rw [hzero]; rfl
      simp [witnessGradF, Real.sin_pi_div_two] at h0
  · refine ⟨0, WithLp.toLp 2 fun _ : Fin 2 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ 2 * Real.pi, ?_⟩
    have hx : witnessObj 0 = 0 := by simp [witnessObj]
    have hy : witnessObj (WithLp.toLp 2 fun _ : Fin 2 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦
        2 * Real.pi) = 0 := by simp [witnessObj, Real.cos_two_pi]
    have hmid : witnessObj ((1 / 2 : ℝ) • (0 : WitnessSpace) +
        (1 / 2 : ℝ) • WithLp.toLp 2 fun _ : Fin 2 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦
          2 * Real.pi) = 2 := by
      simp only [witnessObj, smul_zero, zero_add]
      have harg : ∀ j : Fin 2, ((1 / 2 : ℝ) • (WithLp.toLp 2 fun _ : Fin 2 ↦
          WithLp.toLp 2 fun _ : Fin 1 ↦ 2 * Real.pi) : WitnessSpace) j 0 = Real.pi := fun j ↦ by
        change (1 / 2 : ℝ) * (2 * Real.pi) = Real.pi; ring
      rw [harg 0, harg 1, Real.cos_pi]; norm_num
    rw [hx, hy, hmid]; norm_num

end StochasticNonVacuityWitness

end Papers.arxiv_2505_02985

end
