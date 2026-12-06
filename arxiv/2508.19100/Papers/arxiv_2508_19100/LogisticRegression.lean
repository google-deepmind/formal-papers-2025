/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Iannelli, "Adaptive control
   mechanisms in gradient descent algorithms", arXiv:2508.19100,
   https://arxiv.org/abs/2508.19100. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19100.Defs
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logistic Regression Smoothness and Adaptive Parameter Update

Formalization of the logistic regression properties (Section 4,
`main.tex:402-407`) and the adaptive $\gamma_k$ update rule (Eq. `(25)`,
`main.tex:424-433`) from Andrea Iannelli, "Adaptive control mechanisms in gradient descent
algorithms" (`arXiv:2508.19100v1`), together with a non-separable 2D non-vacuity witness, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_19100.logisticFeatureMap`: feature operator
  $S : \mathbb{R}^n \to \mathbb{R}^N$, $x \mapsto (\langle x, s_i \rangle)_i$, with
  `norm_logisticFeatureMap_sq` and `opNorm_logisticFeatureMap_eq_singularValue_zero`.
* `Papers.arxiv_2508_19100.scalarLogistic`: scalar logistic loss $\phi(t) = \log(1 + e^t)$
  with $\phi'$, $\phi'' \in (0, 1/4]$ (`scalarLogistic_deriv2_pos`, `scalarLogistic_deriv2_le`,
  `scalarLogistic_deriv2_mem_Ioc`, `scalarLogistic_deriv2_zero`), $C^2$ regularity
  (`contDiff_scalarLogistic`), convexity (`convexOn_scalarLogistic`), and $(1/4)$-Lipschitz
  $\phi'$ (`abs_scalarLogistic_deriv_sub_le`).
* `Papers.arxiv_2508_19100.hasGradientAt_logisticRegressionLoss`,
  `Papers.arxiv_2508_19100.gradient_logisticRegressionLoss`,
  `Papers.arxiv_2508_19100.convexOn_logisticRegressionLoss`: gradient and convexity.
* `Papers.arxiv_2508_19100.hasLipschitzGrad_logisticRegressionLoss`,
  `Papers.arxiv_2508_19100.le_of_hasLipschitzGrad_logisticRegressionLoss`,
  `Papers.arxiv_2508_19100.isLocallySmooth_logisticRegressionLoss`: global smoothness constant
  $L_{\mathrm{s}} = \frac{1}{4N}\sigma_{\max}(S)^2$, minimality for $y_i = \pm 1$, and local
  smoothness.
* `Papers.arxiv_2508_19100.adaptiveGammaStep`, `Papers.arxiv_2508_19100.IsAdaptiveGammaSeq`,
  `Papers.arxiv_2508_19100.adaptiveGammaStep_gt_of_eq`,
  `Papers.arxiv_2508_19100.adaptiveGammaStep_lt_of_ne`,
  `Papers.arxiv_2508_19100.adaptiveGammaStep_mem_Ioo`:
  adaptive $\gamma_k$ update rule and its interval invariance.
* `Papers.arxiv_2508_19100.logisticExampleFeatures`,
  `Papers.arxiv_2508_19100.logisticExampleLabels`,
  `Papers.arxiv_2508_19100.logisticRegression_affgd_nonvacuous`: non-separable 2D witness
  satisfying `IsStandingAssumption` with unique minimizer $0$, sharp smoothness constant $1 / 8$,
  and joint AFFGD sequence existence.

## Source correspondence

From `main.tex` (`arXiv:2508.19100v1`), Section 4:
* Eq. `(24)`, `main.tex:402-407`: logistic regression smoothness and sharpness.
* Eq. `(25)`, `main.tex:424-443`: `adaptiveGammaStep`, `IsAdaptiveGammaSeq`,
  `adaptiveGammaStep_gt_of_eq`, `adaptiveGammaStep_lt_of_ne`, `adaptiveGammaStep_mem_Ioo`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2508_19100

section FeatureMap

/-- Linear feature operator $S : \mathbb{R}^n \to \mathbb{R}^N$ associated with feature vectors
$s_0, \dots, s_{N-1} \in \mathbb{R}^n$, mapping $x \mapsto (\langle x, s_i \rangle)_i$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def logisticFeatureMap {N n : ℕ}
    (s : Fin N → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ ⟪x, s i⟫)
      map_add' := fun x y ↦ by ext i; simp [inner_add_left]
      map_smul' := fun c x ↦ by ext i; simp [real_inner_smul_left] }
    (Real.sqrt (∑ i : Fin N, ‖s i‖ ^ 2))
    fun x ↦ by
      have hsq : ‖WithLp.toLp 2 (fun i : Fin N ↦ ⟪x, s i⟫)‖ ^ 2 ≤
          (Real.sqrt (∑ i : Fin N, ‖s i‖ ^ 2) * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
          EuclideanSpace.norm_sq_eq]
        calc
          ∑ i : Fin N, ‖⟪x, s i⟫‖ ^ 2
              ≤ ∑ i : Fin N, (‖x‖ * ‖s i‖) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                  rw [Real.norm_eq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x (s i)) 2
          _ = (∑ i : Fin N, ‖s i‖ ^ 2) * ‖x‖ ^ 2 := by
                  simp only [mul_pow, Finset.sum_mul]
                  exact Finset.sum_congr rfl fun i _ ↦ by ring
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- Defining equality for `logisticFeatureMap`. -/
theorem logisticFeatureMap_def {N n : ℕ}
    (s : Fin N → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    logisticFeatureMap s x = WithLp.toLp 2 (fun i ↦ ⟪x, s i⟫) := rfl

/-- Coordinate evaluation of `logisticFeatureMap`. -/
@[simp, grind =]
theorem logisticFeatureMap_apply {N n : ℕ}
    (s : Fin N → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    logisticFeatureMap s x i = ⟪x, s i⟫ := rfl

/-- Squared Euclidean norm of `logisticFeatureMap s x`. -/
theorem norm_logisticFeatureMap_sq {N n : ℕ}
    (s : Fin N → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖logisticFeatureMap s x‖ ^ 2 = ∑ i : Fin N, ⟪x, s i⟫ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [logisticFeatureMap_apply, Real.norm_eq_abs, sq_abs]

/-- Operator norm of `logisticFeatureMap s` equals `(logisticFeatureMap s).singularValue 0`. -/
theorem opNorm_logisticFeatureMap_eq_singularValue_zero {N n : ℕ}
    (s : Fin N → EuclideanSpace ℝ (Fin n)) :
    ‖logisticFeatureMap s‖ = ((logisticFeatureMap s).singularValue 0 : ℝ) := by
  rw [ContinuousLinearMap.singularValue_zero, coe_nnNorm]

end FeatureMap

section ScalarLogistic

/-- Scalar logistic loss $\phi(t) = \log(1 + e^t)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def scalarLogistic (t : ℝ) : ℝ := Real.log (1 + Real.exp t)

/-- Defining equality for `scalarLogistic`. -/
theorem scalarLogistic_def (t : ℝ) : scalarLogistic t = Real.log (1 + Real.exp t) := rfl

/-- Evaluation lemma for `scalarLogistic`. -/
@[simp, grind =]
theorem scalarLogistic_apply (t : ℝ) : scalarLogistic t = Real.log (1 + Real.exp t) := rfl

/-- First derivative of `scalarLogistic`: $\phi'(t) = e^t / (1 + e^t)$. -/
theorem hasDerivAt_scalarLogistic (t : ℝ) :
    HasDerivAt scalarLogistic (Real.exp t / (1 + Real.exp t)) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp u) (Real.exp t) t := by
    simpa using (Real.hasDerivAt_exp t).const_add 1
  exact h1.log (by positivity)

/-- Value of `deriv scalarLogistic` at `t`. -/
theorem deriv_scalarLogistic (t : ℝ) :
    deriv scalarLogistic t = Real.exp t / (1 + Real.exp t) :=
  (hasDerivAt_scalarLogistic t).deriv

/-- Functional equality `deriv scalarLogistic = fun t ↦ Real.exp t / (1 + Real.exp t)`. -/
theorem deriv_scalarLogistic_eq :
    deriv scalarLogistic = fun t : ℝ ↦ Real.exp t / (1 + Real.exp t) :=
  funext deriv_scalarLogistic

/-- Second derivative of `scalarLogistic`: $\phi''(t) = e^t / (1 + e^t)^2$. -/
theorem hasDerivAt_scalarLogistic_deriv (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp u / (1 + Real.exp u))
      (Real.exp t / (1 + Real.exp t) ^ 2) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp u) (Real.exp t) t := by
    simpa using (Real.hasDerivAt_exp t).const_add 1
  exact ((Real.hasDerivAt_exp t).div h1 (by positivity)).congr_deriv (by ring)

/-- Second derivative of `scalarLogistic` expressed directly via `deriv scalarLogistic`. -/
theorem hasDerivAt_deriv_scalarLogistic (t : ℝ) :
    HasDerivAt (deriv scalarLogistic) (Real.exp t / (1 + Real.exp t) ^ 2) t := by
  rw [deriv_scalarLogistic_eq]; exact hasDerivAt_scalarLogistic_deriv t

/-- Positivity of the second derivative $\phi''(t) = e^t / (1 + e^t)^2$. -/
theorem scalarLogistic_deriv2_pos (t : ℝ) : 0 < Real.exp t / (1 + Real.exp t) ^ 2 := by positivity

/-- Uniform upper bound $\phi''(t) \le 1 / 4$. -/
theorem scalarLogistic_deriv2_le (t : ℝ) : Real.exp t / (1 + Real.exp t) ^ 2 ≤ 1 / 4 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (1 - Real.exp t)]

/-- Membership $\phi''(t) \in (0, 1/4]$. -/
theorem scalarLogistic_deriv2_mem_Ioc (t : ℝ) :
    Real.exp t / (1 + Real.exp t) ^ 2 ∈ Ioc (0 : ℝ) (1 / 4) :=
  ⟨scalarLogistic_deriv2_pos t, scalarLogistic_deriv2_le t⟩

/-- Exact value $\phi''(0) = 1 / 4$. -/
theorem scalarLogistic_deriv2_zero : Real.exp 0 / (1 + Real.exp 0) ^ 2 = 1 / 4 := by norm_num

/-- `scalarLogistic` is $C^2$ on $\mathbb{R}$. -/
theorem contDiff_scalarLogistic : ContDiff ℝ 2 scalarLogistic :=
  (contDiff_const.add Real.contDiff_exp).log fun _ ↦ by positivity

/-- Global convexity of `scalarLogistic`. -/
theorem convexOn_scalarLogistic : ConvexOn ℝ univ scalarLogistic := by
  have hmono : Monotone (fun u : ℝ ↦ Real.exp u / (1 + Real.exp u)) :=
    monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_scalarLogistic_deriv t).differentiableAt)
      fun t ↦ by
        rw [(hasDerivAt_scalarLogistic_deriv t).deriv]
        exact (scalarLogistic_deriv2_pos t).le
  exact Monotone.convexOn_univ_of_deriv (fun t ↦ (hasDerivAt_scalarLogistic t).differentiableAt)
    (deriv_scalarLogistic_eq ▸ hmono)

/-- Global $(1/4)$-Lipschitz continuity of $\phi'$. -/
theorem abs_scalarLogistic_deriv_sub_le (t₁ t₂ : ℝ) :
    |Real.exp t₁ / (1 + Real.exp t₁) - Real.exp t₂ / (1 + Real.exp t₂)| ≤
      (1 / 4 : ℝ) * |t₁ - t₂| := by
  have hlip : LipschitzWith (1 / 4 : ℝ≥0) (fun u : ℝ ↦ Real.exp u / (1 + Real.exp u)) := by
    refine lipschitzWith_of_nnNorm_deriv_le
      (fun t ↦ (hasDerivAt_scalarLogistic_deriv t).differentiableAt) fun t ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      (hasDerivAt_scalarLogistic_deriv t).deriv, abs_of_pos (scalarLogistic_deriv2_pos t)]
    norm_num [scalarLogistic_deriv2_le t]
  simpa only [Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
    hlip.dist_le_mul t₁ t₂

end ScalarLogistic

section LogisticRegressionProperties

/-- Exact Fréchet gradient characterization for `logisticRegressionLoss`:
$\nabla f(x) = \frac{1}{N} \sum_{i=1}^N (-y_i \phi'(-y_i \langle x, s_i \rangle)) s_i$. -/
theorem hasGradientAt_logisticRegressionLoss {N n : ℕ}
    (s : Fin N → EuclideanSpace ℝ (Fin n)) (y : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (logisticRegressionLoss s y)
      ((1 / (N : ℝ)) • ∑ i : Fin N,
        (-y i * (Real.exp (-y i * ⟪x, s i⟫) / (1 + Real.exp (-y i * ⟪x, s i⟫)))) • s i) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ i : Fin N,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ scalarLogistic (-y i * ⟪z, s i⟫))
        ((-y i * (Real.exp (-y i * ⟪x, s i⟫) / (1 + Real.exp (-y i * ⟪x, s i⟫)))) •
          innerSL ℝ (s i)) x := by
    intro i
    have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ -y i * ⟪z, s i⟫)
        ((-y i) • innerSL ℝ (s i)) x := by
      have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, s i⟫)
          (innerSL ℝ (s i)) x := by
        simpa [real_inner_comm] using (innerSL ℝ (s i)).hasFDerivAt
      convert h0.const_smul (-y i) using 1
    refine ((hasDerivAt_scalarLogistic (-y i * ⟪x, s i⟫)).comp_hasFDerivAt x hlin).congr_fderiv
      ?_
    ext v; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]; ring
  have hsum : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin N, scalarLogistic (-y i * ⟪z, s i⟫))
      (∑ i : Fin N,
        (-y i * (Real.exp (-y i * ⟪x, s i⟫) / (1 + Real.exp (-y i * ⟪x, s i⟫)))) •
          innerSL ℝ (s i)) x := HasFDerivAt.fun_sum fun i _ ↦ hterm i
  have hloss : HasFDerivAt (logisticRegressionLoss s y)
      ((1 / (N : ℝ)) • ∑ i : Fin N,
        (-y i * (Real.exp (-y i * ⟪x, s i⟫) / (1 + Real.exp (-y i * ⟪x, s i⟫)))) •
          innerSL ℝ (s i)) x := by
    convert hsum.const_smul (1 / (N : ℝ)) using 1
    ext z; simp [logisticRegressionLoss_apply, scalarLogistic_apply, smul_eq_mul]
  refine hloss.congr_fderiv ?_
  ext v; simp only [smul_apply, sum_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_left, sum_inner, smul_eq_mul]

/-- Closed-form formula for `gradient (logisticRegressionLoss s y) x`. -/
theorem gradient_logisticRegressionLoss {N n : ℕ}
    (s : Fin N → EuclideanSpace ℝ (Fin n)) (y : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (logisticRegressionLoss s y) x =
      (1 / (N : ℝ)) • ∑ i : Fin N,
        (-y i * (Real.exp (-y i * ⟪x, s i⟫) / (1 + Real.exp (-y i * ⟪x, s i⟫)))) • s i :=
  (hasGradientAt_logisticRegressionLoss s y x).gradient

/-- Everywhere Fréchet differentiability of `logisticRegressionLoss`. -/
theorem differentiable_logisticRegressionLoss {N n : ℕ}
    (s : Fin N → EuclideanSpace ℝ (Fin n)) (y : Fin N → ℝ) :
    Differentiable ℝ (logisticRegressionLoss s y) :=
  fun x ↦ (hasGradientAt_logisticRegressionLoss s y x).differentiableAt

/-- Global convexity of `logisticRegressionLoss` on `Set.univ`. -/
theorem convexOn_logisticRegressionLoss {N n : ℕ}
    (s : Fin N → EuclideanSpace ℝ (Fin n)) (y : Fin N → ℝ) :
    ConvexOn ℝ univ (logisticRegressionLoss s y) := by
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
  simp only [logisticRegressionLoss_apply, smul_eq_mul]
  have hsum :
      ∑ i : Fin N, Real.log (1 + Real.exp (-y i * ⟪a • x + b • z, s i⟫)) ≤
        a * ∑ i : Fin N, Real.log (1 + Real.exp (-y i * ⟪x, s i⟫)) +
          b * ∑ i : Fin N, Real.log (1 + Real.exp (-y i * ⟪z, s i⟫)) := by
    calc
      ∑ i : Fin N, Real.log (1 + Real.exp (-y i * ⟪a • x + b • z, s i⟫))
          ≤ ∑ i : Fin N, (a * Real.log (1 + Real.exp (-y i * ⟪x, s i⟫)) +
              b * Real.log (1 + Real.exp (-y i * ⟪z, s i⟫))) :=
            Finset.sum_le_sum fun i _ ↦ by
              have hlin : -y i * ⟪a • x + b • z, s i⟫ =
                  a • (-y i * ⟪x, s i⟫) + b • (-y i * ⟪z, s i⟫) := by
                rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
                simp only [smul_eq_mul]; ring
              rw [← scalarLogistic_apply, hlin]
              simpa only [smul_eq_mul, scalarLogistic_apply] using
                convexOn_scalarLogistic.2 (mem_univ (-y i * ⟪x, s i⟫))
                  (mem_univ (-y i * ⟪z, s i⟫)) ha hb hab
      _ = a * ∑ i : Fin N, Real.log (1 + Real.exp (-y i * ⟪x, s i⟫)) +
            b * ∑ i : Fin N, Real.log (1 + Real.exp (-y i * ⟪z, s i⟫)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (1 + Real.exp (-y i * ⟪a • x + b • z, s i⟫))
        ≤ (1 / (N : ℝ)) * (a * ∑ i : Fin N, Real.log (1 + Real.exp (-y i * ⟪x, s i⟫)) +
            b * ∑ i : Fin N, Real.log (1 + Real.exp (-y i * ⟪z, s i⟫))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = a * ((1 / (N : ℝ)) * ∑ i : Fin N, Real.log (1 + Real.exp (-y i * ⟪x, s i⟫))) +
          b * ((1 / (N : ℝ)) * ∑ i : Fin N, Real.log (1 + Real.exp (-y i * ⟪z, s i⟫))) := by
        ring

private lemma inner_gradient_logisticRegressionLoss {N n : ℕ}
    (s : Fin N → EuclideanSpace ℝ (Fin n)) (y : Fin N → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    ⟪gradient (logisticRegressionLoss s y) x, v⟫ =
      (1 / (N : ℝ)) * ∑ i : Fin N,
        (-y i * (Real.exp (-y i * ⟪x, s i⟫) / (1 + Real.exp (-y i * ⟪x, s i⟫)))) * ⟪s i, v⟫ := by
  rw [gradient_logisticRegressionLoss, real_inner_smul_left, sum_inner]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left]

private lemma hasLipschitzGrad_logisticRegressionLoss_weighted {N n : ℕ}
    (s : Fin N → EuclideanSpace ℝ (Fin n)) (y : Fin N → ℝ) :
    TauCeti.HasLipschitzGrad
      ((1 / (4 * (N : ℝ))) * ‖logisticFeatureMap (fun i ↦ y i • s i)‖ ^ 2)
      (logisticRegressionLoss s y) (gradient (logisticRegressionLoss s y)) := by
  let S_y := logisticFeatureMap (fun i ↦ y i • s i)
  let φ' : ℝ → ℝ := fun t ↦ Real.exp t / (1 + Real.exp t)
  refine ⟨by positivity, fun x ↦ ?_, fun x z ↦ ?_⟩
  · have hd := (hasGradientAt_logisticRegressionLoss s y x).hasFDerivAt
    rw [gradient_logisticRegressionLoss]
    exact hd.congr_fderiv
      (by ext w; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply])
  · let v := gradient (logisticRegressionLoss s y) x - gradient (logisticRegressionLoss s y) z
    have hinner_eq :
        ‖v‖ ^ 2 = (1 / (N : ℝ)) * ∑ i : Fin N,
          (-y i * (φ' (-y i * ⟪x, s i⟫) - φ' (-y i * ⟪z, s i⟫))) * ⟪s i, v⟫ := by
      rw [← real_inner_self_eq_norm_sq, show v = gradient (logisticRegressionLoss s y) x -
          gradient (logisticRegressionLoss s y) z from rfl, inner_sub_left,
        inner_gradient_logisticRegressionLoss, inner_gradient_logisticRegressionLoss, ← mul_sub,
        ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [φ']; ring
    have hnorm_abs (a : EuclideanSpace ℝ (Fin n)) :
        ‖WithLp.toLp 2 (fun i : Fin N ↦ |⟪a, y i • s i⟫|)‖ = ‖S_y a‖ := by
      have hsq : ‖WithLp.toLp 2 (fun i : Fin N ↦ |⟪a, y i • s i⟫|)‖ ^ 2 = ‖S_y a‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, norm_logisticFeatureMap_sq]
        exact Finset.sum_congr rfl fun i _ ↦ by simp
      exact le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq.le)
        (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq.ge)
    have hcs :
        ∑ i : Fin N, |⟪x - z, y i • s i⟫| * |⟪v, y i • s i⟫| ≤ ‖S_y (x - z)‖ * ‖S_y v‖ := by
      let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i ↦ |⟪x - z, y i • s i⟫|)
      let w : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i ↦ |⟪v, y i • s i⟫|)
      have huw : ⟪u, w⟫ = ∑ i : Fin N, |⟪x - z, y i • s i⟫| * |⟪v, y i • s i⟫| := by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [u, w, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [← huw, ← hnorm_abs (x - z), ← hnorm_abs v]; exact real_inner_le_norm u w
    have hterm_le : ∀ i : Fin N,
        (-y i * (φ' (-y i * ⟪x, s i⟫) - φ' (-y i * ⟪z, s i⟫))) * ⟪s i, v⟫ ≤
          (1 / 4 : ℝ) * (|⟪x - z, y i • s i⟫| * |⟪v, y i • s i⟫|) := by
      intro i
      have hlip := abs_scalarLogistic_deriv_sub_le (-y i * ⟪x, s i⟫) (-y i * ⟪z, s i⟫)
      have harg : -y i * ⟪x, s i⟫ - (-y i * ⟪z, s i⟫) = -⟪x - z, y i • s i⟫ := by
        simp only [inner_sub_left, real_inner_smul_right]; ring
      rw [harg, abs_neg] at hlip
      calc
        (-y i * (φ' (-y i * ⟪x, s i⟫) - φ' (-y i * ⟪z, s i⟫))) * ⟪s i, v⟫
            = -(φ' (-y i * ⟪x, s i⟫) - φ' (-y i * ⟪z, s i⟫)) * ⟪v, y i • s i⟫ := by
              rw [real_inner_smul_right, real_inner_comm (s i) v]; ring
        _ ≤ |-(φ' (-y i * ⟪x, s i⟫) - φ' (-y i * ⟪z, s i⟫)) * ⟪v, y i • s i⟫| := le_abs_self _
        _ = |φ' (-y i * ⟪x, s i⟫) - φ' (-y i * ⟪z, s i⟫)| * |⟪v, y i • s i⟫| := by
            rw [abs_mul, abs_neg]
        _ ≤ ((1 / 4 : ℝ) * |⟪x - z, y i • s i⟫|) * |⟪v, y i • s i⟫| :=
            mul_le_mul_of_nonneg_right hlip (abs_nonneg _)
        _ = (1 / 4 : ℝ) * (|⟪x - z, y i • s i⟫| * |⟪v, y i • s i⟫|) := by ring
    have hv_sq : ‖v‖ ^ 2 ≤ ((1 / (4 * (N : ℝ))) * ‖S_y‖ ^ 2 * ‖x - z‖) * ‖v‖ := by
      have hsum_le :
          ∑ i : Fin N, (-y i * (φ' (-y i * ⟪x, s i⟫) - φ' (-y i * ⟪z, s i⟫))) * ⟪s i, v⟫ ≤
            (1 / 4 : ℝ) * (‖S_y (x - z)‖ * ‖S_y v‖) := by
        calc
          ∑ i : Fin N, (-y i * (φ' (-y i * ⟪x, s i⟫) - φ' (-y i * ⟪z, s i⟫))) * ⟪s i, v⟫
              ≤ ∑ i : Fin N, (1 / 4 : ℝ) * (|⟪x - z, y i • s i⟫| * |⟪v, y i • s i⟫|) :=
                Finset.sum_le_sum fun i _ ↦ hterm_le i
          _ = (1 / 4 : ℝ) * ∑ i : Fin N, |⟪x - z, y i • s i⟫| * |⟪v, y i • s i⟫| := by
              rw [← Finset.mul_sum]
          _ ≤ (1 / 4 : ℝ) * (‖S_y (x - z)‖ * ‖S_y v‖) :=
              mul_le_mul_of_nonneg_left hcs (by norm_num)
      have hS := mul_le_mul (S_y.le_opNorm (x - z)) (S_y.le_opNorm v)
        (norm_nonneg _) (by positivity)
      calc
        ‖v‖ ^ 2 ≤ (1 / (N : ℝ)) * ((1 / 4 : ℝ) * (‖S_y (x - z)‖ * ‖S_y v‖)) := by
            rw [hinner_eq]; exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ ≤ (1 / (N : ℝ)) * ((1 / 4 : ℝ) * ((‖S_y‖ * ‖x - z‖) * (‖S_y‖ * ‖v‖))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS (by norm_num)) (by positivity)
        _ = ((1 / (4 * (N : ℝ))) * ‖S_y‖ ^ 2 * ‖x - z‖) * ‖v‖ := by ring
    rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hvpos
    · rw [← hv0]; positivity
    · rw [sq] at hv_sq; exact le_of_mul_le_mul_right hv_sq hvpos

/-- Global $(1 / (4N)) \|S\|^2$-smoothness of `logisticRegressionLoss` when `0 < N` and
`|y i| ≤ 1` for all `i`. -/
theorem hasLipschitzGrad_logisticRegressionLoss {N n : ℕ}
    (s : Fin N → EuclideanSpace ℝ (Fin n)) (y : Fin N → ℝ)
    (hN : 0 < N) (hy : ∀ i : Fin N, |y i| ≤ 1) :
    TauCeti.HasLipschitzGrad ((1 / (4 * (N : ℝ))) * ‖logisticFeatureMap s‖ ^ 2)
      (logisticRegressionLoss s y) (gradient (logisticRegressionLoss s y)) := by
  have hop : ‖logisticFeatureMap (fun i ↦ y i • s i)‖ ≤ ‖logisticFeatureMap s‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hsq : ‖logisticFeatureMap (fun i ↦ y i • s i) x‖ ^ 2 ≤
        (‖logisticFeatureMap s‖ * ‖x‖) ^ 2 := by
      calc
        ‖logisticFeatureMap (fun i ↦ y i • s i) x‖ ^ 2
            = ∑ i : Fin N, (y i) ^ 2 * ⟪x, s i⟫ ^ 2 := by
              rw [norm_logisticFeatureMap_sq]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_right, mul_pow]
        _ ≤ ∑ i : Fin N, 1 * ⟪x, s i⟫ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hy2 : (y i) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hy i, abs_nonneg (y i)]
            exact mul_le_mul_of_nonneg_right hy2 (sq_nonneg _)
        _ = ‖logisticFeatureMap s x‖ ^ 2 := by simp [norm_logisticFeatureMap_sq]
        _ ≤ (‖logisticFeatureMap s‖ * ‖x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ((logisticFeatureMap s).le_opNorm x) 2
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  exact (hasLipschitzGrad_logisticRegressionLoss_weighted s y).mono
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hop 2) (by positivity))

/-- Singular-value form of `hasLipschitzGrad_logisticRegressionLoss`:
$L_{\mathrm{s}} = \frac{1}{4N} \sigma_{\max}(S)^2$. -/
theorem hasLipschitzGrad_logisticRegressionLoss_singularValue {N n : ℕ}
    (s : Fin N → EuclideanSpace ℝ (Fin n)) (y : Fin N → ℝ)
    (hN : 0 < N) (hy : ∀ i : Fin N, |y i| ≤ 1) :
    TauCeti.HasLipschitzGrad
      ((1 / (4 * (N : ℝ))) * ((logisticFeatureMap s).singularValue 0 : ℝ) ^ 2)
      (logisticRegressionLoss s y) (gradient (logisticRegressionLoss s y)) := by
  rw [← opNorm_logisticFeatureMap_eq_singularValue_zero]
  exact hasLipschitzGrad_logisticRegressionLoss s y hN hy

/-- Sharpness / smallest smoothness constant (`main.tex:407`): when `0 < N` and `y i ^ 2 = 1`
for all `i`, any global smoothness constant `L` of `logisticRegressionLoss s y` satisfies
$\frac{1}{4N} \|S\|^2 \le L$. -/
theorem le_of_hasLipschitzGrad_logisticRegressionLoss {N n : ℕ}
    (s : Fin N → EuclideanSpace ℝ (Fin n)) (y : Fin N → ℝ)
    (hN : 0 < N) (hy : ∀ i : Fin N, y i ^ 2 = 1) {L : ℝ}
    (hL : TauCeti.HasLipschitzGrad L (logisticRegressionLoss s y)
      (gradient (logisticRegressionLoss s y))) :
    (1 / (4 * (N : ℝ))) * ‖logisticFeatureMap s‖ ^ 2 ≤ L := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h4N_pos : (0 : ℝ) < 4 * (N : ℝ) := by positivity
  let φ' : ℝ → ℝ := fun t ↦ Real.exp t / (1 + Real.exp t)
  have hbound_vec : ∀ v : EuclideanSpace ℝ (Fin n),
      ‖logisticFeatureMap s v‖ ≤ Real.sqrt (4 * (N : ℝ) * L) * ‖v‖ := by
    intro v
    let h : ℝ → ℝ := fun t ↦
      ⟪gradient (logisticRegressionLoss s y) (t • v) -
        gradient (logisticRegressionLoss s y) 0, v⟫
    have h_eq : h = fun t ↦
        ((1 / (N : ℝ)) * ∑ i : Fin N, (-y i * φ' (-y i * (t * ⟪v, s i⟫))) * ⟪s i, v⟫) -
          ⟪gradient (logisticRegressionLoss s y) 0, v⟫ := by
      ext t; dsimp only [h, φ']
      rw [inner_sub_left, inner_gradient_logisticRegressionLoss]
      congr 2; exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left]
    have hderiv_term : ∀ i : Fin N,
        HasDerivAt (fun t : ℝ ↦ (-y i * φ' (-y i * (t * ⟪v, s i⟫))) * ⟪s i, v⟫)
          ((1 / 4 : ℝ) * ⟪v, s i⟫ ^ 2) 0 := by
      intro i
      have harg : HasDerivAt (fun t : ℝ ↦ -y i * (t * ⟪v, s i⟫)) (-y i * ⟪v, s i⟫) 0 := by
        have hlin : (fun t : ℝ ↦ -y i * (t * ⟪v, s i⟫)) = fun t : ℝ ↦ (-y i * ⟪v, s i⟫) * t := by
          ext t; ring
        rw [hlin]; simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-y i * ⟪v, s i⟫))
      have hcomp : HasDerivAt (fun t : ℝ ↦ φ' (-y i * (t * ⟪v, s i⟫)))
          ((1 / 4 : ℝ) * (-y i * ⟪v, s i⟫)) 0 := by
        have hd := (hasDerivAt_scalarLogistic_deriv (-y i * (0 * ⟪v, s i⟫))).comp (0 : ℝ) harg
        exact hd.congr_deriv (by norm_num)
      refine ((hcomp.const_mul (-y i)).mul_const ⟪s i, v⟫).congr_deriv ?_
      have hcomm : ⟪s i, v⟫ = ⟪v, s i⟫ := real_inner_comm v (s i)
      have hy2 : y i ^ 2 = 1 := hy i
      rw [hcomm]; linear_combination (1 / 4 : ℝ) * ⟪v, s i⟫ ^ 2 * hy2
    have hderiv_sum :
        HasDerivAt h ((1 / (4 * (N : ℝ))) * ‖logisticFeatureMap s v‖ ^ 2) 0 := by
      rw [h_eq]
      have hsum :
          HasDerivAt (fun t : ℝ ↦ ∑ i : Fin N, (-y i * φ' (-y i * (t * ⟪v, s i⟫))) * ⟪s i, v⟫)
            (∑ i : Fin N, (1 / 4 : ℝ) * ⟪v, s i⟫ ^ 2) 0 :=
        HasDerivAt.fun_sum fun i _ ↦ hderiv_term i
      refine ((hsum.const_mul (1 / (N : ℝ))).sub_const
        ⟪gradient (logisticRegressionLoss s y) 0, v⟫).congr_deriv ?_
      rw [norm_logisticFeatureMap_sq, ← Finset.mul_sum]; ring
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • (h (0 + t) - h 0) ≤ L * ‖v‖ ^ 2 := by
      refine eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ ?_
      have hh0 : h 0 = 0 := by simp [h]
      rw [zero_add, hh0, sub_zero, smul_eq_mul]
      have hlip_t : h t ≤ L * t * ‖v‖ ^ 2 := by
        calc
          h t ≤ ‖gradient (logisticRegressionLoss s y) (t • v) -
              gradient (logisticRegressionLoss s y) 0‖ * ‖v‖ := real_inner_le_norm _ v
          _ ≤ (L * ‖t • v - 0‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (hL.lipschitz (t • v) 0) (norm_nonneg v)
          _ = L * t * ‖v‖ ^ 2 := by
              rw [sub_zero, norm_smul, Real.norm_of_nonneg ht.le]; ring
      exact (mul_le_mul_of_nonneg_left hlip_t (by positivity)).trans_eq (by field_simp [ht.ne'])
    have hle_quad : (1 / (4 * (N : ℝ))) * ‖logisticFeatureMap s v‖ ^ 2 ≤ L * ‖v‖ ^ 2 :=
      le_of_tendsto hderiv_sum.tendsto_slope_zero_right hev
    have hsq_le : ‖logisticFeatureMap s v‖ ^ 2 ≤ (Real.sqrt (4 * (N : ℝ) * L) * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg h4N_pos.le hL.nonneg)]
      have hmul := mul_le_mul_of_nonneg_left hle_quad h4N_pos.le
      have hleft : (4 * (N : ℝ)) * ((1 / (4 * (N : ℝ))) * ‖logisticFeatureMap s v‖ ^ 2) =
          ‖logisticFeatureMap s v‖ ^ 2 := by field_simp [h4N_pos.ne']
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le
  have hop_sq : ‖logisticFeatureMap s‖ ^ 2 ≤ 4 * (N : ℝ) * L := by
    calc
      ‖logisticFeatureMap s‖ ^ 2 ≤ (Real.sqrt (4 * (N : ℝ) * L)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) hbound_vec) 2
      _ = 4 * (N : ℝ) * L := Real.sq_sqrt (mul_nonneg h4N_pos.le hL.nonneg)
  exact (mul_le_mul_of_nonneg_left hop_sq (by positivity)).trans_eq (by field_simp [h4N_pos.ne'])

/-- Singular-value form of `le_of_hasLipschitzGrad_logisticRegressionLoss`. -/
theorem le_of_hasLipschitzGrad_logisticRegressionLoss_singularValue {N n : ℕ}
    (s : Fin N → EuclideanSpace ℝ (Fin n)) (y : Fin N → ℝ)
    (hN : 0 < N) (hy : ∀ i : Fin N, y i ^ 2 = 1) {L : ℝ}
    (hL : TauCeti.HasLipschitzGrad L (logisticRegressionLoss s y)
      (gradient (logisticRegressionLoss s y))) :
    (1 / (4 * (N : ℝ))) * ((logisticFeatureMap s).singularValue 0 : ℝ) ^ 2 ≤ L := by
  rw [← opNorm_logisticFeatureMap_eq_singularValue_zero]
  exact le_of_hasLipschitzGrad_logisticRegressionLoss s y hN hy hL

/-- Local smoothness of `logisticRegressionLoss` for any features `s` and labels `y`. -/
theorem isLocallySmooth_logisticRegressionLoss {N n : ℕ}
    (s : Fin N → EuclideanSpace ℝ (Fin n)) (y : Fin N → ℝ) :
    IsLocallySmooth (logisticRegressionLoss s y) :=
  isLocallySmooth_of_hasLipschitzGrad (by positivity)
    ((hasLipschitzGrad_logisticRegressionLoss_weighted s y).mono
      (le_add_of_nonneg_right zero_le_one))

end LogisticRegressionProperties

section AdaptiveGamma

/-- Adaptive update step for $\gamma_k$ (Eq. `(25)`, `main.tex:424-433`):
$\gamma_k = \gamma_{k-1} / \theta$ when $\alpha_{k-1} = \alpha_{k-1}^{(1)}$, and
$\gamma_k = \theta \gamma_{k-1}$ when $\alpha_{k-1} = \alpha_{k-1}^{(2)}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def adaptiveGammaStep (θ γ_prev α_prev α1_prev : ℝ) : ℝ :=
  if α_prev = α1_prev then γ_prev / θ else θ * γ_prev

/-- Defining equality for `adaptiveGammaStep`. -/
theorem adaptiveGammaStep_def (θ γ_prev α_prev α1_prev : ℝ) :
    adaptiveGammaStep θ γ_prev α_prev α1_prev =
      if α_prev = α1_prev then γ_prev / θ else θ * γ_prev := rfl

/-- Evaluation lemma for `adaptiveGammaStep`. -/
@[simp, grind =]
theorem adaptiveGammaStep_apply (θ γ_prev α_prev α1_prev : ℝ) :
    adaptiveGammaStep θ γ_prev α_prev α1_prev =
      if α_prev = α1_prev then γ_prev / θ else θ * γ_prev := rfl

/-- Branch of `adaptiveGammaStep` when the first bound $\alpha_{k-1}^{(1)}$ is active. -/
theorem adaptiveGammaStep_of_eq {θ γ_prev α_prev α1_prev : ℝ} (h : α_prev = α1_prev) :
    adaptiveGammaStep θ γ_prev α_prev α1_prev = γ_prev / θ := by
  rw [adaptiveGammaStep_apply, ite_eq_left_iff.mpr fun hne ↦ absurd h hne]

/-- Branch of `adaptiveGammaStep` when the first bound $\alpha_{k-1}^{(1)}$ is not active. -/
theorem adaptiveGammaStep_of_ne {θ γ_prev α_prev α1_prev : ℝ} (h : α_prev ≠ α1_prev) :
    adaptiveGammaStep θ γ_prev α_prev α1_prev = θ * γ_prev := by
  rw [adaptiveGammaStep_apply, ite_eq_right_iff.mpr fun heq ↦ absurd heq h]

/-- Positivity of `adaptiveGammaStep` when `0 < θ` and `0 < γ_prev`. -/
theorem adaptiveGammaStep_pos {θ γ_prev : ℝ} (hθ : 0 < θ) (hγ : 0 < γ_prev)
    (α_prev α1_prev : ℝ) : 0 < adaptiveGammaStep θ γ_prev α_prev α1_prev := by
  rw [adaptiveGammaStep_apply]; split_ifs <;> positivity

/-- Sequence predicate for the adaptive $\gamma_k$ recursion:
$\gamma_{k+1} = \mathrm{adaptiveGammaStep}\,\theta\,\gamma_k\,\alpha_k\,\alpha_k^{(1)}$. -/
@[expose, nolint defsWithUnderscore]
def IsAdaptiveGammaSeq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (x : ℕ → E) (α γ : ℕ → ℝ) (θ : ℝ) : Prop :=
  ∀ k : ℕ, γ (k + 1) = adaptiveGammaStep θ (γ k) (α k) (affgdBound1 f x γ k)

/-- Defining equality for `IsAdaptiveGammaSeq`. -/
theorem isAdaptiveGammaSeq_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (x : ℕ → E) (α γ : ℕ → ℝ) (θ : ℝ) :
    IsAdaptiveGammaSeq f x α γ θ =
      ∀ k : ℕ, γ (k + 1) = adaptiveGammaStep θ (γ k) (α k) (affgdBound1 f x γ k) := rfl

/-- Characterization of `IsAdaptiveGammaSeq`. -/
@[simp, grind =]
theorem isAdaptiveGammaSeq_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {x : ℕ → E} {α γ : ℕ → ℝ} {θ : ℝ} :
    IsAdaptiveGammaSeq f x α γ θ ↔
      ∀ k : ℕ, γ (k + 1) = adaptiveGammaStep θ (γ k) (α k) (affgdBound1 f x γ k) := Iff.rfl

/-- Strict growth of `adaptiveGammaStep` when the first bound $\alpha_{k-1}^{(1)}$ is active and
$\theta \in (0, 1)$ (Eq. `(25)`, `main.tex:424-443`). -/
theorem adaptiveGammaStep_gt_of_eq {θ γ_prev : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hγ : 0 < γ_prev)
    {α_prev α1_prev : ℝ} (h : α_prev = α1_prev) :
    γ_prev < adaptiveGammaStep θ γ_prev α_prev α1_prev := by
  rw [adaptiveGammaStep_of_eq h, lt_div_iff₀ hθ0]
  nlinarith [hθ0, hθ1, hγ]

/-- Strict decrease of `adaptiveGammaStep` when the first bound $\alpha_{k-1}^{(1)}$ is not
active and $\theta \in (0, 1)$ (Eq. `(25)`, `main.tex:424-443`). -/
theorem adaptiveGammaStep_lt_of_ne {θ γ_prev : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hγ : 0 < γ_prev)
    {α_prev α1_prev : ℝ} (h : α_prev ≠ α1_prev) :
    adaptiveGammaStep θ γ_prev α_prev α1_prev < γ_prev := by
  rw [adaptiveGammaStep_of_ne h]
  have hpos : 0 < θ * γ_prev := mul_pos hθ0 hγ
  nlinarith [hpos, hθ1, hγ]

/-- Interval preservation for `adaptiveGammaStep`: if $\theta, \gamma_{k-1} \in (0, 1)$ and
$\gamma_{k-1} < \theta$ whenever $\alpha_{k-1} = \alpha_{k-1}^{(1)}$, then
$\gamma_k \in (0, 1)$ (Eq. `(25)`, `main.tex:424-443`). -/
theorem adaptiveGammaStep_mem_Ioo {θ γ_prev : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hγ : γ_prev ∈ Ioo (0 : ℝ) 1) {α_prev α1_prev : ℝ} (hlt : α_prev = α1_prev → γ_prev < θ) :
    adaptiveGammaStep θ γ_prev α_prev α1_prev ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨adaptiveGammaStep_pos hθ.1 hγ.1 α_prev α1_prev, ?_⟩
  by_cases h : α_prev = α1_prev
  · rw [adaptiveGammaStep_of_eq h, div_lt_one hθ.1]
    exact hlt h
  · exact (adaptiveGammaStep_lt_of_ne hθ.1 hθ.2 hγ.1 h).trans hγ.2

end AdaptiveGamma

section NonVacuityWitness

/-- Concrete 2D non-separable feature dataset ($N = 4, n = 2$):
$s_0 = s_1 = (1, 0)$ and $s_2 = s_3 = (0, 1)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def logisticExampleFeatures : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![1, 0]
  | 2 => WithLp.toLp 2 ![0, 1]
  | 3 => WithLp.toLp 2 ![0, 1]

/-- Evaluation of `logisticExampleFeatures` at `0`. -/
@[simp, grind =] theorem logisticExampleFeatures_zero :
    logisticExampleFeatures 0 = WithLp.toLp 2 ![1, 0] := rfl

/-- Evaluation of `logisticExampleFeatures` at `1`. -/
@[simp, grind =] theorem logisticExampleFeatures_one :
    logisticExampleFeatures 1 = WithLp.toLp 2 ![1, 0] := rfl

/-- Evaluation of `logisticExampleFeatures` at `2`. -/
@[simp, grind =] theorem logisticExampleFeatures_two :
    logisticExampleFeatures 2 = WithLp.toLp 2 ![0, 1] := rfl

/-- Evaluation of `logisticExampleFeatures` at `3`. -/
@[simp, grind =] theorem logisticExampleFeatures_three :
    logisticExampleFeatures 3 = WithLp.toLp 2 ![0, 1] := rfl

/-- Concrete binary labels $y = (1, -1, 1, -1)$ for the non-separable 2D witness. -/
@[expose, nolint defsWithUnderscore]
def logisticExampleLabels : Fin 4 → ℝ
  | 0 => 1
  | 1 => -1
  | 2 => 1
  | 3 => -1

/-- Evaluation of `logisticExampleLabels` at `0`. -/
@[simp, grind =] theorem logisticExampleLabels_zero : logisticExampleLabels 0 = 1 := rfl

/-- Evaluation of `logisticExampleLabels` at `1`. -/
@[simp, grind =] theorem logisticExampleLabels_one : logisticExampleLabels 1 = -1 := rfl

/-- Evaluation of `logisticExampleLabels` at `2`. -/
@[simp, grind =] theorem logisticExampleLabels_two : logisticExampleLabels 2 = 1 := rfl

/-- Evaluation of `logisticExampleLabels` at `3`. -/
@[simp, grind =] theorem logisticExampleLabels_three : logisticExampleLabels 3 = -1 := rfl

/-- Every label in `logisticExampleLabels` satisfies $y_i^2 = 1$. -/
theorem logisticExampleLabels_sq (i : Fin 4) : logisticExampleLabels i ^ 2 = 1 := by
  fin_cases i <;> norm_num

/-- Every label in `logisticExampleLabels` satisfies $|y_i| \le 1$. -/
theorem abs_logisticExampleLabels_le (i : Fin 4) : |logisticExampleLabels i| ≤ 1 := by
  fin_cases i <;> norm_num

/-- The concrete witness dataset `(logisticExampleFeatures, logisticExampleLabels)` is not
linearly separable. -/
theorem not_linearlySeparable_logisticExample :
    ¬ ∃ (w : EuclideanSpace ℝ (Fin 2)) (b : ℝ),
      ∀ i : Fin 4, 0 < logisticExampleLabels i * (⟪w, logisticExampleFeatures i⟫ + b) := by
  rintro ⟨w, b, h⟩
  have h0 := h 0; have h1 := h 1
  simp only [logisticExampleLabels_zero, logisticExampleFeatures_zero,
    logisticExampleLabels_one, logisticExampleFeatures_one, one_mul, neg_mul] at h0 h1
  linarith

private lemma inner_logisticExampleFeatures (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, logisticExampleFeatures 0⟫ = x 0 ∧ ⟪x, logisticExampleFeatures 1⟫ = x 0 ∧
      ⟪x, logisticExampleFeatures 2⟫ = x 1 ∧ ⟪x, logisticExampleFeatures 3⟫ = x 1 := by
  simp only [logisticExampleFeatures_zero, logisticExampleFeatures_one,
    logisticExampleFeatures_two, logisticExampleFeatures_three, PiLp.inner_apply,
    Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Zero is a global minimizer of the concrete 2D non-separable logistic regression loss. -/
theorem zero_mem_minimizerSet_logisticExample :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      minimizerSet (logisticRegressionLoss logisticExampleFeatures logisticExampleLabels) := by
  rw [mem_minimizerSet_iff]
  intro y _
  have hgrad0 :
      gradient (logisticRegressionLoss logisticExampleFeatures logisticExampleLabels) 0 = 0 := by
    rw [gradient_logisticRegressionLoss, Fin.sum_univ_four]
    simp only [inner_zero_left, mul_zero, Real.exp_zero, logisticExampleLabels_zero,
      logisticExampleLabels_one, logisticExampleLabels_two, logisticExampleLabels_three,
      logisticExampleFeatures_zero, logisticExampleFeatures_one, logisticExampleFeatures_two,
      logisticExampleFeatures_three]
    norm_num
  have hconv := convexOn_logisticRegressionLoss logisticExampleFeatures logisticExampleLabels
  have hd : HasFDerivAt (logisticRegressionLoss logisticExampleFeatures logisticExampleLabels)
      (innerSL ℝ
        (gradient (logisticRegressionLoss logisticExampleFeatures logisticExampleLabels) 0))
      0 := by
    convert (hasGradientAt_logisticRegressionLoss
      logisticExampleFeatures logisticExampleLabels 0).hasFDerivAt using 1
    rw [gradient_logisticRegressionLoss]
    ext v; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  have htan := hconv.add_inner_le_of_hasFDerivAt hd y
  rw [hgrad0, inner_zero_left, add_zero] at htan
  exact htan

/-- Zero is the unique global minimizer of the concrete 2D non-separable logistic regression
loss. -/
theorem eq_zero_of_mem_minimizerSet_logisticExample {xstar : EuclideanSpace ℝ (Fin 2)}
    (hx : xstar ∈ minimizerSet
      (logisticRegressionLoss logisticExampleFeatures logisticExampleLabels)) :
    xstar = 0 := by
  have hgrad0 := gradient_eq_zero_of_mem_minimizerSet hx
  rw [gradient_logisticRegressionLoss, Fin.sum_univ_four] at hgrad0
  obtain ⟨h0, h1, h2, h3⟩ := inner_logisticExampleFeatures xstar
  rw [h0, h1, h2, h3, logisticExampleLabels_zero, logisticExampleLabels_one,
    logisticExampleLabels_two, logisticExampleLabels_three, logisticExampleFeatures_zero,
    logisticExampleFeatures_one, logisticExampleFeatures_two, logisticExampleFeatures_three]
    at hgrad0
  have hid (t : ℝ) :
      -(Real.exp (-t) / (1 + Real.exp (-t))) + Real.exp t / (1 + Real.exp t) =
        (Real.exp t - 1) / (1 + Real.exp t) := by
    have hneg : Real.exp (-t) / (1 + Real.exp (-t)) = 1 / (1 + Real.exp t) := by
      rw [Real.exp_neg]; field_simp; ring
    rw [hneg]; ring
  have hj0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hgrad0
  have hj1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hgrad0
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.zero_apply, smul_eq_mul] at hj0 hj1
  norm_num at hj0 hj1
  have hcoord0 : (Real.exp (xstar 0) - 1) / (1 + Real.exp (xstar 0)) = 0 := by
    rw [← hid]; linarith
  have hcoord1 : (Real.exp (xstar 1) - 1) / (1 + Real.exp (xstar 1)) = 0 := by
    rw [← hid]; linarith
  have hzero (j : Fin 2) (hc : (Real.exp (xstar j) - 1) / (1 + Real.exp (xstar j)) = 0) :
      xstar j = 0 := by
    have hpos : 0 < 1 + Real.exp (xstar j) := by positivity
    simpa using congr_arg Real.log
      (sub_eq_zero.mp ((div_eq_zero_iff.mp hc).resolve_right hpos.ne'))
  ext j; fin_cases j
  · exact hzero 0 hcoord0
  · exact hzero 1 hcoord1

/-- The concrete 2D non-separable logistic regression objective satisfies
`IsStandingAssumption`. -/
theorem isStandingAssumption_logisticExample :
    IsStandingAssumption
      (logisticRegressionLoss logisticExampleFeatures logisticExampleLabels) := by
  rw [isStandingAssumption_iff]
  exact ⟨isLocallySmooth_logisticRegressionLoss logisticExampleFeatures logisticExampleLabels,
    convexOn_logisticRegressionLoss logisticExampleFeatures logisticExampleLabels,
    ⟨0, zero_mem_minimizerSet_logisticExample⟩⟩

/-- Exact squared operator norm `‖logisticFeatureMap logisticExampleFeatures‖ ^ 2 = 2`. -/
theorem opNorm_sq_logisticFeatureMap_logisticExample :
    ‖logisticFeatureMap logisticExampleFeatures‖ ^ 2 = 2 := by
  have hvec : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖logisticFeatureMap logisticExampleFeatures x‖ ^ 2 = 2 * ‖x‖ ^ 2 := by
    intro x
    obtain ⟨h0, h1, h2, h3⟩ := inner_logisticExampleFeatures x
    rw [norm_logisticFeatureMap_sq, Fin.sum_univ_four, h0, h1, h2, h3,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; ring
  have hle : ‖logisticFeatureMap logisticExampleFeatures‖ ≤ Real.sqrt 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) fun x ↦ ?_
    have hsq : ‖logisticFeatureMap logisticExampleFeatures x‖ ^ 2 ≤ (Real.sqrt 2 * ‖x‖) ^ 2 := by
      rw [hvec x, mul_pow, Real.sq_sqrt (by norm_num)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hge : Real.sqrt 2 ≤ ‖logisticFeatureMap logisticExampleFeatures‖ := by
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he0_norm : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e0]
      exact le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero zero_le_one hsq.le)
        (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq.ge)
    have hbound := (logisticFeatureMap logisticExampleFeatures).le_opNorm e0
    rw [he0_norm, mul_one] at hbound
    have hsq : (Real.sqrt 2) ^ 2 ≤ ‖logisticFeatureMap logisticExampleFeatures e0‖ ^ 2 := by
      rw [hvec e0, he0_norm, Real.sq_sqrt (by norm_num)]; norm_num
    exact (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq).trans hbound
  rw [le_antisymm hle hge, Real.sq_sqrt (by norm_num)]

/-- Exact zeroth singular value squared `((logisticFeatureMap _).singularValue 0 : ℝ) ^ 2 = 2`. -/
theorem singularValue_zero_sq_logisticExample :
    ((logisticFeatureMap logisticExampleFeatures).singularValue 0 : ℝ) ^ 2 = 2 := by
  rw [← opNorm_logisticFeatureMap_eq_singularValue_zero,
    opNorm_sq_logisticFeatureMap_logisticExample]

/-- The concrete 2D non-separable logistic regression loss is globally `(1 / 8)`-smooth. -/
theorem hasLipschitzGrad_logisticExample :
    TauCeti.HasLipschitzGrad (1 / 8 : ℝ)
      (logisticRegressionLoss logisticExampleFeatures logisticExampleLabels)
      (gradient (logisticRegressionLoss logisticExampleFeatures logisticExampleLabels)) := by
  have h := hasLipschitzGrad_logisticRegressionLoss logisticExampleFeatures logisticExampleLabels
    (by decide) abs_logisticExampleLabels_le
  rwa [opNorm_sq_logisticFeatureMap_logisticExample, show (1 / (4 * ((4 : ℕ) : ℝ))) * 2 = 1 / 8
    by norm_num] at h

/-- Minimality of `1 / 8` as a global smoothness constant for the concrete 2D witness. -/
theorem le_of_hasLipschitzGrad_logisticExample {L : ℝ}
    (hL : TauCeti.HasLipschitzGrad L
      (logisticRegressionLoss logisticExampleFeatures logisticExampleLabels)
      (gradient (logisticRegressionLoss logisticExampleFeatures logisticExampleLabels))) :
    (1 / 8 : ℝ) ≤ L := by
  have h := le_of_hasLipschitzGrad_logisticRegressionLoss
    logisticExampleFeatures logisticExampleLabels (by decide) logisticExampleLabels_sq hL
  rwa [opNorm_sq_logisticFeatureMap_logisticExample, show (1 / (4 * ((4 : ℕ) : ℝ))) * 2 = 1 / 8
    by norm_num] at h

private lemma localSmoothnessEst_logisticExample_le (y z : EuclideanSpace ℝ (Fin 2)) :
    localSmoothnessEst (logisticRegressionLoss logisticExampleFeatures logisticExampleLabels) y z ≤
      1 / 8 := by
  by_cases h : ‖y - z‖ = 0
  · rw [localSmoothnessEst_apply, h, div_zero]
    norm_num
  · have hpos : 0 < ‖y - z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    rw [localSmoothnessEst_apply, div_le_iff₀ hpos]
    exact hasLipschitzGrad_logisticExample.lipschitz y z

private lemma exists_logisticExample_affgd_step (z : EuclideanSpace ℝ (Fin 2)) {α_prev : ℝ}
    (hα : 0 < α_prev) :
    ∃ a : ℝ, 0 < a ∧
      let f := logisticRegressionLoss logisticExampleFeatures logisticExampleLabels
      let B : ℝ := (α_prev / (7 / 10 : ℝ) ^ 2) *
        ((1 - (7 / 10 : ℝ) ^ 2) / (1 - (7 / 10 : ℝ) ^ 2))
      let L_est := localSmoothnessEst f (z - a • gradient f z) z
      a = if L_est = 0 then B else min ((7 / 10 : ℝ) / L_est) B := by
  let f := logisticRegressionLoss logisticExampleFeatures logisticExampleLabels
  let g := gradient f z
  let B : ℝ := (α_prev / (7 / 10 : ℝ) ^ 2) *
    ((1 - (7 / 10 : ℝ) ^ 2) / (1 - (7 / 10 : ℝ) ^ 2))
  have hB_eq : B = α_prev / (7 / 10 : ℝ) ^ 2 := by
    dsimp [B]
    field_simp
  have hB_pos : 0 < B := by
    rw [hB_eq]
    positivity
  by_cases hB_cond : B * localSmoothnessEst f (z - B • g) z ≤ 7 / 10
  · refine ⟨B, hB_pos, ?_⟩
    dsimp only [f, B, g] at *
    by_cases hL0 : localSmoothnessEst f (z - B • g) z = 0
    · exact (ite_eq_left_iff.mpr fun hne ↦ absurd hL0 hne).symm
    · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hL0, eq_comm, min_eq_right_iff]
      have hL_pos : 0 < localSmoothnessEst f (z - B • g) z :=
        lt_of_le_of_ne (localSmoothnessEst_nonneg f _ _) (Ne.symm hL0)
      exact (le_div_iff₀ hL_pos).mpr hB_cond
  · push Not at hB_cond
    have hg : g ≠ 0 := by
      intro hg0
      have hzero : localSmoothnessEst f (z - B • g) z = 0 := by
        simp [hg0]
      rw [hzero, mul_zero] at hB_cond
      linarith
    have hg_norm : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hL_B_le : localSmoothnessEst f (z - B • g) z ≤ 1 / 8 :=
      localSmoothnessEst_logisticExample_le (z - B • g) z
    have hB_lb : 28 / 5 ≤ B := by
      have hmul : B * localSmoothnessEst f (z - B • g) z ≤ B * (1 / 8) :=
        mul_le_mul_of_nonneg_left hL_B_le hB_pos.le
      linarith
    have hgrad_cont : Continuous (gradient f) :=
      Metric.continuous_iff.mpr fun u ε hε ↦ ⟨ε * 8, by positivity, fun v hv ↦ by
        rw [dist_eq_norm] at hv ⊢
        have hlip := hasLipschitzGrad_logisticExample.lipschitz v u
        dsimp only [f]
        linarith⟩
    let φ : ℝ → ℝ := fun a ↦
      a * ‖gradient f (z - a • g) - g‖ - (7 / 10 : ℝ) * (a * ‖g‖)
    have hφ_cont : Continuous φ :=
      (continuous_id.mul
        ((hgrad_cont.comp (continuous_const.sub (continuous_id.smul continuous_const))).sub
          continuous_const).norm).sub
        (continuous_const.mul (continuous_id.mul continuous_const))
    have hφ_left : φ (28 / 5) ≤ 0 := by
      dsimp only [φ]
      have hlip : ‖gradient f (z - (28 / 5 : ℝ) • g) - g‖ ≤
          (1 / 8 : ℝ) * ‖(z - (28 / 5 : ℝ) • g) - z‖ :=
        hasLipschitzGrad_logisticExample.lipschitz (z - (28 / 5 : ℝ) • g) z
      have hdiff : ‖(z - (28 / 5 : ℝ) • g) - z‖ = (28 / 5 : ℝ) * ‖g‖ := by
        rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num)]
      rw [hdiff] at hlip
      nlinarith
    have hφ_right : 0 ≤ φ B := by
      dsimp only [φ]
      have hdiffB : ‖(z - B • g) - z‖ = B * ‖g‖ := by
        rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hB_pos]
      have hrel : B * ‖gradient f (z - B • g) - g‖ =
          (B * localSmoothnessEst f (z - B • g) z) * (B * ‖g‖) := by
        rw [localSmoothnessEst_apply, hdiffB]
        change B * ‖gradient f (z - B • g) - gradient f z‖ = _
        field_simp [hB_pos.ne', hg_norm.ne']
      rw [hrel]
      nlinarith [mul_pos hB_pos hg_norm]
    obtain ⟨a, ha, hφa⟩ :=
      intermediate_value_Icc hB_lb hφ_cont.continuousOn ⟨hφ_left, hφ_right⟩
    have ha_pos : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
    have hdiff_a : ‖(z - a • g) - z‖ = a * ‖g‖ := by
      rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos]
    have hgrad_a : ‖gradient f (z - a • g) - g‖ = (7 / 10 : ℝ) * ‖g‖ := by
      dsimp only [φ] at hφa
      have hmul_eq : a * ‖gradient f (z - a • g) - g‖ = a * ((7 / 10 : ℝ) * ‖g‖) := by
        linarith
      exact mul_left_cancel₀ ha_pos.ne' hmul_eq
    have hL_a : localSmoothnessEst f (z - a • g) z = (7 / 10 : ℝ) / a := by
      rw [localSmoothnessEst_apply, hgrad_a, hdiff_a]
      field_simp [ha_pos.ne', hg_norm.ne']
    have hL_ne : localSmoothnessEst f (z - a • g) z ≠ 0 := by
      rw [hL_a]
      positivity
    refine ⟨a, ha_pos, ?_⟩
    dsimp only [f, B, g] at *
    have hdiv_a : (7 / 10 : ℝ) / localSmoothnessEst f (z - a • gradient f z) z = a := by
      rw [hL_a]
      field_simp [ha_pos.ne']
    rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hL_ne, hdiv_a, eq_comm, min_eq_left_iff]
    exact ha.2

/-- **Joint non-vacuity witness** on the concrete 2D non-separable logistic regression objective
`f = logisticRegressionLoss logisticExampleFeatures logisticExampleLabels` starting from
`x₀ = (1, 0) ≠ 0` with `α_init = 1 / 10`, `γ_init = 7 / 10`, and constant `γ _ = 7 / 10`
(`main.tex:411`): there exist `α` and `x` satisfying `IsStandingAssumption`, `IsGDSeq`,
`IsAFFGDStepSeq`, and the non-degeneracy conditions on `Filter.limsup γ` and `Filter.liminf γ`. -/
theorem logisticRegression_affgd_nonvacuous :
    let f := logisticRegressionLoss logisticExampleFeatures logisticExampleLabels
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let α_init : ℝ := 1 / 10
    let γ_init : ℝ := 7 / 10
    let γ : ℕ → ℝ := fun _ ↦ 7 / 10
    ∃ (α : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 2)),
      x 0 = x₀ ∧
      IsStandingAssumption f ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ minimizerSet f ∧
      IsGDSeq f α x ∧
      IsAFFGDStepSeq f x α_init γ_init α γ ∧
      Filter.limsup γ atTop ≠ 1 ∧
      Filter.liminf γ atTop ≠ 0 := by
  let f := logisticRegressionLoss logisticExampleFeatures logisticExampleLabels
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let α_init : ℝ := 1 / 10
  let γ_init : ℝ := 7 / 10
  let γ : ℕ → ℝ := fun _ ↦ 7 / 10
  let stepFn : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun p ↦
    if h : 0 < p.2 then
      let a := Classical.choose (exists_logisticExample_affgd_step p.1 h)
      (p.1 - a • gradient f p.1, a)
    else
      (p.1, 1)
  let seq : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ :=
    Nat.rec (x₀, α_init) (fun _ p ↦ stepFn p)
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (seq k).1
  let α : ℕ → ℝ := fun k ↦ (seq (k + 1)).2
  have hseq_snd : ∀ k : ℕ, (seq k).2 = prevAlpha α_init α k := by
    intro k
    cases k with
    | zero => rfl
    | succ k => rfl
  have hseq_eq : ∀ k : ℕ, seq k = (x k, prevAlpha α_init α k) := fun k ↦
    Prod.ext rfl (hseq_snd k)
  have hprev_pos : ∀ k : ℕ, 0 < prevAlpha α_init α k := by
    intro k
    induction k with
    | zero => norm_num [α_init]
    | succ k ih =>
      have hsk : seq (k + 1) = stepFn (seq k) := rfl
      rw [prevAlpha_succ]
      change 0 < (seq (k + 1)).2
      rw [hsk, hseq_eq k]
      dsimp only [stepFn]
      split_ifs
      exact (Classical.choose_spec (exists_logisticExample_affgd_step (x k) ih)).1
  have hstep_all : ∀ k : ℕ,
      x (k + 1) = x k - α k • gradient f (x k) ∧
      α k = if seqLocalSmoothness f x k = 0 then affgdBound2 α_init γ_init α γ k
        else min (affgdBound1 f x γ k) (affgdBound2 α_init γ_init α γ k) := by
    intro k
    have hprev : 0 < prevAlpha α_init α k := hprev_pos k
    have hsk : seq (k + 1) = stepFn (seq k) := rfl
    have hspec := (Classical.choose_spec (exists_logisticExample_affgd_step (x k) hprev)).2
    have hx_succ : x (k + 1) =
        x k - Classical.choose (exists_logisticExample_affgd_step (x k) hprev) •
          gradient f (x k) := by
      change (seq (k + 1)).1 = _
      rw [hsk, hseq_eq k]
      dsimp only [stepFn]
      split_ifs
      rfl
    have hα_k : α k = Classical.choose (exists_logisticExample_affgd_step (x k) hprev) := by
      change (seq (k + 1)).2 = _
      rw [hsk, hseq_eq k]
      dsimp only [stepFn]
      split_ifs
      rfl
    refine ⟨?_, ?_⟩
    · rw [hx_succ, hα_k]
    · have hL_eq : seqLocalSmoothness f x k =
          localSmoothnessEst f
            (x k - Classical.choose (exists_logisticExample_affgd_step (x k) hprev) •
              gradient f (x k)) (x k) := by
        rw [seqLocalSmoothness_apply, hx_succ]
      have hb1_eq : affgdBound1 f x γ k =
          (7 / 10 : ℝ) /
            localSmoothnessEst f
              (x k - Classical.choose (exists_logisticExample_affgd_step (x k) hprev) •
                gradient f (x k)) (x k) := by
        rw [affgdBound1_apply, hL_eq]
      have hb2_eq : affgdBound2 α_init γ_init α γ k =
          (prevAlpha α_init α k / (7 / 10 : ℝ) ^ 2) *
            ((1 - (7 / 10 : ℝ) ^ 2) / (1 - (7 / 10 : ℝ) ^ 2)) := by
        rw [affgdBound2_apply]
        cases k <;> rfl
      rw [hα_k, hL_eq, hb1_eq, hb2_eq]
      exact hspec
  refine ⟨α, x, rfl, isStandingAssumption_logisticExample,
    zero_mem_minimizerSet_logisticExample, fun k ↦ (hstep_all k).1, ?_, ?_, ?_⟩
  · rw [isAFFGDStepSeq_iff]
    refine ⟨by norm_num [α_init], ⟨by norm_num [γ_init], by norm_num [γ_init]⟩, fun k ↦ ?_⟩
    exact ⟨⟨by norm_num [γ], by norm_num [γ]⟩, (hstep_all k).2⟩
  · rw [Filter.limsup_const]
    norm_num [γ]
  · rw [Filter.liminf_const]
    norm_num [γ]

end NonVacuityWitness

end Papers.arxiv_2508_19100
