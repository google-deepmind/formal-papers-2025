module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufeng Yang, Yi Zhou, Zhaosong Lu, "Nested
   Stochastic Algorithm for Generalized Sinkhorn distance-Regularized Distributionally Robust
   Optimization", arXiv:2503.22923v2, https://arxiv.org/abs/2503.22923v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2503_22923.DivergenceConjugates
public import Papers.arxiv_2503_22923.DualAttainment
public import Papers.arxiv_2503_22923.DualityOuter
public import Papers.arxiv_2503_22923.InnerSGD
public import Papers.arxiv_2503_22923.JointBatchSGD
public import Papers.arxiv_2503_22923.NestedComplexity
public import Papers.arxiv_2503_22923.OuterSGD

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Moments.SampleMean

/-!
# Parametric Nonconvex DRO Witness and Counterexamples to Unrepaired Source Claims

Parametric two-dimensional (`EuclideanSpace ℝ (Fin 2)`) nonconvex trigonometric generalized
Sinkhorn DRO model over `Bool` (`arXiv:2503.22923v2`), joint intended-domain non-vacuity
verification, and five counterexamples on genuine carriers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_22923.unifBool`, `Papers.arxiv_2503_22923.trigEll`,
  `Papers.arxiv_2503_22923.trigGradEll`, `Papers.arxiv_2503_22923.scaledHamming`,
  `Papers.arxiv_2503_22923.hammingCost`: uniform measure on `Bool`, nonconvex trigonometric
  loss and gradient on `EuclideanSpace ℝ (Fin 2)`, and scaled Hamming cost.
* `Papers.arxiv_2503_22923.trigModel_hasLipschitzSmoothLoss`,
  `Papers.arxiv_2503_22923.trigModel_assumption1`,
  `Papers.arxiv_2503_22923.trigModel_assumption2`,
  `Papers.arxiv_2503_22923.unitTrig_dualOuterObj`,
  `Papers.arxiv_2503_22923.unitTrig_gradOuter`: closed-form dual evaluations and parametric
  verification of smoothness and bounded-variance regularity.
* `Papers.arxiv_2503_22923.exists_nonconvex_intended_domain_witness`,
  `Papers.arxiv_2503_22923.exists_nonconvex_end_to_end_witness`: joint witnesses for loss
  nonconvexity, regularity assumptions, minimax duality, primal attainment, and end-to-end
  Algorithm `\ref{alg1}` / `\ref{alg2}` nested SGD convergence at $\eta_0 = 0$.
* `Papers.arxiv_2503_22923.counterexample_innerGrad_missing_lambda`,
  `Papers.arxiv_2503_22923.counterexample_innerSgd_large_epsTilde`,
  `Papers.arxiv_2503_22923.counterexample_outerMiniBatchGrad_second_moment`,
  `Papers.arxiv_2503_22923.counterexample_total_complexity_without_zeta_minibatch`,
  `Papers.arxiv_2503_22923.counterexample_table_chiSq_half_factor`: disproofs of the five
  unrepaired expressions in the source manuscript on regular instances.

## Source correspondence

From `main.tex` (`arXiv:2503.22923v2`):

* Joint witness for Theorem `\ref{thm: dual formulation}`, Assumptions `\ref{assum1}` and
  `\ref{assum2}`, Algorithm `\ref{alg1}`, Algorithm `\ref{alg2}`, and Theorem
  `\ref{thm: convergenestsgd}` / Corollary `\ref{thm: total complexity bound}`:
  `exists_nonconvex_intended_domain_witness`, `exists_nonconvex_end_to_end_witness`.
* Eq. `\eqref{gradient2}`, `\eqref{gradient3}`: `counterexample_innerGrad_missing_lambda`.
* Corollary `\ref{thm: innersgd}`: `counterexample_innerSgd_large_epsTilde`.
* Lemma `\ref{thm: boundedmoment3}`: `counterexample_outerMiniBatchGrad_second_moment`.
* Corollary `\ref{thm: total complexity bound}`:
  `counterexample_total_complexity_without_zeta_minibatch`.
* Table `\ref{f expression}`: `counterexample_table_chiSq_half_factor`.

## Formalization Notes

1. Eq. `\eqref{gradient2}` and Eq. `\eqref{gradient3}` omit $\lambda$ multiplying
   $c(\zeta, \xi_i)$ inside $(f^*)'$; for $\lambda = 2$, the unscaled expectations differ from
   `innerGradExact` and `outerGradExact` (`counterexample_innerGrad_missing_lambda`).
2. Corollary `\ref{thm: innersgd}` omits the step-size floor $D \ge 4 \widehat{\Delta} K'
   \tilde{\varepsilon}^{-2}$, failing when $\tilde{\varepsilon}^2 > R_2$
   (`counterexample_innerSgd_large_epsTilde`).
3. Lemma `\ref{thm: boundedmoment3}` divides all of $R_1 + 10\varepsilon^2$ by $B$, whereas
   single-$\zeta$ sampling leaves the $\zeta$-variance unreduced
   (`counterexample_outerMiniBatchGrad_second_moment`).
4. Corollary `\ref{thm: total complexity bound}` claims $T = \lceil \max(8 \Delta K R_1,
   16 \Delta K) \varepsilon^{-2} \rceil$ outer steps suffice at $B = \lceil \varepsilon^{-2}
   \rceil$ without mini-batching $\zeta$, violating the $7\varepsilon^2 + 5\varepsilon^4$ bound
   (`counterexample_total_complexity_without_zeta_minibatch`).
5. Table `\ref{f expression}` pairs $f(t) = \frac{1}{2}(t - 1)^2$ with the conjugate of
   $(t - 1)^2$, creating a strict primal-dual gap (`counterexample_table_chiSq_half_factor`).
-/

public section
noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2503_22923

section TrigModel

/-- Uniform probability measure `(1/2) • δ_true + (1/2) • δ_false` on `Bool`. -/
def unifBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- Definitional unfolding of `unifBool`. -/
theorem unifBool_def : unifBool =
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := by rfl

/-- `unifBool` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasure_unifBool : IsProbabilityMeasure unifBool :=
  ⟨by simp [unifBool_def, ENNReal.inv_two_add_inv_two]⟩

/-- Bochner integral with respect to `unifBool` as the two-point average over `Bool`. -/
theorem integral_unifBool {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (g : Bool → F) : ∫ b, g b ∂unifBool = (1 / 2 : ℝ) • g true + (1 / 2 : ℝ) • g false := by
  have ht : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hf : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [unifBool_def, integral_add_measure ht hf, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, show ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num]

/-- Real-valued integral with respect to `unifBool` as `(g true + g false) / 2`. -/
theorem integral_unifBool_real (g : Bool → ℝ) :
    ∫ b, g b ∂unifBool = (g true + g false) / 2 := by
  rw [integral_unifBool]; simp only [smul_eq_mul]; ring

/-- Parametric nonconvex trigonometric loss `(± scale) * sin (x 0)` on `ℝ²` and `Bool`. -/
def trigEll (scale : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) : ℝ :=
  (if b then scale else -scale) * Real.sin (x 0)

/-- Unapplied definitional unfolding of `trigEll`. -/
theorem trigEll_def (scale : ℝ) :
    trigEll scale = fun x b ↦ (if b then scale else -scale) * Real.sin (x 0) := by rfl

/-- Evaluation of `trigEll` at `(x, b)`. -/
@[simp, grind =] theorem trigEll_apply (scale : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    trigEll scale x b = (if b then scale else -scale) * Real.sin (x 0) := by rfl

/-- Exact gradient `((± scale) * cos (x 0)) • e₀` of `trigEll scale` with respect to `x`. -/
def trigGradEll (scale : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  ((if b then scale else -scale) * Real.cos (x 0)) • EuclideanSpace.single 0 1

/-- Unapplied definitional unfolding of `trigGradEll`. -/
theorem trigGradEll_def (scale : ℝ) : trigGradEll scale = fun x b ↦
    ((if b then scale else -scale) * Real.cos (x 0)) • EuclideanSpace.single 0 1 := by rfl

/-- Evaluation of `trigGradEll` at `(x, b)`. -/
@[simp, grind =] theorem trigGradEll_apply (scale : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    trigGradEll scale x b =
      ((if b then scale else -scale) * Real.cos (x 0)) • EuclideanSpace.single 0 1 := by rfl

/-- Scaled discrete Hamming cost equal to `0` on the diagonal and `cScale` off the diagonal. -/
def scaledHamming (cScale : ℝ) (ζ ξ : Bool) : ℝ := if ζ = ξ then 0 else cScale

/-- Unapplied definitional unfolding of `scaledHamming`. -/
theorem scaledHamming_def (cScale : ℝ) :
    scaledHamming cScale = fun ζ ξ ↦ if ζ = ξ then 0 else cScale := by rfl

/-- Evaluation of `scaledHamming` at `(ζ, ξ)`. -/
@[simp, grind =] theorem scaledHamming_apply (cScale : ℝ) (ζ ξ : Bool) :
    scaledHamming cScale ζ ξ = if ζ = ξ then 0 else cScale := by rfl

/-- Canonical unit Hamming transport cost `scaledHamming 1` on `Bool`. -/
def hammingCost : Bool → Bool → ℝ := scaledHamming 1

/-- Unapplied definitional unfolding of `hammingCost`. -/
theorem hammingCost_def : hammingCost = scaledHamming 1 := by rfl

/-- Evaluation of `hammingCost` at `(ζ, ξ)`. -/
@[simp, grind =] theorem hammingCost_apply (ζ ξ : Bool) :
    hammingCost ζ ξ = if ζ = ξ then 0 else 1 := by rw [hammingCost_def, scaledHamming_apply]

@[simp] private lemma euclidean_zero_apply (i : Fin 2) :
    (0 : EuclideanSpace ℝ (Fin 2)) i = 0 := rfl

private lemma inner_single_zero (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), z⟫ = z 0 := by
  simp [EuclideanSpace.inner_single_left]

private lemma single_zero_coord : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by
  rw [← inner_single_zero]; simp

private lemma norm_single_zero : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_single_zero, single_zero_coord]
  nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))]

private lemma abs_coord_zero_le_norm (z : EuclideanSpace ℝ (Fin 2)) : |z 0| ≤ ‖z‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z 0

private lemma abs_signed_scale {scale : ℝ} (hs : 0 ≤ scale) (b : Bool) :
    |if b then scale else -scale| = scale := by cases b <;> simp [abs_of_nonneg hs]

private lemma stronglyMeasurable_bool {F : Type*} [AddCommMonoid F] [TopologicalSpace F]
    [ContinuousAdd F] (g : Bool → F) : StronglyMeasurable g := by
  rw [show g = ({true} : Set Bool).indicator (fun _ ↦ g true) +
    ({false} : Set Bool).indicator (fun _ ↦ g false) by ext b; cases b <;> simp]
  exact (stronglyMeasurable_const.indicator (measurableSet_singleton true)).add
    (stronglyMeasurable_const.indicator (measurableSet_singleton false))

/-- Parametric verification of `G`-Lipschitz continuity and `L`-smoothness for `trigEll scale`
and `trigGradEll scale` whenever `0 ≤ scale ≤ min G L` and `0 < G`. -/
theorem trigModel_hasLipschitzSmoothLoss {scale G L : ℝ} (hs : 0 ≤ scale)
    (hG0 : 0 < G) (hG : scale ≤ G) (hL : scale ≤ L) :
    HasLipschitzSmoothLoss G L (trigEll scale) (trigGradEll scale) := by
  rw [hasLipschitzSmoothLoss_iff]
  refine ⟨hG0, hs.trans hL, fun ξ x y ↦ ?_, fun ξ ↦ ?_⟩
  · simp only [trigEll_apply, ← mul_sub, abs_mul, abs_signed_scale hs ξ]
    have hsin := (Real.abs_sin_sub_sin_le (x 0) (y 0)).trans (abs_coord_zero_le_norm (x - y))
    exact (mul_le_mul_of_nonneg_left hsin hs).trans
      (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
  · rw [hasLipschitzGrad_iff]; refine ⟨hs.trans hL, fun x ↦ ?_, fun x y ↦ ?_⟩
    · let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
        innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      have hcoord : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) L0 x :=
        L0.hasFDerivAt.congr_of_eventuallyEq
          (Eventually.of_forall fun z ↦ by simp [L0, inner_single_zero])
      have hmul := ((Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x hcoord).const_mul
        (if ξ then scale else -scale)
      refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
        simp [trigEll_apply])).congr_fderiv ?_
      ext v; simp only [smul_apply, L0, innerSL_apply_apply, inner_single_zero, trigGradEll_apply,
        inner_smul_left, RCLike.conj_to_real, smul_eq_mul]; ring
    · simp only [trigGradEll_apply, ← sub_smul, ← mul_sub, norm_smul, Real.norm_eq_abs,
        norm_single_zero, mul_one, abs_mul, abs_signed_scale hs ξ]
      have hcos := (Real.abs_cos_sub_cos_le (x 0) (y 0)).trans (abs_coord_zero_le_norm (x - y))
      exact (mul_le_mul_of_nonneg_left hcos hs).trans
        (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

private lemma chiSqConj_subgrad (u y : ℝ) :
    chiSqConj u + chiSqConjDeriv u * (y - u) ≤ chiSqConj y := by
  simp only [chiSqConj_apply, chiSqConjDeriv_apply]
  rcases max_cases (y + 2) 0 with ⟨hy, _⟩ | ⟨hy, _⟩ <;>
    rcases max_cases (u + 2) 0 with ⟨hu, _⟩ | ⟨hu, _⟩ <;> rw [hy, hu]
  · nlinarith [sq_nonneg (y - u)]
  · nlinarith [sq_nonneg (y + 2)]
  · nlinarith [sq_nonneg (u + 2)]
  · linarith

private lemma trigModel_inner_eval {scale cScale lam beta : ℝ}
    (hs : 0 ≤ scale) (hc : 0 ≤ cScale) (hlam : 0 < lam) (hbeta : 0 < beta)
    (hregime : scale + lam * cScale / 2 ≤ 2 * lam * beta)
    (x : EuclideanSpace ℝ (Fin 2)) (ζ : Bool) :
    let ηStar : ℝ := -(lam * cScale / 2)
    let A : ℝ := scale * Real.sin (x 0) + (if ζ then 1 else -1) * (lam * cScale / 2)
    innerGradExact unifBool lam beta (trigEll scale) (scaledHamming cScale)
        chiSqConjDeriv x ζ ηStar = 0 ∧
      IsMinOn (dualInnerObj unifBool lam beta (trigEll scale) (scaledHamming cScale)
        chiSqConj ζ x) univ ηStar ∧
      dualPsi unifBool lam beta (trigEll scale) (scaledHamming cScale) chiSqConj ζ x =
        A ^ 2 / (4 * lam * beta) - lam * cScale / 2 := by
  intro ηStar A; have hlb : 0 < lam * beta := mul_pos hlam hbeta
  have hS : |scale * Real.sin (x 0)| ≤ scale := by
    rw [abs_mul, abs_of_nonneg hs]; exact mul_le_of_le_one_right hs (Real.abs_sin_le_one _)
  have hC : 0 ≤ lam * cScale / 2 := by positivity
  have htri : |A| ≤ |scale * Real.sin (x 0)| + lam * cScale / 2 := by
    dsimp only [A]; cases ζ <;> exact (abs_add_le _ _).trans_eq (by simp [abs_of_nonneg hC])
  let u : ℝ := A / (lam * beta)
  have hu_le : |u| ≤ 2 := by
    dsimp only [u]; rw [abs_div, abs_of_pos hlb]; exact (div_le_iff₀ hlb).2 (by linarith)
  have hu_pos : 0 ≤ u + 2 := by linarith [(abs_le.1 hu_le).1]
  have hnu_pos : 0 ≤ -u + 2 := by linarith [(abs_le.1 hu_le).2]
  have hnum_true : (trigEll scale x true - lam * scaledHamming cScale ζ true - ηStar) /
      (lam * beta) = u := by
    dsimp only [u, A, ηStar]; cases ζ <;> simp [trigEll_apply, scaledHamming_apply]; ring
  have hnum_false : (trigEll scale x false - lam * scaledHamming cScale ζ false - ηStar) /
      (lam * beta) = -u := by
    dsimp only [u, A, ηStar]; cases ζ <;> simp [trigEll_apply, scaledHamming_apply] <;> ring
  have hderiv_sum : chiSqConjDeriv u + chiSqConjDeriv (-u) = 2 := by
    simp only [chiSqConjDeriv_apply, max_eq_left hu_pos, max_eq_left hnu_pos]; ring
  have hgrad0 : innerGradExact unifBool lam beta (trigEll scale) (scaledHamming cScale)
      chiSqConjDeriv x ζ ηStar = 0 := by
    rw [innerGradExact_def, integral_unifBool_real, hnum_true, hnum_false, hderiv_sum]; norm_num
  have hval_star : dualInnerObj unifBool lam beta (trigEll scale) (scaledHamming cScale)
      chiSqConj ζ x ηStar = A ^ 2 / (4 * lam * beta) - lam * cScale / 2 := by
    rw [dualInnerObj_def, integral_unifBool_real, hnum_true, hnum_false]
    simp only [chiSqConj_apply, max_eq_left hu_pos, max_eq_left hnu_pos]; dsimp only [u, ηStar]
    have := hlam.ne'; have := hbeta.ne'; field_simp; ring
  have hmin : IsMinOn (dualInnerObj unifBool lam beta (trigEll scale) (scaledHamming cScale)
      chiSqConj ζ x) univ ηStar := fun η _ ↦ by
    change dualInnerObj unifBool lam beta (trigEll scale) (scaledHamming cScale) chiSqConj ζ x
        ηStar ≤ dualInnerObj unifBool lam beta (trigEll scale) (scaledHamming cScale) chiSqConj
          ζ x η
    rw [dualInnerObj_def, dualInnerObj_def, integral_unifBool_real, integral_unifBool_real,
      hnum_true, hnum_false]
    let y₁ := (trigEll scale x true - lam * scaledHamming cScale ζ true - η) / (lam * beta)
    let y₂ := (trigEll scale x false - lam * scaledHamming cScale ζ false - η) / (lam * beta)
    have hy₁ : y₁ - u = -(η - ηStar) / (lam * beta) := by dsimp only [y₁]; rw [← hnum_true]; ring
    have hy₂ : y₂ - (-u) = -(η - ηStar) / (lam * beta) := by
      dsimp only [y₂]; rw [← hnum_false]; ring
    have hb₁ := mul_le_mul_of_nonneg_left (chiSqConj_subgrad u y₁) hlb.le
    have hb₂ := mul_le_mul_of_nonneg_left (chiSqConj_subgrad (-u) y₂) hlb.le
    have hlin : lam * beta * (chiSqConjDeriv u * (y₁ - u) + chiSqConjDeriv (-u) * (y₂ - (-u))) =
        -2 * (η - ηStar) := by rw [hy₁, hy₂, ← add_mul, hderiv_sum]; have := hlb.ne'; field_simp
    linarith
  exact ⟨hgrad0, hmin, (dualPsi_eq_of_isMinOn hmin).trans hval_star⟩

/-- Parametric verification of the standing smoothness, integrability, inner-attainment, and
lower-boundedness assumptions when `scale + lam * cScale / 2 ≤ 2 * lam * beta`. -/
theorem trigModel_assumption1 {scale cScale lam beta G L : ℝ}
    (hs : 0 ≤ scale) (hc : 0 ≤ cScale) (hlam : 0 < lam) (hbeta : 0 < beta)
    (hG0 : 0 < G) (hG : scale ≤ G) (hL : scale ≤ L)
    (hregime : scale + lam * cScale / 2 ≤ 2 * lam * beta) :
    Assumption1 unifBool unifBool lam beta G L (1 / 2)
      (trigEll scale) (trigGradEll scale) (scaledHamming cScale) chiSqConj chiSqConjDeriv := by
  rw [assumption1_iff]
  refine ⟨hlam, hbeta, trigModel_hasLipschitzSmoothLoss hs hG0 hG hL,
    hasSmoothMonotoneConj_chiSqConj, fun _ _ _ ↦ Integrable.of_finite,
    fun _ _ _ ↦ Integrable.of_finite,
    fun x ↦ (stronglyMeasurable_bool (fun ξ ↦ trigGradEll scale x ξ)).aestronglyMeasurable,
    fun x ζ ↦ ⟨-(lam * cScale / 2), (trigModel_inner_eval hs hc hlam hbeta hregime x ζ).2.1⟩,
    fun _ ↦ Integrable.of_finite, ⟨-(lam * cScale / 2), ?_⟩⟩
  rintro _ ⟨x, rfl⟩
  rw [dualOuterObj_def, integral_unifBool_real,
    (trigModel_inner_eval hs hc hlam hbeta hregime x true).2.2,
    (trigModel_inner_eval hs hc hlam hbeta hregime x false).2.2]
  simp only [↓reduceIte, Bool.false_eq_true]; have hlb : 0 < 4 * lam * beta := by positivity
  linarith [div_nonneg (sq_nonneg (scale * Real.sin (x 0) + 1 * (lam * cScale / 2))) hlb.le,
    div_nonneg (sq_nonneg (scale * Real.sin (x 0) + (-1) * (lam * cScale / 2))) hlb.le]

private lemma memLp_two_unifBool (g : Bool → ℝ) : MemLp g 2 unifBool :=
  MemLp.of_bound (measurable_of_finite g).aestronglyMeasurable (max |g true| |g false|)
    (Eventually.of_forall fun b ↦ by cases b <;> simp)

private lemma variance_unifBool (g : Bool → ℝ) :
    variance g unifBool = ((g true - g false) / 2) ^ 2 := by
  rw [variance_eq_integral (measurable_of_finite g).aemeasurable, integral_unifBool_real,
    integral_unifBool_real]; ring

/-- Parametric verification of the bounded-variance assumption whenever `scale ≤ sigma` and
`cScale / 2 ≤ delta`. -/
theorem trigModel_assumption2 {scale cScale sigma delta : ℝ}
    (hs : 0 ≤ scale) (hc : 0 ≤ cScale) (hsig0 : 0 < sigma) (hdel0 : 0 < delta)
    (hsig : scale ≤ sigma) (hdel : cScale / 2 ≤ delta) :
    Assumption2 unifBool unifBool sigma delta (trigEll scale) (scaledHamming cScale) := by
  rw [assumption2_iff]
  have hcsq : (cScale / 2) ^ 2 ≤ delta ^ 2 := pow_le_pow_left₀ (by positivity) hdel 2
  refine ⟨hsig0, hdel0, fun x ↦ ⟨memLp_two_unifBool _, ?_⟩, fun ζ ↦ ⟨memLp_two_unifBool _, ?_⟩,
    fun ξ ↦ ⟨memLp_two_unifBool _, ?_⟩⟩
  · rw [variance_unifBool]; simp only [trigEll_apply, ite_true, Bool.false_eq_true, ite_false]
    have hprod : |scale * Real.sin (x 0)| ≤ sigma := by
      rw [abs_mul, abs_of_nonneg hs]
      exact (mul_le_of_le_one_right hs (Real.abs_sin_le_one (x 0))).trans hsig
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hprod 2; rw [sq_abs] at hsq
    linarith [show ((scale * Real.sin (x 0) - -scale * Real.sin (x 0)) / 2) ^ 2 =
      (scale * Real.sin (x 0)) ^ 2 by ring]
  · rw [variance_unifBool]; cases ζ <;> simp only [scaledHamming_apply, ite_true, ite_false,
      Bool.true_eq_false, Bool.false_eq_true] <;> linarith
  · rw [variance_unifBool]; cases ξ <;> simp only [scaledHamming_apply, ite_true, ite_false,
      Bool.true_eq_false, Bool.false_eq_true] <;> linarith

private lemma unitTrig_assumption1 : Assumption1 unifBool unifBool 1 1 1 1 (1 / 2)
    (trigEll 1) (trigGradEll 1) hammingCost chiSqConj chiSqConjDeriv := by
  rw [hammingCost_def]; exact trigModel_assumption1 zero_le_one zero_le_one zero_lt_one
    zero_lt_one zero_lt_one le_rfl le_rfl (by norm_num)

private lemma unitTrig_assumption2 :
    Assumption2 unifBool unifBool 1 1 (trigEll 1) hammingCost := by
  rw [hammingCost_def]
  exact trigModel_assumption2 zero_le_one zero_le_one zero_lt_one zero_lt_one le_rfl (by norm_num)

private lemma unitTrig_innerGrad_opt_zero (x : EuclideanSpace ℝ (Fin 2)) (ζ : Bool) :
    innerGradExact unifBool 1 1 (trigEll 1) hammingCost chiSqConjDeriv x ζ (-1 / 2) = 0 := by
  rw [hammingCost_def, show (-1 / 2 : ℝ) = -(1 * 1 / 2) by norm_num]
  exact (trigModel_inner_eval zero_le_one zero_le_one zero_lt_one zero_lt_one (by norm_num) x ζ).1

private lemma unitTrig_inner_err {ε : ℝ} (x : EuclideanSpace ℝ (Fin 2)) (ζ : Bool) :
    ∫ _ω, innerGradExact unifBool 1 1 (trigEll 1) hammingCost chiSqConjDeriv
      x ζ (-1 / 2) ^ 2 ∂Measure.dirac () ≤ (ε / 1) ^ 2 := by
  rw [unitTrig_innerGrad_opt_zero]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]; positivity

/-- Exact closed-form outer dual objective `(1/4) * sin(x 0)^2 - 7/16` on the unit model. -/
theorem unitTrig_dualOuterObj (x : EuclideanSpace ℝ (Fin 2)) :
    dualOuterObj unifBool unifBool 1 1 (trigEll 1) hammingCost chiSqConj x =
      (1 / 4 : ℝ) * Real.sin (x 0) ^ 2 - 7 / 16 := by
  have hev := fun b ↦ (trigModel_inner_eval zero_le_one zero_le_one zero_lt_one zero_lt_one
    (by norm_num) x b).2.2
  rw [hammingCost_def, dualOuterObj_def, integral_unifBool_real, hev true, hev false]
  simp only [↓reduceIte, Bool.false_eq_true]; ring

private lemma unitTrig_outerGradExact_opt (x : EuclideanSpace ℝ (Fin 2)) (ζ : Bool) :
    outerGradExact unifBool 1 1 (trigEll 1) (trigGradEll 1) hammingCost chiSqConjDeriv
      x ζ (-1 / 2) = (((1 / 2 : ℝ) * Real.sin (x 0) + (if ζ then (1 / 4 : ℝ) else -(1 / 4 : ℝ))) *
        Real.cos (x 0)) • EuclideanSpace.single 0 1 := by
  have hS := Real.abs_sin_le_one (x 0)
  have harg1 : (trigEll 1 x true - 1 * hammingCost ζ true - (-1 / 2)) / (1 * 1) + 2 =
      Real.sin (x 0) + (if ζ then 5 / 2 else 3 / 2) := by
    cases ζ <;> simp [trigEll_apply, hammingCost_apply] <;> ring
  have harg2 : (trigEll 1 x false - 1 * hammingCost ζ false - (-1 / 2)) / (1 * 1) + 2 =
      -Real.sin (x 0) + (if ζ then 3 / 2 else 5 / 2) := by
    cases ζ <;> simp [trigEll_apply, hammingCost_apply] <;> ring
  have hnn1 : 0 ≤ Real.sin (x 0) + (if ζ then 5 / 2 else 3 / 2) := by
    cases ζ <;> simp <;> linarith [(abs_le.1 hS).1]
  have hnn2 : 0 ≤ -Real.sin (x 0) + (if ζ then 3 / 2 else 5 / 2) := by
    cases ζ <;> simp <;> linarith [(abs_le.1 hS).2]
  rw [outerGradExact_def, integral_unifBool, outerGradSample_def, outerGradSample_def,
    chiSqConjDeriv_apply, chiSqConjDeriv_apply, harg1, harg2, max_eq_left hnn1, max_eq_left hnn2,
    trigGradEll_apply, trigGradEll_apply, smul_smul, smul_smul, smul_smul, smul_smul, ← add_smul]
  congr 1; cases ζ <;> simp <;> ring

/-- Exact closed-form outer dual gradient `((1/4) * sin(2 * x 0)) • e₀` on the unit model. -/
theorem unitTrig_gradOuter (x : EuclideanSpace ℝ (Fin 2)) :
    (∫ ζ, gradPsi unifBool 1 1 (trigEll 1) (trigGradEll 1) hammingCost
        chiSqConj chiSqConjDeriv ζ x ∂unifBool) =
      ((1 / 4 : ℝ) * Real.sin (2 * x 0)) • EuclideanSpace.single 0 1 := by
  have hmin : ∀ ζ, IsMinOn (dualInnerObj unifBool 1 1 (trigEll 1) hammingCost chiSqConj ζ x)
      univ (-1 / 2) := fun ζ ↦ by
    rw [hammingCost_def, show (-1 / 2 : ℝ) = -(1 * 1 / 2) by norm_num]
    exact (trigModel_inner_eval zero_le_one zero_le_one zero_lt_one zero_lt_one
      (by norm_num) x ζ).2.1
  rw [integral_unifBool, gradPsi_eq_outerGradExact_of_isMinOn unitTrig_assumption1 (hmin true),
    gradPsi_eq_outerGradExact_of_isMinOn unitTrig_assumption1 (hmin false),
    unitTrig_outerGradExact_opt x true, unitTrig_outerGradExact_opt x false,
    smul_smul, smul_smul, ← add_smul, Real.sin_two_mul]
  congr 1; simp only [↓reduceIte, Bool.false_eq_true]; ring

/-- Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` and `Bool`: the unit
nonconvex trigonometric DRO instance has nonconvex loss, satisfies both regularity assumptions,
has strong primal-dual minimax equivalence with optimal value `-7/16`, attains worst-case primal
distributions at every `x`, and achieves nested SGD convergence for every `ε > 0`. -/
theorem exists_nonconvex_intended_domain_witness :
    ¬ ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ trigEll 1 x true) ∧
    Assumption1 unifBool unifBool 1 1 1 1 (1 / 2)
      (trigEll 1) (trigGradEll 1) hammingCost chiSqConj chiSqConjDeriv ∧
    Assumption2 unifBool unifBool 1 1 (trigEll 1) hammingCost ∧
    (⨅ x, sinkhornPrimalValue unifBool unifBool 1 1 (trigEll 1) hammingCost chiSqGen x) =
      ((⨅ x, dualOuterObj unifBool unifBool 1 1 (trigEll 1) hammingCost chiSqConj x : ℝ) :
        EReal) ∧
    (⨅ x, sinkhornPrimalValue unifBool unifBool 1 1 (trigEll 1) hammingCost chiSqGen x) =
      ((-7 / 16 : ℝ) : EReal) ∧
    (∀ x, ∃ Q : Measure Bool, IsProbabilityMeasure Q ∧ Q ≪ unifBool ∧
      sinkhornPrimalObj unifBool unifBool 1 1 (trigEll 1) hammingCost chiSqGen x Q =
        (dualOuterObj unifBool unifBool 1 1 (trigEll 1) hammingCost chiSqConj x : EReal)) ∧
    (∀ (ε : ℝ), 0 < ε → ∀ (x₀ : EuclideanSpace ℝ (Fin 2)),
      let K : ℝ := 3 / 2; let R1 : ℝ := outerNoiseConst 1 (1 / 2) 1 1 1 1
      let γ : ℝ := min (24 * K)⁻¹ (ε ^ 2 / (2 * K * R1))
      let T : ℕ := max 1 (Nat.ceil (max (96 * (1 / 4) * K / ε ^ 2)
        (8 * (1 / 4) * K * R1 / ε ^ 4)))
      let etaHat : EuclideanSpace ℝ (Fin 2) → Bool → Unit → ℝ := fun _ _ _ ↦ -1 / 2
      let X := nestedSgdIterate 1 1 (trigEll 1) (trigGradEll 1) hammingCost chiSqConjDeriv
        etaHat x₀ γ
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ws, ‖∫ ζ, gradPsi unifBool 1 1 (trigEll 1) (trigGradEll 1) hammingCost
          chiSqConj chiSqConjDeriv ζ (X ws t) ∂unifBool‖ ^ 2
            ∂nestedSgdTrajMeasure unifBool unifBool (Measure.dirac ()) 1 ≤ 7 * ε ^ 2) := by
  have hA1 := unitTrig_assumption1; have hA2 := unitTrig_assumption2
  have hc_memLp : MemLp (Function.uncurry hammingCost) 2 (unifBool.prod unifBool) :=
    MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 1
      (Eventually.of_forall fun ⟨b₁, b₂⟩ ↦ by
        cases b₁ <;> cases b₂ <;> simp [Function.uncurry, hammingCost_apply])
  have hnoncvx : ¬ ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ trigEll 1 x true) := by
    intro hcvx; let y : EuclideanSpace ℝ (Fin 2) := Real.pi • EuclideanSpace.single 0 1
    have hineq := hcvx.2 (mem_univ 0) (mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid : (((1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) + (1 / 2 : ℝ) • y) 0) =
        Real.pi / 2 := by simp [y, div_eq_inv_mul]
    have hy0 : y 0 = Real.pi := by simp [y]
    simp only [trigEll_apply, ite_true, one_mul, hmid, euclidean_zero_apply, hy0,
      Real.sin_pi_div_two, Real.sin_zero, Real.sin_pi, smul_eq_mul, mul_zero, add_zero] at hineq
    norm_num at hineq
  have hbdd := (assumption1_iff.1 hA1).2.2.2.2.2.2.2.2.2
  have hduality : (⨅ x, sinkhornPrimalValue unifBool unifBool 1 1 (trigEll 1) hammingCost
        chiSqGen x) =
      ((⨅ x, dualOuterObj unifBool unifBool 1 1 (trigEll 1) hammingCost chiSqConj x : ℝ) :
        EReal) :=
    iInf_sinkhornPrimalValue_eq_coe_iInf_dualOuterObj zero_lt_one zero_lt_one convexOn_chiSqGen
      chiSqGen_one tendsto_chiSqGen_zero fenchelConjNonneg_chiSqGen
      (fun _ ↦ measurable_of_finite _) (measurable_of_finite _) (fun _ ↦ Integrable.of_finite)
      Integrable.of_finite (fun _ _ _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite) hbdd
  have hiInf_val : (⨅ x, dualOuterObj unifBool unifBool 1 1 (trigEll 1) hammingCost chiSqConj x) =
      -7 / 16 := le_antisymm
    ((ciInf_le hbdd (0 : EuclideanSpace ℝ (Fin 2))).trans_eq (by
      rw [unitTrig_dualOuterObj]; norm_num))
    (le_ciInf fun x ↦ by rw [unitTrig_dualOuterObj]; nlinarith [sq_nonneg (Real.sin (x 0))])
  refine ⟨hnoncvx, hA1, hA2, hduality, hduality.trans (by rw [hiInf_val]), fun x ↦ ?_, ?_⟩
  · have hatt := sinkhorn_primal_attained_of_memLp_two (P := unifBool) (ν := unifBool)
      zero_lt_one zero_lt_one convexOn_chiSqGen chiSqGen_one tendsto_chiSqGen_zero
      fenchelConjNonneg_chiSqGen hasSmoothMonotoneConj_chiSqConj
      (measurable_of_finite (trigEll 1 x)) (measurable_of_finite _)
      (fun _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
      ((assumption1_iff.1 hA1).2.2.2.2.2.2.2.1 x) Integrable.of_finite
      (memLp_two_unifBool _) hc_memLp (memLp_two_unifBool _)
    exact ⟨_, hatt.1, hatt.2.1, hatt.2.2.2.2.1⟩
  · intro ε hε x₀ K R1 γ T etaHat X
    have hK_eq : (1 : ℝ) ^ 2 * (1 * 1)⁻¹ * (1 / 2) + 1 = K := by norm_num [K]
    have hΔ : ∀ y, dualOuterObj unifBool unifBool 1 1 (trigEll 1) hammingCost chiSqConj x₀ -
        dualOuterObj unifBool unifBool 1 1 (trigEll 1) hammingCost chiSqConj y ≤ 1 / 4 := by
      intro y; rw [unitTrig_dualOuterObj, unitTrig_dualOuterObj]
      have hsin1 : Real.sin (x₀ 0) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one (x₀ 0)) 2
      nlinarith [sq_nonneg (Real.sin (y 0))]
    have hceil_le : max (96 * (1 / 4) * K / ε ^ 2) (8 * (1 / 4) * K * R1 / ε ^ 4) ≤ (T : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    let : MeasurableSpace (EuclideanSpace ℝ (Fin 2)) := borel (EuclideanSpace ℝ (Fin 2))
    have : BorelSpace (EuclideanSpace ℝ (Fin 2)) := ⟨rfl⟩
    have hconv := nestedSgd_convergence hA1 hA2 (fun _ ↦ measurable_of_finite _)
      (fun _ ↦ stronglyMeasurable_bool _) (measurable_of_finite _) (etaHat := etaHat)
      measurable_const (fun _ _ ↦ Integrable.of_finite) (Δ := 1 / 4) hε
      (fun x ζ ↦ unitTrig_inner_err x ζ) x₀ hΔ (T := T) (le_max_left 1 _)
      (by rw [hK_eq]; exact (le_max_left _ _).trans hceil_le)
      (by rw [hK_eq]; exact (le_max_right _ _).trans hceil_le)
    simpa only [hK_eq, K, R1, γ, X] using hconv

/-- End-to-end nonconvex witness on `EuclideanSpace ℝ (Fin 2)` and `Bool` instantiating
`nestedSgd_end_to_end` and `jointNestedSgd_end_to_end` with explicit inner SGD `alg1Estimator`
initialized at `η₀ = 0` (`deltaHat = 1/16`, distinct from `η* = -1/2`) and `Δ = 1/4`. -/
theorem exists_nonconvex_end_to_end_witness (ε : ℝ) (hε : 0 < ε)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    let K' : ℝ := (1 / 2 : ℝ) * ((1 : ℝ) * 1)⁻¹
    let K : ℝ := (1 : ℝ) ^ 2 * ((1 : ℝ) * 1)⁻¹ * (1 / 2) + 1
    let R2 : ℝ := 2 * (1 / 2 : ℝ) ^ 2 * ((1 : ℝ) * 1) ^ (-2 : ℤ) *
      ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2)
    let R1 : ℝ := outerNoiseConst 1 (1 / 2) 1 1 1 1
    let D1 : ℕ := max 1 (Nat.ceil (max (4 * (1 / 16 : ℝ) * K' * (1 : ℝ) ^ 2 / ε ^ 2)
      (8 * (1 / 16 : ℝ) * K' * R2 * (1 : ℝ) ^ 4 / ε ^ 4)))
    let T1 : ℕ := max 1 (Nat.ceil (max (96 * (1 / 4 : ℝ) * K / ε ^ 2)
      (8 * (1 / 4 : ℝ) * K * R1 / ε ^ 4)))
    let α1 : ℝ := min K'⁻¹ ((ε / 1) ^ 2 / (2 * R2 * K'))
    let γ1 : ℝ := min (24 * K)⁻¹ (ε ^ 2 / (2 * K * R1))
    let eta1 := alg1Estimator 1 1 (trigEll 1) hammingCost chiSqConjDeriv (fun _ _ ↦ 0) α1 (B' := 1)
    let X1 := nestedSgdIterate 1 1 (trigEll 1) (trigGradEll 1) hammingCost chiSqConjDeriv
      eta1 x₀ γ1
    let B : ℕ := Nat.ceil ((ε ^ 2)⁻¹)
    let B' : ℕ := Nat.ceil ((1 : ℝ) ^ (-2 : ℤ) * (ε / 1) ^ (-2 : ℤ))
    let Dj : ℕ := max 1 (Nat.ceil (max (4 * (1 / 16 : ℝ) * K' * (1 : ℝ) ^ 2 / ε ^ 2)
      (8 * (1 / 16 : ℝ) * K' * R2 * (1 : ℝ) ^ 4 / ε ^ 2)))
    let Tj : ℕ := max 1 (Nat.ceil (max (8 * (1 / 4 : ℝ) * K * R1 / ε ^ 2)
      (16 * (1 / 4 : ℝ) * K / ε ^ 2)))
    let αj : ℝ := min K'⁻¹ (2 * K' * R2 * (1 : ℝ) ^ 2)⁻¹
    let γj : ℝ := min (2 * K * R1)⁻¹ (4 * K)⁻¹
    let etaj := alg1Estimator 1 1 (trigEll 1) hammingCost chiSqConjDeriv (fun _ _ ↦ 0) αj (B' := B')
    let Xj := jointNestedSgdIterate 1 1 (trigEll 1) (trigGradEll 1) hammingCost chiSqConjDeriv
      etaj x₀ γj
    ((T1 : ℝ)⁻¹ * ∑ t ∈ Finset.range T1,
      ∫ ws, ‖∫ ζ, gradPsi unifBool 1 1 (trigEll 1) (trigGradEll 1) hammingCost
        chiSqConj chiSqConjDeriv ζ (X1 ws t) ∂unifBool‖ ^ 2
        ∂nestedSgdTrajMeasure unifBool unifBool (alg1OutputMeasure unifBool D1 1) 1 ≤
          7 * ε ^ 2) ∧
    ((Tj : ℝ)⁻¹ * ∑ t ∈ Finset.range Tj,
      ∫ ws, ‖∫ ζ, gradPsi unifBool 1 1 (trigEll 1) (trigGradEll 1) hammingCost
        chiSqConj chiSqConjDeriv ζ (Xj ws t) ∂unifBool‖ ^ 2
        ∂jointNestedSgdTrajMeasure unifBool unifBool (alg1OutputMeasure unifBool Dj B') B ≤
          7 * ε ^ 2 + 5 * ε ^ 4) := by
  intro K' K R2 R1 D1 T1 α1 γ1 eta1 X1 B B' Dj Tj αj γj etaj Xj
  have hA1 := unitTrig_assumption1; have hA2 := unitTrig_assumption2
  have hΔ_in : ∀ x ζ, dualInnerObj unifBool 1 1 (trigEll 1) hammingCost chiSqConj ζ x 0 -
      dualPsi unifBool 1 1 (trigEll 1) hammingCost chiSqConj ζ x ≤ 1 / 16 := fun x ζ ↦ by
    have hpsi := (trigModel_inner_eval zero_le_one zero_le_one zero_lt_one zero_lt_one
      (by norm_num) x ζ).2.2
    have hS := Real.abs_sin_le_one (x 0)
    have h1 : 0 ≤ Real.sin (x 0) + 2 := by linarith [(abs_le.1 hS).1]
    have h2 : 0 ≤ -Real.sin (x 0) + 2 := by linarith [(abs_le.1 hS).2]
    have h3 : 0 ≤ Real.sin (x 0) + 1 := by linarith [(abs_le.1 hS).1]
    have h4 : 0 ≤ -Real.sin (x 0) + 1 := by linarith [(abs_le.1 hS).2]
    rw [hammingCost_def] at *; rw [hpsi, dualInnerObj_def, integral_unifBool_real]
    cases ζ <;> simp only [trigEll_apply, scaledHamming_apply, ite_true, ite_false,
      Bool.true_eq_false, Bool.false_eq_true, chiSqConj_apply, one_mul, neg_mul, sub_zero, div_one]
    · rw [show Real.sin (x 0) - 1 + 2 = Real.sin (x 0) + 1 by ring,
        max_eq_left h3, max_eq_left h2]; ring_nf; linarith
    · rw [show -Real.sin (x 0) - 1 + 2 = -Real.sin (x 0) + 1 by ring,
        max_eq_left h1, max_eq_left h4]; ring_nf; linarith
  have hΔ_out : ∀ y, dualOuterObj unifBool unifBool 1 1 (trigEll 1) hammingCost chiSqConj x₀ -
      dualOuterObj unifBool unifBool 1 1 (trigEll 1) hammingCost chiSqConj y ≤ 1 / 4 := fun y ↦ by
    rw [unitTrig_dualOuterObj, unitTrig_dualOuterObj]
    have hsin1 : Real.sin (x₀ 0) ^ 2 ≤ 1 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one (x₀ 0)) 2
    nlinarith [sq_nonneg (Real.sin (y 0))]
  have hD1_ge : max (4 * (1 / 16 : ℝ) * K' * (1 : ℝ) ^ 2 / ε ^ 2)
      (8 * (1 / 16 : ℝ) * K' * R2 * (1 : ℝ) ^ 4 / ε ^ 4) ≤ (D1 : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right 1 _))
  have hT1_ge : max (96 * (1 / 4 : ℝ) * K / ε ^ 2)
      (8 * (1 / 4 : ℝ) * K * R1 / ε ^ 4) ≤ (T1 : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right 1 _))
  have hDj_ge : max (4 * (1 / 16 : ℝ) * K' * (1 : ℝ) ^ 2 / ε ^ 2)
      (8 * (1 / 16 : ℝ) * K' * R2 * (1 : ℝ) ^ 4 / ε ^ 2) ≤ (Dj : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right 1 _))
  have hTj_ge : max (8 * (1 / 4 : ℝ) * K * R1 / ε ^ 2)
      (16 * (1 / 4 : ℝ) * K / ε ^ 2) ≤ (Tj : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right 1 _))
  refine ⟨nestedSgd_end_to_end hA1 hA2 (fun _ ↦ measurable_of_finite _)
      (fun _ ↦ stronglyMeasurable_bool _) (measurable_of_finite _) 0 hε hΔ_in x₀ hΔ_out
      (le_max_left 1 _) ((le_max_left _ _).trans hD1_ge) ((le_max_right _ _).trans hD1_ge)
      (le_max_left 1 _) ((le_max_left _ _).trans hT1_ge) ((le_max_right _ _).trans hT1_ge),
    jointNestedSgd_end_to_end hA1 hA2 (fun _ ↦ measurable_of_finite _)
      (fun _ ↦ stronglyMeasurable_bool _) (measurable_of_finite _) 0 hε hΔ_in x₀ hΔ_out
      (Nat.le_ceil _) (Nat.le_ceil _) (le_max_left 1 _)
      ((le_max_left _ _).trans hDj_ge) ((le_max_right _ _).trans hDj_ge) (le_max_left 1 _)
      ((le_max_left _ _).trans hTj_ge) ((le_max_right _ _).trans hTj_ge)⟩

end TrigModel

section Counterexamples

/-- Counterexample to omitting the factor `λ` multiplying `c(ζ, ξ)` in the inner and outer
stochastic gradient formulas: on the trigonometric model with `λ = 2` (satisfying both standing
smoothness and bounded-variance assumptions), at `(x, ζ, η) = (0, true, 0)` the unscaled inner
and outer gradient expectations equal `1/8` and `(1/8) • e₀`, strictly differing from
`innerGradExact = 1/4` and `outerGradExact = (1/4) • e₀`. -/
theorem counterexample_innerGrad_missing_lambda :
    Assumption1 unifBool unifBool 2 1 1 1 (1 / 2)
      (trigEll 1) (trigGradEll 1) hammingCost chiSqConj chiSqConjDeriv ∧
    Assumption2 unifBool unifBool 1 1 (trigEll 1) hammingCost ∧
    1 - (∫ ξ, chiSqConjDeriv ((trigEll 1 0 ξ - hammingCost true ξ - 0) / (2 * 1)) ∂unifBool) =
      1 / 8 ∧
    innerGradExact unifBool 2 1 (trigEll 1) hammingCost chiSqConjDeriv 0 true 0 = 1 / 4 ∧
    1 - (∫ ξ, chiSqConjDeriv ((trigEll 1 0 ξ - hammingCost true ξ - 0) / (2 * 1)) ∂unifBool) ≠
      innerGradExact unifBool 2 1 (trigEll 1) hammingCost chiSqConjDeriv 0 true 0 ∧
    (∫ ξ, chiSqConjDeriv ((trigEll 1 0 ξ - hammingCost true ξ - 0) / (2 * 1)) •
        trigGradEll 1 0 ξ ∂unifBool) = (1 / 8 : ℝ) • EuclideanSpace.single 0 1 ∧
    outerGradExact unifBool 2 1 (trigEll 1) (trigGradEll 1) hammingCost chiSqConjDeriv 0 true 0 =
      (1 / 4 : ℝ) • EuclideanSpace.single 0 1 ∧
    (∫ ξ, chiSqConjDeriv ((trigEll 1 0 ξ - hammingCost true ξ - 0) / (2 * 1)) •
        trigGradEll 1 0 ξ ∂unifBool) ≠
      outerGradExact unifBool 2 1 (trigEll 1) (trigGradEll 1) hammingCost
        chiSqConjDeriv 0 true 0 := by
  have hA1 : Assumption1 unifBool unifBool 2 1 1 1 (1 / 2)
      (trigEll 1) (trigGradEll 1) hammingCost chiSqConj chiSqConjDeriv := by
    rw [hammingCost_def]; exact trigModel_assumption1 zero_le_one zero_le_one zero_lt_two
      zero_lt_one zero_lt_one le_rfl le_rfl (by norm_num)
  have hunscaled_in : 1 - (∫ ξ, chiSqConjDeriv
      ((trigEll 1 0 ξ - hammingCost true ξ - 0) / (2 * 1)) ∂unifBool) = 1 / 8 := by
    rw [integral_unifBool_real]; simp only [trigEll_apply, euclidean_zero_apply, Real.sin_zero,
      mul_zero, hammingCost_apply, ite_true, Bool.true_eq_false, ite_false, chiSqConjDeriv_apply]
    norm_num
  have hexact_in :
      innerGradExact unifBool 2 1 (trigEll 1) hammingCost chiSqConjDeriv 0 true 0 = 1 / 4 := by
    rw [innerGradExact_def, integral_unifBool_real]
    simp only [trigEll_apply, euclidean_zero_apply, Real.sin_zero, mul_zero, hammingCost_apply,
      ite_true, Bool.true_eq_false, ite_false, chiSqConjDeriv_apply]; norm_num
  have hunscaled_out : (∫ ξ, chiSqConjDeriv ((trigEll 1 0 ξ - hammingCost true ξ - 0) / (2 * 1)) •
      trigGradEll 1 0 ξ ∂unifBool) = (1 / 8 : ℝ) • EuclideanSpace.single 0 1 := by
    rw [integral_unifBool]; simp only [trigEll_apply, trigGradEll_apply, euclidean_zero_apply,
      Real.sin_zero, Real.cos_zero, mul_zero, mul_one, hammingCost_apply, ite_true,
      Bool.true_eq_false, ite_false, chiSqConjDeriv_apply, smul_smul, ← add_smul]
    congr 1; norm_num
  have hexact_out : outerGradExact unifBool 2 1 (trigEll 1) (trigGradEll 1) hammingCost
      chiSqConjDeriv 0 true 0 = (1 / 4 : ℝ) • EuclideanSpace.single 0 1 := by
    rw [outerGradExact_def, integral_unifBool]; simp only [outerGradSample_def, trigEll_apply,
      trigGradEll_apply, euclidean_zero_apply, Real.sin_zero, Real.cos_zero, mul_zero, mul_one,
      hammingCost_apply, ite_true, Bool.true_eq_false, ite_false, chiSqConjDeriv_apply, smul_smul,
      ← add_smul]; congr 1; norm_num
  refine ⟨hA1, unitTrig_assumption2, hunscaled_in, hexact_in, by linarith,
    hunscaled_out, hexact_out, fun heq ↦ ?_⟩
  rw [hunscaled_out, hexact_out] at heq; have h0 := congrArg (‖·‖) heq
  simp only [norm_smul, norm_single_zero, mul_one, Real.norm_eq_abs] at h0; norm_num at h0

/-- Counterexample to the inner SGD iteration bound when `epsTilde^2 > R_2`: with `scale = 1/10`,
`cScale = 1/10`, `λ = β = G = L = 1`, `M = 1/2`, `σ = δ = 1/10`, `η₀ = -41/20` (`deltaHat = 1`),
`epsTilde = 1/2`, and `D = 2`, `8 * deltaHat * K' * R2 / epsTilde^4 = 16/25 ≤ D` and `α = 2`, yet
the average expected squared inner gradient is `1601/3200 > epsTilde^2 = 1/4`. -/
theorem counterexample_innerSgd_large_epsTilde :
    let ell := trigEll (1 / 10); let gradEll := trigGradEll (1 / 10)
    let c := scaledHamming (1 / 10); let K' : ℝ := (1 / 2) * (1 * 1)⁻¹
    let R2 : ℝ := 2 * (1 / 2 : ℝ) ^ 2 * (1 * 1 : ℝ) ^ (-2 : ℤ) *
      ((1 / 10 : ℝ) ^ 2 + 1 ^ 2 * (1 / 10 : ℝ) ^ 2)
    let η₀ : ℝ := -41 / 20; let deltaHat : ℝ := 1; let epsTilde : ℝ := 1 / 2; let D : ℕ := 2
    Assumption1 unifBool unifBool 1 1 1 1 (1 / 2) ell gradEll c chiSqConj chiSqConjDeriv ∧
    Assumption2 unifBool unifBool (1 / 10) (1 / 10) ell c ∧
    (∀ ζ' : Bool, dualInnerObj unifBool 1 1 ell c chiSqConj ζ' 0 η₀ -
      dualPsi unifBool 1 1 ell c chiSqConj ζ' 0 = deltaHat) ∧
    8 * deltaHat * K' * R2 / epsTilde ^ 4 = 16 / 25 ∧
    8 * deltaHat * K' * R2 / epsTilde ^ 4 ≤ (D : ℝ) ∧
    min K'⁻¹ (epsTilde ^ 2 / (R2 * K')) = 2 ∧ min K'⁻¹ (epsTilde ^ 2 / (2 * R2 * K')) = 2 ∧
    (D : ℝ)⁻¹ * ∑ d ∈ Finset.range D,
      ∫ ξs, innerGradExact unifBool 1 1 ell c chiSqConjDeriv 0 true
        (innerSgdIterate 1 1 ell c chiSqConjDeriv 0 true η₀ 2 ξs d) ^ 2
        ∂innerTrajMeasure unifBool 1 = 1601 / 3200 ∧
    epsTilde ^ 2 < (D : ℝ)⁻¹ * ∑ d ∈ Finset.range D,
      ∫ ξs, innerGradExact unifBool 1 1 ell c chiSqConjDeriv 0 true
        (innerSgdIterate 1 1 ell c chiSqConjDeriv 0 true η₀ 2 ξs d) ^ 2
        ∂innerTrajMeasure unifBool 1 := by
  intro ell gradEll c K' R2 η₀ deltaHat epsTilde D
  have hA1 : Assumption1 unifBool unifBool 1 1 1 1 (1 / 2) ell gradEll c
      chiSqConj chiSqConjDeriv := trigModel_assumption1 (by norm_num) (by norm_num) zero_lt_one
    zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hA2 : Assumption2 unifBool unifBool (1 / 10) (1 / 10) ell c := trigModel_assumption2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
  have hgap : ∀ ζ' : Bool, dualInnerObj unifBool 1 1 ell c chiSqConj ζ' 0 η₀ -
      dualPsi unifBool 1 1 ell c chiSqConj ζ' 0 = deltaHat := fun ζ' ↦ by
    have hpsi := (trigModel_inner_eval (scale := 1 / 10) (cScale := 1 / 10) (lam := 1) (beta := 1)
      (by norm_num) (by norm_num) zero_lt_one zero_lt_one (by norm_num) 0 ζ').2.2
    dsimp only [ell, c, η₀, deltaHat] at hpsi ⊢
    rw [hpsi, dualInnerObj_def, integral_unifBool_real]
    cases ζ' <;> simp [trigEll_apply, scaledHamming_apply, chiSqConj_apply] <;> norm_num
  have hbound_eq : 8 * deltaHat * K' * R2 / epsTilde ^ 4 = 16 / 25 := by
    norm_num [deltaHat, K', R2, epsTilde]
  have hd0 : ∀ ξs : ℕ → Fin 1 → Bool, innerGradExact unifBool 1 1 ell c chiSqConjDeriv 0 true
      (innerSgdIterate 1 1 ell c chiSqConjDeriv 0 true η₀ 2 ξs 0) ^ 2 = 1 := fun ξs ↦ by
    rw [innerSgdIterate_zero, innerGradExact_def, integral_unifBool_real]
    simp [ell, c, η₀, trigEll_apply, scaledHamming_apply, chiSqConjDeriv_apply]; norm_num
  have hd1 : ∀ ξs : ℕ → Fin 1 → Bool, innerGradExact unifBool 1 1 ell c chiSqConjDeriv 0 true
      (innerSgdIterate 1 1 ell c chiSqConjDeriv 0 true η₀ 2 ξs 1) ^ 2 = 1 / 1600 := fun ξs ↦ by
    rw [innerSgdIterate_succ, innerSgdIterate_zero, innerMiniBatchGrad_def, Fin.sum_univ_one]
    cases ξs 0 0 <;> rw [innerGradExact_def, integral_unifBool_real] <;>
      simp [ell, c, η₀, trigEll_apply, scaledHamming_apply, chiSqConjDeriv_apply] <;> norm_num
  have htraj : (D : ℝ)⁻¹ * ∑ d ∈ Finset.range D,
      ∫ ξs, innerGradExact unifBool 1 1 ell c chiSqConjDeriv 0 true
        (innerSgdIterate 1 1 ell c chiSqConjDeriv 0 true η₀ 2 ξs d) ^ 2
        ∂innerTrajMeasure unifBool 1 = 1601 / 3200 := by
    dsimp only [D]; rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp_rw [hd0, hd1, integral_const, probReal_univ, smul_eq_mul]; norm_num
  exact ⟨hA1, hA2, hgap, hbound_eq, by rw [hbound_eq]; norm_num [D],
    by norm_num [K', R2, epsTilde], by norm_num [K', R2, epsTilde], htraj,
    by rw [htraj]; norm_num [epsTilde]⟩

private lemma norm_integral_sq_le_integral_norm_sq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure α}
    [IsProbabilityMeasure μ] {h : α → E} (hint : Integrable h μ)
    (hsq : Integrable (fun a ↦ ‖h a‖ ^ 2) μ) : ‖∫ a, h a ∂μ‖ ^ 2 ≤ ∫ a, ‖h a‖ ^ 2 ∂μ := by
  let m : E := ∫ a, h a ∂μ
  have hin : Integrable (fun a ↦ 2 * ⟪h a, m⟫) μ :=
    (((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).flip m).integrable_comp hint).const_mul 2
  have hsub : Integrable (fun a ↦ ‖h a‖ ^ 2 - 2 * ⟪h a, m⟫) μ := hsq.sub hin
  have hnn : 0 ≤ ∫ a, ‖h a - m‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∫ a, ‖h a - m‖ ^ 2 ∂μ = (∫ a, ‖h a‖ ^ 2 ∂μ) - ‖m‖ ^ 2 := by
    rw [show (fun a ↦ ‖h a - m‖ ^ 2) = fun a ↦ (‖h a‖ ^ 2 - 2 * ⟪h a, m⟫) + ‖m‖ ^ 2 by
        ext a; exact norm_sub_sq_real (h a) m,
      integral_add hsub (integrable_const _), integral_sub hsq hin, integral_const_mul,
      show (fun a ↦ ⟪h a, m⟫) = fun a ↦ ⟪m, h a⟫ by ext a; exact real_inner_comm _ _,
      integral_inner hint, integral_const, probReal_univ, one_smul]
    dsimp only [m]; rw [real_inner_self_eq_norm_sq]; ring
  linarith

/-- Counterexample to dividing all of `R_1 + 10 ε^2` by `B` under single-`ζ` outer sampling: on
the unit model (`R_1 = 20`) with `etaHat = -1/2` (`ε = 1/10`), `x = 0`, and `B = 400`, the claimed
bound is `201/4000`, whereas the second moment of `outerMiniBatchGrad` is `≥ 1/16 > 201/4000`. -/
theorem counterexample_outerMiniBatchGrad_second_moment :
    let R1 : ℝ := outerNoiseConst 1 (1 / 2) 1 1 1 1
    let μ_eta : Measure Unit := Measure.dirac (); let ε : ℝ := 1 / 10; let B : ℕ := 400
    Assumption1 unifBool unifBool 1 1 1 1 (1 / 2)
      (trigEll 1) (trigGradEll 1) hammingCost chiSqConj chiSqConjDeriv ∧
    Assumption2 unifBool unifBool 1 1 (trigEll 1) hammingCost ∧
    (∀ x ζ, ∫ _ω, innerGradExact unifBool 1 1 (trigEll 1) hammingCost chiSqConjDeriv
        x ζ (-1 / 2) ^ 2 ∂μ_eta ≤ (ε / 1) ^ 2) ∧
    (R1 + 10 * ε ^ 2) / (B : ℝ) +
      ‖∫ p : Bool × Unit, outerGradExact unifBool 1 1 (trigEll 1) (trigGradEll 1) hammingCost
        chiSqConjDeriv 0 p.1 (-1 / 2) ∂(unifBool.prod μ_eta)‖ ^ 2 = 201 / 4000 ∧
    (1 / 16 : ℝ) ≤ ∫ w, ‖outerMiniBatchGrad 1 1 (trigEll 1) (trigGradEll 1) hammingCost
        chiSqConjDeriv 0 w.1.1 (-1 / 2) w.2‖ ^ 2
        ∂nestedSgdStepMeasure unifBool unifBool μ_eta B ∧
    (R1 + 10 * ε ^ 2) / (B : ℝ) +
      ‖∫ p : Bool × Unit, outerGradExact unifBool 1 1 (trigEll 1) (trigGradEll 1) hammingCost
        chiSqConjDeriv 0 p.1 (-1 / 2) ∂(unifBool.prod μ_eta)‖ ^ 2 <
      ∫ w, ‖outerMiniBatchGrad 1 1 (trigEll 1) (trigGradEll 1) hammingCost
        chiSqConjDeriv 0 w.1.1 (-1 / 2) w.2‖ ^ 2
        ∂nestedSgdStepMeasure unifBool unifBool μ_eta B := by
  intro R1 μ_eta ε B
  have hmean0 : (∫ p : Bool × Unit, outerGradExact unifBool 1 1 (trigEll 1) (trigGradEll 1)
      hammingCost chiSqConjDeriv 0 p.1 (-1 / 2) ∂(unifBool.prod μ_eta)) = 0 := by
    rw [integral_prod _ Integrable.of_finite]; simp_rw [μ_eta, integral_dirac]
    rw [integral_unifBool, unitTrig_outerGradExact_opt 0 true,
      unitTrig_outerGradExact_opt 0 false, smul_smul, smul_smul, ← add_smul]; simp
  have hrhs : (R1 + 10 * ε ^ 2) / (B : ℝ) +
      ‖∫ p : Bool × Unit, outerGradExact unifBool 1 1 (trigEll 1) (trigGradEll 1) hammingCost
        chiSqConjDeriv 0 p.1 (-1 / 2) ∂(unifBool.prod μ_eta)‖ ^ 2 = 201 / 4000 := by
    dsimp only [R1]; rw [hmean0, norm_zero, outerNoiseConst_def]; norm_num [ε, B]
  have hcond_lb : ∀ ζ : Bool, (1 / 16 : ℝ) ≤
      ∫ ξs, ‖outerMiniBatchGrad 1 1 (trigEll 1) (trigGradEll 1) hammingCost chiSqConjDeriv
        0 ζ (-1 / 2) ξs‖ ^ 2 ∂innerBatchMeasure unifBool B := fun ζ ↦ by
    let g : (Fin B → Bool) → EuclideanSpace ℝ (Fin 2) :=
      outerMiniBatchGrad 1 1 (trigEll 1) (trigGradEll 1) hammingCost chiSqConjDeriv 0 ζ (-1 / 2)
    let h_fn : Bool → EuclideanSpace ℝ (Fin 2) := fun ξ ↦
      outerGradSample 1 1 (trigEll 1) (trigGradEll 1) hammingCost chiSqConjDeriv 0 ζ ξ (-1 / 2)
    have hg_mean : ∫ ξs, g ξs ∂innerBatchMeasure unifBool B =
        outerGradExact unifBool 1 1 (trigEll 1) (trigGradEll 1) hammingCost
          chiSqConjDeriv 0 ζ (-1 / 2) := by
      dsimp only [g]; simp_rw [outerMiniBatchGrad_def]
      rw [innerBatchMeasure_def, integral_smul,
        integral_finsetSum Finset.univ fun i _ ↦ Integrable.of_finite]
      have heval : ∀ i : Fin B,
          (∫ ξs : Fin B → Bool, h_fn (ξs i) ∂Measure.pi (fun _ ↦ unifBool)) =
            outerGradExact unifBool 1 1 (trigEll 1) (trigGradEll 1) hammingCost
              chiSqConjDeriv 0 ζ (-1 / 2) := fun i ↦ by
        rw [integral_comp_eval (μ := fun _ : Fin B ↦ unifBool) (f := h_fn)
          (stronglyMeasurable_bool h_fn).aestronglyMeasurable, outerGradExact_def]
      simp only [h_fn] at heval; simp only [heval, Finset.sum_const, Finset.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num [B]
    have hnorm_mean : ‖∫ ξs, g ξs ∂innerBatchMeasure unifBool B‖ ^ 2 = 1 / 16 := by
      rw [hg_mean, unitTrig_outerGradExact_opt 0 ζ, norm_smul, norm_single_zero, mul_one,
        Real.norm_eq_abs, sq_abs]; cases ζ <;> simp <;> norm_num
    exact hnorm_mean ▸ norm_integral_sq_le_integral_norm_sq Integrable.of_finite
      Integrable.of_finite
  have hlhs : (1 / 16 : ℝ) ≤ ∫ w, ‖outerMiniBatchGrad 1 1 (trigEll 1) (trigGradEll 1) hammingCost
      chiSqConjDeriv 0 w.1.1 (-1 / 2) w.2‖ ^ 2
      ∂nestedSgdStepMeasure unifBool unifBool μ_eta B := by
    rw [nestedSgdStepMeasure_def, integral_prod _ Integrable.of_finite,
      integral_prod _ Integrable.of_finite]; simp_rw [μ_eta, integral_dirac]
    rw [integral_unifBool_real]; linarith [hcond_lb true, hcond_lb false]
  exact ⟨unitTrig_assumption1, unitTrig_assumption2, fun x ζ ↦ unitTrig_inner_err x ζ,
    hrhs, hlhs, by linarith⟩

/-- Counterexample to `O(ε^{-2})` outer iteration complexity at `B = ⌈ε^{-2}⌉` without
mini-batching `ζ ~ P`: on the unit model (`K = 3/2`, `R_1 = 20`) with exact inner oracle
`etaHat = -1/2`, `ε = 10^{-4}`, `x₀ = (70000)⁻¹ • e₀`, and gap `Δ = (1/4) * sin((70000)⁻¹)^2`,
`T = ⌈max(8 Δ K R_1, 16 Δ K) / ε^2⌉ = 2` with `γ = 1/60` and `B = 10^8`, yet the uniform-iterate
expected squared gradient norm strictly exceeds `7 ε^2 + 5 ε^4`. -/
theorem counterexample_total_complexity_without_zeta_minibatch :
    let K : ℝ := 3 / 2; let R1 : ℝ := outerNoiseConst 1 (1 / 2) 1 1 1 1
    let μ_eta : Measure Unit := Measure.dirac ()
    let etaHat : EuclideanSpace ℝ (Fin 2) → Bool → Unit → ℝ := fun _ _ _ ↦ -1 / 2
    let ε : ℝ := (10000 : ℝ)⁻¹; let u₀ : ℝ := (70000 : ℝ)⁻¹
    let x₀ : EuclideanSpace ℝ (Fin 2) := u₀ • EuclideanSpace.single 0 1
    let Δ : ℝ := (1 / 4 : ℝ) * Real.sin u₀ ^ 2
    let T : ℕ := Nat.ceil (max (8 * Δ * K * R1) (16 * Δ * K) / ε ^ 2)
    let B : ℕ := Nat.ceil (ε ^ (-2 : ℤ)); let γ : ℝ := min (2 * K * R1)⁻¹ (4 * K)⁻¹
    let X := nestedSgdIterate 1 1 (trigEll 1) (trigGradEll 1) hammingCost chiSqConjDeriv
      etaHat x₀ γ (B := B)
    Assumption1 unifBool unifBool 1 1 1 1 (1 / 2)
      (trigEll 1) (trigGradEll 1) hammingCost chiSqConj chiSqConjDeriv ∧
    Assumption2 unifBool unifBool 1 1 (trigEll 1) hammingCost ∧
    (∀ x ζ, ∫ ω, innerGradExact unifBool 1 1 (trigEll 1) hammingCost chiSqConjDeriv
        x ζ (etaHat x ζ ω) ^ 2 ∂μ_eta ≤ (ε / 1) ^ 2) ∧
    (∀ y, dualOuterObj unifBool unifBool 1 1 (trigEll 1) hammingCost chiSqConj x₀ -
        dualOuterObj unifBool unifBool 1 1 (trigEll 1) hammingCost chiSqConj y ≤ Δ) ∧
    dualOuterObj unifBool unifBool 1 1 (trigEll 1) hammingCost chiSqConj x₀ -
      dualOuterObj unifBool unifBool 1 1 (trigEll 1) hammingCost chiSqConj 0 = Δ ∧
    T = 2 ∧ B = 10 ^ 8 ∧ γ = (60 : ℝ)⁻¹ ∧
    7 * ε ^ 2 + 5 * ε ^ 4 <
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ws, ‖∫ ζ, gradPsi unifBool 1 1 (trigEll 1) (trigGradEll 1) hammingCost
          chiSqConj chiSqConjDeriv ζ (X ws t) ∂unifBool‖ ^ 2
            ∂nestedSgdTrajMeasure unifBool unifBool μ_eta B := by
  intro K R1 μ_eta etaHat ε u₀ x₀ Δ T B γ X
  have hx₀0 : x₀ 0 = u₀ := by simp [x₀]
  have hΔ_le : ∀ y, dualOuterObj unifBool unifBool 1 1 (trigEll 1) hammingCost chiSqConj x₀ -
      dualOuterObj unifBool unifBool 1 1 (trigEll 1) hammingCost chiSqConj y ≤ Δ := fun y ↦ by
    rw [unitTrig_dualOuterObj, unitTrig_dualOuterObj, hx₀0]; dsimp only [Δ]
    nlinarith [sq_nonneg (Real.sin (y 0))]
  have hΔ_eq : dualOuterObj unifBool unifBool 1 1 (trigEll 1) hammingCost chiSqConj x₀ -
      dualOuterObj unifBool unifBool 1 1 (trigEll 1) hammingCost chiSqConj 0 = Δ := by
    rw [unitTrig_dualOuterObj, unitTrig_dualOuterObj, hx₀0]; simp [Δ]
  have hR1 : R1 = 20 := by dsimp only [R1]; rw [outerNoiseConst_def]; norm_num
  have hu₀_pos : 0 < u₀ := by norm_num [u₀]
  have hsin_u₀_lt : Real.sin u₀ < u₀ := Real.sin_lt hu₀_pos
  have hsin_u₀_gt : (70001 : ℝ)⁻¹ < Real.sin u₀ := by
    linarith [Real.sin_gt_sub_cube hu₀_pos, show (70001 : ℝ)⁻¹ < u₀ - u₀ ^ 3 / 6 by norm_num [u₀]]
  have hsin_u₀_pos : 0 < Real.sin u₀ := lt_trans (by norm_num) hsin_u₀_gt
  have hT_eq : T = 2 := by
    dsimp only [T]; rw [Nat.ceil_eq_iff (by decide : 2 ≠ 0)]
    have hΔ_nn : 0 ≤ Δ := by dsimp only [Δ]; positivity
    have hm : max (8 * Δ * K * R1) (16 * Δ * K) = 8 * Δ * K * R1 := by
      rw [hR1]; dsimp only [K]; exact max_eq_left (by linarith)
    rw [show max (8 * Δ * K * R1) (16 * Δ * K) / ε ^ 2 = 60 * 10 ^ 8 * Real.sin u₀ ^ 2 by
      rw [hm, hR1]; dsimp only [Δ, K, ε]; ring]
    refine ⟨?_, ?_⟩
    · have hsq := pow_lt_pow_left₀ hsin_u₀_gt (by positivity) (by decide : 2 ≠ 0)
      norm_num at hsq ⊢; linarith
    · have hsq := pow_lt_pow_left₀ hsin_u₀_lt hsin_u₀_pos.le (by decide : 2 ≠ 0)
      exact (mul_lt_mul_of_pos_left hsq (by norm_num)).le.trans (by norm_num [u₀])
  have hB_eq : B = 10 ^ 8 := by
    dsimp only [B, ε]
    rw [show ((10000 : ℝ)⁻¹) ^ (-2 : ℤ) = ((10 ^ 8 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  have hB_real : (B : ℝ) = (10 ^ 8 : ℝ) := by rw [hB_eq]; norm_num
  have hγ_eq : γ = (60 : ℝ)⁻¹ := by dsimp only [γ, K]; rw [hR1]; norm_num
  refine ⟨unitTrig_assumption1, unitTrig_assumption2, fun x ζ ↦ unitTrig_inner_err x ζ,
    hΔ_le, hΔ_eq, hT_eq, hB_eq, hγ_eq, ?_⟩
  let step := nestedSgdStepMeasure unifBool unifBool μ_eta B
  let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦
    ∫ ζ, gradPsi unifBool 1 1 (trigEll 1) (trigGradEll 1) hammingCost
      chiSqConj chiSqConjDeriv ζ z ∂unifBool
  have hgradF_norm_sq : ∀ s : ℝ, ‖gradF (s • EuclideanSpace.single 0 1)‖ ^ 2 =
      ((1 / 4 : ℝ) * Real.sin (2 * s)) ^ 2 := fun s ↦ by
    dsimp only [gradF]
    rw [unitTrig_gradOuter, norm_smul, norm_single_zero, mul_one, Real.norm_eq_abs, sq_abs]; simp
  let Φ : (Bool × Unit) × (Fin B → Bool) → ℝ := fun w₀ ↦
    ‖gradF (x₀ - γ • outerMiniBatchGrad 1 1 (trigEll 1) (trigGradEll 1) hammingCost
      chiSqConjDeriv x₀ w₀.1.1 (-1 / 2) w₀.2)‖ ^ 2
  have ht1_eq : (∫ ws, ‖gradF (X ws 1)‖ ^ 2
      ∂nestedSgdTrajMeasure unifBool unifBool μ_eta B) = ∫ w₀, Φ w₀ ∂step := by
    have hmp := measurePreserving_eval_infinitePi
      (X := fun _ : ℕ ↦ (Bool × Unit) × (Fin B → Bool)) (μ := fun _ : ℕ ↦ step) 0
    have hstep_eq : ∫ w₀, Φ w₀ ∂step =
        ∫ ws, Φ (ws 0) ∂nestedSgdTrajMeasure unifBool unifBool μ_eta B := by
      rw [nestedSgdTrajMeasure_def]; dsimp only [step] at hmp ⊢; nth_rw 1 [← hmp.map_eq]
      rw [integral_map hmp.measurable.aemeasurable (measurable_of_finite Φ).aestronglyMeasurable]
    rw [hstep_eq]; refine integral_congr_ae (Eventually.of_forall fun ws ↦ ?_)
    dsimp only [Φ, X, etaHat]; rw [nestedSgdIterate_succ, nestedSgdIterate_zero]
  let yTrue : Bool → ℝ := fun b ↦
    (1 / 2 : ℝ) * (Real.sin u₀ + (if b then (5 / 2 : ℝ) else -(3 / 2 : ℝ))) * Real.cos u₀
  let μY : ℝ := ((1 / 2 : ℝ) * Real.sin u₀ + 1 / 4) * Real.cos u₀
  have hsample_true : ∀ b : Bool, outerGradSample 1 1 (trigEll 1) (trigGradEll 1) hammingCost
      chiSqConjDeriv x₀ true b (-1 / 2) = yTrue b • EuclideanSpace.single 0 1 := fun b ↦ by
    have h1 : 0 ≤ Real.sin u₀ + 5 / 2 := by linarith [Real.neg_one_le_sin u₀]
    have h2 : 0 ≤ -Real.sin u₀ + 3 / 2 := by
      rw [show -Real.sin u₀ + 3 / 2 = 3 / 2 - Real.sin u₀ by ring]
      exact sub_nonneg.2 ((Real.sin_le_one u₀).trans (by norm_num))
    rw [outerGradSample_def]; cases b
    · simp only [trigEll_apply, trigGradEll_apply, hx₀0, hammingCost_apply, Bool.true_eq_false,
        ite_false, mul_one, div_one, chiSqConjDeriv_apply, smul_smul, yTrue, Bool.false_eq_true]
      congr 1; rw [show (-1 * Real.sin u₀ - 1 - -1 / 2 + 2) = -Real.sin u₀ + 3 / 2 by ring,
        max_eq_left h2]; ring
    · simp only [trigEll_apply, trigGradEll_apply, hx₀0, hammingCost_apply, ite_true,
        mul_one, div_one, chiSqConjDeriv_apply, smul_smul, yTrue]
      congr 1; rw [show (1 * Real.sin u₀ - 1 * 0 - -1 / 2 + 2) = Real.sin u₀ + 5 / 2 by ring,
        max_eq_left h1]; ring
  have : Nonempty (Fin B) := Fin.pos_iff_nonempty.1 (by rw [hB_eq]; positivity)
  let Z : Fin B → (Fin B → Bool) → ℝ := fun i ξs ↦ yTrue (ξs i)
  have hΦ_true : ∀ ξs : Fin B → Bool, Φ ((true, ()), ξs) =
      ((1 / 4 : ℝ) * Real.sin (2 * (u₀ - γ * finiteMean ℝ (Z · ξs)))) ^ 2 := fun ξs ↦ by
    dsimp only [Φ]
    have hmb : outerMiniBatchGrad 1 1 (trigEll 1) (trigGradEll 1) hammingCost chiSqConjDeriv
        x₀ true (-1 / 2) ξs = (finiteMean ℝ (Z · ξs)) • EuclideanSpace.single 0 1 := by
      rw [outerMiniBatchGrad_def, finiteMean_eq_inv_smul_sum, Fintype.card_fin]
      simp_rw [hsample_true, ← Finset.sum_smul, smul_smul, smul_eq_mul]; rfl
    rw [hmb, show x₀ - γ • (finiteMean ℝ (Z · ξs) • EuclideanSpace.single 0 1) =
      (u₀ - γ * finiteMean ℝ (Z · ξs)) • EuclideanSpace.single 0 1 by
        dsimp only [x₀]; rw [smul_smul, ← sub_smul], hgradF_norm_sq]
  have hstep_lb : (1 / 2 : ℝ) * (∫ ξs, Φ ((true, ()), ξs) ∂innerBatchMeasure unifBool B) ≤
      ∫ w₀, Φ w₀ ∂step := by
    dsimp only [step]; rw [nestedSgdStepMeasure_def, integral_prod _ Integrable.of_finite,
      integral_prod _ Integrable.of_finite]; simp_rw [μ_eta, integral_dirac]
    rw [integral_unifBool_real]; linarith [show 0 ≤ ∫ ξs, Φ ((false, ()), ξs)
      ∂innerBatchMeasure unifBool B from integral_nonneg fun _ ↦ sq_nonneg _]
  have hZ_mem : ∀ i : Fin B, MemLp (Z i) 2 (innerBatchMeasure unifBool B) := fun i ↦ by
    rw [innerBatchMeasure_def]; exact (memLp_two_unifBool yTrue).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin B ↦ unifBool) i)
  have hZ_mean : ∀ i : Fin B, (innerBatchMeasure unifBool B)[Z i] = μY := fun i ↦ by
    change ∫ ξs, yTrue (ξs i) ∂innerBatchMeasure unifBool B = μY
    rw [innerBatchMeasure_def, integral_comp_eval (μ := fun _ : Fin B ↦ unifBool) (f := yTrue)
      (measurable_of_finite yTrue).aestronglyMeasurable, integral_unifBool_real]
    dsimp only [yTrue, μY]; simp only [ite_true, Bool.false_eq_true, ite_false]; ring
  have hZ_mse : ∀ i : Fin B, ∫ ξs, ‖Z i ξs - μY‖ ^ 2 ∂innerBatchMeasure unifBool B ≤ 1 := by
    intro i; rw [innerBatchMeasure_def]; let d_sq : Bool → ℝ := fun b ↦ ‖yTrue b - μY‖ ^ 2
    change (∫ ξs : Fin B → Bool, d_sq (ξs i) ∂Measure.pi (fun _ ↦ unifBool)) ≤ 1
    have hdiff_b : ∀ b : Bool, d_sq b = Real.cos u₀ ^ 2 := fun b ↦ by
      dsimp only [d_sq, yTrue, μY]; rw [Real.norm_eq_abs, sq_abs]; cases b <;> simp <;> ring
    rw [integral_comp_eval (μ := fun _ : Fin B ↦ unifBool) (f := d_sq)
      (measurable_of_finite d_sq).aestronglyMeasurable, integral_unifBool_real, hdiff_b true,
      hdiff_b false, show (Real.cos u₀ ^ 2 + Real.cos u₀ ^ 2) / 2 = Real.cos u₀ ^ 2 by ring]
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one u₀) 2
  have hfm_var : ∫ ξs, (finiteMean ℝ (Z · ξs) - μY) ^ 2 ∂innerBatchMeasure unifBool B ≤
      1 / (B : ℝ) := by
    have hindep : Pairwise fun i j : Fin B ↦ Z i ⟂ᵢ[innerBatchMeasure unifBool B] Z j :=
      fun i j hij ↦ by
        rw [innerBatchMeasure_def]
        exact (iIndepFun_pi fun _ ↦ (measurable_of_finite yTrue).aemeasurable).indepFun hij
    simpa only [Real.norm_eq_abs, sq_abs, Fintype.card_fin] using
      TauCeti.integral_norm_finiteMean_sub_sq_le_of_forall_le hZ_mem hZ_mean hindep hZ_mse
  let b_val : ℝ := (1 / 4 : ℝ) * Real.sin (2 * (u₀ - γ * μY))
  have hpt_lb : ∀ ξs : Fin B → Bool,
      (1 / 2 : ℝ) * b_val ^ 2 - (γ ^ 2 / 4) * (finiteMean ℝ (Z · ξs) - μY) ^ 2 ≤
        Φ ((true, ()), ξs) := fun ξs ↦ by
    rw [hΦ_true ξs]
    let a_val : ℝ := (1 / 4 : ℝ) * Real.sin (2 * (u₀ - γ * finiteMean ℝ (Z · ξs)))
    have hdiff : |a_val - b_val| ≤ (γ / 2) * |finiteMean ℝ (Z · ξs) - μY| := by
      dsimp only [a_val, b_val]
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have hsin := Real.abs_sin_sub_sin_le (2 * (u₀ - γ * finiteMean ℝ (Z · ξs)))
        (2 * (u₀ - γ * μY))
      have hγ_nn : 0 ≤ γ := by rw [hγ_eq]; positivity
      rw [show 2 * (u₀ - γ * finiteMean ℝ (Z · ξs)) - 2 * (u₀ - γ * μY) =
          -(2 * γ * (finiteMean ℝ (Z · ξs) - μY)) by ring, abs_neg, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 2 * γ)] at hsin
      exact (mul_le_mul_of_nonneg_left hsin (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans_eq (by ring)
    have h := pow_le_pow_left₀ (abs_nonneg _) hdiff 2; rw [sq_abs, mul_pow, sq_abs] at h
    have hdiff_sq : (a_val - b_val) ^ 2 ≤ (γ ^ 2 / 4) * (finiteMean ℝ (Z · ξs) - μY) ^ 2 := by
      linarith [show (γ / 2) ^ 2 * (finiteMean ℝ (Z · ξs) - μY) ^ 2 =
        (γ ^ 2 / 4) * (finiteMean ℝ (Z · ξs) - μY) ^ 2 by ring]
    change (1 / 2 : ℝ) * b_val ^ 2 - (γ ^ 2 / 4) * (finiteMean ℝ (Z · ξs) - μY) ^ 2 ≤ a_val ^ 2
    nlinarith [sq_nonneg (a_val - b_val / 2)]
  have hint_true_lb : (1 / 2 : ℝ) * b_val ^ 2 - (γ ^ 2 / 4) * (1 / (B : ℝ)) ≤
      ∫ ξs, Φ ((true, ()), ξs) ∂innerBatchMeasure unifBool B := by
    have hmono := integral_mono (μ := innerBatchMeasure unifBool B) Integrable.of_finite
      Integrable.of_finite hpt_lb
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul (γ ^ 2 / 4),
      integral_const, probReal_univ, one_smul] at hmono
    linarith [mul_le_mul_of_nonneg_left hfm_var (by positivity : 0 ≤ γ ^ 2 / 4)]
  have hb_lb : (1 / 1000 : ℝ) ^ 2 ≤ b_val ^ 2 := by
    have hcos_lb : (99 / 100 : ℝ) < Real.cos u₀ := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := u₀),
        show (99 / 100 : ℝ) < 1 - u₀ ^ 2 / 2 by norm_num [u₀]]
    have hμ_lo : (99 / 400 : ℝ) < μY := by dsimp only [μY]; nlinarith [hsin_u₀_pos, hcos_lb]
    have hμ_hi : μY ≤ 3 / 4 := by
      dsimp only [μY]
      have h1 : (1 / 2 : ℝ) * Real.sin u₀ + 1 / 4 ≤ 3 / 4 :=
        (add_le_add_left (mul_le_mul_of_nonneg_left (Real.sin_le_one u₀) (by norm_num))
          _).trans_eq (by norm_num)
      exact (mul_le_mul h1 (Real.cos_le_one u₀) (le_trans (by norm_num) hcos_lb.le)
        (by norm_num)).trans_eq (mul_one _)
    let θ : ℝ := 2 * (γ * μY - u₀)
    have hθ_lo : (8 / 1000 : ℝ) < θ := by
      dsimp only [θ]; rw [hγ_eq]; norm_num [u₀] at hμ_lo ⊢; linarith
    have hθ_hi : θ ≤ 3 / 10 := by dsimp only [θ]; rw [hγ_eq]; norm_num [u₀] at hμ_hi ⊢; linarith
    have hθ_pos : 0 < θ := lt_trans (by norm_num) hθ_lo
    have hsin_θ : (4 / 1000 : ℝ) < Real.sin θ := by
      have hsq : θ ^ 2 ≤ (3 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hθ_pos.le hθ_hi 2
      linarith [Real.sin_gt_sub_cube hθ_pos, show θ ^ 3 ≤ (9 / 100 : ℝ) * θ by nlinarith]
    have hb_abs : (1 / 1000 : ℝ) < |b_val| := by
      dsimp only [b_val]; rw [show 2 * (u₀ - γ * μY) = -θ by dsimp only [θ]; ring, Real.sin_neg,
        mul_neg, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
        abs_of_pos (lt_trans (by norm_num) hsin_θ)]; linarith
    simpa only [sq_abs] using (pow_lt_pow_left₀ hb_abs (by positivity) (by decide : 2 ≠ 0)).le
  have hsum_lb : ∫ w₀, Φ w₀ ∂step ≤
      ∑ t ∈ Finset.range T, ∫ ws, ‖gradF (X ws t)‖ ^ 2
        ∂nestedSgdTrajMeasure unifBool unifBool μ_eta B := by
    rw [hT_eq, Finset.sum_range_succ, Finset.sum_range_one, ht1_eq]
    linarith [show 0 ≤ ∫ ws, ‖gradF (X ws 0)‖ ^ 2 ∂nestedSgdTrajMeasure unifBool unifBool μ_eta B
      from integral_nonneg fun _ ↦ sq_nonneg _]
  dsimp only [gradF] at hsum_lb; rw [hT_eq] at hsum_lb ⊢; rw [hB_real, hγ_eq] at hint_true_lb
  have hnum_final : 7 * ε ^ 2 + 5 * ε ^ 4 <
      (2 : ℝ)⁻¹ * ((1 / 2 : ℝ) * ((1 / 2 : ℝ) * (1 / 1000 : ℝ) ^ 2 -
        ((60 : ℝ)⁻¹ ^ 2 / 4) * (1 / (10 ^ 8 : ℝ)))) := by norm_num [ε]
  nlinarith

/-- Counterexample to pairing the half-scaled `χ²` generator `f(t) = (1/2) * (t - 1)^2` with the
full `χ²` conjugate `-1 + (1/4) * max (t + 2) 0 ^ 2`: at `v = 2` the restricted conjugate equals
`4 ≠ 3`, and on the unit trigonometric DRO model at `x = 0` the primal worst-case value under
`halfChiSqGen` equals `-3/8`, strictly exceeding `dualOuterObj ... chiSqConj 0 = -7/16`. -/
theorem counterexample_table_chiSq_half_factor :
    fenchelConjNonneg halfChiSqGen 2 = (4 : EReal) ∧
    (chiSqConj 2 : EReal) = (3 : EReal) ∧
    fenchelConjNonneg halfChiSqGen 2 ≠ (chiSqConj 2 : EReal) ∧
    sinkhornPrimalValue unifBool unifBool 1 1 (trigEll 1) hammingCost halfChiSqGen 0 =
      ((-3 / 8 : ℝ) : EReal) ∧
    ((dualOuterObj unifBool unifBool 1 1 (trigEll 1) hammingCost chiSqConj 0 : ℝ) : EReal) =
      ((-7 / 16 : ℝ) : EReal) ∧
    sinkhornPrimalValue unifBool unifBool 1 1 (trigEll 1) hammingCost halfChiSqGen 0 ≠
      ((dualOuterObj unifBool unifBool 1 1 (trigEll 1) hammingCost chiSqConj 0 : ℝ) : EReal) := by
  have hc1 : fenchelConjNonneg halfChiSqGen 2 = (4 : EReal) := by
    rw [fenchelConjNonneg_halfChiSqGen,
      show halfChiSqConj 2 = 4 by norm_num [halfChiSqConj_apply]]; norm_cast
  have hc2 : (chiSqConj 2 : EReal) = (3 : EReal) := by
    rw [show chiSqConj 2 = 3 by norm_num [chiSqConj_apply]]; norm_cast
  have hcvx_half : ConvexOn ℝ (Set.Ici 0) halfChiSqGen := ⟨convex_Ici 0, by
    intro x hx y hy a b ha hb hab; have h := convexOn_chiSqGen.2 hx hy ha hb hab
    simp only [halfChiSqGen_apply, chiSqGen_apply, smul_eq_mul] at h ⊢; linarith⟩
  have htend_half : Tendsto halfChiSqGen (𝓝[>] 0) (𝓝 (halfChiSqGen 0)) := by
    rw [halfChiSqGen_def]
    exact ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).tendsto
      0).mono_left nhdsWithin_le_nhds
  have hprimal_eq : sinkhornPrimalValue unifBool unifBool 1 1 (trigEll 1) hammingCost
        halfChiSqGen 0 =
      ((dualOuterObj unifBool unifBool 1 1 (trigEll 1) hammingCost halfChiSqConj 0 : ℝ) :
        EReal) :=
    sinkhornPrimalValue_eq_dualOuterObj zero_lt_one zero_lt_one hcvx_half (by simp) htend_half
      fenchelConjNonneg_halfChiSqGen (measurable_of_finite _) (measurable_of_finite _)
      Integrable.of_finite Integrable.of_finite (fun _ _ ↦ Integrable.of_finite)
      Integrable.of_finite
  have hpsi_half : ∀ ζ : Bool,
      dualPsi unifBool 1 1 (trigEll 1) hammingCost halfChiSqConj ζ 0 = -3 / 8 := fun ζ ↦ by
    have hlhs_val : dualInnerObj unifBool 1 1 (trigEll 1) hammingCost halfChiSqConj
        ζ 0 (-1 / 2) = -3 / 8 := by
      rw [dualInnerObj_def, integral_unifBool_real]
      cases ζ <;> simp [trigEll_apply, hammingCost_apply, halfChiSqConj_apply] <;> norm_num
    have hmin : IsMinOn (dualInnerObj unifBool 1 1 (trigEll 1) hammingCost halfChiSqConj ζ 0)
        univ (-1 / 2) := fun η _ ↦ by
      change dualInnerObj unifBool 1 1 (trigEll 1) hammingCost halfChiSqConj ζ 0 (-1 / 2) ≤
        dualInnerObj unifBool 1 1 (trigEll 1) hammingCost halfChiSqConj ζ 0 η
      rw [hlhs_val, dualInnerObj_def, integral_unifBool_real]
      have hsub1 : (9 / 4 : ℝ) + 3 * (-η - 1 / 2) ≤ max (-η + 1) 0 ^ 2 := by
        rcases max_cases (-η + 1) 0 with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
        · nlinarith [sq_nonneg (-η - 1 / 2)]
        · nlinarith
      have hsub2 : (1 / 4 : ℝ) + (-η - 1 / 2) ≤ max (-1 - η + 1) 0 ^ 2 := by
        rcases max_cases (-1 - η + 1) 0 with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
        · nlinarith [sq_nonneg (-η - 1 / 2)]
        · nlinarith
      cases ζ <;> simp [trigEll_apply, hammingCost_apply, halfChiSqConj_apply] <;> linarith
    rw [dualPsi_eq_of_isMinOn hmin, hlhs_val]
  have houter_half : dualOuterObj unifBool unifBool 1 1 (trigEll 1) hammingCost halfChiSqConj 0 =
      -3 / 8 := by
    rw [dualOuterObj_def, integral_unifBool_real, hpsi_half true, hpsi_half false]; norm_num
  have houter_full : dualOuterObj unifBool unifBool 1 1 (trigEll 1) hammingCost chiSqConj 0 =
      -7 / 16 := by rw [unitTrig_dualOuterObj]; norm_num
  refine ⟨hc1, hc2, fun h ↦ ?_, hprimal_eq.trans (by rw [houter_half]), by rw [houter_full],
    fun h ↦ ?_⟩
  · rw [hc1, hc2] at h; have hr : (4 : ℝ) = 3 := EReal.coe_eq_coe_iff.1 h; norm_num at hr
  · rw [hprimal_eq, houter_half, houter_full] at h
    have hr : (-3 / 8 : ℝ) = -7 / 16 := EReal.coe_eq_coe_iff.1 h; norm_num at hr

end Counterexamples
end Papers.arxiv_2503_22923
