/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2508_07142.Assumptions

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# One-Step Descent Lemmas for Low-Precision SGD

Formalization of Lemma 1 and Lemma 2 from "Why Does
Stochastic Gradient Descent Slow Down in Low-Precision Training?" (`arXiv:2508.07142v4`, Section 4
and Appendix).

## Main declarations

* `Papers.arxiv_2508_07142.pathwise_descent_step`: pathwise smoothness descent inequality
  `F(w_{k+1}) - F(w_k) ≤ -α_k * ⟪∇F(w_k), g̃_k⟫_ℝ + 1 / 2 * α_k ^ 2 * L * ‖g̃_k‖ ^ 2` (`(3)`–`(4)`).
* `Papers.arxiv_2508_07142.lemma1_condExp`,
  `Papers.arxiv_2508_07142.lemma1_integral`,
  `Papers.arxiv_2508_07142.lemma1_unbiased_condExp`: conditional and unconditional one-step
  expected objective descent bounds under `L`-smoothness (Lemma 1, `(2)`), together with the
  unbiased specialization `(5)`.
* `Papers.arxiv_2508_07142.lemma2_condExp_first`,
  `Papers.arxiv_2508_07142.lemma2_condExp`,
  `Papers.arxiv_2508_07142.lemma2_integral`: conditional and unconditional one-step descent
  inequalities isolating the effective stepsize shrinkage `q_min * μ * α_k` and
  `(q_min * μ - 1 / 2 * α_k * L * M̃_G) * α_k` (Lemma 2, `(11)` and `(12)`).

## Source correspondence

From `contents/4-theory.tex` and
`contents/appendix.tex` (`arXiv:2508.07142v4`):

* `contents/appendix.tex` `\label{eq3}`, `\label{eq4}`: `pathwise_descent_step`.
* `contents/4-theory.tex` `\label{Lemma1}` and `contents/appendix.tex`
  `\label{eq5}`: `lemma1_condExp`, `lemma1_integral`, `lemma1_unbiased_condExp`.
* `contents/4-theory.tex` `\label{lemma2}` and
  `contents/appendix.tex` `\label{eq13}`, `\label{eq14}`: `lemma2_condExp_first`,
  `lemma2_condExp`, `lemma2_integral`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped MeasureTheory InnerProductSpace

namespace Papers.arxiv_2508_07142

/-! ### Pathwise smoothness descent step -/

section Pathwise

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pathwise one-step smoothness inequality `(3)`–`(4)`: if `F` has `L`-Lipschitz gradient
`gradF` and `w (k + 1) ω = w k ω - α k • tildeG k ω`, then
`F (w (k + 1) ω) - F (w k ω) ≤ -α k * ⟪gradF (w k ω), tildeG k ω⟫_ℝ +`
`1 / 2 * α k ^ 2 * L * ‖tildeG k ω‖ ^ 2`. -/
theorem pathwise_descent_step {L : ℝ} {F : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {w tildeG : ℕ → Ω → E} {α : ℕ → ℝ} {k : ℕ} {ω : Ω}
    (hstep : w (k + 1) ω = w k ω - α k • tildeG k ω) :
    F (w (k + 1) ω) - F (w k ω) ≤
      -α k * ⟪gradF (w k ω), tildeG k ω⟫_ℝ + 1 / 2 * α k ^ 2 * L * ‖tildeG k ω‖ ^ 2 := by
  have hub := smooth_quadratic_upper_bound hsmooth (w (k + 1) ω) (w k ω)
  have hdiff : w (k + 1) ω - w k ω = -(α k • tildeG k ω) := by
    rw [hstep]; abel
  have hinner :
      ⟪gradF (w k ω), w (k + 1) ω - w k ω⟫_ℝ = -α k * ⟪gradF (w k ω), tildeG k ω⟫_ℝ := by
    rw [hdiff, inner_neg_right, real_inner_smul_right]
    ring
  have hnorm : ‖w (k + 1) ω - w k ω‖ ^ 2 = α k ^ 2 * ‖tildeG k ω‖ ^ 2 := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hinner, hnorm] at hub
  linarith

end Pathwise

/-! ### Lemma 1: Conditional and unconditional expected smoothness bound -/

section Lemma1

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Lemma 1 (conditional expectation form, `(2)`)**: under Assumption 1 (`HasLipschitzGrad`),
the iterates of quantized SGD satisfy, for all `k ≥ 1`, the conditional descent bound `(2)`
almost everywhere. -/
theorem lemma1_condExp {μℙ : Measure Ω} [IsProbabilityMeasure μℙ] {ℱ : Filtration ℕ m₀}
    {L : ℝ} {F : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {w tildeG : ℕ → Ω → E} {α : ℕ → ℝ}
    (hiter : isQuantizedSgdIterates w α tildeG)
    {k : ℕ} (hk : 1 ≤ k)
    (hw_meas : StronglyMeasurable[ℱ k] (w k))
    (hFw_int : Integrable (fun ω ↦ F (w k ω)) μℙ)
    (hF_succ_int : Integrable (fun ω ↦ F (w (k + 1) ω)) μℙ)
    (htildeG_int : Integrable (tildeG k) μℙ)
    (hinner_int : Integrable (fun ω ↦ ⟪gradF (w k ω), tildeG k ω⟫_ℝ) μℙ)
    (hsq_int : Integrable (fun ω ↦ ‖tildeG k ω‖ ^ 2) μℙ) :
    ∀ᵐ ω ∂μℙ,
      condExp (ℱ k) μℙ (fun ω' ↦ F (w (k + 1) ω')) ω - F (w k ω) ≤
        -α k * ⟪gradF (w k ω), condExp (ℱ k) μℙ (tildeG k) ω⟫_ℝ +
          1 / 2 * α k ^ 2 * L * condExp (ℱ k) μℙ (fun ω' ↦ ‖tildeG k ω'‖ ^ 2) ω := by
  have hle : ℱ k ≤ m₀ := ℱ.le k
  let c₁ : ℝ := -α k
  let c₂ : ℝ := 1 / 2 * α k ^ 2 * L
  let term₁ : Ω → ℝ := fun ω ↦ c₁ * ⟪gradF (w k ω), tildeG k ω⟫_ℝ
  let term₂ : Ω → ℝ := fun ω ↦ c₂ * ‖tildeG k ω‖ ^ 2
  have hterm₁_int : Integrable term₁ μℙ := hinner_int.const_mul c₁
  have hterm₂_int : Integrable term₂ μℙ := hsq_int.const_mul c₂
  have hrhs_int : Integrable ((fun ω ↦ F (w k ω)) + (term₁ + term₂)) μℙ :=
    hFw_int.add (hterm₁_int.add hterm₂_int)
  have hmono :
      condExp (ℱ k) μℙ (fun ω' ↦ F (w (k + 1) ω')) ≤ᵐ[μℙ]
        condExp (ℱ k) μℙ ((fun ω ↦ F (w k ω)) + (term₁ + term₂)) := by
    refine condExp_mono hF_succ_int hrhs_int (ae_of_all μℙ fun ω ↦ ?_)
    have hstep := pathwise_descent_step hsmooth (hiter k hk ω)
    simp only [Pi.add_apply, term₁, term₂, c₁, c₂]
    linarith
  have hce_sum1 := condExp_add hFw_int (hterm₁_int.add hterm₂_int) (ℱ k)
  have hce_sum2 := condExp_add hterm₁_int hterm₂_int (ℱ k)
  have hce_Fw : condExp (ℱ k) μℙ (fun ω ↦ F (w k ω)) = fun ω ↦ F (w k ω) :=
    condExp_of_stronglyMeasurable hle (hsmooth.continuous.comp_stronglyMeasurable hw_meas) hFw_int
  have hce_t1 : condExp (ℱ k) μℙ term₁ =ᵐ[μℙ]
      fun ω ↦ c₁ * condExp (ℱ k) μℙ (fun ω' ↦ ⟪gradF (w k ω'), tildeG k ω'⟫_ℝ) ω := by
    have hsmul : term₁ = c₁ • (fun ω ↦ ⟪gradF (w k ω), tildeG k ω⟫_ℝ) := by ext ω; rfl
    rw [hsmul]
    exact condExp_smul c₁ (fun ω ↦ ⟪gradF (w k ω), tildeG k ω⟫_ℝ) (ℱ k)
  have hce_t2 : condExp (ℱ k) μℙ term₂ =ᵐ[μℙ]
      fun ω ↦ c₂ * condExp (ℱ k) μℙ (fun ω' ↦ ‖tildeG k ω'‖ ^ 2) ω := by
    have hsmul : term₂ = c₂ • (fun ω ↦ ‖tildeG k ω‖ ^ 2) := by ext ω; rfl
    rw [hsmul]
    exact condExp_smul c₂ (fun ω ↦ ‖tildeG k ω‖ ^ 2) (ℱ k)
  have hgrad_meas : AEStronglyMeasurable[ℱ k] (fun ω ↦ gradF (w k ω)) μℙ :=
    (hsmooth.continuous_grad.comp_stronglyMeasurable hw_meas).aestronglyMeasurable
  have hpull :
      condExp (ℱ k) μℙ (fun ω' ↦ ⟪gradF (w k ω'), tildeG k ω'⟫_ℝ) =ᵐ[μℙ]
        fun ω ↦ ⟪gradF (w k ω), condExp (ℱ k) μℙ (tildeG k) ω⟫_ℝ :=
    condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ) hgrad_meas hinner_int htildeG_int
  filter_upwards [hmono, hce_sum1, hce_sum2, hce_t1, hce_t2, hpull] with
    ω hω_m hω_s1 hω_s2 hω_1 hω_2 hω_p
  have h1' :
      condExp (ℱ k) μℙ ((fun ω ↦ F (w k ω)) + (term₁ + term₂)) ω =
        F (w k ω) + (condExp (ℱ k) μℙ term₁ ω + condExp (ℱ k) μℙ term₂ ω) := by
    have hs1 := hω_s1
    have hs2 := hω_s2
    simp only [Pi.add_apply] at hs1 hs2
    rw [hs1, hce_Fw, hs2]
  have hle' : condExp (ℱ k) μℙ (fun ω' ↦ F (w (k + 1) ω')) ω ≤
      F (w k ω) + (condExp (ℱ k) μℙ term₁ ω + condExp (ℱ k) μℙ term₂ ω) := hω_m.trans_eq h1'
  rw [hω_1, hω_2, hω_p] at hle'
  dsimp only [c₁, c₂] at hle'
  linarith

/-- **Lemma 1 (total expectation form, `(2)`)**: integrating the conditional descent inequality
gives the expected one-step bound under `L`-smoothness for all `k ≥ 1`. -/
theorem lemma1_integral {μℙ : Measure Ω} [IsProbabilityMeasure μℙ] {ℱ : Filtration ℕ m₀}
    {L : ℝ} {F : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {w tildeG : ℕ → Ω → E} {α : ℕ → ℝ}
    (hiter : isQuantizedSgdIterates w α tildeG)
    {k : ℕ} (hk : 1 ≤ k)
    (hw_meas : StronglyMeasurable[ℱ k] (w k))
    (hFw_int : Integrable (fun ω ↦ F (w k ω)) μℙ)
    (hF_succ_int : Integrable (fun ω ↦ F (w (k + 1) ω)) μℙ)
    (htildeG_int : Integrable (tildeG k) μℙ)
    (hinner_int : Integrable (fun ω ↦ ⟪gradF (w k ω), tildeG k ω⟫_ℝ) μℙ)
    (hsq_int : Integrable (fun ω ↦ ‖tildeG k ω‖ ^ 2) μℙ) :
    ∫ ω, F (w (k + 1) ω) ∂μℙ - ∫ ω, F (w k ω) ∂μℙ ≤
      -α k * ∫ ω, ⟪gradF (w k ω), condExp (ℱ k) μℙ (tildeG k) ω⟫_ℝ ∂μℙ +
        1 / 2 * α k ^ 2 * L * ∫ ω, ‖tildeG k ω‖ ^ 2 ∂μℙ := by
  have hle : ℱ k ≤ m₀ := ℱ.le k
  have hce := lemma1_condExp hsmooth hiter hk hw_meas hFw_int hF_succ_int htildeG_int
    hinner_int hsq_int
  have hgrad_meas : AEStronglyMeasurable[ℱ k] (fun ω ↦ gradF (w k ω)) μℙ :=
    (hsmooth.continuous_grad.comp_stronglyMeasurable hw_meas).aestronglyMeasurable
  have hpull :=
    condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ) hgrad_meas hinner_int htildeG_int
  have hpull_int : Integrable (fun ω ↦ ⟪gradF (w k ω), condExp (ℱ k) μℙ (tildeG k) ω⟫_ℝ) μℙ :=
    (integrable_condExp (μ := μℙ) (m := ℱ k)).congr hpull
  have hleft_int :
      Integrable (fun ω ↦ condExp (ℱ k) μℙ (fun ω' ↦ F (w (k + 1) ω')) ω - F (w k ω)) μℙ :=
    integrable_condExp.sub hFw_int
  have hright_int :
      Integrable (fun ω ↦
        -α k * ⟪gradF (w k ω), condExp (ℱ k) μℙ (tildeG k) ω⟫_ℝ +
          1 / 2 * α k ^ 2 * L * condExp (ℱ k) μℙ (fun ω' ↦ ‖tildeG k ω'‖ ^ 2) ω) μℙ :=
    (hpull_int.const_mul _).add (integrable_condExp.const_mul _)
  have hint_mono := integral_mono_ae hleft_int hright_int hce
  rw [integral_sub integrable_condExp hFw_int, integral_condExp hle,
    integral_add (hpull_int.const_mul _) (integrable_condExp.const_mul _),
    integral_const_mul, integral_const_mul, integral_condExp hle] at hint_mono
  exact hint_mono

/-- Unbiased specialization `(5)` of Lemma 1: when
`condExp (ℱ k) μℙ (tildeG k) =ᵐ[μℙ] gradF ∘ w k`, the linear descent term simplifies to
`-α k * ‖gradF (w k ω)‖ ^ 2` almost everywhere. -/
theorem lemma1_unbiased_condExp {μℙ : Measure Ω} [IsProbabilityMeasure μℙ] {ℱ : Filtration ℕ m₀}
    {L : ℝ} {F : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {w tildeG : ℕ → Ω → E} {α : ℕ → ℝ}
    (hiter : isQuantizedSgdIterates w α tildeG)
    {k : ℕ} (hk : 1 ≤ k)
    (hw_meas : StronglyMeasurable[ℱ k] (w k))
    (hFw_int : Integrable (fun ω ↦ F (w k ω)) μℙ)
    (hF_succ_int : Integrable (fun ω ↦ F (w (k + 1) ω)) μℙ)
    (htildeG_int : Integrable (tildeG k) μℙ)
    (hinner_int : Integrable (fun ω ↦ ⟪gradF (w k ω), tildeG k ω⟫_ℝ) μℙ)
    (hsq_int : Integrable (fun ω ↦ ‖tildeG k ω‖ ^ 2) μℙ)
    (hunbiased : condExp (ℱ k) μℙ (tildeG k) =ᵐ[μℙ] fun ω ↦ gradF (w k ω)) :
    ∀ᵐ ω ∂μℙ,
      condExp (ℱ k) μℙ (fun ω' ↦ F (w (k + 1) ω')) ω - F (w k ω) ≤
        -α k * ‖gradF (w k ω)‖ ^ 2 +
          1 / 2 * α k ^ 2 * L * condExp (ℱ k) μℙ (fun ω' ↦ ‖tildeG k ω'‖ ^ 2) ω := by
  have hce := lemma1_condExp hsmooth hiter hk hw_meas hFw_int hF_succ_int htildeG_int
    hinner_int hsq_int
  filter_upwards [hce, hunbiased] with ω hω_ce hω_unb
  rw [hω_unb, real_inner_self_eq_norm_sq] at hω_ce
  exact hω_ce

end Lemma1

/-! ### Lemma 2: Descent bounds isolating stepsize shrinkage -/

section Lemma2

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Lemma 2 (first bound, `(11)`)**: under Assumptions 1 and 2 and `0 ≤ α k`, for all `k ≥ 1`,
the conditional descent bound isolates the shrinkage factor `qMin * μ * α k` almost
everywhere. -/
theorem lemma2_condExp_first {μℙ : Measure Ω} [IsProbabilityMeasure μℙ] {ℱ : Filtration ℕ m₀}
    {L FInf μ μG qMin qMax M MV Mε MεV : ℝ} {F : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {w tildeG : ℕ → Ω → E} {α : ℕ → ℝ}
    (hiter : isQuantizedSgdIterates w α tildeG)
    (hmom : HasQuantizedMomentBounds μℙ ℱ F gradF w tildeG FInf μ μG qMin qMax M MV Mε MεV)
    {k : ℕ} (hk : 1 ≤ k) (hα : 0 ≤ α k)
    (hw_meas : StronglyMeasurable[ℱ k] (w k))
    (hFw_int : Integrable (fun ω ↦ F (w k ω)) μℙ)
    (hF_succ_int : Integrable (fun ω ↦ F (w (k + 1) ω)) μℙ)
    (htildeG_int : Integrable (tildeG k) μℙ)
    (hinner_int : Integrable (fun ω ↦ ⟪gradF (w k ω), tildeG k ω⟫_ℝ) μℙ)
    (hsq_int : Integrable (fun ω ↦ ‖tildeG k ω‖ ^ 2) μℙ) :
    ∀ᵐ ω ∂μℙ,
      condExp (ℱ k) μℙ (fun ω' ↦ F (w (k + 1) ω')) ω - F (w k ω) ≤
        -(qMin * μ * α k * ‖gradF (w k ω)‖ ^ 2) +
          1 / 2 * α k ^ 2 * L * condExp (ℱ k) μℙ (fun ω' ↦ ‖tildeG k ω'‖ ^ 2) ω := by
  have h1 := lemma1_condExp hsmooth hiter hk hw_meas hFw_int hF_succ_int htildeG_int
    hinner_int hsq_int
  have halign := hmom.2.2.1 k hk
  filter_upwards [h1, halign] with ω hω1 hω_al
  have hmul := mul_le_mul_of_nonneg_left hω_al hα
  linarith

/-- **Lemma 2 (second bound, `(12)`)**: under Assumptions 1 and 2 and `0 ≤ α k`, for all `k ≥ 1`,
substituting the second-moment bound `(10)` yields the deterministic quadratic descent
bound almost everywhere. -/
theorem lemma2_condExp {μℙ : Measure Ω} [IsProbabilityMeasure μℙ] {ℱ : Filtration ℕ m₀}
    {L FInf μ μG qMin qMax M MV Mε MεV : ℝ} {F : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {w tildeG : ℕ → Ω → E} {α : ℕ → ℝ}
    (hiter : isQuantizedSgdIterates w α tildeG)
    (hmom : HasQuantizedMomentBounds μℙ ℱ F gradF w tildeG FInf μ μG qMin qMax M MV Mε MεV)
    {k : ℕ} (hk : 1 ≤ k) (hα : 0 ≤ α k)
    (hw_meas : StronglyMeasurable[ℱ k] (w k))
    (hFw_int : Integrable (fun ω ↦ F (w k ω)) μℙ)
    (hF_succ_int : Integrable (fun ω ↦ F (w (k + 1) ω)) μℙ)
    (htildeG_int : Integrable (tildeG k) μℙ)
    (hinner_int : Integrable (fun ω ↦ ⟪gradF (w k ω), tildeG k ω⟫_ℝ) μℙ)
    (hsq_int : Integrable (fun ω ↦ ‖tildeG k ω‖ ^ 2) μℙ) :
    ∀ᵐ ω ∂μℙ,
      condExp (ℱ k) μℙ (fun ω' ↦ F (w (k + 1) ω')) ω - F (w k ω) ≤
        -((qMin * μ - 1 / 2 * α k * L * tildeMG qMax μG MV MεV) * α k * ‖gradF (w k ω)‖ ^ 2) +
          1 / 2 * α k ^ 2 * L * tildeM qMax M Mε := by
  have h2_first := lemma2_condExp_first hsmooth hiter hmom hk hα hw_meas hFw_int hF_succ_int
    htildeG_int hinner_int hsq_int
  have hsec := condExp_norm_sq_le hmom hk
  have hcoeff_nn : 0 ≤ 1 / 2 * α k ^ 2 * L := by
    have hL := hsmooth.nonneg
    positivity
  filter_upwards [h2_first, hsec] with ω hω_first hω_sec
  have hmul := mul_le_mul_of_nonneg_left hω_sec hcoeff_nn
  linarith

/-- **Lemma 2 (total expectation form, `(12)`)**: integrating the conditional bound yields the
unconditional expected one-step descent inequality isolating stepsize shrinkage. -/
theorem lemma2_integral {μℙ : Measure Ω} [IsProbabilityMeasure μℙ] {ℱ : Filtration ℕ m₀}
    {L FInf μ μG qMin qMax M MV Mε MεV : ℝ} {F : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {w tildeG : ℕ → Ω → E} {α : ℕ → ℝ}
    (hiter : isQuantizedSgdIterates w α tildeG)
    (hmom : HasQuantizedMomentBounds μℙ ℱ F gradF w tildeG FInf μ μG qMin qMax M MV Mε MεV)
    {k : ℕ} (hk : 1 ≤ k) (hα : 0 ≤ α k)
    (hw_meas : StronglyMeasurable[ℱ k] (w k))
    (hFw_int : Integrable (fun ω ↦ F (w k ω)) μℙ)
    (hF_succ_int : Integrable (fun ω ↦ F (w (k + 1) ω)) μℙ)
    (htildeG_int : Integrable (tildeG k) μℙ)
    (hinner_int : Integrable (fun ω ↦ ⟪gradF (w k ω), tildeG k ω⟫_ℝ) μℙ)
    (hsq_int : Integrable (fun ω ↦ ‖tildeG k ω‖ ^ 2) μℙ)
    (hgrad_sq_int : Integrable (fun ω ↦ ‖gradF (w k ω)‖ ^ 2) μℙ) :
    ∫ ω, F (w (k + 1) ω) ∂μℙ - ∫ ω, F (w k ω) ∂μℙ ≤
      -((qMin * μ - 1 / 2 * α k * L * tildeMG qMax μG MV MεV) * α k *
          ∫ ω, ‖gradF (w k ω)‖ ^ 2 ∂μℙ) +
        1 / 2 * α k ^ 2 * L * tildeM qMax M Mε := by
  have hle : ℱ k ≤ m₀ := ℱ.le k
  have hce := lemma2_condExp hsmooth hiter hmom hk hα hw_meas hFw_int hF_succ_int htildeG_int
    hinner_int hsq_int
  let c_grad : ℝ := (qMin * μ - 1 / 2 * α k * L * tildeMG qMax μG MV MεV) * α k
  let c_noise : ℝ := 1 / 2 * α k ^ 2 * L * tildeM qMax M Mε
  have hleft_int :
      Integrable (fun ω ↦ condExp (ℱ k) μℙ (fun ω' ↦ F (w (k + 1) ω')) ω - F (w k ω)) μℙ :=
    integrable_condExp.sub hFw_int
  have hright_int :
      Integrable (fun ω ↦ (-c_grad) * ‖gradF (w k ω)‖ ^ 2 + c_noise) μℙ :=
    (hgrad_sq_int.const_mul (-c_grad)).add (integrable_const c_noise)
  have hint_mono := integral_mono_ae hleft_int hright_int (by
    filter_upwards [hce] with ω hω
    dsimp only [c_grad, c_noise]
    linarith)
  rw [integral_sub integrable_condExp hFw_int, integral_condExp hle,
    integral_add (hgrad_sq_int.const_mul (-c_grad)) (integrable_const c_noise),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hint_mono
  dsimp only [c_grad, c_noise] at hint_mono
  linarith

end Lemma2

end Papers.arxiv_2508_07142
