module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufeng Yang, Yi Zhou, Zhaosong Lu, "Nested
   Stochastic Algorithm for Generalized Sinkhorn distance-Regularized Distributionally Robust
   Optimization", arXiv:2503.22923v2, https://arxiv.org/abs/2503.22923v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22923.InnerSGD

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Moments.SampleMean
import TauCeti.Probability.Moments.Variance

/-!
# Outer Stochastic Gradient Variance Decomposition and Second-Moment Bounds

Conditional $\xi$-variance, joint $(\zeta, \hat{\eta})$-variance, and second-moment bounds for
the outer mini-batch gradient estimator $\hat{g}_t^B$ (Lemma `\ref{thm: boundedmoment3}` in
`arXiv:2503.22923v2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_22923.outerNoiseXi`, `Papers.arxiv_2503_22923.outerNoiseZeta`,
  `Papers.arxiv_2503_22923.outerNoiseConst`: exact variance constants $R_{1,\xi}$,
  $R_{1,\zeta}$, and $R_1 = R_{1,\xi} + R_{1,\zeta}$.
* `Papers.arxiv_2503_22923.outerGradSample_var_xi_le`,
  `Papers.arxiv_2503_22923.outerGradExact_var_zeta_le`: conditional $\xi$-variance and
  joint $(\zeta, \hat{\eta})$-variance bounds.
* `Papers.arxiv_2503_22923.outerMiniBatchGrad_second_moment_le_repaired`,
  `Papers.arxiv_2503_22923.outerGradSample_second_moment_le`: repaired general-$B$ second-moment
  bound and exact $B = 1$ specialization of Lemma `\ref{thm: boundedmoment3}`.

## Source correspondence

From `main.tex` (`arXiv:2503.22923v2`):

* Lemma `\ref{thm: boundedmoment3}` (`\eqref{bounded var1-1}`, Appendix L Eq.
  `\eqref{5th_bound_of_var}`, `\eqref{6th_bound_of_var}`): `outerNoiseConst`,
  `outerGradSample_var_xi_le`, `outerGradExact_var_zeta_le`,
  `outerMiniBatchGrad_second_moment_le_repaired`, `outerGradSample_second_moment_le`.

## Formalization Notes

In Lemma `\ref{thm: boundedmoment3}`, Eq. `\eqref{bounded var1-1}` divides the entire
$R_1 + 10\varepsilon^2$ by $B$, whereas Algorithm `\ref{alg2}` draws only a single outer sample
$\zeta \sim \mathbb{P}$ per iteration; only the conditional $\xi$-variance
$R_{1,\xi} + 8\varepsilon^2$ scales as $1/B$, while the $(\zeta, \hat{\eta})$-variance
$R_{1,\zeta} + 2\varepsilon^2$ is $B$-independent (`outerMiniBatchGrad_second_moment_le_repaired`,
with exact recovery of $R_1 + 10\varepsilon^2$ at $B = 1$ in `outerGradSample_second_moment_le`;
see `Papers/arxiv_2503_22923/Counterexamples.lean` for a counterexample when $B > 1$).
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2503_22923

/-! ### Variance constants for the outer stochastic gradient estimator -/

section OuterVarianceConstants

/-- Conditional `ξ`-variance constant `R_{1,ξ}` in the outer gradient decomposition. -/
def outerNoiseXi (G M lam beta sigma delta : ℝ) : ℝ :=
  8 * G ^ 2 + 20 * G ^ 2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * sigma ^ 2 +
    20 * G ^ 2 * M ^ 2 * beta ^ (-2 : ℤ) * delta ^ 2

/-- Definitional unfolding of `outerNoiseXi`. -/
theorem outerNoiseXi_def (G M lam beta sigma delta : ℝ) :
    outerNoiseXi G M lam beta sigma delta =
      8 * G ^ 2 + 20 * G ^ 2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * sigma ^ 2 +
        20 * G ^ 2 * M ^ 2 * beta ^ (-2 : ℤ) * delta ^ 2 := by rfl

/-- Joint `(ζ, η̂)`-variance constant `R_{1,ζ}` in the outer gradient decomposition. -/
def outerNoiseZeta (G M lam beta sigma delta : ℝ) : ℝ :=
  4 * G ^ 2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * sigma ^ 2 +
    4 * G ^ 2 * M ^ 2 * beta ^ (-2 : ℤ) * delta ^ 2

/-- Definitional unfolding of `outerNoiseZeta`. -/
theorem outerNoiseZeta_def (G M lam beta sigma delta : ℝ) :
    outerNoiseZeta G M lam beta sigma delta =
      4 * G ^ 2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * sigma ^ 2 +
        4 * G ^ 2 * M ^ 2 * beta ^ (-2 : ℤ) * delta ^ 2 := by rfl

/-- Total outer variance constant `R_1 = R_{1,ξ} + R_{1,ζ}` for the outer gradient estimator. -/
def outerNoiseConst (G M lam beta sigma delta : ℝ) : ℝ :=
  8 * G ^ 2 + 24 * G ^ 2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * sigma ^ 2 +
    24 * G ^ 2 * M ^ 2 * beta ^ (-2 : ℤ) * delta ^ 2

/-- Definitional unfolding of `outerNoiseConst`. -/
theorem outerNoiseConst_def (G M lam beta sigma delta : ℝ) :
    outerNoiseConst G M lam beta sigma delta =
      8 * G ^ 2 + 24 * G ^ 2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * sigma ^ 2 +
        24 * G ^ 2 * M ^ 2 * beta ^ (-2 : ℤ) * delta ^ 2 := by rfl

/-- Additive decomposition `R_{1,ξ} + R_{1,ζ} = R_1`. -/
theorem outerNoiseXi_add_outerNoiseZeta (G M lam beta sigma delta : ℝ) :
    outerNoiseXi G M lam beta sigma delta + outerNoiseZeta G M lam beta sigma delta =
      outerNoiseConst G M lam beta sigma delta := by
  rw [outerNoiseXi_def, outerNoiseZeta_def, outerNoiseConst_def]
  ring

end OuterVarianceConstants

/-! ### Conditional `ξ`-variance, joint `(ζ, η̂)`-variance, and second-moment bounds -/

section OuterSecondMoment

variable {E Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {P ν : Measure Ω} {μ_eta : Measure Ω'}
  {lam beta G L M sigma delta : ℝ} {ell : E → Ω → ℝ} {gradEll : E → Ω → E}
  {c : Ω → Ω → ℝ} {fStar fStarDeriv : ℝ → ℝ}

private lemma zpow_mul_lam_sq {lam beta : ℝ} (hl : lam ≠ 0) (hb : beta ≠ 0) :
    (lam * beta) ^ (-2 : ℤ) * lam ^ 2 = beta ^ (-2 : ℤ) := by
  rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
  field_simp

private lemma memLp_outerGradSample [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c) (x : E) (ζ : Ω) (η : ℝ) :
    MemLp (fun ξ ↦ outerGradSample lam beta ell gradEll c fStarDeriv x ζ ξ η) 2 ν := by
  obtain ⟨_, _, hL, hf, _, _, _, _⟩ := assumption1_iff.1 hA1
  have hG := (hasLipschitzSmoothLoss_iff.1 hL).1
  have hnonneg := (hasSmoothMonotoneConj_iff.1 hf).2.2.2.2
  have hms := memLp_innerGradSample hA1 hA2 x ζ η
  have hint := integrable_outerGradSample hA1 x ζ η
  refine (((memLp_const (1 : ℝ)).add hms.norm).const_mul G).mono' hint.aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
  rw [outerGradSample_def]
  have h1 : ‖fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)) • gradEll x ξ‖ ≤
      fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)) * G := by
    rw [norm_smul, Real.norm_of_nonneg (hnonneg _)]
    exact mul_le_mul_of_nonneg_left (norm_gradEll_le hL x ξ) (hnonneg _)
  have h2 : fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)) ≤
      1 + |innerGradSample lam beta ell c fStarDeriv x ζ ξ η| := by
    rw [innerGradSample_def]
    linarith [neg_le_abs (1 - fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)))]
  nlinarith [hnonneg ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)), hG.le]

private lemma outerGradSample_diff_norm_sq_le
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (x : E) (ζ ξ₁ ξ₂ : Ω) (η : ℝ) :
    ‖outerGradSample lam beta ell gradEll c fStarDeriv x ζ ξ₁ η -
        outerGradSample lam beta ell gradEll c fStarDeriv x ζ ξ₂ η‖ ^ 2 ≤
      8 * G ^ 2 * fStarDeriv ((ell x ξ₁ - lam * c ζ ξ₁ - η) / (lam * beta)) ^ 2 +
        4 * G ^ 2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) *
          ((ell x ξ₁ - ell x ξ₂) ^ 2 + lam ^ 2 * (c ζ ξ₁ - c ζ ξ₂) ^ 2) := by
  obtain ⟨hl, hb, hL, hf, _⟩ := assumption1_iff.1 hA1
  have hG := (hasLipschitzSmoothLoss_iff.1 hL).1
  have hM := (hasSmoothMonotoneConj_iff.1 hf).1
  have hnonneg := (hasSmoothMonotoneConj_iff.1 hf).2.2.2.2
  let w₁ := fStarDeriv ((ell x ξ₁ - lam * c ζ ξ₁ - η) / (lam * beta))
  let w₂ := fStarDeriv ((ell x ξ₂ - lam * c ζ ξ₂ - η) / (lam * beta))
  have hsplit : outerGradSample lam beta ell gradEll c fStarDeriv x ζ ξ₁ η -
      outerGradSample lam beta ell gradEll c fStarDeriv x ζ ξ₂ η =
      w₁ • (gradEll x ξ₁ - gradEll x ξ₂) + (w₁ - w₂) • gradEll x ξ₂ := by
    simp only [outerGradSample_def, w₁, w₂, smul_sub, sub_smul]
    abel
  have ht1 : ‖w₁ • (gradEll x ξ₁ - gradEll x ξ₂)‖ ≤ 2 * G * w₁ := by
    rw [norm_smul, Real.norm_of_nonneg (hnonneg _)]
    have hg12 : ‖gradEll x ξ₁ - gradEll x ξ₂‖ ≤ 2 * G := by
      linarith [norm_sub_le (gradEll x ξ₁) (gradEll x ξ₂),
        norm_gradEll_le hL x ξ₁, norm_gradEll_le hL x ξ₂]
    nlinarith [hnonneg ((ell x ξ₁ - lam * c ζ ξ₁ - η) / (lam * beta))]
  let a := (ell x ξ₁ - ell x ξ₂) - lam * (c ζ ξ₁ - c ζ ξ₂)
  have hLip := (hasSmoothMonotoneConj_iff.1 hf).2.2.2.1
    ((ell x ξ₁ - lam * c ζ ξ₁ - η) / (lam * beta))
    ((ell x ξ₂ - lam * c ζ ξ₂ - η) / (lam * beta))
  rw [show (ell x ξ₁ - lam * c ζ ξ₁ - η) / (lam * beta) -
        (ell x ξ₂ - lam * c ζ ξ₂ - η) / (lam * beta) = a / (lam * beta) by
      dsimp [a]; ring,
    abs_div, abs_of_pos (mul_pos hl hb)] at hLip
  have ht2 : ‖(w₁ - w₂) • gradEll x ξ₂‖ ≤ G * M * (lam * beta)⁻¹ * |a| := by
    rw [norm_smul, Real.norm_eq_abs]
    have hmul := mul_le_mul hLip (norm_gradEll_le hL x ξ₂) (norm_nonneg _) (by positivity)
    linarith [show M * (|a| / (lam * beta)) * G = G * M * (lam * beta)⁻¹ * |a| by ring]
  have htri : ‖outerGradSample lam beta ell gradEll c fStarDeriv x ζ ξ₁ η -
      outerGradSample lam beta ell gradEll c fStarDeriv x ζ ξ₂ η‖ ≤
      2 * G * w₁ + G * M * (lam * beta)⁻¹ * |a| := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
  have hsq : ‖outerGradSample lam beta ell gradEll c fStarDeriv x ζ ξ₁ η -
      outerGradSample lam beta ell gradEll c fStarDeriv x ζ ξ₂ η‖ ^ 2 ≤
      2 * (2 * G * w₁) ^ 2 + 2 * (G * M * (lam * beta)⁻¹ * |a|) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    linarith [sq_nonneg (2 * G * w₁ - G * M * (lam * beta)⁻¹ * |a|)]
  have h2ab : a ^ 2 ≤ 2 * ((ell x ξ₁ - ell x ξ₂) ^ 2 + lam ^ 2 * (c ζ ξ₁ - c ζ ξ₂) ^ 2) := by
    dsimp [a]
    linarith [sq_nonneg ((ell x ξ₁ - ell x ξ₂) + lam * (c ζ ξ₁ - c ζ ξ₂))]
  have hterm1 : 2 * (2 * G * w₁) ^ 2 = 8 * G ^ 2 * w₁ ^ 2 := by ring
  have hterm2 : 2 * (G * M * (lam * beta)⁻¹ * |a|) ^ 2 ≤
      4 * G ^ 2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) *
        ((ell x ξ₁ - ell x ξ₂) ^ 2 + lam ^ 2 * (c ζ ξ₁ - c ζ ξ₂) ^ 2) := by
    rw [mul_pow, sq_abs]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h2ab (sq_nonneg _)) zero_le_two).trans_eq ?_
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, mul_pow, inv_pow]
    ring
  linarith

private lemma integrable_fStarDeriv_sq
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c) (x : E) (ζ : Ω) (η : ℝ) [IsProbabilityMeasure ν] :
    Integrable (fun ξ ↦ fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)) ^ 2) ν := by
  have hms := memLp_innerGradSample hA1 hA2 x ζ η
  have hsq_s := (memLp_two_iff_integrable_sq_norm hms.aestronglyMeasurable).1 hms
  simp only [Real.norm_eq_abs, sq_abs] at hsq_s
  have hintF' := (assumption1_iff.1 hA1).2.2.2.2.2.1 x ζ η
  have hdom : Integrable
      (fun ξ ↦ 2 + 2 * innerGradSample lam beta ell c fStarDeriv x ζ ξ η ^ 2) ν :=
    (integrable_const (2 : ℝ)).add (hsq_s.const_mul 2)
  exact hdom.mono' ((hintF'.aestronglyMeasurable).pow 2) (Eventually.of_forall fun ξ ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _), innerGradSample_def]
    linarith [sq_nonneg (fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)) - 2)])

private lemma integral_fStarDeriv_sq_le [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c) (x : E) (ζ : Ω) (η : ℝ) :
    ∫ ξ, fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)) ^ 2 ∂ν ≤
      2 + 2 * (2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2) +
        innerGradExact ν lam beta ell c fStarDeriv x ζ η ^ 2) := by
  have hms := memLp_innerGradSample hA1 hA2 x ζ η
  have hsq_s := (memLp_two_iff_integrable_sq_norm hms.aestronglyMeasurable).1 hms
  simp only [Real.norm_eq_abs, sq_abs] at hsq_s
  have hw_int := integrable_fStarDeriv_sq hA1 hA2 x ζ η
  have hdom : Integrable
      (fun ξ ↦ 2 + 2 * innerGradSample lam beta ell c fStarDeriv x ζ ξ η ^ 2) ν :=
    (integrable_const (2 : ℝ)).add (hsq_s.const_mul 2)
  have hmono := integral_mono hw_int hdom fun ξ ↦ by
    dsimp only [Pi.add_apply]
    rw [innerGradSample_def]
    linarith [sq_nonneg (fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)) - 2)]
  rw [integral_add (integrable_const _) (hsq_s.const_mul 2), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hmono
  linarith [innerGradSample_second_moment_le hA1 hA2 x ζ η]

/-- Conditional `ξ`-variance bound for `outerGradSample` at any `(x, ζ, η)`. -/
theorem outerGradSample_var_xi_le [IsProbabilityMeasure ν] [CompleteSpace E]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c) (x : E) (ζ : Ω) (η : ℝ) :
    ∫ ξ, ‖outerGradSample lam beta ell gradEll c fStarDeriv x ζ ξ η -
        outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ η‖ ^ 2 ∂ν ≤
      outerNoiseXi G M lam beta sigma delta +
        8 * G ^ 2 * innerGradExact ν lam beta ell c fStarDeriv x ζ η ^ 2 := by
  obtain ⟨hl, hb, hL, _⟩ := assumption1_iff.1 hA1
  have hG := (hasLipschitzSmoothLoss_iff.1 hL).1
  have hmem := memLp_outerGradSample hA1 hA2 x ζ η
  have hA2' := assumption2_iff.1 hA2
  have hsq : ∀ {f : Ω → ℝ}, MemLp f 2 ν →
      Integrable (fun z : Ω × Ω ↦ (f z.1 - f z.2) ^ 2) (ν.prod ν) := fun hf ↦ by
    simpa [Real.norm_eq_abs, sq_abs] using hf.integrable_norm_sub_sq_prod
  have hint_ell := hsq (hA2'.2.2.1 x).1
  have hint_c := hsq (hA2'.2.2.2.1 ζ).1
  have hw_sq_int : Integrable
      (fun z : Ω × Ω ↦ fStarDeriv ((ell x z.1 - lam * c ζ z.1 - η) / (lam * beta)) ^ 2)
      (ν.prod ν) := by
    simpa using MeasureTheory.Integrable.mul_prod
      (integrable_fStarDeriv_sq hA1 hA2 x ζ η) (integrable_const (1 : ℝ))
  let Cξ := 4 * G ^ 2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ)
  have hint_ub := integral_mono hmem.integrable_norm_sub_sq_prod
    ((hw_sq_int.const_mul (8 * G ^ 2)).add
      ((hint_ell.add (hint_c.const_mul (lam ^ 2))).const_mul Cξ))
    fun z ↦ outerGradSample_diff_norm_sq_le hA1 x ζ z.1 z.2 η
  dsimp only [Pi.add_apply] at hint_ub
  rw [integral_add
      (f := fun z : Ω × Ω ↦
        8 * G ^ 2 * fStarDeriv ((ell x z.1 - lam * c ζ z.1 - η) / (lam * beta)) ^ 2)
      (g := fun z : Ω × Ω ↦ Cξ * ((ell x z.1 - ell x z.2) ^ 2 + lam ^ 2 * (c ζ z.1 - c ζ z.2) ^ 2))
      (hw_sq_int.const_mul (8 * G ^ 2)) ((hint_ell.add (hint_c.const_mul (lam ^ 2))).const_mul Cξ),
    integral_const_mul, integral_const_mul,
    integral_add (f := fun z : Ω × Ω ↦ (ell x z.1 - ell x z.2) ^ 2)
      (g := fun z : Ω × Ω ↦ lam ^ 2 * (c ζ z.1 - c ζ z.2) ^ 2)
      hint_ell (hint_c.const_mul (lam ^ 2)),
    integral_const_mul, ← var_comp_hilbert hmem, ← var_comp_real (hA2'.2.2.1 x).1,
    ← var_comp_real (hA2'.2.2.2.1 ζ).1] at hint_ub
  have hw_fst : ∫ z : Ω × Ω,
      fStarDeriv ((ell x z.1 - lam * c ζ z.1 - η) / (lam * beta)) ^ 2 ∂ν.prod ν =
      ∫ ξ, fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)) ^ 2 ∂ν := by
    rw [integral_prod _ hw_sq_int]
    simp [probReal_univ]
  rw [hw_fst] at hint_ub
  have hw_le := integral_fStarDeriv_sq_le hA1 hA2 x ζ η
  have hvar_le : variance (fun ξ ↦ ell x ξ) ν + lam ^ 2 * variance (fun ξ ↦ c ζ ξ) ν ≤
      sigma ^ 2 + lam ^ 2 * delta ^ 2 :=
    add_le_add (hA2'.2.2.1 x).2 (mul_le_mul_of_nonneg_left (hA2'.2.2.2.1 ζ).2 (sq_nonneg lam))
  rw [outerNoiseXi_def, ← zpow_mul_lam_sq hl.ne' hb.ne', outerGradExact_def]
  dsimp only [Cξ] at hint_ub
  nlinarith [show 0 ≤ 8 * G ^ 2 by positivity,
    show 0 ≤ 4 * G ^ 2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) by positivity]

private lemma integrable_innerGradExact_sq_prod [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ_eta] {g : Ω → Ω' → ℝ}
    (hg_meas : AEStronglyMeasurable (fun p : Ω × Ω' ↦ g p.1 p.2) (P.prod μ_eta))
    (hg_int : ∀ ζ, Integrable (fun ω ↦ g ζ ω ^ 2) μ_eta)
    {C : ℝ} (hC : 0 ≤ C) (herr : ∀ ζ, ∫ ω, g ζ ω ^ 2 ∂μ_eta ≤ C) :
    Integrable (fun p : Ω × Ω' ↦ g p.1 p.2 ^ 2) (P.prod μ_eta) ∧
      ∫ p : Ω × Ω', g p.1 p.2 ^ 2 ∂(P.prod μ_eta) ≤ C := by
  have hm : AEStronglyMeasurable (fun p : Ω × Ω' ↦ g p.1 p.2 ^ 2) (P.prod μ_eta) :=
    hg_meas.pow 2
  have hm_enn : AEMeasurable (fun p : Ω × Ω' ↦ ENNReal.ofReal (g p.1 p.2 ^ 2)) (P.prod μ_eta) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hm.aemeasurable
  have hlin : ∫⁻ p : Ω × Ω', ENNReal.ofReal (g p.1 p.2 ^ 2) ∂(P.prod μ_eta) ≤
      ENNReal.ofReal C := by
    rw [lintegral_prod _ hm_enn]
    calc ∫⁻ ζ, ∫⁻ ω, ENNReal.ofReal (g ζ ω ^ 2) ∂μ_eta ∂P
        ≤ ∫⁻ _ : Ω, ENNReal.ofReal C ∂P := by
          refine lintegral_mono fun ζ ↦ ?_
          rw [← ofReal_integral_eq_lintegral_ofReal (hg_int ζ)
            (Eventually.of_forall fun _ ↦ sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (herr ζ)
      _ = ENNReal.ofReal C := by simp
  have hfin : HasFiniteIntegral (fun p : Ω × Ω' ↦ g p.1 p.2 ^ 2) (P.prod μ_eta) :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)).2
      (lt_of_le_of_lt hlin ENNReal.ofReal_lt_top)
  have hint : Integrable (fun p : Ω × Ω' ↦ g p.1 p.2 ^ 2) (P.prod μ_eta) := ⟨hm, hfin⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin).trans_eq (ENNReal.toReal_ofReal hC)

private lemma outerGradExact_diff_norm_sq_le [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c)
    (x : E) (ζ₁ ζ₂ : Ω) (η₁ η₂ : ℝ) :
    ‖outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ₁ η₁ -
        outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ₂ η₂‖ ^ 2 ≤
      2 * G ^ 2 *
        (2 * (2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2)) +
          innerGradExact ν lam beta ell c fStarDeriv x ζ₁ η₁ ^ 2 +
          innerGradExact ν lam beta ell c fStarDeriv x ζ₂ η₂ ^ 2) := by
  obtain ⟨_, _, hL, _⟩ := assumption1_iff.1 hA1
  have hG := (hasLipschitzSmoothLoss_iff.1 hL).1
  let s₁ := fun ξ ↦ innerGradSample lam beta ell c fStarDeriv x ζ₁ ξ η₁
  let s₂ := fun ξ ↦ innerGradSample lam beta ell c fStarDeriv x ζ₂ ξ η₂
  have hm₁ := memLp_innerGradSample hA1 hA2 x ζ₁ η₁
  have hm₂ := memLp_innerGradSample hA1 hA2 x ζ₂ η₂
  have hdiff_pt : ∀ ξ, ‖outerGradSample lam beta ell gradEll c fStarDeriv x ζ₁ ξ η₁ -
      outerGradSample lam beta ell gradEll c fStarDeriv x ζ₂ ξ η₂‖ ≤
      G * (|s₁ ξ| + |s₂ ξ|) := fun ξ ↦ by
    simp only [outerGradSample_def, ← sub_smul, norm_smul, Real.norm_eq_abs, s₁, s₂,
      innerGradSample_def]
    have habs : |fStarDeriv ((ell x ξ - lam * c ζ₁ ξ - η₁) / (lam * beta)) -
        fStarDeriv ((ell x ξ - lam * c ζ₂ ξ - η₂) / (lam * beta))| ≤
        |1 - fStarDeriv ((ell x ξ - lam * c ζ₁ ξ - η₁) / (lam * beta))| +
        |1 - fStarDeriv ((ell x ξ - lam * c ζ₂ ξ - η₂) / (lam * beta))| := by
      have h1 := abs_sub (1 - fStarDeriv ((ell x ξ - lam * c ζ₁ ξ - η₁) / (lam * beta)))
        (1 - fStarDeriv ((ell x ξ - lam * c ζ₂ ξ - η₂) / (lam * beta)))
      rw [abs_sub_comm] at h1
      simpa only [sub_sub_sub_cancel_left] using h1
    rw [mul_comm]
    exact mul_le_mul (norm_gradEll_le hL x ξ) habs (abs_nonneg _) hG.le
  have hint_o₁ := integrable_outerGradSample hA1 x ζ₁ η₁
  have hint_o₂ := integrable_outerGradSample hA1 x ζ₂ η₂
  have hnorm_le : ‖outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ₁ η₁ -
      outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ₂ η₂‖ ≤
      G * ((∫ ξ, |s₁ ξ| ∂ν) + ∫ ξ, |s₂ ξ| ∂ν) := by
    rw [outerGradExact_def, outerGradExact_def, ← integral_sub hint_o₁ hint_o₂]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdom := ((hm₁.integrable one_le_two).abs.add (hm₂.integrable one_le_two).abs).const_mul G
    refine (integral_mono (hint_o₁.sub hint_o₂).norm hdom hdiff_pt).trans_eq ?_
    dsimp only [Pi.add_apply]
    rw [integral_const_mul,
      integral_add (hm₁.integrable one_le_two).abs (hm₂.integrable one_le_two).abs]
  have hcs₁ : (∫ ξ, |s₁ ξ| ∂ν) ^ 2 ≤ ∫ ξ, s₁ ξ ^ 2 ∂ν := by
    have h1 := pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _)
      (integral_le_sqrt_integral_sq hm₁.abs) 2
    simpa only [Pi.abs_apply, sq_abs, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] using h1
  have hcs₂ : (∫ ξ, |s₂ ξ| ∂ν) ^ 2 ≤ ∫ ξ, s₂ ξ ^ 2 ∂ν := by
    have h1 := pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _)
      (integral_le_sqrt_integral_sq hm₂.abs) 2
    simpa only [Pi.abs_apply, sq_abs, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] using h1
  have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hsq2 : (G * ((∫ ξ, |s₁ ξ| ∂ν) + ∫ ξ, |s₂ ξ| ∂ν)) ^ 2 ≤
      2 * G ^ 2 * ((∫ ξ, s₁ ξ ^ 2 ∂ν) + ∫ ξ, s₂ ξ ^ 2 ∂ν) := by
    rw [mul_pow]
    nlinarith [sq_nonneg ((∫ ξ, |s₁ ξ| ∂ν) - ∫ ξ, |s₂ ξ| ∂ν), sq_nonneg G]
  have hb₁ := innerGradSample_second_moment_le hA1 hA2 x ζ₁ η₁
  have hb₂ := innerGradSample_second_moment_le hA1 hA2 x ζ₂ η₂
  nlinarith [sq_nonneg G]

/-- Joint `(ζ, η̂)`-variance bound for `outerGradExact`. -/
theorem outerGradExact_var_zeta_le [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ_eta] [CompleteSpace E]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c)
    {ε : ℝ} (x : E) {etaHat : Ω → Ω' → ℝ}
    (houter_meas : AEStronglyMeasurable
      (fun p : Ω × Ω' ↦ outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1 (etaHat p.1 p.2))
      (P.prod μ_eta))
    (hinner_meas : AEStronglyMeasurable
      (fun p : Ω × Ω' ↦ innerGradExact ν lam beta ell c fStarDeriv x p.1 (etaHat p.1 p.2))
      (P.prod μ_eta))
    (hinner_int : ∀ ζ, Integrable
      (fun ω ↦ innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat ζ ω) ^ 2) μ_eta)
    (herr : ∀ ζ, ∫ ω,
      innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat ζ ω) ^ 2 ∂μ_eta ≤ (ε / G) ^ 2) :
    let ρ := P.prod μ_eta
    ∫ p, ‖outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1 (etaHat p.1 p.2) -
        ∫ q, outerGradExact ν lam beta ell gradEll c fStarDeriv x q.1 (etaHat q.1 q.2) ∂ρ‖ ^ 2 ∂ρ ≤
      outerNoiseZeta G M lam beta sigma delta + 2 * ε ^ 2 := by
  intro ρ
  obtain ⟨hl, hb, hL, hf, _, hintF', _⟩ := assumption1_iff.1 hA1
  have hG := (hasLipschitzSmoothLoss_iff.1 hL).1
  have hnonneg := (hasSmoothMonotoneConj_iff.1 hf).2.2.2.2
  obtain ⟨hin_int, hin_le⟩ := integrable_innerGradExact_sq_prod hinner_meas hinner_int
    (sq_nonneg _) herr
  let H : Ω × Ω' → E := fun p ↦
    outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1 (etaHat p.1 p.2)
  have hH_norm : ∀ p : Ω × Ω', ‖H p‖ ≤ G * (1 + |innerGradExact ν lam beta ell c fStarDeriv x p.1
      (etaHat p.1 p.2)|) := fun p ↦ by
    dsimp only [H]
    rw [outerGradExact_def]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ ξ, ‖outerGradSample lam beta ell gradEll c fStarDeriv x p.1 ξ (etaHat p.1 p.2)‖ ≤
        G * fStarDeriv ((ell x ξ - lam * c p.1 ξ - etaHat p.1 p.2) / (lam * beta)) := fun ξ ↦ by
      rw [outerGradSample_def, norm_smul, Real.norm_of_nonneg (hnonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_gradEll_le hL x ξ) (hnonneg _)
    have hint_s := integrable_outerGradSample hA1 x p.1 (etaHat p.1 p.2)
    have hmono := integral_mono hint_s.norm ((hintF' x p.1 (etaHat p.1 p.2)).const_mul G) hpt
    rw [integral_const_mul] at hmono
    have h1 : ∫ ξ, fStarDeriv ((ell x ξ - lam * c p.1 ξ - etaHat p.1 p.2) / (lam * beta)) ∂ν ≤
        1 + |innerGradExact ν lam beta ell c fStarDeriv x p.1 (etaHat p.1 p.2)| := by
      rw [innerGradExact_def]
      linarith [neg_le_abs (1 - ∫ ξ,
        fStarDeriv ((ell x ξ - lam * c p.1 ξ - etaHat p.1 p.2) / (lam * beta)) ∂ν)]
    nlinarith
  have hH_mem : MemLp H 2 ρ := by
    refine (memLp_two_iff_integrable_sq_norm houter_meas).2 ?_
    refine (((integrable_const (1 : ℝ)).add hin_int).const_mul (2 * G ^ 2)).mono'
      (houter_meas.norm.pow 2) (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hH_norm p) 2
    nlinarith [sq_nonneg (1 - |innerGradExact ν lam beta ell c fStarDeriv x p.1 (etaHat p.1 p.2)|),
      sq_abs (innerGradExact ν lam beta ell c fStarDeriv x p.1 (etaHat p.1 p.2))]
  let R2 := 2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2)
  have hin₁ : Integrable
      (fun z : (Ω × Ω') × (Ω × Ω') ↦
        innerGradExact ν lam beta ell c fStarDeriv x z.1.1 (etaHat z.1.1 z.1.2) ^ 2)
      (ρ.prod ρ) := by
    simpa using MeasureTheory.Integrable.mul_prod hin_int (integrable_const (1 : ℝ))
  have hin₂ : Integrable
      (fun z : (Ω × Ω') × (Ω × Ω') ↦
        innerGradExact ν lam beta ell c fStarDeriv x z.2.1 (etaHat z.2.1 z.2.2) ^ 2)
      (ρ.prod ρ) := by
    simpa using MeasureTheory.Integrable.mul_prod (integrable_const (1 : ℝ)) hin_int
  have hdom := (((integrable_const (2 * R2)).add hin₁).add hin₂).const_mul (2 * G ^ 2)
  have hint_ub := integral_mono hH_mem.integrable_norm_sub_sq_prod hdom fun z ↦
    outerGradExact_diff_norm_sq_le hA1 hA2 x z.1.1 z.2.1 (etaHat z.1.1 z.1.2) (etaHat z.2.1 z.2.2)
  dsimp only [Pi.add_apply] at hint_ub
  rw [← var_comp_hilbert hH_mem, integral_const_mul,
    integral_add
      (f := fun z : (Ω × Ω') × (Ω × Ω') ↦
        2 * R2 + innerGradExact ν lam beta ell c fStarDeriv x z.1.1 (etaHat z.1.1 z.1.2) ^ 2)
      (g := fun z : (Ω × Ω') × (Ω × Ω') ↦
        innerGradExact ν lam beta ell c fStarDeriv x z.2.1 (etaHat z.2.1 z.2.2) ^ 2)
      ((integrable_const _).add hin₁) hin₂,
    integral_add (f := fun _ : (Ω × Ω') × (Ω × Ω') ↦ 2 * R2)
      (g := fun z : (Ω × Ω') × (Ω × Ω') ↦
        innerGradExact ν lam beta ell c fStarDeriv x z.1.1 (etaHat z.1.1 z.1.2) ^ 2)
      (integrable_const _) hin₁,
    integral_const, probReal_univ, one_smul] at hint_ub
  have heq₁ : ∫ z : (Ω × Ω') × (Ω × Ω'),
      innerGradExact ν lam beta ell c fStarDeriv x z.1.1 (etaHat z.1.1 z.1.2) ^ 2 ∂ρ.prod ρ =
      ∫ p : Ω × Ω', innerGradExact ν lam beta ell c fStarDeriv x p.1 (etaHat p.1 p.2) ^ 2 ∂ρ := by
    rw [integral_prod _ hin₁]
    simp [probReal_univ]
  have heq₂ : ∫ z : (Ω × Ω') × (Ω × Ω'),
      innerGradExact ν lam beta ell c fStarDeriv x z.2.1 (etaHat z.2.1 z.2.2) ^ 2 ∂ρ.prod ρ =
      ∫ p : Ω × Ω', innerGradExact ν lam beta ell c fStarDeriv x p.1 (etaHat p.1 p.2) ^ 2 ∂ρ := by
    rw [integral_prod _ hin₂]
    simp [probReal_univ]
  rw [heq₁, heq₂] at hint_ub
  have hGne : G ≠ 0 := hG.ne'
  have hGeps : 2 * G ^ 2 * (ε / G) ^ 2 = 2 * ε ^ 2 := by field_simp
  rw [outerNoiseZeta_def, ← zpow_mul_lam_sq hl.ne' hb.ne']
  dsimp only [R2] at hint_ub
  nlinarith [sq_nonneg G]

private lemma outerMiniBatchGrad_cond_second_moment_le [IsProbabilityMeasure ν] [CompleteSpace E]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c) (x : E) (ζ : Ω) (η : ℝ)
    {B : ℕ} (hB : 0 < B) :
    ∫ ξs, ‖outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x ζ η ξs‖ ^ 2
        ∂innerBatchMeasure ν B ≤
      (outerNoiseXi G M lam beta sigma delta +
        8 * G ^ 2 * innerGradExact ν lam beta ell c fStarDeriv x ζ η ^ 2) / B +
        ‖outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ η‖ ^ 2 := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  rw [innerBatchMeasure_def]
  let μ : Measure (Fin B → Ω) := Measure.pi (fun _ ↦ ν)
  have : Nonempty (Fin B) := Fin.pos_iff_nonempty.1 hB
  let X : Fin B → (Fin B → Ω) → E := fun i ξs ↦
    outerGradSample lam beta ell gradEll c fStarDeriv x ζ (ξs i) η
  let oGE := outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ η
  let oMBG : (Fin B → Ω) → E := outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x ζ η
  have hmem_s := memLp_outerGradSample hA1 hA2 x ζ η
  have hint_s := integrable_outerGradSample hA1 x ζ η
  have hX_mem : ∀ i : Fin B, MemLp (X i) 2 μ := fun i ↦
    hmem_s.comp_measurePreserving (measurePreserving_eval (fun _ : Fin B ↦ ν) i)
  have hX_mean : ∀ i : Fin B, μ[X i] = oGE := fun i ↦ by
    change ∫ ξs, outerGradSample lam beta ell gradEll c fStarDeriv x ζ (ξs i) η ∂μ = oGE
    dsimp only [oGE]
    rw [integral_comp_eval (μ := fun _ : Fin B ↦ ν) hint_s.aestronglyMeasurable, outerGradExact_def]
  have hfm := TauCeti.integral_norm_finiteMean_sub_sq_le_of_forall_le hX_mem hX_mean
    (fun _ _ hij ↦ (iIndepFun_pi fun _ ↦ hint_s.aestronglyMeasurable.aemeasurable).indepFun hij)
    fun i ↦ by
      have hmsq : Integrable
          (fun ξ ↦ ‖outerGradSample lam beta ell gradEll c fStarDeriv x ζ ξ η - oGE‖ ^ 2) ν :=
        (hmem_s.sub (memLp_const _)).norm.integrable_sq
      dsimp only [X]
      rw [integral_comp_eval (μ := fun _ : Fin B ↦ ν) hmsq.aestronglyMeasurable]
  rw [Fintype.card_fin] at hfm
  have hmb_pt : ∀ ξs : Fin B → Ω, oMBG ξs = finiteMean ℝ (X · ξs) := fun ξs ↦ by
    dsimp only [oMBG, X]
    rw [outerMiniBatchGrad_def, finiteMean_eq_inv_smul_sum, Fintype.card_fin]
  have hmb_mem : MemLp oMBG 2 μ :=
    ((memLp_finsetSum' Finset.univ fun i _ ↦ hX_mem i).const_smul
      (Fintype.card (Fin B) : ℝ)⁻¹).ae_eq
      (Eventually.of_forall fun ξs ↦ by simp [hmb_pt ξs, finiteMean_eq_inv_smul_sum])
  have hmb_mean : ∫ ξs, oMBG ξs ∂μ = oGE := by
    simp_rw [hmb_pt, finiteMean_eq_inv_smul_sum]
    rw [integral_smul, integral_finsetSum Finset.univ fun i _ ↦ (hX_mem i).integrable one_le_two]
    simp only [hX_mean, Finset.sum_const, Finset.card_fin, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    have hne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hB.ne'
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hsq := (memLp_two_iff_integrable_sq_norm hmb_mem.aestronglyMeasurable).1 hmb_mem
  have hin : Integrable (fun ξs ↦ 2 * ⟪oMBG ξs, oGE⟫) μ :=
    (((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).flip oGE).integrable_comp
      (hmb_mem.integrable one_le_two)).const_mul 2
  have hexp : ∫ ξs, ‖oMBG ξs - oGE‖ ^ 2 ∂μ = (∫ ξs, ‖oMBG ξs‖ ^ 2 ∂μ) - ‖oGE‖ ^ 2 := by
    have hsub_int : Integrable (fun ξs ↦ ‖oMBG ξs‖ ^ 2 - 2 * ⟪oMBG ξs, oGE⟫) μ := hsq.sub hin
    rw [show (fun ξs ↦ ‖oMBG ξs - oGE‖ ^ 2) = fun ξs ↦
          (‖oMBG ξs‖ ^ 2 - 2 * ⟪oMBG ξs, oGE⟫) + ‖oGE‖ ^ 2 by
        ext ξs; rw [norm_sub_sq_real],
      integral_add (f := fun ξs ↦ ‖oMBG ξs‖ ^ 2 - 2 * ⟪oMBG ξs, oGE⟫)
        (g := fun _ ↦ ‖oGE‖ ^ 2) hsub_int (integrable_const _),
      integral_sub (f := fun ξs ↦ ‖oMBG ξs‖ ^ 2) (g := fun ξs ↦ 2 * ⟪oMBG ξs, oGE⟫) hsq hin,
      integral_const_mul,
      show (fun ξs ↦ ⟪oMBG ξs, oGE⟫) = fun ξs ↦ ⟪oGE, oMBG ξs⟫ by
        ext ξs; exact real_inner_comm _ _,
      integral_inner (hmb_mem.integrable one_le_two), hmb_mean, real_inner_self_eq_norm_sq,
      integral_const, probReal_univ, one_smul]
    ring
  have hdiv_le :
      (∫ ξs, ‖outerGradSample lam beta ell gradEll c fStarDeriv x ζ ξs η - oGE‖ ^ 2 ∂ν) / B ≤
        (outerNoiseXi G M lam beta sigma delta +
          8 * G ^ 2 * innerGradExact ν lam beta ell c fStarDeriv x ζ η ^ 2) / B :=
    div_le_div_of_nonneg_right (outerGradSample_var_xi_le hA1 hA2 x ζ η) (Nat.cast_nonneg B)
  have hgoal_eq : ∫ ξs, ‖oMBG ξs‖ ^ 2 ∂μ = ∫ ξs, ‖finiteMean ℝ (X · ξs)‖ ^ 2 ∂μ := by
    simp_rw [hmb_pt]
  simp_rw [hmb_pt] at hexp hfm
  linarith

/-- Repaired second-moment bound for the outer mini-batch gradient estimator for arbitrary batch
size `B ≥ 1`: only the conditional `ξ`-variance `R_{1,ξ} + 8 ε^2` scales as `1/B`, while the
`(ζ, η̂)`-variance `R_{1,ζ} + 2 ε^2` remains `B`-independent. -/
theorem outerMiniBatchGrad_second_moment_le_repaired [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ_eta] [CompleteSpace E]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c)
    {ε : ℝ} (x : E) {etaHat : Ω → Ω' → ℝ} {B : ℕ} (hB : 0 < B)
    (hmb_meas : AEStronglyMeasurable (fun w : (Ω × Ω') × (Fin B → Ω) ↦
      outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x w.1.1 (etaHat w.1.1 w.1.2) w.2)
      ((P.prod μ_eta).prod (innerBatchMeasure ν B)))
    (houter_meas : AEStronglyMeasurable
      (fun p : Ω × Ω' ↦ outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1 (etaHat p.1 p.2))
      (P.prod μ_eta))
    (hinner_meas : AEStronglyMeasurable
      (fun p : Ω × Ω' ↦ innerGradExact ν lam beta ell c fStarDeriv x p.1 (etaHat p.1 p.2))
      (P.prod μ_eta))
    (hinner_int : ∀ ζ, Integrable
      (fun ω ↦ innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat ζ ω) ^ 2) μ_eta)
    (herr : ∀ ζ, ∫ ω,
      innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat ζ ω) ^ 2 ∂μ_eta ≤ (ε / G) ^ 2) :
    let ρ := P.prod μ_eta
    ∫ w : (Ω × Ω') × (Fin B → Ω),
        ‖outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x w.1.1 (etaHat w.1.1 w.1.2) w.2‖ ^ 2
        ∂(ρ.prod (innerBatchMeasure ν B)) ≤
      (outerNoiseXi G M lam beta sigma delta + 8 * ε ^ 2) / B +
        (outerNoiseZeta G M lam beta sigma delta + 2 * ε ^ 2) +
        ‖∫ p, outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1
          (etaHat p.1 p.2) ∂ρ‖ ^ 2 := by
  intro ρ
  obtain ⟨hl, hb, hL, hf, _, hintF', _⟩ := assumption1_iff.1 hA1
  have hG := (hasLipschitzSmoothLoss_iff.1 hL).1
  have hM := (hasSmoothMonotoneConj_iff.1 hf).1
  have hnonneg := (hasSmoothMonotoneConj_iff.1 hf).2.2.2.2
  obtain ⟨hsig, hdel, _⟩ := assumption2_iff.1 hA2
  obtain ⟨hin_int, hin_le⟩ := integrable_innerGradExact_sq_prod hinner_meas hinner_int
    (sq_nonneg _) herr
  let H : Ω × Ω' → E := fun p ↦
    outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1 (etaHat p.1 p.2)
  have hH_norm : ∀ p : Ω × Ω', ‖H p‖ ≤ G * (1 + |innerGradExact ν lam beta ell c fStarDeriv x p.1
      (etaHat p.1 p.2)|) := fun p ↦ by
    dsimp only [H]
    rw [outerGradExact_def]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ ξ, ‖outerGradSample lam beta ell gradEll c fStarDeriv x p.1 ξ (etaHat p.1 p.2)‖ ≤
        G * fStarDeriv ((ell x ξ - lam * c p.1 ξ - etaHat p.1 p.2) / (lam * beta)) := fun ξ ↦ by
      rw [outerGradSample_def, norm_smul, Real.norm_of_nonneg (hnonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_gradEll_le hL x ξ) (hnonneg _)
    have hint_s := integrable_outerGradSample hA1 x p.1 (etaHat p.1 p.2)
    have hmono := integral_mono hint_s.norm ((hintF' x p.1 (etaHat p.1 p.2)).const_mul G) hpt
    rw [integral_const_mul] at hmono
    have h1 : ∫ ξ, fStarDeriv ((ell x ξ - lam * c p.1 ξ - etaHat p.1 p.2) / (lam * beta)) ∂ν ≤
        1 + |innerGradExact ν lam beta ell c fStarDeriv x p.1 (etaHat p.1 p.2)| := by
      rw [innerGradExact_def]
      linarith [neg_le_abs (1 - ∫ ξ,
        fStarDeriv ((ell x ξ - lam * c p.1 ξ - etaHat p.1 p.2) / (lam * beta)) ∂ν)]
    nlinarith
  have hH_mem : MemLp H 2 ρ := by
    refine (memLp_two_iff_integrable_sq_norm houter_meas).2 ?_
    refine (((integrable_const (1 : ℝ)).add hin_int).const_mul (2 * G ^ 2)).mono'
      (houter_meas.norm.pow 2) (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hH_norm p) 2
    nlinarith [sq_nonneg (1 - |innerGradExact ν lam beta ell c fStarDeriv x p.1 (etaHat p.1 p.2)|),
      sq_abs (innerGradExact ν lam beta ell c fStarDeriv x p.1 (etaHat p.1 p.2))]
  have hH_sq_int := (memLp_two_iff_integrable_sq_norm houter_meas).1 hH_mem
  let Rξ := outerNoiseXi G M lam beta sigma delta
  let f1 : Ω × Ω' → ℝ := fun p ↦
    (Rξ + 8 * G ^ 2 * innerGradExact ν lam beta ell c fStarDeriv x p.1 (etaHat p.1 p.2) ^ 2) / B
  have hf1_int : Integrable f1 ρ :=
    ((integrable_const Rξ).add (hin_int.const_mul (8 * G ^ 2))).div_const B
  have hdom_p : Integrable (fun p : Ω × Ω' ↦ f1 p + ‖H p‖ ^ 2) ρ := hf1_int.add hH_sq_int
  have hmb_int : Integrable (fun w : (Ω × Ω') × (Fin B → Ω) ↦
      ‖outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x w.1.1 (etaHat w.1.1 w.1.2) w.2‖ ^ 2)
      (ρ.prod (innerBatchMeasure ν B)) := by
    have hm_sq : AEStronglyMeasurable (fun w : (Ω × Ω') × (Fin B → Ω) ↦
        ‖outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x w.1.1
          (etaHat w.1.1 w.1.2) w.2‖ ^ 2)
        (ρ.prod (innerBatchMeasure ν B)) := hmb_meas.norm.pow 2
    have hcond_int : ∀ p : Ω × Ω', Integrable (fun ξs : Fin B → Ω ↦
        ‖outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x p.1
          (etaHat p.1 p.2) ξs‖ ^ 2)
        (innerBatchMeasure ν B) := fun p ↦ by
      rw [innerBatchMeasure_def]
      have hX_mem : ∀ i : Fin B, MemLp (fun ξs : Fin B → Ω ↦
          outerGradSample lam beta ell gradEll c fStarDeriv x p.1 (ξs i)
            (etaHat p.1 p.2)) 2 (Measure.pi (fun _ : Fin B ↦ ν)) := fun i ↦
        (memLp_outerGradSample hA1 hA2 x p.1 (etaHat p.1 p.2)).comp_measurePreserving
          (measurePreserving_eval (fun _ : Fin B ↦ ν) i)
      have hmb_mem : MemLp (fun ξs : Fin B → Ω ↦
          outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x p.1
            (etaHat p.1 p.2) ξs) 2 (Measure.pi (fun _ : Fin B ↦ ν)) :=
        ((memLp_finsetSum' Finset.univ fun i _ ↦ hX_mem i).const_smul (B : ℝ)⁻¹).ae_eq
          (Eventually.of_forall fun ξs ↦ by simp [outerMiniBatchGrad_def])
      exact (memLp_two_iff_integrable_sq_norm hmb_mem.aestronglyMeasurable).1 hmb_mem
    have hlin : ∫⁻ w : (Ω × Ω') × (Fin B → Ω),
        ENNReal.ofReal (‖outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x w.1.1
          (etaHat w.1.1 w.1.2) w.2‖ ^ 2)
        ∂(ρ.prod (innerBatchMeasure ν B)) < ⊤ := by
      have hm_enn : AEMeasurable (fun w : (Ω × Ω') × (Fin B → Ω) ↦
          ENNReal.ofReal (‖outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x w.1.1
            (etaHat w.1.1 w.1.2) w.2‖ ^ 2))
          (ρ.prod (innerBatchMeasure ν B)) :=
        ENNReal.measurable_ofReal.comp_aemeasurable hm_sq.aemeasurable
      rw [lintegral_prod _ hm_enn]
      have hle_p : ∀ p : Ω × Ω', ∫⁻ ξs : Fin B → Ω,
          ENNReal.ofReal (‖outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x p.1
            (etaHat p.1 p.2) ξs‖ ^ 2) ∂innerBatchMeasure ν B ≤
          ENNReal.ofReal (f1 p + ‖H p‖ ^ 2) := fun p ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (hcond_int p)
          (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal
          (outerMiniBatchGrad_cond_second_moment_le hA1 hA2 x p.1 (etaHat p.1 p.2) hB)
      have hdom_enn : ∫⁻ p : Ω × Ω', ENNReal.ofReal (f1 p + ‖H p‖ ^ 2) ∂ρ < ⊤ :=
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p ↦ by
          dsimp only [f1, Rξ]
          rw [outerNoiseXi_def]
          positivity)).1 hdom_p.hasFiniteIntegral
      exact lt_of_le_of_lt (lintegral_mono hle_p) hdom_enn
    exact ⟨hm_sq, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)).2 hlin⟩
  have hstep1 : ∫ w : (Ω × Ω') × (Fin B → Ω),
      ‖outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x w.1.1 (etaHat w.1.1 w.1.2) w.2‖ ^ 2
      ∂(ρ.prod (innerBatchMeasure ν B)) ≤
      (Rξ + 8 * ε ^ 2) / B + ∫ p, ‖H p‖ ^ 2 ∂ρ := by
    rw [integral_prod _ hmb_int]
    have hmono := integral_mono hmb_int.integral_prod_left hdom_p fun p ↦
      outerMiniBatchGrad_cond_second_moment_le hA1 hA2 x p.1 (etaHat p.1 p.2) hB
    rw [integral_add (f := f1) (g := fun p ↦ ‖H p‖ ^ 2) hf1_int hH_sq_int] at hmono
    have hf1_eq : ∫ p, f1 p ∂ρ =
        (Rξ + 8 * G ^ 2 * ∫ p, innerGradExact ν lam beta ell c fStarDeriv x p.1
          (etaHat p.1 p.2) ^ 2 ∂ρ) / B := by
      dsimp only [f1]
      rw [integral_div,
        integral_add (f := fun _ : Ω × Ω' ↦ Rξ)
          (g := fun p : Ω × Ω' ↦ 8 * G ^ 2 * innerGradExact ν lam beta ell c fStarDeriv x p.1
            (etaHat p.1 p.2) ^ 2)
          (integrable_const _) (hin_int.const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul]
    rw [hf1_eq] at hmono
    have hGne : G ≠ 0 := hG.ne'
    have hGeps : 8 * G ^ 2 * (ε / G) ^ 2 = 8 * ε ^ 2 := by field_simp
    have hB_nn : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    have hdiv : (Rξ + 8 * G ^ 2 * ∫ p, innerGradExact ν lam beta ell c fStarDeriv x p.1
          (etaHat p.1 p.2) ^ 2 ∂ρ) / B ≤ (Rξ + 8 * ε ^ 2) / B :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg G]) hB_nn
    linarith
  have hin_H : Integrable (fun p : Ω × Ω' ↦ 2 * ⟪H p, ∫ q, H q ∂ρ⟫) ρ :=
    (((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).flip (∫ q, H q ∂ρ)).integrable_comp
      (hH_mem.integrable one_le_two)).const_mul 2
  have hexp_H : ∫ p, ‖H p - ∫ q, H q ∂ρ‖ ^ 2 ∂ρ =
      (∫ p, ‖H p‖ ^ 2 ∂ρ) - ‖∫ q, H q ∂ρ‖ ^ 2 := by
    have hsub_H : Integrable (fun p ↦ ‖H p‖ ^ 2 - 2 * ⟪H p, ∫ q, H q ∂ρ⟫) ρ :=
      hH_sq_int.sub hin_H
    rw [show (fun p ↦ ‖H p - ∫ q, H q ∂ρ‖ ^ 2) = fun p ↦
          (‖H p‖ ^ 2 - 2 * ⟪H p, ∫ q, H q ∂ρ⟫) + ‖∫ q, H q ∂ρ‖ ^ 2 by
        ext p; rw [norm_sub_sq_real],
      integral_add (f := fun p ↦ ‖H p‖ ^ 2 - 2 * ⟪H p, ∫ q, H q ∂ρ⟫)
        (g := fun _ ↦ ‖∫ q, H q ∂ρ‖ ^ 2) hsub_H (integrable_const _),
      integral_sub (f := fun p ↦ ‖H p‖ ^ 2) (g := fun p ↦ 2 * ⟪H p, ∫ q, H q ∂ρ⟫) hH_sq_int hin_H,
      integral_const_mul,
      show (fun p ↦ ⟪H p, ∫ q, H q ∂ρ⟫) = fun p ↦ ⟪∫ q, H q ∂ρ, H p⟫ by
        ext p; exact real_inner_comm _ _,
      integral_inner (hH_mem.integrable one_le_two), real_inner_self_eq_norm_sq,
      integral_const, probReal_univ, one_smul]
    ring
  have hvar_z := outerGradExact_var_zeta_le hA1 hA2 x houter_meas hinner_meas hinner_int herr
  dsimp only [H] at hstep1 hexp_H
  linarith

/-- Single-sample (`B = 1`) specialization of the outer second-moment bound: the second moment of
the outer gradient estimator is bounded by `R_1 + 10 ε^2 + ‖E[∇_1 L_ζ(x, η̂)]‖^2`. -/
theorem outerGradSample_second_moment_le [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ_eta] [CompleteSpace E]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c)
    {ε : ℝ} (x : E) {etaHat : Ω → Ω' → ℝ}
    (hmb_meas : AEStronglyMeasurable (fun w : (Ω × Ω') × (Fin 1 → Ω) ↦
      outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x w.1.1 (etaHat w.1.1 w.1.2) w.2)
      ((P.prod μ_eta).prod (innerBatchMeasure ν 1)))
    (houter_meas : AEStronglyMeasurable
      (fun p : Ω × Ω' ↦ outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1 (etaHat p.1 p.2))
      (P.prod μ_eta))
    (hinner_meas : AEStronglyMeasurable
      (fun p : Ω × Ω' ↦ innerGradExact ν lam beta ell c fStarDeriv x p.1 (etaHat p.1 p.2))
      (P.prod μ_eta))
    (hinner_int : ∀ ζ, Integrable
      (fun ω ↦ innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat ζ ω) ^ 2) μ_eta)
    (herr : ∀ ζ, ∫ ω,
      innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat ζ ω) ^ 2 ∂μ_eta ≤ (ε / G) ^ 2) :
    let ρ := P.prod μ_eta
    ∫ w : (Ω × Ω') × (Fin 1 → Ω),
        ‖outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x w.1.1 (etaHat w.1.1 w.1.2) w.2‖ ^ 2
        ∂(ρ.prod (innerBatchMeasure ν 1)) ≤
      outerNoiseConst G M lam beta sigma delta + 10 * ε ^ 2 +
        ‖∫ p, outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1
          (etaHat p.1 p.2) ∂ρ‖ ^ 2 := by
  intro ρ
  have h1 := outerMiniBatchGrad_second_moment_le_repaired hA1 hA2 x zero_lt_one hmb_meas
    houter_meas hinner_meas hinner_int herr
  simp only [Nat.cast_one, div_one] at h1
  have hsum := outerNoiseXi_add_outerNoiseZeta G M lam beta sigma delta
  linarith

end OuterSecondMoment

end Papers.arxiv_2503_22923

end
