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

public import Papers.arxiv_2503_22923.GradientSmoothness

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Moments.SampleMean
import TauCeti.Probability.Moments.Variance

/-!
# Inner Smoothness, Variance Identities, Second Moments, and Directional Smoothness

Analytical properties of the inner stochastic gradients and measurable inner minimizers for
`arXiv:2503.22923v2`: `L²`-Lipschitz continuity of `innerGradSample`, `K'`-smoothness of
`dualInnerObj`, Hilbert and real two-sample variance identities, unbiasedness and second-moment
bounds for `innerGradSample` and `innerMiniBatchGrad`, measurable inner minimizer selection via
`innerMeasurableMinimizer`, and `P`-expected directional smoothness.

## Main declarations

* `Papers.arxiv_2503_22923.innerGradSample_l2_lipschitz`,
  `Papers.arxiv_2503_22923.hasLipschitzGrad_dualInnerObj`: inner `L²`-Lipschitz smoothness with
  constant $K' = M (\lambda \beta)^{-1}$.
* `Papers.arxiv_2503_22923.var_comp_hilbert`, `Papers.arxiv_2503_22923.var_comp_real`:
  two-sample variance identity $2 \mathrm{Var}(X) = \mathbb{E}\|X_1 - X_2\|^2$.
* `Papers.arxiv_2503_22923.innerMiniBatchGrad_unbiased`,
  `Papers.arxiv_2503_22923.innerGradSample_second_moment_le`,
  `Papers.arxiv_2503_22923.innerMiniBatchGrad_second_moment_le`: unbiasedness and second-moment
  bounds with $R_2 = 2 M^2 (\lambda \beta)^{-2} (\sigma^2 + \lambda^2 \delta^2)$.
* `Papers.arxiv_2503_22923.innerMeasurableMinimizer`,
  `Papers.arxiv_2503_22923.innerMeasurableMinimizer_isMinOn`,
  `Papers.arxiv_2503_22923.measurable_innerMeasurableMinimizer`: canonical measurable inner
  minimizer selector $\eta^*_x(\zeta)$.
* `Papers.arxiv_2503_22923.integral_norm_gradPsi_sub_outerGradExact_sq_le`,
  `Papers.arxiv_2503_22923.integral_norm_gradPsi_sub_innerMeasurableMinimizer_sq_le`:
  $\mathbb{P}$-expected directional smoothness with $K = G^2 (\lambda \beta)^{-1} M + L$.

## Source correspondence

From `main.tex` (`arXiv:2503.22923v2`):

* Lemma `\ref{thm: smooth2}`: `innerGradSample_l2_lipschitz`.
* Proposition `\ref{var_comp}`: `var_comp_hilbert`, `var_comp_real`.
* Lemma `\ref{thm: boundedmoment2}`: `innerMiniBatchGrad_unbiased`,
  `innerGradSample_second_moment_le`, `innerMiniBatchGrad_second_moment_le`.
* Lemma `\ref{thm:directionsmooth}`: `integral_norm_gradPsi_sub_outerGradExact_sq_le`,
  `integral_norm_gradPsi_sub_innerMeasurableMinimizer_sq_le`.

## Formalization Notes

None in this module (see `Papers/arxiv_2503_22923/Defs.lean` for the standing
$\lambda c(\zeta, \xi)$ convention; Lemma `\ref{thm: boundedmoment2}` implicitly requires
Assumption `\ref{assum1}` in addition to Assumption `\ref{assum2}`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped RealInnerProductSpace

namespace Papers.arxiv_2503_22923

private lemma integral_le_const_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {C : ℝ} (hf : Integrable f μ)
    (h : ∀ᵐ ω ∂μ, f ω ≤ C) : ∫ ω, f ω ∂μ ≤ C :=
  (integral_mono_ae hf (integrable_const C) h).trans_eq (by simp)

/-! ### Inner `L²`-smoothness, variance identity, and second-moment bounds -/

section InnerSmoothVariance

variable {E Ω : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {P ν : Measure Ω} {lam beta G L M sigma delta : ℝ} {ell : E → Ω → ℝ}
  {gradEll : E → Ω → E} {c : Ω → Ω → ℝ} {fStar fStarDeriv : ℝ → ℝ}

private lemma abs_innerGradSample_sub_eta_le
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (x : E) (ζ ξ : Ω) (η η' : ℝ) :
    |innerGradSample lam beta ell c fStarDeriv x ζ ξ η -
        innerGradSample lam beta ell c fStarDeriv x ζ ξ η'| ≤
      M * (lam * beta)⁻¹ * |η - η'| := by
  obtain ⟨hl, hb, _, hf, _⟩ := assumption1_iff.1 hA1
  simpa only [innerGradSample_def, sub_sub_sub_cancel_left, abs_sub_comm] using
    abs_fStarDeriv_sub_eta_le (mul_pos hl hb) hf (ell x ξ - lam * c ζ ξ) η' η

private lemma integrable_innerGradSample
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (x : E) (ζ : Ω) (η : ℝ) [IsFiniteMeasure ν] :
    Integrable (fun ξ ↦ innerGradSample lam beta ell c fStarDeriv x ζ ξ η) ν :=
  ((integrable_const (1 : ℝ)).sub ((assumption1_iff.1 hA1).2.2.2.2.2.1 x ζ η)).congr
    (Eventually.of_forall fun ξ ↦ by simp [innerGradSample_def])

/-- `L²`-smoothness of `innerGradSample` in `η` with constant `K' = M * (lam * beta)⁻¹`. -/
theorem innerGradSample_l2_lipschitz [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (x : E) (ζ : Ω) (η η' : ℝ) :
    ∫ ξ, (innerGradSample lam beta ell c fStarDeriv x ζ ξ η -
        innerGradSample lam beta ell c fStarDeriv x ζ ξ η') ^ 2 ∂ν ≤
      (M * (lam * beta)⁻¹) ^ 2 * (η - η') ^ 2 := by
  have hint := (assumption1_iff.1 hA1).2.2.2.2.2.1
  have hpt : ∀ ξ, (innerGradSample lam beta ell c fStarDeriv x ζ ξ η -
      innerGradSample lam beta ell c fStarDeriv x ζ ξ η') ^ 2 ≤
      (M * (lam * beta)⁻¹) ^ 2 * (η - η') ^ 2 := fun ξ ↦ by
    simpa only [sq_abs, mul_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_innerGradSample_sub_eta_le hA1 x ζ ξ η η') 2
  have hmeas : AEStronglyMeasurable (fun ξ ↦
      (innerGradSample lam beta ell c fStarDeriv x ζ ξ η -
        innerGradSample lam beta ell c fStarDeriv x ζ ξ η') ^ 2) ν :=
    (((hint x ζ η').sub (hint x ζ η)).aestronglyMeasurable.congr
      (Eventually.of_forall fun ξ ↦ by simp [innerGradSample_def])).pow 2
  exact integral_le_const_of_ae
    (Integrable.of_bound hmeas _ (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt ξ))
    (Eventually.of_forall hpt)

/-- `η ↦ dualInnerObj ... ζ x η` is `(M * (lam * beta)⁻¹)`-smooth. -/
theorem hasLipschitzGrad_dualInnerObj [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (ζ : Ω) (x : E) :
    HasLipschitzGrad (M * (lam * beta)⁻¹)
      (fun η ↦ dualInnerObj ν lam beta ell c fStar ζ x η)
      (fun η ↦ innerGradExact ν lam beta ell c fStarDeriv x ζ η) := by
  obtain ⟨hl, hb, _, hf, _, hintF', _⟩ := assumption1_iff.1 hA1
  have hM := (hasSmoothMonotoneConj_iff.1 hf).1
  refine ⟨by positivity, fun η ↦ ?_, fun η η' ↦ ?_⟩
  · convert (hasDerivAt_dualInnerObj hA1 ζ x η).hasFDerivAt using 1
    ext
    simp [innerSL_apply_apply]
  · have hs : ∀ t, Integrable
        (fun ξ ↦ innerGradSample lam beta ell c fStarDeriv x ζ ξ t) ν := fun t ↦
      integrable_innerGradSample hA1 x ζ t
    dsimp only
    rw [Real.norm_eq_abs,
      innerGradExact_eq_integral _ _ _ _ _ _ _ _ (hintF' x ζ η),
      innerGradExact_eq_integral _ _ _ _ _ _ _ _ (hintF' x ζ η'),
      ← integral_sub (hs η) (hs η')]
    exact abs_integral_le_integral_abs.trans
      (integral_le_const_of_ae ((hs η).sub (hs η')).abs
        (Eventually.of_forall fun ξ ↦ abs_innerGradSample_sub_eta_le hA1 x ζ ξ η η'))

/-- Two-sample variance identity on a real Hilbert space. -/
theorem var_comp_hilbert {μ : Measure Ω} [IsProbabilityMeasure μ] [CompleteSpace E] {f : Ω → E}
    (hf : MemLp f 2 μ) :
    2 * ∫ x, ‖f x - ∫ y, f y ∂μ‖ ^ 2 ∂μ = ∫ z, ‖f z.1 - f z.2‖ ^ 2 ∂μ.prod μ := by
  have hf1 := hf.integrable one_le_two
  have hsq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hin : Integrable (fun x ↦ 2 * ⟪f x, ∫ y, f y ∂μ⟫) μ :=
    (((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).flip (∫ y, f y ∂μ)).integrable_comp hf1).const_mul 2
  have hsub : Integrable (fun x ↦ ‖f x‖ ^ 2 - 2 * ⟪f x, ∫ y, f y ∂μ⟫) μ := hsq.sub hin
  have hexp : ∫ x, ‖f x - ∫ y, f y ∂μ‖ ^ 2 ∂μ =
      (∫ x, ‖f x‖ ^ 2 ∂μ) - ‖∫ y, f y ∂μ‖ ^ 2 := by
    rw [show (fun x ↦ ‖f x - ∫ y, f y ∂μ‖ ^ 2) = fun x ↦
          (‖f x‖ ^ 2 - 2 * ⟪f x, ∫ y, f y ∂μ⟫) + ‖∫ y, f y ∂μ‖ ^ 2 by
        ext x
        rw [norm_sub_sq_real],
      integral_add hsub (integrable_const _), integral_sub hsq hin, integral_const_mul,
      show (fun x ↦ ⟪f x, ∫ y, f y ∂μ⟫) = fun x ↦ ⟪∫ y, f y ∂μ, f x⟫ by
        ext x
        exact real_inner_comm _ _,
      integral_inner hf1, real_inner_self_eq_norm_sq, integral_const, probReal_univ, one_smul]
    ring
  rw [hexp, TauCeti.integral_norm_sub_sq_prod hf, probReal_univ, one_mul]

/-- Two-sample variance identity for real random variables. -/
theorem var_comp_real {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : MemLp f 2 μ) :
    2 * variance f μ = ∫ z, (f z.1 - f z.2) ^ 2 ∂μ.prod μ := by
  rw [variance_eq_sub hf]
  simpa only [Pi.pow_apply, Real.norm_eq_abs, sq_abs, probReal_univ, one_mul] using
    (TauCeti.integral_norm_sub_sq_prod hf).symm

/-- Unbiasedness of `innerMiniBatchGrad` over `B'` i.i.d. samples (`0 < B'`). -/
theorem innerMiniBatchGrad_unbiased [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (x : E) (ζ : Ω) (η : ℝ) {B' : ℕ} (hB' : 0 < B') :
    ∫ ξs, innerMiniBatchGrad lam beta ell c fStarDeriv x ζ η ξs
        ∂Measure.pi (fun _ : Fin B' ↦ ν) =
      innerGradExact ν lam beta ell c fStarDeriv x ζ η := by
  have hint_s := integrable_innerGradSample hA1 x ζ η
  have hintF' := (assumption1_iff.1 hA1).2.2.2.2.2.1 x ζ η
  simp_rw [innerMiniBatchGrad_eq_average _ _ _ _ _ _ _ _ hB']
  have hint_eval : ∀ i : Fin B',
      Integrable (fun ξs : Fin B' → Ω ↦ innerGradSample lam beta ell c fStarDeriv x ζ (ξs i) η)
        (Measure.pi (fun _ : Fin B' ↦ ν)) := fun i ↦
    (measurePreserving_eval (fun _ : Fin B' ↦ ν) i).integrable_comp_of_integrable hint_s
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_eval i]
  simp only [integral_comp_eval (μ := fun _ : Fin B' ↦ ν) hint_s.aestronglyMeasurable,
    ← innerGradExact_eq_integral _ _ _ _ _ _ _ _ hintF', Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  have hne : (B' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hB'.ne'
  field_simp

/-- Square-integrability of `innerGradSample` under `Assumption1` and `Assumption2`. -/
theorem memLp_innerGradSample [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c) (x : E) (ζ : Ω) (η : ℝ) :
    MemLp (fun ξ ↦ innerGradSample lam beta ell c fStarDeriv x ζ ξ η) 2 ν := by
  obtain ⟨hl, hb, _, hf, _, hintF', _⟩ := assumption1_iff.1 hA1
  have hA2' := assumption2_iff.1 hA2
  have hp := mul_pos hl hb
  let w : Ω → ℝ := fun ξ ↦ fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))
  have hC : MemLp (fun ξ ↦ (1 + |fStarDeriv 0| + M * (lam * beta)⁻¹ * |η|) +
      M * (lam * beta)⁻¹ * |ell x ξ| + M * (lam * beta)⁻¹ * lam * |c ζ ξ|) 2 ν :=
    ((memLp_const _).add (((hA2'.2.2.1 x).1.norm).const_mul _)).add
      (((hA2'.2.2.2.1 ζ).1.norm).const_mul _)
  refine hC.mono' ((aestronglyMeasurable_const (b := (1 : ℝ)).sub
    (hintF' x ζ η).aestronglyMeasurable).congr
    (Eventually.of_forall fun ξ ↦ by simp [innerGradSample_def]))
    (Eventually.of_forall fun ξ ↦ ?_)
  have hM := (hasSmoothMonotoneConj_iff.1 hf).2.2.2.1 ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))
    0
  rw [sub_zero, abs_div, abs_of_pos hp] at hM
  have htri : |ell x ξ - lam * c ζ ξ - η| ≤ |ell x ξ| + lam * |c ζ ξ| + |η| := by
    have h2 := abs_sub (ell x ξ) (lam * c ζ ξ)
    rw [abs_mul, abs_of_pos hl] at h2
    linarith [abs_sub (ell x ξ - lam * c ζ ξ) η]
  have hmul := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htri hp.le)
    (hasSmoothMonotoneConj_iff.1 hf).1.le
  have h1 : |innerGradSample lam beta ell c fStarDeriv x ζ ξ η| ≤ 1 + |w ξ| := by
    rw [innerGradSample_def]
    exact (abs_sub 1 _).trans (by rw [abs_one])
  have htri1 := abs_add_le (w ξ - fStarDeriv 0) (fStarDeriv 0)
  simp only [sub_add_cancel] at htri1
  rw [Real.norm_eq_abs]
  linarith [show M * ((|ell x ξ| + lam * |c ζ ξ| + |η|) / (lam * beta)) =
    M * (lam * beta)⁻¹ * |ell x ξ| + M * (lam * beta)⁻¹ * lam * |c ζ ξ| +
      M * (lam * beta)⁻¹ * |η| by ring]

private lemma innerGradSample_diff_sq_le
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (x : E) (ζ ξ₁ ξ₂ : Ω) (η : ℝ) :
    (innerGradSample lam beta ell c fStarDeriv x ζ ξ₁ η -
        innerGradSample lam beta ell c fStarDeriv x ζ ξ₂ η) ^ 2 ≤
      2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) *
        ((ell x ξ₁ - ell x ξ₂) ^ 2 + lam ^ 2 * (c ζ ξ₁ - c ζ ξ₂) ^ 2) := by
  obtain ⟨hl, hb, _, hf, _⟩ := assumption1_iff.1 hA1
  let a := (ell x ξ₁ - ell x ξ₂) - lam * (c ζ ξ₁ - c ζ ξ₂)
  have hLip := (hasSmoothMonotoneConj_iff.1 hf).2.2.2.1
    ((ell x ξ₁ - lam * c ζ ξ₁ - η) / (lam * beta))
    ((ell x ξ₂ - lam * c ζ ξ₂ - η) / (lam * beta))
  rw [show (ell x ξ₁ - lam * c ζ ξ₁ - η) / (lam * beta) -
        (ell x ξ₂ - lam * c ζ ξ₂ - η) / (lam * beta) = a / (lam * beta) by
      dsimp [a]; ring,
    abs_div, abs_of_pos (mul_pos hl hb)] at hLip
  have h1 : |innerGradSample lam beta ell c fStarDeriv x ζ ξ₁ η -
      innerGradSample lam beta ell c fStarDeriv x ζ ξ₂ η| ≤ M * (lam * beta)⁻¹ * |a| := by
    simpa only [innerGradSample_def, sub_sub_sub_cancel_left, abs_sub_comm] using
      hLip.trans_eq (by ring)
  have hsq : (innerGradSample lam beta ell c fStarDeriv x ζ ξ₁ η -
      innerGradSample lam beta ell c fStarDeriv x ζ ξ₂ η) ^ 2 ≤
      (M * (lam * beta)⁻¹) ^ 2 * a ^ 2 := by
    simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h2ab : a ^ 2 ≤ 2 * ((ell x ξ₁ - ell x ξ₂) ^ 2 + lam ^ 2 * (c ζ ξ₁ - c ζ ξ₂) ^ 2) := by
    dsimp [a]
    linarith [sq_nonneg ((ell x ξ₁ - ell x ξ₂) + lam * (c ζ ξ₁ - c ζ ξ₂))]
  refine hsq.trans ((mul_le_mul_of_nonneg_left h2ab (sq_nonneg _)).trans_eq ?_)
  rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, mul_pow, inv_pow]
  ring

/-- Variance and second moment bound for `innerGradSample`. -/
theorem innerGradSample_second_moment_le [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c) (x : E) (ζ : Ω) (η : ℝ) :
    ∫ ξ, innerGradSample lam beta ell c fStarDeriv x ζ ξ η ^ 2 ∂ν ≤
      2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2) +
        innerGradExact ν lam beta ell c fStarDeriv x ζ η ^ 2 := by
  let s := fun ξ ↦ innerGradSample lam beta ell c fStarDeriv x ζ ξ η
  have hmem := memLp_innerGradSample hA1 hA2 x ζ η
  have hintF' := (assumption1_iff.1 hA1).2.2.2.2.2.1 x ζ η
  have hA2' := assumption2_iff.1 hA2
  have hsq : ∀ {f : Ω → ℝ}, MemLp f 2 ν →
      Integrable (fun z : Ω × Ω ↦ (f z.1 - f z.2) ^ 2) (ν.prod ν) := fun hf ↦ by
    simpa [Real.norm_eq_abs, sq_abs] using hf.integrable_norm_sub_sq_prod
  have hint_ell := hsq (hA2'.2.2.1 x).1
  have hint_c := hsq (hA2'.2.2.2.1 ζ).1
  have hint_ub := integral_mono (hsq hmem)
    ((hint_ell.add (hint_c.const_mul (lam ^ 2))).const_mul (2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ)))
    fun z ↦ innerGradSample_diff_sq_le hA1 x ζ z.1 z.2 η
  simp only [Pi.add_apply] at hint_ub
  rw [integral_const_mul, integral_add hint_ell (hint_c.const_mul (lam ^ 2)), integral_const_mul,
    ← var_comp_real hmem, ← var_comp_real (hA2'.2.2.1 x).1,
    ← var_comp_real (hA2'.2.2.2.1 ζ).1] at hint_ub
  have hvar : variance s ν ≤
      2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2) :=
    (show variance s ν ≤ 2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) *
        (variance (fun ξ ↦ ell x ξ) ν + lam ^ 2 * variance (fun ξ ↦ c ζ ξ) ν) by
      linarith).trans
      (mul_le_mul_of_nonneg_left
        (add_le_add (hA2'.2.2.1 x).2
          (mul_le_mul_of_nonneg_left (hA2'.2.2.2.1 ζ).2 (sq_nonneg lam)))
        (by positivity))
  rw [variance_eq_sub hmem, ← innerGradExact_eq_integral _ _ _ _ _ _ _ _ hintF'] at hvar
  simp only [Pi.pow_apply] at hvar
  linarith

/-- Second moment bound for `innerMiniBatchGrad` over `B'` i.i.d. samples (`0 < B'`). -/
theorem innerMiniBatchGrad_second_moment_le [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c) (x : E) (ζ : Ω) (η : ℝ)
    {B' : ℕ} (hB' : 0 < B') :
    ∫ ξs, innerMiniBatchGrad lam beta ell c fStarDeriv x ζ η ξs ^ 2
        ∂Measure.pi (fun _ : Fin B' ↦ ν) ≤
      2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2) / B' +
        innerGradExact ν lam beta ell c fStarDeriv x ζ η ^ 2 := by
  let μ : Measure (Fin B' → Ω) := Measure.pi (fun _ ↦ ν)
  have : Nonempty (Fin B') := Fin.pos_iff_nonempty.1 hB'
  let X : Fin B' → (Fin B' → Ω) → ℝ := fun i ξs ↦
    innerGradSample lam beta ell c fStarDeriv x ζ (ξs i) η
  let iGE := innerGradExact ν lam beta ell c fStarDeriv x ζ η
  let iMBG : (Fin B' → Ω) → ℝ := innerMiniBatchGrad lam beta ell c fStarDeriv x ζ η
  have hmem_s := memLp_innerGradSample hA1 hA2 x ζ η
  have hintF' := (assumption1_iff.1 hA1).2.2.2.2.2.1 x ζ η
  have hX_mem : ∀ i : Fin B', MemLp (X i) 2 μ := fun i ↦
    hmem_s.comp_measurePreserving (measurePreserving_eval (fun _ : Fin B' ↦ ν) i)
  have hm_eq : ∫ ξ, innerGradSample lam beta ell c fStarDeriv x ζ ξ η ∂ν = iGE :=
    (innerGradExact_eq_integral _ _ _ _ _ _ _ _ hintF').symm
  have hX_mean : ∀ i : Fin B', μ[X i] = iGE := fun i ↦ by
    change ∫ ξs, innerGradSample lam beta ell c fStarDeriv x ζ (ξs i) η ∂μ = iGE
    rw [integral_comp_eval (μ := fun _ : Fin B' ↦ ν) hmem_s.aestronglyMeasurable, hm_eq]
  have hvar_s : ∫ ξ, (innerGradSample lam beta ell c fStarDeriv x ζ ξ η - iGE) ^ 2 ∂ν ≤
      2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2) := by
    rw [← hm_eq, ← variance_eq_integral hmem_s.aemeasurable, variance_eq_sub hmem_s, hm_eq]
    simpa only [Pi.pow_apply] using
      sub_le_iff_le_add.2 (innerGradSample_second_moment_le hA1 hA2 x ζ η)
  have hfm := TauCeti.integral_norm_finiteMean_sub_sq_le_of_forall_le hX_mem hX_mean
    (fun _ _ hij ↦ (iIndepFun_pi fun _ ↦ hmem_s.aestronglyMeasurable.aemeasurable).indepFun hij)
    fun i ↦ by
      have hmsq : Integrable
          (fun ξ ↦ (innerGradSample lam beta ell c fStarDeriv x ζ ξ η - iGE) ^ 2) ν := by
        simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
          (hmem_s.sub (memLp_const _)).integrable_sq
      dsimp only [X]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [integral_comp_eval (μ := fun _ : Fin B' ↦ ν) hmsq.aestronglyMeasurable]
  rw [Fintype.card_fin] at hfm
  have hmb_pt : ∀ ξs : Fin B' → Ω, iMBG ξs = finiteMean ℝ (X · ξs) := fun ξs ↦ by
    dsimp only [iMBG, X]
    rw [innerMiniBatchGrad_eq_average _ _ _ _ _ _ _ _ hB', finiteMean_eq_inv_smul_sum,
      Fintype.card_fin, smul_eq_mul]
  have hmb_mem : MemLp iMBG 2 μ :=
    ((memLp_finsetSum' Finset.univ fun i _ ↦ hX_mem i).const_smul
      (Fintype.card (Fin B') : ℝ)⁻¹).ae_eq
      (Eventually.of_forall fun ξs ↦ by simp [hmb_pt ξs, finiteMean_eq_inv_smul_sum])
  have hexp : ∫ ξs, (iMBG ξs - iGE) ^ 2 ∂μ = (∫ ξs, iMBG ξs ^ 2 ∂μ) - iGE ^ 2 := by
    dsimp only [iMBG, iGE]
    rw [← innerMiniBatchGrad_unbiased hA1 x ζ η hB', ← variance_eq_integral hmb_mem.aemeasurable,
      variance_eq_sub hmb_mem]
    rfl
  change ∫ ξs, iMBG ξs ^ 2 ∂μ ≤ _ + iGE ^ 2
  simp_rw [hmb_pt, Real.norm_eq_abs, sq_abs] at hexp hfm ⊢
  linarith [div_le_div_of_nonneg_right hvar_s (Nat.cast_nonneg B')]

end InnerSmoothVariance

/-! ### Measurable inner minimizer selection and `P`-expected directional smoothness -/

section DirectionalSmoothness

private def measurableSelector {Ω : Type*} (g : Ω → ℝ → ℝ) (ζ : Ω) : ℝ := by
  classical
  exact if h : ∃ N : ℕ, sInf ((g ζ) '' Icc (-(N : ℝ)) N) ≤ sInf (Set.range (g ζ)) then
    sInf (Icc (-(Nat.find h : ℝ)) (Nat.find h : ℝ) ∩ {η | g ζ η ≤ sInf (Set.range (g ζ))})
  else 0

/-- Canonical measurable inner minimizer selector `η_sel(ζ)` minimizing `dualInnerObj ... ζ x`. -/
def innerMeasurableMinimizer {E Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (lam beta : ℝ)
    (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ) (fStar : ℝ → ℝ) (x : E) : Ω → ℝ :=
  measurableSelector (fun ζ η ↦ dualInnerObj ν lam beta ell c fStar ζ x η)

private lemma exists_icc_le_of_sInf_le {g : ℝ → ℝ} (hg : Continuous g) {a b m : ℝ} (hab : a ≤ b)
    (hle : sInf (g '' Icc a b) ≤ m) : ∃ η ∈ Icc a b, g η ≤ m :=
  let ⟨η, hη, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hg.continuousOn
  ⟨η, hη, (le_antisymm (csInf_le (isCompact_Icc.bddBelow_image hg.continuousOn) ⟨η, hη, rfl⟩)
    (le_csInf ((nonempty_Icc.2 hab).image _) fun _ ⟨_, hy, h⟩ ↦ h ▸ hm hy)) ▸ hle⟩

private lemma exists_nat_icc_min_le {g : ℝ → ℝ} (hg : Continuous g)
    (hg_min : ∃ η : ℝ, IsMinOn g univ η) :
    ∃ N : ℕ, sInf (g '' Icc (-(N : ℝ)) N) ≤ sInf (Set.range g) :=
  let ⟨η₀, hη₀⟩ := hg_min
  ⟨Nat.ceil |η₀|,
    (csInf_le (isCompact_Icc.bddBelow_image hg.continuousOn)
      ⟨η₀, abs_le.1 (Nat.le_ceil |η₀|), rfl⟩).trans
      (le_csInf (Set.range_nonempty _) fun _ ⟨η, h⟩ ↦ h ▸ hη₀ (mem_univ η))⟩

private lemma measurable_sInf_of_dense {Ω : Type*} [MeasurableSpace Ω] {g : Ω → ℝ → ℝ}
    (hg_meas : ∀ η : ℝ, Measurable (fun ζ ↦ g ζ η)) (S : Set ℝ) {ι : Type*} [Countable ι]
    (e : ι → ℝ) (he : ∀ i, e i ∈ S) (hmin : ∀ ζ, ∃ η ∈ S, IsMinOn (g ζ) S η)
    (hd : ∀ ζ, ∀ η ∈ S, ∀ ε > 0, ∃ i, g ζ (e i) < g ζ η + ε) :
    Measurable (fun ζ ↦ sInf ((g ζ) '' S)) :=
  Measurable.isGLB (fun i ↦ hg_meas (e i)) fun ζ ↦ by
    obtain ⟨η₀, hη₀, hm₀⟩ := hmin ζ
    have hEq : sInf ((g ζ) '' S) = g ζ η₀ :=
      le_antisymm (csInf_le ⟨g ζ η₀, fun _ ⟨_, hy, h⟩ ↦ h ▸ hm₀ hy⟩ ⟨η₀, hη₀, rfl⟩)
        (le_csInf ⟨_, η₀, hη₀, rfl⟩ fun _ ⟨_, hy, h⟩ ↦ h ▸ hm₀ hy)
    exact ⟨fun _ ⟨i, h⟩ ↦ h ▸ hEq ▸ hm₀ (he i), fun m hm ↦ le_of_forall_pos_lt_add fun ε hε ↦
      let ⟨i, hi⟩ := hd ζ η₀ hη₀ ε hε
      (hm ⟨i, rfl⟩).trans_lt (hEq ▸ hi)⟩

private lemma measurable_icc_inf {Ω : Type*} [MeasurableSpace Ω] {g : Ω → ℝ → ℝ}
    (hg_meas : ∀ η : ℝ, Measurable (fun ζ ↦ g ζ η)) (hg_cont : ∀ ζ : Ω, Continuous (g ζ))
    {a b : ℝ} (hab : a ≤ b) : Measurable (fun ζ ↦ sInf ((g ζ) '' Icc a b)) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp [hg_meas a]
  refine measurable_sInf_of_dense hg_meas (Icc a b) (fun q : {q : ℚ // (q : ℝ) ∈ Icc a b} ↦ q.1)
    (fun q ↦ q.2)
    (fun ζ ↦ isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) (hg_cont ζ).continuousOn)
    fun ζ η hη ε hε ↦ ?_
  rw [← closure_Ioo hlt.ne] at hη
  have hO := (isOpen_Iio (a := g ζ η + ε)).preimage (hg_cont ζ)
  obtain ⟨q, hq1, hq2⟩ := Rat.denseRange_cast.exists_mem_open (hO.inter isOpen_Ioo)
    (mem_closure_iff.1 hη _ hO (by simp [hε]))
  exact ⟨⟨q, Ioo_subset_Icc_self hq2⟩, hq1⟩

private lemma csInf_min_mem {g : ℝ → ℝ} (hg : Continuous g) {N : ℕ}
    (hN : sInf (g '' Icc (-(N : ℝ)) N) ≤ sInf (Set.range g)) :
    sInf (Icc (-(N : ℝ)) (N : ℝ) ∩ {η | g η ≤ sInf (Set.range g)}) ∈
      Icc (-(N : ℝ)) (N : ℝ) ∩ {η | g η ≤ sInf (Set.range g)} := by
  obtain ⟨ηm, hηm, hle⟩ := exists_icc_le_of_sInf_le hg
    (by linarith [Nat.cast_nonneg (α := ℝ) N]) hN
  let S := Icc (-(N : ℝ)) (N : ℝ) ∩ {η | g η ≤ sInf (Set.range g)}
  have hmem : sInf S ∈ closure S :=
    csInf_mem_closure ⟨ηm, hηm, hle⟩ (isCompact_Icc.bddBelow.mono inter_subset_left)
  rwa [(isClosed_Icc.inter (isClosed_le hg continuous_const)).closure_eq] at hmem

private lemma measurableSelector_isMinOn {Ω : Type*} {g : Ω → ℝ → ℝ}
    (hg_cont : ∀ ζ : Ω, Continuous (g ζ)) (hg_min : ∀ ζ : Ω, ∃ η : ℝ, IsMinOn (g ζ) univ η)
    (ζ : Ω) : IsMinOn (g ζ) univ (measurableSelector g ζ) := by
  classical
  obtain ⟨η₀, hη₀⟩ := hg_min ζ
  have hex := exists_nat_icc_min_le (hg_cont ζ) (hg_min ζ)
  dsimp only [measurableSelector]
  split_ifs
  exact fun η _ ↦ (csInf_min_mem (hg_cont ζ) (Nat.find_spec hex)).2.trans
    (csInf_le (s := Set.range (g ζ)) ⟨g ζ η₀, fun _ ⟨y, h⟩ ↦ h ▸ hη₀ (mem_univ y)⟩ ⟨η, rfl⟩)

private lemma measurable_measurableSelector {Ω : Type*} [MeasurableSpace Ω] {g : Ω → ℝ → ℝ}
    (hg_meas : ∀ η : ℝ, Measurable (fun ζ ↦ g ζ η)) (hg_cont : ∀ ζ : Ω, Continuous (g ζ))
    (hg_min : ∀ ζ : Ω, ∃ η : ℝ, IsMinOn (g ζ) univ η) : Measurable (measurableSelector g) := by
  classical
  have hm_psi : Measurable (fun ζ ↦ sInf (Set.range (g ζ))) := by
    simp_rw [← Set.image_univ]
    exact measurable_sInf_of_dense hg_meas univ (fun q : ℚ ↦ (q : ℝ)) (fun _ ↦ mem_univ _)
      (fun ζ ↦ let ⟨η, hη⟩ := hg_min ζ; ⟨η, mem_univ _, hη⟩)
      fun ζ η _ ε hε ↦ Rat.denseRange_cast.exists_mem_open
        ((isOpen_Iio (a := g ζ η + ε)).preimage (hg_cont ζ)) ⟨η, by simp [hε]⟩
  let A : ℕ → Set Ω := fun N ↦ {ζ | sInf ((g ζ) '' Icc (-(N : ℝ)) N) ≤ sInf (Set.range (g ζ))}
  have hA : ∀ N, MeasurableSet (A N) := fun N ↦
    measurableSet_le
      (measurable_icc_inf hg_meas hg_cont (by linarith [Nat.cast_nonneg (α := ℝ) N]))
      hm_psi
  have hex : ∀ ζ, ∃ N : ℕ, ζ ∈ A N := fun ζ ↦ exists_nat_icc_min_le (hg_cont ζ) (hg_min ζ)
  have hfind : ∀ ζ N, (ζ ∈ A N \ ⋃ k < N, A k) ↔ Nat.find (hex ζ) = N := fun ζ N ↦ by
    simp [Nat.find_eq_iff (hex ζ)]
  refine measurable_of_Iic fun t ↦ ?_
  have hun : measurableSelector g ⁻¹' Iic t =
      ⋃ N : ℕ, (A N \ ⋃ k < N, A k) ∩
        (if -(N : ℝ) ≤ t then
          if t < (N : ℝ) then {ζ | sInf ((g ζ) '' Icc (-(N : ℝ)) t) ≤ sInf (Set.range (g ζ))}
          else univ
        else ∅) := by
    ext ζ
    simp only [mem_preimage, mem_Iic, mem_iUnion, mem_inter_iff, hfind]
    have hmem := csInf_min_mem (hg_cont ζ) (Nat.find_spec (hex ζ))
    have hsel : measurableSelector g ζ =
        sInf (Icc (-(Nat.find (hex ζ) : ℝ)) (Nat.find (hex ζ) : ℝ) ∩
          {η | g ζ η ≤ sInf (Set.range (g ζ))}) := by
      dsimp only [measurableSelector]
      split_ifs with h
      · rfl
      · exact absurd (hex ζ) h
    refine ⟨fun ht ↦ ⟨Nat.find (hex ζ), rfl, ?_⟩, fun ⟨N, hN, hcond⟩ ↦ ?_⟩
    · rw [hsel] at ht
      split_ifs with hge hlt
      · exact (csInf_le (isCompact_Icc.bddBelow_image (hg_cont ζ).continuousOn)
          ⟨_, ⟨hmem.1.1, ht⟩, rfl⟩).trans hmem.2
      · trivial
      · exact absurd (hmem.1.1.trans ht) hge
    · subst hN
      rw [hsel]
      split_ifs at hcond with hge hlt
      · obtain ⟨η₁, hη₁, h1_le⟩ := exists_icc_le_of_sInf_le (hg_cont ζ) hge hcond
        have hm1 : η₁ ∈ Icc (-(Nat.find (hex ζ) : ℝ)) (Nat.find (hex ζ) : ℝ) ∩
            {η | g ζ η ≤ sInf (Set.range (g ζ))} := ⟨⟨hη₁.1, hη₁.2.trans hlt.le⟩, h1_le⟩
        exact (csInf_le (isCompact_Icc.bddBelow.mono inter_subset_left) hm1).trans hη₁.2
      · exact hmem.1.2.trans (not_lt.1 hlt)
      · exact False.elim hcond
  rw [hun]
  refine MeasurableSet.iUnion fun N ↦ MeasurableSet.inter
    ((hA N).diff (MeasurableSet.biUnion (to_countable _) fun k _ ↦ hA k)) ?_
  split_ifs with hge hlt
  · exact measurableSet_le (measurable_icc_inf hg_meas hg_cont hge) hm_psi
  · exact .univ
  · exact .empty

variable {E Ω : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {P ν : Measure Ω} {lam beta G L M : ℝ} {ell : E → Ω → ℝ} {gradEll : E → Ω → E}
  {c : Ω → Ω → ℝ} {fStar fStarDeriv : ℝ → ℝ}

/-- For every `ζ : Ω`, `innerMeasurableMinimizer` minimizes `dualInnerObj ... ζ x`. -/
theorem innerMeasurableMinimizer_isMinOn
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (x : E) (ζ : Ω) :
    IsMinOn (dualInnerObj ν lam beta ell c fStar ζ x) univ
      (innerMeasurableMinimizer ν lam beta ell c fStar x ζ) :=
  measurableSelector_isMinOn
    (fun ζ' ↦ continuous_iff_continuousAt.2 fun η ↦
      (hasDerivAt_dualInnerObj hA1 ζ' x η).continuousAt)
    ((assumption1_iff.1 hA1).2.2.2.2.2.2.2.1 x) ζ

/-- `innerMeasurableMinimizer` is measurable when `ell x` and `Function.uncurry c` are. -/
theorem measurable_innerMeasurableMinimizer [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    {x : E} (hell : Measurable (ell x)) (hc : Measurable (Function.uncurry c)) :
    Measurable (innerMeasurableMinimizer ν lam beta ell c fStar x) := by
  have hf_cont : Continuous fStar := continuous_iff_continuousAt.2 fun u ↦
    ((hasSmoothMonotoneConj_iff.1 (assumption1_iff.1 hA1).2.2.2.1).2.2.1 u).continuousAt
  refine measurable_measurableSelector (fun η ↦ ?_)
    (fun ζ ↦ continuous_iff_continuousAt.2 fun η ↦
      (hasDerivAt_dualInnerObj hA1 ζ x η).continuousAt)
    ((assumption1_iff.1 hA1).2.2.2.2.2.2.2.1 x)
  simp_rw [dualInnerObj_def]
  exact ((hf_cont.measurable.comp
    ((((hell.comp measurable_snd).sub (hc.const_mul lam)).sub_const η).div_const
      (lam * beta))).const_mul _ |>.stronglyMeasurable).integral_prod_right.measurable.add_const
    η

/-- `AEStronglyMeasurable` of `ζ ↦ outerGradExact ... x' ζ (ηStar ζ)` under `P`. -/
theorem aestronglyMeasurable_outerGradExact_comp [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    {x' : E} (hell' : Measurable (ell x')) (hc : Measurable (Function.uncurry c))
    {ηStar : Ω → ℝ} (hη : AEMeasurable ηStar P) :
    AEStronglyMeasurable
      (fun ζ ↦ outerGradExact ν lam beta ell gradEll c fStarDeriv x' ζ (ηStar ζ)) P := by
  obtain ⟨_, _, _, hf, _, _, hgm, _⟩ := assumption1_iff.1 hA1
  have hcf := hasSmoothMonotoneConj_iff.1 hf
  have hf'_cont : Continuous fStarDeriv :=
    (LipschitzWith.of_dist_le_mul (K := ⟨M, hcf.1.le⟩) fun u v ↦ by
      rw [Real.dist_eq]
      exact hcf.2.2.2.1 u v).continuous
  let gg := (hgm x').mk (gradEll x')
  let η' := hη.mk ηStar
  have hsm : StronglyMeasurable (fun ζ ↦ ∫ ξ,
      fStarDeriv ((ell x' ξ - lam * c ζ ξ - η' ζ) / (lam * beta)) • gg ξ ∂ν) :=
    ((hf'_cont.measurable.comp
      ((((hell'.comp measurable_snd).sub (hc.const_mul lam)).sub
        (hη.measurable_mk.comp measurable_fst)).div_const
        (lam * beta))).stronglyMeasurable.smul
      ((hgm x').stronglyMeasurable_mk.comp_measurable measurable_snd)).integral_prod_right
  refine hsm.aestronglyMeasurable.congr ?_
  filter_upwards [hη.ae_eq_mk] with ζ hζ
  rw [outerGradExact_def, hζ]
  refine integral_congr_ae ?_
  filter_upwards [(hgm x').ae_eq_mk] with ξ hξ
  dsimp only [gg, η']
  rw [outerGradSample_def, hξ]

/-- `P`-expected directional smoothness for any `P`-a.e. minimizer family `ηStar`. -/
theorem integral_norm_gradPsi_sub_outerGradExact_sq_le [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    {x x' : E} {ηStar : Ω → ℝ}
    (hgrad_meas : AEStronglyMeasurable
      (fun ζ ↦ gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x) P)
    (houter_meas : AEStronglyMeasurable
      (fun ζ ↦ outerGradExact ν lam beta ell gradEll c fStarDeriv x' ζ (ηStar ζ)) P)
    (hmin : ∀ᵐ ζ ∂P, IsMinOn (dualInnerObj ν lam beta ell c fStar ζ x) univ (ηStar ζ)) :
    ∫ ζ, ‖gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x -
        outerGradExact ν lam beta ell gradEll c fStarDeriv x' ζ (ηStar ζ)‖ ^ 2 ∂P ≤
      (G ^ 2 * (lam * beta)⁻¹ * M + L) ^ 2 * ‖x - x'‖ ^ 2 := by
  let K := G ^ 2 * (lam * beta)⁻¹ * M + L
  have hpt : ∀ᵐ ζ ∂P, ‖gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x -
      outerGradExact ν lam beta ell gradEll c fStarDeriv x' ζ (ηStar ζ)‖ ^ 2 ≤
      K ^ 2 * ‖x - x'‖ ^ 2 :=
    hmin.mono fun ζ hζ ↦ (pow_le_pow_left₀ (norm_nonneg _)
      (norm_gradPsi_sub_outerGradExact_of_isMinOn hA1 hζ) 2).trans_eq (mul_pow K _ 2)
  have hm : AEStronglyMeasurable (fun ζ ↦
      ‖gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x -
        outerGradExact ν lam beta ell gradEll c fStarDeriv x' ζ (ηStar ζ)‖ ^ 2) P :=
    (hgrad_meas.sub houter_meas).norm.pow 2
  exact integral_le_const_of_ae (Integrable.of_bound hm (K ^ 2 * ‖x - x'‖ ^ 2)
    (hpt.mono fun ζ hζ ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))] using hζ)) hpt

/-- Coordinate-free `P`-expected directional smoothness at `innerMeasurableMinimizer`. -/
theorem integral_norm_gradPsi_sub_innerMeasurableMinimizer_sq_le [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    {x x' : E} (hell : Measurable (ell x)) (hell' : Measurable (ell x'))
    (hc : Measurable (Function.uncurry c)) :
    ∫ ζ, ‖gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x -
        outerGradExact ν lam beta ell gradEll c fStarDeriv x' ζ
          (innerMeasurableMinimizer ν lam beta ell c fStar x ζ)‖ ^ 2 ∂P ≤
      (G ^ 2 * (lam * beta)⁻¹ * M + L) ^ 2 * ‖x - x'‖ ^ 2 := by
  have hη := measurable_innerMeasurableMinimizer hA1 hell hc
  exact integral_norm_gradPsi_sub_outerGradExact_sq_le hA1
    ((aestronglyMeasurable_outerGradExact_comp hA1 hell hc hη.aemeasurable).congr
      (Eventually.of_forall fun ζ ↦
        (gradPsi_eq_outerGradExact_of_isMinOn hA1
          (innerMeasurableMinimizer_isMinOn hA1 x ζ)).symm))
    (aestronglyMeasurable_outerGradExact_comp hA1 hell' hc hη.aemeasurable)
    (Eventually.of_forall fun ζ ↦ innerMeasurableMinimizer_isMinOn hA1 x ζ)

end DirectionalSmoothness

end Papers.arxiv_2503_22923
