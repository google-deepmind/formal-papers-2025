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

public import Papers.arxiv_2503_22923.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Probability.Moments.Variance

/-!
# Differentiability, Gradient Error Bounds, and Smoothness of the Outer Dual Objective

Analytical properties of the contextual nested dual objective (`arXiv:2503.22923v2`):
differentiability of `dualInnerObj` in `η` and `x`, well-definedness and Lipschitz continuity of
`gradPsi`, Fréchet differentiability and smoothness of `dualPsi` and `dualOuterObj`, directional
smoothness descent, and gradient approximation error bounds.

## Main declarations

* `Papers.arxiv_2503_22923.gradPsi`, `Papers.arxiv_2503_22923.gradPsi_def`: canonical exact
  gradient $\nabla \Psi_\zeta(x)$ evaluated at an inner minimizer of `dualInnerObj`.
* `Papers.arxiv_2503_22923.hasDerivAt_dualInnerObj`,
  `Papers.arxiv_2503_22923.innerGradExact_eq_zero_of_isMinOn`: inner differentiability and
  first-order optimality condition $\nabla_2 \mathcal{L}_\zeta(x, \eta^*) = 0$.
* `Papers.arxiv_2503_22923.gradPsi_eq_outerGradExact_of_isMinOn`,
  `Papers.arxiv_2503_22923.hasFDerivAt_dualPsi`,
  `Papers.arxiv_2503_22923.hasLipschitzGrad_dualPsi`: envelope gradient identity and smoothness
  of $\Psi_\zeta$.
* `Papers.arxiv_2503_22923.hasFDerivAt_dualOuterObj`,
  `Papers.arxiv_2503_22923.dualOuterObj_descent_le`,
  `Papers.arxiv_2503_22923.hasLipschitzGrad_dualOuterObj`: differentiability, directional
  descent with $K = G^2 (\lambda \beta)^{-1} M + L$, and global smoothness of `dualOuterObj`.
* `Papers.arxiv_2503_22923.grad_error_bound`,
  `Papers.arxiv_2503_22923.outer_grad_error_bound_sq`,
  `Papers.arxiv_2503_22923.outer_grad_error_bound`: pointwise and `P`-expected gradient
  approximation error bounds.

## Source correspondence

From `main.tex` (`arXiv:2503.22923v2`):

* Lemma `\ref{jin}`: `gradPsi_eq_outerGradExact_of_isMinOn`,
  `hasFDerivAt_dualPsi`.
* Theorem `\ref{thm: grad_error_bound}`, Eq. `\eqref{optimalrelation}`: `grad_error_bound`.
* Eq. `\eqref{eq: induced from grad_error_bound}`: `outer_grad_error_bound_sq`,
  `outer_grad_error_bound`.
* Eq. `\eqref{descentlemma}`, `\eqref{eq: directional smooth descent lemma}`:
  `dualOuterObj_descent_le`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2503_22923

/-! ### Auxiliary integral and Lipschitz bounds -/

section Helpers

private lemma integral_le_const_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {C : ℝ} (hf : Integrable f μ)
    (h : ∀ᵐ ω ∂μ, f ω ≤ C) : ∫ ω, f ω ∂μ ≤ C :=
  (integral_mono_ae hf (integrable_const C) h).trans_eq (by simp)

/-- Under `HasLipschitzSmoothLoss`, scaling `gradEll x ξ` by `a` has norm at most `G * |a|`. -/
theorem norm_smul_gradEll_le {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G L : ℝ} {ell : E → Ω → ℝ} {gradEll : E → Ω → E}
    (hL : HasLipschitzSmoothLoss G L ell gradEll) (a : ℝ) (x : E) (ξ : Ω) :
    ‖a • gradEll x ξ‖ ≤ G * |a| := by
  rw [norm_smul, Real.norm_eq_abs, mul_comm G]
  exact mul_le_mul_of_nonneg_left (norm_gradEll_le hL x ξ) (abs_nonneg _)

/-- `M`-smoothness of `fStar` implies `(M * (lam * beta)⁻¹)`-Lipschitz continuity of
`η ↦ fStarDeriv ((a - η) / (lam * beta))`. -/
theorem abs_fStarDeriv_sub_eta_le {M lam beta : ℝ} {fStar fStarDeriv : ℝ → ℝ}
    (hp : 0 < lam * beta) (hf : HasSmoothMonotoneConj M fStar fStarDeriv) (a η₁ η₂ : ℝ) :
    |fStarDeriv ((a - η₁) / (lam * beta)) - fStarDeriv ((a - η₂) / (lam * beta))| ≤
      M * (lam * beta)⁻¹ * |η₁ - η₂| := by
  have hM := (hasSmoothMonotoneConj_iff.1 hf).2.2.2.1 ((a - η₁) / (lam * beta))
    ((a - η₂) / (lam * beta))
  rw [show (a - η₁) / (lam * beta) - (a - η₂) / (lam * beta) = -(η₁ - η₂) / (lam * beta) by
    ring, abs_div, abs_neg, abs_of_pos hp] at hM
  exact hM.trans_eq (by ring)

/-- By monotonicity of `fStarDeriv`, the `ν`-integral of
`|fStarDeriv (... - η₁) - fStarDeriv (... - η₂)|` equals the absolute difference of the
corresponding `ν`-integrals. -/
theorem integral_abs_fStarDeriv_sub_eq {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {lam beta M : ℝ} {ell_x c_zeta : Ω → ℝ} {fStar fStarDeriv : ℝ → ℝ} (hp : 0 < lam * beta)
    (hf : HasSmoothMonotoneConj M fStar fStarDeriv)
    (hint : ∀ η, Integrable
      (fun ξ ↦ fStarDeriv ((ell_x ξ - lam * c_zeta ξ - η) / (lam * beta))) ν)
    (η₁ η₂ : ℝ) :
    ∫ ξ, |fStarDeriv ((ell_x ξ - lam * c_zeta ξ - η₁) / (lam * beta)) -
        fStarDeriv ((ell_x ξ - lam * c_zeta ξ - η₂) / (lam * beta))| ∂ν =
      |(∫ ξ, fStarDeriv ((ell_x ξ - lam * c_zeta ξ - η₁) / (lam * beta)) ∂ν) -
        ∫ ξ, fStarDeriv ((ell_x ξ - lam * c_zeta ξ - η₂) / (lam * beta)) ∂ν| := by
  let w : ℝ → Ω → ℝ := fun η ξ ↦ fStarDeriv ((ell_x ξ - lam * c_zeta ξ - η) / (lam * beta))
  have key : ∀ {a b}, a ≤ b →
      ∫ ξ, |w a ξ - w b ξ| ∂ν = |(∫ ξ, w a ξ ∂ν) - ∫ ξ, w b ξ ∂ν| := by
    intro a b hab
    have hm : ∀ ξ, w b ξ ≤ w a ξ := fun ξ ↦
      monotone_fStarDeriv hf (div_le_div_of_nonneg_right (by linarith) hp.le)
    rw [show (fun ξ ↦ |w a ξ - w b ξ|) = fun ξ ↦ w a ξ - w b ξ from
        funext fun ξ ↦ abs_of_nonneg (sub_nonneg.2 (hm ξ)),
      integral_sub (hint _) (hint _),
      abs_of_nonneg (sub_nonneg.2 (integral_mono (hint _) (hint _) hm))]
  rcases le_total η₁ η₂ with h | h
  · exact key h
  · simpa only [abs_sub_comm] using key h

end Helpers

/-! ### Inner differentiability, optimality, and smoothness of `dualPsi` and `dualOuterObj` -/

/-- Canonical exact gradient `∇Ψ_ζ(x)` evaluated at an inner minimizer of `dualInnerObj`. -/
def gradPsi {E Ω : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν : Measure Ω) (lam beta : ℝ) (ell : E → Ω → ℝ) (gradEll : E → Ω → E) (c : Ω → Ω → ℝ)
    (fStar fStarDeriv : ℝ → ℝ) (ζ : Ω) (x : E) : E := by
  classical
  exact if h : ∃ ηStar, IsMinOn (dualInnerObj ν lam beta ell c fStar ζ x) univ ηStar then
    outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ h.choose
  else 0

/-- Definitional unfolding of `gradPsi`. -/
theorem gradPsi_def {E Ω : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ν : Measure Ω) (lam beta : ℝ) (ell : E → Ω → ℝ)
    (gradEll : E → Ω → E) (c : Ω → Ω → ℝ) (fStar fStarDeriv : ℝ → ℝ) (ζ : Ω) (x : E) :
    gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x =
      @dite E (∃ ηStar, IsMinOn (dualInnerObj ν lam beta ell c fStar ζ x) univ ηStar)
        (Classical.propDecidable _)
        (fun h ↦ outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ h.choose)
        (fun _ ↦ 0) := by rfl

section InnerOuterDiff

variable {E Ω : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {P ν : Measure Ω} {lam beta G L M : ℝ} {ell : E → Ω → ℝ} {gradEll : E → Ω → E}
  {c : Ω → Ω → ℝ} {fStar fStarDeriv : ℝ → ℝ}

private lemma a1_pos (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv) :
    0 < lam ∧ 0 < beta ∧ 0 < G ∧ 0 ≤ L ∧ 0 < M :=
  let ⟨hl, hb, hL, hf, _⟩ := assumption1_iff.1 hA1
  ⟨hl, hb, (hasLipschitzSmoothLoss_iff.1 hL).1, (hasLipschitzSmoothLoss_iff.1 hL).2.1,
    (hasSmoothMonotoneConj_iff.1 hf).1⟩

private lemma integral_fStarDeriv_sub_x_le [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv) (ζ : Ω) (η : ℝ)
    (x x' : E) :
    ∫ ξ, |fStarDeriv ((ell x' ξ - lam * c ζ ξ - η) / (lam * beta)) -
        fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))| ∂ν ≤
      M * G * (lam * beta)⁻¹ * ‖x' - x‖ := by
  obtain ⟨hl, hb, hL, hf, _, hF', _⟩ := assumption1_iff.1 hA1
  have hp := mul_pos hl hb
  refine integral_le_const_of_ae ((hF' x' ζ η).sub (hF' x ζ η)).abs (Eventually.of_forall fun ξ ↦
    ?_)
  have hM := (hasSmoothMonotoneConj_iff.1 hf).2.2.2.1
    ((ell x' ξ - lam * c ζ ξ - η) / (lam * beta))
    ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))
  rw [show (ell x' ξ - lam * c ζ ξ - η) / (lam * beta) -
      (ell x ξ - lam * c ζ ξ - η) / (lam * beta) = (ell x' ξ - ell x ξ) / (lam * beta) by ring,
    abs_div, abs_of_pos hp] at hM
  exact hM.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    ((hasLipschitzSmoothLoss_iff.1 hL).2.2.1 ξ x' x) hp.le)
    (hasSmoothMonotoneConj_iff.1 hf).1.le).trans_eq (by ring))

/-- `dualInnerObj` is differentiable in `η` with derivative `innerGradExact`. -/
theorem hasDerivAt_dualInnerObj
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (ζ : Ω) (x : E) (η : ℝ) :
    HasDerivAt (fun η' ↦ dualInnerObj ν lam beta ell c fStar ζ x η')
      (innerGradExact ν lam beta ell c fStarDeriv x ζ η) η := by
  obtain ⟨hl, hb, _, hf, hF, hF', _⟩ := assumption1_iff.1 hA1
  have hp := mul_pos hl hb
  have hcf := hasSmoothMonotoneConj_iff.1 hf
  have hne := hp.ne'
  let F : ℝ → Ω → ℝ := fun t ξ ↦ lam * beta * fStar ((ell x ξ - lam * c ζ ξ - t) / (lam * beta))
  let F' : ℝ → Ω → ℝ := fun t ξ ↦ -fStarDeriv ((ell x ξ - lam * c ζ ξ - t) / (lam * beta))
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (η - 1) (η + 1))
    (F := F) (F' := F')
    (bound := fun ξ ↦ fStarDeriv ((ell x ξ - lam * c ζ ξ - (η - 1)) / (lam * beta)))
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun t ↦ (hF x ζ t).aestronglyMeasurable) (hF x ζ η)
    (hF' x ζ η).neg.aestronglyMeasurable
    (Eventually.of_forall fun ξ t ht ↦ by
      rw [Real.norm_eq_abs]
      dsimp only [F']
      rw [abs_neg, abs_of_nonneg (hcf.2.2.2.2 _)]
      exact monotone_fStarDeriv hf (div_le_div_of_nonneg_right (by linarith [ht.1]) hp.le))
    (hF' x ζ (η - 1))
    (Eventually.of_forall fun ξ t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ (ell x ξ - lam * c ζ ξ - s) / (lam * beta))
          (-1 / (lam * beta)) t := by
        simpa [sub_eq_add_neg, div_eq_inv_mul] using
          (((hasDerivAt_id t).const_sub (ell x ξ - lam * c ζ ξ)).div_const (lam * beta))
      exact ((hcf.2.2.1 _).comp t hlin |>.const_mul (lam * beta)).congr_deriv
        (by dsimp only [F']; field_simp))).2
  exact ((hd.add (hasDerivAt_id η)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    simp [dualInnerObj_def, F])).congr_deriv (by
    simp [F', integral_neg, innerGradExact_def]; ring)

/-- Any global minimizer `ηStar` of `dualInnerObj` satisfies `innerGradExact ... ηStar = 0`. -/
theorem innerGradExact_eq_zero_of_isMinOn
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    {ζ : Ω} {x : E} {ηStar : ℝ}
    (hmin : IsMinOn (dualInnerObj ν lam beta ell c fStar ζ x) univ ηStar) :
    innerGradExact ν lam beta ell c fStarDeriv x ζ ηStar = 0 :=
  (hmin.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero (hasDerivAt_dualInnerObj hA1 ζ x ηStar)

/-- At any minimizer `ηStar` of `dualInnerObj`, `fStarDeriv` weights have `ν`-expectation `1`. -/
theorem integral_fStarDeriv_eq_one_of_isMinOn
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    {ζ : Ω} {x : E} {ηStar : ℝ}
    (hmin : IsMinOn (dualInnerObj ν lam beta ell c fStar ζ x) univ ηStar) :
    ∫ ξ, fStarDeriv ((ell x ξ - lam * c ζ ξ - ηStar) / (lam * beta)) ∂ν = 1 := by
  have h0 := innerGradExact_eq_zero_of_isMinOn hA1 hmin
  rw [innerGradExact_def] at h0
  linarith

/-- The single-sample outer gradient `outerGradSample` is `ν`-integrable for every `x, ζ, η`. -/
theorem integrable_outerGradSample
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (x : E) (ζ : Ω) (η : ℝ) :
    Integrable (fun ξ ↦ outerGradSample lam beta ell gradEll c fStarDeriv x ζ ξ η) ν := by
  obtain ⟨_, _, hL, hf, _, hF', hm, _⟩ := assumption1_iff.1 hA1
  refine ((hF' x ζ η).const_mul G).mono'
    (((hF' x ζ η).aestronglyMeasurable.smul (hm x)).congr
      (Eventually.of_forall fun ξ ↦ by simp [outerGradSample_def]))
    (Eventually.of_forall fun ξ ↦ by
      simp only [outerGradSample_def]
      exact (norm_smul_gradEll_le hL _ x ξ).trans_eq
        (by rw [abs_of_nonneg ((hasSmoothMonotoneConj_iff.1 hf).2.2.2.2 _)]))

private lemma norm_outerGradExact_sub_gen
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (ζ : Ω) (x x' : E) (η η' : ℝ) :
    ‖outerGradExact ν lam beta ell gradEll c fStarDeriv x' ζ η' -
        outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ η‖ ≤
      G * (∫ ξ, |fStarDeriv ((ell x' ξ - lam * c ζ ξ - η') / (lam * beta)) -
          fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))| ∂ν) +
        (L * ‖x' - x‖) *
          ∫ ξ, fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)) ∂ν := by
  obtain ⟨_, _, hL, hf, _, hF', _⟩ := assumption1_iff.1 hA1
  have hnn := (hasSmoothMonotoneConj_iff.1 hf).2.2.2.2
  let w : E → ℝ → Ω → ℝ := fun z t ξ ↦ fStarDeriv ((ell z ξ - lam * c ζ ξ - t) / (lam * beta))
  have ht1 : Integrable (fun ξ ↦ G * |w x' η' ξ - w x η ξ|) ν :=
    ((hF' x' ζ η').sub (hF' x ζ η)).abs.const_mul G
  have ht2 : Integrable (fun ξ ↦ L * ‖x' - x‖ * w x η ξ) ν :=
    (hF' x ζ η).const_mul (L * ‖x' - x‖)
  have hs : Integrable (fun ξ ↦ G * |w x' η' ξ - w x η ξ| + L * ‖x' - x‖ * w x η ξ) ν :=
    ht1.add ht2
  rw [outerGradExact_def, outerGradExact_def,
    ← integral_sub (integrable_outerGradSample hA1 x' ζ η')
      (integrable_outerGradSample hA1 x ζ η)]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hs
      (Eventually.of_forall fun ξ ↦ by
        dsimp only
        rw [show outerGradSample lam beta ell gradEll c fStarDeriv x' ζ ξ η' -
              outerGradSample lam beta ell gradEll c fStarDeriv x ζ ξ η =
            (w x' η' ξ - w x η ξ) • gradEll x' ξ +
              w x η ξ • (gradEll x' ξ - gradEll x ξ) by
          simp only [outerGradSample_def, w, sub_smul, smul_sub]; abel]
        refine (norm_add_le _ _).trans (add_le_add (norm_smul_gradEll_le hL _ x' ξ) ?_)
        rw [norm_smul, Real.norm_of_nonneg (hnn _), mul_comm (L * ‖x' - x‖)]
        exact mul_le_mul_of_nonneg_left
          (((hasLipschitzSmoothLoss_iff.1 hL).2.2.2 ξ).lipschitz x' x) (hnn _))).trans_eq
      (by rw [integral_add ht1 ht2, integral_const_mul, integral_const_mul]))

private lemma norm_outerGradExact_sub_outerGradExact_eta_le
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (x : E) (ζ : Ω) (η₁ η₂ : ℝ) :
    ‖outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ η₁ -
        outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ η₂‖ ≤
      G * |(∫ ξ, fStarDeriv ((ell x ξ - lam * c ζ ξ - η₁) / (lam * beta)) ∂ν) -
          ∫ ξ, fStarDeriv ((ell x ξ - lam * c ζ ξ - η₂) / (lam * beta)) ∂ν| := by
  obtain ⟨hl, hb, _, hf, _, hF', _⟩ := assumption1_iff.1 hA1
  have h := norm_outerGradExact_sub_gen hA1 ζ x x η₂ η₁
  rwa [sub_self, norm_zero, mul_zero, zero_mul, add_zero,
    integral_abs_fStarDeriv_sub_eq (mul_pos hl hb) hf (hF' x ζ) η₁ η₂] at h

/-- Any two minimizers of `dualInnerObj` at `(x, ζ)` yield the same `outerGradExact`. -/
theorem outerGradExact_eq_of_isMinOn
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    {ζ : Ω} {x : E} {η₁ η₂ : ℝ}
    (hmin₁ : IsMinOn (dualInnerObj ν lam beta ell c fStar ζ x) univ η₁)
    (hmin₂ : IsMinOn (dualInnerObj ν lam beta ell c fStar ζ x) univ η₂) :
    outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ η₁ =
      outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ η₂ := by
  have h := norm_outerGradExact_sub_outerGradExact_eta_le hA1 x ζ η₁ η₂
  rw [integral_fStarDeriv_eq_one_of_isMinOn hA1 hmin₁,
    integral_fStarDeriv_eq_one_of_isMinOn hA1 hmin₂, sub_self, abs_zero, mul_zero] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- Lipschitz comparison of `outerGradExact` at `x, x'` with inner minimizers `ηStar, ηStar'`. -/
theorem norm_outerGradExact_sub_le [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    {ζ : Ω} {x x' : E} {ηStar ηStar' : ℝ}
    (hmin : IsMinOn (dualInnerObj ν lam beta ell c fStar ζ x) univ ηStar)
    (hmin' : IsMinOn (dualInnerObj ν lam beta ell c fStar ζ x') univ ηStar') :
    ‖outerGradExact ν lam beta ell gradEll c fStarDeriv x' ζ ηStar' -
        outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ ηStar‖ ≤
      (2 * G ^ 2 * M * (lam * beta)⁻¹ + L) * ‖x' - x‖ := by
  have h1 := integral_fStarDeriv_eq_one_of_isMinOn hA1 hmin
  have h1' := integral_fStarDeriv_eq_one_of_isMinOn hA1 hmin'
  obtain ⟨hl, hb, hL, hf, _, hF', _⟩ := assumption1_iff.1 hA1
  let w : E → ℝ → Ω → ℝ := fun z t ξ ↦ fStarDeriv ((ell z ξ - lam * c ζ ξ - t) / (lam * beta))
  have ha : ∫ ξ, |w x' ηStar' ξ - w x' ηStar ξ| ∂ν ≤ M * G * (lam * beta)⁻¹ * ‖x' - x‖ := by
    rw [integral_abs_fStarDeriv_sub_eq (mul_pos hl hb) hf (hF' x' ζ) ηStar' ηStar,
      show (∫ ξ, w x' ηStar' ξ ∂ν) - ∫ ξ, w x' ηStar ξ ∂ν =
        -((∫ ξ, w x' ηStar ξ ∂ν) - ∫ ξ, w x ηStar ξ ∂ν) by dsimp only [w]; linarith,
      abs_neg, ← integral_sub (hF' x' ζ ηStar) (hF' x ζ ηStar)]
    exact abs_integral_le_integral_abs.trans (integral_fStarDeriv_sub_x_le hA1 ζ ηStar x x')
  have hia : Integrable (fun ξ ↦ |w x' ηStar' ξ - w x' ηStar ξ|) ν :=
    ((hF' x' ζ ηStar').sub (hF' x' ζ ηStar)).abs
  have hib : Integrable (fun ξ ↦ |w x' ηStar ξ - w x ηStar ξ|) ν :=
    ((hF' x' ζ ηStar).sub (hF' x ζ ηStar)).abs
  have hi0 : Integrable (fun ξ ↦ |w x' ηStar' ξ - w x ηStar ξ|) ν :=
    ((hF' x' ζ ηStar').sub (hF' x ζ ηStar)).abs
  have hs : Integrable (fun ξ ↦ |w x' ηStar' ξ - w x' ηStar ξ| +
      |w x' ηStar ξ - w x ηStar ξ|) ν := hia.add hib
  have ht : ∫ ξ, |w x' ηStar' ξ - w x ηStar ξ| ∂ν ≤
      (∫ ξ, |w x' ηStar' ξ - w x' ηStar ξ| ∂ν) +
        ∫ ξ, |w x' ηStar ξ - w x ηStar ξ| ∂ν :=
    (integral_mono hi0 hs fun ξ ↦ by
      simpa [sub_eq_add_neg, add_assoc] using
        abs_add_le (w x' ηStar' ξ - w x' ηStar ξ) (w x' ηStar ξ - w x ηStar ξ)).trans_eq
      (integral_add hia hib)
  have hgen := norm_outerGradExact_sub_gen hA1 ζ x x' ηStar ηStar'
  rw [h1, mul_one] at hgen
  nlinarith [integral_fStarDeriv_sub_x_le hA1 ζ ηStar x x', (hasLipschitzSmoothLoss_iff.1 hL).1.le]

/-- Under `Assumption1`, `gradPsi` equals `outerGradExact` at any minimizer `ηStar`. -/
theorem gradPsi_eq_outerGradExact_of_isMinOn
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    {ζ : Ω} {x : E} {ηStar : ℝ}
    (hmin : IsMinOn (dualInnerObj ν lam beta ell c fStar ζ x) univ ηStar) :
    gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x =
      outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ ηStar := by
  classical
  rw [gradPsi_def]
  split_ifs with h
  · exact outerGradExact_eq_of_isMinOn hA1 h.choose_spec hmin
  · exact absurd ⟨ηStar, hmin⟩ h

/-- Uniform gradient norm bound `‖gradPsi ... ζ x‖ ≤ G`. -/
theorem norm_gradPsi_le
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv) (ζ : Ω) (x : E) :
    ‖gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x‖ ≤ G := by
  obtain ⟨_, _, hL, hf, _, hF', _, hm, _⟩ := assumption1_iff.1 hA1
  obtain ⟨ηStar, hmin⟩ := hm x ζ
  rw [gradPsi_eq_outerGradExact_of_isMinOn hA1 hmin, outerGradExact_def]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((hF' x ζ ηStar).const_mul G)
      (Eventually.of_forall fun ξ ↦ by
        simp only [outerGradSample_def]
        exact (norm_smul_gradEll_le hL _ x ξ).trans_eq
          (by rw [abs_of_nonneg ((hasSmoothMonotoneConj_iff.1 hf).2.2.2.2 _)]))).trans_eq
      (by rw [integral_const_mul, integral_fStarDeriv_eq_one_of_isMinOn hA1 hmin, mul_one]))

/-- Global `(2 * G^2 * M * (lam * beta)⁻¹ + L)`-Lipschitz continuity of `gradPsi` in `x`. -/
theorem norm_gradPsi_sub_le [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv) (ζ : Ω) (x x' : E) :
    ‖gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x' -
        gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x‖ ≤
      (2 * G ^ 2 * M * (lam * beta)⁻¹ + L) * ‖x' - x‖ := by
  obtain ⟨η, hmin⟩ := (assumption1_iff.1 hA1).2.2.2.2.2.2.2.1 x ζ
  obtain ⟨η', hmin'⟩ := (assumption1_iff.1 hA1).2.2.2.2.2.2.2.1 x' ζ
  rw [gradPsi_eq_outerGradExact_of_isMinOn hA1 hmin,
    gradPsi_eq_outerGradExact_of_isMinOn hA1 hmin']
  exact norm_outerGradExact_sub_le hA1 hmin hmin'

/-- Pointwise directional smoothness for any minimizer `ηStar` of `dualInnerObj ... ζ x`. -/
theorem norm_gradPsi_sub_outerGradExact_of_isMinOn [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    {ζ : Ω} {x x' : E} {ηStar : ℝ}
    (hmin : IsMinOn (dualInnerObj ν lam beta ell c fStar ζ x) univ ηStar) :
    ‖gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x -
        outerGradExact ν lam beta ell gradEll c fStarDeriv x' ζ ηStar‖ ≤
      (G ^ 2 * (lam * beta)⁻¹ * M + L) * ‖x - x'‖ := by
  rw [gradPsi_eq_outerGradExact_of_isMinOn hA1 hmin, norm_sub_rev]
  have hgen := norm_outerGradExact_sub_gen hA1 ζ x x' ηStar ηStar
  rw [integral_fStarDeriv_eq_one_of_isMinOn hA1 hmin, mul_one, norm_sub_rev x' x] at hgen
  nlinarith [(integral_fStarDeriv_sub_x_le hA1 ζ ηStar x x').trans_eq (by rw [norm_sub_rev]),
    (a1_pos hA1).2.2.1.le]

/-- For fixed `η`, `dualInnerObj` is Fréchet differentiable in `x`. -/
theorem hasFDerivAt_dualInnerObj [CompleteSpace E]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (ζ : Ω) (x : E) (η : ℝ) :
    HasFDerivAt (fun z ↦ dualInnerObj ν lam beta ell c fStar ζ z η)
      (innerSL ℝ (outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ η)) x := by
  obtain ⟨hl, hb, hLip, hf, hF, hF', hgm, _⟩ := assumption1_iff.1 hA1
  have hp := mul_pos hl hb
  have hL := hasLipschitzSmoothLoss_iff.1 hLip
  have hC := hasSmoothMonotoneConj_iff.1 hf
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball x 1)
    (F := fun z ξ ↦ lam * beta * fStar ((ell z ξ - lam * c ζ ξ - η) / (lam * beta)))
    (F' := fun z ξ ↦ innerSL ℝ
      (fStarDeriv ((ell z ξ - lam * c ζ ξ - η) / (lam * beta)) • gradEll z ξ))
    (bound := fun ξ ↦ G * fStarDeriv ((ell x ξ - lam * c ζ ξ - (η - G)) / (lam * beta)))
    (ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun z ↦ (hF z ζ η).aestronglyMeasurable) (hF x ζ η)
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
      ((hF' x ζ η).aestronglyMeasurable.smul (hgm x)))
    (Eventually.of_forall fun ξ z hz ↦ by
      simp only [innerSL_apply_norm, norm_smul, Real.norm_of_nonneg (hC.2.2.2.2 _), mul_comm G]
      have h1 := (le_abs_self (ell z ξ - ell x ξ)).trans (hL.2.2.1 ξ z x)
      have hz1 : ‖z - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      exact mul_le_mul (monotone_fStarDeriv hf (div_le_div_of_nonneg_right
        (by nlinarith [hL.1]) hp.le)) (norm_gradEll_le hLip z ξ) (norm_nonneg _)
        (hC.2.2.2.2 _))
    ((hF' x ζ (η - G)).const_mul G)
    (Eventually.of_forall fun ξ z _ ↦ by
      have hg : HasFDerivAt (fun y ↦ (ell y ξ - lam * c ζ ξ - η) / (lam * beta))
          ((lam * beta)⁻¹ • innerSL ℝ (gradEll z ξ)) z := by
        simpa [div_eq_inv_mul, sub_sub] using
          (((hL.2.2.2 ξ).hasFDerivAt z).sub_const (lam * c ζ ξ + η)).const_mul _
      refine (((hC.2.2.1 _).hasFDerivAt.comp z hg).const_mul (lam * beta)).congr_fderiv ?_
      ext v
      have hne : lam * beta ≠ 0 := hp.ne'
      simp
      field_simp)
  rw [show ∫ ξ, innerSL ℝ (fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)) •
        gradEll x ξ) ∂ν =
      innerSL ℝ (outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ η) by
    rw [outerGradExact_def,
      ← (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).integral_comp_comm
        (integrable_outerGradSample hA1 x ζ η)]
    simp_rw [outerGradSample_def]] at hd
  exact (hd.add_const η).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ by simp [dualInnerObj_def])

/-- Directional quadratic upper bound for `dualPsi` (`K = G^2 * (lam * beta)⁻¹ * M + L`). -/
theorem dualPsi_le_add_inner_add_quadratic [IsProbabilityMeasure ν] [CompleteSpace E]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv) (ζ : Ω) (x y : E) :
    dualPsi ν lam beta ell c fStar ζ y ≤ dualPsi ν lam beta ell c fStar ζ x +
      ⟪gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x, y - x⟫ +
      (G ^ 2 * (lam * beta)⁻¹ * M + L) / 2 * ‖y - x‖ ^ 2 := by
  obtain ⟨ηStar, hmin⟩ := (assumption1_iff.1 hA1).2.2.2.2.2.2.2.1 x ζ
  obtain ⟨ηy, hminy⟩ := (assumption1_iff.1 hA1).2.2.2.2.2.2.2.1 y ζ
  let K := G ^ 2 * (lam * beta)⁻¹ * M + L
  let φ : ℝ → ℝ := fun t ↦ dualInnerObj ν lam beta ell c fStar ζ (x + t • (y - x)) ηStar
  let gP : E → ℝ → E := fun z t ↦ outerGradExact ν lam beta ell gradEll c fStarDeriv z ζ t
  let gPsi_x := gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x
  let B : ℝ → ℝ := fun t ↦
    dualPsi ν lam beta ell c fStar ζ x + t * ⟪gPsi_x, y - x⟫ + K * ‖y - x‖ ^ 2 * (t * t / 2)
  have hφ : ∀ t, HasDerivAt φ ⟪gP (x + t • (y - x)) ηStar, y - x⟫ t := fun t ↦ by
    have hl : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    simpa [φ, gP, Function.comp_def] using
      (hasFDerivAt_dualInnerObj hA1 ζ (x + t • (y - x)) ηStar).comp_hasDerivAt t hl
  have hB : ∀ t, HasDerivAt B (⟪gPsi_x, y - x⟫ + K * ‖y - x‖ ^ 2 * t) t := fun t ↦
    ((((hasDerivAt_id' t).mul_const _).const_add _).add
      ((((hasDerivAt_id' t).mul (hasDerivAt_id' t)).div_const 2).const_mul _)).congr_deriv
      (by ring)
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t _ ↦ (hφ t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hφ t).hasDerivWithinAt)
    (by simp [φ, B, dualPsi_eq_of_isMinOn hmin])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt)
    (fun t ht ↦ by
      have hcs := real_inner_le_norm (gP (x + t • (y - x)) ηStar - gPsi_x) (y - x)
      have hdir := norm_gradPsi_sub_outerGradExact_of_isMinOn hA1 (x' := x + t • (y - x)) hmin
      rw [inner_sub_left, norm_sub_rev] at hcs
      rw [show x - (x + t • (y - x)) = (-t) • (y - x) by module, norm_smul,
        Real.norm_eq_abs, abs_neg, abs_of_nonneg ht.1] at hdir
      nlinarith [norm_nonneg (y - x)])
    (right_mem_Icc.2 zero_le_one)
  rw [show φ 1 = dualInnerObj ν lam beta ell c fStar ζ y ηStar by simp [φ],
    show B 1 = dualPsi ν lam beta ell c fStar ζ x + ⟪gPsi_x, y - x⟫ + K / 2 * ‖y - x‖ ^ 2 by
      simp [B]; ring] at hle
  exact ((dualPsi_eq_of_isMinOn hminy).trans_le (hminy (mem_univ ηStar))).trans hle

/-- `x ↦ dualPsi ... ζ x` is Fréchet differentiable everywhere with gradient `gradPsi ... ζ x`. -/
theorem hasFDerivAt_dualPsi [IsProbabilityMeasure ν] [CompleteSpace E]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv) (ζ : Ω) (x : E) :
    HasFDerivAt (fun z ↦ dualPsi ν lam beta ell c fStar ζ z)
      (innerSL ℝ (gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x)) x := by
  let gPsi : E → E := gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ
  let dPsi : E → ℝ := dualPsi ν lam beta ell c fStar ζ
  let C := 2 * G ^ 2 * M * (lam * beta)⁻¹ + L + (G ^ 2 * (lam * beta)⁻¹ * M + L) / 2
  have hbound : ∀ y : E, |dPsi y - dPsi x - innerSL ℝ (gPsi x) (y - x)| ≤ C * ‖y - x‖ ^ 2 := by
    intro y
    have hup := dualPsi_le_add_inner_add_quadratic hA1 ζ x y
    have hlo := dualPsi_le_add_inner_add_quadratic hA1 ζ y x
    have hcs := real_inner_le_norm (gPsi x - gPsi y) (y - x)
    rw [inner_sub_left, norm_sub_rev] at hcs
    have hin := hcs.trans ((mul_le_mul_of_nonneg_right (norm_gradPsi_sub_le hA1 ζ x y)
      (norm_nonneg _)).trans_eq (by rw [mul_assoc, ← sq]))
    rw [show ⟪gPsi y, x - y⟫ = -⟪gPsi y, y - x⟫ by
      rw [show x - y = -(y - x) by abel, inner_neg_right], norm_sub_rev x y] at hlo
    obtain ⟨hl, hb, _, hL, _⟩ := a1_pos hA1
    have hpos : 0 ≤ (2 * G ^ 2 * M * (lam * beta)⁻¹ + L) * ‖y - x‖ ^ 2 := by positivity
    rw [innerSL_apply_apply]
    dsimp only [C, dPsi, gPsi] at *
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [hasFDerivAt_iff_tendsto]
  refine squeeze_zero (fun _ ↦ by positivity) (fun y ↦ ?_)
    (by simpa [sub_self] using (((continuous_id.sub
      (continuous_const : Continuous fun _ : E ↦ x)).norm).const_mul C).tendsto x)
  simp only [Real.norm_eq_abs]
  rcases eq_or_ne ‖y - x‖ 0 with h0 | hne
  · simp [h0]
  · exact (mul_le_mul_of_nonneg_left (hbound y) (inv_nonneg.2 (norm_nonneg _))).trans_eq
      (by field_simp)

/-- `dualPsi ... ζ` is `(2 * G^2 * M * (lam * beta)⁻¹ + L)`-smooth with gradient `gradPsi`. -/
theorem hasLipschitzGrad_dualPsi [IsProbabilityMeasure ν] [CompleteSpace E]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv) (ζ : Ω) :
    HasLipschitzGrad (2 * G ^ 2 * M * (lam * beta)⁻¹ + L)
      (fun z ↦ dualPsi ν lam beta ell c fStar ζ z)
      (fun z ↦ gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ z) :=
  let ⟨hl, hb, hG, hL, hM⟩ := a1_pos hA1
  ⟨by positivity, hasFDerivAt_dualPsi hA1 ζ, fun x y ↦ norm_gradPsi_sub_le hA1 ζ y x⟩

/-- In finite dimensions, `ζ ↦ gradPsi ... ζ x` is `AEStronglyMeasurable` with respect to `P`. -/
theorem aestronglyMeasurable_gradPsi [FiniteDimensional ℝ E] [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv) (x : E) :
    AEStronglyMeasurable (fun ζ ↦ gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x) P := by
  let b := stdOrthonormalBasis ℝ E
  have hpsi := (assumption1_iff.1 hA1).2.2.2.2.2.2.2.2.1
  let dPsi : Ω → E → ℝ := dualPsi ν lam beta ell c fStar
  let gPsi : Ω → E → E := gradPsi ν lam beta ell gradEll c fStar fStarDeriv
  have hcoord : ∀ i : Fin (Module.finrank ℝ E),
      AEStronglyMeasurable (fun ζ ↦ ⟪b i, gPsi ζ x⟫) P := fun i ↦
    aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
      (fun n : ℕ ↦ ((hpsi (x + ((n : ℝ) + 1)⁻¹ • b i)).aestronglyMeasurable.sub
        (hpsi x).aestronglyMeasurable).const_mul ((n : ℝ) + 1))
      (Eventually.of_forall fun ζ ↦ by
        have hg : HasDerivAt (fun t : ℝ ↦ x + t • b i) (b i) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b i)).const_add x
        have hf0 : HasFDerivAt (fun z ↦ dPsi ζ z) (innerSL ℝ (gPsi ζ x))
            (x + (0 : ℝ) • b i) := by
          simpa using hasFDerivAt_dualPsi hA1 ζ x
        have hd : HasDerivAt (fun t : ℝ ↦ dPsi ζ (x + t • b i)) ⟪b i, gPsi ζ x⟫ 0 := by
          simpa [Function.comp_def, real_inner_comm] using hf0.comp_hasDerivAt (0 : ℝ) hg
        rw [hasDerivAt_iff_tendsto_slope] at hd
        have h1d : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        exact (hd.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1d
          (Eventually.of_forall fun _ ↦ ne_of_gt (inv_pos.2 (by positivity))))).congr
          fun n ↦ by dsimp only [dPsi]; simp [slope_def_module])
  exact (Finset.aestronglyMeasurable_sum Finset.univ
    fun i _ ↦ (hcoord i).smul_const (b i)).congr
    (Eventually.of_forall fun ζ ↦ by rw [Finset.sum_apply]; exact b.sum_repr' _)

/-- Under `[FiniteDimensional ℝ E]` and `[IsFiniteMeasure P]`, `gradPsi ... · x` is integrable. -/
theorem integrable_gradPsi [FiniteDimensional ℝ E] [IsProbabilityMeasure ν] [IsFiniteMeasure P]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv) (x : E) :
    Integrable (fun ζ ↦ gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x) P :=
  Integrable.of_bound (aestronglyMeasurable_gradPsi hA1 x) G
    (Eventually.of_forall fun ζ ↦ norm_gradPsi_le hA1 ζ x)

/-- In finite dimensions, `dualOuterObj` is Fréchet differentiable at every `x`. -/
theorem hasFDerivAt_dualOuterObj [FiniteDimensional ℝ E] [IsProbabilityMeasure ν]
    [IsFiniteMeasure P] (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (x : E) :
    HasFDerivAt (dualOuterObj P ν lam beta ell c fStar)
      (innerSL ℝ (∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x ∂P)) x := by
  have hpsi := (assumption1_iff.1 hA1).2.2.2.2.2.2.2.2.1
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ)
    (F := fun z ζ ↦ dualPsi ν lam beta ell c fStar ζ z)
    (F' := fun z ζ ↦ innerSL ℝ (gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ z))
    (bound := fun _ ↦ G) Filter.univ_mem
    (Eventually.of_forall fun z ↦ (hpsi z).aestronglyMeasurable) (hpsi x)
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_gradPsi hA1 x))
    (Eventually.of_forall fun ζ z _ ↦ by
      rw [innerSL_apply_norm]
      exact norm_gradPsi_le hA1 ζ z)
    (integrable_const G)
    (Eventually.of_forall fun ζ z _ ↦ hasFDerivAt_dualPsi hA1 ζ z)
  rw [(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).integral_comp_comm (integrable_gradPsi hA1 x)] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by rw [dualOuterObj_def])

/-- Outer descent lemma with directional smoothness constant
`K = G^2 * (lam * beta)⁻¹ * M + L`. -/
theorem dualOuterObj_descent_le [FiniteDimensional ℝ E] [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv) (x y : E) :
    dualOuterObj P ν lam beta ell c fStar y ≤ dualOuterObj P ν lam beta ell c fStar x +
      ⟪∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x ∂P, y - x⟫ +
      (G ^ 2 * (lam * beta)⁻¹ * M + L) / 2 * ‖y - x‖ ^ 2 := by
  have hpsi := (assumption1_iff.1 hA1).2.2.2.2.2.2.2.2.1
  let K := G ^ 2 * (lam * beta)⁻¹ * M + L
  let gPsi : Ω → E → E := gradPsi ν lam beta ell gradEll c fStar fStarDeriv
  let dPsi : Ω → E → ℝ := dualPsi ν lam beta ell c fStar
  have hg := integrable_gradPsi hA1 x
  have hi : Integrable (fun ζ ↦ ⟪gPsi ζ x, y - x⟫) P :=
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).flip (y - x)).integrable_comp hg
  have hxi : Integrable (fun ζ ↦ dPsi ζ x + ⟪gPsi ζ x, y - x⟫) P := (hpsi x).add hi
  have hxc : Integrable (fun ζ ↦ (dPsi ζ x + ⟪gPsi ζ x, y - x⟫) + K / 2 * ‖y - x‖ ^ 2) P :=
    hxi.add (integrable_const _)
  have hle := integral_mono (hpsi y) hxc fun ζ ↦ dualPsi_le_add_inner_add_quadratic hA1 ζ x y
  have hin : ∫ ζ, ⟪gPsi ζ x, y - x⟫ ∂P = ⟪∫ ζ, gPsi ζ x ∂P, y - x⟫ := by
    rw [show (fun ζ ↦ ⟪gPsi ζ x, y - x⟫) = fun ζ ↦ ⟪y - x, gPsi ζ x⟫ by
        ext ζ; exact real_inner_comm _ _,
      integral_inner hg, real_inner_comm]
  rw [integral_add hxi (integrable_const _), integral_add (hpsi x) hi, hin, integral_const,
    probReal_univ, one_smul] at hle
  simpa only [dualOuterObj_def, K, add_assoc] using hle

/-- Global `(2 * G^2 * M * (lam * beta)⁻¹ + L)`-smoothness of `dualOuterObj`. -/
theorem hasLipschitzGrad_dualOuterObj [FiniteDimensional ℝ E] [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv) :
    HasLipschitzGrad (2 * G ^ 2 * M * (lam * beta)⁻¹ + L)
      (dualOuterObj P ν lam beta ell c fStar)
      (fun x ↦ ∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x ∂P) := by
  obtain ⟨hl, hb, hG, hL, hM⟩ := a1_pos hA1
  refine ⟨by positivity, hasFDerivAt_dualOuterObj hA1, fun x y ↦ ?_⟩
  rw [← integral_sub (integrable_gradPsi hA1 x) (integrable_gradPsi hA1 y)]
  exact (norm_integral_le_integral_norm _).trans (integral_le_const_of_ae
    ((integrable_gradPsi hA1 x).sub (integrable_gradPsi hA1 y)).norm
    (Eventually.of_forall fun ζ ↦ norm_gradPsi_sub_le hA1 ζ y x))

end InnerOuterDiff

/-! ### Gradient approximation error bounds -/

section GradientErrorBound

variable {E Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {P ν : Measure Ω} {μ_eta : Measure Ω'} {lam beta G L M : ℝ}
  {ell : E → Ω → ℝ} {gradEll : E → Ω → E} {c : Ω → Ω → ℝ} {fStar fStarDeriv : ℝ → ℝ}

/-- Pointwise gradient approximation error bound. -/
theorem norm_outerGradExact_sub_gradPsi_le
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (x : E) (ζ : Ω) (η : ℝ) :
    ‖outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ η -
        gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x‖ ≤
      G * |innerGradExact ν lam beta ell c fStarDeriv x ζ η| := by
  obtain ⟨ηStar, hmin⟩ := (assumption1_iff.1 hA1).2.2.2.2.2.2.2.1 x ζ
  rw [gradPsi_eq_outerGradExact_of_isMinOn hA1 hmin]
  have hle := norm_outerGradExact_sub_outerGradExact_eta_le hA1 x ζ η ηStar
  rwa [integral_fStarDeriv_eq_one_of_isMinOn hA1 hmin, ← abs_sub_comm,
    ← innerGradExact_def] at hle

/-- `outerGradExact` is globally `(G * M * (lam * beta)⁻¹)`-Lipschitz in `η`. -/
theorem lipschitz_outerGradExact_eta [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (x : E) (ζ : Ω) (η₁ η₂ : ℝ) :
    ‖outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ η₁ -
        outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ η₂‖ ≤
      G * M * (lam * beta)⁻¹ * |η₁ - η₂| := by
  obtain ⟨hl, hb, _, hf, _, hF', _⟩ := assumption1_iff.1 hA1
  have hgen := norm_outerGradExact_sub_gen hA1 ζ x x η₂ η₁
  rw [sub_self, norm_zero, mul_zero, zero_mul, add_zero] at hgen
  have hint := integral_le_const_of_ae ((hF' x ζ η₁).sub (hF' x ζ η₂)).abs
    (Eventually.of_forall fun ξ ↦
      abs_fStarDeriv_sub_eta_le (mul_pos hl hb) hf (ell x ξ - lam * c ζ ξ) η₁ η₂)
  simp only [Pi.sub_apply] at hint
  nlinarith [(a1_pos hA1).2.2.1.le]

/-- Continuity of `η ↦ outerGradExact ... x ζ η`. -/
theorem continuous_outerGradExact_eta [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv) (x : E) (ζ : Ω) :
    Continuous (fun η ↦ outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ η) :=
  let ⟨hl, hb, hG, _, hM⟩ := a1_pos hA1
  (LipschitzWith.of_dist_le_mul (K := ⟨G * M * (lam * beta)⁻¹, by positivity⟩)
    fun η₁ η₂ ↦ by
      simp only [dist_eq_norm]
      exact lipschitz_outerGradExact_eta hA1 x ζ η₁ η₂).continuous

/-- Gradient approximation error bound for a fixed `ζ`. -/
theorem grad_error_bound [IsProbabilityMeasure ν] [IsProbabilityMeasure μ_eta]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    {ε : ℝ} (hε : 0 ≤ ε) {x : E} {ζ : Ω} {etaHat : Ω' → ℝ}
    (heta_meas : AEMeasurable etaHat μ_eta)
    (hmem : MemLp (fun ω ↦ innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat ω)) 2 μ_eta)
    (herr : ∫ ω, innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat ω) ^ 2 ∂μ_eta ≤
      (ε / G) ^ 2) :
    ‖gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x -
        ∫ ω, outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ (etaHat ω) ∂μ_eta‖ ^ 2 ≤
      ε ^ 2 := by
  let gPsi_zx := gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x
  let oGE_xζ := outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ
  let iGE_xζ := innerGradExact ν lam beta ell c fStarDeriv x ζ
  by_cases hE : CompleteSpace E
  · have hG := (a1_pos hA1).2.2.1
    have hdom : Integrable (fun ω ↦ ‖gPsi_zx‖ + G * |iGE_xζ (etaHat ω)|) μ_eta :=
      (integrable_const _).add ((hmem.integrable one_le_two).abs.const_mul G)
    have ho_int : Integrable (fun ω ↦ oGE_xζ (etaHat ω)) μ_eta := hdom.mono'
      ((continuous_outerGradExact_eta hA1 x ζ).comp_aestronglyMeasurable
        heta_meas.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        linarith [norm_outerGradExact_sub_gradPsi_le hA1 x ζ (etaHat ω),
          norm_le_norm_sub_add (oGE_xζ (etaHat ω)) gPsi_zx])
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    change ‖gPsi_zx - ∫ ω, oGE_xζ (etaHat ω) ∂μ_eta‖ ≤ ε
    rw [show gPsi_zx = ∫ _ : Ω', gPsi_zx ∂μ_eta by simp,
      ← integral_sub (integrable_const _) ho_int]
    have h1 := (norm_integral_le_integral_norm (fun ω ↦ gPsi_zx - oGE_xζ (etaHat ω))).trans
      (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((hmem.integrable one_le_two).abs.const_mul G)
        (Eventually.of_forall fun ω ↦ by
          dsimp only; rw [norm_sub_rev]; exact norm_outerGradExact_sub_gradPsi_le hA1 x ζ _))
    rw [integral_const_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left ((integral_le_sqrt_integral_sq hmem.abs).trans
      (Real.sqrt_le_sqrt (by simpa only [Pi.abs_apply, sq_abs] using herr))) hG.le
    rw [Real.sqrt_sq (div_nonneg hε hG.le), mul_div_cancel₀ _ hG.ne'] at h2
    exact h1.trans h2
  · obtain ⟨ηStar, hmin⟩ := (assumption1_iff.1 hA1).2.2.2.2.2.2.2.1 x ζ
    rw [gradPsi_eq_outerGradExact_of_isMinOn hA1 hmin, outerGradExact_def,
      integral_of_not_completeSpace hE, integral_of_not_completeSpace hE, sub_zero, norm_zero,
      zero_pow two_ne_zero]
    exact sq_nonneg ε

/-- Intermediate expected squared gradient error bound over `ζ ~ P` and `etaHat ζ ~ μ_eta`. -/
theorem outer_grad_error_bound_sq [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ_eta]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    {ε : ℝ} (hε : 0 ≤ ε) {x : E} {etaHat : Ω → Ω' → ℝ}
    (hgrad_meas : AEStronglyMeasurable
      (fun ζ ↦ gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x) P)
    (hhat_meas : AEStronglyMeasurable (fun ζ ↦
      ∫ ω, outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ (etaHat ζ ω) ∂μ_eta) P)
    (heta_meas : ∀ᵐ ζ ∂P, AEMeasurable (etaHat ζ) μ_eta)
    (hmem : ∀ᵐ ζ ∂P, MemLp
      (fun ω ↦ innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat ζ ω)) 2 μ_eta)
    (herr : ∀ᵐ ζ ∂P, ∫ ω,
      innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat ζ ω) ^ 2 ∂μ_eta ≤ (ε / G) ^ 2) :
    ∫ ζ, ‖gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x -
        ∫ ω, outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ (etaHat ζ ω) ∂μ_eta‖ ^ 2
        ∂P ≤ ε ^ 2 := by
  have hpt : ∀ᵐ ζ ∂P, ‖gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x -
      ∫ ω, outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ (etaHat ζ ω) ∂μ_eta‖ ^ 2 ≤
        ε ^ 2 := by
    filter_upwards [heta_meas, hmem, herr] with ζ h1 h2 h3
    exact grad_error_bound hA1 hε h1 h2 h3
  have hm : AEStronglyMeasurable (fun ζ ↦ ‖gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x -
      ∫ ω, outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ (etaHat ζ ω) ∂μ_eta‖ ^ 2) P :=
    (hgrad_meas.sub hhat_meas).norm.pow 2
  exact integral_le_const_of_ae (Integrable.of_bound hm (ε ^ 2) (hpt.mono fun ζ hζ ↦ by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))] using hζ)) hpt

/-- Outer expected gradient approximation error bound over `ζ ~ P` and `etaHat ζ ~ μ_eta`. -/
theorem outer_grad_error_bound [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ_eta]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    {ε : ℝ} (hε : 0 ≤ ε) {x : E} {etaHat : Ω → Ω' → ℝ}
    (hgrad_meas : AEStronglyMeasurable
      (fun ζ ↦ gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x) P)
    (hhat_meas : AEStronglyMeasurable (fun ζ ↦
      ∫ ω, outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ (etaHat ζ ω) ∂μ_eta) P)
    (heta_meas : ∀ᵐ ζ ∂P, AEMeasurable (etaHat ζ) μ_eta)
    (hmem : ∀ᵐ ζ ∂P, MemLp
      (fun ω ↦ innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat ζ ω)) 2 μ_eta)
    (herr : ∀ᵐ ζ ∂P, ∫ ω,
      innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat ζ ω) ^ 2 ∂μ_eta ≤ (ε / G) ^ 2) :
    ‖(∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x ∂P) -
        ∫ ζ, ∫ ω, outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ (etaHat ζ ω) ∂μ_eta
          ∂P‖ ^ 2 ≤ ε ^ 2 := by
  let gPsi : Ω → E := fun ζ ↦ gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x
  let h : Ω → E := fun ζ ↦
    ∫ ω, outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ (etaHat ζ ω) ∂μ_eta
  have hg : Integrable gPsi P :=
    Integrable.of_bound hgrad_meas G (Eventually.of_forall fun ζ ↦ norm_gradPsi_le hA1 ζ x)
  have hpt : ∀ᵐ ζ ∂P, ‖gPsi ζ - h ζ‖ ≤ ε := by
    filter_upwards [heta_meas, hmem, herr] with ζ h1 h2 h3
    nlinarith [grad_error_bound hA1 hε h1 h2 h3, norm_nonneg (gPsi ζ - h ζ)]
  have hh : Integrable h P :=
    (integrable_const (G + ε)).mono' hhat_meas (hpt.mono fun ζ hζ ↦ by
      rw [norm_sub_rev] at hζ
      linarith [norm_le_norm_sub_add (h ζ) (gPsi ζ), norm_gradPsi_le hA1 ζ x])
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [← integral_sub hg hh]
  exact (norm_integral_le_integral_norm _).trans (integral_le_const_of_ae (hg.sub hh).norm hpt)

end GradientErrorBound

end Papers.arxiv_2503_22923

end
