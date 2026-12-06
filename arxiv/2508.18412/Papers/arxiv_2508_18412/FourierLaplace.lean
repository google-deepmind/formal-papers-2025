module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingcheng Lu, Li Wang, Jeff Calder,
   "Controlling instability in the Vlasov-Poisson system through moment-based optimization",
   arXiv:2508.18412, https://arxiv.org/abs/2508.18412v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_18412.HermiteBasis
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spatial Fourier and Temporal Laplace Transforms with Hermite Fourier Estimates

This module formalizes the spatial Fourier transform (`spaceFourier`, `spaceFourierOn`) and
one-sided temporal Laplace transform (`timeLaplace`) needed in Section 3.2 (`main_v1.tex`,
lines 640–686) of `arXiv:2508.18412v1`, together with derivative and causal-convolution
identities, integrability of the asymmetric Hermite basis $\mathcal{H}_n$, its exact closed-form
Fourier transform, and its uniform $L^\infty$ and Laplace bounds.

## Main declarations

- `Papers.arxiv_2508_18412.spaceFourier`, `Papers.arxiv_2508_18412.spaceFourierOn`,
  `Papers.arxiv_2508_18412.spaceFourier_eq_realFourierIntegral`,
  `Papers.arxiv_2508_18412.spaceFourier_deriv`,
  `Papers.arxiv_2508_18412.spaceFourierOn_deriv_periodic`: spatial Fourier transforms, Mathlib
  `𝓕` bridge, and whole-line / periodic derivative identities.
- `Papers.arxiv_2508_18412.timeLaplace`,
  `Papers.arxiv_2508_18412.integrableOn_causalConv_mul_cexp`,
  `Papers.arxiv_2508_18412.timeLaplace_causalConv`,
  `Papers.arxiv_2508_18412.timeLaplace_deriv`: one-sided Laplace transform, causal convolution
  theorem, and derivative identity.
- `Papers.arxiv_2508_18412.spaceFourier_hermiteBasisFn_zero`,
  `Papers.arxiv_2508_18412.spaceFourier_hermiteBasisFn_succ`,
  `Papers.arxiv_2508_18412.spaceFourier_hermiteBasisFn_eq`,
  `Papers.arxiv_2508_18412.spaceFourier_hermiteBasisFn_nonvacuity`,
  `Papers.arxiv_2508_18412.norm_spaceFourier_hermiteBasisFn_le`,
  `Papers.arxiv_2508_18412.norm_timeLaplace_spaceFourier_hermiteBasisFn_le`: closed-form Fourier
  transform and uniform $L^\infty$ / Laplace bounds for $\mathcal{H}_n$.

## Source correspondence

- Fourier–Laplace transforms (`main_v1.tex:640–663`): `spaceFourier`, `spaceFourierOn`,
  `timeLaplace`, `timeLaplace_causalConv`, `timeLaplace_deriv`.
- Asymmetric Hermite Fourier identity and uniform decay (`main_v1.tex:662, 675, 685`):
  `spaceFourier_hermiteBasisFn_zero`, `spaceFourier_hermiteBasisFn_succ`,
  `spaceFourier_hermiteBasisFn_eq`, `norm_spaceFourier_hermiteBasisFn_le`,
  `norm_timeLaplace_spaceFourier_hermiteBasisFn_le`.
-/

public section

namespace Papers.arxiv_2508_18412

open MeasureTheory Filter Topology Real Complex

/-! ### 1. Spatial Fourier and Temporal Laplace Transforms -/

/-- Spatial Fourier transform $\widehat{g}(\xi) = \int_{\mathbb{R}} g(x) e^{-i\xi x}\,dx$. -/
noncomputable def spaceFourier (g : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, g x * Complex.exp (-Complex.I * ξ * x)

theorem spaceFourier_def (g : ℝ → ℂ) (ξ : ℝ) :
    spaceFourier g ξ = ∫ x : ℝ, g x * Complex.exp (-Complex.I * ξ * x) := by
  unfold spaceFourier; rfl

/-- Spatial Fourier integral on a measurable set $s \subseteq \mathbb{R}$,
$\widehat{g}_s(\xi) = \int_s g(x) e^{-i\xi x}\,dx$. -/
noncomputable def spaceFourierOn (s : Set ℝ) (g : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x in s, g x * Complex.exp (-Complex.I * ξ * x)

theorem spaceFourierOn_def (s : Set ℝ) (g : ℝ → ℂ) (ξ : ℝ) :
    spaceFourierOn s g ξ = ∫ x in s, g x * Complex.exp (-Complex.I * ξ * x) := by
  unfold spaceFourierOn; rfl

theorem spaceFourierOn_univ (g : ℝ → ℂ) (ξ : ℝ) :
    spaceFourierOn Set.univ g ξ = spaceFourier g ξ := by
  rw [spaceFourierOn_def, spaceFourier_def, Measure.restrict_univ]

/-- Bridge between `spaceFourier` (angular frequency $\xi$) and Mathlib's `𝓕`
(`Real.fourierIntegral` via `FourierTransform.fourier`) evaluated at $\xi / (2\pi)$. -/
theorem spaceFourier_eq_realFourierIntegral (g : ℝ → ℂ) (ξ : ℝ) :
    spaceFourier g ξ = FourierTransform.fourier g (ξ / (2 * Real.pi)) := by
  rw [spaceFourier_def, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm (g x)]
  congr 2
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

/-- Spatial Fourier derivative identity
$\widehat{g'}(\xi) = i\xi \widehat{g}(\xi)$ on $\mathbb{R}$. -/
theorem spaceFourier_deriv {g : ℝ → ℂ} (hg_int : Integrable g volume)
    (hg_diff : Differentiable ℝ g) (hg'_int : Integrable (deriv g) volume) (ξ : ℝ) :
    spaceFourier (deriv g) ξ = Complex.I * ξ * spaceFourier g ξ := by
  rw [spaceFourier_eq_realFourierIntegral, spaceFourier_eq_realFourierIntegral,
    Real.fourier_deriv hg_int hg_diff hg'_int]
  simp only [smul_eq_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-- Real-valued spatial Fourier derivative identity on $\mathbb{R}$. -/
theorem spaceFourier_ofReal_deriv {g : ℝ → ℝ} (hg_int : Integrable g volume)
    (hg_diff : Differentiable ℝ g) (hg'_int : Integrable (deriv g) volume) (ξ : ℝ) :
    spaceFourier (fun x ↦ ((deriv g x : ℝ) : ℂ)) ξ =
      Complex.I * ξ * spaceFourier (fun x ↦ ((g x : ℝ) : ℂ)) ξ := by
  have hg_C : Integrable (fun x ↦ ((g x : ℝ) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hg_int
  have hg_diff_C : Differentiable ℝ (fun x ↦ ((g x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp hg_diff
  have hderiv_eq : (fun x ↦ ((deriv g x : ℝ) : ℂ)) = deriv (fun x ↦ ((g x : ℝ) : ℂ)) := by
    ext x
    exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hg_diff x).hasDerivAt).deriv).symm
  rw [hderiv_eq]
  exact spaceFourier_deriv hg_C hg_diff_C
    (by rw [← hderiv_eq]; exact Complex.ofRealCLM.integrable_comp hg'_int) ξ

/-- Periodic spatial Fourier derivative identity on $[a, b]$:
$\int_a^b g'(x) e^{-i\xi x}\,dx = i\xi \int_a^b g(x) e^{-i\xi x}\,dx$ whenever $g(a) = g(b)$
and $e^{-i\xi a} = e^{-i\xi b}$. -/
theorem spaceFourierOn_deriv_periodic {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℂ}
    (hg_diff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ g x)
    (hg'_int : IntervalIntegrable (deriv g) volume a b) (hper_g : g a = g b) (ξ : ℝ)
    (hper_exp : Complex.exp (-Complex.I * ξ * a) = Complex.exp (-Complex.I * ξ * b)) :
    spaceFourierOn (Set.Ioc a b) (deriv g) ξ =
      Complex.I * ξ * spaceFourierOn (Set.Ioc a b) g ξ := by
  rw [spaceFourierOn_def, spaceFourierOn_def, ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le hab]
  let F : ℝ → ℂ := fun x ↦ g x * Complex.exp (-Complex.I * ξ * x)
  let F' : ℝ → ℂ := fun x ↦ deriv g x * Complex.exp (-Complex.I * ξ * x) -
    Complex.I * ξ * (g x * Complex.exp (-Complex.I * ξ * x))
  have hF_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt F (F' x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp (-Complex.I * ξ * y))
        (-Complex.I * ξ * Complex.exp (-Complex.I * ξ * x)) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ -Complex.I * ξ * (y : ℂ)) (-Complex.I * ξ) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-Complex.I * ξ)
      refine hlin.cexp.congr_deriv ?_
      ring
    refine ((hg_diff x hx).hasDerivAt.mul hexp).congr_deriv ?_
    dsimp only [F']
    ring
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    fun x hx ↦ (hg_diff x hx).continuousAt.continuousWithinAt
  have h1_int : IntervalIntegrable (fun x ↦ deriv g x * Complex.exp (-Complex.I * ξ * x))
      volume a b :=
    hg'_int.mul_continuousOn
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-Complex.I * ξ * x)).continuousOn
  have h2_int :
      IntervalIntegrable (fun x ↦ Complex.I * ξ * (g x * Complex.exp (-Complex.I * ξ * x)))
        volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact ContinuousOn.const_mul (hg_cont.mul
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-Complex.I * ξ * x)).continuousOn) _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (h1_int.sub h2_int)
  have hbd : F b - F a = 0 := by
    dsimp only [F]
    rw [hper_g, hper_exp, sub_self]
  rw [hbd, intervalIntegral.integral_sub h1_int h2_int, intervalIntegral.integral_const_mul] at hftc
  exact eq_of_sub_eq_zero hftc

/-- Real-valued periodic spatial Fourier derivative identity on $[a, b]$. -/
theorem spaceFourierOn_ofReal_deriv_periodic {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg_diff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ g x)
    (hg'_int : IntervalIntegrable (deriv g) volume a b) (hper_g : g a = g b) (ξ : ℝ)
    (hper_exp : Complex.exp (-Complex.I * ξ * a) = Complex.exp (-Complex.I * ξ * b)) :
    spaceFourierOn (Set.Ioc a b) (fun x ↦ ((deriv g x : ℝ) : ℂ)) ξ =
      Complex.I * ξ * spaceFourierOn (Set.Ioc a b) (fun x ↦ ((g x : ℝ) : ℂ)) ξ := by
  let gC : ℝ → ℂ := fun x ↦ (g x : ℂ)
  have hdiff_C : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ gC x := fun x hx ↦
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hg_diff x hx).hasDerivAt).differentiableAt
  have hderiv_ae : ∀ x ∈ Set.Icc a b, deriv gC x = ((deriv g x : ℝ) : ℂ) := fun x hx ↦
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hg_diff x hx).hasDerivAt).deriv
  have hg'_int_C : IntervalIntegrable (deriv gC) volume a b := by
    have h_int : IntervalIntegrable (fun x ↦ ((deriv g x : ℝ) : ℂ)) volume a b :=
      ⟨Complex.ofRealCLM.integrable_comp hg'_int.1, Complex.ofRealCLM.integrable_comp hg'_int.2⟩
    refine IntervalIntegrable.congr (fun x hx ↦ ?_) h_int
    rw [Set.uIoc_of_le hab] at hx
    exact (hderiv_ae x (Set.Ioc_subset_Icc_self hx)).symm
  have hper_C : gC a = gC b := congrArg Complex.ofReal hper_g
  have hres := spaceFourierOn_deriv_periodic hab hdiff_C hg'_int_C hper_C ξ hper_exp
  have hcongr : spaceFourierOn (Set.Ioc a b) (deriv gC) ξ =
      spaceFourierOn (Set.Ioc a b) (fun x ↦ ((deriv g x : ℝ) : ℂ)) ξ := by
    rw [spaceFourierOn_def, spaceFourierOn_def]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [hderiv_ae x (Set.Ioc_subset_Icc_self hx)]
  rwa [← hcongr]

/-- One-sided temporal Laplace transform
$\mathcal{L}[h](s) = \int_0^\infty h(t) e^{-st}\,dt$. -/
noncomputable def timeLaplace (h : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), h t * Complex.exp (-s * t)

theorem timeLaplace_def (h : ℝ → ℂ) (s : ℂ) :
    timeLaplace h s = ∫ t in Set.Ioi (0 : ℝ), h t * Complex.exp (-s * t) := by
  unfold timeLaplace; rfl

private noncomputable def shearHomeo (c : ℝ) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (p.1 - c * p.2, p.2)
  invFun p := (p.1 + c * p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma measurePreserving_shearHomeo (c : ℝ) :
    MeasurePreserving (shearHomeo c) (volume.prod volume) (volume.prod volume) := by
  refine ⟨(shearHomeo c).continuous.measurable, ?_⟩
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (shearHomeo c).continuous.measurable hs, ← lintegral_indicator_one hs]
  have hf_meas :
      Measurable (fun p : ℝ × ℝ ↦ s.indicator (fun _ ↦ (1 : ENNReal)) (shearHomeo c p)) :=
    (measurable_one.indicator hs).comp (shearHomeo c).continuous.measurable
  have hswap1 :
      ∫⁻ p : ℝ × ℝ, s.indicator (fun _ ↦ (1 : ENNReal)) (shearHomeo c p)
        ∂(volume.prod volume) =
      ∫⁻ y : ℝ, ∫⁻ x : ℝ, s.indicator (fun _ ↦ (1 : ENNReal)) (x - c * y, y) := by
    rw [lintegral_prod _ hf_meas.aemeasurable, lintegral_lintegral_swap hf_meas.aemeasurable]
    rfl
  have hshift :
      (∫⁻ y : ℝ, ∫⁻ x : ℝ, s.indicator (fun _ ↦ (1 : ENNReal)) (x - c * y, y)) =
      ∫⁻ y : ℝ, ∫⁻ u : ℝ, s.indicator (fun _ ↦ (1 : ENNReal)) (u, y) := by
    congr 1 with y
    exact lintegral_sub_right_eq_self (fun u ↦ s.indicator (fun _ ↦ (1 : ENNReal)) (u, y))
      (c * y)
  have hswap2 :
      (∫⁻ y : ℝ, ∫⁻ u : ℝ, s.indicator (fun _ ↦ (1 : ENNReal)) (u, y)) =
      ∫⁻ p : ℝ × ℝ, s.indicator 1 p ∂(volume.prod volume) := by
    rw [lintegral_lintegral_swap]
    · exact (lintegral_prod _ (measurable_one.indicator hs).aemeasurable).symm
    · exact ((measurable_one.indicator hs).comp measurable_swap).aemeasurable
  have hcomp_eq :
      (volume.prod volume) (⇑(shearHomeo c) ⁻¹' s) =
      ∫⁻ p : ℝ × ℝ, s.indicator (fun _ ↦ (1 : ENNReal)) (shearHomeo c p)
        ∂(volume.prod volume) := by
    rw [← lintegral_indicator_one ((shearHomeo c).continuous.measurable hs)]
    rfl
  rw [hcomp_eq, hswap1, hshift, hswap2, lintegral_indicator_one hs]

private lemma integrable_causalConv_prod {a b : ℝ → ℂ} {s : ℂ}
    (ha : IntegrableOn (fun τ ↦ a τ * Complex.exp (-s * τ)) (Set.Ioi 0))
    (hb : IntegrableOn (fun u ↦ b u * Complex.exp (-s * u)) (Set.Ioi 0)) :
    Integrable (Function.uncurry fun t τ : ℝ ↦
      (Set.Ioi (0 : ℝ)).indicator (fun r ↦ a r * Complex.exp (-s * r)) τ *
      (Set.Ioi (0 : ℝ)).indicator (fun r ↦ b r * Complex.exp (-s * r)) (t - τ))
      (volume.prod volume) := by
  let F₁ : ℝ → ℂ := (Set.Ioi (0 : ℝ)).indicator (fun r ↦ a r * Complex.exp (-s * r))
  let F₂ : ℝ → ℂ := (Set.Ioi (0 : ℝ)).indicator (fun r ↦ b r * Complex.exp (-s * r))
  have hF₁_int : Integrable F₁ volume := (integrable_indicator_iff measurableSet_Ioi).2 ha
  have hF₂_int : Integrable F₂ volume := (integrable_indicator_iff measurableSet_Ioi).2 hb
  have hprod : Integrable (fun q : ℝ × ℝ ↦ F₂ q.1 * F₁ q.2) (volume.prod volume) :=
    hF₂_int.mul_prod hF₁_int
  have hcomp := ((measurePreserving_shearHomeo 1).integrable_comp_emb
    (shearHomeo 1).measurableEmbedding).2 hprod
  refine hcomp.congr (Filter.Eventually.of_forall fun p ↦ ?_)
  change F₂ (p.1 - 1 * p.2) * F₁ p.2 = F₁ p.2 * F₂ (p.1 - p.2)
  rw [one_mul, mul_comm]

private lemma causalConv_eq_integral_indicator (a b : ℝ → ℂ) (s : ℂ) (t : ℝ) :
    (Set.Ioi (0 : ℝ)).indicator (fun r ↦ (∫ τ in (0 : ℝ)..r, a τ * b (r - τ)) *
      Complex.exp (-s * r)) t =
    ∫ τ : ℝ,
      (Set.Ioi (0 : ℝ)).indicator (fun r ↦ a r * Complex.exp (-s * r)) τ *
      (Set.Ioi (0 : ℝ)).indicator (fun r ↦ b r * Complex.exp (-s * r)) (t - τ) := by
  by_cases ht : 0 < t
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
    have hrew :
        (fun τ : ℝ ↦
          (Set.Ioi (0 : ℝ)).indicator (fun r ↦ a r * Complex.exp (-s * r)) τ *
          (Set.Ioi (0 : ℝ)).indicator (fun r ↦ b r * Complex.exp (-s * r)) (t - τ)) =
        (Set.Ioo (0 : ℝ) t).indicator
          (fun τ ↦ a τ * b (t - τ) * Complex.exp (-s * t)) := by
      ext τ
      by_cases hτ : 0 < τ <;> by_cases hτt : τ < t
      · have hmem : τ ∈ Set.Ioo (0 : ℝ) t := ⟨hτ, hτt⟩
        have hdiff : t - τ ∈ Set.Ioi (0 : ℝ) := sub_pos.mpr hτt
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (Set.mem_Ioi.mpr hτ),
          Set.indicator_of_mem hdiff]
        have hexp : Complex.exp (-s * τ) * Complex.exp (-s * (t - τ)) = Complex.exp (-s * t) := by
          rw [← Complex.exp_add]
          congr 1
          ring
        rw [Complex.ofReal_sub]
        calc
          a τ * Complex.exp (-s * τ) * (b (t - τ) * Complex.exp (-s * (t - τ)))
              = a τ * b (t - τ) * (Complex.exp (-s * τ) * Complex.exp (-s * (t - τ))) := by ring
          _ = a τ * b (t - τ) * Complex.exp (-s * t) := by rw [hexp]
      · have hnot : τ ∉ Set.Ioo (0 : ℝ) t := fun h ↦ hτt h.2
        have hndiff : t - τ ∉ Set.Ioi (0 : ℝ) := by simp [Set.mem_Ioi]; linarith
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hndiff, mul_zero]
      · have hnot : τ ∉ Set.Ioo (0 : ℝ) t := fun h ↦ hτ h.1
        rw [Set.indicator_of_notMem hnot,
          Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hτ), zero_mul]
      · have hnot : τ ∉ Set.Ioo (0 : ℝ) t := fun h ↦ hτ h.1
        rw [Set.indicator_of_notMem hnot,
          Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hτ), zero_mul]
    rw [hrew, integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_mul_const]
  · rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr ht)]
    have hzero : ∀ τ : ℝ,
        (Set.Ioi (0 : ℝ)).indicator (fun r ↦ a r * Complex.exp (-s * r)) τ *
        (Set.Ioi (0 : ℝ)).indicator (fun r ↦ b r * Complex.exp (-s * r)) (t - τ) = 0 := by
      intro τ
      by_cases hτ : 0 < τ
      · have hndiff : ¬(0 < t - τ) := by linarith
        rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hndiff), mul_zero]
      · rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hτ), zero_mul]
    rw [integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ hzero τ), integral_zero]

/-- Integrability of the weighted causal convolution $(a * b)(t) e^{-st}$ on $(0, \infty)$. -/
theorem integrableOn_causalConv_mul_cexp {a b : ℝ → ℂ} {s : ℂ}
    (ha : IntegrableOn (fun τ ↦ a τ * Complex.exp (-s * τ)) (Set.Ioi 0))
    (hb : IntegrableOn (fun u ↦ b u * Complex.exp (-s * u)) (Set.Ioi 0)) :
    IntegrableOn (fun t ↦ (∫ τ in (0 : ℝ)..t, a τ * b (t - τ)) * Complex.exp (-s * t))
      (Set.Ioi 0) := by
  have hprod := integrable_causalConv_prod ha hb
  have hleft := hprod.integral_prod_left
  have hrew :
      (Set.Ioi (0 : ℝ)).indicator
        (fun r ↦ (∫ τ in (0 : ℝ)..r, a τ * b (r - τ)) * Complex.exp (-s * r)) =
      fun t : ℝ ↦ ∫ τ : ℝ,
        (Set.Ioi (0 : ℝ)).indicator (fun r ↦ a r * Complex.exp (-s * r)) τ *
        (Set.Ioi (0 : ℝ)).indicator (fun r ↦ b r * Complex.exp (-s * r)) (t - τ) :=
    funext (causalConv_eq_integral_indicator a b s)
  rw [← integrable_indicator_iff measurableSet_Ioi, hrew]
  exact hleft

/-- Laplace transform of causal convolution:
$\mathcal{L}[(a * b)](s) = \mathcal{L}[a](s)\,\mathcal{L}[b](s)$. -/
theorem timeLaplace_causalConv {a b : ℝ → ℂ} {s : ℂ}
    (ha : IntegrableOn (fun τ ↦ a τ * Complex.exp (-s * τ)) (Set.Ioi 0))
    (hb : IntegrableOn (fun u ↦ b u * Complex.exp (-s * u)) (Set.Ioi 0)) :
    timeLaplace (fun t ↦ ∫ τ in (0 : ℝ)..t, a τ * b (t - τ)) s =
      timeLaplace a s * timeLaplace b s := by
  let F₁ : ℝ → ℂ := (Set.Ioi (0 : ℝ)).indicator (fun r ↦ a r * Complex.exp (-s * r))
  let F₂ : ℝ → ℂ := (Set.Ioi (0 : ℝ)).indicator (fun r ↦ b r * Complex.exp (-s * r))
  have hprod := integrable_causalConv_prod ha hb
  rw [timeLaplace_def, ← integral_indicator measurableSet_Ioi]
  have hrew :
      (∫ t : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun r ↦
        (∫ τ in (0 : ℝ)..r, a τ * b (r - τ)) * Complex.exp (-s * r)) t) =
      ∫ t : ℝ, ∫ τ : ℝ, F₁ τ * F₂ (t - τ) := by
    congr 1 with t
    exact causalConv_eq_integral_indicator a b s t
  rw [hrew, integral_integral_swap hprod]
  have hinner : ∀ τ : ℝ, (∫ t : ℝ, F₁ τ * F₂ (t - τ)) = F₁ τ * ∫ u : ℝ, F₂ u := by
    intro τ
    rw [integral_const_mul, integral_sub_right_eq_self F₂ τ]
  have houter : (∫ τ : ℝ, ∫ t : ℝ, F₁ τ * F₂ (t - τ)) =
      ∫ τ : ℝ, F₁ τ * ∫ u : ℝ, F₂ u := by
    congr 1 with τ
    exact hinner τ
  rw [houter, integral_mul_const]
  dsimp only [F₁, F₂]
  rw [integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi,
    timeLaplace_def, timeLaplace_def]

/-- Laplace transform of the time derivative:
$\mathcal{L}[u'](s) = -u(0) + s\,\mathcal{L}[u](s)$. -/
theorem timeLaplace_deriv {u : ℝ → ℂ} {s : ℂ}
    (hu_cont : ContinuousWithinAt u (Set.Ici 0) 0)
    (hu_diff : ∀ t ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ u t)
    (hu_int : IntegrableOn (fun t ↦ u t * Complex.exp (-s * t)) (Set.Ioi 0))
    (hu'_int : IntegrableOn (fun t ↦ deriv u t * Complex.exp (-s * t)) (Set.Ioi 0))
    (hu_lim : Tendsto (fun t : ℝ ↦ u t * Complex.exp (-s * t)) atTop (𝓝 0)) :
    timeLaplace (deriv u) s = -u 0 + s * timeLaplace u s := by
  let F : ℝ → ℂ := fun t ↦ u t * Complex.exp (-s * t)
  let F' : ℝ → ℂ := fun t ↦ deriv u t * Complex.exp (-s * t) -
    s * (u t * Complex.exp (-s * t))
  have hF_cont : ContinuousWithinAt F (Set.Ici 0) 0 :=
    hu_cont.mul ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-s * t)).continuousWithinAt)
  have hF_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt F (F' t) t := by
    intro t ht
    have hexp : HasDerivAt (fun r : ℝ ↦ Complex.exp (-s * r))
        (-s * Complex.exp (-s * t)) t := by
      have hlin : HasDerivAt (fun r : ℝ ↦ -s * (r : ℂ)) (-s) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-s)
      refine hlin.cexp.congr_deriv ?_
      ring
    refine ((hu_diff t ht).hasDerivAt.mul hexp).congr_deriv ?_
    dsimp only [F']
    ring
  have hF'_int : IntegrableOn F' (Set.Ioi 0) := hu'_int.sub (hu_int.const_mul s)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv hF'_int hu_lim
  have hF0 : F 0 = u 0 := by
    dsimp only [F]
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [hF0, zero_sub] at hftc
  dsimp only [F'] at hftc
  rw [integral_sub hu'_int (hu_int.const_mul s), integral_const_mul,
    ← timeLaplace_def, ← timeLaplace_def] at hftc
  exact eq_add_of_sub_eq hftc

/-! ### 2. Exact Fourier Transform and Uniform $L^\infty$ Bound of `hermiteBasisFn` -/

private lemma integrable_pow_mul_exp_neg_half_sq (d : ℕ) :
    Integrable (fun v : ℝ ↦ v ^ d * Real.exp (-(v ^ 2 / 2))) volume := by
  have hdom_int : Integrable (fun v : ℝ ↦
      Real.exp (-(1 / 2 : ℝ) * v ^ 2) +
        (4 : ℝ) ^ d * (d.factorial : ℝ) * Real.exp (-(1 / 4 : ℝ) * v ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).add
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _)
  refine hdom_int.mono' (by fun_prop : Continuous fun v : ℝ ↦
      v ^ d * Real.exp (-(v ^ 2 / 2))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow]
  have hexp_half : Real.exp (-(v ^ 2 / 2)) = Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by
    congr 1; ring
  have hpow_le : |v| ^ d ≤ 1 + (v ^ 2) ^ d := by
    by_cases hv : |v| ≤ 1
    · exact le_trans (pow_le_one₀ (abs_nonneg v) hv) (le_add_of_nonneg_right (by positivity))
    · have hv1 : 1 ≤ |v| := le_of_not_ge hv
      have h2 : |v| ^ d ≤ |v| ^ (2 * d) := pow_le_pow_right₀ hv1 (by omega)
      rw [pow_mul, sq_abs] at h2
      exact le_trans h2 (le_add_of_nonneg_left zero_le_one)
  have hfac := Real.pow_div_factorial_le_exp (v ^ 2 / 4) (by positivity) d
  have hfac' : (v ^ 2) ^ d ≤ (4 : ℝ) ^ d * (d.factorial : ℝ) * Real.exp (v ^ 2 / 4) := by
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at hfac
    linarith
  have hterm1 : (1 : ℝ) * Real.exp (-(v ^ 2 / 2)) = Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by
    rw [one_mul, hexp_half]
  have hterm2 : (v ^ 2) ^ d * Real.exp (-(v ^ 2 / 2)) ≤
      (4 : ℝ) ^ d * (d.factorial : ℝ) * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by
    calc
      (v ^ 2) ^ d * Real.exp (-(v ^ 2 / 2))
          ≤ ((4 : ℝ) ^ d * (d.factorial : ℝ) * Real.exp (v ^ 2 / 4)) *
              Real.exp (-(v ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_right hfac' (Real.exp_pos _).le
      _ = (4 : ℝ) ^ d * (d.factorial : ℝ) *
            (Real.exp (v ^ 2 / 4) * Real.exp (-(v ^ 2 / 2))) := by ring
      _ = (4 : ℝ) ^ d * (d.factorial : ℝ) * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by
            rw [← Real.exp_add]; congr 2; ring
  calc
    |v| ^ d * Real.exp (-(v ^ 2 / 2))
        ≤ (1 + (v ^ 2) ^ d) * Real.exp (-(v ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
    _ = 1 * Real.exp (-(v ^ 2 / 2)) + (v ^ 2) ^ d * Real.exp (-(v ^ 2 / 2)) := add_mul _ _ _
    _ ≤ Real.exp (-(1 / 2 : ℝ) * v ^ 2) +
          (4 : ℝ) ^ d * (d.factorial : ℝ) * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by
          rw [hterm1]
          exact add_le_add_right hterm2 _

private lemma integrable_eval_mul_exp_neg_half_sq (P : Polynomial ℝ) :
    Integrable (fun v : ℝ ↦ Polynomial.eval v P * Real.exp (-(v ^ 2 / 2))) volume := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hrew : (fun v : ℝ ↦ Polynomial.eval v (p + q) * Real.exp (-(v ^ 2 / 2))) =
        fun v : ℝ ↦ Polynomial.eval v p * Real.exp (-(v ^ 2 / 2)) +
          Polynomial.eval v q * Real.exp (-(v ^ 2 / 2)) := by
      ext v; rw [Polynomial.eval_add, add_mul]
    rw [hrew]; exact hp.add hq
  | monomial d c =>
    have hrew : (fun v : ℝ ↦ Polynomial.eval v (Polynomial.monomial d c) *
        Real.exp (-(v ^ 2 / 2))) =
        fun v : ℝ ↦ c * (v ^ d * Real.exp (-(v ^ 2 / 2))) := by
      ext v; rw [Polynomial.eval_monomial, mul_assoc]
    rw [hrew]; exact (integrable_pow_mul_exp_neg_half_sq d).const_mul c

/-- Integrability of the real asymmetric Hermite basis function `hermiteBasisFn n` on $\mathbb{R}$.
-/
theorem integrable_hermiteBasisFn (n : ℕ) :
    Integrable (hermiteBasisFn n) volume := by
  let P : Polynomial ℝ := Polynomial.C (Real.sqrt (hermiteNormConst n))⁻¹ *
    Polynomial.map (algebraMap ℤ ℝ) (Polynomial.hermite n)
  have hrew : hermiteBasisFn n = fun v ↦ Polynomial.eval v P * Real.exp (-(v ^ 2 / 2)) := by
    ext v
    rw [hermiteBasisFn_def, normProbHermite_def, probHermite_def, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map]
    simp [P, div_eq_mul_inv]
    ring
  rw [hrew]
  exact integrable_eval_mul_exp_neg_half_sq P

/-- Integrability of the complex-cast asymmetric Hermite basis function `hermiteBasisFn n` on
$\mathbb{R}$. -/
theorem integrable_hermiteBasisFn_complex (n : ℕ) :
    Integrable (fun v : ℝ ↦ (hermiteBasisFn n v : ℂ)) volume :=
  Complex.ofRealCLM.integrable_comp (integrable_hermiteBasisFn n)

/-- Base Fourier transform of the zeroth asymmetric Hermite function (`main_v1.tex:662`):
$\widehat{\mathcal{H}}_0(\omega) = (2\pi)^{1/4} e^{-\omega^2/2}$. -/
theorem spaceFourier_hermiteBasisFn_zero (ω : ℝ) :
    spaceFourier (fun v ↦ (hermiteBasisFn 0 v : ℂ)) ω =
      (2 * Real.pi : ℂ) ^ ((1 : ℂ) / 4) * Complex.exp (-(ω ^ 2 / 2 : ℝ)) := by
  rw [spaceFourier_def]
  have hconst : (2 * Real.pi : ℂ) ^ ((1 : ℂ) / 4) =
      (((Real.sqrt (Real.sqrt (2 * Real.pi)))⁻¹ * Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
    have hpos : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      show ((1 : ℂ) / 4) = ((1 / 4 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hpos]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hpos]
    have hinv : ((2 * Real.pi) ^ (1 / 2 * (1 / 2 : ℝ)))⁻¹ =
        (2 * Real.pi) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_neg hpos]; norm_num
    rw [hinv, ← Real.rpow_add (by positivity)]
    norm_num
  have hrew :
      (fun v : ℝ ↦ (hermiteBasisFn 0 v : ℂ) * Complex.exp (-Complex.I * ω * v)) =
      fun v : ℝ ↦ ((Real.sqrt (Real.sqrt (2 * Real.pi)))⁻¹ : ℂ) *
        (Complex.exp (Complex.I * (-ω : ℂ) * v) * Complex.exp (-(1 / 2 : ℂ) * v ^ 2)) := by
    ext v
    rw [hermiteBasisFn_def, normProbHermite_def, probHermite_zero, hermiteNormConst_def]
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, one_div]
    rw [Complex.ofReal_mul, Complex.ofReal_inv]
    push_cast
    have hexp1 : Complex.exp (-Complex.I * ↑ω * ↑v) =
        Complex.exp (Complex.I * -↑ω * ↑v) := by congr 1; ring
    have hexp2 : Complex.exp (-(↑v ^ 2 / 2)) = Complex.exp (-(2 : ℂ)⁻¹ * (↑v : ℂ) ^ 2) := by
      congr 1; ring
    rw [hexp1, hexp2]
    ring
  rw [hrew, integral_const_mul,
    fourierIntegral_gaussian (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re) (-ω)]
  have hpi_half : (Real.pi / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * Real.pi) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
      push_cast; ring
    rw [hdiv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      ← Real.sqrt_eq_rpow]
  have hexp_w : Complex.exp (-((-ω : ℂ) ^ 2) / (4 * (1 / 2 : ℂ))) =
      Complex.exp (-(ω ^ 2 / 2 : ℝ)) := by
    congr 1; push_cast; ring
  rw [hpi_half, hexp_w, hconst]
  push_cast
  ring

/-- Inductive Fourier step for $\mathcal{H}_{n+1}$:
$\widehat{\mathcal{H}}_{n+1}(\omega)
= \frac{-i\omega}{\sqrt{n+1}} \widehat{\mathcal{H}}_n(\omega)$. -/
theorem spaceFourier_hermiteBasisFn_succ (n : ℕ) (ω : ℝ) :
    spaceFourier (fun v ↦ (hermiteBasisFn (n + 1) v : ℂ)) ω =
      (-Complex.I * ω / Real.sqrt ((n : ℝ) + 1)) *
        spaceFourier (fun v ↦ (hermiteBasisFn n v : ℂ)) ω := by
  have hderiv : deriv (fun v : ℝ ↦ (hermiteBasisFn n v : ℂ)) =
      fun v : ℝ ↦ (-Real.sqrt ((n : ℝ) + 1) : ℂ) * (hermiteBasisFn (n + 1) v : ℂ) := by
    ext v
    have hC := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt v
      (hasDerivAt_hermiteBasisFn n v)).deriv
    change deriv (fun y : ℝ ↦ (hermiteBasisFn n y : ℂ)) v =
      ((-Real.sqrt ((n : ℝ) + 1) * hermiteBasisFn (n + 1) v : ℝ) : ℂ) at hC
    rw [hC, Complex.ofReal_mul, Complex.ofReal_neg]
  have hf_int : Integrable (fun v : ℝ ↦ (hermiteBasisFn n v : ℂ)) volume :=
    integrable_hermiteBasisFn_complex n
  have hf_diff : Differentiable ℝ (fun v : ℝ ↦ (hermiteBasisFn n v : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp (differentiable_hermiteBasisFn n)
  have hf'_int : Integrable (deriv (fun v : ℝ ↦ (hermiteBasisFn n v : ℂ))) volume := by
    rw [hderiv]
    exact (integrable_hermiteBasisFn_complex (n + 1)).const_mul _
  have hsf := spaceFourier_deriv hf_int hf_diff hf'_int ω
  have hpull : spaceFourier (deriv (fun v : ℝ ↦ (hermiteBasisFn n v : ℂ))) ω =
      (-Real.sqrt ((n : ℝ) + 1) : ℂ) *
        spaceFourier (fun v ↦ (hermiteBasisFn (n + 1) v : ℂ)) ω := by
    rw [hderiv, spaceFourier_def, spaceFourier_def, ← integral_const_mul]
    congr 1 with v
    ring
  rw [hpull] at hsf
  have hsn : (-Real.sqrt ((n : ℝ) + 1) : ℂ) ≠ 0 := by
    have hs_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hs_pos.ne')
  calc
    spaceFourier (fun v ↦ (hermiteBasisFn (n + 1) v : ℂ)) ω
        = ((-Real.sqrt ((n : ℝ) + 1) : ℂ) *
            spaceFourier (fun v ↦ (hermiteBasisFn (n + 1) v : ℂ)) ω) /
            (-Real.sqrt ((n : ℝ) + 1) : ℂ) := (mul_div_cancel_left₀ _ hsn).symm
    _ = (Complex.I * ω * spaceFourier (fun v ↦ (hermiteBasisFn n v : ℂ)) ω) /
            (-Real.sqrt ((n : ℝ) + 1) : ℂ) := by rw [hsf]
    _ = (-Complex.I * ω / Real.sqrt ((n : ℝ) + 1)) *
            spaceFourier (fun v ↦ (hermiteBasisFn n v : ℂ)) ω := by ring

/-- Exact closed-form Fourier transform of the $n$-th asymmetric Hermite basis function:
$\widehat{\mathcal{H}}_n(\omega) = (2\pi)^{1/4} \frac{(-i\omega)^n}{\sqrt{n!}} e^{-\omega^2/2}$. -/
theorem spaceFourier_hermiteBasisFn_eq (n : ℕ) (ω : ℝ) :
    spaceFourier (fun v ↦ (hermiteBasisFn n v : ℂ)) ω =
      (2 * Real.pi : ℂ) ^ ((1 : ℂ) / 4) *
        ((-Complex.I * ω) ^ n / Real.sqrt (n.factorial : ℝ)) *
        Complex.exp (-(ω ^ 2 / 2 : ℝ)) := by
  induction n with
  | zero =>
    simp [spaceFourier_hermiteBasisFn_zero]
  | succ n ih =>
    rw [spaceFourier_hermiteBasisFn_succ, ih]
    have hfac : Real.sqrt ((n + 1).factorial : ℝ) =
        Real.sqrt ((n : ℝ) + 1) * Real.sqrt (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity),
        Nat.cast_add, Nat.cast_one]
    rw [hfac, pow_succ]
    push_cast
    ring

/-- Non-vacuity check on `spaceFourier_hermiteBasisFn_eq` at $n = 0$ and $n = 1$, including
non-vanishing of $\widehat{\mathcal{H}}_1(1)$. -/
theorem spaceFourier_hermiteBasisFn_nonvacuity (ω : ℝ) :
    spaceFourier (fun v ↦ (hermiteBasisFn 0 v : ℂ)) ω =
      (2 * Real.pi : ℂ) ^ ((1 : ℂ) / 4) * Complex.exp (-(ω ^ 2 / 2 : ℝ)) ∧
    spaceFourier (fun v ↦ (hermiteBasisFn 1 v : ℂ)) ω =
      (2 * Real.pi : ℂ) ^ ((1 : ℂ) / 4) * (-Complex.I * ω) * Complex.exp (-(ω ^ 2 / 2 : ℝ)) ∧
    spaceFourier (fun v ↦ (hermiteBasisFn 1 v : ℂ)) 1 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [spaceFourier_hermiteBasisFn_eq]
  · simp [spaceFourier_hermiteBasisFn_eq]
  · rw [spaceFourier_hermiteBasisFn_eq]
    have hpi : (2 * Real.pi : ℂ) ^ ((1 : ℂ) / 4) ≠ 0 := by
      have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        show ((1 : ℂ) / 4) = ((1 / 4 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow hpos.le, Complex.ofReal_ne_zero]
      exact (Real.rpow_pos_of_pos hpos _).ne'
    simp only [Nat.factorial_one, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one,
      pow_one, div_one]
    exact mul_ne_zero (mul_ne_zero hpi (by simp)) (Complex.exp_ne_zero _)

/-- Uniform $L^\infty$ Fourier bound (`main_v1.tex:685`):
$\|\widehat{\mathcal{H}}_n(\omega)\| \le (2\pi)^{1/4}$ for all $n \in \mathbb{N}$ and
$\omega \in \mathbb{R}$. -/
theorem norm_spaceFourier_hermiteBasisFn_le (n : ℕ) (ω : ℝ) :
    ‖spaceFourier (fun v ↦ (hermiteBasisFn n v : ℂ)) ω‖ ≤ (2 * Real.pi) ^ ((1 : ℝ) / 4) := by
  rw [spaceFourier_hermiteBasisFn_eq, norm_mul, norm_mul, norm_div, norm_pow]
  have hpi_norm : ‖(2 * Real.pi : ℂ) ^ ((1 : ℂ) / 4)‖ = (2 * Real.pi) ^ ((1 : ℝ) / 4) := by
    have hpos : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      show ((1 : ℂ) / 4) = ((1 / 4 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hpos, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hpos _)]
  have hnum : ‖-Complex.I * (ω : ℂ)‖ ^ n = |ω| ^ n := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hden : ‖(Real.sqrt (n.factorial : ℝ) : ℂ)‖ = Real.sqrt (n.factorial : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hexp : ‖Complex.exp (-(ω ^ 2 / 2 : ℝ))‖ = Real.exp (-(ω ^ 2 / 2)) := by
    rw [show (-(ω ^ 2 / 2 : ℝ) : ℂ) = ((-(ω ^ 2 / 2) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have htail : (|ω| ^ n / Real.sqrt (n.factorial : ℝ)) * Real.exp (-(ω ^ 2 / 2)) ≤ 1 := by
    have hnn : 0 ≤ (|ω| ^ n / Real.sqrt (n.factorial : ℝ)) * Real.exp (-(ω ^ 2 / 2)) := by
      positivity
    have hsq : ((|ω| ^ n / Real.sqrt (n.factorial : ℝ)) * Real.exp (-(ω ^ 2 / 2))) ^ 2 ≤ 1 := by
      rw [mul_pow, div_pow, pow_right_comm, sq_abs,
        Real.sq_sqrt (Nat.cast_nonneg n.factorial), ← Real.exp_nat_mul]
      have hexp2 : (2 : ℕ) * -(ω ^ 2 / 2) = -(ω ^ 2) := by push_cast; ring
      rw [hexp2]
      have hle := Real.pow_div_factorial_le_exp (ω ^ 2) (sq_nonneg ω) n
      calc
        ((ω ^ 2) ^ n / (n.factorial : ℝ)) * Real.exp (-(ω ^ 2))
            ≤ Real.exp (ω ^ 2) * Real.exp (-(ω ^ 2)) :=
              mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  rw [hpi_norm, hnum, hden, hexp, mul_assoc]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _) htail

/-- Laplace–Fourier integrability on $(0, \infty)$ for $\widehat{\mathcal{H}}_n(\xi t) e^{-st}$
when $\mathrm{Re}(s) > 0$. -/
theorem integrableOn_spaceFourier_hermiteBasisFn_mul_cexp (n : ℕ) (ξ : ℝ) {s : ℂ}
    (hs : 0 < s.re) :
    IntegrableOn
      (fun t ↦ spaceFourier (fun v ↦ (hermiteBasisFn n v : ℂ)) (ξ * t) * Complex.exp (-s * t))
      (Set.Ioi 0) := by
  let f : ℝ → ℂ := fun t ↦ spaceFourier (fun v ↦ (hermiteBasisFn n v : ℂ)) (ξ * t)
  have hf_cont : Continuous f := by
    have hrew : f = fun t ↦ (2 * Real.pi : ℂ) ^ ((1 : ℂ) / 4) *
        ((-Complex.I * (ξ * t : ℝ)) ^ n / Real.sqrt (n.factorial : ℝ)) *
        Complex.exp (-((ξ * t) ^ 2 / 2 : ℝ)) := by
      ext t; exact spaceFourier_hermiteBasisFn_eq n (ξ * t)
    rw [hrew]; fun_prop
  have hdom_int : IntegrableOn
      (fun t : ℝ ↦ (2 * Real.pi) ^ ((1 : ℝ) / 4) * Real.exp (-s.re * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul _
  refine hdom_int.mono' ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
  · exact (hf_cont.mul (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-s * t)))
      |>.aestronglyMeasurable.restrict
  · rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (norm_spaceFourier_hermiteBasisFn_le n (ξ * t))
      (Real.exp_pos _).le

/-- Laplace–Fourier bound for $\mathcal{H}_{N+1}$ (`main_v1.tex:675, 685`):
for $\mathrm{Re}(s) > 0$,
$\|\mathcal{L}[t \mapsto \widehat{\mathcal{H}}_{N+1}(\xi t)](s)\|
\le (2\pi)^{1/4} / \mathrm{Re}(s)$. -/
theorem norm_timeLaplace_spaceFourier_hermiteBasisFn_le (N : ℕ) (ξ : ℝ) {s : ℂ}
    (hs : 0 < s.re) :
    ‖timeLaplace (fun t ↦ spaceFourier (fun v ↦ (hermiteBasisFn (N + 1) v : ℂ)) (ξ * t)) s‖ ≤
      (2 * Real.pi) ^ ((1 : ℝ) / 4) / s.re := by
  let f : ℝ → ℂ := fun t ↦ spaceFourier (fun v ↦ (hermiteBasisFn (N + 1) v : ℂ)) (ξ * t)
  have hdom_int : IntegrableOn
      (fun t : ℝ ↦ (2 * Real.pi) ^ ((1 : ℝ) / 4) * Real.exp (-s.re * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul _
  have hbound : ∀ t : ℝ,
      ‖f t * Complex.exp (-s * t)‖ ≤ (2 * Real.pi) ^ ((1 : ℝ) / 4) * Real.exp (-s.re * t) := by
    intro t
    rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (norm_spaceFourier_hermiteBasisFn_le (N + 1) (ξ * t))
      (Real.exp_pos _).le
  rw [timeLaplace_def]
  have hle := norm_integral_le_of_norm_le hdom_int (Filter.Eventually.of_forall hbound)
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 0, mul_zero,
    Real.exp_zero] at hle
  calc
    ‖∫ t in Set.Ioi (0 : ℝ), f t * Complex.exp (-s * t)‖
        ≤ (2 * Real.pi) ^ ((1 : ℝ) / 4) * (-1 / -s.re) := hle
    _ = (2 * Real.pi) ^ ((1 : ℝ) / 4) / s.re := by ring

end Papers.arxiv_2508_18412
