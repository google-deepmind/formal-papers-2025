module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. V. Anikin,
   "Complexity of Radon transforms", arXiv:2506.18911 (v3),
   https://arxiv.org/abs/2506.18911 (DOI: 10.54546/NaturalSciRev.100501).
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18911.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

import PaperLib.Analysis.RadonTransform.GaussianInversion
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Planar Fourier Slice Theorem, Shear Parametrization, and Polar Inversion (`arXiv:2506.18911v3`)

This module formalizes Section 2 of I. V. Anikin, *Complexity of Radon transforms*
(`arXiv:2506.18911v3`, *Natural Sci.Rev.* 2 (2025) 5, 100501), together with the uniform-in-angle
Schwartz regularity and decay estimates for `Papers.«arxiv-2506.18911».radonTransform2D` required
by downstream Radon inversion formulas:

1. **Polar Fourier slice theorem**: $L^1$ slice integrability of $\tau \mapsto
   \mathcal{R}[f](\tau, \varphi)$ and equivalence between the polar 2D Fourier transform
   $\mathcal{F}[f](\lambda, \varphi)$ and the 1D Fourier transform of the radial Radon profile in
   both unitary $2\pi$-normalized and angular-frequency conventions.
2. **Shear-coordinate derivation**: the measure-preserving shear equivalence $(z, x_2) \mapsto
   (z - \xi x_2, x_2)$, the slope Radon transform $\int_{\mathbb{R}} f(z - \xi x_2, x_2)\,dx_2$,
   the shear 2D Fourier slice formula at $\xi = q_2 / q_1$, and the $|\cos\varphi|$ Jacobian bridge
   to `radonTransform2D`.
3. **Cartesian and polar 2D Fourier inversion**: explicit $(2\pi)^{-2}$-normalized Cartesian and
   polar 2D Fourier inversion formulas on $L^1(\mathbb{R}^2)$ (under continuity and $L^1$ Fourier
   integrability) and on the Schwartz space $\mathcal{S}(\mathbb{R}^2; \mathbb{C})$ (making explicit
   the $(2\pi)^{-2}$ measure normalization suppressed by the paper's bracketed-measure convention).
4. **Schwartz regularity and uniform angular decay**: smoothness, Schwartz-space lift via inverse 1D
   Fourier slice transformation, uniform-in-angle polynomial-times-derivative bounds, uniform
   $C / (1 + \tau^2)$ decay for $\mathcal{R}[f]$, $\partial_\tau \mathcal{R}[f]$, and
   $\partial_\tau^2 \mathcal{R}[f]$, joint continuity on $\mathbb{R} \times \mathbb{R}$, and joint
   product integrability against $\mathrm{vol} \otimes \mu$ for any finite angular measure $\mu$.

## Main declarations

- `Papers.«arxiv-2506.18911».integrable_radonTransform2D`,
  `Papers.«arxiv-2506.18911».fourier_radonTransform2D`,
  `Papers.«arxiv-2506.18911».fourier2DPolar_eq_angularFourier1D`: $L^1$ radial slice integrability
  and the polar 2D Fourier slice theorem.
- `Papers.«arxiv-2506.18911».radonShearEquiv`,
  `Papers.«arxiv-2506.18911».measurePreserving_radonShearEquiv`,
  `Papers.«arxiv-2506.18911».radonSlopeTransform`,
  `Papers.«arxiv-2506.18911».fourier2D_shear_mul_eq`,
  `Papers.«arxiv-2506.18911».fourier2D_shear_eq`,
  `Papers.«arxiv-2506.18911».radonSlopeTransform_eq_abs_cos_mul_radonTransform2D`,
  `Papers.«arxiv-2506.18911».radonTransform2D_eq_inv_abs_cos_mul_radonSlopeTransform`:
  shear-coordinate Fubini derivation and polar-to-slope Jacobian conversion.
- `Papers.«arxiv-2506.18911».fourier2D_inversion`,
  `Papers.«arxiv-2506.18911».fourier2D_polar_inversion`,
  `Papers.«arxiv-2506.18911».fourier2D_polar_inversion_schwartz`: Cartesian and polar 2D Fourier
  inversion.
- `Papers.«arxiv-2506.18911».radonTransform2DSliceFourier`,
  `Papers.«arxiv-2506.18911».radonTransform2DSchwartz`,
  `Papers.«arxiv-2506.18911».exists_uniform_radonTransform2D_seminorm_bound`,
  `Papers.«arxiv-2506.18911».continuous_uncurry_iteratedDeriv_radonTransform2D`,
  `Papers.«arxiv-2506.18911».integrable_uncurry_iteratedDeriv_radonTransform2D_prod`: Schwartz
  Radon slices, uniform angular seminorm bounds, joint continuity, and product integrability.

## Source correspondence

- Section 2 (`\label{FsTh}`):
  - `\label{F-t-3-dir}`, `\label{F-t-1-dir}`, `\label{F-t-4-dir}`: `integrable_radonTransform2D`,
    `integral_radonTransform2D`, `norm_radonTransform2D_integral_le`, `fourier_radonTransform2D`,
    `fourier2DPolar_eq_angularFourier1D`.
  - `\label{F-t-1-dir-2}`, `\label{Par-1}`, `\label{F-t-1-dir-3}`: `radonShearEquiv`,
    `measurePreserving_radonShearEquiv`, `radonSlopeTransform`, `integrable_radonSlopeTransform`,
    `fourier2D_shear_mul_eq`, `fourier2D_shear_eq`,
    `radonSlopeTransform_eq_abs_cos_mul_radonTransform2D`,
    `radonTransform2D_eq_inv_abs_cos_mul_radonSlopeTransform`.
  - `\label{Inv-F-t-2}`, `\label{Inv-F-t-2-2}`: `fourier2D_inversion`,
    `fourier2D_polar_inversion`, `fourier2D_polar_inversion_schwartz`,
    `radonTransform2DSliceFourier`, `radonTransform2DSchwartz`,
    `continuous_radonTransform2D_slice`, `radonTransform2DSchwartz_apply`,
    `contDiff_radonTransform2D_slice`, `exists_uniform_radonTransform2D_seminorm_bound`,
    `exists_uniform_iteratedDeriv_radonTransform2D_div_one_add_sq_bound`,
    `exists_uniform_radonTransform2D_div_one_add_sq_bound`,
    `exists_uniform_deriv_radonTransform2D_div_one_add_sq_bound`,
    `exists_uniform_iteratedDeriv_two_radonTransform2D_div_one_add_sq_bound`,
    `integrable_iteratedDeriv_radonTransform2D`, `integrable_deriv_radonTransform2D`,
    `continuous_uncurry_iteratedDeriv_radonTransform2D`, `continuous_uncurry_radonTransform2D`,
    `continuous_uncurry_deriv_radonTransform2D`,
    `continuous_uncurry_iteratedDeriv_two_radonTransform2D`,
    `integrable_uncurry_iteratedDeriv_radonTransform2D_prod`,
    `integrable_uncurry_radonTransform2D_prod`, `integrable_uncurry_deriv_radonTransform2D_prod`,
    `integrable_uncurry_iteratedDeriv_two_radonTransform2D_prod`.
-/

@[expose] public section

namespace Papers.arxiv_2506_18911

open MeasureTheory Real InnerProductSpace
open scoped Real ENNReal NNReal FourierTransform SchwartzMap

section PolarFourierSlice

/-- For $f \in L^1(\mathbb{R}^2; \mathbb{C})$ and any angle $\varphi \in \mathbb{R}$, the radial
Radon profile $\tau \mapsto \mathcal{R}[f](\tau, \varphi)$ is Lebesgue integrable over
$\mathbb{R}$. -/
theorem integrable_radonTransform2D {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : Integrable f volume) (φ : ℝ) :
    Integrable (fun τ : ℝ ↦ radonTransform2D f τ φ) volume := by
  simpa only [radonTransform2D_def] using
    MeasureTheory.integrable_radonTransform (radonDir φ) (norm_radonDir φ) hf

/-- Integrating $\tau \mapsto \mathcal{R}[f](\tau, \varphi)$ over $\mathbb{R}$ recovers the planar
integral $\int_{\mathbb{R}^2} f(x)\,dx$ for $f \in L^1(\mathbb{R}^2; \mathbb{C})$. -/
theorem integral_radonTransform2D {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : Integrable f volume) (φ : ℝ) :
    ∫ τ : ℝ, radonTransform2D f τ φ = ∫ x : EuclideanSpace ℝ (Fin 2), f x := by
  simpa only [radonTransform2D_def] using
    MeasureTheory.integral_radonTransform (radonDir φ) (norm_radonDir φ) hf

/-- $L^1$ slice contractivity $\int_{\mathbb{R}} \|\mathcal{R}[f](\tau, \varphi)\|\,d\tau \le
\int_{\mathbb{R}^2} \|f(x)\|\,dx$ for $f \in L^1(\mathbb{R}^2; \mathbb{C})$. -/
theorem norm_radonTransform2D_integral_le {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : Integrable f volume) (φ : ℝ) :
    ∫ τ : ℝ, ‖radonTransform2D f τ φ‖ ≤ ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ := by
  simpa only [radonTransform2D_def] using
    MeasureTheory.norm_radonTransform_integral_le (radonDir φ) (norm_radonDir φ) hf

/-- Unitary $2\pi$-normalized 1D Fourier slice identity: for $f \in L^1(\mathbb{R}^2; \mathbb{C})$
and $\varphi, \xi \in \mathbb{R}$,
$\mathcal{F}(\tau \mapsto \mathcal{R}[f](\tau, \varphi))(\xi) =
(\mathcal{F} f)(\xi \vec{\mathbf{n}}_\varphi)$. -/
theorem fourier_radonTransform2D {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : Integrable f volume) (φ ξ : ℝ) :
    𝓕 (fun τ : ℝ ↦ radonTransform2D f τ φ) ξ = 𝓕 f (ξ • radonDir φ) := by
  have hfun : (fun τ : ℝ ↦ radonTransform2D f τ φ) =
      MeasureTheory.radonTransform f (radonDir φ) :=
    funext fun τ ↦ radonTransform2D_def f τ φ
  rw [hfun]
  exact MeasureTheory.fourier_radonTransform (radonDir φ) (norm_radonDir φ) hf ξ

/-- Polar 2D Fourier slice theorem: for $f \in L^1(\mathbb{R}^2; \mathbb{C})$ and
$\lambda, \varphi \in \mathbb{R}$, the polar 2D Fourier transform $\mathcal{F}[f](\lambda, \varphi)$
equals the 1D angular-frequency Fourier transform of $\tau \mapsto \mathcal{R}[f](\tau, \varphi)$.
-/
theorem fourier2DPolar_eq_angularFourier1D {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : Integrable f volume) (lam φ : ℝ) :
    fourier2DPolar f lam φ =
      ∫ τ : ℝ, radonTransform2D f τ φ * Complex.exp (-Complex.I * (τ : ℂ) * (lam : ℂ)) := by
  have hfun : (fun τ : ℝ ↦ radonTransform2D f τ φ) =
      MeasureTheory.radonTransform f (radonDir φ) :=
    funext fun τ ↦ radonTransform2D_def f τ φ
  rw [fourier2DPolar_def, fourier2D_def,
    ← MeasureTheory.angularFourier1D_radonTransform (radonDir φ) (norm_radonDir φ) hf lam,
    ← hfun, MeasureTheory.angularFourier1D_apply]

end PolarFourierSlice

section ShearCoordinates

/-- Continuous $\mathbb{R}$-linear shear coordinate equivalence
$(\mathbb{R} \times \mathbb{R}) \simeq_L[\mathbb{R}] \mathbb{R}^2$ sending $(z, x_2)$ to
$(z - \xi x_2, x_2)$ with inverse $x \mapsto (x_0 + \xi x_1, x_1)$. -/
noncomputable def radonShearEquiv (xi : ℝ) : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![p.1 - xi * p.2, p.2]
  map_add' p q := by
    ext i
    fin_cases i <;> simp
    ring
  map_smul' c p := by
    ext i
    fin_cases i <;> simp
    ring
  invFun x := (x.ofLp 0 + xi * x.ofLp 1, x.ofLp 1)
  left_inv p := by ext <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> dsimp <;> fun_prop
  continuous_invFun :=
    ((PiLp.continuous_apply 2 _ 0).add
      (continuous_const.mul (PiLp.continuous_apply 2 _ 1))).prodMk
      (PiLp.continuous_apply 2 _ 1)

/-- Function-level unfolding of `Papers.«arxiv-2506.18911».radonShearEquiv`. -/
lemma radonShearEquiv_def (xi : ℝ) :
    (radonShearEquiv xi : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) =
      fun p ↦ WithLp.toLp 2 ![p.1 - xi * p.2, p.2] := rfl

@[simp, grind =]
theorem radonShearEquiv_apply (xi : ℝ) (p : ℝ × ℝ) :
    radonShearEquiv xi p = WithLp.toLp 2 ![p.1 - xi * p.2, p.2] := rfl

@[simp, grind =]
theorem radonShearEquiv_symm_apply (xi : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (radonShearEquiv xi).symm x = (x.ofLp 0 + xi * x.ofLp 1, x.ofLp 1) := rfl

private lemma measurePreserving_shearPair (xi : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 - xi * p.2, p.2))
      (volume.prod volume) (volume.prod volume) := by
  let g : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 - xi * p.2, p.2)
  have hg : Measurable g := by fun_prop
  refine ⟨hg, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hg hs, ← lintegral_indicator_one (hg hs), ← lintegral_indicator_one hs]
  have h1 : Measurable fun p : ℝ × ℝ ↦ (g ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞) p :=
    measurable_const.indicator (hg hs)
  have h2 : Measurable fun p : ℝ × ℝ ↦ s.indicator (1 : ℝ × ℝ → ℝ≥0∞) p :=
    measurable_const.indicator hs
  rw [lintegral_prod_symm _ h1.aemeasurable, lintegral_prod_symm _ h2.aemeasurable]
  congr 1 with x₂
  have hind : (fun z : ℝ ↦ (g ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞) (z, x₂)) =
      fun z : ℝ ↦ s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (z - xi * x₂, x₂) := rfl
  rw [hind, lintegral_sub_right_eq_self (fun z : ℝ ↦ s.indicator 1 (z, x₂)) (xi * x₂)]

/-- The shear coordinate equivalence `(z, x₂) ↦ (z - xi * x₂, x₂)` preserves 2D Lebesgue measure for
every slope parameter $\xi \in \mathbb{R}$. -/
theorem measurePreserving_radonShearEquiv (xi : ℝ) :
    MeasurePreserving (radonShearEquiv xi) (volume.prod volume) volume := by
  have hcomp : (radonShearEquiv xi : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) =
      MeasureTheory.planarEuclideanEquiv ∘ fun p : ℝ × ℝ ↦ (p.1 - xi * p.2, p.2) := by
    ext p : 1
    rw [Function.comp_apply, MeasureTheory.planarEuclideanEquiv_mk, radonShearEquiv_apply]
  rw [hcomp]
  have hpe : MeasurePreserving MeasureTheory.planarEuclideanEquiv (volume.prod volume) volume := by
    rw [← Measure.volume_eq_prod]
    exact MeasureTheory.measurePreserving_planarEuclideanEquiv
  exact hpe.comp (measurePreserving_shearPair xi)

/-- Slope-parametrized Radon line integral
$\mathcal{R}_{\mathrm{slope}}[f](z, \xi) = \int_{-\infty}^{+\infty} f(z - \xi x_2, x_2)\,dx_2$. -/
noncomputable def radonSlopeTransform (f : EuclideanSpace ℝ (Fin 2) → ℂ) (z xi : ℝ) : ℂ :=
  ∫ x₂ : ℝ, f (WithLp.toLp 2 ![z - xi * x₂, x₂])

/-- Function-level unfolding of `Papers.«arxiv-2506.18911».radonSlopeTransform`. -/
lemma radonSlopeTransform_def (f : EuclideanSpace ℝ (Fin 2) → ℂ) (z xi : ℝ) :
    radonSlopeTransform f z xi = ∫ x₂ : ℝ, f (WithLp.toLp 2 ![z - xi * x₂, x₂]) := rfl

@[simp, grind =]
theorem radonSlopeTransform_apply (f : EuclideanSpace ℝ (Fin 2) → ℂ) (z xi : ℝ) :
    radonSlopeTransform f z xi = ∫ x₂ : ℝ, f (WithLp.toLp 2 ![z - xi * x₂, x₂]) := rfl

/-- For $f \in L^1(\mathbb{R}^2; \mathbb{C})$ and any slope $\xi \in \mathbb{R}$, the intercept
profile $z \mapsto \mathcal{R}_{\mathrm{slope}}[f](z, \xi)$ belongs to $L^1(\mathbb{R};
\mathbb{C})$. -/
theorem integrable_radonSlopeTransform {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : Integrable f volume) (xi : ℝ) :
    Integrable (fun z : ℝ ↦ radonSlopeTransform f z xi) volume := by
  let e := (radonShearEquiv xi).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    measurePreserving_radonShearEquiv xi
  have hcomp : Integrable (fun p : ℝ × ℝ ↦ f (e p)) (volume.prod volume) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hf
  exact hcomp.integral_prod_left

/-- Shear-coordinate 2D Fourier slice identity along the ray $(q_1, \xi q_1)$: for every
$f \in L^1(\mathbb{R}^2; \mathbb{C})$ and $q_1, \xi \in \mathbb{R}$,
$\mathcal{F}[f](q_1, \xi q_1) = \int_{\mathbb{R}} \mathcal{R}_{\mathrm{slope}}[f](z, \xi)
e^{-i z q_1}\,dz$. -/
theorem fourier2D_shear_mul_eq {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : Integrable f volume)
    (q₁ xi : ℝ) :
    fourier2D f (WithLp.toLp 2 ![q₁, xi * q₁]) =
      ∫ z : ℝ, radonSlopeTransform f z xi * Complex.exp (-Complex.I * (z : ℂ) * (q₁ : ℂ)) := by
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![q₁, xi * q₁]
  let g : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun x ↦ f x * Complex.exp (-Complex.I * ⟪x, q⟫_ℝ)
  have hg_cont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (-Complex.I * ⟪x, q⟫_ℝ) := by fun_prop
  have hg_bdd : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖Complex.exp (-Complex.I * ⟪x, q⟫_ℝ)‖ ≤ 1 := fun x ↦ by
    have harg : -Complex.I * (⟪x, q⟫_ℝ : ℂ) = ((-⟪x, q⟫_ℝ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hg : Integrable g volume :=
    hf.mul_bdd hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall hg_bdd)
  let e := (radonShearEquiv xi).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    measurePreserving_radonShearEquiv xi
  have hg_comp : Integrable (fun p : ℝ × ℝ ↦ g (e p)) (volume.prod volume) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hg
  rw [fourier2D_apply, ← hmp.integral_comp' g, integral_prod _ hg_comp]
  congr 1 with z
  rw [radonSlopeTransform_apply, ← integral_mul_const]
  congr 1 with x₂
  have hinner : ⟪radonShearEquiv xi (z, x₂), q⟫_ℝ = z * q₁ := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [q, radonShearEquiv_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
    ring
  change f (radonShearEquiv xi (z, x₂)) *
      Complex.exp (-Complex.I * (⟪radonShearEquiv xi (z, x₂), q⟫_ℝ : ℂ)) = _
  rw [hinner, radonShearEquiv_apply]
  congr 2
  push_cast
  ring

/-- Shear-coordinate 2D Fourier slice identity for $f \in L^1(\mathbb{R}^2; \mathbb{C})$ and
$q_1 \neq 0$: setting $\xi = q_2 / q_1$,
$\mathcal{F}[f](q_1, q_2) = \int_{\mathbb{R}} \mathcal{R}_{\mathrm{slope}}[f](z, q_2 / q_1)
e^{-i z q_1}\,dz$. -/
theorem fourier2D_shear_eq {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : Integrable f volume)
    {q₁ q₂ : ℝ} (hq₁ : q₁ ≠ 0) :
    fourier2D f (WithLp.toLp 2 ![q₁, q₂]) =
      ∫ z : ℝ, radonSlopeTransform f z (q₂ / q₁) *
        Complex.exp (-Complex.I * (z : ℂ) * (q₁ : ℂ)) := by
  have hq : (WithLp.toLp 2 ![q₁, q₂] : EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 ![q₁, (q₂ / q₁) * q₁] := by
    rw [div_mul_cancel₀ q₂ hq₁]
  rw [hq]
  exact fourier2D_shear_mul_eq hf q₁ (q₂ / q₁)

/-- Jacobian relation between the polar Radon transform `radonTransform2D` and the slope-intercept
integral `radonSlopeTransform` when $\cos\varphi \neq 0$: along the line $x_1 \cos\varphi +
x_2 \sin\varphi = z \cos\varphi$ ($x_2 = s \cos\varphi + z \cos\varphi \sin\varphi$),
$\mathcal{R}[f](z \cos\varphi, \varphi) = |\cos\varphi|^{-1}
\mathcal{R}_{\mathrm{slope}}[f](z, \sin\varphi / \cos\varphi)$. -/
theorem radonTransform2D_mul_cos_eq_inv_abs_cos_mul_radonSlopeTransform
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (z : ℝ) {φ : ℝ} (hcos : Real.cos φ ≠ 0) :
    radonTransform2D f (z * Real.cos φ) φ =
      ((|Real.cos φ|⁻¹ : ℝ) : ℂ) *
        radonSlopeTransform f z (Real.sin φ / Real.cos φ) := by
  let g : ℝ → ℂ := fun x₂ ↦
    f (WithLp.toLp 2 ![z - (Real.sin φ / Real.cos φ) * x₂, x₂])
  have hcoord : ∀ s : ℝ,
      (z * Real.cos φ) • radonDir φ + s • radonPerp φ =
        WithLp.toLp 2 ![z - (Real.sin φ / Real.cos φ) *
          (Real.cos φ * s + z * Real.cos φ * Real.sin φ),
          Real.cos φ * s + z * Real.cos φ * Real.sin φ] := fun s ↦ by
    ext i
    fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        radonDir_ofLp_zero, radonPerp_ofLp_zero, Matrix.cons_val_zero]
      have hdiv : (Real.sin φ / Real.cos φ) *
          (Real.cos φ * s + z * Real.cos φ * Real.sin φ) =
          Real.sin φ * s + z * Real.sin φ ^ 2 := by
        field_simp [hcos]
      rw [hdiv]
      linear_combination z * Real.cos_sq_add_sin_sq φ
    · simp only [Fin.isValue, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        radonDir_ofLp_one, radonPerp_ofLp_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
  rw [radonTransform2D_eq_integral, radonSlopeTransform_apply]
  simp_rw [hcoord]
  change (∫ s : ℝ, g (Real.cos φ * s + z * Real.cos φ * Real.sin φ)) =
    ((|Real.cos φ|⁻¹ : ℝ) : ℂ) * ∫ x₂ : ℝ, g x₂
  rw [Measure.integral_comp_mul_left (fun v : ℝ ↦ g (v + z * Real.cos φ * Real.sin φ))
    (Real.cos φ), integral_add_right_eq_self g (z * Real.cos φ * Real.sin φ),
    Complex.real_smul, abs_inv]

/-- Radial-offset form of the slope-to-polar Jacobian relation when $\cos\varphi \neq 0$:
$\mathcal{R}[f](\tau, \varphi) = |\cos\varphi|^{-1}
\mathcal{R}_{\mathrm{slope}}[f](\tau / \cos\varphi, \sin\varphi / \cos\varphi)$. -/
theorem radonTransform2D_eq_inv_abs_cos_mul_radonSlopeTransform
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (τ : ℝ) {φ : ℝ} (hcos : Real.cos φ ≠ 0) :
    radonTransform2D f τ φ =
      ((|Real.cos φ|⁻¹ : ℝ) : ℂ) *
        radonSlopeTransform f (τ / Real.cos φ) (Real.sin φ / Real.cos φ) := by
  have hτ : τ = (τ / Real.cos φ) * Real.cos φ := (div_mul_cancel₀ τ hcos).symm
  conv_lhs => rw [hτ]
  exact radonTransform2D_mul_cos_eq_inv_abs_cos_mul_radonSlopeTransform f (τ / Real.cos φ) hcos

/-- Inverse Jacobian relation expressing `radonSlopeTransform` in terms of `radonTransform2D` when
$\cos\varphi \neq 0$:
$\mathcal{R}_{\mathrm{slope}}[f](z, \sin\varphi / \cos\varphi) = |\cos\varphi|\,
\mathcal{R}[f](z \cos\varphi, \varphi)$. -/
theorem radonSlopeTransform_eq_abs_cos_mul_radonTransform2D
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (z : ℝ) {φ : ℝ} (hcos : Real.cos φ ≠ 0) :
    radonSlopeTransform f z (Real.sin φ / Real.cos φ) =
      ((|Real.cos φ| : ℝ) : ℂ) * radonTransform2D f (z * Real.cos φ) φ := by
  have habs : ((|Real.cos φ| : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast abs_ne_zero.mpr hcos
  rw [radonTransform2D_mul_cos_eq_inv_abs_cos_mul_radonSlopeTransform f z hcos, ← mul_assoc,
    Complex.ofReal_inv, mul_inv_cancel₀ habs, one_mul]

end ShearCoordinates

section FourierInversion

/-- Cartesian 2D angular-frequency Fourier inversion formula: if
$f : \mathbb{R}^2 \to \mathbb{C}$ is continuous and integrable and $\mathcal{F} f \in
L^1(\mathbb{R}^2; \mathbb{C})$, then for every $x \in \mathbb{R}^2$,
$f(x) = (2\pi)^{-2} \int_{\mathbb{R}^2} e^{i \langle q, x \rangle}\,\mathcal{F}[f](q)\,dq$. -/
theorem fourier2D_inversion {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hcont : Continuous f) (hf : Integrable f volume) (hFf : Integrable (𝓕 f) volume)
    (x : EuclideanSpace ℝ (Fin 2)) :
    f x = ((2 * Real.pi) ^ 2 : ℂ)⁻¹ *
      ∫ q : EuclideanSpace ℝ (Fin 2), Complex.exp (Complex.I * ⟪q, x⟫_ℝ) * fourier2D f q := by
  have hinv : 𝓕⁻ (𝓕 f) x = f x := congrFun (hcont.fourierInv_fourier_eq hf hFf) x
  let H : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun v ↦ Complex.exp ((↑(2 * Real.pi * ⟪v, x⟫_ℝ) * Complex.I)) • 𝓕 f v
  have hscale := Measure.integral_comp_inv_smul_of_nonneg (μ := volume) H Real.two_pi_pos.le
  rw [finrank_euclideanSpace, Fintype.card_fin] at hscale
  have hH_eq : (fun q : EuclideanSpace ℝ (Fin 2) ↦ H ((2 * Real.pi)⁻¹ • q)) =
      fun q : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (Complex.I * ⟪q, x⟫_ℝ) * fourier2D f q := by
    ext q
    dsimp only [H, smul_eq_mul]
    rw [inner_smul_left, RCLike.conj_to_real, fourier2D_eq_fourier]
    have hmul : 2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪q, x⟫_ℝ) = ⟪q, x⟫_ℝ :=
      mul_inv_cancel_left₀ Real.two_pi_pos.ne' ⟪q, x⟫_ℝ
    rw [hmul]
    congr 2
    ring
  rw [← hH_eq, hscale, ← Real.fourierInv_eq' (𝓕 f) x, hinv, Complex.real_smul,
    Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have h2pi_sq : ((2 * (Real.pi : ℂ)) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (by exact_mod_cast Real.two_pi_pos.ne')
  rw [← mul_assoc, inv_mul_cancel₀ h2pi_sq, one_mul]

private lemma continuous_fourier2D_of_integrable {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : Integrable f volume) :
    Continuous (fourier2D f) := by
  have hF_cont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf
  have hfun : fourier2D f = fun q : EuclideanSpace ℝ (Fin 2) ↦ 𝓕 f ((2 * Real.pi)⁻¹ • q) :=
    funext (fourier2D_eq_fourier f)
  rw [hfun]
  exact hF_cont.comp (continuous_id.const_smul (2 * Real.pi)⁻¹)

private lemma integrable_fourier2D_of_integrable_fourier {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hFf : Integrable (𝓕 f) volume) :
    Integrable (fourier2D f) volume := by
  let u : ℝˣ := Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne')
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.smul u).toMeasurableEquiv
  have he_coe : (e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      fun x ↦ (u : ℝ) • x := rfl
  have hint_smul : Integrable (𝓕 f) (Measure.map e volume) := by
    rw [he_coe, Measure.map_addHaar_smul volume u.ne_zero]
    exact hFf.smul_measure ENNReal.ofReal_ne_top
  have hcomp := (e.measurableEmbedding.integrable_map_iff (g := 𝓕 f)).mp hint_smul
  exact hcomp.congr (Filter.Eventually.of_forall fun q ↦ (fourier2D_eq_fourier f q).symm)

/-- Polar 2D Fourier inversion formula: if $f : \mathbb{R}^2 \to \mathbb{C}$ is continuous and
integrable and $\mathcal{F} f \in L^1(\mathbb{R}^2; \mathbb{C})$, then for every
$x \in \mathbb{R}^2$,
$f(x) = (2\pi)^{-2} \int_{(0, \infty)} \lambda \left(\int_0^{2\pi}
e^{i \lambda \langle \vec{\mathbf{n}}_\varphi, x \rangle}\,\mathcal{F}[f](\lambda, \varphi)\,
d\varphi\right) d\lambda$. -/
theorem fourier2D_polar_inversion {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hcont : Continuous f) (hf : Integrable f volume) (hFf : Integrable (𝓕 f) volume)
    (x : EuclideanSpace ℝ (Fin 2)) :
    f x = ((2 * Real.pi) ^ 2 : ℂ)⁻¹ *
      ∫ lam in Set.Ioi (0 : ℝ), (lam : ℂ) *
        ∫ φ, Complex.exp (Complex.I * (lam : ℂ) * (⟪radonDir φ, x⟫_ℝ : ℂ)) *
          fourier2DPolar f lam φ ∂fullAngleMeasure := by
  rw [fourier2D_inversion hcont hf hFf x]
  congr 1
  let G : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun q ↦ Complex.exp (Complex.I * ⟪q, x⟫_ℝ) * fourier2D f q
  have hG_cont : Continuous G := by
    refine Continuous.mul (by fun_prop) (continuous_fourier2D_of_integrable hf)
  have hexp_bdd : ∀ q : EuclideanSpace ℝ (Fin 2),
      ‖Complex.exp (Complex.I * ⟪q, x⟫_ℝ)‖ ≤ 1 := fun q ↦ by
    have harg : Complex.I * (⟪q, x⟫_ℝ : ℂ) = (⟪q, x⟫_ℝ : ℂ) * Complex.I := mul_comm _ _
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hG_int : Integrable G volume := by
    have hmul : G = fun q ↦ fourier2D f q * Complex.exp (Complex.I * ⟪q, x⟫_ℝ) :=
      funext fun q ↦ mul_comm _ _
    rw [hmul]
    exact (integrable_fourier2D_of_integrable_fourier hFf).mul_bdd
      (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall hexp_bdd)
  let e := MeasureTheory.planarEuclideanEquiv.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.measurePreserving_planarEuclideanEquiv
  have hGp_int : Integrable (fun p : ℝ × ℝ ↦ G (e p)) volume :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hG_int
  change ∫ q : EuclideanSpace ℝ (Fin 2), G q = _
  rw [← hmp.integral_comp' G, ← integral_comp_polarCoord_symm (fun p : ℝ × ℝ ↦ G (e p))]
  have hpolar_eq : ∀ rt : ℝ × ℝ,
      e (polarCoord.symm rt) = rt.1 • radonDir rt.2 := fun rt ↦ by
    change MeasureTheory.planarEuclideanEquiv (rt.1 * Real.cos rt.2, rt.1 * Real.sin rt.2) =
      rt.1 • radonDir rt.2
    ext i
    fin_cases i <;> simp
  have htarget_int : IntegrableOn
      (fun rt : ℝ × ℝ ↦ rt.1 • G (e (polarCoord.symm rt))) polarCoord.target volume := by
    have hmeas : AEStronglyMeasurable
        (fun rt : ℝ × ℝ ↦ rt.1 • G (e (polarCoord.symm rt)))
        (volume.restrict polarCoord.target) := by
      have hc : Continuous fun rt : ℝ × ℝ ↦ rt.1 • G (rt.1 • radonDir rt.2) :=
        continuous_fst.smul (hG_cont.comp (continuous_fst.smul
          (continuous_radonDir.comp continuous_snd)))
      exact (hc.congr fun rt ↦ by rw [hpolar_eq]).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm_eq : ∀ rt ∈ polarCoord.target,
        ‖rt.1 • G (e (polarCoord.symm rt))‖ₑ =
          ENNReal.ofReal rt.1 • ‖G (e (polarCoord.symm rt))‖ₑ := fun rt hrt ↦ by
      rw [eNorm_smul, Real.eNorm_eq_ofReal hrt.1.le, smul_eq_mul]
    rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hnorm_eq,
      lintegral_comp_polarCoord_symm (fun p : ℝ × ℝ ↦ ‖G (e p)‖ₑ)]
    exact hGp_int.hasFiniteIntegral
  rw [polarCoord_target, Measure.volume_eq_prod,
    setIntegral_prod _ (by rwa [polarCoord_target, Measure.volume_eq_prod] at htarget_int)]
  refine setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ ?_
  have hinner_eq : ∀ φ : ℝ,
      lam • G (e (polarCoord.symm (lam, φ))) =
        (lam : ℂ) * (Complex.exp (Complex.I * (lam : ℂ) * (⟪radonDir φ, x⟫_ℝ : ℂ)) *
          fourier2DPolar f lam φ) := fun φ ↦ by
    rw [hpolar_eq (lam, φ), Complex.real_smul]
    congr 1
    dsimp only [G]
    rw [inner_smul_left, RCLike.conj_to_real, ← fourier2DPolar_def]
    congr 2
    push_cast
    ring
  simp_rw [hinner_eq]
  rw [integral_const_mul]
  congr 1
  let k : ℝ → ℂ := fun φ ↦
    Complex.exp (Complex.I * (lam : ℂ) * (⟪radonDir φ, x⟫_ℝ : ℂ)) * fourier2DPolar f lam φ
  have hk_per : Function.Periodic k (2 * Real.pi) := fun φ ↦ by
    dsimp only [k]
    rw [fourier2DPolar_def, fourier2DPolar_def, radonDir_add_two_pi]
  change (∫ φ in Set.Ioo (-Real.pi) Real.pi, k φ) = ∫ φ, k φ ∂fullAngleMeasure
  have hper_eq := hk_per.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hper_eq
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    hper_eq, ← integral_fullAngleMeasure k]

/-- Polar 2D Fourier inversion specialized to Schwartz functions
$f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$. -/
theorem fourier2D_polar_inversion_schwartz (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (x : EuclideanSpace ℝ (Fin 2)) :
    f x = ((2 * Real.pi) ^ 2 : ℂ)⁻¹ *
      ∫ lam in Set.Ioi (0 : ℝ), (lam : ℂ) *
        ∫ φ, Complex.exp (Complex.I * (lam : ℂ) * (⟪radonDir φ, x⟫_ℝ : ℂ)) *
          fourier2DPolar f lam φ ∂fullAngleMeasure :=
  fourier2D_polar_inversion f.continuous f.integrable (𝓕 f).integrable x

end FourierInversion

section SchwartzRegularity

/-- Continuous $\mathbb{R}$-linear isometric embedding $\xi \mapsto \xi \vec{\mathbf{n}}_\varphi$ of
$\mathbb{R}$ into `EuclideanSpace ℝ (Fin 2)` along `radonDir φ`. -/
noncomputable def radonDirLineCLM (φ : ℝ) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (radonDir φ)

@[simp, grind =]
theorem radonDirLineCLM_apply (φ ξ : ℝ) :
    radonDirLineCLM φ ξ = ξ • radonDir φ := rfl

private lemma norm_radonDirLineCLM_apply (φ ξ : ℝ) :
    ‖radonDirLineCLM φ ξ‖ = ‖ξ‖ := by
  rw [radonDirLineCLM_apply, norm_smul, norm_radonDir, mul_one]

private lemma norm_radonDirLineCLM_le_one (φ : ℝ) :
    ‖radonDirLineCLM φ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
    rw [norm_radonDirLineCLM_apply, one_mul]

/-- The line embedding `radonDirLineCLM φ` is 1-antilipschitz (in fact an isometry). -/
theorem antilipschitz_radonDirLineCLM (φ : ℝ) :
    AntilipschitzWith 1 (radonDirLineCLM φ) := by
  refine (Isometry.of_dist_eq fun a b ↦ ?_).antilipschitzWith
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_radonDirLineCLM_apply]

private lemma pow_mul_iteratedFDeriv_slice_le
    (g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (φ : ℝ) (k n : ℕ) (ξ : ℝ) :
    ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ n (⇑g ∘ radonDirLineCLM φ) ξ‖ ≤
      SchwartzMap.seminorm ℂ k n g := by
  have hderiv : ‖iteratedFDeriv ℝ n (⇑g ∘ radonDirLineCLM φ) ξ‖ ≤
      ‖iteratedFDeriv ℝ n g (radonDirLineCLM φ ξ)‖ := by
    have hn : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
      WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤)
    have hcomp := (radonDirLineCLM φ).norm_iteratedFDeriv_comp_right_le (g.smooth ⊤) ξ hn
    refine hcomp.trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (norm_radonDirLineCLM_le_one φ))
  calc
    ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ n (⇑g ∘ radonDirLineCLM φ) ξ‖
      = ‖radonDirLineCLM φ ξ‖ ^ k * ‖iteratedFDeriv ℝ n (⇑g ∘ radonDirLineCLM φ) ξ‖ := by
          rw [norm_radonDirLineCLM_apply]
    _ ≤ ‖radonDirLineCLM φ ξ‖ ^ k * ‖iteratedFDeriv ℝ n g (radonDirLineCLM φ ξ)‖ :=
          mul_le_mul_of_nonneg_left hderiv (pow_nonneg (norm_nonneg _) _)
    _ ≤ SchwartzMap.seminorm ℂ k n g :=
          SchwartzMap.le_seminorm ℂ k n g (radonDirLineCLM φ ξ)

/-- The 1D Schwartz Fourier slice $\xi \mapsto (\mathcal{F} f)(\xi \vec{\mathbf{n}}_\varphi)$ of a
2D Schwartz function $f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$ along angle
$\varphi \in \mathbb{R}$. -/
noncomputable def radonTransform2DSliceFourier
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (φ : ℝ) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (radonDirLineCLM φ).hasTemperateGrowth
    (antilipschitz_radonDirLineCLM φ) (𝓕 f)

@[simp, grind =]
theorem radonTransform2DSliceFourier_apply
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (φ ξ : ℝ) :
    radonTransform2DSliceFourier f φ ξ = (𝓕 f) (ξ • radonDir φ) := rfl

/-- Uniform-in-angle Schwartz seminorm bound for `radonTransform2DSliceFourier`: every 1D Schwartz
seminorm of $\xi \mapsto (\mathcal{F} f)(\xi \vec{\mathbf{n}}_\varphi)$ is bounded by the
corresponding 2D Schwartz seminorm of $\mathcal{F} f$, independently of $\varphi$. -/
theorem seminorm_radonTransform2DSliceFourier_le
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (φ : ℝ) (k n : ℕ) :
    SchwartzMap.seminorm ℂ k n (radonTransform2DSliceFourier f φ) ≤
      SchwartzMap.seminorm ℂ k n (𝓕 f) :=
  SchwartzMap.seminorm_le_bound ℂ k n (radonTransform2DSliceFourier f φ)
    (apply_nonneg (SchwartzMap.seminorm ℂ k n) (𝓕 f))
    (pow_mul_iteratedFDeriv_slice_le (𝓕 f) φ k n)

/-- The radial Radon slice of $f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$ at angle $\varphi$
packaged in $\mathcal{S}(\mathbb{R}; \mathbb{C})$ via inverse 1D Fourier transformation of
`radonTransform2DSliceFourier`. -/
noncomputable def radonTransform2DSchwartz
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (φ : ℝ) : 𝓢(ℝ, ℂ) :=
  𝓕⁻ (radonTransform2DSliceFourier f φ)

/-- Definitional unfolding of `Papers.«arxiv-2506.18911».radonTransform2DSchwartz`. -/
lemma radonTransform2DSchwartz_def (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (φ : ℝ) :
    radonTransform2DSchwartz f φ = 𝓕⁻ (radonTransform2DSliceFourier f φ) := rfl

private lemma norm_schwartz_le_div_one_add_sq (g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (x : EuclideanSpace ℝ (Fin 2)) :
    (1 + ‖x‖ ^ 2) * ‖g x‖ ≤
      SchwartzMap.seminorm ℂ 0 0 g + SchwartzMap.seminorm ℂ 2 0 g := by
  rw [add_mul, one_mul]
  exact add_le_add (SchwartzMap.norm_le_seminorm ℂ g x)
    (SchwartzMap.norm_pow_mul_le_seminorm ℂ g 2 x)

/-- For every $f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$ and $\varphi \in \mathbb{R}$, the
radial Radon slice $\tau \mapsto \mathcal{R}[f](\tau, \varphi)$ is continuous on $\mathbb{R}$. -/
theorem continuous_radonTransform2D_slice
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (φ : ℝ) :
    Continuous (fun τ : ℝ ↦ radonTransform2D f τ φ) := by
  have hfun : (fun τ : ℝ ↦ radonTransform2D f τ φ) =
      fun τ : ℝ ↦ ∫ s : ℝ, f (radonCoordLinearEquiv φ (τ, s)) :=
    funext fun τ ↦ radonTransform2D_eq_integral_coord f τ φ
  rw [hfun]
  let M : ℝ := SchwartzMap.seminorm ℂ 0 0 f + SchwartzMap.seminorm ℂ 2 0 f
  refine MeasureTheory.continuous_of_dominated
    (bound := fun s : ℝ ↦ M * (1 + s ^ 2)⁻¹) ?_ ?_ (integrable_inv_one_add_sq.const_mul M) ?_
  · intro τ
    exact (f.continuous.comp ((radonCoordLinearEquiv φ).continuous.comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · intro τ
    refine Filter.Eventually.of_forall fun s ↦ ?_
    have hpos : 0 < 1 + s ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    have hle_sq : 1 + s ^ 2 ≤ 1 + ‖radonCoordLinearEquiv φ (τ, s)‖ ^ 2 := by
      rw [norm_radonCoordLinearEquiv_sq]
      linarith [sq_nonneg τ]
    exact (mul_le_mul_of_nonneg_right hle_sq (norm_nonneg _)).trans
      (norm_schwartz_le_div_one_add_sq f (radonCoordLinearEquiv φ (τ, s)))
  · refine Filter.Eventually.of_forall fun s ↦ ?_
    exact f.continuous.comp ((radonCoordLinearEquiv φ).continuous.comp
      (continuous_id.prodMk continuous_const))

/-- Pointwise identification of `radonTransform2DSchwartz f φ` with `radonTransform2D f · φ`. -/
@[simp]
theorem radonTransform2DSchwartz_apply
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (φ τ : ℝ) :
    radonTransform2DSchwartz f φ τ = radonTransform2D f τ φ := by
  let g : ℝ → ℂ := fun t ↦ radonTransform2D f t φ
  have hg_cont : Continuous g := continuous_radonTransform2D_slice f φ
  have hg_int : Integrable g volume := integrable_radonTransform2D f.integrable φ
  have hFg_eq : 𝓕 g = (radonTransform2DSliceFourier f φ : ℝ → ℂ) := by
    ext ξ
    rw [fourier_radonTransform2D f.integrable φ ξ, radonTransform2DSliceFourier_apply,
      SchwartzMap.fourier_coe]
  have hFg_int : Integrable (𝓕 g) volume := by
    rw [hFg_eq]
    exact (radonTransform2DSliceFourier f φ).integrable
  calc
    radonTransform2DSchwartz f φ τ
      = (𝓕⁻ (radonTransform2DSliceFourier f φ : ℝ → ℂ)) τ := by
          rw [radonTransform2DSchwartz_def, SchwartzMap.fourierInv_coe]
    _ = (𝓕⁻ (𝓕 g)) τ := by rw [← hFg_eq]
    _ = g τ := congrFun (hg_cont.fourierInv_fourier_eq hg_int hFg_int) τ

/-- Function-level coercion identity for `radonTransform2DSchwartz`. -/
theorem coe_radonTransform2DSchwartz
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (φ : ℝ) :
    (radonTransform2DSchwartz f φ : ℝ → ℂ) = fun τ ↦ radonTransform2D f τ φ :=
  funext (radonTransform2DSchwartz_apply f φ)

/-- For every $f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$ and $\varphi \in \mathbb{R}$, the
radial Radon slice $\tau \mapsto \mathcal{R}[f](\tau, \varphi)$ is $C^\infty$ smooth. -/
theorem contDiff_radonTransform2D_slice
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (φ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun τ : ℝ ↦ radonTransform2D f τ φ) := by
  rw [← coe_radonTransform2DSchwartz f φ]
  exact (radonTransform2DSchwartz f φ).smooth ⊤

private lemma continuous_finset_sup_seminorm (s : Finset (ℕ × ℕ)) :
    Continuous ⇑(s.sup fun m : ℕ × ℕ ↦ (SchwartzMap.seminorm ℂ m.1 m.2 : Seminorm ℂ 𝓢(ℝ, ℂ))) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sup_empty, Seminorm.bot_eq_zero]
    exact continuous_const
  | insert a s _ ih =>
    rw [Finset.sup_insert]
    have ha : Continuous ⇑(SchwartzMap.seminorm ℂ a.1 a.2 : Seminorm ℂ 𝓢(ℝ, ℂ)) :=
      (schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm a
    have hmax : ⇑(SchwartzMap.seminorm ℂ a.1 a.2 ⊔
        s.sup fun m : ℕ × ℕ ↦ (SchwartzMap.seminorm ℂ m.1 m.2 : Seminorm ℂ 𝓢(ℝ, ℂ))) =
        fun g : 𝓢(ℝ, ℂ) ↦
          max (SchwartzMap.seminorm ℂ a.1 a.2 g)
            ((s.sup fun m : ℕ × ℕ ↦ (SchwartzMap.seminorm ℂ m.1 m.2 : Seminorm ℂ 𝓢(ℝ, ℂ))) g) :=
      funext fun _ ↦ rfl
    rw [hmax]
    exact ha.max ih

private lemma finset_sup_seminorm_apply_le (s : Finset (ℕ × ℕ)) (g : 𝓢(ℝ, ℂ)) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ p ∈ s, SchwartzMap.seminorm ℂ p.1 p.2 g ≤ B) :
    (s.sup (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2)) g ≤ B := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.sup_empty, Seminorm.bot_eq_zero, zero_apply] using hB
  | insert a t _ iht =>
    rw [Finset.sup_insert]
    exact max_le (h a (Finset.mem_insert_self a t))
      (iht fun p hp ↦ h p (Finset.mem_insert_of_mem hp))

/-- Uniform-in-angle polynomial-times-iterated-derivative bound for the 2D Radon transform of a
Schwartz function $f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$: for every $k, n \in \mathbb{N}$,
there exists $C \ge 0$ independent of $\varphi$ and $\tau$ such that
$(1 + |\tau|)^k \|\partial_\tau^n \mathcal{R}[f](\tau, \varphi)\| \le C$. -/
theorem exists_uniform_radonTransform2D_seminorm_bound
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (k n : ℕ) :
    ∃ C ≥ 0, ∀ φ τ : ℝ,
      (1 + |τ|) ^ k * ‖iteratedDeriv n (fun t : ℝ ↦ radonTransform2D f t φ) τ‖ ≤ C := by
  let T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := FourierTransform.fourierInvCLM ℂ 𝓢(ℝ, ℂ)
  let P : Seminorm ℂ 𝓢(ℝ, ℂ) :=
    (Finset.Iic (k, n)).sup (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2)
  let Q : Seminorm ℂ 𝓢(ℝ, ℂ) := P.comp T.toLinearMap
  have hQ_cont : Continuous Q := (continuous_finset_sup_seminorm (Finset.Iic (k, n))).comp
    T.continuous
  obtain ⟨s, C₀, _, hQC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ ℝ ℂ) Q hQ_cont
  let B : ℝ :=
    (s.sup (fun m : ℕ × ℕ ↦
      (SchwartzMap.seminorm ℂ m.1 m.2 : Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)))) (𝓕 f)
  have hB_nonneg : 0 ≤ B := apply_nonneg _ (𝓕 f)
  refine ⟨2 ^ k * ((C₀ : ℝ) * B), by positivity, fun φ τ ↦ ?_⟩
  rw [← coe_radonTransform2DSchwartz f φ, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    ← Real.norm_eq_abs]
  have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, n))
    le_rfl le_rfl (radonTransform2DSchwartz f φ) τ
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hQ_eval : P (radonTransform2DSchwartz f φ) = Q (radonTransform2DSliceFourier f φ) := rfl
  change P (radonTransform2DSchwartz f φ) ≤ (C₀ : ℝ) * B
  rw [hQ_eval]
  have hstep1 : Q (radonTransform2DSliceFourier f φ) ≤
      (C₀ : ℝ) * (s.sup (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2))
        (radonTransform2DSliceFourier f φ) :=
    hQC (radonTransform2DSliceFourier f φ)
  refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ C₀.coe_nonneg)
  refine finset_sup_seminorm_apply_le s (radonTransform2DSliceFourier f φ) hB_nonneg fun p hp ↦ ?_
  refine (seminorm_radonTransform2DSliceFourier_le f φ p.1 p.2).trans ?_
  exact Seminorm.le_def.mp
    (Finset.le_sup (f := fun m : ℕ × ℕ ↦
      (SchwartzMap.seminorm ℂ m.1 m.2 : Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))) hp) (𝓕 f)

/-- Uniform $C / (1 + \tau^2)$ decay bound for the $n$-th radial derivative of the 2D Radon
transform of $f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$ across all angles
$\varphi \in \mathbb{R}$. -/
theorem exists_uniform_iteratedDeriv_radonTransform2D_div_one_add_sq_bound
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (n : ℕ) :
    ∃ C ≥ 0, ∀ φ τ : ℝ,
      ‖iteratedDeriv n (fun t : ℝ ↦ radonTransform2D f t φ) τ‖ ≤ C / (1 + τ ^ 2) := by
  obtain ⟨C, hC_nn, hC⟩ := exists_uniform_radonTransform2D_seminorm_bound f 2 n
  refine ⟨C, hC_nn, fun φ τ ↦ ?_⟩
  have hpos : 0 < 1 + τ ^ 2 := by positivity
  rw [le_div_iff₀ hpos, mul_comm]
  have hsq : 1 + τ ^ 2 ≤ (1 + |τ|) ^ 2 := by
    have habs : 0 ≤ |τ| := abs_nonneg τ
    have hsq_abs : |τ| ^ 2 = τ ^ 2 := sq_abs τ
    nlinarith
  exact (mul_le_mul_of_nonneg_right hsq (norm_nonneg _)).trans (hC φ τ)

/-- Uniform $C / (1 + \tau^2)$ decay bound for $\mathcal{R}[f](\tau, \varphi)$ across all
$\varphi, \tau \in \mathbb{R}$ when $f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$. -/
theorem exists_uniform_radonTransform2D_div_one_add_sq_bound
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    ∃ C ≥ 0, ∀ φ τ : ℝ, ‖radonTransform2D f τ φ‖ ≤ C / (1 + τ ^ 2) := by
  obtain ⟨C, hC_nn, hC⟩ := exists_uniform_iteratedDeriv_radonTransform2D_div_one_add_sq_bound f 0
  refine ⟨C, hC_nn, fun φ τ ↦ ?_⟩
  simpa only [iteratedDeriv_zero] using hC φ τ

/-- Uniform $C / (1 + \tau^2)$ decay bound for $\partial_\tau \mathcal{R}[f](\tau, \varphi)$ across
all $\varphi, \tau \in \mathbb{R}$ when $f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$. -/
theorem exists_uniform_deriv_radonTransform2D_div_one_add_sq_bound
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    ∃ C ≥ 0, ∀ φ τ : ℝ,
      ‖deriv (fun t : ℝ ↦ radonTransform2D f t φ) τ‖ ≤ C / (1 + τ ^ 2) := by
  obtain ⟨C, hC_nn, hC⟩ := exists_uniform_iteratedDeriv_radonTransform2D_div_one_add_sq_bound f 1
  refine ⟨C, hC_nn, fun φ τ ↦ ?_⟩
  simpa only [iteratedDeriv_one] using hC φ τ

/-- Uniform $C / (1 + \tau^2)$ decay bound for $\partial_\tau^2 \mathcal{R}[f](\tau, \varphi)$
across all $\varphi, \tau \in \mathbb{R}$ when $f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$. -/
theorem exists_uniform_iteratedDeriv_two_radonTransform2D_div_one_add_sq_bound
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    ∃ C ≥ 0, ∀ φ τ : ℝ,
      ‖iteratedDeriv 2 (fun t : ℝ ↦ radonTransform2D f t φ) τ‖ ≤ C / (1 + τ ^ 2) :=
  exists_uniform_iteratedDeriv_radonTransform2D_div_one_add_sq_bound f 2

/-- For every $f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$, $n \in \mathbb{N}$, and
$\varphi \in \mathbb{R}$, the $n$-th radial derivative $\tau \mapsto \partial_\tau^n
\mathcal{R}[f](\tau, \varphi)$ is Lebesgue integrable over $\mathbb{R}$. -/
theorem integrable_iteratedDeriv_radonTransform2D
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (n : ℕ) (φ : ℝ) :
    Integrable (fun τ : ℝ ↦ iteratedDeriv n (fun t : ℝ ↦ radonTransform2D f t φ) τ) volume := by
  obtain ⟨C, _, hC⟩ := exists_uniform_iteratedDeriv_radonTransform2D_div_one_add_sq_bound f n
  have hcont : Continuous (iteratedDeriv n (fun t : ℝ ↦ radonTransform2D f t φ)) :=
    (contDiff_radonTransform2D_slice f φ).continuous_iteratedDeriv n
      (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
  refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ ↦ ?_)
  rw [← div_eq_mul_inv]
  exact hC φ τ

/-- For every $f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$ and $\varphi \in \mathbb{R}$, the first
radial derivative $\tau \mapsto \partial_\tau \mathcal{R}[f](\tau, \varphi)$ is Lebesgue integrable
over $\mathbb{R}$. -/
theorem integrable_deriv_radonTransform2D
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (φ : ℝ) :
    Integrable (fun τ : ℝ ↦ deriv (fun t : ℝ ↦ radonTransform2D f t φ) τ) volume := by
  simpa only [iteratedDeriv_one] using integrable_iteratedDeriv_radonTransform2D f 1 φ

private lemma iteratedDeriv_radonTransform2D_eq_fourier_integral
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (n : ℕ) (τ φ : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ radonTransform2D f t φ) τ =
      ∫ ξ : ℝ, (𝐞 (ξ * τ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ n *
        (𝓕 f) (ξ • radonDir φ) := by
  let g : 𝓢(ℝ, ℂ) := radonTransform2DSliceFourier f φ
  let gNeg : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv g
  have hgNeg_apply : (gNeg : ℝ → ℂ) = fun ξ : ℝ ↦ g (-ξ) := rfl
  have hslice_eq : (fun t : ℝ ↦ radonTransform2D f t φ) = 𝓕 (gNeg : ℝ → ℂ) := by
    rw [← coe_radonTransform2DSchwartz f φ, radonTransform2DSchwartz_def,
      SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_comp_neg]
    rfl
  have hint_pow : ∀ (m : ℕ), (m : ℕ∞) ≤ ⊤ →
      Integrable (fun ξ : ℝ ↦ ξ ^ m • (gNeg : ℝ → ℂ) ξ) volume := fun m _ ↦ by
    have hcont : Continuous fun ξ : ℝ ↦ ξ ^ m • (gNeg : ℝ → ℂ) ξ :=
      (continuous_pow m).smul gNeg.continuous
    refine (gNeg.integrable_pow_mul volume m).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_smul, norm_pow]
  rw [hslice_eq]
  have hderiv := congrFun
    (Real.iteratedDeriv_fourier (N := ⊤) (n := n) hint_pow (le_top : (n : ℕ∞) ≤ ⊤)) τ
  rw [hderiv, Real.fourier_real_eq, hgNeg_apply]
  have hneg := MeasureTheory.integral_neg_eq_self
    (fun ξ : ℝ ↦ 𝐞 (-(ξ * τ)) • ((-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ n • g (-ξ)))
    volume
  rw [← hneg]
  congr 1 with ξ
  have hchar : -( -ξ * τ) = ξ * τ := by ring
  have hpow : (-2 * (Real.pi : ℂ) * Complex.I * ((-ξ : ℝ) : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) := by push_cast; ring
  rw [hchar, neg_neg, hpow, Circle.smul_def, smul_eq_mul, smul_eq_mul]
  change (𝐞 (ξ * τ) : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ n *
      radonTransform2DSliceFourier f φ ξ) = _
  rw [radonTransform2DSliceFourier_apply]
  ring

/-- Joint continuity on $\mathbb{R} \times \mathbb{R}$ of $(\tau, \varphi) \mapsto \partial_\tau^n
\mathcal{R}[f](\tau, \varphi)$ for every $f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$ and
$n \in \mathbb{N}$. -/
theorem continuous_uncurry_iteratedDeriv_radonTransform2D
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (n : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv n (fun t : ℝ ↦ radonTransform2D f t p.2) p.1) := by
  have hrep : (fun p : ℝ × ℝ ↦ iteratedDeriv n (fun t : ℝ ↦ radonTransform2D f t p.2) p.1) =
      fun p : ℝ × ℝ ↦ ∫ ξ : ℝ,
        (𝐞 (ξ * p.1) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ n *
          (𝓕 f) (ξ • radonDir p.2) :=
    funext fun p ↦ iteratedDeriv_radonTransform2D_eq_fourier_integral f n p.1 p.2
  rw [hrep]
  let S : ℝ := SchwartzMap.seminorm ℂ n 0 (𝓕 f) + SchwartzMap.seminorm ℂ (n + 2) 0 (𝓕 f)
  let M : ℝ := (2 * Real.pi) ^ n * S
  refine MeasureTheory.continuous_of_dominated
    (bound := fun ξ : ℝ ↦ M * (1 + ξ ^ 2)⁻¹) ?_ ?_ (integrable_inv_one_add_sq.const_mul M) ?_
  · intro p
    have hc : Continuous fun ξ : ℝ ↦
        (𝐞 (ξ * p.1) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ n *
          (𝓕 f) (ξ • radonDir p.2) := by
      refine Continuous.mul (Continuous.mul ?_ ?_) ?_
      · exact continuous_subtype_val.comp
          (Real.continuous_fourierChar.comp (continuous_id.mul continuous_const))
      · fun_prop
      · exact (𝓕 f).continuous.comp (continuous_id.smul continuous_const)
    exact hc.aestronglyMeasurable
  · intro p
    refine Filter.Eventually.of_forall fun ξ ↦ ?_
    have hpos : 0 < 1 + ξ ^ 2 := by positivity
    rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, norm_pow, ← div_eq_mul_inv,
      le_div_iff₀ hpos]
    have hnorm_2pi : ‖2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)‖ = 2 * Real.pi * |ξ| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
    rw [hnorm_2pi, mul_pow]
    have hdir_norm : ‖ξ • radonDir p.2‖ = |ξ| := by
      rw [norm_smul, norm_radonDir, mul_one, Real.norm_eq_abs]
    have h1 := SchwartzMap.norm_pow_mul_le_seminorm ℂ (𝓕 f) n (ξ • radonDir p.2)
    have h2 := SchwartzMap.norm_pow_mul_le_seminorm ℂ (𝓕 f) (n + 2) (ξ • radonDir p.2)
    rw [hdir_norm] at h1 h2
    have hpow_add : |ξ| ^ (n + 2) = |ξ| ^ n * ξ ^ 2 := by
      rw [pow_add, sq_abs]
    rw [hpow_add] at h2
    have hsum : (1 + ξ ^ 2) * (|ξ| ^ n * ‖(𝓕 f) (ξ • radonDir p.2)‖) ≤ S := by
      have hlhs : (1 + ξ ^ 2) * (|ξ| ^ n * ‖(𝓕 f) (ξ • radonDir p.2)‖) =
          |ξ| ^ n * ‖(𝓕 f) (ξ • radonDir p.2)‖ +
            (|ξ| ^ n * ξ ^ 2) * ‖(𝓕 f) (ξ • radonDir p.2)‖ := by ring
      rw [hlhs]
      exact add_le_add h1 h2
    have hrearr : (2 * Real.pi) ^ n * |ξ| ^ n * ‖(𝓕 f) (ξ • radonDir p.2)‖ * (1 + ξ ^ 2) =
        (2 * Real.pi) ^ n * ((1 + ξ ^ 2) * (|ξ| ^ n * ‖(𝓕 f) (ξ • radonDir p.2)‖)) := by ring
    rw [hrearr]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  · refine Filter.Eventually.of_forall fun ξ ↦ ?_
    refine Continuous.mul (Continuous.mul ?_ continuous_const) ?_
    · exact continuous_subtype_val.comp
        (Real.continuous_fourierChar.comp (continuous_const.mul continuous_fst))
    · exact (𝓕 f).continuous.comp
        ((continuous_radonDir.comp continuous_snd).const_smul ξ)

/-- Joint continuity on $\mathbb{R} \times \mathbb{R}$ of $(\tau, \varphi) \mapsto
\mathcal{R}[f](\tau, \varphi)$ for $f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$. -/
theorem continuous_uncurry_radonTransform2D
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    Continuous (Function.uncurry (radonTransform2D f)) := by
  simpa only [Function.uncurry_def, iteratedDeriv_zero] using
    continuous_uncurry_iteratedDeriv_radonTransform2D f 0

/-- Joint continuity on $\mathbb{R} \times \mathbb{R}$ of $(\tau, \varphi) \mapsto
\partial_\tau \mathcal{R}[f](\tau, \varphi)$ for $f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$. -/
theorem continuous_uncurry_deriv_radonTransform2D
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun t : ℝ ↦ radonTransform2D f t p.2) p.1) := by
  simpa only [iteratedDeriv_one] using
    continuous_uncurry_iteratedDeriv_radonTransform2D f 1

/-- Joint continuity on $\mathbb{R} \times \mathbb{R}$ of $(\tau, \varphi) \mapsto
\partial_\tau^2 \mathcal{R}[f](\tau, \varphi)$ for
$f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$. -/
theorem continuous_uncurry_iteratedDeriv_two_radonTransform2D
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun t : ℝ ↦ radonTransform2D f t p.2) p.1) :=
  continuous_uncurry_iteratedDeriv_radonTransform2D f 2

/-- Joint product integrability of $(\tau, \varphi) \mapsto \partial_\tau^n
\mathcal{R}[f](\tau, \varphi)$ against $\mathrm{vol} \otimes \mu$ for any
$f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$, $n \in \mathbb{N}$, and finite angular measure
$\mu$ on $\mathbb{R}$. -/
theorem integrable_uncurry_iteratedDeriv_radonTransform2D_prod
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (n : ℕ)
    {μ : Measure ℝ} [IsFiniteMeasure μ] :
    Integrable (fun p : ℝ × ℝ ↦ iteratedDeriv n (fun t : ℝ ↦ radonTransform2D f t p.2) p.1)
      (volume.prod μ) := by
  obtain ⟨C, _, hC⟩ := exists_uniform_iteratedDeriv_radonTransform2D_div_one_add_sq_bound f n
  have hdom : Integrable (fun p : ℝ × ℝ ↦ C * (1 + p.1 ^ 2)⁻¹) (volume.prod μ) :=
    (integrable_inv_one_add_sq.const_mul C).comp_fst μ
  refine hdom.mono' (continuous_uncurry_iteratedDeriv_radonTransform2D f n).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [← div_eq_mul_inv]
  exact hC p.2 p.1

/-- Joint product integrability of $(\tau, \varphi) \mapsto \mathcal{R}[f](\tau, \varphi)$ against
$\mathrm{vol} \otimes \mu$ for $f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$ and any finite angular
measure $\mu$. -/
theorem integrable_uncurry_radonTransform2D_prod
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    {μ : Measure ℝ} [IsFiniteMeasure μ] :
    Integrable (Function.uncurry (radonTransform2D f)) (volume.prod μ) := by
  simpa only [Function.uncurry_def, iteratedDeriv_zero] using
    integrable_uncurry_iteratedDeriv_radonTransform2D_prod (μ := μ) f 0

/-- Joint product integrability of $(\tau, \varphi) \mapsto \partial_\tau
\mathcal{R}[f](\tau, \varphi)$ against $\mathrm{vol} \otimes \mu$ for
$f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$ and any finite angular measure $\mu$. -/
theorem integrable_uncurry_deriv_radonTransform2D_prod
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    {μ : Measure ℝ} [IsFiniteMeasure μ] :
    Integrable (fun p : ℝ × ℝ ↦ deriv (fun t : ℝ ↦ radonTransform2D f t p.2) p.1)
      (volume.prod μ) := by
  simpa only [iteratedDeriv_one] using
    integrable_uncurry_iteratedDeriv_radonTransform2D_prod (μ := μ) f 1

/-- Joint product integrability of $(\tau, \varphi) \mapsto \partial_\tau^2
\mathcal{R}[f](\tau, \varphi)$ against $\mathrm{vol} \otimes \mu$ for
$f \in \mathcal{S}(\mathbb{R}^2; \mathbb{C})$ and any finite angular measure $\mu$. -/
theorem integrable_uncurry_iteratedDeriv_two_radonTransform2D_prod
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    {μ : Measure ℝ} [IsFiniteMeasure μ] :
    Integrable (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun t : ℝ ↦ radonTransform2D f t p.2) p.1)
      (volume.prod μ) :=
  integrable_uncurry_iteratedDeriv_radonTransform2D_prod f 2

end SchwartzRegularity

end Papers.arxiv_2506_18911
