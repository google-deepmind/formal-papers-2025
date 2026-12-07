module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Yserentant, "The regularity of
   electronic wave functions in Barron spaces", arXiv:2502.17950,
   https://arxiv.org/abs/2502.17950, DOI: https://doi.org/10.1051/m2an/2026015. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Unitary Fourier Transform and Configuration Spaces

This module sets up the physical space $\mathbb{R}^3$, the $N$-electron configuration space
$(\mathbb{R}^3)^N$, and the symmetric (unitary) Fourier transform
$$\widehat{u}(\omega) = (2\pi)^{-n/2} \int_{\mathbb{R}^n} u(x) e^{-i \omega \cdot x}\,dx$$
and its inverse
$$u(x) = (2\pi)^{-n/2} \int_{\mathbb{R}^n} \widehat{u}(\omega) e^{i \omega \cdot x}\,d\omega$$
used throughout Harry Yserentant, *The regularity of electronic wave functions in Barron spaces*
(`arXiv:2502.17950`, ESAIM: M2AN 60, 2026, 689–699).

## Main declarations

* `Papers.«arxiv-2502.17950».Vec3`: three-dimensional Euclidean space `EuclideanSpace ℝ (Fin 3)`.
* `Papers.«arxiv-2502.17950».ConfSpace`: $N$-electron configuration space
  `PiLp 2 (fun _ : Fin N ↦ Vec3)` of dimension `3 * N`.
* `Papers.«arxiv-2502.17950».unitaryFourier`, `Papers.«arxiv-2502.17950».unitaryFourierInv`:
  the symmetric $(2\pi)^{-n/2}$-normalized Fourier transform and its inverse on `E → ℂ`.
* `Papers.«arxiv-2502.17950».unitaryFourierSchwartzCLE`: continuous linear equivalence of
  `𝓢(E, ℂ)` induced by `unitaryFourier`.
* `Papers.«arxiv-2502.17950».unitaryFourierL2`: unitary Fourier transform on `Lp ℂ 2 volume`
  as a linear isometry equivalence.
* `Papers.«arxiv-2502.17950».unitaryFourier_cexp_neg_mul_norm_sq`: explicit Gaussian unitary
  Fourier transform.

## Source correspondence

* `paper.tex` (Section 1):
  * Eq. `(1.4)`: `Papers.arxiv_2502_17950.unitaryFourier`,
    `Papers.arxiv_2502_17950.unitaryFourierInv`,
    `Papers.arxiv_2502_17950.unitaryFourierInv_unitaryFourier`,
    `Papers.arxiv_2502_17950.unitaryFourierL2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17950

open Filter MeasureTheory Module Real Set Topology
open scoped ENNReal FourierTransform InnerProductSpace RealInnerProductSpace SchwartzMap

/-! ### Physical and Multi-Electron Configuration Spaces -/

/-- Three-dimensional Euclidean space $\mathbb{R}^3$. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The $N$-electron configuration space $(\mathbb{R}^3)^N$ equipped with the Euclidean $L^2$
inner product and norm $\|x\|^2 = \sum_{i=1}^N \|x_i\|^2$. -/
abbrev ConfSpace (N : ℕ) : Type := PiLp 2 (fun _ : Fin N ↦ Vec3)

/-- `Vec3` has real dimension `3`. -/
theorem finrank_vec3 : Module.finrank ℝ Vec3 = 3 := by
  simp [Vec3]

/-- `ConfSpace N` has real dimension `3 * N`. -/
theorem finrank_confSpace (N : ℕ) : Module.finrank ℝ (ConfSpace N) = 3 * N := by
  have heq : Module.finrank ℝ (ConfSpace N) = Module.finrank ℝ (∀ _ : Fin N, Vec3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ Vec3)).toLinearEquiv.finrank_eq
  rw [heq, Module.finrank_pi_fintype]
  simp [mul_comm]

/-! ### Unitary Fourier Transform on Finite-Dimensional Real Inner Product Spaces -/

section UnitaryFourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The symmetric $(2\pi)^{-n/2}$-normalized Fourier transform
`ω ↦ (2π)^{-n/2} ∫ x, exp (-I * ⟪ω, x⟫) * f x` on a finite-dimensional real inner product
space `E` of dimension `n = finrank ℝ E`. -/
def unitaryFourier (f : E → ℂ) (ω : E) : ℂ :=
  (((2 * π) ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ) * 𝓕 f ((2 * π)⁻¹ • ω)

/-- The symmetric $(2\pi)^{-n/2}$-normalized inverse Fourier transform
`x ↦ (2π)^{-n/2} ∫ ω, exp (I * ⟪ω, x⟫) * g ω` on a finite-dimensional real inner product
space `E` of dimension `n = finrank ℝ E`. -/
def unitaryFourierInv (g : E → ℂ) (x : E) : ℂ :=
  (((2 * π) ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ) * 𝓕⁻ g ((2 * π)⁻¹ • x)

/-- Definition unfolding lemma for `unitaryFourier`. -/
theorem unitaryFourier_def (f : E → ℂ) (ω : E) :
    unitaryFourier f ω =
      (((2 * π) ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ) * 𝓕 f ((2 * π)⁻¹ • ω) := by
  rw [unitaryFourier]

/-- Definition unfolding lemma for `unitaryFourierInv`. -/
theorem unitaryFourierInv_def (g : E → ℂ) (x : E) :
    unitaryFourierInv g x =
      (((2 * π) ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ) * 𝓕⁻ g ((2 * π)⁻¹ • x) := by
  rw [unitaryFourierInv]

/-- Explicit integral formula for `unitaryFourier`. -/
theorem unitaryFourier_eq_integral (f : E → ℂ) (ω : E) :
    unitaryFourier f ω =
      (((2 * π) ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ) *
        ∫ x : E, Complex.exp (-Complex.I * (⟪ω, x⟫ : ℂ)) * f x := by
  rw [unitaryFourier_def, Real.fourier_eq']
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul]
  congr 2
  rw [inner_smul_right, real_inner_comm]
  push_cast
  have hpi : (2 * (π : ℂ)) ≠ 0 := by
    norm_cast
    exact two_pi_pos.ne'
  field_simp [hpi]

/-- Explicit integral formula for `unitaryFourierInv`:
`unitaryFourierInv g x = (2 * π)^(-n/2) * ∫ ω, exp (i ⟪ω, x⟫) * g ω`. -/
theorem unitaryFourierInv_eq_integral (g : E → ℂ) (x : E) :
    unitaryFourierInv g x =
      (((2 * π) ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ) *
        ∫ ω : E, Complex.exp (Complex.I * (⟪ω, x⟫ : ℂ)) * g ω := by
  rw [unitaryFourierInv_def, Real.fourierInv_eq']
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [smul_eq_mul]
  congr 2
  rw [inner_smul_right]
  push_cast
  have hpi : (2 * (π : ℂ)) ≠ 0 := by
    norm_cast
    exact two_pi_pos.ne'
  field_simp [hpi]

/-- `unitaryFourierInv` is the spatial reflection of `unitaryFourier`. -/
theorem unitaryFourierInv_eq_unitaryFourier_neg (g : E → ℂ) (x : E) :
    unitaryFourierInv g x = unitaryFourier g (-x) := by
  simp [unitaryFourierInv_def, unitaryFourier_def, Real.fourierInv_eq_fourier_neg]

/-- `unitaryFourier` respects a.e. equality. -/
theorem unitaryFourier_congr_ae {f₁ f₂ : E → ℂ} (hf : f₁ =ᵐ[volume] f₂) (ω : E) :
    unitaryFourier f₁ ω = unitaryFourier f₂ ω := by
  simp only [unitaryFourier_def, Real.fourier_congr_ae hf]

/-- `unitaryFourierInv` respects a.e. equality. -/
theorem unitaryFourierInv_congr_ae {g₁ g₂ : E → ℂ} (hg : g₁ =ᵐ[volume] g₂) (x : E) :
    unitaryFourierInv g₁ x = unitaryFourierInv g₂ x := by
  simp only [unitaryFourierInv_eq_unitaryFourier_neg, unitaryFourier_congr_ae hg]

/-- `unitaryFourier` commutes with linear isometries. -/
theorem unitaryFourier_comp_linearIsometry {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (A : F ≃ₗᵢ[ℝ] E) (f : E → ℂ) (ω : F) :
    unitaryFourier (f ∘ A) ω = unitaryFourier f (A ω) := by
  have hdim : Module.finrank ℝ F = Module.finrank ℝ E := A.toLinearEquiv.finrank_eq
  simp only [unitaryFourier_def, hdim, map_smul, Real.fourier_comp_linearIsometry]

/-- Pointwise bound `‖unitaryFourier f ω‖ ≤ (2π)^{-n/2} ∫ x, ‖f x‖`. -/
theorem norm_unitaryFourier_le (f : E → ℂ) (ω : E) :
    ‖unitaryFourier f ω‖ ≤
      (2 * π) ^ (-((Module.finrank ℝ E : ℝ) / 2)) * ∫ x : E, ‖f x‖ := by
  rw [unitaryFourier_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (rpow_nonneg two_pi_pos.le _)]
  exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm f _)
    (rpow_nonneg two_pi_pos.le _)

/-- Pointwise bound `‖unitaryFourierInv g x‖ ≤ (2π)^{-n/2} ∫ ω, ‖g ω‖`. -/
theorem norm_unitaryFourierInv_le (g : E → ℂ) (x : E) :
    ‖unitaryFourierInv g x‖ ≤
      (2 * π) ^ (-((Module.finrank ℝ E : ℝ) / 2)) * ∫ ω : E, ‖g ω‖ := by
  rw [unitaryFourierInv_eq_unitaryFourier_neg]
  exact norm_unitaryFourier_le g (-x)

/-- Continuity of `unitaryFourier f` for integrable `f`. -/
theorem continuous_unitaryFourier {f : E → ℂ} (hf : Integrable f) :
    Continuous (unitaryFourier f) := by
  have h1 : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  exact continuous_const.mul (h1.comp (continuous_const_smul _))

/-- Continuity of `unitaryFourierInv g` for integrable `g`. -/
theorem continuous_unitaryFourierInv {g : E → ℂ} (hg : Integrable g) :
    Continuous (unitaryFourierInv g) := by
  rw [show unitaryFourierInv g = fun x ↦ unitaryFourier g (-x) from
    funext (unitaryFourierInv_eq_unitaryFourier_neg g)]
  exact (continuous_unitaryFourier hg).comp continuous_neg

/-- Riemann–Lebesgue lemma for `unitaryFourier`: `unitaryFourier f ω → 0` as `‖ω‖ → ∞`. -/
theorem tendsto_unitaryFourier_cocompact (f : E → ℂ) :
    Tendsto (unitaryFourier f) (cocompact E) (𝓝 0) := by
  have h1 : Tendsto (𝓕 f) (cocompact E) (𝓝 0) :=
    tendsto_integral_exp_inner_smul_cocompact f
  have hne : ((2 * π)⁻¹ : ℝ) ≠ 0 := inv_ne_zero two_pi_pos.ne'
  have hsmul : Tendsto (fun ω : E ↦ ((2 * π)⁻¹ : ℝ) • ω) (cocompact E) (cocompact E) :=
    (Homeomorph.smulOfNeZero ((2 * π)⁻¹ : ℝ) hne).isClosedEmbedding.tendsto_cocompact
  have h2 := (h1.comp hsmul).const_mul
    (((2 * π) ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ)
  rw [mul_zero] at h2
  exact h2

/-- Riemann–Lebesgue lemma for `unitaryFourierInv`: `unitaryFourierInv g x → 0` as `‖x‖ → ∞`. -/
theorem tendsto_unitaryFourierInv_cocompact (g : E → ℂ) :
    Tendsto (unitaryFourierInv g) (cocompact E) (𝓝 0) := by
  have hneg : Tendsto (fun x : E ↦ -x) (cocompact E) (cocompact E) :=
    (Homeomorph.neg E).isClosedEmbedding.tendsto_cocompact
  have h2 := (tendsto_unitaryFourier_cocompact g).comp hneg
  exact h2.congr fun x ↦ (unitaryFourierInv_eq_unitaryFourier_neg g x).symm

/-- Rescaling identity relating `unitaryFourier` to Mathlib's `𝓕`:
`unitaryFourier f = 𝓕 (fun x ↦ (2π)^{n/2} * f ((2π) • x))`. -/
theorem unitaryFourier_eq_fourier_dilate (f : E → ℂ) (ω : E) :
    unitaryFourier f ω =
      𝓕 (fun x : E ↦
        (((2 * π) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * f ((2 * π) • x)) ω := by
  rw [unitaryFourier_eq_integral, Real.fourier_eq']
  have hpos : (0 : ℝ) < 2 * π := two_pi_pos
  have hscale := Measure.integral_comp_smul volume
    (fun y : E ↦ Complex.exp (-Complex.I * (⟪ω, y⟫ : ℂ)) * f y) (2 * π)
  rw [abs_inv, abs_pow, abs_of_pos hpos, Complex.real_smul] at hscale
  have hjac : ((2 * π) ^ Module.finrank ℝ E)⁻¹ *
      (2 * π) ^ ((Module.finrank ℝ E : ℝ) / 2) =
      (2 * π) ^ (-((Module.finrank ℝ E : ℝ) / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hpos.le, ← Real.rpow_add hpos]
    congr 1
    ring
  calc (((2 * π) ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ) *
        ∫ y : E, Complex.exp (-Complex.I * (⟪ω, y⟫ : ℂ)) * f y
      = (((2 * π) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
          (((((2 * π) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) *
            ∫ y : E, Complex.exp (-Complex.I * (⟪ω, y⟫ : ℂ)) * f y) := by
          rw [← mul_assoc]
          congr 1
          have hjac' : (2 * π) ^ (-((Module.finrank ℝ E : ℝ) / 2)) =
              (2 * π) ^ ((Module.finrank ℝ E : ℝ) / 2) * ((2 * π) ^ Module.finrank ℝ E)⁻¹ := by
            rw [← hjac, mul_comm]
          exact_mod_cast hjac'
    _ = (((2 * π) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
          ∫ x : E, Complex.exp (-Complex.I * (⟪ω, (2 * π) • x⟫ : ℂ)) * f ((2 * π) • x) := by
          rw [hscale]
    _ = ∫ x : E, Complex.exp ((↑(-2 * π * ⟪x, ω⟫) * Complex.I)) •
          ((((2 * π) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * f ((2 * π) • x)) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [smul_eq_mul, inner_smul_right, real_inner_comm]
          push_cast
          ring_nf

/-- Rescaling identity relating `unitaryFourierInv` to Mathlib's `𝓕⁻`. -/
theorem unitaryFourierInv_eq_fourierInv_dilate (g : E → ℂ) (x : E) :
    unitaryFourierInv g x =
      𝓕⁻ (fun ω : E ↦
        (((2 * π) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * g ((2 * π) • ω)) x := by
  rw [unitaryFourierInv_eq_unitaryFourier_neg, unitaryFourier_eq_fourier_dilate,
    Real.fourierInv_eq_fourier_neg]

/-- Fourier inversion for continuous integrable functions with integrable unitary Fourier
transform: `unitaryFourierInv (unitaryFourier f) = f`. -/
theorem unitaryFourierInv_unitaryFourier {f : E → ℂ} (hf_cont : Continuous f)
    (hf_int : Integrable f) (hfhat_int : Integrable (unitaryFourier f)) :
    unitaryFourierInv (unitaryFourier f) = f := by
  have hpos : (0 : ℝ) < 2 * π := two_pi_pos
  have h1 : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf_int
  have h2 : Integrable (𝓕 f) := by
    have hsc := (hfhat_int.comp_smul hpos.ne').const_mul
      (((2 * π) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ)
    refine hsc.congr (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [unitaryFourier_def, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul, ← mul_assoc]
    norm_cast
    rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero]
    simp
  ext x
  rw [unitaryFourierInv_def]
  have h3 : 𝓕⁻ (unitaryFourier f) ((2 * π)⁻¹ • x) =
      (((2 * π) ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ) *
        𝓕⁻ (fun ω ↦ 𝓕 f ((2 * π)⁻¹ • ω)) ((2 * π)⁻¹ • x) := by
    simp only [Real.fourierInv_eq', unitaryFourier_def, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    ring
  rw [h3]
  have h4 : 𝓕⁻ (fun ω ↦ 𝓕 f ((2 * π)⁻¹ • ω)) ((2 * π)⁻¹ • x) =
      (((2 * π) ^ Module.finrank ℝ E : ℝ) : ℂ) * 𝓕⁻ (𝓕 f) x := by
    rw [Real.fourierInv_eq', Real.fourierInv_eq']
    have hcomp := Measure.integral_comp_smul volume
      (fun ξ : E ↦ Complex.exp ((↑(2 * π * ⟪ξ, x⟫) * Complex.I)) * 𝓕 f ξ) (2 * π)⁻¹
    rw [abs_inv, abs_pow, abs_inv, abs_of_pos hpos, inv_pow, inv_inv, Complex.real_smul] at hcomp
    calc ∫ ω : E, Complex.exp ((↑(2 * π * ⟪ω, (2 * π)⁻¹ • x⟫) * Complex.I)) •
          𝓕 f ((2 * π)⁻¹ • ω)
        = ∫ ω : E, Complex.exp ((↑(2 * π * ⟪(2 * π)⁻¹ • ω, x⟫) * Complex.I)) *
            𝓕 f ((2 * π)⁻¹ • ω) := by
            refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
            dsimp only
            rw [smul_eq_mul, inner_smul_right, inner_smul_left]
            simp
      _ = (((2 * π) ^ Module.finrank ℝ E : ℝ) : ℂ) *
            ∫ ξ : E, Complex.exp ((↑(2 * π * ⟪ξ, x⟫) * Complex.I)) • 𝓕 f ξ := by
            rw [hcomp]
            simp [smul_eq_mul]
  rw [h4, hf_cont.fourierInv_fourier_eq hf_int h2, ← mul_assoc, ← mul_assoc]
  norm_cast
  rw [← Real.rpow_natCast, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
  have hexp : -((Module.finrank ℝ E : ℝ) / 2) + -((Module.finrank ℝ E : ℝ) / 2) +
      (Module.finrank ℝ E : ℝ) = 0 := by ring
  rw [hexp, Real.rpow_zero]
  simp

/-- Dual Fourier inversion: `unitaryFourier (unitaryFourierInv g) = g` for continuous
integrable `g` with integrable `unitaryFourierInv g`. -/
theorem unitaryFourier_unitaryFourierInv {g : E → ℂ} (hg_cont : Continuous g)
    (hg_int : Integrable g) (hginv_int : Integrable (unitaryFourierInv g)) :
    unitaryFourier (unitaryFourierInv g) = g := by
  have h2 : unitaryFourierInv g = fun x ↦ unitaryFourier g (-x) :=
    funext (unitaryFourierInv_eq_unitaryFourier_neg g)
  have hneg_int : Integrable (unitaryFourier g) := by
    have hcomp := hginv_int.comp_neg
    refine hcomp.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [h2]
    dsimp only
    rw [neg_neg]
  ext x
  rw [h2]
  have hneg : (fun y : E ↦ unitaryFourier g (-y)) =
      unitaryFourier g ∘ (LinearIsometryEquiv.neg ℝ (E := E)) := rfl
  rw [hneg, unitaryFourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ (E := E))
    (unitaryFourier g) x]
  change unitaryFourier (unitaryFourier g) (-x) = g x
  rw [← unitaryFourierInv_eq_unitaryFourier_neg,
    unitaryFourierInv_unitaryFourier hg_cont hg_int hneg_int]

/-- Uniqueness of the `L¹` unitary Fourier representation: if `g ∈ L¹(E)` has
`unitaryFourierInv g = 0` everywhere, then `g = 0` almost everywhere. -/
theorem ae_eq_zero_of_unitaryFourierInv_eq_zero {g : E → ℂ} (hg : Integrable g)
    (h0 : ∀ x : E, unitaryFourierInv g x = 0) :
    g =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hg.locallyIntegrable fun φ hφ_cd hφ_cs ↦ ?_
  let φc : E → ℂ := fun x ↦ (φ x : ℂ)
  have hφc_cd : ContDiff ℝ (⊤ : ℕ∞) φc := Complex.ofRealCLM.contDiff.comp hφ_cd
  have hφc_cs : HasCompactSupport φc := hφ_cs.comp_left Complex.ofReal_zero
  let ψ : 𝓢(E, ℂ) := hφc_cs.toSchwartzMap hφc_cd
  let η : 𝓢(E, ℂ) := FourierTransform.fourier ψ
  have hη_inv : (𝓕⁻ (η : E → ℂ)) = φc := by
    rw [← SchwartzMap.fourierInv_coe]
    exact congrArg (fun f : 𝓢(E, ℂ) ↦ (f : E → ℂ)) (FourierTransform.fourierInv_fourier_eq ψ)
  have hL : Continuous fun p : E × E ↦ (-innerₗ E) p.1 p.2 := continuous_inner.neg
  have hfub := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar hL hg (η.integrable (μ := volume))
  have hzero : ∫ x : E, (𝓕⁻ g x) * (η x) = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
    have hx := h0 ((2 * π) • x)
    rw [unitaryFourierInv_def, smul_smul, inv_mul_cancel₀ two_pi_pos.ne', one_smul] at hx
    have hne : (((2 * π) ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (rpow_pos_of_pos two_pi_pos _).ne'
    have hgx : 𝓕⁻ g x = 0 := (mul_eq_zero.mp hx).resolve_left hne
    simp [hgx]
  have hswap : ∫ ω : E, g ω * (𝓕⁻ (η : E → ℂ) ω) = 0 := by
    have h1 : VectorFourier.fourierIntegral 𝐞 volume (-innerₗ E) g = 𝓕⁻ g := rfl
    have hflip : (-innerₗ E).flip = -innerₗ E := by
      ext x y
      simp [real_inner_comm]
    have h2 : VectorFourier.fourierIntegral 𝐞 volume (-innerₗ E).flip (η : E → ℂ) =
        𝓕⁻ (η : E → ℂ) := by
      rw [hflip]; rfl
    rw [h1, h2] at hfub
    simpa [hzero] using hfub.symm
  have hrew : ∫ x : E, φ x • g x = ∫ ω : E, g ω * (𝓕⁻ (η : E → ℂ) ω) := by
    rw [hη_inv]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [φc]
    rw [Complex.real_smul, mul_comm]
  exact hrew.trans hswap

end UnitaryFourier

/-! ### Schwartz Space and `L²` Unitary Fourier Equivalences -/

/-- Continuous linear equivalence `x ↦ c • x` on `E` for `c ≠ 0`. -/
def scalingCLE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ} (hc : c ≠ 0) :
    E ≃L[ℝ] E where
  toLinearEquiv :=
    { toFun := fun x ↦ c • x
      map_add' := fun x y ↦ smul_add c x y
      map_smul' := fun r x ↦ smul_comm c r x
      invFun := fun x ↦ c⁻¹ • x
      left_inv := fun x ↦ inv_smul_smul₀ hc x
      right_inv := fun x ↦ smul_inv_smul₀ hc x }
  continuous_toFun := continuous_const_smul c
  continuous_invFun := continuous_const_smul c⁻¹

/-- Rescaling a Schwartz function by `x ↦ (2π)^{n/2} * f ((2π) • x)`. -/
def schwartzDilateCLM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  (((2 * π) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scalingCLE E two_pi_pos.ne')

/-- The unitary Fourier transform as a continuous linear map on Schwartz space `𝓢(E, ℂ)`. -/
def unitaryFourierSchwartzCLM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  (FourierTransform.fourierCLM ℂ 𝓢(E, ℂ)).comp (schwartzDilateCLM E)

/-- The inverse unitary Fourier transform as a continuous linear map on `𝓢(E, ℂ)`. -/
def unitaryFourierInvSchwartzCLM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  (FourierTransform.fourierInvCLM ℂ 𝓢(E, ℂ)).comp (schwartzDilateCLM E)

section UnitaryFourierSchwartz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Pointwise evaluation of `unitaryFourierSchwartzCLM` agrees with `unitaryFourier`. -/
@[simp]
theorem unitaryFourierSchwartzCLM_apply (f : 𝓢(E, ℂ)) (ω : E) :
    unitaryFourierSchwartzCLM E f ω = unitaryFourier f ω := by
  rw [unitaryFourier_eq_fourier_dilate]
  rfl

/-- Pointwise evaluation of `unitaryFourierInvSchwartzCLM` agrees with `unitaryFourierInv`. -/
@[simp]
theorem unitaryFourierInvSchwartzCLM_apply (g : 𝓢(E, ℂ)) (x : E) :
    unitaryFourierInvSchwartzCLM E g x = unitaryFourierInv g x := by
  rw [unitaryFourierInv_eq_fourierInv_dilate, unitaryFourierInvSchwartzCLM,
    ContinuousLinearMap.comp_apply, FourierTransform.fourierInvCLM_apply,
    SchwartzMap.fourierInv_coe]
  rfl

/-- Left inverse on Schwartz space:
`unitaryFourierInvSchwartzCLM (unitaryFourierSchwartzCLM f) = f`. -/
@[simp]
theorem unitaryFourierInvSchwartzCLM_unitaryFourierSchwartzCLM (f : 𝓢(E, ℂ)) :
    unitaryFourierInvSchwartzCLM E (unitaryFourierSchwartzCLM E f) = f := by
  ext x
  rw [unitaryFourierInvSchwartzCLM_apply]
  have h1 : (unitaryFourierSchwartzCLM E f : E → ℂ) = unitaryFourier f :=
    funext (unitaryFourierSchwartzCLM_apply f)
  rw [h1]
  exact congrFun (unitaryFourierInv_unitaryFourier f.continuous f.integrable
    (h1 ▸ (unitaryFourierSchwartzCLM E f).integrable)) x

/-- Right inverse on Schwartz space:
`unitaryFourierSchwartzCLM (unitaryFourierInvSchwartzCLM g) = g`. -/
@[simp]
theorem unitaryFourierSchwartzCLM_unitaryFourierInvSchwartzCLM (g : 𝓢(E, ℂ)) :
    unitaryFourierSchwartzCLM E (unitaryFourierInvSchwartzCLM E g) = g := by
  ext x
  rw [unitaryFourierSchwartzCLM_apply]
  have h1 : (unitaryFourierInvSchwartzCLM E g : E → ℂ) = unitaryFourierInv g :=
    funext (unitaryFourierInvSchwartzCLM_apply g)
  rw [h1]
  exact congrFun (unitaryFourier_unitaryFourierInv g.continuous g.integrable
    (h1 ▸ (unitaryFourierInvSchwartzCLM E g).integrable)) x

end UnitaryFourierSchwartz

/-- The unitary Fourier transform on Schwartz space as a continuous linear equivalence
`𝓢(E, ℂ) ≃L[ℂ] 𝓢(E, ℂ)`. -/
def unitaryFourierSchwartzCLE (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : 𝓢(E, ℂ) ≃L[ℂ] 𝓢(E, ℂ) :=
  { unitaryFourierSchwartzCLM E with
    invFun := unitaryFourierInvSchwartzCLM E
    left_inv := unitaryFourierInvSchwartzCLM_unitaryFourierSchwartzCLM
    right_inv := unitaryFourierSchwartzCLM_unitaryFourierInvSchwartzCLM
    continuous_invFun := (unitaryFourierInvSchwartzCLM E).continuous }

section UnitaryFourierOps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Pointwise evaluation of `unitaryFourierSchwartzCLE`. -/
@[simp]
theorem unitaryFourierSchwartzCLE_apply (f : 𝓢(E, ℂ)) (ω : E) :
    unitaryFourierSchwartzCLE E f ω = unitaryFourier f ω :=
  unitaryFourierSchwartzCLM_apply f ω

/-- Pointwise evaluation of `(unitaryFourierSchwartzCLE E).symm`. -/
@[simp]
theorem unitaryFourierSchwartzCLE_symm_apply (g : 𝓢(E, ℂ)) (x : E) :
    (unitaryFourierSchwartzCLE E).symm g x = unitaryFourierInv g x :=
  unitaryFourierInvSchwartzCLM_apply g x

/-- Modulation property of `unitaryFourier`: multiplying by `e^{-i ⟪a, x⟫}` shifts frequency by
`a`. -/
theorem unitaryFourier_mul_cexp_neg_inner (f : E → ℂ) (a ω : E) :
    unitaryFourier (fun x : E ↦ Complex.exp (-Complex.I * (⟪a, x⟫ : ℂ)) * f x) ω =
      unitaryFourier f (ω + a) := by
  rw [unitaryFourier_eq_integral, unitaryFourier_eq_integral]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← mul_assoc, ← Complex.exp_add, inner_add_left]
  congr 2
  push_cast
  ring

/-- Translation property of `unitaryFourier`: translating by `a` multiplies by `e^{-i ⟪ω, a⟫}`. -/
theorem unitaryFourier_comp_sub (f : E → ℂ) (a ω : E) :
    unitaryFourier (fun x : E ↦ f (x - a)) ω =
      Complex.exp (-Complex.I * (⟪ω, a⟫ : ℂ)) * unitaryFourier f ω := by
  rw [unitaryFourier_eq_integral, unitaryFourier_eq_integral, ← mul_assoc,
    mul_comm (Complex.exp _), mul_assoc]
  congr 1
  rw [← integral_const_mul]
  have hshift := integral_sub_right_eq_self
    (μ := (volume : Measure E))
    (fun x : E ↦ Complex.exp (-Complex.I * (⟪ω, a⟫ : ℂ)) *
      (Complex.exp (-Complex.I * (⟪ω, x⟫ : ℂ)) * f x)) a
  rw [← hshift]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [← mul_assoc, ← Complex.exp_add, inner_sub_right]
  congr 2
  push_cast
  ring

/-- Multiplication / Parseval swap formula for `unitaryFourier` on `L¹(E)`:
`∫ ω, unitaryFourier f ω * g ω = ∫ x, f x * unitaryFourier g x`. -/
theorem integral_unitaryFourier_mul_eq {f g : E → ℂ} (hf : Integrable f) (hg : Integrable g) :
    ∫ ω : E, unitaryFourier f ω * g ω = ∫ x : E, f x * unitaryFourier g x := by
  have hpos : (0 : ℝ) < 2 * π := two_pi_pos
  let gDil : E → ℂ := fun ξ ↦
    (((2 * π) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * g ((2 * π) • ξ)
  have hgDil : Integrable gDil := (hg.comp_smul hpos.ne').const_mul _
  have hL : Continuous fun p : E × E ↦ (innerₗ E) p.1 p.2 := continuous_inner
  have hfub := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar hL hf hgDil
  have h1 : VectorFourier.fourierIntegral 𝐞 volume (innerₗ E) f = 𝓕 f := rfl
  have hflip : (innerₗ E).flip = innerₗ E := by
    ext x y
    simp
  have h2 : VectorFourier.fourierIntegral 𝐞 volume (innerₗ E).flip gDil = 𝓕 gDil := by
    rw [hflip]; rfl
  rw [h1, h2] at hfub
  have h3 : 𝓕 gDil = unitaryFourier g := by
    ext x
    exact (unitaryFourier_eq_fourier_dilate g x).symm
  rw [h3] at hfub
  have hsc := Measure.integral_comp_smul volume
    (fun ξ : E ↦ 𝓕 f ξ * g ((2 * π) • ξ)) (2 * π)⁻¹
  rw [abs_inv, abs_pow, abs_inv, abs_of_pos hpos, inv_pow, inv_inv, Complex.real_smul] at hsc
  have hpow : ((2 * π) ^ (-((Module.finrank ℝ E : ℝ) / 2))) *
      ((2 * π) ^ Module.finrank ℝ E) =
      (2 * π) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hpos]
    congr 1; ring
  have h4 : ∫ ω : E, unitaryFourier f ω * g ω = ∫ ξ : E, 𝓕 f ξ * gDil ξ := by
    calc ∫ ω : E, unitaryFourier f ω * g ω
        = (((2 * π) ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ) *
            ∫ ω : E, 𝓕 f ((2 * π)⁻¹ • ω) * g ((2 * π) • ((2 * π)⁻¹ • ω)) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          dsimp only
          rw [unitaryFourier_def, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, mul_assoc]
      _ = (((2 * π) ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ) *
            ((((2 * π) ^ Module.finrank ℝ E : ℝ) : ℂ) *
              ∫ ξ : E, 𝓕 f ξ * g ((2 * π) • ξ)) := by
          rw [hsc]
      _ = (((2 * π) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
            ∫ ξ : E, 𝓕 f ξ * g ((2 * π) • ξ) := by
          rw [← mul_assoc]; congr 1; exact_mod_cast hpow
      _ = ∫ ξ : E, 𝓕 f ξ * gDil ξ := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
          dsimp only [gDil]; ring
  rw [h4]
  simpa [smul_eq_mul] using hfub

private theorem lp2_norm_sq_eq_integral (u : Lp ℂ (2 : ℝ≥0∞) (volume : Measure E)) :
    ‖u‖ ^ 2 = ∫ x : E, ‖u x‖ ^ 2 := by
  have hu := Lp.memLp u
  have h1 := hu.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top
  rw [Lp.norm_def, h1, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat,
    ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
  norm_num

/-- Plancherel isometry on Schwartz space for the unitary Fourier transform:
`‖(unitaryFourierSchwartzCLM E f).toLp 2‖ = ‖f.toLp 2‖`. -/
theorem norm_toLp_unitaryFourierSchwartzCLM (f : 𝓢(E, ℂ)) :
    ‖(unitaryFourierSchwartzCLM E f).toLp (2 : ℝ≥0∞)‖ = ‖f.toLp (2 : ℝ≥0∞)‖ := by
  have hft : ((unitaryFourierSchwartzCLM E f).toLp (2 : ℝ≥0∞)) =
      𝓕 ((schwartzDilateCLM E f).toLp (2 : ℝ≥0∞)) :=
    (SchwartzMap.toLp_fourier_eq (schwartzDilateCLM E f)).symm
  rw [hft, MeasureTheory.Lp.norm_fourier_eq,
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    lp2_norm_sq_eq_integral, lp2_norm_sq_eq_integral]
  have hae1 := (schwartzDilateCLM E f).coeFn_toLp (2 : ℝ≥0∞) volume
  have hae2 := f.coeFn_toLp (2 : ℝ≥0∞) volume
  have hlhs : ∫ a : E, ‖((schwartzDilateCLM E f).toLp (2 : ℝ≥0∞) volume) a‖ ^ 2 =
      ∫ x : E, ‖schwartzDilateCLM E f x‖ ^ 2 :=
    integral_congr_ae (hae1.mono fun x hx ↦ by dsimp only; rw [hx])
  have hrhs : ∫ a : E, ‖(f.toLp (2 : ℝ≥0∞) volume) a‖ ^ 2 = ∫ y : E, ‖f y‖ ^ 2 :=
    integral_congr_ae (hae2.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hlhs, hrhs]
  have hpos : (0 : ℝ) < 2 * π := two_pi_pos
  have hscale := Measure.integral_comp_smul volume (fun y : E ↦ ‖f y‖ ^ 2) (2 * π)
  rw [abs_inv, abs_pow, abs_of_pos hpos, smul_eq_mul] at hscale
  have hpow : ((2 * π) ^ ((Module.finrank ℝ E : ℝ) / 2)) ^ 2 *
      ((2 * π) ^ Module.finrank ℝ E)⁻¹ = 1 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le,
      ← Real.rpow_natCast _ (Module.finrank ℝ E),
      ← Real.rpow_neg hpos.le, ← Real.rpow_add hpos]
    have hexp : (Module.finrank ℝ E : ℝ) / 2 * (2 : ℕ) + -(Module.finrank ℝ E : ℝ) = 0 := by
      push_cast
      ring
    rw [hexp, Real.rpow_zero]
  calc ∫ x : E, ‖schwartzDilateCLM E f x‖ ^ 2
      = ∫ x : E, ((2 * π) ^ ((Module.finrank ℝ E : ℝ) / 2)) ^ 2 * ‖f ((2 * π) • x)‖ ^ 2 := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          change ‖(((2 * π) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * f ((2 * π) • x)‖ ^ 2 = _
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (rpow_nonneg hpos.le _), mul_pow]
    _ = ((2 * π) ^ ((Module.finrank ℝ E : ℝ) / 2)) ^ 2 * ∫ x : E, ‖f ((2 * π) • x)‖ ^ 2 :=
          integral_const_mul _ _
    _ = (((2 * π) ^ ((Module.finrank ℝ E : ℝ) / 2)) ^ 2 *
          ((2 * π) ^ Module.finrank ℝ E)⁻¹) * ∫ y : E, ‖f y‖ ^ 2 := by
          rw [hscale]; ring
    _ = ∫ y : E, ‖f y‖ ^ 2 := by rw [hpow, one_mul]

private theorem norm_toLp_unitaryFourierInvSchwartzCLM (g : 𝓢(E, ℂ)) :
    ‖(unitaryFourierInvSchwartzCLM E g).toLp (2 : ℝ≥0∞)‖ = ‖g.toLp (2 : ℝ≥0∞)‖ := by
  have h1 := norm_toLp_unitaryFourierSchwartzCLM (unitaryFourierInvSchwartzCLM E g)
  rw [unitaryFourierSchwartzCLM_unitaryFourierInvSchwartzCLM] at h1
  exact h1.symm

private theorem denseRange_toLpCLM_complex :
    DenseRange (SchwartzMap.toLpCLM ℂ (E := E) ℂ (2 : ℝ≥0∞) (volume : Measure E)) :=
  SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top

end UnitaryFourierOps

private def unitaryFourierL2Fwd (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Lp ℂ (2 : ℝ≥0∞) (volume : Measure E) →L[ℂ] Lp ℂ (2 : ℝ≥0∞) (volume : Measure E) :=
  (((SchwartzMap.toLpCLM ℂ (E := E) ℂ (2 : ℝ≥0∞) volume).comp
    (unitaryFourierSchwartzCLM E)).toLinearMap).extendOfNorm
    (SchwartzMap.toLpCLM ℂ (E := E) ℂ (2 : ℝ≥0∞) volume).toLinearMap

private def unitaryFourierL2Inv (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Lp ℂ (2 : ℝ≥0∞) (volume : Measure E) →L[ℂ] Lp ℂ (2 : ℝ≥0∞) (volume : Measure E) :=
  (((SchwartzMap.toLpCLM ℂ (E := E) ℂ (2 : ℝ≥0∞) volume).comp
    (unitaryFourierInvSchwartzCLM E)).toLinearMap).extendOfNorm
    (SchwartzMap.toLpCLM ℂ (E := E) ℂ (2 : ℝ≥0∞) volume).toLinearMap

section UnitaryFourierL2Aux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem unitaryFourierL2Fwd_toLp (f : 𝓢(E, ℂ)) :
    unitaryFourierL2Fwd E (f.toLp (2 : ℝ≥0∞)) = (unitaryFourierSchwartzCLM E f).toLp (2 : ℝ≥0∞) :=
  LinearMap.extendOfNorm_eq
    (f := (((SchwartzMap.toLpCLM ℂ (E := E) ℂ (2 : ℝ≥0∞) volume).comp
      (unitaryFourierSchwartzCLM E)).toLinearMap))
    (e := (SchwartzMap.toLpCLM ℂ (E := E) ℂ (2 : ℝ≥0∞) volume).toLinearMap)
    (denseRange_toLpCLM_complex (E := E))
    ⟨1, fun h ↦ by
      simp only [one_mul, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        SchwartzMap.toLpCLM_apply]
      exact (norm_toLp_unitaryFourierSchwartzCLM h).le⟩ f

private theorem unitaryFourierL2Inv_toLp (g : 𝓢(E, ℂ)) :
    unitaryFourierL2Inv E (g.toLp (2 : ℝ≥0∞)) =
      (unitaryFourierInvSchwartzCLM E g).toLp (2 : ℝ≥0∞) :=
  LinearMap.extendOfNorm_eq
    (f := (((SchwartzMap.toLpCLM ℂ (E := E) ℂ (2 : ℝ≥0∞) volume).comp
      (unitaryFourierInvSchwartzCLM E)).toLinearMap))
    (e := (SchwartzMap.toLpCLM ℂ (E := E) ℂ (2 : ℝ≥0∞) volume).toLinearMap)
    (denseRange_toLpCLM_complex (E := E))
    ⟨1, fun h ↦ by
      simp only [one_mul, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        SchwartzMap.toLpCLM_apply]
      exact (norm_toLp_unitaryFourierInvSchwartzCLM h).le⟩ g

end UnitaryFourierL2Aux

/-- The unitary Fourier transform on `L²(E)` as a linear isometry equivalence
`Lp ℂ 2 volume ≃ₗᵢ[ℂ] Lp ℂ 2 volume`. -/
def unitaryFourierL2 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Lp ℂ (2 : ℝ≥0∞) (volume : Measure E) ≃ₗᵢ[ℂ] Lp ℂ (2 : ℝ≥0∞) (volume : Measure E) where
  toLinearEquiv :=
    { toFun := unitaryFourierL2Fwd E
      map_add' := map_add _
      map_smul' := map_smul _
      invFun := unitaryFourierL2Inv E
      left_inv := fun u ↦ congrFun
        ((denseRange_toLpCLM_complex (E := E)).equalizer
          ((unitaryFourierL2Inv E).comp (unitaryFourierL2Fwd E)).continuous
          continuous_id (funext fun f ↦ by
            simp [unitaryFourierL2Fwd_toLp, unitaryFourierL2Inv_toLp])) u
      right_inv := fun u ↦ congrFun
        ((denseRange_toLpCLM_complex (E := E)).equalizer
          ((unitaryFourierL2Fwd E).comp (unitaryFourierL2Inv E)).continuous
          continuous_id (funext fun g ↦ by
            simp [unitaryFourierL2Fwd_toLp, unitaryFourierL2Inv_toLp])) u }
  norm_map' := fun u ↦ congrFun
    ((denseRange_toLpCLM_complex (E := E)).equalizer
      (continuous_norm.comp (unitaryFourierL2Fwd E).continuous)
      continuous_norm (funext fun f ↦ by
        simp [unitaryFourierL2Fwd_toLp, norm_toLp_unitaryFourierSchwartzCLM])) u

section UnitaryFourierL2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- On Schwartz functions, `unitaryFourierL2` agrees with `unitaryFourierSchwartzCLM`. -/
@[simp]
theorem unitaryFourierL2_toLp_schwartz (f : 𝓢(E, ℂ)) :
    unitaryFourierL2 E (f.toLp (2 : ℝ≥0∞)) = (unitaryFourierSchwartzCLM E f).toLp (2 : ℝ≥0∞) :=
  unitaryFourierL2Fwd_toLp f

/-- On Schwartz functions, `(unitaryFourierL2 E).symm` agrees with
`unitaryFourierInvSchwartzCLM`. -/
@[simp]
theorem unitaryFourierL2_symm_toLp_schwartz (g : 𝓢(E, ℂ)) :
    (unitaryFourierL2 E).symm (g.toLp (2 : ℝ≥0∞)) =
      (unitaryFourierInvSchwartzCLM E g).toLp (2 : ℝ≥0∞) :=
  unitaryFourierL2Inv_toLp g

private theorem integral_unitaryFourierL2_mul_schwartz (u : Lp ℂ (2 : ℝ≥0∞) (volume : Measure E))
    (ψ : 𝓢(E, ℂ)) :
    ∫ ω : E, (unitaryFourierL2 E u : E → ℂ) ω * ψ ω =
      ∫ x : E, (u : E → ℂ) x * unitaryFourier ψ x := by
  have hg1_mem : MemLp (fun ω : E ↦ star (ψ ω)) (2 : ℝ≥0∞) volume :=
    (ψ.memLp (2 : ℝ≥0∞) volume).star
  let g1 : Lp ℂ (2 : ℝ≥0∞) (volume : Measure E) := hg1_mem.toLp (fun ω : E ↦ star (ψ ω))
  let L1 : Lp ℂ (2 : ℝ≥0∞) (volume : Measure E) →L[ℂ] ℂ :=
    (InnerProductSpace.toDual ℂ (Lp ℂ (2 : ℝ≥0∞) (volume : Measure E)) g1).comp
      (unitaryFourierL2 E).toContinuousLinearEquiv.toContinuousLinearMap
  have hL1 (v : Lp ℂ (2 : ℝ≥0∞) (volume : Measure E)) :
      L1 v = ∫ ω : E, (unitaryFourierL2 E v : E → ℂ) ω * ψ ω := by
    have hdu : L1 v = inner ℂ g1 (unitaryFourierL2 E v) := by
      simp [L1, InnerProductSpace.toDual_apply_apply]
    rw [hdu, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg1_mem.coeFn_toLp] with ω hω
    dsimp only [g1]
    rw [hω, RCLike.inner_apply, starRingEnd_apply, star_star, mul_comm]
  have hg2_mem : MemLp (fun x : E ↦ star ((unitaryFourierSchwartzCLM E ψ : E → ℂ) x))
      (2 : ℝ≥0∞) volume :=
    ((unitaryFourierSchwartzCLM E ψ).memLp (2 : ℝ≥0∞) volume).star
  let g2 : Lp ℂ (2 : ℝ≥0∞) (volume : Measure E) :=
    hg2_mem.toLp (fun x : E ↦ star ((unitaryFourierSchwartzCLM E ψ : E → ℂ) x))
  let L2' : Lp ℂ (2 : ℝ≥0∞) (volume : Measure E) →L[ℂ] ℂ :=
    InnerProductSpace.toDual ℂ (Lp ℂ (2 : ℝ≥0∞) (volume : Measure E)) g2
  have hL2 (v : Lp ℂ (2 : ℝ≥0∞) (volume : Measure E)) :
      L2' v = ∫ x : E, (v : E → ℂ) x * unitaryFourier ψ x := by
    have hdu : L2' v = inner ℂ g2 v := by
      simp [L2', InnerProductSpace.toDual_apply_apply]
    rw [hdu, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg2_mem.coeFn_toLp] with x hx
    dsimp only [g2]
    rw [hx, RCLike.inner_apply, starRingEnd_apply, star_star,
      unitaryFourierSchwartzCLM_apply, mul_comm]
  have heq : L1 = L2' := by
    refine ContinuousLinearMap.ext fun v ↦ congrFun
      ((denseRange_toLpCLM_complex (E := E)).equalizer
        L1.continuous L2'.continuous (funext fun f ↦ ?_)) v
    dsimp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
    rw [hL1, hL2, unitaryFourierL2_toLp_schwartz]
    have hL_eq : ∫ ω : E, ((unitaryFourierSchwartzCLM E f).toLp (2 : ℝ≥0∞) volume : E → ℂ) ω *
        ψ ω = ∫ ω : E, unitaryFourier f ω * ψ ω := by
      refine integral_congr_ae ?_
      filter_upwards [(unitaryFourierSchwartzCLM E f).coeFn_toLp (2 : ℝ≥0∞) volume] with ω hω
      rw [hω, unitaryFourierSchwartzCLM_apply]
    have hR_eq : ∫ x : E, (f.toLp (2 : ℝ≥0∞) volume : E → ℂ) x * unitaryFourier ψ x =
        ∫ x : E, f x * unitaryFourier ψ x := by
      refine integral_congr_ae ?_
      filter_upwards [f.coeFn_toLp (2 : ℝ≥0∞) volume] with x hx
      rw [hx]
    rw [hL_eq, hR_eq]
    exact integral_unitaryFourier_mul_eq (f.integrable (μ := volume)) (ψ.integrable (μ := volume))
  rw [← hL1, ← hL2, heq]

/-- Agreement of the `L¹` and `L²` unitary Fourier transforms on `L¹(E) ∩ L²(E)`. -/
theorem unitaryFourierL2_eq_unitaryFourier_ae {f : E → ℂ} (hf1 : Integrable f)
    (hf2 : MemLp f (2 : ℝ≥0∞) volume) :
    (unitaryFourierL2 E (hf2.toLp f) : E → ℂ) =ᵐ[volume] unitaryFourier f := by
  rw [← sub_ae_eq_zero]
  have hloc1 : LocallyIntegrable (unitaryFourierL2 E (hf2.toLp f) : E → ℂ) volume :=
    (Lp.memLp (p := (2 : ℝ≥0∞)) _).locallyIntegrable (by norm_num)
  have hloc : LocallyIntegrable ((unitaryFourierL2 E (hf2.toLp f) : E → ℂ) - unitaryFourier f)
      volume :=
    hloc1.sub (continuous_unitaryFourier hf1).locallyIntegrable
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun φ hφ_cd hφ_cs ↦ ?_
  let φc : E → ℂ := fun x ↦ (φ x : ℂ)
  have hφc_cd : ContDiff ℝ (⊤ : ℕ∞) φc := Complex.ofRealCLM.contDiff.comp hφ_cd
  have hφc_cs : HasCompactSupport φc := hφ_cs.comp_left Complex.ofReal_zero
  let ψ : 𝓢(E, ℂ) := hφc_cs.toSchwartzMap hφc_cd
  have hint1 : Integrable (fun ω : E ↦ (unitaryFourierL2 E (hf2.toLp f) : E → ℂ) ω * ψ ω) :=
    (Lp.memLp (p := (2 : ℝ≥0∞)) _).integrable_mul (ψ.memLp (2 : ℝ≥0∞) volume)
  have hbdd_uf : ∀ᵐ ω : E ∂volume,
      ‖unitaryFourier f ω‖ ≤ (2 * π) ^ (-((Module.finrank ℝ E : ℝ) / 2)) * ∫ x : E, ‖f x‖ :=
    Eventually.of_forall (norm_unitaryFourier_le f)
  have hint2 : Integrable (fun ω : E ↦ unitaryFourier f ω * ψ ω) :=
    (ψ.integrable (μ := volume)).bdd_mul (continuous_unitaryFourier hf1).aestronglyMeasurable
      hbdd_uf
  have hpair : ∫ ω : E, (unitaryFourierL2 E (hf2.toLp f) : E → ℂ) ω * ψ ω =
      ∫ ω : E, unitaryFourier f ω * ψ ω := by
    rw [integral_unitaryFourierL2_mul_schwartz]
    have h1 : ∫ x : E, (hf2.toLp f : E → ℂ) x * unitaryFourier ψ x =
        ∫ x : E, f x * unitaryFourier ψ x := by
      refine integral_congr_ae ?_
      filter_upwards [hf2.coeFn_toLp] with x hx
      rw [hx]
    rw [h1]
    exact (integral_unitaryFourier_mul_eq hf1 (ψ.integrable (μ := volume))).symm
  have hsub : ∫ x : E, φ x • ((unitaryFourierL2 E (hf2.toLp f) : E → ℂ) - unitaryFourier f) x =
      ∫ ω : E, ((unitaryFourierL2 E (hf2.toLp f) : E → ℂ) ω * ψ ω -
        unitaryFourier f ω * ψ ω) := by
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    change (φ ω : ℂ) * ((unitaryFourierL2 E (hf2.toLp f) : E → ℂ) ω - unitaryFourier f ω) =
      (unitaryFourierL2 E (hf2.toLp f) : E → ℂ) ω * (φ ω : ℂ) - unitaryFourier f ω * (φ ω : ℂ)
    ring
  rw [hsub, integral_sub hint1 hint2, hpair, sub_self]

/-- Agreement of the inverse `L²` and `L¹` unitary Fourier transforms on `L¹(E) ∩ L²(E)`. -/
theorem unitaryFourierL2_symm_eq_unitaryFourierInv_ae {g : E → ℂ} (hg1 : Integrable g)
    (hg2 : MemLp g (2 : ℝ≥0∞) volume) :
    ((unitaryFourierL2 E).symm (hg2.toLp g) : E → ℂ) =ᵐ[volume] unitaryFourierInv g := by
  have hneg_mp : MeasurePreserving (fun x : E ↦ -x) volume volume :=
    Measure.measurePreserving_neg volume
  have hg_neg1 : Integrable (fun ω : E ↦ g (-ω)) := hg1.comp_neg
  have hg_neg2 : MemLp (fun ω : E ↦ g (-ω)) (2 : ℝ≥0∞) volume :=
    hg2.comp_measurePreserving hneg_mp
  have hsymm_eq : (unitaryFourierL2 E).symm (hg2.toLp g) =
      unitaryFourierL2 E (hg_neg2.toLp (fun ω : E ↦ g (-ω))) := by
    have hcomp_eq : ∀ u : Lp ℂ (2 : ℝ≥0∞) (volume : Measure E),
        (unitaryFourierL2 E).symm u =
          unitaryFourierL2 E
            (Lp.compMeasurePreserving (fun ω : E ↦ -ω) hneg_mp u) := by
      intro u
      refine congrFun
        ((denseRange_toLpCLM_complex (E := E)).equalizer
          (unitaryFourierL2 E).symm.continuous
          ((unitaryFourierL2 E).continuous.comp
            (Lp.compMeasurePreservingₗᵢ ℂ (fun ω : E ↦ -ω) hneg_mp).continuous)
          (funext fun f ↦ ?_)) u
      dsimp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
      rw [unitaryFourierL2_symm_toLp_schwartz]
      let fneg : 𝓢(E, ℂ) :=
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (LinearIsometryEquiv.neg ℝ (E := E)).toContinuousLinearEquiv f
      have hfneg_toLp :
          Lp.compMeasurePreservingₗᵢ ℂ (fun ω : E ↦ -ω) hneg_mp (f.toLp (2 : ℝ≥0∞)) =
          fneg.toLp (2 : ℝ≥0∞) := by
        refine Lp.ext_iff.mpr ?_
        filter_upwards [Lp.coeFn_compMeasurePreserving (f.toLp (2 : ℝ≥0∞)) hneg_mp,
          hneg_mp.quasiMeasurePreserving.ae (f.coeFn_toLp (2 : ℝ≥0∞) volume),
          fneg.coeFn_toLp (2 : ℝ≥0∞) volume] with x hx1 hx2 hx3
        change (Lp.compMeasurePreserving (fun ω : E ↦ -ω) hneg_mp (f.toLp (2 : ℝ≥0∞)) : E → ℂ) x =
          (fneg.toLp (2 : ℝ≥0∞) volume : E → ℂ) x
        rw [hx1, hx3]
        exact hx2
      rw [hfneg_toLp, unitaryFourierL2_toLp_schwartz]
      congr 1
      ext x
      rw [unitaryFourierInvSchwartzCLM_apply, unitaryFourierSchwartzCLM_apply,
        unitaryFourierInv_eq_unitaryFourier_neg]
      have hfneg_eq : (fneg : E → ℂ) = f ∘ (LinearIsometryEquiv.neg ℝ (E := E)) := rfl
      rw [hfneg_eq, unitaryFourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ (E := E))]
      rfl
    rw [hcomp_eq]
    refine congrArg (unitaryFourierL2 E) (Lp.ext_iff.mpr ?_)
    filter_upwards [Lp.coeFn_compMeasurePreserving (hg2.toLp g) hneg_mp,
      hneg_mp.quasiMeasurePreserving.ae hg2.coeFn_toLp, hg_neg2.coeFn_toLp] with x hx1 hx2 hx3
    rw [hx1, hx3]
    exact hx2
  rw [hsymm_eq]
  filter_upwards [unitaryFourierL2_eq_unitaryFourier_ae hg_neg1 hg_neg2] with x hx
  rw [hx, unitaryFourierInv_eq_unitaryFourier_neg]
  have hfneg_eq : (fun ω : E ↦ g (-ω)) = g ∘ (LinearIsometryEquiv.neg ℝ (E := E)) := rfl
  rw [hfneg_eq, unitaryFourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ (E := E))]
  rfl

/-! ### Gaussian Unitary Fourier Formula -/

/-- Explicit unitary Fourier transform of the isotropic Gaussian `x ↦ exp (-t * ‖x‖^2)`
for `t > 0`:
`unitaryFourier (fun x ↦ Complex.exp (-t * ‖x‖^2)) ω = (2 * t)^{-n/2} * exp (-‖ω‖^2 / (4 * t))`. -/
theorem unitaryFourier_cexp_neg_mul_norm_sq {t : ℝ} (ht : 0 < t) (ω : E) :
    unitaryFourier (fun x : E ↦ Complex.exp (-(t : ℂ) * (‖x‖ ^ 2 : ℂ))) ω =
      (((2 * t) ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ) *
        Complex.exp (-((‖ω‖ ^ 2 / (4 * t) : ℝ) : ℂ)) := by
  rw [unitaryFourier_eq_integral]
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ] E := b.repr.symm
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  have hint_eq : ∫ x : E, Complex.exp (-Complex.I * (⟪ω, x⟫ : ℂ)) *
        Complex.exp (-(t : ℂ) * (‖x‖ ^ 2 : ℂ)) =
      ∫ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
        Complex.exp (-(t : ℂ) * (‖v‖ ^ 2 : ℂ) + (-Complex.I) * (⟪e.symm ω, v⟫ : ℂ)) := by
    rw [← hmp.integral_comp e.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only
    have hnorm : ‖e v‖ = ‖v‖ := e.norm_map v
    have hinner : ⟪ω, e v⟫ = ⟪e.symm ω, v⟫ := by
      simpa using e.inner_map_map (e.symm ω) v
    rw [hnorm, hinner, ← Complex.exp_add]
    congr 1
    ring
  rw [hint_eq, GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (by simpa using ht)]
  rw [Fintype.card_fin, e.symm.norm_map, ← mul_assoc]
  have hpi : (0 : ℝ) < π := pi_pos
  have h2pi : (0 : ℝ) < 2 * π := two_pi_pos
  have h2t : (0 : ℝ) < 2 * t := by positivity
  have hpow : (((2 * π) ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ) *
      ((π : ℂ) / (t : ℂ)) ^ ((Module.finrank ℝ E : ℕ) / 2 : ℂ) =
      (((2 * t) ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ) := by
    have hexp_cast : ((Module.finrank ℝ E : ℕ) / 2 : ℂ) =
        (((Module.finrank ℝ E : ℝ) / 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    have h1 : ((π : ℂ) / (t : ℂ)) ^ ((Module.finrank ℝ E : ℕ) / 2 : ℂ) =
        (((π / t) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) := by
      rw [hexp_cast, ← Complex.ofReal_div, ← Complex.ofReal_cpow (div_nonneg hpi.le ht.le)]
    rw [h1]
    norm_cast
    have hpi_t : π / t = (2 * π) * (2 * t)⁻¹ := by field_simp [ht.ne']
    rw [hpi_t, mul_rpow h2pi.le (inv_nonneg.2 h2t.le),
      ← Real.rpow_neg_one, ← Real.rpow_mul h2t.le, ← mul_assoc,
      ← Real.rpow_add h2pi]
    have hexp : -((Module.finrank ℝ E : ℝ) / 2) + (Module.finrank ℝ E : ℝ) / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero, one_mul]
    congr 1; ring
  rw [hpow]
  congr 2
  push_cast
  have hI2 : (-Complex.I) ^ 2 = -1 := by
    rw [neg_sq, Complex.I_sq]
  rw [hI2]
  field_simp [ht.ne']

end UnitaryFourierL2

end Papers.arxiv_2502_17950
