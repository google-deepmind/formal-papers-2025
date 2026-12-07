module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marco Zank, "A note on the space-time
variational formulation for the wave equation with source term in $L^2(Q)$", arXiv:2512.23807
(arXiv:2512.23807v2), https://arxiv.org/abs/2512.23807. Original paper copyright (c) 2026 Marco
Zank, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2512_23807.WaveFormulation
public import PaperLib.Analysis.Spectral.DirichletMaxMin.WeylBounds

import Mathlib.MeasureTheory.Measure.SeparableMeasure
import PaperLib.Analysis.InnerProductSpace.HilbertTensorProduct
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Cylinder Fubini Calculus, Temporal Fourier Traces, and Poincaré Bounds

This module establishes Fubini factorization, slice-wise traces, temporal Fourier coefficients
`cylTimeCoeff`, fundamental theorem of calculus along $(0, T)$, orthogonal spatial Parseval
identities, and sharp temporal Poincaré bounds on $H^{1,1}_{0;0,}(Q)$ and $H^{1,1}_{0;,0}(Q)$:

1. **Modal traces and Fubini inner products**: proves that tensor-product modes
   $\varphi(x)\zeta(t)$ lie in $H^{1,1}_{0;0,}(Q)$ when $\zeta(0) = 0$ and in
   $H^{1,1}_{0;,0}(Q)$ when $\zeta(T) = 0$, and computes $L^2(Q)$ and $H^1(Q)$ inner products via
   Fubini factorization.
2. **Temporal Fourier coefficients and FTC along $(0, T)$**: defines
   `cylTimeCoeff f ψ t = ∫ x ∈ Ω, f(x, t) ψ(x)`, proves weak temporal differentiability and FTC
   representations for elements with zero initial or terminal trace, and derives modal Poincaré
   estimates.
3. **Orthogonal spatial Parseval and sharp Poincaré bounds**: derives $L^2(Q)$ Parseval summation
   and the sharp inequality $\|w\|_{L^2(Q)} \le \frac{T}{\sqrt{2}} \|\partial_t w\|_{L^2(Q)}$
   for both $H^{1,1}_{0;0,}(Q)$ and $H^{1,1}_{0;,0}(Q)$ unconditionally in `d`, `Omega`, and `T`.

## Main declarations

* `Papers.«arxiv-2512.23807».integral_spaceTimeCylinder_mul`,
  `Papers.«arxiv-2512.23807».slice_ae_of_cyl_ae`: Fubini factorization and slice-wise `a.e.`
  transfer on $Q = \Omega \times (0, T)$.
* `Papers.«arxiv-2512.23807».mem_h11InitZeroSubmodule_ofSpatialTemporal`,
  `Papers.«arxiv-2512.23807».mem_h11TermZeroSubmodule_ofSpatialTemporal`,
  `Papers.«arxiv-2512.23807».inner_cylVal_ofSpatialTemporal`,
  `Papers.«arxiv-2512.23807».inner_cylGradX_ofSpatialTemporal`,
  `Papers.«arxiv-2512.23807».inner_cylDt_ofSpatialTemporal`,
  `Papers.«arxiv-2512.23807».norm_sq_ofSpatialTemporal`: modal tensor-product traces and inner
  products in $H^{1,1}_{0;0,}(Q)$ and $H^{1,1}_{0;,0}(Q)$.
* `Papers.«arxiv-2512.23807».cylTimeCoeff`, `Papers.«arxiv-2512.23807».cylTimeCoeff_def`,
  `Papers.«arxiv-2512.23807».integrableOn_cylTimeCoeff`,
  `Papers.«arxiv-2512.23807».integral_cyl_mul_time_spatial`,
  `Papers.«arxiv-2512.23807».hasWeakLineDerivOn_cylTimeCoeff_of_hasZeroInitTrace`,
  `Papers.«arxiv-2512.23807».hasWeakLineDerivOn_cylTimeCoeff_of_hasZeroTermTrace`,
  `Papers.«arxiv-2512.23807».summable_and_norm_sq_cyl_eq_tsum_cylTimeCoeff_sq`: temporal Fourier
  projections, weak time derivatives, and spatial Parseval factorization.
* `Papers.«arxiv-2512.23807».norm_cylVal_sq_le_of_hasZeroInitTrace`,
  `Papers.«arxiv-2512.23807».norm_cylVal_sq_le_of_hasZeroTermTrace`: sharp temporal Poincaré
  bounds $\|w\|_{L^2(Q)}^2 \le \frac{T^2}{2} \|\partial_t w\|_{L^2(Q)}^2$.

## Source correspondence

Corresponds to `zank.tex` (`arXiv:2512.23807v2`):
* Section 2 (`zank:sec:FS`, lines 102–118), sharp Poincaré inequality and temporal traces for
  $H^{1,1}_{0;0,}(Q)$ and $H^{1,1}_{0;,0}(Q)$: `mem_h11InitZeroSubmodule_ofSpatialTemporal`,
  `mem_h11TermZeroSubmodule_ofSpatialTemporal`, `norm_cylVal_sq_le_of_hasZeroInitTrace`,
  `norm_cylVal_sq_le_of_hasZeroTermTrace`.

-/

public section

noncomputable section

namespace Papers.arxiv_2512_23807

open Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Interval Topology

section ModalTracesAndFubini

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))} {T : ℝ}

/-- Fubini factorization for product integrands $f(x) g(t)$ on the space-time cylinder
$Q = \Omega \times (0, T)$. -/
theorem integral_spaceTimeCylinder_mul
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (g : ℝ → ℝ) :
    ∫ p in (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      f (cylSpacePart p) * g (cylTimePart p) =
      (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), f x) * (∫ t in Ioo 0 T, g t) := by
  rw [setIntegral_spaceTimeCylinder_eq_prod]
  have heq : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      f (cylSpacePart (cylCoord q.1 q.2)) * g (cylTimePart (cylCoord q.1 q.2))) =
      fun q ↦ f q.1 * g q.2 := by
    ext ⟨x, t⟩
    simp
  rw [heq, parabolicCylinderMeasure_def]
  exact MeasureTheory.integral_prod_mul f g

/-- Slice-wise almost-everywhere projection of an almost-everywhere property on
$Q = \Omega \times (0, T)$. -/
theorem slice_ae_of_cyl_ae
    {P : EuclideanSpace ℝ (Fin (d + 1)) → Prop}
    (hP : ∀ᵐ p ∂volume.restrict
      (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))), P p) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))), P (cylCoord x t) := by
  have h1 : ∀ᵐ q ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))).prod
      (volume.restrict (Ioo 0 T)), P (cylCoord q.1 q.2) := by
    rw [Measure.prod_restrict]
    have hpre : (cylCoordMeasurableEquiv d) ⁻¹'
        (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
        (Omega : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Ioo 0 T := by
      ext ⟨x, t⟩
      simp [cylCoordMeasurableEquiv_apply]
    have hmp := (measurePreserving_cylCoordMeasurableEquiv d).restrict_preimage_emb
      (cylCoordMeasurableEquiv d).measurableEmbedding
      (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))
    rw [hpre] at hmp
    have hcomp := hmp.quasiMeasurePreserving.ae hP
    filter_upwards [hcomp] with q hq
    simpa only [Function.comp_apply, cylCoordMeasurableEquiv_apply] using hq
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1)

/-- Every tensor-product modal element $(x, t) \mapsto \varphi(x)\zeta(t)$ with
$\varphi \in H^1_0(\Omega)$ and $\zeta \in C^1(\mathbb{R})$ satisfies the homogeneous lateral
boundary condition on $\partial\Omega \times [0, T]$. -/
theorem hasZeroLateralTrace_ofSpatialTemporal
    (φ : H10Spatial Omega) (ζ : ℝ → ℝ) (hζ : ContDiff ℝ 1 ζ) :
    HasZeroLateralTrace (ofSpatialTemporal (T := T) φ ζ hζ) := by
  rw [hasZeroLateralTrace_iff]
  have hval_slice := slice_ae_of_cyl_ae (cylVal_ofSpatialTemporal_ae (T := T) φ ζ hζ)
  have hgx_slice := slice_ae_of_cyl_ae (cylGradX_ofSpatialTemporal_ae (T := T) φ ζ hζ)
  filter_upwards [hval_slice, hgx_slice] with t hvt hgt
  refine ⟨ζ t • φ, ?_, ?_⟩
  · filter_upwards [hvt, Lp.coeFn_smul (ζ t) (W1p.value (φ : W1p volume Omega 2))] with x hx1 hx2
    have hsm : W1p.value ((ζ t • φ : H10Spatial Omega) : W1p volume Omega 2) =
        ζ t • W1p.value (φ : W1p volume Omega 2) := by
      rw [Submodule.coe_smul, ← W1p.valueL_apply, map_smul, W1p.valueL_apply]
    simp only [hx1, cylSpacePart_cylCoord, cylTimePart_cylCoord, hsm, hx2, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  · filter_upwards [hgt, Lp.coeFn_smul (ζ t) (W1p.gradient (φ : W1p volume Omega 2))] with x hx1 hx2
    have hsm : W1p.gradient ((ζ t • φ : H10Spatial Omega) : W1p volume Omega 2) =
        ζ t • W1p.gradient (φ : W1p volume Omega 2) := by
      rw [Submodule.coe_smul, ← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
    simp only [hx1, cylSpacePart_cylCoord, cylTimePart_cylCoord, hsm, hx2, Pi.smul_apply]

/-- A modal element $\varphi(x)\zeta(t)$ with $\zeta(0) = 0$ satisfies the homogeneous initial
condition $u(\cdot, 0) = 0$ on $Q = \Omega \times (0, T)$. -/
theorem hasZeroInitTrace_ofSpatialTemporal (hT : 0 < T)
    (φ : H10Spatial Omega) (ζ : ℝ → ℝ) (hζ : ContDiff ℝ 1 ζ) (hζ0 : ζ 0 = 0) :
    HasZeroInitTrace (ofSpatialTemporal (T := T) φ ζ hζ) := by
  rw [hasZeroInitTrace_iff]
  intro ψ η hη hηT
  have hae : (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦
      cylVal (ofSpatialTemporal (T := T) φ ζ hζ) p * deriv η (cylTimePart p) *
        ψ (cylSpacePart p) +
      cylDt (ofSpatialTemporal (T := T) φ ζ hζ) p * η (cylTimePart p) *
        ψ (cylSpacePart p)) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun p ↦ (W1p.value (φ : W1p volume Omega 2) (cylSpacePart p) * ψ (cylSpacePart p)) *
        (ζ (cylTimePart p) * deriv η (cylTimePart p) +
          deriv ζ (cylTimePart p) * η (cylTimePart p)) := by
    filter_upwards [cylVal_ofSpatialTemporal_ae (T := T) φ ζ hζ,
      cylDt_ofSpatialTemporal_ae (T := T) φ ζ hζ] with p hv hd
    rw [hv, hd]
    ring
  rw [integral_congr_ae hae]
  have hg_cont : Continuous (fun t ↦ ζ t * deriv η t + deriv ζ t * η t) :=
    (hζ.continuous.mul (hη.continuous_deriv le_rfl)).add
      ((hζ.continuous_deriv le_rfl).mul hη.continuous)
  rw [integral_spaceTimeCylinder_mul
    (f := fun x ↦ W1p.value (φ : W1p volume Omega 2) x * ψ x)
    (g := fun t ↦ ζ t * deriv η t + deriv ζ t * η t)]
  have hftc : ∫ t in Ioo 0 T, (ζ t * deriv η t + deriv ζ t * η t) = 0 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
    have hderiv : ∀ t ∈ uIcc 0 T,
        HasDerivAt (fun s ↦ ζ s * η s) (ζ t * deriv η t + deriv ζ t * η t) t := by
      intro t _
      have h1 := ((hζ.differentiable one_ne_zero).differentiableAt (x := t)).hasDerivAt
      have h2 := ((hη.differentiable one_ne_zero).differentiableAt (x := t)).hasDerivAt
      convert h1.mul h2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable 0 T)]
    simp [hζ0, hηT]
  rw [hftc, mul_zero]

/-- A modal element $\varphi(x)\zeta(t)$ with $\zeta(T) = 0$ satisfies the homogeneous terminal
condition $w(\cdot, T) = 0$ on $Q = \Omega \times (0, T)$. -/
theorem hasZeroTermTrace_ofSpatialTemporal (hT : 0 < T)
    (φ : H10Spatial Omega) (ζ : ℝ → ℝ) (hζ : ContDiff ℝ 1 ζ) (hζT : ζ T = 0) :
    HasZeroTermTrace (ofSpatialTemporal (T := T) φ ζ hζ) := by
  rw [hasZeroTermTrace_iff]
  intro ψ η hη hη0
  have hae : (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦
      cylVal (ofSpatialTemporal (T := T) φ ζ hζ) p * deriv η (cylTimePart p) *
        ψ (cylSpacePart p) +
      cylDt (ofSpatialTemporal (T := T) φ ζ hζ) p * η (cylTimePart p) *
        ψ (cylSpacePart p)) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun p ↦ (W1p.value (φ : W1p volume Omega 2) (cylSpacePart p) * ψ (cylSpacePart p)) *
        (ζ (cylTimePart p) * deriv η (cylTimePart p) +
          deriv ζ (cylTimePart p) * η (cylTimePart p)) := by
    filter_upwards [cylVal_ofSpatialTemporal_ae (T := T) φ ζ hζ,
      cylDt_ofSpatialTemporal_ae (T := T) φ ζ hζ] with p hv hd
    rw [hv, hd]
    ring
  rw [integral_congr_ae hae]
  have hg_cont : Continuous (fun t ↦ ζ t * deriv η t + deriv ζ t * η t) :=
    (hζ.continuous.mul (hη.continuous_deriv le_rfl)).add
      ((hζ.continuous_deriv le_rfl).mul hη.continuous)
  rw [integral_spaceTimeCylinder_mul
    (f := fun x ↦ W1p.value (φ : W1p volume Omega 2) x * ψ x)
    (g := fun t ↦ ζ t * deriv η t + deriv ζ t * η t)]
  have hftc : ∫ t in Ioo 0 T, (ζ t * deriv η t + deriv ζ t * η t) = 0 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
    have hderiv : ∀ t ∈ uIcc 0 T,
        HasDerivAt (fun s ↦ ζ s * η s) (ζ t * deriv η t + deriv ζ t * η t) t := by
      intro t _
      have h1 := ((hζ.differentiable one_ne_zero).differentiableAt (x := t)).hasDerivAt
      have h2 := ((hη.differentiable one_ne_zero).differentiableAt (x := t)).hasDerivAt
      convert h1.mul h2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable 0 T)]
    simp [hζT, hη0]
  rw [hftc, mul_zero]

theorem mem_h11InitZeroSubmodule_ofSpatialTemporal (hT : 0 < T)
    (φ : H10Spatial Omega) (ζ : ℝ → ℝ) (hζ : ContDiff ℝ 1 ζ) (hζ0 : ζ 0 = 0) :
    ofSpatialTemporal (T := T) φ ζ hζ ∈ h11InitZeroSubmodule Omega T := by
  rw [mem_h11InitZeroSubmodule_iff]
  exact ⟨hasZeroLateralTrace_ofSpatialTemporal φ ζ hζ,
    hasZeroInitTrace_ofSpatialTemporal hT φ ζ hζ hζ0⟩

theorem mem_h11TermZeroSubmodule_ofSpatialTemporal (hT : 0 < T)
    (φ : H10Spatial Omega) (ζ : ℝ → ℝ) (hζ : ContDiff ℝ 1 ζ) (hζT : ζ T = 0) :
    ofSpatialTemporal (T := T) φ ζ hζ ∈ h11TermZeroSubmodule Omega T := by
  rw [mem_h11TermZeroSubmodule_iff]
  exact ⟨hasZeroLateralTrace_ofSpatialTemporal φ ζ hζ,
    hasZeroTermTrace_ofSpatialTemporal hT φ ζ hζ hζT⟩

/-- $L^2(Q)$ inner product of two modal elements $\varphi_1(x)\zeta_1(t)$ and
$\varphi_2(x)\zeta_2(t)$. -/
theorem inner_cylVal_ofSpatialTemporal
    (φ₁ φ₂ : H10Spatial Omega) (ζ₁ ζ₂ : ℝ → ℝ)
    (hζ₁ : ContDiff ℝ 1 ζ₁) (hζ₂ : ContDiff ℝ 1 ζ₂) :
    ⟪cylVal (ofSpatialTemporal (T := T) φ₁ ζ₁ hζ₁),
      cylVal (ofSpatialTemporal (T := T) φ₂ ζ₂ hζ₂)⟫_ℝ =
      dirichletL2Inner φ₁ φ₂ * ∫ t in Ioo 0 T, ζ₁ t * ζ₂ t := by
  rw [L2.inner_def]
  have hae : (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦
      ⟪cylVal (ofSpatialTemporal (T := T) φ₁ ζ₁ hζ₁) p,
        cylVal (ofSpatialTemporal (T := T) φ₂ ζ₂ hζ₂) p⟫_ℝ) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun p ↦ (W1p.value (φ₁ : W1p volume Omega 2) (cylSpacePart p) *
        W1p.value (φ₂ : W1p volume Omega 2) (cylSpacePart p)) *
        (ζ₁ (cylTimePart p) * ζ₂ (cylTimePart p)) := by
    filter_upwards [cylVal_ofSpatialTemporal_ae (T := T) φ₁ ζ₁ hζ₁,
      cylVal_ofSpatialTemporal_ae (T := T) φ₂ ζ₂ hζ₂] with p h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial]
    ring
  rw [integral_congr_ae hae,
    integral_spaceTimeCylinder_mul
      (f := fun x ↦ W1p.value (φ₁ : W1p volume Omega 2) x * W1p.value (φ₂ : W1p volume Omega 2) x)
      (g := fun t ↦ ζ₁ t * ζ₂ t),
    dirichletL2Inner_def, L2.inner_def]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- $L^2(Q)^d$ spatial-gradient inner product of two modal elements $\varphi_1(x)\zeta_1(t)$ and
$\varphi_2(x)\zeta_2(t)$. -/
theorem inner_cylGradX_ofSpatialTemporal
    (φ₁ φ₂ : H10Spatial Omega) (ζ₁ ζ₂ : ℝ → ℝ)
    (hζ₁ : ContDiff ℝ 1 ζ₁) (hζ₂ : ContDiff ℝ 1 ζ₂) :
    ⟪cylGradX (ofSpatialTemporal (T := T) φ₁ ζ₁ hζ₁),
      cylGradX (ofSpatialTemporal (T := T) φ₂ ζ₂ hζ₂)⟫_ℝ =
      dirichletBilin φ₁ φ₂ * ∫ t in Ioo 0 T, ζ₁ t * ζ₂ t := by
  rw [L2.inner_def]
  have hae : (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦
      ⟪cylGradX (ofSpatialTemporal (T := T) φ₁ ζ₁ hζ₁) p,
        cylGradX (ofSpatialTemporal (T := T) φ₂ ζ₂ hζ₂) p⟫_ℝ) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun p ↦ ⟪W1p.gradient (φ₁ : W1p volume Omega 2) (cylSpacePart p),
        W1p.gradient (φ₂ : W1p volume Omega 2) (cylSpacePart p)⟫_ℝ *
        (ζ₁ (cylTimePart p) * ζ₂ (cylTimePart p)) := by
    filter_upwards [cylGradX_ofSpatialTemporal_ae (T := T) φ₁ ζ₁ hζ₁,
      cylGradX_ofSpatialTemporal_ae (T := T) φ₂ ζ₂ hζ₂] with p h1 h2
    rw [h1, h2, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [integral_congr_ae hae,
    integral_spaceTimeCylinder_mul
      (f := fun x ↦ ⟪W1p.gradient (φ₁ : W1p volume Omega 2) x,
        W1p.gradient (φ₂ : W1p volume Omega 2) x⟫_ℝ)
      (g := fun t ↦ ζ₁ t * ζ₂ t),
    dirichletBilin_def, L2.inner_def]

/-- $L^2(Q)$ time-derivative inner product of two modal elements $\varphi_1(x)\zeta_1(t)$ and
$\varphi_2(x)\zeta_2(t)$. -/
theorem inner_cylDt_ofSpatialTemporal
    (φ₁ φ₂ : H10Spatial Omega) (ζ₁ ζ₂ : ℝ → ℝ)
    (hζ₁ : ContDiff ℝ 1 ζ₁) (hζ₂ : ContDiff ℝ 1 ζ₂) :
    ⟪cylDt (ofSpatialTemporal (T := T) φ₁ ζ₁ hζ₁),
      cylDt (ofSpatialTemporal (T := T) φ₂ ζ₂ hζ₂)⟫_ℝ =
      dirichletL2Inner φ₁ φ₂ * ∫ t in Ioo 0 T, deriv ζ₁ t * deriv ζ₂ t := by
  rw [L2.inner_def]
  have hae : (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦
      ⟪cylDt (ofSpatialTemporal (T := T) φ₁ ζ₁ hζ₁) p,
        cylDt (ofSpatialTemporal (T := T) φ₂ ζ₂ hζ₂) p⟫_ℝ) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun p ↦ (W1p.value (φ₁ : W1p volume Omega 2) (cylSpacePart p) *
        W1p.value (φ₂ : W1p volume Omega 2) (cylSpacePart p)) *
        (deriv ζ₁ (cylTimePart p) * deriv ζ₂ (cylTimePart p)) := by
    filter_upwards [cylDt_ofSpatialTemporal_ae (T := T) φ₁ ζ₁ hζ₁,
      cylDt_ofSpatialTemporal_ae (T := T) φ₂ ζ₂ hζ₂] with p h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial]
    ring
  rw [integral_congr_ae hae,
    integral_spaceTimeCylinder_mul
      (f := fun x ↦ W1p.value (φ₁ : W1p volume Omega 2) x * W1p.value (φ₂ : W1p volume Omega 2) x)
      (g := fun t ↦ deriv ζ₁ t * deriv ζ₂ t),
    dirichletL2Inner_def, L2.inner_def]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Squared $H^1(Q)$ norm of a modal element $\varphi(x)\zeta(t)$. -/
theorem norm_sq_ofSpatialTemporal
    (φ : H10Spatial Omega) (ζ : ℝ → ℝ) (hζ : ContDiff ℝ 1 ζ) :
    ‖ofSpatialTemporal (T := T) φ ζ hζ‖ ^ 2 =
      dirichletL2NormSq φ *
        ((∫ t in Ioo 0 T, ζ t ^ 2) + (∫ t in Ioo 0 T, deriv ζ t ^ 2)) +
      dirichletEnergy φ * (∫ t in Ioo 0 T, ζ t ^ 2) := by
  rw [norm_sq_h1Cylinder_eq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_cylVal_ofSpatialTemporal, inner_cylGradX_ofSpatialTemporal,
    inner_cylDt_ofSpatialTemporal, dirichletL2Inner_self, dirichletBilin_self]
  have hsq : ∀ f : ℝ → ℝ, (fun t ↦ f t * f t) = fun t ↦ f t ^ 2 := fun f ↦ by ext t; ring
  rw [hsq ζ, hsq (deriv ζ)]
  ring

end ModalTracesAndFubini

/-! ### Spatial Fourier Coefficients and 1D Poincaré Inequalities on
$H^{1,1}_{0;0,}(Q)$ and $H^{1,1}_{0;,0}(Q)$ -/

section Poincare1D

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))} {T : ℝ}

/-- Spatial $L^2(\Omega)$ inner product $t \mapsto \int_\Omega f(x, t) \psi(x)\,dx$ for
$f \in L^2(Q)$ and $\psi \in L^2(\Omega)$. -/
def cylTimeCoeff (f : L2Cylinder Omega T) (ψ : L2Spatial Omega) (t : ℝ) : ℝ :=
  ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), f (cylCoord x t) * ψ x

theorem cylTimeCoeff_def (f : L2Cylinder Omega T) (ψ : L2Spatial Omega) (t : ℝ) :
    cylTimeCoeff f ψ t =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), f (cylCoord x t) * ψ x := by
  rfl

private lemma memLp_cylCoord_of_L2Cylinder (f : L2Cylinder Omega T) :
    MemLp (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ f (cylCoord q.1 q.2)) 2
      ((volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))).prod
        (volume.restrict (Ioo 0 T))) := by
  have hpre : (cylCoordMeasurableEquiv d) ⁻¹'
      (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
      (Omega : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Ioo 0 T := by
    ext ⟨x, t⟩
    simp [cylCoordMeasurableEquiv_apply]
  have hmp := (measurePreserving_cylCoordMeasurableEquiv d).restrict_preimage_emb
    (cylCoordMeasurableEquiv d).measurableEmbedding
    (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))
  rw [hpre, Measure.volume_eq_prod, ← Measure.prod_restrict] at hmp
  have hcomp := (Lp.memLp f).comp_measurePreserving hmp
  refine hcomp.ae_eq (Eventually.of_forall fun q ↦ ?_)
  simp [Function.comp_apply, cylCoordMeasurableEquiv_apply]

private lemma memLp_fst_of_L2Spatial (ψ : L2Spatial Omega) :
    MemLp (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ψ q.1) 2
      ((volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))).prod
        (volume.restrict (Ioo 0 T))) := by
  have hae : AEStronglyMeasurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ψ q.1)
      ((volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))).prod
        (volume.restrict (Ioo 0 T))) :=
    (Lp.aestronglyMeasurable ψ).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  rw [memLp_two_iff_integrable_sq_norm hae]
  have h1d : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioo 0 T)) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  simpa only [mul_one] using Integrable.mul_prod (Lp.memLp ψ).norm.integrable_sq h1d

private lemma integrable_prod_cylCoord_mul (f : L2Cylinder Omega T) (ψ : L2Spatial Omega) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ f (cylCoord q.1 q.2) * ψ q.1)
      ((volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))).prod
        (volume.restrict (Ioo 0 T))) :=
  (memLp_cylCoord_of_L2Cylinder f).integrable_mul (memLp_fst_of_L2Spatial ψ)

/-- For $f \in L^2(Q)$ and $\psi \in L^2(\Omega)$, the temporal coefficient $t \mapsto \int_\Omega
f(x, t)\psi(x)\,dx$ is integrable on $(0, T)$. -/
theorem integrableOn_cylTimeCoeff (f : L2Cylinder Omega T) (ψ : L2Spatial Omega) :
    IntegrableOn (cylTimeCoeff f ψ) (Ioo 0 T) volume :=
  (integrable_prod_cylCoord_mul f ψ).integral_prod_right

/-- Fubini pairing of $f \in L^2(Q)$ against $\psi(x) g(t)$ via `cylTimeCoeff f ψ`. -/
theorem integral_cyl_mul_time_spatial (f : L2Cylinder Omega T) (ψ : L2Spatial Omega)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ p in (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      f p * g (cylTimePart p) * ψ (cylSpacePart p) =
      ∫ t in Ioo 0 T, cylTimeCoeff f ψ t * g t := by
  rw [setIntegral_spaceTimeCylinder_eq_prod, parabolicCylinderMeasure_def]
  have heq : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      f (cylCoord q.1 q.2) * g (cylTimePart (cylCoord q.1 q.2)) *
        ψ (cylSpacePart (cylCoord q.1 q.2))) =
      fun q ↦ (f (cylCoord q.1 q.2) * ψ q.1) * g q.2 := by
    ext ⟨x, t⟩
    simp only [cylTimePart_cylCoord, cylSpacePart_cylCoord]
    ring
  rw [heq]
  have hint_prod : Integrable
      (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ (f (cylCoord q.1 q.2) * ψ q.1) * g q.2)
      ((volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))).prod
        (volume.restrict (Ioo 0 T))) := by
    let M : ℝ := sSup ((fun t ↦ ‖g t‖) '' Icc (min 0 T) (max 0 T))
    have hbdd : ∀ᵐ q ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))).prod
        (volume.restrict (Ioo 0 T)), ‖g q.2‖ ≤ M := by
      rw [Measure.prod_restrict]
      refine (ae_restrict_iff' (Omega.isOpen.measurableSet.prod measurableSet_Ioo)).2
        (Eventually.of_forall fun ⟨x, t⟩ hxt ↦ ?_)
      have ht : t ∈ Icc (min 0 T) (max 0 T) :=
        ⟨(min_le_left 0 T).trans hxt.2.1.le, hxt.2.2.le.trans (le_max_right 0 T)⟩
      exact le_csSup (isCompact_Icc.bddAbove_image hg.norm.continuousOn) (mem_image_of_mem _ ht)
    have hmeas : AEStronglyMeasurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ g q.2)
        ((volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))).prod
          (volume.restrict (Ioo 0 T))) :=
      hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    simpa only [mul_comm] using (integrable_prod_cylCoord_mul f ψ).bdd_mul hmeas hbdd
  rw [MeasureTheory.integral_prod_symm _ hint_prod]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only [cylTimeCoeff]
  rw [MeasureTheory.integral_mul_const]

/-- For $u \in H^1(Q)$ with homogeneous initial condition $u(\cdot, 0) = 0$, each spatial Fourier
projection $t \mapsto \int_\Omega u(x, t)\psi(x)\,dx$ has weak derivative $t \mapsto \int_\Omega
\partial_t u(x, t)\psi(x)\,dx$ on $(0, T)$. -/
theorem hasWeakLineDerivOn_cylTimeCoeff_of_hasZeroInitTrace
    {u : H1Cylinder Omega T} (hu : HasZeroInitTrace u) (ψ : L2Spatial Omega) :
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (cylTimeCoeff (cylVal u) ψ) (cylTimeCoeff (cylDt u) ψ) 1 := by
  rw [hasWeakLineDerivOn_iff (integrableOn_cylTimeCoeff (cylVal u) ψ).locallyIntegrableOn
    (integrableOn_cylTimeCoeff (cylDt u) ψ).locallyIntegrableOn]
  intro η hη hηc hηs
  have hηT : η T = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact (hηs hmem).2.ne rfl
  have h_outside : ∀ t ∉ Ioo 0 T, η t = 0 ∧ deriv η t = 0 := by
    intro t ht
    have hnt : t ∉ tsupport η := fun hm ↦ ht (hηs hm)
    have hev : η =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.1 hnt
    refine ⟨hev.eq_of_nhds, ?_⟩
    rw [hev.deriv_eq]
    exact congrFun (deriv_const' (0 : ℝ)) t
  have hline : ∀ t : ℝ, lineDeriv ℝ η t 1 = deriv η t := fun t ↦ by
    rw [lineDeriv]
    have hd : HasDerivAt η (deriv η t) (t + 0) := by
      simpa using ((hη.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt
    simpa [smul_eq_mul, add_comm] using (hd.comp_const_add t).deriv
  have h1 : ∫ t, lineDeriv ℝ η t 1 • cylTimeCoeff (cylVal u) ψ t =
      ∫ t in Ioo 0 T, cylTimeCoeff (cylVal u) ψ t * deriv η t := by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Ioo 0 T
    · simp [ht, hline, smul_eq_mul, mul_comm]
    · simp [ht, (h_outside t ht).2, hline]
  have h2 : ∫ t, η t • cylTimeCoeff (cylDt u) ψ t =
      ∫ t in Ioo 0 T, cylTimeCoeff (cylDt u) ψ t * η t := by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Ioo 0 T
    · simp [ht, smul_eq_mul, mul_comm]
    · simp [ht, (h_outside t ht).1]
  rw [h1, h2]
  obtain ⟨M₁, hM₁⟩ := hηc.deriv.exists_bound_of_continuous (hη.continuous_deriv (by simp))
  obtain ⟨M₂, hM₂⟩ := hηc.exists_bound_of_continuous hη.continuous
  have hi1 : Integrable (fun t ↦ cylTimeCoeff (cylVal u) ψ t * deriv η t)
      (volume.restrict (Ioo 0 T)) := by
    simpa only [mul_comm] using (integrableOn_cylTimeCoeff (cylVal u) ψ).bdd_mul
      (hη.continuous_deriv (by simp)).aestronglyMeasurable (Eventually.of_forall hM₁)
  have hi2 : Integrable (fun t ↦ cylTimeCoeff (cylDt u) ψ t * η t)
      (volume.restrict (Ioo 0 T)) := by
    simpa only [mul_comm] using (integrableOn_cylTimeCoeff (cylDt u) ψ).bdd_mul
      hη.continuous.aestronglyMeasurable (Eventually.of_forall hM₂)
  have hadd := integral_add hi1 hi2
  have hzero := (hasZeroInitTrace_iff u).1 hu ψ η (hη.of_le (by simp)) hηT
  rw [integral_add
    (integrableOn_cyl_mul_test (cylVal u) ψ (deriv η) (hη.continuous_deriv (by simp)))
    (integrableOn_cyl_mul_test (cylDt u) ψ η hη.continuous)] at hzero
  rw [← integral_cyl_mul_time_spatial (cylVal u) ψ (hη.continuous_deriv (by simp)),
    ← integral_cyl_mul_time_spatial (cylDt u) ψ hη.continuous, hzero] at hadd
  rw [integral_add hi1 hi2] at hadd
  exact eq_neg_of_add_eq_zero_left hadd

private lemma fubini_intervalIntegral_left {d_fn : ℝ → ℝ} {T : ℝ}
    (hd_int : Integrable d_fn (volume.restrict (Ioo 0 T))) :
    ∫ t in Ioo 0 T, (∫ s in (0 : ℝ)..t, d_fn s) = ∫ s in Ioo 0 T, d_fn s * (T - s) := by
  let μT := volume.restrict (Ioo 0 T)
  let S : Set (ℝ × ℝ) := {q | q.1 < q.2}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_fst measurable_snd
  have hint_sq : Integrable (fun q : ℝ × ℝ ↦ d_fn q.1) (μT.prod μT) := by
    have h1d : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μT :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    simpa only [mul_one] using hd_int.mul_prod h1d
  have hint_ind : Integrable (S.indicator fun q : ℝ × ℝ ↦ d_fn q.1) (μT.prod μT) :=
    hint_sq.indicator hS_meas
  have hlhs : ∫ t, (∫ s, S.indicator (fun q : ℝ × ℝ ↦ d_fn q.1) (s, t) ∂μT) ∂μT =
      ∫ t in Ioo 0 T, ∫ s in (0 : ℝ)..t, d_fn s := by
    refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun t ht ↦ ?_))
    dsimp only
    have hsub_eq : ∫ s, S.indicator (fun q : ℝ × ℝ ↦ d_fn q.1) (s, t) ∂μT =
        ∫ s in Ioo 0 t, d_fn s := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      by_cases hs : s ∈ Ioo 0 t
      · have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        simp [S, hs, hsT, hs.2]
      · by_cases hsT : s ∈ Ioo 0 T
        · have hst : ¬ s < t := fun hlt ↦ hs ⟨hsT.1, hlt⟩
          simp [S, hst, hs, hsT]
        · simp [hs, hsT]
    rw [hsub_eq, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le ht.1.le]
  have hrhs : ∫ s, (∫ t, S.indicator (fun q : ℝ × ℝ ↦ d_fn q.1) (s, t) ∂μT) ∂μT =
      ∫ s in Ioo 0 T, d_fn s * (T - s) := by
    refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun s hs ↦ ?_))
    dsimp only
    have hsub_eq : ∫ t, S.indicator (fun q : ℝ × ℝ ↦ d_fn q.1) (s, t) ∂μT =
        ∫ t in Ioo s T, d_fn s := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Ioo s T
      · have htT : t ∈ Ioo 0 T := ⟨hs.1.trans ht.1, ht.2⟩
        simp [S, ht, htT, ht.1]
      · by_cases htT : t ∈ Ioo 0 T
        · have hst : ¬ s < t := fun hlt ↦ ht ⟨hlt, htT.2⟩
          simp [S, hst, ht, htT]
        · simp [ht, htT]
    rw [hsub_eq, setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.2 hs.2.le), smul_eq_mul, mul_comm]
  rw [← hlhs, ← hrhs]
  exact (MeasureTheory.integral_integral_swap (f := fun s t ↦ S.indicator (fun q ↦ d_fn q.1) (s, t))
    hint_ind).symm

/-- Fundamental theorem of calculus on $(0, T)$ for spatial projections of $H^1(Q)$ functions with
homogeneous initial condition $u(\cdot, 0) = 0$:
$\int_\Omega u(x, t)\psi(x)\,dx = \int_0^t \int_\Omega \partial_t u(x, s)\psi(x)\,dx\,ds$
for almost every $t \in (0, T)$. -/
theorem cylTimeCoeff_cylVal_ae_eq_integral_of_hasZeroInitTrace (hT : 0 < T)
    {u : H1Cylinder Omega T} (hu : HasZeroInitTrace u) (ψ : L2Spatial Omega) :
    cylTimeCoeff (cylVal u) ψ =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ ∫ s in (0 : ℝ)..t, cylTimeCoeff (cylDt u) ψ s := by
  have hweak := hasWeakLineDerivOn_cylTimeCoeff_of_hasZeroInitTrace hu ψ
  obtain ⟨c, hc⟩ :=
    hweak.exists_ae_eq_add_intervalIntegral_left (integrableOn_cylTimeCoeff (cylDt u) ψ)
  let d_fn : ℝ → ℝ := cylTimeCoeff (cylDt u) ψ
  have hd_int : Integrable d_fn (volume.restrict (Ioo 0 T)) := integrableOn_cylTimeCoeff (cylDt u) ψ
  let η : ℝ → ℝ := fun t ↦ T - t
  have hη : ContDiff ℝ 1 η := contDiff_const.sub contDiff_id
  have hηT : η T = 0 := sub_self T
  have hderiv_η : ∀ t : ℝ, deriv η t = -1 := fun t ↦ by
    dsimp only [η]
    simp
  have htest := (hasZeroInitTrace_iff u).1 hu ψ η hη hηT
  rw [integral_add
    (integrableOn_cyl_mul_test (cylVal u) ψ (deriv η)
      (hη.continuous_deriv (le_rfl : (1 : WithTop ℕ∞) ≤ 1)))
    (integrableOn_cyl_mul_test (cylDt u) ψ η hη.continuous)] at htest
  have hpair1 := integral_cyl_mul_time_spatial (cylVal u) ψ
    (hη.continuous_deriv (le_rfl : (1 : WithTop ℕ∞) ≤ 1))
  have hpair2 := integral_cyl_mul_time_spatial (cylDt u) ψ hη.continuous
  have hi1 : Integrable (fun t ↦ cylTimeCoeff (cylVal u) ψ t * deriv η t)
      (volume.restrict (Ioo 0 T)) := by
    simpa only [mul_comm] using (integrableOn_cylTimeCoeff (cylVal u) ψ).bdd_mul
      (hη.continuous_deriv (le_rfl : (1 : WithTop ℕ∞) ≤ 1)).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by rw [hderiv_η])
  have hi2 : Integrable (fun t ↦ d_fn t * η t) (volume.restrict (Ioo 0 T)) := by
    have h1 := hd_int.bdd_mul (c := T) hη.continuous.aestronglyMeasurable ?_
    · simpa only [mul_comm] using h1
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (sub_pos.2 ht.2)]
      linarith [ht.1]
  have hsum_zero : ∫ t in Ioo 0 T, (cylTimeCoeff (cylVal u) ψ t * (-1) + d_fn t * (T - t)) = 0 := by
    have hadd := integral_add hi1 hi2
    rw [← hpair1, ← hpair2] at hadd
    have hcongr : ∫ t in Ioo 0 T,
        (cylTimeCoeff (cylVal u) ψ t * deriv η t + d_fn t * η t) =
        ∫ t in Ioo 0 T, (cylTimeCoeff (cylVal u) ψ t * (-1) + d_fn t * (T - t)) := by
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only [η]
      rw [hderiv_η]
    linarith [htest, hadd, hcongr]
  have hcongr2 : ∫ t in Ioo 0 T, (cylTimeCoeff (cylVal u) ψ t * (-1) + d_fn t * (T - t)) =
      ∫ t in Ioo 0 T, ((-c) - (∫ s in (0 : ℝ)..t, d_fn s) + d_fn t * (T - t)) := by
    refine integral_congr_ae ?_
    filter_upwards [hc] with t ht
    dsimp only [d_fn]
    rw [ht]
    ring
  have hint_prim : Integrable (fun t ↦ ∫ s in (0 : ℝ)..t, d_fn s) (volume.restrict (Ioo 0 T)) := by
    have hint_c : Integrable (fun _ : ℝ ↦ c) (volume.restrict (Ioo 0 T)) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hsub := (integrableOn_cylTimeCoeff (cylVal u) ψ).sub hint_c
    refine hsub.congr_fun_ae ?_
    filter_upwards [hc] with t ht
    dsimp only [Pi.sub_apply, d_fn]
    rw [ht]
    ring
  have hint_c : Integrable (fun _ : ℝ ↦ (-c)) (volume.restrict (Ioo 0 T)) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hadd2 := integral_add (hint_c.sub hint_prim) hi2
  simp only [Pi.sub_apply, η] at hadd2
  rw [hcongr2, hadd2, integral_sub hint_c hint_prim,
    setIntegral_const, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.2 hT.le), sub_zero, smul_eq_mul,
    fubini_intervalIntegral_left hd_int] at hsum_zero
  have hc0 : c = 0 := by nlinarith
  filter_upwards [hc] with t ht
  rw [ht, hc0, zero_add]

/-- For $f \in L^2(Q)$ and $\psi \in L^2(\Omega)$, the temporal coefficient $t \mapsto \int_\Omega
f(x, t)\psi(x)\,dx$ belongs to $L^2(0, T)$ with
$\int_0^T |\langle f(\cdot, t), \psi \rangle_{L^2(\Omega)}|^2\,dt \le \|\psi\|_{L^2(\Omega)}^2
\|f\|_{L^2(Q)}^2$. -/
theorem memLp_cylTimeCoeff_and_sq_le (f : L2Cylinder Omega T) (ψ : L2Spatial Omega) :
    MemLp (cylTimeCoeff f ψ) 2 (volume.restrict (Ioo 0 T)) ∧
      ∫ t in Ioo 0 T, (cylTimeCoeff f ψ t) ^ 2 ≤ ‖ψ‖ ^ 2 * ‖f‖ ^ 2 := by
  let μΩ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))
  let μT := volume.restrict (Ioo 0 T)
  have hf_mem := memLp_cylCoord_of_L2Cylinder (T := T) f
  have hf_sq_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖f (cylCoord q.1 q.2)‖ ^ 2)
      (μΩ.prod μT) := hf_mem.norm.integrable_sq
  have hslice_mem : ∀ᵐ t ∂μT, MemLp (fun x ↦ f (cylCoord x t)) 2 μΩ := by
    filter_upwards [(MemLp.aestronglyMeasurable hf_mem).prodMk_right, hf_sq_int.prod_left_ae]
      with t hmt hit
    rw [memLp_two_iff_integrable_sq_norm hmt]
    exact hit
  have hpointwise : ∀ᵐ t ∂μT,
      (cylTimeCoeff f ψ t) ^ 2 ≤ ‖ψ‖ ^ 2 * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        ‖f (cylCoord x t)‖ ^ 2 := by
    filter_upwards [hslice_mem] with t hft
    let ft : L2Spatial Omega := hft.toLp _
    have hcoeff : cylTimeCoeff f ψ t = ⟪ft, ψ⟫_ℝ := by
      rw [L2.inner_def, cylTimeCoeff]
      refine integral_congr_ae ?_
      filter_upwards [hft.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    have hcs : (cylTimeCoeff f ψ t) ^ 2 ≤ ‖ft‖ ^ 2 * ‖ψ‖ ^ 2 := by
      rw [hcoeff, ← sq_abs]
      calc |⟪ft, ψ⟫_ℝ| ^ 2 ≤ (‖ft‖ * ‖ψ‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ft ψ) 2
        _ = ‖ft‖ ^ 2 * ‖ψ‖ ^ 2 := by ring
    have hft_norm : ‖ft‖ ^ 2 =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), ‖f (cylCoord x t)‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [hft.coeFn_toLp] with x hx
      rw [hx]
    rw [hft_norm] at hcs
    linarith [hcs]
  have houter_int : Integrable
      (fun t ↦ ‖ψ‖ ^ 2 * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), ‖f (cylCoord x t)‖ ^ 2)
      μT :=
    (hf_sq_int.integral_prod_right).const_mul (‖ψ‖ ^ 2)
  have hmeas : AEStronglyMeasurable (cylTimeCoeff f ψ) μT :=
    (integrableOn_cylTimeCoeff f ψ).aestronglyMeasurable
  have hint_sq : Integrable (fun t ↦ (cylTimeCoeff f ψ t) ^ 2) μT := by
    refine houter_int.mono' (hmeas.pow 2) ?_
    filter_upwards [hpointwise] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact ht
  have hmem : MemLp (cylTimeCoeff f ψ) 2 μT := by
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    simpa only [Real.norm_eq_abs, sq_abs] using hint_sq
  refine ⟨hmem, ?_⟩
  refine (integral_mono_ae hint_sq houter_int hpointwise).trans_eq ?_
  rw [integral_const_mul, ← MeasureTheory.integral_prod_symm _ hf_sq_int]
  dsimp only [μΩ, μT]
  rw [← parabolicCylinderMeasure_def,
    ← setIntegral_spaceTimeCylinder_eq_prod (f := fun p ↦ ‖f p‖ ^ 2),
    Lp.integral_norm_sq_eq_norm_sq]

private lemma integral_Ioo_id (hT : 0 < T) : ∫ t in Ioo 0 T, t = T ^ 2 / 2 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
  have hderiv : ∀ t ∈ uIcc 0 T, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
    intro t _
    convert ((hasDerivAt_pow 2 t).div_const 2) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (continuous_id.intervalIntegrable 0 T)]
  ring

private lemma sq_integral_Ioo_le_of_memLp {d_fn : ℝ → ℝ}
    (hd : MemLp d_fn 2 (volume.restrict (Ioo 0 T))) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    (∫ s in (0 : ℝ)..t, d_fn s) ^ 2 ≤ t * ∫ s in Ioo 0 T, d_fn s ^ 2 := by
  let μT := volume.restrict (Ioo 0 T)
  let ind_fn : ℝ → ℝ := Set.indicator (Ioo 0 t) (fun _ ↦ (1 : ℝ))
  have hind_int : Integrable ind_fn μT :=
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)).indicator measurableSet_Ioo
  have hind_mem : MemLp ind_fn 2 μT := by
    rw [memLp_two_iff_integrable_sq_norm hind_int.1]
    have hsq : (fun s ↦ ‖ind_fn s‖ ^ 2) = ind_fn := by
      ext s
      by_cases hs : s ∈ Ioo 0 t <;> simp [ind_fn, hs]
    rw [hsq]
    exact hind_int
  let indL2 : Lp ℝ 2 μT := hind_mem.toLp ind_fn
  let dL2 : Lp ℝ 2 μT := hd.toLp d_fn
  have hint_eq : ∫ s in (0 : ℝ)..t, d_fn s = ⟪indL2, dL2⟫_ℝ := by
    have hsub_eq : ∫ s in Ioo 0 t, d_fn s = ∫ s in Ioo 0 T, ind_fn s * d_fn s := by
      rw [← integral_indicator measurableSet_Ioo]
      conv_rhs => rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      by_cases hs : s ∈ Ioo 0 t
      · have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        simp [ind_fn, hs, hsT]
      · by_cases hsT : s ∈ Ioo 0 T
        · simp [ind_fn, hs, hsT]
        · simp [ind_fn, hs, hsT]
    rw [intervalIntegral.integral_of_le ht.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      hsub_eq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hind_mem.coeFn_toLp, hd.coeFn_toLp] with s hs1 hs2
    rw [hs1, hs2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hind_norm : ‖indL2‖ ^ 2 = t := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have h1 : ∫ s in Ioo 0 T, ‖indL2 s‖ ^ 2 = ∫ s in Ioo 0 t, (1 : ℝ) := by
      have h2 : ∫ s in Ioo 0 T, ind_fn s = ∫ s in Ioo 0 t, (1 : ℝ) := by
        rw [← integral_indicator measurableSet_Ioo]
        conv_rhs => rw [← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        by_cases hs : s ∈ Ioo 0 t
        · have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
          simp [ind_fn, hs, hsT]
        · by_cases hsT : s ∈ Ioo 0 T
          · simp [ind_fn, hs, hsT]
          · simp [ind_fn, hs, hsT]
      rw [← h2]
      refine integral_congr_ae ?_
      filter_upwards [hind_mem.coeFn_toLp] with s hs1
      rw [hs1, Real.norm_eq_abs, sq_abs]
      by_cases hs : s ∈ Ioo 0 t <;> simp [ind_fn, hs]
    rw [h1, setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.2 ht.1.le), sub_zero, smul_eq_mul, mul_one]
  have hd_norm : ‖dL2‖ ^ 2 = ∫ s in Ioo 0 T, d_fn s ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [hd.coeFn_toLp] with s hs
    rw [hs, Real.norm_eq_abs, sq_abs]
  rw [hint_eq, ← sq_abs]
  calc |⟪indL2, dL2⟫_ℝ| ^ 2 ≤ (‖indL2‖ * ‖dL2‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm indL2 dL2) 2
    _ = ‖indL2‖ ^ 2 * ‖dL2‖ ^ 2 := by ring
    _ = t * ∫ s in Ioo 0 T, d_fn s ^ 2 := by rw [hind_norm, hd_norm]

/-- Mode-by-mode 1D Poincaré inequality on $(0, T)$ for $u \in H^1(Q)$ with $u(\cdot, 0) = 0$. -/
theorem integral_cylTimeCoeff_cylVal_sq_le_of_hasZeroInitTrace (hT : 0 < T)
    {u : H1Cylinder Omega T} (hu : HasZeroInitTrace u) (ψ : L2Spatial Omega) :
    ∫ t in Ioo 0 T, (cylTimeCoeff (cylVal u) ψ t) ^ 2 ≤
      (T ^ 2 / 2) * ∫ t in Ioo 0 T, (cylTimeCoeff (cylDt u) ψ t) ^ 2 := by
  let d_fn := cylTimeCoeff (cylDt u) ψ
  have hd_mem := (memLp_cylTimeCoeff_and_sq_le (cylDt u) ψ).1
  have hv_mem := (memLp_cylTimeCoeff_and_sq_le (cylVal u) ψ).1
  have hv_sq_int : Integrable (fun t ↦ (cylTimeCoeff (cylVal u) ψ t) ^ 2)
      (volume.restrict (Ioo 0 T)) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hv_mem.norm.integrable_sq
  let C : ℝ := ∫ s in Ioo 0 T, d_fn s ^ 2
  have hle_ae : (fun t ↦ (cylTimeCoeff (cylVal u) ψ t) ^ 2) ≤ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ t * C := by
    filter_upwards [cylTimeCoeff_cylVal_ae_eq_integral_of_hasZeroInitTrace hT hu ψ,
      (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ht)] with t hteq ht
    rw [hteq]
    exact sq_integral_Ioo_le_of_memLp hd_mem ht
  have hid_int : Integrable (fun t : ℝ ↦ t) (volume.restrict (Ioo 0 T)) :=
    continuous_id.integrableOn_Ioc.mono_set Ioo_subset_Ioc_self
  have hint_rhs : Integrable (fun t : ℝ ↦ t * C) (volume.restrict (Ioo 0 T)) :=
    hid_int.mul_const C
  calc ∫ t in Ioo 0 T, (cylTimeCoeff (cylVal u) ψ t) ^ 2
      ≤ ∫ t in Ioo 0 T, t * C := integral_mono_ae hv_sq_int hint_rhs hle_ae
    _ = (∫ t in Ioo 0 T, t) * C := integral_mul_const C _
    _ = (T ^ 2 / 2) * C := by rw [integral_Ioo_id hT]

/-- For $w \in H^1(Q)$ with homogeneous terminal condition $w(\cdot, T) = 0$, each spatial Fourier
projection $t \mapsto \int_\Omega w(x, t)\psi(x)\,dx$ has weak derivative $t \mapsto \int_\Omega
\partial_t w(x, t)\psi(x)\,dx$ on $(0, T)$. -/
theorem hasWeakLineDerivOn_cylTimeCoeff_of_hasZeroTermTrace
    {w : H1Cylinder Omega T} (hw : HasZeroTermTrace w) (ψ : L2Spatial Omega) :
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (cylTimeCoeff (cylVal w) ψ) (cylTimeCoeff (cylDt w) ψ) 1 := by
  rw [hasWeakLineDerivOn_iff (integrableOn_cylTimeCoeff (cylVal w) ψ).locallyIntegrableOn
    (integrableOn_cylTimeCoeff (cylDt w) ψ).locallyIntegrableOn]
  intro η hη hηc hηs
  have hη0 : η 0 = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact (hηs hmem).1.ne rfl
  have h_outside : ∀ t ∉ Ioo 0 T, η t = 0 ∧ deriv η t = 0 := by
    intro t ht
    have hnt : t ∉ tsupport η := fun hm ↦ ht (hηs hm)
    have hev : η =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.1 hnt
    refine ⟨hev.eq_of_nhds, ?_⟩
    rw [hev.deriv_eq]
    exact congrFun (deriv_const' (0 : ℝ)) t
  have hline : ∀ t : ℝ, lineDeriv ℝ η t 1 = deriv η t := fun t ↦ by
    rw [lineDeriv]
    have hd : HasDerivAt η (deriv η t) (t + 0) := by
      simpa using ((hη.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt
    simpa [smul_eq_mul, add_comm] using (hd.comp_const_add t).deriv
  have h1 : ∫ t, lineDeriv ℝ η t 1 • cylTimeCoeff (cylVal w) ψ t =
      ∫ t in Ioo 0 T, cylTimeCoeff (cylVal w) ψ t * deriv η t := by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Ioo 0 T
    · simp [ht, hline, smul_eq_mul, mul_comm]
    · simp [ht, (h_outside t ht).2, hline]
  have h2 : ∫ t, η t • cylTimeCoeff (cylDt w) ψ t =
      ∫ t in Ioo 0 T, cylTimeCoeff (cylDt w) ψ t * η t := by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Ioo 0 T
    · simp [ht, smul_eq_mul, mul_comm]
    · simp [ht, (h_outside t ht).1]
  rw [h1, h2]
  obtain ⟨M₁, hM₁⟩ := hηc.deriv.exists_bound_of_continuous (hη.continuous_deriv (by simp))
  obtain ⟨M₂, hM₂⟩ := hηc.exists_bound_of_continuous hη.continuous
  have hi1 : Integrable (fun t ↦ cylTimeCoeff (cylVal w) ψ t * deriv η t)
      (volume.restrict (Ioo 0 T)) := by
    simpa only [mul_comm] using (integrableOn_cylTimeCoeff (cylVal w) ψ).bdd_mul
      (hη.continuous_deriv (by simp)).aestronglyMeasurable (Eventually.of_forall hM₁)
  have hi2 : Integrable (fun t ↦ cylTimeCoeff (cylDt w) ψ t * η t)
      (volume.restrict (Ioo 0 T)) := by
    simpa only [mul_comm] using (integrableOn_cylTimeCoeff (cylDt w) ψ).bdd_mul
      hη.continuous.aestronglyMeasurable (Eventually.of_forall hM₂)
  have hadd := integral_add hi1 hi2
  have hzero := (hasZeroTermTrace_iff w).1 hw ψ η (hη.of_le (by simp)) hη0
  rw [integral_add
    (integrableOn_cyl_mul_test (cylVal w) ψ (deriv η) (hη.continuous_deriv (by simp)))
    (integrableOn_cyl_mul_test (cylDt w) ψ η hη.continuous)] at hzero
  rw [← integral_cyl_mul_time_spatial (cylVal w) ψ (hη.continuous_deriv (by simp)),
    ← integral_cyl_mul_time_spatial (cylDt w) ψ hη.continuous, hzero] at hadd
  rw [integral_add hi1 hi2] at hadd
  exact eq_neg_of_add_eq_zero_left hadd

/-- Fundamental theorem of calculus on $(0, T)$ for spatial projections of $H^1(Q)$ functions with
homogeneous terminal condition $w(\cdot, T) = 0$:
$\int_\Omega w(x, t)\psi(x)\,dx = -\int_t^T \int_\Omega \partial_t w(x, s)\psi(x)\,dx\,ds$
for almost every $t \in (0, T)$. -/
theorem cylTimeCoeff_cylVal_ae_eq_neg_integral_of_hasZeroTermTrace (hT : 0 < T)
    {w : H1Cylinder Omega T} (hw : HasZeroTermTrace w) (ψ : L2Spatial Omega) :
    cylTimeCoeff (cylVal w) ψ =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ -∫ s in t..T, cylTimeCoeff (cylDt w) ψ s := by
  have hweak := hasWeakLineDerivOn_cylTimeCoeff_of_hasZeroTermTrace hw ψ
  obtain ⟨c, hc⟩ :=
    hweak.exists_ae_eq_add_intervalIntegral_left (integrableOn_cylTimeCoeff (cylDt w) ψ)
  let d_fn : ℝ → ℝ := cylTimeCoeff (cylDt w) ψ
  have hd_int : Integrable d_fn (volume.restrict (Ioo 0 T)) := integrableOn_cylTimeCoeff (cylDt w) ψ
  have hint_d : IntervalIntegrable d_fn volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hd_int
  let η : ℝ → ℝ := fun t ↦ t
  have hη : ContDiff ℝ 1 η := contDiff_id
  have hη0 : η 0 = 0 := rfl
  have hderiv_η : ∀ t : ℝ, deriv η t = 1 := fun t ↦ by
    dsimp only [η]
    simp
  have htest := (hasZeroTermTrace_iff w).1 hw ψ η hη hη0
  rw [integral_add
    (integrableOn_cyl_mul_test (cylVal w) ψ (deriv η)
      (hη.continuous_deriv (le_rfl : (1 : WithTop ℕ∞) ≤ 1)))
    (integrableOn_cyl_mul_test (cylDt w) ψ η hη.continuous)] at htest
  have hpair1 := integral_cyl_mul_time_spatial (cylVal w) ψ
    (hη.continuous_deriv (le_rfl : (1 : WithTop ℕ∞) ≤ 1))
  have hpair2 := integral_cyl_mul_time_spatial (cylDt w) ψ hη.continuous
  have hi1 : Integrable (fun t ↦ cylTimeCoeff (cylVal w) ψ t * deriv η t)
      (volume.restrict (Ioo 0 T)) := by
    simpa only [mul_comm] using (integrableOn_cylTimeCoeff (cylVal w) ψ).bdd_mul
      (hη.continuous_deriv (le_rfl : (1 : WithTop ℕ∞) ≤ 1)).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by rw [hderiv_η])
  have hi2 : Integrable (fun t ↦ d_fn t * η t) (volume.restrict (Ioo 0 T)) := by
    have h1 := hd_int.bdd_mul (c := T) hη.continuous.aestronglyMeasurable ?_
    · simpa only [mul_comm] using h1
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos ht.1]
      exact ht.2.le
  have hsum_zero : ∫ t in Ioo 0 T, (cylTimeCoeff (cylVal w) ψ t * 1 + d_fn t * t) = 0 := by
    have hadd := integral_add hi1 hi2
    rw [← hpair1, ← hpair2] at hadd
    have hcongr : ∫ t in Ioo 0 T,
        (cylTimeCoeff (cylVal w) ψ t * deriv η t + d_fn t * η t) =
        ∫ t in Ioo 0 T, (cylTimeCoeff (cylVal w) ψ t * 1 + d_fn t * t) := by
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only [η]
      rw [hderiv_η]
    linarith [htest, hadd, hcongr]
  have hcongr2 : ∫ t in Ioo 0 T, (cylTimeCoeff (cylVal w) ψ t * 1 + d_fn t * t) =
      ∫ t in Ioo 0 T, (c + (∫ s in (0 : ℝ)..t, d_fn s) + d_fn t * t) := by
    refine integral_congr_ae ?_
    filter_upwards [hc] with t ht
    dsimp only [d_fn]
    rw [ht]
    ring
  have hint_prim : Integrable (fun t ↦ ∫ s in (0 : ℝ)..t, d_fn s) (volume.restrict (Ioo 0 T)) := by
    have hint_c : Integrable (fun _ : ℝ ↦ c) (volume.restrict (Ioo 0 T)) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hsub := (integrableOn_cylTimeCoeff (cylVal w) ψ).sub hint_c
    refine hsub.congr_fun_ae ?_
    filter_upwards [hc] with t ht
    dsimp only [Pi.sub_apply, d_fn]
    rw [ht]
    ring
  have hint_c : Integrable (fun _ : ℝ ↦ c) (volume.restrict (Ioo 0 T)) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hadd2 := integral_add (hint_c.add hint_prim) hi2
  simp only [Pi.add_apply, η] at hadd2
  rw [hcongr2, hadd2, integral_add hint_c hint_prim,
    setIntegral_const, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.2 hT.le), sub_zero, smul_eq_mul,
    fubini_intervalIntegral_left hd_int] at hsum_zero
  have htot : ∫ s in Ioo 0 T, d_fn s = ∫ s in (0 : ℝ)..T, d_fn s := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hT.le]
  have hc_eq : c = -∫ s in (0 : ℝ)..T, d_fn s := by
    have hlin : ∫ s in Ioo 0 T, (d_fn s * (T - s) + d_fn s * s) =
        T * ∫ s in Ioo 0 T, d_fn s := by
      have h1 : (fun s : ℝ ↦ d_fn s * (T - s) + d_fn s * s) = fun s ↦ T * d_fn s := by
        ext s; ring
      rw [h1, integral_const_mul]
    have hhi_sub : Integrable (fun s ↦ d_fn s * (T - s)) (volume.restrict (Ioo 0 T)) := by
      have hcont_sub : Continuous (fun s : ℝ ↦ T - s) := continuous_const.sub continuous_id
      have h1 := hd_int.bdd_mul (c := T) hcont_sub.aestronglyMeasurable ?_
      · simpa only [mul_comm] using h1
      · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_pos (sub_pos.2 hs.2)]
        linarith [hs.1]
    have hadd_fub := integral_add hhi_sub hi2
    simp only [η] at hadd_fub
    rw [hlin, htot] at hadd_fub
    nlinarith [hsum_zero, hadd_fub]
  filter_upwards [hc, (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ht)]
    with t hteq ht
  rw [hteq, hc_eq]
  have ht_mem : t ∈ uIcc 0 T := by
    rw [uIcc_of_le hT.le]
    exact ⟨ht.1.le, ht.2.le⟩
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hint_d.mono_set (uIcc_subset_uIcc left_mem_uIcc ht_mem))
    (hint_d.mono_set (uIcc_subset_uIcc ht_mem right_mem_uIcc))
  linarith [hadj]

/-- Mode-by-mode 1D Poincaré inequality on $(0, T)$ for $w \in H^1(Q)$ with $w(\cdot, T) = 0$. -/
theorem integral_cylTimeCoeff_cylVal_sq_le_of_hasZeroTermTrace (hT : 0 < T)
    {w : H1Cylinder Omega T} (hw : HasZeroTermTrace w) (ψ : L2Spatial Omega) :
    ∫ t in Ioo 0 T, (cylTimeCoeff (cylVal w) ψ t) ^ 2 ≤
      (T ^ 2 / 2) * ∫ t in Ioo 0 T, (cylTimeCoeff (cylDt w) ψ t) ^ 2 := by
  let d_fn := cylTimeCoeff (cylDt w) ψ
  have hd_mem := (memLp_cylTimeCoeff_and_sq_le (cylDt w) ψ).1
  have hv_mem := (memLp_cylTimeCoeff_and_sq_le (cylVal w) ψ).1
  have hv_sq_int : Integrable (fun t ↦ (cylTimeCoeff (cylVal w) ψ t) ^ 2)
      (volume.restrict (Ioo 0 T)) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hv_mem.norm.integrable_sq
  let C : ℝ := ∫ s in Ioo 0 T, d_fn s ^ 2
  have hle_ae : (fun t ↦ (cylTimeCoeff (cylVal w) ψ t) ^ 2) ≤ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ (T - t) * C := by
    filter_upwards [cylTimeCoeff_cylVal_ae_eq_neg_integral_of_hasZeroTermTrace hT hw ψ,
      (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ht)] with t hteq ht
    rw [hteq, neg_sq]
    let μT := volume.restrict (Ioo 0 T)
    let ind_fn : ℝ → ℝ := Set.indicator (Ioo t T) (fun _ ↦ (1 : ℝ))
    have hind_int : Integrable ind_fn μT :=
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)).indicator measurableSet_Ioo
    have hind_mem : MemLp ind_fn 2 μT := by
      rw [memLp_two_iff_integrable_sq_norm hind_int.1]
      have hsq : (fun s ↦ ‖ind_fn s‖ ^ 2) = ind_fn := by
        ext s; by_cases hs : s ∈ Ioo t T <;> simp [ind_fn, hs]
      rw [hsq]; exact hind_int
    let indL2 : Lp ℝ 2 μT := hind_mem.toLp ind_fn
    let dL2 : Lp ℝ 2 μT := hd_mem.toLp d_fn
    have hint_eq : ∫ s in t..T, d_fn s = ⟪indL2, dL2⟫_ℝ := by
      have hsub_eq : ∫ s in Ioo t T, d_fn s = ∫ s in Ioo 0 T, ind_fn s * d_fn s := by
        rw [← integral_indicator measurableSet_Ioo]
        conv_rhs => rw [← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        by_cases hs : s ∈ Ioo t T
        · have hsT : s ∈ Ioo 0 T := ⟨ht.1.trans hs.1, hs.2⟩
          simp [ind_fn, hs, hsT]
        · by_cases hsT : s ∈ Ioo 0 T
          · simp [ind_fn, hs, hsT]
          · simp [ind_fn, hs, hsT]
      rw [intervalIntegral.integral_of_le ht.2.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        hsub_eq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hind_mem.coeFn_toLp, hd_mem.coeFn_toLp] with s hs1 hs2
      rw [hs1, hs2, RCLike.inner_apply, conj_trivial, mul_comm]
    have hind_norm : ‖indL2‖ ^ 2 = T - t := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      have h1 : ∫ s in Ioo 0 T, ‖indL2 s‖ ^ 2 = ∫ s in Ioo t T, (1 : ℝ) := by
        have h2 : ∫ s in Ioo 0 T, ind_fn s = ∫ s in Ioo t T, (1 : ℝ) := by
          rw [← integral_indicator measurableSet_Ioo]
          conv_rhs => rw [← integral_indicator measurableSet_Ioo]
          refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
          by_cases hs : s ∈ Ioo t T
          · have hsT : s ∈ Ioo 0 T := ⟨ht.1.trans hs.1, hs.2⟩
            simp [ind_fn, hs, hsT]
          · by_cases hsT : s ∈ Ioo 0 T
            · simp [ind_fn, hs, hsT]
            · simp [ind_fn, hs, hsT]
        rw [← h2]
        refine integral_congr_ae ?_
        filter_upwards [hind_mem.coeFn_toLp] with s hs1
        rw [hs1, Real.norm_eq_abs, sq_abs]
        by_cases hs : s ∈ Ioo t T <;> simp [ind_fn, hs]
      rw [h1, setIntegral_const, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.2 ht.2.le), smul_eq_mul, mul_one]
    have hd_norm : ‖dL2‖ ^ 2 = C := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [hd_mem.coeFn_toLp] with s hs
      rw [hs, Real.norm_eq_abs, sq_abs]
    rw [hint_eq, ← sq_abs]
    calc |⟪indL2, dL2⟫_ℝ| ^ 2 ≤ (‖indL2‖ * ‖dL2‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm indL2 dL2) 2
      _ = ‖indL2‖ ^ 2 * ‖dL2‖ ^ 2 := by ring
      _ = (T - t) * C := by rw [hind_norm, hd_norm]
  have hsub_int : Integrable (fun t : ℝ ↦ T - t) (volume.restrict (Ioo 0 T)) :=
    (continuous_const.sub continuous_id).integrableOn_Ioc.mono_set Ioo_subset_Ioc_self
  have hint_rhs : Integrable (fun t : ℝ ↦ (T - t) * C) (volume.restrict (Ioo 0 T)) :=
    hsub_int.mul_const C
  have hid_int : Integrable (fun t : ℝ ↦ t) (volume.restrict (Ioo 0 T)) :=
    continuous_id.integrableOn_Ioc.mono_set Ioo_subset_Ioc_self
  have hint_sub : ∫ t in Ioo 0 T, (T - t) = T ^ 2 / 2 := by
    rw [integral_sub (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hid_int,
      setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.2 hT.le), sub_zero, smul_eq_mul, integral_Ioo_id hT]
    ring
  calc ∫ t in Ioo 0 T, (cylTimeCoeff (cylVal w) ψ t) ^ 2
      ≤ ∫ t in Ioo 0 T, (T - t) * C := integral_mono_ae hv_sq_int hint_rhs hle_ae
    _ = (∫ t in Ioo 0 T, (T - t)) * C := integral_mul_const C _
    _ = (T ^ 2 / 2) * C := by rw [hint_sub]

/-- Parseval decomposition and summability of $\|f\|_{L^2(Q)}^2$ along any countable orthonormal
Hilbert basis of $L^2(\Omega)$. -/
theorem summable_and_norm_sq_cyl_eq_tsum_cylTimeCoeff_sq {ι : Type*} [Countable ι]
    (basis : HilbertBasis ι ℝ (L2Spatial Omega)) (f : L2Cylinder Omega T) :
    Summable (fun k : ι ↦ ∫ t in Ioo 0 T, (cylTimeCoeff f (basis k) t) ^ 2) ∧
      ‖f‖ ^ 2 = ∑' k : ι, ∫ t in Ioo 0 T, (cylTimeCoeff f (basis k) t) ^ 2 := by
  let μΩ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))
  let μT := volume.restrict (Ioo 0 T)
  have hf_mem := memLp_cylCoord_of_L2Cylinder (T := T) f
  have hf_sq_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖f (cylCoord q.1 q.2)‖ ^ 2)
      (μΩ.prod μT) := hf_mem.norm.integrable_sq
  have hslice_mem : ∀ᵐ t ∂μT, MemLp (fun x ↦ f (cylCoord x t)) 2 μΩ := by
    filter_upwards [(MemLp.aestronglyMeasurable hf_mem).prodMk_right, hf_sq_int.prod_left_ae]
      with t hmt hit
    rw [memLp_two_iff_integrable_sq_norm hmt]
    exact hit
  have hparseval_ae : ∀ᵐ t ∂μT,
      (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), ‖f (cylCoord x t)‖ ^ 2) =
        ∑' k : ι, (cylTimeCoeff f (basis k) t) ^ 2 := by
    filter_upwards [hslice_mem] with t hft
    let ft : L2Spatial Omega := hft.toLp _
    have hcoeff : ∀ k : ι,
        ⟪ft, basis k⟫_ℝ * ⟪basis k, ft⟫_ℝ = (cylTimeCoeff f (basis k) t) ^ 2 := by
      intro k
      have hk : ⟪basis k, ft⟫_ℝ = cylTimeCoeff f (basis k) t := by
        rw [L2.inner_def, cylTimeCoeff]
        refine integral_congr_ae ?_
        filter_upwards [hft.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial]
      rw [← hk, real_inner_comm, sq]
    have hft_norm : ‖ft‖ ^ 2 =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), ‖f (cylCoord x t)‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [hft.coeFn_toLp] with x hx
      rw [hx]
    have htsum := basis.tsum_inner_mul_inner ft ft
    simp_rw [hcoeff] at htsum
    rw [real_inner_self_eq_norm_sq, hft_norm] at htsum
    exact htsum.symm
  have hnorm_f : ‖f‖ ^ 2 =
      ∫ t in Ioo 0 T, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), ‖f (cylCoord x t)‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, setIntegral_spaceTimeCylinder_eq_prod,
      parabolicCylinderMeasure_def]
    exact MeasureTheory.integral_prod_symm _ hf_sq_int
  rw [hnorm_f, integral_congr_ae hparseval_ae]
  have hmeas_k : ∀ k : ι, AEMeasurable (fun t ↦ ENNReal.ofReal ((cylTimeCoeff f (basis k) t) ^ 2))
      μT := fun k ↦
    ((integrableOn_cylTimeCoeff f (basis k)).aemeasurable.pow_const 2).ennreal_ofReal
  have hsum_int : ∀ k : ι, Integrable (fun t ↦ (cylTimeCoeff f (basis k) t) ^ 2) μT := by
    intro k
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_cylTimeCoeff_and_sq_le f (basis k)).1.norm.integrable_sq
  have hlhs_enn : ENNReal.ofReal (∫ t in Ioo 0 T, ∑' k : ι, (cylTimeCoeff f (basis k) t) ^ 2) =
      ∑' k : ι, ENNReal.ofReal (∫ t in Ioo 0 T, (cylTimeCoeff f (basis k) t) ^ 2) := by
    rw [← integral_congr_ae hparseval_ae,
      ofReal_integral_eq_lintegral_ofReal (hf_sq_int.integral_prod_right)
        (Eventually.of_forall fun t ↦ integral_nonneg fun x ↦ sq_nonneg _)]
    have hae_enn : (fun t ↦ ENNReal.ofReal (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        ‖f (cylCoord x t)‖ ^ 2)) =ᵐ[μT]
        fun t ↦ ∑' k : ι, ENNReal.ofReal ((cylTimeCoeff f (basis k) t) ^ 2) := by
      filter_upwards [hslice_mem, hparseval_ae] with t hft ht
      let ft : L2Spatial Omega := hft.toLp _
      have hcoeff : ∀ k : ι,
        ⟪ft, basis k⟫_ℝ * ⟪basis k, ft⟫_ℝ = (cylTimeCoeff f (basis k) t) ^ 2 := by
        intro k
        have hk : ⟪basis k, ft⟫_ℝ = cylTimeCoeff f (basis k) t := by
          rw [L2.inner_def, cylTimeCoeff]
          refine integral_congr_ae ?_
          filter_upwards [hft.coeFn_toLp] with x hx
          rw [hx, RCLike.inner_apply, conj_trivial]
        rw [← hk, real_inner_comm, sq]
      have hsumm : Summable (fun k : ι ↦ (cylTimeCoeff f (basis k) t) ^ 2) := by
        have hs := basis.summable_inner_mul_inner ft ft
        simpa only [hcoeff] using hs
      rw [ht, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ sq_nonneg _) hsumm]
    rw [lintegral_congr_ae hae_enn, MeasureTheory.lintegral_tsum hmeas_k]
    refine tsum_congr fun k ↦ ?_
    exact (ofReal_integral_eq_lintegral_ofReal (hsum_int k)
      (Eventually.of_forall fun t ↦ sq_nonneg _)).symm
  have hsumm_outer : Summable (fun k : ι ↦ ∫ t in Ioo 0 T, (cylTimeCoeff f (basis k) t) ^ 2) := by
    have hs := ENNReal.summable_toReal (by rw [← hlhs_enn]; exact ENNReal.ofReal_ne_top)
    simpa only [ENNReal.toReal_ofReal (integral_nonneg fun t ↦ sq_nonneg _)] using hs
  refine ⟨hsumm_outer, ?_⟩
  have htot_enn : ENNReal.ofReal (∫ t in Ioo 0 T, ∑' k : ι, (cylTimeCoeff f (basis k) t) ^ 2) =
      ENNReal.ofReal (∑' k : ι, ∫ t in Ioo 0 T, (cylTimeCoeff f (basis k) t) ^ 2) := by
    rw [hlhs_enn, ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ integral_nonneg fun t ↦ sq_nonneg _) hsumm_outer]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun t ↦ tsum_nonneg fun k ↦ sq_nonneg _)
    (tsum_nonneg fun k ↦ integral_nonneg fun t ↦ sq_nonneg _)).1 htot_enn

private lemma norm_cylVal_sq_eq_zero_of_not_pos (hT : ¬ 0 < T) (f : L2Cylinder Omega T) :
    ‖f‖ ^ 2 = 0 := by
  have hf0 : f = 0 := by
    refine Lp.ext ((ae_restrict_iff' (spaceTimeCylinder Omega T).isOpen.measurableSet).2 ?_)
    refine Eventually.of_forall fun p hp ↦ ?_
    have htp := ((mem_spaceTimeCylinder_iff Omega T p).1 hp).2
    exact ((not_lt.1 hT).not_gt (htp.1.trans htp.2)).elim
  rw [hf0, norm_zero, sq, mul_zero]

/-- Sharp 1D Poincaré inequality on $H^{1,1}_{0;0,}(Q)$:
$\|u\|_{L^2(Q)}^2 \le \frac{T^2}{2} \|\partial_t u\|_{L^2(Q)}^2$ for every $T \in \mathbb{R}$. -/
theorem norm_cylVal_sq_le_of_hasZeroInitTrace
    {u : H1Cylinder Omega T} (hu : HasZeroInitTrace u) :
    ‖cylVal u‖ ^ 2 ≤ (T ^ 2 / 2) * ‖cylDt u‖ ^ 2 := by
  by_cases hT : 0 < T
  · have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
    have : SecondCountableTopology (L2Spatial Omega) := Lp.SecondCountableTopology
    obtain ⟨w, basis, _⟩ := exists_hilbertBasis ℝ (L2Spatial Omega)
    have : Countable w := HilbertBasis.countable_of_separableSpace basis
    obtain ⟨hs_val, hp_val⟩ := summable_and_norm_sq_cyl_eq_tsum_cylTimeCoeff_sq basis (cylVal u)
    obtain ⟨hs_dt, hp_dt⟩ := summable_and_norm_sq_cyl_eq_tsum_cylTimeCoeff_sq basis (cylDt u)
    rw [hp_val, hp_dt, ← tsum_mul_left]
    exact hs_val.tsum_le_tsum
      (fun k ↦ integral_cylTimeCoeff_cylVal_sq_le_of_hasZeroInitTrace hT hu (basis k))
      (hs_dt.mul_left (T ^ 2 / 2))
  · rw [norm_cylVal_sq_eq_zero_of_not_pos hT (cylVal u)]
    positivity

/-- Sharp 1D Poincaré inequality on $H^{1,1}_{0;,0}(Q)$:
$\|w\|_{L^2(Q)}^2 \le \frac{T^2}{2} \|\partial_t w\|_{L^2(Q)}^2$ for every $T \in \mathbb{R}$. -/
theorem norm_cylVal_sq_le_of_hasZeroTermTrace
    {w : H1Cylinder Omega T} (hw : HasZeroTermTrace w) :
    ‖cylVal w‖ ^ 2 ≤ (T ^ 2 / 2) * ‖cylDt w‖ ^ 2 := by
  by_cases hT : 0 < T
  · have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
    have : SecondCountableTopology (L2Spatial Omega) := Lp.SecondCountableTopology
    obtain ⟨w₀, basis, _⟩ := exists_hilbertBasis ℝ (L2Spatial Omega)
    have : Countable w₀ := HilbertBasis.countable_of_separableSpace basis
    obtain ⟨hs_val, hp_val⟩ := summable_and_norm_sq_cyl_eq_tsum_cylTimeCoeff_sq basis (cylVal w)
    obtain ⟨hs_dt, hp_dt⟩ := summable_and_norm_sq_cyl_eq_tsum_cylTimeCoeff_sq basis (cylDt w)
    rw [hp_val, hp_dt, ← tsum_mul_left]
    exact hs_val.tsum_le_tsum
      (fun k ↦ integral_cylTimeCoeff_cylVal_sq_le_of_hasZeroTermTrace hT hw (basis k))
      (hs_dt.mul_left (T ^ 2 / 2))
  · rw [norm_cylVal_sq_eq_zero_of_not_pos hT (cylVal w)]
    positivity

end Poincare1D

end Papers.arxiv_2512_23807

end
