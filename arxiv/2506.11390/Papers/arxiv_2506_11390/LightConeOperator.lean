module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fadil Santosa, Tong Shi, "Analysis and
   Simulation of Plasmons in Graphene with Time- and Space-dependent Drude Weight",
   arXiv:2506.11390 (v1), https://arxiv.org/abs/2506.11390v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11390.BesselKernel
public import PaperLib.Analysis.SpecialFunctions.BesselIntegral

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Backwards Light-Cone Operator and Semicircle Bessel Integrals

This module formalizes the backwards light-cone operator $\Phi$, causal domain locality,
semicircle and inverse-semicircle Bessel Fourier integrals, and spatial integration-by-parts
identities from Section 3.2 and Section 4.0 of Fadil Santosa and Tong Shi, *Analysis and
Simulation of Plasmons in Graphene with Time- and Space-dependent Drude Weight*,
`arXiv:2506.11390v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_11390.timePrimitive`, `Papers.arxiv_2506_11390.timePrimitiveReal`,
  `Papers.arxiv_2506_11390.spatialSecondDeriv`,
  `Papers.arxiv_2506_11390.spatialSecondDerivReal`
* `Papers.arxiv_2506_11390.lightConeOp`, `Papers.arxiv_2506_11390.lightConeOpReal`,
  `Papers.arxiv_2506_11390.nondimLightConeOp`,
  `Papers.arxiv_2506_11390.nondimLightConeOpReal`
* `Papers.arxiv_2506_11390.backwardsLightCone`,
  `Papers.arxiv_2506_11390.lightConeOp_congr_backwardsLightCone`,
  `Papers.arxiv_2506_11390.lightConeOpReal_congr_backwardsLightCone`
* `Papers.arxiv_2506_11390.integral_inv_sqrt_one_sub_sq_mul_cos`,
  `Papers.arxiv_2506_11390.integral_sqrt_one_sub_sq_mul_cos`,
  `Papers.arxiv_2506_11390.integral_inv_sqrt_mul_cexp_eq_pi_mul_besselJ_zero`,
  `Papers.arxiv_2506_11390.integral_sqrt_mul_cexp_eq_pi_mul_besselJRadial_one`,
  `Papers.arxiv_2506_11390.hasDerivAt_integral_inv_sqrt_mul_sub`,
  `Papers.arxiv_2506_11390.integral_div_sqrt_mul_deriv_eq_neg_integral_sqrt_mul_deriv2`

## Source correspondence

* `paper2.tex`, Section 3.2 (`\label{v defi}`,
  Figure `\label{nonlocal}`, lines 526–576): `timePrimitive`, `spatialSecondDeriv`, `lightConeOp`,
  `backwardsLightCone`, `lightConeOp_congr_backwardsLightCone`, semicircle Bessel Fourier
  integrals, and intermediate calculus identities.
* `paper2.tex`, Section 4.0 (`\label{Phi definondim}`,
  lines 638–645): `nondimLightConeOp`, `nondimLightConeOpReal`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real ContDiff FourierTransform Interval RealInnerProductSpace

namespace Papers.arxiv_2506_11390

/-! ### 3. Backwards Light-Cone Operator `Φ`, Semicircle Integrals & Fourier Inversion -/

/-- Complex temporal primitive $v(x, t) = \int_0^t j(x, \tau')\,d\tau'$. -/
def timePrimitive (j : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  ∫ τ' in (0 : ℝ)..t, j x τ'

/-- Definitional unfolding of `timePrimitive`. -/
lemma timePrimitive_def (j : ℝ → ℝ → ℂ) (x t : ℝ) :
    timePrimitive j x t = ∫ τ' in (0 : ℝ)..t, j x τ' := rfl

/-- Vanishing of `timePrimitive` at `t = 0`. -/
@[simp, grind =]
theorem timePrimitive_zero_time (j : ℝ → ℝ → ℂ) (x : ℝ) :
    timePrimitive j x 0 = 0 := by
  simp [timePrimitive_def]

/-- Vanishing of `timePrimitive` on the zero current density. -/
@[simp, grind =]
theorem timePrimitive_zero (x t : ℝ) : timePrimitive 0 x t = 0 := by
  simp [timePrimitive_def]

/-- Real temporal primitive $v(x, t) = \int_0^t j(x, \tau')\,d\tau'$. -/
def timePrimitiveReal (j : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ τ' in (0 : ℝ)..t, j x τ'

/-- Definitional unfolding of `timePrimitiveReal`. -/
lemma timePrimitiveReal_def (j : ℝ → ℝ → ℝ) (x t : ℝ) :
    timePrimitiveReal j x t = ∫ τ' in (0 : ℝ)..t, j x τ' := rfl

/-- Vanishing of `timePrimitiveReal` at `t = 0`. -/
@[simp, grind =]
theorem timePrimitiveReal_zero_time (j : ℝ → ℝ → ℝ) (x : ℝ) :
    timePrimitiveReal j x 0 = 0 := by
  simp [timePrimitiveReal_def]

/-- Vanishing of `timePrimitiveReal` on the zero current density. -/
@[simp, grind =]
theorem timePrimitiveReal_zero (x t : ℝ) : timePrimitiveReal 0 x t = 0 := by
  simp [timePrimitiveReal_def]

/-- Coercion bridge between `timePrimitiveReal` and `timePrimitive`. -/
@[simp, grind =]
theorem ofReal_timePrimitiveReal (j : ℝ → ℝ → ℝ) (x t : ℝ) :
    (timePrimitiveReal j x t : ℂ) = timePrimitive (fun y τ ↦ (j y τ : ℂ)) x t := by
  rw [timePrimitiveReal_def, timePrimitive_def, intervalIntegral.integral_ofReal]

/-- Complex second spatial partial derivative $g_{xx}(x, t)$. -/
def spatialSecondDeriv (g : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun y ↦ deriv (fun z ↦ g z t) y) x

/-- Definitional unfolding of `spatialSecondDeriv`. -/
lemma spatialSecondDeriv_def (g : ℝ → ℝ → ℂ) (x t : ℝ) :
    spatialSecondDeriv g x t = deriv (fun y ↦ deriv (fun z ↦ g z t) y) x := rfl

/-- Vanishing of `spatialSecondDeriv` on the zero field. -/
@[simp, grind =]
theorem spatialSecondDeriv_zero (x t : ℝ) : spatialSecondDeriv 0 x t = 0 := by
  simp [spatialSecondDeriv_def]

/-- Real second spatial partial derivative $g_{xx}(x, t)$. -/
def spatialSecondDerivReal (g : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y ↦ deriv (fun z ↦ g z t) y) x

/-- Definitional unfolding of `spatialSecondDerivReal`. -/
lemma spatialSecondDerivReal_def (g : ℝ → ℝ → ℝ) (x t : ℝ) :
    spatialSecondDerivReal g x t = deriv (fun y ↦ deriv (fun z ↦ g z t) y) x := rfl

/-- Vanishing of `spatialSecondDerivReal` on the zero field. -/
@[simp, grind =]
theorem spatialSecondDerivReal_zero (x t : ℝ) : spatialSecondDerivReal 0 x t = 0 := by
  simp [spatialSecondDerivReal_def]

private lemma deriv_ofReal_comp_apply (h : ℝ → ℝ) (y : ℝ) :
    deriv (fun z : ℝ ↦ (h z : ℂ)) y = ((deriv h y : ℝ) : ℂ) := by
  by_cases hh : DifferentiableAt ℝ h y
  · exact hh.hasDerivAt.ofReal_comp.deriv
  · have hh' : ¬DifferentiableAt ℝ (fun z : ℝ ↦ (h z : ℂ)) y := fun hc ↦ hh <| by
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hc.hasDerivAt
      simpa [Function.comp_def] using hre.differentiableAt
    rw [deriv_zero_of_not_differentiableAt hh, deriv_zero_of_not_differentiableAt hh',
      Complex.ofReal_zero]

/-- Coercion bridge `(spatialSecondDerivReal g x t : ℂ) = spatialSecondDeriv (ofReal ∘ g) x t`. -/
@[simp, grind =]
theorem ofReal_spatialSecondDerivReal (g : ℝ → ℝ → ℝ) (x t : ℝ) :
    (spatialSecondDerivReal g x t : ℂ) =
      spatialSecondDeriv (fun y τ ↦ (g y τ : ℂ)) x t := by
  rw [spatialSecondDerivReal_def, spatialSecondDeriv_def]
  have h1 : (fun y : ℝ ↦ deriv (fun z : ℝ ↦ (g z t : ℂ)) y) =
      fun y : ℝ ↦ ((deriv (fun z : ℝ ↦ g z t) y : ℝ) : ℂ) :=
    funext fun y ↦ deriv_ofReal_comp_apply (fun z ↦ g z t) y
  rw [h1, deriv_ofReal_comp_apply]

/-- Dimensional complex backwards light-cone operator
$\Phi[g](x, t) = \int_0^t \frac{1}{t'^2} \int_{-c t'}^{c t'}
\sqrt{c^2 t'^2 - x'^2}\, g_{xx}(x - x', t - t')\,dx'\,dt'$. -/
def lightConeOp (c : ℝ) (g : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  ∫ t' in (0 : ℝ)..t, (1 / (t' : ℂ) ^ 2) *
    ∫ x' in (-c * t')..(c * t'),
      (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) * spatialSecondDeriv g (x - x') (t - t')

/-- Definitional unfolding of `lightConeOp`. -/
lemma lightConeOp_def (c : ℝ) (g : ℝ → ℝ → ℂ) (x t : ℝ) :
    lightConeOp c g x t =
      ∫ t' in (0 : ℝ)..t, (1 / (t' : ℂ) ^ 2) *
        ∫ x' in (-c * t')..(c * t'),
          (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) *
            spatialSecondDeriv g (x - x') (t - t') := rfl

/-- Vanishing of `lightConeOp` at `t = 0`. -/
@[simp, grind =]
theorem lightConeOp_zero_time (c : ℝ) (g : ℝ → ℝ → ℂ) (x : ℝ) :
    lightConeOp c g x 0 = 0 := by
  simp [lightConeOp_def]

/-- Vanishing of `lightConeOp` on the zero field. -/
@[simp, grind =]
theorem lightConeOp_zero (c x t : ℝ) : lightConeOp c 0 x t = 0 := by
  simp [lightConeOp_def]

/-- Dimensional real backwards light-cone operator $\Phi[g](x, t)$. -/
def lightConeOpReal (c : ℝ) (g : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ t' in (0 : ℝ)..t, (1 / t' ^ 2) *
    ∫ x' in (-c * t')..(c * t'),
      Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) * spatialSecondDerivReal g (x - x') (t - t')

/-- Definitional unfolding of `lightConeOpReal`. -/
lemma lightConeOpReal_def (c : ℝ) (g : ℝ → ℝ → ℝ) (x t : ℝ) :
    lightConeOpReal c g x t =
      ∫ t' in (0 : ℝ)..t, (1 / t' ^ 2) *
        ∫ x' in (-c * t')..(c * t'),
          Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) *
            spatialSecondDerivReal g (x - x') (t - t') := rfl

/-- Vanishing of `lightConeOpReal` at `t = 0`. -/
@[simp, grind =]
theorem lightConeOpReal_zero_time (c : ℝ) (g : ℝ → ℝ → ℝ) (x : ℝ) :
    lightConeOpReal c g x 0 = 0 := by
  simp [lightConeOpReal_def]

/-- Vanishing of `lightConeOpReal` on the zero field. -/
@[simp, grind =]
theorem lightConeOpReal_zero (c x t : ℝ) : lightConeOpReal c 0 x t = 0 := by
  simp [lightConeOpReal_def]

/-- Coercion bridge between `lightConeOpReal` and `lightConeOp`. -/
@[simp, grind =]
theorem ofReal_lightConeOpReal (c : ℝ) (g : ℝ → ℝ → ℝ) (x t : ℝ) :
    (lightConeOpReal c g x t : ℂ) = lightConeOp c (fun y τ ↦ (g y τ : ℂ)) x t := by
  rw [lightConeOpReal_def, lightConeOp_def, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun t' _ ↦ ?_
  rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
  congr 1
  · push_cast; rfl
  · refine intervalIntegral.integral_congr fun x' _ ↦ ?_
    rw [Complex.ofReal_mul, ofReal_spatialSecondDerivReal]

/-- Nondimensional complex backwards light-cone operator (`c = 1`). -/
def nondimLightConeOp (g : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ :=
  lightConeOp 1 g

/-- Definitional unfolding of `nondimLightConeOp`. -/
lemma nondimLightConeOp_def (g : ℝ → ℝ → ℂ) :
    nondimLightConeOp g = lightConeOp 1 g := rfl

/-- Pointwise evaluation of `nondimLightConeOp`. -/
@[simp, grind =]
theorem nondimLightConeOp_apply (g : ℝ → ℝ → ℂ) (x t : ℝ) :
    nondimLightConeOp g x t = lightConeOp 1 g x t := rfl

/-- Nondimensional real backwards light-cone operator (`c = 1`). -/
def nondimLightConeOpReal (g : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  lightConeOpReal 1 g

/-- Definitional unfolding of `nondimLightConeOpReal`. -/
lemma nondimLightConeOpReal_def (g : ℝ → ℝ → ℝ) :
    nondimLightConeOpReal g = lightConeOpReal 1 g := rfl

/-- Pointwise evaluation of `nondimLightConeOpReal`. -/
@[simp, grind =]
theorem nondimLightConeOpReal_apply (g : ℝ → ℝ → ℝ) (x t : ℝ) :
    nondimLightConeOpReal g x t = lightConeOpReal 1 g x t := rfl

/-- Backwards light-cone domain at `(x, t)` with wave speed `c`:
`{(y, s) ∈ ℝ × ℝ | 0 ≤ s ≤ t ∧ |y - x| ≤ c * (t - s)}`. -/
def backwardsLightCone (c x t : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ t ∧ |p.1 - x| ≤ c * (t - p.2)}

/-- Definitional unfolding of `backwardsLightCone`. -/
lemma backwardsLightCone_def (c x t : ℝ) :
    backwardsLightCone c x t = {p | 0 ≤ p.2 ∧ p.2 ≤ t ∧ |p.1 - x| ≤ c * (t - p.2)} := rfl

/-- Membership characterization for `backwardsLightCone`. -/
@[simp, grind =]
theorem mem_backwardsLightCone_iff (c x t : ℝ) (p : ℝ × ℝ) :
    p ∈ backwardsLightCone c x t ↔ 0 ≤ p.2 ∧ p.2 ≤ t ∧ |p.1 - x| ≤ c * (t - p.2) := Iff.rfl

/-- Apex membership `(x, t) ∈ backwardsLightCone c x t` when `0 ≤ t`. -/
theorem apex_mem_backwardsLightCone (c x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (x, t) ∈ backwardsLightCone c x t := by
  simp [ht]

/-- **Causal backwards-light-cone locality** for `lightConeOp`: if `0 < c`, `0 ≤ t`, and `g₁, g₂`
agree on `backwardsLightCone c x t`, then `lightConeOp c g₁ x t = lightConeOp c g₂ x t`. -/
theorem lightConeOp_congr_backwardsLightCone {c : ℝ} (hc : 0 < c) {g₁ g₂ : ℝ → ℝ → ℂ}
    {x t : ℝ} (ht : 0 ≤ t)
    (h_eq : ∀ y s, (y, s) ∈ backwardsLightCone c x t → g₁ y s = g₂ y s) :
    lightConeOp c g₁ x t = lightConeOp c g₂ x t := by
  rw [lightConeOp_def, lightConeOp_def]
  have ht_ae : ∀ᵐ t' ∂volume, t' ∈ Ι (0 : ℝ) t →
      (1 / (t' : ℂ) ^ 2) *
        (∫ x' in (-c * t')..(c * t'),
          (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) * spatialSecondDeriv g₁ (x - x') (t - t')) =
      (1 / (t' : ℂ) ^ 2) *
        (∫ x' in (-c * t')..(c * t'),
          (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) *
            spatialSecondDeriv g₂ (x - x') (t - t')) := by
    have hnot_end : ({t} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := mem_ae_iff.mpr (by simp)
    filter_upwards [hnot_end] with t' ht'_ne ht'_mem
    rw [uIoc_of_le ht] at ht'_mem
    have ht'_pos : 0 < t' := ht'_mem.1
    have ht'_lt : t' < t := lt_of_le_of_ne ht'_mem.2 ht'_ne
    congr 1
    have hct_le : -c * t' ≤ c * t' := by nlinarith
    have hx_ae : ∀ᵐ x' ∂volume, x' ∈ Ι (-c * t') (c * t') →
        (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) * spatialSecondDeriv g₁ (x - x') (t - t') =
        (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) * spatialSecondDeriv g₂ (x - x') (t - t') := by
      have hnot_r : ({c * t'} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := mem_ae_iff.mpr (by simp)
      filter_upwards [hnot_r] with x' hx'_ne hx'_mem
      rw [uIoc_of_le hct_le] at hx'_mem
      have hx'_gt : -c * t' < x' := hx'_mem.1
      have hx'_lt : x' < c * t' := lt_of_le_of_ne hx'_mem.2 hx'_ne
      congr 1
      let U_y : Set ℝ := Ioo (x - c * t') (x + c * t')
      have hmem_U : x - x' ∈ U_y := ⟨by linarith, by linarith⟩
      have hev_d1 : (fun y ↦ deriv (fun z ↦ g₁ z (t - t')) y) =ᶠ[𝓝 (x - x')]
          (fun y ↦ deriv (fun z ↦ g₂ z (t - t')) y) := by
        filter_upwards [isOpen_Ioo.mem_nhds hmem_U] with y hy
        have hev_y : (fun z ↦ g₁ z (t - t')) =ᶠ[𝓝 y] (fun z ↦ g₂ z (t - t')) := by
          filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
          apply h_eq z (t - t')
          refine ⟨by linarith, by linarith, abs_le.mpr ⟨?_, ?_⟩⟩
          · linarith [hz.1]
          · linarith [hz.2]
        exact hev_y.deriv_eq
      exact hev_d1.deriv_eq
    exact intervalIntegral.integral_congr_ae hx_ae
  exact intervalIntegral.integral_congr_ae ht_ae

/-- **Causal backwards-light-cone locality** for `lightConeOpReal`. -/
theorem lightConeOpReal_congr_backwardsLightCone {c : ℝ} (hc : 0 < c) {g₁ g₂ : ℝ → ℝ → ℝ}
    {x t : ℝ} (ht : 0 ≤ t)
    (h_eq : ∀ y s, (y, s) ∈ backwardsLightCone c x t → g₁ y s = g₂ y s) :
    lightConeOpReal c g₁ x t = lightConeOpReal c g₂ x t := by
  apply Complex.ofReal_injective
  rw [ofReal_lightConeOpReal, ofReal_lightConeOpReal]
  exact lightConeOp_congr_backwardsLightCone hc ht fun y s hys ↦
    congrArg Complex.ofReal (h_eq y s hys)

private lemma ae_not_mem_pair (a b : ℝ) :
    ({a, b} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
  rw [mem_ae_iff, compl_compl]
  exact ((Set.finite_singleton b).insert a).measure_zero volume

/-- Normalized inverse-semicircle cosine integral: for every `z : ℝ`,
`∫ s in (-1 : ℝ)..1, (Real.sqrt (1 - s ^ 2))⁻¹ * Real.cos (z * s) = Real.pi * Real.besselJ 0 z`. -/
theorem integral_inv_sqrt_one_sub_sq_mul_cos (z : ℝ) :
    ∫ s in (-1 : ℝ)..1, (Real.sqrt (1 - s ^ 2))⁻¹ * Real.cos (z * s) =
      Real.pi * Real.besselJ 0 z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hpos : 0 < -z := neg_pos.mpr hz
    have hp := Real.besselJ_eq_poisson_integral (ν := 0) (x := -z) (by norm_num) hpos
    rw [Real.rpow_zero, zero_add, Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le] at hp
    set I := ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ ((0 : ℝ) - 1 / 2) * Real.cos ((-z) * s)
    have hcongr : ∫ s in (-1 : ℝ)..1, (Real.sqrt (1 - s ^ 2))⁻¹ * Real.cos (z * s) = I := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_not_mem_pair (-1) 1] with s hs_end hs_mem
      rw [uIoc_of_le (by norm_num)] at hs_mem
      have hs1 : -1 < s := hs_mem.1
      have hs2 : s < 1 := lt_of_le_of_ne hs_mem.2 fun h ↦ hs_end (by simp [h])
      have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith
      rw [zero_sub, Real.rpow_neg h1s, ← Real.sqrt_eq_rpow,
        show (-z) * s = -(z * s) by ring, Real.cos_neg]
    rw [← besselJ_zero_neg z, hp, hcongr]
    change I = Real.pi * (1 / Real.pi * I)
    field_simp [Real.pi_ne_zero]
  · simp only [zero_mul, Real.cos_zero, mul_one, Real.besselJ_zero_zero]
    have hval := @TauCeti.integral_one_div_sqrt_one_sub_sq (-1) 1
    simpa [one_div, Real.arcsin_one, Real.arcsin_neg] using hval
  · have hp := Real.besselJ_eq_poisson_integral (ν := 0) (x := z) (by norm_num) hz
    rw [Real.rpow_zero, zero_add, Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le] at hp
    set I := ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ ((0 : ℝ) - 1 / 2) * Real.cos (z * s)
    have hcongr : ∫ s in (-1 : ℝ)..1, (Real.sqrt (1 - s ^ 2))⁻¹ * Real.cos (z * s) = I := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_not_mem_pair (-1) 1] with s hs_end hs_mem
      rw [uIoc_of_le (by norm_num)] at hs_mem
      have hs1 : -1 < s := hs_mem.1
      have hs2 : s < 1 := lt_of_le_of_ne hs_mem.2 fun h ↦ hs_end (by simp [h])
      have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith
      rw [zero_sub, Real.rpow_neg h1s, ← Real.sqrt_eq_rpow]
    rw [hp, hcongr]
    change I = Real.pi * (1 / Real.pi * I)
    field_simp [Real.pi_ne_zero]

/-- Normalized semicircle cosine integral: for every `z : ℝ`,
`∫ s in (-1)..1, Real.sqrt (1 - s ^ 2) * Real.cos (z * s) = Real.pi * Real.besselJRadial 1 z`. -/
theorem integral_sqrt_one_sub_sq_mul_cos (z : ℝ) :
    ∫ s in (-1 : ℝ)..1, Real.sqrt (1 - s ^ 2) * Real.cos (z * s) =
      Real.pi * Real.besselJRadial 1 z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hpos : 0 < -z := neg_pos.mpr hz
    have hp := Real.besselJ_eq_poisson_integral (ν := 1) (x := -z) (by norm_num) hpos
    have hgam : Real.Gamma ((1 : ℝ) + 1 / 2) = Real.sqrt Real.pi / 2 := by
      have h := Real.Gamma_nat_add_half_eq_factorial 1
      norm_num [Nat.factorial] at h
      linarith
    rw [Real.rpow_one, hgam, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hp
    have hrad := Real.besselJRadial_eq_rpow_neg_mul_besselJ 1 hpos
    rw [Real.rpow_neg_one, besselJRadial_neg] at hrad
    set I := ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ (1 / 2 : ℝ) * Real.cos ((-z) * s)
    have hcongr : ∫ s in (-1 : ℝ)..1, Real.sqrt (1 - s ^ 2) * Real.cos (z * s) = I := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [Real.sqrt_eq_rpow, show (-z) * s = -(z * s) by ring, Real.cos_neg]
    have hsq_pi : Real.sqrt Real.pi * (Real.sqrt Real.pi / 2) = Real.pi / 2 := by
      rw [← mul_div_assoc, Real.mul_self_sqrt Real.pi_pos.le]
    rw [hrad, hp, hcongr, hsq_pi]
    have hzne : z ≠ 0 := hz.ne
    change I = Real.pi * ((-z)⁻¹ * (-z / 2 / (Real.pi / 2) * I))
    field_simp [Real.pi_ne_zero, hzne]
  · simp only [zero_mul, Real.cos_zero, mul_one, Real.besselJRadial_zero, Real.rpow_neg_one,
      show (1 : ℝ) + 1 = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
      Nat.factorial_one, Nat.cast_one, inv_one, mul_one]
    let F_semi : ℝ → ℝ := fun s ↦ (s * Real.sqrt (1 - s ^ 2) + Real.arcsin s) / 2
    have hF_cont : ContinuousOn F_semi (Icc (-1) 1) := by fun_prop
    have hF_deriv : ∀ s ∈ Ioo (-1 : ℝ) 1, HasDerivAt F_semi (Real.sqrt (1 - s ^ 2)) s := by
      intro s hs
      have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have hd_sq : HasDerivAt (fun u ↦ 1 - u ^ 2) (-2 * s) s := by
        convert (hasDerivAt_pow 2 s).const_sub 1 using 1; ring
      have hd_prod := (hasDerivAt_id s).mul (hd_sq.sqrt h1s.ne')
      have hd_asin := Real.hasDerivAt_arcsin hs.1.ne' hs.2.ne
      refine ((hd_prod.add hd_asin).div_const 2).congr_deriv ?_
      have hsq_rt : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h1s.le
      dsimp only [id_eq]
      field_simp [Real.sqrt_ne_zero'.mpr h1s]
      linarith
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hF_cont
      hF_deriv ((by fun_prop : Continuous fun s : ℝ ↦ Real.sqrt (1 - s ^ 2)).intervalIntegrable
        (-1) 1)
    rw [hint]
    simp [F_semi, Real.arcsin_one, Real.arcsin_neg]
    ring
  · have hp := Real.besselJ_eq_poisson_integral (ν := 1) (x := z) (by norm_num) hz
    have hgam : Real.Gamma ((1 : ℝ) + 1 / 2) = Real.sqrt Real.pi / 2 := by
      have h := Real.Gamma_nat_add_half_eq_factorial 1
      norm_num [Nat.factorial] at h
      linarith
    rw [Real.rpow_one, hgam, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hp
    have hrad := Real.besselJRadial_eq_rpow_neg_mul_besselJ 1 hz
    rw [Real.rpow_neg_one] at hrad
    set I := ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ (1 / 2 : ℝ) * Real.cos (z * s)
    have hcongr : ∫ s in (-1 : ℝ)..1, Real.sqrt (1 - s ^ 2) * Real.cos (z * s) = I :=
      intervalIntegral.integral_congr fun s _ ↦ by rw [Real.sqrt_eq_rpow]
    have hsq_pi : Real.sqrt Real.pi * (Real.sqrt Real.pi / 2) = Real.pi / 2 := by
      rw [← mul_div_assoc, Real.mul_self_sqrt Real.pi_pos.le]
    rw [hcongr, hrad, hp, hsq_pi]
    change I = Real.pi * (z⁻¹ * (z / 2 / (Real.pi / 2) * I))
    field_simp [Real.pi_ne_zero, hz.ne']

/-- Area of the unit semicircle: `∫ s in (-1 : ℝ)..1, Real.sqrt (1 - s ^ 2) = Real.pi / 2`. -/
theorem integral_sqrt_one_sub_sq :
    ∫ s in (-1 : ℝ)..1, Real.sqrt (1 - s ^ 2) = Real.pi / 2 := by
  have h := integral_sqrt_one_sub_sq_mul_cos 0
  simp only [zero_mul, Real.cos_zero, mul_one, Real.besselJRadial_zero, Real.rpow_neg_one,
    show (1 : ℝ) + 1 = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
    Nat.factorial_one, Nat.cast_one, inv_one, mul_one] at h
  linarith

private lemma integral_odd_on_symm {f : ℝ → ℝ} {a : ℝ} (h_odd : ∀ x, f (-x) = -f x) :
    ∫ x in (-a)..a, f x = 0 := by
  have hsub := intervalIntegral.integral_comp_neg (a := -a) (b := a) f
  rw [neg_neg] at hsub
  have hcongr : ∫ x in (-a)..a, f (-x) = -(∫ x in (-a)..a, f x) := by
    simp_rw [h_odd, intervalIntegral.integral_neg]
  rw [hcongr] at hsub
  linarith

/-- **Inverse-semicircle Bessel Fourier integral** (Section 3.2, line 534): for `0 < c`, `0 < t'`,
and `ξ : ℝ`,
`∫ x' in (-c * t')..(c * t'), (√(c^2 t'^2 - x'^2))⁻¹ e^{-i ξ x'} dx' = π J_0(c ξ t')`. -/
theorem integral_inv_sqrt_mul_cexp_eq_pi_mul_besselJ_zero {c t' : ℝ} (hc : 0 < c) (ht' : 0 < t')
    (ξ : ℝ) :
    ∫ x' in (-c * t')..(c * t'),
      ((Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2))⁻¹ : ℂ) * Complex.exp (-Complex.I * ξ * x') =
      (Real.pi * Real.besselJ 0 (c * ξ * t') : ℂ) := by
  set R : ℝ := c * t'
  have hR : 0 < R := mul_pos hc ht'
  have hsub := intervalIntegral.integral_comp_mul_left (a := (-1 : ℝ)) (b := 1)
    (fun x' : ℝ ↦ ((Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2))⁻¹ : ℂ) *
      Complex.exp (-Complex.I * ξ * x')) hR.ne'
  rw [mul_neg_one, mul_one, Complex.real_smul, Complex.ofReal_inv] at hsub
  have hscale : ∫ x' in (-R)..R,
        ((Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2))⁻¹ : ℂ) * Complex.exp (-Complex.I * ξ * x') =
      ∫ s in (-1 : ℝ)..1, ((Real.sqrt (1 - s ^ 2))⁻¹ : ℂ) *
        Complex.exp (-Complex.I * ((c * ξ * t' : ℝ) : ℂ) * s) := by
    have hmul := congrArg ((R : ℂ) * ·) hsub
    rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hR.ne'),
      ← intervalIntegral.integral_const_mul] at hmul
    rw [← hmul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hsq : c ^ 2 * t' ^ 2 - (R * s) ^ 2 = R ^ 2 * (1 - s ^ 2) := by dsimp [R]; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
    have hexp : -Complex.I * (ξ : ℂ) * ((R * s : ℝ) : ℂ) =
        -Complex.I * ((c * ξ * t' : ℝ) : ℂ) * (s : ℂ) := by dsimp [R]; push_cast; ring
    rw [hexp]; push_cast
    have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    field_simp [hR_ne]
  have ha : -c * t' = -R := by dsimp [R]; ring
  rw [ha, hscale]
  set z : ℝ := c * ξ * t'
  have hw : IntervalIntegrable (fun s : ℝ ↦ (Real.sqrt (1 - s ^ 2))⁻¹) volume (-1) 1 := by
    simpa [one_div] using TauCeti.integrable_one_div_sqrt_one_sub_sq.intervalIntegrable
      (a := -1) (b := 1)
  have hcos_int : IntervalIntegrable
      (fun s : ℝ ↦ (Real.sqrt (1 - s ^ 2))⁻¹ * Real.cos (z * s)) volume (-1) 1 :=
    hw.mul_continuousOn (by fun_prop)
  have hsin_int : IntervalIntegrable
      (fun s : ℝ ↦ (Real.sqrt (1 - s ^ 2))⁻¹ * Real.sin (z * s)) volume (-1) 1 :=
    hw.mul_continuousOn (by fun_prop)
  have heuler : (fun s : ℝ ↦ ((Real.sqrt (1 - s ^ 2))⁻¹ : ℂ) *
        Complex.exp (-Complex.I * (z : ℂ) * s)) =
      fun s : ℝ ↦ (((Real.sqrt (1 - s ^ 2))⁻¹ * Real.cos (z * s) : ℝ) : ℂ) -
        Complex.I * (((Real.sqrt (1 - s ^ 2))⁻¹ * Real.sin (z * s) : ℝ) : ℂ) := by
    ext s
    have harg : -Complex.I * (z : ℂ) * (s : ℂ) = ((-(z * s) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hsin_zero : ∫ s in (-1 : ℝ)..1, (Real.sqrt (1 - s ^ 2))⁻¹ * Real.sin (z * s) = 0 :=
    integral_odd_on_symm fun s ↦ by
      rw [neg_sq, show z * -s = -(z * s) by ring, Real.sin_neg, mul_neg]
  have hcos_intC : IntervalIntegrable
      (fun s : ℝ ↦ (((Real.sqrt (1 - s ^ 2))⁻¹ * Real.cos (z * s) : ℝ) : ℂ)) volume (-1) 1 :=
    ⟨Complex.ofRealCLM.integrable_comp hcos_int.1,
     Complex.ofRealCLM.integrable_comp hcos_int.2⟩
  have hsin_intC : IntervalIntegrable
      (fun s : ℝ ↦ (((Real.sqrt (1 - s ^ 2))⁻¹ * Real.sin (z * s) : ℝ) : ℂ)) volume (-1) 1 :=
    ⟨Complex.ofRealCLM.integrable_comp hsin_int.1,
     Complex.ofRealCLM.integrable_comp hsin_int.2⟩
  rw [heuler, intervalIntegral.integral_sub hcos_intC (hsin_intC.const_mul Complex.I),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, hsin_zero, integral_inv_sqrt_one_sub_sq_mul_cos z]
  simp

/-- Positive-frequency conjugate form of `integral_inv_sqrt_mul_cexp_eq_pi_mul_besselJ_zero`. -/
theorem integral_inv_sqrt_mul_cexp_pos_eq_pi_mul_besselJ_zero {c t' : ℝ} (hc : 0 < c)
    (ht' : 0 < t') (ξ : ℝ) :
    ∫ x' in (-c * t')..(c * t'),
      ((Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2))⁻¹ : ℂ) * Complex.exp (Complex.I * ξ * x') =
      (Real.pi * Real.besselJ 0 (c * ξ * t') : ℂ) := by
  have h := integral_inv_sqrt_mul_cexp_eq_pi_mul_besselJ_zero hc ht' (-ξ)
  rw [show c * -ξ * t' = -(c * ξ * t') by ring, besselJ_zero_neg] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun x' _ ↦ ?_
  congr 2; push_cast; ring

/-- **Semicircle Bessel Fourier integral** (Section 3.2, line 564): for `0 < c`, `0 < t'`,
and `ξ : ℝ`, the weighted Fourier integral over `[-c t', c t']` evaluates to
`π c^2 t'^2 besselJRadial 1 (c ξ t')`. -/
theorem integral_sqrt_mul_cexp_eq_pi_mul_besselJRadial_one {c t' : ℝ} (hc : 0 < c) (ht' : 0 < t')
    (ξ : ℝ) :
    ∫ x' in (-c * t')..(c * t'),
      (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) * Complex.exp (-Complex.I * ξ * x') =
      (Real.pi * c ^ 2 * t' ^ 2 * Real.besselJRadial 1 (c * ξ * t') : ℂ) := by
  set R : ℝ := c * t'
  have hR : 0 < R := mul_pos hc ht'
  have hsub := intervalIntegral.integral_comp_mul_left (a := (-1 : ℝ)) (b := 1)
    (fun x' : ℝ ↦ (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) *
      Complex.exp (-Complex.I * ξ * x')) hR.ne'
  rw [mul_neg_one, mul_one, Complex.real_smul, Complex.ofReal_inv] at hsub
  have hscale : ∫ x' in (-R)..R,
        (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) * Complex.exp (-Complex.I * ξ * x') =
      ((R ^ 2 : ℝ) : ℂ) * ∫ s in (-1 : ℝ)..1, (Real.sqrt (1 - s ^ 2) : ℂ) *
        Complex.exp (-Complex.I * ((c * ξ * t' : ℝ) : ℂ) * s) := by
    have hmul := congrArg ((R : ℂ) * ·) hsub
    rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hR.ne'),
      ← intervalIntegral.integral_const_mul] at hmul
    rw [← hmul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hsq : c ^ 2 * t' ^ 2 - (R * s) ^ 2 = R ^ 2 * (1 - s ^ 2) := by dsimp [R]; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
    have hexp : -Complex.I * (ξ : ℂ) * ((R * s : ℝ) : ℂ) =
        -Complex.I * ((c * ξ * t' : ℝ) : ℂ) * (s : ℂ) := by dsimp [R]; push_cast; ring
    rw [hexp]; push_cast; ring
  have ha : -c * t' = -R := by dsimp [R]; ring
  rw [ha, hscale]
  set z : ℝ := c * ξ * t'
  have hcos_int : IntervalIntegrable
      (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2) * Real.cos (z * s)) volume (-1) 1 :=
    (by fun_prop : Continuous _).intervalIntegrable (-1) 1
  have hsin_int : IntervalIntegrable
      (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2) * Real.sin (z * s)) volume (-1) 1 :=
    (by fun_prop : Continuous _).intervalIntegrable (-1) 1
  have heuler : (fun s : ℝ ↦ (Real.sqrt (1 - s ^ 2) : ℂ) *
        Complex.exp (-Complex.I * (z : ℂ) * s)) =
      fun s : ℝ ↦ ((Real.sqrt (1 - s ^ 2) * Real.cos (z * s) : ℝ) : ℂ) -
        Complex.I * ((Real.sqrt (1 - s ^ 2) * Real.sin (z * s) : ℝ) : ℂ) := by
    ext s
    have harg : -Complex.I * (z : ℂ) * (s : ℂ) = ((-(z * s) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hsin_zero : ∫ s in (-1 : ℝ)..1, Real.sqrt (1 - s ^ 2) * Real.sin (z * s) = 0 :=
    integral_odd_on_symm fun s ↦ by
      rw [neg_sq, show z * -s = -(z * s) by ring, Real.sin_neg, mul_neg]
  have hcos_intC : IntervalIntegrable
      (fun s : ℝ ↦ ((Real.sqrt (1 - s ^ 2) * Real.cos (z * s) : ℝ) : ℂ)) volume (-1) 1 :=
    ⟨Complex.ofRealCLM.integrable_comp hcos_int.1,
     Complex.ofRealCLM.integrable_comp hcos_int.2⟩
  have hsin_intC : IntervalIntegrable
      (fun s : ℝ ↦ ((Real.sqrt (1 - s ^ 2) * Real.sin (z * s) : ℝ) : ℂ)) volume (-1) 1 :=
    ⟨Complex.ofRealCLM.integrable_comp hsin_int.1,
     Complex.ofRealCLM.integrable_comp hsin_int.2⟩
  rw [heuler, intervalIntegral.integral_sub hcos_intC (hsin_intC.const_mul Complex.I),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, hsin_zero, integral_sqrt_one_sub_sq_mul_cos z]
  dsimp [R]; push_cast; ring

/-- **Trigonometric substitution `x' = c s sin θ`** for inverse-semicircle integrals (`0 < c`,
`0 < s`). -/
theorem integral_inv_sqrt_eq_integral_sin {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    {h : ℝ → ℂ} (_hh : Continuous h) :
    ∫ x' in (-c * s)..(c * s), ((Real.sqrt (c ^ 2 * s ^ 2 - x' ^ 2))⁻¹ : ℂ) * h x' =
      ∫ θ in (-Real.pi / 2)..(Real.pi / 2), h (c * s * Real.sin θ) := by
  set R : ℝ := c * s
  have hR : 0 < R := mul_pos hc hs
  let φ : ℝ → ℝ := fun θ ↦ R * Real.sin θ
  let φ' : ℝ → ℝ := fun θ ↦ R * Real.cos θ
  have hφ_cont : ContinuousOn φ (uIcc (-Real.pi / 2) (Real.pi / 2)) := by fun_prop
  have hφ_deriv : ∀ θ ∈ Ioo (min (-Real.pi / 2) (Real.pi / 2))
      (max (-Real.pi / 2) (Real.pi / 2)), HasDerivAt φ (φ' θ) θ := fun θ _ ↦
    (Real.hasDerivAt_sin θ).const_mul R
  have hφ'_nonneg : ∀ θ ∈ Ioo (min (-Real.pi / 2) (Real.pi / 2))
      (max (-Real.pi / 2) (Real.pi / 2)), 0 ≤ φ' θ := by
    intro θ hθ
    have hlt : -Real.pi / 2 < Real.pi / 2 := by linarith [Real.pi_pos]
    rw [min_eq_left hlt.le, max_eq_right hlt.le] at hθ
    exact mul_nonneg hR.le (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩).le
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (g := fun x' : ℝ ↦ ((Real.sqrt (c ^ 2 * s ^ 2 - x' ^ 2))⁻¹ : ℂ) * h x')
    hφ_cont hφ_deriv hφ'_nonneg
  have hφ_a : φ (-Real.pi / 2) = -c * s := by
    dsimp [φ, R]; rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]; ring
  have hφ_b : φ (Real.pi / 2) = c * s := by
    dsimp [φ, R]; rw [Real.sin_pi_div_two]; ring
  rw [hφ_a, hφ_b] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_not_mem_pair (-Real.pi / 2) (Real.pi / 2)] with θ hθ_end hθ_mem
  have hlt : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  rw [uIoc_of_le hlt] at hθ_mem
  have hθ1 : -(Real.pi / 2) < θ := by linarith [hθ_mem.1]
  have hθ2 : θ < Real.pi / 2 := lt_of_le_of_ne hθ_mem.2 fun h ↦ hθ_end (by simp [h])
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨hθ1, hθ2⟩
  dsimp only [Function.comp_apply, φ, φ']
  have hsq : c ^ 2 * s ^ 2 - (R * Real.sin θ) ^ 2 = (R * Real.cos θ) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq θ
    dsimp [R]; linear_combination -(c ^ 2 * s ^ 2) * hsc
  rw [hsq, Real.sqrt_sq (mul_pos hR hcos_pos).le, Complex.real_smul, ← Complex.ofReal_inv]
  have hrc_ne : R * Real.cos θ ≠ 0 := (mul_pos hR hcos_pos).ne'
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hrc_ne, Complex.ofReal_one, one_mul]

/-- **Section 3.2 `t'`-differentiation via trigonometric substitution** (line 547): for `C¹`
`g : ℝ → ℂ`, `0 < c`, and `0 < t'`,
`d/ds (∫_{-c s}^{c s} (c^2 s^2 - x'^2)^{-1/2} g(x - x') dx')|_{s = t'} =
-∫_{-c t'}^{c t'} (x' / (t' √(c^2 t'^2 - x'^2))) g'(x - x') dx'`. -/
theorem hasDerivAt_integral_inv_sqrt_mul_sub {c t' : ℝ} (hc : 0 < c) (ht' : 0 < t')
    {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g) (x : ℝ) :
    HasDerivAt
      (fun s ↦ ∫ x' in (-c * s)..(c * s),
        ((Real.sqrt (c ^ 2 * s ^ 2 - x' ^ 2))⁻¹ : ℂ) * g (x - x'))
      (-∫ x' in (-c * t')..(c * t'),
        (x' / (t' * Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2)) : ℂ) * deriv g (x - x')) t' := by
  have hev : (fun s ↦ ∫ x' in (-c * s)..(c * s),
        ((Real.sqrt (c ^ 2 * s ^ 2 - x' ^ 2))⁻¹ : ℂ) * g (x - x')) =ᶠ[𝓝 t']
      fun s ↦ ∫ θ in (-Real.pi / 2)..(Real.pi / 2), g (x - c * s * Real.sin θ) := by
    filter_upwards [eventually_gt_nhds ht'] with s hs
    exact integral_inv_sqrt_eq_integral_sin hc hs (hg.continuous.comp (by fun_prop))
  let F : ℝ → ℝ → ℂ := fun s θ ↦ g (x - c * s * Real.sin θ)
  let F' : ℝ → ℝ → ℂ := fun s θ ↦ -((c * Real.sin θ : ℝ) : ℂ) * deriv g (x - c * s * Real.sin θ)
  let K : Set ℝ := Icc (x - c * (t' + 1)) (x + c * (t' + 1))
  have hK_comp : IsCompact K := isCompact_Icc
  have hdg_cont : Continuous (deriv g) := hg.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hdg_cont.continuousOn
  have hball : Metric.ball t' 1 ∈ 𝓝 t' := Metric.ball_mem_nhds t' zero_lt_one
  have hF'_cont : Continuous (F' t') := by
    dsimp [F']
    exact (Complex.continuous_ofReal.comp (continuous_const.mul Real.continuous_sin)).neg.mul
      (hdg_cont.comp (continuous_const.sub (continuous_const.mul Real.continuous_sin)))
  have hd_theta : HasDerivAt (fun s ↦ ∫ θ in (-Real.pi / 2)..(Real.pi / 2), F s θ)
      (∫ θ in (-Real.pi / 2)..(Real.pi / 2), F' t' θ) t' := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (bound := fun _ ↦ c * max M 0) hball
      (Eventually.of_forall fun s ↦ (hg.continuous.comp (by fun_prop)).aestronglyMeasurable)
      ((hg.continuous.comp (by fun_prop)).intervalIntegrable _ _)
      hF'_cont.aestronglyMeasurable
      (Eventually.of_forall fun θ _ s hs ↦ ?_)
      intervalIntegrable_const
      (Eventually.of_forall fun θ _ s _ ↦ ?_)).2
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      have hs_abs : |s| ≤ t' + 1 := abs_le.mpr ⟨by linarith [ht'], by linarith⟩
      have hmemK : x - c * s * Real.sin θ ∈ K := by
        have hcs : |c * s * Real.sin θ| ≤ c * (t' + 1) := by
          rw [abs_mul, abs_mul, abs_of_pos hc]
          calc c * |s| * |Real.sin θ| ≤ c * (t' + 1) * 1 := by
                gcongr
                exact Real.abs_sin_le_one θ
            _ = c * (t' + 1) := mul_one _
        rw [abs_le] at hcs
        exact ⟨by linarith, by linarith⟩
      dsimp only [F']
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hc]
      calc c * |Real.sin θ| * ‖deriv g (x - c * s * Real.sin θ)‖
          ≤ c * 1 * max M 0 := by
            gcongr
            · exact Real.abs_sin_le_one θ
            · exact (hM _ hmemK).trans (le_max_left M 0)
        _ = c * max M 0 := by ring
    · have hinner : HasDerivAt (fun u : ℝ ↦ x - c * u * Real.sin θ) (-(c * Real.sin θ)) s := by
        have hmul := ((hasDerivAt_id s).const_mul c).mul_const (Real.sin θ)
        refine (hmul.const_sub x).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
          |>.congr_deriv ?_
        · dsimp only [id]
        · ring
      have hcomp := (hg.differentiable one_ne_zero _).hasDerivAt.scomp s hinner
      dsimp only [F, F']
      refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
      · rfl
      · rw [Complex.real_smul]; push_cast; ring
  have hrhs_eq : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), F' t' θ =
      -∫ x' in (-c * t')..(c * t'),
        (x' / (t' * Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2)) : ℂ) * deriv g (x - x') := by
    have htrig := integral_inv_sqrt_eq_integral_sin hc ht'
      (h := fun x' : ℝ ↦ ((x' / t' : ℝ) : ℂ) * deriv g (x - x')) (by fun_prop)
    have hcongr_x : ∫ x' in (-c * t')..(c * t'),
          ((Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2))⁻¹ : ℂ) *
            (((x' / t' : ℝ) : ℂ) * deriv g (x - x')) =
        ∫ x' in (-c * t')..(c * t'),
          (x' / (t' * Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2)) : ℂ) * deriv g (x - x') :=
      intervalIntegral.integral_congr fun x' _ ↦ by push_cast; ring
    rw [hcongr_x] at htrig
    rw [htrig, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [F']
    have ht'_ne : t' ≠ 0 := ht'.ne'
    have hsin_eq : c * t' * Real.sin θ / t' = c * Real.sin θ := by field_simp [ht'_ne]
    rw [hsin_eq]; ring
  exact (hd_theta.congr_of_eventuallyEq hev).congr_deriv hrhs_eq

/-- **Spatial integration by parts on `[-c t', c t']`** (Section 3.2, line 564): for `C²`
`w : ℝ → ℂ`, `0 < c`, and `0 < t'`,
`∫_{-c t'}^{c t'} (x' / (t'^2 √(c^2 t'^2 - x'^2))) w'(x - x') dx' =
-(1 / t'^2) ∫_{-c t'}^{c t'} √(c^2 t'^2 - x'^2) w''(x - x') dx'`. -/
theorem integral_div_sqrt_mul_deriv_eq_neg_integral_sqrt_mul_deriv2 {c t' : ℝ}
    (hc : 0 < c) (ht' : 0 < t') {w : ℝ → ℂ} (hw : ContDiff ℝ 2 w) (x : ℝ) :
    ∫ x' in (-c * t')..(c * t'),
      (x' / (t' ^ 2 * Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2)) : ℂ) * deriv w (x - x') =
      -(1 / (t' : ℂ) ^ 2) * ∫ x' in (-c * t')..(c * t'),
        (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) * deriv (deriv w) (x - x') := by
  set R : ℝ := c * t'
  have hR : 0 < R := mul_pos hc ht'
  have hle : -R ≤ R := by linarith
  have hw1 : ContDiff ℝ 1 (deriv w) := by
    simpa using hw.iterate_deriv' 1 1
  have hdw_cont : Continuous (deriv w) := hw1.continuous
  have hddw_cont : Continuous (deriv (deriv w)) := hw1.continuous_deriv le_rfl
  let U_ibp : ℝ → ℂ := fun x' ↦ (Real.sqrt (R ^ 2 - x' ^ 2) : ℂ) * deriv w (x - x')
  let U_ibp' : ℝ → ℂ := fun x' ↦
    -((x' / Real.sqrt (R ^ 2 - x' ^ 2) : ℝ) : ℂ) * deriv w (x - x') -
      (Real.sqrt (R ^ 2 - x' ^ 2) : ℂ) * deriv (deriv w) (x - x')
  have hU_cont : ContinuousOn U_ibp (Icc (-R) R) := by fun_prop
  have hU_deriv : ∀ x' ∈ Ioo (-R) R, HasDerivAt U_ibp (U_ibp' x') x' := by
    intro x' hx'
    have hpos : 0 < R ^ 2 - x' ^ 2 := by nlinarith [hx'.1, hx'.2]
    have hd_sq : HasDerivAt (fun u : ℝ ↦ R ^ 2 - u ^ 2) (-2 * x') x' := by
      convert (hasDerivAt_pow 2 x').const_sub (R ^ 2) using 1; ring
    have hd_rt : HasDerivAt (fun u : ℝ ↦ (Real.sqrt (R ^ 2 - u ^ 2) : ℂ))
        (-((x' / Real.sqrt (R ^ 2 - x' ^ 2) : ℝ) : ℂ)) x' := by
      have hr : HasDerivAt (fun u : ℝ ↦ Real.sqrt (R ^ 2 - u ^ 2))
          (-(x' / Real.sqrt (R ^ 2 - x' ^ 2))) x' :=
        (hd_sq.sqrt hpos.ne').congr_deriv (by
          field_simp [Real.sqrt_ne_zero'.mpr hpos])
      simpa using hr.ofReal_comp
    have hd_w : HasDerivAt (fun u : ℝ ↦ deriv w (x - u)) (-deriv (deriv w) (x - x')) x' := by
      have hc1 := ((hw1.differentiable one_ne_zero _).hasDerivAt).scomp x'
        ((hasDerivAt_id x').const_sub x)
      refine (hc1.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
      · dsimp only [Function.comp_apply, id_eq]
      · simp
    refine (hd_rt.mul hd_w).congr_deriv ?_
    dsimp [U_ibp']; ring
  have h_inv_int : IntervalIntegrable
      (fun x' : ℝ ↦ ((x' / Real.sqrt (R ^ 2 - x' ^ 2) : ℝ) : ℂ) * deriv w (x - x'))
      volume (-R) R := by
    have h1 : Integrable (fun s : ℝ ↦ (Real.sqrt (1 - s ^ 2))⁻¹) := by
      simpa [one_div] using TauCeti.integrable_one_div_sqrt_one_sub_sq
    have h2 : IntervalIntegrable (fun x' : ℝ ↦ (Real.sqrt (R ^ 2 - x' ^ 2))⁻¹) volume (-R) R := by
      have hcomp : IntervalIntegrable
          (fun x' : ℝ ↦ R⁻¹ * (Real.sqrt (1 - (x' * R⁻¹) ^ 2))⁻¹) volume (-R) R :=
        ((h1.comp_mul_right' (inv_ne_zero hR.ne')).const_mul R⁻¹).intervalIntegrable
      refine hcomp.congr fun x' _ ↦ ?_
      have hsq : 1 - (x' * R⁻¹) ^ 2 = R⁻¹ ^ 2 * (R ^ 2 - x' ^ 2) := by
        field_simp [hR.ne']
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hR).le,
        mul_inv (R⁻¹), inv_inv, ← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul]
    have h2C : IntervalIntegrable (fun x' : ℝ ↦ (((Real.sqrt (R ^ 2 - x' ^ 2))⁻¹ : ℝ) : ℂ))
        volume (-R) R :=
      ⟨Complex.ofRealCLM.integrable_comp h2.1,
       Complex.ofRealCLM.integrable_comp h2.2⟩
    have hcont_fac : Continuous (fun x' : ℝ ↦ (x' : ℂ) * deriv w (x - x')) := by fun_prop
    exact (h2C.mul_continuousOn hcont_fac.continuousOn).congr fun x' _ ↦ by
      push_cast; ring
  have h_rt_int : IntervalIntegrable
      (fun x' : ℝ ↦ (Real.sqrt (R ^ 2 - x' ^ 2) : ℂ) * deriv (deriv w) (x - x'))
      volume (-R) R :=
    (by fun_prop : Continuous _).intervalIntegrable (-R) R
  have hU'_int : IntervalIntegrable U_ibp' volume (-R) R := by
    have heq : U_ibp' = fun x' ↦
        -(((x' / Real.sqrt (R ^ 2 - x' ^ 2) : ℝ) : ℂ) * deriv w (x - x')) -
          (Real.sqrt (R ^ 2 - x' ^ 2) : ℂ) * deriv (deriv w) (x - x') := by
      ext x'; dsimp [U_ibp']; ring
    rw [heq]; exact h_inv_int.neg.sub h_rt_int
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hU_cont hU_deriv hU'_int
  have hUR : U_ibp R = 0 := by simp [U_ibp]
  have hUmR : U_ibp (-R) = 0 := by simp [U_ibp]
  rw [hUR, hUmR, sub_self] at hftc
  have hsplit : ∫ x' in (-R)..R, U_ibp' x' =
      -(∫ x' in (-R)..R, ((x' / Real.sqrt (R ^ 2 - x' ^ 2) : ℝ) : ℂ) * deriv w (x - x')) -
        ∫ x' in (-R)..R, (Real.sqrt (R ^ 2 - x' ^ 2) : ℂ) * deriv (deriv w) (x - x') := by
    have heq : U_ibp' = fun x' ↦
        -(((x' / Real.sqrt (R ^ 2 - x' ^ 2) : ℝ) : ℂ) * deriv w (x - x')) -
          (Real.sqrt (R ^ 2 - x' ^ 2) : ℂ) * deriv (deriv w) (x - x') := by
      ext x'; dsimp [U_ibp']; ring
    change ∫ x' in (-R)..R, U_ibp' x' = _
    rw [heq]
    have hsplit1 := intervalIntegral.integral_sub h_inv_int.neg h_rt_int
    have hsplit2 := intervalIntegral.integral_neg (μ := volume)
      (f := fun x' : ℝ ↦ ((x' / Real.sqrt (R ^ 2 - x' ^ 2) : ℝ) : ℂ) * deriv w (x - x'))
      (a := -R) (b := R)
    dsimp only [Pi.neg_apply, Pi.sub_apply] at hsplit1 hsplit2
    rw [hsplit1, hsplit2]
  rw [hsplit] at hftc
  have heq_int : ∫ x' in (-R)..R,
        ((x' / Real.sqrt (R ^ 2 - x' ^ 2) : ℝ) : ℂ) * deriv w (x - x') =
      -∫ x' in (-R)..R, (Real.sqrt (R ^ 2 - x' ^ 2) : ℂ) * deriv (deriv w) (x - x') := by
    linear_combination -hftc
  have hR_sq : R ^ 2 = c ^ 2 * t' ^ 2 := by dsimp [R]; ring
  have hlhs : ∫ x' in (-c * t')..(c * t'),
        (x' / (t' ^ 2 * Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2)) : ℂ) * deriv w (x - x') =
      (1 / (t' : ℂ) ^ 2) * ∫ x' in (-R)..R,
        ((x' / Real.sqrt (R ^ 2 - x' ^ 2) : ℝ) : ℂ) * deriv w (x - x') := by
    rw [← intervalIntegral.integral_const_mul]
    have ha : -c * t' = -R := by dsimp [R]; ring
    have hb : c * t' = R := rfl
    rw [ha, hb]
    refine intervalIntegral.integral_congr fun x' _ ↦ ?_
    rw [hR_sq]; push_cast; ring
  have ha : -c * t' = -R := by dsimp [R]; ring
  have hcongr_R : (∫ x' in (-R)..R,
        (Real.sqrt (R ^ 2 - x' ^ 2) : ℂ) * deriv (deriv w) (x - x')) =
      ∫ x' in (-R)..R,
        (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) * deriv (deriv w) (x - x') :=
    intervalIntegral.integral_congr fun x' _ ↦ by
      rw [show R ^ 2 = c ^ 2 * t' ^ 2 from hR_sq]
  have hRHS_eq : ∫ x' in (-c * t')..(c * t'),
        (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) * deriv (deriv w) (x - x') =
      ∫ x' in (-R)..R,
        (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) * deriv (deriv w) (x - x') := by
    rw [ha]
  rw [hlhs, heq_int, hcongr_R, hRHS_eq]
  ring


end Papers.arxiv_2506_11390
