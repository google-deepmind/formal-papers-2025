module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. I. Hurtado, J. J. del Pozo, P. L.
   Garrido, "Scaling laws for stationary Navier-Stokes-Fourier flows and the unreasonable
   effectiveness of hydrodynamics at the molecular level", arXiv:2512.13205 (v1),
   https://arxiv.org/abs/2512.13205v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13205.Defs
public import Papers.arxiv_2512_13205.KineticScaling
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Spatial Scaling Laws for Stationary Uniaxial Navier-Stokes-Fourier Flows

This module formalizes the spatial scaling law for the kinetic field `ω(x)` and the inherited
spatial master-surface scaling laws for the stationary density and temperature fields `ρ(x)` and
`T(x)` in uniaxial compressible Navier-Stokes-Fourier (NSF) flows
(`NSF-scaling-submitted-arXiv.tex`, Eqs. (6) and (7)).

## Main declarations

- `Papers.arxiv_2512_13205.kineticField_pos_of_shift_ne_zero`: strict positivity of the kinetic
  field `ω(x) = (1 / 2) * (v(x) + J / σ) ^ 2` away from `v(x) + J / σ = 0`.
- `Papers.arxiv_2512_13205.velocity_shift_eq_sign_sqrt_two_kineticField` and
  `Papers.arxiv_2512_13205.hasDerivAt_velocity_of_kineticField_deriv`: signed square-root
  reconstruction `v(x) + J / σ = s * √(2 * ω(x))` (`s ∈ {1, -1}`) and the derivative relation
  `∂_x v = s * (2 * ω) ^ (-1 / 2) * ∂_x ω`.
- `Papers.arxiv_2512_13205.hasDerivAt_spatialPrimitive_comp_kineticField`: constant spatial slope
  `∂_x [ℋ_{P,ξ}(ω(x))] = s * σ` from Newton's integrated shear-stress balance.
- `Papers.arxiv_2512_13205.kineticField_spatial_scaling`: affine spatial law
  `ℋ_{P,ξ}(ω(x)) = s * σ * x + ζ` and master-surface representation
  `ω(x) = 𝒲_{P,ξ}(s * σ * x + ζ)` (Eq. (6)).
- `Papers.arxiv_2512_13205.density_temperature_spatial_scaling`: inherited spatial master-curve
  and master-surface scaling for `ρ(x)` and `T(x)` (Eq. (7)).
- `Papers.arxiv_2512_13205.spatialPrimitive_strictMonoOn_of_visc_pos`: strict monotonicity (and
  injectivity) of `ℋ_{P,ξ}` on convex subsets of `(0, ∞)` when isobaric viscosity is positive.
-/

namespace Papers.arxiv_2512_13205

noncomputable section

public section

/-! ### Kinetic Field Positivity, Sign Branch, and Derivative Chain Rule -/

/-- If the shifted velocity `v(x) + J / σ` is nonzero, then the kinetic field `ω(x)` is
strictly positive. -/
theorem kineticField_pos_of_shift_ne_zero {v : ℝ → ℝ} {J σ x : ℝ}
    (hv : v x + J / σ ≠ 0) :
    0 < kineticField v J σ x := by
  simp only [kineticField_apply]
  have hsq : 0 < (v x + J / σ) ^ 2 := sq_pos_of_ne_zero hv
  positivity

/-- Strict positivity of the kinetic field `ω(x)` implies `v(x) + J / σ ≠ 0`. -/
theorem shift_ne_zero_of_kineticField_pos {v : ℝ → ℝ} {J σ x : ℝ}
    (hω : 0 < kineticField v J σ x) :
    v x + J / σ ≠ 0 := by
  intro hv
  have hzero : kineticField v J σ x = 0 := by
    simp only [kineticField_apply, hv]
    ring
  linarith

/-- Square-root modulus identity `√(2 * ω(x)) = |v(x) + J / σ|`. -/
theorem sqrt_two_mul_kineticField (v : ℝ → ℝ) (J σ x : ℝ) :
    Real.sqrt (2 * kineticField v J σ x) = |v x + J / σ| := by
  rw [two_mul_kineticField, Real.sqrt_sq_eq_abs]

/-- On a fixed sign branch `s ∈ {1, -1}` with `s * (v(x) + J / σ) > 0`, the shifted velocity
recovers via `v(x) + J / σ = s * √(2 * ω(x))`. -/
theorem velocity_shift_eq_sign_sqrt_two_kineticField
    {v : ℝ → ℝ} {J σ x s : ℝ}
    (hs : s = 1 ∨ s = -1) (hpos : 0 < s * (v x + J / σ)) :
    v x + J / σ = s * Real.sqrt (2 * kineticField v J σ x) := by
  rw [sqrt_two_mul_kineticField]
  rcases hs with rfl | rfl
  · simp only [one_mul] at hpos ⊢
    exact (abs_of_pos hpos).symm
  · have hneg : v x + J / σ < 0 := by linarith
    rw [abs_of_neg hneg]
    ring

/-- Relation `∂_x v = s * (2 * ω) ^ (-1 / 2) * ∂_x ω` between the spatial derivatives of velocity
and the kinetic field on a fixed sign branch `s ∈ {1, -1}`. -/
theorem hasDerivAt_velocity_of_kineticField_deriv
    {v : ℝ → ℝ} {J σ x s dv : ℝ}
    (hs : s = 1 ∨ s = -1) (hpos : 0 < s * (v x + J / σ))
    (hv : HasDerivAt v dv x) :
    HasDerivAt v
      (s * (Real.sqrt (2 * kineticField v J σ x))⁻¹ * ((v x + J / σ) * dv)) x := by
  have hshift : v x + J / σ = s * Real.sqrt (2 * kineticField v J σ x) :=
    velocity_shift_eq_sign_sqrt_two_kineticField hs hpos
  have hv_ne : v x + J / σ ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have hω_pos : 0 < kineticField v J σ x := kineticField_pos_of_shift_ne_zero hv_ne
  have hsqrt_ne : Real.sqrt (2 * kineticField v J σ x) ≠ 0 := by
    have h2ω : 0 < 2 * kineticField v J σ x := by linarith
    exact (Real.sqrt_pos.mpr h2ω).ne'
  have hs_sq : s * s = 1 := by
    rcases hs with rfl | rfl <;> ring
  convert hv using 1
  rw [hshift]
  calc
    s * (Real.sqrt (2 * kineticField v J σ x))⁻¹ *
        (s * Real.sqrt (2 * kineticField v J σ x) * dv)
      = (s * s) * ((Real.sqrt (2 * kineticField v J σ x))⁻¹ *
          Real.sqrt (2 * kineticField v J σ x)) * dv := by ring
    _ = 1 * 1 * dv := by rw [hs_sq, inv_mul_cancel₀ hsqrt_ne]
    _ = dv := by ring

/-! ### Spatial Evolution of the Kinetic Primitive -/

/-- Under the integrated NSF shear-stress balance `η(ρ, T) * ∂_x v = σ`, the composed spatial
kinetic primitive `x ↦ ℋ_{P,ξ}(ω(x))` has constant derivative `s * σ` on any sign branch
`s ∈ {1, -1}` with `s * (v(x) + J / σ) > 0`. -/
theorem hasDerivAt_spatialPrimitive_comp_kineticField
    {π η κ : ℝ → ℝ → ℝ} {I : Set ℝ} {ρ v T : ℝ → ℝ} {P σ J : ℝ}
    {τ_P R_P : ℝ → ℝ} {ξ : ℝ} {J_ω : Set ℝ} {H_Pξ : ℝ → ℝ} {x s : ℝ}
    (hsys : IntegratedNSFSystem π η κ I ρ v T P σ J)
    (hx : x ∈ I)
    (hT : T x = τ_P (ρ x))
    (hρ : ρ x = R_P (kineticField v J σ x + ξ))
    (hH : IsSpatialKineticPrimitive (isobaricViscosity η τ_P) R_P ξ J_ω H_Pξ)
    (hω : kineticField v J σ x ∈ J_ω)
    (hs : s = 1 ∨ s = -1)
    (hpos : 0 < s * (v x + J / σ)) :
    HasDerivAt (fun y ↦ H_Pξ (kineticField v J σ y)) (s * σ) x := by
  obtain ⟨dv, hdv, hstress⟩ := hsys.shear_stress_eq x hx
  obtain ⟨hω_pos, hH_deriv⟩ := hH (kineticField v J σ x) hω
  have hω_deriv : HasDerivAt (kineticField v J σ) ((v x + J / σ) * dv) x :=
    hasDerivAt_kineticField hdv J σ
  have hcomp :
      HasDerivAt (fun y ↦ H_Pξ (kineticField v J σ y))
        (((Real.sqrt (2 * kineticField v J σ x))⁻¹ *
            isobaricViscosity η τ_P (R_P (kineticField v J σ x + ξ))) *
          ((v x + J / σ) * dv)) x :=
    HasDerivAt.comp x hH_deriv hω_deriv
  have hvisc_eq :
      isobaricViscosity η τ_P (R_P (kineticField v J σ x + ξ)) = η (ρ x) (T x) := by
    simp only [isobaricViscosity_apply]
    rw [← hρ, ← hT]
  have hshift : v x + J / σ = s * Real.sqrt (2 * kineticField v J σ x) :=
    velocity_shift_eq_sign_sqrt_two_kineticField hs hpos
  have hsqrt_ne : Real.sqrt (2 * kineticField v J σ x) ≠ 0 := by
    have h2ω : 0 < 2 * kineticField v J σ x := by linarith
    exact (Real.sqrt_pos.mpr h2ω).ne'
  convert hcomp using 1
  rw [hvisc_eq, hshift]
  calc
    s * σ = s * 1 * (η (ρ x) (T x) * dv) := by rw [hstress]; ring
    _ = s * ((Real.sqrt (2 * kineticField v J σ x))⁻¹ *
          Real.sqrt (2 * kineticField v J σ x)) * (η (ρ x) (T x) * dv) := by
        rw [inv_mul_cancel₀ hsqrt_ne]
    _ = (Real.sqrt (2 * kineticField v J σ x))⁻¹ * η (ρ x) (T x) *
          (s * Real.sqrt (2 * kineticField v J σ x) * dv) := by ring

/-- Equivalently, the detrended primitive `x ↦ ℋ_{P,ξ}(ω(x)) - s * σ * x` has zero derivative
on any sign branch `s ∈ {1, -1}`. -/
theorem hasDerivAt_spatialPrimitive_comp_kineticField_sub_linear
    {π η κ : ℝ → ℝ → ℝ} {I : Set ℝ} {ρ v T : ℝ → ℝ} {P σ J : ℝ}
    {τ_P R_P : ℝ → ℝ} {ξ : ℝ} {J_ω : Set ℝ} {H_Pξ : ℝ → ℝ} {x s : ℝ}
    (hsys : IntegratedNSFSystem π η κ I ρ v T P σ J)
    (hx : x ∈ I)
    (hT : T x = τ_P (ρ x))
    (hρ : ρ x = R_P (kineticField v J σ x + ξ))
    (hH : IsSpatialKineticPrimitive (isobaricViscosity η τ_P) R_P ξ J_ω H_Pξ)
    (hω : kineticField v J σ x ∈ J_ω)
    (hs : s = 1 ∨ s = -1)
    (hpos : 0 < s * (v x + J / σ)) :
    HasDerivAt (fun y ↦ H_Pξ (kineticField v J σ y) - s * σ * y) 0 x := by
  have h1 := hasDerivAt_spatialPrimitive_comp_kineticField hsys hx hT hρ hH hω hs hpos
  have h2 : HasDerivAt (fun y ↦ s * σ * y) (s * σ) x := by
    simpa using (hasDerivAt_id x).const_mul (s * σ)
  have hsub :
      HasDerivAt ((fun y ↦ H_Pξ (kineticField v J σ y)) - fun y ↦ s * σ * y) (s * σ - s * σ) x :=
    h1.sub h2
  convert hsub using 1
  ring

/-! ### Spatial Scaling Laws for Kinetic, Density, and Temperature Fields -/

/-- Uniqueness of the spatial shift constant `ζ` on any nonempty domain `I₀`. -/
theorem spatial_shift_unique
    {I₀ : Set ℝ} {H_Pξ : ℝ → ℝ} {v : ℝ → ℝ} {J σ s ζ₁ ζ₂ : ℝ}
    (hI₀ : I₀.Nonempty)
    (h₁ : ∀ x ∈ I₀, H_Pξ (kineticField v J σ x) = s * σ * x + ζ₁)
    (h₂ : ∀ x ∈ I₀, H_Pξ (kineticField v J σ x) = s * σ * x + ζ₂) :
    ζ₁ = ζ₂ := by
  obtain ⟨x₀, hx₀⟩ := hI₀
  have hx₁ := h₁ x₀ hx₀
  have hx₂ := h₂ x₀ hx₀
  linarith

/-- Spatial scaling law for the kinetic field: on any nonempty convex bulk interval `I₀ ⊆ I`
where `s * (v(x) + J / σ) > 0` (`s ∈ {1, -1}`), there exists a spatial shift constant `ζ` such
that `ℋ_{P,ξ}(ω(x)) = s * σ * x + ζ` and `ω(x) = 𝒲_{P,ξ}(s * σ * x + ζ)` for all `x ∈ I₀`. -/
theorem kineticField_spatial_scaling
    {π η κ : ℝ → ℝ → ℝ} {I I₀ : Set ℝ} {ρ v T : ℝ → ℝ} {P σ J : ℝ}
    {τ_P R_P : ℝ → ℝ} {ξ : ℝ} {J_ω : Set ℝ} {H_Pξ W_Pξ : ℝ → ℝ} {s : ℝ}
    (hconv : Convex ℝ I₀)
    (hI₀ : I₀.Nonempty)
    (hsub : I₀ ⊆ I)
    (hsys : IntegratedNSFSystem π η κ I ρ v T P σ J)
    (hT : ∀ x ∈ I₀, T x = τ_P (ρ x))
    (hρ : ∀ x ∈ I₀, ρ x = R_P (kineticField v J σ x + ξ))
    (hH : IsSpatialKineticPrimitive (isobaricViscosity η τ_P) R_P ξ J_ω H_Pξ)
    (hω : ∀ x ∈ I₀, kineticField v J σ x ∈ J_ω)
    (hs : s = 1 ∨ s = -1)
    (hpos : ∀ x ∈ I₀, 0 < s * (v x + J / σ))
    (hW : ∀ w ∈ J_ω, W_Pξ (H_Pξ w) = w) :
    ∃ ζ : ℝ, ∀ x ∈ I₀,
      H_Pξ (kineticField v J σ x) = s * σ * x + ζ ∧
      kineticField v J σ x = W_Pξ (s * σ * x + ζ) := by
  let g : ℝ → ℝ := fun y ↦ H_Pξ (kineticField v J σ y) - s * σ * y
  have hg_deriv : ∀ x ∈ I₀, HasDerivAt g 0 x := fun x hx ↦
    hasDerivAt_spatialPrimitive_comp_kineticField_sub_linear
      hsys (hsub hx) (hT x hx) (hρ x hx) hH (hω x hx) hs (hpos x hx)
  have hg_fderiv : ∀ x ∈ I₀, HasFDerivWithinAt g (0 : ℝ →L[ℝ] ℝ) I₀ x := by
    intro x hx
    have hf := ((hg_deriv x hx).hasDerivWithinAt (s := I₀)).hasFDerivWithinAt
    convert hf using 1
    ext
    simp
  have hg_const : ∀ x ∈ I₀, ∀ y ∈ I₀, g x = g y := by
    intro x hx y hy
    have hnorm : ‖g y - g x‖ ≤ 0 * ‖y - x‖ :=
      hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
        hg_fderiv (fun _ _ ↦ by simp) hx hy
    have hzero : g y - g x = 0 := norm_le_zero_iff.mp (by simpa using hnorm)
    linarith
  obtain ⟨x₀, hx₀⟩ := hI₀
  refine ⟨g x₀, fun x hx ↦ ?_⟩
  have hgx : H_Pξ (kineticField v J σ x) - s * σ * x = g x₀ := hg_const x hx x₀ hx₀
  have hH_eq : H_Pξ (kineticField v J σ x) = s * σ * x + g x₀ := by linarith
  refine ⟨hH_eq, ?_⟩
  calc
    kineticField v J σ x = W_Pξ (H_Pξ (kineticField v J σ x)) := (hW _ (hω x hx)).symm
    _ = W_Pξ (s * σ * x + g x₀) := by rw [hH_eq]

/-- Spatial scaling of the shifted transverse velocity field `v(x) + J / σ` via the spatial
master surface `𝒲_{P,ξ}`. -/
theorem velocity_spatial_scaling
    {π η κ : ℝ → ℝ → ℝ} {I I₀ : Set ℝ} {ρ v T : ℝ → ℝ} {P σ J : ℝ}
    {τ_P R_P : ℝ → ℝ} {ξ : ℝ} {J_ω : Set ℝ} {H_Pξ W_Pξ : ℝ → ℝ} {s : ℝ}
    (hconv : Convex ℝ I₀)
    (hI₀ : I₀.Nonempty)
    (hsub : I₀ ⊆ I)
    (hsys : IntegratedNSFSystem π η κ I ρ v T P σ J)
    (hT : ∀ x ∈ I₀, T x = τ_P (ρ x))
    (hρ : ∀ x ∈ I₀, ρ x = R_P (kineticField v J σ x + ξ))
    (hH : IsSpatialKineticPrimitive (isobaricViscosity η τ_P) R_P ξ J_ω H_Pξ)
    (hω : ∀ x ∈ I₀, kineticField v J σ x ∈ J_ω)
    (hs : s = 1 ∨ s = -1)
    (hpos : ∀ x ∈ I₀, 0 < s * (v x + J / σ))
    (hW : ∀ w ∈ J_ω, W_Pξ (H_Pξ w) = w) :
    ∃ ζ : ℝ, ∀ x ∈ I₀,
      v x + J / σ = s * Real.sqrt (2 * W_Pξ (s * σ * x + ζ)) := by
  obtain ⟨ζ, hζ⟩ :=
    kineticField_spatial_scaling hconv hI₀ hsub hsys hT hρ hH hω hs hpos hW
  refine ⟨ζ, fun x hx ↦ ?_⟩
  rw [velocity_shift_eq_sign_sqrt_two_kineticField hs (hpos x hx), (hζ x hx).2]

/-- Pointwise density and temperature master-curve and master-surface identities given the
spatial kinetic scaling relation `ω(x) = 𝒲_{P,ξ}(s * σ * x + ζ)`. -/
theorem density_temperature_spatial_scaling_at
    {ρ T v : ℝ → ℝ} {σ J : ℝ} {τ_P R_P : ℝ → ℝ} {ξ ζ s x : ℝ}
    {W_Pξ : ℝ → ℝ}
    (hT : T x = τ_P (ρ x))
    (hρ : ρ x = R_P (kineticField v J σ x + ξ))
    (hω_eq : kineticField v J σ x = W_Pξ (s * σ * x + ζ)) :
    ρ x = R_P (W_Pξ (s * σ * x + ζ) + ξ) ∧
    T x = masterTemperatureCurve τ_P R_P (W_Pξ (s * σ * x + ζ) + ξ) ∧
    ρ x = masterDensitySurface R_P (s * σ * x + ζ) (kineticField v J σ x + ξ) ∧
    T x = masterTemperatureSurface τ_P R_P (s * σ * x + ζ) (kineticField v J σ x + ξ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hρ, hω_eq]
  · simp only [masterTemperatureCurve_apply]
    rw [hT, hρ, hω_eq]
  · simp only [masterDensitySurface_apply]
    exact hρ
  · simp only [masterTemperatureSurface_apply]
    rw [hT, hρ]

/-- Inherited spatial scaling laws for the stationary density and temperature fields: under the
hypotheses of `kineticField_spatial_scaling`, there exists a spatial shift constant `ζ` such that
both the master-curve forms `ρ(x) = ℛ_P(𝒲_{P,ξ}(s * σ * x + ζ) + ξ)`,
`T(x) = 𝒯_P(𝒲_{P,ξ}(s * σ * x + ζ) + ξ)` and the biparametric master-surface forms
`ρ(x) = ℛ̄_P(s * σ * x + ζ, ω(x) + ξ)`, `T(x) = 𝒯̄_P(s * σ * x + ζ, ω(x) + ξ)` hold for all
`x ∈ I₀`. -/
theorem density_temperature_spatial_scaling
    {π η κ : ℝ → ℝ → ℝ} {I I₀ : Set ℝ} {ρ v T : ℝ → ℝ} {P σ J : ℝ}
    {τ_P R_P : ℝ → ℝ} {ξ : ℝ} {J_ω : Set ℝ} {H_Pξ W_Pξ : ℝ → ℝ} {s : ℝ}
    (hconv : Convex ℝ I₀)
    (hI₀ : I₀.Nonempty)
    (hsub : I₀ ⊆ I)
    (hsys : IntegratedNSFSystem π η κ I ρ v T P σ J)
    (hT : ∀ x ∈ I₀, T x = τ_P (ρ x))
    (hρ : ∀ x ∈ I₀, ρ x = R_P (kineticField v J σ x + ξ))
    (hH : IsSpatialKineticPrimitive (isobaricViscosity η τ_P) R_P ξ J_ω H_Pξ)
    (hω : ∀ x ∈ I₀, kineticField v J σ x ∈ J_ω)
    (hs : s = 1 ∨ s = -1)
    (hpos : ∀ x ∈ I₀, 0 < s * (v x + J / σ))
    (hW : ∀ w ∈ J_ω, W_Pξ (H_Pξ w) = w) :
    ∃ ζ : ℝ, ∀ x ∈ I₀,
      ρ x = R_P (W_Pξ (s * σ * x + ζ) + ξ) ∧
      T x = masterTemperatureCurve τ_P R_P (W_Pξ (s * σ * x + ζ) + ξ) ∧
      ρ x = masterDensitySurface R_P (s * σ * x + ζ) (kineticField v J σ x + ξ) ∧
      T x = masterTemperatureSurface τ_P R_P (s * σ * x + ζ) (kineticField v J σ x + ξ) := by
  obtain ⟨ζ, hζ⟩ :=
    kineticField_spatial_scaling hconv hI₀ hsub hsys hT hρ hH hω hs hpos hW
  exact ⟨ζ, fun x hx ↦
    density_temperature_spatial_scaling_at (hT x hx) (hρ x hx) (hζ x hx).2⟩

/-! ### Strict Monotonicity and Invertibility of the Spatial Kinetic Primitive -/

/-- When the isobaric shear viscosity `η_P(ℛ_P(w + ξ))` is strictly positive on `J_ω ⊆ (0, ∞)`,
any spatial kinetic primitive `ℋ_{P,ξ}` is strictly monotone increasing on any convex subset
`J_ω`, and hence injective on `J_ω`. -/
theorem spatialPrimitive_strictMonoOn_of_visc_pos
    {η : ℝ → ℝ → ℝ} {τ_P R_P : ℝ → ℝ} {ξ : ℝ} {J_ω : Set ℝ} {H_Pξ : ℝ → ℝ}
    (hconv : Convex ℝ J_ω)
    (hJ : J_ω ⊆ Set.Ioi 0)
    (hvisc : ∀ w ∈ J_ω, 0 < isobaricViscosity η τ_P (R_P (w + ξ)))
    (hH : IsSpatialKineticPrimitive (isobaricViscosity η τ_P) R_P ξ J_ω H_Pξ) :
    StrictMonoOn H_Pξ J_ω := by
  refine strictMonoOn_of_deriv_pos hconv ?_ ?_
  · intro w hw
    exact (hH w hw).2.continuousAt.continuousWithinAt
  · intro w hw
    have hw_mem : w ∈ J_ω := interior_subset hw
    have hw_pos : 0 < w := hJ hw_mem
    have hderiv :
        HasDerivAt H_Pξ
          ((Real.sqrt (2 * w))⁻¹ * isobaricViscosity η τ_P (R_P (w + ξ))) w :=
      (hH w hw_mem).2
    rw [hderiv.deriv]
    have hsqrt_pos : 0 < Real.sqrt (2 * w) := Real.sqrt_pos.mpr (by linarith)
    exact mul_pos (inv_pos.mpr hsqrt_pos) (hvisc w hw_mem)

/-- Strict positivity of the isobaric shear viscosity guarantees injectivity of `ℋ_{P,ξ}` on
any convex domain `J_ω ⊆ (0, ∞)`, justifying the local inverse surface `𝒲_{P,ξ}`. -/
theorem spatialPrimitive_injOn_of_visc_pos
    {η : ℝ → ℝ → ℝ} {τ_P R_P : ℝ → ℝ} {ξ : ℝ} {J_ω : Set ℝ} {H_Pξ : ℝ → ℝ}
    (hconv : Convex ℝ J_ω)
    (hJ : J_ω ⊆ Set.Ioi 0)
    (hvisc : ∀ w ∈ J_ω, 0 < isobaricViscosity η τ_P (R_P (w + ξ)))
    (hH : IsSpatialKineticPrimitive (isobaricViscosity η τ_P) R_P ξ J_ω H_Pξ) :
    Set.InjOn H_Pξ J_ω :=
  (spatialPrimitive_strictMonoOn_of_visc_pos hconv hJ hvisc hH).injOn

end

end

end Papers.arxiv_2512_13205
