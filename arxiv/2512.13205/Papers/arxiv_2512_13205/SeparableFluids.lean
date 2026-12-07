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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Scaling Laws for Hard-Particle and Inverse-Power-Law Separable Fluids

Formalization of the pressure-explicit master curves, master surfaces, and inverse-power-law
generalizations for density-temperature separable fluids (`NSF-scaling-submitted-arXiv.tex`,
lines 150-156, Eq. (8)):

- Explicit isobaric temperature inversion `τ_P(ρ) = P / π₀(ρ)`, transport coefficients
  `κ_P(ρ) = √P κ₀(ρ) / √π₀(ρ)`, `η_P(ρ) = √P η₀(ρ) / √π₀(ρ)`, and pressure-factored density
  primitive `𝒢_P(ρ) = P 𝒢₁(ρ)` for hard-particle fluids.
- Pressure-reduced kinetic master-curve scaling `ρ(x) = ℛ(ω(x) / P + ξ)` and
  `T(x) = P 𝒯(ω(x) / P + ξ)` (Eq. (8)).
- Pressure-reduced spatial master-surface scaling `ω(x) = P 𝒲_ξ(±(σ / P) x + ζ)` and inherited
  biparametric master surfaces `ℛ̄`, `𝒯̄` for density and temperature (line 155).
- Exact power-law isobaric scaling for `d`-dimensional inverse-power-law fluids (`V(r) ∝ r ^ (-n)`)
  and its hard-particle limit as `n → ∞`.

## Main declarations

- `Papers.arxiv_2512_13205.hardParticle_isobaricTemperature`: explicit isobaric inversion
  `τ_P(ρ) = P / π₀(ρ)` and derivative `τ'_P(ρ) = -P π'₀(ρ) / π₀(ρ) ^ 2`.
- `Papers.arxiv_2512_13205.hardParticle_isobaricTransport_and_primitive`: explicit square-root
  pressure scaling of isobaric transport coefficients and linear pressure scaling `𝒢_P = P 𝒢₁`.
- `Papers.arxiv_2512_13205.hardParticle_kinetic_scaling`: kinetic master-curve collapse in
  terms of the reduced kinetic field `ω(x) / P` (Eq. (8)).
- `Papers.arxiv_2512_13205.hardParticle_spatial_scaling`: spatial master-surface collapse in
  terms of `±(σ / P) x + ζ` and `ω(x) / P + ξ`.
- `Papers.arxiv_2512_13205.ipl_isobaric_scaling` and
  `Papers.arxiv_2512_13205.ipl_isobaric_tendsto_hardParticle`: exact power-law isobaric scaling
  for inverse-power-law fluids and reduction to the hard-particle equation of state as `n → ∞`.
-/

namespace Papers.arxiv_2512_13205

noncomputable section

public section

/-! ### Hard-Particle Isobaric Inversion and Transport Coefficients -/

/-- Along an integrated NSF flow of a hard-particle separable fluid with `T(x) > 0` and
`π₀(ρ(x)) ≠ 0`, the pressure equation `π(ρ(x), T(x)) = P` inverts explicitly to
`T(x) = P / π₀(ρ(x))`. -/
private lemma hardParticle_temp_eq_div_eos
    {π η κ : ℝ → ℝ → ℝ} {π₀ η₀ κ₀ : ℝ → ℝ} {I : Set ℝ} {ρ v T : ℝ → ℝ} {P σ J : ℝ}
    (hNSF : IntegratedNSFSystem π η κ I ρ v T P σ J)
    (hsep : IsHardParticleSeparable π η κ π₀ η₀ κ₀)
    (hT_pos : ∀ x ∈ I, 0 < T x)
    (hπ₀_ne : ∀ x ∈ I, π₀ (ρ x) ≠ 0) :
    ∀ x ∈ I, T x = P / π₀ (ρ x) := by
  intro x hx
  have heos : T x * π₀ (ρ x) = P := by
    rw [← hsep.eos_sep (ρ x) (T x) (hT_pos x hx)]
    exact hNSF.pressure_eq x hx
  exact eq_div_of_mul_eq (hπ₀_ne x hx) heos

/-- For a hard-particle separable fluid (`π(ρ, T) = T * π₀(ρ)`), the isobar `π(ρ, τ_P(ρ)) = P`
inverts explicitly to `τ_P(ρ) = P / π₀(ρ)` with derivative `τ'_P(ρ) = -(P * π'₀(ρ)) / π₀(ρ) ^ 2`
wherever `π₀(ρ) > 0`. -/
theorem hardParticle_isobaricTemperature
    {π η κ : ℝ → ℝ → ℝ} {π₀ η₀ κ₀ dπ₀ : ℝ → ℝ} {J_ρ : Set ℝ} {P : ℝ}
    (hsep : IsHardParticleSeparable π η κ π₀ η₀ κ₀)
    (hP : 0 < P)
    (hπ₀ : ∀ r ∈ J_ρ, 0 < π₀ r ∧ HasDerivAt π₀ (dπ₀ r) r) :
    IsIsobaricTemperature π P J_ρ (fun r ↦ P / π₀ r) (fun r ↦ -(P * dπ₀ r) / π₀ r ^ 2) where
  eos_inv r hr := by
    obtain ⟨hπ₀_pos, -⟩ := hπ₀ r hr
    have hτ_pos : 0 < P / π₀ r := div_pos hP hπ₀_pos
    rw [hsep.eos_sep r (P / π₀ r) hτ_pos, div_mul_cancel₀ P hπ₀_pos.ne']
  hasDeriv r hr := by
    obtain ⟨hπ₀_pos, hdπ₀⟩ := hπ₀ r hr
    have hinv : HasDerivAt (fun x ↦ (π₀ x)⁻¹) (-(dπ₀ r / π₀ r ^ 2)) r :=
      (hdπ₀.inv hπ₀_pos.ne').congr_deriv (neg_div (π₀ r ^ 2) (dπ₀ r))
    have hmul : HasDerivAt (fun x ↦ P * (π₀ x)⁻¹) (P * (-(dπ₀ r / π₀ r ^ 2))) r :=
      hinv.const_mul P
    have hfun : (fun x ↦ P * (π₀ x)⁻¹) = fun x ↦ P / π₀ x := by
      ext x
      rw [div_eq_mul_inv]
    rw [hfun] at hmul
    convert hmul using 1
    ring

/-- Explicit square-root pressure scaling of the isobaric thermal conductivity
`κ_P(ρ) = √P * κ₀(ρ) / √(π₀(ρ))` for a hard-particle separable fluid. -/
theorem hardParticle_isobaricConductivity
    {π η κ : ℝ → ℝ → ℝ} {π₀ η₀ κ₀ : ℝ → ℝ} {P r : ℝ}
    (hsep : IsHardParticleSeparable π η κ π₀ η₀ κ₀)
    (hP : 0 < P) (hπ₀ : 0 < π₀ r) :
    isobaricConductivity κ (fun r ↦ P / π₀ r) r = Real.sqrt P * κ₀ r / Real.sqrt (π₀ r) := by
  rw [isobaricConductivity_apply, hsep.cond_sep r (P / π₀ r) (div_pos hP hπ₀),
    Real.sqrt_div hP.le (π₀ r), div_mul_eq_mul_div]

/-- Explicit square-root pressure scaling of the isobaric shear viscosity
`η_P(ρ) = √P * η₀(ρ) / √(π₀(ρ))` for a hard-particle separable fluid. -/
theorem hardParticle_isobaricViscosity
    {π η κ : ℝ → ℝ → ℝ} {π₀ η₀ κ₀ : ℝ → ℝ} {P r : ℝ}
    (hsep : IsHardParticleSeparable π η κ π₀ η₀ κ₀)
    (hP : 0 < P) (hπ₀ : 0 < π₀ r) :
    isobaricViscosity η (fun r ↦ P / π₀ r) r = Real.sqrt P * η₀ r / Real.sqrt (π₀ r) := by
  rw [isobaricViscosity_apply, hsep.visc_sep r (P / π₀ r) (div_pos hP hπ₀),
    Real.sqrt_div hP.le (π₀ r), div_mul_eq_mul_div]

/-- Cancellation of the `√P / √(π₀(ρ))` factors in the isobaric primitive integrand:
`-κ_P(ρ) * τ'_P(ρ) / η_P(ρ) = P * (κ₀(ρ) * π'₀(ρ) / (η₀(ρ) * π₀(ρ) ^ 2))`. -/
theorem hardParticle_isobaricPrimitive_deriv_eq
    {π η κ : ℝ → ℝ → ℝ} {π₀ η₀ κ₀ dπ₀ : ℝ → ℝ} {P r : ℝ}
    (hsep : IsHardParticleSeparable π η κ π₀ η₀ κ₀)
    (hP : 0 < P) (hπ₀ : 0 < π₀ r) (hη₀ : η₀ r ≠ 0) :
    -(isobaricConductivity κ (fun r ↦ P / π₀ r) r * (-(P * dπ₀ r) / π₀ r ^ 2)) /
        isobaricViscosity η (fun r ↦ P / π₀ r) r =
      P * (κ₀ r * dπ₀ r / (η₀ r * π₀ r ^ 2)) := by
  rw [hardParticle_isobaricConductivity hsep hP hπ₀, hardParticle_isobaricViscosity hsep hP hπ₀]
  have hsqrtP : Real.sqrt P ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
  have hsqrtπ₀ : Real.sqrt (π₀ r) ≠ 0 := (Real.sqrt_pos.mpr hπ₀).ne'
  have hπ₀_ne : π₀ r ≠ 0 := hπ₀.ne'
  field_simp [hsqrtP, hsqrtπ₀, hπ₀_ne, hη₀]

/-- For a hard-particle separable fluid at pressure `P > 0`, the isobaric transport coefficients
factor as `√P * κ₀(r) / √(π₀(r))` and `√P * η₀(r) / √(π₀(r))`, the primitive integrand factors
linearly in `P`, and `𝒢_P(r) = P * 𝒢₁(r)` is an isobaric density primitive whenever `𝒢₁` is a
pressure-independent primitive with derivative `κ₀(r) * π'₀(r) / (η₀(r) * π₀(r) ^ 2)`. -/
theorem hardParticle_isobaricTransport_and_primitive
    {π η κ : ℝ → ℝ → ℝ} {π₀ η₀ κ₀ dπ₀ G₁ : ℝ → ℝ} {J_ρ : Set ℝ} {P : ℝ}
    (hsep : IsHardParticleSeparable π η κ π₀ η₀ κ₀)
    (hP : 0 < P)
    (hπ₀ : ∀ r ∈ J_ρ, 0 < π₀ r)
    (hG₁ : ∀ r ∈ J_ρ, η₀ r ≠ 0 ∧ HasDerivAt G₁ (κ₀ r * dπ₀ r / (η₀ r * π₀ r ^ 2)) r) :
    (∀ r ∈ J_ρ,
      isobaricConductivity κ (fun r ↦ P / π₀ r) r =
        Real.sqrt P * κ₀ r / Real.sqrt (π₀ r) ∧
      isobaricViscosity η (fun r ↦ P / π₀ r) r =
        Real.sqrt P * η₀ r / Real.sqrt (π₀ r) ∧
      -(isobaricConductivity κ (fun r ↦ P / π₀ r) r * (-(P * dπ₀ r) / π₀ r ^ 2)) /
          isobaricViscosity η (fun r ↦ P / π₀ r) r =
        P * (κ₀ r * dπ₀ r / (η₀ r * π₀ r ^ 2))) ∧
    IsIsobaricDensityPrimitive
      (isobaricConductivity κ (fun r ↦ P / π₀ r))
      (isobaricViscosity η (fun r ↦ P / π₀ r))
      (fun r ↦ -(P * dπ₀ r) / π₀ r ^ 2) J_ρ (fun r ↦ P * G₁ r) := by
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · have hπ₀_pos := hπ₀ r hr
    obtain ⟨hη₀_ne, -⟩ := hG₁ r hr
    exact ⟨hardParticle_isobaricConductivity hsep hP hπ₀_pos,
      hardParticle_isobaricViscosity hsep hP hπ₀_pos,
      hardParticle_isobaricPrimitive_deriv_eq hsep hP hπ₀_pos hη₀_ne⟩
  · rw [isIsobaricDensityPrimitive_iff]
    intro r hr
    have hπ₀_pos := hπ₀ r hr
    obtain ⟨hη₀_ne, hG₁_deriv⟩ := hG₁ r hr
    have hsqrtP : Real.sqrt P ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
    have hsqrtπ₀ : Real.sqrt (π₀ r) ≠ 0 := (Real.sqrt_pos.mpr hπ₀_pos).ne'
    refine ⟨?_, ?_⟩
    · rw [hardParticle_isobaricViscosity hsep hP hπ₀_pos]
      exact div_ne_zero (mul_ne_zero hsqrtP hη₀_ne) hsqrtπ₀
    · rw [hardParticle_isobaricPrimitive_deriv_eq hsep hP hπ₀_pos hη₀_ne]
      exact hG₁_deriv.const_mul P

/-! ### Hard-Particle Kinetic Master-Curve Scaling (Eq. (8)) -/

/-- Kinetic master-curve scaling law for hard-particle separable fluids (Eq. (8)):
with pressure-independent master curve `ℛ` left-inverse to `𝒢₁` on `J_ρ` and
`𝒯(z) := (π₀(ℛ(z)))⁻¹`, there exists a constant shift `ξ : ℝ` such that along `I`,
`ρ(x) = ℛ(ω(x) / P + ξ)` and `T(x) = P * 𝒯(ω(x) / P + ξ)`. -/
theorem hardParticle_kinetic_scaling
    {π η κ : ℝ → ℝ → ℝ} {π₀ η₀ κ₀ dπ₀ G₁ R : ℝ → ℝ}
    {I J_ρ : Set ℝ} {ρ v T : ℝ → ℝ} {P σ J : ℝ}
    (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    (hNSF : IntegratedNSFSystem π η κ I ρ v T P σ J)
    (hσ : σ ≠ 0) (hP : 0 < P)
    (hsep : IsHardParticleSeparable π η κ π₀ η₀ κ₀)
    (hπ₀ : ∀ r ∈ J_ρ, 0 < π₀ r ∧ HasDerivAt π₀ (dπ₀ r) r)
    (hG₁ : ∀ r ∈ J_ρ, η₀ r ≠ 0 ∧ HasDerivAt G₁ (κ₀ r * dπ₀ r / (η₀ r * π₀ r ^ 2)) r)
    (hT_pos : ∀ x ∈ I, 0 < T x)
    (hρ_diff : ∀ x ∈ I, DifferentiableAt ℝ ρ x)
    (hρJ : ∀ x ∈ I, ρ x ∈ J_ρ)
    (hR : ∀ r ∈ J_ρ, R (G₁ r) = r) :
    let T_master : ℝ → ℝ := fun z ↦ (π₀ (R z))⁻¹
    ∃ ξ : ℝ, ∀ x ∈ I,
      ρ x = R (kineticField v J σ x / P + ξ) ∧
        T x = P * T_master (kineticField v J σ x / P + ξ) := by
  intro T_master
  let τ_P : ℝ → ℝ := fun r ↦ P / π₀ r
  let dτ_P : ℝ → ℝ := fun r ↦ -(P * dπ₀ r) / π₀ r ^ 2
  let G_P : ℝ → ℝ := fun r ↦ P * G₁ r
  let R_P : ℝ → ℝ := fun u ↦ R (u / P)
  have hτ : IsIsobaricTemperature π P J_ρ τ_P dτ_P :=
    hardParticle_isobaricTemperature hsep hP hπ₀
  have hG : IsIsobaricDensityPrimitive
      (isobaricConductivity κ τ_P) (isobaricViscosity η τ_P) dτ_P J_ρ G_P :=
    (hardParticle_isobaricTransport_and_primitive hsep hP (fun r hr ↦ (hπ₀ r hr).1) hG₁).2
  have hT_eq : ∀ x ∈ I, T x = τ_P (ρ x) :=
    hardParticle_temp_eq_div_eos hNSF hsep hT_pos (fun x hx ↦ (hπ₀ (ρ x) (hρJ x hx)).1.ne')
  have hR_P : ∀ r ∈ J_ρ, R_P (G_P r) = r := by
    intro r hr
    simp only [R_P, G_P]
    rw [mul_div_cancel_left₀ (G₁ r) hP.ne', hR r hr]
  obtain ⟨ξ₀, hξ₀⟩ :=
    density_temperature_kinetic_scaling hI_conv hI_ne hNSF hσ hT_eq hρ_diff hτ hG hρJ hR_P
  refine ⟨ξ₀ / P, fun x hx ↦ ?_⟩
  obtain ⟨hρ_x, hT_x⟩ := hξ₀ x hx
  have harg : (kineticField v J σ x + ξ₀) / P = kineticField v J σ x / P + ξ₀ / P :=
    add_div _ _ _
  have hρ_res : ρ x = R (kineticField v J σ x / P + ξ₀ / P) := by
    rw [hρ_x]
    simp only [R_P, harg]
  refine ⟨hρ_res, ?_⟩
  rw [hT_x, masterTemperatureCurve_apply]
  simp only [τ_P, R_P, T_master]
  rw [harg, div_eq_mul_inv]

/-- Consistency of the hard-particle master curves `(ℛ, 𝒯)` with the separable equation of state:
for any `P > 0` and `z` with `0 < π₀(ℛ(z))`, `π(ℛ(z), P * 𝒯(z)) = P`. -/
theorem hardParticle_masterCurves_eos
    {π η κ : ℝ → ℝ → ℝ} {π₀ η₀ κ₀ R : ℝ → ℝ} {P z : ℝ}
    (hsep : IsHardParticleSeparable π η κ π₀ η₀ κ₀)
    (hP : 0 < P) (hπ₀ : 0 < π₀ (R z)) :
    let T_master : ℝ → ℝ := fun u ↦ (π₀ (R u))⁻¹
    π (R z) (P * T_master z) = P := by
  intro T_master
  simp only [T_master]
  have hT_pos : 0 < P * (π₀ (R z))⁻¹ := mul_pos hP (inv_pos.mpr hπ₀)
  rw [hsep.eos_sep (R z) (P * (π₀ (R z))⁻¹) hT_pos, mul_assoc,
    inv_mul_cancel₀ hπ₀.ne', mul_one]

/-! ### Hard-Particle Spatial Master-Surface Scaling (Line 155) -/

/-- A function with zero derivative at every point of a nonempty convex set `I₀ ⊆ ℝ` is constant
on `I₀`. -/
private lemma exists_const_on_convex_of_hasDerivAt_zero
    {I₀ : Set ℝ} (hI₀_conv : Convex ℝ I₀) (hI₀_ne : I₀.Nonempty) {f : ℝ → ℝ}
    (hf : ∀ x ∈ I₀, HasDerivAt f 0 x) :
    ∃ c : ℝ, ∀ x ∈ I₀, f x = c := by
  obtain ⟨x₀, hx₀⟩ := hI₀_ne
  refine ⟨f x₀, fun x hx ↦ ?_⟩
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · have hsub : Set.Icc x x₀ ⊆ I₀ := hI₀_conv.ordConnected.out hx hx₀
    have hcont : ContinuousOn f (Set.Icc x x₀) :=
      fun y hy ↦ (hf y (hsub hy)).continuousAt.continuousWithinAt
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ (0 : ℝ)) hlt hcont
      (fun y hy ↦ hf y (hsub (Set.Ioo_subset_Icc_self hy)))
    have hdiff : f x₀ - f x = 0 := by
      rw [eq_comm, div_eq_iff (sub_ne_zero.mpr hlt.ne'), zero_mul] at hc
      exact hc
    linarith
  · rfl
  · have hsub : Set.Icc x₀ x ⊆ I₀ := hI₀_conv.ordConnected.out hx₀ hx
    have hcont : ContinuousOn f (Set.Icc x₀ x) :=
      fun y hy ↦ (hf y (hsub hy)).continuousAt.continuousWithinAt
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ (0 : ℝ)) hgt hcont
      (fun y hy ↦ hf y (hsub (Set.Ioo_subset_Icc_self hy)))
    have hdiff : f x - f x₀ = 0 := by
      rw [eq_comm, div_eq_iff (sub_ne_zero.mpr hgt.ne'), zero_mul] at hc
      exact hc
    linarith

/-- Signed square-root identity `v(x) + J / σ = s * √(2 * ω(x))` on a fixed sign branch
`s ∈ {1, -1}` with `s * (v(x) + J / σ) > 0`. -/
private lemma velocity_shift_eq_sign_sqrt
    {v : ℝ → ℝ} {J σ x s : ℝ}
    (hs : s = 1 ∨ s = -1) (hpos : 0 < s * (v x + J / σ)) :
    v x + J / σ = s * Real.sqrt (2 * kineticField v J σ x) := by
  rw [two_mul_kineticField, Real.sqrt_sq_eq_abs]
  rcases hs with rfl | rfl
  · simp only [one_mul] at hpos ⊢
    exact (abs_of_pos hpos).symm
  · have hneg : v x + J / σ < 0 := by linarith
    rw [abs_of_neg hneg]
    ring

/-- Pointwise spatial slope `∂_x [ℋ_ξ(ω(x) / P)] = s * (σ / P)` for a hard-particle fluid. -/
private lemma hardParticle_hasDerivAt_spatialPrimitive_comp
    {π η κ : ℝ → ℝ → ℝ} {π₀ η₀ κ₀ R H_ξ : ℝ → ℝ}
    {I J_z : Set ℝ} {ρ v T : ℝ → ℝ} {P σ J ξ s x : ℝ}
    (hsys : IntegratedNSFSystem π η κ I ρ v T P σ J)
    (hx : x ∈ I) (hP : 0 < P)
    (hsep : IsHardParticleSeparable π η κ π₀ η₀ κ₀)
    (hT_pos : 0 < T x)
    (hρ : ρ x = R (kineticField v J σ x / P + ξ))
    (hH_ξ : ∀ z ∈ J_z,
      0 < z ∧ 0 < π₀ (R (z + ξ)) ∧
        HasDerivAt H_ξ ((Real.sqrt (2 * z * π₀ (R (z + ξ))))⁻¹ * η₀ (R (z + ξ))) z)
    (hω_z : kineticField v J σ x / P ∈ J_z)
    (hs : s = 1 ∨ s = -1)
    (hpos : 0 < s * (v x + J / σ)) :
    HasDerivAt (fun y ↦ H_ξ (kineticField v J σ y / P)) (s * (σ / P)) x := by
  obtain ⟨dv, hdv, hstress⟩ := hsys.shear_stress_eq x hx
  obtain ⟨hz_pos, -, hH_deriv⟩ := hH_ξ (kineticField v J σ x / P) hω_z
  have hπ₀_ρ : 0 < π₀ (ρ x) := by
    rw [hρ]
    exact (hH_ξ (kineticField v J σ x / P) hω_z).2.1
  have hT_eq : T x = P / π₀ (ρ x) := by
    have heos : T x * π₀ (ρ x) = P := by
      rw [← hsep.eos_sep (ρ x) (T x) hT_pos]
      exact hsys.pressure_eq x hx
    exact eq_div_of_mul_eq hπ₀_ρ.ne' heos
  have hvisc : η (ρ x) (T x) = Real.sqrt P * η₀ (ρ x) / Real.sqrt (π₀ (ρ x)) := by
    rw [hsep.visc_sep (ρ x) (T x) hT_pos, hT_eq, Real.sqrt_div hP.le (π₀ (ρ x)),
      div_mul_eq_mul_div]
  have hω_div_deriv :
      HasDerivAt (fun y ↦ kineticField v J σ y / P) (((v x + J / σ) * dv) / P) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_kineticField hdv J σ).mul_const P⁻¹
  have hcomp :
      HasDerivAt (fun y ↦ H_ξ (kineticField v J σ y / P))
        (((Real.sqrt (2 * (kineticField v J σ x / P) * π₀ (ρ x)))⁻¹ * η₀ (ρ x)) *
          (((v x + J / σ) * dv) / P)) x := by
    have hcomp₀ := hH_deriv.comp x hω_div_deriv
    rwa [← hρ] at hcomp₀
  have h2ω_pos : 0 < 2 * kineticField v J σ x := by
    have : 0 < kineticField v J σ x := (div_pos_iff_of_pos_right hP).mp hz_pos
    linarith
  have hsqrt_eq :
      Real.sqrt (2 * (kineticField v J σ x / P) * π₀ (ρ x)) =
        Real.sqrt (2 * kineticField v J σ x) * Real.sqrt (π₀ (ρ x)) / Real.sqrt P := by
    have hrearr :
        2 * (kineticField v J σ x / P) * π₀ (ρ x) = (2 * kineticField v J σ x * π₀ (ρ x)) / P := by
      ring
    rw [hrearr, Real.sqrt_div (mul_nonneg h2ω_pos.le hπ₀_ρ.le) P,
      Real.sqrt_mul h2ω_pos.le (π₀ (ρ x))]
  have hshift : v x + J / σ = s * Real.sqrt (2 * kineticField v J σ x) :=
    velocity_shift_eq_sign_sqrt hs hpos
  have hsqrt2ω : Real.sqrt (2 * kineticField v J σ x) ≠ 0 := (Real.sqrt_pos.mpr h2ω_pos).ne'
  have hsqrtπ₀ : Real.sqrt (π₀ (ρ x)) ≠ 0 := (Real.sqrt_pos.mpr hπ₀_ρ).ne'
  have hsqrtP : Real.sqrt P ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
  have hderiv_val :
      ((Real.sqrt (2 * (kineticField v J σ x / P) * π₀ (ρ x)))⁻¹ * η₀ (ρ x)) *
          (((v x + J / σ) * dv) / P) =
        s * (σ / P) := by
    calc
      ((Real.sqrt (2 * (kineticField v J σ x / P) * π₀ (ρ x)))⁻¹ * η₀ (ρ x)) *
          (((v x + J / σ) * dv) / P)
        = ((Real.sqrt (2 * kineticField v J σ x) * Real.sqrt (π₀ (ρ x)) / Real.sqrt P)⁻¹ *
            η₀ (ρ x)) * (((s * Real.sqrt (2 * kineticField v J σ x)) * dv) / P) := by
          rw [hsqrt_eq, hshift]
      _ = s * ((Real.sqrt P * η₀ (ρ x) / Real.sqrt (π₀ (ρ x))) * dv / P) := by
          field_simp [hsqrt2ω, hsqrtπ₀, hsqrtP, hP.ne']
      _ = s * ((η (ρ x) (T x) * dv) / P) := by rw [← hvisc]
      _ = s * (σ / P) := by rw [hstress]
  rwa [hderiv_val] at hcomp

/-- Spatial master-surface scaling law for hard-particle separable fluids (line 155): on any
nonempty convex bulk interval `I₀ ⊆ I` of fixed velocity-shift sign `s ∈ {1, -1}`, there exists a
spatial shift `ζ : ℝ` such that `ω(x) = P * 𝒲_ξ(±(σ / P) x + ζ)` and the density and temperature
fields collapse onto the biparametric master surfaces `ℛ̄` and `P * 𝒯̄`. -/
theorem hardParticle_spatial_scaling
    {π η κ : ℝ → ℝ → ℝ} {π₀ η₀ κ₀ R H_ξ W_ξ : ℝ → ℝ}
    {I I₀ J_z : Set ℝ} {ρ v T : ℝ → ℝ} {P σ J ξ s : ℝ}
    (hconv : Convex ℝ I₀)
    (hI₀ : I₀.Nonempty)
    (hsub : I₀ ⊆ I)
    (hsys : IntegratedNSFSystem π η κ I ρ v T P σ J)
    (hP : 0 < P)
    (hsep : IsHardParticleSeparable π η κ π₀ η₀ κ₀)
    (hT_pos : ∀ x ∈ I₀, 0 < T x)
    (hρ : ∀ x ∈ I₀, ρ x = R (kineticField v J σ x / P + ξ))
    (hH_ξ : ∀ z ∈ J_z,
      0 < z ∧ 0 < π₀ (R (z + ξ)) ∧
        HasDerivAt H_ξ ((Real.sqrt (2 * z * π₀ (R (z + ξ))))⁻¹ * η₀ (R (z + ξ))) z)
    (hω_z : ∀ x ∈ I₀, kineticField v J σ x / P ∈ J_z)
    (hs : s = 1 ∨ s = -1)
    (hpos : ∀ x ∈ I₀, 0 < s * (v x + J / σ))
    (hW_ξ : ∀ z ∈ J_z, W_ξ (H_ξ z) = z) :
    ∃ ζ : ℝ, ∀ x ∈ I₀,
      kineticField v J σ x = P * W_ξ (s * (σ / P) * x + ζ) ∧
      ρ x = masterDensitySurface R (s * (σ / P) * x + ζ) (kineticField v J σ x / P + ξ) ∧
      T x = P * masterTemperatureSurface (fun r ↦ (π₀ r)⁻¹) R
        (s * (σ / P) * x + ζ) (kineticField v J σ x / P + ξ) := by
  have hzero :
      ∀ x ∈ I₀, HasDerivAt (fun y ↦ H_ξ (kineticField v J σ y / P) - s * (σ / P) * y) 0 x := by
    intro x hx
    have h1 := hardParticle_hasDerivAt_spatialPrimitive_comp
      hsys (hsub hx) hP hsep (hT_pos x hx) (hρ x hx) hH_ξ (hω_z x hx) hs (hpos x hx)
    have h2 : HasDerivAt (fun y ↦ s * (σ / P) * y) (s * (σ / P)) x := by
      simpa using (hasDerivAt_id x).const_mul (s * (σ / P))
    convert h1.sub h2 using 1
    ring
  obtain ⟨ζ, hζ⟩ := exists_const_on_convex_of_hasDerivAt_zero hconv hI₀ hzero
  refine ⟨ζ, fun x hx ↦ ?_⟩
  have hH_eq : H_ξ (kineticField v J σ x / P) = s * (σ / P) * x + ζ := by
    linarith [hζ x hx]
  have hω_div : kineticField v J σ x / P = W_ξ (s * (σ / P) * x + ζ) := by
    calc
      kineticField v J σ x / P = W_ξ (H_ξ (kineticField v J σ x / P)) :=
        (hW_ξ _ (hω_z x hx)).symm
      _ = W_ξ (s * (σ / P) * x + ζ) := by rw [hH_eq]
  have hω_eq : kineticField v J σ x = P * W_ξ (s * (σ / P) * x + ζ) := by
    calc
      kineticField v J σ x = (kineticField v J σ x / P) * P := (div_mul_cancel₀ _ hP.ne').symm
      _ = P * W_ξ (s * (σ / P) * x + ζ) := by
        rw [hω_div]
        ring
  have hπ₀_pos : 0 < π₀ (ρ x) := by
    rw [hρ x hx]
    exact (hH_ξ _ (hω_z x hx)).2.1
  have hT_eq : T x = P / π₀ (ρ x) := by
    have heos : T x * π₀ (ρ x) = P := by
      rw [← hsep.eos_sep (ρ x) (T x) (hT_pos x hx)]
      exact hsys.pressure_eq x (hsub hx)
    exact eq_div_of_mul_eq hπ₀_pos.ne' heos
  refine ⟨hω_eq, ?_, ?_⟩
  · rw [masterDensitySurface_apply]
    exact hρ x hx
  · rw [masterTemperatureSurface_apply, ← hρ x hx, hT_eq, div_eq_mul_inv]

/-- Composed master-curve evaluation of the hard-particle spatial scaling law: substituting
`ω(x) / P = 𝒲_ξ(±(σ / P) x + ζ)` into Eq. (8) gives
`ρ(x) = ℛ(𝒲_ξ(±(σ / P) x + ζ) + ξ)` and `T(x) = P * (π₀(ℛ(𝒲_ξ(±(σ / P) x + ζ) + ξ)))⁻¹`. -/
theorem hardParticle_spatial_masterCurve_form
    {π₀ R W_ξ : ℝ → ℝ} {ρ T v : ℝ → ℝ} {P σ J ξ ζ s x : ℝ}
    (hP : 0 < P)
    (hT : T x = P / π₀ (ρ x))
    (hρ : ρ x = R (kineticField v J σ x / P + ξ))
    (hω : kineticField v J σ x = P * W_ξ (s * (σ / P) * x + ζ)) :
    ρ x = R (W_ξ (s * (σ / P) * x + ζ) + ξ) ∧
      T x = P * (π₀ (R (W_ξ (s * (σ / P) * x + ζ) + ξ)))⁻¹ := by
  have hω_div : kineticField v J σ x / P = W_ξ (s * (σ / P) * x + ζ) := by
    rw [hω, mul_div_cancel_left₀ _ hP.ne']
  have hρ_eq : ρ x = R (W_ξ (s * (σ / P) * x + ζ) + ξ) := by
    rw [hρ, hω_div]
  refine ⟨hρ_eq, ?_⟩
  rw [hT, ← hρ_eq, div_eq_mul_inv]

/-! ### Inverse-Power-Law Fluids and Hard-Particle Limit (Line 155) -/

/-- Exact power-law isobaric temperature and density scaling for a `d`-dimensional
inverse-power-law fluid with pair potential `V(r) ∝ r ^ (-n)`: along an isobar `π(ρ, T) = P`,
setting `u := ρ * T ^ (-(d / n))` yields `T = (P / π̃(u)) ^ (n / (n + d))` and
`ρ = u * (P / π̃(u)) ^ (d / (n + d))`, which reduces identically to `T = P / π̃(ρ)` in the
`d / n = 0` hard-particle limit. -/
theorem ipl_isobaric_scaling
    {d n P T ρ : ℝ} {π η κ : ℝ → ℝ → ℝ} {π_tilde η_tilde κ_tilde : ℝ → ℝ}
    (hipl : IsIPLSeparable d n π η κ π_tilde η_tilde κ_tilde)
    (hP : 0 < P) (hT : 0 < T)
    (heos : π ρ T = P)
    (hπ_tilde : 0 < π_tilde (ρ * T ^ (-(d / n)))) :
    let u := ρ * T ^ (-(d / n))
    T = (P / π_tilde u) ^ (n / (n + d)) ∧
      ρ = u * (P / π_tilde u) ^ (d / (n + d)) ∧
      (T ^ (1 + (0 : ℝ)) * π_tilde (ρ * T ^ (-(0 : ℝ))) = P → T = P / π_tilde ρ) := by
  intro u
  have hd_pos : 0 < d := hipl.dim_pos
  have hn_pos : 0 < n := hipl.exp_pos
  have hnd_pos : 0 < n + d := add_pos hn_pos hd_pos
  have heos_u : T ^ (1 + d / n) * π_tilde u = P := by
    rw [← hipl.eos_ipl ρ T hT]
    exact heos
  have hT_pow : T ^ (1 + d / n) = P / π_tilde u :=
    eq_div_of_mul_eq hπ_tilde.ne' heos_u
  have hexp_T : (1 + d / n) * (n / (n + d)) = 1 := by
    field_simp [hn_pos.ne', hnd_pos.ne']
  have hT_eq : T = (P / π_tilde u) ^ (n / (n + d)) := by
    calc
      T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
      _ = T ^ ((1 + d / n) * (n / (n + d))) := by rw [hexp_T]
      _ = (T ^ (1 + d / n)) ^ (n / (n + d)) := Real.rpow_mul hT.le (1 + d / n) (n / (n + d))
      _ = (P / π_tilde u) ^ (n / (n + d)) := by rw [hT_pow]
  have hρ_eq : ρ = u * (P / π_tilde u) ^ (d / (n + d)) := by
    have hu_mul : u * T ^ (d / n) = ρ := by
      dsimp [u]
      rw [mul_assoc, ← Real.rpow_add hT (-(d / n)) (d / n), neg_add_cancel, Real.rpow_zero,
        mul_one]
    have hexp_ρ : (n / (n + d)) * (d / n) = d / (n + d) := by
      field_simp [hn_pos.ne', hnd_pos.ne']
    calc
      ρ = u * T ^ (d / n) := hu_mul.symm
      _ = u * ((P / π_tilde u) ^ (n / (n + d))) ^ (d / n) := by rw [hT_eq]
      _ = u * (P / π_tilde u) ^ ((n / (n + d)) * (d / n)) := by
        rw [← Real.rpow_mul (div_nonneg hP.le hπ_tilde.le)]
      _ = u * (P / π_tilde u) ^ (d / (n + d)) := by rw [hexp_ρ]
  refine ⟨hT_eq, hρ_eq, fun h0 ↦ ?_⟩
  rw [add_zero, Real.rpow_one, neg_zero, Real.rpow_zero, mul_one] at h0
  have hπ_ne : π_tilde ρ ≠ 0 := right_ne_zero_of_mul (h0.trans_ne hP.ne')
  exact eq_div_of_mul_eq hπ_ne h0

/-- Along an isobar `π(ρ, T) = P` of an inverse-power-law fluid, the thermal conductivity and
shear viscosity scale as `(P / π̃(u)) ^ ((n + 2 * d - 2) / (2 * (n + d)))` times `κ̃(u)` and
`η̃(u)`, respectively, where `u = ρ * T ^ (-(d / n))`. -/
theorem ipl_isobaric_transport_scaling
    {d n P T ρ : ℝ} {π η κ : ℝ → ℝ → ℝ} {π_tilde η_tilde κ_tilde : ℝ → ℝ}
    (hipl : IsIPLSeparable d n π η κ π_tilde η_tilde κ_tilde)
    (hP : 0 < P) (hT : 0 < T)
    (heos : π ρ T = P)
    (hπ_tilde : 0 < π_tilde (ρ * T ^ (-(d / n)))) :
    let u := ρ * T ^ (-(d / n))
    κ ρ T = (P / π_tilde u) ^ ((n + 2 * d - 2) / (2 * (n + d))) * κ_tilde u ∧
      η ρ T = (P / π_tilde u) ^ ((n + 2 * d - 2) / (2 * (n + d))) * η_tilde u := by
  intro u
  have hn_ne : n ≠ 0 := hipl.exp_pos.ne'
  have hnd_ne : n + d ≠ 0 := (add_pos hipl.exp_pos hipl.dim_pos).ne'
  have hT_eq : T = (P / π_tilde u) ^ (n / (n + d)) :=
    (ipl_isobaric_scaling hipl hP hT heos hπ_tilde).1
  have hexp :
      (n / (n + d)) * ((1 / 2 : ℝ) + (d - 1) / n) = (n + 2 * d - 2) / (2 * (n + d)) := by
    field_simp [hn_ne, hnd_ne]
    ring
  have hT_pow :
      T ^ ((1 / 2 : ℝ) + (d - 1) / n) =
        (P / π_tilde u) ^ ((n + 2 * d - 2) / (2 * (n + d))) := by
    rw [hT_eq, ← Real.rpow_mul (div_nonneg hP.le hπ_tilde.le), hexp]
  refine ⟨?_, ?_⟩
  · rw [hipl.cond_ipl ρ T hT, hT_pow]
  · rw [hipl.visc_ipl ρ T hT, hT_pow]

/-- Asymptotic hard-particle limit (`n → ∞`) of the inverse-power-law scaling exponents and
isobaric temperature formula: as `n → ∞`, `d / n → 0`, `(d - 1) / n → 0`, and
`(P / π̃(ρ * T ^ (-(d / n)))) ^ (n / (n + d)) → P / π̃(ρ)` whenever `π̃` is continuous at `ρ`
with `0 < π̃(ρ)`. -/
theorem ipl_isobaric_tendsto_hardParticle
    {d P T ρ : ℝ} {π_tilde : ℝ → ℝ}
    (hP : 0 < P) (hT : 0 < T)
    (hcont : ContinuousAt π_tilde ρ) (hπ_pos : 0 < π_tilde ρ) :
    Filter.Tendsto (fun n : ℝ ↦ d / n) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n : ℝ ↦ (d - 1) / n) Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun n : ℝ ↦ (P / π_tilde (ρ * T ^ (-(d / n)))) ^ (n / (n + d)))
        Filter.atTop (nhds (P / π_tilde ρ)) := by
  have hd_lim : Filter.Tendsto (fun n : ℝ ↦ d / n) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have hd1_lim : Filter.Tendsto (fun n : ℝ ↦ (d - 1) / n) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  refine ⟨hd_lim, hd1_lim, ?_⟩
  have hu_lim :
      Filter.Tendsto (fun n : ℝ ↦ ρ * T ^ (-(d / n))) Filter.atTop (nhds ρ) := by
    have hpow :
        Filter.Tendsto (fun n : ℝ ↦ T ^ (-(d / n))) Filter.atTop (nhds (T ^ (-(0 : ℝ)))) :=
      (Real.continuousAt_const_rpow hT.ne').tendsto.comp hd_lim.neg
    simpa [neg_zero, Real.rpow_zero, mul_one] using tendsto_const_nhds.mul hpow
  have hbase_lim :
      Filter.Tendsto (fun n : ℝ ↦ P / π_tilde (ρ * T ^ (-(d / n))))
        Filter.atTop (nhds (P / π_tilde ρ)) :=
    tendsto_const_nhds.div (hcont.tendsto.comp hu_lim) hπ_pos.ne'
  have hexp_lim : Filter.Tendsto (fun n : ℝ ↦ n / (n + d)) Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun n : ℝ ↦ 1 + d / n) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hd_lim
    rw [add_zero] at hinv
    have hrec : Filter.Tendsto (fun n : ℝ ↦ (1 + d / n)⁻¹) Filter.atTop (nhds 1) := by
      simpa using hinv.inv₀ one_ne_zero
    refine hrec.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (max 0 (-d))] with n hn
    have hn_pos : 0 < n := lt_of_le_of_lt (le_max_left 0 (-d)) hn
    have hnd_pos : 0 < n + d := by
      have : -d < n := lt_of_le_of_lt (le_max_right 0 (-d)) hn
      linarith
    field_simp [hn_pos.ne', hnd_pos.ne']
  have hbase_pos : 0 < P / π_tilde ρ := div_pos hP hπ_pos
  simpa [Real.rpow_one] using hbase_lim.rpow hexp_lim (Or.inl hbase_pos.ne')

end

end

end Papers.arxiv_2512_13205
