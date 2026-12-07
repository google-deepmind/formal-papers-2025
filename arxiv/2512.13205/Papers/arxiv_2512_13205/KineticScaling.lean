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
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Kinetic Field Scaling Laws for Stationary Uniaxial NSF Flows

Formalization of the velocity-variable reduction and kinetic-field master-curve scaling laws for
stationary uniaxial compressible Navier-Stokes-Fourier (NSF) flows:

- Derivative and algebraic identities for the local kinetic field
  `ω(x) = (1 / 2) * (v(x) + J / σ) ^ 2`.
- Velocity-variable differential equation `𝒢'_P(ρ) ∂_v ρ = ∂_v 𝒢_P(ρ) = v + J / σ`
  (Eq. (4)).
- Spatial conservation law `𝒢_P(ρ(x)) = ω(x) + ξ` along any nonempty convex interval `I` and the
  resulting master-curve collapse `ρ(x) = ℛ_P(ω(x) + ξ)`, `T(x) = 𝒯_P(ω(x) + ξ)`
  (Eq. (5)).
- Strict monotonicity and invertibility criteria for the isobaric density primitive `𝒢_P` under
  positivity of the transport coefficients and definite sign of `τ'_P(ρ)`.

## Main declarations

- `Papers.arxiv_2512_13205.hasDerivAt_kineticField`: derivative
  `ω'(x) = (v(x) + J / σ) * v'(x)`.
- `Papers.arxiv_2512_13205.hasDerivAt_isobaricPrimitive_comp_rho`: equality of spatial
  derivatives `(𝒢_P ∘ ρ)'(x) = (v(x) + J / σ) * v'(x)` for integrated NSF solutions.
- `Papers.arxiv_2512_13205.hasDerivAt_isobaricPrimitive_wrt_velocity`: velocity-parameterized
  ODE `∂_v 𝒢_P(ρ(x(v))) = v + J / σ` (Eq. (4)).
- `Papers.arxiv_2512_13205.isobaricPrimitive_eq_kineticField_add_shift`: existence of a shift
  `ξ : ℝ` such that `𝒢_P(ρ(x)) = ω(x) + ξ` on `I`.
- `Papers.arxiv_2512_13205.density_temperature_kinetic_scaling`: master-curve representation
  `ρ(x) = ℛ_P(ω(x) + ξ)` and `T(x) = 𝒯_P(ω(x) + ξ)` (Eq. (5)).
- `Papers.arxiv_2512_13205.isobaricPrimitive_strictMonoOn_of_pos_neg` and
  `Papers.arxiv_2512_13205.isobaricPrimitive_strictAntiOn_of_pos_pos`: strict monotonicity and
  global left-invertibility of `𝒢_P` on convex density domains.

## Source correspondence

- `NSF-scaling-submitted-arXiv.tex` (`arXiv:2512.13205v1`), lines 126-137, Eqs. (4) and (5).
-/

namespace Papers.arxiv_2512_13205

noncomputable section

public section

/-- Nonnegativity of the local kinetic field `ω(x) = (1 / 2) * (v(x) + J / σ) ^ 2`. -/
lemma kineticField_nonneg (v : ℝ → ℝ) (J σ x : ℝ) : 0 ≤ kineticField v J σ x := by
  rw [kineticField_apply]
  positivity

/-- Identity `2 * ω(x) = (v(x) + J / σ) ^ 2`. -/
lemma two_mul_kineticField (v : ℝ → ℝ) (J σ x : ℝ) :
    2 * kineticField v J σ x = (v x + J / σ) ^ 2 := by
  rw [kineticField_apply]
  ring

/-- Vanishing characterization `ω(x) = 0 ↔ v(x) + J / σ = 0`. -/
lemma kineticField_eq_zero_iff (v : ℝ → ℝ) (J σ x : ℝ) :
    kineticField v J σ x = 0 ↔ v x + J / σ = 0 := by
  rw [kineticField_apply]
  constructor
  · intro h
    have hsq : (v x + J / σ) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq
  · intro h
    rw [h]
    ring

/-- Spatial derivative of the local kinetic field `ω(x) = (1 / 2) * (v(x) + J / σ) ^ 2`:
`ω'(x) = (v(x) + J / σ) * v'(x)`. -/
theorem hasDerivAt_kineticField
    {v : ℝ → ℝ} {dv x : ℝ} (hv : HasDerivAt v dv x) (J σ : ℝ) :
    HasDerivAt (kineticField v J σ) ((v x + J / σ) * dv) x := by
  rw [kineticField_def]
  have hv_shift : HasDerivAt (fun y ↦ v y + J / σ) dv x := hv.add_const (J / σ)
  convert (hv_shift.pow 2).const_mul (1 / 2 : ℝ) using 1
  simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
  ring

/-- Chain-rule derivative of the composite `y ↦ 𝒢_P(ρ(y))` for an isobaric density primitive
`𝒢_P` satisfying `𝒢'_P(ρ) = -κ_P(ρ) * τ'_P(ρ) / η_P(ρ)`. -/
lemma hasDerivAt_isobaricPrimitive_comp
    {κ_P η_P dτ_P G_P ρ : ℝ → ℝ} {J_ρ : Set ℝ} {dρ x : ℝ}
    (hG : IsIsobaricDensityPrimitive κ_P η_P dτ_P J_ρ G_P)
    (hxJ : ρ x ∈ J_ρ) (hρ : HasDerivAt ρ dρ x) :
    HasDerivAt (fun y ↦ G_P (ρ y))
      ((-(κ_P (ρ x) * dτ_P (ρ x)) / η_P (ρ x)) * dρ) x :=
  (hG (ρ x) hxJ).2.comp x hρ

/-- Along an integrated stationary uniaxial NSF flow with `σ ≠ 0` and isobaric temperature
relation `T(y) = τ_P(ρ(y))` on `I`, the composite `y ↦ 𝒢_P(ρ(y))` has the same spatial
derivative `(v(x) + J / σ) * v'(x)` as the kinetic field `ω(x)`, so `𝒢_P ∘ ρ - ω` has zero
derivative at `x`. -/
theorem hasDerivAt_isobaricPrimitive_comp_rho
    {π η κ : ℝ → ℝ → ℝ} {I J_ρ : Set ℝ} {ρ v T τ_P dτ_P G_P : ℝ → ℝ}
    {P σ J dρ dv x : ℝ}
    (hNSF : IntegratedNSFSystem π η κ I ρ v T P σ J) (hσ : σ ≠ 0)
    (hx : x ∈ I) (hx_diff : UniqueDiffWithinAt ℝ I x)
    (hT : ∀ y ∈ I, T y = τ_P (ρ y))
    (hρ : HasDerivAt ρ dρ x) (hv : HasDerivAt v dv x)
    (hτ : HasDerivAt τ_P (dτ_P (ρ x)) (ρ x))
    (hG : IsIsobaricDensityPrimitive
      (isobaricConductivity κ τ_P) (isobaricViscosity η τ_P) dτ_P J_ρ G_P)
    (hxJ : ρ x ∈ J_ρ) :
    HasDerivAt (fun y ↦ G_P (ρ y)) ((v x + J / σ) * dv) x ∧
      HasDerivAt (fun y ↦ G_P (ρ y) - kineticField v J σ y) 0 x := by
  obtain ⟨dv₀, hv₀, h_shear₀⟩ := hNSF.shear_stress_eq x hx
  have hdv_eq : dv = dv₀ := hv.unique hv₀
  have h_shear : isobaricViscosity η τ_P (ρ x) * dv = σ := by
    rw [isobaricViscosity_apply, ← hT x hx, hdv_eq]
    exact h_shear₀
  have hdv_ne : dv ≠ 0 := right_ne_zero_of_mul (h_shear.trans_ne hσ)
  obtain ⟨dT₀, hdT₀, h_heat₀⟩ := hNSF.heat_flux_eq x hx
  have hT_comp : HasDerivAt (fun y ↦ τ_P (ρ y)) (dτ_P (ρ x) * dρ) x := hτ.comp x hρ
  have hdT_eq : dT₀ = dτ_P (ρ x) * dρ := by
    have hdT_within : HasDerivWithinAt (fun y ↦ τ_P (ρ y)) dT₀ I x :=
      hdT₀.hasDerivWithinAt.congr (fun y hy ↦ (hT y hy).symm) (hT x hx).symm
    exact hx_diff.eq_deriv I hdT_within hT_comp.hasDerivWithinAt
  have h_heat :
      -(isobaricConductivity κ τ_P (ρ x) * (dτ_P (ρ x) * dρ)) = J + σ * v x := by
    rw [isobaricConductivity_apply, ← hT x hx, ← hdT_eq]
    exact h_heat₀
  have hη_ne : isobaricViscosity η τ_P (ρ x) ≠ 0 := (hG (ρ x) hxJ).1
  have hGρ := hasDerivAt_isobaricPrimitive_comp hG hxJ hρ
  have hderiv_eq :
      (-(isobaricConductivity κ τ_P (ρ x) * dτ_P (ρ x)) /
        isobaricViscosity η τ_P (ρ x)) * dρ = (v x + J / σ) * dv := by
    set κP := isobaricConductivity κ τ_P (ρ x)
    set ηP := isobaricViscosity η τ_P (ρ x)
    set τ' := dτ_P (ρ x)
    have h1 : -(κP * τ') * dρ = J + σ * v x := by
      calc
        -(κP * τ') * dρ = -(κP * (τ' * dρ)) := by ring
        _ = J + σ * v x := h_heat
    calc
      (-(κP * τ') / ηP) * dρ = (-(κP * τ') * dρ) / ηP := by ring
      _ = (J + σ * v x) / ηP := by rw [h1]
      _ = (J + (ηP * dv) * v x) / ηP := by rw [← h_shear]
      _ = v x * dv + (J / (ηP * dv)) * dv := by field_simp [hη_ne, hdv_ne]; ring
      _ = (v x + J / σ) * dv := by rw [h_shear]; ring
  have hGρ_vel : HasDerivAt (fun y ↦ G_P (ρ y)) ((v x + J / σ) * dv) x := by
    rwa [hderiv_eq] at hGρ
  refine ⟨hGρ_vel, ?_⟩
  have hω := hasDerivAt_kineticField hv J σ
  convert hGρ_vel.sub hω using 1
  ring

/-- Velocity-variable differential equation (Eq. (4)): using a local inverse `x_v` of
the monotonic velocity profile `v` near `u` (so `ρ_v(u) := ρ(x_v(u))`), the isobaric density
primitive satisfies `∂_v 𝒢_P(ρ_v(u)) = u + J / σ` and
`-(κ_P(ρ_v(u)) * τ'_P(ρ_v(u)) / η_P(ρ_v(u))) * ∂_v ρ_v(u) = u + J / σ`. -/
theorem hasDerivAt_isobaricPrimitive_wrt_velocity
    {π η κ : ℝ → ℝ → ℝ} {I J_ρ : Set ℝ} {ρ v T τ_P dτ_P G_P x_v : ℝ → ℝ}
    {P σ J dv u : ℝ}
    (hNSF : IntegratedNSFSystem π η κ I ρ v T P σ J) (hσ : σ ≠ 0)
    (hT : ∀ y ∈ I, T y = τ_P (ρ y))
    (hx_cont : ContinuousAt x_v u)
    (hv : HasDerivAt v dv (x_v u)) (hdv : dv ≠ 0)
    (h_inv : ∀ᶠ y in nhds u, v (x_v y) = y)
    (hxu : x_v u ∈ I) (hxu_diff : UniqueDiffWithinAt ℝ I (x_v u))
    {dρ : ℝ} (hρ : HasDerivAt ρ dρ (x_v u))
    (hτ : HasDerivAt τ_P (dτ_P (ρ (x_v u))) (ρ (x_v u)))
    (hG : IsIsobaricDensityPrimitive
      (isobaricConductivity κ τ_P) (isobaricViscosity η τ_P) dτ_P J_ρ G_P)
    (hxuJ : ρ (x_v u) ∈ J_ρ) :
    HasDerivAt (fun y ↦ G_P (ρ (x_v y))) (u + J / σ) u ∧
      ∀ {dρ_v : ℝ}, HasDerivAt (fun y ↦ ρ (x_v y)) dρ_v u →
        (-(isobaricConductivity κ τ_P (ρ (x_v u)) * dτ_P (ρ (x_v u))) /
          isobaricViscosity η τ_P (ρ (x_v u))) * dρ_v = u + J / σ := by
  have hx_v : HasDerivAt x_v dv⁻¹ u :=
    hv.of_local_left_inverse hx_cont hdv h_inv
  have hv_u : v (x_v u) = u := h_inv.self_of_nhds
  have hGρ :=
    (hasDerivAt_isobaricPrimitive_comp_rho
      hNSF hσ hxu hxu_diff hT hρ hv hτ hG hxuJ).1
  have hG_comp_v :
      HasDerivAt (fun y ↦ G_P (ρ (x_v y))) (((v (x_v u) + J / σ) * dv) * dv⁻¹) u :=
    hGρ.comp u hx_v
  have hG_vel : HasDerivAt (fun y ↦ G_P (ρ (x_v y))) (u + J / σ) u := by
    have hval : ((v (x_v u) + J / σ) * dv) * dv⁻¹ = u + J / σ := by
      rw [hv_u]
      field_simp [hdv]
    rwa [hval] at hG_comp_v
  refine ⟨hG_vel, ?_⟩
  intro dρ_v hρ_v
  have hG_chain :
      HasDerivAt (fun y ↦ G_P (ρ (x_v y)))
        ((-(isobaricConductivity κ τ_P (ρ (x_v u)) * dτ_P (ρ (x_v u))) /
          isobaricViscosity η τ_P (ρ (x_v u))) * dρ_v) u :=
    hasDerivAt_isobaricPrimitive_comp hG hxuJ hρ_v
  exact hG_chain.unique hG_vel

/-- Integrated kinetic scaling relation along a nonempty convex interval `I`: there exists a
constant shift `ξ : ℝ` such that `𝒢_P(ρ(x)) = ω(x) + ξ` for every `x ∈ I`. -/
theorem isobaricPrimitive_eq_kineticField_add_shift
    {π η κ : ℝ → ℝ → ℝ} {I J_ρ : Set ℝ} {ρ v T τ_P dτ_P G_P : ℝ → ℝ}
    {P σ J : ℝ}
    (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    (hNSF : IntegratedNSFSystem π η κ I ρ v T P σ J) (hσ : σ ≠ 0)
    (hT : ∀ x ∈ I, T x = τ_P (ρ x))
    (hρ_diff : ∀ x ∈ I, DifferentiableAt ℝ ρ x)
    (hτ : IsIsobaricTemperature π P J_ρ τ_P dτ_P)
    (hG : IsIsobaricDensityPrimitive
      (isobaricConductivity κ τ_P) (isobaricViscosity η τ_P) dτ_P J_ρ G_P)
    (hρJ : ∀ x ∈ I, ρ x ∈ J_ρ) :
    ∃ ξ : ℝ, ∀ x ∈ I, G_P (ρ x) = kineticField v J σ x + ξ := by
  obtain ⟨x₀, hx₀⟩ := hI_ne
  refine ⟨G_P (ρ x₀) - kineticField v J σ x₀, ?_⟩
  rcases I.subsingleton_or_nontrivial with hI_sub | hI_nt
  · intro x hx
    rw [hI_sub hx hx₀]
    ring
  · have hI_int : (interior I).Nonempty := by
      obtain ⟨a, ha, b, hb, hab⟩ := hI_nt
      rcases hab.lt_or_gt with hlt | hgt
      · refine ⟨(a + b) / 2, isOpen_Ioo.subset_interior_iff.mpr
          (Set.Ioo_subset_Icc_self.trans (hI_conv.ordConnected.out ha hb)) ?_⟩
        exact ⟨by linarith, by linarith⟩
      · refine ⟨(b + a) / 2, isOpen_Ioo.subset_interior_iff.mpr
          (Set.Ioo_subset_Icc_self.trans (hI_conv.ordConnected.out hb ha)) ?_⟩
        exact ⟨by linarith, by linarith⟩
    have hI_ud : UniqueDiffOn ℝ I := uniqueDiffOn_convex hI_conv hI_int
    have h_zero : ∀ x ∈ I, HasDerivWithinAt (fun y ↦ G_P (ρ y) - kineticField v J σ y) 0 I x := by
      intro x hx
      obtain ⟨dv, hv, _⟩ := hNSF.shear_stress_eq x hx
      have h_diff :=
        (hasDerivAt_isobaricPrimitive_comp_rho
          hNSF hσ hx (hI_ud x hx) hT (hρ_diff x hx).hasDerivAt hv
          (hτ.hasDeriv (ρ x) (hρJ x hx)) hG (hρJ x hx)).2
      exact h_diff.hasDerivWithinAt
    intro x hx
    have hxy :
        G_P (ρ x) - kineticField v J σ x = G_P (ρ x₀) - kineticField v J σ x₀ :=
      Convex.is_const_of_fderivWithin_eq_zero hI_conv
        (fun z hz ↦ (h_zero z hz).differentiableWithinAt)
        (fun z hz ↦ by
          rw [(h_zero z hz).hasFDerivWithinAt.fderivWithin (hI_ud z hz)]
          simp)
        hx hx₀
    linarith

/-- Master-curve scaling law (Eq. (5)): if `ℛ_P` is a left-inverse of `𝒢_P` on
`J_ρ`, then there exists a single shift `ξ : ℝ` such that for all `x ∈ I`,
`ρ(x) = ℛ_P(ω(x) + ξ)` and `T(x) = 𝒯_P(ω(x) + ξ)`. -/
theorem density_temperature_kinetic_scaling
    {π η κ : ℝ → ℝ → ℝ} {I J_ρ : Set ℝ} {ρ v T τ_P dτ_P G_P R_P : ℝ → ℝ}
    {P σ J : ℝ}
    (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    (hNSF : IntegratedNSFSystem π η κ I ρ v T P σ J) (hσ : σ ≠ 0)
    (hT : ∀ x ∈ I, T x = τ_P (ρ x))
    (hρ_diff : ∀ x ∈ I, DifferentiableAt ℝ ρ x)
    (hτ : IsIsobaricTemperature π P J_ρ τ_P dτ_P)
    (hG : IsIsobaricDensityPrimitive
      (isobaricConductivity κ τ_P) (isobaricViscosity η τ_P) dτ_P J_ρ G_P)
    (hρJ : ∀ x ∈ I, ρ x ∈ J_ρ)
    (hR : ∀ r ∈ J_ρ, R_P (G_P r) = r) :
    ∃ ξ : ℝ, ∀ x ∈ I,
      ρ x = R_P (kineticField v J σ x + ξ) ∧
        T x = masterTemperatureCurve τ_P R_P (kineticField v J σ x + ξ) := by
  obtain ⟨ξ, hξ⟩ :=
    isobaricPrimitive_eq_kineticField_add_shift
      hI_conv hI_ne hNSF hσ hT hρ_diff hτ hG hρJ
  refine ⟨ξ, fun x hx ↦ ?_⟩
  have hρ_eq : ρ x = R_P (kineticField v J σ x + ξ) := by
    calc
      ρ x = R_P (G_P (ρ x)) := (hR (ρ x) (hρJ x hx)).symm
      _ = R_P (kineticField v J σ x + ξ) := by rw [hξ x hx]
  refine ⟨hρ_eq, ?_⟩
  rw [masterTemperatureCurve_apply, ← hρ_eq, hT x hx]

/-- Uniqueness of the kinetic-field shift `ξ` whenever `𝒢_P(ρ(x)) = ω(x) + ξ` holds on a
nonempty domain `I`. -/
lemma kineticField_shift_unique
    {I : Set ℝ} {ρ v G_P : ℝ → ℝ} {σ J ξ₁ ξ₂ : ℝ}
    (hI_ne : I.Nonempty)
    (h₁ : ∀ x ∈ I, G_P (ρ x) = kineticField v J σ x + ξ₁)
    (h₂ : ∀ x ∈ I, G_P (ρ x) = kineticField v J σ x + ξ₂) :
    ξ₁ = ξ₂ := by
  obtain ⟨x₀, hx₀⟩ := hI_ne
  linarith [h₁ x₀ hx₀, h₂ x₀ hx₀]

/-- The master curves `(ℛ_P, 𝒯_P)` automatically satisfy the isobaric equation of state
`π(ℛ_P(u), 𝒯_P(u)) = P` whenever `ℛ_P(u) ∈ J_ρ`. -/
lemma masterTemperatureCurve_eos
    {π : ℝ → ℝ → ℝ} {P : ℝ} {J_ρ : Set ℝ} {τ_P dτ_P R_P : ℝ → ℝ}
    (hτ : IsIsobaricTemperature π P J_ρ τ_P dτ_P) {u : ℝ} (hu : R_P u ∈ J_ρ) :
    π (R_P u) (masterTemperatureCurve τ_P R_P u) = P := by
  rw [masterTemperatureCurve_apply]
  exact hτ.eos_inv (R_P u) hu

/-- Sufficient condition for `𝒢_P` to be strictly increasing on a convex density domain `J_ρ`:
if `κ_P(r) > 0`, `η_P(r) > 0`, and `τ'_P(r) < 0` on `J_ρ` (thermal expansion along an isobar),
then `𝒢'_P(r) = -κ_P(r) * τ'_P(r) / η_P(r) > 0` and `StrictMonoOn 𝒢_P J_ρ`. -/
theorem isobaricPrimitive_strictMonoOn_of_pos_neg
    {κ_P η_P dτ_P G_P : ℝ → ℝ} {J_ρ : Set ℝ}
    (hJ_conv : Convex ℝ J_ρ)
    (hG : IsIsobaricDensityPrimitive κ_P η_P dτ_P J_ρ G_P)
    (hκ : ∀ r ∈ J_ρ, 0 < κ_P r)
    (hη : ∀ r ∈ J_ρ, 0 < η_P r)
    (hdτ : ∀ r ∈ J_ρ, dτ_P r < 0) :
    StrictMonoOn G_P J_ρ := by
  refine strictMonoOn_of_deriv_pos hJ_conv ?_ ?_
  · intro r hr
    exact (hG r hr).2.continuousAt.continuousWithinAt
  · intro r hr
    have hrJ : r ∈ J_ρ := interior_subset hr
    rw [(hG r hrJ).2.deriv]
    have hnum : 0 < -(κ_P r * dτ_P r) :=
      neg_pos.mpr (mul_neg_of_pos_of_neg (hκ r hrJ) (hdτ r hrJ))
    exact div_pos hnum (hη r hrJ)

/-- Sufficient condition for `𝒢_P` to be strictly decreasing on a convex density domain `J_ρ`:
if `κ_P(r) > 0`, `η_P(r) > 0`, and `τ'_P(r) > 0` on `J_ρ`, then
`𝒢'_P(r) = -κ_P(r) * τ'_P(r) / η_P(r) < 0` and `StrictAntiOn 𝒢_P J_ρ`. -/
theorem isobaricPrimitive_strictAntiOn_of_pos_pos
    {κ_P η_P dτ_P G_P : ℝ → ℝ} {J_ρ : Set ℝ}
    (hJ_conv : Convex ℝ J_ρ)
    (hG : IsIsobaricDensityPrimitive κ_P η_P dτ_P J_ρ G_P)
    (hκ : ∀ r ∈ J_ρ, 0 < κ_P r)
    (hη : ∀ r ∈ J_ρ, 0 < η_P r)
    (hdτ : ∀ r ∈ J_ρ, 0 < dτ_P r) :
    StrictAntiOn G_P J_ρ := by
  refine strictAntiOn_of_deriv_neg hJ_conv ?_ ?_
  · intro r hr
    exact (hG r hr).2.continuousAt.continuousWithinAt
  · intro r hr
    have hrJ : r ∈ J_ρ := interior_subset hr
    rw [(hG r hrJ).2.deriv]
    have hnum : -(κ_P r * dτ_P r) < 0 := neg_lt_zero.mpr (mul_pos (hκ r hrJ) (hdτ r hrJ))
    exact div_neg_of_neg_of_pos hnum (hη r hrJ)

/-- Any function injective on `J_ρ` admits a global left-inverse `ℛ_P : ℝ → ℝ` on `J_ρ`. -/
lemma exists_leftInverse_of_injOn
    {G_P : ℝ → ℝ} {J_ρ : Set ℝ} (hInj : Set.InjOn G_P J_ρ) :
    ∃ R_P : ℝ → ℝ, ∀ r ∈ J_ρ, R_P (G_P r) = r := by
  classical
  let R_P : ℝ → ℝ := fun u ↦ if h : ∃ r ∈ J_ρ, G_P r = u then h.choose else 0
  refine ⟨R_P, fun r hr ↦ ?_⟩
  have h : ∃ r' ∈ J_ρ, G_P r' = G_P r := ⟨r, hr, rfl⟩
  have hR_eq : R_P (G_P r) = h.choose := by simp [R_P, h]
  rw [hR_eq]
  exact hInj h.choose_spec.1 hr h.choose_spec.2

/-- Existence of a global left-inverse `ℛ_P` of `𝒢_P` on `J_ρ` when `κ_P > 0`, `η_P > 0`, and
`τ'_P < 0` on convex `J_ρ`. -/
theorem exists_leftInverse_isobaricPrimitive_of_pos_neg
    {κ_P η_P dτ_P G_P : ℝ → ℝ} {J_ρ : Set ℝ}
    (hJ_conv : Convex ℝ J_ρ)
    (hG : IsIsobaricDensityPrimitive κ_P η_P dτ_P J_ρ G_P)
    (hκ : ∀ r ∈ J_ρ, 0 < κ_P r)
    (hη : ∀ r ∈ J_ρ, 0 < η_P r)
    (hdτ : ∀ r ∈ J_ρ, dτ_P r < 0) :
    ∃ R_P : ℝ → ℝ, ∀ r ∈ J_ρ, R_P (G_P r) = r :=
  exists_leftInverse_of_injOn
    (isobaricPrimitive_strictMonoOn_of_pos_neg hJ_conv hG hκ hη hdτ).injOn

/-- Existence of a global left-inverse `ℛ_P` of `𝒢_P` on `J_ρ` when `κ_P > 0`, `η_P > 0`, and
`τ'_P > 0` on convex `J_ρ`. -/
theorem exists_leftInverse_isobaricPrimitive_of_pos_pos
    {κ_P η_P dτ_P G_P : ℝ → ℝ} {J_ρ : Set ℝ}
    (hJ_conv : Convex ℝ J_ρ)
    (hG : IsIsobaricDensityPrimitive κ_P η_P dτ_P J_ρ G_P)
    (hκ : ∀ r ∈ J_ρ, 0 < κ_P r)
    (hη : ∀ r ∈ J_ρ, 0 < η_P r)
    (hdτ : ∀ r ∈ J_ρ, 0 < dτ_P r) :
    ∃ R_P : ℝ → ℝ, ∀ r ∈ J_ρ, R_P (G_P r) = r :=
  exists_leftInverse_of_injOn
    (isobaricPrimitive_strictAntiOn_of_pos_pos hJ_conv hG hκ hη hdτ).injOn

end

end

end Papers.arxiv_2512_13205
