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
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# First Integrals and Monotonicity of Stationary Uniaxial NSF Flows

Integration of the stationary uniaxial compressible Navier-Stokes-Fourier (NSF) equations into
first-order conservation laws for pressure `P`, shear stress `σ`, and heat current `J`, together
with equivalence between nonzero shear stress and boundary velocity difference, strict monotonicity
of the transverse velocity profile, and sign constancy of the shifted velocity `v(x) + J / σ`.

## Main declarations

- `Papers.arxiv_2512_13205.stationaryNSFSystem_implies_integrated`: integrating the
  divergence-form stationary NSF equations on a nonempty convex set yields first integrals
  `(P, σ, J)`.
- `Papers.arxiv_2512_13205.integrated_implies_stationaryNSFSystem`: differentiating the integrated
  first-order NSF system on an open set recovers the divergence-form stationary NSF system.
- `Papers.arxiv_2512_13205.shearStress_ne_zero_iff_boundaryVelocity_ne`: under wall boundary
  conditions on `[0, 1]` and positive shear viscosity, `σ ≠ 0 ↔ v₀ ≠ v₁`.
- `Papers.arxiv_2512_13205.velocity_strictMonoOn_of_shearStress_pos` and
  `Papers.arxiv_2512_13205.velocity_strictAntiOn_of_shearStress_neg`: strict monotonicity of `v`
  when `σ > 0` or `σ < 0` and `η > 0`.
- `Papers.arxiv_2512_13205.velocity_shift_eq_zero_iff_tempDeriv_eq_zero` and
  `Papers.arxiv_2512_13205.velocity_shift_ne_zero_const_sign`: characterization of zeros of
  `v(x) + J / σ` via temperature extrema and sign constancy on convex subintervals.

## Source correspondence

- `NSF-scaling-submitted-arXiv.tex` (`arXiv:2512.13205v1`), lines 120-127, Eqs. (1)-(3).
-/

namespace Papers.arxiv_2512_13205

public section

/-- A function with zero derivative at every point of a nonempty convex set `I ⊆ ℝ` is constant
on `I`. -/
private lemma exists_const_of_hasDerivAt_zero
    {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) {f : ℝ → ℝ}
    (hf : ∀ x ∈ I, HasDerivAt f 0 x) :
    ∃ c : ℝ, ∀ x ∈ I, f x = c := by
  obtain ⟨x₀, hx₀⟩ := hI_ne
  refine ⟨f x₀, fun x hx ↦ ?_⟩
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · have hsub : Set.Icc x x₀ ⊆ I := hI_conv.ordConnected.out hx hx₀
    have hcont : ContinuousOn f (Set.Icc x x₀) :=
      fun y hy ↦ (hf y (hsub hy)).continuousAt.continuousWithinAt
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ (0 : ℝ)) hlt hcont
      (fun y hy ↦ hf y (hsub (Set.Ioo_subset_Icc_self hy)))
    have hsub_ne : x₀ - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hdiff : f x₀ - f x = 0 := by
      rw [eq_comm, div_eq_iff hsub_ne, zero_mul] at hc
      exact hc
    linarith
  · rfl
  · have hsub : Set.Icc x₀ x ⊆ I := hI_conv.ordConnected.out hx₀ hx
    have hcont : ContinuousOn f (Set.Icc x₀ x) :=
      fun y hy ↦ (hf y (hsub hy)).continuousAt.continuousWithinAt
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ (0 : ℝ)) hgt hcont
      (fun y hy ↦ hf y (hsub (Set.Ioo_subset_Icc_self hy)))
    have hsub_ne : x - x₀ ≠ 0 := sub_ne_zero.mpr hgt.ne'
    have hdiff : f x - f x₀ = 0 := by
      rw [eq_comm, div_eq_iff hsub_ne, zero_mul] at hc
      exact hc
    linarith

/-- Continuity of the velocity profile on `I` implied by the integrated shear-stress law. -/
private lemma continuousOn_velocity_of_integrated
    {π η κ : ℝ → ℝ → ℝ} {I : Set ℝ} {ρ v T : ℝ → ℝ} {P σ J : ℝ}
    (hInt : IntegratedNSFSystem π η κ I ρ v T P σ J) :
    ContinuousOn v I := by
  intro x hx
  obtain ⟨dv, hdv, -⟩ := hInt.shear_stress_eq x hx
  exact hdv.continuousAt.continuousWithinAt

/-- Restrict an integrated stationary NSF system to any subset `I₀ ⊆ I`. -/
theorem IntegratedNSFSystem.mono
    {π η κ : ℝ → ℝ → ℝ} {I I₀ : Set ℝ} {ρ v T : ℝ → ℝ} {P σ J : ℝ}
    (hInt : IntegratedNSFSystem π η κ I ρ v T P σ J) (hsub : I₀ ⊆ I) :
    IntegratedNSFSystem π η κ I₀ ρ v T P σ J where
  pressure_eq _ hx := hInt.pressure_eq _ (hsub hx)
  shear_stress_eq _ hx := hInt.shear_stress_eq _ (hsub hx)
  heat_flux_eq _ hx := hInt.heat_flux_eq _ (hsub hx)

/-- Integrating the divergence-form stationary uniaxial NSF equations on a nonempty convex
interval `I ⊆ ℝ` yields constant first integrals `(P, σ, J)` for pressure, shear stress, and
heat current. -/
theorem stationaryNSFSystem_implies_integrated
    {π η κ : ℝ → ℝ → ℝ} {I : Set ℝ} {ρ v T : ℝ → ℝ}
    (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    (hNSF : StationaryNSFSystem π η κ I ρ v T) :
    ∃ P σ J, IntegratedNSFSystem π η κ I ρ v T P σ J := by
  obtain ⟨P, hP⟩ := exists_const_of_hasDerivAt_zero hI_conv hI_ne hNSF.pressure_balance
  obtain ⟨dv, hdv, hmom⟩ := hNSF.momentum_balance
  obtain ⟨σ, hσ⟩ := exists_const_of_hasDerivAt_zero hI_conv hI_ne hmom
  obtain ⟨dv_e, dT, hdv_e, hdT, henergy⟩ := hNSF.energy_balance
  have hcomb_deriv : ∀ x ∈ I, HasDerivAt (fun y ↦ κ (ρ y) (T y) * dT y + σ * v y) 0 x := by
    intro x hx
    have hdv_eq : dv_e x = dv x := (hdv_e x hx).unique (hdv x hx)
    have hsum := (henergy x hx).fun_add ((hdv x hx).const_mul σ)
    have hzero : -(η (ρ x) (T x) * dv_e x ^ 2) + σ * dv x = 0 := by
      rw [hdv_eq, sq, ← mul_assoc, hσ x hx]
      ring
    exact hsum.congr_deriv hzero
  obtain ⟨c, hc⟩ := exists_const_of_hasDerivAt_zero hI_conv hI_ne hcomb_deriv
  refine ⟨P, σ, -c, ?_⟩
  refine
    { pressure_eq := hP
      shear_stress_eq := fun x hx ↦ ⟨dv x, hdv x hx, hσ x hx⟩
      heat_flux_eq := fun x hx ↦ ⟨dT x, hdT x hx, ?_⟩ }
  linarith [hc x hx]

/-- Differentiating the integrated first-order NSF system on an open set `I ⊆ ℝ` with chosen
velocity and temperature derivative functions `dv, dT` recovers the divergence-form stationary
NSF equations. -/
theorem integrated_implies_stationaryNSFSystem
    {π η κ : ℝ → ℝ → ℝ} {I : Set ℝ} {ρ v T : ℝ → ℝ} {P σ J : ℝ}
    (hI_open : IsOpen I)
    (hInt : IntegratedNSFSystem π η κ I ρ v T P σ J)
    (dv dT : ℝ → ℝ)
    (hdv : ∀ x ∈ I, HasDerivAt v (dv x) x)
    (hdT : ∀ x ∈ I, HasDerivAt T (dT x) x) :
    StationaryNSFSystem π η κ I ρ v T := by
  have hσ_eq : ∀ x ∈ I, η (ρ x) (T x) * dv x = σ := by
    intro x hx
    obtain ⟨dv₀, hdv₀, hσ₀⟩ := hInt.shear_stress_eq x hx
    rw [(hdv x hx).unique hdv₀]
    exact hσ₀
  have hJ_eq : ∀ x ∈ I, κ (ρ x) (T x) * dT x = -(J + σ * v x) := by
    intro x hx
    obtain ⟨dT₀, hdT₀, hJ₀⟩ := hInt.heat_flux_eq x hx
    rw [(hdT x hx).unique hdT₀]
    linarith
  refine
    { pressure_balance := ?_
      momentum_balance := ⟨dv, hdv, ?_⟩
      energy_balance := ⟨dv, dT, hdv, hdT, ?_⟩ }
  · intro x hx
    have hev : (fun y ↦ π (ρ y) (T y)) =ᶠ[nhds x] fun _ ↦ P :=
      Filter.eventuallyEq_of_mem (hI_open.mem_nhds hx) hInt.pressure_eq
    exact (hasDerivAt_const x P).congr_of_eventuallyEq hev
  · intro x hx
    have hev : (fun y ↦ η (ρ y) (T y) * dv y) =ᶠ[nhds x] fun _ ↦ σ :=
      Filter.eventuallyEq_of_mem (hI_open.mem_nhds hx) hσ_eq
    exact (hasDerivAt_const x σ).congr_of_eventuallyEq hev
  · intro x hx
    have hev : (fun y ↦ κ (ρ y) (T y) * dT y) =ᶠ[nhds x] fun y ↦ -(J + σ * v y) :=
      Filter.eventuallyEq_of_mem (hI_open.mem_nhds hx) hJ_eq
    have hrhs : HasDerivAt (fun y ↦ -(J + σ * v y)) (-(η (ρ x) (T x) * dv x ^ 2)) x := by
      have hlin : HasDerivAt (fun y ↦ -(J + σ * v y)) (-(0 + σ * dv x)) x :=
        ((hasDerivAt_const x J).fun_add ((hdv x hx).const_mul σ)).fun_neg
      have hval : -(0 + σ * dv x) = -(η (ρ x) (T x) * dv x ^ 2) := by
        rw [zero_add, ← hσ_eq x hx, sq, mul_assoc]
      exact hlin.congr_deriv hval
    exact hrhs.congr_of_eventuallyEq hev

/-- On any interval `I ⊆ ℝ`, an integrated NSF system implies the divergence-form stationary NSF
equations on `interior I`. -/
theorem integrated_implies_stationaryNSFSystem_interior
    {π η κ : ℝ → ℝ → ℝ} {I : Set ℝ} {ρ v T : ℝ → ℝ} {P σ J : ℝ}
    (hInt : IntegratedNSFSystem π η κ I ρ v T P σ J)
    (dv dT : ℝ → ℝ)
    (hdv : ∀ x ∈ interior I, HasDerivAt v (dv x) x)
    (hdT : ∀ x ∈ interior I, HasDerivAt T (dT x) x) :
    StationaryNSFSystem π η κ (interior I) ρ v T :=
  integrated_implies_stationaryNSFSystem
    isOpen_interior (hInt.mono interior_subset) dv dT hdv hdT

/-- Under wall boundary conditions on `[0, 1]` and nonvanishing viscosity `η(ρ(x), T(x)) ≠ 0`,
the shear stress `σ` is nonzero if and only if the boundary velocities differ (`v₀ ≠ v₁`). -/
theorem shearStress_ne_zero_iff_boundaryVelocity_ne_of_ne_zero
    {π η κ : ℝ → ℝ → ℝ} {ρ v T : ℝ → ℝ} {P σ J T₀ T₁ v₀ v₁ : ℝ}
    (hInt : IntegratedNSFSystem π η κ (Set.Icc 0 1) ρ v T P σ J)
    (hBC : WallBoundaryConditions v T T₀ T₁ v₀ v₁)
    (hη : ∀ x ∈ Set.Icc (0 : ℝ) 1, η (ρ x) (T x) ≠ 0) :
    σ ≠ 0 ↔ v₀ ≠ v₁ := by
  constructor
  · intro hσ hv_eq
    have hcont : ContinuousOn v (Set.Icc 0 1) := continuousOn_velocity_of_integrated hInt
    have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt v (deriv v x) x := by
      intro x hx
      obtain ⟨dv, hdv, -⟩ := hInt.shear_stress_eq x (Set.Ioo_subset_Icc_self hx)
      rwa [hdv.deriv]
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope v (deriv v) zero_lt_one hcont hderiv
    obtain ⟨dv_c, hdv_c, hσ_c⟩ := hInt.shear_stress_eq c (Set.Ioo_subset_Icc_self hc_mem)
    have hdv_zero : dv_c = 0 := by
      rw [← hdv_c.deriv, hc_eq, hBC.vel_zero, hBC.vel_one, hv_eq, sub_self, zero_div]
    apply hσ
    rw [← hσ_c, hdv_zero, mul_zero]
  · intro hv_ne hσ
    have hzero : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt v 0 x := by
      intro x hx
      obtain ⟨dv, hdv, hσ_x⟩ := hInt.shear_stress_eq x hx
      rw [hσ] at hσ_x
      have hdv_zero : dv = 0 := (mul_eq_zero.mp hσ_x).resolve_left (hη x hx)
      rwa [hdv_zero] at hdv
    obtain ⟨c, hc⟩ := exists_const_of_hasDerivAt_zero
      (convex_Icc (0 : ℝ) 1) ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ hzero
    apply hv_ne
    rw [← hBC.vel_zero, ← hBC.vel_one,
      hc 0 (Set.left_mem_Icc.mpr zero_le_one), hc 1 (Set.right_mem_Icc.mpr zero_le_one)]

/-- Under wall boundary conditions on `[0, 1]` and positive shear viscosity `η(ρ(x), T(x)) > 0`,
the shear stress `σ` is nonzero if and only if the boundary velocities differ (`v₀ ≠ v₁`). -/
theorem shearStress_ne_zero_iff_boundaryVelocity_ne
    {π η κ : ℝ → ℝ → ℝ} {ρ v T : ℝ → ℝ} {P σ J T₀ T₁ v₀ v₁ : ℝ}
    (hInt : IntegratedNSFSystem π η κ (Set.Icc 0 1) ρ v T P σ J)
    (hBC : WallBoundaryConditions v T T₀ T₁ v₀ v₁)
    (hη : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < η (ρ x) (T x)) :
    σ ≠ 0 ↔ v₀ ≠ v₁ :=
  shearStress_ne_zero_iff_boundaryVelocity_ne_of_ne_zero
    hInt hBC (fun x hx ↦ (hη x hx).ne')

/-- Negative-viscosity variant of `shearStress_ne_zero_iff_boundaryVelocity_ne`. -/
theorem shearStress_ne_zero_iff_boundaryVelocity_ne_of_neg
    {π η κ : ℝ → ℝ → ℝ} {ρ v T : ℝ → ℝ} {P σ J T₀ T₁ v₀ v₁ : ℝ}
    (hInt : IntegratedNSFSystem π η κ (Set.Icc 0 1) ρ v T P σ J)
    (hBC : WallBoundaryConditions v T T₀ T₁ v₀ v₁)
    (hη : ∀ x ∈ Set.Icc (0 : ℝ) 1, η (ρ x) (T x) < 0) :
    σ ≠ 0 ↔ v₀ ≠ v₁ :=
  shearStress_ne_zero_iff_boundaryVelocity_ne_of_ne_zero
    hInt hBC (fun x hx ↦ (hη x hx).ne)

/-- When the shear stress `σ > 0` and viscosity `η(ρ(x), T(x)) > 0` on a convex interval `I`,
the transverse velocity profile `v` is strictly increasing on `I`. -/
theorem velocity_strictMonoOn_of_shearStress_pos
    {π η κ : ℝ → ℝ → ℝ} {I : Set ℝ} {ρ v T : ℝ → ℝ} {P σ J : ℝ}
    (hI_conv : Convex ℝ I)
    (hInt : IntegratedNSFSystem π η κ I ρ v T P σ J)
    (hσ : 0 < σ)
    (hη : ∀ x ∈ I, 0 < η (ρ x) (T x)) :
    StrictMonoOn v I := by
  refine strictMonoOn_of_deriv_pos hI_conv (continuousOn_velocity_of_integrated hInt) ?_
  intro x hx
  have hxI : x ∈ I := interior_subset hx
  obtain ⟨dv, hdv, hσ_eq⟩ := hInt.shear_stress_eq x hxI
  rw [hdv.deriv]
  have hmul : 0 < η (ρ x) (T x) * dv := by linarith
  exact pos_of_mul_pos_right hmul (hη x hxI).le

/-- When the shear stress `σ < 0` and viscosity `η(ρ(x), T(x)) > 0` on a convex interval `I`,
the transverse velocity profile `v` is strictly decreasing on `I`. -/
theorem velocity_strictAntiOn_of_shearStress_neg
    {π η κ : ℝ → ℝ → ℝ} {I : Set ℝ} {ρ v T : ℝ → ℝ} {P σ J : ℝ}
    (hI_conv : Convex ℝ I)
    (hInt : IntegratedNSFSystem π η κ I ρ v T P σ J)
    (hσ : σ < 0)
    (hη : ∀ x ∈ I, 0 < η (ρ x) (T x)) :
    StrictAntiOn v I := by
  refine strictAntiOn_of_deriv_neg hI_conv (continuousOn_velocity_of_integrated hInt) ?_
  intro x hx
  have hxI : x ∈ I := interior_subset hx
  obtain ⟨dv, hdv, hσ_eq⟩ := hInt.shear_stress_eq x hxI
  rw [hdv.deriv]
  have hmul : η (ρ x) (T x) * dv < 0 := by linarith
  exact neg_of_mul_neg_right hmul (hη x hxI).le

/-- When `σ ≠ 0` and thermal conductivity `κ(ρ(x), T(x)) ≠ 0`, the shifted velocity
`v(x) + J / σ` vanishes at `x ∈ I` if and only if the temperature derivative `dT(x)` vanishes. -/
theorem velocity_shift_eq_zero_iff_tempDeriv_eq_zero
    {π η κ : ℝ → ℝ → ℝ} {I : Set ℝ} {ρ v T dT : ℝ → ℝ} {P σ J x : ℝ}
    (hInt : IntegratedNSFSystem π η κ I ρ v T P σ J)
    (hσ : σ ≠ 0) (hx : x ∈ I)
    (hκ : κ (ρ x) (T x) ≠ 0)
    (hdT : HasDerivAt T (dT x) x) :
    v x + J / σ = 0 ↔ dT x = 0 := by
  obtain ⟨dT₀, hdT₀, hJ_eq⟩ := hInt.heat_flux_eq x hx
  have hdT_eq : dT x = dT₀ := hdT.unique hdT₀
  rw [hdT_eq]
  have hshift : v x + J / σ = 0 ↔ J + σ * v x = 0 := by
    have hcalc : v x + J / σ = (J + σ * v x) / σ := by
      field_simp [hσ]
      ring
    rw [hcalc, div_eq_zero_iff]
    exact or_iff_left hσ
  rw [hshift, ← hJ_eq, neg_eq_zero, mul_eq_zero]
  exact or_iff_right hκ

/-- Corollary for the local kinetic field `ω(x) = (1 / 2) * (v(x) + J / σ) ^ 2`: when `σ ≠ 0`
and `κ(ρ(x), T(x)) ≠ 0`, `ω(x) = 0` if and only if `dT(x) = 0`. -/
theorem kineticField_eq_zero_iff_tempDeriv_eq_zero
    {π η κ : ℝ → ℝ → ℝ} {I : Set ℝ} {ρ v T dT : ℝ → ℝ} {P σ J x : ℝ}
    (hInt : IntegratedNSFSystem π η κ I ρ v T P σ J)
    (hσ : σ ≠ 0) (hx : x ∈ I)
    (hκ : κ (ρ x) (T x) ≠ 0)
    (hdT : HasDerivAt T (dT x) x) :
    kineticField v J σ x = 0 ↔ dT x = 0 := by
  rw [kineticField_apply, mul_eq_zero, sq_eq_zero_iff]
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  rw [or_iff_right hhalf]
  exact velocity_shift_eq_zero_iff_tempDeriv_eq_zero hInt hσ hx hκ hdT

/-- By the intermediate value theorem, if `v(x) + J / σ ≠ 0` everywhere on a convex subset
`I₀ ⊆ I`, then `v(x) + J / σ` has constant strict sign across `I₀`. -/
theorem velocity_shift_ne_zero_const_sign
    {π η κ : ℝ → ℝ → ℝ} {I I₀ : Set ℝ} {ρ v T : ℝ → ℝ} {P σ J : ℝ}
    (hInt : IntegratedNSFSystem π η κ I ρ v T P σ J)
    (hI₀_conv : Convex ℝ I₀) (hI₀_sub : I₀ ⊆ I)
    (hne : ∀ x ∈ I₀, v x + J / σ ≠ 0) :
    (∀ x ∈ I₀, 0 < v x + J / σ) ∨ (∀ x ∈ I₀, v x + J / σ < 0) := by
  by_cases hpos : ∀ x ∈ I₀, 0 < v x + J / σ
  · exact Or.inl hpos
  · push Not at hpos
    obtain ⟨a, ha, ha_le⟩ := hpos
    have ha_lt : v a + J / σ < 0 := lt_of_le_of_ne ha_le (hne a ha)
    refine Or.inr fun x hx ↦ ?_
    by_contra hx_not_neg
    have hx_pos : 0 < v x + J / σ := lt_of_le_of_ne (not_lt.mp hx_not_neg) (hne x hx).symm
    have hcont_I₀ : ContinuousOn (fun y ↦ v y + J / σ) I₀ :=
      (continuousOn_velocity_of_integrated (hInt.mono hI₀_sub)).add continuousOn_const
    rcases lt_trichotomy a x with hax | rfl | hxa
    · have hsub : Set.Icc a x ⊆ I₀ := hI₀_conv.ordConnected.out ha hx
      obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc hax.le (hcont_I₀.mono hsub)
        ⟨ha_lt.le, hx_pos.le⟩
      exact hne c (hsub hc_mem) hc_eq
    · linarith
    · have hsub : Set.Icc x a ⊆ I₀ := hI₀_conv.ordConnected.out hx ha
      have hcont_neg : ContinuousOn (fun y ↦ -(v y + J / σ)) (Set.Icc x a) :=
        (hcont_I₀.mono hsub).neg
      obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc hxa.le hcont_neg
        ⟨neg_nonpos.mpr hx_pos.le, neg_nonneg.mpr ha_lt.le⟩
      exact hne c (hsub hc_mem) (neg_eq_zero.mp hc_eq)

/-- On any subset `I₀ ⊆ I` where `v(x) + J / σ ≠ 0`, the local kinetic field `ω(x)` is strictly
positive. -/
theorem kineticField_pos_of_velocity_shift_ne_zero
    {I₀ : Set ℝ} {v : ℝ → ℝ} {σ J : ℝ}
    (hne : ∀ x ∈ I₀, v x + J / σ ≠ 0) :
    ∀ x ∈ I₀, 0 < kineticField v J σ x := by
  intro x hx
  rw [kineticField_apply]
  exact mul_pos (by norm_num) (sq_pos_of_ne_zero (hne x hx))

end

end Papers.arxiv_2512_13205
