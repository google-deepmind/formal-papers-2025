module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei D. Polyanin, "Two-dimensional
   nonlinear Schrödinger equations with potential and dispersion given by arbitrary functions:
   Reductions and exact solutions", arXiv:2512.07382 (v2), https://arxiv.org/abs/2512.07382v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2512_07382.Defs
public import Papers.arxiv_2512_07382.PolarTransform

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonstationary Radially Symmetric Polar Solutions (Sections 4.4 & 4.5)

Formalization of Sections 4.4 and 4.5 of Polyanin (`arXiv:2512.07382v2`), proved under the
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Section 4.4 (`(eq05b)`–`(eq08b)` & Remark 6)**: `solvesRadialPolarSystemOn_eq05b_iff`,
  `solvesRadialPolarSystem_eq05b_iff`, `eq07b_solves_second_eq`, `eq07b_quadrature_hasDerivAt`,
  `eq07b_quadrature_contDiffAt`, `eq07b_converse`, `eq07b_converse_quadrature`,
  `solvesRadialPolarSystemOn_eq08b_iff`, `solvesRadialNLSE2DOn_eq08b_iff`,
  `solvesNLSE2DOn_eq08b_iff`, `eq08b_quadrature_solvesNLSE2DOn_iff`, `eq08b_witness`,
  `solvesRadialPolarSystemOn_remark6_iff`, `remark6_eq07b_reduction`.
- **Section 4.5 (`(eq09b)`–`(eq10f)` & `b(r)` quadrature)**:
  `radialQuadPhase`, `radialQuadPhase_def`, `radialQuadPhase_apply`,
  `SolvesRadialQuadPhaseODEOn`, `solvesRadialQuadPhaseODEOn_iff`,
  `radialQuadPhase_solvesRadialPolarSystemOn`, `radialQuadPhase_solvesRadialPolarSystemOn_iff`,
  `radialQuadPhase_solvesRadialNLSE2DOn`, `radialQuadPhase_solvesRadialNLSE2DOn_iff`,
  `radialQuadPhase_solvesNLSE2DOn`, `eq10c_firstIntegral`, `eq10c_firstIntegral_of_ode`,
  `eq10d_of_eq10c`, `eq10e_implicitQuadrature`, `eq10d_of_implicitQuadrature`,
  `eq10f_b_quadrature_hasDerivAt`, `eq10f_b_quadrature`, `eq10f_b_quadrature_of_r_hasDerivAt`,
  `eq10f_b_quadrature_of_r`, `eq10_reduced_solvesRadialQuadPhaseODEOn`, `eq10_closedForm_witness`.
-/

public section

namespace Papers.arxiv_2512_07382

open Filter Topology
open scoped ContDiff

section Helpers

private lemma const_of_hasDerivAt_zero {I : Set ℝ} {φ : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hφ : ∀ t ∈ I, HasDerivAt φ 0 t) :
    ∃ C : ℝ, ∀ t ∈ I, φ t = C := by
  by_cases hne : I.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    exact ⟨φ t₀, fun t ht ↦ hI_open.is_const_of_deriv_eq_zero hI_conn
      (fun y hy ↦ (hφ y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hφ y hy).deriv) ht ht₀⟩
  · exact ⟨0, fun t ht ↦ False.elim (hne ⟨t, ht⟩)⟩

private lemma hasDerivAt_integral_on {φ : ℝ → ℝ} {T : Set ℝ} {t₀ t : ℝ}
    (hT_open : IsOpen T) (hT_conv : Convex ℝ T) (ht₀ : t₀ ∈ T) (ht : t ∈ T)
    (hφ : ContinuousOn φ T) : HasDerivAt (fun s ↦ ∫ u in t₀..s, φ u) (φ t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (hφ.mono (hT_conv.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable
    (hφ.stronglyMeasurableAtFilter hT_open t ht) (hφ.continuousAt (hT_open.mem_nhds ht))

private lemma contDiffAt_radialSepWave {f : ℝ → ℝ} {I : Set ℝ} {r₀ ζ : ℝ → ℝ} (C₁ : ℝ)
    (hI : IsOpen I) (hr_nonneg : ∀ ρ ∈ I, 0 < ρ → 0 ≤ r₀ ρ)
    (hh_reg : ∀ ρ ∈ I, 0 < ρ → ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ)
    (hζ_reg : ∀ ρ ∈ I, 0 < ρ → ContDiffAt ℝ 2 ζ ρ) {ρ t : ℝ} (hρ : 0 < ρ) (hρI : ρ ∈ I) :
    let w_rad := fun ρ' t' ↦
      (r₀ ρ' : ℂ) * Complex.exp (((C₁ * t' + ζ ρ' : ℝ) : ℂ) * Complex.I)
    ContDiffAt ℝ 2 (fun ρ' ↦ (f ‖w_rad ρ' t‖ : ℂ) * w_rad ρ' t) ρ := by
  dsimp only
  let E : ℝ → ℂ := fun ρ' ↦ Complex.exp (((C₁ * t + ζ ρ' : ℝ) : ℂ) * Complex.I)
  have hev : (fun ρ' ↦ (f ‖(r₀ ρ' : ℂ) * E ρ'‖ : ℂ) * ((r₀ ρ' : ℂ) * E ρ')) =ᶠ[𝓝 ρ]
      fun ρ' ↦ ((r₀ ρ' * f (r₀ ρ') : ℝ) : ℂ) * E ρ' := by
    filter_upwards [(hI.inter isOpen_Ioi).mem_nhds ⟨hρI, hρ⟩] with ρ' ⟨h1, h2⟩
    have hnorm : ‖(r₀ ρ' : ℂ) * E ρ'‖ = r₀ ρ' := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr_nonneg ρ' h1 h2),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hnorm, Complex.ofReal_mul]; ring
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp ρ (hh_reg ρ hρI hρ)).mul
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp ρ
      (contDiffAt_const.add (hζ_reg ρ hρI hρ))).mul contDiffAt_const).cexp

end Helpers

section Section44RadialPhase

/-- Domain equivalence `(eq05b)`–`(eq06b)` for `r(ρ, t) = r₀(ρ)` and `φ(ρ, t) = C₁ t + ζ(ρ)` on
an arbitrary spacetime region `Ω ⊆ ℝ × ℝ`. -/
theorem solvesRadialPolarSystemOn_eq05b_iff (f g : ℝ → ℝ) (C₁ : ℝ)
    (Ω : Set (ℝ × ℝ)) (r₀ ζ : ℝ → ℝ)
    (hh_reg : ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω → ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ)
    (hζ_reg : ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω → ContDiffAt ℝ 2 ζ ρ) :
    SolvesRadialPolarSystemOn f g Ω (fun ρ _ ↦ r₀ ρ) (fun ρ t ↦ C₁ * t + ζ ρ) ↔
      let h := fun ρ ↦ r₀ ρ * f (r₀ ρ)
      ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω →
        radialOp h ρ - h ρ * deriv ζ ρ ^ 2 - C₁ * r₀ ρ + r₀ ρ * g (r₀ ρ) = 0 ∧
          2 * deriv h ρ * deriv ζ ρ + h ρ * radialOp ζ ρ = 0 := by
  rw [solvesRadialPolarSystemOn_iff]; dsimp only
  have hdt : ∀ ρ t : ℝ, deriv (fun t' ↦ C₁ * t' + ζ ρ) t = C₁ := fun ρ t ↦ by simp
  have hdρ : ∀ ρ t : ℝ, deriv (fun ρ' ↦ C₁ * t + ζ ρ') ρ = deriv ζ ρ := fun ρ t ↦
    deriv_const_add (C₁ * t)
  have hrad : ∀ ρ t : ℝ, radialOp (fun ρ' ↦ C₁ * t + ζ ρ') ρ = radialOp ζ ρ := fun ρ t ↦ by
    simp [radialOp_apply, deriv_const_add]
  refine ⟨fun H ρ t hρ hmem ↦ ?_, fun H ρ t hρ hmem ↦ ?_⟩
  · have h0 := (H ρ t hρ hmem).2.2.2.2
    rw [hdt, hdρ, hrad, deriv_const', zero_add] at h0
    exact ⟨by linear_combination h0.1, h0.2⟩
  · refine ⟨differentiableAt_const _,
      ((hasDerivAt_id t).const_mul C₁ |>.add_const (ζ ρ)).differentiableAt,
      hh_reg ρ t hρ hmem, contDiffAt_const.add (hζ_reg ρ t hρ hmem), ?_⟩
    have h0 := H ρ t hρ hmem
    rw [hdt, hdρ, hrad, deriv_const', zero_add]
    exact ⟨by linear_combination h0.1, h0.2⟩

/-- Global equivalence `(eq05b)`–`(eq06b)` on `ρ > 0`. -/
theorem solvesRadialPolarSystem_eq05b_iff (f g : ℝ → ℝ) (C₁ : ℝ) (r₀ ζ : ℝ → ℝ)
    (hh_reg : ∀ ρ : ℝ, 0 < ρ → ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ)
    (hζ_reg : ∀ ρ : ℝ, 0 < ρ → ContDiffAt ℝ 2 ζ ρ) :
    SolvesRadialPolarSystem f g (fun ρ _ ↦ r₀ ρ) (fun ρ t ↦ C₁ * t + ζ ρ) ↔
      let h := fun ρ ↦ r₀ ρ * f (r₀ ρ)
      ∀ ρ : ℝ, 0 < ρ →
        radialOp h ρ - h ρ * deriv ζ ρ ^ 2 - C₁ * r₀ ρ + r₀ ρ * g (r₀ ρ) = 0 ∧
          2 * deriv h ρ * deriv ζ ρ + h ρ * radialOp ζ ρ = 0 := by
  rw [solvesRadialPolarSystem_iff_on_univ,
    solvesRadialPolarSystemOn_eq05b_iff f g C₁ Set.univ r₀ ζ
      (fun ρ _ hρ _ ↦ hh_reg ρ hρ) (fun ρ _ hρ _ ↦ hζ_reg ρ hρ)]
  exact ⟨fun H ρ hρ ↦ H ρ 0 hρ (Set.mem_univ _), fun H ρ _ hρ _ ↦ H ρ hρ⟩

/-- Forward `(eq07b)`: when `h` is differentiable and nonzero on open `I`,
`deriv ζ ρ = C₂ ρ⁻¹ h(ρ)⁻²` solves the second equation of `(eq06b)`. -/
theorem eq07b_solves_second_eq {h ζ : ℝ → ℝ} {C₂ : ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hh_diff : ∀ ρ ∈ I, 0 < ρ → DifferentiableAt ℝ h ρ)
    (hh_ne : ∀ ρ ∈ I, 0 < ρ → h ρ ≠ 0)
    (hζ : ∀ ρ ∈ I, 0 < ρ → deriv ζ ρ = C₂ * ρ⁻¹ * (h ρ)⁻¹ ^ 2) :
    ∀ ρ ∈ I, 0 < ρ → 2 * deriv h ρ * deriv ζ ρ + h ρ * radialOp ζ ρ = 0 := by
  intro ρ hρI hρ
  have hne : h ρ ≠ 0 := hh_ne ρ hρI hρ
  have hev : (fun r ↦ r * deriv ζ r) =ᶠ[𝓝 ρ] fun r ↦ C₂ * ((h r) ^ 2)⁻¹ := by
    filter_upwards [(hI.inter isOpen_Ioi).mem_nhds ⟨hρI, hρ⟩] with r ⟨hrI, hr⟩
    rw [hζ r hrI hr]; field_simp [hr.ne', hh_ne r hrI hr]
  have hdh2 : HasDerivAt (fun r ↦ C₂ * ((h r) ^ 2)⁻¹)
      (C₂ * (-(2 * h ρ * deriv h ρ) / (h ρ ^ 2) ^ 2)) ρ := by
    refine ((((hh_diff ρ hρI hρ).hasDerivAt.fun_pow 2).inv
      (pow_ne_zero 2 hne)).const_mul C₂).congr_deriv ?_
    field_simp [hne]; ring
  rw [hζ ρ hρI hρ, radialOp_apply, hev.deriv_eq, hdh2.deriv]
  field_simp [hρ.ne', hne]; ring

/-- Integral quadrature `(eq07b)`: for continuous nonzero `h` on an open convex set
`I ⊆ (0, ∞)`, `ζ(ρ) = C₂ ∫ u in ρ₀..ρ, (u h(u)²)⁻¹ + C₃` satisfies
`HasDerivAt ζ (C₂ ρ⁻¹ h(ρ)⁻²) ρ`. -/
theorem eq07b_quadrature_hasDerivAt (h : ℝ → ℝ) (C₂ C₃ ρ₀ : ℝ)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_pos : ∀ ρ ∈ I, 0 < ρ) (hρ₀ : ρ₀ ∈ I)
    (hh_cont : ContinuousOn h I) (hh_ne : ∀ ρ ∈ I, h ρ ≠ 0) :
    let ζ := fun ρ ↦ C₂ * (∫ u in ρ₀..ρ, (u * h u ^ 2)⁻¹) + C₃
    ∀ ρ ∈ I, HasDerivAt ζ (C₂ * ρ⁻¹ * (h ρ)⁻¹ ^ 2) ρ := by
  have hF_cont : ContinuousOn (fun u ↦ (u * h u ^ 2)⁻¹) I :=
    (continuousOn_id.mul (hh_cont.pow 2)).inv₀ fun u hu ↦
      mul_ne_zero (hI_pos u hu).ne' (pow_ne_zero 2 (hh_ne u hu))
  intro ζ ρ hρ; dsimp only [ζ]
  refine (((hasDerivAt_integral_on hI_open hI_conv hρ₀ hρ hF_cont).const_mul C₂).add_const
    C₃).congr_deriv ?_
  field_simp [(hI_pos ρ hρ).ne', hh_ne ρ hρ]

/-- `C^2` regularity of the quadrature `(eq07b)` when `h` is `C^1` and nonzero on open convex
`I ⊆ (0, ∞)`. -/
theorem eq07b_quadrature_contDiffAt (h : ℝ → ℝ) (C₂ C₃ ρ₀ : ℝ)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_pos : ∀ ρ ∈ I, 0 < ρ) (hρ₀ : ρ₀ ∈ I)
    (hh_c1 : ContDiffOn ℝ 1 h I) (hh_ne : ∀ ρ ∈ I, h ρ ≠ 0) :
    let ζ := fun ρ ↦ C₂ * (∫ u in ρ₀..ρ, (u * h u ^ 2)⁻¹) + C₃
    ∀ ρ ∈ I, ContDiffAt ℝ 2 ζ ρ := by
  intro ζ ρ hρ
  refine contDiffAt_succ_iff_hasFDerivAt.mpr ?_
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
  have hζ := eq07b_quadrature_hasDerivAt h C₂ C₃ ρ₀ hI_open hI_conv hI_pos hρ₀
    hh_c1.continuousOn hh_ne
  have hd_c1 : ContDiffOn ℝ 1 (fun r ↦ C₂ * r⁻¹ * (h r)⁻¹ ^ 2) I :=
    (contDiffOn_const.mul (contDiffOn_id.inv fun r hr ↦ (hI_pos r hr).ne')).mul
      ((hh_c1.inv hh_ne).pow 2)
  exact ⟨fun y ↦ L (C₂ * y⁻¹ * (h y)⁻¹ ^ 2),
    ⟨I, hI_open.mem_nhds hρ, fun y hy ↦ (hζ y hy).hasFDerivAt⟩,
    L.contDiff.contDiffAt.comp ρ (hd_c1.contDiffAt (hI_open.mem_nhds hρ))⟩

/-- Converse of `(eq07b)` on a connected open interval `I ⊆ (0, ∞)` where `h ≠ 0`: any `C^2`
solution `ζ` of Eq 2 of `(eq06b)` satisfies `(ρ h² ζ')' = 0`, hence
`deriv ζ ρ = C₂ ρ⁻¹ h(ρ)⁻²`. -/
theorem eq07b_converse {h ζ : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_pos : ∀ ρ ∈ I, 0 < ρ)
    (hh_diff : ∀ ρ ∈ I, DifferentiableAt ℝ h ρ) (hh_ne : ∀ ρ ∈ I, h ρ ≠ 0)
    (hdζ_diff : ∀ ρ ∈ I, DifferentiableAt ℝ (deriv ζ) ρ)
    (heq2 : ∀ ρ ∈ I, 2 * deriv h ρ * deriv ζ ρ + h ρ * radialOp ζ ρ = 0) :
    (∀ ρ ∈ I, deriv (fun r ↦ r * h r ^ 2 * deriv ζ r) ρ = 0) ∧
      ∃ C₂ : ℝ, ∀ ρ ∈ I, deriv ζ ρ = C₂ * ρ⁻¹ * (h ρ)⁻¹ ^ 2 := by
  have hhd : ∀ ρ ∈ I, HasDerivAt (fun r ↦ r * h r ^ 2 * deriv ζ r) 0 ρ := fun ρ hρ ↦ by
    have hrζ : HasDerivAt (fun r ↦ r * deriv ζ r) (ρ * radialOp ζ ρ) ρ := by
      rw [radialOp_apply, mul_inv_cancel_left₀ (hI_pos ρ hρ).ne']
      exact ((hasDerivAt_id' ρ).mul (hdζ_diff ρ hρ).hasDerivAt).differentiableAt.hasDerivAt
    have hh2 : HasDerivAt (fun r ↦ h r ^ 2) (2 * h ρ * deriv h ρ) ρ := by
      simpa [mul_comm, mul_assoc] using ((hh_diff ρ hρ).hasDerivAt.fun_pow 2).congr_deriv (by ring)
    refine ((hh2.mul hrζ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
      simp only [Pi.mul_apply]; ring)).congr_deriv ?_
    calc (2 * h ρ * deriv h ρ) * (ρ * deriv ζ ρ) + h ρ ^ 2 * (ρ * radialOp ζ ρ)
        = ρ * h ρ * (2 * deriv h ρ * deriv ζ ρ + h ρ * radialOp ζ ρ) := by ring
      _ = 0 := by rw [heq2 ρ hρ, mul_zero]
  obtain ⟨C₂, hC₂⟩ := const_of_hasDerivAt_zero hI_open hI_conn hhd
  refine ⟨fun ρ hρ ↦ (hhd ρ hρ).deriv, C₂, fun ρ hρ ↦ ?_⟩
  have h1 := hC₂ ρ hρ; field_simp [(hI_pos ρ hρ).ne', hh_ne ρ hρ] at h1 ⊢; linarith

/-- Full double-integration converse of `(eq07b)` on a convex open interval `I ⊆ (0, ∞)`,
recovering `deriv ζ ρ = C₂ ρ⁻¹ h(ρ)⁻²` and `ζ(ρ) = C₂ ∫ u in ρ₀..ρ, (u h(u)²)⁻¹ + C₃`. -/
theorem eq07b_converse_quadrature {h ζ : ℝ → ℝ} {I : Set ℝ} {ρ₀ : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_pos : ∀ ρ ∈ I, 0 < ρ) (hρ₀ : ρ₀ ∈ I)
    (hh_diff : ∀ ρ ∈ I, DifferentiableAt ℝ h ρ) (hh_ne : ∀ ρ ∈ I, h ρ ≠ 0)
    (hζ_diff : ∀ ρ ∈ I, DifferentiableAt ℝ ζ ρ) (hdζ_diff : ∀ ρ ∈ I, DifferentiableAt ℝ (deriv ζ) ρ)
    (heq2 : ∀ ρ ∈ I, 2 * deriv h ρ * deriv ζ ρ + h ρ * radialOp ζ ρ = 0) :
    ∃ C₂ C₃ : ℝ, ∀ ρ ∈ I,
      deriv ζ ρ = C₂ * ρ⁻¹ * (h ρ)⁻¹ ^ 2 ∧
        ζ ρ = C₂ * (∫ u in ρ₀..ρ, (u * h u ^ 2)⁻¹) + C₃ := by
  obtain ⟨_, C₂, hC₂⟩ := eq07b_converse hI_open hI_conv.isPreconnected hI_pos hh_diff hh_ne
    hdζ_diff heq2
  have hquad := eq07b_quadrature_hasDerivAt h C₂ 0 ρ₀ hI_open hI_conv hI_pos hρ₀
    (fun ρ hρ ↦ (hh_diff ρ hρ).continuousAt.continuousWithinAt) hh_ne
  obtain ⟨C₃, hC₃⟩ := const_of_hasDerivAt_zero hI_open hI_conv.isPreconnected fun ρ hρ ↦ by
    have h1 : HasDerivAt ζ (C₂ * ρ⁻¹ * (h ρ)⁻¹ ^ 2) ρ := by
      rw [← hC₂ ρ hρ]; exact (hζ_diff ρ hρ).hasDerivAt
    have h2 : HasDerivAt (fun r ↦ C₂ * ∫ u in ρ₀..r, (u * h u ^ 2)⁻¹)
        (C₂ * ρ⁻¹ * (h ρ)⁻¹ ^ 2) ρ := by simpa using hquad ρ hρ
    exact (h1.fun_sub h2).congr_deriv (sub_self _)
  exact ⟨C₂, C₃, fun ρ hρ ↦ ⟨hC₂ ρ hρ, by linarith [hC₃ ρ hρ]⟩⟩

/-- Reduction `(eq08b)` for `SolvesRadialPolarSystemOn` on `I ×ˢ Set.univ`: substituting
`deriv ζ ρ = C₂ ρ⁻¹ h(ρ)⁻²` reduces `(eq06b)` to the single ODE `(eq08b)`. -/
theorem solvesRadialPolarSystemOn_eq08b_iff (f g : ℝ → ℝ) (C₁ C₂ : ℝ)
    {I : Set ℝ} (hI : IsOpen I) (r₀ ζ : ℝ → ℝ)
    (hh_reg : ∀ ρ ∈ I, 0 < ρ → ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ)
    (hh_ne : ∀ ρ ∈ I, 0 < ρ → r₀ ρ * f (r₀ ρ) ≠ 0)
    (hζ_reg : ∀ ρ ∈ I, 0 < ρ → ContDiffAt ℝ 2 ζ ρ)
    (hζ : ∀ ρ ∈ I, 0 < ρ → deriv ζ ρ = C₂ * ρ⁻¹ * (r₀ ρ * f (r₀ ρ))⁻¹ ^ 2) :
    SolvesRadialPolarSystemOn f g (I ×ˢ Set.univ)
        (fun ρ _ ↦ r₀ ρ) (fun ρ t ↦ C₁ * t + ζ ρ) ↔
      let h := fun ρ ↦ r₀ ρ * f (r₀ ρ)
      ∀ ρ ∈ I, 0 < ρ →
        radialOp h ρ - C₂ ^ 2 * ρ⁻¹ ^ 2 * (h ρ)⁻¹ ^ 3 - C₁ * r₀ ρ + r₀ ρ * g (r₀ ρ) = 0 := by
  rw [solvesRadialPolarSystemOn_eq05b_iff f g C₁ (I ×ˢ Set.univ) r₀ ζ
    (fun ρ _ hρ hm ↦ hh_reg ρ hm.1 hρ) (fun ρ _ hρ hm ↦ hζ_reg ρ hm.1 hρ)]
  dsimp only
  have hh_diff : ∀ ρ ∈ I, 0 < ρ → DifferentiableAt ℝ (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ :=
    fun ρ hρI hρ ↦ (hh_reg ρ hρI hρ).differentiableAt two_ne_zero
  have heq2 := eq07b_solves_second_eq hI hh_diff hh_ne hζ
  refine ⟨fun H ρ hρI hρ ↦ ?_, fun H ρ _ hρ ⟨hρI, _⟩ ↦ ⟨?_, heq2 ρ hρI hρ⟩⟩
  · have h1 := (H ρ 0 hρ ⟨hρI, Set.mem_univ _⟩).1
    rw [hζ ρ hρI hρ] at h1; rw [← h1]; field_simp [hρ.ne', hh_ne ρ hρI hρ]
  · have h1 := H ρ hρI hρ
    rw [hζ ρ hρI hρ, ← h1]; field_simp [hρ.ne', hh_ne ρ hρI hρ]

/-- Equivalence between `(eq08b)` on open `I` and `SolvesRadialNLSE2DOn` for
`w(ρ, t) = r₀(ρ) exp(i (C₁ t + ζ(ρ)))`. -/
theorem solvesRadialNLSE2DOn_eq08b_iff (f g : ℝ → ℝ) (C₁ C₂ : ℝ)
    {I : Set ℝ} (hI : IsOpen I) (r₀ ζ : ℝ → ℝ)
    (hr_nonneg : ∀ ρ ∈ I, 0 < ρ → 0 ≤ r₀ ρ)
    (hh_reg : ∀ ρ ∈ I, 0 < ρ → ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ)
    (hh_ne : ∀ ρ ∈ I, 0 < ρ → r₀ ρ * f (r₀ ρ) ≠ 0)
    (hζ_reg : ∀ ρ ∈ I, 0 < ρ → ContDiffAt ℝ 2 ζ ρ)
    (hζ : ∀ ρ ∈ I, 0 < ρ → deriv ζ ρ = C₂ * ρ⁻¹ * (r₀ ρ * f (r₀ ρ))⁻¹ ^ 2) :
    SolvesRadialNLSE2DOn f g (I ×ˢ Set.univ)
        (fun ρ t ↦ (r₀ ρ : ℂ) * Complex.exp (((C₁ * t + ζ ρ : ℝ) : ℂ) * Complex.I)) ↔
      let h := fun ρ ↦ r₀ ρ * f (r₀ ρ)
      ∀ ρ ∈ I, 0 < ρ →
        radialOp h ρ - C₂ ^ 2 * ρ⁻¹ ^ 2 * (h ρ)⁻¹ ^ 3 - C₁ * r₀ ρ + r₀ ρ * g (r₀ ρ) = 0 := by
  rw [solvesRadialNLSE2DOn_polarWave_iff f g (I ×ˢ Set.univ) (fun ρ _ ↦ r₀ ρ)
      (fun ρ t ↦ C₁ * t + ζ ρ) (hI.prod isOpen_univ)
      (fun ρ _ hρ hm ↦ hr_nonneg ρ hm.1 hρ) (fun _ _ _ _ ↦ differentiableAt_const _)
      (fun ρ t _ _ ↦ ((hasDerivAt_id t).const_mul C₁ |>.add_const (ζ ρ)).differentiableAt)
      (fun ρ _ hρ hm ↦ hh_reg ρ hm.1 hρ)
      (fun ρ _ hρ hm ↦ contDiffAt_const.add (hζ_reg ρ hm.1 hρ)),
    solvesRadialPolarSystemOn_eq08b_iff f g C₁ C₂ hI r₀ ζ hh_reg hh_ne hζ_reg hζ]

/-- Cartesian lift of `(eq08b)`: equivalence between `(eq08b)` on open `I` and `SolvesNLSE2DOn`
on `{(x, y, t) | (x, y) ≠ (0, 0) ∧ √(x² + y²) ∈ I}`. -/
theorem solvesNLSE2DOn_eq08b_iff (f g : ℝ → ℝ) (C₁ C₂ : ℝ)
    {I : Set ℝ} (hI : IsOpen I) (r₀ ζ : ℝ → ℝ)
    (hr_nonneg : ∀ ρ ∈ I, 0 < ρ → 0 ≤ r₀ ρ)
    (hh_reg : ∀ ρ ∈ I, 0 < ρ → ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ)
    (hh_ne : ∀ ρ ∈ I, 0 < ρ → r₀ ρ * f (r₀ ρ) ≠ 0)
    (hζ_reg : ∀ ρ ∈ I, 0 < ρ → ContDiffAt ℝ 2 ζ ρ)
    (hζ : ∀ ρ ∈ I, 0 < ρ → deriv ζ ρ = C₂ * ρ⁻¹ * (r₀ ρ * f (r₀ ρ))⁻¹ ^ 2) :
    SolvesNLSE2DOn f g {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0) ∧
          Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2) ∈ I}
        (polarWave (fun x y _ ↦ r₀ (Real.sqrt (x ^ 2 + y ^ 2)))
          (fun x y t ↦ C₁ * t + ζ (Real.sqrt (x ^ 2 + y ^ 2)))) ↔
      let h := fun ρ ↦ r₀ ρ * f (r₀ ρ)
      ∀ ρ ∈ I, 0 < ρ →
        radialOp h ρ - C₂ ^ 2 * ρ⁻¹ ^ 2 * (h ρ)⁻¹ ^ 3 - C₁ * r₀ ρ + r₀ ρ * g (r₀ ρ) = 0 := by
  let w_rad : ℝ → ℝ → ℂ :=
    fun ρ t ↦ (r₀ ρ : ℂ) * Complex.exp (((C₁ * t + ζ ρ : ℝ) : ℂ) * Complex.I)
  have hEq : polarWave (fun x y _ ↦ r₀ (Real.sqrt (x ^ 2 + y ^ 2)))
        (fun x y t ↦ C₁ * t + ζ (Real.sqrt (x ^ 2 + y ^ 2))) =
      fun x y t ↦ w_rad (Real.sqrt (x ^ 2 + y ^ 2)) t := by ext x y t; rw [polarWave_apply]
  have hSet : {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0) ∧
        Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2) ∈ I} =
      {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0) ∧
        (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2), p.2.2) ∈ I ×ˢ Set.univ} := by ext p; simp
  rw [hEq, hSet, solvesNLSE2DOn_radialLift_on_iff f g (I ×ˢ Set.univ) w_rad
      (fun ρ _ hρ hm ↦ contDiffAt_radialSepWave C₁ hI hr_nonneg hh_reg hζ_reg hρ hm.1),
    solvesRadialNLSE2DOn_eq08b_iff f g C₁ C₂ hI r₀ ζ hr_nonneg hh_reg hh_ne hζ_reg hζ]

/-- Full quadrature realization of `(eq08b)` on an open convex interval `I ⊆ (0, ∞)` with
`ζ(ρ) = C₂ ∫_{ρ₀}^ρ (u h(u)²)⁻¹ du + C₃`. -/
theorem eq08b_quadrature_solvesNLSE2DOn_iff (f g : ℝ → ℝ) (C₁ C₂ C₃ ρ₀ : ℝ)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_pos : ∀ ρ ∈ I, 0 < ρ) (hρ₀ : ρ₀ ∈ I) (r₀ : ℝ → ℝ)
    (hr_nonneg : ∀ ρ ∈ I, 0 ≤ r₀ ρ)
    (hh_reg : ∀ ρ ∈ I, ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ)
    (hh_ne : ∀ ρ ∈ I, r₀ ρ * f (r₀ ρ) ≠ 0) :
    let h := fun ρ ↦ r₀ ρ * f (r₀ ρ)
    let ζ := fun ρ ↦ C₂ * (∫ u in ρ₀..ρ, (u * h u ^ 2)⁻¹) + C₃
    SolvesNLSE2DOn f g {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0) ∧
          Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2) ∈ I}
        (polarWave (fun x y _ ↦ r₀ (Real.sqrt (x ^ 2 + y ^ 2)))
          (fun x y t ↦ C₁ * t + ζ (Real.sqrt (x ^ 2 + y ^ 2)))) ↔
      ∀ ρ ∈ I,
        radialOp h ρ - C₂ ^ 2 * ρ⁻¹ ^ 2 * (h ρ)⁻¹ ^ 3 - C₁ * r₀ ρ + r₀ ρ * g (r₀ ρ) = 0 := by
  dsimp only
  let h : ℝ → ℝ := fun ρ ↦ r₀ ρ * f (r₀ ρ)
  have hh_c1 : ContDiffOn ℝ 1 h I := fun ρ hρ ↦ ((hh_reg ρ hρ).of_le (by decide)).contDiffWithinAt
  have hζ_d := eq07b_quadrature_hasDerivAt h C₂ C₃ ρ₀ hI_open hI_conv hI_pos hρ₀
    hh_c1.continuousOn hh_ne
  have hζ_c2 := eq07b_quadrature_contDiffAt h C₂ C₃ ρ₀ hI_open hI_conv hI_pos hρ₀ hh_c1 hh_ne
  rw [solvesNLSE2DOn_eq08b_iff f g C₁ C₂ hI_open r₀ _ (fun ρ hρ _ ↦ hr_nonneg ρ hρ)
    (fun ρ hρ _ ↦ hh_reg ρ hρ) (fun ρ hρ _ ↦ hh_ne ρ hρ) (fun ρ hρ _ ↦ hζ_c2 ρ hρ)
    (fun ρ hρ _ ↦ (hζ_d ρ hρ).deriv)]
  exact ⟨fun H ρ hρ ↦ H ρ hρ (hI_pos ρ hρ), fun H ρ hρ _ ↦ H ρ hρ⟩

/-- Non-vacuous closed-form witness for Section 4.4 `(eq05b)`–`(eq08b)`:
`f ≡ 1`, `r₀(ρ) = ρ`, `g(r) = C₁ - r⁻² + C₂² r⁻⁶`, `ζ(ρ) = -(C₂ / 2) ρ⁻² + C₃` on `(0, ∞)`. -/
theorem eq08b_witness (C₁ C₂ C₃ : ℝ) :
    let f : ℝ → ℝ := fun _ ↦ 1
    let g : ℝ → ℝ := fun r ↦ C₁ - r⁻¹ ^ 2 + C₂ ^ 2 * r⁻¹ ^ 6
    let r₀ : ℝ → ℝ := fun ρ ↦ ρ
    let ζ : ℝ → ℝ := fun ρ ↦ -(C₂ / 2) * ρ⁻¹ ^ 2 + C₃
    (∀ ρ : ℝ, 0 < ρ → 0 < r₀ ρ ∧ deriv ζ ρ = C₂ * ρ⁻¹ * (r₀ ρ * f (r₀ ρ))⁻¹ ^ 2) ∧
      SolvesRadialPolarSystem f g (fun ρ _ ↦ r₀ ρ) (fun ρ t ↦ C₁ * t + ζ ρ) ∧
      SolvesRadialNLSE2DStandard g
        (fun ρ t ↦ (r₀ ρ : ℂ) * Complex.exp (((C₁ * t + ζ ρ : ℝ) : ℂ) * Complex.I)) ∧
      SolvesNLSE2DStandardOn g {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0)}
        (polarWave (fun x y _ ↦ r₀ (Real.sqrt (x ^ 2 + y ^ 2)))
          (fun x y t ↦ C₁ * t + ζ (Real.sqrt (x ^ 2 + y ^ 2)))) := by
  dsimp only
  let g : ℝ → ℝ := fun r ↦ C₁ - r⁻¹ ^ 2 + C₂ ^ 2 * r⁻¹ ^ 6
  let ζ : ℝ → ℝ := fun ρ ↦ -(C₂ / 2) * ρ⁻¹ ^ 2 + C₃
  have hζ_hd : ∀ ρ : ℝ, 0 < ρ → HasDerivAt ζ (C₂ * ρ⁻¹ * (ρ * 1)⁻¹ ^ 2) ρ := fun ρ hρ ↦
    ((((hasDerivAt_inv hρ.ne').fun_pow 2).const_mul (-(C₂ / 2))).add_const C₃).congr_deriv
      (by simp; field_simp [hρ.ne'])
  have hode : ∀ ρ ∈ Set.Ioi (0 : ℝ), 0 < ρ →
      radialOp (fun ρ' ↦ ρ' * 1) ρ - C₂ ^ 2 * ρ⁻¹ ^ 2 * (ρ * 1)⁻¹ ^ 3 - C₁ * ρ + ρ * g ρ = 0 :=
    fun ρ _ hρ ↦ by
      have hrad : radialOp (fun ρ' ↦ ρ' * (1 : ℝ)) ρ = ρ⁻¹ := by
        have heq : (fun r ↦ r * deriv (fun s : ℝ ↦ s * 1) r) = fun r ↦ r := by
          ext r; rw [show (fun s : ℝ ↦ s * (1 : ℝ)) = fun s ↦ s from funext mul_one,
            deriv_id'', mul_one]
        rw [radialOp_apply, heq, deriv_id'', mul_one]
      rw [hrad]; dsimp only [g]; field_simp [hρ.ne']; ring
  have hh_reg : ∀ ρ ∈ Set.Ioi (0 : ℝ), 0 < ρ →
      ContDiffAt ℝ 2 (fun ρ' : ℝ ↦ ρ' * (1 : ℝ)) ρ := fun _ _ _ ↦ contDiffAt_id.mul contDiffAt_const
  have hh_ne : ∀ ρ ∈ Set.Ioi (0 : ℝ), 0 < ρ → ρ * (1 : ℝ) ≠ 0 := fun ρ _ hρ ↦ by simpa using hρ.ne'
  have hζ_reg : ∀ ρ ∈ Set.Ioi (0 : ℝ), 0 < ρ → ContDiffAt ℝ 2 ζ ρ := fun ρ _ hρ ↦
    (contDiffAt_const.mul ((contDiffAt_id.inv hρ.ne').pow 2)).add contDiffAt_const
  have hpol := (solvesRadialPolarSystemOn_eq08b_iff (fun _ ↦ 1) g C₁ C₂ isOpen_Ioi (fun ρ ↦ ρ) ζ
    hh_reg hh_ne hζ_reg (fun ρ _ hρ ↦ (hζ_hd ρ hρ).deriv)).mpr hode
  have hrad := (solvesRadialNLSE2DOn_eq08b_iff (fun _ ↦ 1) g C₁ C₂ isOpen_Ioi (fun ρ ↦ ρ) ζ
    (fun _ _ hρ ↦ hρ.le) hh_reg hh_ne hζ_reg (fun ρ _ hρ ↦ (hζ_hd ρ hρ).deriv)).mpr hode
  have hcart := (solvesNLSE2DOn_eq08b_iff (fun _ ↦ 1) g C₁ C₂ isOpen_Ioi (fun ρ ↦ ρ) ζ
    (fun _ _ hρ ↦ hρ.le) hh_reg hh_ne hζ_reg (fun ρ _ hρ ↦ (hζ_hd ρ hρ).deriv)).mpr hode
  refine ⟨fun ρ hρ ↦ ⟨hρ, (hζ_hd ρ hρ).deriv⟩, ?_, ?_, ?_⟩
  · rw [solvesRadialPolarSystem_iff_on_univ]; rw [solvesRadialPolarSystemOn_iff] at hpol ⊢
    exact fun ρ t hρ _ ↦ hpol ρ t hρ ⟨hρ, Set.mem_univ _⟩
  · rw [← solvesRadialNLSE2D_one_iff, solvesRadialNLSE2D_iff_on_univ]
    rw [solvesRadialNLSE2DOn_iff] at hrad ⊢
    exact fun ρ t hρ _ ↦ hrad ρ t hρ ⟨hρ, Set.mem_univ _⟩
  · rw [← solvesNLSE2DOn_one_iff]; rw [solvesNLSE2DOn_iff] at hcart ⊢
    dsimp only at hcart ⊢
    intro x y t hxy
    have hne : x ≠ 0 ∨ y ≠ 0 :=
      if hx : x = 0 then Or.inr fun hy ↦ hxy (by simp [hx, hy]) else Or.inl hx
    exact hcart x y t ⟨hxy, Real.sqrt_pos.mpr (hne.elim
      (fun hx ↦ lt_of_lt_of_le (sq_pos_iff.mpr hx) (le_add_of_nonneg_right (sq_nonneg y)))
      (fun hy ↦ lt_of_lt_of_le (sq_pos_iff.mpr hy) (le_add_of_nonneg_left (sq_nonneg x))))⟩

/-- Remark 6: substituting `r(ρ, t) = r₀(ρ)`, `φ(ρ, t) = a(t) ζ(ρ) + b(t)` into `(eq04b)`
yields the separated compatibility system on `I ×ˢ T`. -/
theorem solvesRadialPolarSystemOn_remark6_iff (f g : ℝ → ℝ) (I T : Set ℝ) (r₀ ζ a b : ℝ → ℝ)
    (ha_diff : ∀ t ∈ T, DifferentiableAt ℝ a t) (hb_diff : ∀ t ∈ T, DifferentiableAt ℝ b t)
    (hh_reg : ∀ ρ ∈ I, 0 < ρ → ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ)
    (hζ_reg : ∀ ρ ∈ I, 0 < ρ → ContDiffAt ℝ 2 ζ ρ) :
    SolvesRadialPolarSystemOn f g (I ×ˢ T) (fun ρ _ ↦ r₀ ρ) (fun ρ t ↦ a t * ζ ρ + b t) ↔
      let h := fun ρ ↦ r₀ ρ * f (r₀ ρ)
      ∀ ρ ∈ I, ∀ t ∈ T, 0 < ρ →
        -r₀ ρ * (deriv a t * ζ ρ + deriv b t) + radialOp h ρ -
            h ρ * a t ^ 2 * deriv ζ ρ ^ 2 + r₀ ρ * g (r₀ ρ) = 0 ∧
          a t * (2 * deriv h ρ * deriv ζ ρ + h ρ * radialOp ζ ρ) = 0 := by
  rw [solvesRadialPolarSystemOn_iff]; dsimp only
  have hdt : ∀ ρ : ℝ, ∀ t ∈ T,
      deriv (fun t' ↦ a t' * ζ ρ + b t') t = deriv a t * ζ ρ + deriv b t := fun ρ t ht ↦
    (((ha_diff t ht).hasDerivAt.mul_const (ζ ρ)).fun_add (hb_diff t ht).hasDerivAt).deriv
  have hdρ : ∀ ρ t : ℝ, deriv (fun ρ' ↦ a t * ζ ρ' + b t) ρ = a t * deriv ζ ρ := fun ρ t ↦ by
    rw [deriv_add_const, deriv_const_mul_field]
  have hrad : ∀ ρ t : ℝ, radialOp (fun ρ' ↦ a t * ζ ρ' + b t) ρ = a t * radialOp ζ ρ := by
    intro ρ t
    have heq : (fun r ↦ r * deriv (fun ρ' ↦ a t * ζ ρ' + b t) r) =
        fun r ↦ a t * (r * deriv ζ r) := by ext r; rw [hdρ]; ring
    rw [radialOp_apply, heq, deriv_const_mul_field, radialOp_apply]; ring
  refine ⟨fun H ρ hρI t htT hρ ↦ ?_, fun H ρ t hρ ⟨hρI, htT⟩ ↦ ?_⟩
  · have h0 := (H ρ t hρ ⟨hρI, htT⟩).2.2.2.2
    rw [hdt ρ t htT, hdρ, hrad, deriv_const', zero_add] at h0
    exact ⟨by linear_combination h0.1, by linear_combination h0.2⟩
  · refine ⟨differentiableAt_const _,
      (((ha_diff t htT).hasDerivAt.mul_const (ζ ρ)).fun_add (hb_diff t htT).hasDerivAt
        |>.differentiableAt),
      hh_reg ρ hρI hρ, (contDiffAt_const.mul (hζ_reg ρ hρI hρ)).add contDiffAt_const, ?_⟩
    have h0 := H ρ hρI t htT hρ
    rw [hdt ρ t htT, hdρ, hrad, deriv_const', zero_add]
    exact ⟨by linear_combination h0.1, by linear_combination h0.2⟩

/-- Remark 6 quadrature reduction: whenever `∃ t₀ ∈ T, a t₀ ≠ 0`, any Remark 6 solution on a
connected open interval `I ⊆ (0, ∞)` with `h = r₀ f(r₀)` differentiable and nonzero forces
`(eq07b)` (`(ρ h² ζ')' = 0` and `deriv ζ ρ = C₂ ρ⁻¹ h(ρ)⁻²`) for `ζ`. -/
theorem remark6_eq07b_reduction {f g : ℝ → ℝ} {I T : Set ℝ} {r₀ ζ a b : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_pos : ∀ ρ ∈ I, 0 < ρ)
    (ha_diff : ∀ t ∈ T, DifferentiableAt ℝ a t) (hb_diff : ∀ t ∈ T, DifferentiableAt ℝ b t)
    (ha_ne : ∃ t₀ ∈ T, a t₀ ≠ 0)
    (hh_diff : ∀ ρ ∈ I, DifferentiableAt ℝ (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ)
    (hh_ne : ∀ ρ ∈ I, r₀ ρ * f (r₀ ρ) ≠ 0) (hdζ_diff : ∀ ρ ∈ I, DifferentiableAt ℝ (deriv ζ) ρ)
    (hsol : SolvesRadialPolarSystemOn f g (I ×ˢ T)
      (fun ρ _ ↦ r₀ ρ) (fun ρ t ↦ a t * ζ ρ + b t)) :
    let h := fun ρ ↦ r₀ ρ * f (r₀ ρ)
    (∀ ρ ∈ I, 2 * deriv h ρ * deriv ζ ρ + h ρ * radialOp ζ ρ = 0) ∧
      (∀ ρ ∈ I, deriv (fun r ↦ r * h r ^ 2 * deriv ζ r) ρ = 0) ∧
      ∃ C₂ : ℝ, ∀ ρ ∈ I, deriv ζ ρ = C₂ * ρ⁻¹ * (h ρ)⁻¹ ^ 2 := by
  dsimp only; obtain ⟨t₀, ht₀, hat₀⟩ := ha_ne
  have hh_reg : ∀ ρ ∈ I, 0 < ρ → ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ := fun ρ hρ _ ↦
    ((solvesRadialPolarSystemOn_iff _ _ _ _ _).mp hsol ρ t₀ (hI_pos ρ hρ) ⟨hρ, ht₀⟩).2.2.1
  have hζ_reg : ∀ ρ ∈ I, 0 < ρ → ContDiffAt ℝ 2 ζ ρ := fun ρ hρ _ ↦ by
    have hφ := ((solvesRadialPolarSystemOn_iff _ _ _ _ _).mp hsol
      ρ t₀ (hI_pos ρ hρ) ⟨hρ, ht₀⟩).2.2.2.1
    exact ((contDiffAt_const (c := (a t₀)⁻¹)).mul
      (hφ.sub (contDiffAt_const (c := b t₀)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ρ' ↦ by dsimp only; field_simp [hat₀]; ring)
  have heq2 : ∀ ρ ∈ I, 2 * deriv (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ * deriv ζ ρ +
      (r₀ ρ * f (r₀ ρ)) * radialOp ζ ρ = 0 := fun ρ hρ ↦
    (mul_eq_zero.mp ((solvesRadialPolarSystemOn_remark6_iff f g I T r₀ ζ a b
      ha_diff hb_diff hh_reg hζ_reg).mp hsol ρ hρ t₀ ht₀ (hI_pos ρ hρ)).2).resolve_left hat₀
  exact ⟨heq2, eq07b_converse hI_open hI_conn hI_pos hh_diff hh_ne hdζ_diff heq2⟩

end Section44RadialPhase

section Section45RadialQuadPhase

/-- Radially symmetric quadratic phase `(eq09b)`: `φ(ρ, t) = a(t) ρ² + b(t)`. -/
noncomputable def radialQuadPhase (a b : ℝ → ℝ) (ρ t : ℝ) : ℝ :=
  a t * ρ ^ 2 + b t

theorem radialQuadPhase_def : radialQuadPhase = fun a b ρ t ↦ a t * ρ ^ 2 + b t := by
  unfold radialQuadPhase; rfl

@[simp]
theorem radialQuadPhase_apply (a b : ℝ → ℝ) (ρ t : ℝ) :
    radialQuadPhase a b ρ t = a t * ρ ^ 2 + b t := by
  unfold radialQuadPhase; rfl

/-- Nonlinear ODE system `(eq10b)` on `T ⊆ ℝ` for `(eq09b)`. -/
def SolvesRadialQuadPhaseODEOn (f g : ℝ → ℝ) (T : Set ℝ) (r₀ a b : ℝ → ℝ) : Prop :=
  ∀ t ∈ T,
    DifferentiableAt ℝ r₀ t ∧ DifferentiableAt ℝ a t ∧ DifferentiableAt ℝ b t ∧
    deriv a t = -4 * a t ^ 2 * f (r₀ t) ∧
    deriv b t = g (r₀ t) ∧
    deriv r₀ t = -4 * a t * r₀ t * f (r₀ t)

theorem solvesRadialQuadPhaseODEOn_iff (f g : ℝ → ℝ) (T : Set ℝ) (r₀ a b : ℝ → ℝ) :
    SolvesRadialQuadPhaseODEOn f g T r₀ a b ↔
      ∀ t ∈ T,
        DifferentiableAt ℝ r₀ t ∧ DifferentiableAt ℝ a t ∧ DifferentiableAt ℝ b t ∧
        deriv a t = -4 * a t ^ 2 * f (r₀ t) ∧
        deriv b t = g (r₀ t) ∧
        deriv r₀ t = -4 * a t * r₀ t * f (r₀ t) :=
  Iff.rfl

private lemma radialQuadPhase_pde_identities {f g : ℝ → ℝ} {r₀ a b : ℝ → ℝ} {ρ t : ℝ}
    (hρ : ρ ≠ 0) (ha : DifferentiableAt ℝ a t) (hb : DifferentiableAt ℝ b t) :
    let φ := radialQuadPhase a b
    let h := fun (_ t' : ℝ) ↦ r₀ t' * f (r₀ t')
    (-r₀ t * deriv (fun t' ↦ φ ρ t') t + radialOp (fun ρ' ↦ h ρ' t) ρ -
        h ρ t * deriv (fun ρ' ↦ φ ρ' t) ρ ^ 2 + r₀ t * g (r₀ t) =
      -r₀ t * ((deriv a t + 4 * a t ^ 2 * f (r₀ t)) * ρ ^ 2 + (deriv b t - g (r₀ t)))) ∧
    (deriv (fun t' ↦ r₀ t') t + 2 * deriv (fun ρ' ↦ h ρ' t) ρ * deriv (fun ρ' ↦ φ ρ' t) ρ +
        h ρ t * radialOp (fun ρ' ↦ φ ρ' t) ρ =
      deriv r₀ t + 4 * a t * r₀ t * f (r₀ t)) := by
  dsimp only
  have hdt : deriv (fun t' ↦ radialQuadPhase a b ρ t') t = deriv a t * ρ ^ 2 + deriv b t := by
    simpa only [radialQuadPhase_apply] using
      ((ha.hasDerivAt.mul_const (ρ ^ 2)).fun_add hb.hasDerivAt).deriv
  have hdρ_at : ∀ r : ℝ, deriv (fun ρ' ↦ radialQuadPhase a b ρ' t) r = 2 * a t * r := fun r ↦ by
    have hd : HasDerivAt (fun ρ' ↦ a t * ρ' ^ 2 + b t) (2 * a t * r) r :=
      (((hasDerivAt_pow 2 r).const_mul (a t)).add_const (b t)).congr_deriv (by simp; ring)
    exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r' ↦ by
      simp only [radialQuadPhase_apply])).deriv
  have hrad_φ : radialOp (fun ρ' ↦ radialQuadPhase a b ρ' t) ρ = 4 * a t := by
    have heq : (fun r ↦ r * deriv (fun ρ' ↦ radialQuadPhase a b ρ' t) r) =
        fun r ↦ 2 * a t * r ^ 2 := by ext r; rw [hdρ_at r]; ring
    have hd2 : HasDerivAt (fun r ↦ 2 * a t * r ^ 2) (4 * a t * ρ) ρ :=
      ((hasDerivAt_pow 2 ρ).const_mul (2 * a t)).congr_deriv (by simp; ring)
    rw [radialOp_apply, heq, hd2.deriv]; field_simp [hρ]
  have hrad_h : radialOp (fun _ : ℝ ↦ r₀ t * f (r₀ t)) ρ = 0 := by simp [radialOp_apply]
  rw [hdt, hdρ_at ρ, hrad_φ, hrad_h, deriv_const', mul_zero, zero_mul, add_zero]
  constructor <;> ring

/-- Forward reduction `(eq10b) → (eq04b)` for `(eq09b)` on `{p : ℝ × ℝ | p.2 ∈ T}`. -/
theorem radialQuadPhase_solvesRadialPolarSystemOn {f g : ℝ → ℝ} {T : Set ℝ} {r₀ a b : ℝ → ℝ}
    (hr_diff : ∀ t ∈ T, DifferentiableAt ℝ r₀ t)
    (ha_diff : ∀ t ∈ T, DifferentiableAt ℝ a t) (hb_diff : ∀ t ∈ T, DifferentiableAt ℝ b t)
    (hode : SolvesRadialQuadPhaseODEOn f g T r₀ a b) :
    SolvesRadialPolarSystemOn f g {p : ℝ × ℝ | p.2 ∈ T}
      (fun _ t ↦ r₀ t) (radialQuadPhase a b) := by
  rw [solvesRadialPolarSystemOn_iff]; dsimp only
  rw [solvesRadialQuadPhaseODEOn_iff] at hode
  intro ρ t hρ ht; obtain ⟨_, _, _, e1, e2, e3⟩ := hode t ht
  obtain ⟨id1, id2⟩ := radialQuadPhase_pde_identities (f := f) (g := g) (r₀ := r₀)
    hρ.ne' (ha_diff t ht) (hb_diff t ht)
  dsimp only at id1 id2 ⊢
  refine ⟨hr_diff t ht,
    ((ha_diff t ht).hasDerivAt.mul_const (ρ ^ 2)).fun_add
      (hb_diff t ht).hasDerivAt |>.differentiableAt,
    contDiffAt_const,
    (contDiffAt_const.mul (contDiffAt_id.pow 2)).add contDiffAt_const, ?_, ?_⟩
  · rw [id1, e1, e2]; ring
  · rw [id2, e3]; ring

/-- Equivalence `(eq04b) ↔ (eq10b)` for `(eq09b)` on `{p : ℝ × ℝ | 0 < p.1 ∧ p.2 ∈ T}`
whenever `r₀(t) ≠ 0` on `T`, equating coefficients at two distinct positive radii. -/
theorem radialQuadPhase_solvesRadialPolarSystemOn_iff {f g : ℝ → ℝ} {T : Set ℝ}
    {r₀ a b : ℝ → ℝ} (hr_ne : ∀ t ∈ T, r₀ t ≠ 0)
    (hr_diff : ∀ t ∈ T, DifferentiableAt ℝ r₀ t)
    (ha_diff : ∀ t ∈ T, DifferentiableAt ℝ a t) (hb_diff : ∀ t ∈ T, DifferentiableAt ℝ b t) :
    SolvesRadialPolarSystemOn f g {p : ℝ × ℝ | 0 < p.1 ∧ p.2 ∈ T}
        (fun _ t ↦ r₀ t) (radialQuadPhase a b) ↔
      SolvesRadialQuadPhaseODEOn f g T r₀ a b := by
  refine ⟨fun hsys ↦ ?_, fun hode ↦ ?_⟩
  · rw [solvesRadialPolarSystemOn_iff] at hsys; dsimp only at hsys
    rw [solvesRadialQuadPhaseODEOn_iff]
    intro t ht
    have hP : ∀ ρ : ℝ, 0 < ρ →
        (deriv a t + 4 * a t ^ 2 * f (r₀ t)) * ρ ^ 2 + (deriv b t - g (r₀ t)) = 0 := fun ρ hρ ↦ by
      obtain ⟨id1, _⟩ := radialQuadPhase_pde_identities (f := f) (g := g) (r₀ := r₀)
        hρ.ne' (ha_diff t ht) (hb_diff t ht)
      have h1 := (hsys ρ t hρ ⟨hρ, ht⟩).2.2.2.2.1; dsimp only at id1 h1; rw [h1] at id1
      exact (mul_eq_zero.mp id1.symm).resolve_left (neg_ne_zero.mpr (hr_ne t ht))
    have h1 := hP 1 one_pos; have h2 := hP 2 (by norm_num)
    obtain ⟨_, id2⟩ := radialQuadPhase_pde_identities (f := f) (g := g) (r₀ := r₀)
      one_ne_zero (ha_diff t ht) (hb_diff t ht)
    have h3 := (hsys 1 t one_pos ⟨one_pos, ht⟩).2.2.2.2.2; dsimp only at id2 h3; rw [h3] at id2
    exact ⟨hr_diff t ht, ha_diff t ht, hb_diff t ht, by linarith, by linarith, by linarith⟩
  · have hpol := radialQuadPhase_solvesRadialPolarSystemOn hr_diff ha_diff hb_diff hode
    rw [solvesRadialPolarSystemOn_iff] at hpol ⊢
    exact fun ρ t hρ hm ↦ hpol ρ t hρ hm.2

private lemma radialQuadPhase_polarWave_iff {f g : ℝ → ℝ} {T : Set ℝ} {r₀ a b : ℝ → ℝ}
    (hT : IsOpen T) (hr_nonneg : ∀ t ∈ T, 0 ≤ r₀ t)
    (hr_diff : ∀ t ∈ T, DifferentiableAt ℝ r₀ t)
    (ha_diff : ∀ t ∈ T, DifferentiableAt ℝ a t) (hb_diff : ∀ t ∈ T, DifferentiableAt ℝ b t) :
    SolvesRadialNLSE2DOn f g {p : ℝ × ℝ | p.2 ∈ T}
        (fun ρ t ↦ (r₀ t : ℂ) * Complex.exp (((radialQuadPhase a b ρ t : ℝ) : ℂ) * Complex.I)) ↔
      SolvesRadialPolarSystemOn f g {p : ℝ × ℝ | p.2 ∈ T}
        (fun _ t ↦ r₀ t) (radialQuadPhase a b) :=
  solvesRadialNLSE2DOn_polarWave_iff f g {p : ℝ × ℝ | p.2 ∈ T}
    (fun _ t ↦ r₀ t) (radialQuadPhase a b) (hT.preimage continuous_snd)
    (fun _ t _ ht ↦ hr_nonneg t ht) (fun _ t _ ht ↦ hr_diff t ht)
    (fun ρ t _ ht ↦ ((ha_diff t ht).hasDerivAt.mul_const (ρ ^ 2)).fun_add
      (hb_diff t ht).hasDerivAt |>.differentiableAt)
    (fun _ _ _ _ ↦ contDiffAt_const)
    (fun _ _ _ _ ↦ (contDiffAt_const.mul (contDiffAt_id.pow 2)).add contDiffAt_const)

/-- Radial NLSE `(eq01c)` solution from `(eq10b)` when `0 ≤ r₀` on open `T`. -/
theorem radialQuadPhase_solvesRadialNLSE2DOn {f g : ℝ → ℝ} {T : Set ℝ} {r₀ a b : ℝ → ℝ}
    (hT : IsOpen T) (hr_nonneg : ∀ t ∈ T, 0 ≤ r₀ t)
    (hr_diff : ∀ t ∈ T, DifferentiableAt ℝ r₀ t)
    (ha_diff : ∀ t ∈ T, DifferentiableAt ℝ a t) (hb_diff : ∀ t ∈ T, DifferentiableAt ℝ b t)
    (hode : SolvesRadialQuadPhaseODEOn f g T r₀ a b) :
    SolvesRadialNLSE2DOn f g {p : ℝ × ℝ | p.2 ∈ T}
      (fun ρ t ↦ (r₀ t : ℂ) * Complex.exp (((radialQuadPhase a b ρ t : ℝ) : ℂ) * Complex.I)) :=
  (radialQuadPhase_polarWave_iff hT hr_nonneg hr_diff ha_diff hb_diff).mpr
    (radialQuadPhase_solvesRadialPolarSystemOn hr_diff ha_diff hb_diff hode)

/-- Equivalence between `SolvesRadialNLSE2DOn` for `(eq09b)` and `(eq10b)` when `0 < r₀` on open
`T`. -/
theorem radialQuadPhase_solvesRadialNLSE2DOn_iff {f g : ℝ → ℝ} {T : Set ℝ} {r₀ a b : ℝ → ℝ}
    (hT : IsOpen T) (hr_pos : ∀ t ∈ T, 0 < r₀ t)
    (hr_diff : ∀ t ∈ T, DifferentiableAt ℝ r₀ t)
    (ha_diff : ∀ t ∈ T, DifferentiableAt ℝ a t) (hb_diff : ∀ t ∈ T, DifferentiableAt ℝ b t) :
    SolvesRadialNLSE2DOn f g {p : ℝ × ℝ | p.2 ∈ T}
        (fun ρ t ↦ (r₀ t : ℂ) * Complex.exp (((radialQuadPhase a b ρ t : ℝ) : ℂ) * Complex.I)) ↔
      SolvesRadialQuadPhaseODEOn f g T r₀ a b := by
  rw [radialQuadPhase_polarWave_iff hT (fun t ht ↦ (hr_pos t ht).le) hr_diff ha_diff hb_diff]
  have heq : SolvesRadialPolarSystemOn f g {p : ℝ × ℝ | p.2 ∈ T}
        (fun _ t ↦ r₀ t) (radialQuadPhase a b) ↔
      SolvesRadialPolarSystemOn f g {p : ℝ × ℝ | 0 < p.1 ∧ p.2 ∈ T}
        (fun _ t ↦ r₀ t) (radialQuadPhase a b) := by
    rw [solvesRadialPolarSystemOn_iff, solvesRadialPolarSystemOn_iff]
    exact ⟨fun H ρ t hρ hm ↦ H ρ t hρ hm.2, fun H ρ t hρ ht ↦ H ρ t hρ ⟨hρ, ht⟩⟩
  rw [heq, radialQuadPhase_solvesRadialPolarSystemOn_iff (fun t ht ↦ (hr_pos t ht).ne')
    hr_diff ha_diff hb_diff]

/-- Cartesian lift of `(eq09b)`–`(eq10b)` to `SolvesNLSE2DOn` on
`{(x, y, t) | (x, y) ≠ (0, 0) ∧ t ∈ T}`. -/
theorem radialQuadPhase_solvesNLSE2DOn {f g : ℝ → ℝ} {T : Set ℝ} {r₀ a b : ℝ → ℝ}
    (hT : IsOpen T) (hr_nonneg : ∀ t ∈ T, 0 ≤ r₀ t)
    (hr_diff : ∀ t ∈ T, DifferentiableAt ℝ r₀ t)
    (ha_diff : ∀ t ∈ T, DifferentiableAt ℝ a t) (hb_diff : ∀ t ∈ T, DifferentiableAt ℝ b t)
    (hode : SolvesRadialQuadPhaseODEOn f g T r₀ a b) :
    SolvesNLSE2DOn f g {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0) ∧ p.2.2 ∈ T}
      (polarWave (fun _ _ t ↦ r₀ t) (fun x y t ↦ a t * (x ^ 2 + y ^ 2) + b t)) := by
  let w_rad : ℝ → ℝ → ℂ := fun ρ t ↦
    (r₀ t : ℂ) * Complex.exp (((radialQuadPhase a b ρ t : ℝ) : ℂ) * Complex.I)
  have hEq : polarWave (fun _ _ t ↦ r₀ t) (fun x y t ↦ a t * (x ^ 2 + y ^ 2) + b t) =
      fun x y t ↦ w_rad (Real.sqrt (x ^ 2 + y ^ 2)) t := by
    ext x y t; dsimp only [w_rad]; rw [polarWave_apply, radialQuadPhase_apply]
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg y))]
  have hSet : {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0) ∧ p.2.2 ∈ T} =
      {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0) ∧
        (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2), p.2.2) ∈ {q : ℝ × ℝ | q.2 ∈ T}} := by ext p; simp
  rw [hEq, hSet]
  refine (solvesNLSE2DOn_radialLift_on_iff f g {q : ℝ × ℝ | q.2 ∈ T} w_rad
      fun ρ t _ ht ↦ ?_).mpr
    (radialQuadPhase_solvesRadialNLSE2DOn hT hr_nonneg hr_diff ha_diff hb_diff hode)
  dsimp only [w_rad]
  have heq : (fun ρ' ↦ (f ‖(r₀ t : ℂ) * Complex.exp (((radialQuadPhase a b ρ' t : ℝ) : ℂ) *
        Complex.I)‖ : ℂ) * ((r₀ t : ℂ) * Complex.exp (((radialQuadPhase a b ρ' t : ℝ) : ℂ) *
        Complex.I))) =
      fun ρ' ↦ ((r₀ t * f (r₀ t) : ℝ) : ℂ) *
        Complex.exp (((a t * ρ' ^ 2 + b t : ℝ) : ℂ) * Complex.I) := by
    ext ρ'
    have hnorm : ‖(r₀ t : ℂ) * Complex.exp (((radialQuadPhase a b ρ' t : ℝ) : ℂ) * Complex.I)‖ =
        r₀ t := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr_nonneg t ht),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hnorm, radialQuadPhase_apply, Complex.ofReal_mul]; ring
  rw [heq]
  exact contDiffAt_const.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp ρ
    ((contDiffAt_const.mul (contDiffAt_id.pow 2)).add contDiffAt_const)).mul contDiffAt_const).cexp

/-- First integral `(eq10c)`: from `a' = -4 a² f(r₀)` and `r₀' = -4 a r₀ f(r₀)` on a
connected open interval `I` where `r₀ ≠ 0`, `deriv (a / r₀) = 0` and `a = C₁ r₀`. -/
theorem eq10c_firstIntegral {f : ℝ → ℝ} {I : Set ℝ} {r₀ a : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hr₀_diff : ∀ t ∈ I, DifferentiableAt ℝ r₀ t) (ha_diff : ∀ t ∈ I, DifferentiableAt ℝ a t)
    (hr₀_ne : ∀ t ∈ I, r₀ t ≠ 0)
    (ha_ode : ∀ t ∈ I, deriv a t = -4 * a t ^ 2 * f (r₀ t))
    (hr₀_ode : ∀ t ∈ I, deriv r₀ t = -4 * a t * r₀ t * f (r₀ t)) :
    (∀ t ∈ I, deriv (fun s ↦ a s / r₀ s) t = 0) ∧ ∃ C₁ : ℝ, ∀ t ∈ I, a t = C₁ * r₀ t := by
  have hhd : ∀ t ∈ I, HasDerivAt (fun s ↦ a s / r₀ s) 0 t := fun t ht ↦ by
    have h := (ha_diff t ht).hasDerivAt.fun_div (hr₀_diff t ht).hasDerivAt (hr₀_ne t ht)
    refine h.congr_deriv ?_
    rw [ha_ode t ht, hr₀_ode t ht]; field_simp [hr₀_ne t ht]; ring
  obtain ⟨C₁, hC₁⟩ := const_of_hasDerivAt_zero hI_open hI_conn hhd
  exact ⟨fun t ht ↦ (hhd t ht).deriv, C₁, fun t ht ↦ (div_eq_iff (hr₀_ne t ht)).mp (hC₁ t ht)⟩

/-- Elimination `(eq10c)`–`(eq10d)` directly from `SolvesRadialQuadPhaseODEOn`. -/
theorem eq10c_firstIntegral_of_ode {f g : ℝ → ℝ} {I : Set ℝ} {r₀ a b : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hr₀_diff : ∀ t ∈ I, DifferentiableAt ℝ r₀ t) (ha_diff : ∀ t ∈ I, DifferentiableAt ℝ a t)
    (hr₀_ne : ∀ t ∈ I, r₀ t ≠ 0) (hode : SolvesRadialQuadPhaseODEOn f g I r₀ a b) :
    (∀ t ∈ I, deriv (fun s ↦ a s / r₀ s) t = 0) ∧
      ∃ C₁ : ℝ, ∀ t ∈ I, a t = C₁ * r₀ t ∧ deriv r₀ t = -4 * C₁ * r₀ t ^ 2 * f (r₀ t) := by
  rw [solvesRadialQuadPhaseODEOn_iff] at hode
  obtain ⟨hderiv, C₁, hC₁⟩ := eq10c_firstIntegral hI_open hI_conn hr₀_diff ha_diff hr₀_ne
    (fun t ht ↦ (hode t ht).2.2.2.1) (fun t ht ↦ (hode t ht).2.2.2.2.2)
  exact ⟨hderiv, C₁, fun t ht ↦ ⟨hC₁ t ht, by rw [(hode t ht).2.2.2.2.2, hC₁ t ht]; ring⟩⟩

/-- Algebraic elimination `(eq10d)`: `a = C₁ r₀` and `r₀' = -4 a r₀ f(r₀)` give
`r₀' = -4 C₁ r₀² f(r₀)`. -/
theorem eq10d_of_eq10c {f : ℝ → ℝ} {r₀ a : ℝ → ℝ} {C₁ t : ℝ}
    (ha : a t = C₁ * r₀ t) (hr₀_ode : deriv r₀ t = -4 * a t * r₀ t * f (r₀ t)) :
    deriv r₀ t = -4 * C₁ * r₀ t ^ 2 * f (r₀ t) := by rw [hr₀_ode, ha]; ring

/-- Implicit quadrature `(eq10e)`: `r₀' = -4 C₁ r₀² f(r₀)` yields
`∫ s in r₁..r₀(t), (s² f(s))⁻¹ = C₂ - 4 C₁ t`. -/
theorem eq10e_implicitQuadrature {f : ℝ → ℝ} {I J : Set ℝ} {r₀ : ℝ → ℝ} {C₁ r₁ : ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hr₁ : r₁ ∈ J)
    (hmaps : Set.MapsTo r₀ I J) (hf_cont : ContinuousOn f J)
    (hr_ne : ∀ s ∈ J, s ≠ 0) (hf_ne : ∀ s ∈ J, f s ≠ 0)
    (hr₀_diff : ∀ t ∈ I, DifferentiableAt ℝ r₀ t)
    (hr₀_ode : ∀ t ∈ I, deriv r₀ t = -4 * C₁ * r₀ t ^ 2 * f (r₀ t)) :
    (∀ t ∈ I, deriv (fun t' ↦ ∫ s in r₁..r₀ t', (s ^ 2 * f s)⁻¹) t = -4 * C₁) ∧
      ∃ C₂ : ℝ, ∀ t ∈ I, ∫ s in r₁..r₀ t, (s ^ 2 * f s)⁻¹ = C₂ - 4 * C₁ * t := by
  have hkern : ContinuousOn (fun s ↦ (s ^ 2 * f s)⁻¹) J :=
    ((continuousOn_id.pow 2).mul hf_cont).inv₀ fun s hs ↦
      mul_ne_zero (pow_ne_zero 2 (hr_ne s hs)) (hf_ne s hs)
  have hhd : ∀ t ∈ I, HasDerivAt (fun t' ↦ ∫ s in r₁..r₀ t', (s ^ 2 * f s)⁻¹) (-4 * C₁) t :=
    fun t ht ↦ by
      have hrt := hmaps ht
      refine ((hasDerivAt_integral_on hJ_open hJ_conv hr₁ hrt hkern).comp t
        (hr₀_diff t ht).hasDerivAt).congr_deriv ?_
      rw [hr₀_ode t ht]; field_simp [hr_ne (r₀ t) hrt, hf_ne (r₀ t) hrt]
  obtain ⟨C₂, hC₂⟩ := const_of_hasDerivAt_zero hI_open hI_conn fun t ht ↦
    ((hhd t ht).fun_add ((hasDerivAt_id' t).const_mul (4 * C₁))).congr_deriv (by ring)
  exact ⟨fun t ht ↦ (hhd t ht).deriv, C₂, fun t ht ↦ by linarith [hC₂ t ht]⟩

/-- Converse of `(eq10e)`: differentiating `∫ s in r₁..r₀(t), (s² f(s))⁻¹ = C₂ - 4 C₁ t` yields
`r₀' = -4 C₁ r₀² f(r₀)` on open `I`. -/
theorem eq10d_of_implicitQuadrature {f : ℝ → ℝ} {I J : Set ℝ} {r₀ : ℝ → ℝ} {C₁ C₂ r₁ : ℝ}
    (hI_open : IsOpen I) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hr₁ : r₁ ∈ J)
    (hmaps : Set.MapsTo r₀ I J) (hf_cont : ContinuousOn f J)
    (hr_ne : ∀ s ∈ J, s ≠ 0) (hf_ne : ∀ s ∈ J, f s ≠ 0)
    (hr₀_diff : ∀ t ∈ I, DifferentiableAt ℝ r₀ t)
    (himp : ∀ t ∈ I, ∫ s in r₁..r₀ t, (s ^ 2 * f s)⁻¹ = C₂ - 4 * C₁ * t) :
    ∀ t ∈ I, deriv r₀ t = -4 * C₁ * r₀ t ^ 2 * f (r₀ t) := by
  have hkern : ContinuousOn (fun s ↦ (s ^ 2 * f s)⁻¹) J :=
    ((continuousOn_id.pow 2).mul hf_cont).inv₀ fun s hs ↦
      mul_ne_zero (pow_ne_zero 2 (hr_ne s hs)) (hf_ne s hs)
  intro t ht; have hrt := hmaps ht
  have hL := (hasDerivAt_integral_on hJ_open hJ_conv hr₁ hrt hkern).comp t
    (hr₀_diff t ht).hasDerivAt
  have hR : HasDerivAt (fun t' ↦ C₂ - 4 * C₁ * t') (-4 * C₁) t :=
    ((hasDerivAt_const t C₂).sub ((hasDerivAt_id' t).const_mul (4 * C₁))).congr_deriv (by ring)
  have hev : (fun t' ↦ ∫ s in r₁..r₀ t', (s ^ 2 * f s)⁻¹) =ᶠ[𝓝 t] fun t' ↦ C₂ - 4 * C₁ * t' :=
    Filter.eventually_of_mem (hI_open.mem_nhds ht) himp
  have heq : (r₀ t ^ 2 * f (r₀ t))⁻¹ * deriv r₀ t = -4 * C₁ :=
    hL.deriv.symm.trans (hev.deriv_eq.trans hR.deriv)
  field_simp [hr_ne (r₀ t) hrt, hf_ne (r₀ t) hrt] at heq ⊢; linarith

/-- Forward quadrature `(eq10f)`: `b(t) = ∫ s in t₀..t, g(r₀(s)) + C₃` has derivative `g(r₀(t))`.
-/
theorem eq10f_b_quadrature_hasDerivAt {g r₀ : ℝ → ℝ} {I : Set ℝ} (C₃ t₀ : ℝ)
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (ht₀ : t₀ ∈ I)
    (hgr_cont : ContinuousOn (fun s ↦ g (r₀ s)) I) :
    ∀ t ∈ I, HasDerivAt (fun t' ↦ (∫ s in t₀..t', g (r₀ s)) + C₃) (g (r₀ t)) t := fun _ ht ↦
  (hasDerivAt_integral_on hI_open hI_conv ht₀ ht hgr_cont).add_const C₃

/-- Converse quadrature `(eq10f)`: any differentiable solution of `b' = g(r₀)` on open convex `I`
has the form `b(t) = ∫ s in t₀..t, g(r₀(s)) + C₃`. -/
theorem eq10f_b_quadrature {g r₀ b : ℝ → ℝ} {I : Set ℝ} (t₀ : ℝ)
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (ht₀ : t₀ ∈ I)
    (hgr_cont : ContinuousOn (fun s ↦ g (r₀ s)) I)
    (hb_diff : ∀ t ∈ I, DifferentiableAt ℝ b t) (hb_ode : ∀ t ∈ I, deriv b t = g (r₀ t)) :
    ∃ C₃ : ℝ, ∀ t ∈ I, b t = (∫ s in t₀..t, g (r₀ s)) + C₃ := by
  obtain ⟨C₃, hC₃⟩ := const_of_hasDerivAt_zero hI_open hI_conv.isPreconnected fun t ht ↦ by
    have hb1 : HasDerivAt b (g (r₀ t)) t := by rw [← hb_ode t ht]; exact (hb_diff t ht).hasDerivAt
    exact (hb1.fun_sub (hasDerivAt_integral_on hI_open hI_conv ht₀ ht hgr_cont)).congr_deriv
      (sub_self _)
  exact ⟨C₃, fun t ht ↦ by linarith [hC₃ t ht]⟩

/-- Section 4.5 `b(r)` quadrature (`Polyanin_arXiv_2026.03.02v2.tex:1175-1178`):
when `C₁ ≠ 0` and `r₀' = -4 C₁ r₀² f(r₀)`, the function
`b(t) = -(4 C₁)⁻¹ ∫ s in r₁..r₀(t), g(s) / (s² f(s)) + C₃` has derivative `g(r₀(t))`. -/
theorem eq10f_b_quadrature_of_r_hasDerivAt {f g r₀ : ℝ → ℝ} {I J : Set ℝ} {C₁ C₃ r₁ : ℝ}
    (hC₁ : C₁ ≠ 0) (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hr₁ : r₁ ∈ J)
    (hmaps : Set.MapsTo r₀ I J) (hf_cont : ContinuousOn f J) (hg_cont : ContinuousOn g J)
    (hr_ne : ∀ s ∈ J, s ≠ 0) (hf_ne : ∀ s ∈ J, f s ≠ 0)
    (hr₀_diff : ∀ t ∈ I, DifferentiableAt ℝ r₀ t)
    (hr₀_ode : ∀ t ∈ I, deriv r₀ t = -4 * C₁ * r₀ t ^ 2 * f (r₀ t)) :
    ∀ t ∈ I, HasDerivAt (fun t' ↦ -(4 * C₁)⁻¹ * (∫ s in r₁..r₀ t', g s / (s ^ 2 * f s)) + C₃)
      (g (r₀ t)) t := by
  have hkern : ContinuousOn (fun s ↦ g s / (s ^ 2 * f s)) J :=
    hg_cont.div ((continuousOn_id.pow 2).mul hf_cont) fun s hs ↦
      mul_ne_zero (pow_ne_zero 2 (hr_ne s hs)) (hf_ne s hs)
  intro t ht; have hrt := hmaps ht
  have hQ := (hasDerivAt_integral_on hJ_open hJ_conv hr₁ hrt hkern).comp t
    (hr₀_diff t ht).hasDerivAt
  refine ((hQ.const_mul (-(4 * C₁)⁻¹)).add_const C₃).congr_deriv ?_
  rw [hr₀_ode t ht]; field_simp [hC₁, hr_ne (r₀ t) hrt, hf_ne (r₀ t) hrt]

/-- Section 4.5 `b(r)` quadrature converse (`Polyanin_arXiv_2026.03.02v2.tex:1175-1178`):
any differentiable solution of `b' = g(r₀)` along `r₀' = -4 C₁ r₀² f(r₀)` with `C₁ ≠ 0`
equals `-(4 C₁)⁻¹ ∫ s in r₁..r₀(t), g(s) / (s² f(s)) + C₃`. -/
theorem eq10f_b_quadrature_of_r {f g r₀ b : ℝ → ℝ} {I J : Set ℝ} {C₁ r₁ : ℝ}
    (hC₁ : C₁ ≠ 0) (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hr₁ : r₁ ∈ J)
    (hmaps : Set.MapsTo r₀ I J) (hf_cont : ContinuousOn f J) (hg_cont : ContinuousOn g J)
    (hr_ne : ∀ s ∈ J, s ≠ 0) (hf_ne : ∀ s ∈ J, f s ≠ 0)
    (hr₀_diff : ∀ t ∈ I, DifferentiableAt ℝ r₀ t)
    (hr₀_ode : ∀ t ∈ I, deriv r₀ t = -4 * C₁ * r₀ t ^ 2 * f (r₀ t))
    (hb_diff : ∀ t ∈ I, DifferentiableAt ℝ b t) (hb_ode : ∀ t ∈ I, deriv b t = g (r₀ t)) :
    ∃ C₃ : ℝ, ∀ t ∈ I, b t = -(4 * C₁)⁻¹ * (∫ s in r₁..r₀ t, g s / (s ^ 2 * f s)) + C₃ := by
  have hb0 := eq10f_b_quadrature_of_r_hasDerivAt (C₃ := 0) hC₁ hJ_open hJ_conv hr₁ hmaps hf_cont
    hg_cont hr_ne hf_ne hr₀_diff hr₀_ode
  obtain ⟨C₃, hC₃⟩ := const_of_hasDerivAt_zero hI_open hI_conn fun t ht ↦ by
    have hb1 : HasDerivAt b (g (r₀ t)) t := by rw [← hb_ode t ht]; exact (hb_diff t ht).hasDerivAt
    have hb0' : HasDerivAt (fun t' ↦ -(4 * C₁)⁻¹ * ∫ s in r₁..r₀ t', g s / (s ^ 2 * f s))
        (g (r₀ t)) t := by simpa using hb0 t ht
    exact (hb1.fun_sub hb0').congr_deriv (sub_self _)
  exact ⟨C₃, fun t ht ↦ by linarith [hC₃ t ht]⟩

/-- Synthesis `(eq10c)`–`(eq10f)` & `b(r)` quadrature: any solution `r₀` of `(eq10d)` with
`C₁ ≠ 0` yields a solution `(r₀, C₁ r₀, b)` of `(eq10b)` via the Section 4.5 formula for `b(r)`
(`Polyanin_arXiv_2026.03.02v2.tex:1175-1178`). -/
theorem eq10_reduced_solvesRadialQuadPhaseODEOn {f g r₀ : ℝ → ℝ} {I J : Set ℝ}
    {C₁ C₃ r₁ : ℝ} (hC₁ : C₁ ≠ 0)
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hr₁ : r₁ ∈ J)
    (hmaps : Set.MapsTo r₀ I J) (hf_cont : ContinuousOn f J) (hg_cont : ContinuousOn g J)
    (hr_ne : ∀ s ∈ J, s ≠ 0) (hf_ne : ∀ s ∈ J, f s ≠ 0)
    (hr₀_diff : ∀ t ∈ I, DifferentiableAt ℝ r₀ t)
    (hr₀_ode : ∀ t ∈ I, deriv r₀ t = -4 * C₁ * r₀ t ^ 2 * f (r₀ t)) :
    let a : ℝ → ℝ := fun t ↦ C₁ * r₀ t
    let b : ℝ → ℝ := fun t ↦ -(4 * C₁)⁻¹ * (∫ s in r₁..r₀ t, g s / (s ^ 2 * f s)) + C₃
    SolvesRadialQuadPhaseODEOn f g I r₀ a b := by
  intro a b; rw [solvesRadialQuadPhaseODEOn_iff]
  have hb_hd := eq10f_b_quadrature_of_r_hasDerivAt (C₃ := C₃) hC₁ hJ_open hJ_conv hr₁ hmaps hf_cont
    hg_cont hr_ne hf_ne hr₀_diff hr₀_ode
  intro t ht
  have ha_hd : HasDerivAt a (-4 * a t ^ 2 * f (r₀ t)) t :=
    ((hr₀_diff t ht).hasDerivAt.const_mul C₁).congr_deriv (by rw [hr₀_ode t ht]; dsimp [a]; ring)
  exact ⟨hr₀_diff t ht, ha_hd.differentiableAt, (hb_hd t ht).differentiableAt,
    ha_hd.deriv, (hb_hd t ht).deriv, by rw [hr₀_ode t ht]; dsimp [a]; ring⟩

/-- Concrete non-vacuous closed-form witness for Section 4.5 `(eq09b)`–`(eq10f)`:
`f ≡ 1`, `g ≡ 0`, `r₀(t) = (4 C₁ t + C₀)⁻¹`, `a(t) = C₁ r₀(t)`, `b(t) = C₃` on
`T = {t | 0 < 4 C₁ t + C₀}` whenever `C₁ ≠ 0 ∨ 0 < C₀`. -/
theorem eq10_closedForm_witness (C₁ C₀ C₃ : ℝ) (hC : C₁ ≠ 0 ∨ 0 < C₀) :
    let T : Set ℝ := {t : ℝ | 0 < 4 * C₁ * t + C₀}
    let r₀ : ℝ → ℝ := fun t ↦ (4 * C₁ * t + C₀)⁻¹
    let a : ℝ → ℝ := fun t ↦ C₁ * r₀ t
    let b : ℝ → ℝ := fun _ ↦ C₃
    T.Nonempty ∧ (∀ t ∈ T, 0 < r₀ t) ∧
      (∀ t ∈ T, ∀ r₁ : ℝ, 0 < r₁ →
        ∫ s in r₁..r₀ t, (s ^ 2 * (1 : ℝ))⁻¹ = (r₁⁻¹ - C₀) - 4 * C₁ * t) ∧
      SolvesRadialQuadPhaseODEOn (fun _ ↦ 1) (fun _ ↦ 0) T r₀ a b ∧
      SolvesRadialPolarSystemOn (fun _ ↦ 1) (fun _ ↦ 0) {p : ℝ × ℝ | p.2 ∈ T}
        (fun _ t ↦ r₀ t) (radialQuadPhase a b) ∧
      SolvesRadialNLSE2DStandardOn (fun _ ↦ 0) {p : ℝ × ℝ | p.2 ∈ T}
        (fun ρ t ↦ (r₀ t : ℂ) * Complex.exp (((radialQuadPhase a b ρ t : ℝ) : ℂ) * Complex.I)) ∧
      SolvesNLSE2DStandardOn (fun _ ↦ 0)
        {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0) ∧ p.2.2 ∈ T}
        (polarWave (fun _ _ t ↦ r₀ t) (fun x y t ↦ a t * (x ^ 2 + y ^ 2) + b t)) := by
  intro T r₀ a b
  have hT_open : IsOpen T :=
    isOpen_lt continuous_const ((continuous_const.mul continuous_id).add continuous_const)
  have hT_ne : T.Nonempty := by
    rcases hC with h1 | h0
    · refine ⟨(1 - C₀) / (4 * C₁), ?_⟩
      change 0 < 4 * C₁ * ((1 - C₀) / (4 * C₁)) + C₀
      rw [mul_div_cancel₀ _ (mul_ne_zero four_ne_zero h1)]; norm_num
    · exact ⟨0, by simpa [T] using h0⟩
  have hr₀_pos : ∀ t ∈ T, 0 < r₀ t := fun t ht ↦ inv_pos.mpr ht
  have hr₀_hd : ∀ t ∈ T, HasDerivAt r₀ (-4 * C₁ * r₀ t ^ 2 * 1) t := fun t ht ↦ by
    have hden : HasDerivAt (fun s ↦ 4 * C₁ * s + C₀) (4 * C₁) t := by
      simpa using ((hasDerivAt_id' t).const_mul (4 * C₁)).add_const C₀
    refine (hden.inv (ht : 0 < 4 * C₁ * t + C₀).ne').congr_deriv ?_
    dsimp only [r₀]; rw [div_eq_mul_inv, ← inv_pow]; ring
  have ha_hd : ∀ t ∈ T, HasDerivAt a (-4 * a t ^ 2 * 1) t := fun t ht ↦
    ((hr₀_hd t ht).const_mul C₁).congr_deriv (by dsimp only [a]; ring)
  have hode : SolvesRadialQuadPhaseODEOn (fun _ ↦ 1) (fun _ ↦ 0) T r₀ a b := by
    rw [solvesRadialQuadPhaseODEOn_iff]
    exact fun t ht ↦ ⟨(hr₀_hd t ht).differentiableAt, (ha_hd t ht).differentiableAt,
      differentiableAt_const C₃, (ha_hd t ht).deriv, deriv_const t C₃, by
      rw [(hr₀_hd t ht).deriv]; dsimp only [a]; ring⟩
  have hint : ∀ t ∈ T, ∀ r₁ : ℝ, 0 < r₁ →
      ∫ s in r₁..r₀ t, (s ^ 2 * (1 : ℝ))⁻¹ = (r₁⁻¹ - C₀) - 4 * C₁ * t := fun t ht r₁ hr₁ ↦ by
    have hpos : ∀ s ∈ Set.uIcc r₁ (r₀ t), 0 < s := fun s hs ↦
      lt_of_lt_of_le (lt_min hr₁ (hr₀_pos t ht)) ((Set.mem_uIcc.mp hs).elim
        (fun h ↦ le_trans (min_le_left _ _) h.1) (fun h ↦ le_trans (min_le_right _ _) h.1))
    have hcont : ContinuousOn (fun s : ℝ ↦ (s ^ 2 * (1 : ℝ))⁻¹) (Set.uIcc r₁ (r₀ t)) :=
      ((continuousOn_id.pow 2).mul continuousOn_const).inv₀ fun s hs ↦
        by simpa using pow_ne_zero 2 (hpos s hs).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ ((hasDerivAt_inv (hpos s hs).ne').neg).congr_deriv (by simp))
      hcont.intervalIntegrable]
    dsimp only [r₀]; simp only [Pi.neg_apply, inv_inv]; ring
  have hpol := radialQuadPhase_solvesRadialPolarSystemOn
    (fun t ht ↦ (hr₀_hd t ht).differentiableAt)
    (fun t ht ↦ (ha_hd t ht).differentiableAt) (fun _ _ ↦ differentiableAt_const _) hode
  have hrad := radialQuadPhase_solvesRadialNLSE2DOn hT_open (fun t ht ↦ (hr₀_pos t ht).le)
    (fun t ht ↦ (hr₀_hd t ht).differentiableAt) (fun t ht ↦ (ha_hd t ht).differentiableAt)
    (fun _ _ ↦ differentiableAt_const _) hode
  have hcart := radialQuadPhase_solvesNLSE2DOn hT_open (fun t ht ↦ (hr₀_pos t ht).le)
    (fun t ht ↦ (hr₀_hd t ht).differentiableAt) (fun t ht ↦ (ha_hd t ht).differentiableAt)
    (fun _ _ ↦ differentiableAt_const _) hode
  rw [solvesRadialNLSE2DOn_one_iff] at hrad; rw [solvesNLSE2DOn_one_iff] at hcart
  exact ⟨hT_ne, hr₀_pos, hint, hode, hpol, hrad, hcart⟩

end Section45RadialQuadPhase

end Papers.arxiv_2512_07382
