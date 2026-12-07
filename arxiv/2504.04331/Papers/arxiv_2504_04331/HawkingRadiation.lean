module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Övgün, Mohsen Fathi, "Shedding Light on
   Gravity: Black Hole Shadows and Lensing Signatures in Lorentz Gauge Theory", arXiv:2504.04331
   (v2), https://arxiv.org/abs/2504.04331, DOI: https://doi.org/10.1016/j.nuclphysb.2025.117063.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_04331.Defs
public import Papers.arxiv_2504_04331.DiagMetric
public import Papers.arxiv_2504_04331.DiagSymmetry
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2504_04331.DiagCurvature

/-!
# Hawking Radiation via the Jacobi Metric Tunneling Method and Killing Surface Gravity

Formalization of Section 3 of Övgün and Fathi (`arXiv:2504.04331`, `eq:NearHorizonAction` and
Hawking radiation via Jacobi metric tunneling):

- **3D Jacobi metric and radial speed**: azimuthal Killing symmetry `∂_φ` of
  `(lgtJacobiMetric A₀ mS mP E m).toNondegenerateMetric`, radial line element in
  `TauCeti.WithMetric (lgtJacobiMetric A₀ mS mP E m)`, and outgoing radial momentum `p_r > 0`.
- **Near-horizon expansion**: exact remainder formula
  `f(r) - 2 κ̃ (r - r_h) = -(2 κ̃ / r) (r - r_h)^2` and `IsBigO` asymptotics for `f(r)`, `1/f(r)`,
  and the near-horizon radial integrand.
- **Contour integral, WKB tunneling rate, and Hawking temperature**: upper and lower semicircular
  contours evaluating to `∓ i π`, vanishing of the regular `m^2 / (2 E)` integral
  (`lgtRegularMassIntegral_eq`, `tendsto_lgtRegularMassIntegral_zero`) and `O(1)` remainder as
  `ε → 0`, WKB tunneling rate `Γ = exp(-2 π E / (ℏ κ̃))`, Boltzmann identification
  `T_H = m_P^2 / (A₀^4 m_S) = 1 / (8 π M A₀^4)`, and strict antitone monotonicity in `m_S` and
  `|A₀|`.
- **4D Killing surface gravity**: exact invariant contraction
  `-(1 / 2) ∇_μ χ_ν ∇^μ χ^ν = (f'(r) / 2)^2` for `χ = ∂_t` on `lgtMetric4D` and its horizon
  limit `κ̃ = f'(r_h) / 2`.
- **Non-vacuity**: explicit parameter witness in `lgtJacobiDomain` and `lgtDomain4D`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Set TauCeti TauCeti.Manifold
open TopologicalSpace
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2504_04331

section JacobiMetricAndRadialSpeed

private lemma lgtHorizon_ne_zero {A₀ mS mP : ℝ} (hA : A₀ ≠ 0) (hmS : mS ≠ 0) (hmP : mP ≠ 0) :
    lgtHorizon A₀ mS mP ≠ 0 := by
  rw [lgtHorizon_def]; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; positivity

private lemma fderiv_lgtJacobiDiag_phi (A₀ mS mP E m : ℝ) (i : Fin 3)
    (y : lgtJacobiDomain A₀ mS mP E m) :
    fderiv ℝ (lgtJacobiDiag A₀ mS mP E m i) y.1 (coordBasis 3 2) = 0 := by
  have hdiff : DifferentiableAt ℝ (lgtJacobiDiag A₀ mS mP E m i) y.1 :=
    ((contDiffOn_lgtJacobiDiag A₀ mS mP E m i).contDiffAt
      ((lgtJacobiDomain A₀ mS mP E m).isOpen.mem_nhds y.2)).differentiableAt (by simp)
  have hconst : (fun s : ℝ ↦ lgtJacobiDiag A₀ mS mP E m i (y.1 + s • coordBasis 3 2)) =
      fun _ ↦ lgtJacobiDiag A₀ mS mP E m i y.1 := funext fun s ↦ by
    have h0 : (y.1 + s • coordBasis 3 2) 0 = y.1 0 := by simp [PiLp.add_apply, PiLp.smul_apply]
    have h1 : (y.1 + s • coordBasis 3 2) 1 = y.1 1 := by simp [PiLp.add_apply, PiLp.smul_apply]
    match i with | 0 => simp [h0] | 1 => simp [h0] | 2 => simp [h0, h1]
  exact fderiv_apply_coordBasis_eq_of_hasDerivAt hdiff (hconst ▸ hasDerivAt_const 0 _)

/-- The azimuthal coordinate field `∂_φ` (`coordVec _ 2`) is a Killing vector field of the 3D
Jacobi Riemannian metric `lgtJacobiMetric`. -/
theorem lgtJacobiMetric_isKillingField_phi (A₀ mS mP E m : ℝ) :
    (lgtJacobiMetric A₀ mS mP E m).toNondegenerateMetric.IsKillingField
      (lgtJacobiMetric A₀ mS mP E m).toNondegenerateMetric.leviCivitaConnection
      (coordVec (lgtJacobiDomain A₀ mS mP E m) 2) := by
  rw [lgtJacobiMetric_def, diagRiemannianMetric_toNondegenerateMetric]
  exact diagMetric_isKillingField_coordVec (lgtJacobiDomain A₀ mS mP E m)
    (lgtJacobiDiag A₀ mS mP E m) (contDiffOn_lgtJacobiDiag A₀ mS mP E m)
    (fun i x hx ↦ (lgtJacobiDiag_pos A₀ mS mP E m i x hx).ne') 2
    (fun i y ↦ fderiv_lgtJacobiDiag_phi A₀ mS mP E m i y)

private lemma radialCurve_eq_linComb (r : ℝ → ℝ) (θ₀ φ₀ t : ℝ) :
    (!₂[r t, θ₀, φ₀] : EuclideanSpace ℝ (Fin 3)) =
      r t • coordBasis 3 0 + θ₀ • coordBasis 3 1 + φ₀ • coordBasis 3 2 := by
  ext i; fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply]

private lemma radialCurve_deriv_apply {r : ℝ → ℝ} (θ₀ φ₀ : ℝ) {s : ℝ}
    (hr : DifferentiableAt ℝ r s) :
    deriv (fun t : ℝ ↦ (!₂[r t, θ₀, φ₀] : EuclideanSpace ℝ (Fin 3))) s =
      deriv r s • coordBasis 3 0 := by
  rw [show (fun t : ℝ ↦ (!₂[r t, θ₀, φ₀] : EuclideanSpace ℝ (Fin 3))) =
      fun t : ℝ ↦ r t • coordBasis 3 0 + θ₀ • coordBasis 3 1 + φ₀ • coordBasis 3 2 from
    funext (radialCurve_eq_linComb r θ₀ φ₀)]
  have hd : HasDerivAt
      (fun t : ℝ ↦ r t • coordBasis 3 0 + θ₀ • coordBasis 3 1 + φ₀ • coordBasis 3 2)
      (deriv r s • coordBasis 3 0 + 0 + 0) s :=
    ((hr.hasDerivAt.smul_const (coordBasis 3 0)).add (hasDerivAt_const s _)).add
      (hasDerivAt_const s _)
  simpa using hd.deriv

private lemma radialCurve_mdifferentiableAt {A₀ mS mP E m : ℝ} {r : ℝ → ℝ} (θ₀ φ₀ : ℝ)
    (hmem : ∀ t : ℝ, (!₂[r t, θ₀, φ₀] : EuclideanSpace ℝ (Fin 3)) ∈
      lgtJacobiDomain A₀ mS mP E m)
    {s : ℝ} (hr : DifferentiableAt ℝ r s) :
    let γ : ℝ → lgtJacobiDomain A₀ mS mP E m := fun t ↦ ⟨!₂[r t, θ₀, φ₀], hmem t⟩
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ s := by
  intro γ
  have hval : DifferentiableAt ℝ (Subtype.val ∘ γ) s := by
    rw [show (Subtype.val ∘ γ) =
        fun t : ℝ ↦ r t • coordBasis 3 0 + θ₀ • coordBasis 3 1 + φ₀ • coordBasis 3 2 from
      funext (radialCurve_eq_linComb r θ₀ φ₀)]
    exact ((hr.smul_const (coordBasis 3 0)).add (differentiableAt_const _)).add
      (differentiableAt_const _)
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
    (P := DifferentiableWithinAtProp 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    γ Set.univ s).mp (mdifferentiableAt_iff_differentiableAt.mpr hval)

/-- Squared radial speed along a radial curve `s ↦ !₂[r s, θ₀, φ₀]` in the 3D Jacobi manifold
`TauCeti.WithMetric (lgtJacobiMetric A₀ mS mP E m)` (Eqs. `(22)`–`(23)`). -/
theorem lgtJacobiMetric_radial_speed_sq {A₀ mS mP E m : ℝ} {r : ℝ → ℝ} (θ₀ φ₀ : ℝ)
    (hmem : ∀ t : ℝ, (!₂[r t, θ₀, φ₀] : EuclideanSpace ℝ (Fin 3)) ∈
      lgtJacobiDomain A₀ mS mP E m)
    {s : ℝ} (hr : DifferentiableAt ℝ r s) :
    let gm := lgtJacobiMetric A₀ mS mP E m
    let γ : ℝ → lgtJacobiDomain A₀ mS mP E m := fun t ↦ ⟨!₂[r t, θ₀, φ₀], hmem t⟩
    let γw : ℝ → TauCeti.WithMetric gm := fun t ↦ TauCeti.WithMetric.toWithMetric gm (γ t)
    ‖curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γw s‖ ^ 2 =
      (E ^ 2 - m ^ 2 * lgtLapse A₀ mS mP (r s)) / (lgtLapse A₀ mS mP (r s)) ^ 2 *
        (deriv r s) ^ 2 := by
  intro gm γ γw
  let _ : RiemannianBundle (fun x : lgtJacobiDomain A₀ mS mP E m ↦
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) := ⟨gm.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (EuclideanSpace ℝ (Fin 3)) (fun x : lgtJacobiDomain A₀ mS mP E m ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
    Bundle.instIsContMDiffRiemannianBundle gm
  have hγ_md := radialCurve_mdifferentiableAt θ₀ φ₀ hmem hr
  have hγw_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γw s :=
    (TauCeti.WithMetric.contMDiff_toWithMetric.mdifferentiableAt one_ne_zero).comp s hγ_md
  have hvel_eq :
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        TauCeti.WithMetric.ofWithMetric (γw s)
        (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γw s) =
        curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ s := by
    have h1 := curveVelocityWithin_map (s := Set.univ)
      (TauCeti.WithMetric.contMDiff_ofWithMetric.mdifferentiableAt one_ne_zero)
      uniqueDiffWithinAt_univ hγw_md.mdifferentiableWithinAt
    rw [curveVelocityWithin_univ, curveVelocityWithin_univ] at h1; exact h1.symm
  have hvel_val :
      openTangentEquiv (γ s) (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ s) =
        deriv r s • coordBasis 3 0 := by
    have hcomp := curveVelocityWithin_map (s := Set.univ)
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
      uniqueDiffWithinAt_univ hγ_md.mdifferentiableWithinAt
    rw [curveVelocityWithin_univ, curveVelocityWithin_univ, curveVelocity_eq_deriv,
      TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hcomp
    exact (show openTangentEquiv (γ s) (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ s) =
        deriv (fun t : ℝ ↦ (γ t).1) s by
      rw [openTangentEquiv_apply, NormedSpace.fromTangentSpace_apply, ← hcomp]; rfl).trans
      (radialCurve_deriv_apply θ₀ φ₀ hr)
  rw [← real_inner_self_eq_norm_sq, TauCeti.WithMetric.inner_def (γw s), hvel_eq]
  change gm.inner (γ s) (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ s)
      (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ s) = _
  rw [show gm = lgtJacobiMetric A₀ mS mP E m from rfl, lgtJacobiMetric_def,
    diagRiemannianMetric_inner, hvel_val]
  simp only [Fin.sum_univ_three, lgtJacobiDiag_zero, PiLp.smul_apply, smul_eq_mul,
    coordBasis_apply, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero]
  change (E ^ 2 - m ^ 2 * lgtLapse A₀ mS mP (r s)) / (lgtLapse A₀ mS mP (r s)) ^ 2 *
      deriv r s * deriv r s = _
  ring

/-- Radial speed in the 3D Jacobi metric equals `|dr/ds| * √(E² - m² f(r)) / f(r)`
(Eqs. `(22)`–`(23)`). -/
theorem lgtJacobiMetric_radial_speed {A₀ mS mP E m : ℝ} {r : ℝ → ℝ} (θ₀ φ₀ : ℝ)
    (hmem : ∀ t : ℝ, (!₂[r t, θ₀, φ₀] : EuclideanSpace ℝ (Fin 3)) ∈
      lgtJacobiDomain A₀ mS mP E m)
    {s : ℝ} (hr : DifferentiableAt ℝ r s) :
    let gm := lgtJacobiMetric A₀ mS mP E m
    let γ : ℝ → lgtJacobiDomain A₀ mS mP E m := fun t ↦ ⟨!₂[r t, θ₀, φ₀], hmem t⟩
    let γw : ℝ → TauCeti.WithMetric gm := fun t ↦ TauCeti.WithMetric.toWithMetric gm (γ t)
    ‖curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γw s‖ =
      |deriv r s| * Real.sqrt (E ^ 2 - m ^ 2 * lgtLapse A₀ mS mP (r s)) /
        lgtLapse A₀ mS mP (r s) := by
  intro gm γ γw
  have hdom := (mem_lgtJacobiDomain_iff A₀ mS mP E m !₂[r s, θ₀, φ₀]).mp (hmem s)
  change 0 < r s ∧ 0 < lgtLapse A₀ mS mP (r s) ∧
    0 < E ^ 2 - m ^ 2 * lgtLapse A₀ mS mP (r s) ∧ Real.sin θ₀ ≠ 0 at hdom
  rw [← Real.sqrt_sq (norm_nonneg (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γw s)),
    lgtJacobiMetric_radial_speed_sq θ₀ φ₀ hmem hr,
    Real.sqrt_mul (div_nonneg hdom.2.2.1.le (sq_nonneg _)), Real.sqrt_div hdom.2.2.1.le,
    Real.sqrt_sq hdom.2.1.le, Real.sqrt_sq_eq_abs]; ring

/-- Radial tunneling momentum `p_r = sgn * √(E² - m² f) / f` from Eq. `(24)`. -/
def lgtRadialMomentum (sgn E m f : ℝ) : ℝ := sgn * Real.sqrt (E ^ 2 - m ^ 2 * f) / f

theorem lgtRadialMomentum_def (sgn E m f : ℝ) :
    lgtRadialMomentum sgn E m f = sgn * Real.sqrt (E ^ 2 - m ^ 2 * f) / f := by rfl

/-- Inside the horizon (`f < 0`), choosing `sgn = -1` gives positive outgoing radial momentum
`p_r > 0` (`main.tex:361–363`). -/
theorem lgtRadialMomentum_outgoing {E m f : ℝ} (hf : f < 0) (hE : m ^ 2 * f < E ^ 2) :
    0 < lgtRadialMomentum (-1) E m f := by
  rw [lgtRadialMomentum_def, show (-1 : ℝ) * Real.sqrt (E ^ 2 - m ^ 2 * f) / f =
      Real.sqrt (E ^ 2 - m ^ 2 * f) / (-f) by ring]
  exact div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hE)) (neg_pos.mpr hf)

/-- Specialization of `lgtRadialMomentum_outgoing` to the LGT lapse `f(r)` for `0 < r < r_h` and
`E ≠ 0`. -/
theorem lgtRadialMomentum_lgtLapse_outgoing {A₀ mS mP E m r : ℝ} (hA : A₀ ≠ 0) (hmP : mP ≠ 0)
    (hr0 : 0 < r) (hrh : r < lgtHorizon A₀ mS mP) (hE : E ≠ 0) :
    0 < lgtRadialMomentum (-1) E m (lgtLapse A₀ mS mP r) :=
  lgtRadialMomentum_outgoing ((lgtLapse_neg_iff hA hmP hr0).mpr hrh)
    ((mul_nonpos_of_nonneg_of_nonpos (sq_nonneg m)
      ((lgtLapse_neg_iff hA hmP hr0).mpr hrh).le).trans_lt (sq_pos_of_ne_zero hE))

end JacobiMetricAndRadialSpeed

section NearHorizonExpansion

/-- Exact near-horizon remainder formula:
`f(r) - 2 κ̃ (r - r_h) = -(2 κ̃ / r) (r - r_h)²` (`eq:NearHorizonAction`). -/
theorem lgtLapse_sub_linear_eq {A₀ mS mP r : ℝ} (hA : A₀ ≠ 0) (hmS : mS ≠ 0) (hmP : mP ≠ 0)
    (hr : r ≠ 0) :
    lgtLapse A₀ mS mP r - 2 * lgtSurfaceGravity A₀ mS mP * (r - lgtHorizon A₀ mS mP) =
      -(2 * lgtSurfaceGravity A₀ mS mP / r) * (r - lgtHorizon A₀ mS mP) ^ 2 := by
  rw [lgtLapse_def, lgtSurfaceGravity_def, lgtHorizon_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring

/-- First-order Taylor identity for `lgtLapse` around `r_h` with explicit quadratic remainder. -/
theorem lgtLapse_taylor_eq {A₀ mS mP r : ℝ} (hA : A₀ ≠ 0) (hmS : mS ≠ 0) (hmP : mP ≠ 0)
    (hr : r ≠ 0) :
    lgtLapse A₀ mS mP r =
      lgtLapse A₀ mS mP (lgtHorizon A₀ mS mP) +
        deriv (lgtLapse A₀ mS mP) (lgtHorizon A₀ mS mP) * (r - lgtHorizon A₀ mS mP) -
        (2 * lgtSurfaceGravity A₀ mS mP / r) * (r - lgtHorizon A₀ mS mP) ^ 2 := by
  have hsub := lgtLapse_sub_linear_eq hA hmS hmP hr
  have h2 : 2 * lgtSurfaceGravity A₀ mS mP = deriv (lgtLapse A₀ mS mP) (lgtHorizon A₀ mS mP) := by
    rw [lgtSurfaceGravity_eq_half_deriv hA hmS hmP]; ring
  rw [lgtLapse_lgtHorizon hA hmS hmP, zero_add]
  linear_combination hsub + (r - lgtHorizon A₀ mS mP) * h2

/-- Near-horizon quadratic remainder bound `(f(r) - 2 κ̃ (r - r_h)) = O((r - r_h)²)` as
`r → r_h`. -/
theorem lgtLapse_sub_linear_isBigO {A₀ mS mP : ℝ} (hA : A₀ ≠ 0) (hmS : mS ≠ 0) (hmP : mP ≠ 0) :
    (fun r : ℝ ↦
        lgtLapse A₀ mS mP r - 2 * lgtSurfaceGravity A₀ mS mP * (r - lgtHorizon A₀ mS mP))
      =O[nhds (lgtHorizon A₀ mS mP)]
      fun r : ℝ ↦ (r - lgtHorizon A₀ mS mP) ^ 2 := by
  set r_h := lgtHorizon A₀ mS mP
  have hpos : 0 < |r_h| / 2 := half_pos (abs_pos.mpr (lgtHorizon_ne_zero hA hmS hmP))
  refine Asymptotics.IsBigO.of_bound (|2 * lgtSurfaceGravity A₀ mS mP| / (|r_h| / 2)) ?_
  filter_upwards [Metric.ball_mem_nhds r_h hpos] with r hr_ball
  have hr_dist : |r - r_h| < |r_h| / 2 := by simpa [Real.dist_eq] using hr_ball
  have hr_lb : |r_h| / 2 ≤ |r| := by
    linarith [show |r_h| - |r| ≤ |r - r_h| by
      simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub r_h r]
  rw [lgtLapse_sub_linear_eq hA hmS hmP (abs_pos.mp (hpos.trans_le hr_lb)), Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_neg, abs_div]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (abs_nonneg _) hpos hr_lb) (abs_nonneg _)

/-- Exact difference between `1 / f(r)` and its near-horizon pole `1 / (2 κ̃ (r - r_h))`. -/
theorem lgtLapse_inv_sub_pole_eq {A₀ mS mP r : ℝ} (hA : A₀ ≠ 0) (hmS : mS ≠ 0) (hmP : mP ≠ 0)
    (hr : r ≠ 0) (hrh : r ≠ lgtHorizon A₀ mS mP) :
    (lgtLapse A₀ mS mP r)⁻¹ - (2 * lgtSurfaceGravity A₀ mS mP * (r - lgtHorizon A₀ mS mP))⁻¹ =
      A₀ ^ 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hf_eq : lgtLapse A₀ mS mP r = (r - lgtHorizon A₀ mS mP) / (A₀ ^ 2 * r) := by
    rw [lgtLapse_def, lgtHorizon_def]; field_simp
  have hp_eq : 2 * lgtSurfaceGravity A₀ mS mP * (r - lgtHorizon A₀ mS mP) =
      (r - lgtHorizon A₀ mS mP) / (A₀ ^ 2 * lgtHorizon A₀ mS mP) := by
    rw [lgtSurfaceGravity_def, lgtHorizon_def]; field_simp; ring
  rw [hf_eq, hp_eq, inv_div, inv_div, div_sub_div_same,
    show A₀ ^ 2 * r - A₀ ^ 2 * lgtHorizon A₀ mS mP = A₀ ^ 2 * (r - lgtHorizon A₀ mS mP) by ring,
    mul_div_cancel_right₀ _ (sub_ne_zero.mpr hrh)]

/-- Near-horizon pole remainder `1 / f(r) - 1 / (2 κ̃ (r - r_h)) = O(1)` as `r → r_h`. -/
theorem lgtLapse_inv_sub_pole_isBigO {A₀ mS mP : ℝ} (hA : A₀ ≠ 0) (hmS : mS ≠ 0)
    (hmP : mP ≠ 0) :
    (fun r : ℝ ↦ (lgtLapse A₀ mS mP r)⁻¹ -
        (2 * lgtSurfaceGravity A₀ mS mP * (r - lgtHorizon A₀ mS mP))⁻¹)
      =O[nhds (lgtHorizon A₀ mS mP)] fun _ : ℝ ↦ (1 : ℝ) := by
  set r_h := lgtHorizon A₀ mS mP
  refine Asymptotics.IsBigO.of_bound (A₀ ^ 2) ?_
  filter_upwards [isOpen_ne.mem_nhds (lgtHorizon_ne_zero hA hmS hmP)] with r hr_ne
  rw [Real.norm_eq_abs, norm_one, mul_one]
  by_cases hrh : r = r_h
  · subst hrh; rw [show r_h = lgtHorizon A₀ mS mP from rfl, lgtLapse_lgtHorizon hA hmS hmP]
    simp only [inv_zero, sub_self, mul_zero, abs_zero]; positivity
  · rw [lgtLapse_inv_sub_pole_eq hA hmS hmP hr_ne hrh, abs_sq]

/-- Near-horizon radial integrand asymptotic (`eq:NearHorizonAction`):
`√(E² - m² f(r)) / f(r) - E / (2 κ̃ (r - r_h)) = O(1)` as `r → r_h` when `0 < E`
(proving an `O(1)` remainder rather than `O(r - r_H)` due to the `E A₀²` term, while still
yielding the vanishing integral limit `tendsto_lgtNearHorizonErrorIntegral_zero`). -/
theorem lgtRadialIntegrand_sub_pole_isBigO {A₀ mS mP E : ℝ} (m : ℝ) (hA : A₀ ≠ 0) (hmS : mS ≠ 0)
    (hmP : mP ≠ 0) (hE : 0 < E) :
    (fun r : ℝ ↦ Real.sqrt (E ^ 2 - m ^ 2 * lgtLapse A₀ mS mP r) / lgtLapse A₀ mS mP r -
        E / (2 * lgtSurfaceGravity A₀ mS mP * (r - lgtHorizon A₀ mS mP)))
      =O[nhds (lgtHorizon A₀ mS mP)] fun _ : ℝ ↦ (1 : ℝ) := by
  set r_h := lgtHorizon A₀ mS mP
  set κ := lgtSurfaceGravity A₀ mS mP
  have hrh_ne : r_h ≠ 0 := lgtHorizon_ne_zero hA hmS hmP
  have hf_cont : ContinuousAt (lgtLapse A₀ mS mP) r_h :=
    ((contDiffOn_lgtLapse A₀ mS mP (s := {r : ℝ | r ≠ 0}) fun _ hr ↦ hr).continuousOn.continuousAt
      (isOpen_ne.mem_nhds hrh_ne))
  have hrad_at : (0 : ℝ) < E ^ 2 - m ^ 2 * lgtLapse A₀ mS mP r_h := by
    rw [lgtLapse_lgtHorizon hA hmS hmP, mul_zero, sub_zero]; exact sq_pos_of_pos hE
  have hrad_pos : ∀ᶠ r in nhds r_h, 0 < E ^ 2 - m ^ 2 * lgtLapse A₀ mS mP r :=
    (continuousAt_const.sub (continuousAt_const.mul hf_cont)).eventually
      (isOpen_Ioi.mem_nhds hrad_at)
  refine Asymptotics.IsBigO.of_bound (m ^ 2 / E + E * A₀ ^ 2) ?_
  filter_upwards [isOpen_ne.mem_nhds hrh_ne, hrad_pos] with r hr_ne hrad
  rw [Real.norm_eq_abs, norm_one, mul_one]
  by_cases hrh : r = r_h
  · subst hrh; rw [show r_h = lgtHorizon A₀ mS mP from rfl, lgtLapse_lgtHorizon hA hmS hmP]
    simp only [div_zero, sub_self, mul_zero, abs_zero]; positivity
  · have hf_ne : lgtLapse A₀ mS mP r ≠ 0 := fun hf0 ↦
      hrh ((lgtLapse_eq_zero_iff hA hmS hmP hr_ne).mp hf0)
    have hden_pos : 0 < Real.sqrt (E ^ 2 - m ^ 2 * lgtLapse A₀ mS mP r) + E :=
      add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hE
    have hsqrt_diff : Real.sqrt (E ^ 2 - m ^ 2 * lgtLapse A₀ mS mP r) - E =
        -(m ^ 2 * lgtLapse A₀ mS mP r) /
          (Real.sqrt (E ^ 2 - m ^ 2 * lgtLapse A₀ mS mP r) + E) := by
      apply eq_div_of_mul_eq hden_pos.ne'; linear_combination Real.sq_sqrt hrad.le
    have hsub1 : Real.sqrt (E ^ 2 - m ^ 2 * lgtLapse A₀ mS mP r) / lgtLapse A₀ mS mP r -
        E / lgtLapse A₀ mS mP r =
        -(m ^ 2) / (Real.sqrt (E ^ 2 - m ^ 2 * lgtLapse A₀ mS mP r) + E) := by
      rw [← sub_div, hsqrt_diff]; field_simp [hf_ne, hden_pos.ne']
    rw [show Real.sqrt (E ^ 2 - m ^ 2 * lgtLapse A₀ mS mP r) / lgtLapse A₀ mS mP r -
          E / (2 * κ * (r - r_h)) =
        -(m ^ 2) / (Real.sqrt (E ^ 2 - m ^ 2 * lgtLapse A₀ mS mP r) + E) +
          E * ((lgtLapse A₀ mS mP r)⁻¹ - (2 * κ * (r - r_h))⁻¹) by rw [← hsub1]; ring,
      lgtLapse_inv_sub_pole_eq hA hmS hmP hr_ne hrh]
    refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_mul, abs_of_pos hE, abs_sq]))
    rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg m), abs_of_pos hden_pos]
    exact div_le_div_of_nonneg_left (sq_nonneg m) hE
      (le_add_of_nonneg_of_le (Real.sqrt_nonneg _) le_rfl)

end NearHorizonExpansion

section ContourIntegralAndHawkingTemp

/-- Semicircular contour `z(θ) = r_h + ε e^{i θ}` around the horizon pole `r_h` (`Eq. (29)`). -/
def lgtHorizonContour (r_h ε θ : ℝ) : ℂ :=
  (r_h : ℂ) + (ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ))

theorem lgtHorizonContour_def (r_h ε θ : ℝ) :
    lgtHorizonContour r_h ε θ = (r_h : ℂ) + (ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by rfl

theorem hasDerivAt_lgtHorizonContour (r_h ε θ : ℝ) :
    HasDerivAt (lgtHorizonContour r_h ε)
      ((ε : ℂ) * Complex.I * Complex.exp (Complex.I * (θ : ℂ))) θ := by
  have hθ0 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 θ := by
    simpa using (hasDerivAt_id θ).ofReal_comp
  have hadd := ((hθ0.const_mul Complex.I).cexp.const_mul (ε : ℂ)).const_add (r_h : ℂ)
  rw [show (fun t : ℝ ↦ (r_h : ℂ) + (ε : ℂ) * Complex.exp (Complex.I * (t : ℂ))) =
      lgtHorizonContour r_h ε from funext fun t ↦ (lgtHorizonContour_def r_h ε t).symm] at hadd
  exact hadd.congr_deriv (by ring)

theorem deriv_lgtHorizonContour_div_sub (r_h : ℝ) {ε : ℝ} (hε : ε ≠ 0) (θ : ℝ) :
    deriv (lgtHorizonContour r_h ε) θ / (lgtHorizonContour r_h ε θ - (r_h : ℂ)) = Complex.I := by
  rw [(hasDerivAt_lgtHorizonContour r_h ε θ).deriv, lgtHorizonContour_def,
    show (r_h : ℂ) + (ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - (r_h : ℂ) =
      (ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) by ring]
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hεc, hexp]

/-- Upper semicircular contour integral around `r_h` from `θ = π` to `θ = 0` yields `-i π`
(`Eq. (29)`). -/
theorem lgtContourIntegral_upper (r_h : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ θ in Real.pi..0,
        deriv (lgtHorizonContour r_h ε) θ / (lgtHorizonContour r_h ε θ - (r_h : ℂ))) =
      -(Complex.I * (Real.pi : ℂ)) := by
  rw [intervalIntegral.integral_congr (g := fun _ ↦ Complex.I)
      fun θ _ ↦ deriv_lgtHorizonContour_div_sub r_h hε.ne' θ,
    intervalIntegral.integral_const, zero_sub, neg_smul, Complex.real_smul, mul_comm]

/-- Lower semicircular contour integral around `r_h` from `θ = π` to `θ = 2 π` yields `+i π`. -/
theorem lgtContourIntegral_lower (r_h : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ θ in Real.pi..(2 * Real.pi),
        deriv (lgtHorizonContour r_h ε) θ / (lgtHorizonContour r_h ε θ - (r_h : ℂ))) =
      Complex.I * (Real.pi : ℂ) := by
  rw [intervalIntegral.integral_congr (g := fun _ ↦ Complex.I)
      fun θ _ ↦ deriv_lgtHorizonContour_div_sub r_h hε.ne' θ,
    intervalIntegral.integral_const, Complex.real_smul]; push_cast; ring

/-- Value of the regular `m² / (2 E)` integral over `[r_h - ε, r_h + ε]`. -/
theorem lgtRegularMassIntegral_eq (r_h ε m E : ℝ) :
    (∫ _ in (r_h - ε)..(r_h + ε), m ^ 2 / (2 * E)) = ε * (m ^ 2 / E) := by
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- The regular `m² / (2 E)` integral over `[r_h - ε, r_h + ε]` vanishes as `ε → 0`. -/
theorem tendsto_lgtRegularMassIntegral_zero (r_h m E : ℝ) :
    Filter.Tendsto (fun ε : ℝ ↦ ∫ _ in (r_h - ε)..(r_h + ε), m ^ 2 / (2 * E)) (𝓝 0) (𝓝 0) := by
  simp_rw [lgtRegularMassIntegral_eq]
  have h : Filter.Tendsto (fun ε : ℝ ↦ ε * (m ^ 2 / E)) (𝓝 0) (𝓝 (0 * (m ^ 2 / E))) :=
    (continuous_id.mul continuous_const).tendsto 0; simpa using h

/-- The near-horizon `O(1)` remainder integral over `[r_h - ε, r_h + ε]` vanishes as `ε → 0`. -/
theorem tendsto_lgtNearHorizonErrorIntegral_zero {A₀ mS mP E : ℝ} (m : ℝ) (hA : A₀ ≠ 0)
    (hmS : mS ≠ 0) (hmP : mP ≠ 0) (hE : 0 < E) :
    Filter.Tendsto
      (fun ε : ℝ ↦ ∫ r in (lgtHorizon A₀ mS mP - ε)..(lgtHorizon A₀ mS mP + ε),
        (Real.sqrt (E ^ 2 - m ^ 2 * lgtLapse A₀ mS mP r) / lgtLapse A₀ mS mP r -
          E / (2 * lgtSurfaceGravity A₀ mS mP * (r - lgtHorizon A₀ mS mP))))
      (𝓝 0) (𝓝 0) := by
  set r_h := lgtHorizon A₀ mS mP
  set g : ℝ → ℝ := fun r ↦ Real.sqrt (E ^ 2 - m ^ 2 * lgtLapse A₀ mS mP r) /
    lgtLapse A₀ mS mP r - E / (2 * lgtSurfaceGravity A₀ mS mP * (r - r_h))
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (lgtRadialIntegrand_sub_pole_isBigO m hA hmS hmP hE)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hC
  have hbound : ∀ᶠ ε in 𝓝 (0 : ℝ), ‖∫ r in (r_h - ε)..(r_h + ε), g r‖ ≤ C * (2 * |ε|) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with ε hε
    have hε_lt : |ε| < δ := by simpa [Real.dist_eq] using hε
    have hg : ∀ r ∈ Set.uIoc (r_h - ε) (r_h + ε), ‖g r‖ ≤ C := fun r hr ↦ by
      have habs : |r - r_h| ≤ |ε| := by
        rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hr) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact abs_sub_le_iff.mpr ⟨by linarith [le_abs_self ε], by linarith [le_abs_self ε]⟩
        · exact abs_sub_le_iff.mpr ⟨by linarith [neg_le_abs ε], by linarith [neg_le_abs ε]⟩
      simpa using hδ_ball (by rw [Metric.mem_ball, Real.dist_eq]; exact habs.trans_lt hε_lt)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hg
    rwa [show |(r_h + ε) - (r_h - ε)| = 2 * |ε| by
      rw [show (r_h + ε) - (r_h - ε) = 2 * ε by ring, abs_mul, abs_of_pos two_pos]] at hle
  exact squeeze_zero_norm' hbound <| by
    have h : Filter.Tendsto (fun ε : ℝ ↦ C * (2 * |ε|)) (𝓝 0) (𝓝 (C * (2 * |(0 : ℝ)|))) :=
      (continuous_const.mul (continuous_const.mul continuous_abs)).tendsto 0; simpa using h

/-- Imaginary part `Im S_out = π E / (2 κ̃)` of the outgoing near-horizon action (`Eq. (30)`). -/
def lgtActionImOut (E κ : ℝ) : ℝ := Real.pi * E / (2 * κ)

theorem lgtActionImOut_def (E κ : ℝ) : lgtActionImOut E κ = Real.pi * E / (2 * κ) := by rfl

/-- Imaginary part `Im S_in = -π E / (2 κ̃)` of the incoming near-horizon action (`Eq. (30)`). -/
def lgtActionImIn (E κ : ℝ) : ℝ := -(Real.pi * E / (2 * κ))

theorem lgtActionImIn_def (E κ : ℝ) : lgtActionImIn E κ = -(Real.pi * E / (2 * κ)) := by rfl

/-- Outgoing WKB tunneling probability `P_out = |A|² exp(-π E / (ℏ κ̃))` (`Eq. (32)`). -/
def lgtWkbProbOut (A : ℂ) (ℏ E κ : ℝ) : ℝ := ‖A‖ ^ 2 * Real.exp (-Real.pi * E / (ℏ * κ))

theorem lgtWkbProbOut_def (A : ℂ) (ℏ E κ : ℝ) :
    lgtWkbProbOut A ℏ E κ = ‖A‖ ^ 2 * Real.exp (-Real.pi * E / (ℏ * κ)) := by rfl

/-- Incoming WKB tunneling probability `P_in = |A|² exp(π E / (ℏ κ̃))` (`Eq. (33)`). -/
def lgtWkbProbIn (A : ℂ) (ℏ E κ : ℝ) : ℝ := ‖A‖ ^ 2 * Real.exp (Real.pi * E / (ℏ * κ))

theorem lgtWkbProbIn_def (A : ℂ) (ℏ E κ : ℝ) :
    lgtWkbProbIn A ℏ E κ = ‖A‖ ^ 2 * Real.exp (Real.pi * E / (ℏ * κ)) := by rfl

private theorem wkb_wave_sq_norm (A : ℂ) {ℏ : ℝ} (hℏ : ℏ ≠ 0) (sRe sIm : ℝ) :
    ‖A * Complex.exp (Complex.I / (ℏ : ℂ) * ((sRe : ℂ) + Complex.I * (sIm : ℂ)))‖ ^ 2 =
      ‖A‖ ^ 2 * Real.exp (-2 * sIm / ℏ) := by
  have harg : Complex.I / (ℏ : ℂ) * ((sRe : ℂ) + Complex.I * (sIm : ℂ)) =
      ((-sIm / ℏ : ℝ) : ℂ) + ((sRe / ℏ : ℝ) : ℂ) * Complex.I := by
    push_cast; have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    field_simp [Complex.ofReal_ne_zero.mpr hℏ]; linear_combination sIm * hI
  rw [norm_mul, mul_pow, harg, Complex.exp_add, norm_mul, ← Complex.ofReal_exp,
    Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, Complex.norm_exp_ofReal_mul_I, mul_one,
    ← Real.exp_nat_mul]
  congr 2; push_cast; ring

/-- `lgtWkbProbOut` equals `|ψ_out|²` for the WKB ansatz `ψ = A exp(i S / ℏ)` with
`Im S = lgtActionImOut E κ̃` (`Eqs. (20), (31), (32)`). -/
theorem lgtWkbProbOut_eq_sq_norm (A : ℂ) {ℏ : ℝ} (hℏ : ℏ ≠ 0) (sRe E κ : ℝ) :
    ‖A * Complex.exp (Complex.I / (ℏ : ℂ) *
        ((sRe : ℂ) + Complex.I * (lgtActionImOut E κ : ℂ)))‖ ^ 2 = lgtWkbProbOut A ℏ E κ := by
  rw [wkb_wave_sq_norm A hℏ sRe (lgtActionImOut E κ), lgtActionImOut_def, lgtWkbProbOut_def]
  congr 2; ring

/-- `lgtWkbProbIn` equals `|ψ_in|²` for the WKB ansatz `ψ = A exp(i S / ℏ)` with
`Im S = lgtActionImIn E κ̃` (`Eqs. (20), (31), (33)`). -/
theorem lgtWkbProbIn_eq_sq_norm (A : ℂ) {ℏ : ℝ} (hℏ : ℏ ≠ 0) (sRe E κ : ℝ) :
    ‖A * Complex.exp (Complex.I / (ℏ : ℂ) *
        ((sRe : ℂ) + Complex.I * (lgtActionImIn E κ : ℂ)))‖ ^ 2 = lgtWkbProbIn A ℏ E κ := by
  rw [wkb_wave_sq_norm A hℏ sRe (lgtActionImIn E κ), lgtActionImIn_def, lgtWkbProbIn_def]
  congr 2; ring

/-- Tunneling rate ratio `Γ = P_out / P_in = exp(-2 π E / (ℏ κ̃))` (`Eq. (34)`). -/
theorem lgtTunnelingRate_eq {A : ℂ} (hA : A ≠ 0) (ℏ E κ : ℝ) :
    lgtWkbProbOut A ℏ E κ / lgtWkbProbIn A ℏ E κ = Real.exp (-2 * Real.pi * E / (ℏ * κ)) := by
  rw [lgtWkbProbOut_def, lgtWkbProbIn_def,
    mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hA)), ← Real.exp_sub]
  congr 1; ring

/-- Boltzmann equivalence at `ℏ = 1`: `exp(-2 π E / κ̃) = exp(-E / (κ̃ / (2 π)))`
(`Eq. (34)`). -/
theorem lgtTunnelingRate_boltzmann (E κ : ℝ) :
    Real.exp (-2 * Real.pi * E / (1 * κ)) = Real.exp (-E / (κ / (2 * Real.pi))) := by
  by_cases hκ : κ = 0
  · subst hκ; simp
  · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; congr 1; field_simp

/-- Explicit LGT Hawking temperature `T_H = m_P² / (A₀⁴ m_S)` (`Eq. (35)`). -/
theorem lgtHawkingTemp_eq_params (A₀ mS mP : ℝ) :
    lgtHawkingTemp A₀ mS mP = mP ^ 2 / (A₀ ^ 4 * mS) := lgtHawkingTemp_def A₀ mS mP

/-- Explicit LGT Hawking temperature in terms of Schwarzschild mass `M = m_S / (8 π m_P²)`:
`T_H = 1 / (8 π M A₀⁴)` (`Eq. (36)`). -/
theorem lgtHawkingTemp_eq_schwarzschild_mass {A₀ mS mP : ℝ} (hA : A₀ ≠ 0) (hmS : mS ≠ 0)
    (hmP : mP ≠ 0) :
    lgtHawkingTemp A₀ mS mP = 1 / (8 * Real.pi * lgtMass mS mP * A₀ ^ 4) :=
  lgtHawkingTemp_eq_mass hA hmS hmP

/-- Hawking temperature `T_H` is strictly decreasing in the mass parameter `m_S > 0`
(`main.tex:416`). -/
theorem lgtHawkingTemp_strictAntiOn_mS {A₀ mP : ℝ} (hA : A₀ ≠ 0) (hmP : mP ≠ 0) :
    StrictAntiOn (fun mS : ℝ ↦ lgtHawkingTemp A₀ mS mP) (Ioi 0) := by
  intro m₁ hm₁ m₂ _ hlt; dsimp only; rw [lgtHawkingTemp_def, lgtHawkingTemp_def]
  have hA4 : 0 < A₀ ^ 4 := by positivity
  exact div_lt_div_of_pos_left (sq_pos_of_ne_zero hmP) (mul_pos hA4 (Set.mem_Ioi.mp hm₁))
    (mul_lt_mul_of_pos_left hlt hA4)

/-- Hawking temperature `T_H` strictly decreases as `|A₀|` increases (`main.tex:416`). -/
theorem lgtHawkingTemp_strictAnti_abs_A0 {A₁ A₂ mS mP : ℝ} (hA₁ : A₁ ≠ 0) (hA : |A₁| < |A₂|)
    (hmS : 0 < mS) (hmP : mP ≠ 0) :
    lgtHawkingTemp A₂ mS mP < lgtHawkingTemp A₁ mS mP := by
  rw [lgtHawkingTemp_def, lgtHawkingTemp_def]
  have h1 : |A₁| ^ 4 = A₁ ^ 4 := by rw [show |A₁| ^ 4 = (|A₁| ^ 2) ^ 2 by ring, sq_abs]; ring
  have h2 : |A₂| ^ 4 = A₂ ^ 4 := by rw [show |A₂| ^ 4 = (|A₂| ^ 2) ^ 2 by ring, sq_abs]; ring
  exact div_lt_div_of_pos_left (sq_pos_of_ne_zero hmP) (mul_pos (by positivity) hmS)
    (mul_lt_mul_of_pos_right
      (by rw [← h1, ← h2]; exact pow_lt_pow_left₀ hA (abs_nonneg A₁) (by norm_num)) hmS)

/-- Hawking temperature `T_H` is strictly decreasing in `A₀ > 0` (`main.tex:416`). -/
theorem lgtHawkingTemp_strictAntiOn_A0 {mS mP : ℝ} (hmS : 0 < mS) (hmP : mP ≠ 0) :
    StrictAntiOn (fun A₀ : ℝ ↦ lgtHawkingTemp A₀ mS mP) (Ioi 0) := by
  intro A₁ hA₁ A₂ hA₂ hlt
  exact lgtHawkingTemp_strictAnti_abs_A0 (Set.mem_Ioi.mp hA₁).ne'
    (by rwa [abs_of_pos (Set.mem_Ioi.mp hA₁), abs_of_pos (Set.mem_Ioi.mp hA₂)]) hmS hmP

end ContourIntegralAndHawkingTemp

section KillingSurfaceGravity

private lemma fderiv_lgtDiag4D_time (A₀ mS mP : ℝ) (i : Fin 4) (y : lgtDomain4D A₀ mS mP) :
    fderiv ℝ (lgtDiag4D A₀ mS mP i) y.1 (coordBasis 4 0) = 0 := by
  have hdiff : DifferentiableAt ℝ (lgtDiag4D A₀ mS mP i) y.1 :=
    ((contDiffOn_lgtDiag4D A₀ mS mP i).contDiffAt
      ((lgtDomain4D A₀ mS mP).isOpen.mem_nhds y.2)).differentiableAt (by simp)
  have hconst : (fun s : ℝ ↦ lgtDiag4D A₀ mS mP i (y.1 + s • coordBasis 4 0)) =
      fun _ ↦ lgtDiag4D A₀ mS mP i y.1 := funext fun s ↦ by
    have h1 : (y.1 + s • coordBasis 4 0) 1 = y.1 1 := by simp [PiLp.add_apply, PiLp.smul_apply]
    have h2 : (y.1 + s • coordBasis 4 0) 2 = y.1 2 := by simp [PiLp.add_apply, PiLp.smul_apply]
    match i with | 0 | 1 | 2 => simp [h1] | 3 => simp [h1, h2]
  exact fderiv_apply_coordBasis_eq_of_hasDerivAt hdiff (hconst ▸ hasDerivAt_const 0 _)

private lemma fderiv_lgtDiag4D_zero (A₀ mS mP : ℝ) (y : lgtDomain4D A₀ mS mP) (k : Fin 4) :
    fderiv ℝ (lgtDiag4D A₀ mS mP 0) y.1 (coordBasis 4 k) =
      if k = 1 then -deriv (lgtLapse A₀ mS mP) (y.1 1) else 0 := by
  have hdiff : DifferentiableAt ℝ (lgtDiag4D A₀ mS mP 0) y.1 :=
    ((contDiffOn_lgtDiag4D A₀ mS mP 0).contDiffAt
      ((lgtDomain4D A₀ mS mP).isOpen.mem_nhds y.2)).differentiableAt (by simp)
  have hr_ne : y.1 1 ≠ 0 := ((mem_lgtDomain4D_iff A₀ mS mP y.1).mp y.2).1.ne'
  by_cases hk : k = 1
  · subst hk; simp only [↓reduceIte]
    have hl0 : HasDerivAt (lgtLapse A₀ mS mP) (deriv (lgtLapse A₀ mS mP) (y.1 1))
        (y.1 1 + 0) := by
      rw [add_zero, lgtLapse_deriv A₀ mS mP hr_ne]; exact lgtLapse_hasDerivAt A₀ mS mP hr_ne
    have h0 := hl0.comp 0 ((hasDerivAt_id 0).const_add (y.1 1))
    rw [mul_one] at h0
    refine fderiv_apply_coordBasis_eq_of_hasDerivAt hdiff ?_
    convert h0.neg using 2 with s; simp [lgtDiag4D_zero, PiLp.add_apply, PiLp.smul_apply]
  · simp only [hk, ↓reduceIte]
    have hconst : (fun s : ℝ ↦ lgtDiag4D A₀ mS mP 0 (y.1 + s • coordBasis 4 k)) =
        fun _ ↦ lgtDiag4D A₀ mS mP 0 y.1 := funext fun s ↦ by
      simp [lgtDiag4D_zero, PiLp.add_apply, PiLp.smul_apply, coordBasis_apply, hk]
    exact fderiv_apply_coordBasis_eq_of_hasDerivAt hdiff (hconst ▸ hasDerivAt_const 0 _)

/-- The timelike coordinate vector field `χ = ∂_t` (`coordVec _ 0`) is a Killing vector field of
the 4D LGT spacetime metric `lgtMetric4D`. -/
theorem lgtMetric4D_isKillingField_time (A₀ mS mP : ℝ) :
    (lgtMetric4D A₀ mS mP).IsKillingField (lgtMetric4D A₀ mS mP).leviCivitaConnection
      (coordVec (lgtDomain4D A₀ mS mP) 0) := by
  rw [lgtMetric4D_def]
  exact diagMetric_isKillingField_coordVec (lgtDomain4D A₀ mS mP) (lgtDiag4D A₀ mS mP)
    (contDiffOn_lgtDiag4D A₀ mS mP) (lgtDiag4D_ne_zero A₀ mS mP) 0
    (fun i y ↦ fderiv_lgtDiag4D_time A₀ mS mP i y)

/-- By torsion-freeness of the Levi-Civita connection and `[∂_μ, ∂_0] = 0`,
`∇_{χ} ∂_μ = ∇_{∂_μ} χ` for `χ = ∂_t`. -/
theorem lgtMetric4D_leviCivita_coordVec_time (A₀ mS mP : ℝ) (x : lgtDomain4D A₀ mS mP)
    (μ : Fin 4) :
    (lgtMetric4D A₀ mS mP).leviCivitaConnection (coordVec (lgtDomain4D A₀ mS mP) μ) x
        (coordVec (lgtDomain4D A₀ mS mP) 0 x) =
      (lgtMetric4D A₀ mS mP).leviCivitaConnection (coordVec (lgtDomain4D A₀ mS mP) 0) x
        (coordVec (lgtDomain4D A₀ mS mP) μ x) := by
  rw [lgtMetric4D_def, diagMetric_leviCivita_coordVec, diagMetric_leviCivita_coordVec]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [diagChristoffel_symm]

/-- Component formula for the covariant-derivative bilinear tensor
`B_{μν} = g_x(∇_{∂_μ} χ, ∂_ν)` of the timelike Killing field `χ = ∂_t`. -/
theorem lgtMetric4D_killingCov_apply (A₀ mS mP : ℝ) (x : lgtDomain4D A₀ mS mP)
    (μ ν : Fin 4) :
    (lgtMetric4D A₀ mS mP) x
        ((lgtMetric4D A₀ mS mP).leviCivitaConnection
          (coordVec (lgtDomain4D A₀ mS mP) μ) x (coordVec (lgtDomain4D A₀ mS mP) 0 x))
        (coordVec (lgtDomain4D A₀ mS mP) ν x) =
      ((if ν = 0 then if μ = 1 then -(deriv (lgtLapse A₀ mS mP) (x.1 1) / 2) else 0 else 0) +
       (if μ = 0 then if ν = 1 then deriv (lgtLapse A₀ mS mP) (x.1 1) / 2 else 0 else 0)) := by
  rw [lgtMetric4D_def, diagMetric_leviCivita_coordVec]
  have hsum :
      (diagMetric (lgtDomain4D A₀ mS mP) (lgtDiag4D A₀ mS mP)
          (contDiffOn_lgtDiag4D A₀ mS mP) (lgtDiag4D_ne_zero A₀ mS mP)) x
          (∑ k : Fin 4, diagChristoffel (lgtDiag4D A₀ mS mP) x.1 k 0 μ •
            coordVec (lgtDomain4D A₀ mS mP) k x)
          (coordVec (lgtDomain4D A₀ mS mP) ν x) =
        diagChristoffel (lgtDiag4D A₀ mS mP) x.1 ν 0 μ * lgtDiag4D A₀ mS mP ν x.1 := by
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      diagMetric_coordVec, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum, diagChristoffel_def]
  have hdnz : lgtDiag4D A₀ mS mP ν x.1 ≠ 0 := lgtDiag4D_ne_zero A₀ mS mP ν x.1 x.2
  have ht1 : (if μ = ν then fderiv ℝ (lgtDiag4D A₀ mS mP ν) x.1 (coordBasis 4 0) else 0) =
      0 := by split_ifs <;> [exact fderiv_lgtDiag4D_time A₀ mS mP ν x; rfl]
  have ht2 : (if (0 : Fin 4) = ν then
      fderiv ℝ (lgtDiag4D A₀ mS mP ν) x.1 (coordBasis 4 μ) else 0) =
      if ν = 0 then if μ = 1 then -deriv (lgtLapse A₀ mS mP) (x.1 1) else 0 else 0 := by
    by_cases hν : ν = 0; · subst hν; simp [fderiv_lgtDiag4D_zero A₀ mS mP x μ]
    · simp [hν, Ne.symm hν]
  have ht3 : (if (0 : Fin 4) = μ then
      fderiv ℝ (lgtDiag4D A₀ mS mP 0) x.1 (coordBasis 4 ν) else 0) =
      if μ = 0 then if ν = 1 then -deriv (lgtLapse A₀ mS mP) (x.1 1) else 0 else 0 := by
    by_cases hμ : μ = 0; · subst hμ; simp [fderiv_lgtDiag4D_zero A₀ mS mP x ν]
    · simp [hμ, Ne.symm hμ]
  rw [ht1, ht2, ht3, zero_add,
    show ∀ a : ℝ, a / (2 * lgtDiag4D A₀ mS mP ν x.1) * lgtDiag4D A₀ mS mP ν x.1 = a / 2 from
      fun a ↦ by field_simp [hdnz]]
  fin_cases μ <;> fin_cases ν <;> simp; ring

/-- Antisymmetry `B_{μν} = -B_{νμ}` of the Killing covariant derivative tensor on
`lgtMetric4D`. -/
theorem lgtMetric4D_killingCov_antisymm (A₀ mS mP : ℝ) (x : lgtDomain4D A₀ mS mP) (μ ν : Fin 4) :
    (lgtMetric4D A₀ mS mP) x
        ((lgtMetric4D A₀ mS mP).leviCivitaConnection
          (coordVec (lgtDomain4D A₀ mS mP) μ) x (coordVec (lgtDomain4D A₀ mS mP) 0 x))
        (coordVec (lgtDomain4D A₀ mS mP) ν x) =
      -(lgtMetric4D A₀ mS mP) x
        ((lgtMetric4D A₀ mS mP).leviCivitaConnection
          (coordVec (lgtDomain4D A₀ mS mP) ν) x (coordVec (lgtDomain4D A₀ mS mP) 0 x))
        (coordVec (lgtDomain4D A₀ mS mP) μ x) := by
  rw [lgtMetric4D_killingCov_apply, lgtMetric4D_killingCov_apply]
  fin_cases μ <;> fin_cases ν <;> simp

/-- Exact contracted Killing invariant `-(1 / 2) ∇_μ χ_ν ∇^μ χ^ν = (f'(r) / 2)²` at every point
of `lgtDomain4D A₀ mS mP` (`Eq. (37)`). -/
theorem lgtMetric4D_killingNormSq_eq (A₀ mS mP : ℝ) (x : lgtDomain4D A₀ mS mP) :
    -(1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
        (lgtDiag4D A₀ mS mP μ x.1)⁻¹ * (lgtDiag4D A₀ mS mP ν x.1)⁻¹ *
          ((lgtMetric4D A₀ mS mP) x
            ((lgtMetric4D A₀ mS mP).leviCivitaConnection
              (coordVec (lgtDomain4D A₀ mS mP) μ) x (coordVec (lgtDomain4D A₀ mS mP) 0 x))
            (coordVec (lgtDomain4D A₀ mS mP) ν x)) ^ 2 =
      (deriv (lgtLapse A₀ mS mP) (x.1 1) / 2) ^ 2 := by
  simp_rw [lgtMetric4D_killingCov_apply]
  have hf_ne : lgtLapse A₀ mS mP (x.1 1) ≠ 0 := ((mem_lgtDomain4D_iff A₀ mS mP x.1).mp x.2).2.1
  simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_add, add_zero,
    lgtDiag4D_zero, lgtDiag4D_one]
  field_simp [hf_ne]; ring

/-- Pointwise Killing surface-gravity identity for `0 < m_S`:
`√(-(1 / 2) ∇_μ χ_ν ∇^μ χ^ν) = (1 / 2) f'(r)` on `lgtDomain4D A₀ mS mP` (`Eq. (37)`). -/
theorem lgtMetric4D_killingSurfaceGravity_eq (A₀ : ℝ) {mS : ℝ} (hmS : 0 < mS) (mP : ℝ)
    (x : lgtDomain4D A₀ mS mP) :
    Real.sqrt (-(1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
        (lgtDiag4D A₀ mS mP μ x.1)⁻¹ * (lgtDiag4D A₀ mS mP ν x.1)⁻¹ *
          ((lgtMetric4D A₀ mS mP) x
            ((lgtMetric4D A₀ mS mP).leviCivitaConnection
              (coordVec (lgtDomain4D A₀ mS mP) μ) x (coordVec (lgtDomain4D A₀ mS mP) 0 x))
            (coordVec (lgtDomain4D A₀ mS mP) ν x)) ^ 2) =
      (1 / 2) * deriv (lgtLapse A₀ mS mP) (x.1 1) := by
  rw [lgtMetric4D_killingNormSq_eq]
  have hr_pos : 0 < x.1 1 := ((mem_lgtDomain4D_iff A₀ mS mP x.1).mp x.2).1
  rw [Real.sqrt_sq (by rw [lgtLapse_deriv A₀ mS mP hr_pos.ne']; positivity)]; ring

/-- Limit of `(1 / 2) f'(r)` as `r → r_h` equals `lgtSurfaceGravity A₀ mS mP`. -/
theorem tendsto_half_deriv_lgtLapse_horizon {A₀ mS mP : ℝ} (hA : A₀ ≠ 0) (hmS : mS ≠ 0)
    (hmP : mP ≠ 0) :
    Filter.Tendsto (fun r : ℝ ↦ (1 / 2 : ℝ) * deriv (lgtLapse A₀ mS mP) r)
      (𝓝 (lgtHorizon A₀ mS mP)) (𝓝 (lgtSurfaceGravity A₀ mS mP)) := by
  set r_h := lgtHorizon A₀ mS mP
  have hrh_ne : r_h ≠ 0 := lgtHorizon_ne_zero hA hmS hmP
  have hev : (fun r : ℝ ↦ (1 / 2 : ℝ) * deriv (lgtLapse A₀ mS mP) r) =ᶠ[𝓝 r_h]
      fun r : ℝ ↦ (1 / 2 : ℝ) * (mS / (4 * Real.pi * mP ^ 2 * r ^ 2)) := by
    filter_upwards [isOpen_ne.mem_nhds hrh_ne] with r hr; rw [lgtLapse_deriv A₀ mS mP hr]
  have hden_ne : 4 * Real.pi * mP ^ 2 * r_h ^ 2 ≠ 0 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; positivity
  have hcont : ContinuousAt
      (fun r : ℝ ↦ (1 / 2 : ℝ) * (mS / (4 * Real.pi * mP ^ 2 * r ^ 2))) r_h :=
    continuousAt_const.mul
      (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2)) hden_ne)
  have htend := hcont.tendsto.congr' hev.symm
  rwa [← lgtLapse_deriv A₀ mS mP hrh_ne, ← lgtSurfaceGravity_eq_half_deriv hA hmS hmP] at htend

/-- Horizon limit `r → r_h` of the 4D Killing surface-gravity contraction on `lgtDomain4D`
equals `lgtSurfaceGravity A₀ mS mP` (`Eq. (37)`). -/
theorem lgtMetric4D_killingSurfaceGravity_tendsto_horizon {A₀ mS mP : ℝ} (hA : A₀ ≠ 0)
    (hmS : 0 < mS) (hmP : mP ≠ 0) :
    Filter.Tendsto
      (fun x : lgtDomain4D A₀ mS mP ↦
        Real.sqrt (-(1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
          (lgtDiag4D A₀ mS mP μ x.1)⁻¹ * (lgtDiag4D A₀ mS mP ν x.1)⁻¹ *
            ((lgtMetric4D A₀ mS mP) x
              ((lgtMetric4D A₀ mS mP).leviCivitaConnection
                (coordVec (lgtDomain4D A₀ mS mP) μ) x (coordVec (lgtDomain4D A₀ mS mP) 0 x))
              (coordVec (lgtDomain4D A₀ mS mP) ν x)) ^ 2))
      (Filter.comap (fun x : lgtDomain4D A₀ mS mP ↦ x.1 1) (𝓝 (lgtHorizon A₀ mS mP)))
      (𝓝 (lgtSurfaceGravity A₀ mS mP)) := by
  simp_rw [lgtMetric4D_killingSurfaceGravity_eq A₀ hmS mP]
  exact (tendsto_half_deriv_lgtLapse_horizon hA hmS.ne' hmP).comp tendsto_comap

/-- Non-vacuity of the horizon filter: `lgtDomain4D` approaches `r = r_h` along the equatorial
radial ray `r ↦ !₂[0, r, π/2, 0]`. -/
theorem lgtDomain4D_horizon_comap_neBot {A₀ mS mP : ℝ} (hA : A₀ ≠ 0) (hmS : 0 < mS)
    (hmP : mP ≠ 0) :
    (Filter.comap (fun x : lgtDomain4D A₀ mS mP ↦ x.1 1)
      (𝓝 (lgtHorizon A₀ mS mP))).NeBot := by
  refine Filter.comap_neBot fun s hs ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  set r_h := lgtHorizon A₀ mS mP
  set δ := min (r_h / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (half_pos (lgtHorizon_pos hA hmS hmP)) (half_pos hε)
  have hr : 0 < r_h + δ := by linarith [lgtHorizon_pos hA hmS hmP]
  have hf : lgtLapse A₀ mS mP (r_h + δ) ≠ 0 := fun h0 ↦
    (by linarith : r_h + δ ≠ r_h) ((lgtLapse_eq_zero_iff hA hmS.ne' hmP hr.ne').mp h0)
  have hmem : (!₂[0, r_h + δ, Real.pi / 2, 0] : EuclideanSpace ℝ (Fin 4)) ∈
      lgtDomain4D A₀ mS mP := by
    rw [mem_lgtDomain4D_iff]; exact ⟨hr, hf, by simp [Real.sin_pi_div_two]⟩
  refine ⟨⟨!₂[0, r_h + δ, Real.pi / 2, 0], hmem⟩, hball ?_⟩
  change dist (r_h + δ) r_h < ε; rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
  exact (min_le_right _ _).trans_lt (half_lt_self hε)

end KillingSurfaceGravity

section NonVacuity

private lemma lgtLapse_nonvac_eval : lgtLapse 2 (8 * Real.pi) 1 10 = 1 / 20 := by
  rw [lgtLapse_def]; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; norm_num

/-- Explicit non-vacuity point `(r, θ, φ) = (10, π/2, 0)` for `A₀ = 2, m_S = 8 π, m_P = 1,
E = 2, m = 1`. -/
def xJacobiNonVac : EuclideanSpace ℝ (Fin 3) := !₂[10, Real.pi / 2, 0]

theorem xJacobiNonVac_mem : xJacobiNonVac ∈ lgtJacobiDomain 2 (8 * Real.pi) 1 2 1 := by
  rw [mem_lgtJacobiDomain_iff]
  refine ⟨by simp [xJacobiNonVac], by simp [xJacobiNonVac, lgtLapse_nonvac_eval],
    by simp [xJacobiNonVac, lgtLapse_nonvac_eval]; norm_num,
    by simp [xJacobiNonVac, Real.sin_pi_div_two]⟩

theorem xJacobiNonVac_metric_pos
    {v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (⟨xJacobiNonVac, xJacobiNonVac_mem⟩ : lgtJacobiDomain 2 (8 * Real.pi) 1 2 1)}
    (hv : v ≠ 0) :
    0 < (lgtJacobiMetric 2 (8 * Real.pi) 1 2 1).inner ⟨xJacobiNonVac, xJacobiNonVac_mem⟩ v v :=
  (lgtJacobiMetric 2 (8 * Real.pi) 1 2 1).pos ⟨xJacobiNonVac, xJacobiNonVac_mem⟩ v hv

/-- Explicit non-vacuity point `(t, r, θ, φ) = (0, 10, π/2, 0)` for
`A₀ = 2, m_S = 8 π, m_P = 1`. -/
def x4DNonVac : EuclideanSpace ℝ (Fin 4) := !₂[0, 10, Real.pi / 2, 0]

theorem x4DNonVac_mem : x4DNonVac ∈ lgtDomain4D 2 (8 * Real.pi) 1 := by
  rw [mem_lgtDomain4D_iff]
  refine ⟨by simp [x4DNonVac], by simp [x4DNonVac, lgtLapse_nonvac_eval],
    by simp [x4DNonVac, Real.sin_pi_div_two]⟩

theorem x4DNonVac_killingSurfaceGravity :
    Real.sqrt (-(1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
        (lgtDiag4D 2 (8 * Real.pi) 1 μ x4DNonVac)⁻¹ *
          (lgtDiag4D 2 (8 * Real.pi) 1 ν x4DNonVac)⁻¹ *
          ((lgtMetric4D 2 (8 * Real.pi) 1) ⟨x4DNonVac, x4DNonVac_mem⟩
            ((lgtMetric4D 2 (8 * Real.pi) 1).leviCivitaConnection
              (coordVec (lgtDomain4D 2 (8 * Real.pi) 1) μ) ⟨x4DNonVac, x4DNonVac_mem⟩
              (coordVec (lgtDomain4D 2 (8 * Real.pi) 1) 0 ⟨x4DNonVac, x4DNonVac_mem⟩))
            (coordVec (lgtDomain4D 2 (8 * Real.pi) 1) ν ⟨x4DNonVac, x4DNonVac_mem⟩)) ^ 2) =
      1 / 100 := by
  rw [lgtMetric4D_killingSurfaceGravity_eq 2 (mul_pos (by norm_num) Real.pi_pos) 1
      ⟨x4DNonVac, x4DNonVac_mem⟩,
    show x4DNonVac 1 = 10 by simp [x4DNonVac], lgtLapse_deriv 2 (8 * Real.pi) 1 (by norm_num)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; norm_num

end NonVacuity

end Papers.arxiv_2504_04331
