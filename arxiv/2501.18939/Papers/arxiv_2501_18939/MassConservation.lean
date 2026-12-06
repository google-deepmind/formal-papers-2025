module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. V. Peskov, T. M. Lysak, "Simple
   numerical scheme for solving the impregnation equations in a porous pellet",
   arXiv:2501.18939, https://arxiv.org/abs/2501.18939. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18939.Defs
public import Papers.arxiv_2501_18939.CapillaryHydrodynamics
public import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.ProjIcc

/-!
# Continuous Solute Mass Conservation and Moving-Front Balance

Rigorous moving-boundary differentiation and integral mass-balance identities for the continuous
two-phase spherical pellet impregnation model (`arXiv:2501.18939`, Section 2 and Section 4).

## Main declarations

- `pelletSoluteMass_hasDerivWithinAt`: moving-boundary Leibniz differentiation of the total wet
  pellet solute mass $M_2(\tau)$ on compact time intervals $[t_1, t_2]$, yielding
  $M_2'(\tau) = u^0 Q(\tau) + \eta Q(\tau) \theta(\rho_f(\tau), \tau)$.
- `pelletSoluteMass_eq_enteredSoluteMass_add_frontIntegral`: exact continuous mass-balance law
  $M_2(\tau) = M_1(\tau) + \eta \int_0^\tau Q(\xi)\,\theta(\rho_f(\xi), \xi)\,\mathrm{d}\xi$
  for $\tau \in [0, \tau_e]$.
- `pelletSoluteMass_eq_enteredSoluteMass`: continuous solute mass conservation
  $M_2(\tau) = M_1(\tau)$ when the advancing front carries zero adsorbed species concentration
  ($\theta(\rho_f(\tau), \tau) = 0$).
- `counterexampleU`, `counterexampleTheta`, `counterexample_wetBoxBounded`,
  `counterexample_soluteTransportEq`, `counterexample_adsorptionKineticsEq`,
  `counterexample_danckwertsBC`, `counterexample_frontNeumannBC`,
  `massBalance_counterexample_ex1`, `massBalance_counterexample_reachTime`: smooth steady-state
  counterexample on the first numerical benchmark parameter set showing $M_2(\tau) \ne M_1(\tau)$
  when $\theta(\rho_f(\tau), \tau) \ne 0$.
- `massConservation_nonvacuity_witness`: joint non-vacuity witness on the constant-capillary
  impregnation trajectory ($\sigma = 5$, $\tau_e = 1/30$) verifying all physical parameter, PDE,
  boundary, front-zero, and mass-conservation conditions simultaneously.

## Source correspondence

- `sim_sol_imp_02.tex`, Section 2 (lines 50–80) and Section 4 (lines 124–129):
  continuous solute mass balance $M_1(\tau)$ versus $M_2(\tau)$.

## Formalization Notes

In `sim_sol_imp_02.tex`, Section 4 (lines 124–129), it is stated
that for any solution of the Section 2 system, the cumulative entered solute mass
$M_1(\tau) = u^0 \int_0^\tau Q(\xi)\,\mathrm{d}\xi$ equals the total solute mass in the wet
region $M_2(\tau) = \int_0^{\rho_f(\tau)} [u(\xi, \tau) + \eta \theta(\xi, \tau)]
(1 - \xi)^2\,\mathrm{d}\xi$ for each $\tau$. Because Section 2 imposes no boundary condition on
the adsorbed species concentration $\theta(\rho_f(\tau), \tau)$ at the moving front,
differentiating $M_2(\tau)$ gives
$M_2'(\tau) = u^0 Q(\tau) + \eta Q(\tau)\,\theta(\rho_f(\tau), \tau)$, so
$M_2(\tau) = M_1(\tau) + \eta \int_0^\tau Q(\xi)\,\theta(\rho_f(\xi), \xi)\,\mathrm{d}\xi$
(`pelletSoluteMass_eq_enteredSoluteMass_add_frontIntegral`). Equality $M_2(\tau) = M_1(\tau)$ holds
when the front zero-adsorption condition $\theta(\rho_f(\tau), \tau) = 0$ is imposed
(`pelletSoluteMass_eq_enteredSoluteMass`), whereas the steady uniform state $u \equiv 1$,
$\theta \equiv 100/101$ for the first numerical benchmark parameter set satisfies all Section 2
equations and unit-interval bounds on $(0, 1/30)$ while giving
$M_2(\tau) = (701/101)\,M_1(\tau) \ne M_1(\tau)$ (`massBalance_counterexample_ex1`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace Papers.arxiv_2501_18939

/-! ### 1. Moving-Boundary Differentiation and Continuous Mass Balance -/

section MassBalanceTheorems

private theorem spatialFlux_integral_eq (p : ImpregnationParams) (ρf Q : ℝ → ℝ)
    (u θ : ℝ → ℝ → ℝ) {ρe τ : ℝ} (hρe : 0 ≤ ρe) (h_front_mem : ρf τ ∈ Set.Icc 0 ρe)
    (h_cont_t : ContinuousOn (fun ξ ↦ deriv (fun t ↦ u ξ t + p.η * θ ξ t) τ) (Set.Icc 0 ρe))
    (h_space_u : ∀ ξ ∈ Set.Icc 0 (ρf τ), DifferentiableAt ℝ (fun r ↦ u r τ) ξ)
    (h_space_flux : ∀ ξ ∈ Set.Icc 0 (ρf τ),
      DifferentiableAt ℝ (fun r ↦ (1 - r) ^ 2 * deriv (fun r' ↦ u r' τ) r) ξ)
    (h_pde : ∀ ξ ∈ Set.Icc 0 (ρf τ), IsSoluteTransportEq p Q u θ ξ τ)
    (h_bc0 : IsDanckwertsBC p Q u τ) (h_bc1 : IsFrontNeumannBC ρf u τ) :
    ∫ ξ in (0 : ℝ)..(ρf τ), deriv (fun t ↦ u ξ t + p.η * θ ξ t) τ * (1 - ξ) ^ 2 =
      -Q τ * u (ρf τ) τ + Q τ * p.u0 := by
  let Ft : ℝ → ℝ := fun ξ ↦ deriv (fun t ↦ u ξ t + p.η * θ ξ t) τ * (1 - ξ) ^ 2
  let G : ℝ → ℝ := fun ξ ↦ -Q τ * u ξ τ + p.d * (1 - ξ) ^ 2 * deriv (fun r ↦ u r τ) ξ
  have hFt_int : IntervalIntegrable Ft MeasureTheory.volume 0 (ρf τ) :=
    ((h_cont_t.mul ((continuousOn_const.sub continuousOn_id).pow 2)).mono
      (Set.uIcc_subset_Icc ⟨le_rfl, hρe⟩ h_front_mem)).intervalIntegrable
  have hG_deriv : ∀ ξ ∈ Set.uIcc 0 (ρf τ), HasDerivAt G (Ft ξ) ξ := by
    intro ξ hξ
    rw [Set.uIcc_of_le h_front_mem.1] at hξ
    have h1 := (h_space_u ξ hξ).hasDerivAt.const_mul (-Q τ)
    have h2 := (h_space_flux ξ hξ).hasDerivAt.const_mul p.d
    have hG_eq :
        ((fun r ↦ -Q τ * u r τ) +
          fun r ↦ p.d * ((1 - r) ^ 2 * deriv (fun r' ↦ u r' τ) r)) = G := by
      ext r; dsimp only [G, Pi.add_apply]; ring
    have hpde_eq : -Q τ * deriv (fun r ↦ u r τ) ξ +
        p.d * deriv (fun r ↦ (1 - r) ^ 2 * deriv (fun r' ↦ u r' τ) r) ξ = Ft ξ := by
      have hp := (isSoluteTransportEq_iff p Q u θ ξ τ).mp (h_pde ξ hξ)
      dsimp only [Ft]
      linarith [mul_comm ((1 - ξ) ^ 2) (deriv (fun t ↦ u ξ t + p.η * θ ξ t) τ)]
    exact ((h1.add h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ by rw [← hG_eq])).congr_deriv hpde_eq
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hFt_int
  have hbc1_eq := (isFrontNeumannBC_iff ρf u τ).mp h_bc1
  have hbc0_eq := (isDanckwertsBC_iff p Q u τ).mp h_bc0
  have h0_sq : (1 - (0 : ℝ)) ^ 2 = 1 := by ring
  dsimp only [Ft] at hftc
  rw [hftc]
  dsimp only [G]
  rw [hbc1_eq, h0_sq, mul_one, hbc0_eq]
  ring

/-- Relative derivative of the total wet pellet solute mass `pelletSoluteMass p.η ρf u θ`
within a compact time interval `[t₁, t₂]`. -/
theorem pelletSoluteMass_hasDerivWithinAt (p : ImpregnationParams) (ρf Q : ℝ → ℝ)
    (u θ : ℝ → ℝ → ℝ) {ρe t₁ t₂ τ₀ : ℝ} (hρe : 0 ≤ ρe) (ht₁₂ : t₁ < t₂)
    (ht₀ : τ₀ ∈ Set.Icc t₁ t₂)
    (h_front_mem : ∀ τ ∈ Set.Icc t₁ t₂, ρf τ ∈ Set.Icc 0 ρe)
    (h_front_diff : ∀ τ ∈ Set.Icc t₁ t₂, DifferentiableAt ℝ ρf τ)
    (h_flux : ∀ τ ∈ Set.Icc t₁ t₂, IsImbibitionFluxLaw ρf Q τ)
    (h_cont_u : ContinuousOn (Function.uncurry u) (Set.Icc 0 ρe ×ˢ Set.Icc t₁ t₂))
    (h_cont_θ : ContinuousOn (Function.uncurry θ) (Set.Icc 0 ρe ×ˢ Set.Icc t₁ t₂))
    (h_cont_t : ContinuousOn (Function.uncurry fun ξ τ ↦ deriv (fun t ↦ u ξ t + p.η * θ ξ t) τ)
      (Set.Icc 0 ρe ×ˢ Set.Icc t₁ t₂))
    (h_diff_t : ∀ ξ ∈ Set.Icc 0 ρe, ∀ τ ∈ Set.Icc t₁ t₂,
      DifferentiableAt ℝ (fun t ↦ u ξ t + p.η * θ ξ t) τ)
    (h_space_u : ∀ τ ∈ Set.Icc t₁ t₂, ∀ ξ ∈ Set.Icc 0 (ρf τ),
      DifferentiableAt ℝ (fun r ↦ u r τ) ξ)
    (h_space_flux : ∀ τ ∈ Set.Icc t₁ t₂, ∀ ξ ∈ Set.Icc 0 (ρf τ),
      DifferentiableAt ℝ (fun r ↦ (1 - r) ^ 2 * deriv (fun r' ↦ u r' τ) r) ξ)
    (h_pde : ∀ τ ∈ Set.Icc t₁ t₂, ∀ ξ ∈ Set.Icc 0 (ρf τ),
      IsSoluteTransportEq p Q u θ ξ τ)
    (h_bc0 : ∀ τ ∈ Set.Icc t₁ t₂, IsDanckwertsBC p Q u τ)
    (h_bc1 : ∀ τ ∈ Set.Icc t₁ t₂, IsFrontNeumannBC ρf u τ) :
    HasDerivWithinAt (pelletSoluteMass p.η ρf u θ)
      (p.u0 * Q τ₀ + p.η * Q τ₀ * θ (ρf τ₀) τ₀) (Set.Icc t₁ t₂) τ₀ := by
  let F : ℝ → ℝ → ℝ := fun ξ τ ↦ (u ξ τ + p.η * θ ξ τ) * (1 - ξ) ^ 2
  let Ft : ℝ → ℝ → ℝ := fun ξ τ ↦ deriv (fun t ↦ u ξ t + p.η * θ ξ t) τ * (1 - ξ) ^ 2
  have h_geom : ContinuousOn (fun q : ℝ × ℝ ↦ (1 - q.1) ^ 2) (Set.Icc 0 ρe ×ˢ Set.Icc t₁ t₂) :=
    (continuousOn_const.sub continuousOn_fst).pow 2
  have hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc 0 ρe ×ˢ Set.Icc t₁ t₂) :=
    (h_cont_u.add (continuousOn_const.mul h_cont_θ)).mul h_geom
  have hFt_cont : ContinuousOn (Function.uncurry Ft) (Set.Icc 0 ρe ×ˢ Set.Icc t₁ t₂) :=
    h_cont_t.mul h_geom
  have hF_deriv : ∀ ξ ∈ Set.Icc 0 ρe, ∀ τ ∈ Set.Icc t₁ t₂,
      HasDerivWithinAt (fun t ↦ F ξ t) (Ft ξ τ) (Set.Icc t₁ t₂) τ := fun ξ hξ τ hτ ↦
    ((h_diff_t ξ hξ τ hτ).hasDerivAt.hasDerivWithinAt).mul_const ((1 - ξ) ^ 2)
  have hs_mem : ∀ᶠ τ in 𝓝[Set.Icc t₁ t₂] τ₀, ρf τ ∈ Set.Icc 0 ρe :=
    eventually_mem_nhdsWithin.mono fun τ hτ ↦ h_front_mem τ hτ
  have h_leib := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    hF_cont hFt_cont hF_deriv ⟨le_rfl, hρe⟩ ht₀ hs_mem
    (h_front_diff τ₀ ht₀).hasDerivAt.hasDerivWithinAt
  have h_mass_eq : pelletSoluteMass p.η ρf u θ = fun τ ↦ ∫ ξ in (0 : ℝ)..(ρf τ), F ξ τ := by
    ext τ; exact pelletSoluteMass_def p.η ρf u θ τ
  have h_spatial := spatialFlux_integral_eq p ρf Q u θ hρe (h_front_mem τ₀ ht₀)
    (intervalIntegral.continuousOn_slice_left h_cont_t ht₀)
    (h_space_u τ₀ ht₀) (h_space_flux τ₀ ht₀) (h_pde τ₀ ht₀) (h_bc0 τ₀ ht₀) (h_bc1 τ₀ ht₀)
  have h_flux_eq : Q τ₀ = (1 - ρf τ₀) ^ 2 * deriv ρf τ₀ :=
    (isImbibitionFluxLaw_iff ρf Q τ₀).mp (h_flux τ₀ ht₀)
  have h_deriv_eq : F (ρf τ₀) τ₀ * deriv ρf τ₀ + ∫ ξ in (0 : ℝ)..(ρf τ₀), Ft ξ τ₀ =
      p.u0 * Q τ₀ + p.η * Q τ₀ * θ (ρf τ₀) τ₀ := by
    dsimp only [F, Ft]
    rw [h_spatial]
    calc
      (u (ρf τ₀) τ₀ + p.η * θ (ρf τ₀) τ₀) * (1 - ρf τ₀) ^ 2 * deriv ρf τ₀ +
          (-Q τ₀ * u (ρf τ₀) τ₀ + Q τ₀ * p.u0)
          = (u (ρf τ₀) τ₀ + p.η * θ (ρf τ₀) τ₀) * ((1 - ρf τ₀) ^ 2 * deriv ρf τ₀) -
              Q τ₀ * u (ρf τ₀) τ₀ + Q τ₀ * p.u0 := by ring
      _ = (u (ρf τ₀) τ₀ + p.η * θ (ρf τ₀) τ₀) * Q τ₀ - Q τ₀ * u (ρf τ₀) τ₀ + Q τ₀ * p.u0 := by
          rw [← h_flux_eq]
      _ = p.u0 * Q τ₀ + p.η * Q τ₀ * θ (ρf τ₀) τ₀ := by ring
  have h_icc : Set.Icc t₁ t₂ = Set.uIcc t₁ t₂ := (Set.uIcc_of_le ht₁₂.le).symm
  rw [h_mass_eq, h_icc]
  exact h_icc ▸ (h_leib.congr_deriv h_deriv_eq)

private theorem hasDerivAt_cubicVol (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x - x ^ 2 + x ^ 3 / 3) ((1 - r) ^ 2) r := by
  refine (((hasDerivAt_id r).sub (hasDerivAt_pow 2 r)).add
    ((hasDerivAt_pow 3 r).div_const 3)).congr_deriv ?_
  norm_num; ring

private theorem midIcc_subset_Ioo {τ₀ τe : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 τe) :
    Set.Icc (τ₀ / 2) ((τ₀ + τe) / 2) ⊆ Set.Ioo 0 τe := fun _ hτ ↦
  ⟨lt_of_lt_of_le (by linarith [hτ₀.1]) hτ.1, lt_of_le_of_lt hτ.2 (by linarith [hτ₀.2])⟩

private theorem enteredSoluteMass_hasDerivAt (u0 : ℝ) (ρf Q : ℝ → ℝ) {τe τ₀ : ℝ}
    (hτ₀ : τ₀ ∈ Set.Ioo 0 τe) (h_front_0 : ρf 0 = 0)
    (h_front_cont : ContinuousOn ρf (Set.Icc 0 τe))
    (h_front_diff : ∀ τ ∈ Set.Ioo 0 τe, DifferentiableAt ℝ ρf τ)
    (h_flux : ∀ τ ∈ Set.Ioo 0 τe, IsImbibitionFluxLaw ρf Q τ)
    (h_int_Q : IntervalIntegrable Q MeasureTheory.volume 0 τe) :
    HasDerivAt (enteredSoluteMass u0 Q) (u0 * Q τ₀) τ₀ := by
  let V : ℝ → ℝ := fun x ↦ u0 * (ρf x - ρf x ^ 2 + ρf x ^ 3 / 3)
  have hV_deriv : HasDerivAt V (u0 * Q τ₀) τ₀ := by
    have hcomp := (hasDerivAt_cubicVol (ρf τ₀)).comp τ₀ (h_front_diff τ₀ hτ₀).hasDerivAt
    exact (hcomp.congr_deriv
      ((isImbibitionFluxLaw_iff ρf Q τ₀).mp (h_flux τ₀ hτ₀)).symm).const_mul u0
  have hev : enteredSoluteMass u0 Q =ᶠ[𝓝 τ₀] V := by
    filter_upwards [Ioo_mem_nhds hτ₀.1 hτ₀.2] with τ hτ
    have hτ_icc : τ ∈ Set.Icc 0 τe := ⟨hτ.1.le, hτ.2.le⟩
    let vol : ℝ → ℝ := fun x ↦ ρf x - ρf x ^ 2 + ρf x ^ 3 / 3
    have hvol_cont : ContinuousOn vol (Set.Icc 0 τ) := by
      have hρ_sub := h_front_cont.mono (Set.Icc_subset_Icc_right hτ_icc.2)
      exact (hρ_sub.sub (hρ_sub.pow 2)).add ((hρ_sub.pow 3).div_const 3)
    have hvol_deriv : ∀ ξ ∈ Set.Ioo 0 τ, HasDerivAt vol (Q ξ) ξ := fun ξ hξ ↦ by
      have hξ_ioo : ξ ∈ Set.Ioo 0 τe := ⟨hξ.1, hξ.2.trans_le hτ_icc.2⟩
      exact ((hasDerivAt_cubicVol (ρf ξ)).comp ξ (h_front_diff ξ hξ_ioo).hasDerivAt).congr_deriv
        ((isImbibitionFluxLaw_iff ρf Q ξ).mp (h_flux ξ hξ_ioo)).symm
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ_icc.1 hvol_cont hvol_deriv
      (h_int_Q.mono_set (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc hτ_icc)))
    have hvol0 : vol 0 = 0 := by dsimp only [vol]; rw [h_front_0]; ring
    rw [enteredSoluteMass_def, hftc, hvol0, sub_zero]
  exact hV_deriv.congr_of_eventuallyEq hev

private theorem frontTotalIntegral_hasDerivAt (p : ImpregnationParams) (ρf Q : ℝ → ℝ)
    (u θ : ℝ → ℝ → ℝ) {τe ρe τ₀ : ℝ} (hρe : 0 ≤ ρe) (hτ₀ : τ₀ ∈ Set.Ioo 0 τe)
    (h_front_mem : ∀ τ ∈ Set.Icc 0 τe, ρf τ ∈ Set.Icc 0 ρe)
    (h_front_cont : ContinuousOn ρf (Set.Icc 0 τe))
    (h_front_diff : ∀ τ ∈ Set.Ioo 0 τe, DifferentiableAt ℝ ρf τ)
    (h_flux : ∀ τ ∈ Set.Ioo 0 τe, IsImbibitionFluxLaw ρf Q τ)
    (h_int_Q : IntervalIntegrable Q MeasureTheory.volume 0 τe)
    (h_int_QW : IntervalIntegrable (fun ξ ↦ Q ξ * (u (ρf ξ) ξ + p.η * θ (ρf ξ) ξ))
      MeasureTheory.volume 0 τe)
    (h_cont_u : ContinuousOn (Function.uncurry u) (Set.Icc 0 ρe ×ˢ Set.Icc 0 τe))
    (h_cont_θ : ContinuousOn (Function.uncurry θ) (Set.Icc 0 ρe ×ˢ Set.Icc 0 τe))
    (h_cont_t : ContinuousOn (Function.uncurry fun ξ τ ↦ deriv (fun t ↦ u ξ t + p.η * θ ξ t) τ)
      (Set.Icc 0 ρe ×ˢ Set.Ioo 0 τe))
    (h_diff_t : ∀ ξ ∈ Set.Icc 0 ρe, ∀ τ ∈ Set.Ioo 0 τe,
      DifferentiableAt ℝ (fun t ↦ u ξ t + p.η * θ ξ t) τ) :
    HasDerivAt
      (fun τ ↦ ∫ ξ in (0 : ℝ)..τ, Q ξ * (u (ρf ξ) ξ + p.η * θ (ρf ξ) ξ))
      (Q τ₀ * (u (ρf τ₀) τ₀ + p.η * θ (ρf τ₀) τ₀)) τ₀ := by
  let W : ℝ → ℝ → ℝ := fun ξ τ ↦ u ξ τ + p.η * θ ξ τ
  let Wt : ℝ → ℝ → ℝ := fun ξ τ ↦ deriv (fun t ↦ u ξ t + p.η * θ ξ t) τ
  have hτe : 0 < τe := hτ₀.1.trans hτ₀.2
  have hτ₀_icc : τ₀ ∈ Set.Icc 0 τe := ⟨hτ₀.1.le, hτ₀.2.le⟩
  have hW_cont : ContinuousOn (Function.uncurry W) (Set.Icc 0 ρe ×ˢ Set.Icc 0 τe) :=
    h_cont_u.add (continuousOn_const.mul h_cont_θ)
  let t₁ : ℝ := τ₀ / 2
  let t₂ : ℝ := (τ₀ + τe) / 2
  have ht₁_lt : t₁ < τ₀ := by dsimp only [t₁]; linarith [hτ₀.1]
  have ht₂_gt : τ₀ < t₂ := by dsimp only [t₂]; linarith [hτ₀.2]
  have hJ_sub_ioo : Set.Icc t₁ t₂ ⊆ Set.Ioo 0 τe := midIcc_subset_Ioo hτ₀
  have hJ_sub_icc : Set.Icc t₁ t₂ ⊆ Set.Icc 0 τe := fun τ hτ ↦
    ⟨(hJ_sub_ioo hτ).1.le, (hJ_sub_ioo hτ).2.le⟩
  have ht₀_mem : τ₀ ∈ Set.Icc t₁ t₂ := ⟨ht₁_lt.le, ht₂_gt.le⟩
  let g₁ : ℝ → ℝ := fun r ↦
    W (Set.projIcc 0 ρe hρe r : ℝ) τ₀ * (1 - (Set.projIcc 0 ρe hρe r : ℝ)) ^ 2
  have hg₁_cont : Continuous g₁ := by
    have hW_slice := intervalIntegral.continuousOn_slice_left hW_cont hτ₀_icc
    have hproj_val : Continuous (fun r : ℝ ↦ (Set.projIcc 0 ρe hρe r : ℝ)) :=
      continuous_subtype_val.comp continuous_projIcc
    exact (hW_slice.comp_continuous hproj_val fun r ↦ (Set.projIcc 0 ρe hρe r).2).mul
      ((continuous_const.sub hproj_val).pow 2)
  let H₁ : ℝ → ℝ := fun r ↦ ∫ x in (0 : ℝ)..r, g₁ x
  have hH₁_deriv : ∀ r : ℝ, HasDerivAt H₁ (g₁ r) r := fun r ↦
    (hg₁_cont.integral_hasStrictDerivAt 0 r).hasDerivAt
  have hW0_int : ∀ τ ∈ Set.Icc t₁ t₂,
      IntervalIntegrable (fun ξ ↦ Q ξ * W (ρf ξ) τ₀) MeasureTheory.volume τ₀ τ := by
    intro τ hτ
    have hW0_cont : ContinuousOn (fun ξ ↦ W (ρf ξ) τ₀) (Set.Icc 0 τe) :=
      (intervalIntegral.continuousOn_slice_left hW_cont hτ₀_icc).comp h_front_cont h_front_mem
    exact (h_int_Q.mul_continuousOn ((Set.uIcc_of_le hτe.le).symm ▸ hW0_cont)).mono_set
      ((Set.uIcc_subset_Icc (hJ_sub_icc ht₀_mem) (hJ_sub_icc hτ)).trans
        (Set.uIcc_of_le hτe.le).ge)
  have hA_eq : ∀ τ ∈ Set.Icc t₁ t₂,
      ∫ ξ in τ₀..τ, Q ξ * W (ρf ξ) τ₀ = H₁ (ρf τ) - H₁ (ρf τ₀) := by
    intro τ hτ
    have hHρ_cont : ContinuousOn (fun ξ ↦ H₁ (ρf ξ)) (Set.uIcc τ₀ τ) :=
      (intervalIntegral.differentiable_integral_of_continuous hg₁_cont).continuous.comp_continuousOn
        (h_front_cont.mono ((Set.uIcc_subset_Icc ht₀_mem hτ).trans hJ_sub_icc))
    have hHρ_deriv : ∀ ξ ∈ Set.Ioo (min τ₀ τ) (max τ₀ τ),
        HasDerivWithinAt (fun x ↦ H₁ (ρf x)) (Q ξ * W (ρf ξ) τ₀) (Set.Ioi ξ) ξ := by
      intro ξ hξ
      have hξ_J := (Set.uIcc_subset_Icc ht₀_mem hτ) ⟨hξ.1.le, hξ.2.le⟩
      have hξ_ioo := hJ_sub_ioo hξ_J
      have hcomp := (hH₁_deriv (ρf ξ)).comp ξ (h_front_diff ξ hξ_ioo).hasDerivAt
      refine (hcomp.congr_deriv ?_).hasDerivWithinAt
      dsimp only [g₁]
      rw [Set.projIcc_of_mem hρe (h_front_mem ξ (hJ_sub_icc hξ_J)),
        (isImbibitionFluxLaw_iff ρf Q ξ).mp (h_flux ξ hξ_ioo)]
      ring
    exact intervalIntegral.integral_eq_sub_of_hasDeriv_right hHρ_cont hHρ_deriv (hW0_int τ hτ)
  have hA_deriv : HasDerivAt (fun τ ↦ H₁ (ρf τ) - H₁ (ρf τ₀)) (Q τ₀ * W (ρf τ₀) τ₀) τ₀ := by
    have hcomp := ((hH₁_deriv (ρf τ₀)).comp τ₀ (h_front_diff τ₀ hτ₀).hasDerivAt).sub_const
      (H₁ (ρf τ₀))
    refine hcomp.congr_deriv ?_
    dsimp only [g₁]
    rw [Set.projIcc_of_mem hρe (h_front_mem τ₀ hτ₀_icc),
      (isImbibitionFluxLaw_iff ρf Q τ₀).mp (h_flux τ₀ hτ₀)]
    ring
  have hWt_contK : ContinuousOn (Function.uncurry Wt) (Set.Icc 0 ρe ×ˢ Set.Icc t₁ t₂) :=
    h_cont_t.mono (Set.prod_mono Subset.rfl hJ_sub_ioo)
  obtain ⟨p₀, _, hp₀_max⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, τ₀), ⟨le_rfl, hρe⟩, ht₀_mem⟩ (continuous_norm.comp_continuousOn hWt_contK)
  let M : ℝ := ‖Function.uncurry Wt p₀‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  have hWt_le : ∀ r ∈ Set.Icc 0 ρe, ∀ t ∈ Set.Icc t₁ t₂, ‖Wt r t‖ ≤ M := fun r hr t ht ↦
    isMaxOn_iff.mp hp₀_max (r, t) ⟨hr, ht⟩
  have hW_lip : ∀ ξ ∈ Set.Icc t₁ t₂, |W (ρf ξ) ξ - W (ρf ξ) τ₀| ≤ M * |ξ - τ₀| := by
    intro ξ hξ
    have hρ_mem := h_front_mem ξ (hJ_sub_icc hξ)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ W (ρf ξ) t) (f' := fun t ↦ Wt (ρf ξ) t)
      (fun t ht ↦ (h_diff_t (ρf ξ) hρ_mem t
        (hJ_sub_ioo (Set.uIcc_subset_Icc ht₀_mem hξ ht))).hasDerivAt.hasDerivWithinAt)
      (fun t ht ↦ hWt_le (ρf ξ) hρ_mem t (Set.uIcc_subset_Icc ht₀_mem hξ ht))
      (convex_uIcc τ₀ ξ) left_mem_uIcc right_mem_uIcc
    simpa only [Real.norm_eq_abs] using hmvt
  let R : ℝ → ℝ := fun τ ↦ ∫ ξ in τ₀..τ, Q ξ * (W (ρf ξ) ξ - W (ρf ξ) τ₀)
  have hR_bound : ∀ τ ∈ Set.Icc t₁ t₂,
      ‖R τ‖ ≤ (M * |τ - τ₀|) * abs (∫ ξ in τ₀..τ, abs (Q ξ)) := by
    intro τ hτ
    have hint_absQ : IntervalIntegrable (fun ξ ↦ (M * |τ - τ₀|) * abs (Q ξ))
        MeasureTheory.volume τ₀ τ :=
      (h_int_Q.abs.mono_set ((Set.uIcc_subset_Icc (hJ_sub_icc ht₀_mem) (hJ_sub_icc hτ)).trans
        (Set.uIcc_of_le hτe.le).ge)).const_mul (M * |τ - τ₀|)
    have hpt : ∀ᵐ ξ ∂MeasureTheory.volume.restrict (Set.uIoc τ₀ τ),
        ‖Q ξ * (W (ρf ξ) ξ - W (ρf ξ) τ₀)‖ ≤ (M * |τ - τ₀|) * abs (Q ξ) := by
      refine (ae_restrict_mem measurableSet_uIoc).mono fun ξ hξ ↦ ?_
      have hξ_uicc : ξ ∈ Set.uIcc τ₀ τ := Set.uIoc_subset_uIcc hξ
      have hξ_dist : |ξ - τ₀| ≤ |τ - τ₀| := abs_sub_left_of_mem_uIcc hξ_uicc
      rw [Real.norm_eq_abs, abs_mul]
      calc
        abs (Q ξ) * |W (ρf ξ) ξ - W (ρf ξ) τ₀|
            ≤ abs (Q ξ) * (M * |ξ - τ₀|) :=
              mul_le_mul_of_nonneg_left (hW_lip ξ (Set.uIcc_subset_Icc ht₀_mem hτ hξ_uicc))
                (abs_nonneg _)
        _ ≤ abs (Q ξ) * (M * |τ - τ₀|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξ_dist hM_nn) (abs_nonneg _)
        _ = (M * |τ - τ₀|) * abs (Q ξ) := by ring
    have hle := intervalIntegral.norm_integral_le_abs_of_norm_le hpt hint_absQ
    have hpull : abs (∫ ξ in τ₀..τ, (M * |τ - τ₀|) * abs (Q ξ)) =
        (M * |τ - τ₀|) * abs (∫ ξ in τ₀..τ, abs (Q ξ)) := by
      rw [intervalIntegral.integral_const_mul, abs_mul,
        abs_of_nonneg (mul_nonneg hM_nn (abs_nonneg _))]
    rwa [hpull] at hle
  have hR_deriv : HasDerivAt R 0 τ₀ := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have h_absQ_cont : ContinuousOn (fun τ ↦ ∫ ξ in τ₀..τ, abs (Q ξ)) (Set.Icc 0 τe) := by
      simpa only [Set.uIcc_of_le hτe.le] using
        intervalIntegral.continuousOn_primitive_interval' h_int_Q.abs
          ((Set.uIcc_of_le hτe.le).symm ▸ hτ₀_icc)
    have hM1 : 0 < M + 1 := by positivity
    have h_small : ∀ᶠ τ in 𝓝 τ₀, abs (∫ ξ in τ₀..τ, abs (Q ξ)) < ε / (M + 1) := by
      have htend : Tendsto (fun τ ↦ abs (∫ ξ in τ₀..τ, abs (Q ξ))) (𝓝 τ₀) (𝓝 0) := by
        simpa [Real.norm_eq_abs] using
          (h_absQ_cont.continuousAt (Icc_mem_nhds hτ₀.1 hτ₀.2)).norm.tendsto
      exact htend.eventually (gt_mem_nhds (div_pos hε hM1))
    filter_upwards [Icc_mem_nhds ht₁_lt ht₂_gt, h_small] with τ hτ hQ
    have hR0 : R τ₀ = 0 := intervalIntegral.integral_same
    rw [hR0, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs (τ - τ₀)]
    have hne : M + 1 ≠ 0 := hM1.ne'
    calc
      ‖R τ‖ ≤ (M * |τ - τ₀|) * abs (∫ ξ in τ₀..τ, abs (Q ξ)) := hR_bound τ hτ
      _ ≤ (M * |τ - τ₀|) * (ε / (M + 1)) :=
          mul_le_mul_of_nonneg_left hQ.le (mul_nonneg hM_nn (abs_nonneg _))
      _ ≤ ((M + 1) * |τ - τ₀|) * (ε / (M + 1)) := by
          nlinarith [abs_nonneg (τ - τ₀), div_pos hε hM1]
      _ = ε * |τ - τ₀| := by field_simp [hne]
  let I₀ : ℝ := ∫ ξ in (0 : ℝ)..τ₀, Q ξ * W (ρf ξ) ξ
  have h_comb_deriv : HasDerivAt (fun τ ↦ I₀ + (H₁ (ρf τ) - H₁ (ρf τ₀)) + R τ)
      (Q τ₀ * W (ρf τ₀) τ₀) τ₀ :=
    (((hasDerivAt_const τ₀ I₀).add hA_deriv).add hR_deriv).congr_deriv (by ring)
  have hev_W : (fun τ ↦ ∫ ξ in (0 : ℝ)..τ, Q ξ * W (ρf ξ) ξ) =ᶠ[𝓝 τ₀]
      (fun τ ↦ I₀ + (H₁ (ρf τ) - H₁ (ρf τ₀)) + R τ) := by
    filter_upwards [Icc_mem_nhds ht₁_lt ht₂_gt] with τ hτ
    rw [← hA_eq τ hτ]
    have hint_0_t0 := h_int_QW.mono_set (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc hτ₀_icc))
    have hint_t0_t := h_int_QW.mono_set
      ((Set.uIcc_subset_Icc (hJ_sub_icc ht₀_mem) (hJ_sub_icc hτ)).trans (Set.uIcc_of_le hτe.le).ge)
    have hR_eq : R τ = ∫ ξ in τ₀..τ, (Q ξ * W (ρf ξ) ξ - Q ξ * W (ρf ξ) τ₀) :=
      intervalIntegral.integral_congr fun ξ _ ↦ by ring
    have hsplit_R : (∫ ξ in τ₀..τ, Q ξ * W (ρf ξ) τ₀) + R τ =
        ∫ ξ in τ₀..τ, Q ξ * W (ρf ξ) ξ := by
      rw [hR_eq, ← intervalIntegral.integral_add (hW0_int τ hτ) (hint_t0_t.sub (hW0_int τ hτ))]
      exact intervalIntegral.integral_congr fun ξ _ ↦ by ring
    dsimp only [I₀]
    rw [add_assoc, hsplit_R, intervalIntegral.integral_add_adjacent_intervals hint_0_t0 hint_t0_t]
  exact h_comb_deriv.congr_of_eventuallyEq hev_W

private theorem frontLiquidIntegral_hasDerivAt (p : ImpregnationParams) (ρf Q : ℝ → ℝ)
    (u θ : ℝ → ℝ → ℝ) {τe ρe τ₀ : ℝ} (hρe : 0 ≤ ρe) (hτ₀ : τ₀ ∈ Set.Ioo 0 τe)
    (h_front_0 : ρf 0 = 0)
    (h_front_mem : ∀ τ ∈ Set.Icc 0 τe, ρf τ ∈ Set.Icc 0 ρe)
    (h_front_cont : ContinuousOn ρf (Set.Icc 0 τe))
    (h_front_diff : ∀ τ ∈ Set.Ioo 0 τe, DifferentiableAt ℝ ρf τ)
    (h_flux : ∀ τ ∈ Set.Ioo 0 τe, IsImbibitionFluxLaw ρf Q τ)
    (h_int_Q : IntervalIntegrable Q MeasureTheory.volume 0 τe)
    (h_int_Qu : IntervalIntegrable (fun ξ ↦ Q ξ * u (ρf ξ) ξ) MeasureTheory.volume 0 τe)
    (h_cont_t : ContinuousOn (Function.uncurry fun ξ τ ↦ deriv (fun t ↦ u ξ t + p.η * θ ξ t) τ)
      (Set.Icc 0 ρe ×ˢ Set.Ioo 0 τe))
    (h_space_u : ∀ τ ∈ Set.Ioo 0 τe, ∀ ξ ∈ Set.Icc 0 (ρf τ),
      DifferentiableAt ℝ (fun r ↦ u r τ) ξ)
    (h_space_flux : ∀ τ ∈ Set.Ioo 0 τe, ∀ ξ ∈ Set.Icc 0 (ρf τ),
      DifferentiableAt ℝ (fun r ↦ (1 - r) ^ 2 * deriv (fun r' ↦ u r' τ) r) ξ)
    (h_pde : ∀ τ ∈ Set.Ioo 0 τe, ∀ ξ ∈ Set.Icc 0 (ρf τ),
      IsSoluteTransportEq p Q u θ ξ τ)
    (h_bc0 : ∀ τ ∈ Set.Ioo 0 τe, IsDanckwertsBC p Q u τ)
    (h_bc1 : ∀ τ ∈ Set.Ioo 0 τe, IsFrontNeumannBC ρf u τ) :
    HasDerivAt (fun τ ↦ ∫ ξ in (0 : ℝ)..τ, Q ξ * u (ρf ξ) ξ) (Q τ₀ * u (ρf τ₀) τ₀) τ₀ := by
  have hτe : 0 < τe := hτ₀.1.trans hτ₀.2
  let f_u : ℝ → ℝ := fun ξ ↦ Q ξ * u (ρf ξ) ξ - Q ξ * p.u0
  have h_int_fu : IntervalIntegrable f_u MeasureTheory.volume 0 τe :=
    h_int_Qu.sub (h_int_Q.mul_const p.u0)
  let t₁ : ℝ := τ₀ / 2
  let t₂ : ℝ := (τ₀ + τe) / 2
  have ht₁_lt : t₁ < τ₀ := by dsimp only [t₁]; linarith [hτ₀.1]
  have ht₂_gt : τ₀ < t₂ := by dsimp only [t₂]; linarith [hτ₀.2]
  have ht₁₂_le : t₁ ≤ t₂ := (ht₁_lt.trans ht₂_gt).le
  have hJ_sub_ioo : Set.Icc t₁ t₂ ⊆ Set.Ioo 0 τe := midIcc_subset_Ioo hτ₀
  have hJ_sub_icc : Set.Icc t₁ t₂ ⊆ Set.Icc 0 τe := fun τ hτ ↦
    ⟨(hJ_sub_ioo hτ).1.le, (hJ_sub_ioo hτ).2.le⟩
  let ψ : ℝ → ℝ := fun ξ ↦
    -∫ r in (0 : ℝ)..(ρf ξ), deriv (fun t ↦ u r t + p.η * θ r t) ξ * (1 - r) ^ 2
  have hψ_cont : ContinuousOn ψ (Set.Icc t₁ t₂) := by
    have h_ing : ContinuousOn
        (Function.uncurry fun r ξ ↦ deriv (fun t ↦ u r t + p.η * θ r t) ξ * (1 - r) ^ 2)
        (Set.Icc 0 ρe ×ˢ Set.Icc t₁ t₂) :=
      (h_cont_t.mono (Set.prod_mono Subset.rfl hJ_sub_ioo)).mul
        ((continuousOn_const.sub continuousOn_fst).pow 2)
    exact (intervalIntegral.continuousOn_integral_upper_of_continuousOn h_ing ⟨le_rfl, hρe⟩
      (h_front_cont.mono hJ_sub_icc) fun ξ hξ ↦ h_front_mem ξ (hJ_sub_icc hξ)).neg
  have h_eq_on_J : ∀ ξ ∈ Set.Icc t₁ t₂, f_u ξ = ψ ξ := by
    intro ξ hξ
    have hξ_ioo := hJ_sub_ioo hξ
    have hsp := spatialFlux_integral_eq p ρf Q u θ hρe (h_front_mem ξ (hJ_sub_icc hξ))
      (intervalIntegral.continuousOn_slice_left h_cont_t hξ_ioo)
      (h_space_u ξ hξ_ioo) (h_space_flux ξ hξ_ioo) (h_pde ξ hξ_ioo)
      (h_bc0 ξ hξ_ioo) (h_bc1 ξ hξ_ioo)
    dsimp only [f_u, ψ]
    linarith
  let ψ_ext : ℝ → ℝ := fun ξ ↦ ψ (Set.projIcc t₁ t₂ ht₁₂_le ξ : ℝ)
  have hψ_ext_cont : Continuous ψ_ext :=
    hψ_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun ξ ↦ (Set.projIcc t₁ t₂ ht₁₂_le ξ).2
  have hψ_ext_deriv : HasDerivAt (fun τ ↦ ∫ ξ in t₁..τ, ψ_ext ξ) (ψ_ext τ₀) τ₀ :=
    (hψ_ext_cont.integral_hasStrictDerivAt t₁ τ₀).hasDerivAt
  have hfu_deriv : HasDerivAt (fun τ ↦ ∫ ξ in (0 : ℝ)..τ, f_u ξ) (f_u τ₀) τ₀ := by
    let C₀ : ℝ := ∫ ξ in (0 : ℝ)..t₁, f_u ξ
    have h_val : (0 : ℝ) + ψ_ext τ₀ = f_u τ₀ := by
      dsimp only [ψ_ext]
      rw [Set.projIcc_of_mem ht₁₂_le ⟨ht₁_lt.le, ht₂_gt.le⟩,
        ← h_eq_on_J τ₀ ⟨ht₁_lt.le, ht₂_gt.le⟩, zero_add]
    have hd := ((hasDerivAt_const τ₀ C₀).add hψ_ext_deriv).congr_deriv h_val
    have hev : (fun τ ↦ ∫ ξ in (0 : ℝ)..τ, f_u ξ) =ᶠ[𝓝 τ₀]
        (fun τ ↦ C₀ + ∫ ξ in t₁..τ, ψ_ext ξ) := by
      filter_upwards [Icc_mem_nhds ht₁_lt ht₂_gt] with τ hτ
      have hcongr : ∫ ξ in t₁..τ, ψ_ext ξ = ∫ ξ in t₁..τ, f_u ξ := by
        refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
        have hξ_J := Set.uIcc_subset_Icc (left_mem_Icc.mpr ht₁₂_le) hτ hξ
        dsimp only [ψ_ext]
        rw [Set.projIcc_of_mem ht₁₂_le hξ_J, ← h_eq_on_J ξ hξ_J]
      have hint_1 := h_int_fu.mono_set
        (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc (hJ_sub_icc ⟨le_rfl, ht₁₂_le⟩)))
      have hint_2 := h_int_fu.mono_set
        ((Set.uIcc_subset_Icc (hJ_sub_icc ⟨le_rfl, ht₁₂_le⟩) (hJ_sub_icc hτ)).trans
          (Set.uIcc_of_le hτe.le).ge)
      dsimp only [C₀]
      rw [hcongr, intervalIntegral.integral_add_adjacent_intervals hint_1 hint_2]
    exact hd.congr_of_eventuallyEq hev
  have hent_deriv := enteredSoluteMass_hasDerivAt p.u0 ρf Q hτ₀
    h_front_0 h_front_cont h_front_diff h_flux h_int_Q
  have hev_split : (fun τ ↦ ∫ ξ in (0 : ℝ)..τ, Q ξ * u (ρf ξ) ξ) =ᶠ[𝓝 τ₀]
      (fun τ ↦ enteredSoluteMass p.u0 Q τ + ∫ ξ in (0 : ℝ)..τ, f_u ξ) := by
    filter_upwards [Ioo_mem_nhds hτ₀.1 hτ₀.2] with τ hτ
    have hτ_uicc := Set.Icc_subset_uIcc (⟨hτ.1.le, hτ.2.le⟩ : τ ∈ Set.Icc 0 τe)
    have hint_1 := (h_int_Q.mul_const p.u0).mono_set (Set.uIcc_subset_uIcc_left hτ_uicc)
    have hint_2 := h_int_fu.mono_set (Set.uIcc_subset_uIcc_left hτ_uicc)
    rw [enteredSoluteMass_def, mul_comm p.u0, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_add hint_1 hint_2]
    exact intervalIntegral.integral_congr fun ξ _ ↦ by dsimp only [f_u]; ring
  exact ((hent_deriv.add hfu_deriv).congr_of_eventuallyEq hev_split).congr_deriv
    (by dsimp only [f_u]; ring)

/-- Exact continuous solute mass balance on `[0, τe]` relating the total pellet solute mass
`pelletSoluteMass p.η ρf u θ τ`, the entered solute mass `enteredSoluteMass p.u0 Q τ`, and the
advancing-front adsorption integral `p.η * ∫ ξ in 0..τ, Q ξ * θ (ρf ξ) ξ`. -/
theorem pelletSoluteMass_eq_enteredSoluteMass_add_frontIntegral
    (p : ImpregnationParams) (ρf Q : ℝ → ℝ) (u θ : ℝ → ℝ → ℝ) {τe ρe : ℝ}
    (hτe : 0 < τe) (hρe : 0 ≤ ρe)
    (h_front_0 : ρf 0 = 0)
    (h_front_mem : ∀ τ ∈ Set.Icc 0 τe, ρf τ ∈ Set.Icc 0 ρe)
    (h_front_cont : ContinuousOn ρf (Set.Icc 0 τe))
    (h_front_diff : ∀ τ ∈ Set.Ioo 0 τe, DifferentiableAt ℝ ρf τ)
    (h_flux : ∀ τ ∈ Set.Ioo 0 τe, IsImbibitionFluxLaw ρf Q τ)
    (h_int_Q : IntervalIntegrable Q MeasureTheory.volume 0 τe)
    (h_cont_u : ContinuousOn (Function.uncurry u) (Set.Icc 0 ρe ×ˢ Set.Icc 0 τe))
    (h_cont_θ : ContinuousOn (Function.uncurry θ) (Set.Icc 0 ρe ×ˢ Set.Icc 0 τe))
    (h_cont_t : ContinuousOn (Function.uncurry fun ξ τ ↦ deriv (fun t ↦ u ξ t + p.η * θ ξ t) τ)
      (Set.Icc 0 ρe ×ˢ Set.Ioo 0 τe))
    (h_diff_t : ∀ ξ ∈ Set.Icc 0 ρe, ∀ τ ∈ Set.Ioo 0 τe,
      DifferentiableAt ℝ (fun t ↦ u ξ t + p.η * θ ξ t) τ)
    (h_space_u : ∀ τ ∈ Set.Ioo 0 τe, ∀ ξ ∈ Set.Icc 0 (ρf τ),
      DifferentiableAt ℝ (fun r ↦ u r τ) ξ)
    (h_space_flux : ∀ τ ∈ Set.Ioo 0 τe, ∀ ξ ∈ Set.Icc 0 (ρf τ),
      DifferentiableAt ℝ (fun r ↦ (1 - r) ^ 2 * deriv (fun r' ↦ u r' τ) r) ξ)
    (h_pde : ∀ τ ∈ Set.Ioo 0 τe, ∀ ξ ∈ Set.Icc 0 (ρf τ),
      IsSoluteTransportEq p Q u θ ξ τ)
    (h_bc0 : ∀ τ ∈ Set.Ioo 0 τe, IsDanckwertsBC p Q u τ)
    (h_bc1 : ∀ τ ∈ Set.Ioo 0 τe, IsFrontNeumannBC ρf u τ) :
    ∀ τ ∈ Set.Icc 0 τe,
      pelletSoluteMass p.η ρf u θ τ =
        enteredSoluteMass p.u0 Q τ + p.η * ∫ ξ in (0 : ℝ)..τ, Q ξ * θ (ρf ξ) ξ := by
  let D : ℝ → ℝ := fun τ ↦
    pelletSoluteMass p.η ρf u θ τ -
      (enteredSoluteMass p.u0 Q τ + p.η * ∫ ξ in (0 : ℝ)..τ, Q ξ * θ (ρf ξ) ξ)
  have hθ_front_cont : ContinuousOn (fun ξ ↦ θ (ρf ξ) ξ) (Set.Icc 0 τe) :=
    h_cont_θ.comp (h_front_cont.prodMk continuousOn_id) fun ξ hξ ↦ ⟨h_front_mem ξ hξ, hξ⟩
  have h_int_Qθ : IntervalIntegrable (fun ξ ↦ Q ξ * θ (ρf ξ) ξ) MeasureTheory.volume 0 τe :=
    h_int_Q.mul_continuousOn ((Set.uIcc_of_le hτe.le).symm ▸ hθ_front_cont)
  have hW_front_cont : ContinuousOn (fun ξ ↦ u (ρf ξ) ξ + p.η * θ (ρf ξ) ξ) (Set.Icc 0 τe) :=
    (h_cont_u.add (continuousOn_const.mul h_cont_θ)).comp
      (h_front_cont.prodMk continuousOn_id) fun ξ hξ ↦ ⟨h_front_mem ξ hξ, hξ⟩
  have hu_front_cont : ContinuousOn (fun ξ ↦ u (ρf ξ) ξ) (Set.Icc 0 τe) :=
    h_cont_u.comp (h_front_cont.prodMk continuousOn_id) fun ξ hξ ↦ ⟨h_front_mem ξ hξ, hξ⟩
  have h_int_QW : IntervalIntegrable (fun ξ ↦ Q ξ * (u (ρf ξ) ξ + p.η * θ (ρf ξ) ξ))
      MeasureTheory.volume 0 τe :=
    h_int_Q.mul_continuousOn ((Set.uIcc_of_le hτe.le).symm ▸ hW_front_cont)
  have h_int_Qu : IntervalIntegrable (fun ξ ↦ Q ξ * u (ρf ξ) ξ) MeasureTheory.volume 0 τe :=
    h_int_Q.mul_continuousOn ((Set.uIcc_of_le hτe.le).symm ▸ hu_front_cont)
  have hD_deriv : ∀ τ₀ ∈ Set.Ioo 0 τe, HasDerivAt D 0 τ₀ := by
    intro τ₀ hτ₀
    let t₁ : ℝ := τ₀ / 2
    let t₂ : ℝ := (τ₀ + τe) / 2
    have ht₁_lt : t₁ < τ₀ := by dsimp only [t₁]; linarith [hτ₀.1]
    have ht₂_gt : τ₀ < t₂ := by dsimp only [t₂]; linarith [hτ₀.2]
    have hJ_sub_ioo : Set.Icc t₁ t₂ ⊆ Set.Ioo 0 τe := midIcc_subset_Ioo hτ₀
    have hJ_sub_icc : Set.Icc t₁ t₂ ⊆ Set.Icc 0 τe := fun τ hτ ↦
      ⟨(hJ_sub_ioo hτ).1.le, (hJ_sub_ioo hτ).2.le⟩
    have hm2_deriv : HasDerivAt (pelletSoluteMass p.η ρf u θ)
        (p.u0 * Q τ₀ + p.η * Q τ₀ * θ (ρf τ₀) τ₀) τ₀ :=
      (pelletSoluteMass_hasDerivWithinAt p ρf Q u θ hρe (ht₁_lt.trans ht₂_gt)
        ⟨ht₁_lt.le, ht₂_gt.le⟩ (fun τ hτ ↦ h_front_mem τ (hJ_sub_icc hτ))
        (fun τ hτ ↦ h_front_diff τ (hJ_sub_ioo hτ)) (fun τ hτ ↦ h_flux τ (hJ_sub_ioo hτ))
        (h_cont_u.mono (Set.prod_mono Subset.rfl hJ_sub_icc))
        (h_cont_θ.mono (Set.prod_mono Subset.rfl hJ_sub_icc))
        (h_cont_t.mono (Set.prod_mono Subset.rfl hJ_sub_ioo))
        (fun ξ hξ τ hτ ↦ h_diff_t ξ hξ τ (hJ_sub_ioo hτ))
        (fun τ hτ ↦ h_space_u τ (hJ_sub_ioo hτ))
        (fun τ hτ ↦ h_space_flux τ (hJ_sub_ioo hτ))
        (fun τ hτ ↦ h_pde τ (hJ_sub_ioo hτ))
        (fun τ hτ ↦ h_bc0 τ (hJ_sub_ioo hτ))
        (fun τ hτ ↦ h_bc1 τ (hJ_sub_ioo hτ))).hasDerivAt (Icc_mem_nhds ht₁_lt ht₂_gt)
    have hm1_deriv := enteredSoluteMass_hasDerivAt p.u0 ρf Q hτ₀
      h_front_0 h_front_cont h_front_diff h_flux h_int_Q
    have hW_deriv := frontTotalIntegral_hasDerivAt p ρf Q u θ hρe hτ₀
      h_front_mem h_front_cont h_front_diff h_flux h_int_Q h_int_QW
      h_cont_u h_cont_θ h_cont_t h_diff_t
    have hu_deriv := frontLiquidIntegral_hasDerivAt p ρf Q u θ hρe hτ₀
      h_front_0 h_front_mem h_front_cont h_front_diff h_flux h_int_Q h_int_Qu
      h_cont_t h_space_u h_space_flux h_pde h_bc0 h_bc1
    have hev_front : (fun τ ↦ p.η * ∫ ξ in (0 : ℝ)..τ, Q ξ * θ (ρf ξ) ξ) =ᶠ[𝓝 τ₀]
        (fun τ ↦ (∫ ξ in (0 : ℝ)..τ, Q ξ * (u (ρf ξ) ξ + p.η * θ (ρf ξ) ξ)) -
          ∫ ξ in (0 : ℝ)..τ, Q ξ * u (ρf ξ) ξ) := by
      filter_upwards [Ioo_mem_nhds hτ₀.1 hτ₀.2] with τ hτ
      have hτ_uicc := Set.Icc_subset_uIcc (⟨hτ.1.le, hτ.2.le⟩ : τ ∈ Set.Icc 0 τe)
      rw [← intervalIntegral.integral_sub
        (h_int_QW.mono_set (Set.uIcc_subset_uIcc_left hτ_uicc))
        (h_int_Qu.mono_set (Set.uIcc_subset_uIcc_left hτ_uicc)),
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun ξ _ ↦ by ring
    have hfront_deriv : HasDerivAt (fun τ ↦ p.η * ∫ ξ in (0 : ℝ)..τ, Q ξ * θ (ρf ξ) ξ)
        (p.η * Q τ₀ * θ (ρf τ₀) τ₀) τ₀ :=
      ((hW_deriv.sub hu_deriv).congr_of_eventuallyEq hev_front).congr_deriv (by ring)
    exact (hm2_deriv.sub (hm1_deriv.add hfront_deriv)).congr_deriv (by ring)
  have hD_const_ioo : ∀ a ∈ Set.Ioo 0 τe, ∀ b ∈ Set.Ioo 0 τe, D a = D b :=
    fun a ha b hb ↦ isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx ↦ (hD_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hD_deriv x hx).deriv) ha hb
  have hD_cont : ContinuousOn D (Set.Icc 0 τe) := by
    have hF_cont : ContinuousOn
        (Function.uncurry fun ξ τ ↦ (u ξ τ + p.η * θ ξ τ) * (1 - ξ) ^ 2)
        (Set.Icc 0 ρe ×ˢ Set.Icc 0 τe) :=
      (h_cont_u.add (continuousOn_const.mul h_cont_θ)).mul
        ((continuousOn_const.sub continuousOn_fst).pow 2)
    have hm2_cont : ContinuousOn (pelletSoluteMass p.η ρf u θ) (Set.Icc 0 τe) := by
      have hc := intervalIntegral.continuousOn_integral_upper_of_continuousOn
        hF_cont ⟨le_rfl, hρe⟩ h_front_cont h_front_mem
      have heq : pelletSoluteMass p.η ρf u θ =
          fun τ ↦ ∫ ξ in (0 : ℝ)..(ρf τ), (u ξ τ + p.η * θ ξ τ) * (1 - ξ) ^ 2 := by
        ext τ; exact pelletSoluteMass_def p.η ρf u θ τ
      rwa [heq]
    have hQ_prim_cont : ContinuousOn (fun τ ↦ ∫ ξ in (0 : ℝ)..τ, Q ξ) (Set.Icc 0 τe) := by
      simpa only [Set.uIcc_of_le hτe.le] using
        intervalIntegral.continuousOn_primitive_interval' h_int_Q Set.left_mem_uIcc
    have hm1_cont : ContinuousOn (enteredSoluteMass p.u0 Q) (Set.Icc 0 τe) := by
      have heq : enteredSoluteMass p.u0 Q = fun τ ↦ p.u0 * ∫ ξ in (0 : ℝ)..τ, Q ξ := by
        ext τ; exact enteredSoluteMass_def p.u0 Q τ
      rw [heq]
      exact continuousOn_const.mul hQ_prim_cont
    have hfront_prim_cont :
        ContinuousOn (fun τ ↦ ∫ ξ in (0 : ℝ)..τ, Q ξ * θ (ρf ξ) ξ) (Set.Icc 0 τe) := by
      simpa only [Set.uIcc_of_le hτe.le] using
        intervalIntegral.continuousOn_primitive_interval' h_int_Qθ Set.left_mem_uIcc
    exact hm2_cont.sub (hm1_cont.add (continuousOn_const.mul hfront_prim_cont))
  have hD_zero : D 0 = 0 := by
    dsimp only [D]
    rw [pelletSoluteMass_zero p.η ρf u θ h_front_0, enteredSoluteMass_zero,
      intervalIntegral.integral_same]
    ring
  have hD_zero_ioo : Set.EqOn D 0 (Set.Ioo 0 τe) := by
    have hmid : τe / 2 ∈ Set.Ioo 0 τe := ⟨by linarith, by linarith⟩
    have hD_mid : D (τe / 2) = 0 := by
      have htend_mid : Tendsto D (𝓝[Set.Ioo 0 τe] 0) (𝓝 (D (τe / 2))) :=
        tendsto_const_nhds.congr'
          (eventually_mem_nhdsWithin.mono fun x hx ↦ (hD_const_ioo x hx (τe / 2) hmid).symm)
      have htend_0 : Tendsto D (𝓝[Set.Ioo 0 τe] 0) (𝓝 (D 0)) :=
        (hD_cont 0 (left_mem_Icc.mpr hτe.le)).mono_left
          (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
      have hne_bot : (𝓝[Set.Ioo 0 τe] (0 : ℝ)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp
          (by rw [closure_Ioo hτe.ne]; exact left_mem_Icc.mpr hτe.le)
      exact (tendsto_nhds_unique htend_mid htend_0).trans hD_zero
    intro x hx
    exact (hD_const_ioo x hx (τe / 2) hmid).trans hD_mid
  have hD_zero_icc : Set.EqOn D 0 (Set.Icc 0 τe) :=
    hD_zero_ioo.of_subset_closure hD_cont continuousOn_const
      Set.Ioo_subset_Icc_self (by rw [closure_Ioo hτe.ne])
  intro τ hτ
  exact sub_eq_zero.mp (hD_zero_icc hτ)

/-- Continuous solute mass conservation `pelletSoluteMass p.η ρf u θ τ = enteredSoluteMass p.u0 Q τ`
on `[0, τe]` when the advancing liquid front carries zero adsorbed species concentration. -/
theorem pelletSoluteMass_eq_enteredSoluteMass
    (p : ImpregnationParams) (ρf Q : ℝ → ℝ) (u θ : ℝ → ℝ → ℝ) {τe ρe : ℝ}
    (hτe : 0 < τe) (hρe : 0 ≤ ρe)
    (h_front_0 : ρf 0 = 0)
    (h_front_mem : ∀ τ ∈ Set.Icc 0 τe, ρf τ ∈ Set.Icc 0 ρe)
    (h_front_cont : ContinuousOn ρf (Set.Icc 0 τe))
    (h_front_diff : ∀ τ ∈ Set.Ioo 0 τe, DifferentiableAt ℝ ρf τ)
    (h_flux : ∀ τ ∈ Set.Ioo 0 τe, IsImbibitionFluxLaw ρf Q τ)
    (h_int_Q : IntervalIntegrable Q MeasureTheory.volume 0 τe)
    (h_cont_u : ContinuousOn (Function.uncurry u) (Set.Icc 0 ρe ×ˢ Set.Icc 0 τe))
    (h_cont_θ : ContinuousOn (Function.uncurry θ) (Set.Icc 0 ρe ×ˢ Set.Icc 0 τe))
    (h_cont_t : ContinuousOn (Function.uncurry fun ξ τ ↦ deriv (fun t ↦ u ξ t + p.η * θ ξ t) τ)
      (Set.Icc 0 ρe ×ˢ Set.Ioo 0 τe))
    (h_diff_t : ∀ ξ ∈ Set.Icc 0 ρe, ∀ τ ∈ Set.Ioo 0 τe,
      DifferentiableAt ℝ (fun t ↦ u ξ t + p.η * θ ξ t) τ)
    (h_space_u : ∀ τ ∈ Set.Ioo 0 τe, ∀ ξ ∈ Set.Icc 0 (ρf τ),
      DifferentiableAt ℝ (fun r ↦ u r τ) ξ)
    (h_space_flux : ∀ τ ∈ Set.Ioo 0 τe, ∀ ξ ∈ Set.Icc 0 (ρf τ),
      DifferentiableAt ℝ (fun r ↦ (1 - r) ^ 2 * deriv (fun r' ↦ u r' τ) r) ξ)
    (h_pde : ∀ τ ∈ Set.Ioo 0 τe, ∀ ξ ∈ Set.Icc 0 (ρf τ),
      IsSoluteTransportEq p Q u θ ξ τ)
    (h_bc0 : ∀ τ ∈ Set.Ioo 0 τe, IsDanckwertsBC p Q u τ)
    (h_bc1 : ∀ τ ∈ Set.Ioo 0 τe, IsFrontNeumannBC ρf u τ)
    (h_front_zero : ∀ τ ∈ Set.Ioo 0 τe, IsFrontZeroAdsorption ρf θ τ) :
    ∀ τ ∈ Set.Icc 0 τe,
      pelletSoluteMass p.η ρf u θ τ = enteredSoluteMass p.u0 Q τ := by
  intro τ hτ
  have hbal := pelletSoluteMass_eq_enteredSoluteMass_add_frontIntegral p ρf Q u θ hτe hρe
    h_front_0 h_front_mem h_front_cont h_front_diff h_flux h_int_Q
    h_cont_u h_cont_θ h_cont_t h_diff_t h_space_u h_space_flux h_pde h_bc0 h_bc1 τ hτ
  have hint_zero : ∫ ξ in (0 : ℝ)..τ, Q ξ * θ (ρf ξ) ξ = 0 := by
    have hcongr : ∫ ξ in (0 : ℝ)..τ, Q ξ * θ (ρf ξ) ξ = ∫ _ in (0 : ℝ)..τ, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_Ioo_of_le hτ.1 fun ξ hξ ↦ ?_
      have hθ0 := (isFrontZeroAdsorption_iff ρf θ ξ).mp
        (h_front_zero ξ ⟨hξ.1, hξ.2.trans_le hτ.2⟩)
      rw [hθ0, mul_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hbal, hint_zero, mul_zero, add_zero]

end MassBalanceTheorems

/-! ### 2. Steady-State Counterexample and Joint Non-Vacuity Witness -/

section CounterexampleAndWitness

private theorem const_soluteTransportEq (p : ImpregnationParams) (Q : ℝ → ℝ) (c₁ c₂ ξ τ : ℝ) :
    IsSoluteTransportEq p Q (fun _ _ ↦ c₁) (fun _ _ ↦ c₂) ξ τ := by
  rw [isSoluteTransportEq_iff]
  have hdt : deriv (fun _ : ℝ ↦ c₁ + p.η * c₂) τ = 0 := deriv_const τ (c₁ + p.η * c₂)
  have hdx : deriv (fun _ : ℝ ↦ c₁) ξ = 0 := deriv_const ξ c₁
  have hfl : (fun r ↦ (1 - r) ^ 2 * deriv (fun _ : ℝ ↦ c₁) r) = fun _ ↦ (0 : ℝ) := by
    ext r; rw [deriv_const r c₁, mul_zero]
  have hfd : deriv (fun r ↦ (1 - r) ^ 2 * deriv (fun _ : ℝ ↦ c₁) r) ξ = 0 := by
    rw [hfl]; exact deriv_const ξ (0 : ℝ)
  rw [hdt, hdx, hfd]; ring

private theorem const_danckwertsBC (p : ImpregnationParams) (Q : ℝ → ℝ) (τ : ℝ) :
    IsDanckwertsBC p Q (fun _ _ ↦ p.u0) τ := by
  rw [isDanckwertsBC_iff, deriv_const (0 : ℝ) p.u0]; ring

private theorem const_frontNeumannBC (ρf : ℝ → ℝ) (c τ : ℝ) :
    IsFrontNeumannBC ρf (fun _ _ ↦ c) τ := by
  rw [isFrontNeumannBC_iff]; exact deriv_const (ρf τ) c

/-- Spatially and temporally uniform liquid solute concentration `u(ρ, τ) = 1` providing a
smooth steady-state solution to the impregnation equations with nonzero front adsorption. -/
noncomputable def counterexampleU (_ _ : ℝ) : ℝ :=
  1

@[simp, grind =]
theorem counterexampleU_def (ρ τ : ℝ) :
    counterexampleU ρ τ = 1 :=
  rfl

/-- Spatially and temporally uniform adsorbed species concentration `θ(ρ, τ) = 100 / 101` in
equilibrium with `counterexampleU` under `exampleOneParams`. -/
noncomputable def counterexampleTheta (_ _ : ℝ) : ℝ :=
  100 / 101

@[simp, grind =]
theorem counterexampleTheta_def (ρ τ : ℝ) :
    counterexampleTheta ρ τ = 100 / 101 :=
  rfl

/-- The steady uniform pair `(counterexampleU, counterexampleTheta)` satisfies the physical
unit-interval bounds everywhere on the wet region for `τ ∈ (0, 1 / 30)`. -/
theorem counterexample_wetBoxBounded :
    ∀ τ ∈ Set.Ioo 0 (1 / 30), ∀ ρ ∈ Set.Icc 0 (capillaryFrontPos 5 τ),
      IsWetBoxBounded counterexampleU counterexampleTheta ρ τ := by
  intro τ _ ρ _; rw [isWetBoxBounded_iff]; constructor <;> norm_num

/-- The steady uniform pair `(counterexampleU, counterexampleTheta)` satisfies the solute transport
PDE for `exampleOneParams` and constant capillary pressure `σ = 5` on `(0, 1 / 30)`. -/
theorem counterexample_soluteTransportEq :
    ∀ τ ∈ Set.Ioo 0 (1 / 30), ∀ ξ ∈ Set.Icc 0 (capillaryFrontPos 5 τ),
      IsSoluteTransportEq exampleOneParams (capillaryImbibitionRate 5)
        counterexampleU counterexampleTheta ξ τ := by
  intro τ _ ξ _
  have hu : counterexampleU = fun _ _ ↦ (1 : ℝ) := funext fun r ↦ funext (counterexampleU_def r)
  have hθ : counterexampleTheta = fun _ _ ↦ (100 / 101 : ℝ) :=
    funext fun r ↦ funext (counterexampleTheta_def r)
  rw [hu, hθ]
  exact const_soluteTransportEq exampleOneParams (capillaryImbibitionRate 5) 1 (100 / 101) ξ τ

/-- The steady uniform pair `(counterexampleU, counterexampleTheta)` satisfies the adsorption
kinetics ODE for `exampleOneParams` on `(0, 1 / 30)`. -/
theorem counterexample_adsorptionKineticsEq :
    ∀ τ ∈ Set.Ioo 0 (1 / 30), ∀ ξ ∈ Set.Icc 0 (capillaryFrontPos 5 τ),
      IsAdsorptionKineticsEq exampleOneParams counterexampleU counterexampleTheta ξ τ := by
  intro τ _ ξ _
  rw [isAdsorptionKineticsEq_iff]
  have hdt : deriv (fun t ↦ counterexampleTheta ξ t) τ = 0 := by
    simpa only [counterexampleTheta_def] using deriv_const τ (100 / 101 : ℝ)
  have hkPlus : exampleOneParams.kPlus = 10 := rfl
  have hkMinus : exampleOneParams.kMinus = 1 / 10 := rfl
  rw [hdt, counterexampleU_def, counterexampleTheta_def, hkPlus, hkMinus]
  norm_num

/-- `counterexampleU` satisfies the outer-surface Danckwerts boundary condition for
`exampleOneParams` on `(0, 1 / 30)`. -/
theorem counterexample_danckwertsBC :
    ∀ τ ∈ Set.Ioo 0 (1 / 30),
      IsDanckwertsBC exampleOneParams (capillaryImbibitionRate 5) counterexampleU τ := by
  intro τ _
  have hu0 : exampleOneParams.u0 = 1 := rfl
  have hu : counterexampleU = fun _ _ ↦ exampleOneParams.u0 := by
    ext r t; rw [counterexampleU_def, hu0]
  rw [hu]
  exact const_danckwertsBC exampleOneParams (capillaryImbibitionRate 5) τ

/-- `counterexampleU` satisfies the moving-front zero-flux Neumann boundary condition on
`(0, 1 / 30)`. -/
theorem counterexample_frontNeumannBC :
    ∀ τ ∈ Set.Ioo 0 (1 / 30),
      IsFrontNeumannBC (capillaryFrontPos 5) counterexampleU τ := by
  intro τ _
  have hu : counterexampleU = fun _ _ ↦ (1 : ℝ) := funext fun r ↦ funext (counterexampleU_def r)
  rw [hu]
  exact const_frontNeumannBC (capillaryFrontPos 5) 1 τ

/-- Counterexample showing that for the Section 2 system without a front condition on `θ`,
`M₂(τ) = (701 / 101) * M₁(τ) ≠ M₁(τ)` on `(0, 1 / 30]` for `exampleOneParams` (`σ = 5`). -/
theorem massBalance_counterexample_ex1 :
    ∀ τ ∈ Set.Ioc 0 (1 / 30),
      pelletSoluteMass exampleOneParams.η (capillaryFrontPos 5)
          counterexampleU counterexampleTheta τ =
        (701 / 101) *
          enteredSoluteMass exampleOneParams.u0 (capillaryImbibitionRate 5) τ ∧
      pelletSoluteMass exampleOneParams.η (capillaryFrontPos 5)
          counterexampleU counterexampleTheta τ ≠
        enteredSoluteMass exampleOneParams.u0 (capillaryImbibitionRate 5) τ := by
  intro τ hτ
  have hτ_icc : τ ∈ Set.Icc 0 (capillaryReachTime 5) := by
    rw [benchmarkReachTime_eq]; exact ⟨hτ.1.le, hτ.2⟩
  have h_geom_int : ∀ r : ℝ, ∫ ξ in (0 : ℝ)..r, (1 - ξ) ^ 2 = r - r ^ 2 + r ^ 3 / 3 := by
    intro r
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_cubicVol x)
      (((continuous_const.sub continuous_id).pow 2).intervalIntegrable 0 r)
    rw [hftc]; ring
  have hη : exampleOneParams.η = 6 := rfl
  have hu0 : exampleOneParams.u0 = 1 := rfl
  have h_m2 : pelletSoluteMass exampleOneParams.η (capillaryFrontPos 5)
      counterexampleU counterexampleTheta τ =
      (701 / 101) * ((1 - (1 - capillaryFrontPos 5 τ) ^ 3) / 3) := by
    rw [pelletSoluteMass_def]
    have h_cst :
        (fun ξ : ℝ ↦ (counterexampleU ξ τ + exampleOneParams.η * counterexampleTheta ξ τ) *
          (1 - ξ) ^ 2) =
        fun ξ : ℝ ↦ (701 / 101 : ℝ) * (1 - ξ) ^ 2 := by
      ext ξ; rw [counterexampleU_def, counterexampleTheta_def, hη]; ring
    rw [h_cst, intervalIntegral.integral_const_mul, h_geom_int]; ring
  have h_m1 : enteredSoluteMass exampleOneParams.u0 (capillaryImbibitionRate 5) τ =
      (1 - (1 - capillaryFrontPos 5 τ) ^ 3) / 3 := by
    rw [enteredSoluteMass_capillary_eq exampleOneParams.u0 5 (by norm_num) τ hτ_icc, hu0]; ring
  have h_eq : pelletSoluteMass exampleOneParams.η (capillaryFrontPos 5)
      counterexampleU counterexampleTheta τ =
      (701 / 101) * enteredSoluteMass exampleOneParams.u0 (capillaryImbibitionRate 5) τ := by
    rw [h_m2, h_m1]
  have h_m1_pos : 0 < enteredSoluteMass exampleOneParams.u0 (capillaryImbibitionRate 5) τ := by
    rw [h_m1]
    have h0_icc : (0 : ℝ) ∈ Set.Icc 0 (capillaryReachTime 5) :=
      ⟨le_rfl, (capillaryReachTime_pos 5 (by norm_num)).le⟩
    have hρ_pos : 0 < capillaryFrontPos 5 τ := by
      simpa only [capillaryFrontPos_zero 5 (by norm_num)] using
        strictMonoOn_capillaryFrontPos 5 (by norm_num) h0_icc hτ_icc hτ.1
    have h1m_nn : 0 ≤ 1 - capillaryFrontPos 5 τ :=
      sub_nonneg.mpr (capillaryFrontPos_mem_Icc 5 (by norm_num) τ hτ_icc).2
    have h1m_lt : 1 - capillaryFrontPos 5 τ < 1 := sub_lt_self 1 hρ_pos
    have hpow_lt : (1 - capillaryFrontPos 5 τ) ^ 3 < 1 := by
      nlinarith [sq_nonneg (1 - capillaryFrontPos 5 τ)]
    linarith
  refine ⟨h_eq, fun h_contra ↦ ?_⟩
  rw [h_eq] at h_contra; linarith

/-- Reach-time evaluation `τ = 1 / 30` of the counterexample, yielding `M₁(1 / 30) = 1 / 3` and
`M₂(1 / 30) = 701 / 303`. -/
theorem massBalance_counterexample_reachTime :
    enteredSoluteMass exampleOneParams.u0 (capillaryImbibitionRate 5) (1 / 30) = 1 / 3 ∧
      pelletSoluteMass exampleOneParams.η (capillaryFrontPos 5)
          counterexampleU counterexampleTheta (1 / 30) =
        701 / 303 := by
  have hm1 :
      enteredSoluteMass exampleOneParams.u0 (capillaryImbibitionRate 5) (1 / 30) = 1 / 3 := by
    simpa only [benchmarkReachTime_eq] using benchmarkEnteredMass_reachTime
  have hm2 : pelletSoluteMass exampleOneParams.η (capillaryFrontPos 5)
      counterexampleU counterexampleTheta (1 / 30) = 701 / 303 := by
    rw [(massBalance_counterexample_ex1 (1 / 30) ⟨by norm_num, le_rfl⟩).1, hm1]; norm_num
  exact ⟨hm1, hm2⟩

/-- Joint non-vacuity witness on the constant-capillary impregnation trajectory (`σ = 5`,
`τ_e = 1 / 30`) with `kPlus = 0`, `u ≡ 1`, and `θ ≡ 0`, satisfying all physical parameter,
unit-box, PDE, boundary, and front-zero conditions and yielding exact mass conservation
`M₂(τ) = M₁(τ)` on `[0, 1 / 30]` with `M₂(1 / 30) = 1 / 3`. -/
theorem massConservation_nonvacuity_witness :
    let p : ImpregnationParams :=
      { η := 6, d := 1 / 10, kPlus := 0, kMinus := 1 / 10, u0 := 1 }
    let ρf : ℝ → ℝ := capillaryFrontPos 5
    let Q : ℝ → ℝ := capillaryImbibitionRate 5
    let u : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let θ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    IsPhysicalParams p ∧
      (∀ τ ∈ Set.Ioo 0 (1 / 30), ∀ ξ ∈ Set.Icc 0 (ρf τ), IsWetBoxBounded u θ ξ τ) ∧
      (∀ τ ∈ Set.Ioo 0 (1 / 30), ∀ ξ ∈ Set.Icc 0 (ρf τ), IsSoluteTransportEq p Q u θ ξ τ) ∧
      (∀ τ ∈ Set.Ioo 0 (1 / 30), ∀ ξ ∈ Set.Icc 0 (ρf τ), IsAdsorptionKineticsEq p u θ ξ τ) ∧
      (∀ τ ∈ Set.Ioo 0 (1 / 30), IsImbibitionFluxLaw ρf Q τ) ∧
      (∀ τ ∈ Set.Ioo 0 (1 / 30), IsDanckwertsBC p Q u τ) ∧
      (∀ τ ∈ Set.Ioo 0 (1 / 30), IsFrontNeumannBC ρf u τ) ∧
      (∀ τ ∈ Set.Ioo 0 (1 / 30), IsFrontZeroAdsorption ρf θ τ) ∧
      (∀ τ ∈ Set.Icc 0 (1 / 30),
        pelletSoluteMass p.η ρf u θ τ = enteredSoluteMass p.u0 Q τ) ∧
      pelletSoluteMass p.η ρf u θ (1 / 30) = 1 / 3 := by
  intro p ρf Q u θ
  have hphys : IsPhysicalParams p := by rw [isPhysicalParams_iff]; norm_num [p]
  have hbox : ∀ τ ∈ Set.Ioo 0 (1 / 30), ∀ ξ ∈ Set.Icc 0 (ρf τ), IsWetBoxBounded u θ ξ τ := by
    intro τ _ ξ _; rw [isWetBoxBounded_iff]; constructor <;> norm_num [u, θ]
  have hpde : ∀ τ ∈ Set.Ioo 0 (1 / 30), ∀ ξ ∈ Set.Icc 0 (ρf τ),
      IsSoluteTransportEq p Q u θ ξ τ :=
    fun τ _ ξ _ ↦ const_soluteTransportEq p Q 1 0 ξ τ
  have hkin : ∀ τ ∈ Set.Ioo 0 (1 / 30), ∀ ξ ∈ Set.Icc 0 (ρf τ),
      IsAdsorptionKineticsEq p u θ ξ τ := by
    intro τ _ ξ _; rw [isAdsorptionKineticsEq_iff]
    have hdt : deriv (fun t ↦ θ ξ t) τ = 0 := by simpa only [θ] using deriv_const τ (0 : ℝ)
    rw [hdt]; norm_num [p, u, θ]
  have hflux : ∀ τ ∈ Set.Ioo 0 (1 / 30), IsImbibitionFluxLaw ρf Q τ := by
    intro τ hτ; rw [← benchmarkReachTime_eq] at hτ
    exact isImbibitionFluxLaw_capillary 5 (by norm_num) τ hτ
  have hbc0 : ∀ τ ∈ Set.Ioo 0 (1 / 30), IsDanckwertsBC p Q u τ :=
    fun τ _ ↦ const_danckwertsBC p Q τ
  have hbc1 : ∀ τ ∈ Set.Ioo 0 (1 / 30), IsFrontNeumannBC ρf u τ :=
    fun τ _ ↦ const_frontNeumannBC ρf 1 τ
  have hfzero : ∀ τ ∈ Set.Ioo 0 (1 / 30), IsFrontZeroAdsorption ρf θ τ := by
    intro τ _; rw [isFrontZeroAdsorption_iff]
  have hcons : ∀ τ ∈ Set.Icc 0 (1 / 30),
      pelletSoluteMass p.η ρf u θ τ = enteredSoluteMass p.u0 Q τ := by
    have hfront_mem : ∀ τ ∈ Set.Icc 0 (1 / 30), ρf τ ∈ Set.Icc 0 1 := fun τ hτ ↦
      capillaryFrontPos_mem_Icc 5 (by norm_num) τ (benchmarkReachTime_eq.symm ▸ hτ)
    have hfront_cont : ContinuousOn ρf (Set.Icc 0 (1 / 30)) := by
      simpa only [benchmarkReachTime_eq] using continuousOn_capillaryFrontPos 5 (by norm_num)
    have hfront_diff : ∀ τ ∈ Set.Ioo 0 (1 / 30), DifferentiableAt ℝ ρf τ := fun τ hτ ↦
      (hasDerivAt_capillaryFrontPos 5 (by norm_num) τ
        (benchmarkReachTime_eq.symm ▸ hτ)).differentiableAt
    have hint_Q : IntervalIntegrable Q MeasureTheory.volume 0 (1 / 30) := by
      simpa only [benchmarkReachTime_eq] using intervalIntegrable_capillaryImbibitionRate 5
        (by norm_num) (capillaryReachTime 5) ⟨(capillaryReachTime_pos 5 (by norm_num)).le, le_rfl⟩
    have hcont_t :
        ContinuousOn (Function.uncurry fun ξ τ ↦ deriv (fun t ↦ u ξ t + p.η * θ ξ t) τ)
          (Set.Icc 0 1 ×ˢ Set.Ioo 0 (1 / 30)) := by
      have heq : (Function.uncurry fun ξ τ ↦ deriv (fun t ↦ u ξ t + p.η * θ ξ t) τ) =
          fun _ ↦ (0 : ℝ) := by
        ext ⟨ξ, τ⟩; dsimp only [Function.uncurry_apply_pair, u, θ]
        exact deriv_const τ ((1 : ℝ) + p.η * 0)
      rw [heq]; exact continuousOn_const
    have hspace_flux : ∀ τ ∈ Set.Ioo 0 (1 / 30), ∀ ξ ∈ Set.Icc 0 (ρf τ),
        DifferentiableAt ℝ (fun r ↦ (1 - r) ^ 2 * deriv (fun r' ↦ u r' τ) r) ξ := by
      intro τ _ ξ _
      have heq : (fun r ↦ (1 - r) ^ 2 * deriv (fun r' ↦ u r' τ) r) = fun _ ↦ (0 : ℝ) := by
        ext r; rw [show deriv (fun r' ↦ u r' τ) r = 0 from deriv_const r (1 : ℝ), mul_zero]
      rw [heq]; exact differentiableAt_const (c := (0 : ℝ))
    exact pelletSoluteMass_eq_enteredSoluteMass p ρf Q u θ (by norm_num) zero_le_one
      (capillaryFrontPos_zero 5 (by norm_num)) hfront_mem hfront_cont hfront_diff hflux hint_Q
      continuousOn_const continuousOn_const hcont_t
      (fun ξ _ τ _ ↦ differentiableAt_const (c := (1 : ℝ) + p.η * 0))
      (fun τ _ ξ _ ↦ differentiableAt_const (c := (1 : ℝ)))
      hspace_flux hpde hbc0 hbc1 hfzero
  have hreach : pelletSoluteMass p.η ρf u θ (1 / 30) = 1 / 3 := by
    rw [hcons (1 / 30) ⟨by norm_num, le_rfl⟩]
    have hu0 : p.u0 = 1 := rfl
    rw [← benchmarkReachTime_eq, enteredSoluteMass_capillary_reachTime p.u0 5 (by norm_num), hu0]
  exact ⟨hphys, hbox, hpde, hkin, hflux, hbc0, hbc1, hfzero, hcons, hreach⟩

end CounterexampleAndWitness

end Papers.arxiv_2501_18939

end
