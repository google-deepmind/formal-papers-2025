module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Halder, Jaume de Haro, Supriya Pan,
   Tapan Saha, Subenoy Chakraborty, "Matter Creation Cosmologies and Accelerated Expansion",
   arXiv:2502.03256 (v2), https://arxiv.org/abs/2502.03256v2, DOI:
   https://doi.org/10.1007/s10714-025-03499-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Matter Creation Cosmologies: FLRW Conservation Laws, Solutions, and Autonomous Reduction

Formalization of Section 2 and the opening of Section 3 of Halder, de Haro, Pan, Saha, and
Chakraborty (*Matter Creation Cosmologies and Accelerated Expansion*, `arXiv:2502.03256v2`).

## Main declarations

* `creationPressure`, `effectiveDMEoS`, `dimlessX`, `dimlessZ`, `omegaF`, `decelerationParam`:
  canonical cosmological quantities and dimensionless phase-space coordinates.
* `particle_density_deriv_of_total_particle`, `gibbs_entropy_rate_eq`,
  `adiabatic_creation_pressure_eq`: particle number conservation, Gibbs thermodynamic identity, and
  adiabatic creation pressure equivalence.
* `second_fluid_closed_form`, `flrw_acceleration_eq`, `flrw_decelerating_of_annihilation_normal`,
  `flrw_bianchi_consistency`: two-fluid FLRW equations, Bianchi identity, and acceleration equation.
* `dm_density_linear_creation`, `dm_density_lambdaCDM_mimic`, `dm_density_integral_sol`,
  `dm_density_gamma_sol`, `gamma_choice1_deriv`, `gamma_choice2_deriv`: closed-form solutions for
  effective dark-matter density and explicit verification of the two differential ansätze.
* `decelerationParam_two_fluid`, `autonomous_ode_reduction`: flat FLRW deceleration parameter and
  general reduction to the dimensionless autonomous planar ODE in `(x, z)`.

## Source correspondence

- `Main_Rev.tex` (`arXiv:2502.03256v2`):
  - Section 2, Eqs. (`\ref{particle-cons}`)–(`\ref{choice-2}`).
  - Section 3,
    Eqs. (`\ref{dimensionless-variables}`)–(`\ref{two-f-dec}`).

## Formalization Notes

None in Section 2 or Section 3 introduction.
-/

public section

namespace Papers.arxiv_2502_03256

open MeasureTheory Set

/-! ### 1. Core Cosmological Definitions -/

/-- Gravitationally induced adiabatic particle creation pressure `p_c = -(Γ / (3 * H)) * ρ_dm`
for pressure-less dark matter with energy density `ρ_dm`, creation rate `Γ`, and Hubble rate
`H`. -/
noncomputable def creationPressure (Γ H ρ_dm : ℝ) : ℝ :=
  -(Γ / (3 * H)) * ρ_dm

theorem creationPressure_def (Γ H ρ_dm : ℝ) :
    creationPressure Γ H ρ_dm = -(Γ / (3 * H)) * ρ_dm := by rfl

/-- Effective dark-matter equation-of-state parameter `w_dm^eff = -Γ / (3 * H)`. -/
noncomputable def effectiveDMEoS (Γ H : ℝ) : ℝ :=
  -(Γ / (3 * H))

theorem effectiveDMEoS_def (Γ H : ℝ) :
    effectiveDMEoS Γ H = -(Γ / (3 * H)) := by rfl

/-- Dimensionless dark-matter density parameter `x = κ² * ρ_dm / (3 * H²)`. -/
noncomputable def dimlessX (κ ρ_dm H : ℝ) : ℝ :=
  κ ^ 2 * ρ_dm / (3 * H ^ 2)

theorem dimlessX_def (κ ρ_dm H : ℝ) :
    dimlessX κ ρ_dm H = κ ^ 2 * ρ_dm / (3 * H ^ 2) := by rfl

/-- Compactified Hubble variable `z = H₀ / (H₀ + H)` mapping `[0, ∞)` to `(0, 1]`. -/
noncomputable def dimlessZ (H₀ H : ℝ) : ℝ :=
  H₀ / (H₀ + H)

theorem dimlessZ_def (H₀ H : ℝ) :
    dimlessZ H₀ H = H₀ / (H₀ + H) := by rfl

/-- Dimensionless second-fluid density parameter `Ω_f = κ² * ρ_f / (3 * H²)`. -/
noncomputable def omegaF (κ ρ_f H : ℝ) : ℝ :=
  κ ^ 2 * ρ_f / (3 * H ^ 2)

theorem omegaF_def (κ ρ_f H : ℝ) :
    omegaF κ ρ_f H = κ ^ 2 * ρ_f / (3 * H ^ 2) := by rfl

/-- Deceleration parameter `q = -1 - Hdot / H²`. -/
noncomputable def decelerationParam (H Hdot : ℝ) : ℝ :=
  -1 - Hdot / H ^ 2

theorem decelerationParam_def (H Hdot : ℝ) :
    decelerationParam H Hdot = -1 - Hdot / H ^ 2 := by rfl

/-- Flat FLRW constraint `x + Ω_f = 1` when `H ≠ 0` and `H² = (κ² / 3) * (ρ_dm + ρ_f)`. -/
theorem dimlessX_add_omegaF_eq_one {κ ρ_dm ρ_f H : ℝ} (hH : H ≠ 0)
    (hfried : H ^ 2 = κ ^ 2 / 3 * (ρ_dm + ρ_f)) :
    dimlessX κ ρ_dm H + omegaF κ ρ_f H = 1 := by
  rw [dimlessX_def, omegaF_def]
  have h3H : 3 * H ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hH)
  field_simp [h3H]
  linarith

/-- Expressing `H` in terms of `H₀` and `z = H₀ / (H₀ + H)` when `H ≠ 0`, `H₀ + H ≠ 0`, and
`H₀ ≠ 0`. -/
theorem hubble_eq_of_dimlessZ {H₀ H : ℝ} (hH : H ≠ 0) (hsum : H₀ + H ≠ 0) (hH₀ : H₀ ≠ 0) :
    let z := dimlessZ H₀ H
    z ≠ 1 ∧ H = H₀ * (1 - z) / z := by
  intro z
  have hz : z = H₀ / (H₀ + H) := dimlessZ_def H₀ H
  have hz_ne_zero : z ≠ 0 := by rw [hz]; exact div_ne_zero hH₀ hsum
  have hz_ne_one : z ≠ 1 := by
    intro h1
    rw [hz, div_eq_one_iff_eq hsum] at h1
    exact hH (by linarith)
  refine ⟨hz_ne_one, ?_⟩
  rw [hz]
  field_simp [hsum, hH₀]
  ring

/-! ### 2. Particle Conservation, Gibbs Identity, and Creation Pressure -/

/-- From `N = n * V`, `V = V₀ * a³`, `dN/dt = Γ * N`, and `da/dt = H * a`, the particle number
density satisfies `dn/dt + 3 * H * n = n * Γ`. -/
theorem particle_density_deriv_of_total_particle
    {n V N a : ℝ → ℝ} {V₀ H Γ t nd : ℝ}
    (hV₀ : V₀ ≠ 0) (ha : a t ≠ 0)
    (hN : ∀ u, N u = n u * V u) (hV : ∀ u, V u = V₀ * a u ^ 3)
    (ha' : HasDerivAt a (H * a t) t) (hn' : HasDerivAt n nd t)
    (hN' : HasDerivAt N (Γ * N t) t) :
    nd + 3 * H * n t = n t * Γ := by
  have hV' : HasDerivAt V (3 * H * V t) t := by
    have hpow : HasDerivAt (fun u ↦ V₀ * a u ^ 3) (V₀ * (3 * a t ^ 2 * (H * a t))) t :=
      ((ha'.fun_pow 3).const_mul V₀).congr_deriv (by ring)
    have hVfun : V = fun u ↦ V₀ * a u ^ 3 := funext hV
    rw [hVfun]
    refine hpow.congr_deriv ?_
    dsimp only
    ring
  have hprod : HasDerivAt N (nd * V t + n t * (3 * H * V t)) t := by
    have hNfun : N = fun u ↦ n u * V u := funext hN
    rw [hNfun]
    exact hn'.fun_mul hV'
  have heq : nd * V t + n t * (3 * H * V t) = Γ * N t := hprod.unique hN'
  rw [hN t] at heq
  have hVt : V t ≠ 0 := by rw [hV t]; exact mul_ne_zero hV₀ (pow_ne_zero 3 ha)
  apply mul_right_cancel₀ hVt
  linarith

/-- Combining the Gibbs equation `T * ds/dt = d(ρ/n)/dt + p * d(1/n)/dt` with
`dn/dt + 3 * H * n = n * Γ` gives the conservation law
`n * T * ds/dt = dρ/dt + (3 * H - Γ) * (ρ + p)`. -/
theorem gibbs_entropy_rate_eq
    {n ρ : ℝ → ℝ} {p T H Γ t nd ρd sd : ℝ}
    (hn : n t ≠ 0) (hn' : HasDerivAt n nd t) (hρ' : HasDerivAt ρ ρd t)
    (hcons : nd + 3 * H * n t = n t * Γ)
    (hgibbs : T * sd = deriv (fun u ↦ ρ u / n u) t + p * deriv (fun u ↦ 1 / n u) t) :
    n t * T * sd = ρd + (3 * H - Γ) * (ρ t + p) := by
  have hd1 : deriv (fun u ↦ ρ u / n u) t = (ρd * n t - ρ t * nd) / n t ^ 2 :=
    (hρ'.fun_div hn' hn).deriv
  have hd2 : deriv (fun u ↦ 1 / n u) t = -(nd / n t ^ 2) := by
    have hinv := ((hasDerivAt_const t (1 : ℝ)).fun_div hn' hn).deriv
    convert hinv using 1
    ring
  rw [hd1, hd2] at hgibbs
  have hnd : nd = (Γ - 3 * H) * n t := by linarith
  have hsq : n t ^ 2 ≠ 0 := pow_ne_zero 2 hn
  have hrhs : n t * ((ρd * n t - ρ t * nd) / n t ^ 2 + p * -(nd / n t ^ 2)) =
      ρd - (ρ t + p) * (nd / n t) := by
    field_simp [hn, hsq]
    ring
  have hnd_div : nd / n t = Γ - 3 * H := by rw [hnd]; exact mul_div_cancel_right₀ _ hn
  have hmul := congrArg (n t * ·) hgibbs
  rw [hrhs, hnd_div] at hmul
  linarith

/-- Under `H ≠ 0`, rewriting `n * T * ds/dt = dρ/dt + (3 * H - Γ) * (ρ + p)` in terms of
`1 - Γ / (3 * H)`. -/
theorem gibbs_entropy_rate_eq_div
    {n ρ : ℝ → ℝ} {p T H Γ t nd ρd sd : ℝ}
    (hH : H ≠ 0) (hn : n t ≠ 0) (hn' : HasDerivAt n nd t) (hρ' : HasDerivAt ρ ρd t)
    (hcons : nd + 3 * H * n t = n t * Γ)
    (hgibbs : T * sd = deriv (fun u ↦ ρ u / n u) t + p * deriv (fun u ↦ 1 / n u) t) :
    n t * T * sd = ρd + 3 * H * (1 - Γ / (3 * H)) * (ρ t + p) := by
  have h := gibbs_entropy_rate_eq hn hn' hρ' hcons hgibbs
  rw [h]
  have h3H : 3 * H ≠ 0 := mul_ne_zero (by norm_num) hH
  field_simp [h3H]

/-- Adiabatic equivalence (`ds/dt = 0`): `dρ/dt + 3 * H * (ρ + p) = Γ * (ρ + p)` holds if and
only if `dρ/dt + 3 * H * (ρ + p + p_c) = 0` where `p_c = -(Γ / (3 * H)) * (ρ + p)` (`H ≠ 0`). -/
theorem adiabatic_creation_pressure_eq {ρd ρ p H Γ : ℝ} (hH : H ≠ 0) :
    ρd + 3 * H * (ρ + p) = Γ * (ρ + p) ↔
      ρd + 3 * H * (ρ + p + (-(Γ / (3 * H)) * (ρ + p))) = 0 := by
  have h3H : 3 * H ≠ 0 := mul_ne_zero (by norm_num) hH
  have hident : ρd + 3 * H * (ρ + p + (-(Γ / (3 * H)) * (ρ + p))) =
      ρd + 3 * H * (ρ + p) - Γ * (ρ + p) := by
    field_simp [h3H]
    ring
  rw [hident, sub_eq_zero]

/-! ### 3. Two-Fluid FLRW Equations and Closed-Form Density Solutions -/

/-- Exact power-law evolution `ρ_f(t) = ρ_{f0} * (a(t) / a(t₀)) ^ (-3 * (1 + w))` solving
`dρ_f/dt + 3 * H * (1 + w) * ρ_f = 0` whenever `a(u) > 0` and `da/du = H(u) * a(u)`. -/
theorem second_fluid_closed_form
    {ρ_f a H : ℝ → ℝ} {w t₀ t : ℝ} (ht_le : t₀ ≤ t)
    (ha_pos : ∀ u ∈ Icc t₀ t, 0 < a u)
    (ha' : ∀ u ∈ Icc t₀ t, HasDerivAt a (H u * a u) u)
    (hρ' : ∀ u ∈ Icc t₀ t, HasDerivAt ρ_f (-3 * H u * (1 + w) * ρ_f u) u) :
    ρ_f t = ρ_f t₀ * (a t / a t₀) ^ (-3 * (1 + w)) := by
  rcases eq_or_lt_of_le ht_le with rfl | hlt
  · have ha0 : a t₀ ≠ 0 := (ha_pos t₀ ⟨le_rfl, le_rfl⟩).ne'
    rw [div_self ha0, Real.one_rpow, mul_one]
  let g : ℝ → ℝ := fun u ↦ ρ_f u * a u ^ (3 * (1 + w))
  have hg_zero : ∀ u ∈ Icc t₀ t, HasDerivAt g 0 u := fun u hu ↦ by
    have hpow : HasDerivAt (fun s ↦ a s ^ (3 * (1 + w)))
        (H u * a u * (3 * (1 + w)) * a u ^ (3 * (1 + w) - 1)) u :=
      (ha' u hu).rpow_const (Or.inl (ha_pos u hu).ne')
    have hmul := (hρ' u hu).fun_mul hpow
    refine hmul.congr_deriv ?_
    have hau := ha_pos u hu
    have h_rpow : a u ^ (3 * (1 + w) - 1) * a u = a u ^ (3 * (1 + w)) := by
      conv_rhs => rw [show 3 * (1 + w) = (3 * (1 + w) - 1) + 1 by ring]
      rw [Real.rpow_add hau, Real.rpow_one]
    calc
      -3 * H u * (1 + w) * ρ_f u * a u ^ (3 * (1 + w)) +
          ρ_f u * (H u * a u * (3 * (1 + w)) * a u ^ (3 * (1 + w) - 1))
          = -3 * H u * (1 + w) * ρ_f u * a u ^ (3 * (1 + w)) +
              3 * H u * (1 + w) * ρ_f u * (a u ^ (3 * (1 + w) - 1) * a u) := by ring
      _ = 0 := by rw [h_rpow]; ring
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hlt
    (fun u hu ↦ (hg_zero u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ hg_zero u (Ioo_subset_Icc_self hu))
  have hconst : g t = g t₀ := by
    have ht_ne : t - t₀ ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hz : (g t - g t₀) / (t - t₀) = 0 := hc.symm
    rw [div_eq_zero_iff] at hz
    rcases hz with hsub | hbot
    · linarith
    · exact absurd hbot ht_ne
  have hat : 0 < a t := ha_pos t (right_mem_Icc.mpr ht_le)
  have hat₀ : 0 < a t₀ := ha_pos t₀ (left_mem_Icc.mpr ht_le)
  have hdiv : a t ^ (3 * (1 + w)) ≠ 0 := (Real.rpow_pos_of_pos hat _).ne'
  have hdiv₀ : a t₀ ^ (3 * (1 + w)) ≠ 0 := (Real.rpow_pos_of_pos hat₀ _).ne'
  dsimp only [g] at hconst
  have hρt : ρ_f t = ρ_f t₀ * a t₀ ^ (3 * (1 + w)) / a t ^ (3 * (1 + w)) :=
    (eq_div_iff hdiv).mpr hconst
  rw [hρt, show (-3 : ℝ) * (1 + w) = -(3 * (1 + w)) by ring,
    Real.div_rpow hat.le hat₀.le, Real.rpow_neg hat.le, Real.rpow_neg hat₀.le]
  field_simp [hdiv, hdiv₀]

/-- Acceleration equation (`\ref{acc-eqn-two-fluid}`): combining the first and second FLRW
equations with `p_c = creationPressure Γ H ρ_dm` and `p_f = w * ρ_f` yields
`a'' / a = -(κ² / 6) * ((1 - Γ / H) * ρ_dm + (1 + 3 * w) * ρ_f)`. -/
theorem flrw_acceleration_eq
    {a ad add κ ρ_dm ρ_f w Γ k : ℝ}
    (ha : a ≠ 0) (hH_ne : ad / a ≠ 0)
    (hfried1 : (ad / a) ^ 2 + k / a ^ 2 = κ ^ 2 / 3 * (ρ_dm + ρ_f))
    (hfried2 : 2 * ((add * a - ad * ad) / a ^ 2) + 3 * (ad / a) ^ 2 +
        k / a ^ 2 = -κ ^ 2 * (creationPressure Γ (ad / a) ρ_dm + w * ρ_f)) :
    add / a = -(κ ^ 2 / 6) * ((1 - Γ / (ad / a)) * ρ_dm + (1 + 3 * w) * ρ_f) := by
  let H := ad / a
  let Hdot := (add * a - ad * ad) / a ^ 2
  have hadd : add / a = Hdot + H ^ 2 := by
    dsimp [H, Hdot]
    field_simp [ha]
    ring
  rw [hadd]
  rw [creationPressure_def] at hfried2
  change 2 * Hdot + 3 * H ^ 2 + k / a ^ 2 = -κ ^ 2 * (-(Γ / (3 * H)) * ρ_dm + w * ρ_f) at hfried2
  change H ^ 2 + k / a ^ 2 = κ ^ 2 / 3 * (ρ_dm + ρ_f) at hfried1
  have hdiff : 2 * (Hdot + H ^ 2) =
      κ ^ 2 * (Γ / (3 * H) * ρ_dm - w * ρ_f) - κ ^ 2 / 3 * (ρ_dm + ρ_f) := by
    linarith
  have hmul : H * (2 * (Hdot + H ^ 2)) =
      H * (-(κ ^ 2 / 3) * ((1 - Γ / H) * ρ_dm + (1 + 3 * w) * ρ_f)) := by
    have h1 : H * (κ ^ 2 * (Γ / (3 * H) * ρ_dm - w * ρ_f) - κ ^ 2 / 3 * (ρ_dm + ρ_f)) =
        H * (-(κ ^ 2 / 3) * ((1 - Γ / H) * ρ_dm + (1 + 3 * w) * ρ_f)) := by
      field_simp [hH_ne]
      ring
    linarith [congrArg (H * ·) hdiff, h1]
  have h2 : 2 * (Hdot + H ^ 2) =
      -(κ ^ 2 / 3) * ((1 - Γ / H) * ρ_dm + (1 + 3 * w) * ρ_f) :=
    mul_left_cancel₀ hH_ne hmul
  change Hdot + H ^ 2 = -(κ ^ 2 / 6) * ((1 - Γ / H) * ρ_dm + (1 + 3 * w) * ρ_f)
  linarith

/-- For a normal second fluid (`w ≥ 0`), non-negative energy densities with `ρ_dm + ρ_f > 0`,
expanding universe (`H > 0`), and particle annihilation (`Γ < 0`), the acceleration right-hand
side is strictly negative (decelerating expansion). -/
theorem flrw_decelerating_of_annihilation_normal
    {κ ρ_dm ρ_f w Γ H : ℝ} (hκ : κ ≠ 0) (hw : 0 ≤ w)
    (hdm : 0 ≤ ρ_dm) (hf : 0 ≤ ρ_f) (hpos : 0 < ρ_dm + ρ_f) (hH : 0 < H) (hΓ : Γ < 0) :
    -(κ ^ 2 / 6) * ((1 - Γ / H) * ρ_dm + (1 + 3 * w) * ρ_f) < 0 := by
  have hκ2 : 0 < κ ^ 2 := sq_pos_of_ne_zero hκ
  have h1 : 1 < 1 - Γ / H := by
    have : Γ / H < 0 := div_neg_of_neg_of_pos hΓ hH
    linarith
  have h2 : 1 ≤ 1 + 3 * w := by linarith
  have hbr : 0 < (1 - Γ / H) * ρ_dm + (1 + 3 * w) * ρ_f := by
    nlinarith
  nlinarith

/-- Bianchi consistency: differentiating the first Friedmann equation along solutions of the two
fluid conservation laws yields the second Friedmann equation when `H ≠ 0`. -/
theorem flrw_bianchi_consistency
    {a ad add ρ_dm ρ_f : ℝ → ℝ} {κ k w Γ t ρdmd ρfd : ℝ}
    (ha : a t ≠ 0) (ha' : HasDerivAt a (ad t) t) (had' : HasDerivAt ad (add t) t)
    (hH_ne : ad t / a t ≠ 0)
    (hdm' : HasDerivAt ρ_dm ρdmd t) (hf' : HasDerivAt ρ_f ρfd t)
    (hcons_dm : ρdmd + 3 * (ad t / a t) * (1 - Γ / (3 * (ad t / a t))) * ρ_dm t = 0)
    (hcons_f : ρfd + 3 * (ad t / a t) * (1 + w) * ρ_f t = 0)
    (hfried1 : ∀ u, (ad u / a u) ^ 2 + k / a u ^ 2 = κ ^ 2 / 3 * (ρ_dm u + ρ_f u)) :
    2 * ((add t * a t - ad t * ad t) / a t ^ 2) + 3 * (ad t / a t) ^ 2 + k / a t ^ 2 =
      -κ ^ 2 * (creationPressure Γ (ad t / a t) (ρ_dm t) + w * ρ_f t) := by
  let H := fun u ↦ ad u / a u
  let Hdot := (add t * a t - ad t * ad t) / a t ^ 2
  have hH' : HasDerivAt H Hdot t := had'.fun_div ha' ha
  have hLHS' : HasDerivAt (fun u ↦ H u ^ 2 + k / a u ^ 2)
      (2 * H t * Hdot + (-2 * k * ad t / a t ^ 3)) t := by
    have h1 := hH'.fun_pow 2
    have ha3 : HasDerivAt (fun u ↦ k / a u ^ 2) (-k * (2 * a t * ad t) / (a t ^ 2) ^ 2) t := by
      have ha2 : HasDerivAt (fun u ↦ a u ^ 2) (2 * a t * ad t) t := by
        simpa [mul_comm] using ha'.fun_pow 2
      exact ((hasDerivAt_const t k).fun_div ha2 (pow_ne_zero 2 ha)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u ↦ k / a u ^ 2) (-2 * k * ad t / a t ^ 3) t := by
      refine ha3.congr_deriv ?_
      field_simp [ha]
    exact (h1.fun_add h2).congr_deriv (by ring)
  have hRHS' : HasDerivAt (fun u ↦ κ ^ 2 / 3 * (ρ_dm u + ρ_f u))
      (κ ^ 2 / 3 * (ρdmd + ρfd)) t :=
    (hdm'.fun_add hf').const_mul (κ ^ 2 / 3)
  have hfun_eq : (fun u ↦ H u ^ 2 + k / a u ^ 2) = fun u ↦ κ ^ 2 / 3 * (ρ_dm u + ρ_f u) :=
    funext hfried1
  rw [hfun_eq] at hLHS'
  have hderiv_eq := hLHS'.unique hRHS'
  have hf1_t := hfried1 t
  have h3H : 3 * H t ≠ 0 := mul_ne_zero (by norm_num) hH_ne
  have hHt_ne : H t ≠ 0 := hH_ne
  have hdm_eq : ρdmd = -(3 * H t - Γ) * ρ_dm t := by
    change ρdmd + 3 * H t * (1 - Γ / (3 * H t)) * ρ_dm t = 0 at hcons_dm
    have hsimp : 3 * H t * (1 - Γ / (3 * H t)) * ρ_dm t = (3 * H t - Γ) * ρ_dm t := by
      field_simp [h3H, hHt_ne]
    linarith
  have hf_eq : ρfd = -3 * H t * (1 + w) * ρ_f t := by
    change ρfd + 3 * H t * (1 + w) * ρ_f t = 0 at hcons_f
    linarith
  rw [hdm_eq, hf_eq] at hderiv_eq
  rw [creationPressure_def]
  have hstep : 2 * H t * Hdot = 2 * H t * (-(3 / 2) * H t ^ 2 - k / (2 * a t ^ 2) -
      κ ^ 2 / 2 * (-(Γ / (3 * H t)) * ρ_dm t + w * ρ_f t)) := by
    change (ad t / a t) ^ 2 + k / a t ^ 2 = κ ^ 2 / 3 * (ρ_dm t + ρ_f t) at hf1_t
    have hHt : H t = ad t / a t := rfl
    rw [← hHt] at hf1_t
    have ha3 : a t ^ 3 ≠ 0 := pow_ne_zero 3 ha
    have ha2 : a t ^ 2 ≠ 0 := pow_ne_zero 2 ha
    have hLHS_clear :
        a t ^ 3 * (2 * H t * Hdot + -2 * k * ad t / a t ^ 3) =
        a t ^ 3 * (κ ^ 2 / 3 * (-(3 * H t - Γ) * ρ_dm t + -3 * H t * (1 + w) * ρ_f t)) :=
      congrArg (a t ^ 3 * ·) hderiv_eq
    have hf1_clear :
        a t ^ 2 * (H t ^ 2 + k / a t ^ 2) = a t ^ 2 * (κ ^ 2 / 3 * (ρ_dm t + ρ_f t)) :=
      congrArg (a t ^ 2 * ·) hf1_t
    have hc1 : a t ^ 3 * (2 * H t * Hdot + -2 * k * ad t / a t ^ 3) =
        2 * a t ^ 3 * H t * Hdot - 2 * k * ad t := by
      field_simp [ha3]
      ring
    have hc2 : a t ^ 2 * (H t ^ 2 + k / a t ^ 2) = a t ^ 2 * H t ^ 2 + k := by
      field_simp [ha2]
    rw [hc1] at hLHS_clear
    rw [hc2] at hf1_clear
    have hgoal : a t ^ 3 * (2 * H t * Hdot) =
        a t ^ 3 * (2 * H t * (-(3 / 2) * H t ^ 2 - k / (2 * a t ^ 2) -
          κ ^ 2 / 2 * (-(Γ / (3 * H t)) * ρ_dm t + w * ρ_f t))) := by
      have hsub : 2 * k * ad t = 2 * H t * (a t * k) := by
        dsimp [H]; field_simp [ha]
      have hκΓ : a t ^ 3 * (2 * H t * (κ ^ 2 / 2 * (-(Γ / (3 * H t)) * ρ_dm t))) =
          -(a t ^ 3 * (κ ^ 2 / 3 * (Γ * ρ_dm t))) := by
        field_simp [h3H, hHt_ne]
      have hrhs_s :
          a t ^ 3 * (2 * H t * (-(3 / 2) * H t ^ 2 - k / (2 * a t ^ 2) -
            κ ^ 2 / 2 * (-(Γ / (3 * H t)) * ρ_dm t + w * ρ_f t))) =
          -3 * a t ^ 3 * H t ^ 3 - a t * H t * k +
            a t ^ 3 * (κ ^ 2 / 3 * (Γ * ρ_dm t)) -
            a t ^ 3 * H t * κ ^ 2 * w * ρ_f t := by
        have hka : a t ^ 3 * (2 * H t * (k / (2 * a t ^ 2))) = a t * H t * k := by
          field_simp [ha2]
        calc
          a t ^ 3 * (2 * H t * (-(3 / 2) * H t ^ 2 - k / (2 * a t ^ 2) -
              κ ^ 2 / 2 * (-(Γ / (3 * H t)) * ρ_dm t + w * ρ_f t)))
              = -3 * a t ^ 3 * H t ^ 3 - a t ^ 3 * (2 * H t * (k / (2 * a t ^ 2))) -
                  a t ^ 3 * (2 * H t * (κ ^ 2 / 2 * (-(Γ / (3 * H t)) * ρ_dm t))) -
                  a t ^ 3 * H t * κ ^ 2 * w * ρ_f t := by ring
          _ = -3 * a t ^ 3 * H t ^ 3 - a t * H t * k +
                a t ^ 3 * (κ ^ 2 / 3 * (Γ * ρ_dm t)) -
                a t ^ 3 * H t * κ ^ 2 * w * ρ_f t := by rw [hka, hκΓ]; ring
      rw [hrhs_s]
      have hf1_mul := congrArg (a t * H t * ·) hf1_clear
      linarith
    exact mul_left_cancel₀ ha3 hgoal
  have hHdot_eq : Hdot = -(3 / 2) * H t ^ 2 - k / (2 * a t ^ 2) -
      κ ^ 2 / 2 * (-(Γ / (3 * H t)) * ρ_dm t + w * ρ_f t) :=
    mul_left_cancel₀ (mul_ne_zero (by norm_num) hH_ne) hstep
  change 2 * Hdot + 3 * H t ^ 2 + k / a t ^ 2 =
    -κ ^ 2 * (-(Γ / (3 * H t)) * ρ_dm t + w * ρ_f t)
  rw [hHdot_eq]
  ring

/-- Special linear creation rate `Γ = 3 * ε * H` yields `ρ_dm(t) = ρ_{dm,0} * a(t)^(-3*(1-ε))`
when `a(t₀) = 1`. -/
theorem dm_density_linear_creation
    {ρ_dm a H : ℝ → ℝ} {ε t₀ t : ℝ} (ht_le : t₀ ≤ t) (ha₀ : a t₀ = 1)
    (ha_pos : ∀ u ∈ Icc t₀ t, 0 < a u)
    (ha' : ∀ u ∈ Icc t₀ t, HasDerivAt a (H u * a u) u)
    (hρ' : ∀ u ∈ Icc t₀ t, HasDerivAt ρ_dm (-3 * H u * (1 + (-ε)) * ρ_dm u) u) :
    ρ_dm t = ρ_dm t₀ * a t ^ (-3 * (1 - ε)) := by
  have h := second_fluid_closed_form ht_le ha_pos ha' hρ'
  simpa [ha₀, sub_eq_add_neg] using h

/-- Special `ΛCDM`-mimicking creation rate `Γ = 3 * ψ * H * (ρ_c0 / ρ_dm)` solves
`dρ_dm/dt + 3 * H * (ρ_dm - ψ * ρ_c0) = 0` as `ρ_dm(t) = (ρ_{dm,0} - ψ * ρ_c0) * a⁻³ + ψ * ρ_c0`
and gives `H² / H₀² = (Ω_{dm,0} - ψ) * a⁻³ + ψ` in flat single-fluid cosmology. -/
theorem dm_density_lambdaCDM_mimic
    {ρ_dm a H : ℝ → ℝ} {ψ ρ_c0 t₀ t : ℝ} (ht_le : t₀ ≤ t) (ha₀ : a t₀ = 1)
    (ha_pos : ∀ u ∈ Icc t₀ t, 0 < a u)
    (ha' : ∀ u ∈ Icc t₀ t, HasDerivAt a (H u * a u) u)
    (hρ' : ∀ u ∈ Icc t₀ t, HasDerivAt ρ_dm (-3 * H u * (ρ_dm u - ψ * ρ_c0)) u) :
    ρ_dm t = (ρ_dm t₀ - ψ * ρ_c0) * a t ^ (-3 : ℝ) + ψ * ρ_c0 := by
  let δ : ℝ → ℝ := fun u ↦ ρ_dm u - ψ * ρ_c0
  have hδ' : ∀ u ∈ Icc t₀ t, HasDerivAt δ (-3 * H u * (1 + (0 : ℝ)) * δ u) u := fun u hu ↦ by
    have hsub := (hρ' u hu).sub_const (ψ * ρ_c0)
    refine hsub.congr_deriv ?_
    dsimp [δ]
    ring
  have hsol := second_fluid_closed_form ht_le ha_pos ha' hδ'
  dsimp [δ] at hsol
  rw [ha₀, div_one] at hsol
  have hexp : (-3 : ℝ) * (1 + 0) = (-3 : ℝ) := by norm_num
  rw [hexp] at hsol
  linarith

/-- Flat single-fluid Hubble ratio formula for the `ΛCDM`-mimicking creation rate. -/
theorem hubble_ratio_lambdaCDM_mimic
    {κ H₀ a ρ_c0 ψ ρ_dm0 H_t : ℝ} (hH₀ : H₀ ≠ 0) (hρc0 : ρ_c0 = 3 * H₀ ^ 2 / κ ^ 2)
    (hκ : κ ≠ 0) (hfried : H_t ^ 2 = κ ^ 2 / 3 * ((ρ_dm0 - ψ * ρ_c0) * a ^ (-3 : ℝ) + ψ * ρ_c0)) :
    H_t ^ 2 / H₀ ^ 2 = (dimlessX κ ρ_dm0 H₀ - ψ) * a ^ (-3 : ℝ) + ψ := by
  rw [hfried, hρc0, dimlessX_def]
  have hκ2 : κ ^ 2 ≠ 0 := pow_ne_zero 2 hκ
  field_simp [hH₀, hκ2]

/-- Analytic integral solution (`\ref{solution-1}`): for `Γ = Γ̃(H)` (as a function of `a`),
`ρ_sol(t) = ρ₀ * a(t)⁻³ * exp(∫₁^{a(t)} Γ̃(u)/(u * H̃(u)) du)` solves the dark-matter
conservation ODE `dρ/dt + 3 * H * (1 - Γ/(3 * H)) * ρ = 0`. -/
theorem dm_density_integral_sol
    {a H Γtilde Htilde : ℝ → ℝ} {ρ₀ t : ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hat : a t ∈ s)
    (hseg : uIcc (1 : ℝ) (a t) ⊆ s)
    (ha_pos : 0 < a t) (hH_ne : H t ≠ 0) (hH_eq : Htilde (a t) = H t)
    (ha' : HasDerivAt a (H t * a t) t)
    (hcont : ContinuousOn (fun r ↦ Γtilde r / (r * Htilde r)) s) :
    let ρ_sol : ℝ → ℝ := fun τ ↦
      ρ₀ * a τ ^ (-3 : ℝ) * Real.exp (∫ r in (1 : ℝ)..a τ, Γtilde r / (r * Htilde r))
    HasDerivAt ρ_sol (-3 * H t * (1 - Γtilde (a t) / (3 * H t)) * ρ_sol t) t := by
  intro ρ_sol
  let F : ℝ → ℝ := fun y ↦ ∫ r in (1 : ℝ)..y, Γtilde r / (r * Htilde r)
  have hInt : IntervalIntegrable (fun r ↦ Γtilde r / (r * Htilde r)) volume 1 (a t) :=
    (hcont.mono hseg).intervalIntegrable
  have hF_deriv : HasDerivAt F (Γtilde (a t) / (a t * Htilde (a t))) (a t) :=
    intervalIntegral.integral_hasDerivAt_right hInt
      (hcont.stronglyMeasurableAtFilter hs (a t) hat)
      (hcont.continuousAt (hs.mem_nhds hat))
  have hFoA_deriv : HasDerivAt (fun τ ↦ F (a τ))
      ((Γtilde (a t) / (a t * Htilde (a t))) * (H t * a t)) t :=
    hF_deriv.comp t ha'
  have hExp_deriv : HasDerivAt (fun τ ↦ Real.exp (F (a τ)))
      (Real.exp (F (a t)) * ((Γtilde (a t) / (a t * Htilde (a t))) * (H t * a t))) t :=
    hFoA_deriv.exp
  have hPow_deriv : HasDerivAt (fun τ ↦ ρ₀ * a τ ^ (-3 : ℝ))
      (ρ₀ * ((-3 : ℝ) * a t ^ (-3 - 1 : ℝ) * (H t * a t))) t :=
    ((ha'.rpow_const (Or.inl ha_pos.ne')).const_mul ρ₀).congr_deriv (by ring)
  have hmul := hPow_deriv.fun_mul hExp_deriv
  refine hmul.congr_deriv ?_
  have h_rpow : a t ^ (-3 - 1 : ℝ) * a t = a t ^ (-3 : ℝ) := by
    conv_rhs => rw [show (-3 : ℝ) = (-3 - 1 : ℝ) + 1 by norm_num]
    rw [Real.rpow_add ha_pos, Real.rpow_one]
  have h_chain : (Γtilde (a t) / (a t * Htilde (a t))) * (H t * a t) = Γtilde (a t) := by
    rw [hH_eq]
    field_simp [ha_pos.ne', hH_ne]
  calc
    ρ₀ * ((-3 : ℝ) * a t ^ (-3 - 1 : ℝ) * (H t * a t)) * Real.exp (F (a t)) +
        ρ₀ * a t ^ (-3 : ℝ) *
          (Real.exp (F (a t)) * ((Γtilde (a t) / (a t * Htilde (a t))) * (H t * a t)))
        = ρ₀ * (-3 * H t * (a t ^ (-3 - 1 : ℝ) * a t)) * Real.exp (F (a t)) +
            ρ₀ * a t ^ (-3 : ℝ) * Real.exp (F (a t)) * Γtilde (a t) := by
          rw [h_chain]; ring
    _ = -3 * H t * (1 - Γtilde (a t) / (3 * H t)) *
          (ρ₀ * a t ^ (-3 : ℝ) * Real.exp (F (a t))) := by
        rw [h_rpow]
        have h3H : 3 * H t ≠ 0 := mul_ne_zero (by norm_num) hH_ne
        field_simp [h3H]
        ring

/-- Differential ansatz solution (`\ref{solution-2}`): for `Γ = γ'(H) * dH/dt`,
`ρ_sol(t) = ρ₀ * a(t)⁻³ * exp(γ(H(t)) - γ(H₀))` solves the dark-matter conservation ODE
`dρ/dt + 3 * H * (1 - Γ/(3 * H)) * ρ = 0`. -/
theorem dm_density_gamma_sol
    {a H γ γ' : ℝ → ℝ} {ρ₀ H₀ Hdot t : ℝ}
    (ha_pos : 0 < a t) (hH_ne : H t ≠ 0)
    (ha' : HasDerivAt a (H t * a t) t) (hH' : HasDerivAt H Hdot t)
    (hγ' : HasDerivAt γ (γ' (H t)) (H t)) :
    let ρ_sol : ℝ → ℝ := fun τ ↦ ρ₀ * a τ ^ (-3 : ℝ) * Real.exp (γ (H τ) - γ H₀)
    let Γ := γ' (H t) * Hdot
    HasDerivAt ρ_sol (-3 * H t * (1 - Γ / (3 * H t)) * ρ_sol t) t := by
  intro ρ_sol Γ
  have hcomp : HasDerivAt (fun τ ↦ γ (H τ) - γ H₀) (γ' (H t) * Hdot) t :=
    (hγ'.comp t hH').sub_const (γ H₀)
  have hExp_deriv : HasDerivAt (fun τ ↦ Real.exp (γ (H τ) - γ H₀))
      (Real.exp (γ (H t) - γ H₀) * Γ) t := hcomp.exp
  have hPow_deriv : HasDerivAt (fun τ ↦ ρ₀ * a τ ^ (-3 : ℝ))
      (ρ₀ * ((-3 : ℝ) * a t ^ (-3 - 1 : ℝ) * (H t * a t))) t :=
    ((ha'.rpow_const (Or.inl ha_pos.ne')).const_mul ρ₀).congr_deriv (by ring)
  refine (hPow_deriv.fun_mul hExp_deriv).congr_deriv ?_
  have h_rpow : a t ^ (-3 - 1 : ℝ) * a t = a t ^ (-3 : ℝ) := by
    conv_rhs => rw [show (-3 : ℝ) = (-3 - 1 : ℝ) + 1 by norm_num]
    rw [Real.rpow_add ha_pos, Real.rpow_one]
  have h3H : 3 * H t ≠ 0 := mul_ne_zero (by norm_num) hH_ne
  calc
    ρ₀ * ((-3 : ℝ) * a t ^ (-3 - 1 : ℝ) * (H t * a t)) * Real.exp (γ (H t) - γ H₀) +
        ρ₀ * a t ^ (-3 : ℝ) * (Real.exp (γ (H t) - γ H₀) * Γ)
        = ρ₀ * (-3 * H t * (a t ^ (-3 - 1 : ℝ) * a t)) * Real.exp (γ (H t) - γ H₀) +
            ρ₀ * a t ^ (-3 : ℝ) * Real.exp (γ (H t) - γ H₀) * Γ := by ring
    _ = -3 * H t * (1 - Γ / (3 * H t)) * ρ_sol t := by
        rw [h_rpow]
        dsimp [ρ_sol]
        field_simp [h3H]
        ring

/-- Derivative of choice 1 (`\ref{choice-1}`): `γ(H) = (1 - 1 / ξ) * log (3 * H² / H₀²)` gives
`γ'(H) * Hdot = 2 * (1 - 1 / ξ) * (Hdot / H)` for `H ≠ 0`, `H₀ ≠ 0`. -/
theorem gamma_choice1_deriv {ξ H₀ H Hdot : ℝ} (hH : H ≠ 0) (hH₀ : H₀ ≠ 0) :
    HasDerivAt (fun h ↦ (1 - 1 / ξ) * Real.log (3 * h ^ 2 / H₀ ^ 2))
      (2 * (1 - 1 / ξ) / H) H ∧
    (2 * (1 - 1 / ξ) / H) * Hdot = 2 * (1 - 1 / ξ) * (Hdot / H) := by
  have hinner : HasDerivAt (fun h ↦ 3 * h ^ 2 / H₀ ^ 2) (6 * H / H₀ ^ 2) H := by
    have h1 := ((hasDerivAt_id' H).fun_pow 2).const_mul (3 : ℝ)
    exact (h1.div_const (H₀ ^ 2)).congr_deriv (by ring)
  have hpos : 3 * H ^ 2 / H₀ ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hH)) (pow_ne_zero 2 hH₀)
  have hlog := (hinner.log hpos).const_mul (1 - 1 / ξ)
  refine ⟨hlog.congr_deriv ?_, by ring⟩
  field_simp [hH, hH₀]
  ring

/-- Derivative of choice 2 (`\ref{choice-2}`):
`γ(H) = log (H² / H₀²) - (9 / 4) * log (H² / H₀² - 1)` for `H > H₀ > 0` gives
`γ'(H) * Hdot = -((4 * H₀² + 5 * H²) / (2 * H * (H² - H₀²))) * Hdot`. -/
theorem gamma_choice2_deriv {H₀ H Hdot : ℝ} (hH₀ : 0 < H₀) (hH : H₀ < H) :
    HasDerivAt (fun h ↦ Real.log (h ^ 2 / H₀ ^ 2) - (9 / 4 : ℝ) * Real.log (h ^ 2 / H₀ ^ 2 - 1))
      (-((4 * H₀ ^ 2 + 5 * H ^ 2) / (2 * H * (H ^ 2 - H₀ ^ 2)))) H ∧
    (-((4 * H₀ ^ 2 + 5 * H ^ 2) / (2 * H * (H ^ 2 - H₀ ^ 2)))) * Hdot =
      -(4 * H₀ ^ 2 + 5 * H ^ 2) / (2 * H * (H ^ 2 - H₀ ^ 2)) * Hdot := by
  have hH_pos : 0 < H := hH₀.trans hH
  have hdiff_pos : 0 < H ^ 2 - H₀ ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hH)
  have h1 : HasDerivAt (fun h ↦ h ^ 2 / H₀ ^ 2) (2 * H / H₀ ^ 2) H :=
    (((hasDerivAt_id' H).fun_pow 2).div_const (H₀ ^ 2)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun h ↦ h ^ 2 / H₀ ^ 2 - 1) (2 * H / H₀ ^ 2) H := h1.sub_const 1
  have hne1 : H ^ 2 / H₀ ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hH_pos.ne') (pow_ne_zero 2 hH₀.ne')
  have hne2 : H ^ 2 / H₀ ^ 2 - 1 ≠ 0 := by
    rw [show H ^ 2 / H₀ ^ 2 - 1 = (H ^ 2 - H₀ ^ 2) / H₀ ^ 2 by field_simp [hH₀.ne']]
    exact div_ne_zero hdiff_pos.ne' (pow_ne_zero 2 hH₀.ne')
  have hd := (h1.log hne1).sub ((h2.log hne2).const_mul (9 / 4 : ℝ))
  refine ⟨hd.congr_deriv ?_, by ring⟩
  field_simp [hH_pos.ne', hH₀.ne', hdiff_pos.ne']
  ring

/-! ### 4. General Autonomous System Reduction in `(x, z)` -/

/-- Deceleration parameter formula (`\ref{two-f-dec}`) in flat two-fluid FLRW cosmology:
`q = (1 + 3 * w * (1 - x) - Γ * x * z / ((1 - z) * H₀)) / 2`. -/
theorem decelerationParam_two_fluid
    {ad add κ ρ_dm ρ_f w Γ H₀ a : ℝ}
    (hH : ad / a ≠ 0) (hH₀ : H₀ ≠ 0) (hsum : H₀ + ad / a ≠ 0)
    (hfried1 : (ad / a) ^ 2 = κ ^ 2 / 3 * (ρ_dm + ρ_f))
    (hfried2 : 2 * ((add * a - ad * ad) / a ^ 2) + 3 * (ad / a) ^ 2 =
      -κ ^ 2 * (creationPressure Γ (ad / a) ρ_dm + w * ρ_f)) :
    let H := ad / a
    let Hdot := (add * a - ad * ad) / a ^ 2
    let x := dimlessX κ ρ_dm H
    let z := dimlessZ H₀ H
    decelerationParam H Hdot = (1 + 3 * w * (1 - x) - Γ * x * z / ((1 - z) * H₀)) / 2 := by
  intro H Hdot x z
  have hHz := (hubble_eq_of_dimlessZ hH hsum hH₀).2
  have hz_ne_zero : z ≠ 0 := div_ne_zero hH₀ hsum
  have hz_ne_one : 1 - z ≠ 0 := sub_ne_zero.mpr (hubble_eq_of_dimlessZ hH hsum hH₀).1.symm
  have hx_add : x + omegaF κ ρ_f H = 1 := dimlessX_add_omegaF_eq_one hH (by linarith)
  have hΩf : omegaF κ ρ_f H = 1 - x := by linarith
  have hHdot_div : Hdot / H ^ 2 = -(3 / 2) * (1 + w * (1 - x) - Γ * x / (3 * H)) := by
    rw [creationPressure_def] at hfried2
    have h3H2 : 3 * H ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hH)
    have hρdm : κ ^ 2 * ρ_dm = 3 * H ^ 2 * x := by
      dsimp [x]; rw [dimlessX_def]; exact (mul_div_cancel₀ _ h3H2).symm
    have hρf : κ ^ 2 * ρ_f = 3 * H ^ 2 * (1 - x) := by
      rw [← hΩf, omegaF_def]; exact (mul_div_cancel₀ _ h3H2).symm
    have h3H : 3 * H ≠ 0 := mul_ne_zero (by norm_num) hH
    have hfr2 : 2 * Hdot + 3 * H ^ 2 =
        Γ / (3 * H) * (κ ^ 2 * ρ_dm) - w * (κ ^ 2 * ρ_f) := by
      change 2 * Hdot + 3 * H ^ 2 = -κ ^ 2 * (-(Γ / (3 * H)) * ρ_dm + w * ρ_f) at hfried2
      linarith
    rw [hρdm, hρf] at hfr2
    have hH_ne : H ≠ 0 := hH
    have hfr3 : 2 * Hdot + 3 * H ^ 2 = Γ * H * x - 3 * H ^ 2 * w * (1 - x) := by
      calc
        2 * Hdot + 3 * H ^ 2 = Γ / (3 * H) * (3 * H ^ 2 * x) - w * (3 * H ^ 2 * (1 - x)) := hfr2
        _ = Γ * H * x - 3 * H ^ 2 * w * (1 - x) := by field_simp [hH_ne]
    have hmul : (2 * H ^ 2) * (Hdot / H ^ 2) =
        (2 * H ^ 2) * (-(3 / 2) * (1 + w * (1 - x) - Γ * x / (3 * H))) := by
      have hL : (2 * H ^ 2) * (Hdot / H ^ 2) = 2 * Hdot := by field_simp [hH_ne]
      have hR : (2 * H ^ 2) * (-(3 / 2) * (1 + w * (1 - x) - Γ * x / (3 * H))) =
          -(3 * H ^ 2) - 3 * H ^ 2 * w * (1 - x) + Γ * H * x := by
        field_simp [hH_ne, h3H]
        ring
      rw [hL, hR]
      linarith
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hH)) hmul
  rw [decelerationParam_def, hHdot_div]
  change H = H₀ * (1 - z) / z at hHz
  have hratio : Γ * x / (3 * H) = Γ * x * z / (3 * ((1 - z) * H₀)) := by
    rw [hHz]; field_simp [hH, hH₀, hz_ne_zero, hz_ne_one]
  rw [hratio]
  field_simp [hz_ne_one, hH₀]
  ring

/-- General autonomous ODE reduction for flat two-fluid matter creation cosmology:
with `x = κ² * ρ_dm / (3 * H²)` and `z = H₀ / (H₀ + H)`, the derivatives with respect to
`N = ln a` (`d/dt = H * d/dN`) satisfy
`x' = x * (1 - x) * (3 * w + Γ / H)` and
`z' = (3 / 2) * z * (1 - z) * (1 + w * (1 - x) - Γ * x / (3 * H))`. -/
theorem autonomous_ode_reduction
    {a ad add ρ_dm ρ_f Γ : ℝ → ℝ} {κ w H₀ t ρdmd : ℝ}
    (ha : a t ≠ 0) (hH : ad t / a t ≠ 0) (hH₀ : H₀ ≠ 0) (hsum : H₀ + ad t / a t ≠ 0)
    (ha' : HasDerivAt a (ad t) t) (had' : HasDerivAt ad (add t) t)
    (hdm' : HasDerivAt ρ_dm ρdmd t)
    (hcons_dm : ρdmd + 3 * (ad t / a t) * (1 - Γ t / (3 * (ad t / a t))) * ρ_dm t = 0)
    (hfried1 : (ad t / a t) ^ 2 = κ ^ 2 / 3 * (ρ_dm t + ρ_f t))
    (hfried2 : 2 * ((add t * a t - ad t * ad t) / a t ^ 2) + 3 * (ad t / a t) ^ 2 =
      -κ ^ 2 * (creationPressure (Γ t) (ad t / a t) (ρ_dm t) + w * ρ_f t)) :
    let H : ℝ → ℝ := fun u ↦ ad u / a u
    let x : ℝ → ℝ := fun u ↦ dimlessX κ (ρ_dm u) (H u)
    let z : ℝ → ℝ := fun u ↦ dimlessZ H₀ (H u)
    HasDerivAt x (H t * (x t * (1 - x t) * (3 * w + Γ t / H t))) t ∧
    HasDerivAt z
      (H t * ((3 / 2) * z t * (1 - z t) * (1 + w * (1 - x t) - Γ t * x t / (3 * H t)))) t := by
  intro H x z
  let Hdot := (add t * a t - ad t * ad t) / a t ^ 2
  have hH' : HasDerivAt H Hdot t := had'.fun_div ha' ha
  have hx_eq : x = fun u ↦ κ ^ 2 * ρ_dm u / (3 * H u ^ 2) := funext fun u ↦ dimlessX_def _ _ _
  have hz_eq : z = fun u ↦ H₀ / (H₀ + H u) := funext fun u ↦ dimlessZ_def _ _
  have hHt_ne : H t ≠ 0 := hH
  have hsum_H : H₀ + H t ≠ 0 := hsum
  have h3H : 3 * H t ≠ 0 := mul_ne_zero (by norm_num) hH
  have h3H2 : 3 * H t ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hH)
  have hHdot_div : Hdot / H t ^ 2 = -(3 / 2) * (1 + w * (1 - x t) - Γ t * x t / (3 * H t)) := by
    have hq := decelerationParam_two_fluid hH hH₀ hsum hfried1 hfried2
    dsimp only at hq
    rw [decelerationParam_def] at hq
    have hHz := (hubble_eq_of_dimlessZ hH hsum hH₀).2
    have hz_ne_zero : z t ≠ 0 := div_ne_zero hH₀ hsum
    have hz_ne_one : 1 - z t ≠ 0 := sub_ne_zero.mpr (hubble_eq_of_dimlessZ hH hsum hH₀).1.symm
    change H t = H₀ * (1 - z t) / z t at hHz
    have hratio : Γ t * x t * z t / ((1 - z t) * H₀) = Γ t * x t / H t := by
      rw [hHz]; field_simp [hH, hH₀, hz_ne_zero, hz_ne_one]
    change -1 - Hdot / H t ^ 2 =
      (1 + 3 * w * (1 - x t) - Γ t * x t * z t / ((1 - z t) * H₀)) / 2 at hq
    rw [hratio] at hq
    have hmul : (3 * H t) * (Hdot / H t ^ 2) =
        (3 * H t) * (-(3 / 2) * (1 + w * (1 - x t) - Γ t * x t / (3 * H t))) := by
      have hhd : Hdot / H t ^ 2 =
          -(3 / 2) - 3 * w * (1 - x t) / 2 + Γ t * x t / (2 * H t) := by
        linarith [show Γ t * x t / H t = 2 * (Γ t * x t / (2 * H t)) by ring]
      have hL : (3 * H t) * (Hdot / H t ^ 2) = -(3 / 2) * (3 * H t) -
          (3 * H t) * (3 * w * (1 - x t) / 2 - Γ t * x t / (2 * H t)) := by
        rw [hhd]
        ring
      have hR : (3 * H t) * (-(3 / 2) * (1 + w * (1 - x t) - Γ t * x t / (3 * H t))) =
          -(3 / 2) * (3 * H t) - (3 * H t) * (3 * w * (1 - x t) / 2 - Γ t * x t / (2 * H t)) := by
        field_simp [hHt_ne, h3H]
        ring
      rw [hL, hR]
    exact mul_left_cancel₀ h3H hmul
  have hHdot : Hdot = -(3 / 2) * H t ^ 2 * (1 + w * (1 - x t) - Γ t * x t / (3 * H t)) := by
    have hH2 : H t ^ 2 ≠ 0 := pow_ne_zero 2 hH
    have hm := congrArg (H t ^ 2 * ·) hHdot_div
    have h1 : H t ^ 2 * (Hdot / H t ^ 2) = Hdot := mul_div_cancel₀ _ hH2
    rw [h1] at hm
    linarith
  have hx_val : x t = κ ^ 2 * ρ_dm t / (3 * H t ^ 2) := dimlessX_def _ _ _
  refine ⟨?_, ?_⟩
  · rw [hx_eq]
    have hnum : HasDerivAt (fun u ↦ κ ^ 2 * ρ_dm u) (κ ^ 2 * ρdmd) t := hdm'.const_mul (κ ^ 2)
    have hden : HasDerivAt (fun u ↦ 3 * H u ^ 2) (6 * H t * Hdot) t :=
      ((hH'.fun_pow 2).const_mul 3).congr_deriv (by ring)
    have hdiv := hnum.fun_div hden h3H2
    refine hdiv.congr_deriv ?_
    have hρdmd : ρdmd = (Γ t - 3 * H t) * ρ_dm t := by
      change ρdmd + 3 * H t * (1 - Γ t / (3 * H t)) * ρ_dm t = 0 at hcons_dm
      have hsimp : 3 * H t * (1 - Γ t / (3 * H t)) * ρ_dm t = (3 * H t - Γ t) * ρ_dm t := by
        field_simp [h3H, hHt_ne]
      linarith
    have hκρ : κ ^ 2 * ρ_dm t = 3 * H t ^ 2 * x t := by
      rw [hx_val]; exact (mul_div_cancel₀ _ h3H2).symm
    have hdm_sub : κ ^ 2 * ρdmd = (Γ t - 3 * H t) * (3 * H t ^ 2 * x t) := by
      rw [hρdmd, ← hκρ]
      ring
    rw [hdm_sub, hκρ, hHdot]
    dsimp only [x]
    rw [dimlessX_def]
    field_simp [hHt_ne, h3H, h3H2]
    ring
  · rw [hz_eq]
    have hdiv := (hasDerivAt_const t H₀).fun_div (hH'.const_add H₀) hsum
    refine hdiv.congr_deriv ?_
    rw [hHdot]
    dsimp only [x, z]
    field_simp [hsum_H, hHt_ne, h3H2]
    ring

end Papers.arxiv_2502_03256
