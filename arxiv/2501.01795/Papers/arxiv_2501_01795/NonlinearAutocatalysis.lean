module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. O. Mchedlov-Petrosyan, L. N. Davydov,
   "Kinetic Model of the Emergence of Autocatalysis", arXiv:2501.01795 (v1),
   https://arxiv.org/abs/2501.01795. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01795.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Nonlinear Autocatalysis Model and Linear-vs-Quadratic Exact Comparisons

Formalization of Sections 5 and 6 (nonlinear comparison) of P. O. Mchedlov-Petrosyan and
L. N. Davydov (`arXiv:2501.01795v1`), developed under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_01795.nonlinearGamma`: Kinetic-weighted mean productivity.
* `Papers.arxiv_2501_01795.satisfiesNonlinearAutocatalysisPDE`,
  `Papers.arxiv_2501_01795.isNonlinearAutocatalysisSol`: Full nonlinear autocatalysis model.
* `Papers.arxiv_2501_01795.hasDerivAt_integral_mass_conservation`: Mass conservation law.
* `Papers.arxiv_2501_01795.linearReducedSol`, `Papers.arxiv_2501_01795.linearRectSol`:
  Linear reduced solutions for general, Gaussian, and rectangular initial distributions.
* `Papers.arxiv_2501_01795.nonlinearReducedSol`: Nonlinear reduced solution for `n ≥ 1`.
* `Papers.arxiv_2501_01795.cauchyTravelSol`: Quadratic Cauchy-Lorentz traveling wave.
* `Papers.arxiv_2501_01795.quadRectSol`: Quadratic rectangular solution and edge asymptotics.

## Source correspondence

* Equations `(5.1)`-`(5.36)` and Section 6 comparison in `main.tex`
  (`arXiv:2501.01795v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_01795

open Real MeasureTheory Filter Set
open scoped Topology

section PrivateHelpers

private theorem rect_exp_sub_ne_zero {a₁ a₂ k t : ℝ} (ha : a₁ < a₂) (hk : k ≠ 0) (ht : t ≠ 0) :
    Real.exp (a₂ * k * t) - Real.exp (a₁ * k * t) ≠ 0 :=
  fun h0 ↦ ha.ne' (mul_right_cancel₀ (mul_ne_zero hk ht)
    (by simpa only [mul_assoc] using Real.exp_injective (sub_eq_zero.mp h0)))
private theorem one_sub_exp_neg_mul_pos {k t : ℝ} (hk : 0 < k) (ht : 0 < t) :
    0 < 1 - Real.exp (-k * t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
private theorem one_sub_exp_neg_width_ne_zero {a₁ a₂ k t : ℝ} (ha : a₁ < a₂) (hk : k ≠ 0)
    (ht : t ≠ 0) : 1 - Real.exp (-(a₂ - a₁) * k * t) ≠ 0 :=
  fun h0 ↦ mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (sub_pos.mpr ha).ne') hk) ht
    (Real.exp_injective (by linarith [Real.exp_zero] : Real.exp _ = Real.exp 0))
private theorem hd_lin (c x : ℝ) : HasDerivAt (fun t : ℝ ↦ c * t) c x :=
  ((hasDerivAt_id' x).const_mul c).congr_deriv (mul_one c)
private theorem hd_exp_lin (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) (c * Real.exp (c * x)) x :=
  (hd_lin c x).exp.congr_deriv (mul_comm _ _)
private theorem hd_sub_lin (a b x : ℝ) : HasDerivAt (fun t : ℝ ↦ a - b * t) (-b) x :=
  (hd_lin b x).const_sub a
private theorem hd_quad_drift (x ν t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (x - ν * s) * s + (ν / 2) * s ^ 2) (x - ν * t) t :=
  (((hd_sub_lin x ν t).mul (hasDerivAt_id' t)).add
    ((hasDerivAt_pow 2 t).const_mul (ν / 2))).congr_deriv (by norm_num; ring)
private theorem eventually_mem_moving_Ico_t {a₁ a₂ ν x t : ℝ} (hx_lo : a₁ + ν * t < x)
    (hx_hi : x < a₂ + ν * t) : ∀ᶠ s in 𝓝 t, x ∈ Set.Ico (a₁ + ν * s) (a₂ + ν * s) := by
  filter_upwards [(by fun_prop : ContinuousAt (fun s ↦ a₁ + ν * s) t).eventually_lt
    continuousAt_const hx_lo, continuousAt_const.eventually_lt
    (by fun_prop : ContinuousAt (fun s ↦ a₂ + ν * s) t) hx_hi] with s h1 h2; exact ⟨h1.le, h2⟩
private theorem eventually_mem_moving_Ico_x {a₁ a₂ ν x t : ℝ} (hx_lo : a₁ + ν * t < x)
    (hx_hi : x < a₂ + ν * t) : ∀ᶠ y in 𝓝 x, y ∈ Set.Ico (a₁ + ν * t) (a₂ + ν * t) := by
  filter_upwards [isOpen_Ioi.mem_nhds hx_lo, isOpen_Iio.mem_nhds hx_hi] with y h1 h2
  exact ⟨h1.le, h2⟩
private theorem heaviside_sub_heaviside_shift {a₁ a₂ s : ℝ} (ha : a₁ < a₂) (x : ℝ) :
    heaviside (a₂ - (x - s)) - heaviside (a₁ - (x - s)) =
      Set.indicator (Set.Ico (a₁ + s) (a₂ + s)) (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : x ∈ Set.Ico (a₁ + s) (a₂ + s)
  · rw [Set.indicator_of_mem hx, heaviside_of_pos (by linarith [hx.2]),
      heaviside_of_nonpos (by linarith [hx.1]), sub_zero]
  · rw [Set.indicator_of_notMem hx]
    rcases lt_or_ge x (a₁ + s) with h | h
    · rw [heaviside_of_pos (by linarith [ha, h]), heaviside_of_pos (by linarith), sub_self]
    · rw [heaviside_of_nonpos (by linarith [(not_and.mp hx) h]),
        heaviside_of_nonpos (by linarith), sub_self]
private theorem integral_eq_intervalIntegral_shift {a₁ a₂ : ℝ} (s : ℝ) (ha : a₁ ≤ a₂)
    (f g : ℝ → ℝ) (h_out : ∀ x ∉ Set.Ico (a₁ + s) (a₂ + s), f x = 0)
    (h_in : ∀ x ∈ Set.Ico (a₁ + s) (a₂ + s), f x = g (x - s)) :
    ∫ x : ℝ, f x = ∫ z in a₁..a₂, g z := by
  have h_eq : f = fun x ↦ Set.indicator (Set.Ico a₁ a₂) g (x - s) := by
    ext x; by_cases hx : x ∈ Set.Ico (a₁ + s) (a₂ + s)
    · rw [h_in x hx,
        Set.indicator_of_mem (Set.mem_Ico.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
    · rw [h_out x hx,
        Set.indicator_of_notMem fun hm ↦ hx ⟨by linarith [hm.1], by linarith [hm.2]⟩]
  rw [h_eq, integral_sub_right_eq_self (Set.indicator (Set.Ico a₁ a₂) g) s,
    integral_indicator measurableSet_Ico, setIntegral_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le ha]
private theorem tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) :=
  (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_id.const_mul_atTop hc))).congr fun t ↦ by simp [neg_mul]
private theorem tendsto_exp_neg_width {a₁ a₂ k : ℝ} (ha : a₁ < a₂) (hk : 0 < k) :
    Tendsto (fun t : ℝ ↦ Real.exp (-(a₂ - a₁) * k * t)) atTop (𝓝 0) :=
  (tendsto_exp_neg_mul_atTop (mul_pos (sub_pos.mpr ha) hk)).congr fun t ↦ by ring_nf
private theorem tendsto_one_sub_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ 1 - Real.exp (-c * t)) atTop (𝓝 1) := by
  simpa using tendsto_const_nhds.sub (tendsto_exp_neg_mul_atTop hc)
private theorem tendsto_one_sub_exp_neg_width_inv {a₁ a₂ k : ℝ} (ha : a₁ < a₂) (hk : 0 < k) :
    Tendsto (fun t : ℝ ↦ (1 - Real.exp (-(a₂ - a₁) * k * t))⁻¹) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds.sub (tendsto_exp_neg_width ha hk)).inv₀
    (by norm_num : (1 - 0 : ℝ) ≠ 0)
private theorem tendsto_mul_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ t * Real.exp (-c * t)) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hc)
  simpa using (h1.const_mul c⁻¹).congr fun t ↦ by
    simp only [Function.comp_def, id_eq, pow_one, Real.exp_neg]; field_simp [hc.ne']
private theorem ii_inv_sub {a₁ a₂ w g : ℝ} (hpos : ∀ z ∈ Set.uIcc a₁ a₂, w - g * z ≠ 0) :
    IntervalIntegrable (fun z : ℝ ↦ (w - g * z)⁻¹) volume a₁ a₂ :=
  ContinuousOn.intervalIntegrable fun z hz ↦ ((continuousAt_const.sub
    (continuousAt_const.mul continuousAt_id)).inv₀ (hpos z hz)).continuousWithinAt
private theorem ii_inv_sub_sq {a₁ a₂ C : ℝ} (hpos : ∀ z ∈ Set.uIcc a₁ a₂, C - z ≠ 0) :
    IntervalIntegrable (fun z : ℝ ↦ (C - z)⁻¹ ^ 2) volume a₁ a₂ :=
  ContinuousOn.intervalIntegrable fun z hz ↦
    (((continuousAt_const.sub continuousAt_id).inv₀ (hpos z hz)).pow 2).continuousWithinAt
private theorem rect_exp_neg_ratio (a₁ a₂ k t : ℝ) :
    Real.exp (-(a₂ - a₁) * k * t) = Real.exp (a₁ * k * t) / Real.exp (a₂ * k * t) := by
  rw [← Real.exp_sub]; congr 1; ring
private theorem rect_exp_mul_neg (c t : ℝ) : Real.exp (c * t) * Real.exp (-c * t) = 1 := by
  rw [← Real.exp_add]; simp
private theorem neg_drift_mid_exists {M : ℝ} (hM : 0 < M) :
    ∃ ν : ℝ, ν < 0 ∧ -M < ν ∧ 0 < ν + M := ⟨-(M / 2), by linarith, by linarith, by linarith⟩
private noncomputable def cauchyProfile (α u : ℝ) : ℝ := α / (π * (α ^ 2 * u ^ 2 + 1))
private noncomputable def quadRectCenter (k a₁ a₂ t : ℝ) : ℝ :=
  (a₂ - a₁ * Real.exp (-k * t)) / (1 - Real.exp (-k * t))

end PrivateHelpers

section ModelAndConservation

/-- Kinetic-weighted mean productivity `γ(t)` for exponent `n`. -/
@[nolint defsWithUnderscore]
noncomputable def nonlinearGamma (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∫ z : ℝ, z * f z ^ (n + 1)) / (∫ z : ℝ, f z ^ (n + 1))
/-- Unfolding lemma for `nonlinearGamma`. -/
theorem nonlinearGamma_def (n : ℕ) (f : ℝ → ℝ) :
    nonlinearGamma n f = (∫ z : ℝ, z * f z ^ (n + 1)) / (∫ z : ℝ, f z ^ (n + 1)) := by rfl
/-- Specialization of `nonlinearGamma` at `n = 0`. -/
theorem nonlinearGamma_zero (f : ℝ → ℝ) :
    nonlinearGamma 0 f = (∫ z : ℝ, z * f z) / (∫ z : ℝ, f z) := by
  simp only [nonlinearGamma_def, zero_add, pow_one]
/-- Solution predicate for the coupled nonlinear autocatalysis PDE on a time set `T`. -/
@[nolint defsWithUnderscore]
def satisfiesNonlinearAutocatalysisPDE (n : ℕ) (k ν ζ : ℝ) (f : ℝ → ℝ → ℝ) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, Integrable (fun z : ℝ ↦ f z t ^ (n + 1)) ∧
    Integrable (fun z : ℝ ↦ z * f z t ^ (n + 1)) ∧
    (∫ z : ℝ, f z t ^ (n + 1) ≠ 0) ∧
    ∀ x : ℝ, DifferentiableAt ℝ (fun s ↦ f x s) t ∧ DifferentiableAt ℝ (fun y ↦ f y t) x ∧
      (ζ ≠ 0 → DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ f z t) y) x) ∧
      deriv (fun s ↦ f x s) t = k * (x - nonlinearGamma n (fun z ↦ f z t)) * f x t ^ (n + 1) -
        ν * deriv (fun y ↦ f y t) x + ζ * deriv (fun y ↦ deriv (fun z ↦ f z t) y) x
/-- Unfolding lemma for `satisfiesNonlinearAutocatalysisPDE`. -/
theorem satisfiesNonlinearAutocatalysisPDE_def (n : ℕ) (k ν ζ : ℝ) (f : ℝ → ℝ → ℝ) (T : Set ℝ) :
    satisfiesNonlinearAutocatalysisPDE n k ν ζ f T ↔
      ∀ t ∈ T, Integrable (fun z : ℝ ↦ f z t ^ (n + 1)) ∧
        Integrable (fun z : ℝ ↦ z * f z t ^ (n + 1)) ∧
        (∫ z : ℝ, f z t ^ (n + 1) ≠ 0) ∧
        ∀ x : ℝ, DifferentiableAt ℝ (fun s ↦ f x s) t ∧ DifferentiableAt ℝ (fun y ↦ f y t) x ∧
          (ζ ≠ 0 → DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ f z t) y) x) ∧
          deriv (fun s ↦ f x s) t =
            k * (x - nonlinearGamma n (fun z ↦ f z t)) * f x t ^ (n + 1) -
              ν * deriv (fun y ↦ f y t) x +
              ζ * deriv (fun y ↦ deriv (fun z ↦ f z t) y) x := Iff.rfl
/-- Full normalized solution predicate for the nonlinear autocatalysis system on `T`. -/
@[nolint defsWithUnderscore]
def isNonlinearAutocatalysisSol (n : ℕ) (k ν ζ : ℝ) (f : ℝ → ℝ → ℝ) (T : Set ℝ) : Prop :=
  satisfiesNonlinearAutocatalysisPDE n k ν ζ f T ∧ ∀ t ∈ T, ∫ z : ℝ, f z t = 1
/-- Unfolding lemma for `isNonlinearAutocatalysisSol`. -/
theorem isNonlinearAutocatalysisSol_def (n : ℕ) (k ν ζ : ℝ) (f : ℝ → ℝ → ℝ) (T : Set ℝ) :
    isNonlinearAutocatalysisSol n k ν ζ f T ↔
      satisfiesNonlinearAutocatalysisPDE n k ν ζ f T ∧ ∀ t ∈ T, ∫ z : ℝ, f z t = 1 := Iff.rfl
/-- Vanishing of the integral of a derivative when boundary limits at `±∞` vanish. -/
theorem integral_deriv_eq_zero_of_tendsto {g : ℝ → ℝ} (hg_diff : ∀ x : ℝ, DifferentiableAt ℝ g x)
    (hg_int : Integrable (deriv g)) (h_bot : Tendsto g atBot (𝓝 0))
    (h_top : Tendsto g atTop (𝓝 0)) : ∫ x : ℝ, deriv g x = 0 := by
  simpa using integral_of_hasDerivAt_of_tendsto (fun x ↦ (hg_diff x).hasDerivAt)
    hg_int h_bot h_top
/-- Vanishing of the integrated autocatalytic reaction term under `nonlinearGamma`. -/
theorem integral_reaction_term_eq_zero {n : ℕ} {g : ℝ → ℝ}
    (hg_mul : Integrable (fun z : ℝ ↦ z * g z ^ (n + 1)))
    (hg_pow : Integrable (fun z : ℝ ↦ g z ^ (n + 1))) (h_den : ∫ z : ℝ, g z ^ (n + 1) ≠ 0) :
    ∫ z : ℝ, (z - nonlinearGamma n g) * g z ^ (n + 1) = 0 := by
  simp_rw [sub_mul]; rw [integral_sub hg_mul (hg_pow.const_mul _), integral_const_mul,
    nonlinearGamma_def, div_mul_cancel₀ _ h_den, sub_self]
/-- Pointwise PDE with vanishing boundary fluxes yields `∫ ∂_t f = 0`. -/
theorem integral_timeDeriv_eq_zero_of_pde {n : ℕ} {k ν ζ : ℝ} {f : ℝ → ℝ → ℝ} {T : Set ℝ} {t : ℝ}
    (h_pde : satisfiesNonlinearAutocatalysisPDE n k ν ζ f T) (ht : t ∈ T)
    (h_fx_int : Integrable (fun x : ℝ ↦ deriv (fun y ↦ f y t) x))
    (h_fx_zero : ∫ x : ℝ, deriv (fun y ↦ f y t) x = 0)
    (h_fxx_int : ζ ≠ 0 → Integrable (fun x ↦ deriv (fun y ↦ deriv (fun z ↦ f z t) y) x))
    (h_fxx_zero : ζ ≠ 0 → ∫ x : ℝ, deriv (fun y ↦ deriv (fun z ↦ f z t) y) x = 0) :
    ∫ x : ℝ, deriv (fun s ↦ f x s) t = 0 := by
  have h_pow : Integrable (fun x : ℝ ↦ f x t ^ (n + 1)) := (h_pde t ht).1
  have h_mul_pow : Integrable (fun x : ℝ ↦ x * f x t ^ (n + 1)) := (h_pde t ht).2.1
  have h_den : ∫ z, f z t ^ (n + 1) ≠ 0 := (h_pde t ht).2.2.1
  let γ := nonlinearGamma n (fun z ↦ f z t)
  have h_reac : Integrable (fun x : ℝ ↦ k * ((x - γ) * f x t ^ (n + 1))) := by
    simpa [sub_mul] using (h_mul_pow.sub (h_pow.const_mul γ)).const_mul k
  have h_sub : Integrable (fun x : ℝ ↦ k * ((x - γ) * f x t ^ (n + 1)) -
      ν * deriv (fun y ↦ f y t) x) := h_reac.sub (h_fx_int.const_mul ν)
  have h_diff : Integrable (fun x ↦ ζ * deriv (fun y ↦ deriv (fun z ↦ f z t) y) x) :=
    if hζ : ζ = 0 then by simp [hζ] else (h_fxx_int hζ).const_mul ζ
  rw [show (fun x ↦ deriv (fun s ↦ f x s) t) = fun x ↦ (k * ((x - γ) * f x t ^ (n + 1)) -
      ν * deriv (fun y ↦ f y t) x) + ζ * deriv (fun y ↦ deriv (fun z ↦ f z t) y) x from
      funext fun x ↦ by rw [((h_pde t ht).2.2.2 x).2.2.2]; dsimp [γ]; ring,
    integral_add h_sub h_diff, integral_sub h_reac (h_fx_int.const_mul ν), integral_const_mul,
    integral_const_mul, integral_reaction_term_eq_zero h_mul_pow h_pow h_den, h_fx_zero,
    integral_const_mul]
  by_cases hζ : ζ = 0 <;> simp [hζ, h_fxx_zero]
/-- Mass conservation `d/dt ∫ f(x, t) dx = 0` for any solution of the nonlinear autocatalysis PDE
with dominated time derivative and vanishing boundary fluxes. -/
theorem hasDerivAt_integral_mass_conservation {n : ℕ} {k ν ζ : ℝ} {f : ℝ → ℝ → ℝ} {T : Set ℝ}
    {t : ℝ} {B : ℝ → ℝ} (ht_nhds : T ∈ 𝓝 t)
    (h_pde : satisfiesNonlinearAutocatalysisPDE n k ν ζ f T)
    (h_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x : ℝ ↦ f x s) volume)
    (h_int : Integrable (fun x : ℝ ↦ f x t))
    (h_dt_meas : AEStronglyMeasurable (fun x : ℝ ↦ deriv (fun s ↦ f x s) t) volume)
    (h_bound : ∀ᵐ x : ℝ ∂volume, ∀ s ∈ T, ‖deriv (fun τ ↦ f x τ) s‖ ≤ B x) (hB : Integrable B)
    (h_fx_int : Integrable (fun x : ℝ ↦ deriv (fun y ↦ f y t) x))
    (h_fx_zero : ∫ x : ℝ, deriv (fun y ↦ f y t) x = 0)
    (h_fxx_int : ζ ≠ 0 → Integrable (fun x ↦ deriv (fun y ↦ deriv (fun z ↦ f z t) y) x))
    (h_fxx_zero : ζ ≠ 0 → ∫ x : ℝ, deriv (fun y ↦ deriv (fun z ↦ f z t) y) x = 0) :
    HasDerivAt (fun s : ℝ ↦ ∫ x : ℝ, f x s) 0 t := by
  simpa [integral_timeDeriv_eq_zero_of_pde h_pde (mem_of_mem_nhds ht_nhds)
      h_fx_int h_fx_zero h_fxx_int h_fxx_zero] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le ht_nhds h_meas h_int h_dt_meas h_bound hB
      (ae_of_all _ fun x s hs ↦ ((h_pde s hs).2.2.2 x).1.hasDerivAt)).2

end ModelAndConservation

section LinearReducedModel

/-- Exact reduced solution for linear autocatalysis (`ζ = 0`, `n = 0`). -/
@[nolint defsWithUnderscore]
noncomputable def linearReducedSol (k ν : ℝ) (f₀ Γ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  f₀ (x - ν * t) * Real.exp (k * ((x - ν * t) * t + (ν / 2) * t ^ 2 - Γ t))
/-- Unfolding lemma for `linearReducedSol`. -/
theorem linearReducedSol_def (k ν : ℝ) (f₀ Γ : ℝ → ℝ) (x t : ℝ) :
    linearReducedSol k ν f₀ Γ x t =
      f₀ (x - ν * t) * Real.exp (k * ((x - ν * t) * t + (ν / 2) * t ^ 2 - Γ t)) := by rfl
private theorem linearReducedSol_eq_exp_inv (k ν : ℝ) (f₀ Γ : ℝ → ℝ) (x t : ℝ) :
    linearReducedSol k ν f₀ Γ x t = (Real.exp (k * (-(ν / 2) * t ^ 2 + Γ t)))⁻¹ *
      (f₀ (x - ν * t) * Real.exp ((x - ν * t) * k * t)) := by
  rw [linearReducedSol_def, show k * ((x - ν * t) * t + (ν / 2) * t ^ 2 - Γ t) =
    -(k * (-(ν / 2) * t ^ 2 + Γ t)) + (x - ν * t) * k * t by ring, Real.exp_add, Real.exp_neg]
  ring
/-- Initial value at `t = 0` when `Γ 0 = 0`. -/
theorem linearReducedSol_at_zero_of_gamma_zero (k ν : ℝ) (f₀ Γ : ℝ → ℝ) (hΓ : Γ 0 = 0) (x : ℝ) :
    linearReducedSol k ν f₀ Γ x 0 = f₀ x := by simp [linearReducedSol_def, hΓ]
/-- Initial value at `t = 0` deduced from the normalization condition at `t = 0`. -/
theorem linearReducedSol_at_zero_of_norm (k ν : ℝ) (f₀ Γ : ℝ → ℝ)
    (h_norm : Real.exp (k * (-(ν / 2) * 0 ^ 2 + Γ 0)) = ∫ z : ℝ, f₀ z * Real.exp (z * k * 0))
    (hf_int : ∫ z : ℝ, f₀ z = 1) (x : ℝ) : linearReducedSol k ν f₀ Γ x 0 = f₀ x := by
  have hΓ0 : k * Γ 0 = 0 := Real.exp_injective
    ((by simpa [hf_int] using h_norm : Real.exp (k * Γ 0) = 1).trans Real.exp_zero.symm)
  simp [linearReducedSol_def, hΓ0]
/-- Unit normalization for `linearReducedSol` under exponential-moment normalization. -/
theorem integral_linearReducedSol (k ν : ℝ) (f₀ Γ : ℝ → ℝ) (t : ℝ)
    (h_norm : Real.exp (k * (-(ν / 2) * t ^ 2 + Γ t)) = ∫ z : ℝ, f₀ z * Real.exp (z * k * t)) :
    ∫ x : ℝ, linearReducedSol k ν f₀ Γ x t = 1 := by
  rw [show (fun x ↦ linearReducedSol k ν f₀ Γ x t) = fun x ↦ (Real.exp (k * (-(ν / 2) * t ^ 2 +
      Γ t)))⁻¹ * (f₀ (x - ν * t) * Real.exp ((x - ν * t) * k * t)) from
      funext fun x ↦ linearReducedSol_eq_exp_inv k ν f₀ Γ x t,
    integral_const_mul, integral_sub_right_eq_self (fun z ↦ f₀ z * Real.exp (z * k * t)) _,
    ← h_norm, inv_mul_cancel₀ (Real.exp_pos _).ne']
/-- Time derivative of `linearReducedSol` for differentiable `f₀` and `Γ`. -/
theorem hasDerivAt_linearReducedSol_t (k ν : ℝ) {f₀ Γ : ℝ → ℝ} {x t f₀' γ : ℝ}
    (hf₀ : HasDerivAt f₀ f₀' (x - ν * t)) (hΓ : HasDerivAt Γ γ t) :
    HasDerivAt (fun s : ℝ ↦ linearReducedSol k ν f₀ Γ x s)
      ((-ν * f₀' + f₀ (x - ν * t) * (k * (x - ν * t - γ))) *
        Real.exp (k * ((x - ν * t) * t + (ν / 2) * t ^ 2 - Γ t))) t := by
  rw [show (fun s ↦ linearReducedSol k ν f₀ Γ x s) = fun s ↦ f₀ (x - ν * s) * Real.exp (k *
      ((x - ν * s) * s + (ν / 2) * s ^ 2 - Γ s)) from funext (linearReducedSol_def k ν f₀ Γ x)]
  exact ((hf₀.comp t (hd_sub_lin x ν t)).mul
    ((((hd_quad_drift x ν t).sub hΓ).const_mul k).exp)).congr_deriv (by simp; ring)
/-- Spatial derivative of `linearReducedSol` for differentiable `f₀`. -/
theorem hasDerivAt_linearReducedSol_x (k ν : ℝ) {f₀ Γ : ℝ → ℝ} {x t f₀' : ℝ}
    (hf₀ : HasDerivAt f₀ f₀' (x - ν * t)) :
    HasDerivAt (fun y : ℝ ↦ linearReducedSol k ν f₀ Γ y t)
      ((f₀' + f₀ (x - ν * t) * (k * t)) *
        Real.exp (k * ((x - ν * t) * t + (ν / 2) * t ^ 2 - Γ t))) x := by
  have hu : HasDerivAt (fun y : ℝ ↦ y - ν * t) 1 x := (hasDerivAt_id' x).sub_const (ν * t)
  rw [show (fun y ↦ linearReducedSol k ν f₀ Γ y t) = fun y ↦ f₀ (y - ν * t) * Real.exp (k *
      ((y - ν * t) * t + (ν / 2) * t ^ 2 - Γ t)) from
      funext fun y ↦ linearReducedSol_def k ν f₀ Γ y t]
  exact ((hf₀.comp x hu).mul
    (((((hu.mul_const t).add_const ((ν / 2) * t ^ 2)).sub_const (Γ t)).const_mul
      k).exp)).congr_deriv (by simp; ring)
/-- Verification that `linearReducedSol` solves the reduced PDE for `n = 0`. -/
theorem linearReducedSol_pde (k ν : ℝ) {f₀ Γ : ℝ → ℝ} {x t γ : ℝ}
    (hf₀ : DifferentiableAt ℝ f₀ (x - ν * t)) (hΓ : HasDerivAt Γ γ t) :
    DifferentiableAt ℝ (fun s : ℝ ↦ linearReducedSol k ν f₀ Γ x s) t ∧
    DifferentiableAt ℝ (fun y : ℝ ↦ linearReducedSol k ν f₀ Γ y t) x ∧
    deriv (fun s : ℝ ↦ linearReducedSol k ν f₀ Γ x s) t =
      k * (x - γ) * linearReducedSol k ν f₀ Γ x t -
        ν * deriv (fun y : ℝ ↦ linearReducedSol k ν f₀ Γ y t) x := by
  have ht := hasDerivAt_linearReducedSol_t k ν hf₀.hasDerivAt hΓ
  have hx := hasDerivAt_linearReducedSol_x k ν (Γ := Γ) hf₀.hasDerivAt
  refine ⟨ht.differentiableAt, hx.differentiableAt, ?_⟩
  rw [ht.deriv, hx.deriv, linearReducedSol_def]; ring
/-- Consistency of `Γ'(t)` with `nonlinearGamma 0` when normalization holds locally. -/
theorem nonlinearGamma_zero_linearReducedSol {k ν : ℝ} {f₀ Γ : ℝ → ℝ} {U : Set ℝ} {t γ : ℝ}
    (hk : k ≠ 0) (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z))
    (htU : U ∈ 𝓝 t) (h_norm : ∀ s ∈ U, Real.exp (k * (-(ν / 2) * s ^ 2 + Γ s)) =
      ∫ z : ℝ, f₀ z * Real.exp (z * k * s)) (hΓ : HasDerivAt Γ γ t) :
    nonlinearGamma 0 (fun z : ℝ ↦ linearReducedSol k ν f₀ Γ z t) = γ := by
  let L : ℝ → ℝ := fun s ↦ Real.exp (k * (-(ν / 2) * s ^ 2 + Γ s))
  let R : ℝ → ℝ := fun s ↦ ∫ z : ℝ, Real.exp ((k * s) * z) * f₀ z
  have hLR : L =ᶠ[𝓝 t] R := by
    filter_upwards [htU] with s hs; dsimp [L, R]; rw [h_norm s hs]; congr 1; ext z; ring
  have hL_d : HasDerivAt L (k * (-ν * t + γ) * L t) t :=
    (((((hasDerivAt_pow 2 t).const_mul (-(ν / 2))).add hΓ).const_mul k).exp).congr_deriv
      (by norm_num; dsimp [L]; ring)
  have hR_d : HasDerivAt R (k * ∫ z : ℝ, z * Real.exp (k * t * z) * f₀ z) t := by
    rw [show R = (fun u ↦ ∫ z, z ^ 0 * Real.exp (u * z) * f₀ z) ∘ (fun s ↦ k * s) by
      ext s; simp [R]]
    exact ((hasDerivAt_integral_pow_mul_exp_real f₀ hf_exp 0 (k * t)).comp t
      (hd_lin k t)).congr_deriv (by simp only [zero_add, pow_one]; ring)
  have h_mom : ∫ z : ℝ, z * Real.exp (z * k * t) * f₀ z = (-ν * t + γ) * L t := by
    have h2 : ∫ z : ℝ, z * Real.exp (k * t * z) * f₀ z = (-ν * t + γ) * L t :=
      mul_left_cancel₀ hk (by linarith [(hL_d.congr_of_eventuallyEq hLR.symm).unique hR_d])
    simpa [mul_comm (k * t) _, mul_assoc] using h2
  have hz_int : Integrable (fun z ↦ z * Real.exp (z * k * t) * f₀ z) := by
    simpa [pow_one, mul_comm (k * t) _, mul_assoc] using
      integrable_pow_mul_exp_mul f₀ hf_exp 1 (k * t)
  rw [nonlinearGamma_zero, integral_linearReducedSol k ν f₀ Γ t (h_norm t (mem_of_mem_nhds htU)),
    div_one, show (fun x ↦ x * linearReducedSol k ν f₀ Γ x t) = fun x ↦ (L t)⁻¹ * (((x - ν * t) +
      ν * t) * f₀ (x - ν * t) * Real.exp ((x - ν * t) * k * t)) by
      ext x; rw [linearReducedSol_eq_exp_inv]; dsimp [L]; ring,
    integral_const_mul, integral_sub_right_eq_self (fun z ↦ (z + ν * t) * f₀ z *
      Real.exp (z * k * t)) _, show (fun z ↦ (z + ν * t) * f₀ z * Real.exp (z * k * t)) =
      fun z ↦ z * Real.exp (z * k * t) * f₀ z + (ν * t) * (Real.exp ((k * t) * z) * f₀ z) by
        ext z; ring,
    integral_add hz_int ((hf_exp (k * t)).const_mul (ν * t)), integral_const_mul, h_mom,
    show ∫ z, Real.exp ((k * t) * z) * f₀ z = L t by
      dsimp [L]; rw [h_norm t (mem_of_mem_nhds htU)]; congr 1; ext z; ring]
  have hL_ne : L t ≠ 0 := (Real.exp_pos _).ne'; field_simp [hL_ne]; ring
/-- Full solution verification for `linearReducedSol` on an open time set `T`. -/
theorem linearReducedSol_isNonlinearAutocatalysisSol {k ν : ℝ} {f₀ Γ : ℝ → ℝ} {T : Set ℝ}
    (hk : k ≠ 0) (hf₀_diff : Differentiable ℝ f₀)
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) (hT_open : IsOpen T)
    (h_norm : ∀ t ∈ T, Real.exp (k * (-(ν / 2) * t ^ 2 + Γ t)) =
      ∫ z : ℝ, f₀ z * Real.exp (z * k * t)) (hΓ : ∀ t ∈ T, DifferentiableAt ℝ Γ t) :
    isNonlinearAutocatalysisSol 0 k ν 0 (linearReducedSol k ν f₀ Γ) T := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ integral_linearReducedSol k ν f₀ Γ t (h_norm t ht)⟩
  have h_base : Integrable (fun z : ℝ ↦ f₀ z * Real.exp (z * k * t)) :=
    (hf_exp (k * t)).congr (Eventually.of_forall fun z ↦ by
      dsimp only; rw [show (k * t) * z = z * k * t by ring, mul_comm])
  have h_int1 : Integrable (fun z : ℝ ↦ linearReducedSol k ν f₀ Γ z t ^ (0 + 1)) := by
    have h_eq : (fun z : ℝ ↦ linearReducedSol k ν f₀ Γ z t ^ (0 + 1)) =
        fun z ↦ (Real.exp (k * (-(ν / 2) * t ^ 2 + Γ t)))⁻¹ *
          (f₀ (z - ν * t) * Real.exp ((z - ν * t) * k * t)) := by
      ext z; rw [zero_add, pow_one, linearReducedSol_eq_exp_inv]
    rw [h_eq]
    exact (h_base.comp_sub_right (ν * t)).const_mul _
  have hz_int : Integrable (fun z : ℝ ↦ z * f₀ z * Real.exp (z * k * t)) :=
    (integrable_pow_mul_exp_mul f₀ hf_exp 1 (k * t)).congr (Eventually.of_forall fun z ↦ by
      dsimp only; rw [pow_one, show k * t * z = z * k * t by ring]; ring)
  have h_int2 : Integrable (fun z : ℝ ↦ z * linearReducedSol k ν f₀ Γ z t ^ (0 + 1)) := by
    have h_eq : (fun z : ℝ ↦ z * linearReducedSol k ν f₀ Γ z t ^ (0 + 1)) =
        fun z ↦ (Real.exp (k * (-(ν / 2) * t ^ 2 + Γ t)))⁻¹ *
          ((z - ν * t) * f₀ (z - ν * t) * Real.exp ((z - ν * t) * k * t) +
            (ν * t) * (f₀ (z - ν * t) * Real.exp ((z - ν * t) * k * t))) := by
      ext z; rw [zero_add, pow_one, linearReducedSol_eq_exp_inv]; ring
    rw [h_eq]
    exact ((hz_int.add (h_base.const_mul (ν * t))).comp_sub_right (ν * t)).const_mul _
  have h_den : ∫ z : ℝ, linearReducedSol k ν f₀ Γ z t ^ (0 + 1) ≠ 0 := by
    simp only [zero_add, pow_one, integral_linearReducedSol k ν f₀ Γ t (h_norm t ht), ne_eq,
      one_ne_zero, not_false_eq_true]
  refine ⟨h_int1, h_int2, h_den, fun x ↦ ?_⟩
  have hΓd := (hΓ t ht).hasDerivAt
  have hpde := linearReducedSol_pde k ν (hf₀_diff (x - ν * t)) hΓd
  refine ⟨hpde.1, hpde.2.1, fun h0 ↦ absurd rfl h0, ?_⟩
  rw [nonlinearGamma_zero_linearReducedSol hk hf_exp (hT_open.mem_nhds ht) h_norm hΓd,
    hpde.2.2, zero_add, pow_one, zero_mul, add_zero]

section GaussianCase

/-- Exponential-moment normalization identity for Gaussian initial data. -/
theorem gaussian_gamma_cond_iff {k ν α X t : ℝ} (hα : 0 < α) (hk : k ≠ 0) (Γ : ℝ → ℝ) :
    (Real.exp (k * (-(ν / 2) * t ^ 2 + Γ t)) =
      ∫ z : ℝ, gaussianDensity α X z * Real.exp (z * k * t)) ↔
      -(ν / 2) * t ^ 2 + Γ t = X * t + k * (t / (2 * α)) ^ 2 := by
  have h_int : ∫ z : ℝ, gaussianDensity α X z * Real.exp (z * k * t) =
      Real.exp (k * (X * t + k * (t / (2 * α)) ^ 2)) := by
    rw [show (fun z ↦ gaussianDensity α X z * Real.exp (z * k * t)) =
        fun z ↦ Real.exp ((k * t) * z) * gaussianDensity α X z by ext z; ring,
      integral_exp_mul_gaussianDensity hα X (k * t)]
    congr 1; field_simp [hα.ne']; ring
  rw [h_int]; exact ⟨fun h ↦ mul_left_cancel₀ hk (Real.exp_injective h), fun h ↦ by rw [h]⟩
/-- Gaussian traveling-wave solution for linear autocatalysis (`n = 0`). -/
theorem linearReducedSol_gaussian {k ν α X t : ℝ} (hα : α ≠ 0) (Γ : ℝ → ℝ)
    (hΓ : -(ν / 2) * t ^ 2 + Γ t = X * t + k * (t / (2 * α)) ^ 2) (x : ℝ) :
    linearReducedSol k ν (gaussianDensity α X) Γ x t =
      gaussianDensity α (X + (ν + k / (2 * α ^ 2)) * t) x := by
  rw [linearReducedSol_def, gaussianDensity_def, gaussianDensity_def, mul_assoc, ← Real.exp_add]
  congr 2; rw [show k * ((x - ν * t) * t + (ν / 2) * t ^ 2 - Γ t) =
    k * ((x - ν * t) * t - (-(ν / 2) * t ^ 2 + Γ t)) by ring, hΓ]; field_simp [hα]; ring
/-- `nonlinearGamma 0` of a Gaussian density equals its mean `c`. -/
theorem nonlinearGamma_zero_gaussianDensity {α : ℝ} (hα : 0 < α) (c : ℝ) :
    nonlinearGamma 0 (gaussianDensity α c) = c := by
  rw [nonlinearGamma_zero, integral_gaussianDensity hα c, div_one]
  have h0 := tiltedMoment_one_gaussianDensity hα c 0; rw [tiltedMoment_def] at h0
  simp only [pow_one, zero_mul, Real.exp_zero, mul_one, one_mul, zero_div, add_zero] at h0
  rwa [integral_gaussianDensity hα c, div_one] at h0
/-- The Gaussian traveling wave satisfies the full system for `n = 0`. -/
theorem gaussianTravelSol_isNonlinearAutocatalysisSol (k ν : ℝ) {α : ℝ} (hα : 0 < α) (X : ℝ) :
    isNonlinearAutocatalysisSol 0 k ν 0
      (fun x t ↦ gaussianDensity α (X + (ν + k / (2 * α ^ 2)) * t) x) Set.univ := by
  let c : ℝ → ℝ := fun t ↦ X + (ν + k / (2 * α ^ 2)) * t
  let Γ : ℝ → ℝ := fun t ↦ (ν / 2) * t ^ 2 + X * t + k * (t / (2 * α)) ^ 2
  have h_eq : (fun x t ↦ gaussianDensity α (c t) x) =
      linearReducedSol k ν (gaussianDensity α X) Γ :=
    funext fun x ↦ funext fun t ↦ (linearReducedSol_gaussian hα.ne' Γ (by dsimp [Γ]; ring) x).symm
  change isNonlinearAutocatalysisSol 0 k ν 0 (fun x t ↦ gaussianDensity α (c t) x) Set.univ
  rw [h_eq]; refine ⟨fun t _ ↦ ?_,
    fun t _ ↦ by simpa only [← h_eq] using integral_gaussianDensity hα (c t)⟩
  have h_slice : ∀ z : ℝ, linearReducedSol k ν (gaussianDensity α X) Γ z t =
      gaussianDensity α (c t) z := fun z ↦ by rw [← h_eq]
  have h_int1 : Integrable
      (fun z : ℝ ↦ linearReducedSol k ν (gaussianDensity α X) Γ z t ^ (0 + 1)) := by
    simpa [h_slice] using integrable_exp_mul_gaussianDensity hα (c t) 0
  have h_int2 : Integrable
      (fun z : ℝ ↦ z * linearReducedSol k ν (gaussianDensity α X) Γ z t ^ (0 + 1)) := by
    simpa [h_slice] using integrable_pow_mul_exp_mul (gaussianDensity α (c t))
      (integrable_exp_mul_gaussianDensity hα (c t)) 1 0
  have h_den : ∫ z : ℝ, linearReducedSol k ν (gaussianDensity α X) Γ z t ^ (0 + 1) ≠ 0 := by
    simp [h_slice, integral_gaussianDensity hα (c t)]
  refine ⟨h_int1, h_int2, h_den, fun x ↦ ?_⟩
  have hΓ_d : HasDerivAt Γ (c t) t := ((((hasDerivAt_pow 2 t).const_mul (ν / 2)).add
    (hd_lin X t)).add ((((hasDerivAt_id' t).div_const (2 * α)).pow 2).const_mul k)).congr_deriv
      (by simp only [Nat.reduceSub, pow_one, c]; field_simp [hα.ne']; ring)
  have hf₀_diff : DifferentiableAt ℝ (gaussianDensity α X) (x - ν * t) := by
    rw [show gaussianDensity α X = fun y : ℝ ↦ (α / √π) * Real.exp (-α ^ 2 * (y - X) ^ 2) from
      funext (gaussianDensity_def α X)]; fun_prop
  have hpde := linearReducedSol_pde k ν hf₀_diff hΓ_d
  have hγ : nonlinearGamma 0 (fun z ↦ linearReducedSol k ν (gaussianDensity α X) Γ z t) = c t := by
    rw [funext h_slice]; exact nonlinearGamma_zero_gaussianDensity hα (c t)
  refine ⟨hpde.1, hpde.2.1, fun h0 ↦ absurd rfl h0, ?_⟩
  rw [hγ, hpde.2.2, zero_add, pow_one, zero_mul, add_zero]
/-- Advancing-wave property for the Gaussian solution even when `-(k / (2 * α²)) < ν`. -/
theorem gaussianTravelSol_advancing {k ν α : ℝ} (X : ℝ) (hν : -(k / (2 * α ^ 2)) < ν) :
    0 < ν + k / (2 * α ^ 2) ∧ StrictMono (fun t : ℝ ↦ X + (ν + k / (2 * α ^ 2)) * t) ∧
    ∀ x t : ℝ, gaussianDensity α (X + (ν + k / (2 * α ^ 2)) * t) x =
      gaussianDensity α X (x - (ν + k / (2 * α ^ 2)) * t) := by
  refine ⟨by linarith, fun t₁ t₂ hlt ↦ by nlinarith, fun x t ↦ ?_⟩
  simp only [gaussianDensity_def]; congr 3; ring
/-- Existence of a negative-drift advancing Gaussian wave (`-(k / (2 * α²)) < ν < 0`). -/
theorem gaussianTravelSol_advancing_neg_drift_exists {k α : ℝ} (hk : 0 < k) (hα : 0 < α) :
    ∃ ν : ℝ, ν < 0 ∧ -(k / (2 * α ^ 2)) < ν ∧ 0 < ν + k / (2 * α ^ 2) :=
  neg_drift_mid_exists (by positivity)

end GaussianCase

section LinearRectangularCase

/-- Exponential-moment normalization integral for the rectangular initial distribution. -/
theorem integral_rectangularDensity_exp_mul {a₁ a₂ k t : ℝ} (ha : a₁ < a₂) (hk : k ≠ 0)
    (ht : t ≠ 0) : ∫ z : ℝ, rectangularDensity a₁ a₂ z * Real.exp (z * k * t) =
      (a₂ - a₁)⁻¹ / (k * t) * (Real.exp (a₂ * k * t) - Real.exp (a₁ * k * t)) := by
  have h_eq : (fun z ↦ rectangularDensity a₁ a₂ z * Real.exp (z * k * t)) =
      Set.indicator (Set.Ico a₁ a₂) (fun z ↦ (a₂ - a₁)⁻¹ * Real.exp (z * k * t)) := by
    ext z; rw [rectangularDensity_eq_indicator ha]; by_cases hz : z ∈ Set.Ico a₁ a₂ <;>
      simp [hz, mul_assoc]
  have h_deriv : ∀ z ∈ Set.uIcc a₁ a₂,
      HasDerivAt (fun u : ℝ ↦ (k * t)⁻¹ * Real.exp (u * k * t)) (Real.exp (z * k * t)) z :=
    fun z _ ↦ (((((hasDerivAt_id' z).mul_const k).mul_const t).exp).const_mul
      (k * t)⁻¹).congr_deriv (by field_simp [mul_ne_zero hk ht])
  rw [h_eq, integral_indicator measurableSet_Ico, setIntegral_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable]; ring
/-- Exact linear-autocatalysis solution for rectangular initial data. -/
@[nolint defsWithUnderscore]
noncomputable def linearRectSol (k ν a₁ a₂ x t : ℝ) : ℝ :=
  k * t * Real.exp (k * t * (x - ν * t)) *
    (heaviside (a₂ - (x - ν * t)) - heaviside (a₁ - (x - ν * t))) /
      (Real.exp (a₂ * k * t) - Real.exp (a₁ * k * t))
/-- Unfolding lemma for `linearRectSol`. -/
theorem linearRectSol_def (k ν a₁ a₂ x t : ℝ) :
    linearRectSol k ν a₁ a₂ x t = k * t * Real.exp (k * t * (x - ν * t)) *
      (heaviside (a₂ - (x - ν * t)) - heaviside (a₁ - (x - ν * t))) /
        (Real.exp (a₂ * k * t) - Real.exp (a₁ * k * t)) := by rfl
/-- Agreement of `linearReducedSol` with `linearRectSol` under exponential normalization. -/
theorem linearReducedSol_rectangular_eq_linearRectSol {a₁ a₂ k ν t : ℝ}
    (ha : a₁ < a₂) (hk : k ≠ 0) (ht : t ≠ 0) (Γ : ℝ → ℝ)
    (h_norm : Real.exp (k * (-(ν / 2) * t ^ 2 + Γ t)) =
      ∫ z : ℝ, rectangularDensity a₁ a₂ z * Real.exp (z * k * t)) (x : ℝ) :
    linearReducedSol k ν (rectangularDensity a₁ a₂) Γ x t = linearRectSol k ν a₁ a₂ x t := by
  rw [integral_rectangularDensity_exp_mul ha hk ht] at h_norm
  rw [linearReducedSol_def, linearRectSol_def, rectangularDensity_def,
    show Real.exp (k * ((x - ν * t) * t + (ν / 2) * t ^ 2 - Γ t)) =
      Real.exp (k * t * (x - ν * t)) / Real.exp (k * (-(ν / 2) * t ^ 2 + Γ t)) by
      rw [← Real.exp_sub]; congr 1; ring, h_norm]
  field_simp [rect_exp_sub_ne_zero ha hk ht, hk, ht, (sub_pos.mpr ha).ne']
/-- Support characterization of `linearRectSol` on `[a₁ + νt, a₂ + νt)`. -/
theorem linearRectSol_eq_indicator (k ν : ℝ) {a₁ a₂ : ℝ} (ha : a₁ < a₂) (x t : ℝ) :
    linearRectSol k ν a₁ a₂ x t = Set.indicator (Set.Ico (a₁ + ν * t) (a₂ + ν * t))
      (fun y : ℝ ↦ k * t * Real.exp (k * t * (y - ν * t)) /
        (Real.exp (a₂ * k * t) - Real.exp (a₁ * k * t))) x := by
  rw [linearRectSol_def, heaviside_sub_heaviside_shift ha]
  by_cases hx : x ∈ Set.Ico (a₁ + ν * t) (a₂ + ν * t) <;> simp [hx]
private theorem linearRectSol_mem_eq {k ν a₁ a₂ x t : ℝ} (ha : a₁ < a₂)
    (hx : x ∈ Set.Ico (a₁ + ν * t) (a₂ + ν * t)) :
    linearRectSol k ν a₁ a₂ x t = k * t / (Real.exp (a₂ * k * t) - Real.exp (a₁ * k * t)) *
      Real.exp (k * t * (x - ν * t)) := by
  rw [linearRectSol_eq_indicator k ν ha x t, Set.indicator_of_mem hx]; ring
/-- Vanishing of `linearRectSol` outside `[a₁ + νt, a₂ + νt)`. -/
theorem linearRectSol_eq_zero_of_notMem (k ν : ℝ) {a₁ a₂ : ℝ} (ha : a₁ < a₂)
    {x t : ℝ} (hx : x ∉ Set.Ico (a₁ + ν * t) (a₂ + ν * t)) : linearRectSol k ν a₁ a₂ x t = 0 := by
  rw [linearRectSol_eq_indicator k ν ha x t, Set.indicator_of_notMem hx]
/-- Strict positivity of `linearRectSol` on `[a₁ + νt, a₂ + νt)` for `a₁ < a₂, k ≠ 0, t ≠ 0`. -/
theorem linearRectSol_pos_of_mem {k ν a₁ a₂ x t : ℝ} (ha : a₁ < a₂) (hk : k ≠ 0) (ht : t ≠ 0)
    (hx : x ∈ Set.Ico (a₁ + ν * t) (a₂ + ν * t)) : 0 < linearRectSol k ν a₁ a₂ x t := by
  rw [linearRectSol_eq_indicator k ν ha x t, Set.indicator_of_mem hx]
  have hexp_pos : 0 < Real.exp (k * t * (x - ν * t)) := Real.exp_pos _
  rcases lt_or_gt_of_ne (mul_ne_zero hk ht) with hkt | hkt
  · exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hkt hexp_pos)
      (sub_neg.mpr (Real.exp_lt_exp.mpr (by nlinarith)))
  · exact div_pos (mul_pos hkt hexp_pos) (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith)))
/-- Unit normalization for `linearRectSol`. -/
theorem integral_linearRectSol (k ν : ℝ) {a₁ a₂ t : ℝ} (ha : a₁ < a₂) (hk : k ≠ 0) (ht : t ≠ 0) :
    ∫ x : ℝ, linearRectSol k ν a₁ a₂ x t = 1 := by
  set e₁ := Real.exp (a₁ * k * t); set e₂ := Real.exp (a₂ * k * t)
  let C := k * t / (e₂ - e₁); have hkt : k * t ≠ 0 := mul_ne_zero hk ht
  have he_ne : e₂ - e₁ ≠ 0 := rect_exp_sub_ne_zero ha hk ht
  have h_deriv : ∀ z ∈ Set.uIcc a₁ a₂,
      HasDerivAt (fun u ↦ C * (k * t)⁻¹ * Real.exp (k * t * u)) (C * Real.exp (k * t * z)) z :=
    fun z _ ↦ ((hd_exp_lin (k * t) z).const_mul (C * (k * t)⁻¹)).congr_deriv (by field_simp [hkt])
  rw [integral_eq_intervalIntegral_shift (ν * t) ha.le (fun x ↦ linearRectSol k ν a₁ a₂ x t)
      (fun z ↦ C * Real.exp (k * t * z)) (fun x hx ↦ linearRectSol_eq_zero_of_notMem k ν ha hx)
      (fun x hx ↦ linearRectSol_mem_eq ha hx),
    intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable,
    show k * t * a₁ = a₁ * k * t by ring, show k * t * a₂ = a₂ * k * t by ring]
  change C * (k * t)⁻¹ * e₂ - C * (k * t)⁻¹ * e₁ = 1; dsimp [C]; field_simp [hkt, he_ne]
/-- Exact formula for `nonlinearGamma 0` of `linearRectSol`. -/
theorem nonlinearGamma_zero_linearRectSol {k ν a₁ a₂ t : ℝ} (ha : a₁ < a₂) (hk : k ≠ 0)
    (ht : t ≠ 0) : nonlinearGamma 0 (fun z : ℝ ↦ linearRectSol k ν a₁ a₂ z t) =
      ν * t + (a₂ * Real.exp (a₂ * k * t) - a₁ * Real.exp (a₁ * k * t)) /
        (Real.exp (a₂ * k * t) - Real.exp (a₁ * k * t)) - (k * t)⁻¹ := by
  rw [nonlinearGamma_zero, integral_linearRectSol k ν ha hk ht, div_one]
  set e₁ := Real.exp (a₁ * k * t); set e₂ := Real.exp (a₂ * k * t)
  let C := k * t / (e₂ - e₁); have hkt : k * t ≠ 0 := mul_ne_zero hk ht
  have he_ne : e₂ - e₁ ≠ 0 := rect_exp_sub_ne_zero ha hk ht
  let F : ℝ → ℝ := fun z ↦
    C * ((z / (k * t) - (k * t)⁻¹ ^ 2 + ν * t / (k * t)) * Real.exp (k * t * z))
  have h_deriv : ∀ z ∈ Set.uIcc a₁ a₂,
      HasDerivAt F ((z + ν * t) * (C * Real.exp (k * t * z))) z := fun z _ ↦
    ((((((hasDerivAt_id' z).div_const (k * t)).sub_const ((k * t)⁻¹ ^ 2)).add_const
      (ν * t / (k * t))).mul (hd_exp_lin (k * t) z)).const_mul C).congr_deriv
        (by simp [one_div]; field_simp [hkt]; ring)
  rw [integral_eq_intervalIntegral_shift (ν * t) ha.le (fun x ↦ x * linearRectSol k ν a₁ a₂ x t)
      (fun z ↦ (z + ν * t) * (C * Real.exp (k * t * z)))
      (fun x hx ↦ by rw [linearRectSol_eq_zero_of_notMem k ν ha hx, mul_zero])
      (fun x hx ↦ by rw [linearRectSol_mem_eq ha hx]; dsimp [C]; ring),
    intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
  dsimp [F, C]; rw [show k * t * a₁ = a₁ * k * t by ring, show k * t * a₂ = a₂ * k * t by ring]
  change k * t / (e₂ - e₁) * ((a₂ / (k * t) - (k * t)⁻¹ ^ 2 + ν * t / (k * t)) * e₂) -
      k * t / (e₂ - e₁) * ((a₁ / (k * t) - (k * t)⁻¹ ^ 2 + ν * t / (k * t)) * e₁) =
    ν * t + (a₂ * e₂ - a₁ * e₁) / (e₂ - e₁) - (k * t)⁻¹
  field_simp [hkt, he_ne]; ring
/-- `linearRectSol` solves the reduced PDE for `n = 0` on the open strip `(a₁ + νt, a₂ + νt)`. -/
theorem linearRectSol_pde {k ν a₁ a₂ x t : ℝ} (ha : a₁ < a₂) (hk : k ≠ 0) (ht : t ≠ 0)
    (hx_lo : a₁ + ν * t < x) (hx_hi : x < a₂ + ν * t) :
    DifferentiableAt ℝ (fun s : ℝ ↦ linearRectSol k ν a₁ a₂ x s) t ∧
    DifferentiableAt ℝ (fun y : ℝ ↦ linearRectSol k ν a₁ a₂ y t) x ∧
    deriv (fun s : ℝ ↦ linearRectSol k ν a₁ a₂ x s) t =
      k * (x - nonlinearGamma 0 (fun z : ℝ ↦ linearRectSol k ν a₁ a₂ z t)) *
        linearRectSol k ν a₁ a₂ x t - ν * deriv (fun y : ℝ ↦ linearRectSol k ν a₁ a₂ y t) x := by
  let g : ℝ → ℝ → ℝ := fun y s ↦
    k * s * Real.exp (k * s * (y - ν * s)) / (Real.exp (a₂ * k * s) - Real.exp (a₁ * k * s))
  have h_loc_t : (fun s ↦ linearRectSol k ν a₁ a₂ x s) =ᶠ[𝓝 t] fun s ↦ g x s := by
    filter_upwards [eventually_mem_moving_Ico_t hx_lo hx_hi] with s hs
    rw [linearRectSol_eq_indicator k ν ha x s, Set.indicator_of_mem hs]
  have h_loc_x : (fun y ↦ linearRectSol k ν a₁ a₂ y t) =ᶠ[𝓝 x] fun y ↦ g y t := by
    filter_upwards [eventually_mem_moving_Ico_x hx_lo hx_hi] with y hy
    rw [linearRectSol_eq_indicator k ν ha y t, Set.indicator_of_mem hy]
  have he_ne := rect_exp_sub_ne_zero ha hk ht
  have harg : HasDerivAt (fun s ↦ k * s * (x - ν * s)) (k * (x - 2 * ν * t)) t :=
    ((hd_lin k t).mul (hd_sub_lin x ν t)).congr_deriv (by ring)
  have hnum : HasDerivAt (fun s ↦ k * s * Real.exp (k * s * (x - ν * s)))
      (k * Real.exp (k * t * (x - ν * t)) +
        k * t * (k * (x - 2 * ν * t) * Real.exp (k * t * (x - ν * t)))) t :=
    ((hd_lin k t).mul harg.exp).congr_deriv (by ring)
  have hden : HasDerivAt (fun s ↦ Real.exp (a₂ * k * s) - Real.exp (a₁ * k * s))
      (a₂ * k * Real.exp (a₂ * k * t) - a₁ * k * Real.exp (a₁ * k * t)) t :=
    (hd_exp_lin (a₂ * k) t).sub (hd_exp_lin (a₁ * k) t)
  have ht_l := (hnum.div hden he_ne).congr_of_eventuallyEq h_loc_t
  have hx_l := (((((hasDerivAt_id' x).sub_const (ν * t)).const_mul (k * t)).exp.const_mul
    (k * t)).div_const _).congr_of_eventuallyEq h_loc_x
  refine ⟨ht_l.differentiableAt, hx_l.differentiableAt, ?_⟩
  rw [ht_l.deriv, hx_l.deriv, nonlinearGamma_zero_linearRectSol ha hk ht,
    linearRectSol_mem_eq ha ⟨hx_lo.le, hx_hi⟩]
  set e₁ := Real.exp (a₁ * k * t); set e₂ := Real.exp (a₂ * k * t); field_simp [hk, ht, he_ne]
  ring
/-- Front-edge limit for `linearRectSol` as `ε → 0+`. -/
theorem linearRectSol_front_tendsto {k ν a₁ a₂ t : ℝ} (ha : a₁ < a₂) (hk : k ≠ 0) (ht : t ≠ 0) :
    Tendsto (fun ε : ℝ ↦ linearRectSol k ν a₁ a₂ (a₂ + ν * t - ε) t) (𝓝[>] 0)
      (𝓝 (k * t / (1 - Real.exp (-(a₂ - a₁) * k * t)))) := by
  have h_eq : (fun ε ↦ linearRectSol k ν a₁ a₂ (a₂ + ν * t - ε) t) =ᶠ[𝓝[>] 0] fun ε ↦
      k * t * Real.exp (k * t * (a₂ - ε)) / (Real.exp (a₂ * k * t) - Real.exp (a₁ * k * t)) := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ha)] with ε hε
    rw [linearRectSol_mem_eq ha ⟨by linarith [hε.2], by linarith [hε.1]⟩]; ring_nf
  have h_lim : Tendsto (fun ε : ℝ ↦ k * t * Real.exp (k * t * (a₂ - ε)) / (Real.exp (a₂ * k * t) -
      Real.exp (a₁ * k * t))) (𝓝[>] 0) (𝓝 (k * t * Real.exp (k * t * (a₂ - 0)) /
      (Real.exp (a₂ * k * t) - Real.exp (a₁ * k * t)))) := (by fun_prop : Continuous fun ε : ℝ ↦
    k * t * Real.exp (k * t * (a₂ - ε)) / (Real.exp (a₂ * k * t) -
      Real.exp (a₁ * k * t))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [tendsto_congr' h_eq]; convert h_lim using 2
  rw [show Real.exp (k * t * (a₂ - 0)) = Real.exp (a₂ * k * t) by congr 1; ring,
    rect_exp_neg_ratio]
  field_simp [rect_exp_sub_ne_zero ha hk ht, one_sub_exp_neg_width_ne_zero ha hk ht,
    (Real.exp_pos (a₂ * k * t)).ne']
/-- Asymptotic linear growth `∼ k * t` of the front edge for `k > 0`. -/
theorem linearRectSol_front_asymptotic {k a₁ a₂ : ℝ} (ha : a₁ < a₂) (hk : 0 < k) :
    Tendsto (fun t : ℝ ↦ (k * t / (1 - Real.exp (-(a₂ - a₁) * k * t))) / (k * t))
      atTop (𝓝 1) := by
  have h_eq : (fun t : ℝ ↦ (k * t / (1 - Real.exp (-(a₂ - a₁) * k * t))) / (k * t)) =ᶠ[atTop]
      fun t : ℝ ↦ (1 - Real.exp (-(a₂ - a₁) * k * t))⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; field_simp [(mul_pos hk ht).ne']
  exact (tendsto_congr' h_eq).mpr (tendsto_one_sub_exp_neg_width_inv ha hk)
/-- Exact rear-edge value for `linearRectSol`. -/
theorem linearRectSol_rear_edge {k ν a₁ a₂ t : ℝ} (ha : a₁ < a₂) (hk : k ≠ 0) (ht : t ≠ 0) :
    linearRectSol k ν a₁ a₂ (a₁ + ν * t) t =
      k * t * Real.exp (-(a₂ - a₁) * k * t) / (1 - Real.exp (-(a₂ - a₁) * k * t)) := by
  rw [linearRectSol_mem_eq ha ⟨le_rfl, by linarith⟩,
    show k * t * (a₁ + ν * t - ν * t) = a₁ * k * t by ring, rect_exp_neg_ratio]
  field_simp [rect_exp_sub_ne_zero ha hk ht, one_sub_exp_neg_width_ne_zero ha hk ht,
    (Real.exp_pos (a₂ * k * t)).ne']
/-- Exponential decay of the rear edge with rate `(a₂ - a₁) * k` for `k > 0`. -/
theorem linearRectSol_rear_asymptotic {k ν a₁ a₂ : ℝ} (ha : a₁ < a₂) (hk : 0 < k) :
    Tendsto (fun t : ℝ ↦ Real.exp ((a₂ - a₁) * k * t) *
        linearRectSol k ν a₁ a₂ (a₁ + ν * t) t / (k * t)) atTop (𝓝 1) ∧
    Tendsto (fun t : ℝ ↦ linearRectSol k ν a₁ a₂ (a₁ + ν * t) t) atTop (𝓝 0) := by
  have h_lim1 := tendsto_one_sub_exp_neg_width_inv ha hk
  have h_eq1 : (fun t : ℝ ↦ Real.exp ((a₂ - a₁) * k * t) *
        linearRectSol k ν a₁ a₂ (a₁ + ν * t) t / (k * t)) =ᶠ[atTop]
      fun t : ℝ ↦ (1 - Real.exp (-(a₂ - a₁) * k * t))⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [linearRectSol_rear_edge ha hk.ne' ht.ne']
    field_simp [(mul_pos hk ht).ne', one_sub_exp_neg_width_ne_zero ha hk.ne' ht.ne']
    rw [← Real.exp_add, show (a₂ - a₁) * k * t + -((a₂ - a₁) * k * t) = 0 by ring, Real.exp_zero]
  have h_eq2 : (fun t : ℝ ↦ linearRectSol k ν a₁ a₂ (a₁ + ν * t) t) =ᶠ[atTop] fun t : ℝ ↦
      (k * (t * Real.exp (-((a₂ - a₁) * k) * t))) * (1 - Real.exp (-(a₂ - a₁) * k * t))⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [linearRectSol_rear_edge ha hk.ne' ht.ne']; ring_nf
  exact ⟨(tendsto_congr' h_eq1).mpr h_lim1, (tendsto_congr' h_eq2).mpr (by
    simpa using ((tendsto_mul_exp_neg_mul_atTop (mul_pos (sub_pos.mpr ha) hk)).const_mul k).mul
      h_lim1)⟩

end LinearRectangularCase

end LinearReducedModel

section NonlinearReducedModel

/-- Reduced solution for `n ≥ 1` (falling back to `linearReducedSol` for `n = 0`). -/
@[nolint defsWithUnderscore]
noncomputable def nonlinearReducedSol (n : ℕ) (k ν : ℝ) (f₀ Γ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if n = 0 then linearReducedSol k ν f₀ Γ x t
  else let D := (f₀ (x - ν * t) ^ n)⁻¹ - (n : ℝ) * k * ((x - ν * t) * t + (ν / 2) * t ^ 2 - Γ t)
    if 0 < f₀ (x - ν * t) ∧ 0 < D then D ^ (-(n : ℝ)⁻¹) else 0
/-- Unfolding lemma for `nonlinearReducedSol`. -/
theorem nonlinearReducedSol_def (n : ℕ) (k ν : ℝ) (f₀ Γ : ℝ → ℝ) (x t : ℝ) :
    nonlinearReducedSol n k ν f₀ Γ x t = if n = 0 then linearReducedSol k ν f₀ Γ x t
      else let D := (f₀ (x - ν * t) ^ n)⁻¹ -
          (n : ℝ) * k * ((x - ν * t) * t + (ν / 2) * t ^ 2 - Γ t)
        if 0 < f₀ (x - ν * t) ∧ 0 < D then D ^ (-(n : ℝ)⁻¹) else 0 := by rfl
/-- Reduction of `nonlinearReducedSol` at `n = 0` to `linearReducedSol`. -/
theorem nonlinearReducedSol_zero_eq (k ν : ℝ) (f₀ Γ : ℝ → ℝ) (x t : ℝ) :
    nonlinearReducedSol 0 k ν f₀ Γ x t = linearReducedSol k ν f₀ Γ x t := by
  simp [nonlinearReducedSol_def]
/-- Explicit value of `nonlinearReducedSol` on its regular positive domain. -/
theorem nonlinearReducedSol_of_pos {n : ℕ} {k ν : ℝ} {f₀ Γ : ℝ → ℝ} {x t : ℝ} (hn : 1 ≤ n)
    (hf₀ : 0 < f₀ (x - ν * t))
    (hD : 0 < (f₀ (x - ν * t) ^ n)⁻¹ - (n : ℝ) * k * ((x - ν * t) * t + (ν / 2) * t ^ 2 - Γ t)) :
    nonlinearReducedSol n k ν f₀ Γ x t = ((f₀ (x - ν * t) ^ n)⁻¹ -
      (n : ℝ) * k * ((x - ν * t) * t + (ν / 2) * t ^ 2 - Γ t)) ^ (-(n : ℝ)⁻¹) := by
  rw [nonlinearReducedSol_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hf₀, hD⟩ h]
/-- Positivity of `nonlinearReducedSol` on its regular positive domain. -/
theorem nonlinearReducedSol_pos_of_pos {n : ℕ} {k ν : ℝ} {f₀ Γ : ℝ → ℝ} {x t : ℝ} (hn : 1 ≤ n)
    (hf₀ : 0 < f₀ (x - ν * t))
    (hD : 0 < (f₀ (x - ν * t) ^ n)⁻¹ - (n : ℝ) * k * ((x - ν * t) * t + (ν / 2) * t ^ 2 - Γ t)) :
    0 < nonlinearReducedSol n k ν f₀ Γ x t := by
  rw [nonlinearReducedSol_of_pos hn hf₀ hD]; exact Real.rpow_pos_of_pos hD _
/-- Power inversion identity `f(x, t) ^ (-n) = f₀(x - νt) ^ (-n) - n * k * (...)`. -/
theorem nonlinearReducedSol_inv_pow {n : ℕ} {k ν : ℝ} {f₀ Γ : ℝ → ℝ} {x t : ℝ} (hn : 1 ≤ n)
    (hf₀ : 0 < f₀ (x - ν * t))
    (hD : 0 < (f₀ (x - ν * t) ^ n)⁻¹ - (n : ℝ) * k * ((x - ν * t) * t + (ν / 2) * t ^ 2 - Γ t)) :
    (nonlinearReducedSol n k ν f₀ Γ x t ^ n)⁻¹ =
      (f₀ (x - ν * t) ^ n)⁻¹ - (n : ℝ) * k * ((x - ν * t) * t + (ν / 2) * t ^ 2 - Γ t) := by
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [nonlinearReducedSol_of_pos hn hf₀ hD, ← Real.rpow_natCast (_ ^ (-(n : ℝ)⁻¹)) n,
    ← Real.rpow_mul hD.le, show -(n : ℝ)⁻¹ * (n : ℝ) = -1 by field_simp [hn_pos],
    Real.rpow_neg_one, inv_inv]
/-- `Real.rpow` form of the power inversion identity. -/
theorem nonlinearReducedSol_rpow_neg {n : ℕ} {k ν : ℝ} {f₀ Γ : ℝ → ℝ} {x t : ℝ} (hn : 1 ≤ n)
    (hf₀ : 0 < f₀ (x - ν * t))
    (hD : 0 < (f₀ (x - ν * t) ^ n)⁻¹ - (n : ℝ) * k * ((x - ν * t) * t + (ν / 2) * t ^ 2 - Γ t)) :
    nonlinearReducedSol n k ν f₀ Γ x t ^ (-(n : ℝ)) =
      f₀ (x - ν * t) ^ (-(n : ℝ)) - (n : ℝ) * k * ((x - ν * t) * t + (ν / 2) * t ^ 2 - Γ t) := by
  rw [Real.rpow_neg (nonlinearReducedSol_pos_of_pos hn hf₀ hD).le, Real.rpow_natCast,
    nonlinearReducedSol_inv_pow hn hf₀ hD, Real.rpow_neg hf₀.le, Real.rpow_natCast]
private theorem hasDerivAt_inv_pow_comp {n : ℕ} (hn : 1 ≤ n) {f₀ : ℝ → ℝ} (u : ℝ → ℝ)
    {p u' : ℝ} (hf₀_pos : 0 < f₀ (u p)) (hf₀ : DifferentiableAt ℝ f₀ (u p))
    (hu : HasDerivAt u u' p) : HasDerivAt (fun q : ℝ ↦ (f₀ (u q) ^ n)⁻¹)
      (-((n : ℝ) * deriv f₀ (u p) * u') / f₀ (u p) ^ (n + 1)) p := by
  refine (((hf₀.hasDerivAt.comp p hu).pow n).inv (pow_ne_zero n hf₀_pos.ne')).congr_deriv ?_
  dsimp only [Function.comp_def, Pi.pow_apply]
  rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero n hf₀_pos.ne'))
    (pow_ne_zero (n + 1) hf₀_pos.ne'), show -((n : ℝ) * f₀ (u p) ^ (n - 1) *
    (deriv f₀ (u p) * u')) * f₀ (u p) ^ (n + 1) = -((n : ℝ) * deriv f₀ (u p) * u') *
      (f₀ (u p) ^ (n - 1) * f₀ (u p) ^ (n + 1)) by ring, ← pow_add, ← pow_mul,
    show n - 1 + (n + 1) = n * 2 by omega]
/-- On its regular positive domain, `nonlinearReducedSol` solves the nonlinear reduced PDE. -/
theorem nonlinearReducedSol_pde {n : ℕ} (k ν : ℝ) {f₀ Γ : ℝ → ℝ} {x t γ : ℝ} (hn : 1 ≤ n)
    (hf₀_pos : 0 < f₀ (x - ν * t)) (hD_pos : 0 < (f₀ (x - ν * t) ^ n)⁻¹ -
      (n : ℝ) * k * ((x - ν * t) * t + (ν / 2) * t ^ 2 - Γ t))
    (hf₀ : DifferentiableAt ℝ f₀ (x - ν * t)) (hΓ : HasDerivAt Γ γ t) :
    DifferentiableAt ℝ (fun s : ℝ ↦ nonlinearReducedSol n k ν f₀ Γ x s) t ∧
    DifferentiableAt ℝ (fun y : ℝ ↦ nonlinearReducedSol n k ν f₀ Γ y t) x ∧
    deriv (fun s : ℝ ↦ nonlinearReducedSol n k ν f₀ Γ x s) t +
        ν * deriv (fun y : ℝ ↦ nonlinearReducedSol n k ν f₀ Γ y t) x =
      k * (x - γ) * nonlinearReducedSol n k ν f₀ Γ x t ^ (n + 1) := by
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  let D : ℝ → ℝ → ℝ := fun y s ↦ (f₀ (y - ν * s) ^ n)⁻¹ -
    (n : ℝ) * k * ((y - ν * s) * s + (ν / 2) * s ^ 2 - Γ s)
  have hu_t := hd_sub_lin x ν t
  have hu_x : HasDerivAt (fun y : ℝ ↦ y - ν * t) 1 x := (hasDerivAt_id' x).sub_const (ν * t)
  have ht_cf : ContinuousAt (fun s : ℝ ↦ f₀ (x - ν * s)) t :=
    ContinuousAt.comp (g := f₀) (f := fun s ↦ x - ν * s) hf₀.continuousAt hu_t.continuousAt
  have hx_cf : ContinuousAt (fun y : ℝ ↦ f₀ (y - ν * t)) x :=
    ContinuousAt.comp (g := f₀) (f := fun y ↦ y - ν * t) hf₀.continuousAt hu_x.continuousAt
  have hΓ_c : ContinuousAt Γ t := hΓ.continuousAt
  have h_loc_t : (fun s ↦ nonlinearReducedSol n k ν f₀ Γ x s) =ᶠ[𝓝 t]
      fun s ↦ D x s ^ (-(n : ℝ)⁻¹) := by
    have ht_cD : ContinuousAt (fun s ↦ D x s) t :=
      ((ht_cf.pow n).inv₀ (pow_ne_zero n hf₀_pos.ne')).sub (by fun_prop)
    filter_upwards [ht_cf.eventually (isOpen_Ioi.mem_nhds hf₀_pos),
      ht_cD.eventually (isOpen_Ioi.mem_nhds hD_pos)] with s h1 h2
    simp [nonlinearReducedSol_def, hn0, D, h1, h2]
  have h_loc_x : (fun y ↦ nonlinearReducedSol n k ν f₀ Γ y t) =ᶠ[𝓝 x]
      fun y ↦ D y t ^ (-(n : ℝ)⁻¹) := by
    have hx_cD : ContinuousAt (fun y ↦ D y t) x :=
      ((hx_cf.pow n).inv₀ (pow_ne_zero n hf₀_pos.ne')).sub (by fun_prop)
    filter_upwards [hx_cf.eventually (isOpen_Ioi.mem_nhds hf₀_pos),
      hx_cD.eventually (isOpen_Ioi.mem_nhds hD_pos)] with y h1 h2
    simp [nonlinearReducedSol_def, hn0, D, h1, h2]
  have ht_D : HasDerivAt (fun s ↦ D x s) ((n : ℝ) * ν * deriv f₀ (x - ν * t) /
      f₀ (x - ν * t) ^ (n + 1) - (n : ℝ) * k * (x - ν * t - γ)) t := by
    have hpoly : HasDerivAt (fun s ↦ (n : ℝ) * k * ((x - ν * s) * s + (ν / 2) * s ^ 2 - Γ s))
        ((n : ℝ) * k * (x - ν * t - γ)) t :=
      (((hd_quad_drift x ν t).sub hΓ).const_mul ((n : ℝ) * k)).congr_deriv (by ring)
    exact ((hasDerivAt_inv_pow_comp hn (fun s ↦ x - ν * s) hf₀_pos hf₀ hu_t).sub hpoly
      ).congr_deriv (by ring)
  have hx_D : HasDerivAt (fun y ↦ D y t) (-(n : ℝ) * deriv f₀ (x - ν * t) /
      f₀ (x - ν * t) ^ (n + 1) - (n : ℝ) * k * t) x := by
    have hpoly : HasDerivAt (fun y ↦ (n : ℝ) * k * ((y - ν * t) * t + (ν / 2) * t ^ 2 - Γ t))
        ((n : ℝ) * k * t) x := ((((hu_x.mul_const t).add_const ((ν / 2) * t ^ 2)).sub_const
      (Γ t)).const_mul ((n : ℝ) * k)).congr_deriv (by ring)
    exact ((hasDerivAt_inv_pow_comp hn (fun y ↦ y - ν * t) hf₀_pos hf₀ hu_x).sub hpoly
      ).congr_deriv (by ring)
  have ht_r := (ht_D.rpow_const (Or.inl hD_pos.ne')).congr_of_eventuallyEq h_loc_t
  have hx_r := (hx_D.rpow_const (Or.inl hD_pos.ne')).congr_of_eventuallyEq h_loc_x
  refine ⟨ht_r.differentiableAt, hx_r.differentiableAt, ?_⟩
  rw [ht_r.deriv, hx_r.deriv, show D x t ^ (-(n : ℝ)⁻¹ - 1) =
    nonlinearReducedSol n k ν f₀ Γ x t ^ (n + 1) by
      rw [nonlinearReducedSol_of_pos hn hf₀_pos hD_pos,
        ← Real.rpow_natCast (_ ^ (-(n : ℝ)⁻¹)) (n + 1), ← Real.rpow_mul hD_pos.le]
      congr 1; push_cast; field_simp [hn_pos]; ring]
  field_simp [hn_pos]; ring
/-- Normalization condition via the change of variables `z = x - ν * t`. -/
theorem integral_nonlinearReducedSol_eq_shifted (n : ℕ) (k ν : ℝ) (f₀ Γ : ℝ → ℝ) (t : ℝ) :
    ∫ x : ℝ, nonlinearReducedSol n k ν f₀ Γ x t =
      ∫ z : ℝ, nonlinearReducedSol n k ν f₀ Γ (z + ν * t) t := by
  rw [← integral_sub_right_eq_self (fun z ↦ nonlinearReducedSol n k ν f₀ Γ (z + ν * t) t) (ν * t)]
  congr 1; ext x; rw [sub_add_cancel]
/-- Explicit normalization integral identity when `1 ≤ n` and the denominator is positive. -/
theorem integral_nonlinearReducedSol_iff {n : ℕ} {k ν : ℝ} {f₀ Γ : ℝ → ℝ} {t : ℝ} (hn : 1 ≤ n)
    (h_pos : ∀ z : ℝ, 0 < f₀ z ∧ 0 < (f₀ z ^ n)⁻¹ - (n : ℝ) * k *
      (z * t + (ν / 2) * t ^ 2 - Γ t)) :
    (∫ x : ℝ, nonlinearReducedSol n k ν f₀ Γ x t = 1) ↔ ∫ z : ℝ, (((f₀ z ^ n)⁻¹ -
      (n : ℝ) * k * (z * t + (ν / 2) * t ^ 2 - Γ t)) ^ ((n : ℝ)⁻¹))⁻¹ = 1 := by
  rw [show (fun x ↦ nonlinearReducedSol n k ν f₀ Γ x t) = fun x ↦ (((f₀ (x - ν * t) ^ n)⁻¹ -
      (n : ℝ) * k * ((x - ν * t) * t + (ν / 2) * t ^ 2 - Γ t)) ^ ((n : ℝ)⁻¹))⁻¹ by
      ext x; have hzx := h_pos (x - ν * t)
      rw [nonlinearReducedSol_of_pos hn hzx.1 hzx.2, Real.rpow_neg hzx.2.le],
    integral_sub_right_eq_self (fun z ↦ (((f₀ z ^ n)⁻¹ -
      (n : ℝ) * k * (z * t + (ν / 2) * t ^ 2 - Γ t)) ^ ((n : ℝ)⁻¹))⁻¹) _]

end NonlinearReducedModel

section CauchyQuadraticCase

/-- Positivity of the quadratic discriminant under the Cauchy-Lorentz consistency relation. -/
theorem cauchy_quad_disc_pos_of_eq {k ν α X t : ℝ} (hα : 0 < α) (Γ : ℝ → ℝ)
    (hΓ : X * t + (ν / 2) * t ^ 2 - Γ t = -(k * t ^ 2) / (4 * π * α)) :
    (-k * t) ^ 2 < 4 * (π * α) * (π / α - k * (X * t + (ν / 2) * t ^ 2 - Γ t)) ∧
    4 * (π * α) * (π / α - k * (X * t + (ν / 2) * t ^ 2 - Γ t)) - (-k * t) ^ 2 = 4 * π ^ 2 := by
  rw [hΓ]; have h_id : 4 * (π * α) * (π / α - k * (-(k * t ^ 2) / (4 * π * α))) -
    (-k * t) ^ 2 = 4 * π ^ 2 := by field_simp [hα.ne', Real.pi_ne_zero]; ring
  exact ⟨by linarith [show 0 < 4 * π ^ 2 by positivity], h_id⟩
/-- Quadratic normalization equivalence via `integral_inv_quadratic`. -/
theorem cauchy_quad_norm_iff {k ν α X t : ℝ} (hα : 0 < α) (hk : k ≠ 0) (Γ : ℝ → ℝ)
    (hdisc : (-k * t) ^ 2 < 4 * (π * α) * (π / α - k * (X * t + (ν / 2) * t ^ 2 - Γ t))) :
    (∫ z : ℝ, (π * α * z ^ 2 + (-k * t) * z +
      (π / α - k * (X * t + (ν / 2) * t ^ 2 - Γ t)))⁻¹ = 1) ↔
      X * t + (ν / 2) * t ^ 2 - Γ t = -(k * t ^ 2) / (4 * π * α) := by
  rw [integral_inv_quadratic (mul_pos Real.pi_pos hα) hdisc]
  set D := 4 * (π * α) * (π / α - k * (X * t + (ν / 2) * t ^ 2 - Γ t)) - (-k * t) ^ 2
  have hD : 0 < D := sub_pos.mpr hdisc
  refine ⟨fun h ↦ ?_, fun hΓ ↦ ?_⟩
  · have hsqrt : √D = 2 * π := by
      have h1 := congrArg (· * √D) h
      rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hD).ne', one_mul] at h1; exact h1.symm
    have hD_eq : D = 4 * π ^ 2 := by rw [← Real.sq_sqrt hD.le, hsqrt]; ring
    have hD_def : D = 4 * π ^ 2 - (4 * π * α * k * (X * t + (ν / 2) * t ^ 2 - Γ t) +
      k ^ 2 * t ^ 2) := by dsimp [D]; field_simp [hα.ne']; ring
    have h_lin : 4 * π * α * k * (X * t + (ν / 2) * t ^ 2 - Γ t) = -k * (k * t ^ 2) := by linarith
    exact (eq_div_iff (by positivity)).mpr (mul_left_cancel₀ hk (by linarith))
  · dsimp [D]; rw [(cauchy_quad_disc_pos_of_eq hα Γ hΓ).2,
      show (4 * π ^ 2 : ℝ) = (2 * π) ^ 2 by ring, Real.sqrt_sq (by positivity),
      div_self (by positivity)]
/-- Equivalence of unit normalization for Cauchy-Lorentz data with the `Γ` relation. -/
theorem integral_nonlinearReducedSol_cauchy_iff {k ν α X t : ℝ} (hα : 0 < α) (hk : k ≠ 0)
    (Γ : ℝ → ℝ) (hdisc : (-k * t) ^ 2 < 4 * (π * α) *
      (π / α - k * (X * t + (ν / 2) * t ^ 2 - Γ t))) :
    (∫ x : ℝ, nonlinearReducedSol 1 k ν (cauchyDensity α X) Γ x t = 1) ↔
      X * t + (ν / 2) * t ^ 2 - Γ t = -(k * t ^ 2) / (4 * π * α) := by
  let q : ℝ → ℝ := fun u ↦
    π * α * u ^ 2 + (-k * t) * u + (π / α - k * (X * t + (ν / 2) * t ^ 2 - Γ t))
  have h_quad_pos : ∀ u : ℝ, 0 < q u := fun u ↦ by
    have hsq : 0 < (2 * (π * α) * u + (-k * t)) ^ 2 + (4 * (π * α) * (π / α - k *
        (X * t + (ν / 2) * t ^ 2 - Γ t)) - (-k * t) ^ 2) := by
      linarith [sq_nonneg (2 * (π * α) * u + (-k * t)), sub_pos.mpr hdisc]
    nlinarith [show 4 * (π * α) * q u = (2 * (π * α) * u + (-k * t)) ^ 2 + (4 * (π * α) *
      (π / α - k * (X * t + (ν / 2) * t ^ 2 - Γ t)) - (-k * t) ^ 2) by dsimp [q]; ring,
      show 0 < 4 * (π * α) by positivity]
  have h_id : ∀ z : ℝ, (cauchyDensity α X z ^ 1)⁻¹ - ((1 : ℕ) : ℝ) * k *
      (z * t + (ν / 2) * t ^ 2 - Γ t) = q (z - X) := fun z ↦ by
    rw [pow_one, Nat.cast_one, one_mul, cauchyDensity_def]; dsimp [q]
    field_simp [hα.ne', Real.pi_ne_zero]; ring
  rw [integral_nonlinearReducedSol_iff le_rfl
    fun z ↦ ⟨cauchyDensity_pos hα X z, h_id z ▸ h_quad_pos (z - X)⟩]
  simp only [Nat.cast_one, inv_one, Real.rpow_one]
  rw [show (fun z ↦ ((cauchyDensity α X z ^ 1)⁻¹ - 1 * k * (z * t + (ν / 2) * t ^ 2 - Γ t))⁻¹) =
      fun z ↦ (q (z - X))⁻¹ by ext z; simpa [Nat.cast_one] using congrArg Inv.inv (h_id z),
    integral_sub_right_eq_self (fun u ↦ (q u)⁻¹) X]
  exact cauchy_quad_norm_iff hα hk Γ hdisc
/-- Cauchy-Lorentz traveling-wave solution for `n = 1`. -/
@[nolint defsWithUnderscore]
noncomputable def cauchyTravelSol (k ν α X x t : ℝ) : ℝ :=
  cauchyDensity α (X + (ν + k / (2 * π * α)) * t) x
/-- Unfolding lemma for `cauchyTravelSol`. -/
theorem cauchyTravelSol_def (k ν α X x t : ℝ) :
    cauchyTravelSol k ν α X x t = cauchyDensity α (X + (ν + k / (2 * π * α)) * t) x := by rfl
/-- Identification of `nonlinearReducedSol 1` with `cauchyTravelSol`. -/
theorem nonlinearReducedSol_cauchy_eq_cauchyTravelSol {k ν α X t : ℝ} (hα : 0 < α) (Γ : ℝ → ℝ)
    (hΓ : X * t + (ν / 2) * t ^ 2 - Γ t = -(k * t ^ 2) / (4 * π * α)) (x : ℝ) :
    nonlinearReducedSol 1 k ν (cauchyDensity α X) Γ x t = cauchyTravelSol k ν α X x t := by
  have hD_eq : (cauchyDensity α X (x - ν * t) ^ 1)⁻¹ - ((1 : ℕ) : ℝ) * k *
      ((x - ν * t) * t + (ν / 2) * t ^ 2 - Γ t) = (cauchyTravelSol k ν α X x t)⁻¹ := by
    rw [pow_one, Nat.cast_one, one_mul, cauchyTravelSol_def, cauchyDensity_def, cauchyDensity_def,
      show (x - ν * t) * t + (ν / 2) * t ^ 2 - Γ t = (x - ν * t - X) * t + (X * t +
        (ν / 2) * t ^ 2 - Γ t) by ring, hΓ]; field_simp [hα.ne', Real.pi_ne_zero]; ring
  rw [nonlinearReducedSol_of_pos le_rfl (cauchyDensity_pos hα X _)
    (by rw [hD_eq, inv_pos, cauchyTravelSol_def]; exact cauchyDensity_pos hα _ x), hD_eq]
  simp only [Nat.cast_one, inv_one, Real.rpow_neg_one, inv_inv]
/-- Unit normalization for `cauchyTravelSol`. -/
theorem integral_cauchyTravelSol (k ν : ℝ) {α : ℝ} (hα : 0 < α) (X t : ℝ) :
    ∫ x : ℝ, cauchyTravelSol k ν α X x t = 1 := by
  simpa [cauchyTravelSol_def] using integral_cauchyDensity hα (X + (ν + k / (2 * π * α)) * t)
/-- Exact evaluation of `nonlinearGamma 1` for `cauchyTravelSol`. -/
theorem nonlinearGamma_one_cauchyTravelSol (k ν : ℝ) {α : ℝ} (hα : 0 < α) (X t : ℝ) :
    nonlinearGamma 1 (fun z : ℝ ↦ cauchyTravelSol k ν α X z t) =
      X + (ν + k / (2 * π * α)) * t := by
  let C := X + (ν + k / (2 * π * α)) * t
  have h_eq : ∀ z : ℝ, cauchyTravelSol k ν α X z t = cauchyDensity α C z :=
    fun z ↦ cauchyTravelSol_def k ν α X z t
  rw [nonlinearGamma_def, show (1 + 1 : ℕ) = 2 by rfl]
  simp only [h_eq, integral_mul_cauchyDensity_sq hα C, integral_cauchyDensity_sq hα C]
  exact mul_div_cancel_right₀ C (by positivity)
/-- Pointwise quadratic PDE verification for `cauchyTravelSol` on all of `ℝ × ℝ`. -/
theorem cauchyTravelSol_pde (k ν : ℝ) {α : ℝ} (hα : 0 < α) (X x t : ℝ) :
    DifferentiableAt ℝ (fun s : ℝ ↦ cauchyTravelSol k ν α X x s) t ∧
    DifferentiableAt ℝ (fun y : ℝ ↦ cauchyTravelSol k ν α X y t) x ∧
    deriv (fun s : ℝ ↦ cauchyTravelSol k ν α X x s) t =
      k * (x - nonlinearGamma 1 (fun z : ℝ ↦ cauchyTravelSol k ν α X z t)) *
        cauchyTravelSol k ν α X x t ^ 2 -
        ν * deriv (fun y : ℝ ↦ cauchyTravelSol k ν α X y t) x := by
  let v := ν + k / (2 * π * α)
  have hg_deriv : ∀ u : ℝ,
      HasDerivAt (cauchyProfile α) (-2 * α * π * u * cauchyProfile α u ^ 2) u := fun u ↦ by
    have hden_pos : 0 < π * (α ^ 2 * u ^ 2 + 1) := by positivity
    exact ((hasDerivAt_const u α).div ((((hasDerivAt_pow 2 u).const_mul (α ^ 2)).add_const
      1).const_mul π) hden_pos.ne').congr_deriv
      (by simp only [cauchyProfile, Nat.reduceSub, pow_one]; field_simp [hden_pos.ne']; ring)
  have h_eq_t : (fun s ↦ cauchyTravelSol k ν α X x s) = fun s ↦ cauchyProfile α (x - X - v * s) :=
    funext fun s ↦ by rw [cauchyTravelSol_def, cauchyDensity_def, cauchyProfile]; dsimp [v]; ring_nf
  have h_eq_x : (fun y ↦ cauchyTravelSol k ν α X y t) = fun y ↦ cauchyProfile α (y - X - v * t) :=
    funext fun y ↦ by rw [cauchyTravelSol_def, cauchyDensity_def, cauchyProfile]; dsimp [v]; ring_nf
  have ht_d := (hg_deriv (x - X - v * t)).comp t (hd_sub_lin (x - X) v t)
  have hx_d := (hg_deriv (x - X - v * t)).comp x (((hasDerivAt_id' x).sub_const X).sub_const
    (v * t))
  dsimp only [Function.comp_def] at ht_d hx_d
  rw [h_eq_t, h_eq_x]; refine ⟨ht_d.differentiableAt, hx_d.differentiableAt, ?_⟩
  rw [ht_d.deriv, hx_d.deriv, ← h_eq_x, nonlinearGamma_one_cauchyTravelSol k ν hα X t,
    show cauchyTravelSol k ν α X x t = cauchyProfile α (x - X - v * t) from congrFun h_eq_t t]
  dsimp [v]; field_simp [hα.ne', Real.pi_ne_zero]; ring
/-- `cauchyTravelSol` solves the full system with `n = 1`, `ζ = 0` on `ℝ`. -/
theorem cauchyTravelSol_isNonlinearAutocatalysisSol (k ν : ℝ) {α : ℝ} (hα : 0 < α) (X : ℝ) :
    isNonlinearAutocatalysisSol 1 k ν 0 (cauchyTravelSol k ν α X) Set.univ := by
  refine ⟨fun t _ ↦ ?_, fun t _ ↦ integral_cauchyTravelSol k ν hα X t⟩
  let C := X + (ν + k / (2 * π * α)) * t
  have h_slice : ∀ z : ℝ, cauchyTravelSol k ν α X z t = cauchyDensity α C z :=
    fun z ↦ cauchyTravelSol_def k ν α X z t
  have h_int1 : Integrable (fun z : ℝ ↦ cauchyTravelSol k ν α X z t ^ (1 + 1)) := by
    have h_eq : (fun z : ℝ ↦ cauchyTravelSol k ν α X z t ^ (1 + 1)) =
        fun z : ℝ ↦ (α / π) ^ 2 * (1 + (α * (z - C)) ^ 2)⁻¹ ^ 2 := by
      ext z; rw [show (1 + 1 : ℕ) = 2 by rfl, h_slice z, cauchyDensity_def]
      field_simp [(by positivity : 0 < α ^ 2 * (z - C) ^ 2 + 1).ne', Real.pi_ne_zero]; ring
    rw [h_eq]
    exact ((integrable_inv_one_add_sq_sq.comp_mul_left' hα.ne').comp_sub_right C).const_mul _
  have h_int2 : Integrable (fun z : ℝ ↦ z * cauchyTravelSol k ν α X z t ^ (1 + 1)) := by
    rw [show (1 + 1 : ℕ) = 2 by rfl]
    simpa only [h_slice] using integrable_mul_cauchyDensity_sq hα C
  have h_den : ∫ z : ℝ, cauchyTravelSol k ν α X z t ^ (1 + 1) ≠ 0 := by
    rw [show (1 + 1 : ℕ) = 2 by rfl]
    simp only [h_slice, integral_cauchyDensity_sq hα C]
    positivity
  refine ⟨h_int1, h_int2, h_den, fun x ↦ ?_⟩
  have hpde := cauchyTravelSol_pde k ν hα X x t
  refine ⟨hpde.1, hpde.2.1, fun h0 ↦ absurd rfl h0, ?_⟩; rw [hpde.2.2, zero_mul, add_zero]
/-- Advancing-wave property for `cauchyTravelSol` even when `-(k / (2 * π * α)) < ν`. -/
theorem cauchyTravelSol_advancing {k ν α : ℝ} (X : ℝ) (hν : -(k / (2 * π * α)) < ν) :
    0 < ν + k / (2 * π * α) ∧ StrictMono (fun t : ℝ ↦ X + (ν + k / (2 * π * α)) * t) ∧
    ∀ x t : ℝ, cauchyTravelSol k ν α X x t =
      cauchyDensity α X (x - (ν + k / (2 * π * α)) * t) := by
  refine ⟨by linarith, fun t₁ t₂ hlt ↦ by nlinarith, fun x t ↦ ?_⟩
  simp only [cauchyTravelSol_def, cauchyDensity_def]; congr 4; ring
/-- Existence of a negative-drift advancing Cauchy-Lorentz wave (`-(k / (2πα)) < ν < 0`). -/
theorem cauchyTravelSol_advancing_neg_drift_exists {k α : ℝ} (hk : 0 < k) (hα : 0 < α) :
    ∃ ν : ℝ, ν < 0 ∧ -(k / (2 * π * α)) < ν ∧ 0 < ν + k / (2 * π * α) :=
  neg_drift_mid_exists (by positivity)
/-- Vanishing of the Cauchy-Lorentz excess drift velocity `k / (2πα) → 0` as `α → +∞`. -/
theorem tendsto_cauchy_excess_speed_atTop (k ν : ℝ) :
    Tendsto (fun α : ℝ ↦ k / (2 * π * α)) atTop (𝓝 0) ∧
    Tendsto (fun α : ℝ ↦ ν + k / (2 * π * α)) atTop (𝓝 ν) := by
  have h1 : Tendsto (fun α : ℝ ↦ k / (2 * π * α)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      tendsto_inv_atTop_zero.const_mul (k / (2 * π))
  exact ⟨h1, by simpa using tendsto_const_nhds.add h1⟩

end CauchyQuadraticCase

section QuadraticRectangularCase

private theorem quadRectCenter_sub_left {k a₁ a₂ t : ℝ} (hk : 0 < k) (ht : 0 < t) :
    quadRectCenter k a₁ a₂ t - a₁ = (a₂ - a₁) / (1 - Real.exp (-k * t)) := by
  dsimp [quadRectCenter]; set e := Real.exp (-k * t)
  have h1e : 1 - e ≠ 0 := (one_sub_exp_neg_mul_pos hk ht).ne'
  field_simp [h1e]; ring
private theorem quadRectCenter_sub_right {k a₁ a₂ t : ℝ} (hk : 0 < k) (ht : 0 < t) :
    quadRectCenter k a₁ a₂ t - a₂ = (a₂ - a₁) * Real.exp (-k * t) / (1 - Real.exp (-k * t)) := by
  dsimp [quadRectCenter]; set e := Real.exp (-k * t)
  have h1e : 1 - e ≠ 0 := (one_sub_exp_neg_mul_pos hk ht).ne'
  field_simp [h1e]; ring
private theorem quadRectCenter_ratio {k a₁ a₂ t : ℝ} (ha : a₁ < a₂) (hk : 0 < k) (ht : 0 < t) :
    (quadRectCenter k a₁ a₂ t - a₁) / (quadRectCenter k a₁ a₂ t - a₂) = Real.exp (k * t) := by
  rw [quadRectCenter_sub_left hk ht, quadRectCenter_sub_right hk ht]
  rw [show Real.exp (k * t) = (Real.exp (-k * t))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
  set e := Real.exp (-k * t)
  have he_pos : e ≠ 0 := (Real.exp_pos (-k * t)).ne'
  have h1e : 1 - e ≠ 0 := (one_sub_exp_neg_mul_pos hk ht).ne'
  field_simp [(sub_pos.mpr ha).ne', h1e, he_pos]
/-- Strict positivity of the denominator in `quadRectSol` on `[a₁ + νt, a₂ + νt]`. -/
theorem quad_rect_denom_pos {k ν a₁ a₂ x t : ℝ} (ha : a₁ < a₂) (hk : 0 < k) (ht : 0 < t)
    (hx : x ∈ Set.Icc (a₁ + ν * t) (a₂ + ν * t)) :
    0 < (a₂ - a₁ * Real.exp (-k * t)) / (1 - Real.exp (-k * t)) - (x - ν * t) ∧
    0 < k * t * ((a₂ - a₁ * Real.exp (-k * t)) / (1 - Real.exp (-k * t)) - (x - ν * t)) := by
  have hexp_pos := Real.exp_pos (-k * t); have h1_e := one_sub_exp_neg_mul_pos hk ht
  have h_id : (a₂ - a₁ * Real.exp (-k * t)) / (1 - Real.exp (-k * t)) - (x - ν * t) =
      ((a₂ - (x - ν * t)) + ((x - ν * t) - a₁) * Real.exp (-k * t)) / (1 - Real.exp (-k * t)) := by
    set e := Real.exp (-k * t); have h1e' : 1 - e ≠ 0 := h1_e.ne'
    field_simp [h1e']; ring
  have h_sum_pos : 0 < (a₂ - (x - ν * t)) + ((x - ν * t) - a₁) * Real.exp (-k * t) := by
    rcases eq_or_lt_of_le (show 0 ≤ a₂ - (x - ν * t) by linarith [hx.2]) with h0 | hpos
    · linarith [mul_pos (by linarith [ha, h0] : 0 < (x - ν * t) - a₁) hexp_pos]
    · linarith [mul_nonneg (show 0 ≤ (x - ν * t) - a₁ by linarith [hx.1]) hexp_pos.le]
  have h_diff := h_id ▸ div_pos h_sum_pos h1_e; exact ⟨h_diff, mul_pos (mul_pos hk ht) h_diff⟩
/-- Exact logarithmic integration for `∫_{a₁}^{a₂} (w - g * z)⁻¹ dz = h⁻¹`. -/
theorem quad_rect_log_integral {a₁ a₂ g h w : ℝ} (ha : a₁ < a₂) (hg : 0 < g) (hh : 0 < h)
    (hw : g * a₂ < w) :
    ∫ z in a₁..a₂, (w - g * z)⁻¹ = g⁻¹ * Real.log ((w - g * a₁) / (w - g * a₂)) ∧
    ((∫ z in a₁..a₂, (w - g * z)⁻¹ = h⁻¹) ↔
      w = g * (a₂ - a₁ * Real.exp (-(g / h))) / (1 - Real.exp (-(g / h)))) := by
  have h_pos : ∀ z ∈ Set.uIcc a₁ a₂, 0 < w - g * z := fun z hz ↦ by
    rw [Set.uIcc_of_le ha.le, Set.mem_Icc] at hz; nlinarith [hz.2]
  have hw1 := h_pos a₁ Set.left_mem_uIcc; have hw2 := h_pos a₂ Set.right_mem_uIcc
  have h_eval : ∫ z in a₁..a₂, (w - g * z)⁻¹ = g⁻¹ * Real.log ((w - g * a₁) / (w - g * a₂)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz ↦ (((hd_sub_lin w g z).log
        (h_pos z hz).ne').const_mul (-g⁻¹)).congr_deriv (by field_simp [hg.ne', (h_pos z hz).ne']))
      (ii_inv_sub fun z hz ↦ (h_pos z hz).ne'), Real.log_div hw1.ne' hw2.ne']; ring
  refine ⟨h_eval, ?_⟩; rw [h_eval]; have hgh := div_pos hg hh
  have h1_e : 1 - Real.exp (-(g / h)) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hgh))).ne'
  refine ⟨fun heq ↦ ?_, fun hw_eq ↦ ?_⟩
  · have hlog : Real.log ((w - g * a₁) / (w - g * a₂)) = g / h := by
      have := congrArg (g * ·) heq; field_simp [hg.ne'] at this ⊢; linarith
    have hratio : w - g * a₁ = Real.exp (g / h) * (w - g * a₂) :=
      (div_eq_iff hw2.ne').mp (by rw [← hlog, Real.exp_log (div_pos hw1 hw2)])
    have h1 : Real.exp (g / h) - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hgh)).ne'
    rw [(eq_div_iff h1).mpr (by linarith : w * (Real.exp (g / h) - 1) =
      g * (a₂ * Real.exp (g / h) - a₁)), Real.exp_neg]
    field_simp [h1_e, h1, (Real.exp_pos (g / h)).ne']
  · rw [show (w - g * a₁) / (w - g * a₂) = Real.exp (g / h) from (div_eq_iff hw2.ne').mpr (by
      rw [hw_eq, show Real.exp (g / h) = (Real.exp (-(g / h)))⁻¹ by rw [← Real.exp_neg, neg_neg]]
      set e := Real.exp (-(g / h))
      have he_pos : e ≠ 0 := (Real.exp_pos (-(g / h))).ne'
      field_simp [hg.ne', h1_e, he_pos]; ring),
      Real.log_exp]; field_simp [hg.ne']
private theorem integral_inv_quadRectCenter {k a₁ a₂ t : ℝ} (ha : a₁ < a₂) (hk : 0 < k)
    (ht : 0 < t) : ∫ z in a₁..a₂, (quadRectCenter k a₁ a₂ t - z)⁻¹ = k * t := by
  have hw : 1 * a₂ < quadRectCenter k a₁ a₂ t := by
    rw [one_mul, ← sub_pos, quadRectCenter_sub_right hk ht]
    exact div_pos (mul_pos (sub_pos.mpr ha) (Real.exp_pos _)) (one_sub_exp_neg_mul_pos hk ht)
  simpa [quadRectCenter_ratio ha hk ht] using (quad_rect_log_integral ha one_pos one_pos hw).1
/-- Normalization condition equivalence for the quadratic rectangular problem. -/
theorem quad_rect_gamma_cond_iff {k ν a₁ a₂ t : ℝ} (ha : a₁ < a₂) (hk : 0 < k) (ht : 0 < t)
    (Γ : ℝ → ℝ) (hw : k * (a₂ - a₁)⁻¹ * t * a₂ < 1 - k * (a₂ - a₁)⁻¹ * ((ν / 2) * t ^ 2 - Γ t)) :
    ((a₂ - a₁)⁻¹ * ∫ z in a₁..a₂, ((1 - k * (a₂ - a₁)⁻¹ * ((ν / 2) * t ^ 2 - Γ t)) -
        k * (a₂ - a₁)⁻¹ * t * z)⁻¹ = 1) ↔ (ν / 2) * t ^ 2 - Γ t =
      (k * (a₂ - a₁)⁻¹)⁻¹ - t * (a₂ - a₁ * Real.exp (-k * t)) / (1 - Real.exp (-k * t)) := by
  let h := (a₂ - a₁)⁻¹; let g := k * h * t; let w := 1 - k * h * ((ν / 2) * t ^ 2 - Γ t)
  have hh := inv_pos.mpr (sub_pos.mpr ha); have hg := mul_pos (mul_pos hk hh) ht
  rw [show ((a₂ - a₁)⁻¹ * ∫ z in a₁..a₂, ((1 - k * (a₂ - a₁)⁻¹ * ((ν / 2) * t ^ 2 - Γ t)) -
        k * (a₂ - a₁)⁻¹ * t * z)⁻¹ = 1) ↔ ∫ z in a₁..a₂, (w - g * z)⁻¹ = h⁻¹ by
      refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, mul_inv_cancel₀ hh.ne']⟩
      rw [← mul_one h⁻¹, ← h0, ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul],
    (quad_rect_log_integral ha hg hh hw).2, show g / h = k * t by dsimp [g, h]; field_simp [hh.ne'],
    ← neg_mul]
  set e := Real.exp (-k * t); have h1_e : 1 - e ≠ 0 := (one_sub_exp_neg_mul_pos hk ht).ne'
  refine ⟨fun hw_eq ↦ ?_, fun hΓ ↦ ?_⟩
  · have hw' : 1 - k * h * ((ν / 2) * t ^ 2 - Γ t) = k * h * t * (a₂ - a₁ * e) / (1 - e) := hw_eq
    rw [(eq_div_iff (mul_pos hk hh).ne').mpr (by linarith : ((ν / 2) * t ^ 2 - Γ t) * (k * h) =
      1 - k * h * t * (a₂ - a₁ * e) / (1 - e))]; dsimp [h]
    field_simp [hk.ne', (sub_pos.mpr ha).ne', h1_e]
  · dsimp [w, g, h] at *; rw [hΓ]; field_simp [hk.ne', (sub_pos.mpr ha).ne', h1_e]; ring
/-- Exact quadratic-autocatalysis solution for rectangular initial data. -/
@[nolint defsWithUnderscore]
noncomputable def quadRectSol (k ν a₁ a₂ x t : ℝ) : ℝ :=
  (heaviside (a₂ - (x - ν * t)) - heaviside (a₁ - (x - ν * t))) /
    (k * t * ((a₂ - a₁ * Real.exp (-k * t)) / (1 - Real.exp (-k * t)) - (x - ν * t)))
/-- Unfolding lemma for `quadRectSol`. -/
theorem quadRectSol_def (k ν a₁ a₂ x t : ℝ) : quadRectSol k ν a₁ a₂ x t =
    (heaviside (a₂ - (x - ν * t)) - heaviside (a₁ - (x - ν * t))) /
      (k * t * ((a₂ - a₁ * Real.exp (-k * t)) / (1 - Real.exp (-k * t)) - (x - ν * t))) := by rfl
/-- Agreement of `nonlinearReducedSol 1` with `quadRectSol` under the log-integral relation. -/
theorem nonlinearReducedSol_rect_eq_quadRectSol {k ν a₁ a₂ t : ℝ} (ha : a₁ < a₂) (hk : 0 < k)
    (ht : 0 < t) (Γ : ℝ → ℝ) (hΓ : (ν / 2) * t ^ 2 - Γ t =
      (a₂ - a₁) / k - t * (a₂ - a₁ * Real.exp (-k * t)) / (1 - Real.exp (-k * t))) (x : ℝ) :
    nonlinearReducedSol 1 k ν (rectangularDensity a₁ a₂) Γ x t = quadRectSol k ν a₁ a₂ x t := by
  by_cases hx : x ∈ Set.Ico (a₁ + ν * t) (a₂ + ν * t)
  · have hf₀_val : rectangularDensity a₁ a₂ (x - ν * t) = (a₂ - a₁)⁻¹ := by
      rw [rectangularDensity_eq_indicator ha,
        Set.indicator_of_mem (Set.mem_Ico.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
    have hD_eq : (rectangularDensity a₁ a₂ (x - ν * t) ^ 1)⁻¹ - ((1 : ℕ) : ℝ) * k *
        ((x - ν * t) * t + (ν / 2) * t ^ 2 - Γ t) = k * t * ((a₂ - a₁ * Real.exp (-k * t)) /
        (1 - Real.exp (-k * t)) - (x - ν * t)) := by
      rw [pow_one, Nat.cast_one, one_mul, hf₀_val, inv_inv, add_sub_assoc, hΓ]
      field_simp [hk.ne']; ring
    rw [nonlinearReducedSol_of_pos le_rfl (hf₀_val ▸ inv_pos.mpr (sub_pos.mpr ha))
        (hD_eq ▸ (quad_rect_denom_pos ha hk ht (Set.Ico_subset_Icc_self hx)).2), hD_eq,
      Nat.cast_one, inv_one, Real.rpow_neg_one, quadRectSol_def,
      heaviside_of_pos (by linarith [hx.2]), heaviside_of_nonpos (by linarith [hx.1]),
      sub_zero, one_div]
  · have h_not : ¬ 0 < rectangularDensity a₁ a₂ (x - ν * t) := by
      rw [rectangularDensity_eq_indicator ha, Set.indicator_of_notMem
        (fun hm : x - ν * t ∈ Set.Ico a₁ a₂ ↦ hx ⟨by linarith [hm.1], by linarith [hm.2]⟩)]
      exact lt_irrefl 0
    simp only [nonlinearReducedSol_def, one_ne_zero, ↓reduceIte, h_not, false_and]
    rw [quadRectSol_def, heaviside_sub_heaviside_shift ha, Set.indicator_of_notMem hx, zero_div]
/-- Indicator representation of `quadRectSol` on `[a₁ + νt, a₂ + νt)`. -/
theorem quadRectSol_eq_indicator (k ν : ℝ) {a₁ a₂ : ℝ} (ha : a₁ < a₂) (x t : ℝ) :
    quadRectSol k ν a₁ a₂ x t = Set.indicator (Set.Ico (a₁ + ν * t) (a₂ + ν * t)) (fun y : ℝ ↦
      (k * t * ((a₂ - a₁ * Real.exp (-k * t)) / (1 - Real.exp (-k * t)) - (y - ν * t)))⁻¹) x := by
  rw [quadRectSol_def, heaviside_sub_heaviside_shift ha]
  by_cases hx : x ∈ Set.Ico (a₁ + ν * t) (a₂ + ν * t) <;> simp [hx]
private theorem quadRectSol_mem_eq {k ν a₁ a₂ x t : ℝ} (ha : a₁ < a₂)
    (hx : x ∈ Set.Ico (a₁ + ν * t) (a₂ + ν * t)) :
    quadRectSol k ν a₁ a₂ x t = (k * t * (quadRectCenter k a₁ a₂ t - (x - ν * t)))⁻¹ := by
  rw [quadRectSol_eq_indicator k ν ha x t, Set.indicator_of_mem hx]; simp only [quadRectCenter]
/-- Vanishing of `quadRectSol` outside `[a₁ + νt, a₂ + νt)`. -/
theorem quadRectSol_eq_zero_of_notMem (k ν : ℝ) {a₁ a₂ : ℝ} (ha : a₁ < a₂) {x t : ℝ}
    (hx : x ∉ Set.Ico (a₁ + ν * t) (a₂ + ν * t)) : quadRectSol k ν a₁ a₂ x t = 0 := by
  rw [quadRectSol_eq_indicator k ν ha x t, Set.indicator_of_notMem hx]
/-- Strict positivity of `quadRectSol` on `[a₁ + νt, a₂ + νt)`. -/
theorem quadRectSol_pos_of_mem {k ν a₁ a₂ x t : ℝ} (ha : a₁ < a₂) (hk : 0 < k) (ht : 0 < t)
    (hx : x ∈ Set.Ico (a₁ + ν * t) (a₂ + ν * t)) : 0 < quadRectSol k ν a₁ a₂ x t := by
  rw [quadRectSol_eq_indicator k ν ha x t, Set.indicator_of_mem hx, inv_pos]
  exact (quad_rect_denom_pos ha hk ht (Set.Ico_subset_Icc_self hx)).2
/-- Unit normalization for `quadRectSol`. -/
theorem integral_quadRectSol (k ν : ℝ) {a₁ a₂ t : ℝ} (ha : a₁ < a₂) (hk : 0 < k) (ht : 0 < t) :
    ∫ x : ℝ, quadRectSol k ν a₁ a₂ x t = 1 := by
  rw [integral_eq_intervalIntegral_shift (ν * t) ha.le (fun x ↦ quadRectSol k ν a₁ a₂ x t)
      (fun z ↦ (k * t)⁻¹ * (quadRectCenter k a₁ a₂ t - z)⁻¹)
      (fun x hx ↦ quadRectSol_eq_zero_of_notMem k ν ha hx)
      (fun x hx ↦ by rw [quadRectSol_mem_eq ha hx, mul_inv, mul_comm]),
    intervalIntegral.integral_const_mul, integral_inv_quadRectCenter ha hk ht,
    inv_mul_cancel₀ (mul_pos hk ht).ne']
/-- Exact `Γ(t)` function solving the quadratic rectangular normalization relation. -/
@[nolint defsWithUnderscore]
noncomputable def quadRectGamma (k ν a₁ a₂ t : ℝ) : ℝ :=
  (ν / 2) * t ^ 2 - (a₂ - a₁) / k + t * (a₂ - a₁ * Real.exp (-k * t)) / (1 - Real.exp (-k * t))
/-- Unfolding lemma for `quadRectGamma`. -/
theorem quadRectGamma_def (k ν a₁ a₂ t : ℝ) : quadRectGamma k ν a₁ a₂ t =
    (ν / 2) * t ^ 2 - (a₂ - a₁) / k +
      t * (a₂ - a₁ * Real.exp (-k * t)) / (1 - Real.exp (-k * t)) := by rfl
/-- Derivative of `quadRectGamma` for `0 < k`, `0 < t`. -/
theorem hasDerivAt_quadRectGamma (ν a₁ a₂ : ℝ) {k t : ℝ} (hk : 0 < k) (ht : 0 < t) :
    HasDerivAt (quadRectGamma k ν a₁ a₂) (ν * t + (a₂ - a₁ * Real.exp (-k * t)) /
      (1 - Real.exp (-k * t)) - (a₂ - a₁) * k * t * Real.exp (-k * t) /
      (1 - Real.exp (-k * t)) ^ 2) t := by
  let C : ℝ → ℝ := fun s ↦ (a₂ - a₁ * Real.exp (-k * s)) / (1 - Real.exp (-k * s))
  have h1_e : 1 - Real.exp (-k * t) ≠ 0 := (one_sub_exp_neg_mul_pos hk ht).ne'
  have hC_d : HasDerivAt C (-(a₂ - a₁) * k * Real.exp (-k * t) / (1 - Real.exp (-k * t)) ^ 2) t :=
    let he := hd_exp_lin (-k) t
    (((he.const_mul a₁).const_sub a₂).div (he.const_sub 1) h1_e).congr_deriv
      (by field_simp [h1_e]; ring)
  rw [show quadRectGamma k ν a₁ a₂ = fun s ↦ (ν / 2) * s ^ 2 - (a₂ - a₁) / k + s * C s by
    ext s; rw [quadRectGamma_def]; dsimp [C]; ring]
  exact ((((hasDerivAt_pow 2 t).const_mul (ν / 2)).sub_const ((a₂ - a₁) / k)).add
    ((hasDerivAt_id' t).mul hC_d)).congr_deriv (by dsimp [C]; norm_num; ring)
/-- Exact evaluation of `nonlinearGamma 1` for `quadRectSol`. -/
theorem nonlinearGamma_one_quadRectSol (ν : ℝ) {k a₁ a₂ t : ℝ} (ha : a₁ < a₂)
    (hk : 0 < k) (ht : 0 < t) :
    nonlinearGamma 1 (fun z : ℝ ↦ quadRectSol k ν a₁ a₂ z t) =
      ν * t + (a₂ - a₁ * Real.exp (-k * t)) / (1 - Real.exp (-k * t)) -
        (a₂ - a₁) * k * t * Real.exp (-k * t) / (1 - Real.exp (-k * t)) ^ 2 := by
  let C := quadRectCenter k a₁ a₂ t; have hkt := (mul_pos hk ht).ne'
  have h_pos : ∀ z ∈ Set.uIcc a₁ a₂, C - z ≠ 0 := fun z hz ↦ by
    rw [Set.uIcc_of_le ha.le] at hz; simpa [C, quadRectCenter] using
      (quad_rect_denom_pos (ν := 0) ha hk ht ⟨by linarith [hz.1], by linarith [hz.2]⟩).1.ne'
  have h_int_sq : ∫ z in a₁..a₂, (C - z)⁻¹ ^ 2 = (C - a₂)⁻¹ - (C - a₁)⁻¹ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz ↦ (((hasDerivAt_id' z).const_sub C
      ).inv (h_pos z hz)).congr_deriv (by rw [neg_neg, one_div, inv_pow])) (ii_inv_sub_sq h_pos)
  have h_den : ∫ x, quadRectSol k ν a₁ a₂ x t ^ 2 = (k * t)⁻¹ ^ 2 * ((C - a₂)⁻¹ - (C - a₁)⁻¹) := by
    rw [integral_eq_intervalIntegral_shift (ν * t) ha.le (fun x ↦ quadRectSol k ν a₁ a₂ x t ^ 2)
        (fun z ↦ (k * t)⁻¹ ^ 2 * (C - z)⁻¹ ^ 2)
        (fun x hx ↦ by rw [quadRectSol_eq_zero_of_notMem k ν ha hx]; ring)
        (fun x hx ↦ by rw [quadRectSol_mem_eq ha hx]; dsimp [C]; rw [mul_inv, mul_pow]),
      intervalIntegral.integral_const_mul, h_int_sq]
  have h_num : ∫ x, x * quadRectSol k ν a₁ a₂ x t ^ 2 =
      (k * t)⁻¹ ^ 2 * ((ν * t + C) * ((C - a₂)⁻¹ - (C - a₁)⁻¹) - k * t) := by
    have hi2 : IntervalIntegrable (fun u ↦ (C - u)⁻¹) volume a₁ a₂ := by
      simpa only [one_mul] using ii_inv_sub (w := C) (g := 1) (by simpa using h_pos)
    rw [integral_eq_intervalIntegral_shift (ν * t) ha.le (fun x ↦ x * quadRectSol k ν a₁ a₂ x t ^ 2)
        (fun u ↦ (k * t)⁻¹ ^ 2 * (((ν * t + C) * (C - u)⁻¹ ^ 2) - (C - u)⁻¹))
        (fun x hx ↦ by simp [quadRectSol_eq_zero_of_notMem k ν ha hx])
        (fun x hx ↦ by
          rw [quadRectSol_mem_eq ha hx]
          have hpos : C - (x - ν * t) ≠ 0 := by simpa [C, quadRectCenter] using
            (quad_rect_denom_pos ha hk ht (Set.Ico_subset_Icc_self hx)).1.ne'
          change x * (k * t * (C - (x - ν * t)))⁻¹ ^ 2 = _; field_simp [hkt, hpos]; ring),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        ((ii_inv_sub_sq h_pos).const_mul (ν * t + C)) hi2,
      intervalIntegral.integral_const_mul, h_int_sq, integral_inv_quadRectCenter ha hk ht]
  have h1_exp : 1 - Real.exp (-k * t) ≠ 0 := (one_sub_exp_neg_mul_pos hk ht).ne'
  have h_diff_inv : (C - a₂)⁻¹ - (C - a₁)⁻¹ =
      (1 - Real.exp (-k * t)) ^ 2 / ((a₂ - a₁) * Real.exp (-k * t)) := by
    rw [quadRectCenter_sub_left hk ht, quadRectCenter_sub_right hk ht]
    field_simp [(sub_pos.mpr ha).ne', h1_exp, (Real.exp_pos (-k * t)).ne']
  have h_diff_ne : (C - a₂)⁻¹ - (C - a₁)⁻¹ ≠ 0 := h_diff_inv ▸ div_ne_zero
    (pow_ne_zero 2 h1_exp) (mul_ne_zero (sub_pos.mpr ha).ne' (Real.exp_pos _).ne')
  rw [nonlinearGamma_def, show (1 + 1 : ℕ) = 2 by rfl, h_num, h_den,
    show ((k * t)⁻¹ ^ 2 * ((ν * t + C) * ((C - a₂)⁻¹ - (C - a₁)⁻¹) - k * t)) /
        ((k * t)⁻¹ ^ 2 * ((C - a₂)⁻¹ - (C - a₁)⁻¹)) =
      ν * t + C - (k * t) / ((C - a₂)⁻¹ - (C - a₁)⁻¹) by field_simp [hkt, h_diff_ne], h_diff_inv]
  dsimp [C, quadRectCenter]; field_simp [h1_exp]
/-- Consistency `nonlinearGamma 1 (quadRectSol k ν a₁ a₂ · t) = Γ'(t)` for `Γ = quadRectGamma`. -/
theorem hasDerivAt_quadRectGamma_eq_nonlinearGamma (ν : ℝ) {k a₁ a₂ t : ℝ} (ha : a₁ < a₂)
    (hk : 0 < k) (ht : 0 < t) : HasDerivAt (quadRectGamma k ν a₁ a₂)
      (nonlinearGamma 1 (fun z : ℝ ↦ quadRectSol k ν a₁ a₂ z t)) t := by
  rw [nonlinearGamma_one_quadRectSol ν ha hk ht]; exact hasDerivAt_quadRectGamma ν a₁ a₂ hk ht
private theorem quad_rect_D_eq {k ν a₁ a₂ y s : ℝ} (hk : k ≠ 0) :
    ((a₂ - a₁)⁻¹ ^ 1)⁻¹ - ((1 : ℕ) : ℝ) * k * ((y - ν * s) * s + (ν / 2) * s ^ 2 -
        quadRectGamma k ν a₁ a₂ s) =
      k * s * ((a₂ - a₁ * Real.exp (-k * s)) / (1 - Real.exp (-k * s)) - (y - ν * s)) := by
  rw [pow_one, Nat.cast_one, one_mul, inv_inv, quadRectGamma_def]; field_simp [hk]; ring
/-- `quadRectSol` solves the quadratic PDE on the open moving strip `a₁ + νt < x < a₂ + νt`. -/
theorem quadRectSol_pde {k ν a₁ a₂ x t : ℝ} (ha : a₁ < a₂) (hk : 0 < k) (ht : 0 < t)
    (hx_lo : a₁ + ν * t < x) (hx_hi : x < a₂ + ν * t) :
    DifferentiableAt ℝ (fun s : ℝ ↦ quadRectSol k ν a₁ a₂ x s) t ∧
    DifferentiableAt ℝ (fun y : ℝ ↦ quadRectSol k ν a₁ a₂ y t) x ∧
    deriv (fun s : ℝ ↦ quadRectSol k ν a₁ a₂ x s) t =
      k * (x - nonlinearGamma 1 (fun z : ℝ ↦ quadRectSol k ν a₁ a₂ z t)) *
        quadRectSol k ν a₁ a₂ x t ^ 2 - ν * deriv (fun y : ℝ ↦ quadRectSol k ν a₁ a₂ y t) x := by
  let f₀ : ℝ → ℝ := fun _ ↦ (a₂ - a₁)⁻¹; let Γ := quadRectGamma k ν a₁ a₂
  have hD_pos : ∀ y s : ℝ, 0 < s → y ∈ Set.Ico (a₁ + ν * s) (a₂ + ν * s) →
      0 < (f₀ (y - ν * s) ^ 1)⁻¹ - ((1 : ℕ) : ℝ) * k *
        ((y - ν * s) * s + (ν / 2) * s ^ 2 - Γ s) := fun y s hs0 hy ↦ by
    rw [show f₀ (y - ν * s) = (a₂ - a₁)⁻¹ from rfl, quad_rect_D_eq hk.ne']
    exact (quad_rect_denom_pos ha hk hs0 (Set.Ico_subset_Icc_self hy)).2
  have h_pt : ∀ y s : ℝ, 0 < s → y ∈ Set.Ico (a₁ + ν * s) (a₂ + ν * s) →
      quadRectSol k ν a₁ a₂ y s = nonlinearReducedSol 1 k ν f₀ Γ y s := fun y s hs0 hy ↦ by
    rw [nonlinearReducedSol_of_pos (f₀ := f₀) le_rfl (inv_pos.mpr (sub_pos.mpr ha))
      (hD_pos y s hs0 hy), show f₀ (y - ν * s) = (a₂ - a₁)⁻¹ from rfl, quad_rect_D_eq hk.ne',
      Nat.cast_one, inv_one, Real.rpow_neg_one, quadRectSol_mem_eq ha hy]; rfl
  have h_loc_t : (fun s ↦ quadRectSol k ν a₁ a₂ x s) =ᶠ[𝓝 t]
      fun s ↦ nonlinearReducedSol 1 k ν f₀ Γ x s := by
    filter_upwards [isOpen_Ioi.mem_nhds ht, eventually_mem_moving_Ico_t hx_lo hx_hi] with s h1 h2
    exact h_pt x s h1 h2
  have h_loc_x : (fun y ↦ quadRectSol k ν a₁ a₂ y t) =ᶠ[𝓝 x]
      fun y ↦ nonlinearReducedSol 1 k ν f₀ Γ y t := by
    filter_upwards [eventually_mem_moving_Ico_x hx_lo hx_hi] with y hy; exact h_pt y t ht hy
  have hpde := nonlinearReducedSol_pde k ν (n := 1) (f₀ := f₀) (Γ := Γ) (x := x) (t := t)
    le_rfl (inv_pos.mpr (sub_pos.mpr ha)) (hD_pos x t ht ⟨hx_lo.le, hx_hi⟩)
    (differentiableAt_const _) (hasDerivAt_quadRectGamma ν a₁ a₂ hk ht)
  have ht_d := hpde.1.hasDerivAt.congr_of_eventuallyEq h_loc_t
  have hx_d := hpde.2.1.hasDerivAt.congr_of_eventuallyEq h_loc_x
  refine ⟨ht_d.differentiableAt, hx_d.differentiableAt, ?_⟩
  rw [ht_d.deriv, hx_d.deriv, h_loc_t.eq_of_nhds, nonlinearGamma_one_quadRectSol ν ha hk ht]
  have hsum := hpde.2.2; rw [show (1 + 1 : ℕ) = 2 by rfl] at hsum; linarith
/-- Front-edge limit `(exp(kt) - 1) / (k t (a₂ - a₁))` for `quadRectSol` as `ε → 0+`. -/
theorem quadRectSol_front_tendsto {k ν a₁ a₂ t : ℝ} (ha : a₁ < a₂) (hk : 0 < k) (ht : 0 < t) :
    Tendsto (fun ε : ℝ ↦ quadRectSol k ν a₁ a₂ (a₂ + ν * t - ε) t) (𝓝[>] 0)
      (𝓝 ((Real.exp (k * t) - 1) / (k * t * (a₂ - a₁)))) := by
  let C := quadRectCenter k a₁ a₂ t
  have h_eq : (fun ε ↦ quadRectSol k ν a₁ a₂ (a₂ + ν * t - ε) t) =ᶠ[𝓝[>] 0]
      fun ε ↦ (k * t * (C - (a₂ - ε)))⁻¹ := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ha)] with ε hε
    rw [quadRectSol_mem_eq ha ⟨by linarith [hε.2], by linarith [hε.1]⟩]
    congr 1; simp only [C]; ring
  have hden_pos : 0 < k * t * (C - a₂) := by
    simpa [C, quadRectCenter] using (quad_rect_denom_pos ha hk ht ⟨by linarith, le_rfl⟩).2
  have h_lim : Tendsto (fun ε ↦ (k * t * (C - (a₂ - ε)))⁻¹) (𝓝[>] 0)
      (𝓝 ((k * t * (C - (a₂ - 0)))⁻¹)) := ((continuousAt_const.mul (continuousAt_const.sub
    (continuousAt_const.sub continuousAt_id))).inv₀ (by simpa using hden_pos.ne')).tendsto.mono_left
      nhdsWithin_le_nhds
  rw [tendsto_congr' h_eq]; convert h_lim using 2
  rw [sub_zero, show C = quadRectCenter k a₁ a₂ t from rfl, quadRectCenter_sub_right hk ht,
    show Real.exp (k * t) = (Real.exp (-k * t))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
  field_simp [(mul_pos hk ht).ne', (sub_pos.mpr ha).ne',
    (one_sub_exp_neg_mul_pos hk ht).ne', (Real.exp_pos (-k * t)).ne']
/-- Exponential growth rate `k` (independent of width `a₂ - a₁`) for `quadRectSol`. -/
theorem quadRectSol_front_growth_rate {k a₁ a₂ : ℝ} (ha : a₁ < a₂) (hk : 0 < k) :
    Tendsto (fun t : ℝ ↦ Real.log ((Real.exp (k * t) - 1) / (k * t * (a₂ - a₁))) / t)
      atTop (𝓝 k) ∧ Tendsto (fun t : ℝ ↦ ((Real.exp (k * t) - 1) / (k * t * (a₂ - a₁))) *
        (k * t * (a₂ - a₁)) / Real.exp (k * t)) atTop (𝓝 1) := by
  have h1_e := tendsto_one_sub_exp_neg_mul hk
  have h_eq1 : (fun t ↦ Real.log ((Real.exp (k * t) - 1) / (k * t * (a₂ - a₁))) / t) =ᶠ[atTop]
      fun t ↦ k + Real.log (1 - Real.exp (-k * t)) / t - Real.log (k * (a₂ - a₁)) / t -
        Real.log t / t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h1e := one_sub_exp_neg_mul_pos hk ht; have hka := mul_pos hk (sub_pos.mpr ha)
    rw [show (Real.exp (k * t) - 1) / (k * t * (a₂ - a₁)) = Real.exp (k * t) *
          (1 - Real.exp (-k * t)) / ((k * (a₂ - a₁)) * t) by
        rw [show Real.exp (k * t) - 1 = Real.exp (k * t) - Real.exp (k * t) * Real.exp (-k * t) by
          rw [rect_exp_mul_neg]]; ring,
      Real.log_div (mul_pos (Real.exp_pos _) h1e).ne' (mul_pos hka ht).ne',
      Real.log_mul (Real.exp_pos _).ne' h1e.ne', Real.log_exp, Real.log_mul hka.ne' ht.ne']
    field_simp [ht.ne']; ring
  have h_lim1 : Tendsto (fun t : ℝ ↦ k + Real.log (1 - Real.exp (-k * t)) / t -
      Real.log (k * (a₂ - a₁)) / t - Real.log t / t) atTop (𝓝 k) := by
    simpa [div_eq_mul_inv] using (((tendsto_const_nhds (x := k)).add
      (((Real.continuousAt_log one_ne_zero).tendsto.comp h1_e).mul tendsto_inv_atTop_zero)).sub
      (tendsto_inv_atTop_zero.const_mul (Real.log (k * (a₂ - a₁))))).sub
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h_eq2 : (fun t ↦ ((Real.exp (k * t) - 1) / (k * t * (a₂ - a₁))) *
        (k * t * (a₂ - a₁)) / Real.exp (k * t)) =ᶠ[atTop] fun t ↦ 1 - Real.exp (-k * t) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [div_mul_cancel₀ _ (mul_pos (mul_pos hk ht) (sub_pos.mpr ha)).ne', sub_div,
      div_self (Real.exp_pos _).ne', one_div, ← Real.exp_neg, neg_mul]
  exact ⟨(tendsto_congr' h_eq1).mpr h_lim1, (tendsto_congr' h_eq2).mpr h1_e⟩
/-- Exact rear-edge value `(1 - exp(-kt)) / (k t (a₂ - a₁))` for `quadRectSol`. -/
theorem quadRectSol_rear_edge {k ν a₁ a₂ t : ℝ} (ha : a₁ < a₂) (hk : 0 < k) (ht : 0 < t) :
    quadRectSol k ν a₁ a₂ (a₁ + ν * t) t = (1 - Real.exp (-k * t)) / (k * t * (a₂ - a₁)) := by
  rw [quadRectSol_mem_eq ha (Set.mem_Ico.mpr ⟨le_rfl, by linarith⟩),
    show a₁ + ν * t - ν * t = a₁ by ring, quadRectCenter_sub_left hk ht]
  field_simp [(one_sub_exp_neg_mul_pos hk ht).ne', (mul_pos hk ht).ne', (sub_pos.mpr ha).ne']
/-- `O(t⁻¹)` decay of the rear edge for `quadRectSol`. -/
theorem quadRectSol_rear_asymptotic {k ν a₁ a₂ : ℝ} (ha : a₁ < a₂) (hk : 0 < k) :
    Tendsto (fun t : ℝ ↦ t * quadRectSol k ν a₁ a₂ (a₁ + ν * t) t)
      atTop (𝓝 ((k * (a₂ - a₁))⁻¹)) ∧
    Tendsto (fun t : ℝ ↦ quadRectSol k ν a₁ a₂ (a₁ + ν * t) t) atTop (𝓝 0) := by
  have h1_e := tendsto_one_sub_exp_neg_mul hk
  have h_eq1 : (fun t ↦ t * quadRectSol k ν a₁ a₂ (a₁ + ν * t) t) =ᶠ[atTop]
      fun t ↦ (1 - Real.exp (-k * t)) / (k * (a₂ - a₁)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [quadRectSol_rear_edge ha hk ht]; field_simp [ht.ne', hk.ne', (sub_pos.mpr ha).ne']
  have h_lim1 : Tendsto (fun t ↦ t * quadRectSol k ν a₁ a₂ (a₁ + ν * t) t)
      atTop (𝓝 ((k * (a₂ - a₁))⁻¹)) :=
    (tendsto_congr' h_eq1).mpr (by simpa [one_div] using h1_e.div_const (k * (a₂ - a₁)))
  have h_eq2 : (fun t ↦ quadRectSol k ν a₁ a₂ (a₁ + ν * t) t) =ᶠ[atTop]
      fun t ↦ t⁻¹ * (t * quadRectSol k ν a₁ a₂ (a₁ + ν * t) t) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; field_simp [ht.ne']
  exact ⟨h_lim1, (tendsto_congr' h_eq2).mpr (by simpa using tendsto_inv_atTop_zero.mul h_lim1)⟩

end QuadraticRectangularCase

end Papers.arxiv_2501_01795
