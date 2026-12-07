module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willy Hereman, Rehana Naz, "Conservation
   laws of nonlinear PDEs arising in elasticity and acoustics in Cartesian, cylindrical, and
   spherical geometries", arXiv:2512.13062, https://arxiv.org/abs/2512.13062v2, DOI:
   https://doi.org/10.46298/ocnmp.17124. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13062.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Cylindrical Shear Wave Models and Their Conservation Laws

Formalizes Section 2 of Hereman and Naz (`arXiv:2512.13062`),
establishing the conservation laws and eliminated stress wave equations for two nonlinear
cylindrical shear-wave PDE systems arising from implicit constitutive theory:

1. **Kambapalli et al. model**:
   * System `(\ref{kam-(2.18)})`–`(\ref{kam-(2.17)})`:
     `IsKambapalliSolNat` and `IsKambapalliSol`.
   * Conservation laws `(\ref{kam-(2.18)-(2.17)-conslaw1})`,
     `(\ref{kam-(2.18)-(2.17)-conslaw2})`, and `(\ref{kam-(2.18)-(2.17)-conslaw3})`:
     `kambapalli_conslaw1_nat`, `kambapalli_conslaw1`, `kambapalli_conslaw2_nat`,
     `kambapalli_conslaw2`, `kambapalli_conslaw3_nat`, and `kambapalli_conslaw3`.
   * Eliminated stress wave equation `(\ref{kambapalli-wave-eq})`:
     `kambapalli_wave_eq_nat` and `kambapalli_wave_eq`.
2. **Magan et al. model**:
   * System `(\ref{magan-(3.6)})`–`(\ref{magan-(3.7)})`:
     `IsMaganSolNat` and `IsMaganSol`.
   * Conservation laws `(\ref{magan-(3.6)-(3.7)-conslaw1})`,
     `(\ref{magan-(3.6)-(3.7)-conslaw2})`, and `(\ref{magan-(3.6)-(3.7)-conslaw3})`:
     `magan_conslaw1_nat`, `magan_conslaw1`, `magan_conslaw2_nat`, `magan_conslaw2`,
     `magan_conslaw3_nat`, and `magan_conslaw3`.
   * Eliminated stress wave equation `(\ref{magan-wave-eq})`:
     `magan_wave_eq_nat` and `magan_wave_eq`.
3. **Joint non-vacuity witnesses**:
   * `exists_nontrivial_kambapalliSolNat` and `exists_nontrivial_maganSolNat`.

## Source correspondence

* `arXiv:2512.13062` (`Hereman-Naz-OCNMP-Bluman-Issue-paper-17124-Dec23-2025.tex`), Section 2,
  Equations `(\ref{kam-(2.18)})`–`(\ref{magan-wave-eq})`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2512_13062

public section

/-! ### Private calculus helpers for radial and temporal derivatives -/

private lemma deriv_const_mul_pow (c : ℝ) (k : ℕ) (x : ℝ) :
    deriv (fun y : ℝ ↦ c * y ^ k) x = c * ((k : ℝ) * x ^ (k - 1)) := by
  simp

private lemma deriv_add3 {f g h : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    deriv (fun y ↦ f y + g y + h y) x = deriv f x + deriv g x + deriv h x :=
  ((hf.hasDerivAt.add hg.hasDerivAt).add hh.hasDerivAt).deriv

private lemma derivR_rpow2_mul (σ : ℝ → ℝ → ℝ) {r t : ℝ}
    (hσ : DifferentiableAt ℝ (fun r' ↦ σ r' t) r) :
    derivR (fun r' t' ↦ r' ^ 2 * σ r' t') r t = 2 * r * σ r t + r ^ 2 * derivR σ r t := by
  have h : HasDerivAt (fun r' ↦ r' ^ 2 * σ r' t) _ r :=
    ((hasDerivAt_id' r).pow 2).mul hσ.hasDerivAt
  rw [derivR_def, h.deriv, ← derivR_def]
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]

private lemma derivR_r_mul (σ : ℝ → ℝ → ℝ) {r t : ℝ}
    (hσ : DifferentiableAt ℝ (fun r' ↦ σ r' t) r) :
    derivR (fun r' t' ↦ r' * σ r' t') r t = σ r t + r * derivR σ r t := by
  have h : HasDerivAt (fun r' ↦ r' * σ r' t) _ r := (hasDerivAt_id' r).mul hσ.hasDerivAt
  rw [derivR_def, h.deriv, ← derivR_def]
  ring

private lemma derivT_neg_const_mul_derivT (c : ℝ) (u : ℝ → ℝ → ℝ) (r t : ℝ) :
    deriv (fun t' ↦ -c * derivT u r t') t = -c * derivTT u r t := by
  rw [deriv_const_mul_field (-c), derivTT_def, derivT_def]

private lemma derivT_const_mul_sub_t_derivT (c : ℝ) (u : ℝ → ℝ → ℝ) {r t : ℝ}
    (hu1 : DifferentiableAt ℝ (fun t' ↦ u r t') t)
    (hu2 : DifferentiableAt ℝ (fun t' ↦ derivT u r t') t) :
    derivT (fun _ t' ↦ c * (u r t' - t' * derivT u r t')) r t = -c * t * derivTT u r t := by
  have h : HasDerivAt (fun t' ↦ c * (u r t' - t' * derivT u r t')) _ t :=
    (hu1.hasDerivAt.sub ((hasDerivAt_id' t).mul hu2.hasDerivAt)).const_mul c
  rw [derivT_def, h.deriv, ← derivT_def, ← derivT_def, derivTT_def]
  ring

private lemma derivR_r_mul_u_mul_derivT (σ u : ℝ → ℝ → ℝ) {r t : ℝ}
    (hu : DifferentiableAt ℝ (fun r' ↦ u r' t) r)
    (hσt : DifferentiableAt ℝ (fun r' ↦ derivT σ r' t) r) :
    derivR (fun r' t' ↦ r' * u r' t' * derivT σ r' t') r t =
      u r t * derivT σ r t + r * derivR u r t * derivT σ r t + r * u r t * derivRT σ r t := by
  have h : HasDerivAt (fun r' ↦ r' * u r' t * derivT σ r' t) _ r :=
    ((hasDerivAt_id' r).mul hu.hasDerivAt).mul hσt.hasDerivAt
  rw [derivR_def, h.deriv, ← derivR_def, ← derivR_def, derivRT_def]
  simp only [Pi.mul_apply]
  ring

private lemma derivT_conslaw3_flux_nat (δ β : ℝ) (n : ℕ) (σ u : ℝ → ℝ → ℝ) {r t : ℝ}
    (hδ : δ ≠ 0) (hσ : IsSmoothRT 2 σ) (hu : IsSmoothRT 3 u) :
    derivT (fun r' t' ↦ -(r' / (2 * ((n : ℝ) + 1) * δ)) *
      ((β + σ r' t' ^ 2) ^ (n + 1) -
        ((n : ℝ) + 1) * δ ^ 2 * (derivT u r' t' ^ 2 - 2 * u r' t' * derivTT u r' t'))) r t =
      -(r / δ) * σ r t * (β + σ r t ^ 2) ^ n * derivT σ r t - r * δ * u r t * derivTTT u r t := by
  have hσt : DifferentiableAt ℝ (fun t' ↦ σ r t') t := hσ.differentiableAt_t (by decide) r t
  have hut0 : DifferentiableAt ℝ (fun t' ↦ u r t') t := hu.differentiableAt_t (by decide) r t
  have hut1 : DifferentiableAt ℝ (fun t' ↦ derivT u r t') t :=
    (hu.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)).differentiableAt_t (by decide) r t
  have hut2 : DifferentiableAt ℝ (fun t' ↦ derivTT u r t') t :=
    ((hu.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)).smooth_derivT
      (by decide : (1 : ℕ∞) + 1 ≤ 2)).differentiableAt_t le_rfl r t
  have h1 := ((hσt.hasDerivAt.pow 2).const_add β).pow (n + 1)
  have h2 := ((hut1.hasDerivAt.pow 2).sub
    ((hut0.hasDerivAt.const_mul 2).mul hut2.hasDerivAt)).const_mul (((n : ℝ) + 1) * δ ^ 2)
  have hall : HasDerivAt
      (fun t' ↦ -(r / (2 * ((n : ℝ) + 1) * δ)) *
        ((β + σ r t' ^ 2) ^ (n + 1) -
          ((n : ℝ) + 1) * δ ^ 2 * (derivT u r t' ^ 2 - 2 * u r t' * derivTT u r t'))) _ t :=
    (h1.sub h2).const_mul (-(r / (2 * ((n : ℝ) + 1) * δ)))
  rw [derivT_def, hall.deriv, ← derivT_def, ← derivT_def, ← derivT_def, ← derivT_def,
    derivTT_def, derivTTT_def]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  simp only [Pi.pow_apply, pow_one]
  field_simp [hn1, hδ]
  ring

private lemma derivT_conslaw3_flux_real (δ β n : ℝ) (σ u : ℝ → ℝ → ℝ) {r t : ℝ}
    (hδ : δ ≠ 0) (hn1 : n + 1 ≠ 0) (hpos : 0 < β + σ r t ^ 2)
    (hσ : IsSmoothRT 2 σ) (hu : IsSmoothRT 3 u) :
    derivT (fun r' t' ↦ -(r' / (2 * (n + 1) * δ)) *
      ((β + σ r' t' ^ 2) ^ (n + 1) -
        (n + 1) * δ ^ 2 * (derivT u r' t' ^ 2 - 2 * u r' t' * derivTT u r' t'))) r t =
      -(r / δ) * σ r t * (β + σ r t ^ 2) ^ n * derivT σ r t - r * δ * u r t * derivTTT u r t := by
  have hσt : DifferentiableAt ℝ (fun t' ↦ σ r t') t := hσ.differentiableAt_t (by decide) r t
  have hut0 : DifferentiableAt ℝ (fun t' ↦ u r t') t := hu.differentiableAt_t (by decide) r t
  have hut1 : DifferentiableAt ℝ (fun t' ↦ derivT u r t') t :=
    (hu.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)).differentiableAt_t (by decide) r t
  have hut2 : DifferentiableAt ℝ (fun t' ↦ derivTT u r t') t :=
    ((hu.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)).smooth_derivT
      (by decide : (1 : ℕ∞) + 1 ≤ 2)).differentiableAt_t le_rfl r t
  have h1 : HasDerivAt (fun t' ↦ (β + σ r t' ^ 2) ^ (n + 1)) _ t :=
    ((hσt.hasDerivAt.pow 2).const_add β).rpow_const (Or.inl hpos.ne')
  have h2 := ((hut1.hasDerivAt.pow 2).sub
    ((hut0.hasDerivAt.const_mul 2).mul hut2.hasDerivAt)).const_mul ((n + 1) * δ ^ 2)
  have hall : HasDerivAt
      (fun t' ↦ -(r / (2 * (n + 1) * δ)) *
        ((β + σ r t' ^ 2) ^ (n + 1) -
          (n + 1) * δ ^ 2 * (derivT u r t' ^ 2 - 2 * u r t' * derivTT u r t'))) _ t :=
    (h1.sub h2).const_mul (-(r / (2 * (n + 1) * δ)))
  rw [derivT_def, hall.deriv, ← derivT_def, ← derivT_def, ← derivT_def, ← derivT_def,
    derivTT_def, derivTTT_def]
  simp only [Pi.pow_apply, add_sub_cancel_right, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hn1, hδ]
  ring

private lemma conslaw3_of_flux_and_pdes (c δ nonlin : ℝ) {σ u Tt : ℝ → ℝ → ℝ} {r t : ℝ}
    (hδ : δ ≠ 0) (hr : r ≠ 0) (hσ : IsSmoothRT 2 σ) (hu : IsSmoothRT 3 u)
    (hflux : derivT Tt r t =
      -(r / δ) * σ r t * nonlin * derivT σ r t - r * δ * u r t * derivTTT u r t)
    (hpde1 : ∀ t', derivR σ r t' + c * σ r t' / r = δ * derivTT u r t')
    (hpde2 : derivR u r t - (c - 1) * u r t / r = (1 / δ) * σ r t * nonlin) :
    IsConservationLawRT (fun r' t' ↦ r' * u r' t' * derivT σ r' t') Tt r t := by
  rw [isConservationLawRT_iff]
  have hur : DifferentiableAt ℝ (fun r' ↦ u r' t) r := hu.differentiableAt_r (by decide) r t
  have hσtr : DifferentiableAt ℝ (fun r' ↦ derivT σ r' t) r :=
    (hσ.smooth_derivT (by decide : (1 : ℕ∞) + 1 ≤ 2)).differentiableAt_r le_rfl r t
  rw [derivR_r_mul_u_mul_derivT σ u hur hσtr, hflux]
  have ht_eq : (fun t' ↦ derivR σ r t' + c * σ r t' / r) = (fun t' ↦ δ * derivTT u r t') :=
    funext hpde1
  have hdt := congrArg (fun g ↦ deriv g t) ht_eq
  have hσrt_diff : DifferentiableAt ℝ (fun t' ↦ derivR σ r t') t :=
    (hσ.smooth_derivR (by decide : (1 : ℕ∞) + 1 ≤ 2)).differentiableAt_t le_rfl r t
  have hσt_diff : DifferentiableAt ℝ (fun t' ↦ σ r t') t := hσ.differentiableAt_t (by decide) r t
  have hlhs_dt : deriv (fun t' ↦ derivR σ r t' + c * σ r t' / r) t =
      derivTR σ r t + c * derivT σ r t / r := by
    have h : HasDerivAt (fun t' ↦ derivR σ r t' + c * σ r t' / r) _ t :=
      hσrt_diff.hasDerivAt.add ((hσt_diff.hasDerivAt.const_mul c).div_const r)
    rw [h.deriv, ← derivT_def, ← derivTR_def, ← derivT_def]
  have hrhs_dt : deriv (fun t' ↦ δ * derivTT u r t') t = δ * derivTTT u r t := by
    rw [deriv_const_mul_field δ, ← derivT_def, ← derivTTT_def]
  rw [hlhs_dt, hrhs_dt] at hdt
  have hmix : derivRT σ r t = derivTR σ r t := hσ.derivRT_eq_derivTR le_rfl r t
  have h1 : r * derivR u r t - (c - 1) * u r t = (r / δ) * σ r t * nonlin := by
    have := congrArg (r * ·) hpde2
    field_simp [hr, hδ] at this ⊢
    linarith
  have h2 : r * derivRT σ r t + c * derivT σ r t = r * δ * derivTTT u r t := by
    rw [hmix]
    have := congrArg (r * ·) hdt
    field_simp [hr] at this ⊢
    linarith
  calc
    u r t * derivT σ r t + r * derivR u r t * derivT σ r t + r * u r t * derivRT σ r t +
        (-(r / δ) * σ r t * nonlin * derivT σ r t - r * δ * u r t * derivTTT u r t)
      = (r * derivR u r t - (c - 1) * u r t - (r / δ) * σ r t * nonlin) * derivT σ r t +
          u r t * (r * derivRT σ r t + c * derivT σ r t - r * δ * derivTTT u r t) := by ring
    _ = 0 := by rw [sub_eq_zero.mpr h1, sub_eq_zero.mpr h2]; ring

/-! ### Subsection 2.1: Kambapalli et al. cylindrical shear wave model -/

/-- Kambapalli et al. PDE system for cylindrical shear waves with natural-number exponent `n`. -/
@[expose] def IsKambapalliSolNat (δ β : ℝ) (n : ℕ) (σ u : ℝ → ℝ → ℝ) (r t : ℝ) : Prop :=
  derivR σ r t + 2 * σ r t / r = δ * derivTT u r t ∧
    derivR u r t - u r t / r = (1 / δ) * σ r t * (β + σ r t ^ 2) ^ n

@[simp]
theorem isKambapalliSolNat_iff (δ β : ℝ) (n : ℕ) (σ u : ℝ → ℝ → ℝ) (r t : ℝ) :
    IsKambapalliSolNat δ β n σ u r t ↔
      derivR σ r t + 2 * σ r t / r = δ * derivTT u r t ∧
        derivR u r t - u r t / r = (1 / δ) * σ r t * (β + σ r t ^ 2) ^ n :=
  Iff.rfl

/-- Kambapalli et al. PDE system for cylindrical shear waves with real exponent `n`. -/
@[expose] def IsKambapalliSol (δ β n : ℝ) (σ u : ℝ → ℝ → ℝ) (r t : ℝ) : Prop :=
  derivR σ r t + 2 * σ r t / r = δ * derivTT u r t ∧
    derivR u r t - u r t / r = (1 / δ) * σ r t * (β + σ r t ^ 2) ^ n

@[simp]
theorem isKambapalliSol_iff (δ β n : ℝ) (σ u : ℝ → ℝ → ℝ) (r t : ℝ) :
    IsKambapalliSol δ β n σ u r t ↔
      derivR σ r t + 2 * σ r t / r = δ * derivTT u r t ∧
        derivR u r t - u r t / r = (1 / δ) * σ r t * (β + σ r t ^ 2) ^ n :=
  Iff.rfl

theorem isKambapalliSolNat_iff_isKambapalliSol (δ β : ℝ) (n : ℕ) (σ u : ℝ → ℝ → ℝ) (r t : ℝ) :
    IsKambapalliSolNat δ β n σ u r t ↔ IsKambapalliSol δ β (n : ℝ) σ u r t := by
  simp only [isKambapalliSolNat_iff, isKambapalliSol_iff, Real.rpow_natCast]

private lemma kambapalli_conslaw1_of_pde1 {δ : ℝ} {σ u : ℝ → ℝ → ℝ} {r t : ℝ} (hr : r ≠ 0)
    (hσ : DifferentiableAt ℝ (fun r' ↦ σ r' t) r)
    (hpde1 : derivR σ r t + 2 * σ r t / r = δ * derivTT u r t) :
    IsConservationLawRT (fun r' t' ↦ r' ^ 2 * σ r' t')
      (fun r' t' ↦ -δ * r' ^ 2 * derivT u r' t') r t := by
  rw [isConservationLawRT_iff]
  have hd1 : derivR (fun r' t' ↦ r' ^ 2 * σ r' t') r t = 2 * r * σ r t + r ^ 2 * derivR σ r t :=
    derivR_rpow2_mul σ hσ
  have hd2 : derivT (fun r' t' ↦ -δ * r' ^ 2 * derivT u r' t') r t =
      -δ * r ^ 2 * derivTT u r t := by
    rw [derivT_def]
    have hfun : (fun t' ↦ -δ * r ^ 2 * derivT u r t') =
        fun t' ↦ -(δ * r ^ 2) * derivT u r t' := by
      ext t'; ring
    rw [hfun, derivT_neg_const_mul_derivT]
    ring
  rw [hd1, hd2]
  have hmul : r ^ 2 * (derivR σ r t + 2 * σ r t / r) = r ^ 2 * (δ * derivTT u r t) :=
    congrArg (r ^ 2 * ·) hpde1
  have hsimp : r ^ 2 * (derivR σ r t + 2 * σ r t / r) =
      2 * r * σ r t + r ^ 2 * derivR σ r t := by
    field_simp [hr]
    ring
  linarith

/-- First conservation law of the Kambapalli et al. model (`n : ℕ`). -/
theorem kambapalli_conslaw1_nat {δ β : ℝ} {n : ℕ} {σ u : ℝ → ℝ → ℝ} {r t : ℝ} (hr : r ≠ 0)
    (hσ : DifferentiableAt ℝ (fun r' ↦ σ r' t) r)
    (hsol : IsKambapalliSolNat δ β n σ u r t) :
    IsConservationLawRT (fun r' t' ↦ r' ^ 2 * σ r' t')
      (fun r' t' ↦ -δ * r' ^ 2 * derivT u r' t') r t :=
  kambapalli_conslaw1_of_pde1 hr hσ hsol.1

/-- First conservation law of the Kambapalli et al. model (`n : ℝ`). -/
theorem kambapalli_conslaw1 {δ β n : ℝ} {σ u : ℝ → ℝ → ℝ} {r t : ℝ} (hr : r ≠ 0)
    (hσ : DifferentiableAt ℝ (fun r' ↦ σ r' t) r)
    (hsol : IsKambapalliSol δ β n σ u r t) :
    IsConservationLawRT (fun r' t' ↦ r' ^ 2 * σ r' t')
      (fun r' t' ↦ -δ * r' ^ 2 * derivT u r' t') r t :=
  kambapalli_conslaw1_of_pde1 hr hσ hsol.1

private lemma kambapalli_conslaw2_of_pde1 {δ : ℝ} {σ u : ℝ → ℝ → ℝ} {r t : ℝ} (hr : r ≠ 0)
    (hσ : DifferentiableAt ℝ (fun r' ↦ σ r' t) r)
    (hu1 : DifferentiableAt ℝ (fun t' ↦ u r t') t)
    (hu2 : DifferentiableAt ℝ (fun t' ↦ derivT u r t') t)
    (hpde1 : derivR σ r t + 2 * σ r t / r = δ * derivTT u r t) :
    IsConservationLawRT (fun r' t' ↦ r' ^ 2 * t' * σ r' t')
      (fun r' t' ↦ δ * r' ^ 2 * (u r' t' - t' * derivT u r' t')) r t := by
  rw [isConservationLawRT_iff]
  have hd1 : derivR (fun r' t' ↦ r' ^ 2 * t' * σ r' t') r t =
      t * (2 * r * σ r t + r ^ 2 * derivR σ r t) := by
    rw [derivR_def]
    have hfun : (fun r' ↦ r' ^ 2 * t * σ r' t) = fun r' ↦ t * (r' ^ 2 * σ r' t) := by
      ext r'; ring
    rw [hfun, deriv_const_mul_field t]
    exact congrArg (t * ·) (derivR_rpow2_mul σ hσ)
  have hd2 : derivT (fun r' t' ↦ δ * r' ^ 2 * (u r' t' - t' * derivT u r' t')) r t =
      -(δ * r ^ 2) * t * derivTT u r t :=
    derivT_const_mul_sub_t_derivT (δ * r ^ 2) u hu1 hu2
  rw [hd1, hd2]
  have hmul : r ^ 2 * t * (derivR σ r t + 2 * σ r t / r) = r ^ 2 * t * (δ * derivTT u r t) :=
    congrArg (r ^ 2 * t * ·) hpde1
  have hsimp : r ^ 2 * t * (derivR σ r t + 2 * σ r t / r) =
      t * (2 * r * σ r t + r ^ 2 * derivR σ r t) := by
    field_simp [hr]
    ring
  linarith

/-- Second conservation law of the Kambapalli et al. model (`n : ℕ`). -/
theorem kambapalli_conslaw2_nat {δ β : ℝ} {n : ℕ} {σ u : ℝ → ℝ → ℝ} {r t : ℝ} (hr : r ≠ 0)
    (hσ : DifferentiableAt ℝ (fun r' ↦ σ r' t) r)
    (hu1 : DifferentiableAt ℝ (fun t' ↦ u r t') t)
    (hu2 : DifferentiableAt ℝ (fun t' ↦ derivT u r t') t)
    (hsol : IsKambapalliSolNat δ β n σ u r t) :
    IsConservationLawRT (fun r' t' ↦ r' ^ 2 * t' * σ r' t')
      (fun r' t' ↦ δ * r' ^ 2 * (u r' t' - t' * derivT u r' t')) r t :=
  kambapalli_conslaw2_of_pde1 hr hσ hu1 hu2 hsol.1

/-- Second conservation law of the Kambapalli et al. model (`n : ℝ`). -/
theorem kambapalli_conslaw2 {δ β n : ℝ} {σ u : ℝ → ℝ → ℝ} {r t : ℝ} (hr : r ≠ 0)
    (hσ : DifferentiableAt ℝ (fun r' ↦ σ r' t) r)
    (hu1 : DifferentiableAt ℝ (fun t' ↦ u r t') t)
    (hu2 : DifferentiableAt ℝ (fun t' ↦ derivT u r t') t)
    (hsol : IsKambapalliSol δ β n σ u r t) :
    IsConservationLawRT (fun r' t' ↦ r' ^ 2 * t' * σ r' t')
      (fun r' t' ↦ δ * r' ^ 2 * (u r' t' - t' * derivT u r' t')) r t :=
  kambapalli_conslaw2_of_pde1 hr hσ hu1 hu2 hsol.1

/-- Third conservation law of the Kambapalli et al. model (`n : ℕ`). -/
theorem kambapalli_conslaw3_nat {δ β : ℝ} {n : ℕ} {σ u : ℝ → ℝ → ℝ} {r t : ℝ}
    (hδ : δ ≠ 0) (hr : r ≠ 0) (hσ : IsSmoothRT 2 σ) (hu : IsSmoothRT 3 u)
    (hsol : ∀ t', IsKambapalliSolNat δ β n σ u r t') :
    IsConservationLawRT (fun r' t' ↦ r' * u r' t' * derivT σ r' t')
      (fun r' t' ↦ -(r' / (2 * ((n : ℝ) + 1) * δ)) *
        ((β + σ r' t' ^ 2) ^ (n + 1) -
          ((n : ℝ) + 1) * δ ^ 2 * (derivT u r' t' ^ 2 - 2 * u r' t' * derivTT u r' t'))) r t :=
  conslaw3_of_flux_and_pdes 2 δ ((β + σ r t ^ 2) ^ n) hδ hr hσ hu
    (derivT_conslaw3_flux_nat δ β n σ u hδ hσ hu)
    (fun t' ↦ (hsol t').1)
    (by have := (hsol t).2; norm_num at this ⊢; exact this)

/-- Third conservation law of the Kambapalli et al. model (`n : ℝ`). -/
theorem kambapalli_conslaw3 {δ β n : ℝ} {σ u : ℝ → ℝ → ℝ} {r t : ℝ}
    (hδ : δ ≠ 0) (hr : r ≠ 0) (hn1 : n + 1 ≠ 0) (hpos : 0 < β + σ r t ^ 2)
    (hσ : IsSmoothRT 2 σ) (hu : IsSmoothRT 3 u)
    (hsol : ∀ t', IsKambapalliSol δ β n σ u r t') :
    IsConservationLawRT (fun r' t' ↦ r' * u r' t' * derivT σ r' t')
      (fun r' t' ↦ -(r' / (2 * (n + 1) * δ)) *
        ((β + σ r' t' ^ 2) ^ (n + 1) -
          (n + 1) * δ ^ 2 * (derivT u r' t' ^ 2 - 2 * u r' t' * derivTT u r' t'))) r t :=
  conslaw3_of_flux_and_pdes 2 δ ((β + σ r t ^ 2) ^ n) hδ hr hσ hu
    (derivT_conslaw3_flux_real δ β n σ u hδ hn1 hpos hσ hu)
    (fun t' ↦ (hsol t').1)
    (by have := (hsol t).2; norm_num at this ⊢; exact this)

/-- Elimination of displacement `u` yielding the single stress wave equation for Kambapalli et al.
(`n : ℝ`). -/
theorem kambapalli_wave_eq {δ β n : ℝ} {σ u : ℝ → ℝ → ℝ} {r t : ℝ}
    (hδ : δ ≠ 0) (hr : r ≠ 0) (hσ : IsSmoothRT 3 σ) (hu : IsSmoothRT 3 u)
    (hsol : ∀ r' t', r' ≠ 0 → IsKambapalliSol δ β n σ u r' t') :
    derivRR σ r t + derivR σ r t / r - 4 * σ r t / r ^ 2 =
      derivTT (fun r' t' ↦ σ r' t' * (β + σ r' t' ^ 2) ^ n) r t := by
  have hev : (fun r' ↦ derivR σ r' t + 2 * σ r' t / r') =ᶠ[nhds r]
      fun r' ↦ δ * derivTT u r' t := by
    filter_upwards [eventually_ne_nhds hr] with r' hr'
    exact (hsol r' t hr').1
  have hdr := hev.deriv_eq
  have hσr_diff : DifferentiableAt ℝ (fun r' ↦ derivR σ r' t) r :=
    (hσ.smooth_derivR (by decide : (2 : ℕ∞) + 1 ≤ 3)).differentiableAt_r (by decide) r t
  have hσ_diff : DifferentiableAt ℝ (fun r' ↦ σ r' t) r := hσ.differentiableAt_r (by decide) r t
  have hlhs_r : deriv (fun r' ↦ derivR σ r' t + 2 * σ r' t / r') r =
      derivRR σ r t + 2 * ((derivR σ r t * r - σ r t) / r ^ 2) := by
    have h : HasDerivAt (fun r' ↦ derivR σ r' t + 2 * σ r' t / r') _ r :=
      hσr_diff.hasDerivAt.add ((hσ_diff.hasDerivAt.const_mul 2).div (hasDerivAt_id' r) hr)
    rw [h.deriv, ← derivR_def, ← derivRR_def, ← derivR_def]
    ring
  have hrhs_r : deriv (fun r' ↦ δ * derivTT u r' t) r = δ * derivRTT u r t := by
    rw [deriv_const_mul_field δ, ← derivR_def, ← derivRTT_def]
  rw [hlhs_r, hrhs_r] at hdr
  have ht_eq : (fun t' ↦ derivR u r t' - u r t' / r) =
      fun t' ↦ (1 / δ) * σ r t' * (β + σ r t' ^ 2) ^ n :=
    funext fun t' ↦ (hsol r t' hr).2
  have hdt1 := congrArg (fun g ↦ deriv g) ht_eq
  have hdt2 := congrArg (fun g ↦ deriv g t) hdt1
  have hur1 : IsSmoothRT 2 (derivR u) := hu.smooth_derivR (by decide : (2 : ℕ∞) + 1 ≤ 3)
  have hlhs_t : deriv (fun t' ↦ deriv (fun s ↦ derivR u r s - u r s / r) t') t =
      derivTTR u r t - derivTT u r t / r := by
    have hfun1 : (fun t' ↦ deriv (fun s ↦ derivR u r s - u r s / r) t') =
        fun t' ↦ derivTR u r t' - derivT u r t' / r := by
      ext t'
      have h : HasDerivAt (fun s ↦ derivR u r s - u r s / r) _ t' :=
        (hur1.differentiableAt_t (by decide) r t').hasDerivAt.sub
          ((hu.differentiableAt_t (by decide) r t').hasDerivAt.div_const r)
      rw [h.deriv, ← derivT_def, ← derivTR_def, ← derivT_def]
    have h2 : HasDerivAt (fun t' ↦ derivTR u r t' - derivT u r t' / r) _ t :=
      ((hur1.smooth_derivT (by decide : (1 : ℕ∞) + 1 ≤ 2)).differentiableAt_t
        le_rfl r t).hasDerivAt.sub
        (((hu.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)).differentiableAt_t
          (by decide) r t).hasDerivAt.div_const r)
    rw [hfun1, h2.deriv, ← derivT_def, ← derivT_def]
    rfl
  have hrhs_t : deriv (fun t' ↦ deriv (fun s ↦ (1 / δ) * σ r s * (β + σ r s ^ 2) ^ n) t') t =
      (1 / δ) * derivTT (fun r' t' ↦ σ r' t' * (β + σ r' t' ^ 2) ^ n) r t := by
    have hfun : (fun s ↦ (1 / δ) * σ r s * (β + σ r s ^ 2) ^ n) =
        fun s ↦ (1 / δ) * (σ r s * (β + σ r s ^ 2) ^ n) := by
      ext s; ring
    simp only [hfun, deriv_const_mul_field]
    rfl
  rw [hlhs_t, hrhs_t] at hdt2
  have hmix : derivRTT u r t = derivTTR u r t := hu.derivRTT_eq_derivTTR le_rfl r t
  have hpde1 : derivR σ r t + 2 * σ r t / r = δ * derivTT u r t := (hsol r t hr).1
  have hstep1 : δ * derivTTR u r t - δ * derivTT u r t / r =
      derivTT (fun r' t' ↦ σ r' t' * (β + σ r' t' ^ 2) ^ n) r t := by
    have := congrArg (δ * ·) hdt2
    field_simp [hδ] at this ⊢
    linarith
  rw [← hmix, ← hdr] at hstep1
  have hstep2 : δ * derivTT u r t / r = (derivR σ r t + 2 * σ r t / r) / r :=
    congrArg (· / r) hpde1.symm
  rw [hstep2] at hstep1
  have halg : derivRR σ r t + 2 * ((derivR σ r t * r - σ r t) / r ^ 2) -
      (derivR σ r t + 2 * σ r t / r) / r =
      derivRR σ r t + derivR σ r t / r - 4 * σ r t / r ^ 2 := by
    field_simp [hr]
    ring
  linarith

/-- Elimination of displacement `u` yielding the single stress wave equation for Kambapalli et al.
(`n : ℕ`). -/
theorem kambapalli_wave_eq_nat {δ β : ℝ} {n : ℕ} {σ u : ℝ → ℝ → ℝ} {r t : ℝ}
    (hδ : δ ≠ 0) (hr : r ≠ 0) (hσ : IsSmoothRT 3 σ) (hu : IsSmoothRT 3 u)
    (hsol : ∀ r' t', r' ≠ 0 → IsKambapalliSolNat δ β n σ u r' t') :
    derivRR σ r t + derivR σ r t / r - 4 * σ r t / r ^ 2 =
      derivTT (fun r' t' ↦ σ r' t' * (β + σ r' t' ^ 2) ^ n) r t := by
  have hsol' : ∀ r' t', r' ≠ 0 → IsKambapalliSol δ β (n : ℝ) σ u r' t' :=
    fun r' t' hr' ↦ (isKambapalliSolNat_iff_isKambapalliSol δ β n σ u r' t').mp (hsol r' t' hr')
  have h := kambapalli_wave_eq (t := t) hδ hr hσ hu hsol'
  simpa only [Real.rpow_natCast] using h

/-! ### Subsection 2.2: Magan et al. cylindrical shear wave model -/

/-- Magan et al. PDE system for axial and shear waves in a cylinder with natural exponent `n`. -/
@[expose] def IsMaganSolNat (δ β : ℝ) (n : ℕ) (σ u : ℝ → ℝ → ℝ) (r t : ℝ) : Prop :=
  derivR σ r t + σ r t / r = δ * derivTT u r t ∧
    derivR u r t = (1 / δ) * σ r t * (β + σ r t ^ 2) ^ n

@[simp]
theorem isMaganSolNat_iff (δ β : ℝ) (n : ℕ) (σ u : ℝ → ℝ → ℝ) (r t : ℝ) :
    IsMaganSolNat δ β n σ u r t ↔
      derivR σ r t + σ r t / r = δ * derivTT u r t ∧
        derivR u r t = (1 / δ) * σ r t * (β + σ r t ^ 2) ^ n :=
  Iff.rfl

/-- Magan et al. PDE system for axial and shear waves in a cylinder with real exponent `n`. -/
@[expose] def IsMaganSol (δ β n : ℝ) (σ u : ℝ → ℝ → ℝ) (r t : ℝ) : Prop :=
  derivR σ r t + σ r t / r = δ * derivTT u r t ∧
    derivR u r t = (1 / δ) * σ r t * (β + σ r t ^ 2) ^ n

@[simp]
theorem isMaganSol_iff (δ β n : ℝ) (σ u : ℝ → ℝ → ℝ) (r t : ℝ) :
    IsMaganSol δ β n σ u r t ↔
      derivR σ r t + σ r t / r = δ * derivTT u r t ∧
        derivR u r t = (1 / δ) * σ r t * (β + σ r t ^ 2) ^ n :=
  Iff.rfl

theorem isMaganSolNat_iff_isMaganSol (δ β : ℝ) (n : ℕ) (σ u : ℝ → ℝ → ℝ) (r t : ℝ) :
    IsMaganSolNat δ β n σ u r t ↔ IsMaganSol δ β (n : ℝ) σ u r t := by
  simp only [isMaganSolNat_iff, isMaganSol_iff, Real.rpow_natCast]

private lemma magan_conslaw1_of_pde1 {δ : ℝ} {σ u : ℝ → ℝ → ℝ} {r t : ℝ} (hr : r ≠ 0)
    (hσ : DifferentiableAt ℝ (fun r' ↦ σ r' t) r)
    (hpde1 : derivR σ r t + σ r t / r = δ * derivTT u r t) :
    IsConservationLawRT (fun r' t' ↦ r' * σ r' t') (fun r' t' ↦ -δ * r' * derivT u r' t') r t := by
  rw [isConservationLawRT_iff]
  have hd1 : derivR (fun r' t' ↦ r' * σ r' t') r t = σ r t + r * derivR σ r t :=
    derivR_r_mul σ hσ
  have hd2 : derivT (fun r' t' ↦ -δ * r' * derivT u r' t') r t = -δ * r * derivTT u r t := by
    rw [derivT_def]
    have hfun : (fun t' ↦ -δ * r * derivT u r t') = fun t' ↦ -(δ * r) * derivT u r t' := by
      ext t'; ring
    rw [hfun, derivT_neg_const_mul_derivT]
    ring
  rw [hd1, hd2]
  have hmul : r * (derivR σ r t + σ r t / r) = r * (δ * derivTT u r t) :=
    congrArg (r * ·) hpde1
  have hsimp : r * (derivR σ r t + σ r t / r) = σ r t + r * derivR σ r t := by
    field_simp [hr]
    ring
  linarith

/-- First conservation law of the Magan et al. model (`n : ℕ`). -/
theorem magan_conslaw1_nat {δ β : ℝ} {n : ℕ} {σ u : ℝ → ℝ → ℝ} {r t : ℝ} (hr : r ≠ 0)
    (hσ : DifferentiableAt ℝ (fun r' ↦ σ r' t) r)
    (hsol : IsMaganSolNat δ β n σ u r t) :
    IsConservationLawRT (fun r' t' ↦ r' * σ r' t') (fun r' t' ↦ -δ * r' * derivT u r' t') r t :=
  magan_conslaw1_of_pde1 hr hσ hsol.1

/-- First conservation law of the Magan et al. model (`n : ℝ`). -/
theorem magan_conslaw1 {δ β n : ℝ} {σ u : ℝ → ℝ → ℝ} {r t : ℝ} (hr : r ≠ 0)
    (hσ : DifferentiableAt ℝ (fun r' ↦ σ r' t) r)
    (hsol : IsMaganSol δ β n σ u r t) :
    IsConservationLawRT (fun r' t' ↦ r' * σ r' t') (fun r' t' ↦ -δ * r' * derivT u r' t') r t :=
  magan_conslaw1_of_pde1 hr hσ hsol.1

private lemma magan_conslaw2_of_pde1 {δ : ℝ} {σ u : ℝ → ℝ → ℝ} {r t : ℝ} (hr : r ≠ 0)
    (hσ : DifferentiableAt ℝ (fun r' ↦ σ r' t) r)
    (hu1 : DifferentiableAt ℝ (fun t' ↦ u r t') t)
    (hu2 : DifferentiableAt ℝ (fun t' ↦ derivT u r t') t)
    (hpde1 : derivR σ r t + σ r t / r = δ * derivTT u r t) :
    IsConservationLawRT (fun r' t' ↦ r' * t' * σ r' t')
      (fun r' t' ↦ δ * r' * (u r' t' - t' * derivT u r' t')) r t := by
  rw [isConservationLawRT_iff]
  have hd1 : derivR (fun r' t' ↦ r' * t' * σ r' t') r t = t * (σ r t + r * derivR σ r t) := by
    rw [derivR_def]
    have hfun : (fun r' ↦ r' * t * σ r' t) = fun r' ↦ t * (r' * σ r' t) := by
      ext r'; ring
    rw [hfun, deriv_const_mul_field t]
    exact congrArg (t * ·) (derivR_r_mul σ hσ)
  have hd2 : derivT (fun r' t' ↦ δ * r' * (u r' t' - t' * derivT u r' t')) r t =
      -(δ * r) * t * derivTT u r t :=
    derivT_const_mul_sub_t_derivT (δ * r) u hu1 hu2
  rw [hd1, hd2]
  have hmul : r * t * (derivR σ r t + σ r t / r) = r * t * (δ * derivTT u r t) :=
    congrArg (r * t * ·) hpde1
  have hsimp : r * t * (derivR σ r t + σ r t / r) = t * (σ r t + r * derivR σ r t) := by
    field_simp [hr]
    ring
  linarith

/-- Second conservation law of the Magan et al. model (`n : ℕ`). -/
theorem magan_conslaw2_nat {δ β : ℝ} {n : ℕ} {σ u : ℝ → ℝ → ℝ} {r t : ℝ} (hr : r ≠ 0)
    (hσ : DifferentiableAt ℝ (fun r' ↦ σ r' t) r)
    (hu1 : DifferentiableAt ℝ (fun t' ↦ u r t') t)
    (hu2 : DifferentiableAt ℝ (fun t' ↦ derivT u r t') t)
    (hsol : IsMaganSolNat δ β n σ u r t) :
    IsConservationLawRT (fun r' t' ↦ r' * t' * σ r' t')
      (fun r' t' ↦ δ * r' * (u r' t' - t' * derivT u r' t')) r t :=
  magan_conslaw2_of_pde1 hr hσ hu1 hu2 hsol.1

/-- Second conservation law of the Magan et al. model (`n : ℝ`). -/
theorem magan_conslaw2 {δ β n : ℝ} {σ u : ℝ → ℝ → ℝ} {r t : ℝ} (hr : r ≠ 0)
    (hσ : DifferentiableAt ℝ (fun r' ↦ σ r' t) r)
    (hu1 : DifferentiableAt ℝ (fun t' ↦ u r t') t)
    (hu2 : DifferentiableAt ℝ (fun t' ↦ derivT u r t') t)
    (hsol : IsMaganSol δ β n σ u r t) :
    IsConservationLawRT (fun r' t' ↦ r' * t' * σ r' t')
      (fun r' t' ↦ δ * r' * (u r' t' - t' * derivT u r' t')) r t :=
  magan_conslaw2_of_pde1 hr hσ hu1 hu2 hsol.1

/-- Third conservation law of the Magan et al. model (`n : ℕ`), coinciding with the third
conservation law of the Kambapalli et al. model. -/
theorem magan_conslaw3_nat {δ β : ℝ} {n : ℕ} {σ u : ℝ → ℝ → ℝ} {r t : ℝ}
    (hδ : δ ≠ 0) (hr : r ≠ 0) (hσ : IsSmoothRT 2 σ) (hu : IsSmoothRT 3 u)
    (hsol : ∀ t', IsMaganSolNat δ β n σ u r t') :
    IsConservationLawRT (fun r' t' ↦ r' * u r' t' * derivT σ r' t')
      (fun r' t' ↦ -(r' / (2 * ((n : ℝ) + 1) * δ)) *
        ((β + σ r' t' ^ 2) ^ (n + 1) -
          ((n : ℝ) + 1) * δ ^ 2 * (derivT u r' t' ^ 2 - 2 * u r' t' * derivTT u r' t'))) r t :=
  conslaw3_of_flux_and_pdes 1 δ ((β + σ r t ^ 2) ^ n) hδ hr hσ hu
    (derivT_conslaw3_flux_nat δ β n σ u hδ hσ hu)
    (fun t' ↦ by have := (hsol t').1; norm_num at this ⊢; exact this)
    (by have := (hsol t).2; norm_num at this ⊢; exact this)

/-- Third conservation law of the Magan et al. model (`n : ℝ`). -/
theorem magan_conslaw3 {δ β n : ℝ} {σ u : ℝ → ℝ → ℝ} {r t : ℝ}
    (hδ : δ ≠ 0) (hr : r ≠ 0) (hn1 : n + 1 ≠ 0) (hpos : 0 < β + σ r t ^ 2)
    (hσ : IsSmoothRT 2 σ) (hu : IsSmoothRT 3 u)
    (hsol : ∀ t', IsMaganSol δ β n σ u r t') :
    IsConservationLawRT (fun r' t' ↦ r' * u r' t' * derivT σ r' t')
      (fun r' t' ↦ -(r' / (2 * (n + 1) * δ)) *
        ((β + σ r' t' ^ 2) ^ (n + 1) -
          (n + 1) * δ ^ 2 * (derivT u r' t' ^ 2 - 2 * u r' t' * derivTT u r' t'))) r t :=
  conslaw3_of_flux_and_pdes 1 δ ((β + σ r t ^ 2) ^ n) hδ hr hσ hu
    (derivT_conslaw3_flux_real δ β n σ u hδ hn1 hpos hσ hu)
    (fun t' ↦ by have := (hsol t').1; norm_num at this ⊢; exact this)
    (by have := (hsol t).2; norm_num at this ⊢; exact this)

/-- Elimination of displacement `u` yielding the single stress wave equation for Magan et al.
(`n : ℝ`). -/
theorem magan_wave_eq {δ β n : ℝ} {σ u : ℝ → ℝ → ℝ} {r t : ℝ}
    (hδ : δ ≠ 0) (hr : r ≠ 0) (hσ : IsSmoothRT 3 σ) (hu : IsSmoothRT 3 u)
    (hsol : ∀ r' t', r' ≠ 0 → IsMaganSol δ β n σ u r' t') :
    derivRR σ r t + derivR σ r t / r - σ r t / r ^ 2 =
      derivTT (fun r' t' ↦ σ r' t' * (β + σ r' t' ^ 2) ^ n) r t := by
  have hev : (fun r' ↦ derivR σ r' t + σ r' t / r') =ᶠ[nhds r]
      fun r' ↦ δ * derivTT u r' t := by
    filter_upwards [eventually_ne_nhds hr] with r' hr'
    exact (hsol r' t hr').1
  have hdr := hev.deriv_eq
  have hσr_diff : DifferentiableAt ℝ (fun r' ↦ derivR σ r' t) r :=
    (hσ.smooth_derivR (by decide : (2 : ℕ∞) + 1 ≤ 3)).differentiableAt_r (by decide) r t
  have hσ_diff : DifferentiableAt ℝ (fun r' ↦ σ r' t) r := hσ.differentiableAt_r (by decide) r t
  have hlhs_r : deriv (fun r' ↦ derivR σ r' t + σ r' t / r') r =
      derivRR σ r t + (derivR σ r t * r - σ r t) / r ^ 2 := by
    have h : HasDerivAt (fun r' ↦ derivR σ r' t + σ r' t / r') _ r :=
      hσr_diff.hasDerivAt.add (hσ_diff.hasDerivAt.div (hasDerivAt_id' r) hr)
    rw [h.deriv, ← derivR_def, ← derivRR_def, ← derivR_def]
    ring
  have hrhs_r : deriv (fun r' ↦ δ * derivTT u r' t) r = δ * derivRTT u r t := by
    rw [deriv_const_mul_field δ, ← derivR_def, ← derivRTT_def]
  rw [hlhs_r, hrhs_r] at hdr
  have ht_eq : (fun t' ↦ derivR u r t') =
      fun t' ↦ (1 / δ) * σ r t' * (β + σ r t' ^ 2) ^ n :=
    funext fun t' ↦ (hsol r t' hr).2
  have hdt1 := congrArg (fun g ↦ deriv g) ht_eq
  have hdt2 := congrArg (fun g ↦ deriv g t) hdt1
  have hrhs_t : deriv (fun t' ↦ deriv (fun s ↦ (1 / δ) * σ r s * (β + σ r s ^ 2) ^ n) t') t =
      (1 / δ) * derivTT (fun r' t' ↦ σ r' t' * (β + σ r' t' ^ 2) ^ n) r t := by
    have hfun : (fun s ↦ (1 / δ) * σ r s * (β + σ r s ^ 2) ^ n) =
        fun s ↦ (1 / δ) * (σ r s * (β + σ r s ^ 2) ^ n) := by
      ext s; ring
    simp only [hfun, deriv_const_mul_field]
    rfl
  rw [hrhs_t] at hdt2
  have hmix : derivRTT u r t = derivTTR u r t := hu.derivRTT_eq_derivTTR le_rfl r t
  have hstep1 : δ * derivTTR u r t =
      derivTT (fun r' t' ↦ σ r' t' * (β + σ r' t' ^ 2) ^ n) r t := by
    have := congrArg (δ * ·) hdt2
    field_simp [hδ] at this ⊢
    simpa [derivTTR_def, derivTR_def, derivT_def] using this
  rw [← hmix, ← hdr] at hstep1
  have halg : derivRR σ r t + (derivR σ r t * r - σ r t) / r ^ 2 =
      derivRR σ r t + derivR σ r t / r - σ r t / r ^ 2 := by
    field_simp [hr]
    ring
  linarith

/-- Elimination of displacement `u` yielding the single stress wave equation for Magan et al.
(`n : ℕ`). -/
theorem magan_wave_eq_nat {δ β : ℝ} {n : ℕ} {σ u : ℝ → ℝ → ℝ} {r t : ℝ}
    (hδ : δ ≠ 0) (hr : r ≠ 0) (hσ : IsSmoothRT 3 σ) (hu : IsSmoothRT 3 u)
    (hsol : ∀ r' t', r' ≠ 0 → IsMaganSolNat δ β n σ u r' t') :
    derivRR σ r t + derivR σ r t / r - σ r t / r ^ 2 =
      derivTT (fun r' t' ↦ σ r' t' * (β + σ r' t' ^ 2) ^ n) r t := by
  have hsol' : ∀ r' t', r' ≠ 0 → IsMaganSol δ β (n : ℝ) σ u r' t' :=
    fun r' t' hr' ↦ (isMaganSolNat_iff_isMaganSol δ β n σ u r' t').mp (hsol r' t' hr')
  have h := magan_wave_eq (t := t) hδ hr hσ hu hsol'
  simpa only [Real.rpow_natCast] using h

/-! ### Joint non-vacuity witnesses -/

/-- Non-trivial polynomial solution of the Kambapalli et al. system with `n = 1`, `δ = 1`,
`β = 1`: `σ(r, t) = r²` and `u(r, t) = 2 r t² + r³ / 2 + r⁷ / 6`. -/
theorem exists_nontrivial_kambapalliSolNat :
    ∃ (δ β : ℝ) (n : ℕ) (σ u : ℝ → ℝ → ℝ),
      δ ≠ 0 ∧ IsSmoothRT 3 σ ∧ IsSmoothRT 3 u ∧ σ 1 1 ≠ 0 ∧ u 1 1 ≠ 0 ∧
        (∀ r t, 0 < β + σ r t ^ 2) ∧ (∀ r t, r ≠ 0 → IsKambapalliSolNat δ β n σ u r t) := by
  refine ⟨1, 1, 1, fun r _ ↦ r ^ 2, fun r t ↦ 2 * r * t ^ 2 + (1 / 2) * r ^ 3 + (1 / 6) * r ^ 7,
    one_ne_zero, ?_, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · rw [isSmoothRT_iff]
    exact contDiff_fst.pow 2
  · rw [isSmoothRT_iff]
    exact (((contDiff_const.mul contDiff_fst).mul (contDiff_snd.pow 2)).add
      (contDiff_const.mul (contDiff_fst.pow 3))).add (contDiff_const.mul (contDiff_fst.pow 7))
  · intro r _
    positivity
  · intro r t hr
    rw [isKambapalliSolNat_iff]
    have hσr : derivR (fun r' _ ↦ r' ^ 2) r t = 2 * r := by
      rw [derivR_def]
      simp
    have hut_fn : derivT (fun r' t' ↦ 2 * r' * t' ^ 2 + (1 / 2) * r' ^ 3 + (1 / 6) * r' ^ 7) =
        fun r' t' ↦ 4 * r' * t' := by
      ext r' t'
      rw [derivT_def, deriv_add3
          (f := fun t'' ↦ 2 * r' * t'' ^ 2)
          (g := fun _ ↦ (1 / 2 : ℝ) * r' ^ 3)
          (h := fun _ ↦ (1 / 6 : ℝ) * r' ^ 7)
          (((hasDerivAt_id' t').pow 2).const_mul (2 * r')).differentiableAt
          (differentiableAt_const ((1 / 2 : ℝ) * r' ^ 3))
          (differentiableAt_const ((1 / 6 : ℝ) * r' ^ 7)),
        deriv_const_mul_pow (2 * r') 2 t', deriv_const, deriv_const]
      norm_num
      ring
    have hutt : derivTT (fun r' t' ↦ 2 * r' * t' ^ 2 + (1 / 2) * r' ^ 3 + (1 / 6) * r' ^ 7) r t =
        4 * r := by
      rw [derivTT_def, hut_fn, derivT_def, deriv_const_mul_field (4 * r), (hasDerivAt_id' t).deriv]
      ring
    have hur : derivR (fun r' t' ↦ 2 * r' * t' ^ 2 + (1 / 2) * r' ^ 3 + (1 / 6) * r' ^ 7) r t =
        2 * t ^ 2 + (3 / 2) * r ^ 2 + (7 / 6) * r ^ 6 := by
      have hd1 : deriv (fun r' ↦ 2 * r' * t ^ 2) r = 2 * t ^ 2 := by
        simp
      rw [derivR_def, deriv_add3
          (f := fun r' ↦ 2 * r' * t ^ 2)
          (g := fun r' ↦ (1 / 2 : ℝ) * r' ^ 3)
          (h := fun r' ↦ (1 / 6 : ℝ) * r' ^ 7)
          (((hasDerivAt_id' r).const_mul 2).mul (hasDerivAt_const r (t ^ 2))).differentiableAt
          (((hasDerivAt_id' r).pow 3).const_mul (1 / 2 : ℝ)).differentiableAt
          (((hasDerivAt_id' r).pow 7).const_mul (1 / 6 : ℝ)).differentiableAt,
        hd1, deriv_const_mul_pow (1 / 2 : ℝ) 3 r, deriv_const_mul_pow (1 / 6 : ℝ) 7 r]
      norm_num
      ring
    refine ⟨?_, ?_⟩
    · rw [hσr, hutt]
      field_simp [hr]
      ring
    · rw [hur]
      field_simp [hr]
      ring

/-- Non-trivial polynomial solution of the Magan et al. system with `n = 1`, `δ = 1`, `β = 1`:
`σ(r, t) = r` and `u(r, t) = t² + r² / 2 + r⁴ / 4`. -/
theorem exists_nontrivial_maganSolNat :
    ∃ (δ β : ℝ) (n : ℕ) (σ u : ℝ → ℝ → ℝ),
      δ ≠ 0 ∧ IsSmoothRT 3 σ ∧ IsSmoothRT 3 u ∧ σ 1 1 ≠ 0 ∧ u 1 1 ≠ 0 ∧
        (∀ r t, 0 < β + σ r t ^ 2) ∧ (∀ r t, r ≠ 0 → IsMaganSolNat δ β n σ u r t) := by
  refine ⟨1, 1, 1, fun r _ ↦ r, fun r t ↦ t ^ 2 + (1 / 2) * r ^ 2 + (1 / 4) * r ^ 4,
    one_ne_zero, ?_, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · rw [isSmoothRT_iff]
    exact contDiff_fst
  · rw [isSmoothRT_iff]
    exact ((contDiff_snd.pow 2).add (contDiff_const.mul (contDiff_fst.pow 2))).add
      (contDiff_const.mul (contDiff_fst.pow 4))
  · intro r _
    positivity
  · intro r t hr
    rw [isMaganSolNat_iff]
    have hσr : derivR (fun r' _ ↦ r') r t = 1 := derivR_id_r r t
    have hut_fn : derivT (fun r' t' ↦ t' ^ 2 + (1 / 2) * r' ^ 2 + (1 / 4) * r' ^ 4) =
        fun _ t' ↦ 2 * t' := by
      ext r' t'
      have ht2 : deriv (fun t'' : ℝ ↦ t'' ^ 2) t' = 2 * t' := by
        simp
      rw [derivT_def, deriv_add3
          (f := fun t'' : ℝ ↦ t'' ^ 2)
          (g := fun _ ↦ (1 / 2 : ℝ) * r' ^ 2)
          (h := fun _ ↦ (1 / 4 : ℝ) * r' ^ 4)
          ((hasDerivAt_id' t').pow 2).differentiableAt
          (differentiableAt_const ((1 / 2 : ℝ) * r' ^ 2))
          (differentiableAt_const ((1 / 4 : ℝ) * r' ^ 4)),
        ht2, deriv_const, deriv_const]
      norm_num
    have hutt : derivTT (fun r' t' ↦ t' ^ 2 + (1 / 2) * r' ^ 2 + (1 / 4) * r' ^ 4) r t = 2 := by
      rw [derivTT_def, hut_fn, derivT_def, deriv_const_mul_field (2 : ℝ), (hasDerivAt_id' t).deriv]
      ring
    have hur : derivR (fun r' t' ↦ t' ^ 2 + (1 / 2) * r' ^ 2 + (1 / 4) * r' ^ 4) r t =
        r + r ^ 3 := by
      rw [derivR_def, deriv_add3
          (f := fun _ : ℝ ↦ t ^ 2)
          (g := fun r' ↦ (1 / 2 : ℝ) * r' ^ 2)
          (h := fun r' ↦ (1 / 4 : ℝ) * r' ^ 4)
          (differentiableAt_const (t ^ 2))
          (((hasDerivAt_id' r).pow 2).const_mul (1 / 2 : ℝ)).differentiableAt
          (((hasDerivAt_id' r).pow 4).const_mul (1 / 4 : ℝ)).differentiableAt,
        deriv_const, deriv_const_mul_pow (1 / 2 : ℝ) 2 r, deriv_const_mul_pow (1 / 4 : ℝ) 4 r]
      norm_num
      ring
    refine ⟨?_, ?_⟩
    · rw [hσr, hutt]
      field_simp [hr]
      ring
    · rw [hur]
      ring

end

end Papers.arxiv_2512_13062
