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

public import Papers.arxiv_2512_13062.MultiplierSystem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Conservation Laws for Generalized Cylindrical Stress Wave Equations

Formalizes Subsection 4.2 of Hereman and Naz (`arXiv:2512.13062`), proving all conservation laws
in Table 4 for the generalized cylindrical stress wave equation
`(\ref{Kambapalli_Magan_Combined_PDE})`, its specialization to the Kambapalli et al. (2014) wave
equation `(\ref{kambapalli-wave-eq})`, and its specialization to the Magan et al. (2020) wave
equation `(\ref{magan-wave-eq})`.

## Main declarations

* `Papers.arxiv_2512_13062.table4_general_conslaw1`–`table4_general_conslaw4`: Table 4 top
  rows for arbitrary `κ₁`, `κ₂`, and `F`.
* `Papers.arxiv_2512_13062.deriv_stressPowerLaw`,
  `Papers.arxiv_2512_13062.contDiff_stressPowerLaw`: calculus identities for `s (β + s²)^n`.
* `Papers.arxiv_2512_13062.table4_kambapalli_conslaw1`–`table4_kambapalli_conslaw4`: Table 4
  middle rows (`κ₁ = 2`, `κ₂ = -1`).
* `Papers.arxiv_2512_13062.table4_magan_conslaw1`–`table4_magan_conslaw4`: Table 4 bottom rows
  (`κ₁ = 1`, `κ₂ = 0`).
* `Papers.arxiv_2512_13062.exists_nontrivial_table4_conslaw`: joint non-vacuity instantiation of
  Table 4 on a non-constant `t`-dependent polynomial stress wave solution with `F(s) = s²`.

## Source correspondence

* `arXiv:2512.13062` (`Hereman-Naz-OCNMP-Bluman-Issue-paper-17124-Dec23-2025.tex`), Subsection 4.2
  (`\ref{CL-Kambapalli-Magan-general-wave-eqs}`), `(\ref{Kambapalli_Magan_Combined_PDE})`,
  `(\ref{kambapalli-wave-eq})`, `(\ref{magan-wave-eq})`, and Table 4.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2512_13062

public section

private lemma rpow_pred_mul_self_sw {r a : ℝ} (hr : 0 < r) : r ^ (a - 1) * r = r ^ a := by
  conv_rhs => rw [← sub_add_cancel a 1, Real.rpow_add hr, Real.rpow_one]

private lemma rpow_sub_two_mul_self {r a : ℝ} (hr : 0 < r) : r ^ (a - 2) * r = r ^ (a - 1) := by
  conv_rhs => rw [show a - 1 = (a - 2) + 1 by ring, Real.rpow_add hr, Real.rpow_one]

private lemma rpow_sub_two_mul_sq {r a : ℝ} (hr : 0 < r) : r ^ (a - 2) * r ^ 2 = r ^ a := by
  calc
    r ^ (a - 2) * r ^ 2 = (r ^ (a - 2) * r) * r := by ring
    _ = r ^ (a - 1) * r := by rw [rpow_sub_two_mul_self hr]
    _ = r ^ a := rpow_pred_mul_self_sw hr

private lemma rpow_neg_two_eq {r : ℝ} (hr : 0 < r) : r ^ ((-1 : ℝ) - 1) = 1 / r ^ 2 := by
  rw [show (-1 : ℝ) - 1 = -(2 : ℝ) by ring, Real.rpow_neg hr.le, Real.rpow_two, one_div]

private lemma differentiableAt_rpow_r_sw {r a : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (fun r' : ℝ ↦ r' ^ a) r :=
  (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).differentiableAt

private lemma differentiableAt_var_sw (x : ℝ) : DifferentiableAt ℝ (fun y : ℝ ↦ y) x :=
  differentiableAt_id

private lemma derivT_derivT_mul_deriv {F : ℝ → ℝ} {σ : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hσ : IsSmoothRT 2 σ) (r t : ℝ) :
    derivT (fun r' t' ↦ derivT σ r' t' * deriv F (σ r' t')) r t =
      derivTT (fun r' t' ↦ F (σ r' t')) r t := by
  have hd1 : DifferentiableAt ℝ (fun t' ↦ derivT σ r t') t :=
    (hσ.smooth_derivT (by decide : (1 : ℕ∞) + 1 ≤ 2)).differentiableAt_t le_rfl r t
  have hF1 : ContDiff ℝ 1 (deriv F) := hF.deriv'
  have hdF1 : Differentiable ℝ (deriv F) := hF1.differentiable (by decide)
  have hd2 : DifferentiableAt ℝ (fun t' ↦ deriv F (σ r t')) t :=
    hdF1.differentiableAt.comp t (hσ.differentiableAt_t (by decide) r t)
  have hcomp : deriv (fun t' ↦ deriv F (σ r t')) t = deriv (deriv F) (σ r t) * derivT σ r t :=
    deriv_comp t hdF1.differentiableAt (hσ.differentiableAt_t (by decide) r t)
  rw [derivT_def, deriv_fun_mul hd1 hd2, hcomp, derivTT_comp hF hσ r t]
  change derivTT σ r t * deriv F (σ r t) +
    derivT σ r t * (deriv (deriv F) (σ r t) * derivT σ r t) = _
  ring

private lemma isConservationLawRT_congr {Tr₁ Tt₁ Tr₂ Tt₂ : ℝ → ℝ → ℝ} {r t : ℝ}
    (hTr : (fun r' ↦ Tr₁ r' t) =ᶠ[nhds r] (fun r' ↦ Tr₂ r' t))
    (hTt : (fun t' ↦ Tt₁ r t') =ᶠ[nhds t] (fun t' ↦ Tt₂ r t'))
    (h : IsConservationLawRT Tr₁ Tt₁ r t) : IsConservationLawRT Tr₂ Tt₂ r t := by
  rw [isConservationLawRT_iff, derivR_def, derivT_def, ← hTr.deriv_eq, ← hTt.deriv_eq]; exact h

private lemma table4_general_derivR_kappa2 {κ₁ κ₂ : ℝ} {σ : ℝ → ℝ → ℝ} {r t : ℝ}
    (hr : 0 < r) (hσ : IsSmoothRT 3 σ) :
    derivR (fun r' t' ↦ r' ^ (κ₂ - 1) * (r' * derivR σ r' t' + κ₁ * σ r' t')) r t =
      r ^ κ₂ * (derivRR σ r t + (κ₁ + κ₂) * derivR σ r t / r -
        κ₁ * (1 - κ₂) * σ r t / r ^ 2) := by
  have hd_σr := (hσ.smooth_derivR (by decide : (2 : ℕ∞) + 1 ≤ 3)).differentiableAt_r
    (by decide) r t
  have hd_σ := hσ.differentiableAt_r (by decide) r t
  have hd_lin := ((differentiableAt_var_sw r).fun_mul hd_σr).fun_add (hd_σ.const_mul κ₁)
  rw [derivR_def, deriv_fun_mul (differentiableAt_rpow_r_sw hr) hd_lin,
    deriv_fun_add ((differentiableAt_var_sw r).fun_mul hd_σr) (hd_σ.const_mul κ₁),
    deriv_fun_mul (differentiableAt_var_sw r) hd_σr, deriv_id'', deriv_const_mul_field]
  have h1 : deriv (fun r' : ℝ ↦ r' ^ (κ₂ - 1)) r = (κ₂ - 1) * r ^ (κ₂ - 2) := by
    rw [(Real.hasDerivAt_rpow_const (Or.inl hr.ne')).deriv, show κ₂ - 1 - 1 = κ₂ - 2 by ring]
  rw [h1, ← rpow_sub_two_mul_sq hr (a := κ₂), ← rpow_sub_two_mul_self hr]
  change (κ₂ - 1) * r ^ (κ₂ - 2) * (r * derivR σ r t + κ₁ * σ r t) +
    r ^ (κ₂ - 2) * r * (1 * derivR σ r t + r * derivRR σ r t + κ₁ * derivR σ r t) = _
  field_simp [hr.ne']; ring

private lemma table4_general_derivR_kappa1 {κ₁ κ₂ : ℝ} {σ : ℝ → ℝ → ℝ} {r t : ℝ}
    (hr : 0 < r) (hσ : IsSmoothRT 3 σ) :
    derivR (fun r' t' ↦ r' ^ κ₁ * (r' * derivR σ r' t' - (1 - κ₂) * σ r' t')) r t =
      r ^ (1 + κ₁) * (derivRR σ r t + (κ₁ + κ₂) * derivR σ r t / r -
        κ₁ * (1 - κ₂) * σ r t / r ^ 2) := by
  have hd_σr := (hσ.smooth_derivR (by decide : (2 : ℕ∞) + 1 ≤ 3)).differentiableAt_r
    (by decide) r t
  have hd_σ := hσ.differentiableAt_r (by decide) r t
  have hd_lin := ((differentiableAt_var_sw r).fun_mul hd_σr).fun_sub (hd_σ.const_mul (1 - κ₂))
  rw [derivR_def, deriv_fun_mul (differentiableAt_rpow_r_sw hr) hd_lin,
    deriv_fun_sub ((differentiableAt_var_sw r).fun_mul hd_σr) (hd_σ.const_mul _),
    deriv_fun_mul (differentiableAt_var_sw r) hd_σr, deriv_id'', deriv_const_mul_field]
  have h1 : deriv (fun r' : ℝ ↦ r' ^ κ₁) r = κ₁ * r ^ (κ₁ - 1) :=
    (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).deriv
  have hpow : r ^ (1 + κ₁) = r ^ (κ₁ - 1) * r ^ 2 := by
    rw [show 1 + κ₁ = (κ₁ - 1) + 2 by ring, Real.rpow_add hr, Real.rpow_two]
  rw [h1, hpow, ← rpow_pred_mul_self_sw hr (a := κ₁)]
  change κ₁ * r ^ (κ₁ - 1) * (r * derivR σ r t - (1 - κ₂) * σ r t) +
    r ^ (κ₁ - 1) * r * (1 * derivR σ r t + r * derivRR σ r t - (1 - κ₂) * derivR σ r t) = _
  field_simp [hr.ne']; ring

private lemma table4_general_derivT_neg_mul {F : ℝ → ℝ} {σ : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hσ : IsSmoothRT 3 σ) (a r t : ℝ) :
    derivT (fun r' t' ↦ -r' ^ a * derivT σ r' t' * deriv F (σ r' t')) r t =
      -r ^ a * derivTT (fun r' t' ↦ F (σ r' t')) r t := by
  have hfun : (fun t' ↦ -r ^ a * derivT σ r t' * deriv F (σ r t')) =
      fun t' ↦ (-r ^ a) * (derivT σ r t' * deriv F (σ r t')) := by ext t'; ring
  rw [derivT_def, hfun, deriv_const_mul_field]
  change (-r ^ a) * derivT (fun r' t' ↦ derivT σ r' t' * deriv F (σ r' t')) r t = _
  rw [derivT_derivT_mul_deriv hF (hσ.of_le (by decide : (2 : ℕ∞) ≤ 3)) r t]

private lemma table4_general_derivT_t_mul {F : ℝ → ℝ} {σ : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hσ : IsSmoothRT 3 σ) (a r t : ℝ) :
    derivT (fun r' t' ↦ r' ^ a * (F (σ r' t') - t' * derivT σ r' t' * deriv F (σ r' t'))) r t =
      -t * r ^ a * derivTT (fun r' t' ↦ F (σ r' t')) r t := by
  have hd_F : DifferentiableAt ℝ (fun t' ↦ F (σ r t')) t :=
    (hF.differentiable (by decide)).differentiableAt.comp t (hσ.differentiableAt_t (by decide) r t)
  have hF1 : ContDiff ℝ 1 (deriv F) := hF.deriv'
  have hd_prod : DifferentiableAt ℝ (fun t' ↦ derivT σ r t' * deriv F (σ r t')) t :=
    ((hσ.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)).differentiableAt_t
      (by decide) r t).fun_mul ((hF1.differentiable (by decide)).differentiableAt.comp t
        (hσ.differentiableAt_t (by decide) r t))
  have hcompF : deriv (fun t' ↦ F (σ r t')) t = deriv F (σ r t) * derivT σ r t :=
    deriv_comp t (hF.differentiable (by decide)).differentiableAt
      (hσ.differentiableAt_t (by decide) r t)
  have hfun : (fun t' ↦ r ^ a * (F (σ r t') - t' * derivT σ r t' * deriv F (σ r t'))) =
      fun t' ↦ r ^ a * (F (σ r t') - t' * (derivT σ r t' * deriv F (σ r t'))) := by ext t'; ring
  rw [derivT_def, hfun, deriv_const_mul_field,
    deriv_fun_sub hd_F ((differentiableAt_var_sw t).fun_mul hd_prod),
    deriv_fun_mul (differentiableAt_var_sw t) hd_prod, deriv_id'', hcompF]
  change r ^ a * (deriv F (σ r t) * derivT σ r t -
    (1 * (derivT σ r t * deriv F (σ r t)) +
      t * derivT (fun r' t' ↦ derivT σ r' t' * deriv F (σ r' t')) r t)) = _
  rw [derivT_derivT_mul_deriv hF (hσ.of_le (by decide : (2 : ℕ∞) ≤ 3)) r t]
  ring

private lemma derivR_t_mul (f : ℝ → ℝ → ℝ) (r t : ℝ) :
    derivR (fun r' t' ↦ t' * f r' t') r t = t * derivR f r t := by
  rw [derivR_def, deriv_const_mul_field]; rfl

/-! ### General Table 4 conservation laws -/

/-- First general conservation law in Table 4 (multiplier `r^{κ₂}`). -/
theorem table4_general_conslaw1 {κ₁ κ₂ : ℝ} {F : ℝ → ℝ} {σ : ℝ → ℝ → ℝ} {r t : ℝ}
    (hr : 0 < r) (hσ : IsSmoothRT 3 σ) (hF : ContDiff ℝ 2 F)
    (hsol : IsGeneralizedStressWaveSol κ₁ κ₂ F σ r t) :
    IsConservationLawRT
      (fun r' t' ↦ r' ^ (κ₂ - 1) * (r' * derivR σ r' t' + κ₁ * σ r' t'))
      (fun r' t' ↦ -r' ^ κ₂ * derivT σ r' t' * deriv F (σ r' t')) r t := by
  rw [isGeneralizedStressWaveSol_iff] at hsol
  rw [isConservationLawRT_iff, table4_general_derivR_kappa2 hr hσ, hsol,
    table4_general_derivT_neg_mul hF hσ κ₂ r t]; ring

/-- Second general conservation law in Table 4 (multiplier `t r^{κ₂}`). -/
theorem table4_general_conslaw2 {κ₁ κ₂ : ℝ} {F : ℝ → ℝ} {σ : ℝ → ℝ → ℝ} {r t : ℝ}
    (hr : 0 < r) (hσ : IsSmoothRT 3 σ) (hF : ContDiff ℝ 2 F)
    (hsol : IsGeneralizedStressWaveSol κ₁ κ₂ F σ r t) :
    IsConservationLawRT
      (fun r' t' ↦ t' * r' ^ (κ₂ - 1) * (r' * derivR σ r' t' + κ₁ * σ r' t'))
      (fun r' t' ↦ r' ^ κ₂ * (F (σ r' t') - t' * derivT σ r' t' * deriv F (σ r' t'))) r t := by
  rw [isGeneralizedStressWaveSol_iff] at hsol
  have hfun : (fun r' t' ↦ t' * r' ^ (κ₂ - 1) * (r' * derivR σ r' t' + κ₁ * σ r' t')) =
      fun r' t' ↦ t' * (r' ^ (κ₂ - 1) * (r' * derivR σ r' t' + κ₁ * σ r' t')) := by
    ext r' t'; ring
  rw [isConservationLawRT_iff, hfun, derivR_t_mul, table4_general_derivR_kappa2 hr hσ, hsol,
    table4_general_derivT_t_mul hF hσ κ₂ r t]; ring

/-- Third general conservation law in Table 4 (multiplier `r^{1 + κ₁}`). -/
theorem table4_general_conslaw3 {κ₁ κ₂ : ℝ} {F : ℝ → ℝ} {σ : ℝ → ℝ → ℝ} {r t : ℝ}
    (hr : 0 < r) (hσ : IsSmoothRT 3 σ) (hF : ContDiff ℝ 2 F)
    (hsol : IsGeneralizedStressWaveSol κ₁ κ₂ F σ r t) :
    IsConservationLawRT
      (fun r' t' ↦ r' ^ κ₁ * (r' * derivR σ r' t' - (1 - κ₂) * σ r' t'))
      (fun r' t' ↦ -r' ^ (1 + κ₁) * derivT σ r' t' * deriv F (σ r' t')) r t := by
  rw [isGeneralizedStressWaveSol_iff] at hsol
  rw [isConservationLawRT_iff, table4_general_derivR_kappa1 hr hσ, hsol,
    table4_general_derivT_neg_mul hF hσ (1 + κ₁) r t]; ring

/-- Fourth general conservation law in Table 4 (multiplier `t r^{1 + κ₁}`). -/
theorem table4_general_conslaw4 {κ₁ κ₂ : ℝ} {F : ℝ → ℝ} {σ : ℝ → ℝ → ℝ} {r t : ℝ}
    (hr : 0 < r) (hσ : IsSmoothRT 3 σ) (hF : ContDiff ℝ 2 F)
    (hsol : IsGeneralizedStressWaveSol κ₁ κ₂ F σ r t) :
    IsConservationLawRT
      (fun r' t' ↦ t' * r' ^ κ₁ * (r' * derivR σ r' t' - (1 - κ₂) * σ r' t'))
      (fun r' t' ↦ r' ^ (κ₁ + 1) *
        (F (σ r' t') - t' * derivT σ r' t' * deriv F (σ r' t'))) r t := by
  rw [isGeneralizedStressWaveSol_iff] at hsol
  have hfun : (fun r' t' ↦ t' * r' ^ κ₁ * (r' * derivR σ r' t' - (1 - κ₂) * σ r' t')) =
      fun r' t' ↦ t' * (r' ^ κ₁ * (r' * derivR σ r' t' - (1 - κ₂) * σ r' t')) := by
    ext r' t'; ring
  rw [isConservationLawRT_iff, hfun, derivR_t_mul, table4_general_derivR_kappa1 hr hσ, hsol,
    table4_general_derivT_t_mul hF hσ (κ₁ + 1) r t, add_comm κ₁ 1]; ring

/-! ### Power-law constitutive function `F(s) = s (β + s²)^n` and Table 4 specializations -/

/-- Derivative identity `d/ds [s (β + s²)^n] = (β + s²)^{n-1} (β + (2n + 1) s²)` for
`0 < β + s²`. -/
theorem deriv_stressPowerLaw {β n s : ℝ} (hpos : 0 < β + s ^ 2) :
    deriv (fun s' ↦ s' * (β + s' ^ 2) ^ n) s =
      (β + s ^ 2) ^ (n - 1) * (β + (2 * n + 1) * s ^ 2) := by
  have hd_base : HasDerivAt (fun s' : ℝ ↦ β + s' ^ 2) (2 * s) s := by
    simpa [Pi.add_def] using (hasDerivAt_const s β).add ((hasDerivAt_id s).pow 2)
  have hd_pow : HasDerivAt (fun s' : ℝ ↦ (β + s' ^ 2) ^ n)
      (n * (β + s ^ 2) ^ (n - 1) * (2 * s)) s := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).comp s hd_base
  have hd_all : HasDerivAt (fun s' : ℝ ↦ s' * (β + s' ^ 2) ^ n)
      (1 * (β + s ^ 2) ^ n + s * (n * (β + s ^ 2) ^ (n - 1) * (2 * s))) s := by
    simpa [Pi.mul_def] using (hasDerivAt_id s).mul hd_pow
  rw [hd_all.deriv, ← rpow_pred_mul_self_sw hpos (a := n)]; ring

/-- Smoothness `ContDiff ℝ 2` of `s ↦ s (β + s²)^n` when `0 < β`. -/
theorem contDiff_stressPowerLaw {β n : ℝ} (hβ : 0 < β) :
    ContDiff ℝ 2 (fun s : ℝ ↦ s * (β + s ^ 2) ^ n) := by
  refine contDiff_id.mul (contDiff_iff_contDiffAt.mpr fun s ↦ ?_)
  exact (Real.contDiffAt_rpow_const (Or.inl (by linarith [sq_nonneg s]))).comp s
    (contDiff_const.add (contDiff_id.pow 2)).contDiffAt

private lemma stressPowerLaw_split {β n s : ℝ} (hpos : 0 < β + s ^ 2) :
    s * (β + s ^ 2) ^ n = (β + s ^ 2) ^ (n - 1) * (s * (β + s ^ 2)) := by
  rw [← rpow_pred_mul_self_sw hpos (a := n)]; ring

/-- Fifth row in Table 4 (Kambapalli wave equation, multiplier `1 / r`). -/
theorem table4_kambapalli_conslaw1 {β n : ℝ} {σ : ℝ → ℝ → ℝ} {r t : ℝ}
    (hr : 0 < r) (hβ : 0 < β) (hσ : IsSmoothRT 3 σ)
    (hsol : IsGeneralizedStressWaveSol 2 (-1) (fun s ↦ s * (β + s ^ 2) ^ n) σ r t) :
    IsConservationLawRT
      (fun r' t' ↦ (1 / r' ^ 2) * (r' * derivR σ r' t' + 2 * σ r' t'))
      (fun r' t' ↦ -(1 / r') * derivT σ r' t' * (β + σ r' t' ^ 2) ^ (n - 1) *
        (β + (2 * n + 1) * σ r' t' ^ 2)) r t := by
  refine isConservationLawRT_congr ?_ ?_
    (table4_general_conslaw1 hr hσ (contDiff_stressPowerLaw hβ) hsol)
  · filter_upwards [Ioi_mem_nhds hr] with r' hr'; rw [rpow_neg_two_eq hr']
  · filter_upwards with t'
    rw [Real.rpow_neg_one, deriv_stressPowerLaw (by linarith [sq_nonneg (σ r t')])]; ring

/-- Sixth row in Table 4 (Kambapalli wave equation, multiplier `t / r`). -/
theorem table4_kambapalli_conslaw2 {β n : ℝ} {σ : ℝ → ℝ → ℝ} {r t : ℝ}
    (hr : 0 < r) (hβ : 0 < β) (hσ : IsSmoothRT 3 σ)
    (hsol : IsGeneralizedStressWaveSol 2 (-1) (fun s ↦ s * (β + s ^ 2) ^ n) σ r t) :
    IsConservationLawRT
      (fun r' t' ↦ (t' / r' ^ 2) * (r' * derivR σ r' t' + 2 * σ r' t'))
      (fun r' t' ↦ (1 / r') * (β + σ r' t' ^ 2) ^ (n - 1) *
        (σ r' t' * (β + σ r' t' ^ 2) -
          t' * derivT σ r' t' * (β + (2 * n + 1) * σ r' t' ^ 2))) r t := by
  refine isConservationLawRT_congr ?_ ?_
    (table4_general_conslaw2 hr hσ (contDiff_stressPowerLaw hβ) hsol)
  · filter_upwards [Ioi_mem_nhds hr] with r' hr'; rw [rpow_neg_two_eq hr']; ring
  · filter_upwards with t'
    have hpos : 0 < β + σ r t' ^ 2 := by linarith [sq_nonneg (σ r t')]
    rw [Real.rpow_neg_one, deriv_stressPowerLaw hpos, stressPowerLaw_split hpos]; ring

/-- Seventh row in Table 4 (Kambapalli wave equation, multiplier `r³`). -/
theorem table4_kambapalli_conslaw3 {β n : ℝ} {σ : ℝ → ℝ → ℝ} {r t : ℝ}
    (hr : 0 < r) (hβ : 0 < β) (hσ : IsSmoothRT 3 σ)
    (hsol : IsGeneralizedStressWaveSol 2 (-1) (fun s ↦ s * (β + s ^ 2) ^ n) σ r t) :
    IsConservationLawRT
      (fun r' t' ↦ r' ^ 2 * (r' * derivR σ r' t' - 2 * σ r' t'))
      (fun r' t' ↦ -r' ^ 3 * derivT σ r' t' * (β + σ r' t' ^ 2) ^ (n - 1) *
        (β + (2 * n + 1) * σ r' t' ^ 2)) r t := by
  refine isConservationLawRT_congr ?_ ?_
    (table4_general_conslaw3 hr hσ (contDiff_stressPowerLaw hβ) hsol)
  · filter_upwards with r'; norm_num [Real.rpow_two]
  · filter_upwards with t'
    have h3 : r ^ (1 + (2 : ℝ)) = r ^ (3 : ℕ) := by
      rw [show (1 + (2 : ℝ)) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    rw [h3, deriv_stressPowerLaw (by linarith [sq_nonneg (σ r t')])]; ring

/-- Eighth row in Table 4 (Kambapalli wave equation, multiplier `t r³`). -/
theorem table4_kambapalli_conslaw4 {β n : ℝ} {σ : ℝ → ℝ → ℝ} {r t : ℝ}
    (hr : 0 < r) (hβ : 0 < β) (hσ : IsSmoothRT 3 σ)
    (hsol : IsGeneralizedStressWaveSol 2 (-1) (fun s ↦ s * (β + s ^ 2) ^ n) σ r t) :
    IsConservationLawRT
      (fun r' t' ↦ t' * r' ^ 2 * (r' * derivR σ r' t' - 2 * σ r' t'))
      (fun r' t' ↦ r' ^ 3 * (β + σ r' t' ^ 2) ^ (n - 1) *
        (σ r' t' * (β + σ r' t' ^ 2) -
          t' * derivT σ r' t' * (β + (2 * n + 1) * σ r' t' ^ 2))) r t := by
  refine isConservationLawRT_congr ?_ ?_
    (table4_general_conslaw4 hr hσ (contDiff_stressPowerLaw hβ) hsol)
  · filter_upwards with r'; norm_num [Real.rpow_two]
  · filter_upwards with t'
    have hpos : 0 < β + σ r t' ^ 2 := by linarith [sq_nonneg (σ r t')]
    have h3 : r ^ ((2 : ℝ) + 1) = r ^ (3 : ℕ) := by
      rw [show ((2 : ℝ) + 1) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    rw [h3, deriv_stressPowerLaw hpos, stressPowerLaw_split hpos]; ring

/-- Ninth row in Table 4 (Magan wave equation, multiplier `1`). -/
theorem table4_magan_conslaw1 {β n : ℝ} {σ : ℝ → ℝ → ℝ} {r t : ℝ}
    (hr : 0 < r) (hβ : 0 < β) (hσ : IsSmoothRT 3 σ)
    (hsol : IsGeneralizedStressWaveSol 1 0 (fun s ↦ s * (β + s ^ 2) ^ n) σ r t) :
    IsConservationLawRT
      (fun r' t' ↦ (1 / r') * (r' * derivR σ r' t' + σ r' t'))
      (fun r' t' ↦ -derivT σ r' t' * (β + σ r' t' ^ 2) ^ (n - 1) *
        (β + (2 * n + 1) * σ r' t' ^ 2)) r t := by
  refine isConservationLawRT_congr ?_ ?_
    (table4_general_conslaw1 hr hσ (contDiff_stressPowerLaw hβ) hsol)
  · filter_upwards with r'; rw [zero_sub, Real.rpow_neg_one, one_div, one_mul]
  · filter_upwards with t'
    rw [Real.rpow_zero, deriv_stressPowerLaw (by linarith [sq_nonneg (σ r t')])]; ring

/-- Tenth row in Table 4 (Magan wave equation, multiplier `t`). -/
theorem table4_magan_conslaw2 {β n : ℝ} {σ : ℝ → ℝ → ℝ} {r t : ℝ}
    (hr : 0 < r) (hβ : 0 < β) (hσ : IsSmoothRT 3 σ)
    (hsol : IsGeneralizedStressWaveSol 1 0 (fun s ↦ s * (β + s ^ 2) ^ n) σ r t) :
    IsConservationLawRT
      (fun r' t' ↦ (t' / r') * (r' * derivR σ r' t' + σ r' t'))
      (fun r' t' ↦ (β + σ r' t' ^ 2) ^ (n - 1) *
        (σ r' t' * (β + σ r' t' ^ 2) -
          t' * derivT σ r' t' * (β + (2 * n + 1) * σ r' t' ^ 2))) r t := by
  refine isConservationLawRT_congr ?_ ?_
    (table4_general_conslaw2 hr hσ (contDiff_stressPowerLaw hβ) hsol)
  · filter_upwards with r'; rw [zero_sub, Real.rpow_neg_one, one_mul]; ring
  · filter_upwards with t'
    have hpos : 0 < β + σ r t' ^ 2 := by linarith [sq_nonneg (σ r t')]
    rw [Real.rpow_zero, deriv_stressPowerLaw hpos, stressPowerLaw_split hpos]; ring

/-- Eleventh row in Table 4 (Magan wave equation, multiplier `r²`). -/
theorem table4_magan_conslaw3 {β n : ℝ} {σ : ℝ → ℝ → ℝ} {r t : ℝ}
    (hr : 0 < r) (hβ : 0 < β) (hσ : IsSmoothRT 3 σ)
    (hsol : IsGeneralizedStressWaveSol 1 0 (fun s ↦ s * (β + s ^ 2) ^ n) σ r t) :
    IsConservationLawRT
      (fun r' t' ↦ r' * (r' * derivR σ r' t' - σ r' t'))
      (fun r' t' ↦ -r' ^ 2 * derivT σ r' t' * (β + σ r' t' ^ 2) ^ (n - 1) *
        (β + (2 * n + 1) * σ r' t' ^ 2)) r t := by
  refine isConservationLawRT_congr ?_ ?_
    (table4_general_conslaw3 hr hσ (contDiff_stressPowerLaw hβ) hsol)
  · filter_upwards with r'; rw [Real.rpow_one, sub_zero, one_mul]
  · filter_upwards with t'
    rw [one_add_one_eq_two, Real.rpow_two,
      deriv_stressPowerLaw (by linarith [sq_nonneg (σ r t')])]; ring

/-- Twelfth row in Table 4 (Magan wave equation, multiplier `t r²`). -/
theorem table4_magan_conslaw4 {β n : ℝ} {σ : ℝ → ℝ → ℝ} {r t : ℝ}
    (hr : 0 < r) (hβ : 0 < β) (hσ : IsSmoothRT 3 σ)
    (hsol : IsGeneralizedStressWaveSol 1 0 (fun s ↦ s * (β + s ^ 2) ^ n) σ r t) :
    IsConservationLawRT
      (fun r' t' ↦ t' * r' * (r' * derivR σ r' t' - σ r' t'))
      (fun r' t' ↦ r' ^ 2 * (β + σ r' t' ^ 2) ^ (n - 1) *
        (σ r' t' * (β + σ r' t' ^ 2) -
          t' * derivT σ r' t' * (β + (2 * n + 1) * σ r' t' ^ 2))) r t := by
  refine isConservationLawRT_congr ?_ ?_
    (table4_general_conslaw4 hr hσ (contDiff_stressPowerLaw hβ) hsol)
  · filter_upwards with r'; rw [Real.rpow_one, sub_zero, one_mul]
  · filter_upwards with t'
    have hpos : 0 < β + σ r t' ^ 2 := by linarith [sq_nonneg (σ r t')]
    rw [one_add_one_eq_two, Real.rpow_two, deriv_stressPowerLaw hpos,
      stressPowerLaw_split hpos]; ring

/-- Joint non-vacuity instantiation of Table 4 on a `t`-dependent polynomial solution of
`IsGeneralizedStressWaveSol` with nonlinear `F(s) = s²`. -/
theorem exists_nontrivial_table4_conslaw :
    ∃ (κ₁ κ₂ : ℝ) (F : ℝ → ℝ) (σ : ℝ → ℝ → ℝ),
      ContDiff ℝ 2 F ∧ IsSmoothRT 3 σ ∧ σ 1 1 ≠ 0 ∧ derivT σ 1 1 ≠ 0 ∧
        (∀ r t, 0 < r → IsGeneralizedStressWaveSol κ₁ κ₂ F σ r t) ∧
        (∀ r t, 0 < r → IsConservationLawRT
          (fun r' t' ↦ r' ^ (κ₂ - 1) * (r' * derivR σ r' t' + κ₁ * σ r' t'))
          (fun r' t' ↦ -r' ^ κ₂ * derivT σ r' t' * deriv F (σ r' t')) r t) := by
  rcases exists_nontrivial_generalizedCylindricalSol with
    ⟨κ₁, κ₂, _, F, σ, _, _, hF, hσ, _, hσ11, hσt11, _, _, _, hwave⟩
  exact ⟨κ₁, κ₂, F, σ, hF, hσ, hσ11, hσt11,
    fun r t hr ↦ hwave r t hr.ne',
    fun r t hr ↦ table4_general_conslaw1 hr hσ hF (hwave r t hr.ne')⟩

end

end Papers.arxiv_2512_13062
