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

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Multiplier Method for Generalized Cylindrical Wave Models

Formalizes Subsection 4.1 of Hereman and Naz (`arXiv:2512.13062`): the parameterized first-order
cylindrical system combining the Kambapalli et al. (2014) and Magan et al. (2020) models,
elimination of the displacement field `u` to obtain the generalized cylindrical stress wave
equation, the overdetermined system of 11 multiplier determining equations and its 3-parameter
solution family, Table 3 conservation laws, the combined law `(\ref{CL_gen})`, and a joint
non-vacuity polynomial witness outside the Kambapalli/Magan parameterizations.

## Main declarations

* `Papers.arxiv_2512_13062.IsGeneralizedCylindricalSol`,
  `Papers.arxiv_2512_13062.IsGeneralizedStressWaveSol`,
  `Papers.arxiv_2512_13062.isGeneralizedStressWaveSol_of_isGeneralizedCylindricalSol`:
  first-order cylindrical system `(\ref{general1})`–`(\ref{general2})` and elimination of `u`.
* `Papers.arxiv_2512_13062.isGeneralizedStressWaveSol_kambapalli`,
  `Papers.arxiv_2512_13062.isGeneralizedStressWaveSol_magan`: specializations to
  `(\ref{kambapalli-wave-eq})` and `(\ref{magan-wave-eq})`.
* `Papers.arxiv_2512_13062.jetDerivR`..`jetDerivUT`,
  `Papers.arxiv_2512_13062.IsMultiplierDeterminingSystem`,
  `Papers.arxiv_2512_13062.genMultiplier1`, `Papers.arxiv_2512_13062.genMultiplier2`,
  `Papers.arxiv_2512_13062.genMultiplier_isMultiplierDeterminingSystem`: 11 multiplier
  determining equations `(\ref{overdetermined_system_multipliers_general})` and the 3-parameter
  solution family `(\ref{gen_multipliers})`.
* `Papers.arxiv_2512_13062.table3_conslaw1`–`table3_conslaw3`,
  `Papers.arxiv_2512_13062.generalCylindrical_conslaw_combined`: Table 3 and `(\ref{CL_gen})`.
* `Papers.arxiv_2512_13062.exists_nontrivial_generalizedCylindricalSol`: joint non-vacuity
  witness outside the Kambapalli/Magan parameterizations.

## Source correspondence

* `arXiv:2512.13062` (`Hereman-Naz-OCNMP-Bluman-Issue-paper-17124-Dec23-2025.tex`), Subsection 4.1
  (`\ref{cons-laws-multiplier}`), `(\ref{general1})`–`(\ref{general2})`,
  `(\ref{Kambapalli_Magan_Combined_PDE})`, `(\ref{kambapalli-wave-eq})`,
  `(\ref{magan-wave-eq})`, `(\ref{overdetermined_system_multipliers_general})`,
  `(\ref{gen_multipliers})`, `(\ref{CL_gen})`, and Table 3.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2512_13062

public section

/-! ### Private calculus and conservation-law helpers -/

private lemma rpow_pred_mul_self {r a : ℝ} (hr : 0 < r) : r ^ (a - 1) * r = r ^ a := by
  conv_rhs => rw [← sub_add_cancel a 1, Real.rpow_add hr, Real.rpow_one]

private lemma differentiableAt_rpow_r {r a : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (fun r' : ℝ ↦ r' ^ a) r :=
  (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).differentiableAt

private lemma differentiableAt_var (x : ℝ) : DifferentiableAt ℝ (fun y : ℝ ↦ y) x :=
  differentiableAt_id

private lemma isConservationLawRT_add {Tr₁ Tt₁ Tr₂ Tt₂ : ℝ → ℝ → ℝ} {r t : ℝ}
    (hR1 : DifferentiableAt ℝ (fun r' ↦ Tr₁ r' t) r)
    (hR2 : DifferentiableAt ℝ (fun r' ↦ Tr₂ r' t) r)
    (hT1 : DifferentiableAt ℝ (fun t' ↦ Tt₁ r t') t)
    (hT2 : DifferentiableAt ℝ (fun t' ↦ Tt₂ r t') t)
    (h1 : IsConservationLawRT Tr₁ Tt₁ r t) (h2 : IsConservationLawRT Tr₂ Tt₂ r t) :
    IsConservationLawRT (fun r' t' ↦ Tr₁ r' t' + Tr₂ r' t')
      (fun r' t' ↦ Tt₁ r' t' + Tt₂ r' t') r t := by
  rw [isConservationLawRT_iff, derivR_def, derivT_def, deriv_fun_add hR1 hR2, deriv_fun_add hT1 hT2]
  rw [isConservationLawRT_iff, derivR_def, derivT_def] at h1 h2; linarith

private lemma isConservationLawRT_const_mul (c : ℝ) {Tr Tt : ℝ → ℝ → ℝ} {r t : ℝ}
    (hR : DifferentiableAt ℝ (fun r' ↦ Tr r' t) r)
    (hT : DifferentiableAt ℝ (fun t' ↦ Tt r t') t)
    (h : IsConservationLawRT Tr Tt r t) :
    IsConservationLawRT (fun r' t' ↦ c * Tr r' t') (fun r' t' ↦ c * Tt r' t') r t := by
  rw [isConservationLawRT_iff, derivR_def, derivT_def, deriv_const_mul c hR, deriv_const_mul c hT]
  rw [isConservationLawRT_iff, derivR_def, derivT_def] at h; linear_combination c * h

/-! ### Subsection 4.1: Generalized cylindrical system and stress wave equation -/

/-- Solution predicate at `(r, t)` for the parameterized cylindrical first-order system
`σ_r + κ₁ σ / r = δ u_{tt}` and `u_r + κ₂ u / r = (1 / δ) F(σ)`
(`(\ref{general1})`–`(\ref{general2})`). -/
@[expose] noncomputable def IsGeneralizedCylindricalSol (κ₁ κ₂ δ : ℝ) (F : ℝ → ℝ)
    (σ u : ℝ → ℝ → ℝ) (r t : ℝ) : Prop :=
  derivR σ r t + κ₁ * σ r t / r = δ * derivTT u r t ∧
    derivR u r t + κ₂ * u r t / r = (1 / δ) * F (σ r t)

@[simp]
theorem isGeneralizedCylindricalSol_iff (κ₁ κ₂ δ : ℝ) (F : ℝ → ℝ)
    (σ u : ℝ → ℝ → ℝ) (r t : ℝ) :
    IsGeneralizedCylindricalSol κ₁ κ₂ δ F σ u r t ↔
      derivR σ r t + κ₁ * σ r t / r = δ * derivTT u r t ∧
        derivR u r t + κ₂ * u r t / r = (1 / δ) * F (σ r t) :=
  Iff.rfl

/-- Solution predicate at `(r, t)` for the generalized cylindrical stress wave equation
`σ_{rr} + (κ₁ + κ₂) σ_r / r - κ₁ (1 - κ₂) σ / r² = F(σ)_{tt}`
(`(\ref{Kambapalli_Magan_Combined_PDE})`). -/
@[expose] noncomputable def IsGeneralizedStressWaveSol (κ₁ κ₂ : ℝ) (F : ℝ → ℝ)
    (σ : ℝ → ℝ → ℝ) (r t : ℝ) : Prop :=
  derivRR σ r t + (κ₁ + κ₂) * derivR σ r t / r - κ₁ * (1 - κ₂) * σ r t / r ^ 2 =
    derivTT (fun r' t' ↦ F (σ r' t')) r t

@[simp]
theorem isGeneralizedStressWaveSol_iff (κ₁ κ₂ : ℝ) (F : ℝ → ℝ) (σ : ℝ → ℝ → ℝ) (r t : ℝ) :
    IsGeneralizedStressWaveSol κ₁ κ₂ F σ r t ↔
      derivRR σ r t + (κ₁ + κ₂) * derivR σ r t / r - κ₁ * (1 - κ₂) * σ r t / r ^ 2 =
        derivTT (fun r' t' ↦ F (σ r' t')) r t :=
  Iff.rfl

/-- Eliminating `u` from `(\ref{general1})`–`(\ref{general2})` yields the generalized stress wave
equation `(\ref{Kambapalli_Magan_Combined_PDE})`. -/
theorem isGeneralizedStressWaveSol_of_isGeneralizedCylindricalSol {κ₁ κ₂ δ : ℝ} {F : ℝ → ℝ}
    {σ u : ℝ → ℝ → ℝ} {r t : ℝ} (hδ : δ ≠ 0) (hr : r ≠ 0)
    (hσ : IsSmoothRT 3 σ) (hu : IsSmoothRT 3 u) (hF : ContDiff ℝ 2 F)
    (hsol : ∀ r' t', r' ≠ 0 → IsGeneralizedCylindricalSol κ₁ κ₂ δ F σ u r' t') :
    IsGeneralizedStressWaveSol κ₁ κ₂ F σ r t := by
  have heq_r : (fun r' ↦ derivR σ r' t + κ₁ * σ r' t / r') =ᶠ[nhds r]
      (fun r' ↦ δ * derivTT u r' t) := by
    filter_upwards [isOpen_ne.mem_nhds hr] with r' hr'; exact (hsol r' t hr').1
  have hd_eq : derivR (fun r' t' ↦ derivR σ r' t' + κ₁ * σ r' t' / r') r t =
      derivR (fun r' t' ↦ δ * derivTT u r' t') r t := heq_r.deriv_eq
  have hd_σr := (hσ.smooth_derivR (by decide : (2 : ℕ∞) + 1 ≤ 3)).differentiableAt_r
    (by decide) r t
  have hd_σ := hσ.differentiableAt_r (by decide) r t
  have hd_inv : DifferentiableAt ℝ (fun r' : ℝ ↦ r'⁻¹) r := differentiableAt_inv hr
  have hd_div : DifferentiableAt ℝ (fun r' ↦ κ₁ * σ r' t / r') r := by
    simpa [div_eq_mul_inv, mul_assoc] using (hd_σ.fun_mul hd_inv).const_mul κ₁
  have hlhs : derivR (fun r' t' ↦ derivR σ r' t' + κ₁ * σ r' t' / r') r t =
      derivRR σ r t + κ₁ * (derivR σ r t * r⁻¹ + σ r t * (-r⁻¹ ^ 2)) := by
    rw [derivR_add hd_σr hd_div]
    have h1 : derivR (fun r' t' ↦ κ₁ * σ r' t' / r') r t =
        κ₁ * (derivR σ r t * r⁻¹ + σ r t * (-r⁻¹ ^ 2)) := by
      have hmul : (fun r' ↦ κ₁ * σ r' t / r') = fun r' ↦ κ₁ * (σ r' t * r'⁻¹) := by ext r'; ring
      rw [derivR_def, hmul, deriv_const_mul_field, deriv_fun_mul hd_σ hd_inv, deriv_inv]
      change κ₁ * (derivR σ r t * r⁻¹ + σ r t * -(r ^ 2)⁻¹) = _; ring
    rw [h1]; rfl
  have hFσ : IsSmoothRT 2 (fun r' t' ↦ F (σ r' t')) :=
    hF.comp (hσ.of_le (by decide : (2 : ℕ∞) ≤ 3))
  have hFσ1 := hFσ.smooth_derivT (by decide : (1 : ℕ∞) + 1 ≤ 2)
  have hu1 := hu.smooth_derivT (by decide : (1 : ℕ∞) + 1 ≤ 3)
  have heq_t : (fun t' ↦ derivR u r t') =
      fun t' ↦ (1 / δ) * F (σ r t') + (-(κ₂ / r)) * u r t' := by
    ext t'; have h2 := (hsol r t' hr).2
    calc derivR u r t' = (1 / δ) * F (σ r t') - κ₂ * u r t' / r := by linarith
      _ = (1 / δ) * F (σ r t') + (-(κ₂ / r)) * u r t' := by ring
  have hfun2 : (fun t' ↦ derivT (derivR u) r t') =
      fun t' ↦ (1 / δ) * derivT (fun r' s ↦ F (σ r' s)) r t' +
        (-(κ₂ / r)) * derivT u r t' := by
    ext t'
    rw [derivT_def, heq_t, deriv_fun_add ((hFσ.differentiableAt_t (by decide) r t').const_mul _)
      ((hu.differentiableAt_t (by decide) r t').const_mul _),
      deriv_const_mul_field, deriv_const_mul_field]; rfl
  have hrhs : derivR (fun r' t' ↦ δ * derivTT u r' t') r t =
      derivTT (fun r' t' ↦ F (σ r' t')) r t -
        (κ₂ / r) * (derivR σ r t + κ₁ * σ r t / r) := by
    rw [derivR_const_mul]
    change δ * derivRTT u r t = _
    rw [hu.derivRTT_eq_derivTTR le_rfl r t]
    change δ * derivT (fun r' t' ↦ derivT (derivR u) r' t') r t = _
    rw [derivT_def, hfun2, deriv_fun_add ((hFσ1.differentiableAt_t le_rfl r t).const_mul _)
      ((hu1.differentiableAt_t le_rfl r t).const_mul _),
      deriv_const_mul_field, deriv_const_mul_field]
    have hsol1 : δ * derivTT u r t = derivR σ r t + κ₁ * σ r t / r := (hsol r t hr).1.symm
    calc
      δ * ((1 / δ) * derivTT (fun r' t' ↦ F (σ r' t')) r t + (-(κ₂ / r)) * derivTT u r t) =
        derivTT (fun r' t' ↦ F (σ r' t')) r t - (κ₂ / r) * (δ * derivTT u r t) := by
          field_simp [hδ]; ring
      _ = derivTT (fun r' t' ↦ F (σ r' t')) r t -
            (κ₂ / r) * (derivR σ r t + κ₁ * σ r t / r) := by rw [hsol1]
  rw [hlhs, hrhs] at hd_eq; rw [isGeneralizedStressWaveSol_iff]
  have hfinal : derivRR σ r t + (κ₁ + κ₂) * derivR σ r t / r - κ₁ * (1 - κ₂) * σ r t / r ^ 2 =
      derivRR σ r t + κ₁ * (derivR σ r t * r⁻¹ + σ r t * (-r⁻¹ ^ 2)) +
        (κ₂ / r) * (derivR σ r t + κ₁ * σ r t / r) := by field_simp; ring
  linarith

/-- Specialization of `(\ref{Kambapalli_Magan_Combined_PDE})` to the Kambapalli et al. (2014)
wave equation `(\ref{kambapalli-wave-eq})` (`κ₁ = 2`, `κ₂ = -1`, `F(σ) = σ (β + σ²)^n`). -/
theorem isGeneralizedStressWaveSol_kambapalli {δ β n : ℝ} {σ u : ℝ → ℝ → ℝ} {r t : ℝ}
    (hδ : δ ≠ 0) (hr : r ≠ 0) (hσ : IsSmoothRT 3 σ) (hu : IsSmoothRT 3 u)
    (hF : ContDiff ℝ 2 (fun s ↦ s * (β + s ^ 2) ^ n))
    (hsol : ∀ r' t', r' ≠ 0 →
      IsGeneralizedCylindricalSol 2 (-1) δ (fun s ↦ s * (β + s ^ 2) ^ n) σ u r' t') :
    derivRR σ r t + derivR σ r t / r - 4 * σ r t / r ^ 2 =
      derivTT (fun r' t' ↦ σ r' t' * (β + σ r' t' ^ 2) ^ n) r t := by
  have h := isGeneralizedStressWaveSol_of_isGeneralizedCylindricalSol
    (r := r) (t := t) hδ hr hσ hu hF hsol
  rw [isGeneralizedStressWaveSol_iff] at h
  linarith [show (2 + (-1 : ℝ)) * derivR σ r t / r = derivR σ r t / r by ring,
    show (2 : ℝ) * (1 - (-1 : ℝ)) * σ r t / r ^ 2 = 4 * σ r t / r ^ 2 by ring]

/-- Specialization of `(\ref{Kambapalli_Magan_Combined_PDE})` to the Magan et al. (2020)
wave equation `(\ref{magan-wave-eq})` (`κ₁ = 1`, `κ₂ = 0`, `F(σ) = σ (β + σ²)^n`). -/
theorem isGeneralizedStressWaveSol_magan {δ β n : ℝ} {σ u : ℝ → ℝ → ℝ} {r t : ℝ}
    (hδ : δ ≠ 0) (hr : r ≠ 0) (hσ : IsSmoothRT 3 σ) (hu : IsSmoothRT 3 u)
    (hF : ContDiff ℝ 2 (fun s ↦ s * (β + s ^ 2) ^ n))
    (hsol : ∀ r' t', r' ≠ 0 →
      IsGeneralizedCylindricalSol 1 0 δ (fun s ↦ s * (β + s ^ 2) ^ n) σ u r' t') :
    derivRR σ r t + derivR σ r t / r - σ r t / r ^ 2 =
      derivTT (fun r' t' ↦ σ r' t' * (β + σ r' t' ^ 2) ^ n) r t := by
  have h := isGeneralizedStressWaveSol_of_isGeneralizedCylindricalSol
    (r := r) (t := t) hδ hr hσ hu hF hsol
  rw [isGeneralizedStressWaveSol_iff] at h
  linarith [show (1 + (0 : ℝ)) * derivR σ r t / r = derivR σ r t / r by ring,
    show (1 : ℝ) * (1 - (0 : ℝ)) * σ r t / r ^ 2 = σ r t / r ^ 2 by ring]

/-! ### Subsection 4.1: Overdetermined system of 11 multiplier determining equations -/

/-- Partial derivative `∂Λ / ∂r` of a 6-variable jet function `Λ(r, t, σ, u, σ_t, u_t)`. -/
@[expose] noncomputable def jetDerivR (Λ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (r t σ u σ_t u_t : ℝ) : ℝ := deriv (fun r' ↦ Λ r' t σ u σ_t u_t) r

/-- Partial derivative `∂Λ / ∂t` of a 6-variable jet function `Λ(r, t, σ, u, σ_t, u_t)`. -/
@[expose] noncomputable def jetDerivT (Λ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (r t σ u σ_t u_t : ℝ) : ℝ := deriv (fun t' ↦ Λ r t' σ u σ_t u_t) t

/-- Partial derivative `∂Λ / ∂σ` of a 6-variable jet function `Λ(r, t, σ, u, σ_t, u_t)`. -/
@[expose] noncomputable def jetDerivSigma (Λ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (r t σ u σ_t u_t : ℝ) : ℝ := deriv (fun σ' ↦ Λ r t σ' u σ_t u_t) σ

/-- Partial derivative `∂Λ / ∂u` of a 6-variable jet function `Λ(r, t, σ, u, σ_t, u_t)`. -/
@[expose] noncomputable def jetDerivU (Λ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (r t σ u σ_t u_t : ℝ) : ℝ := deriv (fun u' ↦ Λ r t σ u' σ_t u_t) u

/-- Partial derivative `∂Λ / ∂σ_t` of a 6-variable jet function `Λ(r, t, σ, u, σ_t, u_t)`. -/
@[expose] noncomputable def jetDerivSigmaT (Λ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (r t σ u σ_t u_t : ℝ) : ℝ := deriv (fun σ_t' ↦ Λ r t σ u σ_t' u_t) σ_t

/-- Partial derivative `∂Λ / ∂u_t` of a 6-variable jet function `Λ(r, t, σ, u, σ_t, u_t)`. -/
@[expose] noncomputable def jetDerivUT (Λ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (r t σ u σ_t u_t : ℝ) : ℝ := deriv (fun u_t' ↦ Λ r t σ u σ_t u_t') u_t

theorem jetDerivR_def (Λ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (r t σ u σ_t u_t : ℝ) :
    jetDerivR Λ r t σ u σ_t u_t = deriv (fun r' ↦ Λ r' t σ u σ_t u_t) r := rfl

theorem jetDerivT_def (Λ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (r t σ u σ_t u_t : ℝ) :
    jetDerivT Λ r t σ u σ_t u_t = deriv (fun t' ↦ Λ r t' σ u σ_t u_t) t := rfl

theorem jetDerivSigma_def (Λ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (r t σ u σ_t u_t : ℝ) :
    jetDerivSigma Λ r t σ u σ_t u_t = deriv (fun σ' ↦ Λ r t σ' u σ_t u_t) σ := rfl

theorem jetDerivU_def (Λ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (r t σ u σ_t u_t : ℝ) :
    jetDerivU Λ r t σ u σ_t u_t = deriv (fun u' ↦ Λ r t σ u' σ_t u_t) u := rfl

theorem jetDerivSigmaT_def (Λ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (r t σ u σ_t u_t : ℝ) :
    jetDerivSigmaT Λ r t σ u σ_t u_t = deriv (fun σ_t' ↦ Λ r t σ u σ_t' u_t) σ_t := rfl

theorem jetDerivUT_def (Λ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (r t σ u σ_t u_t : ℝ) :
    jetDerivUT Λ r t σ u σ_t u_t = deriv (fun u_t' ↦ Λ r t σ u σ_t u_t') u_t := rfl

/-- The overdetermined system of 11 multiplier determining equations
`(\ref{overdetermined_system_multipliers_general})` for `Λ¹(r, t, σ, u, σ_t, u_t)`
and `Λ²(r, t, σ, u, σ_t, u_t)`. -/
@[expose] noncomputable def IsMultiplierDeterminingSystem (κ₁ κ₂ δ : ℝ) (F : ℝ → ℝ)
    (Λ₁ Λ₂ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (r t σ u σ_t u_t : ℝ) : Prop :=
  jetDerivSigmaT Λ₁ r t σ u σ_t u_t = 0 ∧
  jetDerivUT (jetDerivUT Λ₁) r t σ u σ_t u_t = 0 ∧
  jetDerivSigma Λ₁ r t σ u σ_t u_t = 0 ∧
  jetDerivUT Λ₂ r t σ u σ_t u_t = 0 ∧
  jetDerivSigmaT (jetDerivSigmaT Λ₂) r t σ u σ_t u_t = 0 ∧
  jetDerivUT Λ₁ r t σ u σ_t u_t + jetDerivSigmaT Λ₂ r t σ u σ_t u_t = 0 ∧
  jetDerivU Λ₁ r t σ u σ_t u_t - jetDerivSigma Λ₂ r t σ u σ_t u_t -
    jetDerivUT (jetDerivT Λ₁) r t σ u σ_t u_t -
    u_t * jetDerivUT (jetDerivU Λ₁) r t σ u σ_t u_t = 0 ∧
  jetDerivU Λ₁ r t σ u σ_t u_t - jetDerivSigma Λ₂ r t σ u σ_t u_t +
    jetDerivSigmaT (jetDerivT Λ₂) r t σ u σ_t u_t +
    u_t * jetDerivSigmaT (jetDerivU Λ₂) r t σ u σ_t u_t +
    σ_t * jetDerivSigmaT (jetDerivSigma Λ₂) r t σ u σ_t u_t = 0 ∧
  2 * jetDerivU Λ₁ r t σ u σ_t u_t + jetDerivUT (jetDerivT Λ₁) r t σ u σ_t u_t +
    u_t * jetDerivUT (jetDerivU Λ₁) r t σ u σ_t u_t = 0 ∧
  (jetDerivSigmaT (jetDerivT Λ₂) r t σ u σ_t u_t - jetDerivSigma Λ₂ r t σ u σ_t u_t +
    u_t * jetDerivSigmaT (jetDerivU Λ₂) r t σ u σ_t u_t +
    σ_t * jetDerivSigmaT (jetDerivSigma Λ₂) r t σ u σ_t u_t) * F σ +
    (σ_t * jetDerivSigmaT Λ₂ r t σ u σ_t u_t - Λ₂ r t σ u σ_t u_t) * deriv F σ +
    (δ / r) * (κ₂ * u * (jetDerivSigma Λ₂ r t σ u σ_t u_t -
      u_t * jetDerivSigmaT (jetDerivU Λ₂) r t σ u σ_t u_t -
      σ_t * jetDerivSigmaT (jetDerivSigma Λ₂) r t σ u σ_t u_t -
      jetDerivSigmaT (jetDerivT Λ₂) r t σ u σ_t u_t) +
      κ₁ * Λ₁ r t σ u σ_t u_t - r * jetDerivR Λ₁ r t σ u σ_t u_t -
      κ₂ * u_t * jetDerivSigmaT Λ₂ r t σ u σ_t u_t) = 0 ∧
  jetDerivU Λ₂ r t σ u σ_t u_t * F σ + δ * jetDerivR Λ₂ r t σ u σ_t u_t +
    δ ^ 2 * (jetDerivU (jetDerivU Λ₁) r t σ u σ_t u_t * u_t ^ 2 +
      jetDerivT (jetDerivT Λ₁) r t σ u σ_t u_t +
      2 * jetDerivU (jetDerivT Λ₁) r t σ u σ_t u_t * u_t) -
    (δ / r) * (κ₁ * σ * (jetDerivU Λ₁ r t σ u σ_t u_t -
      u_t * jetDerivU (jetDerivUT Λ₁) r t σ u σ_t u_t -
      jetDerivT (jetDerivUT Λ₁) r t σ u σ_t u_t) +
      κ₂ * u * jetDerivU Λ₂ r t σ u σ_t u_t + κ₂ * Λ₂ r t σ u σ_t u_t -
      κ₁ * σ_t * jetDerivUT Λ₁ r t σ u σ_t u_t) = 0

theorem isMultiplierDeterminingSystem_iff (κ₁ κ₂ δ : ℝ) (F : ℝ → ℝ)
    (Λ₁ Λ₂ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (r t σ u σ_t u_t : ℝ) :
    IsMultiplierDeterminingSystem κ₁ κ₂ δ F Λ₁ Λ₂ r t σ u σ_t u_t ↔
      jetDerivSigmaT Λ₁ r t σ u σ_t u_t = 0 ∧
      jetDerivUT (jetDerivUT Λ₁) r t σ u σ_t u_t = 0 ∧
      jetDerivSigma Λ₁ r t σ u σ_t u_t = 0 ∧
      jetDerivUT Λ₂ r t σ u σ_t u_t = 0 ∧
      jetDerivSigmaT (jetDerivSigmaT Λ₂) r t σ u σ_t u_t = 0 ∧
      jetDerivUT Λ₁ r t σ u σ_t u_t + jetDerivSigmaT Λ₂ r t σ u σ_t u_t = 0 ∧
      jetDerivU Λ₁ r t σ u σ_t u_t - jetDerivSigma Λ₂ r t σ u σ_t u_t -
        jetDerivUT (jetDerivT Λ₁) r t σ u σ_t u_t -
        u_t * jetDerivUT (jetDerivU Λ₁) r t σ u σ_t u_t = 0 ∧
      jetDerivU Λ₁ r t σ u σ_t u_t - jetDerivSigma Λ₂ r t σ u σ_t u_t +
        jetDerivSigmaT (jetDerivT Λ₂) r t σ u σ_t u_t +
        u_t * jetDerivSigmaT (jetDerivU Λ₂) r t σ u σ_t u_t +
        σ_t * jetDerivSigmaT (jetDerivSigma Λ₂) r t σ u σ_t u_t = 0 ∧
      2 * jetDerivU Λ₁ r t σ u σ_t u_t + jetDerivUT (jetDerivT Λ₁) r t σ u σ_t u_t +
        u_t * jetDerivUT (jetDerivU Λ₁) r t σ u σ_t u_t = 0 ∧
      (jetDerivSigmaT (jetDerivT Λ₂) r t σ u σ_t u_t - jetDerivSigma Λ₂ r t σ u σ_t u_t +
        u_t * jetDerivSigmaT (jetDerivU Λ₂) r t σ u σ_t u_t +
        σ_t * jetDerivSigmaT (jetDerivSigma Λ₂) r t σ u σ_t u_t) * F σ +
        (σ_t * jetDerivSigmaT Λ₂ r t σ u σ_t u_t - Λ₂ r t σ u σ_t u_t) * deriv F σ +
        (δ / r) * (κ₂ * u * (jetDerivSigma Λ₂ r t σ u σ_t u_t -
          u_t * jetDerivSigmaT (jetDerivU Λ₂) r t σ u σ_t u_t -
          σ_t * jetDerivSigmaT (jetDerivSigma Λ₂) r t σ u σ_t u_t -
          jetDerivSigmaT (jetDerivT Λ₂) r t σ u σ_t u_t) +
          κ₁ * Λ₁ r t σ u σ_t u_t - r * jetDerivR Λ₁ r t σ u σ_t u_t -
          κ₂ * u_t * jetDerivSigmaT Λ₂ r t σ u σ_t u_t) = 0 ∧
      jetDerivU Λ₂ r t σ u σ_t u_t * F σ + δ * jetDerivR Λ₂ r t σ u σ_t u_t +
        δ ^ 2 * (jetDerivU (jetDerivU Λ₁) r t σ u σ_t u_t * u_t ^ 2 +
          jetDerivT (jetDerivT Λ₁) r t σ u σ_t u_t +
          2 * jetDerivU (jetDerivT Λ₁) r t σ u σ_t u_t * u_t) -
        (δ / r) * (κ₁ * σ * (jetDerivU Λ₁ r t σ u σ_t u_t -
          u_t * jetDerivU (jetDerivUT Λ₁) r t σ u σ_t u_t -
          jetDerivT (jetDerivUT Λ₁) r t σ u σ_t u_t) +
          κ₂ * u * jetDerivU Λ₂ r t σ u σ_t u_t + κ₂ * Λ₂ r t σ u σ_t u_t -
          κ₁ * σ_t * jetDerivUT Λ₁ r t σ u σ_t u_t) = 0 :=
  Iff.rfl

/-- First component `Λ¹` of the 3-parameter multiplier family `(\ref{gen_multipliers})`. -/
@[expose] noncomputable def genMultiplier1 (c₁ c₂ c₃ κ₁ κ₂ r t _σ _u _σ_t u_t : ℝ) : ℝ :=
  c₁ * r ^ κ₁ + c₂ * t * r ^ κ₁ - c₃ * r ^ (κ₁ + κ₂) * u_t

/-- Second component `Λ²` of the 3-parameter multiplier family `(\ref{gen_multipliers})`. -/
@[expose] noncomputable def genMultiplier2 (c₃ κ₁ κ₂ r _t _σ _u σ_t _u_t : ℝ) : ℝ :=
  c₃ * r ^ (κ₁ + κ₂) * σ_t

theorem genMultiplier1_def (c₁ c₂ c₃ κ₁ κ₂ r t σ u σ_t u_t : ℝ) :
    genMultiplier1 c₁ c₂ c₃ κ₁ κ₂ r t σ u σ_t u_t =
      c₁ * r ^ κ₁ + c₂ * t * r ^ κ₁ - c₃ * r ^ (κ₁ + κ₂) * u_t := rfl

theorem genMultiplier2_def (c₃ κ₁ κ₂ r t σ u σ_t u_t : ℝ) :
    genMultiplier2 c₃ κ₁ κ₂ r t σ u σ_t u_t = c₃ * r ^ (κ₁ + κ₂) * σ_t := rfl

/-- The 3-parameter multiplier family `(\ref{gen_multipliers})` satisfies all 11 determining
equations `(\ref{overdetermined_system_multipliers_general})` for arbitrary `F` on `r > 0`. -/
theorem genMultiplier_isMultiplierDeterminingSystem {r : ℝ} (hr : 0 < r)
    (t σ u σ_t u_t c₁ c₂ c₃ κ₁ κ₂ δ : ℝ) (F : ℝ → ℝ) :
    IsMultiplierDeterminingSystem κ₁ κ₂ δ F
      (genMultiplier1 c₁ c₂ c₃ κ₁ κ₂) (genMultiplier2 c₃ κ₁ κ₂) r t σ u σ_t u_t := by
  let Λ₁ := genMultiplier1 c₁ c₂ c₃ κ₁ κ₂
  let Λ₂ := genMultiplier2 c₃ κ₁ κ₂
  have hΛ₁_σt : ∀ r' t' σ' u' σ_t' u_t', jetDerivSigmaT Λ₁ r' t' σ' u' σ_t' u_t' = 0 :=
    fun _ _ _ _ σ_t' _ ↦ deriv_const σ_t' _
  have hΛ₁_σ : ∀ r' t' σ' u' σ_t' u_t', jetDerivSigma Λ₁ r' t' σ' u' σ_t' u_t' = 0 :=
    fun _ _ σ' _ _ _ ↦ deriv_const σ' _
  have hΛ₁_u : ∀ r' t' σ' u' σ_t' u_t', jetDerivU Λ₁ r' t' σ' u' σ_t' u_t' = 0 :=
    fun _ _ _ u' _ _ ↦ deriv_const u' _
  have hΛ₁_ut : ∀ r' t' σ' u' σ_t' u_t',
      jetDerivUT Λ₁ r' t' σ' u' σ_t' u_t' = -c₃ * r' ^ (κ₁ + κ₂) := by
    intro r' t' σ' u' σ_t' u_t'
    have hfun : (fun u_t'' ↦ Λ₁ r' t' σ' u' σ_t' u_t'') =
        fun u_t'' ↦ (c₁ * r' ^ κ₁ + c₂ * t' * r' ^ κ₁) + (-c₃ * r' ^ (κ₁ + κ₂)) * u_t'' := by
      ext u_t''; dsimp [Λ₁, genMultiplier1]; ring
    rw [jetDerivUT, hfun, deriv_const_add, deriv_const_mul_field, deriv_id'']; ring
  have hΛ₁_t : ∀ r' t' σ' u' σ_t' u_t', jetDerivT Λ₁ r' t' σ' u' σ_t' u_t' = c₂ * r' ^ κ₁ := by
    intro r' t' σ' u' σ_t' u_t'
    have hfun : (fun t'' ↦ Λ₁ r' t'' σ' u' σ_t' u_t') =
        fun t'' ↦ (c₁ * r' ^ κ₁ - c₃ * r' ^ (κ₁ + κ₂) * u_t') + (c₂ * r' ^ κ₁) * t'' := by
      ext t''; dsimp [Λ₁, genMultiplier1]; ring
    rw [jetDerivT, hfun, deriv_const_add, deriv_const_mul_field, deriv_id'']; ring
  have hΛ₁_r : jetDerivR Λ₁ r t σ u σ_t u_t =
      c₁ * (κ₁ * r ^ (κ₁ - 1)) + c₂ * t * (κ₁ * r ^ (κ₁ - 1)) -
        c₃ * u_t * ((κ₁ + κ₂) * r ^ (κ₁ + κ₂ - 1)) := by
    have hd1 := (differentiableAt_rpow_r hr (a := κ₁)).const_mul c₁
    have hd2 := (differentiableAt_rpow_r hr (a := κ₁)).const_mul (c₂ * t)
    have hd3 := (differentiableAt_rpow_r hr (a := κ₁ + κ₂)).const_mul (c₃ * u_t)
    have hfun : (fun r' ↦ Λ₁ r' t σ u σ_t u_t) =
        fun r' ↦ (c₁ * r' ^ κ₁ + (c₂ * t) * r' ^ κ₁) - (c₃ * u_t) * r' ^ (κ₁ + κ₂) := by
      ext r'; dsimp [Λ₁, genMultiplier1]; ring
    rw [jetDerivR, hfun, deriv_fun_sub (hd1.fun_add hd2) hd3, deriv_fun_add hd1 hd2,
      deriv_const_mul_field, deriv_const_mul_field, deriv_const_mul_field,
      (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).deriv,
      (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).deriv]
  have hΛ₂_ut : ∀ r' t' σ' u' σ_t' u_t', jetDerivUT Λ₂ r' t' σ' u' σ_t' u_t' = 0 :=
    fun _ _ _ _ _ u_t' ↦ deriv_const u_t' _
  have hΛ₂_σ : ∀ r' t' σ' u' σ_t' u_t', jetDerivSigma Λ₂ r' t' σ' u' σ_t' u_t' = 0 :=
    fun _ _ σ' _ _ _ ↦ deriv_const σ' _
  have hΛ₂_u : ∀ r' t' σ' u' σ_t' u_t', jetDerivU Λ₂ r' t' σ' u' σ_t' u_t' = 0 :=
    fun _ _ _ u' _ _ ↦ deriv_const u' _
  have hΛ₂_t : ∀ r' t' σ' u' σ_t' u_t', jetDerivT Λ₂ r' t' σ' u' σ_t' u_t' = 0 :=
    fun _ t' _ _ _ _ ↦ deriv_const t' _
  have hΛ₂_σt : ∀ r' t' σ' u' σ_t' u_t',
      jetDerivSigmaT Λ₂ r' t' σ' u' σ_t' u_t' = c₃ * r' ^ (κ₁ + κ₂) := by
    intro r' _ _ _ σ_t' _
    rw [jetDerivSigmaT]
    change deriv (fun σ_t'' ↦ (c₃ * r' ^ (κ₁ + κ₂)) * σ_t'') σ_t' = _
    rw [deriv_const_mul_field, deriv_id'', mul_one]
  have hΛ₂_r : jetDerivR Λ₂ r t σ u σ_t u_t = c₃ * σ_t * ((κ₁ + κ₂) * r ^ (κ₁ + κ₂ - 1)) := by
    have hfun : (fun r' ↦ Λ₂ r' t σ u σ_t u_t) = fun r' ↦ (c₃ * σ_t) * r' ^ (κ₁ + κ₂) := by
      ext r'; dsimp [Λ₂, genMultiplier2]; ring
    rw [jetDerivR, hfun, deriv_const_mul_field, (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).deriv]
  have h1 : jetDerivUT (jetDerivUT Λ₁) r t σ u σ_t u_t = 0 := by
    rw [jetDerivUT]; simp only [hΛ₁_ut, deriv_const]
  have h2 : jetDerivSigmaT (jetDerivSigmaT Λ₂) r t σ u σ_t u_t = 0 := by
    rw [jetDerivSigmaT]; simp only [hΛ₂_σt, deriv_const]
  have h3 : jetDerivUT (jetDerivT Λ₁) r t σ u σ_t u_t = 0 := by
    rw [jetDerivUT]; simp only [hΛ₁_t, deriv_const]
  have h4 : jetDerivUT (jetDerivU Λ₁) r t σ u σ_t u_t = 0 := by
    rw [jetDerivUT]; simp only [hΛ₁_u, deriv_const]
  have h5 : jetDerivSigmaT (jetDerivT Λ₂) r t σ u σ_t u_t = 0 := by
    rw [jetDerivSigmaT]; simp only [hΛ₂_t, deriv_const]
  have h6 : jetDerivSigmaT (jetDerivU Λ₂) r t σ u σ_t u_t = 0 := by
    rw [jetDerivSigmaT]; simp only [hΛ₂_u, deriv_const]
  have h7 : jetDerivSigmaT (jetDerivSigma Λ₂) r t σ u σ_t u_t = 0 := by
    rw [jetDerivSigmaT]; simp only [hΛ₂_σ, deriv_const]
  have h8 : jetDerivU (jetDerivU Λ₁) r t σ u σ_t u_t = 0 := by
    rw [jetDerivU]; simp only [hΛ₁_u, deriv_const]
  have h9 : jetDerivT (jetDerivT Λ₁) r t σ u σ_t u_t = 0 := by
    rw [jetDerivT]; simp only [hΛ₁_t, deriv_const]
  have h10 : jetDerivU (jetDerivT Λ₁) r t σ u σ_t u_t = 0 := by
    rw [jetDerivU]; simp only [hΛ₁_t, deriv_const]
  have h11 : jetDerivU (jetDerivUT Λ₁) r t σ u σ_t u_t = 0 := by
    rw [jetDerivU]; simp only [hΛ₁_ut, deriv_const]
  have h12 : jetDerivT (jetDerivUT Λ₁) r t σ u σ_t u_t = 0 := by
    rw [jetDerivT]; simp only [hΛ₁_ut, deriv_const]
  refine ⟨hΛ₁_σt r t σ u σ_t u_t, h1, hΛ₁_σ r t σ u σ_t u_t, hΛ₂_ut r t σ u σ_t u_t, h2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hΛ₁_ut, hΛ₂_σt]; ring
  · rw [hΛ₁_u, hΛ₂_σ, h3, h4]; ring
  · rw [hΛ₁_u, hΛ₂_σ, h5, h6, h7]; ring
  · rw [hΛ₁_u, h3, h4]; ring
  · rw [h5, hΛ₂_σ, h6, h7, hΛ₂_σt, hΛ₁_r]
    dsimp [Λ₁, Λ₂, genMultiplier1, genMultiplier2]
    rw [← rpow_pred_mul_self hr (a := κ₁), ← rpow_pred_mul_self hr (a := κ₁ + κ₂)]
    field_simp [hr.ne']; ring
  · rw [hΛ₂_u, hΛ₂_r, h8, h9, h10, hΛ₁_u, h11, h12, hΛ₁_ut]
    dsimp [Λ₂, genMultiplier2]
    rw [← rpow_pred_mul_self hr (a := κ₁ + κ₂)]
    field_simp [hr.ne']; ring

/-! ### Subsection 4.1: Conservation laws in Table 3 and `(\ref{CL_gen})` -/

/-- First conservation law in Table 3 (`\ref{Kambapalli_Magan_Combined_SYS_CLs}`, multiplier
`(r^{κ₁}, 0)`): `D_r (r^{κ₁} σ) + D_t (-δ r^{κ₁} u_t) = 0`. -/
theorem table3_conslaw1 {κ₁ κ₂ δ : ℝ} {F : ℝ → ℝ} {σ u : ℝ → ℝ → ℝ} {r t : ℝ}
    (hr : 0 < r) (hσ : IsSmoothRT 3 σ) (hu : IsSmoothRT 3 u)
    (hsol : IsGeneralizedCylindricalSol κ₁ κ₂ δ F σ u r t) :
    IsConservationLawRT (fun r' t' ↦ r' ^ κ₁ * σ r' t')
      (fun r' t' ↦ -δ * r' ^ κ₁ * derivT u r' t') r t := by
  have hd_ut := (hu.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)).differentiableAt_t
    (by decide) r t
  rw [isConservationLawRT_iff, derivR_def,
    deriv_fun_mul (differentiableAt_rpow_r hr) (hσ.differentiableAt_r (by decide) r t)]
  have h1 : deriv (fun r' : ℝ ↦ r' ^ κ₁) r = κ₁ * r ^ (κ₁ - 1) :=
    (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).deriv
  have h2 : derivT (fun r' t' ↦ -δ * r' ^ κ₁ * derivT u r' t') r t =
      (-δ * r ^ κ₁) * derivTT u r t := by
    have hfun : (fun t' ↦ -δ * r ^ κ₁ * derivT u r t') =
        fun t' ↦ (-δ * r ^ κ₁) * derivT u r t' := by ext t'; ring
    rw [derivT_def, hfun, deriv_const_mul _ hd_ut]; rfl
  rw [h1, h2, ← rpow_pred_mul_self hr (a := κ₁)]
  have hsol1 := hsol.1
  change κ₁ * r ^ (κ₁ - 1) * σ r t + r ^ (κ₁ - 1) * r * derivR σ r t +
    -δ * (r ^ (κ₁ - 1) * r) * derivTT u r t = 0
  calc
    κ₁ * r ^ (κ₁ - 1) * σ r t + r ^ (κ₁ - 1) * r * derivR σ r t +
        -δ * (r ^ (κ₁ - 1) * r) * derivTT u r t =
      r ^ (κ₁ - 1) * r * ((derivR σ r t + κ₁ * σ r t / r) - δ * derivTT u r t) := by
        field_simp [hr.ne']; ring
    _ = 0 := by rw [hsol1]; ring

/-- Second conservation law in Table 3 (`\ref{Kambapalli_Magan_Combined_SYS_CLs}`, multiplier
`(t r^{κ₁}, 0)`): `D_r (r^{κ₁} t σ) + D_t (δ r^{κ₁} (u - t u_t)) = 0`. -/
theorem table3_conslaw2 {κ₁ κ₂ δ : ℝ} {F : ℝ → ℝ} {σ u : ℝ → ℝ → ℝ} {r t : ℝ}
    (hr : 0 < r) (hσ : IsSmoothRT 3 σ) (hu : IsSmoothRT 3 u)
    (hsol : IsGeneralizedCylindricalSol κ₁ κ₂ δ F σ u r t) :
    IsConservationLawRT (fun r' t' ↦ r' ^ κ₁ * t' * σ r' t')
      (fun r' t' ↦ δ * r' ^ κ₁ * (u r' t' - t' * derivT u r' t')) r t := by
  have hd_u := hu.differentiableAt_t (by decide) r t
  have hd_ut := (hu.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)).differentiableAt_t
    (by decide) r t
  rw [isConservationLawRT_iff]
  have hTr : derivR (fun r' t' ↦ r' ^ κ₁ * t' * σ r' t') r t =
      t * (κ₁ * r ^ (κ₁ - 1) * σ r t + r ^ κ₁ * derivR σ r t) := by
    have hfun : (fun r' ↦ r' ^ κ₁ * t * σ r' t) = fun r' ↦ t * (r' ^ κ₁ * σ r' t) := by
      ext r'; ring
    rw [derivR_def, hfun, deriv_const_mul_field,
      deriv_fun_mul (differentiableAt_rpow_r hr) (hσ.differentiableAt_r (by decide) r t),
      (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).deriv]; rfl
  have hTt : derivT (fun r' t' ↦ δ * r' ^ κ₁ * (u r' t' - t' * derivT u r' t')) r t =
      -δ * r ^ κ₁ * t * derivTT u r t := by
    rw [derivT_def, deriv_const_mul_field,
      deriv_fun_sub hd_u ((differentiableAt_var t).fun_mul hd_ut),
      deriv_fun_mul (differentiableAt_var t) hd_ut, deriv_id'']
    change δ * r ^ κ₁ * (derivT u r t - (1 * derivT u r t + t * derivTT u r t)) = _
    ring
  rw [hTr, hTt, ← rpow_pred_mul_self hr (a := κ₁)]
  have hsol1 := hsol.1
  calc
    t * (κ₁ * r ^ (κ₁ - 1) * σ r t + r ^ (κ₁ - 1) * r * derivR σ r t) +
        -δ * (r ^ (κ₁ - 1) * r) * t * derivTT u r t =
      t * (r ^ (κ₁ - 1) * r) * ((derivR σ r t + κ₁ * σ r t / r) - δ * derivTT u r t) := by
        field_simp [hr.ne']; ring
    _ = 0 := by rw [hsol1]; ring

/-- Third conservation law in Table 3 (`\ref{Kambapalli_Magan_Combined_SYS_CLs}`, multiplier
`(-r^{κ₁ + κ₂} u_t, r^{κ₁ + κ₂} σ_t)`), where `G'(σ) = F(σ)`. -/
theorem table3_conslaw3 {κ₁ κ₂ δ : ℝ} {F G : ℝ → ℝ} {σ u : ℝ → ℝ → ℝ} {r t : ℝ}
    (hG : ∀ s, HasDerivAt G (F s) s) (hr : 0 < r) (hδ : δ ≠ 0)
    (hσ : IsSmoothRT 3 σ) (hu : IsSmoothRT 3 u)
    (hsol : ∀ r' t', 0 < r' → IsGeneralizedCylindricalSol κ₁ κ₂ δ F σ u r' t') :
    IsConservationLawRT (fun r' t' ↦ r' ^ (κ₁ + κ₂) * u r' t' * derivT σ r' t')
      (fun r' t' ↦ r' ^ (κ₁ + κ₂) *
        ((δ / 2) * (derivT u r' t' ^ 2 - 2 * u r' t' * derivTT u r' t') -
          (1 / δ) * G (σ r' t'))) r t := by
  have hd_pow := differentiableAt_rpow_r hr (a := κ₁ + κ₂)
  have hd_ur := hu.differentiableAt_r (by decide) r t
  have hd_σt_r := (hσ.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)).differentiableAt_r
    (by decide) r t
  have hu1 : IsSmoothRT 2 (derivT u) := hu.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)
  have hu2 : IsSmoothRT 1 (derivTT u) := hu1.smooth_derivT (by decide : (1 : ℕ∞) + 1 ≤ 2)
  have hd_ut := hu1.differentiableAt_t (by decide) r t
  have hd_utt : DifferentiableAt ℝ (fun t' ↦ derivTT u r t') t :=
    hu2.differentiableAt_t le_rfl r t
  have hd_u_t := hu.differentiableAt_t (by decide) r t
  have hd_σ_t := hσ.differentiableAt_t (by decide) r t
  have heq_σr : (fun t' ↦ derivR σ r t') = fun t' ↦ δ * derivTT u r t' - κ₁ * σ r t' / r := by
    ext t'; linarith [(hsol r t' hr).1]
  have hTR_σ : derivTR σ r t = δ * derivTTT u r t - (κ₁ / r) * derivT σ r t := by
    rw [derivTR_def, derivT_def, heq_σr]
    have hfun : (fun t' ↦ δ * derivTT u r t' - κ₁ * σ r t' / r) =
        fun t' ↦ δ * derivTT u r t' + (-(κ₁ / r)) * σ r t' := by ext t'; ring
    rw [hfun, deriv_fun_add (hd_utt.const_mul δ) (hd_σ_t.const_mul (-(κ₁ / r))),
      deriv_const_mul_field, deriv_const_mul_field]
    change δ * derivTTT u r t + -(κ₁ / r) * derivT σ r t = _; ring
  have hTr : derivR (fun r' t' ↦ r' ^ (κ₁ + κ₂) * u r' t' * derivT σ r' t') r t =
      ((κ₁ + κ₂) * r ^ (κ₁ + κ₂ - 1) * u r t + r ^ (κ₁ + κ₂) * derivR u r t) * derivT σ r t +
        r ^ (κ₁ + κ₂) * u r t * derivRT σ r t := by
    rw [derivR_def, deriv_fun_mul (hd_pow.fun_mul hd_ur) hd_σt_r, deriv_fun_mul hd_pow hd_ur,
      (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).deriv]; rfl
  have hTt : derivT (fun r' t' ↦ r' ^ (κ₁ + κ₂) *
      ((δ / 2) * (derivT u r' t' ^ 2 - 2 * u r' t' * derivTT u r' t') -
        (1 / δ) * G (σ r' t'))) r t =
      r ^ (κ₁ + κ₂) * (-δ * u r t * derivTTT u r t - (1 / δ) * (F (σ r t) * derivT σ r t)) := by
    have hd_sq : DifferentiableAt ℝ (fun t' ↦ derivT u r t' ^ 2) t := hd_ut.pow 2
    have hd_prod : DifferentiableAt ℝ (fun t' ↦ (2 * u r t') * derivTT u r t') t :=
      (hd_u_t.const_mul 2).fun_mul hd_utt
    have hd_G : DifferentiableAt ℝ (fun t' ↦ G (σ r t')) t :=
      ((hG (σ r t)).comp t hd_σ_t.hasDerivAt).differentiableAt
    have hfun : (fun t' ↦ r ^ (κ₁ + κ₂) *
        ((δ / 2) * (derivT u r t' ^ 2 - 2 * u r t' * derivTT u r t') -
          (1 / δ) * G (σ r t'))) =
        fun t' ↦ r ^ (κ₁ + κ₂) *
          ((δ / 2) * (derivT u r t' ^ 2 - (2 * u r t') * derivTT u r t') -
            (1 / δ) * G (σ r t')) := by ext t'; ring
    have hsq : deriv (fun t' ↦ derivT u r t' ^ 2) t =
        (2 : ℕ) * derivT u r t ^ (2 - 1) * derivTT u r t :=
      (hd_ut.hasDerivAt.pow 2).deriv
    have hcompG : deriv (fun y ↦ G (σ r y)) t = F (σ r t) * derivT σ r t :=
      ((hG (σ r t)).comp t hd_σ_t.hasDerivAt).deriv
    rw [derivT_def, hfun, deriv_const_mul_field,
      deriv_fun_sub ((hd_sq.fun_sub hd_prod).const_mul (δ / 2)) (hd_G.const_mul (1 / δ)),
      deriv_const_mul_field, deriv_const_mul_field, deriv_fun_sub hd_sq hd_prod,
      hsq, deriv_fun_mul (hd_u_t.const_mul 2) hd_utt, deriv_const_mul_field, hcompG]
    change r ^ (κ₁ + κ₂) * ((δ / 2) * (2 * derivT u r t ^ 1 * derivTT u r t -
      (2 * derivT u r t * derivTT u r t + 2 * u r t * derivTTT u r t)) -
      (1 / δ) * (F (σ r t) * derivT σ r t)) = _; ring
  rw [isConservationLawRT_iff, hTr, hTt, hσ.derivRT_eq_derivTR (by decide) r t, hTR_σ]
  have hur : derivR u r t = (1 / δ) * F (σ r t) - κ₂ * u r t / r := by linarith [(hsol r t hr).2]
  rw [hur, ← rpow_pred_mul_self hr (a := κ₁ + κ₂)]
  field_simp [hr.ne', hδ]; ring

/-- Combined 3-parameter conservation law `(\ref{CL_gen})` for system
`(\ref{general1})`–`(\ref{general2})`. -/
theorem generalCylindrical_conslaw_combined {c₁ c₂ c₃ κ₁ κ₂ δ : ℝ} {F G : ℝ → ℝ}
    {σ u : ℝ → ℝ → ℝ} {r t : ℝ}
    (hG : ∀ s, HasDerivAt G (F s) s) (hr : 0 < r) (hδ : δ ≠ 0)
    (hσ : IsSmoothRT 3 σ) (hu : IsSmoothRT 3 u)
    (hsol : ∀ r' t', 0 < r' → IsGeneralizedCylindricalSol κ₁ κ₂ δ F σ u r' t') :
    IsConservationLawRT
      (fun r' t' ↦ c₁ * (r' ^ κ₁ * σ r' t') + c₂ * (r' ^ κ₁ * t' * σ r' t') +
        c₃ * (r' ^ (κ₁ + κ₂) * u r' t' * derivT σ r' t'))
      (fun r' t' ↦ c₁ * (-δ * r' ^ κ₁ * derivT u r' t') +
        c₂ * (δ * r' ^ κ₁ * (u r' t' - t' * derivT u r' t')) +
        c₃ * (r' ^ (κ₁ + κ₂) *
          ((δ / 2) * (derivT u r' t' ^ 2 - 2 * u r' t' * derivTT u r' t') -
            (1 / δ) * G (σ r' t')))) r t := by
  have hd_σr := hσ.differentiableAt_r (by decide) r t
  have hd_ur := hu.differentiableAt_r (by decide) r t
  have hd_σtr := (hσ.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)).differentiableAt_r
    (by decide) r t
  have hu1 := hu.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)
  have hd_ut := hu1.differentiableAt_t (by decide) r t
  have hd_utt := (hu1.smooth_derivT (by decide : (1 : ℕ∞) + 1 ≤ 2)).differentiableAt_t le_rfl r t
  have hd_ut_t := hu.differentiableAt_t (by decide) r t
  have hd_G :=
    ((hG (σ r t)).comp t (hσ.differentiableAt_t (by decide) r t).hasDerivAt).differentiableAt
  have hdR1 := (differentiableAt_rpow_r hr (a := κ₁)).fun_mul hd_σr
  have hdR2 := ((differentiableAt_rpow_r hr (a := κ₁)).mul_const t).fun_mul hd_σr
  have hdR3 := ((differentiableAt_rpow_r hr (a := κ₁ + κ₂)).fun_mul hd_ur).fun_mul hd_σtr
  have hdT1 := hd_ut.const_mul (-δ * r ^ κ₁)
  have hdT2 := (hd_ut_t.fun_sub ((differentiableAt_var t).fun_mul hd_ut)).const_mul (δ * r ^ κ₁)
  have hdT3 : DifferentiableAt ℝ (fun t' ↦ r ^ (κ₁ + κ₂) *
      ((δ / 2) * (derivT u r t' ^ 2 - 2 * u r t' * derivTT u r t') -
        (1 / δ) * G (σ r t'))) t :=
    ((((hd_ut.pow 2).fun_sub ((hd_ut_t.const_mul 2).fun_mul hd_utt)).const_mul (δ / 2)).fun_sub
      (hd_G.const_mul (1 / δ))).const_mul _
  have h1 := isConservationLawRT_const_mul c₁ hdR1 hdT1 (table3_conslaw1 hr hσ hu (hsol r t hr))
  have h2 := isConservationLawRT_const_mul c₂ hdR2 hdT2 (table3_conslaw2 hr hσ hu (hsol r t hr))
  have h3 := isConservationLawRT_const_mul c₃ hdR3 hdT3
    (table3_conslaw3 (r := r) (t := t) hG hr hδ hσ hu hsol)
  exact isConservationLawRT_add ((hdR1.const_mul c₁).fun_add (hdR2.const_mul c₂))
    (hdR3.const_mul c₃) ((hdT1.const_mul c₁).fun_add (hdT2.const_mul c₂)) (hdT3.const_mul c₃)
    (isConservationLawRT_add (hdR1.const_mul c₁) (hdR2.const_mul c₂) (hdT1.const_mul c₁)
      (hdT2.const_mul c₂) h1 h2) h3

/-! ### Joint non-vacuity polynomial witness -/

/-- Joint non-vacuity witness for `IsGeneralizedCylindricalSol` and `IsGeneralizedStressWaveSol`
outside the Kambapalli (`κ₁ = 2, κ₂ = -1`) and Magan (`κ₁ = 1, κ₂ = 0`) parameterizations,
with `(κ₁, κ₂, δ) = (4, -2, 1)`, nonlinear constitutive function `F(s) = s²`, non-constant stress
`σ(r, t) = 6 r³ t + (6 / 5) r⁸`, and displacement
`u(r, t) = 7 r² t³ + (36 / 5) r⁷ t² + (36 / 25) r¹² t + (12 / 125) r¹⁷`. -/
theorem exists_nontrivial_generalizedCylindricalSol :
    ∃ (κ₁ κ₂ δ : ℝ) (F : ℝ → ℝ) (σ u : ℝ → ℝ → ℝ),
      δ ≠ 0 ∧ ContDiff ℝ 2 F ∧ IsSmoothRT 3 σ ∧ IsSmoothRT 3 u ∧
        σ 1 1 ≠ 0 ∧ derivT σ 1 1 ≠ 0 ∧ u 1 1 ≠ 0 ∧ derivTTT u 1 1 ≠ 0 ∧
        (∀ r t, r ≠ 0 → IsGeneralizedCylindricalSol κ₁ κ₂ δ F σ u r t) ∧
        (∀ r t, r ≠ 0 → IsGeneralizedStressWaveSol κ₁ κ₂ F σ r t) := by
  let σ : ℝ → ℝ → ℝ := fun r t ↦ 6 * r ^ 3 * t + (6 / 5) * r ^ 8
  let u : ℝ → ℝ → ℝ := fun r t ↦
    7 * r ^ 2 * t ^ 3 + (36 / 5) * r ^ 7 * t ^ 2 + (36 / 25) * r ^ 12 * t + (12 / 125) * r ^ 17
  have hσ_sm : IsSmoothRT 3 σ := by
    rw [isSmoothRT_iff]
    exact ((contDiff_const.mul (contDiff_fst.pow 3)).mul contDiff_snd).add
      (contDiff_const.mul (contDiff_fst.pow 8))
  have hu_sm : IsSmoothRT 3 u := by
    rw [isSmoothRT_iff]
    exact ((((contDiff_const.mul (contDiff_fst.pow 2)).mul (contDiff_snd.pow 3)).add
      ((contDiff_const.mul (contDiff_fst.pow 7)).mul (contDiff_snd.pow 2))).add
      ((contDiff_const.mul (contDiff_fst.pow 12)).mul contDiff_snd)).add
      (contDiff_const.mul (contDiff_fst.pow 17))
  have hF_sm : ContDiff ℝ 2 (fun s : ℝ ↦ s ^ 2) := contDiff_id.pow 2
  have hσr : ∀ r t, derivR σ r t = 18 * r ^ 2 * t + (48 / 5) * r ^ 7 := fun r t ↦ by
    have hd : HasDerivAt (fun r' : ℝ ↦ 6 * r' ^ 3 * t + (6 / 5) * r' ^ 8)
        (6 * ((3 : ℕ) * r ^ (3 - 1)) * t + (6 / 5) * ((8 : ℕ) * r ^ (8 - 1))) r :=
      (((hasDerivAt_pow 3 r).const_mul 6).mul_const t).add
        ((hasDerivAt_pow 8 r).const_mul (6 / 5))
    rw [derivR_def, hd.deriv]; norm_num; ring
  have hσt : ∀ r t, derivT σ r t = 6 * r ^ 3 := fun r t ↦ by
    have hd : HasDerivAt (fun t' : ℝ ↦ 6 * r ^ 3 * t' + (6 / 5) * r ^ 8) ((6 * r ^ 3) * 1) t :=
      ((hasDerivAt_id' t).const_mul (6 * r ^ 3)).add_const ((6 / 5) * r ^ 8)
    rw [derivT_def, hd.deriv]; ring
  have hut : ∀ r t, derivT u r t =
      21 * r ^ 2 * t ^ 2 + (72 / 5) * r ^ 7 * t + (36 / 25) * r ^ 12 := fun r t ↦ by
    have hd : HasDerivAt (fun t' : ℝ ↦
        7 * r ^ 2 * t' ^ 3 + (36 / 5) * r ^ 7 * t' ^ 2 +
          (36 / 25) * r ^ 12 * t' + (12 / 125) * r ^ 17)
        (7 * r ^ 2 * ((3 : ℕ) * t ^ (3 - 1)) + (36 / 5) * r ^ 7 * ((2 : ℕ) * t ^ (2 - 1)) +
          (36 / 25) * r ^ 12 * 1) t :=
      ((((hasDerivAt_pow 3 t).const_mul (7 * r ^ 2)).add
        ((hasDerivAt_pow 2 t).const_mul ((36 / 5) * r ^ 7))).add
        ((hasDerivAt_id' t).const_mul ((36 / 25) * r ^ 12))).add_const ((12 / 125) * r ^ 17)
    rw [derivT_def, hd.deriv]; norm_num; ring
  have hutt : ∀ r t, derivTT u r t = 42 * r ^ 2 * t + (72 / 5) * r ^ 7 := fun r t ↦ by
    have hfun : (fun t' ↦ derivT u r t') =
        fun t' ↦ 21 * r ^ 2 * t' ^ 2 + (72 / 5) * r ^ 7 * t' + (36 / 25) * r ^ 12 :=
      funext (hut r)
    have hd : HasDerivAt (fun t' : ℝ ↦
        21 * r ^ 2 * t' ^ 2 + (72 / 5) * r ^ 7 * t' + (36 / 25) * r ^ 12)
        (21 * r ^ 2 * ((2 : ℕ) * t ^ (2 - 1)) + (72 / 5) * r ^ 7 * 1) t :=
      (((hasDerivAt_pow 2 t).const_mul (21 * r ^ 2)).add
        ((hasDerivAt_id' t).const_mul ((72 / 5) * r ^ 7))).add_const ((36 / 25) * r ^ 12)
    rw [derivTT_def, derivT_def, hfun, hd.deriv]; norm_num; ring
  have huttt : ∀ r t, derivTTT u r t = 42 * r ^ 2 := fun r t ↦ by
    have hfun : (fun t' ↦ derivTT u r t') = fun t' ↦ 42 * r ^ 2 * t' + (72 / 5) * r ^ 7 :=
      funext (hutt r)
    have hd : HasDerivAt (fun t' : ℝ ↦ 42 * r ^ 2 * t' + (72 / 5) * r ^ 7) ((42 * r ^ 2) * 1) t :=
      ((hasDerivAt_id' t).const_mul (42 * r ^ 2)).add_const ((72 / 5) * r ^ 7)
    rw [derivTTT_def, derivT_def, hfun, hd.deriv]; ring
  have hur : ∀ r t, derivR u r t =
      14 * r * t ^ 3 + (252 / 5) * r ^ 6 * t ^ 2 +
        (432 / 25) * r ^ 11 * t + (204 / 125) * r ^ 16 := fun r t ↦ by
    have hd : HasDerivAt (fun r' : ℝ ↦
        7 * r' ^ 2 * t ^ 3 + (36 / 5) * r' ^ 7 * t ^ 2 +
          (36 / 25) * r' ^ 12 * t + (12 / 125) * r' ^ 17)
        (7 * ((2 : ℕ) * r ^ (2 - 1)) * t ^ 3 + (36 / 5) * ((7 : ℕ) * r ^ (7 - 1)) * t ^ 2 +
          (36 / 25) * ((12 : ℕ) * r ^ (12 - 1)) * t + (12 / 125) * ((17 : ℕ) * r ^ (17 - 1))) r :=
      (((((hasDerivAt_pow 2 r).const_mul 7).mul_const (t ^ 3)).add
        (((hasDerivAt_pow 7 r).const_mul (36 / 5)).mul_const (t ^ 2))).add
        (((hasDerivAt_pow 12 r).const_mul (36 / 25)).mul_const t)).add
        ((hasDerivAt_pow 17 r).const_mul (12 / 125))
    rw [derivR_def, hd.deriv]; norm_num; ring
  have hsol : ∀ r t, r ≠ 0 →
      IsGeneralizedCylindricalSol 4 (-2) 1 (fun s ↦ s ^ 2) σ u r t := by
    intro r t hr
    rw [isGeneralizedCylindricalSol_iff, hσr, hutt, hur]
    constructor
    · field_simp [hr]; ring
    · dsimp only [σ, u]; field_simp [hr]; ring
  refine ⟨4, -2, 1, fun s ↦ s ^ 2, σ, u, one_ne_zero, hF_sm, hσ_sm, hu_sm, ?_, ?_, ?_, ?_,
    hsol, ?_⟩
  · dsimp only [σ]; norm_num
  · rw [hσt]; norm_num
  · dsimp only [u]; norm_num
  · rw [huttt]; norm_num
  · intro r t hr
    exact isGeneralizedStressWaveSol_of_isGeneralizedCylindricalSol one_ne_zero hr
      hσ_sm hu_sm hF_sm hsol

end

end Papers.arxiv_2512_13062
