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

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Characteristic Identity and Multiplier Uniqueness for Generalized Cylindrical Systems

Formalizes the off-shell characteristic divergence identity `(\ref{characteristics_equation_gen})`
and the completeness/uniqueness theorem for the 11 multiplier determining equations
`(\ref{overdetermined_system_multipliers_general})` from Section 4 of Hereman and Naz
(`arXiv:2512.13062`).

## Main declarations

* `Papers.arxiv_2512_13062.generalCylindrical_characteristic_identity`: off-shell characteristic
  identity `(\ref{characteristics_equation_gen})` linking `D_r T^r + D_t T^t` to
  `genMultiplier1 * E¹ + genMultiplier2 * E²`.
* `Papers.arxiv_2512_13062.eq_genMultiplier_of_isMultiplierDeterminingSystem`: general solution
  and uniqueness theorem showing every `C²` solution `(Λ₁, Λ₂)` of
  `IsMultiplierDeterminingSystem` on `0 < r` for arbitrary `C²` constitutive functions `F` has the
  3-parameter form `(genMultiplier1 c₁ c₂ c₃ κ₁ κ₂, genMultiplier2 c₃ κ₁ κ₂)`.

## Source correspondence

* `arXiv:2512.13062` (`Hereman-Naz-OCNMP-Bluman-Issue-paper-17124-Dec23-2025.tex`), Subsection 4.1
  (`\ref{cons-laws-multiplier}`), `(\ref{characteristics_equation_gen})`,
  `(\ref{overdetermined_system_multipliers_general})`, `(\ref{gen_multipliers})`, and
  `(\ref{CL_gen})`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2512_13062

public section

private lemma rpow_pred_mul_self_mu {r a : ℝ} (hr : 0 < r) : r ^ (a - 1) * r = r ^ a := by
  conv_rhs => rw [← sub_add_cancel a 1, Real.rpow_add hr, Real.rpow_one]

private lemma differentiableAt_rpow_r_mu {r a : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (fun r' : ℝ ↦ r' ^ a) r :=
  (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).differentiableAt

private lemma differentiableAt_var_mu (x : ℝ) : DifferentiableAt ℝ (fun y : ℝ ↦ y) x :=
  differentiableAt_id

/-- Off-shell characteristic divergence identity `(\ref{characteristics_equation_gen})` for the
3-parameter multipliers `genMultiplier1`, `genMultiplier2` and combined density-flux pair
`(\ref{CL_gen})` (retaining `-c₃ r^{κ₁+κ₂} u E¹` in the flux prior to elimination of `σ_r`). -/
theorem generalCylindrical_characteristic_identity {c₁ c₂ c₃ κ₁ κ₂ δ : ℝ} {F G : ℝ → ℝ}
    {σ u : ℝ → ℝ → ℝ} {r t : ℝ} (hG : ∀ s, HasDerivAt G (F s) s) (hr : 0 < r)
    (hδ : δ ≠ 0) (hσ : IsSmoothRT 3 σ) (hu : IsSmoothRT 3 u) :
    derivR
        (fun r' t' ↦ c₁ * (r' ^ κ₁ * σ r' t') + c₂ * (r' ^ κ₁ * t' * σ r' t') +
          c₃ * (r' ^ (κ₁ + κ₂) * u r' t' * derivT σ r' t')) r t +
      derivT
        (fun r' t' ↦ c₁ * (-δ * r' ^ κ₁ * derivT u r' t') +
          c₂ * (δ * r' ^ κ₁ * (u r' t' - t' * derivT u r' t')) +
          c₃ * (r' ^ (κ₁ + κ₂) *
            ((δ / 2) * (derivT u r' t' ^ 2 - 2 * u r' t' * derivTT u r' t') -
              (1 / δ) * G (σ r' t'))) -
          c₃ * (r' ^ (κ₁ + κ₂) * u r' t' *
            (derivR σ r' t' + κ₁ * σ r' t' / r' - δ * derivTT u r' t'))) r t =
      genMultiplier1 c₁ c₂ c₃ κ₁ κ₂ r t (σ r t) (u r t) (derivT σ r t) (derivT u r t) *
        (derivR σ r t + κ₁ * σ r t / r - δ * derivTT u r t) +
      genMultiplier2 c₃ κ₁ κ₂ r t (σ r t) (u r t) (derivT σ r t) (derivT u r t) *
        (derivR u r t + κ₂ * u r t / r - (1 / δ) * F (σ r t)) := by
  have hd_σr := hσ.differentiableAt_r (by decide) r t
  have hd_σt := hσ.differentiableAt_t (by decide) r t
  have hd_ur := hu.differentiableAt_r (by decide) r t
  have hd_ut_t := hu.differentiableAt_t (by decide) r t
  have hσr_s := hσ.smooth_derivR (by decide : (2 : ℕ∞) + 1 ≤ 3)
  have hσt_s := hσ.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)
  have hu1 := hu.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)
  have hu2 : IsSmoothRT 1 (derivTT u) := hu1.smooth_derivT (by decide : (1 : ℕ∞) + 1 ≤ 2)
  have hd_σtr := hσt_s.differentiableAt_r (by decide) r t
  have hd_σrt_t := hσr_s.differentiableAt_t (by decide) r t
  have hd_ut := hu1.differentiableAt_t (by decide) r t
  have hd_utt := hu2.differentiableAt_t le_rfl r t
  have hd_G : DifferentiableAt ℝ (fun y ↦ G (σ r y)) t :=
    ((hG (σ r t)).comp t hd_σt.hasDerivAt).differentiableAt
  have hdR1 := (differentiableAt_rpow_r_mu hr (a := κ₁)).fun_mul hd_σr
  have hdR2 := ((differentiableAt_rpow_r_mu hr (a := κ₁)).mul_const t).fun_mul hd_σr
  have hdR3 := ((differentiableAt_rpow_r_mu hr (a := κ₁ + κ₂)).fun_mul hd_ur).fun_mul hd_σtr
  have hdT1 := hd_ut.const_mul (-δ * r ^ κ₁)
  have hdT2 :=
    (hd_ut_t.fun_sub ((differentiableAt_var_mu t).fun_mul hd_ut)).const_mul (δ * r ^ κ₁)
  have hdT3 : DifferentiableAt ℝ (fun t' ↦ r ^ (κ₁ + κ₂) *
      ((δ / 2) * (derivT u r t' ^ 2 - 2 * u r t' * derivTT u r t') -
        (1 / δ) * G (σ r t'))) t :=
    ((((hd_ut.pow 2).fun_sub ((hd_ut_t.const_mul 2).fun_mul hd_utt)).const_mul (δ / 2)).fun_sub
      (hd_G.const_mul (1 / δ))).const_mul _
  have hdE1 : DifferentiableAt ℝ
      (fun t' ↦ derivR σ r t' + κ₁ * σ r t' / r - δ * derivTT u r t') t :=
    (hd_σrt_t.fun_add ((hd_σt.const_mul κ₁).div_const r)).fun_sub (hd_utt.const_mul δ)
  have hdT4 : DifferentiableAt ℝ (fun t' ↦ c₃ * (r ^ (κ₁ + κ₂) * u r t' *
      (derivR σ r t' + κ₁ * σ r t' / r - δ * derivTT u r t'))) t :=
    (((hd_ut_t.const_mul (r ^ (κ₁ + κ₂))).fun_mul hdE1).const_mul c₃)
  have hrhs1 : derivR (fun r' t' ↦ r' ^ κ₁ * σ r' t') r t =
      κ₁ * r ^ (κ₁ - 1) * σ r t + r ^ κ₁ * derivR σ r t := by
    rw [derivR_def, deriv_fun_mul (differentiableAt_rpow_r_mu hr) hd_σr,
      (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).deriv]; rfl
  have hrhs2 : derivR (fun r' t' ↦ r' ^ κ₁ * t' * σ r' t') r t =
      t * (κ₁ * r ^ (κ₁ - 1) * σ r t + r ^ κ₁ * derivR σ r t) := by
    have hfun : (fun r' ↦ r' ^ κ₁ * t * σ r' t) = fun r' ↦ t * (r' ^ κ₁ * σ r' t) := by
      ext r'; ring
    rw [derivR_def, hfun, deriv_const_mul_field,
      deriv_fun_mul (differentiableAt_rpow_r_mu hr) hd_σr,
      (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).deriv]; rfl
  have hrhs3 : derivR (fun r' t' ↦ r' ^ (κ₁ + κ₂) * u r' t' * derivT σ r' t') r t =
      ((κ₁ + κ₂) * r ^ (κ₁ + κ₂ - 1) * u r t + r ^ (κ₁ + κ₂) * derivR u r t) * derivT σ r t +
        r ^ (κ₁ + κ₂) * u r t * derivRT σ r t := by
    rw [derivR_def, deriv_fun_mul ((differentiableAt_rpow_r_mu hr).fun_mul hd_ur) hd_σtr,
      deriv_fun_mul (differentiableAt_rpow_r_mu hr) hd_ur,
      (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).deriv]; rfl
  have hT1 : derivT (fun r' t' ↦ -δ * r' ^ κ₁ * derivT u r' t') r t =
      -δ * r ^ κ₁ * derivTT u r t := by
    have hfun : (fun t' ↦ -δ * r ^ κ₁ * derivT u r t') =
        fun t' ↦ (-δ * r ^ κ₁) * derivT u r t' := by ext t'; ring
    rw [derivT_def, hfun, deriv_const_mul_field]; rfl
  have hT2 : derivT (fun r' t' ↦ δ * r' ^ κ₁ * (u r' t' - t' * derivT u r' t')) r t =
      -δ * r ^ κ₁ * t * derivTT u r t := by
    rw [derivT_def, deriv_const_mul_field,
      deriv_fun_sub hd_ut_t ((differentiableAt_var_mu t).fun_mul hd_ut),
      deriv_fun_mul (differentiableAt_var_mu t) hd_ut, deriv_id'']
    change δ * r ^ κ₁ * (derivT u r t - (1 * derivT u r t + t * derivTT u r t)) = _; ring
  have hT3 : derivT (fun r' t' ↦ r' ^ (κ₁ + κ₂) *
      ((δ / 2) * (derivT u r' t' ^ 2 - 2 * u r' t' * derivTT u r' t') -
        (1 / δ) * G (σ r' t'))) r t =
      r ^ (κ₁ + κ₂) * (-δ * u r t * derivTTT u r t - (1 / δ) * (F (σ r t) * derivT σ r t)) := by
    have hd_sq : DifferentiableAt ℝ (fun t' ↦ derivT u r t' ^ 2) t := hd_ut.pow 2
    have hd_prod : DifferentiableAt ℝ (fun t' ↦ (2 * u r t') * derivTT u r t') t :=
      (hd_ut_t.const_mul 2).fun_mul hd_utt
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
      ((hG (σ r t)).comp t hd_σt.hasDerivAt).deriv
    rw [derivT_def, hfun, deriv_const_mul_field,
      deriv_fun_sub ((hd_sq.fun_sub hd_prod).const_mul (δ / 2)) (hd_G.const_mul (1 / δ)),
      deriv_const_mul_field, deriv_const_mul_field, deriv_fun_sub hd_sq hd_prod,
      hsq, deriv_fun_mul (hd_ut_t.const_mul 2) hd_utt, deriv_const_mul_field, hcompG]
    change r ^ (κ₁ + κ₂) * ((δ / 2) * (2 * derivT u r t ^ 1 * derivTT u r t -
      (2 * derivT u r t * derivTT u r t + 2 * u r t * derivTTT u r t)) -
      (1 / δ) * (F (σ r t) * derivT σ r t)) = _; ring
  have hT4 : derivT (fun r' t' ↦ c₃ * (r' ^ (κ₁ + κ₂) * u r' t' *
      (derivR σ r' t' + κ₁ * σ r' t' / r' - δ * derivTT u r' t'))) r t =
      c₃ * (r ^ (κ₁ + κ₂) * derivT u r t *
          (derivR σ r t + κ₁ * σ r t / r - δ * derivTT u r t) +
        r ^ (κ₁ + κ₂) * u r t *
          (derivTR σ r t + κ₁ * derivT σ r t / r - δ * derivTTT u r t)) := by
    have hfun : (fun t' ↦ c₃ * (r ^ (κ₁ + κ₂) * u r t' *
        (derivR σ r t' + κ₁ * σ r t' / r - δ * derivTT u r t'))) =
        fun t' ↦ c₃ * ((r ^ (κ₁ + κ₂) * u r t') *
          (derivR σ r t' + κ₁ * σ r t' / r - δ * derivTT u r t')) := by ext t'; ring
    have hdE1_val : deriv (fun t' ↦ derivR σ r t' + κ₁ * σ r t' / r - δ * derivTT u r t') t =
        derivTR σ r t + κ₁ * derivT σ r t / r - δ * derivTTT u r t := by
      have h1 : deriv (fun t' ↦ derivR σ r t' + κ₁ * σ r t' / r) t =
          derivTR σ r t + κ₁ * derivT σ r t / r := by
        rw [deriv_fun_add hd_σrt_t ((hd_σt.const_mul κ₁).div_const r),
          deriv_div_const, deriv_const_mul_field]; rfl
      rw [deriv_fun_sub (hd_σrt_t.fun_add ((hd_σt.const_mul κ₁).div_const r))
        (hd_utt.const_mul δ), h1, deriv_const_mul_field]; rfl
    rw [derivT_def, hfun, deriv_const_mul_field,
      deriv_fun_mul (hd_ut_t.const_mul (r ^ (κ₁ + κ₂))) hdE1,
      deriv_const_mul_field, hdE1_val]; rfl
  have hR_all : derivR (fun r' t' ↦ c₁ * (r' ^ κ₁ * σ r' t') + c₂ * (r' ^ κ₁ * t' * σ r' t') +
      c₃ * (r' ^ (κ₁ + κ₂) * u r' t' * derivT σ r' t')) r t =
      c₁ * derivR (fun r' t' ↦ r' ^ κ₁ * σ r' t') r t +
      c₂ * derivR (fun r' t' ↦ r' ^ κ₁ * t' * σ r' t') r t +
      c₃ * derivR (fun r' t' ↦ r' ^ (κ₁ + κ₂) * u r' t' * derivT σ r' t') r t := by
    rw [derivR_def, deriv_fun_add ((hdR1.const_mul c₁).fun_add (hdR2.const_mul c₂))
      (hdR3.const_mul c₃), deriv_fun_add (hdR1.const_mul c₁) (hdR2.const_mul c₂),
      deriv_const_mul_field, deriv_const_mul_field, deriv_const_mul_field]; rfl
  have hT_all : derivT (fun r' t' ↦ c₁ * (-δ * r' ^ κ₁ * derivT u r' t') +
      c₂ * (δ * r' ^ κ₁ * (u r' t' - t' * derivT u r' t')) +
      c₃ * (r' ^ (κ₁ + κ₂) *
        ((δ / 2) * (derivT u r' t' ^ 2 - 2 * u r' t' * derivTT u r' t') -
          (1 / δ) * G (σ r' t'))) -
      c₃ * (r' ^ (κ₁ + κ₂) * u r' t' *
        (derivR σ r' t' + κ₁ * σ r' t' / r' - δ * derivTT u r' t'))) r t =
      c₁ * derivT (fun r' t' ↦ -δ * r' ^ κ₁ * derivT u r' t') r t +
      c₂ * derivT (fun r' t' ↦ δ * r' ^ κ₁ * (u r' t' - t' * derivT u r' t')) r t +
      c₃ * derivT (fun r' t' ↦ r' ^ (κ₁ + κ₂) *
        ((δ / 2) * (derivT u r' t' ^ 2 - 2 * u r' t' * derivTT u r' t') -
          (1 / δ) * G (σ r' t'))) r t -
      derivT (fun r' t' ↦ c₃ * (r' ^ (κ₁ + κ₂) * u r' t' *
        (derivR σ r' t' + κ₁ * σ r' t' / r' - δ * derivTT u r' t'))) r t := by
    have d1 : HasDerivAt (fun t' ↦ -δ * r ^ κ₁ * derivT u r t')
        (derivT (fun r' t' ↦ -δ * r' ^ κ₁ * derivT u r' t') r t) t := hdT1.hasDerivAt
    have d2 : HasDerivAt (fun t' ↦ δ * r ^ κ₁ * (u r t' - t' * derivT u r t'))
        (derivT (fun r' t' ↦ δ * r' ^ κ₁ * (u r' t' - t' * derivT u r' t')) r t) t :=
      hdT2.hasDerivAt
    have d3 : HasDerivAt (fun t' ↦ r ^ (κ₁ + κ₂) *
        ((δ / 2) * (derivT u r t' ^ 2 - 2 * u r t' * derivTT u r t') - (1 / δ) * G (σ r t')))
        (derivT (fun r' t' ↦ r' ^ (κ₁ + κ₂) *
          ((δ / 2) * (derivT u r' t' ^ 2 - 2 * u r' t' * derivTT u r' t') -
            (1 / δ) * G (σ r' t'))) r t) t := hdT3.hasDerivAt
    have d4 : HasDerivAt (fun t' ↦ c₃ * (r ^ (κ₁ + κ₂) * u r t' *
        (derivR σ r t' + κ₁ * σ r t' / r - δ * derivTT u r t')))
        (derivT (fun r' t' ↦ c₃ * (r' ^ (κ₁ + κ₂) * u r' t' *
          (derivR σ r' t' + κ₁ * σ r' t' / r' - δ * derivTT u r' t'))) r t) t := hdT4.hasDerivAt
    rw [derivT_def]
    exact (((d1.const_mul c₁).fun_add (d2.const_mul c₂)).fun_add (d3.const_mul c₃)).fun_sub d4
      |>.deriv
  rw [hR_all, hT_all, hrhs1, hrhs2, hrhs3, hT1, hT2, hT3, hT4,
    hσ.derivRT_eq_derivTR (by decide) r t, genMultiplier1_def, genMultiplier2_def,
    ← rpow_pred_mul_self_mu hr (a := κ₁), ← rpow_pred_mul_self_mu hr (a := κ₁ + κ₂)]
  field_simp [hr.ne', hδ]; ring

/-- General solution / uniqueness theorem for the 11 multiplier determining equations
`(\ref{overdetermined_system_multipliers_general})`: any `C²` multiplier pair `(Λ₁, Λ₂)` on
`0 < r` solving `IsMultiplierDeterminingSystem` for arbitrary `C²` constitutive functions `F`
has the 3-parameter form `(\ref{gen_multipliers})`. -/
theorem eq_genMultiplier_of_isMultiplierDeterminingSystem {κ₁ κ₂ δ : ℝ} (hδ : δ ≠ 0)
    {Λ₁ Λ₂ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hΛ₁ : ContDiffOn ℝ 2
      (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ Λ₁ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      {p | 0 < p.1})
    (hΛ₂ : ContDiffOn ℝ 2
      (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ Λ₂ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      {p | 0 < p.1})
    (hdet : ∀ F : ℝ → ℝ, ContDiff ℝ 2 F →
      ∀ r t σ u σ_t u_t, 0 < r →
        IsMultiplierDeterminingSystem κ₁ κ₂ δ F Λ₁ Λ₂ r t σ u σ_t u_t) :
    ∃ c₁ c₂ c₃ : ℝ, ∀ r t σ u σ_t u_t, 0 < r →
      Λ₁ r t σ u σ_t u_t = genMultiplier1 c₁ c₂ c₃ κ₁ κ₂ r t σ u σ_t u_t ∧
      Λ₂ r t σ u σ_t u_t = genMultiplier2 c₃ κ₁ κ₂ r t σ u σ_t u_t := by
  let dom : Set (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) := {p | 0 < p.1}
  have hdom : IsOpen dom := isOpen_lt continuous_const continuous_fst
  have hΛ₁_at : ∀ r t σ u σ_t u_t, 0 < r →
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
        Λ₁ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) (r, t, σ, u, σ_t, u_t) :=
    fun r t σ u σ_t u_t hr ↦ hΛ₁.contDiffAt (hdom.mem_nhds hr)
  have hΛ₂_at : ∀ r t σ u σ_t u_t, 0 < r →
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
        Λ₂ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) (r, t, σ, u, σ_t, u_t) :=
    fun r t σ u σ_t u_t hr ↦ hΛ₂.contDiffAt (hdom.mem_nhds hr)
  have hslice_σt₁ : ∀ r t σ u u_t, 0 < r →
      ContDiff ℝ 2 (fun z ↦ Λ₁ r t σ u z u_t) := fun r t σ u u_t hr ↦ by
    have hemb : ContDiff ℝ 2 (fun z : ℝ ↦ (r, t, σ, u, z, u_t)) :=
      contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
        (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))))
    refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
    change ContDiffAt ℝ 2 ((fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
      Λ₁ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) ∘
      fun z : ℝ ↦ (r, t, σ, u, z, u_t)) z
    exact (hΛ₁_at r t σ u z u_t hr).comp z hemb.contDiffAt
  have hslice_σ₁ : ∀ r t u σ_t u_t, 0 < r →
      ContDiff ℝ 2 (fun z ↦ Λ₁ r t z u σ_t u_t) := fun r t u σ_t u_t hr ↦ by
    have hemb : ContDiff ℝ 2 (fun z : ℝ ↦ (r, t, z, u, σ_t, u_t)) :=
      contDiff_const.prodMk (contDiff_const.prodMk (contDiff_id.prodMk
        (contDiff_const.prodMk (contDiff_const.prodMk contDiff_const))))
    refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
    change ContDiffAt ℝ 2 ((fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
      Λ₁ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) ∘
      fun z : ℝ ↦ (r, t, z, u, σ_t, u_t)) z
    exact (hΛ₁_at r t z u σ_t u_t hr).comp z hemb.contDiffAt
  have hslice_ut₁ : ∀ r t σ u σ_t, 0 < r →
      ContDiff ℝ 2 (fun z ↦ Λ₁ r t σ u σ_t z) := fun r t σ u σ_t hr ↦ by
    have hemb : ContDiff ℝ 2 (fun z : ℝ ↦ (r, t, σ, u, σ_t, z)) :=
      contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
        (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))))
    refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
    change ContDiffAt ℝ 2 ((fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
      Λ₁ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) ∘
      fun z : ℝ ↦ (r, t, σ, u, σ_t, z)) z
    exact (hΛ₁_at r t σ u σ_t z hr).comp z hemb.contDiffAt
  have hslice_ut₂ : ∀ r t σ u σ_t, 0 < r →
      ContDiff ℝ 2 (fun z ↦ Λ₂ r t σ u σ_t z) := fun r t σ u σ_t hr ↦ by
    have hemb : ContDiff ℝ 2 (fun z : ℝ ↦ (r, t, σ, u, σ_t, z)) :=
      contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
        (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))))
    refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
    change ContDiffAt ℝ 2 ((fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
      Λ₂ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) ∘
      fun z : ℝ ↦ (r, t, σ, u, σ_t, z)) z
    exact (hΛ₂_at r t σ u σ_t z hr).comp z hemb.contDiffAt
  have hslice_σt₂ : ∀ r t σ u u_t, 0 < r →
      ContDiff ℝ 2 (fun z ↦ Λ₂ r t σ u z u_t) := fun r t σ u u_t hr ↦ by
    have hemb : ContDiff ℝ 2 (fun z : ℝ ↦ (r, t, σ, u, z, u_t)) :=
      contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
        (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))))
    refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
    change ContDiffAt ℝ 2 ((fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
      Λ₂ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) ∘
      fun z : ℝ ↦ (r, t, σ, u, z, u_t)) z
    exact (hΛ₂_at r t σ u z u_t hr).comp z hemb.contDiffAt
  have hno_σt₁ : ∀ r t σ u σ_t u_t, 0 < r → Λ₁ r t σ u σ_t u_t = Λ₁ r t σ u 0 u_t := by
    intro r t σ u σ_t u_t hr
    exact is_const_of_deriv_eq_zero ((hslice_σt₁ r t σ u u_t hr).differentiable (by decide))
      (fun z ↦ (hdet (fun _ ↦ 0) contDiff_const r t σ u z u_t hr).1) σ_t 0
  have hno_σ₁ : ∀ r t σ u σ_t u_t, 0 < r → Λ₁ r t σ u σ_t u_t = Λ₁ r t 0 u 0 u_t := by
    intro r t σ u σ_t u_t hr
    rw [hno_σt₁ r t σ u σ_t u_t hr]
    exact is_const_of_deriv_eq_zero ((hslice_σ₁ r t u 0 u_t hr).differentiable (by decide))
      (fun z ↦ (hdet (fun _ ↦ 0) contDiff_const r t z u 0 u_t hr).2.2.1) σ 0
  have hno_ut₂ : ∀ r t σ u σ_t u_t, 0 < r → Λ₂ r t σ u σ_t u_t = Λ₂ r t σ u σ_t 0 := by
    intro r t σ u σ_t u_t hr
    exact is_const_of_deriv_eq_zero ((hslice_ut₂ r t σ u σ_t hr).differentiable (by decide))
      (fun z ↦ (hdet (fun _ ↦ 0) contDiff_const r t σ u σ_t z hr).2.2.2.1) u_t 0
  let A : ℝ → ℝ → ℝ → ℝ := fun r t u ↦ Λ₁ r t 0 u 0 0
  let B : ℝ → ℝ → ℝ → ℝ := fun r t u ↦ Λ₁ r t 0 u 0 1 - Λ₁ r t 0 u 0 0
  let C : ℝ → ℝ → ℝ → ℝ → ℝ := fun r t σ u ↦ Λ₂ r t σ u 0 0
  have hΛ₁_aff : ∀ r t σ u σ_t u_t, 0 < r →
      Λ₁ r t σ u σ_t u_t = A r t u + u_t * B r t u := by
    intro r t σ u σ_t u_t hr
    rw [hno_σ₁ r t σ u σ_t u_t hr]
    have hcd_ut : ContDiff ℝ 1 (fun z ↦ jetDerivUT Λ₁ r t 0 u 0 z) :=
      (hslice_ut₁ r t 0 u 0 hr).deriv'
    have hdiff_ut : Differentiable ℝ (fun z ↦ jetDerivUT Λ₁ r t 0 u 0 z) :=
      hcd_ut.differentiable (by decide)
    have hconst : ∀ z, jetDerivUT Λ₁ r t 0 u 0 z = jetDerivUT Λ₁ r t 0 u 0 0 := fun z ↦
      is_const_of_deriv_eq_zero hdiff_ut
        (fun w ↦ (hdet (fun _ ↦ 0) contDiff_const r t 0 u 0 w hr).2.1) z 0
    have hlin : ∀ z, Λ₁ r t 0 u 0 z =
        Λ₁ r t 0 u 0 0 + z * jetDerivUT Λ₁ r t 0 u 0 0 := by
      intro z
      have hd : Differentiable ℝ (fun w ↦ Λ₁ r t 0 u 0 w - w * jetDerivUT Λ₁ r t 0 u 0 0) :=
        ((hslice_ut₁ r t 0 u 0 hr).differentiable (by decide)).sub
          (differentiable_id.mul_const _)
      have hd0 : ∀ w, deriv (fun s ↦ Λ₁ r t 0 u 0 s - s * jetDerivUT Λ₁ r t 0 u 0 0) w = 0 := by
        intro w
        have hd1 := ((hslice_ut₁ r t 0 u 0 hr).differentiable (by decide) w).hasDerivAt.fun_sub
          ((hasDerivAt_id' w).mul_const (jetDerivUT Λ₁ r t 0 u 0 0))
        rw [hd1.deriv, one_mul]
        change jetDerivUT Λ₁ r t 0 u 0 w - jetDerivUT Λ₁ r t 0 u 0 0 = 0
        rw [hconst w, sub_self]
      have hsub := is_const_of_deriv_eq_zero hd hd0 z 0
      simp only [zero_mul, sub_zero] at hsub; linarith
    have h1 := hlin 1; simp only [one_mul] at h1
    have hB : jetDerivUT Λ₁ r t 0 u 0 0 = B r t u := by dsimp [B]; linarith
    rw [hlin u_t, hB]
  have hΛ₂_aff : ∀ r t σ u σ_t u_t, 0 < r →
      Λ₂ r t σ u σ_t u_t = C r t σ u - σ_t * B r t u := by
    intro r t σ u σ_t u_t hr
    rw [hno_ut₂ r t σ u σ_t u_t hr]
    have hcd_σt : ContDiff ℝ 1 (fun z ↦ jetDerivSigmaT Λ₂ r t σ u z 0) :=
      (hslice_σt₂ r t σ u 0 hr).deriv'
    have hdiff_σt : Differentiable ℝ (fun z ↦ jetDerivSigmaT Λ₂ r t σ u z 0) :=
      hcd_σt.differentiable (by decide)
    have hconst : ∀ z, jetDerivSigmaT Λ₂ r t σ u z 0 = jetDerivSigmaT Λ₂ r t σ u 0 0 := fun z ↦
      is_const_of_deriv_eq_zero hdiff_σt
        (fun w ↦ (hdet (fun _ ↦ 0) contDiff_const r t σ u w 0 hr).2.2.2.2.1) z 0
    have hlin : ∀ z, Λ₂ r t σ u z 0 =
        Λ₂ r t σ u 0 0 + z * jetDerivSigmaT Λ₂ r t σ u 0 0 := by
      intro z
      have hd : Differentiable ℝ
          (fun w ↦ Λ₂ r t σ u w 0 - w * jetDerivSigmaT Λ₂ r t σ u 0 0) :=
        ((hslice_σt₂ r t σ u 0 hr).differentiable (by decide)).sub
          (differentiable_id.mul_const _)
      have hd0 : ∀ w,
          deriv (fun s ↦ Λ₂ r t σ u s 0 - s * jetDerivSigmaT Λ₂ r t σ u 0 0) w = 0 := by
        intro w
        have hd1 := ((hslice_σt₂ r t σ u 0 hr).differentiable (by decide) w).hasDerivAt.fun_sub
          ((hasDerivAt_id' w).mul_const (jetDerivSigmaT Λ₂ r t σ u 0 0))
        rw [hd1.deriv, one_mul]
        change jetDerivSigmaT Λ₂ r t σ u w 0 - jetDerivSigmaT Λ₂ r t σ u 0 0 = 0
        rw [hconst w, sub_self]
      have hsub := is_const_of_deriv_eq_zero hd hd0 z 0
      simp only [zero_mul, sub_zero] at hsub; linarith
    have heq6 := (hdet (fun _ ↦ 0) contDiff_const r t σ u 0 0 hr).2.2.2.2.2.1
    have hut1 : jetDerivUT Λ₁ r t σ u 0 0 = B r t u := by
      have hfun : (fun z ↦ Λ₁ r t σ u 0 z) = fun z ↦ A r t u + z * B r t u :=
        funext fun z ↦ hΛ₁_aff r t σ u 0 z hr
      rw [jetDerivUT_def, hfun, deriv_const_add, deriv_mul_const_field, deriv_id'', one_mul]
    have hD : jetDerivSigmaT Λ₂ r t σ u 0 0 = -B r t u := by linarith
    rw [hlin σ_t, hD]; dsimp [C]; ring
  have hA_t : ∀ r u, 0 < r → ContDiff ℝ 2 (fun t' ↦ A r t' u) := fun r u hr ↦
    contDiff_iff_contDiffAt.mpr fun t' ↦ (hΛ₁_at r t' 0 u 0 0 hr).comp t'
      (contDiff_const.prodMk (contDiff_id.prodMk (contDiff_const.prodMk
        (contDiff_const.prodMk (contDiff_const.prodMk contDiff_const))))).contDiffAt
  have hA_u : ∀ r t, 0 < r → ContDiff ℝ 2 (fun u' ↦ A r t u') := fun r t hr ↦
    contDiff_iff_contDiffAt.mpr fun u' ↦ (hΛ₁_at r t 0 u' 0 0 hr).comp u'
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
        (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))))).contDiffAt
  have hB_t : ∀ r u, 0 < r → ContDiff ℝ 2 (fun t' ↦ B r t' u) := fun r u hr ↦ by
    have h1 : ContDiff ℝ 2 (fun t' ↦ Λ₁ r t' 0 u 0 1) := by
      have hemb : ContDiff ℝ 2
          (fun t' : ℝ ↦ ((r, t', 0, u, 0, 1) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)) :=
        contDiff_const.prodMk (contDiff_id.prodMk (contDiff_const.prodMk
          (contDiff_const.prodMk (contDiff_const.prodMk contDiff_const))))
      refine contDiff_iff_contDiffAt.mpr fun t' ↦ ?_
      change ContDiffAt ℝ 2 ((fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
        Λ₁ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) ∘
        fun t' : ℝ ↦ ((r, t', 0, u, 0, 1) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)) t'
      exact (hΛ₁_at r t' 0 u 0 1 hr).comp t' hemb.contDiffAt
    exact h1.sub (hA_t r u hr)
  have hB_u : ∀ r t, 0 < r → ContDiff ℝ 2 (fun u' ↦ B r t u') := fun r t hr ↦ by
    have h1 : ContDiff ℝ 2 (fun u' ↦ Λ₁ r t 0 u' 0 1) := by
      have hemb : ContDiff ℝ 2
          (fun u' : ℝ ↦ ((r, t, 0, u', 0, 1) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)) :=
        contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
          (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))))
      refine contDiff_iff_contDiffAt.mpr fun u' ↦ ?_
      change ContDiffAt ℝ 2 ((fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
        Λ₁ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) ∘
        fun u' : ℝ ↦ ((r, t, 0, u', 0, 1) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)) u'
      exact (hΛ₁_at r t 0 u' 0 1 hr).comp u' hemb.contDiffAt
    exact h1.sub (hA_u r t hr)
  have hC_σ : ∀ r t u, 0 < r → ContDiff ℝ 2 (fun σ' ↦ C r t σ' u) := fun r t u hr ↦
    contDiff_iff_contDiffAt.mpr fun σ' ↦ (hΛ₂_at r t σ' u 0 0 hr).comp σ'
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_id.prodMk
        (contDiff_const.prodMk (contDiff_const.prodMk contDiff_const))))).contDiffAt
  have hj_Au : ∀ r t σ u σ_t u_t, 0 < r →
      jetDerivU Λ₁ r t σ u σ_t u_t =
        deriv (fun w ↦ A r t w) u + u_t * deriv (fun w ↦ B r t w) u :=
    fun r t σ u σ_t u_t hr ↦ by
      have hfun : (fun w ↦ Λ₁ r t σ w σ_t u_t) = fun w ↦ A r t w + u_t * B r t w :=
        funext fun w ↦ hΛ₁_aff r t σ w σ_t u_t hr
      rw [jetDerivU_def, hfun, deriv_fun_add ((hA_u r t hr).differentiable (by decide) u)
        (((hB_u r t hr).differentiable (by decide) u).const_mul u_t), deriv_const_mul_field]
  have hj_At : ∀ r t σ u σ_t u_t, 0 < r →
      jetDerivT Λ₁ r t σ u σ_t u_t =
        deriv (fun s ↦ A r s u) t + u_t * deriv (fun s ↦ B r s u) t :=
    fun r t σ u σ_t u_t hr ↦ by
      have hfun : (fun s ↦ Λ₁ r s σ u σ_t u_t) = fun s ↦ A r s u + u_t * B r s u :=
        funext fun s ↦ hΛ₁_aff r s σ u σ_t u_t hr
      rw [jetDerivT_def, hfun, deriv_fun_add ((hA_t r u hr).differentiable (by decide) t)
        (((hB_t r u hr).differentiable (by decide) t).const_mul u_t), deriv_const_mul_field]
  have hj_ut_t : ∀ r t σ u σ_t u_t, 0 < r →
      jetDerivUT (jetDerivT Λ₁) r t σ u σ_t u_t = deriv (fun s ↦ B r s u) t :=
    fun r t σ u σ_t u_t hr ↦ by
      have hfun : (fun w ↦ jetDerivT Λ₁ r t σ u σ_t w) =
          fun w ↦ deriv (fun s ↦ A r s u) t + w * deriv (fun s ↦ B r s u) t :=
        funext fun w ↦ hj_At r t σ u σ_t w hr
      rw [jetDerivUT_def, hfun, deriv_const_add, deriv_mul_const_field, deriv_id'', one_mul]
  have hj_ut_u : ∀ r t σ u σ_t u_t, 0 < r →
      jetDerivUT (jetDerivU Λ₁) r t σ u σ_t u_t = deriv (fun w ↦ B r t w) u :=
    fun r t σ u σ_t u_t hr ↦ by
      have hfun : (fun w ↦ jetDerivU Λ₁ r t σ u σ_t w) =
          fun w ↦ deriv (fun z ↦ A r t z) u + w * deriv (fun z ↦ B r t z) u :=
        funext fun w ↦ hj_Au r t σ u σ_t w hr
      rw [jetDerivUT_def, hfun, deriv_const_add, deriv_mul_const_field, deriv_id'', one_mul]
  have hj_σ₂ : ∀ r t σ u σ_t u_t, 0 < r →
      jetDerivSigma Λ₂ r t σ u σ_t u_t = deriv (fun s ↦ C r t s u) σ :=
    fun r t σ u σ_t u_t hr ↦ by
      have hfun : (fun s ↦ Λ₂ r t s u σ_t u_t) = fun s ↦ C r t s u - σ_t * B r t u :=
        funext fun s ↦ hΛ₂_aff r t s u σ_t u_t hr
      rw [jetDerivSigma_def, hfun, deriv_sub_const]
  have hj_σt_t₂ : ∀ r t σ u σ_t u_t, 0 < r →
      jetDerivSigmaT (jetDerivT Λ₂) r t σ u σ_t u_t = -deriv (fun s ↦ B r s u) t := by
    intro r t σ u σ_t u_t hr
    have hC_t : ContDiff ℝ 2 (fun s ↦ C r s σ u) :=
      contDiff_iff_contDiffAt.mpr fun s ↦ (hΛ₂_at r s σ u 0 0 hr).comp s
        (contDiff_const.prodMk (contDiff_id.prodMk (contDiff_const.prodMk
          (contDiff_const.prodMk (contDiff_const.prodMk contDiff_const))))).contDiffAt
    have hjt : ∀ z, jetDerivT Λ₂ r t σ u z u_t =
        deriv (fun s ↦ C r s σ u) t - z * deriv (fun s ↦ B r s u) t := fun z ↦ by
      have hfun : (fun s ↦ Λ₂ r s σ u z u_t) = fun s ↦ C r s σ u - z * B r s u :=
        funext fun s ↦ hΛ₂_aff r s σ u z u_t hr
      rw [jetDerivT_def, hfun, deriv_fun_sub (hC_t.differentiable (by decide) t)
        (((hB_t r u hr).differentiable (by decide) t).const_mul z), deriv_const_mul_field]
    rw [jetDerivSigmaT_def, funext hjt, deriv_const_sub, deriv_mul_const_field, deriv_id'']; ring
  have hj_σt_u₂ : ∀ r t σ u σ_t u_t, 0 < r →
      jetDerivSigmaT (jetDerivU Λ₂) r t σ u σ_t u_t = -deriv (fun w ↦ B r t w) u := by
    intro r t σ u σ_t u_t hr
    have hC_u : ContDiff ℝ 2 (fun w ↦ C r t σ w) :=
      contDiff_iff_contDiffAt.mpr fun w ↦ (hΛ₂_at r t σ w 0 0 hr).comp w
        (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
          (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))))).contDiffAt
    have hju : ∀ z, jetDerivU Λ₂ r t σ u z u_t =
        deriv (fun w ↦ C r t σ w) u - z * deriv (fun w ↦ B r t w) u := fun z ↦ by
      have hfun : (fun w ↦ Λ₂ r t σ w z u_t) = fun w ↦ C r t σ w - z * B r t w :=
        funext fun w ↦ hΛ₂_aff r t σ w z u_t hr
      rw [jetDerivU_def, hfun, deriv_fun_sub (hC_u.differentiable (by decide) u)
        (((hB_u r t hr).differentiable (by decide) u).const_mul z), deriv_const_mul_field]
    rw [jetDerivSigmaT_def, funext hju, deriv_const_sub, deriv_mul_const_field, deriv_id'']; ring
  have hj_σt_σ₂ : ∀ r t σ u σ_t u_t, 0 < r →
      jetDerivSigmaT (jetDerivSigma Λ₂) r t σ u σ_t u_t = 0 := fun r t σ u σ_t u_t hr ↦ by
    have hfun : (fun z ↦ jetDerivSigma Λ₂ r t σ u z u_t) =
        fun _ ↦ deriv (fun s ↦ C r t s u) σ := funext fun z ↦ hj_σ₂ r t σ u z u_t hr
    rw [jetDerivSigmaT_def, hfun, deriv_const]
  have hj_σt₂ : ∀ r t σ u σ_t u_t, 0 < r →
      jetDerivSigmaT Λ₂ r t σ u σ_t u_t = -B r t u := fun r t σ u σ_t u_t hr ↦ by
    have hfun : (fun z ↦ Λ₂ r t σ u z u_t) = fun z ↦ C r t σ u + (-B r t u) * z :=
      funext fun z ↦ by rw [hΛ₂_aff r t σ u z u_t hr]; ring
    rw [jetDerivSigmaT_def, hfun, deriv_const_add, deriv_const_mul_field, deriv_id'', mul_one]
  have hBu_0 : ∀ r t u, 0 < r → deriv (fun w ↦ B r t w) u = 0 := by
    intro r t u hr
    have h0 := (hdet (fun _ ↦ 0) contDiff_const r t 0 u 0 0 hr).2.2.2.2.2.2.2.2.1
    have h1 := (hdet (fun _ ↦ 0) contDiff_const r t 0 u 0 1 hr).2.2.2.2.2.2.2.2.1
    rw [hj_Au r t 0 u 0 0 hr, hj_ut_t r t 0 u 0 0 hr, hj_ut_u r t 0 u 0 0 hr] at h0
    rw [hj_Au r t 0 u 0 1 hr, hj_ut_t r t 0 u 0 1 hr, hj_ut_u r t 0 u 0 1 hr] at h1
    linarith
  have hBt_0 : ∀ r t u, 0 < r → deriv (fun s ↦ B r s u) t = 0 := by
    intro r t u hr
    have he7 := (hdet (fun _ ↦ 0) contDiff_const r t 0 u 0 0 hr).2.2.2.2.2.2.1
    have he9 := (hdet (fun _ ↦ 0) contDiff_const r t 0 u 0 0 hr).2.2.2.2.2.2.2.2.1
    rw [hj_Au r t 0 u 0 0 hr, hj_σ₂ r t 0 u 0 0 hr, hj_ut_t r t 0 u 0 0 hr,
      hj_ut_u r t 0 u 0 0 hr] at he7
    rw [hj_Au r t 0 u 0 0 hr, hj_ut_t r t 0 u 0 0 hr, hj_ut_u r t 0 u 0 0 hr] at he9
    have hf0 := (hdet (fun _ ↦ 0) contDiff_const r t 0 u 0 0 hr).2.2.2.2.2.2.2.2.2.1
    have hf1 := (hdet (fun _ ↦ 1) contDiff_const r t 0 u 0 0 hr).2.2.2.2.2.2.2.2.2.1
    have hsub : jetDerivSigmaT (jetDerivT Λ₂) r t 0 u 0 0 - jetDerivSigma Λ₂ r t 0 u 0 0 +
        0 * jetDerivSigmaT (jetDerivU Λ₂) r t 0 u 0 0 +
        0 * jetDerivSigmaT (jetDerivSigma Λ₂) r t 0 u 0 0 = 0 := by
      simp only [deriv_const, mul_zero, zero_mul, sub_zero, add_zero] at hf0 hf1; linarith
    rw [hj_σt_t₂ r t 0 u 0 0 hr, hj_σ₂ r t 0 u 0 0 hr] at hsub
    linarith
  have hAu_0 : ∀ r t u, 0 < r → deriv (fun w ↦ A r t w) u = 0 := by
    intro r t u hr
    have he9 := (hdet (fun _ ↦ 0) contDiff_const r t 0 u 0 0 hr).2.2.2.2.2.2.2.2.1
    rw [hj_Au r t 0 u 0 0 hr, hj_ut_t r t 0 u 0 0 hr, hj_ut_u r t 0 u 0 0 hr,
      hBt_0 r t u hr, hBu_0 r t u hr] at he9
    linarith
  have hC_0 : ∀ r t σ u, 0 < r → C r t σ u = 0 := by
    intro r t σ u hr
    have hCσ_0 : ∀ s, deriv (fun s' ↦ C r t s' u) s = 0 := by
      intro s
      have he7 := (hdet (fun _ ↦ 0) contDiff_const r t s u 0 0 hr).2.2.2.2.2.2.1
      rw [hj_Au r t s u 0 0 hr, hj_σ₂ r t s u 0 0 hr, hj_ut_t r t s u 0 0 hr,
        hj_ut_u r t s u 0 0 hr, hAu_0 r t u hr, hBt_0 r t u hr, hBu_0 r t u hr] at he7
      linarith
    have hC_σconst : C r t σ u = C r t 0 u :=
      is_const_of_deriv_eq_zero ((hC_σ r t u hr).differentiable (by decide)) hCσ_0 σ 0
    have h0' := (hdet (fun _ ↦ 0) contDiff_const r t 0 u 0 0 hr).2.2.2.2.2.2.2.2.2.1
    have hid' := (hdet id contDiff_id r t 0 u 0 0 hr).2.2.2.2.2.2.2.2.2.1
    simp only [id_eq, deriv_const, deriv_id, mul_zero, zero_mul, sub_zero, add_zero] at h0' hid'
    have hΛ₂_zero : Λ₂ r t 0 u 0 0 = 0 := by linarith
    rw [hC_σconst]; exact hΛ₂_zero
  have hB_const : ∀ r t u, 0 < r → B r t u = B r 0 0 := fun r t u hr ↦ by
    have ht : B r t u = B r 0 u :=
      is_const_of_deriv_eq_zero ((hB_t r u hr).differentiable (by decide))
        (fun s ↦ hBt_0 r s u hr) t 0
    have hu : B r 0 u = B r 0 0 :=
      is_const_of_deriv_eq_zero ((hB_u r 0 hr).differentiable (by decide))
        (fun w ↦ hBu_0 r 0 w hr) u 0
    rw [ht, hu]
  have hA_uconst : ∀ r t u, 0 < r → A r t u = A r t 0 := fun r t u hr ↦
    is_const_of_deriv_eq_zero ((hA_u r t hr).differentiable (by decide))
      (fun w ↦ hAu_0 r t w hr) u 0
  let a : ℝ → ℝ → ℝ := fun r t ↦ A r t 0
  let g : ℝ → ℝ := fun r ↦ -B r 0 0
  have ha_r_cd : ∀ t, ContDiffOn ℝ 2 (fun r' ↦ a r' t) (Set.Ioi 0) := fun t' r' hr' ↦ by
    have hemb : ContDiff ℝ 2
        (fun u : ℝ ↦ ((u, t', 0, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)) :=
      contDiff_id.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
        (contDiff_const.prodMk (contDiff_const.prodMk contDiff_const))))
    change ContDiffWithinAt ℝ 2 ((fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
      Λ₁ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) ∘
      fun u : ℝ ↦ ((u, t', 0, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)) (Set.Ioi 0) r'
    exact ((hΛ₁_at r' t' 0 0 0 0 hr').comp r' hemb.contDiffAt).contDiffWithinAt
  have hg_r_cd : ContDiffOn ℝ 2 g (Set.Ioi 0) := by
    have h1 : ContDiffOn ℝ 2 (fun r' ↦ Λ₁ r' 0 0 0 0 1) (Set.Ioi 0) := fun r' hr' ↦ by
      have hemb : ContDiff ℝ 2
          (fun u : ℝ ↦ ((u, 0, 0, 0, 0, 1) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)) :=
        contDiff_id.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
          (contDiff_const.prodMk (contDiff_const.prodMk contDiff_const))))
      change ContDiffWithinAt ℝ 2 ((fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
        Λ₁ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) ∘
        fun u : ℝ ↦ ((u, 0, 0, 0, 0, 1) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)) (Set.Ioi 0) r'
      exact ((hΛ₁_at r' 0 0 0 0 1 hr').comp r' hemb.contDiffAt).contDiffWithinAt
    exact (h1.sub (ha_r_cd 0)).neg
  have hΛ₁_red : ∀ r t σ u σ_t u_t, 0 < r →
      Λ₁ r t σ u σ_t u_t = a r t - g r * u_t := fun r t σ u σ_t u_t hr ↦ by
    rw [hΛ₁_aff r t σ u σ_t u_t hr, hA_uconst r t u hr, hB_const r t u hr]; dsimp [a, g]; ring
  have hΛ₂_red : ∀ r t σ u σ_t u_t, 0 < r →
      Λ₂ r t σ u σ_t u_t = g r * σ_t := fun r t σ u σ_t u_t hr ↦ by
    rw [hΛ₂_aff r t σ u σ_t u_t hr, hC_0 r t σ u hr, hB_const r t u hr]; dsimp [g]; ring
  have hode_eq10 : ∀ r t u_t, 0 < r →
      κ₁ * (a r t - g r * u_t) -
        r * (deriv (fun r' ↦ a r' t) r - u_t * deriv g r) - κ₂ * u_t * g r = 0 := by
    intro r t u_t hr
    have he10 := (hdet (fun _ ↦ 0) contDiff_const r t 0 0 0 u_t hr).2.2.2.2.2.2.2.2.2.1
    have hΛ₁_r : jetDerivR Λ₁ r t 0 0 0 u_t = deriv (fun r' ↦ a r' t) r - u_t * deriv g r := by
      have hev : (fun r' ↦ Λ₁ r' t 0 0 0 u_t) =ᶠ[nhds r] fun r' ↦ a r' t - g r' * u_t := by
        filter_upwards [isOpen_Ioi.mem_nhds hr] with r' hr'; exact hΛ₁_red r' t 0 0 0 u_t hr'
      have hdr_a := ((ha_r_cd t).differentiableOn (by decide) r hr).differentiableAt
        (isOpen_Ioi.mem_nhds hr)
      have hdr_g := (hg_r_cd.differentiableOn (by decide) r hr).differentiableAt
        (isOpen_Ioi.mem_nhds hr)
      rw [jetDerivR_def, hev.deriv_eq, deriv_fun_sub hdr_a (hdr_g.mul_const u_t),
        deriv_mul_const_field]
      ring
    rw [hj_σt_t₂ r t 0 0 0 u_t hr, hj_σ₂ r t 0 0 0 u_t hr, hj_σt_u₂ r t 0 0 0 u_t hr,
      hj_σt_σ₂ r t 0 0 0 u_t hr, hj_σt₂ r t 0 0 0 u_t hr, hΛ₁_r,
      hΛ₁_red r t 0 0 0 u_t hr, hB_const r t 0 hr] at he10
    simp only [deriv_const, mul_zero, zero_mul, sub_zero, add_zero] at he10
    exact (mul_eq_zero.mp (by linear_combination he10 :
      (δ / r) * (κ₁ * (a r t - g r * u_t) -
        r * (deriv (fun r' ↦ a r' t) r - u_t * deriv g r) - κ₂ * u_t * g r) = 0)).resolve_left
      (div_ne_zero hδ hr.ne')
  have ha_pow : ∀ r t, 0 < r → a r t = a 1 t * r ^ κ₁ := by
    intro r t hr
    have hd : DifferentiableOn ℝ (fun r' : ℝ ↦ r' ^ (-κ₁) * a r' t) (Set.Ioi 0) := fun r' hr' ↦
      ((differentiableAt_rpow_r_mu hr').mul (((ha_r_cd t).differentiableOn
        (by decide) r' hr').differentiableAt (isOpen_Ioi.mem_nhds hr'))).differentiableWithinAt
    have hd0 : (Set.Ioi (0 : ℝ)).EqOn (deriv (fun r' : ℝ ↦ r' ^ (-κ₁) * a r' t)) 0 := by
      intro r' hr'
      have ha_diff := ((ha_r_cd t).differentiableOn (by decide) r' hr').differentiableAt
        (isOpen_Ioi.mem_nhds hr')
      rw [Pi.zero_apply, deriv_fun_mul (differentiableAt_rpow_r_mu hr') ha_diff,
        (Real.hasDerivAt_rpow_const (Or.inl hr'.ne')).deriv]
      have hode0 := hode_eq10 r' t 0 hr'
      simp only [zero_mul, sub_zero, mul_zero] at hode0
      have hrp : r' ^ (-κ₁) = r' ^ (-κ₁ - 1) * r' := by
        conv_lhs => rw [show (-κ₁ : ℝ) = (-κ₁ - 1) + 1 by ring, Real.rpow_add hr', Real.rpow_one]
      rw [hrp]; linear_combination (-r' ^ (-κ₁ - 1)) * hode0
    have hconst := IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi isPreconnected_Ioi hd hd0
      hr one_pos
    simp only [Real.one_rpow, one_mul] at hconst
    calc a r t = r ^ κ₁ * (r ^ (-κ₁) * a r t) := by
          rw [← mul_assoc, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_mul]
      _ = r ^ κ₁ * a 1 t := by rw [hconst]
      _ = a 1 t * r ^ κ₁ := by ring
  have hg_pow : ∀ r, 0 < r → g r = g 1 * r ^ (κ₁ + κ₂) := by
    intro r hr
    have hd : DifferentiableOn ℝ (fun r' : ℝ ↦ r' ^ (-(κ₁ + κ₂)) * g r') (Set.Ioi 0) :=
      fun r' hr' ↦ ((differentiableAt_rpow_r_mu hr').mul ((hg_r_cd.differentiableOn
        (by decide) r' hr').differentiableAt (isOpen_Ioi.mem_nhds hr'))).differentiableWithinAt
    have hd0 : (Set.Ioi (0 : ℝ)).EqOn (deriv (fun r' : ℝ ↦ r' ^ (-(κ₁ + κ₂)) * g r')) 0 := by
      intro r' hr'
      have hg_diff := (hg_r_cd.differentiableOn (by decide) r' hr').differentiableAt
        (isOpen_Ioi.mem_nhds hr')
      rw [Pi.zero_apply, deriv_fun_mul (differentiableAt_rpow_r_mu hr') hg_diff,
        (Real.hasDerivAt_rpow_const (Or.inl hr'.ne')).deriv]
      have h0 := hode_eq10 r' 0 0 hr'
      have h1 := hode_eq10 r' 0 1 hr'
      have hode : (κ₁ + κ₂) * g r' - r' * deriv g r' = 0 := by
        simp only [zero_mul, one_mul, mul_one, sub_zero] at h0 h1; linarith
      have hrp : r' ^ (-(κ₁ + κ₂)) = r' ^ (-(κ₁ + κ₂) - 1) * r' := by
        conv_lhs => rw [show -(κ₁ + κ₂) = (-(κ₁ + κ₂) - 1) + 1 by ring, Real.rpow_add hr',
          Real.rpow_one]
      rw [hrp]; linear_combination (-r' ^ (-(κ₁ + κ₂) - 1)) * hode
    have hconst := IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi isPreconnected_Ioi hd hd0
      hr one_pos
    simp only [Real.one_rpow, one_mul] at hconst
    calc g r = r ^ (κ₁ + κ₂) * (r ^ (-(κ₁ + κ₂)) * g r) := by
          rw [← mul_assoc, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_mul]
      _ = r ^ (κ₁ + κ₂) * g 1 := by rw [hconst]
      _ = g 1 * r ^ (κ₁ + κ₂) := by ring
  have hhtt : ∀ t, deriv (deriv (fun s ↦ a 1 s)) t = 0 := by
    intro t
    have he11 := (hdet (fun _ ↦ 0) contDiff_const 1 t 0 0 0 0 one_pos).2.2.2.2.2.2.2.2.2.2
    have hΛ₂_u : jetDerivU Λ₂ 1 t 0 0 0 0 = 0 := by
      have hfun : (fun w ↦ Λ₂ 1 t 0 w 0 0) = fun _ ↦ 0 :=
        funext fun w ↦ by rw [hΛ₂_red 1 t 0 w 0 0 one_pos, mul_zero]
      rw [jetDerivU_def, hfun, deriv_const]
    have hΛ₂_r : jetDerivR Λ₂ 1 t 0 0 0 0 = 0 := by
      have hev : (fun r' ↦ Λ₂ r' t 0 0 0 0) =ᶠ[nhds 1] fun _ ↦ 0 := by
        filter_upwards [isOpen_Ioi.mem_nhds one_pos] with r' hr'
        rw [hΛ₂_red r' t 0 0 0 0 hr', mul_zero]
      rw [jetDerivR_def, hev.deriv_eq, deriv_const]
    have hΛ₂_val : Λ₂ 1 t 0 0 0 0 = 0 := by rw [hΛ₂_red 1 t 0 0 0 0 one_pos, mul_zero]
    have hΛ₁_uu : jetDerivU (jetDerivU Λ₁) 1 t 0 0 0 0 = 0 := by
      have hfun : (fun w ↦ jetDerivU Λ₁ 1 t 0 w 0 0) = fun _ ↦ 0 := by
        ext w; rw [hj_Au 1 t 0 w 0 0 one_pos, hAu_0 1 t w one_pos, hBu_0 1 t w one_pos]; ring
      rw [jetDerivU_def, hfun, deriv_const]
    have hΛ₁_tu : jetDerivU (jetDerivT Λ₁) 1 t 0 0 0 0 = 0 := by
      have hfun : (fun w ↦ jetDerivT Λ₁ 1 t 0 w 0 0) =
          fun _ ↦ deriv (fun s ↦ a 1 s) t := by
        ext w
        have hfunA : (fun s ↦ A 1 s w) = fun s ↦ a 1 s :=
          funext fun s ↦ hA_uconst 1 s w one_pos
        rw [hj_At 1 t 0 w 0 0 one_pos, zero_mul, add_zero, hfunA]
      rw [jetDerivU_def, hfun, deriv_const]
    have hΛ₁_u_ut : jetDerivU (jetDerivUT Λ₁) 1 t 0 0 0 0 = 0 := by
      have hfun : (fun w ↦ jetDerivUT Λ₁ 1 t 0 w 0 0) = fun _ ↦ -g 1 := by
        ext w
        have hfn : (fun z ↦ Λ₁ 1 t 0 w 0 z) = fun z ↦ a 1 t - g 1 * z :=
          funext fun z ↦ hΛ₁_red 1 t 0 w 0 z one_pos
        have hd := (hasDerivAt_const (0 : ℝ) (a 1 t)).fun_sub ((hasDerivAt_id' 0).const_mul (g 1))
        rw [jetDerivUT_def, hfn, hd.deriv]; ring
      rw [jetDerivU_def, hfun, deriv_const]
    have hΛ₁_t_ut : jetDerivT (jetDerivUT Λ₁) 1 t 0 0 0 0 = 0 := by
      have hfun : (fun s ↦ jetDerivUT Λ₁ 1 s 0 0 0 0) = fun _ ↦ -g 1 := by
        ext s
        have hfn : (fun z ↦ Λ₁ 1 s 0 0 0 z) = fun z ↦ a 1 s - g 1 * z :=
          funext fun z ↦ hΛ₁_red 1 s 0 0 0 z one_pos
        have hd := (hasDerivAt_const (0 : ℝ) (a 1 s)).fun_sub ((hasDerivAt_id' 0).const_mul (g 1))
        rw [jetDerivUT_def, hfn, hd.deriv]; ring
      rw [jetDerivT_def, hfun, deriv_const]
    have hΛ₁_tt : jetDerivT (jetDerivT Λ₁) 1 t 0 0 0 0 = deriv (deriv (fun s ↦ a 1 s)) t := by
      have hfun : (fun s ↦ jetDerivT Λ₁ 1 s 0 0 0 0) = deriv (fun s ↦ a 1 s) := by
        ext s; rw [hj_At 1 s 0 0 0 0 one_pos, zero_mul, add_zero]
      rw [jetDerivT_def, hfun]
    rw [hΛ₂_u, hΛ₂_r, hΛ₁_uu, hΛ₁_tt, hΛ₁_tu, hj_Au 1 t 0 0 0 0 one_pos,
      hAu_0 1 t 0 one_pos, hBu_0 1 t 0 one_pos, hΛ₁_u_ut, hΛ₁_t_ut, hΛ₂_val] at he11
    simp only [mul_zero, zero_mul, sub_zero, add_zero, zero_add] at he11
    exact (mul_eq_zero.mp he11).resolve_left (pow_ne_zero 2 hδ)
  let c₁ := a 1 0
  let c₂ := deriv (fun s ↦ a 1 s) 0
  let c₃ := g 1
  have ha_lin : ∀ t, a 1 t = c₁ + c₂ * t := by
    intro t
    have hcd1 : ContDiff ℝ 1 (deriv (fun s ↦ a 1 s)) := (hA_t 1 0 one_pos).deriv'
    have hd_const : ∀ s, deriv (fun s' ↦ a 1 s') s = c₂ := fun s ↦
      is_const_of_deriv_eq_zero (hcd1.differentiable (by decide)) hhtt s 0
    have hd_lin : Differentiable ℝ (fun s ↦ a 1 s - c₂ * s) :=
      ((hA_t 1 0 one_pos).differentiable (by decide)).sub (differentiable_id.const_mul c₂)
    have hd_lin0 : ∀ s, deriv (fun s' ↦ a 1 s' - c₂ * s') s = 0 := fun s ↦ by
      have hd := ((hA_t 1 0 one_pos).differentiable (by decide) s).hasDerivAt.fun_sub
        ((hasDerivAt_id' s).const_mul c₂)
      rw [hd.deriv, hd_const s, mul_one, sub_self]
    have heq := is_const_of_deriv_eq_zero hd_lin hd_lin0 t 0
    simp only [mul_zero, sub_zero] at heq; dsimp [c₁]; linarith
  refine ⟨c₁, c₂, c₃, fun r t σ u σ_t u_t hr ↦ ?_⟩
  constructor
  · rw [hΛ₁_red r t σ u σ_t u_t hr, ha_pow r t hr, ha_lin t, hg_pow r hr, genMultiplier1_def]
    dsimp [c₃]; ring
  · rw [hΛ₂_red r t σ u σ_t u_t hr, hg_pow r hr, genMultiplier2_def]

end

end Papers.arxiv_2512_13062
