module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shital Saha, Suchandan Kayal, "Multivariate
   R\'enyi inaccuracy measures based on copulas: properties and application", arXiv:2502.17215v1,
   https://arxiv.org/abs/2502.17215. Original paper copyright (c) 2025 Shital Saha, Suchandan
   Kayal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17215.Cumulative

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Example 4.1 (`eq4.4*`): Exact Integrability Characterization for FGM–AMH `SCRI_γ`

This supporting module proves the exact necessary and sufficient integrability condition
`scriFgmAmhIntegrableCond` for the Example 4.1 (`eq4.4*`) FGM–AMH exponential `SCRI_γ` integrand
on `[0, 1]^2` (`integrable_scri_fgm_amh_exp_iff`), together with the non-integrability witness
`example4_1_not_integrable` for `0 < γ < 1` outside the integrability boundary.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2502_17215

/-- Exact survival copula formula for `amhCopula`:
`Ĉ^{AMH}_α(u, v) = u v [1 - α(u + v - 1)] / (1 - α u v)`, valid on `(0, 1]^2` (and away from
`α = 1, u = v = 1`). -/
theorem survival_amhCopula_apply {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    {u : Fin 2 → unitInterval} (hden : 1 - α * (u 0 : ℝ) * u 1 ≠ 0) :
    (amhCopula α hα).survival u =
      ((u 0 : ℝ) * u 1 * (1 - α * ((u 0 : ℝ) + u 1 - 1))) / (1 - α * (u 0 : ℝ) * u 1) := by
  have hu_eq : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
  rw [hu_eq, ← MultivariateCopula.equivBivariate_apply,
    MultivariateCopula.equivBivariate_survival, Copula.survival_apply,
    MultivariateCopula.equivBivariate_apply, amhCopula_apply α hα]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, unitInterval.coe_symm_eq, sub_sub_cancel]
  have hden' : 1 - (u 0 : ℝ) * (u 1 : ℝ) * α ≠ 0 := fun h ↦ hden (by linear_combination h)
  field_simp [hden, hden']
  ring

private lemma sq_mul_sq_le_survival_amhCopula {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (a b : unitInterval) :
    (a : ℝ) ^ 2 * (b : ℝ) ^ 2 ≤ (amhCopula α hα).survival ![a, b] := by
  by_cases hab1 : a = 1 ∧ b = 1
  · rcases hab1 with ⟨rfl, rfl⟩
    rw [show ![(1 : unitInterval), 1] = (1 : Fin 2 → unitInterval) by ext i; fin_cases i <;> rfl,
      MultivariateCopula.map_one]
    norm_num
  · have hab_lt1 : (a : ℝ) * b < 1 := by
      rcases eq_or_lt_of_le a.2.2 with ha1 | ha_lt
      · rcases eq_or_lt_of_le b.2.2 with hb1 | hb_lt
        · exact absurd ⟨Subtype.ext ha1, Subtype.ext hb1⟩ hab1
        · nlinarith [a.2.1, b.2.1]
      · nlinarith [a.2.1, b.2.1, b.2.2]
    have hd_pos : 0 < 1 - α * (a : ℝ) * b := by
      have hle : α * ((a : ℝ) * b) ≤ 1 * ((a : ℝ) * b) :=
        mul_le_mul_of_nonneg_right hα.2 (mul_nonneg a.2.1 b.2.1)
      linarith
    rw [survival_amhCopula_apply hα hd_pos.ne']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, le_div_iff₀ hd_pos]
    have ha2b : (a : ℝ) ^ 2 * b ≤ 1 := by
      have ha2 : (a : ℝ) ^ 2 ≤ 1 := by nlinarith [a.2.1, a.2.2]
      nlinarith [b.2.1, b.2.2]
    have hid : (1 - α * ((a : ℝ) + b - 1)) - (a : ℝ) * b * (1 - α * a * b) =
        ((1 - α) / 2) * ((a : ℝ) * (1 - b) + (b : ℝ) * (1 - (a : ℝ) ^ 2 * b)) +
          ((1 + α) / 2) * ((1 - (a : ℝ)) * (1 - b) + (1 - (a : ℝ) * b) ^ 2) := by ring
    have hdiff_nn : 0 ≤ (1 - α * ((a : ℝ) + b - 1)) - (a : ℝ) * b * (1 - α * a * b) := by
      rw [hid]
      have h1 : 0 ≤ (a : ℝ) * (1 - b) + (b : ℝ) * (1 - (a : ℝ) ^ 2 * b) :=
        add_nonneg (mul_nonneg a.2.1 (sub_nonneg.mpr b.2.2))
          (mul_nonneg b.2.1 (sub_nonneg.mpr ha2b))
      have h2 : 0 ≤ (1 - (a : ℝ)) * (1 - b) + (1 - (a : ℝ) * b) ^ 2 :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr a.2.2) (sub_nonneg.mpr b.2.2)) (sq_nonneg _)
      exact add_nonneg (mul_nonneg (by linarith [hα.2]) h1) (mul_nonneg (by linarith [hα.1]) h2)
    have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mp hdiff_nn) (mul_nonneg a.2.1 b.2.1)
    linarith [show (a : ℝ) * b * ((a : ℝ) * b * (1 - α * a * b)) =
      (a : ℝ) ^ 2 * (b : ℝ) ^ 2 * (1 - α * a * b) by ring]

/-- Pointwise bounds on the FGM copula density and AMH survival copula used in Example 4.1. -/
theorem surv_fgm_amh_exp_pointwise_bounds {θ α lam₁ lam₂ u v : ℝ}
    (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    let F : ℝ := u * v * (1 + θ * (1 - u) * (1 - v))
    let S : ℝ := (u ^ lam₁ * v ^ lam₂ * (1 - α * (u ^ lam₁ + v ^ lam₂ - 1))) /
      (1 - α * u ^ lam₁ * v ^ lam₂)
    0 ≤ F ∧ F ≤ 2 * (u * v) ∧ u ^ (2 * lam₁) * v ^ (2 * lam₂) ≤ S ∧ S ≤ 1 := by
  intro F S
  have hw_nn : 0 ≤ (1 - u) * (1 - v) :=
    mul_nonneg (sub_nonneg.mpr hu.2.le) (sub_nonneg.mpr hv.2.le)
  have hw_le1 : (1 - u) * (1 - v) ≤ 1 := by nlinarith [hu.1, hu.2, hv.1, hv.2]
  have hθw_ge : -((1 - u) * (1 - v)) ≤ θ * (1 - u) * (1 - v) := by
    have h := mul_le_mul_of_nonneg_right hθ.1 hw_nn; linarith
  have hθw_le : θ * (1 - u) * (1 - v) ≤ (1 - u) * (1 - v) := by
    have h := mul_le_mul_of_nonneg_right hθ.2 hw_nn; linarith
  have hF0 : 0 ≤ F := mul_nonneg (mul_nonneg hu.1.le hv.1.le) (by linarith)
  have hF2 : F ≤ 2 * (u * v) :=
    (mul_le_mul_of_nonneg_left (by linarith : 1 + θ * (1 - u) * (1 - v) ≤ 2)
      (mul_nonneg hu.1.le hv.1.le)).trans_eq (mul_comm _ _)
  have ha_nn : 0 ≤ u ^ lam₁ := Real.rpow_nonneg hu.1.le _
  have hb_nn : 0 ≤ v ^ lam₂ := Real.rpow_nonneg hv.1.le _
  have ha_lt1 : u ^ lam₁ < 1 := Real.rpow_lt_one hu.1.le hu.2 hlam₁
  have hb_lt1 : v ^ lam₂ < 1 := Real.rpow_lt_one hv.1.le hv.2 hlam₂
  let a : unitInterval := ⟨u ^ lam₁, ha_nn, ha_lt1.le⟩
  let b : unitInterval := ⟨v ^ lam₂, hb_nn, hb_lt1.le⟩
  have hab_lt1 : u ^ lam₁ * v ^ lam₂ < 1 := by nlinarith
  have hden : 1 - α * u ^ lam₁ * v ^ lam₂ ≠ 0 := by
    have hle : α * (u ^ lam₁ * v ^ lam₂) ≤ 1 * (u ^ lam₁ * v ^ lam₂) :=
      mul_le_mul_of_nonneg_right hα.2 (mul_nonneg ha_nn hb_nn)
    linarith
  have hS_eq : S = (amhCopula α hα).survival ![a, b] := by
    rw [survival_amhCopula_apply hα hden]
    simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one, S]
  have hS_le1 : S ≤ 1 := hS_eq ▸ (amhCopula α hα).survival.le_one ![a, b]
  have hS_ge : u ^ (2 * lam₁) * v ^ (2 * lam₂) ≤ S := by
    rw [hS_eq]
    have hsq := sq_mul_sq_le_survival_amhCopula hα a b
    have ha2 : (a : ℝ) ^ 2 = u ^ (2 * lam₁) := by
      simp only [a, ← Real.rpow_two, ← Real.rpow_mul hu.1.le]
      congr 1; ring
    have hb2 : (b : ℝ) ^ 2 = v ^ (2 * lam₂) := by
      simp only [b, ← Real.rpow_two, ← Real.rpow_mul hv.1.le]
      congr 1; ring
    rwa [ha2, hb2] at hsq
  exact ⟨hF0, hF2, hS_ge, hS_le1⟩

private lemma integrable_cube_rpow_mul_rpow {r s : ℝ} (hr : -1 < r) (hs : -1 < s) :
    Integrable (fun u : Fin 2 → unitInterval ↦ (u 0 : ℝ) ^ r * (u 1 : ℝ) ^ s) volume := by
  have h0 : Integrable (fun p : unitInterval ↦ (p : ℝ) ^ r) volume := by
    rw [integrable_unitInterval_iff_integrableOn_Ioc (f := fun t : ℝ ↦ t ^ r),
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' hr
  have h1 : Integrable (fun p : unitInterval ↦ (p : ℝ) ^ s) volume := by
    rw [integrable_unitInterval_iff_integrableOn_Ioc (f := fun t : ℝ ↦ t ^ s),
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' hs
  have hmp := (volume_preserving_finTwoArrow unitInterval).symm
  have hprod : Integrable (fun p : unitInterval × unitInterval ↦
      (p.1 : ℝ) ^ r * (p.2 : ℝ) ^ s) volume := h0.mul_prod h1
  have heq : (fun p : unitInterval × unitInterval ↦ (p.1 : ℝ) ^ r * (p.2 : ℝ) ^ s) =
      (fun u : Fin 2 → unitInterval ↦ (u 0 : ℝ) ^ r * (u 1 : ℝ) ^ s) ∘
        ⇑(MeasurableEquiv.finTwoArrow (α := unitInterval)).symm := by
    ext p; simp [MeasurableEquiv.finTwoArrow]
  rw [heq] at hprod
  exact (hmp.integrable_comp_emb
    (MeasurableEquiv.finTwoArrow (α := unitInterval)).symm.measurableEmbedding).mp hprod

/-- Exact integrability condition for the Example 4.1 (`eq4.4*`) FGM–AMH `SCRI_γ` integrand on
`[0, 1]^2`: holds unconditionally for `1 ≤ γ`, and for `γ < 1` captures `-2 < (γ - 1) * lam_i`
together with the sharp joint-origin condition when `α = -1`. -/
@[nolint defsWithUnderscore] def scriFgmAmhIntegrableCond (γ θ α lam₁ lam₂ : ℝ) : Prop :=
  1 ≤ γ ∨
    (-2 < (γ - 1) * lam₁ ∧ -2 < (γ - 1) * lam₂ ∧
      (α = -1 →
        (-1 < θ → 3 * (1 - γ) < 2 / lam₁ + 2 / lam₂) ∧
        (θ = -1 →
          (lam₁ ≤ lam₂ →
            2 * (1 - γ) * lam₁ + (1 - γ) * lam₂ < 5 ∧
            3 * (1 - γ) < 2 / lam₁ + 3 / lam₂) ∧
          (lam₂ ≤ lam₁ →
            (1 - γ) * lam₁ + 2 * (1 - γ) * lam₂ < 5 ∧
            3 * (1 - γ) < 3 / lam₁ + 2 / lam₂))))

theorem scriFgmAmhIntegrableCond_of_one_le {γ θ α lam₁ lam₂ : ℝ} (hγ : 1 ≤ γ) :
    scriFgmAmhIntegrableCond γ θ α lam₁ lam₂ := Or.inl hγ

theorem scriFgmAmhIntegrableCond_of_neg_one_lt_alpha {γ θ α lam₁ lam₂ : ℝ}
    (hα : -1 < α) (hγ₁ : -2 < (γ - 1) * lam₁) (hγ₂ : -2 < (γ - 1) * lam₂) :
    scriFgmAmhIntegrableCond γ θ α lam₁ lam₂ := Or.inr ⟨hγ₁, hγ₂, fun h ↦ absurd h hα.ne'⟩

private lemma surv_fgm_amh_sharp_bounds {θ α lam₁ lam₂ u v : ℝ}
    (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    let F : ℝ := u * v * (1 + θ * (1 - u) * (1 - v))
    let a : ℝ := u ^ lam₁
    let b : ℝ := v ^ lam₂
    let S : ℝ := (a * b * (1 - α * (a + b - 1))) / (1 - α * a * b)
    u * v * max u v ≤ F ∧ F ≤ 2 * (u * v) ∧ (θ = -1 → F ≤ 2 * u * v * max u v) ∧
      (-1 < θ → min 1 (1 + θ) * (u * v) ≤ F) ∧ 0 < S ∧ S ≤ 1 ∧
      (-1 < α → min 1 ((1 + α) / 2) * (a * b) ≤ S) ∧
      (α = -1 → (1 / 2) * a * b * (a + b) ≤ S ∧ S ≤ a * b * (a + b)) ∧
      (v ≤ 3 / 4 → S ≤ (2 / (1 - (3 / 4 : ℝ) ^ lam₂)) * a) := by
  intro F a b S
  obtain ⟨_, hF2, hS_ge, hS_le1⟩ :=
    surv_fgm_amh_exp_pointwise_bounds hθ hα hlam₁ hlam₂ hu hv
  have ha0 : 0 < a := Real.rpow_pos_of_pos hu.1 _
  have hb0 : 0 < b := Real.rpow_pos_of_pos hv.1 _
  have ha1 : a < 1 := Real.rpow_lt_one hu.1.le hu.2 hlam₁
  have hb1 : b < 1 := Real.rpow_lt_one hv.1.le hv.2 hlam₂
  have hS0 : 0 < S :=
    (mul_pos (Real.rpow_pos_of_pos hu.1 _) (Real.rpow_pos_of_pos hv.1 _)).trans_le hS_ge
  have hw_nn : 0 ≤ (1 - u) * (1 - v) :=
    mul_nonneg (sub_nonneg.mpr hu.2.le) (sub_nonneg.mpr hv.2.le)
  have h1θ : max u v ≤ 1 + θ * (1 - u) * (1 - v) := by
    have h1 : 1 - (1 - u) * (1 - v) ≤ 1 + θ * (1 - u) * (1 - v) := by
      have := mul_le_mul_of_nonneg_right hθ.1 hw_nn; linarith
    have h2 : max u v ≤ u + v - u * v :=
      max_le (by nlinarith [hv.1, hu.2]) (by nlinarith [hu.1, hv.2])
    linarith
  have hF_low : u * v * max u v ≤ F :=
    mul_le_mul_of_nonneg_left h1θ (mul_nonneg hu.1.le hv.1.le)
  have hF_θm1 : θ = -1 → F ≤ 2 * u * v * max u v := fun h ↦ by
    subst h
    have hle : u + v - u * v ≤ 2 * max u v := by
      have : 0 ≤ u * v := mul_nonneg hu.1.le hv.1.le
      linarith [le_max_left u v, le_max_right u v]
    calc F = u * v * (u + v - u * v) := by dsimp [F]; ring
      _ ≤ u * v * (2 * max u v) := mul_le_mul_of_nonneg_left hle (mul_nonneg hu.1.le hv.1.le)
      _ = 2 * u * v * max u v := by ring
  have hF_θgt : -1 < θ → min 1 (1 + θ) * (u * v) ≤ F := fun _ ↦ by
    have hlb : min 1 (1 + θ) ≤ 1 + θ * (1 - u) * (1 - v) := by
      have hw1 : (1 - u) * (1 - v) ≤ 1 := by nlinarith [hu.1, hu.2, hv.1, hv.2]
      rcases le_or_gt 0 θ with h0 | h0
      · exact (min_le_left _ _).trans (by nlinarith)
      · exact (min_le_right _ _).trans (by nlinarith)
    exact (mul_le_mul_of_nonneg_right hlb (mul_nonneg hu.1.le hv.1.le)).trans_eq (by ring)
  have hd_pos : 0 < 1 - α * a * b := by nlinarith [hα.1, hα.2, mul_pos ha0 hb0]
  have hd_le2 : 1 - α * a * b ≤ 2 := by nlinarith [hα.1, hα.2, mul_pos ha0 hb0]
  have hS_αgt : -1 < α → min 1 ((1 + α) / 2) * (a * b) ≤ S := fun _ ↦ by
    dsimp only [S]
    rw [le_div_iff₀ hd_pos]
    rcases le_or_gt 0 α with h0 | h0
    · have hge : 1 - α * a * b ≤ 1 - α * (a + b - 1) := by
        nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr ha1.le)) (sub_nonneg.mpr hb1.le)]
      have hmin : min 1 ((1 + α) / 2) ≤ 1 := min_le_left _ _
      have hprod : min 1 ((1 + α) / 2) * (1 - α * a * b) ≤ 1 - α * (a + b - 1) :=
        (mul_le_mul_of_nonneg_right hmin hd_pos.le).trans (by linarith)
      exact (mul_le_mul_of_nonneg_left hprod (mul_pos ha0 hb0).le).trans_eq' (by ring)
    · have hnum : 1 + α ≤ 1 - α * (a + b - 1) := by nlinarith
      have hmin : min 1 ((1 + α) / 2) ≤ (1 + α) / 2 := min_le_right _ _
      have hprod : min 1 ((1 + α) / 2) * (1 - α * a * b) ≤ 1 - α * (a + b - 1) := by
        calc min 1 ((1 + α) / 2) * (1 - α * a * b) ≤ ((1 + α) / 2) * 2 :=
              mul_le_mul hmin hd_le2 hd_pos.le (by linarith [hα.1])
          _ = 1 + α := by ring
          _ ≤ 1 - α * (a + b - 1) := hnum
      exact (mul_le_mul_of_nonneg_left hprod (mul_pos ha0 hb0).le).trans_eq' (by ring)
  have hS_αm1 : α = -1 → (1 / 2) * a * b * (a + b) ≤ S ∧ S ≤ a * b * (a + b) := fun h ↦ by
    subst h
    have hnum : 1 - (-1 : ℝ) * (a + b - 1) = a + b := by ring
    dsimp only [S]; rw [hnum]
    refine ⟨(le_div_iff₀ hd_pos).mpr ?_, (div_le_iff₀ hd_pos).mpr ?_⟩
    · nlinarith [mul_pos (mul_pos ha0 hb0) (add_pos ha0 hb0)]
    · nlinarith [mul_pos (mul_pos ha0 hb0) (add_pos ha0 hb0)]
  have hS_v34 : v ≤ 3 / 4 → S ≤ (2 / (1 - (3 / 4 : ℝ) ^ lam₂)) * a := fun hv34 ↦ by
    have hb34 : b ≤ (3 / 4 : ℝ) ^ lam₂ := Real.rpow_le_rpow hv.1.le hv34 hlam₂.le
    have h34_lt1 : (3 / 4 : ℝ) ^ lam₂ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hlam₂
    have h1m : 0 < 1 - (3 / 4 : ℝ) ^ lam₂ := sub_pos.mpr h34_lt1
    have hαab : α * a * b ≤ (3 / 4 : ℝ) ^ lam₂ := by
      have h1 : α * (a * b) ≤ 1 * (a * b) := mul_le_mul_of_nonneg_right hα.2 (mul_pos ha0 hb0).le
      have h2 : a * b ≤ 1 * (3 / 4 : ℝ) ^ lam₂ :=
        mul_le_mul ha1.le hb34 hb0.le zero_le_one
      linarith
    have hden_ge : 1 - (3 / 4 : ℝ) ^ lam₂ ≤ 1 - α * a * b := by linarith
    have hnum_le : a * b * (1 - α * (a + b - 1)) ≤ 2 * a := by
      have h2 : 1 - α * (a + b - 1) ≤ 2 := by
        rcases le_or_gt 0 α with h0 | h0 <;> nlinarith [hα.1, hα.2]
      calc a * b * (1 - α * (a + b - 1)) ≤ a * b * 2 :=
            mul_le_mul_of_nonneg_left h2 (mul_pos ha0 hb0).le
        _ ≤ a * 1 * 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb1.le ha0.le)
            zero_le_two
        _ = 2 * a := by ring
    calc S = (a * b * (1 - α * (a + b - 1))) / (1 - α * a * b) := rfl
      _ ≤ (2 * a) / (1 - (3 / 4 : ℝ) ^ lam₂) := div_le_div₀ (by positivity) hnum_le h1m hden_ge
      _ = (2 / (1 - (3 / 4 : ℝ) ^ lam₂)) * a := by ring
  exact ⟨hF_low, hF2, hF_θm1, hF_θgt, hS0, hS_le1, hS_αgt, hS_αm1, hS_v34⟩

private lemma integrable_cube_swap {f : ℝ → ℝ → ℝ} :
    Integrable (fun p : Fin 2 → unitInterval ↦ f (p 1) (p 0)) volume ↔
      Integrable (fun p : Fin 2 → unitInterval ↦ f (p 0) (p 1)) volume := by
  have hmp := (volume_preserving_finTwoArrow unitInterval).symm
  have hsw := Measure.measurePreserving_swap (μ := (volume : Measure unitInterval))
    (ν := (volume : Measure unitInterval))
  have heq1 : (fun p : unitInterval × unitInterval ↦ f p.2 p.1) =
      (fun p : Fin 2 → unitInterval ↦ f (p 1) (p 0)) ∘
        ⇑(MeasurableEquiv.finTwoArrow (α := unitInterval)).symm := by
    ext p; simp [MeasurableEquiv.finTwoArrow]
  have heq2 : (fun p : unitInterval × unitInterval ↦ f p.1 p.2) =
      (fun p : Fin 2 → unitInterval ↦ f (p 0) (p 1)) ∘
        ⇑(MeasurableEquiv.finTwoArrow (α := unitInterval)).symm := by
    ext p; simp [MeasurableEquiv.finTwoArrow]
  have h1 : Integrable (fun p : unitInterval × unitInterval ↦ f p.2 p.1) volume ↔
      Integrable (fun p : Fin 2 → unitInterval ↦ f (p 1) (p 0)) volume := by
    rw [heq1]
    exact hmp.integrable_comp_emb
      (MeasurableEquiv.finTwoArrow (α := unitInterval)).symm.measurableEmbedding
  have h2 : Integrable (fun p : unitInterval × unitInterval ↦ f p.1 p.2) volume ↔
      Integrable (fun p : Fin 2 → unitInterval ↦ f (p 0) (p 1)) volume := by
    rw [heq2]
    exact hmp.integrable_comp_emb
      (MeasurableEquiv.finTwoArrow (α := unitInterval)).symm.measurableEmbedding
  rw [← h1, ← h2]
  have heq_sw : (fun p : unitInterval × unitInterval ↦ f p.2 p.1) =
      (fun p : unitInterval × unitInterval ↦ f p.1 p.2) ∘ ⇑MeasurableEquiv.prodComm := rfl
  rw [heq_sw, Measure.volume_eq_prod]
  exact hsw.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding

private lemma integrable_cube_ite_le_rpow {q r s : ℝ} (hq : 0 < q) (hr : -1 < r)
    (he : -1 < (r + 1) * q + s) :
    Integrable (fun p : Fin 2 → unitInterval ↦
      if (p 0 : ℝ) ≤ (p 1 : ℝ) ^ q then (p 0 : ℝ) ^ r * (p 1 : ℝ) ^ s else 0) volume := by
  rw [← integrable_cube_swap (f := fun u v ↦ if u ≤ v ^ q then u ^ r * v ^ s else 0)]
  have hm : AEStronglyMeasurable (fun p : Fin 2 → unitInterval ↦
      if (p 1 : ℝ) ≤ (p 0 : ℝ) ^ q then (p 1 : ℝ) ^ r * (p 0 : ℝ) ^ s else 0) volume := by
    have h0 : Measurable (fun p : Fin 2 → unitInterval ↦ (p 0 : ℝ)) :=
      measurable_subtype_coe.comp (measurable_pi_apply 0)
    have h1 : Measurable (fun p : Fin 2 → unitInterval ↦ (p 1 : ℝ)) :=
      measurable_subtype_coe.comp (measurable_pi_apply 1)
    exact (Measurable.ite (measurableSet_le h1 (h0.pow_const q))
      ((h1.pow_const r).mul (h0.pow_const s)) measurable_const).aestronglyMeasurable
  refine integrable_cube_two_of_tonelli (g := fun x y ↦ if y ≤ x ^ q then y ^ r * x ^ s else 0)
    hm ?_ ?_
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun x _ ↦ ?_
    have hint : IntegrableOn (fun y : ℝ ↦ y ^ r * x ^ s) (Set.Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' hr)).mul_const (x ^ s)
    exact (hint.indicator (measurableSet_Iic (a := x ^ q))).congr_fun
      (fun y _ ↦ by simp only [Set.indicator, Set.mem_Iic]) measurableSet_Ioc
  · have hbound : IntegrableOn (fun x : ℝ ↦ x ^ ((r + 1) * q + s) / (r + 1)) (Set.Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' he)).div_const (r + 1)
    refine hbound.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
    have hxq0 : 0 ≤ x ^ q := Real.rpow_nonneg hx.1.le _
    have hxq1 : x ^ q ≤ 1 := Real.rpow_le_one hx.1.le hx.2 hq.le
    have hcongr : Set.EqOn (fun y : ℝ ↦ |if y ≤ x ^ q then y ^ r * x ^ s else 0|)
        ((Set.Iic (x ^ q)).indicator (fun y : ℝ ↦ y ^ r * x ^ s)) (Set.Ioc 0 1) :=
      fun y hy ↦ by
        simp only [Set.indicator, Set.mem_Iic]
        split_ifs
        · exact abs_of_nonneg
            (mul_nonneg (Real.rpow_nonneg hy.1.le _) (Real.rpow_nonneg hx.1.le _))
        · exact abs_zero
    have hsub : Set.Ioc (0 : ℝ) 1 ∩ Set.Iic (x ^ q) = Set.Ioc 0 (x ^ q) := by
      ext y; exact ⟨fun ⟨hy, hyq⟩ ↦ ⟨hy.1, hyq⟩, fun ⟨hy0, hyq⟩ ↦ ⟨⟨hy0, hyq.trans hxq1⟩, hyq⟩⟩
    symm
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_fun measurableSet_Ioc hcongr,
      setIntegral_indicator measurableSet_Iic, hsub, ← intervalIntegral.integral_of_le hxq0,
      intervalIntegral.integral_mul_const, _root_.integral_rpow (Or.inl hr),
      Real.zero_rpow (by linarith), sub_zero, ← Real.rpow_mul hx.1.le, mul_comm q (r + 1),
      div_mul_eq_mul_div, ← Real.rpow_add hx.1]

private lemma integrable_cube_ite_rpow_le_le {q r s : ℝ} (hq : 1 ≤ q) (hr : r + 1 < 0)
    (he : -1 < (r + 1) * q + s) :
    Integrable (fun p : Fin 2 → unitInterval ↦
      if (p 1 : ℝ) ^ q ≤ p 0 ∧ (p 0 : ℝ) ≤ p 1 then (p 0 : ℝ) ^ r * (p 1 : ℝ) ^ s else 0)
      volume := by
  rw [← integrable_cube_swap (f := fun u v ↦
    if v ^ q ≤ u ∧ u ≤ v then u ^ r * v ^ s else 0)]
  have hm : AEStronglyMeasurable (fun p : Fin 2 → unitInterval ↦
      if (p 0 : ℝ) ^ q ≤ p 1 ∧ (p 1 : ℝ) ≤ p 0 then (p 1 : ℝ) ^ r * (p 0 : ℝ) ^ s else 0)
      volume := by
    have h0 : Measurable (fun p : Fin 2 → unitInterval ↦ (p 0 : ℝ)) :=
      measurable_subtype_coe.comp (measurable_pi_apply 0)
    have h1 : Measurable (fun p : Fin 2 → unitInterval ↦ (p 1 : ℝ)) :=
      measurable_subtype_coe.comp (measurable_pi_apply 1)
    exact (Measurable.ite
      ((measurableSet_le (h0.pow_const q) h1).inter (measurableSet_le h1 h0))
      ((h1.pow_const r).mul (h0.pow_const s)) measurable_const).aestronglyMeasurable
  refine integrable_cube_two_of_tonelli
    (g := fun x y ↦ if x ^ q ≤ y ∧ y ≤ x then y ^ r * x ^ s else 0) hm ?_ ?_
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
    have hxq0 : 0 < x ^ q := Real.rpow_pos_of_pos hx.1 _
    have hint_icc : IntegrableOn (fun y : ℝ ↦ y ^ r * x ^ s) (Set.Icc (x ^ q) x) :=
      ContinuousOn.integrableOn_Icc (ContinuousOn.mul
        ((continuousOn_id (s := Set.Icc (x ^ q) x)).rpow_const fun _ hy ↦
          Or.inl (hxq0.trans_le hy.1).ne') continuousOn_const)
    exact (hint_icc.integrable_indicator measurableSet_Icc).integrableOn.congr_fun
      (fun y _ ↦ by simp only [Set.indicator, Set.mem_Icc]) measurableSet_Ioc
  · have hbound : IntegrableOn (fun x : ℝ ↦ x ^ ((r + 1) * q + s) / (-(r + 1))) (Set.Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' he)).div_const (-(r + 1))
    have hval : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
        ∫ y in (0 : ℝ)..1, |if x ^ q ≤ y ∧ y ≤ x then y ^ r * x ^ s else 0| =
          (x ^ (r + 1) - x ^ ((r + 1) * q)) / (r + 1) * x ^ s := fun x hx ↦ by
      have hxq0 : 0 < x ^ q := Real.rpow_pos_of_pos hx.1 _
      have hqx : x ^ q ≤ x := Real.rpow_le_self_of_le_one hx.1.le hx.2 hq
      have hcongr : Set.EqOn (fun y : ℝ ↦ |if x ^ q ≤ y ∧ y ≤ x then y ^ r * x ^ s else 0|)
          ((Set.Icc (x ^ q) x).indicator (fun y : ℝ ↦ y ^ r * x ^ s)) (Set.Ioc 0 1) :=
        fun y hy ↦ by
          simp only [Set.indicator, Set.mem_Icc]
          split_ifs
          · exact abs_of_nonneg
              (mul_nonneg (Real.rpow_nonneg hy.1.le _) (Real.rpow_nonneg hx.1.le _))
          · exact abs_zero
      have hsub : Set.Ioc (0 : ℝ) 1 ∩ Set.Icc (x ^ q) x = Set.Icc (x ^ q) x := by
        ext y; exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨hxq0.trans_le h.1, h.2.trans hx.2⟩, h⟩⟩
      have h0_nmem : (0 : ℝ) ∉ Set.uIcc (x ^ q) x := by
        rw [Set.uIcc_of_le hqx]; exact fun h ↦ absurd h.1 hxq0.not_ge
      rw [intervalIntegral.integral_of_le zero_le_one,
        setIntegral_congr_fun measurableSet_Ioc hcongr,
        setIntegral_indicator measurableSet_Icc, hsub, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hqx, intervalIntegral.integral_mul_const,
        _root_.integral_rpow (Or.inr ⟨by linarith, h0_nmem⟩), ← Real.rpow_mul hx.1.le,
        mul_comm q (r + 1)]
    have hm_rhs : Measurable (fun x : ℝ ↦ (x ^ (r + 1) - x ^ ((r + 1) * q)) / (r + 1) * x ^ s) :=
      (((measurable_id.pow_const (r + 1)).sub
        (measurable_id.pow_const ((r + 1) * q))).div_const (r + 1)).mul (measurable_id.pow_const s)
    refine hbound.mono' (hm_rhs.aestronglyMeasurable.congr
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ (hval x hx).symm)) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
    rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _),
      hval x hx]
    have hxs : 0 ≤ x ^ s := Real.rpow_nonneg hx.1.le _
    have hpos_x : 0 ≤ x ^ (r + 1) := Real.rpow_nonneg hx.1.le _
    have hdiv : (x ^ (r + 1) - x ^ ((r + 1) * q)) / (r + 1) ≤
        x ^ ((r + 1) * q) / (-(r + 1)) := by
      rw [show (x ^ (r + 1) - x ^ ((r + 1) * q)) / (r + 1) =
          (x ^ ((r + 1) * q) - x ^ (r + 1)) / (-(r + 1)) by
        field_simp [(by linarith : r + 1 ≠ 0)]; ring]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    calc (x ^ (r + 1) - x ^ ((r + 1) * q)) / (r + 1) * x ^ s
        ≤ (x ^ ((r + 1) * q) / (-(r + 1))) * x ^ s := mul_le_mul_of_nonneg_right hdiv hxs
      _ = x ^ ((r + 1) * q + s) / (-(r + 1)) := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add hx.1]

private lemma integrable_scri_fgm_amh_exp_of_cond {γ θ α lam₁ lam₂ : ℝ}
    (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hcond : scriFgmAmhIntegrableCond γ θ α lam₁ lam₂) :
    Integrable (fun p : Fin 2 → unitInterval ↦
      ((p 0 : ℝ) * p 1 * (1 + θ * (1 - p 0) * (1 - p 1))) *
        (((p 0 : ℝ) ^ lam₁ * (p 1 : ℝ) ^ lam₂ *
          (1 - α * ((p 0 : ℝ) ^ lam₁ + (p 1 : ℝ) ^ lam₂ - 1))) /
          (1 - α * (p 0 : ℝ) ^ lam₁ * (p 1 : ℝ) ^ lam₂)) ^ (γ - 1)) volume := by
  let g : ℝ → ℝ → ℝ := fun u v ↦
    (u * v * (1 + θ * (1 - u) * (1 - v))) *
      ((u ^ lam₁ * v ^ lam₂ * (1 - α * (u ^ lam₁ + v ^ lam₂ - 1))) /
        (1 - α * u ^ lam₁ * v ^ lam₂)) ^ (γ - 1)
  have hmeas : AEStronglyMeasurable (fun p : Fin 2 → unitInterval ↦ g (p 0) (p 1)) volume := by
    have h0 : Measurable (fun p : Fin 2 → unitInterval ↦ (p 0 : ℝ)) :=
      measurable_subtype_coe.comp (measurable_pi_apply 0)
    have h1 : Measurable (fun p : Fin 2 → unitInterval ↦ (p 1 : ℝ)) :=
      measurable_subtype_coe.comp (measurable_pi_apply 1)
    have hFmeas : Measurable (fun p : Fin 2 → unitInterval ↦
        (p 0 : ℝ) * p 1 * (1 + θ * (1 - p 0) * (1 - p 1))) :=
      (h0.mul h1).mul (measurable_const.add
        ((measurable_const.mul (measurable_const.sub h0)).mul (measurable_const.sub h1)))
    have hSmeas : Measurable (fun p : Fin 2 → unitInterval ↦
        ((p 0 : ℝ) ^ lam₁ * (p 1 : ℝ) ^ lam₂ *
          (1 - α * ((p 0 : ℝ) ^ lam₁ + (p 1 : ℝ) ^ lam₂ - 1))) /
          (1 - α * (p 0 : ℝ) ^ lam₁ * (p 1 : ℝ) ^ lam₂)) :=
      (((h0.pow_const lam₁).mul (h1.pow_const lam₂)).mul (measurable_const.sub
        (measurable_const.mul (((h0.pow_const lam₁).add (h1.pow_const lam₂)).sub
          measurable_const)))).div
        (measurable_const.sub ((measurable_const.mul (h0.pow_const lam₁)).mul
          (h1.pow_const lam₂)))
    exact (hFmeas.mul (hSmeas.pow_const (γ - 1))).aestronglyMeasurable
  have h_of_one_le : 1 ≤ γ → Integrable (fun p : Fin 2 → unitInterval ↦ g (p 0) (p 1)) volume :=
    fun hγ1 ↦ by
      refine Integrable.of_bound hmeas 2 ?_
      filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with p hp
      obtain ⟨hF0, hF2, _, _, hS0, hS1, _, _, _⟩ :=
        surv_fgm_amh_sharp_bounds hθ hα hlam₁ hlam₂ (hp 0) (hp 1)
      have hFnn : 0 ≤ (p 0 : ℝ) * p 1 * (1 + θ * (1 - p 0) * (1 - p 1)) :=
        (mul_nonneg (mul_nonneg (hp 0).1.le (hp 1).1.le)
          (le_max_of_le_left (hp 0).1.le)).trans hF0
      rw [Real.norm_of_nonneg (mul_nonneg hFnn (Real.rpow_nonneg hS0.le _))]
      have hrp : (((p 0 : ℝ) ^ lam₁ * (p 1 : ℝ) ^ lam₂ *
          (1 - α * ((p 0 : ℝ) ^ lam₁ + (p 1 : ℝ) ^ lam₂ - 1))) /
          (1 - α * (p 0 : ℝ) ^ lam₁ * (p 1 : ℝ) ^ lam₂)) ^ (γ - 1) ≤ 1 :=
        Real.rpow_le_one hS0.le hS1 (sub_nonneg.mpr hγ1)
      have huv1 : (p 0 : ℝ) * p 1 ≤ 1 := by nlinarith [(hp 0).1, (hp 0).2, (hp 1).1, (hp 1).2]
      exact (mul_le_of_le_one_right hFnn hrp).trans (hF2.trans (by linarith))
  rcases hcond with hγ1 | ⟨hγ₁, hγ₂, hαm1⟩
  · exact h_of_one_le hγ1
  rcases lt_or_ge γ 1 with hγ_lt1 | hγ1
  · let p : ℝ := 1 - γ
    have hp_pos : 0 < p := sub_pos.mpr hγ_lt1
    rcases lt_or_eq_of_le hα.1 with hα_gt | rfl
    · let cS : ℝ := min 1 ((1 + α) / 2)
      have hcS : 0 < cS := lt_min zero_lt_one (by linarith)
      refine ((integrable_cube_rpow_mul_rpow (by linarith : -1 < 1 + (γ - 1) * lam₁)
        (by linarith : -1 < 1 + (γ - 1) * lam₂)).const_mul (2 * cS ^ (γ - 1))).mono' hmeas ?_
      filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with x hx
      obtain ⟨hF0, hF2, _, _, hS0, _, hS_αgt, _, _⟩ :=
        surv_fgm_amh_sharp_bounds hθ hα hlam₁ hlam₂ (hx 0) (hx 1)
      have hS_lb := hS_αgt hα_gt
      have hu0 := (hx 0).1; have hv0 := (hx 1).1
      have hFnn : 0 ≤ (x 0 : ℝ) * x 1 * (1 + θ * (1 - x 0) * (1 - x 1)) :=
        (mul_nonneg (mul_nonneg hu0.le hv0.le) (le_max_of_le_left hu0.le)).trans hF0
      rw [Real.norm_of_nonneg (mul_nonneg hFnn (Real.rpow_nonneg hS0.le _))]
      have hrp : (((x 0 : ℝ) ^ lam₁ * (x 1 : ℝ) ^ lam₂ *
          (1 - α * ((x 0 : ℝ) ^ lam₁ + (x 1 : ℝ) ^ lam₂ - 1))) /
          (1 - α * (x 0 : ℝ) ^ lam₁ * (x 1 : ℝ) ^ lam₂)) ^ (γ - 1) ≤
          cS ^ (γ - 1) * ((x 0 : ℝ) ^ ((γ - 1) * lam₁) * (x 1 : ℝ) ^ ((γ - 1) * lam₂)) := by
        have hpos_lb : 0 < cS * ((x 0 : ℝ) ^ lam₁ * (x 1 : ℝ) ^ lam₂) :=
          mul_pos hcS (mul_pos (Real.rpow_pos_of_pos hu0 _) (Real.rpow_pos_of_pos hv0 _))
        refine (Real.rpow_le_rpow_of_nonpos hpos_lb hS_lb (sub_nonpos.mpr hγ_lt1.le)).trans_eq ?_
        rw [Real.mul_rpow hcS.le (mul_nonneg (Real.rpow_nonneg hu0.le _)
          (Real.rpow_nonneg hv0.le _)), Real.mul_rpow (Real.rpow_nonneg hu0.le _)
          (Real.rpow_nonneg hv0.le _), ← Real.rpow_mul hu0.le, ← Real.rpow_mul hv0.le,
          mul_comm lam₁, mul_comm lam₂]
      calc g (x 0) (x 1)
          ≤ (2 * ((x 0 : ℝ) * x 1)) * (cS ^ (γ - 1) *
              ((x 0 : ℝ) ^ ((γ - 1) * lam₁) * (x 1 : ℝ) ^ ((γ - 1) * lam₂))) :=
            mul_le_mul hF2 hrp (Real.rpow_nonneg hS0.le _) (by positivity)
        _ = 2 * cS ^ (γ - 1) * (((x 0 : ℝ) ^ (1 : ℝ) * (x 0 : ℝ) ^ ((γ - 1) * lam₁)) *
              ((x 1 : ℝ) ^ (1 : ℝ) * (x 1 : ℝ) ^ ((γ - 1) * lam₂))) := by
            rw [Real.rpow_one, Real.rpow_one]; ring
        _ = 2 * cS ^ (γ - 1) *
              ((x 0 : ℝ) ^ (1 + (γ - 1) * lam₁) * (x 1 : ℝ) ^ (1 + (γ - 1) * lam₂)) := by
            rw [← Real.rpow_add hu0, ← Real.rpow_add hv0]
    · obtain ⟨hθgt, hθm1⟩ := hαm1 rfl
      rcases lt_or_eq_of_le hθ.1 with hθ_gt | rfl
      · have h3p : 3 * p < 2 / lam₁ + 2 / lam₂ := hθgt hθ_gt
        have hp1 : p * lam₁ < 2 := by dsimp [p]; linarith
        have hp2 : p * lam₂ < 2 := by dsimp [p]; linarith
        let L : ℝ := max 0 (2 - 2 / (p * lam₂))
        let R : ℝ := min 1 (2 / (p * lam₁) - 1)
        have hLR : L < R := by
          dsimp [L, R]
          have hpl1 : 1 < 2 / (p * lam₁) := (one_lt_div (mul_pos hp_pos hlam₁)).mpr (by linarith)
          have hpl2 : 1 < 2 / (p * lam₂) := (one_lt_div (mul_pos hp_pos hlam₂)).mpr (by linarith)
          have hdiv : 3 < 2 / (p * lam₁) + 2 / (p * lam₂) := by
            have := div_lt_div_of_pos_right h3p hp_pos
            field_simp [hp_pos.ne', hlam₁.ne', hlam₂.ne'] at this ⊢
            linarith
          exact lt_min (max_lt zero_lt_one (by linarith)) (max_lt (by linarith) (by linarith))
        let t : ℝ := (L + R) / 2
        have ht0 : 0 ≤ t := by dsimp [t]; linarith [le_max_left 0 (2 - 2 / (p * lam₂)), hLR]
        have ht1 : t ≤ 1 := by dsimp [t]; linarith [min_le_left 1 (2 / (p * lam₁) - 1), hLR]
        have htl : 2 - 2 / (p * lam₂) < t := by
          dsimp [t]; linarith [le_max_right 0 (2 - 2 / (p * lam₂)), hLR]
        have htr : t < 2 / (p * lam₁) - 1 := by
          dsimp [t]; linarith [min_le_right 1 (2 / (p * lam₁) - 1), hLR]
        have hr₁ : -1 < 1 - p * (1 + t) * lam₁ := by
          have : p * (1 + t) * lam₁ < 2 := by
            have h1 := mul_lt_mul_of_pos_left (by linarith : 1 + t < 2 / (p * lam₁))
              (mul_pos hp_pos hlam₁)
            have heq : p * lam₁ * (2 / (p * lam₁)) = 2 := by
              field_simp [(mul_pos hp_pos hlam₁).ne']
            linarith [show p * (1 + t) * lam₁ = p * lam₁ * (1 + t) by ring]
          linarith
        have hr₂ : -1 < 1 - p * (2 - t) * lam₂ := by
          have : p * (2 - t) * lam₂ < 2 := by
            have h1 := mul_lt_mul_of_pos_left (by linarith : 2 - t < 2 / (p * lam₂))
              (mul_pos hp_pos hlam₂)
            have heq : p * lam₂ * (2 / (p * lam₂)) = 2 := by
              field_simp [(mul_pos hp_pos hlam₂).ne']
            linarith [show p * (2 - t) * lam₂ = p * lam₂ * (2 - t) by ring]
          linarith
        refine ((integrable_cube_rpow_mul_rpow hr₁ hr₂).const_mul
          (2 * (1 / 2 : ℝ) ^ (γ - 1))).mono' hmeas ?_
        filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with x hx
        obtain ⟨hF0, hF2, _, _, hS0, _, _, hS_αm1, _⟩ :=
          surv_fgm_amh_sharp_bounds hθ hα hlam₁ hlam₂ (hx 0) (hx 1)
        obtain ⟨hS_lb, _⟩ := hS_αm1 rfl
        have hu0 := (hx 0).1; have hv0 := (hx 1).1
        have hFnn : 0 ≤ (x 0 : ℝ) * x 1 * (1 + θ * (1 - x 0) * (1 - x 1)) :=
          (mul_nonneg (mul_nonneg hu0.le hv0.le) (le_max_of_le_left hu0.le)).trans hF0
        rw [Real.norm_of_nonneg (mul_nonneg hFnn (Real.rpow_nonneg hS0.le _))]
        have ha0 : 0 < (x 0 : ℝ) ^ lam₁ := Real.rpow_pos_of_pos hu0 _
        have hb0 : 0 < (x 1 : ℝ) ^ lam₂ := Real.rpow_pos_of_pos hv0 _
        have hadd : (x 0 : ℝ) ^ (t * lam₁) * (x 1 : ℝ) ^ ((1 - t) * lam₂) ≤
            (x 0 : ℝ) ^ lam₁ + (x 1 : ℝ) ^ lam₂ := by
          rw [mul_comm t lam₁, mul_comm (1 - t) lam₂, Real.rpow_mul hu0.le, Real.rpow_mul hv0.le]
          rcases le_total ((x 0 : ℝ) ^ lam₁) ((x 1 : ℝ) ^ lam₂) with hab | hba
          · have h1 : ((x 0 : ℝ) ^ lam₁) ^ t ≤ ((x 1 : ℝ) ^ lam₂) ^ t :=
              Real.rpow_le_rpow ha0.le hab ht0
            calc ((x 0 : ℝ) ^ lam₁) ^ t * ((x 1 : ℝ) ^ lam₂) ^ (1 - t)
                ≤ ((x 1 : ℝ) ^ lam₂) ^ t * ((x 1 : ℝ) ^ lam₂) ^ (1 - t) :=
                  mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hb0.le _)
              _ = (x 1 : ℝ) ^ lam₂ := by rw [← Real.rpow_add hb0, add_sub_cancel, Real.rpow_one]
              _ ≤ (x 0 : ℝ) ^ lam₁ + (x 1 : ℝ) ^ lam₂ := le_add_of_nonneg_left ha0.le
          · have h1 : ((x 1 : ℝ) ^ lam₂) ^ (1 - t) ≤ ((x 0 : ℝ) ^ lam₁) ^ (1 - t) :=
              Real.rpow_le_rpow hb0.le hba (sub_nonneg.mpr ht1)
            calc ((x 0 : ℝ) ^ lam₁) ^ t * ((x 1 : ℝ) ^ lam₂) ^ (1 - t)
                ≤ ((x 0 : ℝ) ^ lam₁) ^ t * ((x 0 : ℝ) ^ lam₁) ^ (1 - t) :=
                  mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ha0.le _)
              _ = (x 0 : ℝ) ^ lam₁ := by rw [← Real.rpow_add ha0, add_sub_cancel, Real.rpow_one]
              _ ≤ (x 0 : ℝ) ^ lam₁ + (x 1 : ℝ) ^ lam₂ := le_add_of_nonneg_right hb0.le
        have hS_lb2 : (1 / 2 : ℝ) * ((x 0 : ℝ) ^ ((1 + t) * lam₁) *
            (x 1 : ℝ) ^ ((2 - t) * lam₂)) ≤
            ((x 0 : ℝ) ^ lam₁ * (x 1 : ℝ) ^ lam₂ *
              (1 - (-1) * ((x 0 : ℝ) ^ lam₁ + (x 1 : ℝ) ^ lam₂ - 1))) /
              (1 - (-1) * (x 0 : ℝ) ^ lam₁ * (x 1 : ℝ) ^ lam₂) := by
          refine le_trans ?_ hS_lb
          have ha_eq : (x 0 : ℝ) ^ ((1 + t) * lam₁) =
              (x 0 : ℝ) ^ lam₁ * (x 0 : ℝ) ^ (t * lam₁) := by
            rw [← Real.rpow_add hu0]; congr 1; ring
          have hb_eq : (x 1 : ℝ) ^ ((2 - t) * lam₂) =
              (x 1 : ℝ) ^ lam₂ * (x 1 : ℝ) ^ ((1 - t) * lam₂) := by
            rw [← Real.rpow_add hv0]; congr 1; ring
          rw [ha_eq, hb_eq]
          nlinarith [mul_pos ha0 hb0]
        have hpos_lb2 : 0 < (1 / 2 : ℝ) * ((x 0 : ℝ) ^ ((1 + t) * lam₁) *
            (x 1 : ℝ) ^ ((2 - t) * lam₂)) :=
          mul_pos (by norm_num) (mul_pos (Real.rpow_pos_of_pos hu0 _) (Real.rpow_pos_of_pos hv0 _))
        have hrp :
            (((x 0 : ℝ) ^ lam₁ * (x 1 : ℝ) ^ lam₂ *
              (1 - (-1) * ((x 0 : ℝ) ^ lam₁ + (x 1 : ℝ) ^ lam₂ - 1))) /
              (1 - (-1) * (x 0 : ℝ) ^ lam₁ * (x 1 : ℝ) ^ lam₂)) ^ (γ - 1) ≤
              (1 / 2 : ℝ) ^ (γ - 1) *
                ((x 0 : ℝ) ^ (-p * (1 + t) * lam₁) * (x 1 : ℝ) ^ (-p * (2 - t) * lam₂)) := by
          refine (Real.rpow_le_rpow_of_nonpos hpos_lb2 hS_lb2 (sub_nonpos.mpr hγ_lt1.le)).trans_eq
            ?_
          rw [Real.mul_rpow (by norm_num) (mul_nonneg (Real.rpow_nonneg hu0.le _)
              (Real.rpow_nonneg hv0.le _)), Real.mul_rpow (Real.rpow_nonneg hu0.le _)
              (Real.rpow_nonneg hv0.le _), ← Real.rpow_mul hu0.le, ← Real.rpow_mul hv0.le,
            show (1 + t) * lam₁ * (γ - 1) = -p * (1 + t) * lam₁ by dsimp [p]; ring,
            show (2 - t) * lam₂ * (γ - 1) = -p * (2 - t) * lam₂ by dsimp [p]; ring]
        calc g (x 0) (x 1)
            ≤ (2 * ((x 0 : ℝ) * x 1)) * ((1 / 2 : ℝ) ^ (γ - 1) *
                ((x 0 : ℝ) ^ (-p * (1 + t) * lam₁) * (x 1 : ℝ) ^ (-p * (2 - t) * lam₂))) :=
              mul_le_mul hF2 hrp (Real.rpow_nonneg hS0.le _) (by positivity)
          _ = 2 * (1 / 2 : ℝ) ^ (γ - 1) *
                (((x 0 : ℝ) ^ (1 : ℝ) * (x 0 : ℝ) ^ (-p * (1 + t) * lam₁)) *
                 ((x 1 : ℝ) ^ (1 : ℝ) * (x 1 : ℝ) ^ (-p * (2 - t) * lam₂))) := by
              rw [Real.rpow_one, Real.rpow_one]; ring
          _ = 2 * (1 / 2 : ℝ) ^ (γ - 1) *
                ((x 0 : ℝ) ^ (1 - p * (1 + t) * lam₁) * (x 1 : ℝ) ^ (1 - p * (2 - t) * lam₂)) := by
              rw [← Real.rpow_add hu0, ← Real.rpow_add hv0,
                show 1 + -p * (1 + t) * lam₁ = 1 - p * (1 + t) * lam₁ by ring,
                show 1 + -p * (2 - t) * lam₂ = 1 - p * (2 - t) * lam₂ by ring]
      · obtain ⟨h12, h21⟩ := hθm1 rfl
        have h_ordered : ∀ {a₁ a₂ : ℝ}, 0 < a₁ → 0 < a₂ → a₁ ≤ a₂ →
            -2 < (γ - 1) * a₁ → -2 < (γ - 1) * a₂ →
            2 * p * a₁ + p * a₂ < 5 → 3 * p < 2 / a₁ + 3 / a₂ →
            Integrable (fun x : Fin 2 → unitInterval ↦
              ((x 0 : ℝ) * x 1 * (1 + (-1 : ℝ) * (1 - x 0) * (1 - x 1))) *
                (((x 0 : ℝ) ^ a₁ * (x 1 : ℝ) ^ a₂ *
                  (1 - (-1 : ℝ) * ((x 0 : ℝ) ^ a₁ + (x 1 : ℝ) ^ a₂ - 1))) /
                  (1 - (-1 : ℝ) * (x 0 : ℝ) ^ a₁ * (x 1 : ℝ) ^ a₂)) ^ (γ - 1)) volume := by
          intro a₁ a₂ ha₁ ha₂ ha₁₂ hγa₁ hγa₂ h5 h3p
          let q : ℝ := a₂ / a₁
          have hq1 : 1 ≤ q := (one_le_div ha₁).mpr ha₁₂
          have hp₁ : p * a₁ < 2 := by dsimp [p]; linarith
          have hp₂ : p * a₂ < 2 := by dsimp [p]; linarith
          let f₁ : (Fin 2 → unitInterval) → ℝ := fun x ↦
            if (x 1 : ℝ) ≤ x 0 then (x 0 : ℝ) ^ (2 - 2 * p * a₁) * (x 1 : ℝ) ^ (1 - p * a₂)
            else 0
          let f₂ : (Fin 2 → unitInterval) → ℝ := fun x ↦
            if (x 0 : ℝ) ≤ (x 1 : ℝ) ^ q then
              (x 0 : ℝ) ^ (1 - p * a₁) * (x 1 : ℝ) ^ (2 - 2 * p * a₂) else 0
          have hf₁ : Integrable f₁ volume := by
            have hswap : Integrable (fun x : Fin 2 → unitInterval ↦
                if (x 0 : ℝ) ≤ x 1 then (x 0 : ℝ) ^ (1 - p * a₂) * (x 1 : ℝ) ^ (2 - 2 * p * a₁)
                else 0) volume := by
              simpa only [Real.rpow_one] using
                integrable_cube_ite_le_rpow (q := 1) (r := 1 - p * a₂) (s := 2 - 2 * p * a₁)
                  zero_lt_one (by linarith) (by linarith)
            refine ((integrable_cube_swap (f := fun u v ↦
              if u ≤ v then u ^ (1 - p * a₂) * v ^ (2 - 2 * p * a₁) else 0)).mpr hswap).congr
              (ae_of_all _ fun x ↦ ?_)
            dsimp only [f₁]; split_ifs <;> [ring; rfl]
          have hf₂ : Integrable f₂ volume := by
            refine integrable_cube_ite_le_rpow (q := q) (r := 1 - p * a₁) (s := 2 - 2 * p * a₂)
              (div_pos ha₂ ha₁) (by linarith) ?_
            have heq : (1 - p * a₁ + 1) * q + (2 - 2 * p * a₂) =
                a₂ * (2 / a₁ + 3 / a₂ - 3 * p) - 1 := by
              dsimp [q]; field_simp [ha₁.ne', ha₂.ne']; ring
            rw [heq]; linarith [mul_pos ha₂ (sub_pos.mpr h3p)]
          have hf₃ : Integrable (fun x : Fin 2 → unitInterval ↦
              if (x 1 : ℝ) ^ q ≤ x 0 ∧ (x 0 : ℝ) ≤ x 1 then
                (x 0 : ℝ) ^ (1 - 2 * p * a₁) * (x 1 : ℝ) ^ (2 - p * a₂) else 0) volume := by
            rcases lt_trichotomy (2 - 2 * p * a₁) 0 with hr_lt | hr_eq | hr_gt
            · refine integrable_cube_ite_rpow_le_le hq1 (by linarith) ?_
              have heq : (1 - 2 * p * a₁ + 1) * q + (2 - p * a₂) =
                  a₂ * (2 / a₁ + 3 / a₂ - 3 * p) - 1 := by
                dsimp [q]; field_simp [ha₁.ne', ha₂.ne']; ring
              rw [heq]; linarith [mul_pos ha₂ (sub_pos.mpr h3p)]
            · let δ : ℝ := (2 - p * a₂) / (2 * q)
              have hδ : 0 < δ := div_pos (by linarith) (by positivity)
              have hδq : δ * q = (2 - p * a₂) / 2 := by
                dsimp [δ]; field_simp [(by linarith : q ≠ 0)]
              have hdom : Integrable (fun x : Fin 2 → unitInterval ↦
                  if (x 1 : ℝ) ^ q ≤ x 0 ∧ (x 0 : ℝ) ≤ x 1 then
                    (x 0 : ℝ) ^ (-1 - δ) * (x 1 : ℝ) ^ (2 - p * a₂) else 0) volume :=
                integrable_cube_ite_rpow_le_le hq1 (by linarith) (by linarith)
              refine hdom.mono' ?_ ?_
              · have h0 : Measurable (fun x : Fin 2 → unitInterval ↦ (x 0 : ℝ)) :=
                  measurable_subtype_coe.comp (measurable_pi_apply 0)
                have h1 : Measurable (fun x : Fin 2 → unitInterval ↦ (x 1 : ℝ)) :=
                  measurable_subtype_coe.comp (measurable_pi_apply 1)
                exact (Measurable.ite ((measurableSet_le (h1.pow_const q) h0).inter
                  (measurableSet_le h0 h1)) ((h0.pow_const _).mul (h1.pow_const _))
                  measurable_const).aestronglyMeasurable
              · filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with x hx
                split_ifs with hband
                · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hx 0).1.le _)
                    (Real.rpow_nonneg (hx 1).1.le _))]
                  exact mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow_of_exponent_ge (hx 0).1 (hx 0).2.le (by linarith))
                    (Real.rpow_nonneg (hx 1).1.le _)
                · simp
            · have hdom : Integrable (fun x : Fin 2 → unitInterval ↦
                  if (x 0 : ℝ) ≤ x 1 then
                    (x 0 : ℝ) ^ (1 - 2 * p * a₁) * (x 1 : ℝ) ^ (2 - p * a₂) else 0) volume := by
                simpa only [Real.rpow_one] using
                  integrable_cube_ite_le_rpow (q := 1) (r := 1 - 2 * p * a₁) (s := 2 - p * a₂)
                    zero_lt_one (by linarith) (by linarith)
              refine hdom.mono' ?_ ?_
              · have h0 : Measurable (fun x : Fin 2 → unitInterval ↦ (x 0 : ℝ)) :=
                  measurable_subtype_coe.comp (measurable_pi_apply 0)
                have h1 : Measurable (fun x : Fin 2 → unitInterval ↦ (x 1 : ℝ)) :=
                  measurable_subtype_coe.comp (measurable_pi_apply 1)
                exact (Measurable.ite ((measurableSet_le (h1.pow_const q) h0).inter
                  (measurableSet_le h0 h1)) ((h0.pow_const _).mul (h1.pow_const _))
                  measurable_const).aestronglyMeasurable
              · filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with x hx
                have hnn : 0 ≤ (x 0 : ℝ) ^ (1 - 2 * p * a₁) * (x 1 : ℝ) ^ (2 - p * a₂) :=
                  mul_nonneg (Real.rpow_nonneg (hx 0).1.le _) (Real.rpow_nonneg (hx 1).1.le _)
                by_cases hband : (x 1 : ℝ) ^ q ≤ x 0 ∧ (x 0 : ℝ) ≤ x 1
                · simp only [hband, and_self, ↓reduceIte]; rw [Real.norm_of_nonneg hnn]
                · simp only [hband, ↓reduceIte, norm_zero]
                  split_ifs <;> [exact hnn; exact le_rfl]
          let C : ℝ := 2 * (1 / 2 : ℝ) ^ (γ - 1)
          have hC : 0 < C := by positivity
          refine (((hf₁.add hf₂).add hf₃).const_mul C).mono' ?_ ?_
          · have h0 : Measurable (fun x : Fin 2 → unitInterval ↦ (x 0 : ℝ)) :=
              measurable_subtype_coe.comp (measurable_pi_apply 0)
            have h1 : Measurable (fun x : Fin 2 → unitInterval ↦ (x 1 : ℝ)) :=
              measurable_subtype_coe.comp (measurable_pi_apply 1)
            have hmF : Measurable (fun x : Fin 2 → unitInterval ↦
                (x 0 : ℝ) * x 1 * (1 + (-1 : ℝ) * (1 - x 0) * (1 - x 1))) :=
              (h0.mul h1).mul (measurable_const.add ((measurable_const.mul
                (measurable_const.sub h0)).mul (measurable_const.sub h1)))
            have hmS : Measurable (fun x : Fin 2 → unitInterval ↦
                ((x 0 : ℝ) ^ a₁ * (x 1 : ℝ) ^ a₂ *
                  (1 - (-1 : ℝ) * ((x 0 : ℝ) ^ a₁ + (x 1 : ℝ) ^ a₂ - 1))) /
                  (1 - (-1 : ℝ) * (x 0 : ℝ) ^ a₁ * (x 1 : ℝ) ^ a₂)) :=
              (((h0.pow_const a₁).mul (h1.pow_const a₂)).mul (measurable_const.sub
                (measurable_const.mul (((h0.pow_const a₁).add (h1.pow_const a₂)).sub
                  measurable_const)))).div (measurable_const.sub ((measurable_const.mul
                    (h0.pow_const a₁)).mul (h1.pow_const a₂)))
            exact (hmF.mul (hmS.pow_const (γ - 1))).aestronglyMeasurable
          · filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 2)] with x hx
            obtain ⟨hF0, _, hF_θm1, _, hS0, _, _, hS_αm1, _⟩ :=
              surv_fgm_amh_sharp_bounds (θ := -1) (α := -1) (by norm_num) (by norm_num) ha₁ ha₂
                (hx 0) (hx 1)
            obtain ⟨hS_lb, _⟩ := hS_αm1 rfl
            have hu0 := (hx 0).1; have hv0 := (hx 1).1
            have ha0 : 0 < (x 0 : ℝ) ^ a₁ := Real.rpow_pos_of_pos hu0 _
            have hb0 : 0 < (x 1 : ℝ) ^ a₂ := Real.rpow_pos_of_pos hv0 _
            have hFnn : 0 ≤ (x 0 : ℝ) * x 1 * (1 + (-1 : ℝ) * (1 - x 0) * (1 - x 1)) :=
              (mul_nonneg (mul_nonneg hu0.le hv0.le) (le_max_of_le_left hu0.le)).trans hF0
            rw [Real.norm_of_nonneg (mul_nonneg hFnn (Real.rpow_nonneg hS0.le _))]
            have hF_ub := hF_θm1 rfl
            have h_sum_ge : ∀ (T : ℝ), 0 < T → T ≤ (x 0 : ℝ) ^ a₁ + (x 1 : ℝ) ^ a₂ →
                ∀ (M : ℝ), max (x 0 : ℝ) (x 1 : ℝ) ≤ M →
                (x 0 : ℝ) * x 1 * (1 + (-1 : ℝ) * (1 - x 0) * (1 - x 1)) *
                  (((x 0 : ℝ) ^ a₁ * (x 1 : ℝ) ^ a₂ *
                    (1 - (-1 : ℝ) * ((x 0 : ℝ) ^ a₁ + (x 1 : ℝ) ^ a₂ - 1))) /
                    (1 - (-1 : ℝ) * (x 0 : ℝ) ^ a₁ * (x 1 : ℝ) ^ a₂)) ^ (γ - 1) ≤
                  C * ((x 0 : ℝ) * x 1 * M * ((x 0 : ℝ) ^ a₁ * (x 1 : ℝ) ^ a₂ * T) ^ (-p)) := by
              intro T hT hTle M hM
              have hM0 : 0 ≤ M := (le_max_of_le_left hu0.le).trans hM
              have hS_T : (1 / 2 : ℝ) * ((x 0 : ℝ) ^ a₁ * (x 1 : ℝ) ^ a₂ * T) ≤
                  ((x 0 : ℝ) ^ a₁ * (x 1 : ℝ) ^ a₂ *
                    (1 - (-1 : ℝ) * ((x 0 : ℝ) ^ a₁ + (x 1 : ℝ) ^ a₂ - 1))) /
                    (1 - (-1 : ℝ) * (x 0 : ℝ) ^ a₁ * (x 1 : ℝ) ^ a₂) :=
                le_trans (by nlinarith [mul_pos ha0 hb0]) hS_lb
              have hrp := (Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num)
                (mul_pos (mul_pos ha0 hb0) hT)) hS_T (sub_nonpos.mpr hγ_lt1.le)).trans_eq
                (by rw [Real.mul_rpow (by norm_num) (mul_nonneg (mul_nonneg ha0.le hb0.le) hT.le),
                  show γ - 1 = -p by dsimp [p]; ring])
              have hF_M : (x 0 : ℝ) * x 1 * (1 + (-1 : ℝ) * (1 - x 0) * (1 - x 1)) ≤
                  2 * ((x 0 : ℝ) * x 1 * M) :=
                hF_ub.trans (by nlinarith [mul_pos hu0 hv0])
              calc _ ≤ (2 * ((x 0 : ℝ) * x 1 * M)) * ((1 / 2 : ℝ) ^ (-p) *
                    ((x 0 : ℝ) ^ a₁ * (x 1 : ℝ) ^ a₂ * T) ^ (-p)) :=
                    mul_le_mul hF_M hrp (Real.rpow_nonneg hS0.le _) (by positivity)
                _ = C * ((x 0 : ℝ) * x 1 * M * ((x 0 : ℝ) ^ a₁ * (x 1 : ℝ) ^ a₂ * T) ^ (-p)) := by
                    dsimp [C]; rw [show (-p : ℝ) = γ - 1 by dsimp [p]; ring]; ring
            rcases le_or_gt (x 1 : ℝ) (x 0 : ℝ) with hvu | huv
            · have hf1_eq : f₁ x = (x 0 : ℝ) ^ (2 - 2 * p * a₁) * (x 1 : ℝ) ^ (1 - p * a₂) := by
                dsimp only [f₁]; simp only [hvu, ↓reduceIte]
              have hf2_nn : 0 ≤ f₂ x := by dsimp [f₂]; split_ifs <;> positivity
              have hf3_nn : 0 ≤ (if (x 1 : ℝ) ^ q ≤ x 0 ∧ (x 0 : ℝ) ≤ x 1 then
                  (x 0 : ℝ) ^ (1 - 2 * p * a₁) * (x 1 : ℝ) ^ (2 - p * a₂) else 0) := by
                split_ifs <;> positivity
              have ha_ge : (x 1 : ℝ) ^ a₂ ≤ (x 0 : ℝ) ^ a₁ :=
                (Real.rpow_le_rpow (hx 1).1.le hvu ha₂.le).trans
                  (Real.rpow_le_rpow_of_exponent_ge (hx 0).1 (hx 0).2.le ha₁₂)
              have hbase := h_sum_ge ((x 0 : ℝ) ^ a₁) ha0 (by linarith) (x 0 : ℝ)
                (max_le le_rfl hvu)
              have hpow : (x 0 : ℝ) * x 1 * x 0 * ((x 0 : ℝ) ^ a₁ * (x 1 : ℝ) ^ a₂ *
                  (x 0 : ℝ) ^ a₁) ^ (-p) = f₁ x := by
                rw [hf1_eq, Real.mul_rpow (mul_nonneg ha0.le hb0.le) ha0.le,
                  Real.mul_rpow ha0.le hb0.le, ← Real.rpow_mul hu0.le, ← Real.rpow_mul hv0.le,
                  show (x 0 : ℝ) * x 1 * x 0 = (x 0 : ℝ) ^ (2 : ℝ) * (x 1 : ℝ) ^ (1 : ℝ) by
                    rw [Real.rpow_two, Real.rpow_one]; ring]
                rw [show (x 0 : ℝ) ^ (2 : ℝ) * (x 1 : ℝ) ^ (1 : ℝ) * ((x 0 : ℝ) ^ (a₁ * -p) *
                    (x 1 : ℝ) ^ (a₂ * -p) * (x 0 : ℝ) ^ (a₁ * -p)) = ((x 0 : ℝ) ^ (2 : ℝ) *
                    (x 0 : ℝ) ^ (a₁ * -p) * (x 0 : ℝ) ^ (a₁ * -p)) * ((x 1 : ℝ) ^ (1 : ℝ) *
                    (x 1 : ℝ) ^ (a₂ * -p)) by ring, ← Real.rpow_add hu0, ← Real.rpow_add hu0,
                  ← Real.rpow_add hv0]
                congr 1 <;> (congr 1; ring)
              rw [hpow] at hbase
              exact hbase.trans (mul_le_mul_of_nonneg_left (by
                rw [Pi.add_apply, Pi.add_apply]; linarith) hC.le)
            · have hf1_nn : 0 ≤ f₁ x := by dsimp [f₁]; split_ifs <;> positivity
              rcases le_or_gt (x 0 : ℝ) ((x 1 : ℝ) ^ q) with huxq | hxqu
              · have hf2_eq :
                    f₂ x = (x 0 : ℝ) ^ (1 - p * a₁) * (x 1 : ℝ) ^ (2 - 2 * p * a₂) := by
                  dsimp only [f₂]; simp only [huxq, ↓reduceIte]
                have hf3_nn : 0 ≤ (if (x 1 : ℝ) ^ q ≤ x 0 ∧ (x 0 : ℝ) ≤ x 1 then
                    (x 0 : ℝ) ^ (1 - 2 * p * a₁) * (x 1 : ℝ) ^ (2 - p * a₂) else 0) := by
                  split_ifs <;> positivity
                have hbase := h_sum_ge ((x 1 : ℝ) ^ a₂) hb0 (by linarith) (x 1 : ℝ)
                  (max_le huv.le le_rfl)
                have hpow : (x 0 : ℝ) * x 1 * x 1 * ((x 0 : ℝ) ^ a₁ * (x 1 : ℝ) ^ a₂ *
                    (x 1 : ℝ) ^ a₂) ^ (-p) = f₂ x := by
                  rw [hf2_eq, Real.mul_rpow (mul_nonneg ha0.le hb0.le) hb0.le,
                    Real.mul_rpow ha0.le hb0.le, ← Real.rpow_mul hu0.le, ← Real.rpow_mul hv0.le,
                    show (x 0 : ℝ) * x 1 * x 1 = (x 0 : ℝ) ^ (1 : ℝ) * (x 1 : ℝ) ^ (2 : ℝ) by
                      rw [Real.rpow_one, Real.rpow_two]; ring]
                  rw [show (x 0 : ℝ) ^ (1 : ℝ) * (x 1 : ℝ) ^ (2 : ℝ) * ((x 0 : ℝ) ^ (a₁ * -p) *
                      (x 1 : ℝ) ^ (a₂ * -p) * (x 1 : ℝ) ^ (a₂ * -p)) = ((x 0 : ℝ) ^ (1 : ℝ) *
                      (x 0 : ℝ) ^ (a₁ * -p)) * ((x 1 : ℝ) ^ (2 : ℝ) * (x 1 : ℝ) ^ (a₂ * -p) *
                      (x 1 : ℝ) ^ (a₂ * -p)) by ring, ← Real.rpow_add hu0, ← Real.rpow_add hv0,
                    ← Real.rpow_add hv0]
                  congr 1 <;> (congr 1; ring)
                rw [hpow] at hbase
                exact hbase.trans (mul_le_mul_of_nonneg_left (by
                  rw [Pi.add_apply, Pi.add_apply]; linarith) hC.le)
              · have hf2_nn : 0 ≤ f₂ x := by dsimp [f₂]; split_ifs <;> positivity
                have hf3_eq : (if (x 1 : ℝ) ^ q ≤ x 0 ∧ (x 0 : ℝ) ≤ x 1 then
                    (x 0 : ℝ) ^ (1 - 2 * p * a₁) * (x 1 : ℝ) ^ (2 - p * a₂) else 0) =
                    (x 0 : ℝ) ^ (1 - 2 * p * a₁) * (x 1 : ℝ) ^ (2 - p * a₂) := by
                  simp only [hxqu.le, huv.le, and_self, ↓reduceIte]
                have hbase := h_sum_ge ((x 0 : ℝ) ^ a₁) ha0 (by linarith) (x 1 : ℝ)
                  (max_le huv.le le_rfl)
                have hpow : (x 0 : ℝ) * x 1 * x 1 * ((x 0 : ℝ) ^ a₁ * (x 1 : ℝ) ^ a₂ *
                    (x 0 : ℝ) ^ a₁) ^ (-p) =
                    (x 0 : ℝ) ^ (1 - 2 * p * a₁) * (x 1 : ℝ) ^ (2 - p * a₂) := by
                  rw [Real.mul_rpow (mul_nonneg ha0.le hb0.le) ha0.le,
                    Real.mul_rpow ha0.le hb0.le, ← Real.rpow_mul hu0.le, ← Real.rpow_mul hv0.le,
                    show (x 0 : ℝ) * x 1 * x 1 = (x 0 : ℝ) ^ (1 : ℝ) * (x 1 : ℝ) ^ (2 : ℝ) by
                      rw [Real.rpow_one, Real.rpow_two]; ring]
                  rw [show (x 0 : ℝ) ^ (1 : ℝ) * (x 1 : ℝ) ^ (2 : ℝ) * ((x 0 : ℝ) ^ (a₁ * -p) *
                      (x 1 : ℝ) ^ (a₂ * -p) * (x 0 : ℝ) ^ (a₁ * -p)) = ((x 0 : ℝ) ^ (1 : ℝ) *
                      (x 0 : ℝ) ^ (a₁ * -p) * (x 0 : ℝ) ^ (a₁ * -p)) * ((x 1 : ℝ) ^ (2 : ℝ) *
                      (x 1 : ℝ) ^ (a₂ * -p)) by ring, ← Real.rpow_add hu0, ← Real.rpow_add hu0,
                    ← Real.rpow_add hv0]
                  congr 1 <;> (congr 1; ring)
                rw [hpow, ← hf3_eq] at hbase
                exact hbase.trans (mul_le_mul_of_nonneg_left (by
                  rw [Pi.add_apply, Pi.add_apply]; linarith) hC.le)
        rcases le_total lam₁ lam₂ with h12_le | h21_le
        · obtain ⟨ha, hb⟩ := h12 h12_le
          exact h_ordered hlam₁ hlam₂ h12_le hγ₁ hγ₂ ha hb
        · obtain ⟨ha, hb⟩ := h21 h21_le
          refine (integrable_cube_swap (f := fun u v ↦
            (u * v * (1 + (-1 : ℝ) * (1 - u) * (1 - v))) *
              ((u ^ lam₁ * v ^ lam₂ * (1 - (-1 : ℝ) * (u ^ lam₁ + v ^ lam₂ - 1))) /
                (1 - (-1 : ℝ) * u ^ lam₁ * v ^ lam₂)) ^ (γ - 1))).mp ?_
          have hsw := h_ordered hlam₂ hlam₁ h21_le hγ₂ hγ₁ (by linarith) (by linarith)
          refine hsw.congr (ae_of_all _ fun x ↦ ?_)
          dsimp only; ring_nf
  · exact h_of_one_le hγ1

private lemma disjoint_Ioo_rpow_step {k c : ℝ} (hc : 0 < c) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (Set.Ioo ((2 : ℝ) ^ (-((i : ℝ) + k + 1) / c)) ((2 : ℝ) ^ (-((i : ℝ) + k) / c)))
      (Set.Ioo ((2 : ℝ) ^ (-((j : ℝ) + k + 1) / c)) ((2 : ℝ) ^ (-((j : ℝ) + k) / c))) := by
  have hlt : ∀ a b : ℕ, a < b →
      Disjoint (Set.Ioo ((2 : ℝ) ^ (-((a : ℝ) + k + 1) / c)) ((2 : ℝ) ^ (-((a : ℝ) + k) / c)))
        (Set.Ioo ((2 : ℝ) ^ (-((b : ℝ) + k + 1) / c)) ((2 : ℝ) ^ (-((b : ℝ) + k) / c))) :=
    fun a b hab ↦ by
      rw [Set.Ioo_disjoint_Ioo]
      refine (min_le_right _ _).trans ((Real.rpow_le_rpow_of_exponent_le one_le_two ?_).trans
        (le_max_left _ _))
      have hle : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      exact div_le_div_of_nonneg_right (by linarith) hc.le
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt i j h
  · exact (hlt j i h).symm

private lemma not_integrableOn_of_boxes (g : ℝ → ℝ → ℝ)
    (hg : IntegrableOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1))
    (hg_nn : ∀ p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, 0 ≤ g p.1 p.2)
    (a b c d : ℕ → ℝ) (hab : ∀ n, a n < b n) (hcd : ∀ n, c n < d n)
    (hsub : ∀ n, Set.Ioo (a n) (b n) ×ˢ Set.Ioo (c n) (d n) ⊆
      Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)
    (hdisj : Pairwise (Disjoint on fun n ↦ Set.Ioo (a n) (b n) ×ˢ Set.Ioo (c n) (d n)))
    {δ : ℝ} (hδ : 0 < δ)
    (hlb : ∀ n, ∃ m : ℝ, 0 ≤ m ∧
      (∀ p ∈ Set.Ioo (a n) (b n) ×ˢ Set.Ioo (c n) (d n), m ≤ g p.1 p.2) ∧
      δ ≤ (b n - a n) * (d n - c n) * m) :
    False := by
  let B : ℕ → Set (ℝ × ℝ) := fun n ↦ Set.Ioo (a n) (b n) ×ˢ Set.Ioo (c n) (d n)
  have hB_meas : ∀ n, MeasurableSet (B n) := fun _ ↦ measurableSet_Ioo.prod measurableSet_Ioo
  have hB_fin : ∀ n, volume (B n) < ⊤ := fun n ↦ by
    dsimp [B]; rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hB_ge : ∀ n, δ ≤ ∫ p in B n, g p.1 p.2 := fun n ↦ by
    obtain ⟨m, _, hmg, _⟩ := hlb n
    have hconst : IntegrableOn (fun _ : ℝ × ℝ ↦ m) (B n) :=
      integrableOn_const (hB_fin n).ne
    have hmono := setIntegral_mono_on hconst (hg.mono_set (hsub n)) (hB_meas n)
      (fun p hp ↦ hmg p hp)
    rw [setIntegral_const, smul_eq_mul] at hmono
    have hvol : volume.real (B n) = (b n - a n) * (d n - c n) := by
      dsimp [B]
      rw [Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
        Real.volume_Ioo, ← ENNReal.ofReal_mul (sub_nonneg.mpr (hab n).le),
        ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr (hab n).le) (sub_nonneg.mpr (hcd n).le))]
    rw [hvol] at hmono
    linarith
  obtain ⟨N, hN⟩ :=
    exists_nat_gt ((∫ p in (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1), g p.1 p.2) / δ)
  have hsum : (N : ℝ) * δ ≤ ∫ p in (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1), g p.1 p.2 := by
    calc (N : ℝ) * δ = ∑ _n ∈ Finset.range N, δ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.range N, ∫ p in B n, g p.1 p.2 :=
          Finset.sum_le_sum fun n _ ↦ hB_ge n
      _ = ∫ p in ⋃ n ∈ Finset.range N, B n, g p.1 p.2 :=
          (integral_biUnion_finset (Finset.range N) (fun n _ ↦ hB_meas n)
            (fun i _ j _ hij ↦ hdisj hij) (fun n _ ↦ hg.mono_set (hsub n))).symm
      _ ≤ ∫ p in (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1), g p.1 p.2 :=
          setIntegral_mono_set hg (ae_restrict_of_forall_mem
            (measurableSet_Ioo.prod measurableSet_Ioo) hg_nn)
            (Eventually.of_forall (Set.iUnion₂_subset fun n _ ↦ hsub n))
  have hcontra : (∫ p in (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1), g p.1 p.2) < (N : ℝ) * δ :=
    (div_lt_iff₀ hδ).mp hN
  linarith

private lemma integrable_cube_to_Ioo {f : ℝ → ℝ → ℝ}
    (hf : Integrable (fun p : Fin 2 → unitInterval ↦ f (p 0) (p 1)) volume) :
    IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) := by
  have hmp := (volume_preserving_finTwoArrow unitInterval).symm
  have hcomp : Integrable (fun p : unitInterval × unitInterval ↦ f p.1 p.2) volume := by
    have heq : (fun p : unitInterval × unitInterval ↦ f p.1 p.2) =
        (fun p : Fin 2 → unitInterval ↦ f (p 0) (p 1)) ∘
          ⇑(MeasurableEquiv.finTwoArrow (α := unitInterval)).symm := by
      ext p; simp [MeasurableEquiv.finTwoArrow]
    rw [heq]
    exact (hmp.integrable_comp_emb
      (MeasurableEquiv.finTwoArrow (α := unitInterval)).symm.measurableEmbedding).mpr hf
  have hmp2 := unitInterval.measurePreserving_coe.prod unitInterval.measurePreserving_coe
  have hemb := unitInterval.measurableEmbedding_coe.prodMap unitInterval.measurableEmbedding_coe
  have hIcc : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    exact (hmp2.integrable_comp_emb hemb).mp (by rwa [← Measure.volume_eq_prod])
  exact hIcc.mono_set (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)

private lemma not_integrable_scri_fgm_amh_exp_of_not_cond {γ θ α lam₁ lam₂ : ℝ}
    (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hint : Integrable (fun p : Fin 2 → unitInterval ↦
      ((p 0 : ℝ) * p 1 * (1 + θ * (1 - p 0) * (1 - p 1))) *
        (((p 0 : ℝ) ^ lam₁ * (p 1 : ℝ) ^ lam₂ *
          (1 - α * ((p 0 : ℝ) ^ lam₁ + (p 1 : ℝ) ^ lam₂ - 1))) /
          (1 - α * (p 0 : ℝ) ^ lam₁ * (p 1 : ℝ) ^ lam₂)) ^ (γ - 1)) volume) :
    scriFgmAmhIntegrableCond γ θ α lam₁ lam₂ := by
  by_cases hγ1 : 1 ≤ γ
  · exact Or.inl hγ1
  have hγ_lt1 : γ < 1 := not_le.mp hγ1
  let p : ℝ := 1 - γ
  have hp_pos : 0 < p := sub_pos.mpr hγ_lt1
  let g : ℝ → ℝ → ℝ := fun u v ↦
    (u * v * (1 + θ * (1 - u) * (1 - v))) *
      ((u ^ lam₁ * v ^ lam₂ * (1 - α * (u ^ lam₁ + v ^ lam₂ - 1))) /
        (1 - α * u ^ lam₁ * v ^ lam₂)) ^ (γ - 1)
  have hg_int : IntegrableOn (fun q : ℝ × ℝ ↦ g q.1 q.2) (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) :=
    integrable_cube_to_Ioo hint
  have hg_nn : ∀ q ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, 0 ≤ g q.1 q.2 := fun q hq ↦ by
    obtain ⟨hF0, _, _, _, hS0, _, _, _, _⟩ :=
      surv_fgm_amh_sharp_bounds hθ hα hlam₁ hlam₂ hq.1 hq.2
    exact mul_nonneg ((mul_nonneg (mul_nonneg hq.1.1.le hq.2.1.le)
      (le_max_of_le_left hq.1.1.le)).trans hF0) (Real.rpow_nonneg hS0.le _)
  have h_one_dim : ∀ {a₁ a₂ θ' α' : ℝ},
      θ' ∈ Set.Icc (-1 : ℝ) 1 → α' ∈ Set.Icc (-1 : ℝ) 1 → 0 < a₁ → 0 < a₂ →
      IntegrableOn (fun q : ℝ × ℝ ↦
        (q.1 * q.2 * (1 + θ' * (1 - q.1) * (1 - q.2))) *
          ((q.1 ^ a₁ * q.2 ^ a₂ * (1 - α' * (q.1 ^ a₁ + q.2 ^ a₂ - 1))) /
            (1 - α' * q.1 ^ a₁ * q.2 ^ a₂)) ^ (γ - 1)) (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) →
      -2 < (γ - 1) * a₁ := by
    intro a₁ a₂ θ' α' hθ' hα' ha₁ ha₂ hg'
    by_contra hle
    have hp_ge : 2 ≤ p * a₁ := by dsimp [p]; linarith
    let K : ℝ := 2 / (1 - (3 / 4 : ℝ) ^ a₂)
    have hK_pos : 0 < K := div_pos zero_lt_two
      (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) ha₂))
    let c₀ : ℝ := (1 / 4 : ℝ) * K ^ (γ - 1)
    have hc₀ : 0 < c₀ := mul_pos (by norm_num) (Real.rpow_pos_of_pos hK_pos _)
    refine not_integrableOn_of_boxes (fun u v ↦
        (u * v * (1 + θ' * (1 - u) * (1 - v))) *
          ((u ^ a₁ * v ^ a₂ * (1 - α' * (u ^ a₁ + v ^ a₂ - 1))) /
            (1 - α' * u ^ a₁ * v ^ a₂)) ^ (γ - 1))
      hg' (fun q hq ↦ by
        obtain ⟨hF0, _, _, _, hS0, _, _, _, _⟩ :=
          surv_fgm_amh_sharp_bounds hθ' hα' ha₁ ha₂ hq.1 hq.2
        exact mul_nonneg ((mul_nonneg (mul_nonneg hq.1.1.le hq.2.1.le)
          (le_max_of_le_left hq.1.1.le)).trans hF0) (Real.rpow_nonneg hS0.le _))
      (fun n ↦ (2 : ℝ) ^ (-((n : ℝ) + 1))) (fun n ↦ (2 : ℝ) ^ (-(n : ℝ)))
      (fun _ ↦ 1 / 2) (fun _ ↦ 3 / 4)
      (fun n ↦ Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith))
      (fun _ ↦ by norm_num)
      (fun n ↦ Set.prod_mono
        (Set.Ioo_subset_Ioo (Real.rpow_pos_of_pos zero_lt_two _).le
          (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)))
        (Set.Ioo_subset_Ioo (by norm_num) (by norm_num)))
      (fun _ _ hij ↦ Set.disjoint_prod.mpr (Or.inl
        (by simpa only [add_zero, div_one] using disjoint_Ioo_rpow_step zero_lt_one hij (k := 0))))
      (by positivity : 0 < (1 / 8 : ℝ) * c₀)
      (fun n ↦ by
        refine ⟨c₀ * (2 : ℝ) ^ (n : ℝ), by positivity, fun q hq ↦ ?_, ?_⟩
        · have hq_pos : 0 < q.1 := (Real.rpow_pos_of_pos zero_lt_two _).trans hq.1.1
          have hq2_pos : 0 < q.2 := (by norm_num : (0 : ℝ) < 1 / 2).trans hq.2.1
          obtain ⟨hF_low, _, _, _, hS_pos, _, _, _, hS_v34⟩ :=
            surv_fgm_amh_sharp_bounds hθ' hα' ha₁ ha₂
              ⟨hq_pos,
                hq.1.2.trans_le (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith))⟩
              ⟨hq2_pos, hq.2.2.trans (by norm_num)⟩
          have hF_ge : (1 / 4 : ℝ) * q.1 ≤ q.1 * q.2 * (1 + θ' * (1 - q.1) * (1 - q.2)) := by
            have h12 : (1 / 2 : ℝ) ≤ q.2 := hq.2.1.le
            have hmax : (1 / 2 : ℝ) ≤ max q.1 q.2 := le_max_of_le_right h12
            calc (1 / 4 : ℝ) * q.1 = q.1 * (1 / 2) * (1 / 2) := by ring
              _ ≤ q.1 * q.2 * max q.1 q.2 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left h12 hq_pos.le) hmax
                    (by norm_num) (by positivity)
              _ ≤ _ := hF_low
          have hS_le := hS_v34 hq.2.2.le
          have hrp_ge : K ^ (γ - 1) * q.1 ^ ((γ - 1) * a₁) ≤ _ :=
            (Real.rpow_le_rpow_of_nonpos hS_pos hS_le (sub_nonpos.mpr hγ_lt1.le)).trans_eq' (by
              rw [Real.mul_rpow hK_pos.le (Real.rpow_nonneg hq_pos.le _),
                ← Real.rpow_mul hq_pos.le, mul_comm a₁])
          have hpow_ge : (2 : ℝ) ^ (n : ℝ) ≤ q.1 ^ (1 + (γ - 1) * a₁) := by
            have hexp : 1 + (γ - 1) * a₁ ≤ -1 := by linarith
            calc (2 : ℝ) ^ (n : ℝ) = ((2 : ℝ) ^ (-(n : ℝ))) ^ (-1 : ℝ) := by
                  rw [← Real.rpow_mul zero_le_two]; congr 1; ring
              _ ≤ q.1 ^ (-1 : ℝ) := Real.rpow_le_rpow_of_nonpos hq_pos hq.1.2.le (by norm_num)
              _ ≤ q.1 ^ (1 + (γ - 1) * a₁) := Real.rpow_le_rpow_of_exponent_ge hq_pos
                  (hq.1.2.le.trans (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)))
                  hexp
          calc c₀ * (2 : ℝ) ^ (n : ℝ) ≤ c₀ * q.1 ^ (1 + (γ - 1) * a₁) :=
                mul_le_mul_of_nonneg_left hpow_ge hc₀.le
            _ = (1 / 4 : ℝ) * q.1 * (K ^ (γ - 1) * q.1 ^ ((γ - 1) * a₁)) := by
                dsimp [c₀]; rw [Real.rpow_add hq_pos, Real.rpow_one]; ring
            _ ≤ _ := mul_le_mul hF_ge hrp_ge (by positivity)
                ((mul_nonneg (by norm_num) hq_pos.le).trans hF_ge)
        · have hlen : (2 : ℝ) ^ (-(n : ℝ)) - (2 : ℝ) ^ (-((n : ℝ) + 1)) =
              (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) := by
            rw [show -((n : ℝ) + 1) = -(n : ℝ) + (-1 : ℝ) by ring, Real.rpow_add zero_lt_two,
              show (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 by norm_num]; ring
          rw [hlen, show (3 / 4 : ℝ) - 1 / 2 = 1 / 4 by norm_num]
          have h2n : (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ (n : ℝ) = 1 := by
            rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]
          exact le_of_eq (by
            rw [show (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) * (1 / 4 : ℝ) * (c₀ * (2 : ℝ) ^ (n : ℝ)) =
              (1 / 8 : ℝ) * c₀ * ((2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ (n : ℝ)) by ring, h2n, mul_one]))
  have hγ₁ : -2 < (γ - 1) * lam₁ := h_one_dim hθ hα hlam₁ hlam₂ hg_int
  have hγ₂ : -2 < (γ - 1) * lam₂ := by
    refine h_one_dim hθ hα hlam₂ hlam₁ ?_
    have hsw := integrable_cube_to_Ioo (f := fun u v ↦
      (v * u * (1 + θ * (1 - v) * (1 - u))) *
        ((v ^ lam₁ * u ^ lam₂ * (1 - α * (v ^ lam₁ + u ^ lam₂ - 1))) /
          (1 - α * v ^ lam₁ * u ^ lam₂)) ^ (γ - 1))
      ((integrable_cube_swap (f := fun u v ↦
        (u * v * (1 + θ * (1 - u) * (1 - v))) *
          ((u ^ lam₁ * v ^ lam₂ * (1 - α * (u ^ lam₁ + v ^ lam₂ - 1))) /
            (1 - α * u ^ lam₁ * v ^ lam₂)) ^ (γ - 1))).mpr hint)
    refine hsw.congr_fun (fun q _ ↦ ?_) (measurableSet_Ioo.prod measurableSet_Ioo)
    dsimp only; ring_nf
  refine Or.inr ⟨hγ₁, hγ₂, fun hαm1 ↦ ⟨fun hθgt ↦ ?_, fun hθm1 ↦ ?_⟩⟩
  · subst hαm1; by_contra h3p_le
    have h3p : 2 / lam₁ + 2 / lam₂ ≤ 3 * p := not_lt.mp h3p_le
    let cF : ℝ := min 1 (1 + θ)
    have hcF : 0 < cF := lt_min zero_lt_one (by linarith)
    let K : ℝ := cF * (2 : ℝ) ^ (-1 / lam₁ - 1 / lam₂) * (2 : ℝ) ^ (γ - 1)
    have hK : 0 < K := by positivity
    let L₁ : ℝ := 1 - (2 : ℝ) ^ (-1 / lam₁)
    let L₂ : ℝ := 1 - (2 : ℝ) ^ (-1 / lam₂)
    have hL₁ : 0 < L₁ := sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (div_neg_of_neg_of_pos (by norm_num) hlam₁))
    have hL₂ : 0 < L₂ := sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (div_neg_of_neg_of_pos (by norm_num) hlam₂))
    refine not_integrableOn_of_boxes g hg_int hg_nn
      (fun n ↦ (2 : ℝ) ^ (-((n : ℝ) + 1) / lam₁)) (fun n ↦ (2 : ℝ) ^ (-(n : ℝ) / lam₁))
      (fun n ↦ (2 : ℝ) ^ (-((n : ℝ) + 1) / lam₂)) (fun n ↦ (2 : ℝ) ^ (-(n : ℝ) / lam₂))
      (fun _ ↦ Real.rpow_lt_rpow_of_exponent_lt one_lt_two
        (div_lt_div_of_pos_right (by linarith) hlam₁))
      (fun _ ↦ Real.rpow_lt_rpow_of_exponent_lt one_lt_two
        (div_lt_div_of_pos_right (by linarith) hlam₂))
      (fun n ↦ Set.prod_mono
        (Set.Ioo_subset_Ioo (Real.rpow_pos_of_pos zero_lt_two _).le
          (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hlam₁.le)))
        (Set.Ioo_subset_Ioo (Real.rpow_pos_of_pos zero_lt_two _).le
          (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hlam₂.le))))
      (fun _ _ hij ↦ Set.disjoint_prod.mpr (Or.inl
        (by simpa only [add_zero] using disjoint_Ioo_rpow_step hlam₁ hij (k := 0))))
      (by positivity : 0 < L₁ * L₂ * K)
      (fun n ↦ by
        refine ⟨K * (2 : ℝ) ^ ((n : ℝ) * (3 * p - 1 / lam₁ - 1 / lam₂)), by positivity,
          fun q hq ↦ ?_, ?_⟩
        · have hu_mem : q.1 ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨(Real.rpow_pos_of_pos zero_lt_two _).trans hq.1.1,
              hq.1.2.trans_le (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
                (div_nonpos_of_nonpos_of_nonneg (by linarith) hlam₁.le))⟩
          have hv_mem : q.2 ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨(Real.rpow_pos_of_pos zero_lt_two _).trans hq.2.1,
              hq.2.2.trans_le (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
                (div_nonpos_of_nonpos_of_nonneg (by linarith) hlam₂.le))⟩
          obtain ⟨_, _, _, hF_θgt, hS0, _, _, hS_αm1, _⟩ :=
            surv_fgm_amh_sharp_bounds hθ hα hlam₁ hlam₂ hu_mem hv_mem
          obtain ⟨_, hS_ub⟩ := hS_αm1 rfl
          have hF_ge : cF * ((2 : ℝ) ^ (-((n : ℝ) + 1) / lam₁) *
              (2 : ℝ) ^ (-((n : ℝ) + 1) / lam₂)) ≤
              q.1 * q.2 * (1 + θ * (1 - q.1) * (1 - q.2)) :=
            (mul_le_mul_of_nonneg_left (mul_le_mul hq.1.1.le hq.2.1.le
              (Real.rpow_pos_of_pos zero_lt_two _).le hu_mem.1.le) hcF.le).trans (hF_θgt hθgt)
          have ha_ub : q.1 ^ lam₁ ≤ (2 : ℝ) ^ (-(n : ℝ)) := by
            calc q.1 ^ lam₁ ≤ ((2 : ℝ) ^ (-(n : ℝ) / lam₁)) ^ lam₁ :=
                  Real.rpow_le_rpow hu_mem.1.le hq.1.2.le hlam₁.le
              _ = (2 : ℝ) ^ (-(n : ℝ)) := by
                  rw [← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ hlam₁.ne']
          have hb_ub : q.2 ^ lam₂ ≤ (2 : ℝ) ^ (-(n : ℝ)) := by
            calc q.2 ^ lam₂ ≤ ((2 : ℝ) ^ (-(n : ℝ) / lam₂)) ^ lam₂ :=
                  Real.rpow_le_rpow hv_mem.1.le hq.2.2.le hlam₂.le
              _ = (2 : ℝ) ^ (-(n : ℝ)) := by
                  rw [← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ hlam₂.ne']
          have hS_ub2 : (q.1 ^ lam₁ * q.2 ^ lam₂ *
              (1 - (-1 : ℝ) * (q.1 ^ lam₁ + q.2 ^ lam₂ - 1))) /
              (1 - (-1 : ℝ) * q.1 ^ lam₁ * q.2 ^ lam₂) ≤ 2 * (2 : ℝ) ^ (-3 * (n : ℝ)) := by
            refine hS_ub.trans ?_
            calc q.1 ^ lam₁ * q.2 ^ lam₂ * (q.1 ^ lam₁ + q.2 ^ lam₂)
                ≤ (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ)) * (2 * (2 : ℝ) ^ (-(n : ℝ))) :=
                  mul_le_mul (mul_le_mul ha_ub hb_ub (Real.rpow_nonneg hv_mem.1.le _)
                    (Real.rpow_nonneg zero_le_two _)) (by linarith)
                    (add_nonneg (Real.rpow_nonneg hu_mem.1.le _) (Real.rpow_nonneg hv_mem.1.le _))
                    (by positivity)
              _ = 2 * (2 : ℝ) ^ (-3 * (n : ℝ)) := by
                  rw [show (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ)) *
                      (2 * (2 : ℝ) ^ (-(n : ℝ))) = 2 * ((2 : ℝ) ^ (-(n : ℝ)) *
                      (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ))) by ring,
                    ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
                  congr 2; ring
          have hrp_ge : (2 : ℝ) ^ (γ - 1) * (2 : ℝ) ^ (3 * p * (n : ℝ)) ≤
              ((q.1 ^ lam₁ * q.2 ^ lam₂ *
                (1 - (-1 : ℝ) * (q.1 ^ lam₁ + q.2 ^ lam₂ - 1))) /
                (1 - (-1 : ℝ) * q.1 ^ lam₁ * q.2 ^ lam₂)) ^ (γ - 1) := by
            refine (Real.rpow_le_rpow_of_nonpos hS0 hS_ub2 (sub_nonpos.mpr hγ_lt1.le)).trans_eq' ?_
            rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg zero_le_two _),
              ← Real.rpow_mul zero_le_two]
            congr 2; dsimp [p]; ring
          calc K * (2 : ℝ) ^ ((n : ℝ) * (3 * p - 1 / lam₁ - 1 / lam₂))
              = (cF * ((2 : ℝ) ^ (-((n : ℝ) + 1) / lam₁) * (2 : ℝ) ^ (-((n : ℝ) + 1) / lam₂))) *
                  ((2 : ℝ) ^ (γ - 1) * (2 : ℝ) ^ (3 * p * (n : ℝ))) := by
                have h2eq : (2 : ℝ) ^ (-1 / lam₁ - 1 / lam₂) * (2 : ℝ) ^ (γ - 1) *
                    (2 : ℝ) ^ ((n : ℝ) * (3 * p - 1 / lam₁ - 1 / lam₂)) =
                    (2 : ℝ) ^ (-((n : ℝ) + 1) / lam₁) * (2 : ℝ) ^ (-((n : ℝ) + 1) / lam₂) *
                      ((2 : ℝ) ^ (γ - 1) * (2 : ℝ) ^ (3 * p * (n : ℝ))) := by
                  simp only [← Real.rpow_add zero_lt_two]; congr 1; ring
                dsimp [K]; rw [mul_assoc cF, mul_assoc cF, h2eq]; ring
            _ ≤ g q.1 q.2 :=
                mul_le_mul hF_ge hrp_ge (by positivity) (le_trans (by positivity) hF_ge)
        · have hlen1 : (2 : ℝ) ^ (-(n : ℝ) / lam₁) - (2 : ℝ) ^ (-((n : ℝ) + 1) / lam₁) =
              L₁ * (2 : ℝ) ^ (-(n : ℝ) / lam₁) := by
            dsimp [L₁]
            rw [show -((n : ℝ) + 1) / lam₁ = -(n : ℝ) / lam₁ + (-1 / lam₁) by ring,
              Real.rpow_add zero_lt_two]; ring
          have hlen2 : (2 : ℝ) ^ (-(n : ℝ) / lam₂) - (2 : ℝ) ^ (-((n : ℝ) + 1) / lam₂) =
              L₂ * (2 : ℝ) ^ (-(n : ℝ) / lam₂) := by
            dsimp [L₂]
            rw [show -((n : ℝ) + 1) / lam₂ = -(n : ℝ) / lam₂ + (-1 / lam₂) by ring,
              Real.rpow_add zero_lt_two]; ring
          rw [hlen1, hlen2]
          have hexp_nn : 1 ≤ (2 : ℝ) ^ ((n : ℝ) * (3 * p - 2 / lam₁ - 2 / lam₂)) :=
            Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg n) (by linarith))
          calc L₁ * L₂ * K = L₁ * L₂ * K * 1 := by ring
            _ ≤ L₁ * L₂ * K * (2 : ℝ) ^ ((n : ℝ) * (3 * p - 2 / lam₁ - 2 / lam₂)) :=
                mul_le_mul_of_nonneg_left hexp_nn (by positivity)
            _ = L₁ * (2 : ℝ) ^ (-(n : ℝ) / lam₁) * (L₂ * (2 : ℝ) ^ (-(n : ℝ) / lam₂)) *
                  (K * (2 : ℝ) ^ ((n : ℝ) * (3 * p - 1 / lam₁ - 1 / lam₂))) := by
                have hcomb : (2 : ℝ) ^ (-(n : ℝ) / lam₁) * (2 : ℝ) ^ (-(n : ℝ) / lam₂) *
                    (2 : ℝ) ^ ((n : ℝ) * (3 * p - 1 / lam₁ - 1 / lam₂)) =
                    (2 : ℝ) ^ ((n : ℝ) * (3 * p - 2 / lam₁ - 2 / lam₂)) := by
                  rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]; congr 1; ring
                rw [← hcomb]; ring)
  · subst hαm1; subst hθm1
    have h_ord_not : ∀ {a₁ a₂ : ℝ}, 0 < a₁ → 0 < a₂ → a₁ ≤ a₂ →
        IntegrableOn (fun q : ℝ × ℝ ↦
          (q.1 * q.2 * (1 + (-1 : ℝ) * (1 - q.1) * (1 - q.2))) *
            ((q.1 ^ a₁ * q.2 ^ a₂ * (1 - (-1 : ℝ) * (q.1 ^ a₁ + q.2 ^ a₂ - 1))) /
              (1 - (-1 : ℝ) * q.1 ^ a₁ * q.2 ^ a₂)) ^ (γ - 1)) (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) →
        2 * p * a₁ + p * a₂ < 5 ∧ 3 * p < 2 / a₁ + 3 / a₂ := by
      intro a₁ a₂ ha₁ ha₂ ha₁₂ hg'
      let g' : ℝ → ℝ → ℝ := fun u v ↦
        (u * v * (1 + (-1 : ℝ) * (1 - u) * (1 - v))) *
          ((u ^ a₁ * v ^ a₂ * (1 - (-1 : ℝ) * (u ^ a₁ + v ^ a₂ - 1))) /
            (1 - (-1 : ℝ) * u ^ a₁ * v ^ a₂)) ^ (γ - 1)
      have hgnn' : ∀ q ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, 0 ≤ g' q.1 q.2 := fun q hq ↦ by
        obtain ⟨hF0, _, _, _, hS0, _, _, _, _⟩ :=
          surv_fgm_amh_sharp_bounds (θ := -1) (α := -1) (by norm_num) (by norm_num)
            ha₁ ha₂ hq.1 hq.2
        exact mul_nonneg ((mul_nonneg (mul_nonneg hq.1.1.le hq.2.1.le)
          (le_max_of_le_left hq.1.1.le)).trans hF0) (Real.rpow_nonneg hS0.le _)
      constructor
      · by_contra h5_le
        have h5 : 5 ≤ 2 * p * a₁ + p * a₂ := not_lt.mp h5_le
        let K : ℝ := (1 / 2 : ℝ) ^ (4 : ℝ) * (2 : ℝ) ^ (γ - 1)
        have hK : 0 < K := by positivity
        refine not_integrableOn_of_boxes g' hg' hgnn'
          (fun n ↦ (2 : ℝ) ^ (-((n : ℝ) + 1))) (fun n ↦ (2 : ℝ) ^ (-(n : ℝ)))
          (fun n ↦ (2 : ℝ) ^ (-((n : ℝ) + 2))) (fun n ↦ (2 : ℝ) ^ (-((n : ℝ) + 1)))
          (fun _ ↦ Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith))
          (fun _ ↦ Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith))
          (fun _ ↦ Set.prod_mono
            (Set.Ioo_subset_Ioo (Real.rpow_pos_of_pos zero_lt_two _).le
              (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)))
            (Set.Ioo_subset_Ioo (Real.rpow_pos_of_pos zero_lt_two _).le
              (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith))))
          (fun _ _ hij ↦ Set.disjoint_prod.mpr (Or.inl (by
            simpa only [add_zero, div_one] using disjoint_Ioo_rpow_step zero_lt_one hij (k := 0))))
          (by positivity : 0 < (1 / 8 : ℝ) * K)
          (fun n ↦ by
            refine ⟨K * (2 : ℝ) ^ ((n : ℝ) * (p * (2 * a₁ + a₂) - 3)), by positivity,
              fun q hq ↦ ?_, ?_⟩
            · have hu_mem : q.1 ∈ Set.Ioo (0 : ℝ) 1 :=
                ⟨(Real.rpow_pos_of_pos zero_lt_two _).trans hq.1.1,
                  hq.1.2.trans_le (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith))⟩
              have hv_mem : q.2 ∈ Set.Ioo (0 : ℝ) 1 :=
                ⟨(Real.rpow_pos_of_pos zero_lt_two _).trans hq.2.1,
                  hq.2.2.trans_le (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith))⟩
              obtain ⟨hF_low, _, _, _, hS0, _, _, hS_αm1, _⟩ :=
                surv_fgm_amh_sharp_bounds (θ := -1) (α := -1) (by norm_num) (by norm_num)
                  ha₁ ha₂ hu_mem hv_mem
              obtain ⟨_, hS_ub⟩ := hS_αm1 rfl
              have hF_ge : (1 / 2 : ℝ) ^ (4 : ℝ) * (2 : ℝ) ^ (-3 * (n : ℝ)) ≤
                  q.1 * q.2 * (1 + (-1 : ℝ) * (1 - q.1) * (1 - q.2)) := by
                have h1 : (2 : ℝ) ^ (-((n : ℝ) + 1)) ≤ q.1 := hq.1.1.le
                have h2 : (2 : ℝ) ^ (-((n : ℝ) + 2)) ≤ q.2 := hq.2.1.le
                have hmax : (2 : ℝ) ^ (-((n : ℝ) + 1)) ≤ max q.1 q.2 := le_max_of_le_left h1
                calc (1 / 2 : ℝ) ^ (4 : ℝ) * (2 : ℝ) ^ (-3 * (n : ℝ))
                    = (2 : ℝ) ^ (-((n : ℝ) + 1)) * (2 : ℝ) ^ (-((n : ℝ) + 2)) *
                        (2 : ℝ) ^ (-((n : ℝ) + 1)) := by
                      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
                        ← Real.rpow_mul zero_le_two]
                      simp only [← Real.rpow_add zero_lt_two]; congr 1; ring
                  _ ≤ q.1 * q.2 * max q.1 q.2 := mul_le_mul (mul_le_mul h1 h2
                      (Real.rpow_pos_of_pos zero_lt_two _).le hu_mem.1.le) hmax
                      (Real.rpow_pos_of_pos zero_lt_two _).le (mul_pos hu_mem.1 hv_mem.1).le
                  _ ≤ q.1 * q.2 * (1 + (-1 : ℝ) * (1 - q.1) * (1 - q.2)) := hF_low
              have ha_ub : q.1 ^ a₁ ≤ (2 : ℝ) ^ (-(n : ℝ) * a₁) := by
                calc q.1 ^ a₁ ≤ ((2 : ℝ) ^ (-(n : ℝ))) ^ a₁ :=
                      Real.rpow_le_rpow hu_mem.1.le hq.1.2.le ha₁.le
                  _ = (2 : ℝ) ^ (-(n : ℝ) * a₁) := by rw [← Real.rpow_mul zero_le_two]
              have hb_ub : q.2 ^ a₂ ≤ (2 : ℝ) ^ (-(n : ℝ) * a₂) := by
                calc q.2 ^ a₂ ≤ ((2 : ℝ) ^ (-((n : ℝ) + 1))) ^ a₂ :=
                      Real.rpow_le_rpow hv_mem.1.le hq.2.2.le ha₂.le
                  _ ≤ ((2 : ℝ) ^ (-(n : ℝ))) ^ a₂ :=
                      Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _)
                        (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) ha₂.le
                  _ = (2 : ℝ) ^ (-(n : ℝ) * a₂) := by rw [← Real.rpow_mul zero_le_two]
              have hba_ub : q.2 ^ a₂ ≤ q.1 ^ a₁ := by
                have hvu : q.2 ≤ q.1 := hq.2.2.le.trans hq.1.1.le
                exact (Real.rpow_le_rpow hv_mem.1.le hvu ha₂.le).trans
                  (Real.rpow_le_rpow_of_exponent_ge hu_mem.1 hu_mem.2.le ha₁₂)
              have hS_ub2 : (q.1 ^ a₁ * q.2 ^ a₂ * (1 - (-1 : ℝ) * (q.1 ^ a₁ + q.2 ^ a₂ - 1))) /
                  (1 - (-1 : ℝ) * q.1 ^ a₁ * q.2 ^ a₂) ≤
                  2 * (2 : ℝ) ^ (-(n : ℝ) * (2 * a₁ + a₂)) := by
                refine hS_ub.trans ?_
                calc q.1 ^ a₁ * q.2 ^ a₂ * (q.1 ^ a₁ + q.2 ^ a₂)
                    ≤ q.1 ^ a₁ * q.2 ^ a₂ * (2 * q.1 ^ a₁) :=
                      mul_le_mul_of_nonneg_left (by linarith)
                        (mul_nonneg (Real.rpow_nonneg hu_mem.1.le _)
                          (Real.rpow_nonneg hv_mem.1.le _))
                  _ ≤ (2 : ℝ) ^ (-(n : ℝ) * a₁) * (2 : ℝ) ^ (-(n : ℝ) * a₂) *
                        (2 * (2 : ℝ) ^ (-(n : ℝ) * a₁)) :=
                      mul_le_mul (mul_le_mul ha_ub hb_ub (Real.rpow_nonneg hv_mem.1.le _)
                        (Real.rpow_nonneg zero_le_two _)) (by linarith)
                        (mul_nonneg zero_le_two (Real.rpow_nonneg hu_mem.1.le _)) (by positivity)
                  _ = 2 * (2 : ℝ) ^ (-(n : ℝ) * (2 * a₁ + a₂)) := by
                      rw [show (2 : ℝ) ^ (-(n : ℝ) * a₁) * (2 : ℝ) ^ (-(n : ℝ) * a₂) *
                          (2 * (2 : ℝ) ^ (-(n : ℝ) * a₁)) = 2 * ((2 : ℝ) ^ (-(n : ℝ) * a₁) *
                          (2 : ℝ) ^ (-(n : ℝ) * a₂) * (2 : ℝ) ^ (-(n : ℝ) * a₁)) by ring,
                        ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
                      congr 2; ring
              have hrp_ge : (2 : ℝ) ^ (γ - 1) * (2 : ℝ) ^ ((n : ℝ) * (p * (2 * a₁ + a₂))) ≤
                  ((q.1 ^ a₁ * q.2 ^ a₂ * (1 - (-1 : ℝ) * (q.1 ^ a₁ + q.2 ^ a₂ - 1))) /
                    (1 - (-1 : ℝ) * q.1 ^ a₁ * q.2 ^ a₂)) ^ (γ - 1) := by
                refine (Real.rpow_le_rpow_of_nonpos hS0 hS_ub2 (sub_nonpos.mpr hγ_lt1.le)).trans_eq'
                  (by
                    rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg zero_le_two _),
                      ← Real.rpow_mul zero_le_two]
                    congr 2; dsimp [p]; ring)
              calc K * (2 : ℝ) ^ ((n : ℝ) * (p * (2 * a₁ + a₂) - 3))
                  = ((1 / 2 : ℝ) ^ (4 : ℝ) * (2 : ℝ) ^ (-3 * (n : ℝ))) *
                      ((2 : ℝ) ^ (γ - 1) * (2 : ℝ) ^ ((n : ℝ) * (p * (2 * a₁ + a₂)))) := by
                    have h2eq : (2 : ℝ) ^ (γ - 1) *
                        (2 : ℝ) ^ ((n : ℝ) * (p * (2 * a₁ + a₂) - 3)) =
                        (2 : ℝ) ^ (-3 * (n : ℝ)) *
                          ((2 : ℝ) ^ (γ - 1) * (2 : ℝ) ^ ((n : ℝ) * (p * (2 * a₁ + a₂)))) := by
                      simp only [← Real.rpow_add zero_lt_two]; congr 1; ring
                    dsimp [K]; rw [mul_assoc ((1 / 2 : ℝ) ^ (4 : ℝ)), h2eq]; ring
                _ ≤ g' q.1 q.2 :=
                    mul_le_mul hF_ge hrp_ge (by positivity) (le_trans (by positivity) hF_ge)
            · have hlen1 : (2 : ℝ) ^ (-(n : ℝ)) - (2 : ℝ) ^ (-((n : ℝ) + 1)) =
                  (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) := by
                rw [show -((n : ℝ) + 1) = -(n : ℝ) + (-1 : ℝ) by ring, Real.rpow_add zero_lt_two,
                  show (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 by norm_num]; ring
              have hlen2 : (2 : ℝ) ^ (-((n : ℝ) + 1)) - (2 : ℝ) ^ (-((n : ℝ) + 2)) =
                  (1 / 4 : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) := by
                rw [show -((n : ℝ) + 1) = -(n : ℝ) + (-1 : ℝ) by ring,
                  show -((n : ℝ) + 2) = -(n : ℝ) + (-2 : ℝ) by ring,
                  Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two]
                norm_num; ring
              rw [hlen1, hlen2]
              have hexp_nn : 1 ≤ (2 : ℝ) ^ ((n : ℝ) * (p * (2 * a₁ + a₂) - 5)) :=
                Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg n) (by linarith))
              calc (1 / 8 : ℝ) * K = (1 / 8 : ℝ) * K * 1 := by ring
                _ ≤ (1 / 8 : ℝ) * K * (2 : ℝ) ^ ((n : ℝ) * (p * (2 * a₁ + a₂) - 5)) :=
                    mul_le_mul_of_nonneg_left hexp_nn (by positivity)
                _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) * ((1 / 4 : ℝ) * (2 : ℝ) ^ (-(n : ℝ))) *
                      (K * (2 : ℝ) ^ ((n : ℝ) * (p * (2 * a₁ + a₂) - 3))) := by
                    have hcomb : (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ)) *
                        (2 : ℝ) ^ ((n : ℝ) * (p * (2 * a₁ + a₂) - 3)) =
                        (2 : ℝ) ^ ((n : ℝ) * (p * (2 * a₁ + a₂) - 5)) := by
                      rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]; congr 1; ring
                    rw [← hcomb]; ring)
      · by_contra h3p_le
        have h3p : 2 / a₁ + 3 / a₂ ≤ 3 * p := not_lt.mp h3p_le
        let L₁ : ℝ := 1 - (2 : ℝ) ^ (-1 / a₁)
        let L₂ : ℝ := 1 - (2 : ℝ) ^ (-1 / a₂)
        have hL₁ : 0 < L₁ := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
          (div_neg_of_neg_of_pos (by norm_num) ha₁))
        have hL₂ : 0 < L₂ := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
          (div_neg_of_neg_of_pos (by norm_num) ha₂))
        let K : ℝ := (2 : ℝ) ^ (-2 / a₁ - 2 / a₂) * (2 : ℝ) ^ (γ - 1)
        have hK : 0 < K := by positivity
        refine not_integrableOn_of_boxes g' hg' hgnn'
          (fun n ↦ (2 : ℝ) ^ (-((n : ℝ) + 2) / a₁)) (fun n ↦ (2 : ℝ) ^ (-((n : ℝ) + 1) / a₁))
          (fun n ↦ (2 : ℝ) ^ (-((n : ℝ) + 1) / a₂)) (fun n ↦ (2 : ℝ) ^ (-(n : ℝ) / a₂))
          (fun _ ↦ Real.rpow_lt_rpow_of_exponent_lt one_lt_two
            (div_lt_div_of_pos_right (by linarith) ha₁))
          (fun _ ↦ Real.rpow_lt_rpow_of_exponent_lt one_lt_two
            (div_lt_div_of_pos_right (by linarith) ha₂))
          (fun _ ↦ Set.prod_mono
            (Set.Ioo_subset_Ioo (Real.rpow_pos_of_pos zero_lt_two _).le
              (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
                (div_nonpos_of_nonpos_of_nonneg (by linarith) ha₁.le)))
            (Set.Ioo_subset_Ioo (Real.rpow_pos_of_pos zero_lt_two _).le
              (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
                (div_nonpos_of_nonpos_of_nonneg (by linarith) ha₂.le))))
          (fun _ _ hij ↦ Set.disjoint_prod.mpr (Or.inl (by
            simpa only [show ∀ x : ℝ, x + 1 + 1 = x + 2 by intro x; ring] using
              disjoint_Ioo_rpow_step ha₁ hij (k := 1))))
          (by positivity : 0 < (2 : ℝ) ^ (-1 / a₁) * L₁ * L₂ * K)
          (fun n ↦ by
            refine ⟨K * (2 : ℝ) ^ ((n : ℝ) * (3 * p - 1 / a₁ - 2 / a₂)), by positivity,
              fun q hq ↦ ?_, ?_⟩
            · have hu_mem : q.1 ∈ Set.Ioo (0 : ℝ) 1 :=
                ⟨(Real.rpow_pos_of_pos zero_lt_two _).trans hq.1.1,
                  hq.1.2.trans_le (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
                    (div_nonpos_of_nonpos_of_nonneg (by linarith) ha₁.le))⟩
              have hv_mem : q.2 ∈ Set.Ioo (0 : ℝ) 1 :=
                ⟨(Real.rpow_pos_of_pos zero_lt_two _).trans hq.2.1,
                  hq.2.2.trans_le (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
                    (div_nonpos_of_nonpos_of_nonneg (by linarith) ha₂.le))⟩
              obtain ⟨hF_low, _, _, _, hS0, _, _, hS_αm1, _⟩ :=
                surv_fgm_amh_sharp_bounds (θ := -1) (α := -1) (by norm_num) (by norm_num)
                  ha₁ ha₂ hu_mem hv_mem
              obtain ⟨_, hS_ub⟩ := hS_αm1 rfl
              have hF_ge : (2 : ℝ) ^ (-((n : ℝ) + 2) / a₁) *
                  ((2 : ℝ) ^ (-((n : ℝ) + 1) / a₂)) ^ (2 : ℝ) ≤
                  q.1 * q.2 * (1 + (-1 : ℝ) * (1 - q.1) * (1 - q.2)) := by
                have h2 : (2 : ℝ) ^ (-((n : ℝ) + 1) / a₂) ≤ q.2 := hq.2.1.le
                calc (2 : ℝ) ^ (-((n : ℝ) + 2) / a₁) * ((2 : ℝ) ^ (-((n : ℝ) + 1) / a₂)) ^ (2 : ℝ)
                    = (2 : ℝ) ^ (-((n : ℝ) + 2) / a₁) * (2 : ℝ) ^ (-((n : ℝ) + 1) / a₂) *
                        (2 : ℝ) ^ (-((n : ℝ) + 1) / a₂) := by rw [Real.rpow_two]; ring
                  _ ≤ q.1 * q.2 * max q.1 q.2 :=
                      mul_le_mul (mul_le_mul hq.1.1.le h2 (Real.rpow_pos_of_pos zero_lt_two _).le
                        hu_mem.1.le) (le_max_of_le_right h2)
                        (Real.rpow_pos_of_pos zero_lt_two _).le
                        (mul_pos hu_mem.1 hv_mem.1).le
                  _ ≤ q.1 * q.2 * (1 + (-1 : ℝ) * (1 - q.1) * (1 - q.2)) := hF_low
              have ha_ub : q.1 ^ a₁ ≤ (2 : ℝ) ^ (-(n : ℝ)) := by
                calc q.1 ^ a₁ ≤ ((2 : ℝ) ^ (-((n : ℝ) + 1) / a₁)) ^ a₁ :=
                      Real.rpow_le_rpow hu_mem.1.le hq.1.2.le ha₁.le
                  _ = (2 : ℝ) ^ (-((n : ℝ) + 1)) := by
                      rw [← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ ha₁.ne']
                  _ ≤ (2 : ℝ) ^ (-(n : ℝ)) :=
                      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
              have hb_ub : q.2 ^ a₂ ≤ (2 : ℝ) ^ (-(n : ℝ)) := by
                calc q.2 ^ a₂ ≤ ((2 : ℝ) ^ (-(n : ℝ) / a₂)) ^ a₂ :=
                      Real.rpow_le_rpow hv_mem.1.le hq.2.2.le ha₂.le
                  _ = (2 : ℝ) ^ (-(n : ℝ)) := by
                      rw [← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ ha₂.ne']
              have hS_ub2 : (q.1 ^ a₁ * q.2 ^ a₂ * (1 - (-1 : ℝ) * (q.1 ^ a₁ + q.2 ^ a₂ - 1))) /
                  (1 - (-1 : ℝ) * q.1 ^ a₁ * q.2 ^ a₂) ≤ 2 * (2 : ℝ) ^ (-3 * (n : ℝ)) := by
                refine hS_ub.trans ?_
                calc q.1 ^ a₁ * q.2 ^ a₂ * (q.1 ^ a₁ + q.2 ^ a₂)
                    ≤ (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ)) * (2 * (2 : ℝ) ^ (-(n : ℝ))) :=
                      mul_le_mul (mul_le_mul ha_ub hb_ub (Real.rpow_nonneg hv_mem.1.le _)
                        (Real.rpow_nonneg zero_le_two _)) (by linarith)
                        (add_nonneg (Real.rpow_nonneg hu_mem.1.le _)
                          (Real.rpow_nonneg hv_mem.1.le _))
                        (by positivity)
                  _ = 2 * (2 : ℝ) ^ (-3 * (n : ℝ)) := by
                      rw [show (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ)) *
                          (2 * (2 : ℝ) ^ (-(n : ℝ))) = 2 * ((2 : ℝ) ^ (-(n : ℝ)) *
                          (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ))) by ring,
                        ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
                      congr 2; ring
              have hrp_ge : (2 : ℝ) ^ (γ - 1) * (2 : ℝ) ^ (3 * p * (n : ℝ)) ≤
                  ((q.1 ^ a₁ * q.2 ^ a₂ * (1 - (-1 : ℝ) * (q.1 ^ a₁ + q.2 ^ a₂ - 1))) /
                    (1 - (-1 : ℝ) * q.1 ^ a₁ * q.2 ^ a₂)) ^ (γ - 1) := by
                refine (Real.rpow_le_rpow_of_nonpos hS0 hS_ub2 (sub_nonpos.mpr hγ_lt1.le)).trans_eq'
                  ?_
                rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg zero_le_two _),
                  ← Real.rpow_mul zero_le_two]
                congr 2; dsimp [p]; ring
              calc K * (2 : ℝ) ^ ((n : ℝ) * (3 * p - 1 / a₁ - 2 / a₂))
                  = ((2 : ℝ) ^ (-((n : ℝ) + 2) / a₁) *
                      ((2 : ℝ) ^ (-((n : ℝ) + 1) / a₂)) ^ (2 : ℝ)) *
                      ((2 : ℝ) ^ (γ - 1) * (2 : ℝ) ^ (3 * p * (n : ℝ))) := by
                    dsimp [K]
                    rw [← Real.rpow_mul zero_le_two]
                    simp only [← Real.rpow_add zero_lt_two]
                    congr 1; ring
                _ ≤ g' q.1 q.2 :=
                    mul_le_mul hF_ge hrp_ge (by positivity) (le_trans (by positivity) hF_ge)
            · have hlen1 : (2 : ℝ) ^ (-((n : ℝ) + 1) / a₁) - (2 : ℝ) ^ (-((n : ℝ) + 2) / a₁) =
                  (2 : ℝ) ^ (-1 / a₁) * L₁ * (2 : ℝ) ^ (-(n : ℝ) / a₁) := by
                dsimp [L₁]
                rw [show -((n : ℝ) + 1) / a₁ = -(n : ℝ) / a₁ + (-1 / a₁) by ring,
                  show -((n : ℝ) + 2) / a₁ = -(n : ℝ) / a₁ + (-1 / a₁) + (-1 / a₁) by ring,
                  Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two]
                ring
              have hlen2 : (2 : ℝ) ^ (-(n : ℝ) / a₂) - (2 : ℝ) ^ (-((n : ℝ) + 1) / a₂) =
                  L₂ * (2 : ℝ) ^ (-(n : ℝ) / a₂) := by
                dsimp [L₂]
                rw [show -((n : ℝ) + 1) / a₂ = -(n : ℝ) / a₂ + (-1 / a₂) by ring,
                  Real.rpow_add zero_lt_two]; ring
              rw [hlen1, hlen2]
              have hexp_nn : 1 ≤ (2 : ℝ) ^ ((n : ℝ) * (3 * p - 2 / a₁ - 3 / a₂)) :=
                Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg n) (by linarith))
              calc (2 : ℝ) ^ (-1 / a₁) * L₁ * L₂ * K
                  ≤ (2 : ℝ) ^ (-1 / a₁) * L₁ * L₂ * K *
                      (2 : ℝ) ^ ((n : ℝ) * (3 * p - 2 / a₁ - 3 / a₂)) := by
                    simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp_nn (by positivity)
                _ = ((2 : ℝ) ^ (-1 / a₁) * L₁ * (2 : ℝ) ^ (-(n : ℝ) / a₁)) *
                      (L₂ * (2 : ℝ) ^ (-(n : ℝ) / a₂)) *
                      (K * (2 : ℝ) ^ ((n : ℝ) * (3 * p - 1 / a₁ - 2 / a₂))) := by
                    have hcomb : (2 : ℝ) ^ (-(n : ℝ) / a₁) * (2 : ℝ) ^ (-(n : ℝ) / a₂) *
                        (2 : ℝ) ^ ((n : ℝ) * (3 * p - 1 / a₁ - 2 / a₂)) =
                        (2 : ℝ) ^ ((n : ℝ) * (3 * p - 2 / a₁ - 3 / a₂)) := by
                      rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]; congr 1; ring
                    rw [← hcomb]; ring)
    refine ⟨fun h12 ↦ h_ord_not hlam₁ hlam₂ h12 hg_int, fun h21 ↦ ?_⟩
    have hsw := integrable_cube_to_Ioo (f := fun u v ↦
      (v * u * (1 + (-1 : ℝ) * (1 - v) * (1 - u))) *
        ((v ^ lam₁ * u ^ lam₂ * (1 - (-1 : ℝ) * (v ^ lam₁ + u ^ lam₂ - 1))) /
          (1 - (-1 : ℝ) * v ^ lam₁ * u ^ lam₂)) ^ (γ - 1))
      ((integrable_cube_swap (f := fun u v ↦
        (u * v * (1 + (-1 : ℝ) * (1 - u) * (1 - v))) *
          ((u ^ lam₁ * v ^ lam₂ * (1 - (-1 : ℝ) * (u ^ lam₁ + v ^ lam₂ - 1))) /
            (1 - (-1 : ℝ) * u ^ lam₁ * v ^ lam₂)) ^ (γ - 1))).mpr hint)
    have hsw' : IntegrableOn (fun q : ℝ × ℝ ↦
        (q.1 * q.2 * (1 + (-1 : ℝ) * (1 - q.1) * (1 - q.2))) *
          ((q.1 ^ lam₂ * q.2 ^ lam₁ * (1 - (-1 : ℝ) * (q.1 ^ lam₂ + q.2 ^ lam₁ - 1))) /
            (1 - (-1 : ℝ) * q.1 ^ lam₂ * q.2 ^ lam₁)) ^ (γ - 1))
        (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) :=
      hsw.congr_fun (fun q _ ↦ by dsimp only; ring_nf) (measurableSet_Ioo.prod measurableSet_Ioo)
    have hres := h_ord_not hlam₂ hlam₁ h21 hsw'
    exact ⟨by linarith, by linarith⟩

/-- Exact integrability equivalence for the Example 4.1 (`eq4.4*`) FGM–AMH `SCRI_γ` integrand
on `[0, 1]^2`. -/
theorem integrable_scri_fgm_amh_exp_iff {γ θ α lam₁ lam₂ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    Integrable (fun p : Fin 2 → unitInterval ↦
      ((p 0 : ℝ) * p 1 * (1 + θ * (1 - p 0) * (1 - p 1))) *
        (((p 0 : ℝ) ^ lam₁ * (p 1 : ℝ) ^ lam₂ *
          (1 - α * ((p 0 : ℝ) ^ lam₁ + (p 1 : ℝ) ^ lam₂ - 1))) /
          (1 - α * (p 0 : ℝ) ^ lam₁ * (p 1 : ℝ) ^ lam₂)) ^ (γ - 1)) volume ↔
      scriFgmAmhIntegrableCond γ θ α lam₁ lam₂ :=
  ⟨not_integrable_scri_fgm_amh_exp_of_not_cond hθ hα hlam₁ hlam₂,
    integrable_scri_fgm_amh_exp_of_cond hθ hα hlam₁ hlam₂⟩

/-- Non-integrability witness for Example 4.1 (`eq4.4*`) when `0 < γ < 1` violates the boundary
`-2 < (γ - 1) * lam₁` (here `γ = 1/2`, `θ = 0`, `α = 0`, `lam₁ = 4`, `lam₂ = 1`). -/
theorem example4_1_not_integrable :
    ¬ Integrable (fun p : Fin 2 → unitInterval ↦
      ((p 0 : ℝ) * p 1 * (1 + (0 : ℝ) * (1 - p 0) * (1 - p 1))) *
        (((p 0 : ℝ) ^ (4 : ℝ) * (p 1 : ℝ) ^ (1 : ℝ) *
          (1 - (0 : ℝ) * ((p 0 : ℝ) ^ (4 : ℝ) + (p 1 : ℝ) ^ (1 : ℝ) - 1))) /
          (1 - (0 : ℝ) * (p 0 : ℝ) ^ (4 : ℝ) * (p 1 : ℝ) ^ (1 : ℝ))) ^ ((1 / 2 : ℝ) - 1))
      volume := by
  rw [integrable_scri_fgm_amh_exp_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rintro (h | ⟨h, _⟩) <;> linarith

end Papers.arxiv_2502_17215
