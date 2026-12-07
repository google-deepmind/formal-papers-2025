module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Langer, Richard Löscher, Olaf
   Steinbach, Huidong Yang, "State-based nested iteration solution of optimal control problems
   with PDE constraints", arXiv:2505.19062v1, https://arxiv.org/abs/2505.19062. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2505_19062.Defs
public import Papers.arxiv_2505_19062.Regularization

/-!
# Galerkin Discretization, Céa's Lemma, and Target Error Estimates

This module formalizes Section 2.2 of Langer, Löscher, Steinbach, and Yang (`arXiv:2505.19062`,
`LLSY2024MCRF.tex`, lines 1100–1260):

* **Céa's lemma** (Eq. (2.13), lines 1141–1146): exact orthogonal
  decomposition (`galerkinError_pythagorean`), pointwise best-approximation (`cea_energy_le`), and
  infimum characterization (`cea_energy_eq_sInf`, `cea_energy_le_sInf`).
* **State-norm Galerkin error estimate** (Eq. (2.14), lines 1149–1158):
  bound in terms of `‖y_ρ‖_D` under approximation assumption
  Eq. (2.10), and its specialization to the optimal
  parameter choice `ρ = h ^ (2 * α)` (Eq. (2.15)).
* **Lemma 2** (Eq. (2.16), lines 1166–1228): Galerkin error bounds in the
  combined norm `‖ι_Y (y_ρ - y_{ρh})‖² + h^(2α) ‖y_ρ - y_{ρh}‖_D²` for targets in `H_Y`, in `Y`,
  and with `D ȳ ∈ H_Y`.
* **Theorem 1** (Eq. (2.17) and
  Eq. (2.18), lines 1237–1260): discrete target error bounds
  `‖ι_Y y_{ρh} - ȳ‖_{H_Y}` across all three regularity regimes, together with real space
  interpolation estimates on `(gelfandCouple ι_Y hι).KMethodSpace s q` for `s ∈ (0, 1)` (including
  the Hilbert interpolation space `[H_Y, Y]_{|s} = (H_Y, Y)_{s, 2}`) and endpoint cases `s = 0`
  and `s = 1`.

## Main declarations

* `Papers.arxiv_2505_19062.cea_energy_le`, `Papers.arxiv_2505_19062.cea_energy_le_sInf`:
  Céa's lemma Eq. (2.13).
* `Papers.arxiv_2505_19062.galerkinError_energy_le_state`: estimate
  Eq. (2.14).
* `Papers.arxiv_2505_19062.galerkinError_optimal_param`: Lemma 2
  (Eq. (2.16)).
* `Papers.arxiv_2505_19062.targetError_optimal_param`: Theorem 1, Part 1
  (Eq. (2.17)).
* `Papers.arxiv_2505_19062.galerkinTargetErrorOp`,
  `Papers.arxiv_2505_19062.targetError_interpolation`,
  `Papers.arxiv_2505_19062.targetError_interpolation_Icc`: Theorem 1, Part 2
  (Eq. (2.18)).

## Source correspondence

* `LLSY2024MCRF.tex` (`arXiv:2505.19062`), Section 2.2:
  Eq. (2.13) (lines 1141–1146),
  Eq. (2.14)–Eq. (2.15) (lines
  1149–1158), Lemma 2 (Eq. (2.16), lines 1166–1228), and Theorem 1
  (Eq. (2.17)–Eq. (2.18), lines
  1237–1260).

## Formalization Notes

1. In the intermediate display Eq. (2.14) (line 1152 of
   `LLSY2024MCRF.tex`), the coefficient of `ρ` is printed as `c₂` instead of `c₂²` when squaring
   `‖y - P_h y‖_D ≤ c₂ ‖y‖_D` from line 1118 (which is false for `c₂ > 1` on non-orthogonal
   projections); the true intermediate bound `(c₁² h^(2α) + c₂² ρ) ‖y_ρ‖_D²` yields the stated
   final bound `c h^(2α) ‖y_ρ‖_D²` for `ρ = h^(2α)` with `c = c₁² + c₂²`.
2. In the proof of Lemma 2 (line 1222 of `LLSY2024MCRF.tex`), the factor `2` from line 1217 is
   dropped on `c₂²`, printing `4 + c₂²` instead of `4 + 2 c₂²`; this is absorbed into the generic
   constant `c` in Lemma 2 (line 1223), so the statement of Lemma 2 itself is unaffected.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2505_19062

private lemma rpow_two_mul_eq_sq {h α : ℝ} (hh : 0 < h) :
    h ^ (2 * α) = (h ^ α) ^ 2 := by
  rw [show (2 : ℝ) * α = α * (2 : ℕ) by norm_num; ring, Real.rpow_mul hh.le, Real.rpow_natCast]

private lemma rpow_four_mul_eq_sq {h α : ℝ} (hh : 0 < h) :
    h ^ (4 * α) = (h ^ (2 * α)) ^ 2 := by
  rw [show (4 : ℝ) * α = (2 * α) * (2 : ℕ) by norm_num; ring, Real.rpow_mul hh.le,
    Real.rpow_natCast]

private lemma sqrt_rpow_two_mul {h α : ℝ} (hh : 0 < h) :
    Real.sqrt (h ^ (2 * α)) = h ^ α := by
  rw [rpow_two_mul_eq_sq hh, Real.sqrt_sq (Real.rpow_nonneg hh.le α)]

private lemma norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have hsq : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

section CeaAndApproximation

variable {H_Y Y : Type*}
  [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Exact Pythagorean identity for the symmetric regularized energy norm around the Galerkin
solution `y_{ρh} ∈ Y_h`: for every `w_h ∈ Y_h`,
`‖ι_Y (y_ρ - w_h)‖² + ρ ‖y_ρ - w_h‖_D² =`
`(‖ι_Y (y_ρ - y_{ρh})‖² + ρ ‖y_ρ - y_{ρh}‖_D²) +`
`(‖ι_Y (y_{ρh} - w_h)‖² + ρ ‖y_{ρh} - w_h‖_D²)`. -/
theorem galerkinError_pythagorean (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u) {ρ : ℝ} (hρ : 0 < ρ)
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h] (yBar : H_Y) {w_h : Y} (hw : w_h ∈ Y_h) :
    ‖ι_Y (stateSolution ι_Y D hD ρ hρ yBar - w_h)‖ ^ 2 +
        ρ * energyNorm D (stateSolution ι_Y D hD ρ hρ yBar - w_h) ^ 2 =
      (‖ι_Y (stateSolution ι_Y D hD ρ hρ yBar -
          (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y))‖ ^ 2 +
        ρ * energyNorm D (stateSolution ι_Y D hD ρ hρ yBar -
          (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y)) ^ 2) +
      (‖ι_Y ((galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y) - w_h)‖ ^ 2 +
        ρ * energyNorm D ((galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y) - w_h) ^ 2) := by
  set y_ρ := stateSolution ι_Y D hD ρ hρ yBar
  set y_h : Y := (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y)
  set e := y_ρ - y_h
  set v := y_h - w_h
  have hv_mem : v ∈ Y_h := Y_h.sub_mem (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar).2 hw
  have hsplit : y_ρ - w_h = e + v := (sub_add_sub_cancel y_ρ y_h w_h).symm
  have horth : ⟪ι_Y e, ι_Y v⟫_ℝ + ρ * D e v = 0 :=
    galerkin_orthogonality ι_Y D hD ρ hρ Y_h yBar hv_mem
  have hH : ‖ι_Y (e + v)‖ ^ 2 = ‖ι_Y e‖ ^ 2 + 2 * ⟪ι_Y e, ι_Y v⟫_ℝ + ‖ι_Y v‖ ^ 2 := by
    rw [map_add, norm_add_sq_real]
  have hDexp : energyNorm D (e + v) ^ 2 =
      energyNorm D e ^ 2 + 2 * D e v + energyNorm D v ^ 2 := by
    rw [energyNorm_sq_of_isCoercive hD, energyNorm_sq_of_isCoercive hD,
      energyNorm_sq_of_isCoercive hD]
    have hsym := hDsym v e
    simp only [map_add, add_apply, hsym]
    ring
  rw [hsplit, hH, hDexp]
  linarith

/-- Pointwise Céa's lemma for the regularized energy norm: for every `w_h ∈ Y_h`,
`‖ι_Y (y_ρ - y_{ρh})‖² + ρ ‖y_ρ - y_{ρh}‖_D² ≤ ‖ι_Y (y_ρ - w_h)‖² + ρ ‖y_ρ - w_h‖_D²`. -/
theorem cea_energy_le (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u) {ρ : ℝ} (hρ : 0 < ρ)
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h] (yBar : H_Y) {w_h : Y} (hw : w_h ∈ Y_h) :
    ‖ι_Y (stateSolution ι_Y D hD ρ hρ yBar -
        (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y))‖ ^ 2 +
      ρ * energyNorm D (stateSolution ι_Y D hD ρ hρ yBar -
        (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y)) ^ 2 ≤
      ‖ι_Y (stateSolution ι_Y D hD ρ hρ yBar - w_h)‖ ^ 2 +
        ρ * energyNorm D (stateSolution ι_Y D hD ρ hρ yBar - w_h) ^ 2 := by
  have hpyth := galerkinError_pythagorean ι_Y hD hDsym hρ Y_h yBar hw
  have hnonneg :
      0 ≤ ‖ι_Y ((galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y) - w_h)‖ ^ 2 +
        ρ * energyNorm D ((galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y) - w_h) ^ 2 := by
    positivity
  linarith

/-- Infimum equality form of Céa's lemma: `y_{ρh}` attains the infimum of
`‖ι_Y (y_ρ - w_h)‖² + ρ ‖y_ρ - w_h‖_D²` over `w_h ∈ Y_h`. -/
theorem cea_energy_eq_sInf (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u) {ρ : ℝ} (hρ : 0 < ρ)
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h] (yBar : H_Y) :
    ‖ι_Y (stateSolution ι_Y D hD ρ hρ yBar -
        (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y))‖ ^ 2 +
      ρ * energyNorm D (stateSolution ι_Y D hD ρ hρ yBar -
        (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y)) ^ 2 =
      sInf { r : ℝ | ∃ w_h ∈ Y_h,
        r = ‖ι_Y (stateSolution ι_Y D hD ρ hρ yBar - w_h)‖ ^ 2 +
          ρ * energyNorm D (stateSolution ι_Y D hD ρ hρ yBar - w_h) ^ 2 } := by
  set S : Set ℝ := { r : ℝ | ∃ w_h ∈ Y_h,
    r = ‖ι_Y (stateSolution ι_Y D hD ρ hρ yBar - w_h)‖ ^ 2 +
      ρ * energyNorm D (stateSolution ι_Y D hD ρ hρ yBar - w_h) ^ 2 }
  have hne : S.Nonempty := ⟨_, 0, Y_h.zero_mem, rfl⟩
  have hbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro r ⟨w_h, _, rfl⟩
    positivity
  refine le_antisymm ?_ ?_
  · refine le_csInf hne ?_
    rintro r ⟨w_h, hw, rfl⟩
    exact cea_energy_le ι_Y hD hDsym hρ Y_h yBar hw
  · exact csInf_le hbdd ⟨(galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y),
      (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar).2, rfl⟩

/-- Infimum inequality form of Céa's lemma for the regularized energy norm. -/
theorem cea_energy_le_sInf (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u) {ρ : ℝ} (hρ : 0 < ρ)
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h] (yBar : H_Y) :
    ‖ι_Y (stateSolution ι_Y D hD ρ hρ yBar -
        (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y))‖ ^ 2 +
      ρ * energyNorm D (stateSolution ι_Y D hD ρ hρ yBar -
        (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y)) ^ 2 ≤
      sInf { r : ℝ | ∃ w_h ∈ Y_h,
        r = ‖ι_Y (stateSolution ι_Y D hD ρ hρ yBar - w_h)‖ ^ 2 +
          ρ * energyNorm D (stateSolution ι_Y D hD ρ hρ yBar - w_h) ^ 2 } :=
  (cea_energy_eq_sInf ι_Y hD hDsym hρ Y_h yBar).le

/-- State-norm Galerkin error estimate under projection approximation bounds:
`‖ι_Y (y_ρ - y_{ρh})‖² + ρ ‖y_ρ - y_{ρh}‖_D² ≤ (c₁² h^(2α) + c₂² ρ) ‖y_ρ‖_D²`. -/
theorem galerkinError_energy_le_state (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u) {ρ : ℝ} (hρ : 0 < ρ)
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h] {h α c₁ c₂ : ℝ} (hh : 0 < h)
    {P_h : Y → Y} (hP_mem : ∀ y : Y, P_h y ∈ Y_h)
    (hP_H : ∀ y : Y, ‖ι_Y (y - P_h y)‖ ≤ c₁ * h ^ α * energyNorm D y)
    (hP_D : ∀ y : Y, energyNorm D (y - P_h y) ≤ c₂ * energyNorm D y) (yBar : H_Y) :
    ‖ι_Y (stateSolution ι_Y D hD ρ hρ yBar -
        (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y))‖ ^ 2 +
      ρ * energyNorm D (stateSolution ι_Y D hD ρ hρ yBar -
        (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y)) ^ 2 ≤
      (c₁ ^ 2 * h ^ (2 * α) + c₂ ^ 2 * ρ) *
        energyNorm D (stateSolution ι_Y D hD ρ hρ yBar) ^ 2 := by
  set y_ρ := stateSolution ι_Y D hD ρ hρ yBar
  have hcea := cea_energy_le ι_Y hD hDsym hρ Y_h yBar (hP_mem y_ρ)
  have hH_sq : ‖ι_Y (y_ρ - P_h y_ρ)‖ ^ 2 ≤ c₁ ^ 2 * h ^ (2 * α) * energyNorm D y_ρ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hP_H y_ρ) 2
    rw [mul_pow, mul_pow, ← rpow_two_mul_eq_sq hh] at h1
    exact h1
  have hD_sq : energyNorm D (y_ρ - P_h y_ρ) ^ 2 ≤ c₂ ^ 2 * energyNorm D y_ρ ^ 2 := by
    have h1 := pow_le_pow_left₀ (energyNorm_nonneg _ _) (hP_D y_ρ) 2
    rwa [mul_pow] at h1
  have hD_scaled := mul_le_mul_of_nonneg_left hD_sq hρ.le
  linarith

/-- State-norm Galerkin error estimate for the balanced parameter choice `ρ = h^(2α)`:
`‖ι_Y (y_ρ - y_{ρh})‖² + h^(2α) ‖y_ρ - y_{ρh}‖_D² ≤ (c₁² + c₂²) h^(2α) ‖y_ρ‖_D²`. -/
theorem galerkinError_energy_le_state_optimal (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u)
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h] {h α c₁ c₂ : ℝ} (hh : 0 < h)
    {P_h : Y → Y} (hP_mem : ∀ y : Y, P_h y ∈ Y_h)
    (hP_H : ∀ y : Y, ‖ι_Y (y - P_h y)‖ ≤ c₁ * h ^ α * energyNorm D y)
    (hP_D : ∀ y : Y, energyNorm D (y - P_h y) ≤ c₂ * energyNorm D y) (yBar : H_Y) :
    ‖ι_Y (stateSolution ι_Y D hD (h ^ (2 * α)) (Real.rpow_pos_of_pos hh _) yBar -
        (galerkinStateSolution ι_Y D hD (h ^ (2 * α)) (Real.rpow_pos_of_pos hh _)
          Y_h yBar : Y))‖ ^ 2 +
      h ^ (2 * α) * energyNorm D (stateSolution ι_Y D hD (h ^ (2 * α))
          (Real.rpow_pos_of_pos hh _) yBar -
        (galerkinStateSolution ι_Y D hD (h ^ (2 * α)) (Real.rpow_pos_of_pos hh _)
          Y_h yBar : Y)) ^ 2 ≤
      (c₁ ^ 2 + c₂ ^ 2) * h ^ (2 * α) *
        energyNorm D (stateSolution ι_Y D hD (h ^ (2 * α))
          (Real.rpow_pos_of_pos hh _) yBar) ^ 2 := by
  have h1 := galerkinError_energy_le_state ι_Y hD hDsym (Real.rpow_pos_of_pos hh (2 * α))
    Y_h hh hP_mem hP_H hP_D yBar
  linarith

end CeaAndApproximation

section Lemma2

variable {H_Y Y : Type*}
  [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Galerkin discretization error for `yBar ∈ H_Y` and any `ρ > 0`:
`‖ι_Y (y_ρ - y_{ρh})‖² + ρ ‖y_ρ - y_{ρh}‖_D² ≤ 2 ‖yBar‖²`. -/
theorem galerkinError_energy_le_two_mul_HY (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u) {ρ : ℝ} (hρ : 0 < ρ)
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h] (yBar : H_Y) :
    ‖ι_Y (stateSolution ι_Y D hD ρ hρ yBar -
        (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y))‖ ^ 2 +
      ρ * energyNorm D (stateSolution ι_Y D hD ρ hρ yBar -
        (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y)) ^ 2 ≤
      2 * ‖yBar‖ ^ 2 := by
  set y_ρ := stateSolution ι_Y D hD ρ hρ yBar
  have hcea := cea_energy_le ι_Y hD hDsym hρ Y_h yBar Y_h.zero_mem
  rw [sub_zero] at hcea
  have hH := pow_le_pow_left₀ (norm_nonneg _) (norm_stateSolution_le ι_Y hD hρ yBar) 2
  have hD_le := pow_le_pow_left₀ (energyNorm_nonneg _ _)
    (energyNorm_stateSolution_le_sqrt ι_Y hD hρ yBar) 2
  rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hρ.le)] at hD_le
  have hpen : ρ * energyNorm D y_ρ ^ 2 ≤ ‖yBar‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hD_le hρ.le
    simpa [mul_inv_cancel_left₀ hρ.ne'] using hmul
  linarith

/-- Galerkin discretization error for `yBar = ι_Y yBar₀` and `ρ = h^(2α)`:
`‖ι_Y (y_ρ - y_{ρh})‖² + h^(2α) ‖y_ρ - y_{ρh}‖_D² ≤ (2 c₁² + 4 + 2 c₂²) h^(2α) ‖yBar₀‖_D²`. -/
theorem galerkinError_optimal_Y (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u)
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h] {h α c₁ c₂ : ℝ} (hh : 0 < h)
    {P_h : Y → Y} (hP_mem : ∀ y : Y, P_h y ∈ Y_h)
    (hP_H : ∀ y : Y, ‖ι_Y (y - P_h y)‖ ≤ c₁ * h ^ α * energyNorm D y)
    (hP_D : ∀ y : Y, energyNorm D (y - P_h y) ≤ c₂ * energyNorm D y) (yBar₀ : Y) :
    ‖ι_Y (stateSolution ι_Y D hD (h ^ (2 * α)) (Real.rpow_pos_of_pos hh _) (ι_Y yBar₀) -
        (galerkinStateSolution ι_Y D hD (h ^ (2 * α)) (Real.rpow_pos_of_pos hh _)
          Y_h (ι_Y yBar₀) : Y))‖ ^ 2 +
      h ^ (2 * α) * energyNorm D (stateSolution ι_Y D hD (h ^ (2 * α))
          (Real.rpow_pos_of_pos hh _) (ι_Y yBar₀) -
        (galerkinStateSolution ι_Y D hD (h ^ (2 * α)) (Real.rpow_pos_of_pos hh _)
          Y_h (ι_Y yBar₀) : Y)) ^ 2 ≤
      (2 * c₁ ^ 2 + 4 + 2 * c₂ ^ 2) * h ^ (2 * α) * energyNorm D yBar₀ ^ 2 := by
  set ρ := h ^ (2 * α)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hh (2 * α)
  set y_ρ := stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀)
  have hcea := cea_energy_le ι_Y hD hDsym hρ Y_h (ι_Y yBar₀) (hP_mem yBar₀)
  have hH_split : ‖ι_Y (y_ρ - P_h yBar₀)‖ ^ 2 ≤
      2 * ‖ι_Y y_ρ - ι_Y yBar₀‖ ^ 2 + 2 * ‖ι_Y (yBar₀ - P_h yBar₀)‖ ^ 2 := by
    have heq : ι_Y (y_ρ - P_h yBar₀) = (ι_Y y_ρ - ι_Y yBar₀) + ι_Y (yBar₀ - P_h yBar₀) := by
      simp only [map_sub]; abel
    rw [heq]
    exact norm_add_sq_le_two_mul _ _
  have hD_split : energyNorm D (y_ρ - P_h yBar₀) ^ 2 ≤
      2 * energyNorm D (y_ρ - yBar₀) ^ 2 + 2 * energyNorm D (yBar₀ - P_h yBar₀) ^ 2 := by
    have htri := energyNorm_sub_le_add hDsym hD.apply_self_nonneg y_ρ yBar₀ (P_h yBar₀)
    have hsq := pow_le_pow_left₀ (energyNorm_nonneg _ _) htri 2
    nlinarith [sq_nonneg (energyNorm D (y_ρ - yBar₀) - energyNorm D (yBar₀ - P_h yBar₀))]
  have hreg_H : ‖ι_Y y_ρ - ι_Y yBar₀‖ ^ 2 ≤ ρ * energyNorm D yBar₀ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_stateSolution_sub_le_sqrt_mul_energyNorm ι_Y hD hDsym hρ yBar₀) 2
    rwa [mul_pow, Real.sq_sqrt hρ.le] at h1
  have hreg_D : energyNorm D (y_ρ - yBar₀) ^ 2 ≤ energyNorm D yBar₀ ^ 2 :=
    pow_le_pow_left₀ (energyNorm_nonneg _ _)
      (energyNorm_stateSolution_sub_le ι_Y hD hDsym hρ yBar₀) 2
  have happ_H : ‖ι_Y (yBar₀ - P_h yBar₀)‖ ^ 2 ≤ c₁ ^ 2 * ρ * energyNorm D yBar₀ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hP_H yBar₀) 2
    rw [mul_pow, mul_pow, ← rpow_two_mul_eq_sq hh] at h1
    exact h1
  have happ_D : energyNorm D (yBar₀ - P_h yBar₀) ^ 2 ≤ c₂ ^ 2 * energyNorm D yBar₀ ^ 2 := by
    have h1 := pow_le_pow_left₀ (energyNorm_nonneg _ _) (hP_D yBar₀) 2
    rwa [mul_pow] at h1
  have hpen : ρ * energyNorm D (y_ρ - P_h yBar₀) ^ 2 ≤
      2 * ρ * energyNorm D yBar₀ ^ 2 + 2 * ρ * (c₂ ^ 2 * energyNorm D yBar₀ ^ 2) := by
    have hcomb : energyNorm D (y_ρ - P_h yBar₀) ^ 2 ≤
        2 * energyNorm D yBar₀ ^ 2 + 2 * (c₂ ^ 2 * energyNorm D yBar₀ ^ 2) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb hρ.le
    linarith
  linarith

/-- High-regularity Galerkin discretization error for `D yBar₀ = ι_Y.gelfandDual wBar` and
`ρ = h^(2α)`:
`‖ι_Y (y_ρ - y_{ρh})‖² + h^(2α) ‖y_ρ - y_{ρh}‖_D² ≤ (2 c₃² + 4 + 2 c₄²) h^(4α) ‖wBar‖²`. -/
theorem galerkinError_optimal_of_gelfandDual (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u)
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h] {h α c₃ c₄ : ℝ} (hh : 0 < h)
    {P_h : Y → Y} (hP_mem : ∀ y : Y, P_h y ∈ Y_h)
    (hP_H2 : ∀ (y : Y) (w : H_Y), D y = ι_Y.gelfandDual w →
      ‖ι_Y (y - P_h y)‖ ≤ c₃ * h ^ (2 * α) * ‖w‖)
    (hP_D2 : ∀ (y : Y) (w : H_Y), D y = ι_Y.gelfandDual w →
      energyNorm D (y - P_h y) ≤ c₄ * h ^ α * ‖w‖)
    {yBar₀ : Y} {wBar : H_Y} (hw : D yBar₀ = ι_Y.gelfandDual wBar) :
    ‖ι_Y (stateSolution ι_Y D hD (h ^ (2 * α)) (Real.rpow_pos_of_pos hh _) (ι_Y yBar₀) -
        (galerkinStateSolution ι_Y D hD (h ^ (2 * α)) (Real.rpow_pos_of_pos hh _)
          Y_h (ι_Y yBar₀) : Y))‖ ^ 2 +
      h ^ (2 * α) * energyNorm D (stateSolution ι_Y D hD (h ^ (2 * α))
          (Real.rpow_pos_of_pos hh _) (ι_Y yBar₀) -
        (galerkinStateSolution ι_Y D hD (h ^ (2 * α)) (Real.rpow_pos_of_pos hh _)
          Y_h (ι_Y yBar₀) : Y)) ^ 2 ≤
      (2 * c₃ ^ 2 + 4 + 2 * c₄ ^ 2) * h ^ (4 * α) * ‖wBar‖ ^ 2 := by
  set ρ := h ^ (2 * α)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hh (2 * α)
  set y_ρ := stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀)
  have hρ_sq : ρ ^ 2 = h ^ (4 * α) := (rpow_four_mul_eq_sq hh).symm
  have hcea := cea_energy_le ι_Y hD hDsym hρ Y_h (ι_Y yBar₀) (hP_mem yBar₀)
  have hH_split : ‖ι_Y (y_ρ - P_h yBar₀)‖ ^ 2 ≤
      2 * ‖ι_Y y_ρ - ι_Y yBar₀‖ ^ 2 + 2 * ‖ι_Y (yBar₀ - P_h yBar₀)‖ ^ 2 := by
    have heq : ι_Y (y_ρ - P_h yBar₀) = (ι_Y y_ρ - ι_Y yBar₀) + ι_Y (yBar₀ - P_h yBar₀) := by
      simp only [map_sub]; abel
    rw [heq]
    exact norm_add_sq_le_two_mul _ _
  have hD_split : energyNorm D (y_ρ - P_h yBar₀) ^ 2 ≤
      2 * energyNorm D (y_ρ - yBar₀) ^ 2 + 2 * energyNorm D (yBar₀ - P_h yBar₀) ^ 2 := by
    have htri := energyNorm_sub_le_add hDsym hD.apply_self_nonneg y_ρ yBar₀ (P_h yBar₀)
    have hsq := pow_le_pow_left₀ (energyNorm_nonneg _ _) htri 2
    nlinarith [sq_nonneg (energyNorm D (y_ρ - yBar₀) - energyNorm D (yBar₀ - P_h yBar₀))]
  have hreg_H : ‖ι_Y y_ρ - ι_Y yBar₀‖ ^ 2 ≤ h ^ (4 * α) * ‖wBar‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_stateSolution_sub_le_mul_norm_of_gelfandDual ι_Y hD hρ hw) 2
    rwa [mul_pow, hρ_sq] at h1
  have hreg_D : energyNorm D (y_ρ - yBar₀) ^ 2 ≤ ρ * ‖wBar‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (energyNorm_nonneg _ _)
      (energyNorm_stateSolution_sub_le_sqrt_mul_norm_of_gelfandDual ι_Y hD hρ hw) 2
    rwa [mul_pow, Real.sq_sqrt hρ.le] at h1
  have happ_H : ‖ι_Y (yBar₀ - P_h yBar₀)‖ ^ 2 ≤ c₃ ^ 2 * h ^ (4 * α) * ‖wBar‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hP_H2 yBar₀ wBar hw) 2
    rw [mul_pow, mul_pow, hρ_sq] at h1
    exact h1
  have happ_D : energyNorm D (yBar₀ - P_h yBar₀) ^ 2 ≤ c₄ ^ 2 * ρ * ‖wBar‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (energyNorm_nonneg _ _) (hP_D2 yBar₀ wBar hw) 2
    rw [mul_pow, mul_pow, ← rpow_two_mul_eq_sq hh] at h1
    exact h1
  have hpen : ρ * energyNorm D (y_ρ - P_h yBar₀) ^ 2 ≤
      2 * h ^ (4 * α) * ‖wBar‖ ^ 2 + 2 * c₄ ^ 2 * h ^ (4 * α) * ‖wBar‖ ^ 2 := by
    have hcomb : energyNorm D (y_ρ - P_h yBar₀) ^ 2 ≤
        2 * (ρ * ‖wBar‖ ^ 2) + 2 * (c₄ ^ 2 * ρ * ‖wBar‖ ^ 2) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb hρ.le
    calc
      ρ * energyNorm D (y_ρ - P_h yBar₀) ^ 2 ≤
          ρ * (2 * (ρ * ‖wBar‖ ^ 2) + 2 * (c₄ ^ 2 * ρ * ‖wBar‖ ^ 2)) := hmul
      _ = 2 * ρ ^ 2 * ‖wBar‖ ^ 2 + 2 * c₄ ^ 2 * ρ ^ 2 * ‖wBar‖ ^ 2 := by ring
      _ = 2 * h ^ (4 * α) * ‖wBar‖ ^ 2 + 2 * c₄ ^ 2 * h ^ (4 * α) * ‖wBar‖ ^ 2 := by rw [hρ_sq]
  linarith

/-- Combined Galerkin discretization error bounds for `ρ = h^(2α)` across all three regularity
regimes, with explicit constant `max (2 c₁² + 4 + 2 c₂²) (2 c₃² + 4 + 2 c₄²)` independent of `h`,
`Y_h`, and the target. -/
theorem galerkinError_optimal_param (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u)
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h] {h α c₁ c₂ c₃ c₄ : ℝ} (hh : 0 < h)
    {P_h : Y → Y} (hP_mem : ∀ y : Y, P_h y ∈ Y_h)
    (hP_H : ∀ y : Y, ‖ι_Y (y - P_h y)‖ ≤ c₁ * h ^ α * energyNorm D y)
    (hP_D : ∀ y : Y, energyNorm D (y - P_h y) ≤ c₂ * energyNorm D y)
    (hP_H2 : ∀ (y : Y) (w : H_Y), D y = ι_Y.gelfandDual w →
      ‖ι_Y (y - P_h y)‖ ≤ c₃ * h ^ (2 * α) * ‖w‖)
    (hP_D2 : ∀ (y : Y) (w : H_Y), D y = ι_Y.gelfandDual w →
      energyNorm D (y - P_h y) ≤ c₄ * h ^ α * ‖w‖) :
    let c := max (2 * c₁ ^ 2 + 4 + 2 * c₂ ^ 2) (2 * c₃ ^ 2 + 4 + 2 * c₄ ^ 2)
    let hρ := Real.rpow_pos_of_pos hh (2 * α)
    (∀ yBar : H_Y,
      ‖ι_Y (stateSolution ι_Y D hD (h ^ (2 * α)) hρ yBar -
          (galerkinStateSolution ι_Y D hD (h ^ (2 * α)) hρ Y_h yBar : Y))‖ ^ 2 +
        h ^ (2 * α) * energyNorm D (stateSolution ι_Y D hD (h ^ (2 * α)) hρ yBar -
          (galerkinStateSolution ι_Y D hD (h ^ (2 * α)) hρ Y_h yBar : Y)) ^ 2 ≤
        c * ‖yBar‖ ^ 2) ∧
    (∀ yBar₀ : Y,
      ‖ι_Y (stateSolution ι_Y D hD (h ^ (2 * α)) hρ (ι_Y yBar₀) -
          (galerkinStateSolution ι_Y D hD (h ^ (2 * α)) hρ Y_h (ι_Y yBar₀) : Y))‖ ^ 2 +
        h ^ (2 * α) * energyNorm D (stateSolution ι_Y D hD (h ^ (2 * α)) hρ (ι_Y yBar₀) -
          (galerkinStateSolution ι_Y D hD (h ^ (2 * α)) hρ Y_h (ι_Y yBar₀) : Y)) ^ 2 ≤
        c * (h ^ (2 * α) * energyNorm D yBar₀ ^ 2)) ∧
    (∀ (yBar₀ : Y) (wBar : H_Y), D yBar₀ = ι_Y.gelfandDual wBar →
      ‖ι_Y (stateSolution ι_Y D hD (h ^ (2 * α)) hρ (ι_Y yBar₀) -
          (galerkinStateSolution ι_Y D hD (h ^ (2 * α)) hρ Y_h (ι_Y yBar₀) : Y))‖ ^ 2 +
        h ^ (2 * α) * energyNorm D (stateSolution ι_Y D hD (h ^ (2 * α)) hρ (ι_Y yBar₀) -
          (galerkinStateSolution ι_Y D hD (h ^ (2 * α)) hρ Y_h (ι_Y yBar₀) : Y)) ^ 2 ≤
        c * (h ^ (4 * α) * ‖wBar‖ ^ 2)) := by
  intro c hρ
  have hc_ge2 : (2 : ℝ) ≤ c := by
    have h1 : (2 : ℝ) ≤ 2 * c₁ ^ 2 + 4 + 2 * c₂ ^ 2 := by nlinarith [sq_nonneg c₁, sq_nonneg c₂]
    exact h1.trans (le_max_left _ _)
  have hc_ge_Y : 2 * c₁ ^ 2 + 4 + 2 * c₂ ^ 2 ≤ c := le_max_left _ _
  have hc_ge_reg : 2 * c₃ ^ 2 + 4 + 2 * c₄ ^ 2 ≤ c := le_max_right _ _
  refine ⟨fun yBar ↦ ?_, fun yBar₀ ↦ ?_, fun yBar₀ wBar hw ↦ ?_⟩
  · exact (galerkinError_energy_le_two_mul_HY ι_Y hD hDsym hρ Y_h yBar).trans
      (mul_le_mul_of_nonneg_right hc_ge2 (sq_nonneg _))
  · have h1 := galerkinError_optimal_Y ι_Y hD hDsym Y_h hh hP_mem hP_H hP_D yBar₀
    rw [mul_assoc] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hc_ge_Y (by positivity))
  · have h1 := galerkinError_optimal_of_gelfandDual ι_Y hD hDsym Y_h hh
      hP_mem hP_H2 hP_D2 hw
    rw [mul_assoc] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hc_ge_reg (by positivity))

end Lemma2

section Theorem1

variable {H_Y Y : Type*}
  [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Direct discrete target contraction bound for any `ρ > 0` and `yBar ∈ H_Y`:
`‖ι_Y y_{ρh} - yBar‖_{H_Y} ≤ ‖yBar‖_{H_Y}`. -/
theorem norm_galerkinStateSolution_sub_le_HY (ι_Y : Y →L[ℝ] H_Y)
    {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D) {ρ : ℝ} (hρ : 0 < ρ)
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h] (yBar : H_Y) :
    ‖ι_Y (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y) - yBar‖ ≤ ‖yBar‖ := by
  set y_h := galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar
  have hvf : ⟪ι_Y (y_h : Y), ι_Y (y_h : Y)⟫_ℝ + ρ * D (y_h : Y) (y_h : Y) =
      ⟪yBar, ι_Y (y_h : Y)⟫_ℝ :=
    galerkinStateSolution_vf ι_Y D hD ρ hρ Y_h yBar y_h.2
  have hDsq : D (y_h : Y) (y_h : Y) = energyNorm D (y_h : Y) ^ 2 :=
    (energyNorm_sq_of_isCoercive hD _).symm
  have hinner : ⟪yBar - ι_Y (y_h : Y), ι_Y (y_h : Y)⟫_ℝ =
      ⟪yBar - ι_Y (y_h : Y), yBar⟫_ℝ - ⟪yBar - ι_Y (y_h : Y), yBar - ι_Y (y_h : Y)⟫_ℝ := by
    rw [inner_sub_right]
    ring
  have hsub : ⟪yBar - ι_Y (y_h : Y), ι_Y (y_h : Y)⟫_ℝ =
      ⟪yBar, ι_Y (y_h : Y)⟫_ℝ - ⟪ι_Y (y_h : Y), ι_Y (y_h : Y)⟫_ℝ :=
    inner_sub_left _ _ _
  have hnorm : ⟪yBar - ι_Y (y_h : Y), yBar - ι_Y (y_h : Y)⟫_ℝ = ‖ι_Y (y_h : Y) - yBar‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, norm_sub_rev]
  have hid : ‖ι_Y (y_h : Y) - yBar‖ ^ 2 + ρ * energyNorm D (y_h : Y) ^ 2 =
      ⟪yBar - ι_Y (y_h : Y), yBar⟫_ℝ := by
    rw [hDsq] at hvf
    linarith
  have hcs : ⟪yBar - ι_Y (y_h : Y), yBar⟫_ℝ ≤ ‖ι_Y (y_h : Y) - yBar‖ * ‖yBar‖ := by
    simpa only [norm_sub_rev] using real_inner_le_norm (yBar - ι_Y (y_h : Y)) yBar
  have hpen : 0 ≤ ρ * energyNorm D (y_h : Y) ^ 2 := by positivity
  have hsq : ‖ι_Y (y_h : Y) - yBar‖ ^ 2 ≤ ‖ι_Y (y_h : Y) - yBar‖ * ‖yBar‖ := by linarith
  by_cases h0 : ‖ι_Y (y_h : Y) - yBar‖ = 0
  · rw [h0]; exact norm_nonneg yBar
  · have hpos : 0 < ‖ι_Y (y_h : Y) - yBar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- The continuous linear Galerkin target-error operator `E : H_Y →L[ℝ] H_Y`,
`yBar ↦ ι_Y y_{ρh}(yBar) - yBar`. -/
def galerkinTargetErrorOp (ι_Y : Y →L[ℝ] H_Y) (D : Y →L[ℝ] StrongDual ℝ Y)
    (hD : IsCoercive D) (ρ : ℝ) (hρ : 0 < ρ) (Y_h : Submodule ℝ Y) [CompleteSpace Y_h] :
    H_Y →L[ℝ] H_Y :=
  (ι_Y.comp (Y_h.subtypeL.comp (galerkinStateSolution ι_Y D hD ρ hρ Y_h))) -
    ContinuousLinearMap.id ℝ H_Y

/-- Definitional unfolding of `galerkinTargetErrorOp`. -/
theorem galerkinTargetErrorOp_def (ι_Y : Y →L[ℝ] H_Y) (D : Y →L[ℝ] StrongDual ℝ Y)
    (hD : IsCoercive D) (ρ : ℝ) (hρ : 0 < ρ) (Y_h : Submodule ℝ Y) [CompleteSpace Y_h] :
    galerkinTargetErrorOp ι_Y D hD ρ hρ Y_h =
      (ι_Y.comp (Y_h.subtypeL.comp (galerkinStateSolution ι_Y D hD ρ hρ Y_h))) -
        ContinuousLinearMap.id ℝ H_Y := by
  rfl

/-- Evaluation formula for `galerkinTargetErrorOp`. -/
@[simp]
theorem galerkinTargetErrorOp_apply (ι_Y : Y →L[ℝ] H_Y) (D : Y →L[ℝ] StrongDual ℝ Y)
    (hD : IsCoercive D) (ρ : ℝ) (hρ : 0 < ρ) (Y_h : Submodule ℝ Y) [CompleteSpace Y_h]
    (yBar : H_Y) :
    galerkinTargetErrorOp ι_Y D hD ρ hρ Y_h yBar =
      ι_Y (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y) - yBar := by
  rfl

/-- Endpoint `s = 0` target error bound on `H_Y`:
`‖ι_Y y_{ρh} - yBar‖_{H_Y} ≤ 1 * h^(α * 0) * ‖yBar‖_{H_Y}`. -/
theorem targetError_interpolation_s_zero (ι_Y : Y →L[ℝ] H_Y)
    {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D)
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h] {h α : ℝ} (hh : 0 < h) (yBar : H_Y) :
    ‖ι_Y (galerkinStateSolution ι_Y D hD (h ^ (2 * α)) (Real.rpow_pos_of_pos hh _)
        Y_h yBar : Y) - yBar‖ ≤
      1 * h ^ (α * (0 : ℝ)) * ‖yBar‖ := by
  simpa only [mul_zero, Real.rpow_zero, mul_one, one_mul] using
    norm_galerkinStateSolution_sub_le_HY ι_Y hD (Real.rpow_pos_of_pos hh (2 * α)) Y_h yBar

variable [CompleteSpace Y]

/-- Discrete target error bound for `yBar = ι_Y yBar₀` and `ρ = h^(2α)`:
`‖ι_Y y_{ρh} - ι_Y yBar₀‖_{H_Y} ≤ (√(2 c₁² + 4 + 2 c₂²) + 1) * h^α * ‖yBar₀‖_D`. -/
theorem targetError_optimal_Y (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u)
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h] {h α c₁ c₂ : ℝ} (hh : 0 < h)
    {P_h : Y → Y} (hP_mem : ∀ y : Y, P_h y ∈ Y_h)
    (hP_H : ∀ y : Y, ‖ι_Y (y - P_h y)‖ ≤ c₁ * h ^ α * energyNorm D y)
    (hP_D : ∀ y : Y, energyNorm D (y - P_h y) ≤ c₂ * energyNorm D y) (yBar₀ : Y) :
    ‖ι_Y (galerkinStateSolution ι_Y D hD (h ^ (2 * α)) (Real.rpow_pos_of_pos hh _)
        Y_h (ι_Y yBar₀) : Y) - ι_Y yBar₀‖ ≤
      (Real.sqrt (2 * c₁ ^ 2 + 4 + 2 * c₂ ^ 2) + 1) * h ^ α * energyNorm D yBar₀ := by
  set ρ := h ^ (2 * α)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hh (2 * α)
  set y_ρ := stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀)
  set y_h : Y := (galerkinStateSolution ι_Y D hD ρ hρ Y_h (ι_Y yBar₀) : Y)
  have hgal := galerkinError_optimal_Y ι_Y hD hDsym Y_h hh hP_mem hP_H hP_D yBar₀
  have hgal_H_sq : ‖ι_Y (y_ρ - y_h)‖ ^ 2 ≤
      (Real.sqrt (2 * c₁ ^ 2 + 4 + 2 * c₂ ^ 2) * h ^ α * energyNorm D yBar₀) ^ 2 := by
    have hpen : 0 ≤ ρ * energyNorm D (y_ρ - y_h) ^ 2 := by positivity
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← rpow_two_mul_eq_sq hh]
    linarith
  have hgal_H : ‖ι_Y y_h - ι_Y y_ρ‖ ≤
      Real.sqrt (2 * c₁ ^ 2 + 4 + 2 * c₂ ^ 2) * h ^ α * energyNorm D yBar₀ := by
    have hle : ‖ι_Y (y_ρ - y_h)‖ ≤
        Real.sqrt (2 * c₁ ^ 2 + 4 + 2 * c₂ ^ 2) * h ^ α * energyNorm D yBar₀ := by
      have hrhs_nn : 0 ≤ Real.sqrt (2 * c₁ ^ 2 + 4 + 2 * c₂ ^ 2) * h ^ α * energyNorm D yBar₀ :=
        mul_nonneg (by positivity) (energyNorm_nonneg D yBar₀)
      nlinarith [norm_nonneg (ι_Y (y_ρ - y_h))]
    simpa only [map_sub, norm_sub_rev] using hle
  have hreg_H : ‖ι_Y y_ρ - ι_Y yBar₀‖ ≤ h ^ α * energyNorm D yBar₀ := by
    have h1 := norm_stateSolution_sub_le_sqrt_mul_energyNorm ι_Y hD hDsym hρ yBar₀
    rwa [sqrt_rpow_two_mul hh] at h1
  have htri : ‖ι_Y y_h - ι_Y yBar₀‖ ≤ ‖ι_Y y_h - ι_Y y_ρ‖ + ‖ι_Y y_ρ - ι_Y yBar₀‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  linarith

/-- High-regularity discrete target error bound for `D yBar₀ = ι_Y.gelfandDual wBar` and
`ρ = h^(2α)`:
`‖ι_Y y_{ρh} - ι_Y yBar₀‖_{H_Y} ≤ (√(2 c₃² + 4 + 2 c₄²) + 1) * h^(2α) * ‖wBar‖_{H_Y}`. -/
theorem targetError_optimal_of_gelfandDual (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u)
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h] {h α c₃ c₄ : ℝ} (hh : 0 < h)
    {P_h : Y → Y} (hP_mem : ∀ y : Y, P_h y ∈ Y_h)
    (hP_H2 : ∀ (y : Y) (w : H_Y), D y = ι_Y.gelfandDual w →
      ‖ι_Y (y - P_h y)‖ ≤ c₃ * h ^ (2 * α) * ‖w‖)
    (hP_D2 : ∀ (y : Y) (w : H_Y), D y = ι_Y.gelfandDual w →
      energyNorm D (y - P_h y) ≤ c₄ * h ^ α * ‖w‖)
    {yBar₀ : Y} {wBar : H_Y} (hw : D yBar₀ = ι_Y.gelfandDual wBar) :
    ‖ι_Y (galerkinStateSolution ι_Y D hD (h ^ (2 * α)) (Real.rpow_pos_of_pos hh _)
        Y_h (ι_Y yBar₀) : Y) - ι_Y yBar₀‖ ≤
      (Real.sqrt (2 * c₃ ^ 2 + 4 + 2 * c₄ ^ 2) + 1) * h ^ (2 * α) * ‖wBar‖ := by
  set ρ := h ^ (2 * α)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hh (2 * α)
  set y_ρ := stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀)
  set y_h : Y := (galerkinStateSolution ι_Y D hD ρ hρ Y_h (ι_Y yBar₀) : Y)
  have hgal := galerkinError_optimal_of_gelfandDual ι_Y hD hDsym Y_h hh
    hP_mem hP_H2 hP_D2 hw
  have hgal_H_sq : ‖ι_Y (y_ρ - y_h)‖ ^ 2 ≤
      (Real.sqrt (2 * c₃ ^ 2 + 4 + 2 * c₄ ^ 2) * h ^ (2 * α) * ‖wBar‖) ^ 2 := by
    have hpen : 0 ≤ ρ * energyNorm D (y_ρ - y_h) ^ 2 := by positivity
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← rpow_four_mul_eq_sq hh]
    linarith
  have hgal_H : ‖ι_Y y_h - ι_Y y_ρ‖ ≤
      Real.sqrt (2 * c₃ ^ 2 + 4 + 2 * c₄ ^ 2) * h ^ (2 * α) * ‖wBar‖ := by
    have hle : ‖ι_Y (y_ρ - y_h)‖ ≤
        Real.sqrt (2 * c₃ ^ 2 + 4 + 2 * c₄ ^ 2) * h ^ (2 * α) * ‖wBar‖ := by
      nlinarith [norm_nonneg (ι_Y (y_ρ - y_h)),
        show 0 ≤ Real.sqrt (2 * c₃ ^ 2 + 4 + 2 * c₄ ^ 2) * h ^ (2 * α) * ‖wBar‖ by positivity]
    simpa only [map_sub, norm_sub_rev] using hle
  have hreg_H := norm_stateSolution_sub_le_mul_norm_of_gelfandDual ι_Y hD hρ hw
  have htri : ‖ι_Y y_h - ι_Y yBar₀‖ ≤ ‖ι_Y y_h - ι_Y y_ρ‖ + ‖ι_Y y_ρ - ι_Y yBar₀‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  linarith

/-- Combined three-regime discrete target error bounds for `ρ = h^(2α)` with an explicit uniform
constant independent of `h`, `Y_h`, and the target. -/
theorem targetError_optimal_param (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u)
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h] {h α c₁ c₂ c₃ c₄ : ℝ} (hh : 0 < h)
    {P_h : Y → Y} (hP_mem : ∀ y : Y, P_h y ∈ Y_h)
    (hP_H : ∀ y : Y, ‖ι_Y (y - P_h y)‖ ≤ c₁ * h ^ α * energyNorm D y)
    (hP_D : ∀ y : Y, energyNorm D (y - P_h y) ≤ c₂ * energyNorm D y)
    (hP_H2 : ∀ (y : Y) (w : H_Y), D y = ι_Y.gelfandDual w →
      ‖ι_Y (y - P_h y)‖ ≤ c₃ * h ^ (2 * α) * ‖w‖)
    (hP_D2 : ∀ (y : Y) (w : H_Y), D y = ι_Y.gelfandDual w →
      energyNorm D (y - P_h y) ≤ c₄ * h ^ α * ‖w‖) :
    let c := max (Real.sqrt (2 * c₁ ^ 2 + 4 + 2 * c₂ ^ 2) + 1)
      (Real.sqrt (2 * c₃ ^ 2 + 4 + 2 * c₄ ^ 2) + 1)
    let hρ := Real.rpow_pos_of_pos hh (2 * α)
    (∀ yBar : H_Y,
      ‖ι_Y (galerkinStateSolution ι_Y D hD (h ^ (2 * α)) hρ Y_h yBar : Y) - yBar‖ ≤
        c * ‖yBar‖) ∧
    (∀ yBar₀ : Y,
      ‖ι_Y (galerkinStateSolution ι_Y D hD (h ^ (2 * α)) hρ Y_h (ι_Y yBar₀) : Y) - ι_Y yBar₀‖ ≤
        c * (h ^ α * energyNorm D yBar₀)) ∧
    (∀ (yBar₀ : Y) (wBar : H_Y), D yBar₀ = ι_Y.gelfandDual wBar →
      ‖ι_Y (galerkinStateSolution ι_Y D hD (h ^ (2 * α)) hρ Y_h (ι_Y yBar₀) : Y) - ι_Y yBar₀‖ ≤
        c * (h ^ (2 * α) * ‖wBar‖)) := by
  intro c hρ
  have hc_ge1 : (1 : ℝ) ≤ c := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (2 * c₁ ^ 2 + 4 + 2 * c₂ ^ 2) + 1 :=
      le_add_of_nonneg_left (Real.sqrt_nonneg _)
    exact h1.trans (le_max_left _ _)
  have hc_ge_Y : Real.sqrt (2 * c₁ ^ 2 + 4 + 2 * c₂ ^ 2) + 1 ≤ c := le_max_left _ _
  have hc_ge_reg : Real.sqrt (2 * c₃ ^ 2 + 4 + 2 * c₄ ^ 2) + 1 ≤ c := le_max_right _ _
  refine ⟨fun yBar ↦ ?_, fun yBar₀ ↦ ?_, fun yBar₀ wBar hw ↦ ?_⟩
  · calc
      ‖ι_Y (galerkinStateSolution ι_Y D hD (h ^ (2 * α)) hρ Y_h yBar : Y) - yBar‖ ≤ ‖yBar‖ :=
        norm_galerkinStateSolution_sub_le_HY ι_Y hD hρ Y_h yBar
      _ = 1 * ‖yBar‖ := (one_mul _).symm
      _ ≤ c * ‖yBar‖ := mul_le_mul_of_nonneg_right hc_ge1 (norm_nonneg _)
  · have h1 := targetError_optimal_Y ι_Y hD hDsym Y_h hh hP_mem hP_H hP_D yBar₀
    rw [mul_assoc] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hc_ge_Y
      (mul_nonneg (Real.rpow_nonneg hh.le α) (energyNorm_nonneg D yBar₀)))
  · have h1 := targetError_optimal_of_gelfandDual ι_Y hD hDsym Y_h hh
      hP_mem hP_H2 hP_D2 hw
    rw [mul_assoc] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hc_ge_reg (by positivity))

/-- Real-interpolation target error estimate for `s ∈ (0, 1)` and `q ∈ [1, ∞]` (in particular
`q = 2`, giving `[H_Y, Y]_{|s} = (H_Y, Y)_{s, 2}`): every target in
`(gelfandCouple ι_Y hι).KMethodSpace s q` satisfies an `O(h^(α s))` bound with explicit constant
independent of `h`, `Y_h`, and `u`. -/
theorem targetError_interpolation {ι_Y : Y →L[ℝ] H_Y} (hι : Function.Injective ι_Y)
    {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u)
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h] {h α c₁ c₂ : ℝ} (hh : 0 < h)
    {P_h : Y → Y} (hP_mem : ∀ y : Y, P_h y ∈ Y_h)
    (hP_H : ∀ y : Y, ‖ι_Y (y - P_h y)‖ ≤ c₁ * h ^ α * energyNorm D y)
    (hP_D : ∀ y : Y, energyNorm D (y - P_h y) ≤ c₂ * energyNorm D y)
    {s : ℝ} {q : ENNReal} [Fact (1 ≤ q)] (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (u : (gelfandCouple ι_Y hι).KMethodSpace s q) :
    ‖ι_Y (galerkinStateSolution ι_Y D hD (h ^ (2 * α)) (Real.rpow_pos_of_pos hh _) Y_h
        ((gelfandCouple ι_Y hι).sumSpaceEmbed
          (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u)) : Y) -
      (gelfandCouple ι_Y hι).sumSpaceEmbed
        (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u)‖ ≤
      (TauCeti.CompatibleCouple.kMethodConst s q).toReal⁻¹ *
        ((Real.sqrt (2 * c₁ ^ 2 + 4 + 2 * c₂ ^ 2) + 1) * Real.sqrt ‖D‖) ^ s *
        h ^ (α * s) * ‖u‖ := by
  set C₁ : ℝ := Real.sqrt (2 * c₁ ^ 2 + 4 + 2 * c₂ ^ 2) + 1
  set E := galerkinTargetErrorOp ι_Y D hD (h ^ (2 * α)) (Real.rpow_pos_of_pos hh _) Y_h
  set x := (gelfandCouple ι_Y hι).sumSpaceEmbed (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u)
  change ‖E x‖ ≤ _
  have h₀ : ∀ y : H_Y, ‖E y‖ ≤ 1 * ‖y‖ := fun y ↦ by
    rw [one_mul, galerkinTargetErrorOp_apply]
    exact norm_galerkinStateSolution_sub_le_HY ι_Y hD _ Y_h y
  have h₁ : ∀ y : Y, ‖E (ι_Y y)‖ ≤ (C₁ * Real.sqrt ‖D‖ * h ^ α) * ‖y‖ := fun y ↦ by
    rw [galerkinTargetErrorOp_apply]
    calc
      ‖ι_Y (galerkinStateSolution ι_Y D hD (h ^ (2 * α)) (Real.rpow_pos_of_pos hh _) Y_h
          (ι_Y y) : Y) - ι_Y y‖ ≤ C₁ * h ^ α * energyNorm D y :=
        targetError_optimal_Y ι_Y hD hDsym Y_h hh hP_mem hP_H hP_D y
      _ ≤ C₁ * h ^ α * (Real.sqrt ‖D‖ * ‖y‖) := by
        have hC₁ : 0 ≤ C₁ * h ^ α := by positivity
        exact mul_le_mul_of_nonneg_left (energyNorm_le_sqrt_opNorm_mul_norm D y) hC₁
      _ = (C₁ * Real.sqrt ‖D‖ * h ^ α) * ‖y‖ := by ring
  by_cases hD0 : ‖D‖ = 0
  · have hE_zero : ‖E x‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖E x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have h₁_eps : ∀ (ε : ℝ), 0 < ε → ∀ y : Y, ‖E (ι_Y y)‖ ≤ ε * ‖y‖ := fun ε hε y ↦ by
        have hy := h₁ y
        rw [hD0, Real.sqrt_zero, mul_zero, zero_mul, zero_mul] at hy
        exact hy.trans (mul_nonneg hε.le (norm_nonneg y))
      set K := (TauCeti.CompatibleCouple.kMethodConst s q).toReal⁻¹ * ‖u‖
      have hbound : ∀ ε : ℝ, 0 < ε → ‖E x‖ ≤ K * ε ^ s := fun ε hε ↦ by
        have hkm := norm_apply_sumSpaceEmbed_le_of_kMethod hι hs E one_pos hε h₀ (h₁_eps ε hε) u
        rw [Real.one_rpow, mul_one] at hkm
        calc
          ‖E x‖ ≤ (TauCeti.CompatibleCouple.kMethodConst s q).toReal⁻¹ * ε ^ s * ‖u‖ := hkm
          _ = K * ε ^ s := by ring
      have hK_nn : 0 ≤ K := mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (norm_nonneg u)
      by_cases hK0 : K = 0
      · have := hbound 1 one_pos
        rw [hK0, zero_mul] at this
        linarith
      · have hKpos : 0 < K := lt_of_le_of_ne hK_nn (Ne.symm hK0)
        set δ : ℝ := (‖E x‖ / (2 * K)) ^ s⁻¹
        have hδpos : 0 < δ := Real.rpow_pos_of_pos (div_pos hpos (by positivity)) _
        have hδpow : δ ^ s = ‖E x‖ / (2 * K) := by
          rw [← Real.rpow_mul (div_nonneg hpos.le (by positivity)),
            inv_mul_cancel₀ hs.1.ne', Real.rpow_one]
        have hle := hbound δ hδpos
        rw [hδpow] at hle
        have hcalc : K * (‖E x‖ / (2 * K)) = ‖E x‖ / 2 := by
          field_simp [hKpos.ne']
        linarith
    rw [hE_zero, hD0, Real.sqrt_zero, mul_zero, Real.zero_rpow hs.1.ne']
    simp
  · have hDpos : 0 < ‖D‖ := lt_of_le_of_ne (norm_nonneg D) (Ne.symm hD0)
    have hC₁_pos : 0 < C₁ := by positivity
    have hM₁ : 0 < C₁ * Real.sqrt ‖D‖ * h ^ α := by positivity
    have hkm := norm_apply_sumSpaceEmbed_le_of_kMethod hι hs E one_pos hM₁ h₀ h₁ u
    rw [Real.one_rpow, mul_one,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hh.le α),
      ← Real.rpow_mul hh.le] at hkm
    simpa only [mul_assoc] using hkm

/-- Endpoint `s = 1` target error bound on `Y`:
`‖ι_Y y_{ρh} - ι_Y yBar₀‖_{H_Y} ≤ (√(2 c₁² + 4 + 2 c₂²) + 1) * √‖D‖ * h^(α * 1) * ‖yBar₀‖_Y`. -/
theorem targetError_interpolation_s_one (ι_Y : Y →L[ℝ] H_Y)
    {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u)
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h] {h α c₁ c₂ : ℝ} (hh : 0 < h)
    {P_h : Y → Y} (hP_mem : ∀ y : Y, P_h y ∈ Y_h)
    (hP_H : ∀ y : Y, ‖ι_Y (y - P_h y)‖ ≤ c₁ * h ^ α * energyNorm D y)
    (hP_D : ∀ y : Y, energyNorm D (y - P_h y) ≤ c₂ * energyNorm D y) (yBar₀ : Y) :
    ‖ι_Y (galerkinStateSolution ι_Y D hD (h ^ (2 * α)) (Real.rpow_pos_of_pos hh _)
        Y_h (ι_Y yBar₀) : Y) - ι_Y yBar₀‖ ≤
      ((Real.sqrt (2 * c₁ ^ 2 + 4 + 2 * c₂ ^ 2) + 1) * Real.sqrt ‖D‖) *
        h ^ (α * (1 : ℝ)) * ‖yBar₀‖ := by
  rw [mul_one]
  calc
    ‖ι_Y (galerkinStateSolution ι_Y D hD (h ^ (2 * α)) (Real.rpow_pos_of_pos hh _)
        Y_h (ι_Y yBar₀) : Y) - ι_Y yBar₀‖ ≤
        (Real.sqrt (2 * c₁ ^ 2 + 4 + 2 * c₂ ^ 2) + 1) * h ^ α * energyNorm D yBar₀ :=
      targetError_optimal_Y ι_Y hD hDsym Y_h hh hP_mem hP_H hP_D yBar₀
    _ ≤ (Real.sqrt (2 * c₁ ^ 2 + 4 + 2 * c₂ ^ 2) + 1) * h ^ α * (Real.sqrt ‖D‖ * ‖yBar₀‖) := by
      have hpos : 0 ≤ (Real.sqrt (2 * c₁ ^ 2 + 4 + 2 * c₂ ^ 2) + 1) * h ^ α := by positivity
      exact mul_le_mul_of_nonneg_left (energyNorm_le_sqrt_opNorm_mul_norm D yBar₀) hpos
    _ = ((Real.sqrt (2 * c₁ ^ 2 + 4 + 2 * c₂ ^ 2) + 1) * Real.sqrt ‖D‖) * h ^ α * ‖yBar₀‖ := by
      ring

/-- Combined interpolation target error bounds across `s ∈ [0, 1]`: endpoint bounds at `s = 0`
(`H_Y`) and `s = 1` (`Y`) together with the Hilbert real-interpolation bound on
`(gelfandCouple ι_Y hι).KMethodSpace s 2` for `s ∈ (0, 1)`. -/
theorem targetError_interpolation_Icc {ι_Y : Y →L[ℝ] H_Y} (hι : Function.Injective ι_Y)
    {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u)
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h] {h α c₁ c₂ : ℝ} (hh : 0 < h)
    {P_h : Y → Y} (hP_mem : ∀ y : Y, P_h y ∈ Y_h)
    (hP_H : ∀ y : Y, ‖ι_Y (y - P_h y)‖ ≤ c₁ * h ^ α * energyNorm D y)
    (hP_D : ∀ y : Y, energyNorm D (y - P_h y) ≤ c₂ * energyNorm D y) :
    (∀ yBar : H_Y,
      ‖ι_Y (galerkinStateSolution ι_Y D hD (h ^ (2 * α)) (Real.rpow_pos_of_pos hh _)
          Y_h yBar : Y) - yBar‖ ≤ 1 * h ^ (α * (0 : ℝ)) * ‖yBar‖) ∧
    (∀ {s : ℝ} (_ : s ∈ Set.Ioo (0 : ℝ) 1) (u : (gelfandCouple ι_Y hι).KMethodSpace s 2),
      ‖ι_Y (galerkinStateSolution ι_Y D hD (h ^ (2 * α)) (Real.rpow_pos_of_pos hh _) Y_h
          ((gelfandCouple ι_Y hι).sumSpaceEmbed
            (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u)) : Y) -
        (gelfandCouple ι_Y hι).sumSpaceEmbed
          (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u)‖ ≤
        (TauCeti.CompatibleCouple.kMethodConst s 2).toReal⁻¹ *
          ((Real.sqrt (2 * c₁ ^ 2 + 4 + 2 * c₂ ^ 2) + 1) * Real.sqrt ‖D‖) ^ s *
          h ^ (α * s) * ‖u‖) ∧
    (∀ yBar₀ : Y,
      ‖ι_Y (galerkinStateSolution ι_Y D hD (h ^ (2 * α)) (Real.rpow_pos_of_pos hh _)
          Y_h (ι_Y yBar₀) : Y) - ι_Y yBar₀‖ ≤
        ((Real.sqrt (2 * c₁ ^ 2 + 4 + 2 * c₂ ^ 2) + 1) * Real.sqrt ‖D‖) *
          h ^ (α * (1 : ℝ)) * ‖yBar₀‖) :=
  ⟨targetError_interpolation_s_zero ι_Y hD Y_h hh,
    fun hs u ↦ targetError_interpolation hι hD hDsym Y_h hh hP_mem hP_H hP_D hs u,
    targetError_interpolation_s_one ι_Y hD hDsym Y_h hh hP_mem hP_H hP_D⟩

end Theorem1

end Papers.arxiv_2505_19062
