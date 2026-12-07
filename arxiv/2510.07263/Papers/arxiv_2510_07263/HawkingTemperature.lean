module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Bagchi, Sauvik Sen,
   "Painlevé-Gullstrand coordinates for Kiselev black holes", arXiv:2510.07263,
   https://arxiv.org/abs/2510.07263. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Bijan Bagchi and Sauvik Sen, "Painlevé-Gullstrand coordinates for Kiselev black holes",
arXiv:2510.07263v2, https://arxiv.org/abs/2510.07263
(J. Theor. Exp. Appl. Phys. 2(3), 01-14, 2026).
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, theorems, and proofs translated and formalized in Lean 4;
no endorsement by or affiliation with the original authors or copyright holders is implied.
See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2510_07263.KiselevDust
public import Papers.arxiv_2510_07263.KiselevRadiation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Hawking Temperature of Charged Kiselev Black Holes (`arXiv:2510.07263v2`)

Formalization of the Hawking temperature thermodynamics in Section 3 and Section 4 of Bijan Bagchi
and Sauvik Sen, *"Painlevé-Gullstrand coordinates for Kiselev black holes"* (`arXiv:2510.07263v2`,
https://arxiv.org/abs/2510.07263), covering the radiation ($\omega = 1/3$) and dust ($\omega = 0$)
charged Kiselev black hole sectors:

- **Surface-gravity formula & closed forms**: `hawkingTemp`, `kiselevRadHawkingTemp`,
  `kiselevDustHawkingTemp`, `hawkingTemp_kiselevRadLapse`, `hawkingTemp_kiselevDustLapse`,
  `kiselevRadHawkingTemp_eq_div`, `kiselevDustHawkingTemp_eq_div`,
  `kiselevDustHawkingTemp_eq_div_sum`, Reissner–Nordström ($\alpha = 0$) agreement, and
  Schwarzschild $1/(8\pi M)$ reductions.
- **Positivity, extremality, remnant masses & radiation erratum**: `kiselevRadHawkingTemp_pos`,
  `kiselevDustHawkingTemp_pos`, `kiselevRadHawkingTemp_eq_zero_iff`,
  `kiselevDustHawkingTemp_eq_zero_iff`, `kiselevRadExtremalMass`, `kiselevDustExtremalMass`, and
  counterexamples refuting both directions of the printed condition $M = Q^2 - \alpha$.
- **Mass variation & large-mass decay**: `kiselevRadPeakMass`, `kiselevRadPeakHawkingTemp`,
  `kiselevDustPeakMass`, `kiselevDustPeakHawkingTemp`, unimodal `StrictMonoOn`/`StrictAntiOn`
  profiles, $M \to \infty$ vanishing, $\alpha$-monotonicity of the radiation peak, and exact
  $3\times$ benchmark ratio at $Q = 3/4, \alpha = 1/2$ vs $\alpha = 0$.
- **Charge & quintessence variation**: Reissner–Nordström peak at $Q = 0$, valley dip at $Q = 0$
  and maxima $1/(8\pi M)$ at $Q = \pm\sqrt{\alpha}$ for $\alpha > 0$, $\alpha \to \infty$
  vanishing, and universal dust peak $1/(4\pi(2M + \alpha))$ at $Q = 0$.

All declarations live strictly inside `namespace Papers.«arxiv-2510.07263»` under standard Lean
axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_07263

/-! ### 1. General Hawking Temperature, Closed Forms, and Single-Fraction Reductions -/

/-- Hawking temperature `T_H = f'(r₊) / (4π)` of a static lapse function `f` at outer horizon
`rPlus`. -/
def hawkingTemp (f : ℝ → ℝ) (rPlus : ℝ) : ℝ :=
  deriv f rPlus / (4 * Real.pi)

/-- Definitional unfolding of `hawkingTemp`. -/
theorem hawkingTemp_def (f : ℝ → ℝ) (rPlus : ℝ) :
    hawkingTemp f rPlus = deriv f rPlus / (4 * Real.pi) := rfl

/-- Closed-form Hawking temperature of the radiation-dominated (`ω = 1 / 3`) charged Kiselev black
hole. -/
def kiselevRadHawkingTemp (M Q α : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    (M / (M + Real.sqrt (M ^ 2 - (Q ^ 2 - α))) ^ 2 -
      (Q ^ 2 - α) / (M + Real.sqrt (M ^ 2 - (Q ^ 2 - α))) ^ 3)

/-- Definitional unfolding of `kiselevRadHawkingTemp`. -/
theorem kiselevRadHawkingTemp_def (M Q α : ℝ) :
    kiselevRadHawkingTemp M Q α =
      (1 / (2 * Real.pi)) *
        (M / (M + Real.sqrt (M ^ 2 - (Q ^ 2 - α))) ^ 2 -
          (Q ^ 2 - α) / (M + Real.sqrt (M ^ 2 - (Q ^ 2 - α))) ^ 3) := rfl

/-- Closed-form Hawking temperature of the dust-dominated (`ω = 0`) charged Kiselev black hole. -/
def kiselevDustHawkingTemp (M Q α : ℝ) : ℝ :=
  (1 / Real.pi) *
    ((2 * M + α) / ((2 * M + α) + Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2)) ^ 2 -
      4 * Q ^ 2 / ((2 * M + α) + Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2)) ^ 3)

/-- Definitional unfolding of `kiselevDustHawkingTemp`. -/
theorem kiselevDustHawkingTemp_def (M Q α : ℝ) :
    kiselevDustHawkingTemp M Q α =
      (1 / Real.pi) *
        ((2 * M + α) / ((2 * M + α) + Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2)) ^ 2 -
          4 * Q ^ 2 / ((2 * M + α) + Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2)) ^ 3) := rfl

/-- Charge-sign invariance of `kiselevRadHawkingTemp`. -/
@[simp, grind =]
theorem kiselevRadHawkingTemp_neg_charge (M Q α : ℝ) :
    kiselevRadHawkingTemp M (-Q) α = kiselevRadHawkingTemp M Q α := by
  rw [kiselevRadHawkingTemp_def, kiselevRadHawkingTemp_def, neg_sq]

/-- Charge-sign invariance of `kiselevDustHawkingTemp`. -/
@[simp, grind =]
theorem kiselevDustHawkingTemp_neg_charge (M Q α : ℝ) :
    kiselevDustHawkingTemp M (-Q) α = kiselevDustHawkingTemp M Q α := by
  rw [kiselevDustHawkingTemp_def, kiselevDustHawkingTemp_def, neg_sq]

/-- Radial derivative of `kiselevRadLapse M Q α` at any `r ≠ 0`. -/
private theorem hasDerivAt_kiselevRadLapse_aux {M Q α r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (kiselevRadLapse M Q α) (2 * M / r ^ 2 - 2 * (Q ^ 2 - α) / r ^ 3) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) - 2 * M * x⁻¹) (0 - 2 * M * (-(r ^ 2)⁻¹)) r :=
    (hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_inv hr).const_mul (2 * M))
  have h2 : HasDerivAt (fun x : ℝ ↦ (Q ^ 2 - α) * (x ^ 2)⁻¹)
      ((Q ^ 2 - α) * (-(2 * r ^ (2 - 1)) / (r ^ 2) ^ 2)) r :=
    ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul (Q ^ 2 - α)
  have h3 := h1.add h2
  have hfun : ((fun x : ℝ ↦ (1 : ℝ) - 2 * M * x⁻¹) +
      fun x : ℝ ↦ (Q ^ 2 - α) * (x ^ 2)⁻¹) = kiselevRadLapse M Q α := by
    ext x; dsimp only [Pi.add_apply]; rw [kiselevRadLapse_def]; ring
  have hval : (0 - 2 * M * -(r ^ 2)⁻¹) + (Q ^ 2 - α) * (-(2 * r ^ (2 - 1)) / (r ^ 2) ^ 2) =
      2 * M / r ^ 2 - 2 * (Q ^ 2 - α) / r ^ 3 := by field_simp; ring
  rwa [hfun, hval] at h3

/-- Radial derivative of `kiselevDustLapse M Q α` at any `r ≠ 0`. -/
private theorem hasDerivAt_kiselevDustLapse_aux {M Q α r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (kiselevDustLapse M Q α) ((2 * M + α) / r ^ 2 - 2 * Q ^ 2 / r ^ 3) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) - (2 * M + α) * x⁻¹)
      (0 - (2 * M + α) * (-(r ^ 2)⁻¹)) r :=
    (hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_inv hr).const_mul (2 * M + α))
  have h2 : HasDerivAt (fun x : ℝ ↦ Q ^ 2 * (x ^ 2)⁻¹)
      (Q ^ 2 * (-(2 * r ^ (2 - 1)) / (r ^ 2) ^ 2)) r :=
    ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul (Q ^ 2)
  have h3 := h1.add h2
  have hfun : ((fun x : ℝ ↦ (1 : ℝ) - (2 * M + α) * x⁻¹) +
      fun x : ℝ ↦ Q ^ 2 * (x ^ 2)⁻¹) = kiselevDustLapse M Q α := by
    ext x; dsimp only [Pi.add_apply]; rw [kiselevDustLapse_def]; ring
  have hval : (0 - (2 * M + α) * -(r ^ 2)⁻¹) + Q ^ 2 * (-(2 * r ^ (2 - 1)) / (r ^ 2) ^ 2) =
      (2 * M + α) / r ^ 2 - 2 * Q ^ 2 / r ^ 3 := by field_simp; ring
  rwa [hfun, hval] at h3

/-- Evaluating `hawkingTemp` on `kiselevRadLapse` at `kiselevRadOuterHorizon` yields
`kiselevRadHawkingTemp`. -/
theorem hawkingTemp_kiselevRadLapse {M Q α : ℝ} (hr : kiselevRadOuterHorizon M Q α ≠ 0) :
    hawkingTemp (kiselevRadLapse M Q α) (kiselevRadOuterHorizon M Q α) =
      kiselevRadHawkingTemp M Q α := by
  rw [hawkingTemp_def, (hasDerivAt_kiselevRadLapse_aux hr).deriv, kiselevRadHawkingTemp_def,
    kiselevRadOuterHorizon_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-- Evaluating `hawkingTemp` on `kiselevDustLapse` at `kiselevDustOuterHorizon` yields
`kiselevDustHawkingTemp`. -/
theorem hawkingTemp_kiselevDustLapse {M Q α : ℝ} (hr : kiselevDustOuterHorizon M Q α ≠ 0) :
    hawkingTemp (kiselevDustLapse M Q α) (kiselevDustOuterHorizon M Q α) =
      kiselevDustHawkingTemp M Q α := by
  rw [hawkingTemp_def, (hasDerivAt_kiselevDustLapse_aux hr).deriv, kiselevDustHawkingTemp_def,
    kiselevDustOuterHorizon_def]
  have h2r : (2 * M + α) + Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2) ≠ 0 := by
    rw [kiselevDustOuterHorizon_def] at hr; exact fun h ↦ hr (by rw [h, zero_div])
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-- Single-fraction formula for `kiselevRadHawkingTemp` when `0 ≤ M^2 - (Q^2 - α)` and `r₊ ≠ 0`. -/
theorem kiselevRadHawkingTemp_eq_div {M Q α : ℝ}
    (hΔ : 0 ≤ M ^ 2 - (Q ^ 2 - α)) (hr : kiselevRadOuterHorizon M Q α ≠ 0) :
    kiselevRadHawkingTemp M Q α =
      Real.sqrt (M ^ 2 - (Q ^ 2 - α)) / (2 * Real.pi * kiselevRadOuterHorizon M Q α ^ 2) := by
  rw [kiselevRadHawkingTemp_def, ← kiselevRadOuterHorizon_def]
  set s : ℝ := Real.sqrt (M ^ 2 - (Q ^ 2 - α))
  set r : ℝ := kiselevRadOuterHorizon M Q α
  have hr_def : r = M + s := kiselevRadOuterHorizon_def M Q α
  have hs_sq : s ^ 2 = M ^ 2 - (Q ^ 2 - α) := Real.sq_sqrt hΔ
  have hnum : M * r - (Q ^ 2 - α) = r * s := by rw [hr_def]; nlinarith
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; linarith

/-- Single-fraction formula for `kiselevDustHawkingTemp` in terms of
`(2M + α) + √((2M + α)^2 - 4Q^2)`. -/
theorem kiselevDustHawkingTemp_eq_div_sum {M Q α : ℝ}
    (hΔ : 0 ≤ (2 * M + α) ^ 2 - 4 * Q ^ 2) (hr : kiselevDustOuterHorizon M Q α ≠ 0) :
    kiselevDustHawkingTemp M Q α =
      Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2) /
        (Real.pi * ((2 * M + α) + Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2)) ^ 2) := by
  rw [kiselevDustHawkingTemp_def]
  set B : ℝ := 2 * M + α
  set s : ℝ := Real.sqrt (B ^ 2 - 4 * Q ^ 2)
  set D : ℝ := B + s
  have hD : D ≠ 0 := by
    rw [kiselevDustOuterHorizon_def] at hr
    exact fun h ↦ hr (by change D / 2 = 0; rw [h, zero_div])
  have hs_sq : s ^ 2 = B ^ 2 - 4 * Q ^ 2 := Real.sq_sqrt hΔ
  have hnum : B * D - 4 * Q ^ 2 = D * s := by
    change B * (B + s) - 4 * Q ^ 2 = (B + s) * s; nlinarith
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; exact hnum

/-- Single-fraction formula for `kiselevDustHawkingTemp` in terms of `kiselevDustOuterHorizon`. -/
theorem kiselevDustHawkingTemp_eq_div {M Q α : ℝ}
    (hΔ : 0 ≤ (2 * M + α) ^ 2 - 4 * Q ^ 2) (hr : kiselevDustOuterHorizon M Q α ≠ 0) :
    kiselevDustHawkingTemp M Q α =
      Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2) /
        (4 * Real.pi * kiselevDustOuterHorizon M Q α ^ 2) := by
  rw [kiselevDustHawkingTemp_eq_div_sum hΔ hr, kiselevDustOuterHorizon_def]
  have hD : (2 * M + α) + Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2) ≠ 0 := by
    rw [kiselevDustOuterHorizon_def] at hr; exact fun h ↦ hr (by rw [h, zero_div])
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-- Reissner–Nordström (`α = 0`) reduction of `kiselevRadHawkingTemp`. -/
@[simp, grind =]
theorem kiselevRadHawkingTemp_zero_alpha (M Q : ℝ) :
    kiselevRadHawkingTemp M Q 0 =
      (1 / (2 * Real.pi)) *
        (M / (M + Real.sqrt (M ^ 2 - Q ^ 2)) ^ 2 -
          Q ^ 2 / (M + Real.sqrt (M ^ 2 - Q ^ 2)) ^ 3) := by
  rw [kiselevRadHawkingTemp_def, sub_zero]

/-- Reissner–Nordström (`α = 0`) reduction of `kiselevDustHawkingTemp`. -/
@[simp, grind =]
theorem kiselevDustHawkingTemp_zero_alpha (M Q : ℝ) :
    kiselevDustHawkingTemp M Q 0 =
      (1 / (2 * Real.pi)) *
        (M / (M + Real.sqrt (M ^ 2 - Q ^ 2)) ^ 2 -
          Q ^ 2 / (M + Real.sqrt (M ^ 2 - Q ^ 2)) ^ 3) := by
  rw [kiselevDustHawkingTemp_def]
  have h4 : (2 * M + 0) ^ 2 - 4 * Q ^ 2 = 4 * (M ^ 2 - Q ^ 2) := by ring
  have hsqrt : Real.sqrt (4 * (M ^ 2 - Q ^ 2)) = 2 * Real.sqrt (M ^ 2 - Q ^ 2) := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4, hsqrt]
  set r : ℝ := M + Real.sqrt (M ^ 2 - Q ^ 2)
  rw [show (2 * M + 0) + 2 * Real.sqrt (M ^ 2 - Q ^ 2) = 2 * r by ring]
  by_cases hr : r = 0
  · simp [hr]
  · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp; ring

/-- Radiation and dust Hawking temperatures coincide in the Reissner–Nordström limit `α = 0`. -/
theorem kiselevDustHawkingTemp_zero_alpha_eq_rad (M Q : ℝ) :
    kiselevDustHawkingTemp M Q 0 = kiselevRadHawkingTemp M Q 0 := by
  rw [kiselevDustHawkingTemp_zero_alpha, kiselevRadHawkingTemp_zero_alpha]

/-- Schwarzschild limit `T_H = 1 / (8πM)` of `kiselevRadHawkingTemp` for `0 < M`. -/
theorem kiselevRadHawkingTemp_schwarzschild {M : ℝ} (hM : 0 < M) :
    kiselevRadHawkingTemp M 0 0 = 1 / (8 * Real.pi * M) := by
  rw [kiselevRadHawkingTemp_zero_alpha, show M ^ 2 - (0 : ℝ) ^ 2 = M ^ 2 by ring,
    Real.sqrt_sq hM.le]
  have hMne : M ≠ 0 := hM.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-- Schwarzschild limit `T_H = 1 / (8πM)` of `kiselevDustHawkingTemp` for `0 < M`. -/
theorem kiselevDustHawkingTemp_schwarzschild {M : ℝ} (hM : 0 < M) :
    kiselevDustHawkingTemp M 0 0 = 1 / (8 * Real.pi * M) := by
  rw [kiselevDustHawkingTemp_zero_alpha_eq_rad, kiselevRadHawkingTemp_schwarzschild hM]

/-! ### 2. Positivity, Extremality (`T_H = 0`), Remnant Masses, and Extremal Erratum -/

/-- Strict positivity of `kiselevRadHawkingTemp` when `0 < M` and `Q^2 - α < M^2`. -/
theorem kiselevRadHawkingTemp_pos {M Q α : ℝ} (hM : 0 < M) (hΔ : Q ^ 2 - α < M ^ 2) :
    0 < kiselevRadHawkingTemp M Q α := by
  have hr : 0 < kiselevRadOuterHorizon M Q α := kiselevRadOuterHorizon_pos hM
  rw [kiselevRadHawkingTemp_eq_div (sub_pos.mpr hΔ).le hr.ne']
  exact div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hΔ))
    (mul_pos (mul_pos zero_lt_two Real.pi_pos) (sq_pos_of_pos hr))

/-- Nonnegativity of `kiselevRadHawkingTemp` when `0 < M` and `Q^2 - α ≤ M^2`. -/
theorem kiselevRadHawkingTemp_nonneg {M Q α : ℝ} (hM : 0 < M) (hΔ : Q ^ 2 - α ≤ M ^ 2) :
    0 ≤ kiselevRadHawkingTemp M Q α := by
  have hr : 0 < kiselevRadOuterHorizon M Q α := kiselevRadOuterHorizon_pos hM
  rw [kiselevRadHawkingTemp_eq_div (sub_nonneg.mpr hΔ) hr.ne']
  exact div_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (sq_nonneg _))

/-- Strict positivity of `kiselevDustHawkingTemp` when `0 < 2M + α` and `4Q^2 < (2M + α)^2`. -/
theorem kiselevDustHawkingTemp_pos {M Q α : ℝ}
    (hB : 0 < 2 * M + α) (hΔ : 4 * Q ^ 2 < (2 * M + α) ^ 2) :
    0 < kiselevDustHawkingTemp M Q α := by
  have hr : 0 < kiselevDustOuterHorizon M Q α := kiselevDustOuterHorizon_pos hB
  rw [kiselevDustHawkingTemp_eq_div (sub_pos.mpr hΔ).le hr.ne']
  exact div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hΔ))
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) (sq_pos_of_pos hr))

/-- Nonnegativity of `kiselevDustHawkingTemp` when `0 < 2M + α` and `4Q^2 ≤ (2M + α)^2`. -/
theorem kiselevDustHawkingTemp_nonneg {M Q α : ℝ}
    (hB : 0 < 2 * M + α) (hΔ : 4 * Q ^ 2 ≤ (2 * M + α) ^ 2) :
    0 ≤ kiselevDustHawkingTemp M Q α := by
  have hr : 0 < kiselevDustOuterHorizon M Q α := kiselevDustOuterHorizon_pos hB
  rw [kiselevDustHawkingTemp_eq_div (sub_nonneg.mpr hΔ) hr.ne']
  exact div_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (sq_nonneg _))

/-- Extremal vanishing criterion `kiselevRadHawkingTemp M Q α = 0 ↔ M^2 = Q^2 - α` for `0 < M` and
`Q^2 - α ≤ M^2`. -/
theorem kiselevRadHawkingTemp_eq_zero_iff {M Q α : ℝ}
    (hM : 0 < M) (hΔ : Q ^ 2 - α ≤ M ^ 2) :
    kiselevRadHawkingTemp M Q α = 0 ↔ M ^ 2 = Q ^ 2 - α := by
  have hr : 0 < kiselevRadOuterHorizon M Q α := kiselevRadOuterHorizon_pos hM
  have hden : 2 * Real.pi * kiselevRadOuterHorizon M Q α ^ 2 ≠ 0 :=
    (mul_pos (mul_pos zero_lt_two Real.pi_pos) (sq_pos_of_pos hr)).ne'
  rw [kiselevRadHawkingTemp_eq_div (sub_nonneg.mpr hΔ) hr.ne', div_eq_zero_iff,
    or_iff_left hden, Real.sqrt_eq_zero (sub_nonneg.mpr hΔ), sub_eq_zero]

/-- Extremal vanishing criterion `kiselevDustHawkingTemp M Q α = 0 ↔ (2M + α)^2 = 4Q^2` for
`0 < 2M + α` and `4Q^2 ≤ (2M + α)^2`. -/
theorem kiselevDustHawkingTemp_eq_zero_iff {M Q α : ℝ}
    (hB : 0 < 2 * M + α) (hΔ : 4 * Q ^ 2 ≤ (2 * M + α) ^ 2) :
    kiselevDustHawkingTemp M Q α = 0 ↔ (2 * M + α) ^ 2 = 4 * Q ^ 2 := by
  have hr : 0 < kiselevDustOuterHorizon M Q α := kiselevDustOuterHorizon_pos hB
  have hden : 4 * Real.pi * kiselevDustOuterHorizon M Q α ^ 2 ≠ 0 :=
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) (sq_pos_of_pos hr)).ne'
  rw [kiselevDustHawkingTemp_eq_div (sub_nonneg.mpr hΔ) hr.ne', div_eq_zero_iff,
    or_iff_left hden, Real.sqrt_eq_zero (sub_nonneg.mpr hΔ), sub_eq_zero]

/-- Extremal remnant mass `M_ext = √(Q^2 - α)` of the radiation-dominated Kiselev black hole. -/
def kiselevRadExtremalMass (Q α : ℝ) : ℝ :=
  Real.sqrt (Q ^ 2 - α)

/-- Definitional unfolding of `kiselevRadExtremalMass`. -/
theorem kiselevRadExtremalMass_def (Q α : ℝ) :
    kiselevRadExtremalMass Q α = Real.sqrt (Q ^ 2 - α) := rfl

/-- Positivity of `kiselevRadExtremalMass Q α` when `α < Q^2`. -/
theorem kiselevRadExtremalMass_pos {Q α : ℝ} (hα : α < Q ^ 2) :
    0 < kiselevRadExtremalMass Q α :=
  Real.sqrt_pos.mpr (sub_pos.mpr hα)

/-- Strict decrease of `kiselevRadExtremalMass Q α` with respect to `α` on `Set.Iic (Q^2)`. -/
theorem strictAntiOn_kiselevRadExtremalMass (Q : ℝ) :
    StrictAntiOn (kiselevRadExtremalMass Q) (Set.Iic (Q ^ 2)) := by
  intro α₁ _ α₂ hα₂ hlt
  rw [kiselevRadExtremalMass_def, kiselevRadExtremalMass_def]
  exact Real.sqrt_lt_sqrt (sub_nonneg.mpr hα₂) (by linarith)

/-- Vanishing of `kiselevRadHawkingTemp` at `kiselevRadExtremalMass Q α` when `α < Q^2`. -/
theorem kiselevRadHawkingTemp_extremalMass {Q α : ℝ} (hα : α < Q ^ 2) :
    kiselevRadHawkingTemp (kiselevRadExtremalMass Q α) Q α = 0 := by
  have hM : 0 < kiselevRadExtremalMass Q α := kiselevRadExtremalMass_pos hα
  have hsq : kiselevRadExtremalMass Q α ^ 2 = Q ^ 2 - α :=
    Real.sq_sqrt (sub_pos.mpr hα).le
  exact (kiselevRadHawkingTemp_eq_zero_iff hM hsq.ge).mpr hsq

/-- Extremal remnant mass `M_ext = |Q| - α / 2` of the dust-dominated Kiselev black hole. -/
def kiselevDustExtremalMass (Q α : ℝ) : ℝ :=
  |Q| - α / 2

/-- Definitional unfolding of `kiselevDustExtremalMass`. -/
theorem kiselevDustExtremalMass_def (Q α : ℝ) :
    kiselevDustExtremalMass Q α = |Q| - α / 2 := rfl

/-- Positivity of `kiselevDustExtremalMass Q α` when `α < 2|Q|`. -/
theorem kiselevDustExtremalMass_pos {Q α : ℝ} (hα : α < 2 * |Q|) :
    0 < kiselevDustExtremalMass Q α := by
  rw [kiselevDustExtremalMass_def]; linarith

/-- Strict decrease of `kiselevDustExtremalMass Q α` with respect to `α`. -/
theorem strictAnti_kiselevDustExtremalMass (Q : ℝ) :
    StrictAnti (kiselevDustExtremalMass Q) := by
  intro α₁ α₂ hlt; rw [kiselevDustExtremalMass_def, kiselevDustExtremalMass_def]; linarith

/-- Vanishing of `kiselevDustHawkingTemp` at `kiselevDustExtremalMass Q α` when `Q ≠ 0`. -/
theorem kiselevDustHawkingTemp_extremalMass {Q : ℝ} (hQ : Q ≠ 0) (α : ℝ) :
    kiselevDustHawkingTemp (kiselevDustExtremalMass Q α) Q α = 0 := by
  have hB : 0 < 2 * kiselevDustExtremalMass Q α + α := by
    rw [kiselevDustExtremalMass_def]; linarith [abs_pos.mpr hQ]
  have hsq : (2 * kiselevDustExtremalMass Q α + α) ^ 2 = 4 * Q ^ 2 := by
    rw [kiselevDustExtremalMass_def]; linear_combination 4 * sq_abs Q
  exact (kiselevDustHawkingTemp_eq_zero_iff hB hsq.ge).mpr hsq

/-- Counterexample `(M, Q, α) = (2, 2, 2)` showing `M = Q^2 - α` does not make `T_H^rad = 0`. -/
theorem erratum_rad_extremal_temp_counterexample_nonzero :
    (0 : ℝ) < 2 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 2 ∧
      (2 : ℝ) ^ 2 - 2 ≤ 2 ^ 2 ∧ (2 : ℝ) = 2 ^ 2 - 2 ∧
      0 < kiselevRadHawkingTemp 2 2 2 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    kiselevRadHawkingTemp_pos (by norm_num) (by norm_num)⟩

/-- Counterexample `(M, Q, α) = (1 / 2, 1, 3 / 4)` showing `T_H^rad = 0` does not imply
`M = Q^2 - α`. -/
theorem erratum_rad_extremal_temp_counterexample_zero :
    (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 3 / 4 ∧
      (1 : ℝ) ^ 2 - 3 / 4 ≤ (1 / 2) ^ 2 ∧
      kiselevRadHawkingTemp (1 / 2) 1 (3 / 4) = 0 ∧
      (1 / 2 : ℝ) ≠ 1 ^ 2 - 3 / 4 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    (kiselevRadHawkingTemp_eq_zero_iff (by norm_num) (by norm_num)).mpr (by norm_num), by norm_num⟩

/-- Negation of sufficiency of `M = Q^2 - α` for `kiselevRadHawkingTemp M Q α = 0`. -/
theorem erratum_rad_extremal_temp_not_sufficient :
    ¬ (∀ M Q α : ℝ, 0 < M → 0 < Q → 0 < α → Q ^ 2 - α ≤ M ^ 2 →
      M = Q ^ 2 - α → kiselevRadHawkingTemp M Q α = 0) := by
  intro h
  obtain ⟨hM, hQ, hα, hΔ, heq, hpos⟩ := erratum_rad_extremal_temp_counterexample_nonzero
  exact hpos.ne' (h 2 2 2 hM hQ hα hΔ heq)

/-- Negation of necessity of `M = Q^2 - α` for `kiselevRadHawkingTemp M Q α = 0`. -/
theorem erratum_rad_extremal_temp_not_necessary :
    ¬ (∀ M Q α : ℝ, 0 < M → 0 < Q → 0 < α → Q ^ 2 - α ≤ M ^ 2 →
      kiselevRadHawkingTemp M Q α = 0 → M = Q ^ 2 - α) := by
  intro h
  obtain ⟨hM, hQ, hα, hΔ, hzero, hne⟩ := erratum_rad_extremal_temp_counterexample_zero
  exact hne (h (1 / 2) 1 (3 / 4) hM hQ hα hΔ hzero)

/-! ### 3. Variation with Mass `M`, Peak Temperature, and Asymptotic Vanishing -/

private def massTempKernel (c x : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 - c ^ 2) / (x + Real.sqrt (x ^ 2 - c ^ 2)) ^ 2

private theorem massTempKernel_eq_rational {c x : ℝ} (hc : 0 < c) (hx : c ≤ x) :
    massTempKernel c x =
      ((x + Real.sqrt (x ^ 2 - c ^ 2)) ^ 2 - c ^ 2) /
        (2 * (x + Real.sqrt (x ^ 2 - c ^ 2)) ^ 3) := by
  rw [massTempKernel]
  set s : ℝ := Real.sqrt (x ^ 2 - c ^ 2)
  set t : ℝ := x + s
  have hs_sq : s ^ 2 = x ^ 2 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  have ht_pos : 0 < t := by change 0 < x + s; linarith [Real.sqrt_nonneg (x ^ 2 - c ^ 2)]
  have hnum : t ^ 2 - c ^ 2 = 2 * s * t := by
    change (x + s) ^ 2 - c ^ 2 = 2 * s * (x + s); nlinarith
  have ht_ne : t ≠ 0 := ht_pos.ne'
  field_simp; linarith

private theorem sqrt_three_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

private theorem le_peak_arg {c : ℝ} (hc : 0 < c) : c ≤ 2 * c / Real.sqrt 3 := by
  have hs3_lt : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [le_div_iff₀ sqrt_three_pos]; nlinarith

private theorem param_at_peak {c : ℝ} (hc : 0 < c) :
    2 * c / Real.sqrt 3 + Real.sqrt ((2 * c / Real.sqrt 3) ^ 2 - c ^ 2) = Real.sqrt 3 * c := by
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrad : (2 * c / Real.sqrt 3) ^ 2 - c ^ 2 = (c / Real.sqrt 3) ^ 2 := by
    field_simp [sqrt_three_pos.ne']; nlinarith
  rw [hrad, Real.sqrt_sq (div_nonneg hc.le sqrt_three_pos.le)]
  field_simp [sqrt_three_pos.ne']; nlinarith

private theorem param_strictMono {c x₁ x₂ : ℝ} (hc : 0 < c) (hx₁ : c ≤ x₁) (hlt : x₁ < x₂) :
    x₁ + Real.sqrt (x₁ ^ 2 - c ^ 2) < x₂ + Real.sqrt (x₂ ^ 2 - c ^ 2) := by
  have hs := Real.sqrt_lt_sqrt (by nlinarith) (show x₁ ^ 2 - c ^ 2 < x₂ ^ 2 - c ^ 2 by nlinarith)
  linarith

private theorem massTempKernel_peak_sub {c x : ℝ} (hc : 0 < c) (hx : c ≤ x) :
    1 / (3 * Real.sqrt 3 * c) - massTempKernel c x =
      ((x + Real.sqrt (x ^ 2 - c ^ 2)) - Real.sqrt 3 * c) ^ 2 *
        (2 * (x + Real.sqrt (x ^ 2 - c ^ 2)) + Real.sqrt 3 * c) /
        (6 * (Real.sqrt 3 * c) * (x + Real.sqrt (x ^ 2 - c ^ 2)) ^ 3) := by
  rw [massTempKernel_eq_rational hc hx]
  set t : ℝ := x + Real.sqrt (x ^ 2 - c ^ 2)
  set t₀ : ℝ := Real.sqrt 3 * c
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht₀_sq : t₀ ^ 2 = 3 * c ^ 2 := by change (Real.sqrt 3 * c) ^ 2 = 3 * c ^ 2; nlinarith
  have ht_pos : 0 < t := by
    change 0 < x + Real.sqrt (x ^ 2 - c ^ 2); linarith [Real.sqrt_nonneg (x ^ 2 - c ^ 2)]
  have ht₀_pos : 0 < t₀ := mul_pos sqrt_three_pos hc
  rw [show 1 / (3 * Real.sqrt 3 * c) = 1 / (3 * t₀) by change _ = 1 / (3 * (_ * c)); ring]
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have ht₀_ne : t₀ ≠ 0 := ht₀_pos.ne'
  field_simp; nlinarith

private theorem massTempKernel_at_peak {c : ℝ} (hc : 0 < c) :
    massTempKernel c (2 * c / Real.sqrt 3) = 1 / (3 * Real.sqrt 3 * c) := by
  have h := massTempKernel_peak_sub hc (le_peak_arg hc)
  rw [param_at_peak hc, sub_self, sq, zero_mul, zero_mul, zero_div] at h; linarith

private theorem massTempKernel_le_peak {c x : ℝ} (hc : 0 < c) (hx : c ≤ x) :
    massTempKernel c x ≤ 1 / (3 * Real.sqrt 3 * c) := by
  have h := massTempKernel_peak_sub hc hx
  set t : ℝ := x + Real.sqrt (x ^ 2 - c ^ 2)
  set t₀ : ℝ := Real.sqrt 3 * c
  have ht_pos : 0 < t := by
    change 0 < x + Real.sqrt (x ^ 2 - c ^ 2); linarith [Real.sqrt_nonneg (x ^ 2 - c ^ 2)]
  have ht₀_pos : 0 < t₀ := mul_pos sqrt_three_pos hc
  have hnonneg : 0 ≤ (t - t₀) ^ 2 * (2 * t + t₀) / (6 * t₀ * t ^ 3) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)
  linarith

private theorem massTempKernel_lt_peak {c x : ℝ} (hc : 0 < c) (hx : c ≤ x)
    (hne : x ≠ 2 * c / Real.sqrt 3) :
    massTempKernel c x < 1 / (3 * Real.sqrt 3 * c) := by
  have h := massTempKernel_peak_sub hc hx
  set t : ℝ := x + Real.sqrt (x ^ 2 - c ^ 2)
  set t₀ : ℝ := Real.sqrt 3 * c
  have ht_pos : 0 < t := by
    change 0 < x + Real.sqrt (x ^ 2 - c ^ 2); linarith [Real.sqrt_nonneg (x ^ 2 - c ^ 2)]
  have ht₀_pos : 0 < t₀ := mul_pos sqrt_three_pos hc
  have ht_ne : t ≠ t₀ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h' := param_strictMono hc hx hlt; rw [param_at_peak hc] at h'; exact h'.ne
    · have h' := param_strictMono hc (le_peak_arg hc) hgt; rw [param_at_peak hc] at h'; exact h'.ne'
  have hpos : 0 < (t - t₀) ^ 2 * (2 * t + t₀) / (6 * t₀ * t ^ 3) :=
    div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ht_ne)) (by linarith)) (by positivity)
  linarith

private theorem massTempKernel_diff {c x₁ x₂ : ℝ} (hc : 0 < c) (hx₁ : c ≤ x₁) (hx₂ : c ≤ x₂) :
    massTempKernel c x₂ - massTempKernel c x₁ =
      ((x₂ + Real.sqrt (x₂ ^ 2 - c ^ 2)) - (x₁ + Real.sqrt (x₁ ^ 2 - c ^ 2))) *
        (c ^ 2 * ((x₁ + Real.sqrt (x₁ ^ 2 - c ^ 2)) ^ 2 +
            (x₁ + Real.sqrt (x₁ ^ 2 - c ^ 2)) * (x₂ + Real.sqrt (x₂ ^ 2 - c ^ 2)) +
            (x₂ + Real.sqrt (x₂ ^ 2 - c ^ 2)) ^ 2) -
          (x₁ + Real.sqrt (x₁ ^ 2 - c ^ 2)) ^ 2 * (x₂ + Real.sqrt (x₂ ^ 2 - c ^ 2)) ^ 2) /
        (2 * (x₁ + Real.sqrt (x₁ ^ 2 - c ^ 2)) ^ 3 * (x₂ + Real.sqrt (x₂ ^ 2 - c ^ 2)) ^ 3) := by
  rw [massTempKernel_eq_rational hc hx₁, massTempKernel_eq_rational hc hx₂]
  have ht₁ : x₁ + Real.sqrt (x₁ ^ 2 - c ^ 2) ≠ 0 :=
    (by linarith [Real.sqrt_nonneg (x₁ ^ 2 - c ^ 2)] : 0 < x₁ + Real.sqrt (x₁ ^ 2 - c ^ 2)).ne'
  have ht₂ : x₂ + Real.sqrt (x₂ ^ 2 - c ^ 2) ≠ 0 :=
    (by linarith [Real.sqrt_nonneg (x₂ ^ 2 - c ^ 2)] : 0 < x₂ + Real.sqrt (x₂ ^ 2 - c ^ 2)).ne'
  field_simp; ring

private theorem massTempKernel_strictMonoOn {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (massTempKernel c) (Set.Icc c (2 * c / Real.sqrt 3)) := by
  rintro x₁ ⟨hx₁, _⟩ x₂ ⟨_, hx₂⟩ hlt
  have hx₂_ge : c ≤ x₂ := le_trans hx₁ hlt.le
  have hdiff := massTempKernel_diff hc hx₁ hx₂_ge
  set t₁ : ℝ := x₁ + Real.sqrt (x₁ ^ 2 - c ^ 2)
  set t₂ : ℝ := x₂ + Real.sqrt (x₂ ^ 2 - c ^ 2)
  set t₀ : ℝ := Real.sqrt 3 * c
  have ht_lt : t₁ < t₂ := param_strictMono hc hx₁ hlt
  have ht₁_pos : 0 < t₁ := by
    change 0 < x₁ + Real.sqrt (x₁ ^ 2 - c ^ 2); linarith [Real.sqrt_nonneg (x₁ ^ 2 - c ^ 2)]
  have ht₂_pos : 0 < t₂ := lt_trans ht₁_pos ht_lt
  have ht₂_le : t₂ ≤ t₀ := by
    rcases eq_or_lt_of_le hx₂ with rfl | hlt₂
    · exact (param_at_peak hc).le
    · have h := param_strictMono hc hx₂_ge hlt₂; rw [param_at_peak hc] at h; exact h.le
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht₀_sq : t₀ ^ 2 = 3 * c ^ 2 := by change (Real.sqrt 3 * c) ^ 2 = 3 * c ^ 2; nlinarith
  have hfac_id : 3 * (c ^ 2 * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) - t₁ ^ 2 * t₂ ^ 2) =
      t₁ ^ 2 * (t₀ ^ 2 - t₂ ^ 2) + t₁ * t₂ * (t₀ ^ 2 - t₁ * t₂) + t₂ ^ 2 * (t₀ ^ 2 - t₁ ^ 2) := by
    linear_combination -(t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) * ht₀_sq
  have hfac_pos : 0 < c ^ 2 * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) - t₁ ^ 2 * t₂ ^ 2 := by
    have h1 : 0 ≤ t₁ ^ 2 * (t₀ ^ 2 - t₂ ^ 2) := mul_nonneg (sq_nonneg _) (by nlinarith)
    have h2 : 0 < t₁ * t₂ * (t₀ ^ 2 - t₁ * t₂) := mul_pos (mul_pos ht₁_pos ht₂_pos) (by nlinarith)
    have h3 : 0 < t₂ ^ 2 * (t₀ ^ 2 - t₁ ^ 2) := mul_pos (sq_pos_of_pos ht₂_pos) (by nlinarith)
    linarith
  have hpos : 0 < (t₂ - t₁) * (c ^ 2 * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) - t₁ ^ 2 * t₂ ^ 2) /
      (2 * t₁ ^ 3 * t₂ ^ 3) :=
    div_pos (mul_pos (sub_pos.mpr ht_lt) hfac_pos) (by positivity)
  linarith

private theorem massTempKernel_strictAntiOn {c : ℝ} (hc : 0 < c) :
    StrictAntiOn (massTempKernel c) (Set.Ici (2 * c / Real.sqrt 3)) := by
  intro x₁ hx₁ x₂ _ hlt
  change 2 * c / Real.sqrt 3 ≤ x₁ at hx₁
  have hx₁_ge : c ≤ x₁ := le_trans (le_peak_arg hc) hx₁
  have hx₂_ge : c ≤ x₂ := le_trans hx₁_ge hlt.le
  have hdiff := massTempKernel_diff hc hx₁_ge hx₂_ge
  set t₁ : ℝ := x₁ + Real.sqrt (x₁ ^ 2 - c ^ 2)
  set t₂ : ℝ := x₂ + Real.sqrt (x₂ ^ 2 - c ^ 2)
  set t₀ : ℝ := Real.sqrt 3 * c
  have ht_lt : t₁ < t₂ := param_strictMono hc hx₁_ge hlt
  have ht₀_pos : 0 < t₀ := mul_pos sqrt_three_pos hc
  have ht₁_ge : t₀ ≤ t₁ := by
    rcases eq_or_lt_of_le hx₁ with rfl | hgt₁
    · exact (param_at_peak hc).ge
    · have h := param_strictMono hc (le_peak_arg hc) hgt₁; rw [param_at_peak hc] at h; exact h.le
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le ht₀_pos ht₁_ge
  have ht₂_pos : 0 < t₂ := lt_trans ht₁_pos ht_lt
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht₀_sq : t₀ ^ 2 = 3 * c ^ 2 := by change (Real.sqrt 3 * c) ^ 2 = 3 * c ^ 2; nlinarith
  have hfac_id : 3 * (c ^ 2 * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) - t₁ ^ 2 * t₂ ^ 2) =
      t₁ ^ 2 * (t₀ ^ 2 - t₂ ^ 2) + t₁ * t₂ * (t₀ ^ 2 - t₁ * t₂) + t₂ ^ 2 * (t₀ ^ 2 - t₁ ^ 2) := by
    linear_combination -(t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) * ht₀_sq
  have hfac_neg : c ^ 2 * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) - t₁ ^ 2 * t₂ ^ 2 < 0 := by
    have h1 : t₁ ^ 2 * (t₀ ^ 2 - t₂ ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_pos ht₁_pos) (by nlinarith)
    have h2 : t₁ * t₂ * (t₀ ^ 2 - t₁ * t₂) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos ht₁_pos ht₂_pos) (by nlinarith)
    have h3 : t₂ ^ 2 * (t₀ ^ 2 - t₁ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by nlinarith)
    linarith
  have hneg : (t₂ - t₁) * (c ^ 2 * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) - t₁ ^ 2 * t₂ ^ 2) /
      (2 * t₁ ^ 3 * t₂ ^ 3) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr ht_lt) hfac_neg) (by positivity)
  linarith

/-- Mass `M_peak = 2√(Q^2 - α) / √3` maximizing `kiselevRadHawkingTemp` when `α < Q^2`. -/
def kiselevRadPeakMass (Q α : ℝ) : ℝ :=
  2 * Real.sqrt (Q ^ 2 - α) / Real.sqrt 3

/-- Definitional unfolding of `kiselevRadPeakMass`. -/
theorem kiselevRadPeakMass_def (Q α : ℝ) :
    kiselevRadPeakMass Q α = 2 * Real.sqrt (Q ^ 2 - α) / Real.sqrt 3 := rfl

/-- Peak Hawking temperature `1 / (6√3 π √(Q^2 - α))` of the radiation Kiselev black hole. -/
def kiselevRadPeakHawkingTemp (Q α : ℝ) : ℝ :=
  1 / (6 * Real.sqrt 3 * Real.pi * Real.sqrt (Q ^ 2 - α))

/-- Definitional unfolding of `kiselevRadPeakHawkingTemp`. -/
theorem kiselevRadPeakHawkingTemp_def (Q α : ℝ) :
    kiselevRadPeakHawkingTemp Q α = 1 / (6 * Real.sqrt 3 * Real.pi * Real.sqrt (Q ^ 2 - α)) := rfl

private theorem kiselevRadHawkingTemp_eq_kernel {M Q α : ℝ}
    (hα : α < Q ^ 2) (hM : Real.sqrt (Q ^ 2 - α) ≤ M) :
    kiselevRadHawkingTemp M Q α =
      (1 / (2 * Real.pi)) * massTempKernel (Real.sqrt (Q ^ 2 - α)) M := by
  set c : ℝ := Real.sqrt (Q ^ 2 - α)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (sub_pos.mpr hα)
  have hc_sq : c ^ 2 = Q ^ 2 - α := Real.sq_sqrt (sub_pos.mpr hα).le
  have hM_pos : 0 < M := lt_of_lt_of_le hc_pos hM
  have hΔ : 0 ≤ M ^ 2 - (Q ^ 2 - α) := by nlinarith
  have hr : 0 < kiselevRadOuterHorizon M Q α := kiselevRadOuterHorizon_pos hM_pos
  rw [kiselevRadHawkingTemp_eq_div hΔ hr.ne', kiselevRadOuterHorizon_def, massTempKernel, hc_sq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hms : M + Real.sqrt (M ^ 2 - (Q ^ 2 - α)) ≠ 0 := by
    have hr' := hr.ne'; rwa [kiselevRadOuterHorizon_def] at hr'
  field_simp

/-- Evaluation of `kiselevRadHawkingTemp` at `kiselevRadPeakMass Q α` when `α < Q^2`. -/
theorem kiselevRadHawkingTemp_peakMass {Q α : ℝ} (hα : α < Q ^ 2) :
    kiselevRadHawkingTemp (kiselevRadPeakMass Q α) Q α = kiselevRadPeakHawkingTemp Q α := by
  have hc : 0 < Real.sqrt (Q ^ 2 - α) := Real.sqrt_pos.mpr (sub_pos.mpr hα)
  have hle : Real.sqrt (Q ^ 2 - α) ≤ kiselevRadPeakMass Q α := le_peak_arg hc
  rw [kiselevRadHawkingTemp_eq_kernel hα hle, kiselevRadPeakMass_def, massTempKernel_at_peak hc,
    kiselevRadPeakHawkingTemp_def]
  ring

/-- Global mass-variation upper bound `kiselevRadHawkingTemp M Q α ≤ kiselevRadPeakHawkingTemp Q α`
for `M ≥ √(Q^2 - α)` when `α < Q^2`. -/
theorem kiselevRadHawkingTemp_le_peak {M Q α : ℝ}
    (hα : α < Q ^ 2) (hM : Real.sqrt (Q ^ 2 - α) ≤ M) :
    kiselevRadHawkingTemp M Q α ≤ kiselevRadPeakHawkingTemp Q α := by
  have hc : 0 < Real.sqrt (Q ^ 2 - α) := Real.sqrt_pos.mpr (sub_pos.mpr hα)
  rw [kiselevRadHawkingTemp_eq_kernel hα hM, kiselevRadPeakHawkingTemp_def]
  have h2pi : 0 < 1 / (2 * Real.pi) := one_div_pos.mpr (mul_pos zero_lt_two Real.pi_pos)
  calc (1 / (2 * Real.pi)) * massTempKernel (Real.sqrt (Q ^ 2 - α)) M
      ≤ (1 / (2 * Real.pi)) * (1 / (3 * Real.sqrt 3 * Real.sqrt (Q ^ 2 - α))) :=
        mul_le_mul_of_nonneg_left (massTempKernel_le_peak hc hM) h2pi.le
    _ = 1 / (6 * Real.sqrt 3 * Real.pi * Real.sqrt (Q ^ 2 - α)) := by ring

/-- Strict mass-variation peak bound for `M ≠ kiselevRadPeakMass Q α` when `α < Q^2`. -/
theorem kiselevRadHawkingTemp_lt_peak {M Q α : ℝ}
    (hα : α < Q ^ 2) (hM : Real.sqrt (Q ^ 2 - α) ≤ M) (hne : M ≠ kiselevRadPeakMass Q α) :
    kiselevRadHawkingTemp M Q α < kiselevRadPeakHawkingTemp Q α := by
  have hc : 0 < Real.sqrt (Q ^ 2 - α) := Real.sqrt_pos.mpr (sub_pos.mpr hα)
  rw [kiselevRadHawkingTemp_eq_kernel hα hM, kiselevRadPeakHawkingTemp_def]
  rw [kiselevRadPeakMass_def] at hne
  have h2pi : 0 < 1 / (2 * Real.pi) := one_div_pos.mpr (mul_pos zero_lt_two Real.pi_pos)
  calc (1 / (2 * Real.pi)) * massTempKernel (Real.sqrt (Q ^ 2 - α)) M
      < (1 / (2 * Real.pi)) * (1 / (3 * Real.sqrt 3 * Real.sqrt (Q ^ 2 - α))) :=
        mul_lt_mul_of_pos_left (massTempKernel_lt_peak hc hM hne) h2pi
    _ = 1 / (6 * Real.sqrt 3 * Real.pi * Real.sqrt (Q ^ 2 - α)) := by ring

/-- Strict increase of `kiselevRadHawkingTemp` with `M` on
`[√(Q^2 - α), kiselevRadPeakMass Q α]`. -/
theorem strictMonoOn_kiselevRadHawkingTemp_mass {Q α : ℝ} (hα : α < Q ^ 2) :
    StrictMonoOn (fun M ↦ kiselevRadHawkingTemp M Q α)
      (Set.Icc (Real.sqrt (Q ^ 2 - α)) (kiselevRadPeakMass Q α)) := by
  intro M₁ h₁ M₂ h₂ hlt
  dsimp only
  have hc : 0 < Real.sqrt (Q ^ 2 - α) := Real.sqrt_pos.mpr (sub_pos.mpr hα)
  rw [kiselevRadHawkingTemp_eq_kernel hα h₁.1, kiselevRadHawkingTemp_eq_kernel hα h₂.1]
  rw [kiselevRadPeakMass_def] at h₁ h₂
  exact mul_lt_mul_of_pos_left (massTempKernel_strictMonoOn hc h₁ h₂ hlt)
    (one_div_pos.mpr (mul_pos zero_lt_two Real.pi_pos))

/-- Strict decrease of `kiselevRadHawkingTemp` with `M` on `[kiselevRadPeakMass Q α, ∞)`. -/
theorem strictAntiOn_kiselevRadHawkingTemp_mass {Q α : ℝ} (hα : α < Q ^ 2) :
    StrictAntiOn (fun M ↦ kiselevRadHawkingTemp M Q α)
      (Set.Ici (kiselevRadPeakMass Q α)) := by
  intro M₁ h₁ M₂ h₂ hlt
  dsimp only
  have hc : 0 < Real.sqrt (Q ^ 2 - α) := Real.sqrt_pos.mpr (sub_pos.mpr hα)
  have hpeak : Real.sqrt (Q ^ 2 - α) ≤ kiselevRadPeakMass Q α := le_peak_arg hc
  rw [kiselevRadHawkingTemp_eq_kernel hα (le_trans hpeak h₁),
    kiselevRadHawkingTemp_eq_kernel hα (le_trans hpeak h₂)]
  rw [kiselevRadPeakMass_def] at h₁ h₂
  exact mul_lt_mul_of_pos_left (massTempKernel_strictAntiOn hc h₁ h₂ hlt)
    (one_div_pos.mpr (mul_pos zero_lt_two Real.pi_pos))

/-- Asymptotic vanishing `T_H^rad(M, Q, α) → 0` as `M → ∞`. -/
theorem tendsto_kiselevRadHawkingTemp_mass_atTop (Q α : ℝ) :
    Filter.Tendsto (fun M ↦ kiselevRadHawkingTemp M Q α) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 (max (Real.sqrt |Q ^ 2 - α| + 1) (1 / (Real.pi * ε) + 1)), fun M hM ↦ ?_⟩
  have hM1 : 1 ≤ M := le_trans (le_max_left _ _) hM
  have hM_rad : Real.sqrt |Q ^ 2 - α| + 1 ≤ M :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hM_eps : 1 / (Real.pi * ε) + 1 ≤ M :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have habs_sq : Real.sqrt |Q ^ 2 - α| ^ 2 = |Q ^ 2 - α| := Real.sq_sqrt (abs_nonneg _)
  have hs_nonneg : 0 ≤ Real.sqrt |Q ^ 2 - α| := Real.sqrt_nonneg _
  have hM2_ge_abs : |Q ^ 2 - α| ≤ M ^ 2 := by nlinarith
  have hΔ : 0 ≤ M ^ 2 - (Q ^ 2 - α) := by linarith [le_abs_self (Q ^ 2 - α)]
  have hΔ_upper : M ^ 2 - (Q ^ 2 - α) ≤ (2 * M) ^ 2 := by nlinarith [neg_le_abs (Q ^ 2 - α)]
  have hr_pos : 0 < kiselevRadOuterHorizon M Q α := kiselevRadOuterHorizon_pos hM_pos
  have hr_ge : M ≤ kiselevRadOuterHorizon M Q α := by
    rw [kiselevRadOuterHorizon_def]; linarith [Real.sqrt_nonneg (M ^ 2 - (Q ^ 2 - α))]
  have hs_le : Real.sqrt (M ^ 2 - (Q ^ 2 - α)) ≤ 2 * M :=
    (Real.sqrt_le_sqrt hΔ_upper).trans_eq (Real.sqrt_sq (by linarith))
  have hnonneg : 0 ≤ kiselevRadHawkingTemp M Q α :=
    kiselevRadHawkingTemp_nonneg hM_pos (sub_nonneg.mp hΔ)
  have hupper : kiselevRadHawkingTemp M Q α ≤ 1 / (Real.pi * M) := by
    rw [kiselevRadHawkingTemp_eq_div hΔ hr_pos.ne']
    have hden_pos : 0 < 2 * Real.pi * M ^ 2 :=
      mul_pos (mul_pos zero_lt_two Real.pi_pos) (sq_pos_of_pos hM_pos)
    have hden_le : 2 * Real.pi * M ^ 2 ≤ 2 * Real.pi * kiselevRadOuterHorizon M Q α ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (mul_pos zero_lt_two Real.pi_pos).le
    calc Real.sqrt (M ^ 2 - (Q ^ 2 - α)) / (2 * Real.pi * kiselevRadOuterHorizon M Q α ^ 2)
        ≤ (2 * M) / (2 * Real.pi * kiselevRadOuterHorizon M Q α ^ 2) :=
          div_le_div_of_nonneg_right hs_le (le_trans hden_pos.le hden_le)
      _ ≤ (2 * M) / (2 * Real.pi * M ^ 2) :=
          div_le_div_of_nonneg_left (by linarith) hden_pos hden_le
      _ = 1 / (Real.pi * M) := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; have hM_ne : M ≠ 0 := hM_pos.ne'; field_simp
  have hlt_eps : 1 / (Real.pi * M) < ε := by
    rw [div_lt_iff₀ (mul_pos Real.pi_pos hM_pos)]
    have hmul := (div_lt_iff₀ (mul_pos Real.pi_pos hε)).mp (show 1 / (Real.pi * ε) < M by linarith)
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact lt_of_le_of_lt hupper hlt_eps

/-- Strict increase of `kiselevRadPeakHawkingTemp Q α` with respect to `α` on `Set.Iio (Q^2)`. -/
theorem strictMonoOn_kiselevRadPeakHawkingTemp (Q : ℝ) :
    StrictMonoOn (kiselevRadPeakHawkingTemp Q) (Set.Iio (Q ^ 2)) := by
  intro α₁ h₁ α₂ h₂ hlt
  change α₁ < Q ^ 2 at h₁; change α₂ < Q ^ 2 at h₂
  rw [kiselevRadPeakHawkingTemp_def, kiselevRadPeakHawkingTemp_def]
  have hs₂ : 0 < Real.sqrt (Q ^ 2 - α₂) := Real.sqrt_pos.mpr (sub_pos.mpr h₂)
  have hs_lt : Real.sqrt (Q ^ 2 - α₂) < Real.sqrt (Q ^ 2 - α₁) :=
    Real.sqrt_lt_sqrt (sub_pos.mpr h₂).le (by linarith)
  have hc_pos : 0 < 6 * Real.sqrt 3 * Real.pi :=
    mul_pos (mul_pos (by norm_num) sqrt_three_pos) Real.pi_pos
  exact one_div_lt_one_div_of_lt (mul_pos hc_pos hs₂) (mul_lt_mul_of_pos_left hs_lt hc_pos)

/-- At `Q = 3 / 4`, the radiation peak temperature at `α = 1 / 2` is `3×` the `α = 0` peak. -/
theorem kiselevRadPeakHawkingTemp_benchmark_triple :
    kiselevRadPeakHawkingTemp (3 / 4) (1 / 2) = 3 * kiselevRadPeakHawkingTemp (3 / 4) 0 := by
  rw [kiselevRadPeakHawkingTemp_def, kiselevRadPeakHawkingTemp_def,
    show (3 / 4 : ℝ) ^ 2 - 1 / 2 = (1 / 4) ^ 2 by norm_num,
    show (3 / 4 : ℝ) ^ 2 - 0 = (3 / 4) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
  have hs3 : Real.sqrt 3 ≠ 0 := sqrt_three_pos.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Mass `M_peak = 2|Q| / √3 - α / 2` maximizing `kiselevDustHawkingTemp` when `Q ≠ 0`. -/
def kiselevDustPeakMass (Q α : ℝ) : ℝ :=
  2 * |Q| / Real.sqrt 3 - α / 2

/-- Definitional unfolding of `kiselevDustPeakMass`. -/
theorem kiselevDustPeakMass_def (Q α : ℝ) :
    kiselevDustPeakMass Q α = 2 * |Q| / Real.sqrt 3 - α / 2 := rfl

/-- Quintessence-independent peak Hawking temperature `1 / (6√3 π |Q|)` of the dust Kiselev black
hole. -/
def kiselevDustPeakHawkingTemp (Q : ℝ) : ℝ :=
  1 / (6 * Real.sqrt 3 * Real.pi * |Q|)

/-- Definitional unfolding of `kiselevDustPeakHawkingTemp`. -/
theorem kiselevDustPeakHawkingTemp_def (Q : ℝ) :
    kiselevDustPeakHawkingTemp Q = 1 / (6 * Real.sqrt 3 * Real.pi * |Q|) := rfl

private theorem kiselevDustHawkingTemp_eq_kernel {M Q α : ℝ}
    (hQ : Q ≠ 0) (hB : 2 * |Q| ≤ 2 * M + α) :
    kiselevDustHawkingTemp M Q α =
      (1 / Real.pi) * massTempKernel (2 * |Q|) (2 * M + α) := by
  have habs_pos : 0 < 2 * |Q| := mul_pos zero_lt_two (abs_pos.mpr hQ)
  have hB_pos : 0 < 2 * M + α := lt_of_lt_of_le habs_pos hB
  have habs_sq : (2 * |Q|) ^ 2 = 4 * Q ^ 2 := by linear_combination 4 * sq_abs Q
  have hΔ : 0 ≤ (2 * M + α) ^ 2 - 4 * Q ^ 2 := by nlinarith
  have hr : 0 < kiselevDustOuterHorizon M Q α := kiselevDustOuterHorizon_pos hB_pos
  rw [kiselevDustHawkingTemp_eq_div_sum hΔ hr.ne', massTempKernel, habs_sq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hD : (2 * M + α) + Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2) ≠ 0 :=
    (by linarith [Real.sqrt_nonneg ((2 * M + α) ^ 2 - 4 * Q ^ 2)] :
      0 < (2 * M + α) + Real.sqrt ((2 * M + α) ^ 2 - 4 * Q ^ 2)).ne'
  field_simp

/-- Evaluation of `kiselevDustHawkingTemp` at `kiselevDustPeakMass Q α` when `Q ≠ 0`. -/
theorem kiselevDustHawkingTemp_peakMass {Q : ℝ} (hQ : Q ≠ 0) (α : ℝ) :
    kiselevDustHawkingTemp (kiselevDustPeakMass Q α) Q α = kiselevDustPeakHawkingTemp Q := by
  have hc : 0 < 2 * |Q| := mul_pos zero_lt_two (abs_pos.mpr hQ)
  have harg : 2 * kiselevDustPeakMass Q α + α = 2 * (2 * |Q|) / Real.sqrt 3 := by
    rw [kiselevDustPeakMass_def]; ring
  have hB : 2 * |Q| ≤ 2 * kiselevDustPeakMass Q α + α := by rw [harg]; exact le_peak_arg hc
  rw [kiselevDustHawkingTemp_eq_kernel hQ hB, harg, massTempKernel_at_peak hc,
    kiselevDustPeakHawkingTemp_def]
  ring

/-- Global mass-variation upper bound `kiselevDustHawkingTemp M Q α ≤ kiselevDustPeakHawkingTemp Q`
when `Q ≠ 0` and `2|Q| ≤ 2M + α`. -/
theorem kiselevDustHawkingTemp_le_peak {M Q α : ℝ}
    (hQ : Q ≠ 0) (hB : 2 * |Q| ≤ 2 * M + α) :
    kiselevDustHawkingTemp M Q α ≤ kiselevDustPeakHawkingTemp Q := by
  have hc : 0 < 2 * |Q| := mul_pos zero_lt_two (abs_pos.mpr hQ)
  rw [kiselevDustHawkingTemp_eq_kernel hQ hB, kiselevDustPeakHawkingTemp_def]
  calc (1 / Real.pi) * massTempKernel (2 * |Q|) (2 * M + α)
      ≤ (1 / Real.pi) * (1 / (3 * Real.sqrt 3 * (2 * |Q|))) :=
        mul_le_mul_of_nonneg_left (massTempKernel_le_peak hc hB) (one_div_pos.mpr Real.pi_pos).le
    _ = 1 / (6 * Real.sqrt 3 * Real.pi * |Q|) := by ring

/-- Strict mass-variation peak bound for `M ≠ kiselevDustPeakMass Q α` when `Q ≠ 0`. -/
theorem kiselevDustHawkingTemp_lt_peak {M Q α : ℝ}
    (hQ : Q ≠ 0) (hB : 2 * |Q| ≤ 2 * M + α) (hne : M ≠ kiselevDustPeakMass Q α) :
    kiselevDustHawkingTemp M Q α < kiselevDustPeakHawkingTemp Q := by
  have hc : 0 < 2 * |Q| := mul_pos zero_lt_two (abs_pos.mpr hQ)
  have hne_B : 2 * M + α ≠ 2 * (2 * |Q|) / Real.sqrt 3 := by
    intro heq; apply hne; rw [kiselevDustPeakMass_def]
    have hdiv : 2 * |Q| / Real.sqrt 3 = (2 * (2 * |Q|) / Real.sqrt 3) / 2 := by ring
    linarith
  rw [kiselevDustHawkingTemp_eq_kernel hQ hB, kiselevDustPeakHawkingTemp_def]
  calc (1 / Real.pi) * massTempKernel (2 * |Q|) (2 * M + α)
      < (1 / Real.pi) * (1 / (3 * Real.sqrt 3 * (2 * |Q|))) :=
        mul_lt_mul_of_pos_left (massTempKernel_lt_peak hc hB hne_B) (one_div_pos.mpr Real.pi_pos)
    _ = 1 / (6 * Real.sqrt 3 * Real.pi * |Q|) := by ring

/-- Strict increase of `kiselevDustHawkingTemp` with `M` on
`[|Q| - α / 2, kiselevDustPeakMass Q α]`. -/
theorem strictMonoOn_kiselevDustHawkingTemp_mass {Q : ℝ} (hQ : Q ≠ 0) (α : ℝ) :
    StrictMonoOn (fun M ↦ kiselevDustHawkingTemp M Q α)
      (Set.Icc (|Q| - α / 2) (kiselevDustPeakMass Q α)) := by
  rintro M₁ ⟨h₁_lo, h₁_hi⟩ M₂ ⟨h₂_lo, h₂_hi⟩ hlt
  dsimp only
  have hc : 0 < 2 * |Q| := mul_pos zero_lt_two (abs_pos.mpr hQ)
  have hB₁ : 2 * |Q| ≤ 2 * M₁ + α := by linarith
  have hB₂ : 2 * |Q| ≤ 2 * M₂ + α := by linarith
  have hdiv : 2 * (2 * |Q| / Real.sqrt 3) = 2 * (2 * |Q|) / Real.sqrt 3 := by ring
  have hB₁_hi : 2 * M₁ + α ≤ 2 * (2 * |Q|) / Real.sqrt 3 := by
    rw [kiselevDustPeakMass_def] at h₁_hi; linarith
  have hB₂_hi : 2 * M₂ + α ≤ 2 * (2 * |Q|) / Real.sqrt 3 := by
    rw [kiselevDustPeakMass_def] at h₂_hi; linarith
  rw [kiselevDustHawkingTemp_eq_kernel hQ hB₁, kiselevDustHawkingTemp_eq_kernel hQ hB₂]
  exact mul_lt_mul_of_pos_left
    (massTempKernel_strictMonoOn hc ⟨hB₁, hB₁_hi⟩ ⟨hB₂, hB₂_hi⟩ (by linarith))
    (one_div_pos.mpr Real.pi_pos)

/-- Strict decrease of `kiselevDustHawkingTemp` with `M` on `[kiselevDustPeakMass Q α, ∞)`. -/
theorem strictAntiOn_kiselevDustHawkingTemp_mass {Q : ℝ} (hQ : Q ≠ 0) (α : ℝ) :
    StrictAntiOn (fun M ↦ kiselevDustHawkingTemp M Q α)
      (Set.Ici (kiselevDustPeakMass Q α)) := by
  intro M₁ h₁ M₂ h₂ hlt
  dsimp only
  change kiselevDustPeakMass Q α ≤ M₁ at h₁; change kiselevDustPeakMass Q α ≤ M₂ at h₂
  have hc : 0 < 2 * |Q| := mul_pos zero_lt_two (abs_pos.mpr hQ)
  have hdiv : 2 * (2 * |Q| / Real.sqrt 3) = 2 * (2 * |Q|) / Real.sqrt 3 := by ring
  have hB₁_ge : 2 * (2 * |Q|) / Real.sqrt 3 ≤ 2 * M₁ + α := by
    rw [kiselevDustPeakMass_def] at h₁; linarith
  have hB₂_ge : 2 * (2 * |Q|) / Real.sqrt 3 ≤ 2 * M₂ + α := by
    rw [kiselevDustPeakMass_def] at h₂; linarith
  rw [kiselevDustHawkingTemp_eq_kernel hQ (le_trans (le_peak_arg hc) hB₁_ge),
    kiselevDustHawkingTemp_eq_kernel hQ (le_trans (le_peak_arg hc) hB₂_ge)]
  exact mul_lt_mul_of_pos_left (massTempKernel_strictAntiOn hc hB₁_ge hB₂_ge (by linarith))
    (one_div_pos.mpr Real.pi_pos)

/-- Asymptotic vanishing `T_H^dust(M, Q, α) → 0` as `M → ∞`. -/
theorem tendsto_kiselevDustHawkingTemp_mass_atTop (Q α : ℝ) :
    Filter.Tendsto (fun M ↦ kiselevDustHawkingTemp M Q α) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨(max 1 (max (2 * |Q|) (1 / (Real.pi * ε) + 1)) - α) / 2, fun M hM ↦ ?_⟩
  set B : ℝ := 2 * M + α
  have hB_max : max 1 (max (2 * |Q|) (1 / (Real.pi * ε) + 1)) ≤ B := by
    change _ ≤ 2 * M + α; linarith
  have hB1 : 1 ≤ B := le_trans (le_max_left _ _) hB_max
  have hBQ : 2 * |Q| ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB_max
  have hB_eps : 1 / (Real.pi * ε) + 1 ≤ B :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hB_max
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have habs_sq : |Q| ^ 2 = Q ^ 2 := sq_abs Q
  have habs_nonneg : 0 ≤ |Q| := abs_nonneg Q
  have hΔ : 0 ≤ B ^ 2 - 4 * Q ^ 2 := by nlinarith
  have hΔ_upper : B ^ 2 - 4 * Q ^ 2 ≤ B ^ 2 := by linarith [show 0 ≤ 4 * Q ^ 2 by positivity]
  have hr_pos : 0 < kiselevDustOuterHorizon M Q α := kiselevDustOuterHorizon_pos hB_pos
  have hs_le : Real.sqrt (B ^ 2 - 4 * Q ^ 2) ≤ B :=
    (Real.sqrt_le_sqrt hΔ_upper).trans_eq (Real.sqrt_sq hB_pos.le)
  have hnonneg : 0 ≤ kiselevDustHawkingTemp M Q α :=
    kiselevDustHawkingTemp_nonneg hB_pos (sub_nonneg.mp hΔ)
  have hupper : kiselevDustHawkingTemp M Q α ≤ 1 / (Real.pi * B) := by
    rw [kiselevDustHawkingTemp_eq_div_sum hΔ hr_pos.ne']
    set D : ℝ := B + Real.sqrt (B ^ 2 - 4 * Q ^ 2)
    have hD_ge : B ≤ D := by change B ≤ B + _; linarith [Real.sqrt_nonneg (B ^ 2 - 4 * Q ^ 2)]
    have hden_pos : 0 < Real.pi * B ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos hB_pos)
    have hden_le : Real.pi * B ^ 2 ≤ Real.pi * D ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) Real.pi_pos.le
    calc Real.sqrt (B ^ 2 - 4 * Q ^ 2) / (Real.pi * D ^ 2)
        ≤ B / (Real.pi * D ^ 2) := div_le_div_of_nonneg_right hs_le (le_trans hden_pos.le hden_le)
      _ ≤ B / (Real.pi * B ^ 2) := div_le_div_of_nonneg_left hB_pos.le hden_pos hden_le
      _ = 1 / (Real.pi * B) := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; have hB_ne : B ≠ 0 := hB_pos.ne'; field_simp
  have hlt_eps : 1 / (Real.pi * B) < ε := by
    rw [div_lt_iff₀ (mul_pos Real.pi_pos hB_pos)]
    have hmul := (div_lt_iff₀ (mul_pos Real.pi_pos hε)).mp (show 1 / (Real.pi * ε) < B by linarith)
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact lt_of_le_of_lt hupper hlt_eps

/-! ### 4. Variation with Charge `Q` and Quintessence `α` -/

private theorem inv_four_sub_div_sq {M s : ℝ} (hM : M ≠ 0) (hms : M + s ≠ 0) :
    1 / (4 * M) - s / (M + s) ^ 2 = (M - s) ^ 2 / (4 * M * (M + s) ^ 2) := by field_simp; ring

private theorem div_sq_sub_div_sq {M s₁ s₂ : ℝ} (h₁ : M + s₁ ≠ 0) (h₂ : M + s₂ ≠ 0) :
    s₂ / (M + s₂) ^ 2 - s₁ / (M + s₁) ^ 2 =
      (s₂ - s₁) * (M ^ 2 - s₁ * s₂) / ((M + s₁) ^ 2 * (M + s₂) ^ 2) := by field_simp; ring

/-- Global charge-variation upper bound `kiselevRadHawkingTemp M Q α ≤ 1 / (8πM)` for `0 < M` and
`Q^2 - α ≤ M^2`. -/
theorem kiselevRadHawkingTemp_le_max_charge {M Q α : ℝ}
    (hM : 0 < M) (hΔ : Q ^ 2 - α ≤ M ^ 2) :
    kiselevRadHawkingTemp M Q α ≤ 1 / (8 * Real.pi * M) := by
  have hr : 0 < kiselevRadOuterHorizon M Q α := kiselevRadOuterHorizon_pos hM
  rw [kiselevRadHawkingTemp_eq_div (sub_nonneg.mpr hΔ) hr.ne', kiselevRadOuterHorizon_def]
  set s : ℝ := Real.sqrt (M ^ 2 - (Q ^ 2 - α))
  have hms : 0 < M + s := by linarith [Real.sqrt_nonneg (M ^ 2 - (Q ^ 2 - α))]
  have hdiff : 0 ≤ 1 / (4 * M) - s / (M + s) ^ 2 := by
    rw [inv_four_sub_div_sq hM.ne' hms.ne']; exact div_nonneg (sq_nonneg _) (by positivity)
  calc s / (2 * Real.pi * (M + s) ^ 2)
      = (s / (M + s) ^ 2) / (2 * Real.pi) := div_mul_eq_div_div_swap s (2 * Real.pi) ((M + s) ^ 2)
    _ ≤ (1 / (4 * M)) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right (by linarith) (mul_pos zero_lt_two Real.pi_pos).le
    _ = 1 / (8 * Real.pi * M) := by rw [div_div]; ring

/-- Strict charge-variation bound `kiselevRadHawkingTemp M Q α < 1 / (8πM)` when `Q^2 ≠ α`. -/
theorem kiselevRadHawkingTemp_lt_max_charge {M Q α : ℝ}
    (hM : 0 < M) (hΔ : Q ^ 2 - α ≤ M ^ 2) (hne : Q ^ 2 ≠ α) :
    kiselevRadHawkingTemp M Q α < 1 / (8 * Real.pi * M) := by
  have hr : 0 < kiselevRadOuterHorizon M Q α := kiselevRadOuterHorizon_pos hM
  rw [kiselevRadHawkingTemp_eq_div (sub_nonneg.mpr hΔ) hr.ne', kiselevRadOuterHorizon_def]
  set s : ℝ := Real.sqrt (M ^ 2 - (Q ^ 2 - α))
  have hs_sq : s ^ 2 = M ^ 2 - (Q ^ 2 - α) := Real.sq_sqrt (sub_nonneg.mpr hΔ)
  have hms : 0 < M + s := by linarith [Real.sqrt_nonneg (M ^ 2 - (Q ^ 2 - α))]
  have hs_ne_M : M - s ≠ 0 := fun h0 ↦ hne (by rw [show s = M by linarith] at hs_sq; linarith)
  have hdiff : 0 < 1 / (4 * M) - s / (M + s) ^ 2 := by
    rw [inv_four_sub_div_sq hM.ne' hms.ne']
    exact div_pos (sq_pos_of_ne_zero hs_ne_M) (by positivity)
  calc s / (2 * Real.pi * (M + s) ^ 2)
      = (s / (M + s) ^ 2) / (2 * Real.pi) := div_mul_eq_div_div_swap s (2 * Real.pi) ((M + s) ^ 2)
    _ < (1 / (4 * M)) / (2 * Real.pi) :=
        div_lt_div_of_pos_right (by linarith) (mul_pos zero_lt_two Real.pi_pos)
    _ = 1 / (8 * Real.pi * M) := by rw [div_div]; ring

/-- Attainment of the global charge-variation maximum `1 / (8πM)` when `0 < M` and `Q^2 = α`. -/
theorem kiselevRadHawkingTemp_at_charge_sq_eq_alpha {M Q α : ℝ}
    (hM : 0 < M) (hQα : Q ^ 2 = α) :
    kiselevRadHawkingTemp M Q α = 1 / (8 * Real.pi * M) := by
  have hr : 0 < kiselevRadOuterHorizon M Q α := kiselevRadOuterHorizon_pos hM
  have hΔ : 0 ≤ M ^ 2 - (Q ^ 2 - α) := by rw [hQα, sub_self, sub_zero]; exact sq_nonneg M
  rw [kiselevRadHawkingTemp_eq_div hΔ hr.ne', kiselevRadOuterHorizon_def, hQα, sub_self, sub_zero,
    Real.sqrt_sq hM.le]
  have hMne : M ≠ 0 := hM.ne'; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring

/-- Attainment of `1 / (8πM)` at `Q = √α` for `0 < M` and `0 ≤ α`. -/
theorem kiselevRadHawkingTemp_at_sqrt_alpha {M α : ℝ} (hM : 0 < M) (hα : 0 ≤ α) :
    kiselevRadHawkingTemp M (Real.sqrt α) α = 1 / (8 * Real.pi * M) :=
  kiselevRadHawkingTemp_at_charge_sq_eq_alpha hM (Real.sq_sqrt hα)

/-- Attainment of `1 / (8πM)` at `Q = -√α` for `0 < M` and `0 ≤ α`. -/
theorem kiselevRadHawkingTemp_at_neg_sqrt_alpha {M α : ℝ} (hM : 0 < M) (hα : 0 ≤ α) :
    kiselevRadHawkingTemp M (-Real.sqrt α) α = 1 / (8 * Real.pi * M) := by
  rw [kiselevRadHawkingTemp_neg_charge, kiselevRadHawkingTemp_at_sqrt_alpha hM hα]

/-- Reissner–Nordström (`α = 0`) upper bound `kiselevRadHawkingTemp M Q 0 ≤ 1 / (8πM)`. -/
theorem kiselevRadHawkingTemp_zero_alpha_le {M Q : ℝ} (hM : 0 < M) (hQ : |Q| ≤ M) :
    kiselevRadHawkingTemp M Q 0 ≤ 1 / (8 * Real.pi * M) :=
  kiselevRadHawkingTemp_le_max_charge hM (by nlinarith [sq_abs Q, abs_nonneg Q])

/-- Reissner–Nordström (`α = 0`) strict maximum at `Q = 0` for `|Q| ≤ M` and `Q ≠ 0`. -/
theorem kiselevRadHawkingTemp_zero_alpha_lt {M Q : ℝ}
    (hM : 0 < M) (hQ : |Q| ≤ M) (hne : Q ≠ 0) :
    kiselevRadHawkingTemp M Q 0 < kiselevRadHawkingTemp M 0 0 := by
  rw [kiselevRadHawkingTemp_schwarzschild hM]
  exact kiselevRadHawkingTemp_lt_max_charge hM (by nlinarith [sq_abs Q, abs_nonneg Q])
    (pow_ne_zero 2 hne)

/-- Strict increase of `kiselevRadHawkingTemp M Q α` with `|Q|` on `[0, √α]` when `0 < M` and
`0 < α`. -/
theorem kiselevRadHawkingTemp_strictMono_abs_charge {M Q₁ Q₂ α : ℝ}
    (hM : 0 < M) (hα : 0 < α) (hQlt : |Q₁| < |Q₂|) (hQ₂ : |Q₂| ≤ Real.sqrt α) :
    kiselevRadHawkingTemp M Q₁ α < kiselevRadHawkingTemp M Q₂ α := by
  have hQ₁_sq : Q₁ ^ 2 < Q₂ ^ 2 := by nlinarith [sq_abs Q₁, sq_abs Q₂, abs_nonneg Q₁]
  have hQ₂_sq : Q₂ ^ 2 ≤ α := by
    nlinarith [sq_abs Q₂, Real.sq_sqrt hα.le, abs_nonneg Q₂, Real.sqrt_nonneg α]
  have hΔ₁ : 0 ≤ M ^ 2 - (Q₁ ^ 2 - α) := by linarith [sq_nonneg M]
  have hΔ₂ : 0 ≤ M ^ 2 - (Q₂ ^ 2 - α) := by linarith [sq_nonneg M]
  have hr₁ : 0 < kiselevRadOuterHorizon M Q₁ α := kiselevRadOuterHorizon_pos hM
  have hr₂ : 0 < kiselevRadOuterHorizon M Q₂ α := kiselevRadOuterHorizon_pos hM
  rw [kiselevRadHawkingTemp_eq_div hΔ₁ hr₁.ne', kiselevRadHawkingTemp_eq_div hΔ₂ hr₂.ne',
    kiselevRadOuterHorizon_def, kiselevRadOuterHorizon_def]
  set s₁ : ℝ := Real.sqrt (M ^ 2 - (Q₁ ^ 2 - α))
  set s₂ : ℝ := Real.sqrt (M ^ 2 - (Q₂ ^ 2 - α))
  have hs_gt : s₂ < s₁ := Real.sqrt_lt_sqrt hΔ₂ (by linarith)
  have hs₂_ge_M : M ≤ s₂ :=
    (Real.sqrt_sq hM.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  have hs₁_gt_M : M < s₁ := lt_of_le_of_lt hs₂_ge_M hs_gt
  have hms₁ : 0 < M + s₁ := by linarith
  have hms₂ : 0 < M + s₂ := by linarith
  have hdiff_pos : 0 < s₂ / (M + s₂) ^ 2 - s₁ / (M + s₁) ^ 2 := by
    rw [div_sq_sub_div_sq hms₁.ne' hms₂.ne']
    exact div_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hs_gt) (sub_neg.mpr (by nlinarith)))
      (by positivity)
  calc s₁ / (2 * Real.pi * (M + s₁) ^ 2)
      = (s₁ / (M + s₁) ^ 2) / (2 * Real.pi) :=
        div_mul_eq_div_div_swap s₁ (2 * Real.pi) ((M + s₁) ^ 2)
    _ < (s₂ / (M + s₂) ^ 2) / (2 * Real.pi) :=
        div_lt_div_of_pos_right (by linarith) (mul_pos zero_lt_two Real.pi_pos)
    _ = s₂ / (2 * Real.pi * (M + s₂) ^ 2) :=
        (div_mul_eq_div_div_swap s₂ (2 * Real.pi) ((M + s₂) ^ 2)).symm

/-- Valley-like dip at `Q = 0` for `0 < α`: `T_H^rad(M, 0, α) < T_H^rad(M, Q, α)` whenever
`Q ≠ 0` and `Q^2 ≤ α`. -/
theorem kiselevRadHawkingTemp_dip_zero_charge {M Q α : ℝ}
    (hM : 0 < M) (hQ : Q ≠ 0) (hQα : Q ^ 2 ≤ α) :
    kiselevRadHawkingTemp M 0 α < kiselevRadHawkingTemp M Q α :=
  kiselevRadHawkingTemp_strictMono_abs_charge hM
    (lt_of_lt_of_le (sq_pos_of_ne_zero hQ) hQα)
    (by rw [abs_zero]; exact abs_pos.mpr hQ)
    (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hQα)

/-- `StrictMonoOn` formulation of the radiation valley-dip rise on `[0, √α]` for `0 < M` and
`0 < α`. -/
theorem strictMonoOn_kiselevRadHawkingTemp_charge_dip {M α : ℝ} (hM : 0 < M) (hα : 0 < α) :
    StrictMonoOn (fun Q ↦ kiselevRadHawkingTemp M Q α) (Set.Icc 0 (Real.sqrt α)) := by
  rintro Q₁ ⟨hQ₁_lo, _⟩ Q₂ ⟨hQ₂_lo, hQ₂_hi⟩ hlt
  exact kiselevRadHawkingTemp_strictMono_abs_charge hM hα
    (by rwa [abs_of_nonneg hQ₁_lo, abs_of_nonneg hQ₂_lo]) (by rwa [abs_of_nonneg hQ₂_lo])

/-- Strict decrease of `kiselevRadHawkingTemp M Q α` with `|Q|` on `[√α, √(M^2 + α)]`. -/
theorem kiselevRadHawkingTemp_strictAnti_abs_charge {M Q₁ Q₂ α : ℝ}
    (hM : 0 < M) (hα : 0 ≤ α) (hQ₁ : Real.sqrt α ≤ |Q₁|)
    (hQlt : |Q₁| < |Q₂|) (hQ₂ : |Q₂| ≤ Real.sqrt (M ^ 2 + α)) :
    kiselevRadHawkingTemp M Q₂ α < kiselevRadHawkingTemp M Q₁ α := by
  have hQ₁_nonneg : 0 ≤ |Q₁| := abs_nonneg Q₁
  have hQ₁_sq_ge : α ≤ Q₁ ^ 2 := by
    nlinarith [sq_abs Q₁, Real.sq_sqrt hα, Real.sqrt_nonneg α]
  have hQ_sq_lt : Q₁ ^ 2 < Q₂ ^ 2 := by nlinarith [sq_abs Q₁, sq_abs Q₂]
  have hQ₂_sq_le : Q₂ ^ 2 ≤ M ^ 2 + α := by
    nlinarith [sq_abs Q₂, Real.sq_sqrt (by positivity : 0 ≤ M ^ 2 + α)]
  have hΔ₁ : 0 ≤ M ^ 2 - (Q₁ ^ 2 - α) := by linarith
  have hΔ₂ : 0 ≤ M ^ 2 - (Q₂ ^ 2 - α) := by linarith
  have hr₁ : 0 < kiselevRadOuterHorizon M Q₁ α := kiselevRadOuterHorizon_pos hM
  have hr₂ : 0 < kiselevRadOuterHorizon M Q₂ α := kiselevRadOuterHorizon_pos hM
  rw [kiselevRadHawkingTemp_eq_div hΔ₁ hr₁.ne', kiselevRadHawkingTemp_eq_div hΔ₂ hr₂.ne',
    kiselevRadOuterHorizon_def, kiselevRadOuterHorizon_def]
  set s₁ : ℝ := Real.sqrt (M ^ 2 - (Q₁ ^ 2 - α))
  set s₂ : ℝ := Real.sqrt (M ^ 2 - (Q₂ ^ 2 - α))
  have hs_gt : s₂ < s₁ := Real.sqrt_lt_sqrt hΔ₂ (by linarith)
  have hs₁_le_M : s₁ ≤ M := (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq hM.le)
  have hs₂_lt_M : s₂ < M := lt_of_lt_of_le hs_gt hs₁_le_M
  have hs₁_nonneg : 0 ≤ s₁ := Real.sqrt_nonneg _
  have hs₂_nonneg : 0 ≤ s₂ := Real.sqrt_nonneg _
  have hms₁ : 0 < M + s₁ := by linarith
  have hms₂ : 0 < M + s₂ := by linarith
  have hdiff_neg : s₂ / (M + s₂) ^ 2 - s₁ / (M + s₁) ^ 2 < 0 := by
    rw [div_sq_sub_div_sq hms₁.ne' hms₂.ne']
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr hs_gt) (sub_pos.mpr (by nlinarith))) (by positivity)
  calc s₂ / (2 * Real.pi * (M + s₂) ^ 2)
      = (s₂ / (M + s₂) ^ 2) / (2 * Real.pi) :=
        div_mul_eq_div_div_swap s₂ (2 * Real.pi) ((M + s₂) ^ 2)
    _ < (s₁ / (M + s₁) ^ 2) / (2 * Real.pi) :=
        div_lt_div_of_pos_right (by linarith) (mul_pos zero_lt_two Real.pi_pos)
    _ = s₁ / (2 * Real.pi * (M + s₁) ^ 2) :=
        (div_mul_eq_div_div_swap s₁ (2 * Real.pi) ((M + s₁) ^ 2)).symm

/-- `StrictAntiOn` formulation of the radiation charge decrease on `[√α, √(M^2 + α)]`. -/
theorem strictAntiOn_kiselevRadHawkingTemp_charge_tail {M α : ℝ} (hM : 0 < M) (hα : 0 ≤ α) :
    StrictAntiOn (fun Q ↦ kiselevRadHawkingTemp M Q α)
      (Set.Icc (Real.sqrt α) (Real.sqrt (M ^ 2 + α))) := by
  rintro Q₁ ⟨hQ₁_lo, _⟩ Q₂ ⟨_, hQ₂_hi⟩ hlt
  have hQ₁_nonneg : 0 ≤ Q₁ := le_trans (Real.sqrt_nonneg α) hQ₁_lo
  have hQ₂_nonneg : 0 ≤ Q₂ := le_trans hQ₁_nonneg hlt.le
  exact kiselevRadHawkingTemp_strictAnti_abs_charge hM hα (by rwa [abs_of_nonneg hQ₁_nonneg])
    (by rwa [abs_of_nonneg hQ₁_nonneg, abs_of_nonneg hQ₂_nonneg])
    (by rwa [abs_of_nonneg hQ₂_nonneg])

/-- Reissner–Nordström (`α = 0`) strict decrease with `|Q|` on `[0, M]` for `0 < M`. -/
theorem kiselevRadHawkingTemp_zero_alpha_strictAnti_abs {M Q₁ Q₂ : ℝ}
    (hM : 0 < M) (hQlt : |Q₁| < |Q₂|) (hQ₂ : |Q₂| ≤ M) :
    kiselevRadHawkingTemp M Q₂ 0 < kiselevRadHawkingTemp M Q₁ 0 :=
  kiselevRadHawkingTemp_strictAnti_abs_charge hM le_rfl (by rw [Real.sqrt_zero]; exact abs_nonneg _)
    hQlt (by rw [add_zero, Real.sqrt_sq hM.le]; exact hQ₂)

/-- Reissner–Nordström (`α = 0`) `StrictAntiOn` formulation on `[0, M]` for `0 < M`. -/
theorem strictAntiOn_kiselevRadHawkingTemp_zero_alpha_charge {M : ℝ} (hM : 0 < M) :
    StrictAntiOn (fun Q ↦ kiselevRadHawkingTemp M Q 0) (Set.Icc 0 M) := by
  rintro Q₁ ⟨hQ₁_lo, _⟩ Q₂ ⟨hQ₂_lo, hQ₂_hi⟩ hlt
  exact kiselevRadHawkingTemp_zero_alpha_strictAnti_abs hM
    (by rwa [abs_of_nonneg hQ₁_lo, abs_of_nonneg hQ₂_lo]) (by rwa [abs_of_nonneg hQ₂_lo])

/-- Asymptotic vanishing `T_H^rad(M, Q, α) → 0` in the large-quintessence limit `α → ∞`. -/
theorem tendsto_kiselevRadHawkingTemp_alpha_atTop (M Q : ℝ) :
    Filter.Tendsto (fun α ↦ kiselevRadHawkingTemp M Q α) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K : ℝ := max (2 * |M| + 1) (2 / (Real.pi * ε) + 1)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨Q ^ 2 - M ^ 2 + K ^ 2, fun α hα ↦ ?_⟩
  have hΔ_ge : K ^ 2 ≤ M ^ 2 - (Q ^ 2 - α) := by linarith
  have hΔ : 0 ≤ M ^ 2 - (Q ^ 2 - α) := le_trans (sq_nonneg K) hΔ_ge
  set s : ℝ := Real.sqrt (M ^ 2 - (Q ^ 2 - α))
  have hs_ge : K ≤ s := (Real.sqrt_sq hK_pos.le).symm.trans_le (Real.sqrt_le_sqrt hΔ_ge)
  have hs_pos : 0 < s := lt_of_lt_of_le hK_pos hs_ge
  have hK_M : 2 * |M| + 1 ≤ K := le_max_left _ _
  have hK_eps : 2 / (Real.pi * ε) + 1 ≤ K := le_max_right _ _
  have hr_ge : s / 2 ≤ kiselevRadOuterHorizon M Q α := by
    rw [kiselevRadOuterHorizon_def]; change s / 2 ≤ M + s; linarith [neg_abs_le M]
  have hr_pos : 0 < kiselevRadOuterHorizon M Q α := lt_of_lt_of_le (half_pos hs_pos) hr_ge
  have hnonneg : 0 ≤ kiselevRadHawkingTemp M Q α := by
    rw [kiselevRadHawkingTemp_eq_div hΔ hr_pos.ne']
    exact div_nonneg hs_pos.le (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (sq_nonneg _))
  have hupper : kiselevRadHawkingTemp M Q α ≤ 2 / (Real.pi * s) := by
    rw [kiselevRadHawkingTemp_eq_div hΔ hr_pos.ne']
    have hden_pos : 0 < 2 * Real.pi * (s / 2) ^ 2 :=
      mul_pos (mul_pos zero_lt_two Real.pi_pos) (sq_pos_of_pos (half_pos hs_pos))
    have hden_le : 2 * Real.pi * (s / 2) ^ 2 ≤ 2 * Real.pi * kiselevRadOuterHorizon M Q α ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (mul_pos zero_lt_two Real.pi_pos).le
    calc s / (2 * Real.pi * kiselevRadOuterHorizon M Q α ^ 2)
        ≤ s / (2 * Real.pi * (s / 2) ^ 2) := div_le_div_of_nonneg_left hs_pos.le hden_pos hden_le
      _ = 2 / (Real.pi * s) := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; have hs_ne : s ≠ 0 := hs_pos.ne'; field_simp
  have hlt_eps : 2 / (Real.pi * s) < ε := by
    rw [div_lt_iff₀ (mul_pos Real.pi_pos hs_pos)]
    have hmul := (div_lt_iff₀ (mul_pos Real.pi_pos hε)).mp (show 2 / (Real.pi * ε) < s by linarith)
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact lt_of_le_of_lt hupper hlt_eps

/-- Uncharged (`Q = 0`) dust Hawking temperature `1 / (4π(2M + α))` for `0 < 2M + α`. -/
theorem kiselevDustHawkingTemp_zero_charge {M α : ℝ} (hB : 0 < 2 * M + α) :
    kiselevDustHawkingTemp M 0 α = 1 / (4 * Real.pi * (2 * M + α)) := by
  have hr : 0 < kiselevDustOuterHorizon M 0 α := kiselevDustOuterHorizon_pos hB
  have hΔ : 0 ≤ (2 * M + α) ^ 2 - 4 * (0 : ℝ) ^ 2 := by nlinarith
  rw [kiselevDustHawkingTemp_eq_div_sum hΔ hr.ne',
    show (2 * M + α) ^ 2 - 4 * (0 : ℝ) ^ 2 = (2 * M + α) ^ 2 by ring, Real.sqrt_sq hB.le]
  have hBne : 2 * M + α ≠ 0 := hB.ne'; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-- Global charge-variation upper bound `kiselevDustHawkingTemp M Q α ≤ 1 / (4π(2M + α))`. -/
theorem kiselevDustHawkingTemp_le_zero_charge {M Q α : ℝ}
    (hB : 0 < 2 * M + α) (hΔ : 4 * Q ^ 2 ≤ (2 * M + α) ^ 2) :
    kiselevDustHawkingTemp M Q α ≤ 1 / (4 * Real.pi * (2 * M + α)) := by
  have hr : 0 < kiselevDustOuterHorizon M Q α := kiselevDustOuterHorizon_pos hB
  rw [kiselevDustHawkingTemp_eq_div_sum (sub_nonneg.mpr hΔ) hr.ne']
  set B : ℝ := 2 * M + α
  set s : ℝ := Real.sqrt (B ^ 2 - 4 * Q ^ 2)
  have hbs : 0 < B + s := by linarith [Real.sqrt_nonneg (B ^ 2 - 4 * Q ^ 2)]
  have hdiff : 0 ≤ 1 / (4 * B) - s / (B + s) ^ 2 := by
    rw [inv_four_sub_div_sq hB.ne' hbs.ne']; exact div_nonneg (sq_nonneg _) (by positivity)
  calc s / (Real.pi * (B + s) ^ 2)
      = (s / (B + s) ^ 2) / Real.pi := div_mul_eq_div_div_swap s Real.pi ((B + s) ^ 2)
    _ ≤ (1 / (4 * B)) / Real.pi := div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le
    _ = 1 / (4 * Real.pi * B) := by rw [div_div]; ring

/-- Strict charge-variation maximum of `kiselevDustHawkingTemp` at `Q = 0` for `Q ≠ 0`. -/
theorem kiselevDustHawkingTemp_lt_zero_charge {M Q α : ℝ}
    (hB : 0 < 2 * M + α) (hΔ : 4 * Q ^ 2 ≤ (2 * M + α) ^ 2) (hQ : Q ≠ 0) :
    kiselevDustHawkingTemp M Q α < kiselevDustHawkingTemp M 0 α := by
  rw [kiselevDustHawkingTemp_zero_charge hB]
  have hr : 0 < kiselevDustOuterHorizon M Q α := kiselevDustOuterHorizon_pos hB
  rw [kiselevDustHawkingTemp_eq_div_sum (sub_nonneg.mpr hΔ) hr.ne']
  set B : ℝ := 2 * M + α
  set s : ℝ := Real.sqrt (B ^ 2 - 4 * Q ^ 2)
  have hs_sq : s ^ 2 = B ^ 2 - 4 * Q ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hΔ)
  have hbs : 0 < B + s := by linarith [Real.sqrt_nonneg (B ^ 2 - 4 * Q ^ 2)]
  have hs_ne : B - s ≠ 0 := fun h0 ↦ pow_ne_zero 2 hQ
    (by rw [show s = B by linarith] at hs_sq; linarith)
  have hdiff : 0 < 1 / (4 * B) - s / (B + s) ^ 2 := by
    rw [inv_four_sub_div_sq hB.ne' hbs.ne']
    exact div_pos (sq_pos_of_ne_zero hs_ne) (by positivity)
  calc s / (Real.pi * (B + s) ^ 2)
      = (s / (B + s) ^ 2) / Real.pi := div_mul_eq_div_div_swap s Real.pi ((B + s) ^ 2)
    _ < (1 / (4 * B)) / Real.pi := div_lt_div_of_pos_right (by linarith) Real.pi_pos
    _ = 1 / (4 * Real.pi * B) := by rw [div_div]; ring

/-- Strict decrease of `kiselevDustHawkingTemp M Q α` with `|Q|` on `[0, (2M + α) / 2]`. -/
theorem kiselevDustHawkingTemp_strictAnti_abs_charge {M Q₁ Q₂ α : ℝ}
    (hB : 0 < 2 * M + α) (hQlt : |Q₁| < |Q₂|) (hQ₂ : |Q₂| ≤ (2 * M + α) / 2) :
    kiselevDustHawkingTemp M Q₂ α < kiselevDustHawkingTemp M Q₁ α := by
  set B : ℝ := 2 * M + α
  have hQ_sq_lt : 4 * Q₁ ^ 2 < 4 * Q₂ ^ 2 := by nlinarith [sq_abs Q₁, sq_abs Q₂, abs_nonneg Q₁]
  have hQ₂_sq_le : 4 * Q₂ ^ 2 ≤ B ^ 2 := by nlinarith [sq_abs Q₂, abs_nonneg Q₁]
  have hΔ₁ : 0 ≤ B ^ 2 - 4 * Q₁ ^ 2 := by linarith
  have hΔ₂ : 0 ≤ B ^ 2 - 4 * Q₂ ^ 2 := by linarith
  have hr₁ : 0 < kiselevDustOuterHorizon M Q₁ α := kiselevDustOuterHorizon_pos hB
  have hr₂ : 0 < kiselevDustOuterHorizon M Q₂ α := kiselevDustOuterHorizon_pos hB
  rw [kiselevDustHawkingTemp_eq_div_sum hΔ₁ hr₁.ne', kiselevDustHawkingTemp_eq_div_sum hΔ₂ hr₂.ne']
  set s₁ : ℝ := Real.sqrt (B ^ 2 - 4 * Q₁ ^ 2)
  set s₂ : ℝ := Real.sqrt (B ^ 2 - 4 * Q₂ ^ 2)
  have hs_gt : s₂ < s₁ := Real.sqrt_lt_sqrt hΔ₂ (by linarith)
  have hs₁_le_B : s₁ ≤ B := (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hB.le)
  have hs₂_lt_B : s₂ < B := lt_of_lt_of_le hs_gt hs₁_le_B
  have hs₁_nonneg : 0 ≤ s₁ := Real.sqrt_nonneg _
  have hs₂_nonneg : 0 ≤ s₂ := Real.sqrt_nonneg _
  have hbs₁ : 0 < B + s₁ := by linarith
  have hbs₂ : 0 < B + s₂ := by linarith
  have hdiff_neg : s₂ / (B + s₂) ^ 2 - s₁ / (B + s₁) ^ 2 < 0 := by
    rw [div_sq_sub_div_sq hbs₁.ne' hbs₂.ne']
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr hs_gt) (sub_pos.mpr (by nlinarith))) (by positivity)
  calc s₂ / (Real.pi * (B + s₂) ^ 2)
      = (s₂ / (B + s₂) ^ 2) / Real.pi := div_mul_eq_div_div_swap s₂ Real.pi ((B + s₂) ^ 2)
    _ < (s₁ / (B + s₁) ^ 2) / Real.pi := div_lt_div_of_pos_right (by linarith) Real.pi_pos
    _ = s₁ / (Real.pi * (B + s₁) ^ 2) := (div_mul_eq_div_div_swap s₁ Real.pi ((B + s₁) ^ 2)).symm

/-- `StrictAntiOn` formulation of the dust charge decrease on `[0, (2M + α) / 2]`. -/
theorem strictAntiOn_kiselevDustHawkingTemp_charge {M α : ℝ} (hB : 0 < 2 * M + α) :
    StrictAntiOn (fun Q ↦ kiselevDustHawkingTemp M Q α) (Set.Icc 0 ((2 * M + α) / 2)) := by
  rintro Q₁ ⟨hQ₁_lo, _⟩ Q₂ ⟨hQ₂_lo, hQ₂_hi⟩ hlt
  exact kiselevDustHawkingTemp_strictAnti_abs_charge hB
    (by rwa [abs_of_nonneg hQ₁_lo, abs_of_nonneg hQ₂_lo]) (by rwa [abs_of_nonneg hQ₂_lo])

end Papers.arxiv_2510_07263

end
