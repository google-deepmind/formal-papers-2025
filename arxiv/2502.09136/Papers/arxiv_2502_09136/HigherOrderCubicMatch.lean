module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Blaschke, T. Romańczukiewicz, K.
   Sławińska, A. Wereszczyński, "Oscillons from $Q$-balls", arXiv:2502.09136 (v2),
   https://arxiv.org/abs/2502.09136v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09136.HigherOrderMinSub

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Section 6 (Part 5): Cubic Higher-Order Dressed Oscillon and `O(\lambda^3)` Expansion Match

Formalizes the cubic potential (`a_3 = 1, a_4 = a_5 = a_6 = 0`) higher-order dressed oscillon
and its `O(\lambda^3)` expansion from Section 6 of *Oscillons from $Q$-balls*
(`arXiv:2502.09136v2`, Eqs. 1119–1128):
* `cubicDressedTruncated` and `cubicDressedTruncated_eq_hoDressed`: proves that substituting
  `deformedQBall (2 / 25) lam` into `hoDressedOscillon 1 0` yields the closed trigonometric
  expansion `2\sqrt{6/5} r \cos(\omega t) - (4/5) r^2 \cos(2\omega t) + (12/5) r^2 +`
  `(1/5)\sqrt{6/5} r^3 \cos(3\omega t)`.
* `cubicOrder3Approx` and `cubicDressedTruncated_taylor_order3`: formalizes the repaired
  `O(\lambda^3)` approximation (Eqs. 1126–1127 with `\frac{1}{10}\sqrt{3/5}` on
  `\lambda^3 \cos(3\omega t)/\cosh^3(\lambda x)` and the
  `\frac{\lambda^3\cos(\omega t)}{50\sqrt{15}\cosh(\lambda x)}(2 - 1/\cosh^2(\lambda x))`
  correction) and proves a uniform `O(|\lambda|^4)` bound `\le (1/10)|\lambda|^4` over `ℝ^2`
  for `|\lambda| \le 1/2`.
* `erratum_eq1127_cubicDressed_counterexample`: refutes Eq. (1127)'s unscaled `\sqrt{3/5}`
  third-harmonic coefficient directly against `cubicDressedTruncated` at `\lambda = 1/10, (0, 0)`.

## Source correspondence

* `RG_oscillon_long_v9.tex` (`arXiv:2502.09136v2`), Section 6, Eqs. (1119)–(1128).

## Formalization Notes

* Eq. (1127): omits the factor `1/10` on `\sqrt{3/5}\,\lambda^3\cos(3\omega t)/\cosh^3(\lambda x)`
  in `\phi_R^{\mathrm{cubic}}`; refuted directly on `cubicDressedTruncated` in
  `erratum_eq1127_cubicDressed_counterexample`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2502_09136

section CubicHigherOrderMatch

/-- Truncated 5th-order RGPE dressed oscillon for the cubic model (`a_3 = 1, a_4 = a_5 = a_6 = 0`,
`\gamma = 2/25`, `\tilde{\kappa} = \sqrt{5/6}`, Eqs. 1040, 1080, 1124):
`\phi_R^{\mathrm{cubic}}(x, t) = 2\sqrt{6/5}\, r\cos(\omega t) - \frac{4}{5}r^2\cos(2\omega t)`
`+ \frac{12}{5}r^2 + \frac{1}{5}\sqrt{6/5}\, r^3\cos(3\omega t)`
where `r = \lambda / \sqrt{1 + \sqrt{1 - 2\lambda^2/75}\cosh(2\lambda x)}`. -/
def cubicDressedTruncated (lam : ℝ) (p : ℝ × ℝ) : ℝ :=
  let w := Real.sqrt (1 - lam ^ 2)
  let r := lam / Real.sqrt (1 + Real.sqrt (1 - 2 * lam ^ 2 / 75) * Real.cosh (2 * lam * p.1))
  2 * Real.sqrt (6 / 5) * r * Real.cos (w * p.2) -
    (4 / 5) * r ^ 2 * Real.cos (2 * (w * p.2)) +
    (12 / 5) * r ^ 2 +
    (1 / 5) * Real.sqrt (6 / 5) * r ^ 3 * Real.cos (3 * (w * p.2))

/-- Exact derivation of `cubicDressedTruncated` from the general truncated higher-order dressing
map `hoDressedOscillon` applied to the cubic deformed $Q$-ball `deformedQBall (2 / 25) lam`
(Eqs. 1040, 1080, 1121, 1124). -/
theorem cubicDressedTruncated_eq_hoDressed (lam : ℝ) (p : ℝ × ℝ) :
    cubicDressedTruncated lam p =
      hoDressedOscillon 1 0 (deformedQBall (2 / 25) lam) p := by
  have h := hoDressedOscillon_deformedQBall 1 0 (2 / 25) lam p
  dsimp only at h
  have hκ_eq : higherOrderQBallScale 1 0 = Real.sqrt (5 / 6) := by
    rw [higherOrderQBallScale_def]
    congr 1
    norm_num
  have hκ_inv : (higherOrderQBallScale 1 0)⁻¹ = Real.sqrt (6 / 5) := by
    rw [hκ_eq, ← Real.sqrt_inv]
    norm_num
  have hκ_sq : higherOrderQBallScale 1 0 ^ 2 = (6 / 5 : ℝ)⁻¹ := by
    rw [hκ_eq, Real.sq_sqrt (by norm_num)]
    norm_num
  have hκ3_eq : higherOrderQBallScale 1 0 ^ 3 = ((6 / 5) * Real.sqrt (6 / 5))⁻¹ := by
    have hsq : higherOrderQBallScale 1 0 ^ 2 = 5 / 6 := by
      rw [hκ_eq, Real.sq_sqrt (by norm_num)]
    rw [← inv_eq_iff_eq_inv]
    calc (higherOrderQBallScale 1 0 ^ 3)⁻¹
        = (higherOrderQBallScale 1 0 ^ 2)⁻¹ * (higherOrderQBallScale 1 0)⁻¹ := by ring
      _ = (5 / 6 : ℝ)⁻¹ * Real.sqrt (6 / 5) := by rw [hsq, hκ_inv]
      _ = (6 / 5) * Real.sqrt (6 / 5) := by norm_num
  have hα₂ : hoAlpha2 1 = -1 / 3 := by rw [hoAlpha2_def]; norm_num
  have hβ₂ : hoBeta2 1 = 2 := by rw [hoBeta2_def]; norm_num
  have hα₃ : hoAlpha3 1 0 = 1 / 12 := by rw [hoAlpha3_def]; norm_num
  rw [h, hκ_inv, hκ_sq, hκ3_eq, hα₂, hβ₂, hα₃]
  dsimp only [cubicDressedTruncated]
  simp only [div_inv_eq_mul]
  have hD' : 1 + Real.sqrt (1 - 2 * lam ^ 2 / 75) * Real.cosh (2 * lam * p.1) =
      Real.sqrt (1 - (2 / 25) * lam ^ 2 / 3) * Real.cosh (2 * lam * p.1) + 1 := by
    rw [show (2 : ℝ) * lam ^ 2 / 75 = (2 / 25) * lam ^ 2 / 3 by ring, add_comm]
  rw [hD',
    show 2 * (Real.sqrt (1 - lam ^ 2) * p.2) = 2 * Real.sqrt (1 - lam ^ 2) * p.2 by ring,
    show 3 * (Real.sqrt (1 - lam ^ 2) * p.2) = 3 * Real.sqrt (1 - lam ^ 2) * p.2 by ring]
  ring

/-- Repaired `O(\lambda^3)` expansion of the cubic higher-order dressed oscillon (Eqs. 1126–1127
with `\frac{1}{10}\sqrt{3/5}` on `\cos(3\omega t)/\cosh^3(\lambda x)` and the exact
`\frac{\lambda^3\cos(\omega t)}{50\sqrt{15}\cosh(\lambda x)}(2 - 1/\cosh^2(\lambda x))`
correction). -/
def cubicOrder3Approx (lam : ℝ) (p : ℝ × ℝ) : ℝ :=
  let w := Real.sqrt (1 - lam ^ 2)
  let h := Real.cosh (lam * p.1)
  let c := Real.cos (w * p.2)
  Real.sqrt (12 / 5) * lam * (c / h) +
    (2 * lam ^ 2 / 5) * (3 - Real.cos (2 * (w * p.2))) / h ^ 2 +
    (1 / 10) * Real.sqrt (3 / 5) * lam ^ 3 * (Real.cos (3 * (w * p.2)) / h ^ 3) +
    (lam ^ 3 * c / (50 * Real.sqrt 15 * h)) * (2 - 1 / h ^ 2)

private lemma cubicOrder3_hr_eq (lam s h D δ ρ r : ℝ)
    (hh_ge : 1 ≤ h) (hD_ge : D = 1 + s * (2 * h ^ 2 - 1))
    (hδ_eq : δ = (1 - s) * (1 - (2 * h ^ 2)⁻¹)) (hρ_pos : 0 < ρ)
    (hρ2 : ρ ^ 2 = 1 - δ) (hr_def : r = lam / Real.sqrt D) :
    Real.sqrt 2 * r = lam / (h * ρ) := by
  have hh_pos : 0 < h := by linarith
  have hh2_ne : 2 * h ^ 2 ≠ 0 := by positivity
  have hD_eq : D = 2 * h ^ 2 * (1 - δ) := by
    rw [hD_ge, hδ_eq]
    field_simp [hh2_ne]
    ring
  have hD_sqrt : Real.sqrt D = Real.sqrt 2 * h * ρ := by
    rw [hD_eq, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * h ^ 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hh_pos.le,
      ← hρ2, Real.sqrt_sq hρ_pos.le]
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [hr_def, hD_sqrt]
  field_simp [h2ne, hh_pos.ne', hρ_pos.ne']

private lemma cubicOrder3_inv_bounds (lam s h δ ρ : ℝ)
    (hlam : |lam| ≤ 1 / 2)
    (hs2 : s ^ 2 = 1 - 2 * lam ^ 2 / 75)
    (hs_nn : 0 ≤ s)
    (hh_ge : 1 ≤ h)
    (hδ_def : δ = (1 - s) * (1 - (2 * h ^ 2)⁻¹))
    (hρ2 : ρ ^ 2 = 1 - δ)
    (hρ_pos : 0 < ρ) :
    0 ≤ δ ∧ δ ≤ (4 / 225) * lam ^ 2 ∧
      |δ - (lam ^ 2 / 75) * (1 - (2 * h ^ 2)⁻¹)| ≤ (1 / 1000) * lam ^ 4 ∧
      |ρ⁻¹ - (1 + δ / 2)| ≤ 2 * δ ^ 2 ∧
      |ρ⁻¹ ^ 2 - 1| ≤ (3 / 2) * δ ∧
      |ρ⁻¹ ^ 3 - 1| ≤ 5 * δ := by
  have hlam2 : lam ^ 2 ≤ 1 / 4 := by
    have h1 := sq_le_sq.mpr (show |lam| ≤ |(1 / 2 : ℝ)| by
      rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)])
    linarith only [h1]
  have hs_ge : 1 / 2 ≤ s := by
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ s ^ 2 := by linarith only [hs2, hlam2]
    nlinarith [hs_nn, hsq]
  have hs_le : s ≤ 1 := by
    have hsq : s ^ 2 ≤ 1 ^ 2 := by linarith only [hs2, sq_nonneg lam]
    nlinarith [hs_nn, hsq]
  have h1ms : 1 - s = (2 * lam ^ 2 / 75) / (1 + s) := by
    have hne : 1 + s ≠ 0 := by linarith only [hs_nn]
    field_simp [hne]
    linarith only [hs2]
  have h1ms_nn : 0 ≤ 1 - s := by linarith only [hs_le]
  have h1ms_le : 1 - s ≤ (4 / 225) * lam ^ 2 := by
    rw [h1ms, div_le_iff₀ (by linarith only [hs_nn] : 0 < 1 + s)]
    have h32 : 3 / 2 ≤ 1 + s := by linarith only [hs_ge]
    calc 2 * lam ^ 2 / 75 = ((4 / 225) * lam ^ 2) * (3 / 2) := by ring
      _ ≤ ((4 / 225) * lam ^ 2) * (1 + s) := mul_le_mul_of_nonneg_left h32 (by positivity)
  have h2h2_ge1 : 1 ≤ 2 * h ^ 2 := by
    have hh2 : 1 ≤ h ^ 2 := one_le_pow₀ hh_ge
    linarith only [hh2]
  have hfac_nn : 0 ≤ 1 - (2 * h ^ 2)⁻¹ := by
    have hle : (2 * h ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2h2_ge1
    linarith only [hle]
  have hfac_le1 : 1 - (2 * h ^ 2)⁻¹ ≤ 1 := by
    have hnn : 0 ≤ (2 * h ^ 2)⁻¹ := by positivity
    linarith only [hnn]
  have hδ_nn : 0 ≤ δ := by rw [hδ_def]; exact mul_nonneg h1ms_nn hfac_nn
  have hδ_le : δ ≤ (4 / 225) * lam ^ 2 := by
    calc δ = (1 - s) * (1 - (2 * h ^ 2)⁻¹) := hδ_def
      _ ≤ (1 - s) * 1 := mul_le_mul_of_nonneg_left hfac_le1 h1ms_nn
      _ ≤ (4 / 225) * lam ^ 2 := by linarith only [h1ms_le]
  have hδ_le_third : δ ≤ 1 / 3 := by linarith only [hδ_le, hlam2]
  have hρ_ge : 4 / 5 ≤ ρ := by
    have hsq : (4 / 5 : ℝ) ^ 2 ≤ ρ ^ 2 := by linarith only [hρ2, hδ_le_third]
    nlinarith [hρ_pos.le, hsq]
  have hρ_le1 : ρ ≤ 1 := by
    have hsq : ρ ^ 2 ≤ 1 ^ 2 := by linarith only [hρ2, hδ_nn]
    nlinarith [hρ_pos.le, hsq]
  have hδ_err : |δ - (lam ^ 2 / 75) * (1 - (2 * h ^ 2)⁻¹)| ≤ (1 / 1000) * lam ^ 4 := by
    have h1ms_err : (1 - s) - lam ^ 2 / 75 = (1 - s) ^ 2 / 2 := by linarith only [hs2]
    have hdiff : δ - (lam ^ 2 / 75) * (1 - (2 * h ^ 2)⁻¹) =
        ((1 - s) ^ 2 / 2) * (1 - (2 * h ^ 2)⁻¹) := by
      rw [hδ_def, ← h1ms_err]; ring
    rw [hdiff, abs_of_nonneg (mul_nonneg (by positivity) hfac_nn)]
    have h1ms2 : (1 - s) ^ 2 ≤ ((4 / 225) * lam ^ 2) ^ 2 :=
      pow_le_pow_left₀ h1ms_nn h1ms_le 2
    have hq : (1 - s) ^ 2 / 2 ≤ (1 / 1000) * lam ^ 4 := by
      have h1 : ((4 / 225 : ℝ) * lam ^ 2) ^ 2 / 2 = (8 / 50625) * lam ^ 4 := by ring
      have h2 : (8 / 50625 : ℝ) * lam ^ 4 ≤ (1 / 1000) * lam ^ 4 :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      linarith only [h1ms2, h1, h2]
    calc ((1 - s) ^ 2 / 2) * (1 - (2 * h ^ 2)⁻¹)
        ≤ ((1 / 1000) * lam ^ 4) * 1 := mul_le_mul hq hfac_le1 hfac_nn (by positivity)
      _ = (1 / 1000) * lam ^ 4 := mul_one _
  have hρ_inv1 : |ρ⁻¹ - (1 + δ / 2)| ≤ 2 * δ ^ 2 := by
    have hne : ρ ≠ 0 := hρ_pos.ne'
    have hδ1 : 1 ≤ 1 + δ / 2 := by linarith only [hδ_nn]
    have hρ_mul : 4 / 5 ≤ ρ * (1 + δ / 2) := by
      calc (4 / 5 : ℝ) = (4 / 5) * 1 := by norm_num
        _ ≤ ρ * (1 + δ / 2) := mul_le_mul hρ_ge hδ1 zero_le_one hρ_pos.le
    have h1_pos : 0 < 1 + ρ * (1 + δ / 2) := by linarith only [hρ_mul]
    have hden_pos : 0 < ρ * (1 + ρ * (1 + δ / 2)) := mul_pos hρ_pos h1_pos
    have hid : ρ⁻¹ - (1 + δ / 2) =
        δ ^ 2 * (3 / 4 + δ / 4) / (ρ * (1 + ρ * (1 + δ / 2))) := by
      have hnum : 1 - ρ ^ 2 * (1 + δ / 2) ^ 2 = δ ^ 2 * (3 / 4 + δ / 4) := by
        rw [hρ2]; ring
      field_simp [hne, h1_pos.ne']
      linarith only [hnum]
    rw [hid, abs_of_nonneg (div_nonneg (by positivity) hden_pos.le), div_le_iff₀ hden_pos]
    have hlb : 1 ≤ ρ * (1 + ρ * (1 + δ / 2)) := by
      have h1 : 9 / 5 ≤ 1 + ρ * (1 + δ / 2) := by linarith only [hρ_mul]
      calc (1 : ℝ) ≤ (4 / 5) * (9 / 5) := by norm_num
        _ ≤ ρ * (1 + ρ * (1 + δ / 2)) := mul_le_mul hρ_ge h1 (by norm_num) hρ_pos.le
    have hub : 3 / 4 + δ / 4 ≤ 1 := by linarith only [hδ_le_third]
    have hδ2_nn : 0 ≤ δ ^ 2 := sq_nonneg δ
    calc δ ^ 2 * (3 / 4 + δ / 4) ≤ δ ^ 2 * 1 := mul_le_mul_of_nonneg_left hub hδ2_nn
      _ ≤ 2 * δ ^ 2 * 1 := by linarith only [hδ2_nn]
      _ ≤ 2 * δ ^ 2 * (ρ * (1 + ρ * (1 + δ / 2))) :=
          mul_le_mul_of_nonneg_left hlb (by positivity)
  have hρ_inv2 : |ρ⁻¹ ^ 2 - 1| ≤ (3 / 2) * δ := by
    have hne : ρ ≠ 0 := hρ_pos.ne'
    have hid : ρ⁻¹ ^ 2 - 1 = δ / ρ ^ 2 := by
      have hδ_eq : δ = 1 - ρ ^ 2 := by linarith only [hρ2]
      rw [hδ_eq]; field_simp [hne]
    rw [hid, abs_of_nonneg (div_nonneg hδ_nn (sq_nonneg ρ)), div_le_iff₀ (sq_pos_of_pos hρ_pos)]
    have hρ2_ge : 2 / 3 ≤ ρ ^ 2 := by linarith only [hρ2, hδ_le_third]
    calc δ = ((3 / 2) * δ) * (2 / 3) := by ring
      _ ≤ ((3 / 2) * δ) * ρ ^ 2 := mul_le_mul_of_nonneg_left hρ2_ge (by positivity)
  have hρ_inv3 : |ρ⁻¹ ^ 3 - 1| ≤ 5 * δ := by
    have hne : ρ ≠ 0 := hρ_pos.ne'
    have hden_pos : 0 < ρ ^ 3 * (1 + ρ) := by positivity
    have hid : ρ⁻¹ ^ 3 - 1 = δ * (1 + ρ + ρ ^ 2) / (ρ ^ 3 * (1 + ρ)) := by
      have hden_ne : 1 + ρ ≠ 0 := by linarith only [hρ_pos]
      have hnum : 1 + ρ - ρ ^ 3 * (1 + ρ) = δ * (1 + ρ + ρ ^ 2) := by
        have hδ_eq : δ = 1 - ρ ^ 2 := by linarith only [hρ2]
        rw [hδ_eq]; ring
      rw [eq_div_iff (mul_ne_zero (pow_ne_zero 3 hne) hden_ne)]
      calc (ρ⁻¹ ^ 3 - 1) * (ρ ^ 3 * (1 + ρ))
          = (ρ⁻¹ * ρ) ^ 3 * (1 + ρ) - ρ ^ 3 * (1 + ρ) := by ring
        _ = 1 ^ 3 * (1 + ρ) - ρ ^ 3 * (1 + ρ) := by rw [inv_mul_cancel₀ hne]
        _ = 1 + ρ - ρ ^ 3 * (1 + ρ) := by ring
        _ = δ * (1 + ρ + ρ ^ 2) := hnum
    rw [hid, abs_of_nonneg (div_nonneg (by positivity) hden_pos.le), div_le_iff₀ hden_pos]
    have hρ2_le1 : ρ ^ 2 ≤ 1 := by linarith only [hρ2, hδ_nn]
    have hnum_le : 1 + ρ + ρ ^ 2 ≤ 3 := by linarith only [hρ_le1, hρ2_le1]
    have hρ3_ge : (4 / 5 : ℝ) ^ 3 ≤ ρ ^ 3 := pow_le_pow_left₀ (by norm_num) hρ_ge 3
    have hden_ge : 576 / 625 ≤ ρ ^ 3 * (1 + ρ) := by
      have h1 : 9 / 5 ≤ 1 + ρ := by linarith only [hρ_ge]
      calc (576 / 625 : ℝ) = (4 / 5 : ℝ) ^ 3 * (9 / 5) := by norm_num
        _ ≤ ρ ^ 3 * (1 + ρ) := mul_le_mul hρ3_ge h1 (by norm_num) (by positivity)
    calc δ * (1 + ρ + ρ ^ 2) ≤ δ * 3 := mul_le_mul_of_nonneg_left hnum_le hδ_nn
      _ ≤ (5 * δ) * (576 / 625) := by linarith only [hδ_nn]
      _ ≤ (5 * δ) * (ρ ^ 3 * (1 + ρ)) := mul_le_mul_of_nonneg_left hden_ge (by positivity)
  exact ⟨hδ_nn, hδ_le, hδ_err, hρ_inv1, hρ_inv2, hρ_inv3⟩

private lemma cubicOrder3_split_id (lam h c c2 c3 δ ρ r : ℝ)
    (hh_pos : 0 < h) (hr_eq : Real.sqrt 2 * r = lam / (h * ρ)) :
    (2 * Real.sqrt (6 / 5) * r * c - (4 / 5) * r ^ 2 * c2 + (12 / 5) * r ^ 2 +
        (1 / 5) * Real.sqrt (6 / 5) * r ^ 3 * c3) -
      (Real.sqrt (12 / 5) * lam * (c / h) + (2 * lam ^ 2 / 5) * (3 - c2) / h ^ 2 +
        (1 / 10) * Real.sqrt (3 / 5) * lam ^ 3 * (c3 / h ^ 3) +
        (lam ^ 3 * c / (50 * Real.sqrt 15 * h)) * (2 - 1 / h ^ 2)) =
      (Real.sqrt (12 / 5) * lam * (c / h)) *
          ((ρ⁻¹ - (1 + δ / 2)) + (1 / 2) * (δ - (lam ^ 2 / 75) * (1 - (2 * h ^ 2)⁻¹))) +
        ((2 * lam ^ 2 / 5) * (3 - c2) / h ^ 2) * (ρ⁻¹ ^ 2 - 1) +
        ((1 / 10) * Real.sqrt (3 / 5) * lam ^ 3 * (c3 / h ^ 3)) * (ρ⁻¹ ^ 3 - 1) := by
  have hr_sq : 2 * r ^ 2 = lam ^ 2 / (h ^ 2 * ρ ^ 2) := by
    calc 2 * r ^ 2 = (Real.sqrt 2 * r) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
      _ = (lam / (h * ρ)) ^ 2 := by rw [hr_eq]
      _ = lam ^ 2 / (h ^ 2 * ρ ^ 2) := by ring
  have hrad1 : 2 * Real.sqrt (6 / 5) = Real.sqrt (12 / 5) * Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 12 / 5),
      show (12 / 5 : ℝ) * 2 = 24 / 5 by norm_num,
      show (24 / 5 : ℝ) = 2 ^ 2 * (6 / 5) by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hrad3 : (1 / 5 : ℝ) * Real.sqrt (6 / 5) =
      (1 / 10 : ℝ) * Real.sqrt (3 / 5) * (2 * Real.sqrt 2) := by
    have h2 : Real.sqrt (3 / 5) * Real.sqrt 2 = Real.sqrt (6 / 5) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 5)]
      congr 1; norm_num
    calc (1 / 5 : ℝ) * Real.sqrt (6 / 5)
        = (1 / 5) * (Real.sqrt (3 / 5) * Real.sqrt 2) := by rw [h2]
      _ = (1 / 10) * Real.sqrt (3 / 5) * (2 * Real.sqrt 2) := by ring
  have hrad_corr : Real.sqrt (12 / 5) / 150 = 1 / (25 * Real.sqrt 15) := by
    have hs15 : Real.sqrt (12 / 5) * Real.sqrt 15 = 6 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 12 / 5),
        show (12 / 5 : ℝ) * 15 = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hne : Real.sqrt 15 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]
    linarith only [hs15]
  have hdressed :
      2 * Real.sqrt (6 / 5) * r * c - (4 / 5) * r ^ 2 * c2 + (12 / 5) * r ^ 2 +
        (1 / 5) * Real.sqrt (6 / 5) * r ^ 3 * c3 =
      (Real.sqrt (12 / 5) * lam * (c / h)) * ρ⁻¹ +
        ((2 * lam ^ 2 / 5) * (3 - c2) / h ^ 2) * ρ⁻¹ ^ 2 +
        ((1 / 10) * Real.sqrt (3 / 5) * lam ^ 3 * (c3 / h ^ 3)) * ρ⁻¹ ^ 3 := by
    have h1 : 2 * Real.sqrt (6 / 5) * r * c = (Real.sqrt (12 / 5) * lam * (c / h)) * ρ⁻¹ := by
      rw [hrad1]
      calc Real.sqrt (12 / 5) * Real.sqrt 2 * r * c
          = Real.sqrt (12 / 5) * (Real.sqrt 2 * r) * c := by ring
        _ = Real.sqrt (12 / 5) * (lam / (h * ρ)) * c := by rw [hr_eq]
        _ = (Real.sqrt (12 / 5) * lam * (c / h)) * ρ⁻¹ := by ring
    have h2 : -(4 / 5 * r ^ 2 * c2) + (12 / 5) * r ^ 2 =
        ((2 * lam ^ 2 / 5) * (3 - c2) / h ^ 2) * ρ⁻¹ ^ 2 := by
      calc -(4 / 5 * r ^ 2 * c2) + (12 / 5) * r ^ 2
          = ((2 / 5) * (3 - c2)) * (2 * r ^ 2) := by ring
        _ = ((2 / 5) * (3 - c2)) * (lam ^ 2 / (h ^ 2 * ρ ^ 2)) := by rw [hr_sq]
        _ = ((2 * lam ^ 2 / 5) * (3 - c2) / h ^ 2) * ρ⁻¹ ^ 2 := by ring
    have h3 : (1 / 5) * Real.sqrt (6 / 5) * r ^ 3 * c3 =
        ((1 / 10) * Real.sqrt (3 / 5) * lam ^ 3 * (c3 / h ^ 3)) * ρ⁻¹ ^ 3 := by
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [hrad3]
      calc (1 / 10) * Real.sqrt (3 / 5) * (2 * Real.sqrt 2) * r ^ 3 * c3
          = (1 / 10) * Real.sqrt (3 / 5) * ((Real.sqrt 2) ^ 2 * Real.sqrt 2) * r ^ 3 * c3 := by
              rw [hsq2]
        _ = (1 / 10) * Real.sqrt (3 / 5) * (Real.sqrt 2 * r) ^ 3 * c3 := by ring
        _ = (1 / 10) * Real.sqrt (3 / 5) * (lam / (h * ρ)) ^ 3 * c3 := by rw [hr_eq]
        _ = ((1 / 10) * Real.sqrt (3 / 5) * lam ^ 3 * (c3 / h ^ 3)) * ρ⁻¹ ^ 3 := by ring
    have hb (t₁ t₂ t₃ t₄ : ℝ) : t₁ - t₂ + t₃ + t₄ = t₁ + (-t₂ + t₃) + t₄ := by ring
    rw [hb, h1, h2, h3]
  have happrox :
      Real.sqrt (12 / 5) * lam * (c / h) + (2 * lam ^ 2 / 5) * (3 - c2) / h ^ 2 +
        (1 / 10) * Real.sqrt (3 / 5) * lam ^ 3 * (c3 / h ^ 3) +
        (lam ^ 3 * c / (50 * Real.sqrt 15 * h)) * (2 - 1 / h ^ 2) =
      (Real.sqrt (12 / 5) * lam * (c / h)) *
          (1 + (lam ^ 2 / 150) * (1 - (2 * h ^ 2)⁻¹)) +
        ((2 * lam ^ 2 / 5) * (3 - c2) / h ^ 2) +
        ((1 / 10) * Real.sqrt (3 / 5) * lam ^ 3 * (c3 / h ^ 3)) := by
    have hcorr : (lam ^ 3 * c / (50 * Real.sqrt 15 * h)) * (2 - 1 / h ^ 2) =
        (Real.sqrt (12 / 5) * lam * (c / h)) * ((lam ^ 2 / 150) * (1 - (2 * h ^ 2)⁻¹)) := by
      have heq : 2 - 1 / h ^ 2 = 2 * (1 - (2 * h ^ 2)⁻¹) := by field_simp [hh_pos.ne']
      rw [heq]
      calc lam ^ 3 * c / (50 * Real.sqrt 15 * h) * (2 * (1 - (2 * h ^ 2)⁻¹))
          = (1 / (25 * Real.sqrt 15)) * lam ^ 3 * (c / h) * (1 - (2 * h ^ 2)⁻¹) := by ring
        _ = (Real.sqrt (12 / 5) / 150) * lam ^ 3 * (c / h) * (1 - (2 * h ^ 2)⁻¹) := by
              rw [← hrad_corr]
        _ = (Real.sqrt (12 / 5) * lam * (c / h)) * ((lam ^ 2 / 150) * (1 - (2 * h ^ 2)⁻¹)) := by
              ring
    have ha (t₁ t₂ t₃ k : ℝ) : (t₁ + t₂ + t₃) + t₁ * k = t₁ * (1 + k) + t₂ + t₃ := by ring
    rw [hcorr, ha]
  rw [hdressed, happrox]
  have hsplit_alg (a1 e1 e2 a2 a3 p1 p2 p3 : ℝ) :
      (a1 * p1 + a2 * p2 + a3 * p3) - (a1 * (1 + e2 / 2) + a2 + a3) =
        a1 * ((p1 - (1 + e1 / 2)) + (1 / 2) * (e1 - e2)) +
          a2 * (p2 - 1) + a3 * (p3 - 1) := by ring
  have hhalf : (lam ^ 2 / 75 * (1 - (2 * h ^ 2)⁻¹)) / 2 =
      (lam ^ 2 / 150) * (1 - (2 * h ^ 2)⁻¹) := by ring
  rw [← hhalf]
  exact hsplit_alg (Real.sqrt (12 / 5) * lam * (c / h)) δ
    (lam ^ 2 / 75 * (1 - (2 * h ^ 2)⁻¹))
    ((2 * lam ^ 2 / 5) * (3 - c2) / h ^ 2)
    ((1 / 10) * Real.sqrt (3 / 5) * lam ^ 3 * (c3 / h ^ 3))
    ρ⁻¹ (ρ⁻¹ ^ 2) (ρ⁻¹ ^ 3)

private lemma cubicOrder3_bound_core (lam s h c c2 c3 δ ρ r : ℝ)
    (hlam : |lam| ≤ 1 / 2)
    (hs2 : s ^ 2 = 1 - 2 * lam ^ 2 / 75)
    (hs_nn : 0 ≤ s)
    (hh_ge : 1 ≤ h)
    (hc_abs : |c| ≤ 1)
    (hc2_abs : |c2| ≤ 1)
    (hc3_abs : |c3| ≤ 1)
    (hδ_def : δ = (1 - s) * (1 - (2 * h ^ 2)⁻¹))
    (hρ2 : ρ ^ 2 = 1 - δ)
    (hρ_pos : 0 < ρ)
    (hr_eq : Real.sqrt 2 * r = lam / (h * ρ)) :
    |(2 * Real.sqrt (6 / 5) * r * c - (4 / 5) * r ^ 2 * c2 + (12 / 5) * r ^ 2 +
        (1 / 5) * Real.sqrt (6 / 5) * r ^ 3 * c3) -
      (Real.sqrt (12 / 5) * lam * (c / h) + (2 * lam ^ 2 / 5) * (3 - c2) / h ^ 2 +
        (1 / 10) * Real.sqrt (3 / 5) * lam ^ 3 * (c3 / h ^ 3) +
        (lam ^ 3 * c / (50 * Real.sqrt 15 * h)) * (2 - 1 / h ^ 2))| ≤
      (1 / 10) * |lam| ^ 4 := by
  have hh_pos : 0 < h := by linarith only [hh_ge]
  obtain ⟨hδ_nn, hδ_le, hδ_err, hρ_inv1, hρ_inv2, hρ_inv3⟩ :=
    cubicOrder3_inv_bounds lam s h δ ρ hlam hs2 hs_nn hh_ge hδ_def hρ2 hρ_pos
  rw [cubicOrder3_split_id lam h c c2 c3 δ ρ r hh_pos hr_eq]
  have hlam2_eq : lam ^ 2 = |lam| ^ 2 := (sq_abs lam).symm
  have hlam4_eq : lam ^ 4 = |lam| ^ 4 := by
    calc lam ^ 4 = (lam ^ 2) ^ 2 := by ring
      _ = (|lam| ^ 2) ^ 2 := by rw [hlam2_eq]
      _ = |lam| ^ 4 := by ring
  have hlam5_le : |lam| ^ 5 ≤ |lam| ^ 4 := by
    have h1 : |lam| ≤ 1 := by linarith only [hlam]
    calc |lam| ^ 5 = |lam| ^ 4 * |lam| := by ring
      _ ≤ |lam| ^ 4 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = |lam| ^ 4 := mul_one _
  have hterm1 : |(Real.sqrt (12 / 5) * lam * (c / h)) *
      ((ρ⁻¹ - (1 + δ / 2)) + (1 / 2) * (δ - (lam ^ 2 / 75) * (1 - (2 * h ^ 2)⁻¹)))| ≤
      (1 / 100) * |lam| ^ 4 := by
    rw [abs_mul]
    have hrt : Real.sqrt (12 / 5) ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hch : |c / h| ≤ 1 := by
      rw [abs_div, abs_of_pos hh_pos, div_le_one hh_pos]
      linarith only [hc_abs, hh_ge]
    have hf1 : |Real.sqrt (12 / 5) * lam * (c / h)| ≤ 2 * |lam| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc Real.sqrt (12 / 5) * |lam| * |c / h|
          ≤ 2 * |lam| * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hrt (abs_nonneg _)) hch
              (abs_nonneg _) (by positivity)
        _ = 2 * |lam| := mul_one _
    have hδ2_le : δ ^ 2 ≤ (1 / 3000) * |lam| ^ 4 := by
      have h1 : δ ^ 2 ≤ ((4 / 225) * lam ^ 2) ^ 2 := pow_le_pow_left₀ hδ_nn hδ_le 2
      have h2 : ((4 / 225 : ℝ) * lam ^ 2) ^ 2 ≤ (1 / 3000) * lam ^ 4 := by
        have hnn : 0 ≤ lam ^ 4 := by positivity
        linarith only [hnn, show (16 / 50625 : ℝ) ≤ 1 / 3000 by norm_num]
      exact (h1.trans h2).trans_eq (by rw [hlam4_eq])
    have hf2 : |(ρ⁻¹ - (1 + δ / 2)) + (1 / 2) * (δ - (lam ^ 2 / 75) * (1 - (2 * h ^ 2)⁻¹))| ≤
        (1 / 500) * |lam| ^ 4 := by
      have htri := abs_add_le (ρ⁻¹ - (1 + δ / 2))
        ((1 / 2) * (δ - (lam ^ 2 / 75) * (1 - (2 * h ^ 2)⁻¹)))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
      have ha : |ρ⁻¹ - (1 + δ / 2)| ≤ (2 / 3000) * |lam| ^ 4 :=
        hρ_inv1.trans (by linarith only [hδ2_le])
      rw [hlam4_eq] at hδ_err
      have hb : (1 / 2) * |δ - (lam ^ 2 / 75) * (1 - (2 * h ^ 2)⁻¹)| ≤ (1 / 2000) * |lam| ^ 4 := by
        linarith only [hδ_err]
      linarith only [htri, ha, hb, show (0 : ℝ) ≤ |lam| ^ 4 by positivity]
    calc |Real.sqrt (12 / 5) * lam * (c / h)| *
          |(ρ⁻¹ - (1 + δ / 2)) + (1 / 2) * (δ - (lam ^ 2 / 75) * (1 - (2 * h ^ 2)⁻¹))|
        ≤ (2 * |lam|) * ((1 / 500) * |lam| ^ 4) :=
          mul_le_mul hf1 hf2 (abs_nonneg _) (by positivity)
      _ = (1 / 250) * |lam| ^ 5 := by ring
      _ ≤ (1 / 100) * |lam| ^ 4 := by
          linarith only [hlam5_le, show 0 ≤ |lam| ^ 5 by positivity]
  have hterm2 : |((2 * lam ^ 2 / 5) * (3 - c2) / h ^ 2) * (ρ⁻¹ ^ 2 - 1)| ≤
      (1 / 20) * |lam| ^ 4 := by
    rw [abs_mul]
    have hcos_le : |3 - c2| ≤ 4 := by
      have h1 := abs_sub (3 : ℝ) c2
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h1
      linarith only [h1, hc2_abs]
    have hh2_ge : 1 ≤ h ^ 2 := one_le_pow₀ hh_ge
    have hf1 : |(2 * lam ^ 2 / 5) * (3 - c2) / h ^ 2| ≤ (8 / 5) * |lam| ^ 2 := by
      rw [abs_div, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_pow, abs_of_pos (sq_pos_of_pos hh_pos)]
      have hnum : (2 * |lam| ^ 2 / 5) * |3 - c2| ≤ (8 / 5) * |lam| ^ 2 := by
        calc (2 * |lam| ^ 2 / 5) * |3 - c2|
            ≤ (2 * |lam| ^ 2 / 5) * 4 := mul_le_mul_of_nonneg_left hcos_le (by positivity)
          _ = (8 / 5) * |lam| ^ 2 := by ring
      calc ((2 * |lam| ^ 2 / 5) * |3 - c2|) / h ^ 2
          ≤ ((8 / 5) * |lam| ^ 2) / h ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ ((8 / 5) * |lam| ^ 2) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hh2_ge
        _ = (8 / 5) * |lam| ^ 2 := div_one _
    have hf2 : |ρ⁻¹ ^ 2 - 1| ≤ (2 / 75) * |lam| ^ 2 := by
      rw [hlam2_eq] at hδ_le
      calc |ρ⁻¹ ^ 2 - 1| ≤ (3 / 2) * δ := hρ_inv2
        _ ≤ (3 / 2) * ((4 / 225) * |lam| ^ 2) := mul_le_mul_of_nonneg_left hδ_le (by norm_num)
        _ = (2 / 75) * |lam| ^ 2 := by ring
    calc |(2 * lam ^ 2 / 5) * (3 - c2) / h ^ 2| * |ρ⁻¹ ^ 2 - 1|
        ≤ ((8 / 5) * |lam| ^ 2) * ((2 / 75) * |lam| ^ 2) :=
          mul_le_mul hf1 hf2 (abs_nonneg _) (by positivity)
      _ = (16 / 375) * |lam| ^ 4 := by ring
      _ ≤ (1 / 20) * |lam| ^ 4 := by
          have hnn : 0 ≤ |lam| ^ 4 := by positivity
          linarith only [hnn]
  have hterm3 : |((1 / 10) * Real.sqrt (3 / 5) * lam ^ 3 * (c3 / h ^ 3)) * (ρ⁻¹ ^ 3 - 1)| ≤
      (1 / 100) * |lam| ^ 4 := by
    rw [abs_mul]
    have hrt : Real.sqrt (3 / 5) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hc3h3 : |c3 / h ^ 3| ≤ 1 := by
      rw [abs_div, abs_of_pos (pow_pos hh_pos 3), div_le_one (pow_pos hh_pos 3)]
      calc |c3| ≤ 1 := hc3_abs
        _ ≤ h ^ 3 := one_le_pow₀ hh_ge
    have hf1 : |(1 / 10) * Real.sqrt (3 / 5) * lam ^ 3 * (c3 / h ^ 3)| ≤ (1 / 10) * |lam| ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10),
        abs_of_nonneg (Real.sqrt_nonneg _), abs_pow]
      calc (1 / 10) * Real.sqrt (3 / 5) * |lam| ^ 3 * |c3 / h ^ 3|
          ≤ (1 / 10) * 1 * |lam| ^ 3 * 1 := by gcongr
        _ = (1 / 10) * |lam| ^ 3 := by ring
    have hf2 : |ρ⁻¹ ^ 3 - 1| ≤ (4 / 45) * |lam| ^ 2 := by
      rw [hlam2_eq] at hδ_le
      calc |ρ⁻¹ ^ 3 - 1| ≤ 5 * δ := hρ_inv3
        _ ≤ 5 * ((4 / 225) * |lam| ^ 2) := mul_le_mul_of_nonneg_left hδ_le (by norm_num)
        _ = (4 / 45) * |lam| ^ 2 := by ring
    calc |(1 / 10) * Real.sqrt (3 / 5) * lam ^ 3 * (c3 / h ^ 3)| * |ρ⁻¹ ^ 3 - 1|
        ≤ ((1 / 10) * |lam| ^ 3) * ((4 / 45) * |lam| ^ 2) :=
          mul_le_mul hf1 hf2 (abs_nonneg _) (by positivity)
      _ = (4 / 450) * |lam| ^ 5 := by ring
      _ ≤ (1 / 100) * |lam| ^ 4 := by
          linarith only [hlam5_le, show 0 ≤ |lam| ^ 5 by positivity]
  have htri : |((Real.sqrt (12 / 5) * lam * (c / h)) *
          ((ρ⁻¹ - (1 + δ / 2)) + (1 / 2) * (δ - (lam ^ 2 / 75) * (1 - (2 * h ^ 2)⁻¹))) +
        ((2 * lam ^ 2 / 5) * (3 - c2) / h ^ 2) * (ρ⁻¹ ^ 2 - 1)) +
        ((1 / 10) * Real.sqrt (3 / 5) * lam ^ 3 * (c3 / h ^ 3)) * (ρ⁻¹ ^ 3 - 1)| ≤
      |(Real.sqrt (12 / 5) * lam * (c / h)) *
          ((ρ⁻¹ - (1 + δ / 2)) + (1 / 2) * (δ - (lam ^ 2 / 75) * (1 - (2 * h ^ 2)⁻¹)))| +
        |((2 * lam ^ 2 / 5) * (3 - c2) / h ^ 2) * (ρ⁻¹ ^ 2 - 1)| +
        |((1 / 10) * Real.sqrt (3 / 5) * lam ^ 3 * (c3 / h ^ 3)) * (ρ⁻¹ ^ 3 - 1)| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith only [htri, hterm1, hterm2, hterm3, show (0 : ℝ) ≤ |lam| ^ 4 by positivity]


/-- Uniform `O(|\lambda|^4)` approximation of `cubicDressedTruncated` by `cubicOrder3Approx`
(Section 6, Eqs. 1124–1128): for all `|\lambda| \le 1/2` and all `(x, t) \in \mathbb{R}^2`,
`|\phi_R^{\mathrm{cubic}}(\lambda, x, t) - \phi_{\mathrm{approx}}^{\mathrm{cubic}}(\lambda, x, t)|`
`\le \frac{1}{10}|\lambda|^4` (the sharp remainder order for the cubic `O(\lambda^3)`
truncation due to the quadratic `\lambda^2` harmonics). -/
theorem cubicDressedTruncated_taylor_order3 {lam : ℝ} (hlam : |lam| ≤ 1 / 2) (p : ℝ × ℝ) :
    |cubicDressedTruncated lam p - cubicOrder3Approx lam p| ≤ (1 / 10) * |lam| ^ 4 := by
  have hlam2 : lam ^ 2 ≤ 1 / 4 := by
    have := sq_le_sq.mpr (show |lam| ≤ |(1 / 2 : ℝ)| by simpa using hlam)
    linarith
  have hs_nn : 0 ≤ Real.sqrt (1 - 2 * lam ^ 2 / 75) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (1 - 2 * lam ^ 2 / 75) ^ 2 = 1 - 2 * lam ^ 2 / 75 :=
    Real.sq_sqrt (by linarith)
  have hs_ge : 3 / 4 ≤ Real.sqrt (1 - 2 * lam ^ 2 / 75) := by
    have h1 : (3 / 4 : ℝ) ^ 2 ≤ 1 - 2 * lam ^ 2 / 75 := by linarith
    calc (3 / 4 : ℝ) = Real.sqrt ((3 / 4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (1 - 2 * lam ^ 2 / 75) := Real.sqrt_le_sqrt h1
  have hh_ge : 1 ≤ Real.cosh (lam * p.1) := Real.one_le_cosh _
  have hcosh2 : Real.cosh (2 * lam * p.1) = 2 * Real.cosh (lam * p.1) ^ 2 - 1 := by
    have hc := Real.cosh_two_mul (lam * p.1)
    have hsq := Real.cosh_sq_sub_sinh_sq (lam * p.1)
    have heq : 2 * lam * p.1 = 2 * (lam * p.1) := by ring
    rw [heq]
    linarith
  have hD_ge : 1 + Real.sqrt (1 - 2 * lam ^ 2 / 75) * Real.cosh (2 * lam * p.1) =
      1 + Real.sqrt (1 - 2 * lam ^ 2 / 75) * (2 * Real.cosh (lam * p.1) ^ 2 - 1) := by
    rw [hcosh2]
  let w := Real.sqrt (1 - lam ^ 2)
  let s := Real.sqrt (1 - 2 * lam ^ 2 / 75)
  let h := Real.cosh (lam * p.1)
  let δ := (1 - s) * (1 - (2 * h ^ 2)⁻¹)
  let ρ := Real.sqrt (1 - δ)
  have hδ_le : δ ≤ 1 / 3 := by
    have hfac1 : 1 - (2 * h ^ 2)⁻¹ ≤ 1 := by
      have : 0 ≤ (2 * h ^ 2)⁻¹ := by positivity
      linarith
    have hfac0 : 0 ≤ 1 - (2 * h ^ 2)⁻¹ := by
      have h2h2 : 1 ≤ 2 * h ^ 2 := by
        have : 1 ≤ h ^ 2 := one_le_pow₀ hh_ge
        linarith
      have : (2 * h ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2h2
      linarith
    have h1ms_le : 1 - s ≤ 1 / 3 := by linarith
    calc δ = (1 - s) * (1 - (2 * h ^ 2)⁻¹) := rfl
      _ ≤ (1 / 3) * 1 := mul_le_mul h1ms_le hfac1 hfac0 (by norm_num)
      _ = 1 / 3 := mul_one _
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by linarith)
  have hρ2 : ρ ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  have hr_eq := cubicOrder3_hr_eq lam s h (1 + s * Real.cosh (2 * lam * p.1)) δ ρ
    (lam / Real.sqrt (1 + s * Real.cosh (2 * lam * p.1))) hh_ge hD_ge rfl hρ_pos hρ2 rfl
  dsimp only [cubicDressedTruncated, cubicOrder3Approx]
  exact cubicOrder3_bound_core lam s h (Real.cos (w * p.2)) (Real.cos (2 * (w * p.2)))
    (Real.cos (3 * (w * p.2))) δ ρ (lam / Real.sqrt (1 + s * Real.cosh (2 * lam * p.1)))
    hlam hs2 hs_nn hh_ge (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
    (Real.abs_cos_le_one _) rfl hρ2 hρ_pos hr_eq

/-- Counterexample to Eq. (1127) (`RG_oscillon_long_v9.tex`, lines 1126–1127): at the valid cubic
parameter `\lambda = 1/10` (`(2/25)(1/10)^2 < 3` and `|1/10| \le 1`, so
`deformedQBall (2/25) (1/10)` solves the deformed $Q$-ball PDE) and `(0, 0)`,
`cubicDressedTruncated (1/10) (0, 0)` equals `hoDressedOscillon 1 0 (deformedQBall (2/25) (1/10))`
`(0, 0)` and stays within `1 / 100000` of `cubicOrder3Approx (1/10) (0, 0)`, whereas Eq. (1127)'s
printed formula `cubicOrder3Paper` (with
`+ \sqrt{3/5}\,\lambda^3\cos(3\omega t)/\cosh^3(\lambda x)`)
deviates by `(9/10)\sqrt{3/5}\,(1/10)^3 > 6 / 10000` and therefore does not equal
`cubicDressedTruncated (1/10) (0, 0)`. -/
theorem erratum_eq1127_cubicDressed_counterexample :
    (2 / 25 : ℝ) * (1 / 10 : ℝ) ^ 2 < 3 ∧ |(1 / 10 : ℝ)| ≤ 1 ∧
    cubicDressedTruncated (1 / 10) (0, 0) =
      hoDressedOscillon 1 0 (deformedQBall (2 / 25) (1 / 10)) (0, 0) ∧
    |cubicDressedTruncated (1 / 10) (0, 0) - cubicOrder3Approx (1 / 10) (0, 0)| ≤
      (1 / 10) * (1 / 10 : ℝ) ^ 4 ∧
    let lam : ℝ := 1 / 10
    let p : ℝ × ℝ := (0, 0)
    let w := Real.sqrt (1 - lam ^ 2)
    let h := Real.cosh (lam * p.1)
    let c := Real.cos (w * p.2)
    let cubicOrder3Paper : ℝ :=
      Real.sqrt (12 / 5) * lam * (c / h) +
        (2 * lam ^ 2 / 5) * (3 - Real.cos (2 * (w * p.2))) / h ^ 2 +
        Real.sqrt (3 / 5) * lam ^ 3 * (Real.cos (3 * (w * p.2)) / h ^ 3) +
        (lam ^ 3 * c / (50 * Real.sqrt 15 * h)) * (2 - 1 / h ^ 2)
    cubicOrder3Paper - cubicOrder3Approx lam p = (9 / 10 : ℝ) * Real.sqrt (3 / 5) * lam ^ 3 ∧
      cubicDressedTruncated lam p ≠ cubicOrder3Paper := by
  refine ⟨by norm_num, by norm_num, cubicDressedTruncated_eq_hoDressed (1 / 10) (0, 0),
    by
      have h0 := cubicDressedTruncated_taylor_order3 (lam := 1 / 10) (by norm_num) (0, 0)
      rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)] at h0, ?_⟩
  intro lam p w h c cubicOrder3Paper
  have hdiff : cubicOrder3Paper - cubicOrder3Approx lam p =
      (9 / 10 : ℝ) * Real.sqrt (3 / 5) * lam ^ 3 := by
    have hp0 : p.1 = 0 := rfl
    have hp2 : p.2 = 0 := rfl
    dsimp [cubicOrder3Paper, cubicOrder3Approx, c, h, w]
    rw [hp0, hp2]
    simp only [mul_zero, Real.cosh_zero, Real.cos_zero, one_pow, div_one]
    ring
  refine ⟨hdiff, ?_⟩
  have happrox := cubicDressedTruncated_taylor_order3 (lam := 1 / 10) (by norm_num) (0, 0)
  have hrt_gt : (7 / 10 : ℝ) < Real.sqrt (3 / 5) := by
    have h1 : Real.sqrt ((7 / 10 : ℝ) ^ 2) < Real.sqrt (3 / 5) :=
      Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 10)] using h1
  have hgap : (6 / 10000 : ℝ) < cubicOrder3Paper - cubicOrder3Approx lam p := by
    rw [hdiff]
    have hlam_eq : lam = 1 / 10 := rfl
    rw [hlam_eq]
    nlinarith
  have hbd : cubicDressedTruncated lam p - cubicOrder3Approx lam p ≤ 1 / 100000 := by
    have h1 : |cubicDressedTruncated (1 / 10) (0, 0) - cubicOrder3Approx (1 / 10) (0, 0)| ≤
        (1 / 10 : ℝ) ^ 5 := by
      have happrox' := happrox
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)] at happrox'
      exact happrox'.trans_eq (by norm_num)
    have h2 := (abs_le.mp h1).2
    have hlam_eq : lam = 1 / 10 := rfl
    have hp_eq : p = (0, 0) := rfl
    rw [hlam_eq, hp_eq]
    linarith [show ((1 / 10 : ℝ) ^ 5) = 1 / 100000 by norm_num]
  intro heq
  rw [heq] at hbd
  linarith

end CubicHigherOrderMatch

end Papers.arxiv_2502_09136
