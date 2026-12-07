module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradović and Nikola Tuneski,
   "Symmetric Toeplitz determinants of some classes of univalent functions",
   arXiv:2509.09385 (v1), https://arxiv.org/abs/2509.09385v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.SchlichtSubclasses.RootTransform
public import PaperLib.Analysis.Complex.SchlichtSubclasses.Subclasses

import PaperLib.Analysis.UnivalentFunctions.SchlichtCoefficients
import Papers.arxiv_2509_09385.Defs
import Papers.arxiv_2509_09385.ClassULemmas
import Papers.arxiv_2509_09385.Extremals
import Papers.arxiv_2509_09385.SchlichtBounds

/-!
# Symmetric Toeplitz Bounds for Class $\mathcal{U}$ (`arXiv:2509.09385v1`)

Formalizes Theorems 1 and 2 from Section 2 of M. Obradović and N. Tuneski
(`MN_2025_3_v1.tex`) on canonical `PaperLib.Complex.IsAksentievClassU` and
`PaperLib.Complex.taylorSymmToeplitzDet`, including the sharp repair `≤ 1 / 4` and counterexample
refuting `≤ 3 / 16` in Theorem 2(iv).

## Axiom Scope

- **Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only**: all declarations
  in this module (Theorem 1 invokes de Branges's theorem
  `Complex.norm_iteratedDeriv_zero_div_factorial_le_of_isSchlicht` via
  `PaperLib.Complex.IsSchlicht.norm_taylorCoeffZero_le`, which is proved in `PaperLib` under
  standard Lean axioms alone; Theorem 2 and the Theorem 2(iv) counterexample use only Lemma 1–2
  coefficient bounds).

## Main declarations (in `namespace Papers.arxiv_2509_09385`)

- `norm_taylorSymmToeplitzDet_two_two_le_of_isAksentievClassU`,
  `norm_taylorSymmToeplitzDet_two_three_le_of_isAksentievClassU`,
  `norm_taylorSymmToeplitzDet_three_one_le_of_isAksentievClassU`,
  `norm_taylorSymmToeplitzDet_three_two_le_of_isAksentievClassU`,
  `norm_taylorSymmToeplitzDet_three_three_le_of_isAksentievClassU`.
- `norm_taylorCoeffZero_three_le_of_two_eq_zero_of_isAksentievClassU`,
  `norm_taylorCoeffZero_four_le_of_two_eq_zero_of_isAksentievClassU`,
  `norm_taylorCoeffZero_five_le_of_two_eq_zero_of_isAksentievClassU`.
- `norm_taylorSymmToeplitzDet_two_two_le_of_two_eq_zero_of_isAksentievClassU`,
  `norm_taylorSymmToeplitzDet_two_three_le_of_two_eq_zero_of_isAksentievClassU`,
  `norm_taylorSymmToeplitzDet_three_one_le_of_two_eq_zero_of_isAksentievClassU`,
  `norm_taylorSymmToeplitzDet_three_two_le_of_two_eq_zero_of_isAksentievClassU`,
  `norm_taylorSymmToeplitzDet_three_three_le_of_two_eq_zero_of_isAksentievClassU`,
  `exists_isAksentievClassU_taylorCoeffZero_two_eq_zero`,
  `not_forall_isAksentievClassU_taylorSymmToeplitzDet_three_two_le_three_div_sixteen`,
  `exists_isAksentievClassU_sharp_theorem_one`,
  `exists_isAksentievClassU_two_eq_zero_sharp_theorem_two`.

## Source correspondence

- Section 2, Theorem 1: `norm_taylorSymmToeplitzDet_*_le_of_isAksentievClassU`,
  `exists_isAksentievClassU_sharp_theorem_one` (sharpness evaluations in
  `Papers/arxiv_2509_09385/Extremals.lean`).
- Section 2, Theorem 2:
  `norm_taylorCoeffZero_{three,four,five}_le_of_two_eq_zero_of_isAksentievClassU`,
  `norm_taylorSymmToeplitzDet_*_le_of_two_eq_zero_of_isAksentievClassU`,
  `exists_isAksentievClassU_taylorCoeffZero_two_eq_zero`,
  `not_forall_isAksentievClassU_taylorSymmToeplitzDet_three_two_le_three_div_sixteen`, and
  `exists_isAksentievClassU_two_eq_zero_sharp_theorem_two`.

## Formalization Notes

- Theorem 1(v) proof prints `8 * (25 + 1.4846575...) = 211.4846575...`, whereas
  `8 * (25 + 1.4846575) = 211.87726 > 211.8771`; coupling `‖a_3‖ = ‖a_2^2 + c_1‖ ≤ 3` establishes
  `‖taylorSymmToeplitzDet f 3 3‖ ≤ 2118771 / 10000`.
- Theorem 2(iv) states `|T_{3,2}(f)| ≤ 3 / 16` from an incorrect maximum for `|c_1|^2(1 - |c_1|^2)`.
  `not_forall_isAksentievClassU_taylorSymmToeplitzDet_three_two_le_three_div_sixteen` refutes
  `3 / 16` via `extremalFunFour` under standard Lean axioms, and
  `norm_taylorSymmToeplitzDet_three_two_le_of_two_eq_zero_of_isAksentievClassU` proves the sharp
  bound `1 / 4`.
-/

public section

namespace Papers.arxiv_2509_09385

open Complex Filter Metric Set Topology PaperLib.Complex

/-! ### Theorem 1: symmetric Toeplitz bounds for $\mathcal{U}$ -/

section Theorem1

/-- Theorem 1(i): sharp bound `‖T_{2,2}(f)‖ ≤ 13` for `f ∈ PaperLib.Complex.IsAksentievClassU`. -/
theorem norm_taylorSymmToeplitzDet_two_two_le_of_isAksentievClassU {f : ℂ → ℂ}
    (hf : IsAksentievClassU f) : ‖taylorSymmToeplitzDet f 2 2‖ ≤ 13 :=
  norm_taylorSymmToeplitzDet_two_two_le_of_isSchlicht hf.isSchlicht

/-- Theorem 1(ii): sharp bound `‖T_{2,3}(f)‖ ≤ 25` for
`f ∈ PaperLib.Complex.IsAksentievClassU`. -/
theorem norm_taylorSymmToeplitzDet_two_three_le_of_isAksentievClassU {f : ℂ → ℂ}
    (hf : IsAksentievClassU f) : ‖taylorSymmToeplitzDet f 2 3‖ ≤ 25 :=
  norm_taylorSymmToeplitzDet_two_three_le_of_isSchlicht hf.isSchlicht

/-- Theorem 1(iii): sharp bound `‖T_{3,1}(f)‖ ≤ 24` for
`f ∈ PaperLib.Complex.IsAksentievClassU`. -/
theorem norm_taylorSymmToeplitzDet_three_one_le_of_isAksentievClassU {f : ℂ → ℂ}
    (hf : IsAksentievClassU f) : ‖taylorSymmToeplitzDet f 3 1‖ ≤ 24 :=
  norm_taylorSymmToeplitzDet_three_one_le_of_isSchlicht hf.isSchlicht

/-- Theorem 1(iv): sharp bound `‖T_{3,2}(f)‖ ≤ 84` for
`f ∈ PaperLib.Complex.IsAksentievClassU`. -/
theorem norm_taylorSymmToeplitzDet_three_two_le_of_isAksentievClassU {f : ℂ → ℂ}
    (hf : IsAksentievClassU f) : ‖taylorSymmToeplitzDet f 3 2‖ ≤ 84 := by
  have ha₂ := norm_taylorCoeffZero_two_le_of_isAksentievClassU hf
  have ha₃ : ‖taylorCoeffZero f 3‖ ≤ 3 := by
    simpa using IsSchlicht.norm_taylorCoeffZero_le hf.isSchlicht 3
  have ha₄ : ‖taylorCoeffZero f 4‖ ≤ 4 := by
    simpa using IsSchlicht.norm_taylorCoeffZero_le hf.isSchlicht 4
  have hh := norm_taylorHankelDet_two_two_le_of_isAksentievClassU hf
  have htri := norm_taylorSymmToeplitzDet_three_le 2 f
  have h1 : ‖taylorCoeffZero f 2‖ + ‖taylorCoeffZero f 4‖ ≤ 6 := by linarith
  have h2 : ‖taylorCoeffZero f 2‖ ^ 2 + ‖taylorCoeffZero f 3‖ ^ 2 +
      ‖taylorHankelDet f 2 2‖ ≤ 14 := by
    nlinarith [norm_nonneg (taylorCoeffZero f 2), norm_nonneg (taylorCoeffZero f 3)]
  have hprod : (‖taylorCoeffZero f 2‖ + ‖taylorCoeffZero f 4‖) *
      (‖taylorCoeffZero f 2‖ ^ 2 + ‖taylorCoeffZero f 3‖ ^ 2 + ‖taylorHankelDet f 2 2‖) ≤
      6 * 14 :=
    mul_le_mul h1 h2 (by positivity) (by norm_num)
  linarith

private lemma hankel_two_three_real_bound_hi {a x y : ℝ} (ha2 : a ≤ 2) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy_le : y ≤ (1 - x ^ 2) / 2) (hx_hi : 17 / 20 < x) :
    1 - x ^ 2 + x ^ 3 + 2 * a * x * y - ((3 - x) / (1 + x)) * y ^ 2 ≤ 148 / 100 := by
  have h1px : 0 < 1 + x := by linarith
  have h3mx : 0 < 3 - x := by linarith
  have hslope : 0 ≤ 8 * x - 3 - x ^ 2 := by
    have hsq : (4 - x) ^ 2 ≤ (4 - 17 / 20 : ℝ) ^ 2 := by
      nlinarith [show 0 ≤ 4 - x by linarith, show x - 17 / 20 > 0 by linarith]
    nlinarith
  let y_m : ℝ := (1 - x ^ 2) / 2
  have hstep1 : 1 - x ^ 2 + x ^ 3 + 4 * x * y - ((3 - x) / (1 + x)) * y ^ 2 ≤
      1 - x ^ 2 + x ^ 3 + 4 * x * y_m - ((3 - x) / (1 + x)) * y_m ^ 2 := by
    have hdiff : (1 - x ^ 2 + x ^ 3 + 4 * x * y_m - ((3 - x) / (1 + x)) * y_m ^ 2) -
        (1 - x ^ 2 + x ^ 3 + 4 * x * y - ((3 - x) / (1 + x)) * y ^ 2) =
        (y_m - y) * ((8 * x - 3 - x ^ 2) + ((3 - x) / (1 + x)) * (y_m - y)) := by
      dsimp only [y_m]; field_simp [h1px.ne']; ring
    have hy_sub : 0 ≤ y_m - y := sub_nonneg.mpr hy_le
    have hm : 0 ≤ (y_m - y) * ((8 * x - 3 - x ^ 2) + ((3 - x) / (1 + x)) * (y_m - y)) :=
      mul_nonneg hy_sub (add_nonneg hslope (mul_nonneg (div_nonneg h3mx.le h1px.le) hy_sub))
    linarith
  have hstep2 : 1 - x ^ 2 + x ^ 3 + 4 * x * y_m - ((3 - x) / (1 + x)) * y_m ^ 2 =
      (1 + 12 * x - 2 * x ^ 2 - 8 * x ^ 3 + x ^ 4) / 4 := by
    dsimp only [y_m]; rw [div_pow, show (1 - x ^ 2) ^ 2 = (1 - x) ^ 2 * (1 + x) ^ 2 by ring]
    field_simp [h1px.ne']; ring
  let t : ℝ := 1 - x
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht_lt : t < 3 / 20 := by dsimp [t]; linarith
  have hquad : (3 / 20 : ℝ) ≤ 3 / 10 - t := by linarith
  have hsq_ge : (9 / 400 : ℝ) ≤ (t - 3 / 10) ^ 2 := by nlinarith
  have ht3 : t ^ 3 ≤ (3 / 20 : ℝ) ^ 3 := by nlinarith [sq_nonneg t]
  have ht4 : t ^ 4 ≤ (3 / 20 : ℝ) ^ 4 := by nlinarith [sq_nonneg t]
  have hid : 1 + 12 * x - 2 * x ^ 2 - 8 * x ^ 3 + x ^ 4 =
      58 / 10 - 20 * (t - 3 / 10) ^ 2 + 4 * t ^ 3 + t ^ 4 := by
    dsimp only [t]; ring
  have ha_le : 2 * a * x * y ≤ 4 * x * y := by nlinarith [mul_nonneg hx0 hy0]
  linarith

private lemma hankel_two_three_real_bound_mid {x y : ℝ} (hx0 : 0 ≤ x) (hx_hi : x ≤ 17 / 20)
    (hy_le : y ≤ (1 - x ^ 2) / 2) (hcase : 0 ≤ (397 / 50 : ℝ) * x - 3 - x ^ 2) :
    1 - x ^ 2 + x ^ 3 + (394 / 100 : ℝ) * x * y - ((3 - x) / (1 + x)) * y ^ 2 ≤ 148 / 100 := by
  have h1px : 0 < 1 + x := by linarith
  have h3mx : 0 < 3 - x := by linarith
  let y_m : ℝ := (1 - x ^ 2) / 2
  have hdiff : (1 - x ^ 2 + x ^ 3 + (394 / 100 : ℝ) * x * y_m -
        ((3 - x) / (1 + x)) * y_m ^ 2) -
      (1 - x ^ 2 + x ^ 3 + (394 / 100 : ℝ) * x * y - ((3 - x) / (1 + x)) * y ^ 2) =
      (y_m - y) * (((397 / 50 : ℝ) * x - 3 - x ^ 2) + ((3 - x) / (1 + x)) * (y_m - y)) := by
    dsimp only [y_m]; field_simp [h1px.ne']; ring
  have hy_sub : 0 ≤ y_m - y := sub_nonneg.mpr hy_le
  have hm : 0 ≤ (y_m - y) * (((397 / 50 : ℝ) * x - 3 - x ^ 2) +
      ((3 - x) / (1 + x)) * (y_m - y)) :=
    mul_nonneg hy_sub (add_nonneg hcase (mul_nonneg (div_nonneg h3mx.le h1px.le) hy_sub))
  have hstep2 : 1 - x ^ 2 + x ^ 3 + (394 / 100 : ℝ) * x * y_m -
        ((3 - x) / (1 + x)) * y_m ^ 2 =
      (1 + (297 / 25 : ℝ) * x - 2 * x ^ 2 - (197 / 25 : ℝ) * x ^ 3 + x ^ 4) / 4 := by
    dsimp only [y_m]; rw [div_pow, show (1 - x ^ 2) ^ 2 = (1 - x) ^ 2 * (1 + x) ^ 2 by ring]
    field_simp [h1px.ne']; ring
  let x₀ : ℝ := 66 / 100; let h : ℝ := x - x₀
  let c₀ : ℝ := (4 * (148 / 100) - 1) - (297 / 25) * x₀ + 2 * x₀ ^ 2 +
    (197 / 25) * x₀ ^ 3 - x₀ ^ 4
  let c₁ : ℝ := -(297 / 25) + 4 * x₀ + (591 / 25) * x₀ ^ 2 - 4 * x₀ ^ 3
  let c₂ : ℝ := 2 + (591 / 25) * x₀ - 6 * x₀ ^ 2
  let c₃ : ℝ := 197 / 25 - 4 * x₀
  have hpoly : 4 * (148 / 100 : ℝ) -
        (1 + (297 / 25 : ℝ) * x - 2 * x ^ 2 - (197 / 25 : ℝ) * x ^ 3 + x ^ 4) =
      (c₀ - c₁ ^ 2 / 4) + (h + c₁ / 2) ^ 2 + h ^ 2 * ((c₂ - 1) + c₃ * h - h ^ 2) := by
    dsimp only [c₀, c₁, c₂, c₃, h, x₀]; ring
  have hA : 0 ≤ c₀ - c₁ ^ 2 / 4 := by dsimp only [c₀, c₁, x₀]; norm_num
  have hquad : 0 ≤ (c₂ - 1) + c₃ * h - h ^ 2 := by
    have hm1 : -1 ≤ h := by dsimp only [h, x₀]; linarith
    have hp1 : h ≤ 1 := by dsimp only [h, x₀]; linarith
    have h12 : h ^ 2 ≤ 1 := by nlinarith
    have hc23 : (0 : ℝ) ≤ (c₂ - 1) - c₃ - 1 := by dsimp only [c₂, c₃, x₀]; norm_num
    have hc3 : 0 ≤ c₃ := by dsimp only [c₃, x₀]; norm_num
    nlinarith
  have hpos : 0 ≤ 4 * (148 / 100 : ℝ) -
      (1 + (297 / 25 : ℝ) * x - 2 * x ^ 2 - (197 / 25 : ℝ) * x ^ 3 + x ^ 4) := by
    rw [hpoly]; exact add_nonneg (add_nonneg hA (sq_nonneg _)) (mul_nonneg (sq_nonneg _) hquad)
  linarith

private lemma hankel_two_three_real_bound_lo {x y : ℝ} (hx0 : 0 ≤ x) (hx_hi : x ≤ 17 / 20)
    (hcase : (397 / 50 : ℝ) * x - 3 - x ^ 2 < 0) :
    1 - x ^ 2 + x ^ 3 + (394 / 100 : ℝ) * x * y - ((3 - x) / (1 + x)) * y ^ 2 ≤ 148 / 100 := by
  have h1px : 0 < 1 + x := by linarith
  have h3mx : 0 < 3 - x := by linarith
  have hx_le : x ≤ 2 / 5 := by
    nlinarith [show (x - 2 / 5) * (754 / 100 - x) =
      -x ^ 2 + (397 / 50) * x - 3016 / 1000 by ring]
  have hcomp_sq : (394 / 100 : ℝ) * x * y - ((3 - x) / (1 + x)) * y ^ 2 ≤
      (197 / 100 : ℝ) ^ 2 * x ^ 2 * (1 + x) / (3 - x) := by
    have hid : (197 / 100 : ℝ) ^ 2 * x ^ 2 * (1 + x) / (3 - x) -
        ((394 / 100 : ℝ) * x * y - ((3 - x) / (1 + x)) * y ^ 2) =
        ((3 - x) / (1 + x)) * (y - (197 / 100 : ℝ) * x * (1 + x) / (3 - x)) ^ 2 := by
      field_simp [h1px.ne', h3mx.ne']; ring
    have hrhs : 0 ≤ ((3 - x) / (1 + x)) *
        (y - (197 / 100 : ℝ) * x * (1 + x) / (3 - x)) ^ 2 :=
      mul_nonneg (div_nonneg h3mx.le h1px.le) (sq_nonneg _)
    exact sub_nonneg.mp (hid ▸ hrhs)
  have hnum_le : 3 - x + ((197 / 100 : ℝ) ^ 2 - 3) * x ^ 2 +
        (4 + (197 / 100 : ℝ) ^ 2) * x ^ 3 - x ^ 4 ≤ (148 / 100 : ℝ) * (3 - x) := by
    have hsqc : (197 / 100 : ℝ) ^ 2 = 38809 / 10000 := by norm_num
    have hx2 : x ^ 2 ≤ 4 / 25 := by
      calc x ^ 2 = x * x := sq x
        _ ≤ (2 / 5) * (2 / 5) := mul_le_mul hx_le hx_le hx0 (by norm_num)
        _ = 4 / 25 := by norm_num
    have hx3 : x ^ 3 ≤ 8 / 125 := by
      calc x ^ 3 = x * x ^ 2 := by ring
        _ ≤ (2 / 5) * (4 / 25) := mul_le_mul hx_le hx2 (sq_nonneg x) (by norm_num)
        _ = 8 / 125 := by norm_num
    have hx4 : 0 ≤ x ^ 4 := by
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]; exact sq_nonneg _
    rw [hsqc]
    calc 3 - x + (38809 / 10000 - 3) * x ^ 2 + (4 + 38809 / 10000) * x ^ 3 - x ^ 4
        ≤ 3 - x + (38809 / 10000 - 3) * (4 / 25) +
            (4 + 38809 / 10000) * (8 / 125) - 0 := by gcongr
      _ ≤ (148 / 100 : ℝ) * (3 - x) := by linarith only [hx_le]
  have hfrac_le : 1 - x ^ 2 + x ^ 3 + (197 / 100 : ℝ) ^ 2 * x ^ 2 * (1 + x) / (3 - x) ≤
      148 / 100 := by
    rw [show 1 - x ^ 2 + x ^ 3 + (197 / 100 : ℝ) ^ 2 * x ^ 2 * (1 + x) / (3 - x) =
        (3 - x + ((197 / 100 : ℝ) ^ 2 - 3) * x ^ 2 +
          (4 + (197 / 100 : ℝ) ^ 2) * x ^ 3 - x ^ 4) / (3 - x) by
      field_simp [h3mx.ne']; ring]
    exact (div_le_iff₀ h3mx).mpr hnum_le
  linarith only [hcomp_sq, hfrac_le]

private lemma hankel_two_three_real_bound_coupled {a x y : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy_le : y ≤ (1 - x ^ 2) / 2)
    (hax : a ^ 2 - x ≤ 3) :
    1 - x ^ 2 + x ^ 3 + 2 * a * x * y - ((3 - x) / (1 + x)) * y ^ 2 ≤ 148 / 100 := by
  by_cases hx_hi : 17 / 20 < x
  · exact hankel_two_three_real_bound_hi ha2 hx0 hx1 hy0 hy_le hx_hi
  · push Not at hx_hi
    have ha_bound : a ≤ 197 / 100 := by
      have ha_sq : a ^ 2 ≤ (197 / 100 : ℝ) ^ 2 := by linarith
      nlinarith
    have h2a_xy : 2 * a * x * y ≤ (394 / 100 : ℝ) * x * y := by nlinarith [mul_nonneg hx0 hy0]
    have hstep : 1 - x ^ 2 + x ^ 3 + 2 * a * x * y - ((3 - x) / (1 + x)) * y ^ 2 ≤
        1 - x ^ 2 + x ^ 3 + (394 / 100 : ℝ) * x * y - ((3 - x) / (1 + x)) * y ^ 2 := by
      linarith only [h2a_xy]
    refine le_trans hstep ?_
    by_cases hcase : 0 ≤ (397 / 50 : ℝ) * x - 3 - x ^ 2
    · exact hankel_two_three_real_bound_mid hx0 hx_hi hy_le hcase
    · exact hankel_two_three_real_bound_lo hx0 hx_hi (not_le.mp hcase)

/-- Theorem 1(v): bound `‖T_{3,3}(f)‖ ≤ 211.8771` for `f ∈ PaperLib.Complex.IsAksentievClassU`. -/
theorem norm_taylorSymmToeplitzDet_three_three_le_of_isAksentievClassU {f : ℂ → ℂ}
    (hf : IsAksentievClassU f) : ‖taylorSymmToeplitzDet f 3 3‖ ≤ 2118771 / 10000 := by
  obtain ⟨ω, -, -, -, -, -, ha3_eq, ha4_eq, ha5_eq, hc1, hc2, hc3⟩ :=
    exists_omega_coeff_bounds_of_isAksentievClassU hf
  have ha₂ := norm_taylorCoeffZero_two_le_of_isAksentievClassU hf
  have ha₃ : ‖taylorCoeffZero f 3‖ ≤ 3 := by
    simpa using IsSchlicht.norm_taylorCoeffZero_le hf.isSchlicht 3
  have ha₄ : ‖taylorCoeffZero f 4‖ ≤ 4 := by
    simpa using IsSchlicht.norm_taylorCoeffZero_le hf.isSchlicht 4
  have ha₅ : ‖taylorCoeffZero f 5‖ ≤ 5 := by
    simpa using IsSchlicht.norm_taylorCoeffZero_le hf.isSchlicht 5
  let x : ℝ := ‖taylorCoeffZero ω 1‖
  let y : ℝ := ‖taylorCoeffZero ω 2‖
  have h1px : 0 < 1 + x := by linarith [norm_nonneg (taylorCoeffZero ω 1)]
  have hrew : taylorHankelDet f 2 3 =
      taylorCoeffZero f 3 * taylorCoeffZero ω 3 + taylorCoeffZero ω 1 ^ 3 -
        2 * taylorCoeffZero f 2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 -
        taylorCoeffZero ω 2 ^ 2 := by
    rw [taylorHankelDet_two_three, ha3_eq, ha4_eq, ha5_eq]; ring
  have htri_h : ‖taylorHankelDet f 2 3‖ ≤
      ‖taylorCoeffZero f 3‖ * ‖taylorCoeffZero ω 3‖ + x ^ 3 +
        2 * ‖taylorCoeffZero f 2‖ * x * y + y ^ 2 := by
    rw [hrew]
    calc ‖taylorCoeffZero f 3 * taylorCoeffZero ω 3 + taylorCoeffZero ω 1 ^ 3 -
            2 * taylorCoeffZero f 2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 -
            taylorCoeffZero ω 2 ^ 2‖
        ≤ ‖taylorCoeffZero f 3 * taylorCoeffZero ω 3 + taylorCoeffZero ω 1 ^ 3 -
            2 * taylorCoeffZero f 2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2‖ +
            ‖taylorCoeffZero ω 2 ^ 2‖ := norm_sub_le _ _
      _ ≤ (‖taylorCoeffZero f 3 * taylorCoeffZero ω 3 + taylorCoeffZero ω 1 ^ 3‖ +
            ‖2 * taylorCoeffZero f 2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2‖) +
            ‖taylorCoeffZero ω 2 ^ 2‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ((‖taylorCoeffZero f 3 * taylorCoeffZero ω 3‖ + ‖taylorCoeffZero ω 1 ^ 3‖) +
            ‖2 * taylorCoeffZero f 2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2‖) +
            ‖taylorCoeffZero ω 2 ^ 2‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ = ‖taylorCoeffZero f 3‖ * ‖taylorCoeffZero ω 3‖ + x ^ 3 +
            2 * ‖taylorCoeffZero f 2‖ * x * y + y ^ 2 := by
          simp only [norm_mul, norm_pow, Complex.norm_ofNat, x, y]
  have hc3_mul := mul_le_mul ha₃ hc3 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
  have heq : 3 * ((1 / 3 : ℝ) * (1 - x ^ 2 - 4 * y ^ 2 / (1 + x))) + x ^ 3 +
      2 * ‖taylorCoeffZero f 2‖ * x * y + y ^ 2 =
      1 - x ^ 2 + x ^ 3 + 2 * ‖taylorCoeffZero f 2‖ * x * y - ((3 - x) / (1 + x)) * y ^ 2 := by
    field_simp [h1px.ne']; ring
  have hax : ‖taylorCoeffZero f 2‖ ^ 2 - x ≤ 3 := by
    have hsub := norm_sub_le_norm_add (taylorCoeffZero f 2 ^ 2) (taylorCoeffZero ω 1)
    rw [← ha3_eq, norm_pow] at hsub
    linarith
  have hh_le : ‖taylorHankelDet f 2 3‖ ≤ 148 / 100 := by
    have hc2' : y ≤ (1 - x ^ 2) / 2 := by linarith
    have h1 := hankel_two_three_real_bound_coupled (norm_nonneg _) ha₂ (norm_nonneg _) hc1
      (norm_nonneg _) hc2' hax
    linarith
  have htri_t := norm_taylorSymmToeplitzDet_three_le 3 f
  have h1 : ‖taylorCoeffZero f 3‖ + ‖taylorCoeffZero f 5‖ ≤ 8 := by linarith
  have h2 : ‖taylorCoeffZero f 3‖ ^ 2 + ‖taylorCoeffZero f 4‖ ^ 2 +
      ‖taylorHankelDet f 2 3‖ ≤ 25 + 148 / 100 := by
    nlinarith [norm_nonneg (taylorCoeffZero f 3), norm_nonneg (taylorCoeffZero f 4)]
  have hprod : (‖taylorCoeffZero f 3‖ + ‖taylorCoeffZero f 5‖) *
      (‖taylorCoeffZero f 3‖ ^ 2 + ‖taylorCoeffZero f 4‖ ^ 2 + ‖taylorHankelDet f 2 3‖) ≤
      8 * (25 + 148 / 100) :=
    mul_le_mul h1 h2 (by positivity) (by norm_num)
  linarith

end Theorem1

/-! ### Theorem 2: vanishing $a_2$ in $\mathcal{U}$ and Theorem 2(iv) repair -/

section Theorem2

/-- Coefficient bound `‖a_3‖ ≤ 1` for `f ∈ PaperLib.Complex.IsAksentievClassU` with `a_2 = 0`. -/
theorem norm_taylorCoeffZero_three_le_of_two_eq_zero_of_isAksentievClassU {f : ℂ → ℂ}
    (hf : IsAksentievClassU f) (ha₂ : taylorCoeffZero f 2 = 0) : ‖taylorCoeffZero f 3‖ ≤ 1 := by
  obtain ⟨ω, -, -, -, -, -, ha3, -, -, hc1, -, -⟩ :=
    exists_omega_coeff_bounds_of_isAksentievClassU hf
  rw [ha3, ha₂]; simpa using hc1

/-- Coefficient bound `‖a_4‖ ≤ 1 / 2` for `f ∈ PaperLib.Complex.IsAksentievClassU` with
`a_2 = 0`. -/
theorem norm_taylorCoeffZero_four_le_of_two_eq_zero_of_isAksentievClassU {f : ℂ → ℂ}
    (hf : IsAksentievClassU f) (ha₂ : taylorCoeffZero f 2 = 0) :
    ‖taylorCoeffZero f 4‖ ≤ 1 / 2 := by
  obtain ⟨ω, -, -, -, -, -, -, ha4, -, -, hc2, -⟩ :=
    exists_omega_coeff_bounds_of_isAksentievClassU hf
  rw [ha4, ha₂]
  have h0 : (0 : ℂ) ^ 3 = 0 := by norm_num
  rw [mul_zero, zero_mul, add_zero, h0, add_zero]
  nlinarith [sq_nonneg ‖taylorCoeffZero ω 1‖]

/-- Coefficient bound `‖a_5‖ ≤ 1` for `f ∈ PaperLib.Complex.IsAksentievClassU` with `a_2 = 0`. -/
theorem norm_taylorCoeffZero_five_le_of_two_eq_zero_of_isAksentievClassU {f : ℂ → ℂ}
    (hf : IsAksentievClassU f) (ha₂ : taylorCoeffZero f 2 = 0) : ‖taylorCoeffZero f 5‖ ≤ 1 := by
  obtain ⟨ω, -, -, -, -, -, -, -, ha5, hc1, -, hc3⟩ :=
    exists_omega_coeff_bounds_of_isAksentievClassU hf
  rw [ha5, ha₂]
  have hsimp : taylorCoeffZero ω 3 + 2 * 0 * taylorCoeffZero ω 2 + taylorCoeffZero ω 1 ^ 2 +
      3 * 0 ^ 2 * taylorCoeffZero ω 1 + 0 ^ 4 =
      taylorCoeffZero ω 3 + taylorCoeffZero ω 1 ^ 2 := by ring
  rw [hsimp]
  have htri : ‖taylorCoeffZero ω 3 + taylorCoeffZero ω 1 ^ 2‖ ≤
      ‖taylorCoeffZero ω 3‖ + ‖taylorCoeffZero ω 1‖ ^ 2 := by
    refine (norm_add_le _ _).trans ?_; rw [norm_pow]
  have h1px : 0 < 1 + ‖taylorCoeffZero ω 1‖ := by linarith [norm_nonneg (taylorCoeffZero ω 1)]
  have hneg : 0 ≤ 4 * ‖taylorCoeffZero ω 2‖ ^ 2 / (1 + ‖taylorCoeffZero ω 1‖) := by positivity
  have hc1_sq : ‖taylorCoeffZero ω 1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (taylorCoeffZero ω 1)]
  linarith

/-- Theorem 2(i): sharp bound `‖T_{2,2}(f)‖ ≤ 1` for `f ∈ PaperLib.Complex.IsAksentievClassU` with
`a_2 = 0`. -/
theorem norm_taylorSymmToeplitzDet_two_two_le_of_two_eq_zero_of_isAksentievClassU {f : ℂ → ℂ}
    (hf : IsAksentievClassU f) (ha₂ : taylorCoeffZero f 2 = 0) :
    ‖taylorSymmToeplitzDet f 2 2‖ ≤ 1 := by
  rw [taylorSymmToeplitzDet_two_two, ha₂, zero_pow two_ne_zero, zero_sub, norm_neg, norm_pow]
  exact pow_le_one₀ (norm_nonneg _)
    (norm_taylorCoeffZero_three_le_of_two_eq_zero_of_isAksentievClassU hf ha₂)

/-- Theorem 2(ii): sharp bound `‖T_{2,3}(f)‖ ≤ 1` for `f ∈ PaperLib.Complex.IsAksentievClassU`
with `a_2 = 0`. -/
theorem norm_taylorSymmToeplitzDet_two_three_le_of_two_eq_zero_of_isAksentievClassU {f : ℂ → ℂ}
    (hf : IsAksentievClassU f) (ha₂ : taylorCoeffZero f 2 = 0) :
    ‖taylorSymmToeplitzDet f 2 3‖ ≤ 1 := by
  obtain ⟨ω, -, -, -, -, -, ha3, ha4, -, hc1, hc2, -⟩ :=
    exists_omega_coeff_bounds_of_isAksentievClassU hf
  rw [taylorSymmToeplitzDet_two_three, ha3, ha4, ha₂]
  have hid : (0 ^ 2 + taylorCoeffZero ω 1) ^ 2 -
      (taylorCoeffZero ω 2 + 2 * 0 * taylorCoeffZero ω 1 + 0 ^ 3) ^ 2 =
      taylorCoeffZero ω 1 ^ 2 - taylorCoeffZero ω 2 ^ 2 := by ring
  rw [hid]
  have htri : ‖taylorCoeffZero ω 1 ^ 2 - taylorCoeffZero ω 2 ^ 2‖ ≤
      ‖taylorCoeffZero ω 1‖ ^ 2 + ‖taylorCoeffZero ω 2‖ ^ 2 := by
    refine (norm_sub_le _ _).trans ?_; rw [norm_pow, norm_pow]
  let t : ℝ := ‖taylorCoeffZero ω 1‖ ^ 2
  have ht0 : 0 ≤ t := sq_nonneg _
  have ht1 : t ≤ 1 := by nlinarith [norm_nonneg (taylorCoeffZero ω 1)]
  have hc2_sq : ‖taylorCoeffZero ω 2‖ ^ 2 ≤ ((1 - t) / 2) ^ 2 := by
    nlinarith [norm_nonneg (taylorCoeffZero ω 2)]
  have hpoly : t + ((1 - t) / 2) ^ 2 ≤ 1 := by nlinarith
  linarith

/-- Theorem 2(iii): sharp bound `‖T_{3,1}(f)‖ ≤ 2` for `f ∈ PaperLib.Complex.IsAksentievClassU`
with `a_2 = 0`. -/
theorem norm_taylorSymmToeplitzDet_three_one_le_of_two_eq_zero_of_isAksentievClassU {f : ℂ → ℂ}
    (hf : IsAksentievClassU f) (ha₂ : taylorCoeffZero f 2 = 0) :
    ‖taylorSymmToeplitzDet f 3 1‖ ≤ 2 := by
  rw [PaperLib.Complex.IsNormalizedAnalytic.taylorSymmToeplitzDet_three_one
      hf.isNormalizedAnalytic, ha₂]
  rw [show 1 - 2 * 0 ^ 2 + 2 * taylorCoeffZero f 3 * 0 ^ 2 - taylorCoeffZero f 3 ^ 2 =
      1 - taylorCoeffZero f 3 ^ 2 by ring]
  have ha₃ := norm_taylorCoeffZero_three_le_of_two_eq_zero_of_isAksentievClassU hf ha₂
  calc ‖1 - taylorCoeffZero f 3 ^ 2‖
      ≤ ‖(1 : ℂ)‖ + ‖taylorCoeffZero f 3 ^ 2‖ := norm_sub_le _ _
    _ = 1 + ‖taylorCoeffZero f 3‖ ^ 2 := by rw [norm_one, norm_pow]
    _ ≤ 2 := by nlinarith [norm_nonneg (taylorCoeffZero f 3)]

/-- Repaired Theorem 2(iv): sharp bound `‖T_{3,2}(f)‖ ≤ 1 / 4` for
`f ∈ PaperLib.Complex.IsAksentievClassU` with `a_2 = 0`. -/
theorem norm_taylorSymmToeplitzDet_three_two_le_of_two_eq_zero_of_isAksentievClassU {f : ℂ → ℂ}
    (hf : IsAksentievClassU f) (ha₂ : taylorCoeffZero f 2 = 0) :
    ‖taylorSymmToeplitzDet f 3 2‖ ≤ 1 / 4 := by
  obtain ⟨ω, -, -, -, -, -, ha3, ha4, -, _, hc2, -⟩ :=
    exists_omega_coeff_bounds_of_isAksentievClassU hf
  rw [taylorSymmToeplitzDet_three_two, ha₂, ha3, ha4, ha₂]
  rw [show (0 - (taylorCoeffZero ω 2 + 2 * 0 * taylorCoeffZero ω 1 + 0 ^ 3)) *
      (0 ^ 2 - 2 * (0 ^ 2 + taylorCoeffZero ω 1) ^ 2 +
        0 * (taylorCoeffZero ω 2 + 2 * 0 * taylorCoeffZero ω 1 + 0 ^ 3)) =
      2 * taylorCoeffZero ω 1 ^ 2 * taylorCoeffZero ω 2 by ring]
  rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow]
  have h1 : 2 * ‖taylorCoeffZero ω 1‖ ^ 2 * ‖taylorCoeffZero ω 2‖ ≤
      ‖taylorCoeffZero ω 1‖ ^ 2 * (1 - ‖taylorCoeffZero ω 1‖ ^ 2) := by
    nlinarith [sq_nonneg ‖taylorCoeffZero ω 1‖]
  nlinarith [sq_nonneg (‖taylorCoeffZero ω 1‖ ^ 2 - 1 / 2)]

/-- Theorem 2(v): bound `‖T_{3,3}(f)‖ ≤ 9 / 2` for `f ∈ PaperLib.Complex.IsAksentievClassU` with
`a_2 = 0`. -/
theorem norm_taylorSymmToeplitzDet_three_three_le_of_two_eq_zero_of_isAksentievClassU {f : ℂ → ℂ}
    (hf : IsAksentievClassU f) (ha₂ : taylorCoeffZero f 2 = 0) :
    ‖taylorSymmToeplitzDet f 3 3‖ ≤ 9 / 2 := by
  have ha₃ := norm_taylorCoeffZero_three_le_of_two_eq_zero_of_isAksentievClassU hf ha₂
  have ha₄ := norm_taylorCoeffZero_four_le_of_two_eq_zero_of_isAksentievClassU hf ha₂
  have ha₅ := norm_taylorCoeffZero_five_le_of_two_eq_zero_of_isAksentievClassU hf ha₂
  have hh := norm_taylorHankelDet_two_three_le_of_two_eq_zero_of_isAksentievClassU hf ha₂
  have htri := norm_taylorSymmToeplitzDet_three_le 3 f
  have h1 : ‖taylorCoeffZero f 3‖ + ‖taylorCoeffZero f 5‖ ≤ 2 := by linarith
  have h2 : ‖taylorCoeffZero f 3‖ ^ 2 + ‖taylorCoeffZero f 4‖ ^ 2 +
      ‖taylorHankelDet f 2 3‖ ≤ 9 / 4 := by
    nlinarith [norm_nonneg (taylorCoeffZero f 3), norm_nonneg (taylorCoeffZero f 4)]
  have hprod : (‖taylorCoeffZero f 3‖ + ‖taylorCoeffZero f 5‖) *
      (‖taylorCoeffZero f 3‖ ^ 2 + ‖taylorCoeffZero f 4‖ ^ 2 + ‖taylorHankelDet f 2 3‖) ≤
      2 * (9 / 4) :=
    mul_le_mul h1 h2 (by positivity) (by norm_num)
  linarith

/-- Standing-hypothesis non-vacuity witness for Theorem 2: `PaperLib.Complex.IsAksentievClassU` with
`a_2 = 0` is inhabited (`extremalFunFour`). -/
theorem exists_isAksentievClassU_taylorCoeffZero_two_eq_zero :
    ∃ f : ℂ → ℂ, IsAksentievClassU f ∧ taylorCoeffZero f 2 = 0 :=
  ⟨extremalFunFour, isAksentievClassU_extremalFunFour, taylorCoeffZero_extremalFunFour_two⟩

/-- Counterexample refuting the printed Theorem 2(iv) bound `‖T_{3,2}(f)‖ ≤ 3 / 16` across
`f ∈ PaperLib.Complex.IsAksentievClassU` with `a_2 = 0`, witnessed by `extremalFunFour`. -/
theorem not_forall_isAksentievClassU_taylorSymmToeplitzDet_three_two_le_three_div_sixteen :
    ¬ (∀ f : ℂ → ℂ, IsAksentievClassU f → taylorCoeffZero f 2 = 0 →
      ‖taylorSymmToeplitzDet f 3 2‖ ≤ 3 / 16) :=
  fun h ↦ by
    have hle := h extremalFunFour isAksentievClassU_extremalFunFour
      taylorCoeffZero_extremalFunFour_two
    rw [norm_taylorSymmToeplitzDet_three_two_extremalFunFour] at hle
    norm_num at hle

/-- Existential sharpness of Theorem 1(i)–(iv) on `PaperLib.Complex.IsAksentievClassU`, witnessed by
`extremalFunOne`. -/
theorem exists_isAksentievClassU_sharp_theorem_one :
    ∃ f : ℂ → ℂ, IsAksentievClassU f ∧
      ‖taylorSymmToeplitzDet f 2 2‖ = 13 ∧
      ‖taylorSymmToeplitzDet f 2 3‖ = 25 ∧
      ‖taylorSymmToeplitzDet f 3 1‖ = 24 ∧
      ‖taylorSymmToeplitzDet f 3 2‖ = 84 :=
  ⟨extremalFunOne, isAksentievClassU_extremalFunOne,
    norm_taylorSymmToeplitzDet_two_two_extremalFunOne,
    norm_taylorSymmToeplitzDet_two_three_extremalFunOne,
    norm_taylorSymmToeplitzDet_three_one_extremalFunOne,
    norm_taylorSymmToeplitzDet_three_two_extremalFunOne⟩

/-- Existential sharpness of Theorem 2(i)–(iii) and repaired Theorem 2(iv) on
`PaperLib.Complex.IsAksentievClassU` with `a_2 = 0`. -/
theorem exists_isAksentievClassU_two_eq_zero_sharp_theorem_two :
    (∃ f : ℂ → ℂ, IsAksentievClassU f ∧ taylorCoeffZero f 2 = 0 ∧
      ‖taylorSymmToeplitzDet f 2 2‖ = 1 ∧ ‖taylorSymmToeplitzDet f 2 3‖ = 1) ∧
    (∃ f : ℂ → ℂ, IsAksentievClassU f ∧ taylorCoeffZero f 2 = 0 ∧
      ‖taylorSymmToeplitzDet f 3 1‖ = 2) ∧
    (∃ f : ℂ → ℂ, IsAksentievClassU f ∧ taylorCoeffZero f 2 = 0 ∧
      ‖taylorSymmToeplitzDet f 3 2‖ = 1 / 4) :=
  ⟨⟨extremalFunTwo, isAksentievClassU_extremalFunTwo, taylorCoeffZero_extremalFunTwo_two,
      norm_taylorSymmToeplitzDet_two_two_extremalFunTwo,
      norm_taylorSymmToeplitzDet_two_three_extremalFunTwo⟩,
    ⟨extremalFunThree, isAksentievClassU_extremalFunThree, taylorCoeffZero_extremalFunThree_two,
      norm_taylorSymmToeplitzDet_three_one_extremalFunThree⟩,
    ⟨extremalFunFour, isAksentievClassU_extremalFunFour, taylorCoeffZero_extremalFunFour_two,
      norm_taylorSymmToeplitzDet_three_two_extremalFunFour⟩⟩

end Theorem2

end Papers.arxiv_2509_09385
