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
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel

import PaperLib.Analysis.UnivalentFunctions.SchlichtCoefficients
import Papers.arxiv_2509_09385.Defs
import Papers.arxiv_2509_09385.ClassULemmas

/-!
# Symmetric Toeplitz and Hankel Bounds for Class $\mathcal{S}$ (`arXiv:2509.09385v1`)

Formalizes unconditional Lemma 2(b), Lemma 3, Theorem A,
Theorem 3, and Theorem 4 on canonical `PaperLib.Complex.IsAksentievClassU`,
`Complex.IsSchlicht`, `Complex.taylorHankelDet`, and `PaperLib.Complex.taylorSymmToeplitzDet` from
M. Obradović and N. Tuneski (`MN_2025_3_v1.tex`).

## Axiom Scope

- **Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only**: all declarations
  in this module (including those invoking de Branges's theorem
  `Complex.norm_iteratedDeriv_zero_div_factorial_le_of_isSchlicht` via
  `PaperLib.Complex.IsSchlicht.norm_taylorCoeffZero_le`, which is proved in `PaperLib` under
  standard Lean axioms alone).

## Main declarations (in `namespace Papers.arxiv_2509_09385`)

- `norm_taylorHankelDet_two_three_le_of_isAksentievClassU`,
  `norm_taylorHankelDet_two_three_le_paper_of_isAksentievClassU`.
- `norm_taylorHankelDet_two_two_le_of_isSchlicht`,
  `norm_taylorHankelDet_two_three_le_three_of_isSchlicht`,
  `norm_taylorHankelDet_two_three_le_of_isSchlicht`,
  `norm_taylorHankelDet_two_three_le_two_of_two_eq_zero_of_isSchlicht`,
  `norm_taylorHankelDet_two_three_le_of_two_eq_zero_of_isSchlicht`.
- `norm_taylorSymmToeplitzDet_two_two_le_of_isSchlicht`,
  `norm_taylorSymmToeplitzDet_two_three_le_of_isSchlicht`,
  `norm_taylorSymmToeplitzDet_three_one_le_of_isSchlicht`.
- `norm_taylorSymmToeplitzDet_three_two_le_of_isSchlicht`,
  `norm_taylorSymmToeplitzDet_two_three_le_paper_of_isSchlicht`,
  `norm_taylorSymmToeplitzDet_three_three_le_224_of_isSchlicht`,
  `norm_taylorSymmToeplitzDet_three_three_le_of_isSchlicht`.
- `norm_taylorSymmToeplitzDet_three_two_le_of_two_eq_zero_of_isSchlicht`,
  `norm_taylorSymmToeplitzDet_two_three_le_of_two_eq_zero_of_isSchlicht`,
  `norm_taylorSymmToeplitzDet_two_three_le_paper_of_two_eq_zero_of_isSchlicht`,
  `norm_taylorSymmToeplitzDet_three_three_le_of_two_eq_zero_of_isSchlicht`.

## Source correspondence

- Section 1, Lemma 2(b):
  `norm_taylorHankelDet_two_three_le_of_isAksentievClassU`,
  `norm_taylorHankelDet_two_three_le_paper_of_isAksentievClassU`.
- Section 1, Lemma 3: `norm_taylorHankelDet_*_of_isSchlicht`.
- Section 1, Theorem A:
  `norm_taylorSymmToeplitzDet_{two_two,two_three,three_one}_le_of_isSchlicht`.
- Section 2, Theorem 3:
  `norm_taylorSymmToeplitzDet_three_two_le_of_isSchlicht`,
  `norm_taylorSymmToeplitzDet_two_three_le_paper_of_isSchlicht`,
  `norm_taylorSymmToeplitzDet_three_three_le_of_isSchlicht`.
- Section 2, Theorem 4: `norm_taylorSymmToeplitzDet_*_le_of_two_eq_zero_of_isSchlicht`.

## Formalization Notes

- Theorem 3(i) proof prints `6 * (13 + 1.3614...) = 86.1684...`, whereas
  `6 * (13 + 1.3614356) = 86.1686136 > 86.1684`; the stated bound `≤ 86.1684` is proved
  rigorously in `norm_taylorSymmToeplitzDet_three_two_le_of_isSchlicht` by coupling `‖a_2‖`.
- Theorems 3(ii) and 4(ii) print `T_{2,3}` in their statements while proving `T_{3,3}` bounds;
  both literal `T_{2,3}` and intended `T_{3,3}` statements are formalized. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2509_09385

open Complex Filter Metric Set Topology PaperLib.Complex

/-! ### Unconditional Lemma 2(b) and Lemma 3 (`Complex.taylorHankelDet` form) -/

section HankelLemmas

/-- Unconditional Lemma 2(b): sharp numerical bound `‖H_{2,3}(f)‖ ≤ 1.4846576` for
`f ∈ PaperLib.Complex.IsAksentievClassU`. -/
theorem norm_taylorHankelDet_two_three_le_of_isAksentievClassU {f : ℂ → ℂ}
    (hf : IsAksentievClassU f) : ‖taylorHankelDet f 2 3‖ ≤ 14846576 / 10000000 :=
  norm_taylorHankelDet_two_three_le_of_three_le_of_isAksentievClassU hf
    (by simpa using IsSchlicht.norm_taylorCoeffZero_le hf.isSchlicht 3)

/-- Lemma 2(b): `‖H_{2,3}(f)‖ ≤ 1.4946575` for `f ∈ PaperLib.Complex.IsAksentievClassU`. -/
theorem norm_taylorHankelDet_two_three_le_paper_of_isAksentievClassU {f : ℂ → ℂ}
    (hf : IsAksentievClassU f) : ‖taylorHankelDet f 2 3‖ ≤ 14946575 / 10000000 :=
  (norm_taylorHankelDet_two_three_le_of_isAksentievClassU hf).trans (by norm_num)

/-- Lemma 3(a): second-order Hankel bound `‖H_{2,2}(f)‖ ≤ 1.361436` for `f ∈ IsSchlicht`. -/
theorem norm_taylorHankelDet_two_two_le_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖taylorHankelDet f 2 2‖ ≤ 1361436 / 1000000 := by
  rw [taylorHankelDet_two_two]
  let a₂ : ℂ := taylorCoeffZero f 2
  let a₃ : ℂ := taylorCoeffZero f 3
  let a₄ : ℂ := taylorCoeffZero f 4
  let u : ℂ := a₃ - (3 / 4 : ℂ) * a₂ ^ 2
  let w : ℂ := -(a₄ / 2 - (3 / 4 : ℂ) * a₂ * a₃ + (5 / 16 : ℂ) * a₂ ^ 3)
  have hid : a₂ * a₄ - a₃ ^ 2 = -(u ^ 2 + (1 / 16 : ℂ) * a₂ ^ 4 + 2 * a₂ * w) := by
    dsimp only [u, w]; ring
  let a : ℝ := ‖a₂‖
  let U : ℝ := ‖u‖
  let W : ℝ := ‖w‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hW0 : 0 ≤ W := norm_nonneg _
  have htri : ‖a₂ * a₄ - a₃ ^ 2‖ ≤ U ^ 2 + (1 / 16 : ℝ) * a ^ 4 + 2 * a * W := by
    rw [hid, norm_neg]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖u ^ 2 + (1 / 16 : ℂ) * a₂ ^ 4‖ ≤ U ^ 2 + (1 / 16 : ℝ) * a ^ 4 := by
      refine (norm_add_le _ _).trans ?_
      have h16 : ‖(1 / 16 : ℂ)‖ = 1 / 16 := by norm_num
      rw [norm_pow, norm_mul, norm_pow, h16]
    have h2 : ‖2 * a₂ * w‖ = 2 * a * W := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
    linarith
  have harea : (1 / 4 : ℝ) * a ^ 2 + (3 / 4 : ℝ) * U ^ 2 + 5 * W ^ 2 ≤ 1 := by
    have h := IsSchlicht.odd_lift_area_three_sum_le hf
    have hu_half : ‖a₃ / 2 - (3 / 8 : ℂ) * a₂ ^ 2‖ = U / 2 := by
      have heq : a₃ / 2 - (3 / 8 : ℂ) * a₂ ^ 2 = u / 2 := by dsimp only [u]; ring
      rw [heq, norm_div, Complex.norm_ofNat]
    have hw_eq : ‖a₄ / 2 - (3 / 4 : ℂ) * a₂ * a₃ + (5 / 16 : ℂ) * a₂ ^ 3‖ = W := by
      dsimp only [W, w]; rw [norm_neg]
    have ha_half : ‖a₂ / 2‖ = a / 2 := by rw [norm_div, Complex.norm_ofNat]
    change ‖a₂ / 2‖ ^ 2 + 3 * ‖a₃ / 2 - (3 / 8 : ℂ) * a₂ ^ 2‖ ^ 2 +
      5 * ‖a₄ / 2 - (3 / 4 : ℂ) * a₂ * a₃ + (5 / 16 : ℂ) * a₂ ^ 3‖ ^ 2 ≤ 1 at h
    rw [ha_half, hu_half, hw_eq] at h
    linarith
  by_cases hcase : a ^ 2 ≤ 80 / 29
  · have hquad : U ^ 2 + (1 / 16 : ℝ) * a ^ 4 + 2 * a * W ≤
        4 / 3 - (11 / 60 : ℝ) * a ^ 2 + (1 / 16 : ℝ) * a ^ 4 := by
      nlinarith [sq_nonneg (W - (3 / 20 : ℝ) * a)]
    have h43 : 4 / 3 - (11 / 60 : ℝ) * a ^ 2 + (1 / 16 : ℝ) * a ^ 4 ≤ 4 / 3 := by
      nlinarith [sq_nonneg a]
    linarith
  · push Not at hcase
    have ha_sq_le : a ^ 2 ≤ 4 := by nlinarith [sq_nonneg U, sq_nonneg W]
    let x : ℝ := a ^ 2
    let t : ℝ := Real.sqrt (4 - x)
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have ht_sq : t ^ 2 = 4 - x := Real.sq_sqrt (by linarith)
    let S : ℝ := Real.sqrt 5 * W
    have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hS0 : 0 ≤ S := mul_nonneg hs5_pos.le hW0
    have hS_sq : S ^ 2 = 5 * W ^ 2 := by
      dsimp only [S]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hU_le : 3 * U ^ 2 ≤ t ^ 2 - 4 * S ^ 2 := by rw [ht_sq, hS_sq]; linarith
    have h2S_le_t : 2 * S ≤ t := by
      have hsq : (2 * S) ^ 2 ≤ t ^ 2 := by nlinarith [sq_nonneg U]
      nlinarith
    have hslope : (2 / 3 : ℝ) * (t + 2 * S) * Real.sqrt 5 ≤ 2 * a := by
      have h1 : (2 / 3 : ℝ) * (t + 2 * S) ≤ (4 / 3 : ℝ) * t := by linarith
      have h2 : ((4 / 3 : ℝ) * t * Real.sqrt 5) ^ 2 ≤ (2 * a) ^ 2 := by
        have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        have hlhs_sq : ((4 / 3 : ℝ) * t * Real.sqrt 5) ^ 2 = (16 / 9 : ℝ) * t ^ 2 * 5 := by
          linear_combination (16 / 9 : ℝ) * t ^ 2 * hs5_sq
        rw [hlhs_sq, ht_sq]
        have hx_def : a ^ 2 = x := rfl
        nlinarith [hcase]
      have h3 : (4 / 3 : ℝ) * t * Real.sqrt 5 ≤ 2 * a := by
        nlinarith [mul_nonneg (show 0 ≤ (4 / 3 : ℝ) * t by positivity) hs5_pos.le]
      nlinarith [mul_le_mul_of_nonneg_right h1 hs5_pos.le]
    have hUW_le : (U ^ 2 + 2 * a * W) * Real.sqrt 5 ≤ a * t := by
      have hWS : W * Real.sqrt 5 = S := mul_comm W (Real.sqrt 5)
      have hstep : 3 * (U ^ 2 + 2 * a * W) * Real.sqrt 5 ≤ 3 * a * t := by
        have hgap : 0 ≤ (t - 2 * S) * (3 * a - (t + 2 * S) * Real.sqrt 5) :=
          mul_nonneg (by linarith) (by linarith)
        have hmul_u := mul_le_mul_of_nonneg_right hU_le hs5_pos.le
        nlinarith
      linarith
    have hsos : 0 ≤ 5 * (1361436 / 1000000 - (1 / 16 : ℝ) * x ^ 2) ^ 2 - x * (4 - x) := by
      have hid_sos : 5 * (1361436 / 1000000 - (1 / 16 : ℝ) * x ^ 2) ^ 2 - x * (4 - x) =
          (5 / 256 : ℝ) * (x ^ 2 - 125 / 11) ^ 2 +
            (326147 / 550000 : ℝ) * (x - 1100000 / 326147) ^ 2 +
            43370185967 / 30831083593750000 := by ring
      rw [hid_sos]; positivity
    have hrem_pos : 0 ≤ 1361436 / 1000000 - (1 / 16 : ℝ) * x ^ 2 := by
      nlinarith [sq_nonneg x]
    have hat_le : a * t ≤ (1361436 / 1000000 - (1 / 16 : ℝ) * x ^ 2) * Real.sqrt 5 := by
      have hsq : (a * t) ^ 2 ≤
          ((1361436 / 1000000 - (1 / 16 : ℝ) * x ^ 2) * Real.sqrt 5) ^ 2 := by
        have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        have hr : ((1361436 / 1000000 - (1 / 16 : ℝ) * x ^ 2) * Real.sqrt 5) ^ 2 =
            5 * (1361436 / 1000000 - (1 / 16 : ℝ) * x ^ 2) ^ 2 := by
          linear_combination (1361436 / 1000000 - (1 / 16 : ℝ) * x ^ 2) ^ 2 * hs5_sq
        have hl : (a * t) ^ 2 = x * (4 - x) := by rw [mul_pow, ht_sq]
        linarith
      nlinarith [mul_nonneg ha0 ht0, mul_nonneg hrem_pos hs5_pos.le]
    have htot_s5 : (U ^ 2 + (1 / 16 : ℝ) * a ^ 4 + 2 * a * W) * Real.sqrt 5 ≤
        (1361436 / 1000000 : ℝ) * Real.sqrt 5 := by
      have hx2 : a ^ 4 = x ^ 2 := by dsimp only [x]; ring
      rw [hx2]; linarith
    exact htri.trans (le_of_mul_le_mul_right htot_s5 hs5_pos)

/-- Strong Lemma 3(b): second-order Hankel bound `‖H_{2,3}(f)‖ ≤ 3` for `f ∈ IsSchlicht`. -/
theorem norm_taylorHankelDet_two_three_le_three_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖taylorHankelDet f 2 3‖ ≤ 3 := by
  rw [taylorHankelDet_two_three]
  exact IsSchlicht.norm_hankel_two_three_le_three hf

/-- Lemma 3(b): second-order Hankel bound `‖H_{2,3}(f)‖ ≤ 4.89869` for `f ∈ IsSchlicht`. -/
theorem norm_taylorHankelDet_two_three_le_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖taylorHankelDet f 2 3‖ ≤ 489869 / 100000 :=
  (norm_taylorHankelDet_two_three_le_three_of_isSchlicht hf).trans (by norm_num)

/-- Strong Lemma 3(c): `‖H_{2,3}(f)‖ ≤ 2` for `f ∈ IsSchlicht` with `a_2 = 0`. -/
theorem norm_taylorHankelDet_two_three_le_two_of_two_eq_zero_of_isSchlicht {f : ℂ → ℂ}
    (hf : IsSchlicht f) (ha₂ : taylorCoeffZero f 2 = 0) : ‖taylorHankelDet f 2 3‖ ≤ 2 := by
  rw [taylorHankelDet_two_three]
  exact IsSchlicht.norm_hankel_two_three_le_two_of_two_eq_zero hf ha₂

/-- Lemma 3(c): `‖H_{2,3}(f)‖ ≤ 2.02757` for `f ∈ IsSchlicht` with `a_2 = 0`. -/
theorem norm_taylorHankelDet_two_three_le_of_two_eq_zero_of_isSchlicht {f : ℂ → ℂ}
    (hf : IsSchlicht f) (ha₂ : taylorCoeffZero f 2 = 0) :
    ‖taylorHankelDet f 2 3‖ ≤ 202757 / 100000 :=
  (norm_taylorHankelDet_two_three_le_two_of_two_eq_zero_of_isSchlicht hf ha₂).trans (by norm_num)

end HankelLemmas

/-! ### Theorem A: sharp bounds on $T_{2,2}, T_{2,3}, T_{3,1}$ for $\mathcal{S}$ -/

section TheoremA

/-- Theorem A: second-order symmetric Toeplitz bound `‖T_{2,2}(f)‖ ≤ 13` for
`f ∈ IsSchlicht`. -/
theorem norm_taylorSymmToeplitzDet_two_two_le_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖taylorSymmToeplitzDet f 2 2‖ ≤ 13 := by
  rw [taylorSymmToeplitzDet_two_two]
  have htri : ‖taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 ^ 2‖ ≤
      ‖taylorCoeffZero f 2‖ ^ 2 + ‖taylorCoeffZero f 3‖ ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_pow]
  have ha₂ := IsSchlicht.norm_taylorCoeffZero_two_le hf
  have ha₃ : ‖taylorCoeffZero f 3‖ ≤ 3 := by simpa using IsSchlicht.norm_taylorCoeffZero_le hf 3
  nlinarith [norm_nonneg (taylorCoeffZero f 2), norm_nonneg (taylorCoeffZero f 3)]

/-- Theorem A: second-order symmetric Toeplitz bound `‖T_{2,3}(f)‖ ≤ 25` for
`f ∈ IsSchlicht`. -/
theorem norm_taylorSymmToeplitzDet_two_three_le_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖taylorSymmToeplitzDet f 2 3‖ ≤ 25 := by
  rw [taylorSymmToeplitzDet_two_three]
  have htri : ‖taylorCoeffZero f 3 ^ 2 - taylorCoeffZero f 4 ^ 2‖ ≤
      ‖taylorCoeffZero f 3‖ ^ 2 + ‖taylorCoeffZero f 4‖ ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_pow]
  have ha₃ : ‖taylorCoeffZero f 3‖ ≤ 3 := by simpa using IsSchlicht.norm_taylorCoeffZero_le hf 3
  have ha₄ : ‖taylorCoeffZero f 4‖ ≤ 4 := by simpa using IsSchlicht.norm_taylorCoeffZero_le hf 4
  nlinarith [norm_nonneg (taylorCoeffZero f 3), norm_nonneg (taylorCoeffZero f 4)]

/-- Theorem A: third-order symmetric Toeplitz bound `‖T_{3,1}(f)‖ ≤ 24` for
`f ∈ IsSchlicht`. -/
theorem norm_taylorSymmToeplitzDet_three_one_le_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖taylorSymmToeplitzDet f 3 1‖ ≤ 24 := by
  let a₂ : ℂ := taylorCoeffZero f 2
  let a₃ : ℂ := taylorCoeffZero f 3
  let c₁ : ℂ := a₃ - a₂ ^ 2
  have hc₁ : ‖c₁‖ ≤ 1 := by
    have harea := IsSchlicht.inversion_area_three_sum_le hf
    nlinarith [sq_nonneg ‖taylorCoeffZero f 4 - 2 * a₂ * a₃ + a₂ ^ 3‖,
      sq_nonneg ‖taylorCoeffZero f 5 - 2 * a₂ * taylorCoeffZero f 4 - a₃ ^ 2 +
        3 * a₂ ^ 2 * a₃ - a₂ ^ 4‖,
      norm_nonneg c₁]
  have ha₂ := IsSchlicht.norm_taylorCoeffZero_two_le hf
  have ha₃ : ‖taylorCoeffZero f 3‖ ≤ 3 := by simpa using IsSchlicht.norm_taylorCoeffZero_le hf 3
  have hid : taylorSymmToeplitzDet f 3 1 = 1 - 2 * a₂ ^ 2 + (a₂ ^ 2 - c₁) * a₃ := by
    rw [PaperLib.Complex.IsNormalizedAnalytic.taylorSymmToeplitzDet_three_one
      hf.isNormalizedAnalytic]
    dsimp only [a₂, a₃, c₁]; ring
  have htri : ‖taylorSymmToeplitzDet f 3 1‖ ≤
      1 + 2 * ‖a₂‖ ^ 2 + (‖a₂‖ ^ 2 + ‖c₁‖) * ‖a₃‖ := by
    rw [hid]
    calc ‖1 - 2 * a₂ ^ 2 + (a₂ ^ 2 - c₁) * a₃‖
        ≤ ‖1 - 2 * a₂ ^ 2‖ + ‖(a₂ ^ 2 - c₁) * a₃‖ := norm_add_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖2 * a₂ ^ 2‖) + ‖a₂ ^ 2 - c₁‖ * ‖a₃‖ :=
          add_le_add (norm_sub_le _ _) (norm_mul _ _).le
      _ ≤ (1 + 2 * ‖a₂‖ ^ 2) + (‖a₂ ^ 2‖ + ‖c₁‖) * ‖a₃‖ := by
          gcongr
          · rw [norm_one]
          · rw [norm_mul, Complex.norm_ofNat, norm_pow]
          · exact norm_sub_le _ _
      _ = 1 + 2 * ‖a₂‖ ^ 2 + (‖a₂‖ ^ 2 + ‖c₁‖) * ‖a₃‖ := by rw [norm_pow]
  have hmul : (‖a₂‖ ^ 2 + ‖c₁‖) * ‖a₃‖ ≤ (4 + 1) * 3 := by
    have h1 : ‖a₂‖ ^ 2 + ‖c₁‖ ≤ 4 + 1 := by
      change ‖taylorCoeffZero f 2‖ ^ 2 + ‖c₁‖ ≤ 4 + 1
      nlinarith [norm_nonneg (taylorCoeffZero f 2)]
    exact mul_le_mul h1 (by simpa [a₃] using ha₃) (norm_nonneg a₃) (by norm_num)
  change ‖taylorSymmToeplitzDet f 3 1‖ ≤ 1 + 2 * ‖taylorCoeffZero f 2‖ ^ 2 +
      (‖a₂‖ ^ 2 + ‖c₁‖) * ‖a₃‖ at htri
  nlinarith [norm_nonneg (taylorCoeffZero f 2)]

end TheoremA

/-! ### Theorem 3: symmetric Toeplitz bounds for $\mathcal{S}$ -/

section Theorem3

/-- Theorem 3(i): third-order symmetric Toeplitz bound `‖T_{3,2}(f)‖ ≤ 86.1684` for
`f ∈ IsSchlicht`. -/
theorem norm_taylorSymmToeplitzDet_three_two_le_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖taylorSymmToeplitzDet f 3 2‖ ≤ 861684 / 10000 := by
  let a₂ : ℂ := taylorCoeffZero f 2
  let a₃ : ℂ := taylorCoeffZero f 3
  let a₄ : ℂ := taylorCoeffZero f 4
  let a : ℝ := ‖a₂‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha₂ := IsSchlicht.norm_taylorCoeffZero_two_le hf
  have ha₃ : ‖taylorCoeffZero f 3‖ ≤ 3 := by simpa using IsSchlicht.norm_taylorCoeffZero_le hf 3
  have ha₄ : ‖taylorCoeffZero f 4‖ ≤ 4 := by simpa using IsSchlicht.norm_taylorCoeffZero_le hf 4
  have htri := norm_taylorSymmToeplitzDet_three_le 2 f
  by_cases ha_le : a ≤ 197 / 100
  · have hh := norm_taylorHankelDet_two_two_le_of_isSchlicht hf
    have h1 : a + ‖a₄‖ ≤ 197 / 100 + 4 := by linarith
    have h2 : a ^ 2 + ‖a₃‖ ^ 2 + ‖taylorHankelDet f 2 2‖ ≤
        (197 / 100) ^ 2 + 9 + 1361436 / 1000000 := by
      nlinarith [norm_nonneg a₃]
    have hprod : (a + ‖a₄‖) * (a ^ 2 + ‖a₃‖ ^ 2 + ‖taylorHankelDet f 2 2‖) ≤
        (197 / 100 + 4) * ((197 / 100) ^ 2 + 9 + 1361436 / 1000000) :=
      mul_le_mul h1 h2 (by positivity) (by norm_num)
    have hnum : (197 / 100 + 4 : ℝ) * ((197 / 100) ^ 2 + 9 + 1361436 / 1000000) ≤
        861684 / 10000 := by norm_num
    exact htri.trans (hprod.trans hnum)
  · push Not at ha_le
    let u : ℂ := a₃ - (3 / 4 : ℂ) * a₂ ^ 2
    let w : ℂ := -(a₄ / 2 - (3 / 4 : ℂ) * a₂ * a₃ + (5 / 16 : ℂ) * a₂ ^ 3)
    let U : ℝ := ‖u‖
    let W : ℝ := ‖w‖
    have hW0 : 0 ≤ W := norm_nonneg _
    have hid : taylorHankelDet f 2 2 = -(u ^ 2 + (1 / 16 : ℂ) * a₂ ^ 4 + 2 * a₂ * w) := by
      rw [taylorHankelDet_two_two]; dsimp only [a₂, a₃, a₄, u, w]; ring
    have hh_tri : ‖taylorHankelDet f 2 2‖ ≤ U ^ 2 + (1 / 16 : ℝ) * a ^ 4 + 2 * a * W := by
      rw [hid, norm_neg]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖u ^ 2 + (1 / 16 : ℂ) * a₂ ^ 4‖ ≤ U ^ 2 + (1 / 16 : ℝ) * a ^ 4 := by
        refine (norm_add_le _ _).trans ?_
        have h16 : ‖(1 / 16 : ℂ)‖ = 1 / 16 := by norm_num
        rw [norm_pow, norm_mul, norm_pow, h16]
      have h2 : ‖2 * a₂ * w‖ = 2 * a * W := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
      linarith
    have harea : (1 / 4 : ℝ) * a ^ 2 + (3 / 4 : ℝ) * U ^ 2 + 5 * W ^ 2 ≤ 1 := by
      have h := IsSchlicht.odd_lift_area_three_sum_le hf
      have hu_half : ‖a₃ / 2 - (3 / 8 : ℂ) * a₂ ^ 2‖ = U / 2 := by
        have heq : a₃ / 2 - (3 / 8 : ℂ) * a₂ ^ 2 = u / 2 := by dsimp only [u]; ring
        rw [heq, norm_div, Complex.norm_ofNat]
      have hw_eq : ‖a₄ / 2 - (3 / 4 : ℂ) * a₂ * a₃ + (5 / 16 : ℂ) * a₂ ^ 3‖ = W := by
        dsimp only [W, w]; rw [norm_neg]
      have ha_half : ‖a₂ / 2‖ = a / 2 := by rw [norm_div, Complex.norm_ofNat]
      change ‖a₂ / 2‖ ^ 2 + 3 * ‖a₃ / 2 - (3 / 8 : ℂ) * a₂ ^ 2‖ ^ 2 +
        5 * ‖a₄ / 2 - (3 / 4 : ℂ) * a₂ * a₃ + (5 / 16 : ℂ) * a₂ ^ 3‖ ^ 2 ≤ 1 at h
      rw [ha_half, hu_half, hw_eq] at h
      linarith
    have ha_sq_le : a ^ 2 ≤ 4 := by nlinarith [sq_nonneg U, sq_nonneg W]
    have ha_sq_gt : (80 / 29 : ℝ) < a ^ 2 := by nlinarith
    let t : ℝ := Real.sqrt (4 - a ^ 2)
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have ht_sq : t ^ 2 = 4 - a ^ 2 := Real.sq_sqrt (by linarith)
    let S : ℝ := Real.sqrt 5 * W
    have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hS_sq : S ^ 2 = 5 * W ^ 2 := by
      dsimp only [S]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hU_le : 3 * U ^ 2 ≤ t ^ 2 - 4 * S ^ 2 := by rw [ht_sq, hS_sq]; linarith
    have h2S_le_t : 2 * S ≤ t := by
      have hsq : (2 * S) ^ 2 ≤ t ^ 2 := by nlinarith [sq_nonneg U]
      nlinarith [mul_nonneg hs5_pos.le hW0]
    have hslope : (2 / 3 : ℝ) * (t + 2 * S) * Real.sqrt 5 ≤ 2 * a := by
      have h1 : (2 / 3 : ℝ) * (t + 2 * S) ≤ (4 / 3 : ℝ) * t := by linarith
      have h2 : ((4 / 3 : ℝ) * t * Real.sqrt 5) ^ 2 ≤ (2 * a) ^ 2 := by
        have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        have hlhs_sq : ((4 / 3 : ℝ) * t * Real.sqrt 5) ^ 2 = (16 / 9 : ℝ) * t ^ 2 * 5 := by
          linear_combination (16 / 9 : ℝ) * t ^ 2 * hs5_sq
        rw [hlhs_sq, ht_sq]
        nlinarith
      have h3 : (4 / 3 : ℝ) * t * Real.sqrt 5 ≤ 2 * a := by
        nlinarith [mul_nonneg (show 0 ≤ (4 / 3 : ℝ) * t by positivity) hs5_pos.le]
      nlinarith [mul_le_mul_of_nonneg_right h1 hs5_pos.le]
    have hUW_le : (U ^ 2 + 2 * a * W) * Real.sqrt 5 ≤ a * t := by
      have hWS : W * Real.sqrt 5 = S := mul_comm W (Real.sqrt 5)
      have hstep : 3 * (U ^ 2 + 2 * a * W) * Real.sqrt 5 ≤ 3 * a * t := by
        have hgap : 0 ≤ (t - 2 * S) * (3 * a - (t + 2 * S) * Real.sqrt 5) :=
          mul_nonneg (by linarith) (by linarith)
        have hmul_u := mul_le_mul_of_nonneg_right hU_le hs5_pos.le
        nlinarith
      linarith
    have hat_le : a * t ≤ (31 / 100 : ℝ) * Real.sqrt 5 := by
      have hsq : (a * t) ^ 2 ≤ ((31 / 100 : ℝ) * Real.sqrt 5) ^ 2 := by
        have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        have hr : ((31 / 100 : ℝ) * Real.sqrt 5) ^ 2 = (31 / 100 : ℝ) ^ 2 * 5 := by
          linear_combination (31 / 100 : ℝ) ^ 2 * hs5_sq
        rw [mul_pow, ht_sq, hr]
        have ha4_le : a ^ 2 * (4 - a ^ 2) ≤ 4 * (4 - (197 / 100 : ℝ) ^ 2) := by
          have hsub : 4 - a ^ 2 ≤ 4 - (197 / 100 : ℝ) ^ 2 := by nlinarith only [ha_le]
          exact mul_le_mul ha_sq_le hsub (sub_nonneg.mpr ha_sq_le) (by norm_num)
        have hnum_lt : 4 * (4 - (197 / 100 : ℝ) ^ 2) ≤ (31 / 100 : ℝ) ^ 2 * 5 := by norm_num
        exact ha4_le.trans hnum_lt
      have hpos_at : 0 ≤ a * t := mul_nonneg ha0 ht0
      have hpos_rhs : 0 ≤ (31 / 100 : ℝ) * Real.sqrt 5 := mul_nonneg (by norm_num) hs5_pos.le
      nlinarith only [hsq, hpos_at, hpos_rhs]
    have hUW_31 : U ^ 2 + 2 * a * W ≤ 31 / 100 :=
      le_of_mul_le_mul_right (hUW_le.trans hat_le) hs5_pos
    have ha4_16 : (1 / 16 : ℝ) * a ^ 4 ≤ 1 := by
      have ha4_le : a ^ 4 ≤ 16 := by
        have hsq2 : (a ^ 2) ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ (sq_nonneg _) ha_sq_le 2
        linarith only [hsq2, show a ^ 4 = (a ^ 2) ^ 2 by ring]
      linarith only [ha4_le]
    have hh_131 : ‖taylorHankelDet f 2 2‖ ≤ 131 / 100 := by
      linarith only [hh_tri, hUW_31, ha4_16]
    have h1 : a + ‖a₄‖ ≤ 6 := by linarith only [ha₂, ha₄]
    have ha3_sq : ‖a₃‖ ^ 2 ≤ 9 :=
      (pow_le_pow_left₀ (norm_nonneg _) ha₃ 2).trans_eq (by norm_num)
    have h2 : a ^ 2 + ‖a₃‖ ^ 2 + ‖taylorHankelDet f 2 2‖ ≤ 4 + 9 + 131 / 100 :=
      add_le_add (add_le_add ha_sq_le ha3_sq) hh_131
    have h2_nonneg : 0 ≤ a ^ 2 + ‖a₃‖ ^ 2 + ‖taylorHankelDet f 2 2‖ :=
      add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (norm_nonneg _)
    have hprod : (a + ‖a₄‖) * (a ^ 2 + ‖a₃‖ ^ 2 + ‖taylorHankelDet f 2 2‖) ≤
        6 * (4 + 9 + 131 / 100) :=
      mul_le_mul h1 h2 h2_nonneg (by norm_num)
    exact htri.trans (hprod.trans (by norm_num))

/-- Literal Theorem 3(ii): second-order symmetric Toeplitz bound `‖T_{2,3}(f)‖ ≤ 239.1895` for
`f ∈ IsSchlicht`. -/
theorem norm_taylorSymmToeplitzDet_two_three_le_paper_of_isSchlicht {f : ℂ → ℂ}
    (hf : IsSchlicht f) : ‖taylorSymmToeplitzDet f 2 3‖ ≤ 2391895 / 10000 :=
  (norm_taylorSymmToeplitzDet_two_three_le_of_isSchlicht hf).trans (by norm_num)

/-- Strong third-order symmetric Toeplitz bound `‖T_{3,3}(f)‖ ≤ 224` for `f ∈ IsSchlicht`. -/
theorem norm_taylorSymmToeplitzDet_three_three_le_224_of_isSchlicht {f : ℂ → ℂ}
    (hf : IsSchlicht f) : ‖taylorSymmToeplitzDet f 3 3‖ ≤ 224 := by
  have ha₃ : ‖taylorCoeffZero f 3‖ ≤ 3 := by simpa using IsSchlicht.norm_taylorCoeffZero_le hf 3
  have ha₄ : ‖taylorCoeffZero f 4‖ ≤ 4 := by simpa using IsSchlicht.norm_taylorCoeffZero_le hf 4
  have ha₅ : ‖taylorCoeffZero f 5‖ ≤ 5 := by simpa using IsSchlicht.norm_taylorCoeffZero_le hf 5
  have hh := norm_taylorHankelDet_two_three_le_three_of_isSchlicht hf
  have htri := norm_taylorSymmToeplitzDet_three_le 3 f
  have h1 : ‖taylorCoeffZero f 3‖ + ‖taylorCoeffZero f 5‖ ≤ 8 := by linarith
  have h2 : ‖taylorCoeffZero f 3‖ ^ 2 + ‖taylorCoeffZero f 4‖ ^ 2 +
      ‖taylorHankelDet f 2 3‖ ≤ 28 := by
    nlinarith [norm_nonneg (taylorCoeffZero f 3), norm_nonneg (taylorCoeffZero f 4)]
  have hprod : (‖taylorCoeffZero f 3‖ + ‖taylorCoeffZero f 5‖) *
      (‖taylorCoeffZero f 3‖ ^ 2 + ‖taylorCoeffZero f 4‖ ^ 2 + ‖taylorHankelDet f 2 3‖) ≤
      8 * 28 :=
    mul_le_mul h1 h2 (by positivity) (by norm_num)
  linarith

/-- Intended Theorem 3(ii): third-order symmetric Toeplitz bound `‖T_{3,3}(f)‖ ≤ 239.1895` for
`f ∈ IsSchlicht`. -/
theorem norm_taylorSymmToeplitzDet_three_three_le_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖taylorSymmToeplitzDet f 3 3‖ ≤ 2391895 / 10000 :=
  (norm_taylorSymmToeplitzDet_three_three_le_224_of_isSchlicht hf).trans (by norm_num)

end Theorem3

/-! ### Theorem 4: symmetric Toeplitz bounds for $\mathcal{S}$ with $a_2 = 0$ -/

section Theorem4

/-- Theorem 4(i): third-order symmetric Toeplitz bound `‖T_{3,2}(f)‖ ≤ 4 / 3` for
`f ∈ IsSchlicht` with `a_2 = 0`. -/
theorem norm_taylorSymmToeplitzDet_three_two_le_of_two_eq_zero_of_isSchlicht {f : ℂ → ℂ}
    (hf : IsSchlicht f) (ha₂ : taylorCoeffZero f 2 = 0) :
    ‖taylorSymmToeplitzDet f 3 2‖ ≤ 4 / 3 := by
  have harea := IsSchlicht.norm_sq_three_add_two_mul_norm_sq_four_le_one_of_two_eq_zero hf ha₂
  rw [taylorSymmToeplitzDet_three_two, ha₂]
  rw [show (0 - taylorCoeffZero f 4) *
      (0 ^ 2 - 2 * taylorCoeffZero f 3 ^ 2 + 0 * taylorCoeffZero f 4) =
      2 * taylorCoeffZero f 3 ^ 2 * taylorCoeffZero f 4 by ring]
  rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow]
  have hy0 : 0 ≤ ‖taylorCoeffZero f 4‖ := norm_nonneg _
  have h1 : 2 * ‖taylorCoeffZero f 3‖ ^ 2 * ‖taylorCoeffZero f 4‖ ≤
      2 * (1 - 2 * ‖taylorCoeffZero f 4‖ ^ 2) * ‖taylorCoeffZero f 4‖ := by
    nlinarith
  nlinarith [sq_nonneg (‖taylorCoeffZero f 4‖ - 1 / 2)]

/-- Strong bound `‖T_{2,3}(f)‖ ≤ 1` for `f ∈ IsSchlicht` with `a_2 = 0`. -/
theorem norm_taylorSymmToeplitzDet_two_three_le_of_two_eq_zero_of_isSchlicht {f : ℂ → ℂ}
    (hf : IsSchlicht f) (ha₂ : taylorCoeffZero f 2 = 0) :
    ‖taylorSymmToeplitzDet f 2 3‖ ≤ 1 := by
  have harea := IsSchlicht.norm_sq_three_add_two_mul_norm_sq_four_le_one_of_two_eq_zero hf ha₂
  rw [taylorSymmToeplitzDet_two_three]
  calc ‖taylorCoeffZero f 3 ^ 2 - taylorCoeffZero f 4 ^ 2‖
      ≤ ‖taylorCoeffZero f 3 ^ 2‖ + ‖taylorCoeffZero f 4 ^ 2‖ := norm_sub_le _ _
    _ = ‖taylorCoeffZero f 3‖ ^ 2 + ‖taylorCoeffZero f 4‖ ^ 2 := by rw [norm_pow, norm_pow]
    _ ≤ ‖taylorCoeffZero f 3‖ ^ 2 + 2 * ‖taylorCoeffZero f 4‖ ^ 2 := by
        nlinarith [sq_nonneg ‖taylorCoeffZero f 4‖]
    _ ≤ 1 := harea

/-- Literal Theorem 4(ii): decimal bound `‖T_{2,3}(f)‖ ≤ 7.3883` for `f ∈ IsSchlicht` with
`a_2 = 0`. -/
theorem norm_taylorSymmToeplitzDet_two_three_le_paper_of_two_eq_zero_of_isSchlicht {f : ℂ → ℂ}
    (hf : IsSchlicht f) (ha₂ : taylorCoeffZero f 2 = 0) :
    ‖taylorSymmToeplitzDet f 2 3‖ ≤ 73883 / 10000 :=
  (norm_taylorSymmToeplitzDet_two_three_le_of_two_eq_zero_of_isSchlicht hf ha₂).trans (by norm_num)

/-- Intended Theorem 4(ii): third-order symmetric Toeplitz bound `‖T_{3,3}(f)‖ ≤ 7.3883` for
`f ∈ IsSchlicht` with `a_2 = 0`. -/
theorem norm_taylorSymmToeplitzDet_three_three_le_of_two_eq_zero_of_isSchlicht {f : ℂ → ℂ}
    (hf : IsSchlicht f) (ha₂ : taylorCoeffZero f 2 = 0) :
    ‖taylorSymmToeplitzDet f 3 3‖ ≤ 73883 / 10000 := by
  have ha₃ := IsSchlicht.norm_taylorCoeffZero_three_le_one_of_two_eq_zero hf ha₂
  have ha₅ := IsSchlicht.norm_taylorCoeffZero_five_le_of_two_eq_zero hf ha₂
  have harea := IsSchlicht.norm_sq_three_add_two_mul_norm_sq_four_le_one_of_two_eq_zero hf ha₂
  have hh := norm_taylorHankelDet_two_three_le_two_of_two_eq_zero_of_isSchlicht hf ha₂
  have htri := norm_taylorSymmToeplitzDet_three_le 3 f
  have h1 : ‖taylorCoeffZero f 3‖ + ‖taylorCoeffZero f 5‖ ≤ 7 / 4 + 1 / Real.sqrt 7 := by
    linarith
  have h2 : ‖taylorCoeffZero f 3‖ ^ 2 + ‖taylorCoeffZero f 4‖ ^ 2 +
      ‖taylorHankelDet f 2 3‖ ≤ 3 := by
    nlinarith [sq_nonneg ‖taylorCoeffZero f 4‖]
  have hsqrt : 1 / Real.sqrt 7 ≤ 38 / 100 := by
    have hs7 : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_le_iff₀ hs7]
    have hsq : (1 : ℝ) ^ 2 ≤ (38 / 100 * Real.sqrt 7) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith
  have h1_rat : ‖taylorCoeffZero f 3‖ + ‖taylorCoeffZero f 5‖ ≤ 213 / 100 := by linarith
  have hprod : (‖taylorCoeffZero f 3‖ + ‖taylorCoeffZero f 5‖) *
      (‖taylorCoeffZero f 3‖ ^ 2 + ‖taylorCoeffZero f 4‖ ^ 2 + ‖taylorHankelDet f 2 3‖) ≤
      (213 / 100) * 3 :=
    mul_le_mul h1_rat h2 (by positivity) (by norm_num)
  linarith

end Theorem4

end Papers.arxiv_2509_09385
