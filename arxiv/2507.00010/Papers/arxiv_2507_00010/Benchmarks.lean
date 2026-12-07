module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Yin Peng, Bing-Zhao Li, "The 2p order
   Heisenberg-Pauli-Weyl uncertainty principles related to the offset linear canonical
   transform", arXiv:2507.00010 (v2), https://arxiv.org/abs/2507.00010. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00010.Examples

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Unimodular Parameter Benchmarks for Examples 2 and 3 (`arXiv:2507.00010v2`)

This module formalizes Examples 2 and 3 and Figures 4–5 from Section 4 of
Jia-Yin Peng and Bing-Zhao Li, *"The $2p$ order Heisenberg–Pauli–Weyl uncertainty principles
related to the offset linear canonical transform"*, `arXiv:2507.00010v2`:

1. Unimodular parameter family `sl2OfTopBottom` and benchmark matrices `sl2Ex2`, `sl2Ex3`,
   verifying the chirp ratio $a / b = 12$ and determinant conditions.
2. Exact weighted spatial and OLCT moments, HPW/SHW table bounds, and comparison function
   evaluations at $r = 2$ (Example 2, Figure 4) and $r = 10$ (Example 3, Figure 5).
3. Certified numerical bracket for $\sqrt{\mathrm{tableBoundSHW}(1/2, 2)} \approx
   1.904493221525881$.

## Main declarations

* `Papers.arxiv_2507_00010.sl2OfTopBottom`,
  `Papers.arxiv_2507_00010.sl2OfTopBottom_zero_zero`,
  `Papers.arxiv_2507_00010.sl2OfTopBottom_zero_one`,
  `Papers.arxiv_2507_00010.sl2OfTopBottom_one_zero`,
  `Papers.arxiv_2507_00010.sl2OfTopBottom_one_one`
* `Papers.arxiv_2507_00010.sl2Ex2`, `Papers.arxiv_2507_00010.sl2Ex3`,
  `Papers.arxiv_2507_00010.sl2Ex2_chirp_ratio`,
  `Papers.arxiv_2507_00010.sl2Ex3_chirp_ratio`
* `Papers.arxiv_2507_00010.example2_printed_quadruple_det`,
  `Papers.arxiv_2507_00010.example3_printed_quadruple_det`,
  `Papers.arxiv_2507_00010.example2_signal_apply`,
  `Papers.arxiv_2507_00010.example3_signal_apply`,
  `Papers.arxiv_2507_00010.example2_moments_and_bounds`,
  `Papers.arxiv_2507_00010.example2_numerical_sqrt_bound`,
  `Papers.arxiv_2507_00010.example3_moments_and_comparison`

## Source correspondence

* Examples 2 and 3 and Figures 4–5: `sl2OfTopBottom`, `sl2Ex2`,
  `sl2Ex3`, `example2_moments_and_bounds`, `example2_numerical_sqrt_bound`,
  `example3_moments_and_comparison`.
* Determinant verification (`example2_printed_quadruple_det`,
  `example3_printed_quadruple_det`) and scaling factor $b = 0.5$ vs $b = 0.05$
  (`example2_numerical_sqrt_bound`) documented in `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory
open scoped MatrixGroups Real

namespace Papers.arxiv_2507_00010

section ExamplesTwoAndThree

/-- Unimodular `2 × 2` matrix `![![a, b], ![(a * d - 1) / b, d]]` in `SL(2, ℝ)` for `b ≠ 0`. -/
@[expose]
def sl2OfTopBottom (a b d : ℝ) (hb : b ≠ 0) : SL(2, ℝ) :=
  ⟨Matrix.of ![![a, b], ![(a * d - 1) / b, d]], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring⟩

/-- Top-left entry of `sl2OfTopBottom`. -/
@[simp, grind =]
theorem sl2OfTopBottom_zero_zero (a b d : ℝ) (hb : b ≠ 0) :
    sl2OfTopBottom a b d hb 0 0 = a := by
  rfl

/-- Top-right entry of `sl2OfTopBottom`. -/
@[simp, grind =]
theorem sl2OfTopBottom_zero_one (a b d : ℝ) (hb : b ≠ 0) :
    sl2OfTopBottom a b d hb 0 1 = b := by
  rfl

/-- Bottom-left entry of `sl2OfTopBottom`. -/
@[simp, grind =]
theorem sl2OfTopBottom_one_zero (a b d : ℝ) (hb : b ≠ 0) :
    sl2OfTopBottom a b d hb 1 0 = (a * d - 1) / b := by
  rfl

/-- Bottom-right entry of `sl2OfTopBottom`. -/
@[simp, grind =]
theorem sl2OfTopBottom_one_one (a b d : ℝ) (hb : b ≠ 0) :
    sl2OfTopBottom a b d hb 1 1 = d := by
  rfl

/-- First unimodular OLCT matrix (`a = 3 / 5`, `b = 1 / 20`, `c = -76 / 5`, `d = 2 / 5`). -/
@[expose]
def sl2Ex2 : SL(2, ℝ) :=
  sl2OfTopBottom (3 / 5) (1 / 20) (2 / 5) (by norm_num)

/-- Second unimodular OLCT matrix (`a = 6`, `b = 1 / 2`, `c = 14 / 5`, `d = 2 / 5`). -/
@[expose]
def sl2Ex3 : SL(2, ℝ) :=
  sl2OfTopBottom 6 (1 / 2) (2 / 5) (by norm_num)

/-- Chirp ratio `a / b = 12` for `sl2Ex2`. -/
theorem sl2Ex2_chirp_ratio :
    sl2Ex2 0 0 / sl2Ex2 0 1 = 12 := by
  norm_num [sl2Ex2]

/-- Chirp ratio `a / b = 12` for `sl2Ex3`. -/
theorem sl2Ex3_chirp_ratio :
    sl2Ex3 0 0 / sl2Ex3 0 1 = 12 := by
  norm_num [sl2Ex3]

/-- Exact determinant calculation for `(a, b, c, d) = (0.6, 0.05, 0.5, 0.4)`:
`a * d - b * c = 0.215 ≠ 1`, while unimodularity requires `c = -15.2`. -/
theorem example2_printed_quadruple_det :
    (3 / 5 : ℝ) * (2 / 5) - (1 / 20) * (1 / 2) = 43 / 200 ∧
      (43 / 200 : ℝ) ≠ 1 ∧
      ((3 / 5 : ℝ) * (2 / 5) - 1) / (1 / 20) = -(76 / 5) := by
  norm_num

/-- Exact determinant calculation for `(a, b, c, d) = (6, 0.5, 0.5, 0.4)`:
`a * d - b * c = 2.15 ≠ 1`, while unimodularity requires `c = 2.8`. -/
theorem example3_printed_quadruple_det :
    (6 : ℝ) * (2 / 5) - (1 / 2) * (1 / 2) = 43 / 20 ∧
      (43 / 20 : ℝ) ≠ 1 ∧
      ((6 : ℝ) * (2 / 5) - 1) / (1 / 2) = 14 / 5 := by
  norm_num

/-- Pointwise formula `f(t) = exp(-t^2) * exp(-i * 6 * t^2)` for the `r = 2` benchmark signal. -/
theorem example2_signal_apply (t : ℝ) :
    exampleSignal 2 12 (by norm_num) t =
      Complex.exp (((-(t ^ 2) : ℝ) : ℂ)) * Complex.exp (-((6 * t ^ 2 : ℝ) : ℂ) * Complex.I) := by
  rw [exampleSignal_apply]
  congr 2
  · congr 1
    ring_nf
  · congr 2
    ring_nf

/-- Pointwise formula `f(t) = exp(-5 * t^2) * exp(-i * 6 * t^2)` for the `r = 10` benchmark signal.
-/
theorem example3_signal_apply (t : ℝ) :
    exampleSignal 10 12 (by norm_num) t =
      Complex.exp (((-(5 * t ^ 2) : ℝ) : ℂ)) *
        Complex.exp (-((6 * t ^ 2 : ℝ) : ℂ) * Complex.I) := by
  rw [exampleSignal_apply]
  congr 2
  · congr 1
    ring_nf
  · congr 2
    ring_nf

/-- Exact moment, bound, and comparison-function evaluations at `r = 2` for `sl2Ex2` and `sl2Ex3`
at offsets `(0, 1)`. -/
theorem example2_moments_and_bounds :
    let f := exampleSignal 2 12 (by norm_num)
    (∫ t : ℝ, (exampleWeight 2 t) ^ 2 * t ^ 2 * ‖f t‖ ^ 2 =
        5 / 4 * Real.exp 2 * Real.sqrt (Real.pi / 2)) ∧
      (∫ ξ : ℝ, ξ ^ 2 * ‖olct1DSchwartz sl2Ex2 0 1 f ξ‖ ^ 2 =
        1 / 800 * Real.sqrt (Real.pi * 2)) ∧
      (∫ ξ : ℝ, ξ ^ 2 * ‖olct1DSchwartz sl2Ex3 0 1 f ξ‖ ^ 2 =
        1 / 8 * Real.sqrt (Real.pi * 2)) ∧
      tableBoundSHW (1 / 20) 2 = 1 / 640 * Real.pi * Real.exp 2 ∧
      tableBoundSHW (1 / 2) 2 = 5 / 32 * Real.pi * Real.exp 2 ∧
      tableBoundHPW (1 / 2) 2 = 1 / 8 * Real.pi * Real.exp 1 ∧
      shwComparisonDiff 2 = 5 / 4 * Real.exp 1 - 1 ∧
      3 / 2 < shwComparisonDiff 2 := by
  have hspat := exampleSignal_spatial_second_moment 12 (r := 2) (by norm_num)
  have holct2 : ∫ ξ : ℝ, ξ ^ 2 * ‖olct1DSchwartz sl2Ex2 0 1
      (exampleSignal 2 12 (by norm_num)) ξ‖ ^ 2 = 1 / 800 * Real.sqrt (Real.pi * 2) := by
    have hb2 : sl2Ex2 0 1 = 1 / 20 := rfl
    have h0 := exampleSignal_olct_second_moment (M := sl2Ex2) (by rw [hb2]; norm_num)
      1 (r := 2) (by norm_num)
    rw [sl2Ex2_chirp_ratio, hb2] at h0
    linarith
  have holct3 : ∫ ξ : ℝ, ξ ^ 2 * ‖olct1DSchwartz sl2Ex3 0 1
      (exampleSignal 2 12 (by norm_num)) ξ‖ ^ 2 = 1 / 8 * Real.sqrt (Real.pi * 2) := by
    have hb3 : sl2Ex3 0 1 = 1 / 2 := rfl
    have h0 := exampleSignal_olct_second_moment (M := sl2Ex3) (by rw [hb3]; norm_num)
      1 (r := 2) (by norm_num)
    rw [sl2Ex3_chirp_ratio, hb3] at h0
    linarith
  have hlt := lt_shwComparisonDiff (r := 2) (by norm_num)
  refine ⟨?_, holct2, holct3, ?_, ?_, ?_, ?_, ?_⟩
  · convert hspat using 1
    norm_num
    ring
  · rw [tableBoundSHW_def]
    ring
  · rw [tableBoundSHW_def]
    ring
  · rw [tableBoundHPW_def]
    norm_num
    ring
  · rw [shwComparisonDiff_def]
    norm_num
    ring
  · linarith

/-- Numerical certification of `Real.sqrt (tableBoundSHW (1 / 2) 2)` to within `10 ^ (-9)` of
`1.904493221525881`. -/
theorem example2_numerical_sqrt_bound :
    |Real.sqrt (tableBoundSHW (1 / 2) 2) - 1904493221525881 / 10 ^ 15| < 1 / 10 ^ 9 := by
  have hval : tableBoundSHW (1 / 2) 2 = 5 / 32 * Real.pi * Real.exp 2 := by
    rw [tableBoundSHW_def]
    ring
  have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hsqrt : Real.sqrt (tableBoundSHW (1 / 2) 2) =
      Real.sqrt (5 / 32 * Real.pi) * Real.exp 1 := by
    rw [hval, hexp2, Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos 1).le]
  have hpi_lo : (3.1415926535 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (3.1415926536 : ℝ) := by linarith [Real.pi_lt_d20]
  have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hs_lo : (0.7006239020 : ℝ) < Real.sqrt (5 / 32 * Real.pi) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.7006239020)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hs_hi : Real.sqrt (5 / 32 * Real.pi) < (0.7006239021 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.7006239021)]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hprod_lo : (0.7006239020 : ℝ) * 2.7182818283 <
      Real.sqrt (5 / 32 * Real.pi) * Real.exp 1 :=
    mul_lt_mul' hs_lo.le he_lo (by norm_num) (by positivity)
  have hprod_hi : Real.sqrt (5 / 32 * Real.pi) * Real.exp 1 <
      (0.7006239021 : ℝ) * 2.7182818286 :=
    mul_lt_mul hs_hi he_hi.le (Real.exp_pos 1) (by norm_num)
  rw [hsqrt, abs_sub_lt_iff]
  constructor <;> linarith

/-- Exact moment, bound, and comparison-function evaluations at `r = 10` for `sl2Ex2` and `sl2Ex3`
at offsets `(0, 1)`. -/
theorem example3_moments_and_comparison :
    let f := exampleSignal 10 12 (by norm_num)
    (∫ t : ℝ, (exampleWeight 10 t) ^ 2 * t ^ 2 * ‖f t‖ ^ 2 =
        21 / 20 * Real.exp 10 * Real.sqrt (Real.pi / 10)) ∧
      (∫ ξ : ℝ, ξ ^ 2 * ‖olct1DSchwartz sl2Ex2 0 1 f ξ‖ ^ 2 =
        1 / 800 * Real.sqrt (Real.pi * 10)) ∧
      (∫ ξ : ℝ, ξ ^ 2 * ‖olct1DSchwartz sl2Ex3 0 1 f ξ‖ ^ 2 =
        1 / 8 * Real.sqrt (Real.pi * 10)) ∧
      shwComparisonDiff 10 = 21 / 20 * Real.exp 5 - 9 / 5 ∧
      153 < shwComparisonDiff 10 := by
  have hspat := exampleSignal_spatial_second_moment 12 (r := 10) (by norm_num)
  have holct2 : ∫ ξ : ℝ, ξ ^ 2 * ‖olct1DSchwartz sl2Ex2 0 1
      (exampleSignal 10 12 (by norm_num)) ξ‖ ^ 2 = 1 / 800 * Real.sqrt (Real.pi * 10) := by
    have hb2 : sl2Ex2 0 1 = 1 / 20 := rfl
    have h0 := exampleSignal_olct_second_moment (M := sl2Ex2) (by rw [hb2]; norm_num)
      1 (r := 10) (by norm_num)
    rw [sl2Ex2_chirp_ratio, hb2] at h0
    linarith
  have holct3 : ∫ ξ : ℝ, ξ ^ 2 * ‖olct1DSchwartz sl2Ex3 0 1
      (exampleSignal 10 12 (by norm_num)) ξ‖ ^ 2 = 1 / 8 * Real.sqrt (Real.pi * 10) := by
    have hb3 : sl2Ex3 0 1 = 1 / 2 := rfl
    have h0 := exampleSignal_olct_second_moment (M := sl2Ex3) (by rw [hb3]; norm_num)
      1 (r := 10) (by norm_num)
    rw [sl2Ex3_chirp_ratio, hb3] at h0
    linarith
  have hdiff : shwComparisonDiff 10 = 21 / 20 * Real.exp 5 - 9 / 5 := by
    rw [shwComparisonDiff_def]
    norm_num
    ring
  have hexp5 : (148 : ℝ) < Real.exp 5 := by
    have he1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp_eq : Real.exp 5 = (Real.exp 1) ^ 5 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hexp_eq]
    have hpow := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num : 5 ≠ 0)
    linarith
  refine ⟨?_, holct2, holct3, hdiff, ?_⟩
  · convert hspat using 1
    ring_nf
  · linarith

end ExamplesTwoAndThree

end Papers.arxiv_2507_00010

end
