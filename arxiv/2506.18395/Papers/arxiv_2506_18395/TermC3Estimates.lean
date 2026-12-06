module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Ziwei, Zheng Zhiyong, "The second
   moment of Ramanujan sums", arXiv:2506.18395, https://arxiv.org/abs/2506.18395. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18395.TermEstimates

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaGrowthBounds
import PaperLib.NumberTheory.LSeries.ZetaShortInterval.ZetaDiffL2
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Contour-Shift Estimates and Secondary Term Analysis for `C₃`

This module formalizes Subsection 3.3 (`\label{discussion}`) of Hong and Zheng's paper
*The second moment of Ramanujan sums* (`arXiv:2506.18395v3`), defining the secondary integral
`termC3Res`, proving unconditional `Re s ≥ 1` polynomial bounds for `negZetaRatio`, extracting
the residue at `s₂ = s₁` unconditionally (`termC3_eq_termC3Res_add_rem`) and with conditional RH
shift (`termC3_sub_termC3Res_estimate_of_rh`), and establishing Cases 1–3 (`y = x²`, `y < x²`,
`y > x²`) as well as the unconditional remainder estimate used to refute eq. (3.5) (`\eqref{C3}`,
`main.tex:374-381`, branch `line 377`) at `y = x²`.

## Main declarations

- `Papers.arxiv_2506_18395.termC3Res`, `Papers.arxiv_2506_18395.termC3Res_def`,
  `Papers.arxiv_2506_18395.termC3Res_eq_zeta_div`: the secondary contour integral arising from
  the simple pole `s₂ = s₁` of `C₃`.
- `Papers.arxiv_2506_18395.norm_negZetaRatio_one_add_mul_I`,
  `Papers.arxiv_2506_18395.differentiableAt_negZetaRatio_of_one_le_re`,
  `Papers.arxiv_2506_18395.differentiableOn_negZetaRatio_of_one_le_re`,
  `Papers.arxiv_2506_18395.exists_norm_inv_riemannZeta_le_of_one_le_re`,
  `Papers.arxiv_2506_18395.exists_norm_negZetaRatio_le_of_one_le_strip`: unconditional
  analyticity, unit-modulus symmetry on `Re s = 1`, and polynomial strip bounds for `1 / ζ(s)` and
  `ζ(2 - s) / ζ(s)` on `Re s ≥ 1`.
- `Papers.arxiv_2506_18395.termC3Res_shift_of_one_le`,
  `Papers.arxiv_2506_18395.termC3Res_shift_of_rh`,
  `Papers.arxiv_2506_18395.termC3Res_x_sq_eq`: contour-abscissa invariance for `termC3Res` and
  factorization at `y = x²`.
- `Papers.arxiv_2506_18395.termC3_eq_termC3Res_add_rem`,
  `Papers.arxiv_2506_18395.termC3_rem_estimate_no_rh`: unconditional residue extraction and
  remainder bound for `termC3`.
- `Papers.arxiv_2506_18395.termC3_sub_termC3Res_estimate_of_rh`,
  `Papers.arxiv_2506_18395.termC3_eq_x_sq_of_rh`,
  `Papers.arxiv_2506_18395.termC3_estimate_x_sq_of_rh`,
  `Papers.arxiv_2506_18395.termC3_estimate_lt_x_sq_of_rh`,
  `Papers.arxiv_2506_18395.termC3_estimate_ge_x_sq_of_rh`: conditional estimates for `termC3`
  under `RiemannHypothesis` in Cases 1–3 (`y = x²`, `y < x²`, `y > x²`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.18395v3`), Subsection 3.3
(`\label{discussion}`): eq. (3.4) (`\eqref{eq:C_3}`, `main.tex:324`), Cases 1–3, and eq. (3.5)
(`\eqref{C3}`, `main.tex:374-381`, branch `line 377`).

## Formalization notes

- In `arXiv:2506.18395v3`, Subsection 3.3 eq. (3.4) (`\eqref{eq:C_3}`, `main.tex:324`) is the
  valid residue-extraction identity for `C_3`.
- In Subsection 3.3 Case 2 (`main.tex:354-361`) and eq. (3.5) (`\eqref{C3}`, `main.tex:374-381`,
  branch `line 377`), the paper states
  `C_3 \ll y^{3/2 - \varepsilon} x^{1 + \varepsilon} + y^{1/2 + \varepsilon} x^{3/2 + \varepsilon}`
  for `x < y \le x^2`, miscomputing the exponent of `x` in `(x^2 / y)^{1/2 + \varepsilon}` as
  `1 + \varepsilon` instead of `1 + 2\varepsilon` (matching Theorem 1.2 Part 1) and omitting the
  Case 1 secondary term `y^2` (`\sim c_0 x^4`) at `y = x^2` (`main.tex:340-349`).
  `termC3_rem_estimate_no_rh` provides the unconditional remainder estimate used to refute
  eq. (3.5) (`\eqref{C3}`, `main.tex:374-381`, branch `line 377`) at `y = x^2`, while
  `termC3_estimate_lt_x_sq_of_rh` and `termC3_eq_x_sq_of_rh` prove the repaired bounds.
-/

public section

open Complex Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2506_18395

/-! ### Secondary contour integral `termC3Res` -/

section TermC3ResDef

/-- The secondary contour integral `(y² / ζ(2)) (2πi)⁻¹ ∫_{(c₁)} (ζ(2 - s₁) / ζ(s₁)) (x² / y)^{s₁}`
`Ŵ(2 - s₁) Ŵ(s₁)² ds₁` extracted from `termC3` at the simple pole `s₂ = s₁`, using the
holomorphic continuation `negZetaRatio` across `s₁ = 1`. -/
@[expose] noncomputable def termC3Res (W : ℝ → ℝ) (x y c₁ : ℝ) : ℂ :=
  ((y ^ 2 : ℝ) : ℂ) / riemannZeta 2 *
    verticalIntegral
      (fun s₁ ↦ negZetaRatio s₁ * ((x ^ 2 / y : ℝ) : ℂ) ^ s₁ *
        mellinW W (2 - s₁) * mellinW W s₁ ^ 2)
      c₁

/-- Definitional unfolding of `termC3Res`. -/
theorem termC3Res_def (W : ℝ → ℝ) (x y c₁ : ℝ) :
    termC3Res W x y c₁ =
      ((y ^ 2 : ℝ) : ℂ) / riemannZeta 2 *
        verticalIntegral
          (fun s₁ ↦ negZetaRatio s₁ * ((x ^ 2 / y : ℝ) : ℂ) ^ s₁ *
            mellinW W (2 - s₁) * mellinW W s₁ ^ 2)
          c₁ :=
  rfl

/-- Along any vertical line `Re s₁ = c₁`, `termC3Res W x y c₁` agrees with the vertical integral
written directly with `riemannZeta (2 - s₁) / riemannZeta s₁` (up to the single point `s₁ = 1` of
measure zero when `c₁ = 1`). -/
theorem termC3Res_eq_zeta_div (W : ℝ → ℝ) (x y c₁ : ℝ) :
    termC3Res W x y c₁ =
      ((y ^ 2 : ℝ) : ℂ) / riemannZeta 2 *
        verticalIntegral
          (fun s₁ ↦ (riemannZeta (2 - s₁) / riemannZeta s₁) * ((x ^ 2 / y : ℝ) : ℂ) ^ s₁ *
            mellinW W (2 - s₁) * mellinW W s₁ ^ 2)
          c₁ := by
  rw [termC3Res_def, verticalIntegral_def, verticalIntegral_def]
  congr 2
  refine integral_congr_ae ?_
  by_cases hc₁ : c₁ = 1
  · subst hc₁
    have hne : ∀ᵐ t : ℝ, t ≠ 0 := ae_iff.2 (by simp)
    filter_upwards [hne] with t ht
    have hs1 : (1 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h ↦
      ht (by simpa using congrArg Complex.im h)
    simp [negZetaRatio_eq hs1]
  · filter_upwards with t
    have hs1 : (c₁ : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h ↦
      hc₁ (by simpa using congrArg Complex.re h)
    simp [negZetaRatio_eq hs1]

private lemma y_sq_mul_x_sq_div_y_cpow {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℂ) :
    ((y ^ 2 : ℝ) : ℂ) * ((x ^ 2 / y : ℝ) : ℂ) ^ s = (y : ℂ) ^ (2 - s) * (x : ℂ) ^ (s + s) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hxy0 : ((x ^ 2 / y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hy2 : ((y ^ 2 : ℝ) : ℂ) = Complex.exp ((Real.log y : ℂ) * 2) := by
    have hp : ((y ^ 2 : ℝ) : ℂ) = (y : ℂ) ^ (2 : ℂ) := by norm_cast
    rw [hp, Complex.cpow_def_of_ne_zero hy0, Complex.ofReal_log hy.le]
  have hdiv : ((x ^ 2 / y : ℝ) : ℂ) ^ s =
      Complex.exp (((2 * Real.log x - Real.log y : ℝ) : ℂ) * s) := by
    rw [Complex.cpow_def_of_ne_zero hxy0, ← Complex.ofReal_log (by positivity : 0 ≤ x ^ 2 / y),
      Real.log_div (pow_ne_zero 2 hx.ne') hy.ne', Real.log_pow]
    push_cast; rfl
  have hyr : (y : ℂ) ^ (2 - s) = Complex.exp ((Real.log y : ℂ) * (2 - s)) := by
    rw [Complex.cpow_def_of_ne_zero hy0, Complex.ofReal_log hy.le]
  have hxr : (x : ℂ) ^ (s + s) = Complex.exp ((Real.log x : ℂ) * (s + s)) := by
    rw [Complex.cpow_def_of_ne_zero hx0, Complex.ofReal_log hx.le]
  rw [hy2, hdiv, hyr, hxr, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

end TermC3ResDef

/-! ### Unconditional analyticity and vertical strip bounds for `negZetaRatio` on `Re s ≥ 1` -/

section UnconditionalOneStrip

private lemma rpow_one_add_abs_sub_le {A : ℝ} (hA : 0 ≤ A) (a b : ℝ) :
    (1 + |a - b|) ^ A ≤ (1 + |a|) ^ A * (1 + |b|) ^ A := by
  rw [← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 1 + |a|) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (one_add_abs_sub_le a b) hA

private lemma rpow_add2 {x : ℝ} (hx : 0 < x) (a b : ℝ) : x ^ a * x ^ b = x ^ (a + b) :=
  (Real.rpow_add hx a b).symm

private lemma rpow_add3 {x : ℝ} (hx : 0 < x) (a b c : ℝ) :
    x ^ a * x ^ b * x ^ c = x ^ (a + b + c) := by
  rw [Real.rpow_add hx, Real.rpow_add hx]

private lemma norm_cpow_ofReal_le_max {x a b σ t : ℝ} (hx : 0 < x) (hσ : σ ∈ Set.Icc a b) :
    ‖(x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ max (x ^ a) (x ^ b) := by
  have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, hre]
  rcases le_or_gt 1 x with hx1 | hx1
  · exact (Real.rpow_le_rpow_of_exponent_le hx1 hσ.2).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le hσ.1).trans (le_max_left _ _)

private lemma riemannZeta₁_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : riemannZeta₁ s ≠ 0 := by
  by_cases hs1 : s = 1
  · simp [hs1]
  · have heq : riemannZeta₁ s = (s - 1) * riemannZeta s := by
      rw [riemannZeta_eq_inv_sub_mul hs1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs1),
        one_mul]
    rw [heq]
    exact mul_ne_zero (sub_ne_zero.mpr hs1) (riemannZeta_ne_zero_of_one_le_re hs)

/-- Unconditional unit-modulus symmetry `‖negZetaRatio (1 + i t)‖ = 1` on `Re s = 1`, via
Schwarz reflection for `riemannZeta₁`. -/
theorem norm_negZetaRatio_one_add_mul_I (t : ℝ) :
    ‖negZetaRatio (1 + (t : ℂ) * Complex.I)‖ = 1 := by
  set s : ℂ := 1 + (t : ℂ) * Complex.I
  have hs_re : 1 ≤ s.re := by simp [s]
  have h2s : 2 - s = starRingEnd ℂ s := by
    apply Complex.ext <;> simp [s]; norm_num
  rw [negZetaRatio_def, h2s, ExplicitPrimeAbundancy.riemannZeta₁_conj s, norm_div, norm_neg,
    Complex.norm_conj]
  exact div_self (norm_ne_zero_iff.mpr (riemannZeta₁_ne_zero_of_one_le_re hs_re))

/-- Unconditional complex differentiability of `negZetaRatio` at every point with `1 ≤ Re s`. -/
theorem differentiableAt_negZetaRatio_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    DifferentiableAt ℂ negZetaRatio s := by
  have hfun : negZetaRatio = fun z : ℂ ↦ -riemannZeta₁ (2 - z) / riemannZeta₁ z :=
    funext negZetaRatio_def
  rw [hfun]
  have hnum : DifferentiableAt ℂ (fun z : ℂ ↦ -riemannZeta₁ (2 - z)) s :=
    (differentiable_riemannZeta₁.differentiableAt.comp s
      ((differentiableAt_const 2).sub differentiableAt_id)).neg
  exact hnum.div differentiable_riemannZeta₁.differentiableAt
    (riemannZeta₁_ne_zero_of_one_le_re hs)

/-- Unconditional holomorphicity of `negZetaRatio` on the closed half-plane `{s : ℂ | 1 ≤ s.re}`.
-/
theorem differentiableOn_negZetaRatio_of_one_le_re :
    DifferentiableOn ℂ negZetaRatio {s : ℂ | 1 ≤ s.re} :=
  fun _ hs ↦ (differentiableAt_negZetaRatio_of_one_le_re hs).differentiableWithinAt

private lemma norm_riemannZeta_one_add_two_mul_I_le {σ t : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (ht : 4 ≤ t) :
    ‖riemannZeta (1 + (σ : ℂ) + 2 * (t : ℂ) * Complex.I)‖ ≤ 20 * Real.log t := by
  set N : ℕ := ⌈2 * t⌉₊
  have _ht0 : 0 < t := by linarith
  have hN1 : 1 ≤ N := by
    have : (8 : ℝ) ≤ (N : ℝ) := (by linarith : (8 : ℝ) ≤ 2 * t).trans (Nat.le_ceil _)
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (N : ℝ))
  have hN_ge : 2 * t ≤ (N : ℝ) := Nat.le_ceil _
  have hN_le : (N : ℝ) ≤ 2 * t + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hlogt_ge1 : 1 ≤ Real.log t := by
    have he4 : Real.exp 1 ≤ 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (he4.trans ht)
  set s : ℂ := 1 + (σ : ℂ) + 2 * (t : ℂ) * Complex.I
  have hs_re : s.re = 1 + σ := by simp [s]
  have hs_im : s.im = 2 * t := by simp [s]
  have hEM := RiemannZeta.norm_riemannZeta_sub_sum_le hN1
    (show 0 < s.re by rw [hs_re]; linarith) (show s.im ≠ 0 by rw [hs_im]; linarith)
  have hsum_le : ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤ 3 * Real.log t := by
    have hlogN : Real.log (N : ℝ) ≤ 2 * Real.log t := by
      have h1 := Real.log_le_log (by positivity) (show (N : ℝ) ≤ t ^ 2 by nlinarith)
      rw [Real.log_pow] at h1; simpa using h1
    calc ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖(n : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, ((n : ℝ)⁻¹) := Finset.sum_le_sum fun n hn ↦ by
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
            Complex.neg_re, hs_re, ← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
      _ ≤ Real.log (N : ℝ) + 1 := Nat.sum_Icc_inv_le_log_add_one hN1
      _ ≤ 3 * Real.log t := by linarith
  have hrem_le : (N : ℝ) ^ (1 - s.re) / |s.im| + ‖s‖ / s.re * (N : ℝ) ^ (-s.re) ≤ 4 := by
    rw [hs_re, hs_im, abs_of_pos (by linarith)]
    have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hr1 : (N : ℝ) ^ (1 - (1 + σ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN1_r (by linarith)
    have hr2 : (N : ℝ) ^ (-(1 + σ)) ≤ (N : ℝ) ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1_r (by linarith)
    have hs_norm : ‖s‖ ≤ 2 + 2 * t := by
      calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        _ = (1 + σ) + 2 * t := by
            rw [hs_re, hs_im, abs_of_pos (by linarith), abs_of_pos (by linarith)]
        _ ≤ 2 + 2 * t := by linarith
    have ht1 : (N : ℝ) ^ (1 - (1 + σ)) / (2 * t) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    have ht2 : ‖s‖ / (1 + σ) * (N : ℝ) ^ (-(1 + σ)) ≤ 3 := by
      have hdiv : ‖s‖ / (1 + σ) ≤ 2 + 2 * t :=
        (div_le_iff₀ (by linarith)).mpr (by nlinarith)
      calc ‖s‖ / (1 + σ) * (N : ℝ) ^ (-(1 + σ))
          ≤ (2 + 2 * t) * (N : ℝ) ^ (-(1 : ℝ)) :=
            mul_le_mul hdiv hr2 (by positivity) (by positivity)
        _ = (2 + 2 * t) / (N : ℝ) := by rw [Real.rpow_neg_one, div_eq_mul_inv]
        _ ≤ 3 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have htri := norm_le_norm_sub_add (riemannZeta s) (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s))
  linarith

private lemma riemannZeta_shift_pow4_ge {σ t : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (ht : 4 ≤ t) :
    σ ^ 3 / (160 * Real.log t) ≤
      ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 := by
  have hlogt_ge1 : 1 ≤ Real.log t := by
    have he4 : Real.exp 1 ≤ 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (he4.trans ht)
  have h341 : (1 : ℝ) ≤ ‖riemannZeta (1 + (σ : ℂ))‖ ^ 3 *
      ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 *
      ‖riemannZeta (1 + (σ : ℂ) + 2 * (t : ℂ) * Complex.I)‖ := by
    have hL := DirichletCharacter.norm_LFunction_product_ge_one
      (χ := (1 : DirichletCharacter ℂ 1)) hσ0 t
    have htriv : DirichletCharacter.LFunctionTrivChar 1 = riemannZeta := by
      ext z; rw [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
    rw [htriv, one_pow 2, DirichletCharacter.LFunction_modOne_eq, norm_mul, norm_mul, norm_pow,
      norm_pow] at hL
    have heq1 : (1 : ℂ) + (σ : ℂ) + Complex.I * (t : ℂ) = 1 + (σ : ℂ) + (t : ℂ) * Complex.I := by
      ring
    have heq2 : (1 : ℂ) + (σ : ℂ) + 2 * Complex.I * (t : ℂ) =
        1 + (σ : ℂ) + 2 * (t : ℂ) * Complex.I := by ring
    rwa [heq1, heq2] at hL
  have hbd1 : ‖riemannZeta (1 + (σ : ℂ))‖ ≤ 2 / σ := by
    have h := RiemannZeta.norm_riemannZeta_le_one_add_inv (s := 1 + (σ : ℂ)) (by simp [hσ0])
    have hre : (1 + (σ : ℂ)).re - 1 = σ := by simp
    rw [hre] at h
    have h1σ : 1 ≤ 1 / σ := (one_le_div hσ0).mpr hσ1
    linarith [show 2 / σ = 1 / σ + 1 / σ by ring]
  have hbd2 := norm_riemannZeta_one_add_two_mul_I_le hσ0 hσ1 ht
  have hprod_le : ‖riemannZeta (1 + (σ : ℂ))‖ ^ 3 *
      ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 *
      ‖riemannZeta (1 + (σ : ℂ) + 2 * (t : ℂ) * Complex.I)‖ ≤
      (2 / σ) ^ 3 * ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 *
        (20 * Real.log t) := by gcongr
  have hstep := h341.trans hprod_le
  rw [div_le_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ σ ^ 3)
  have hsimp : σ ^ 3 * ((2 / σ) ^ 3 * ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 *
      (20 * Real.log t)) =
      ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 * (160 * Real.log t) := by
    field_simp [hσ0.ne']; ring
  linarith

private lemma norm_riemannZeta_segment_sub_le {τ₁ τ₂ t : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₁₂ : τ₁ ≤ τ₂)
    (hτ₂ : τ₂ ≤ 1) (ht : 4 ≤ t) :
    ‖riemannZeta (1 + (τ₂ : ℂ) + (t : ℂ) * Complex.I) -
      riemannZeta (1 + (τ₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 100 * (Real.log t) ^ 2 * (τ₂ - τ₁) := by
  let S : Set ℂ := {z : ℂ | 1 ≤ z.re ∧ z.re ≤ 2 ∧ z.im = t}
  have hS_conv : Convex ℝ S := fun x hx y hy a b ha hb hab ↦
    ⟨by simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        nlinarith [hx.1, hy.1],
     by simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        nlinarith [hx.2.1, hy.2.1],
     by simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
        rw [hx.2.2, hy.2.2, ← add_mul, hab, one_mul]⟩
  have hdiff : ∀ z ∈ S, DifferentiableAt ℂ riemannZeta z := fun z hz ↦
    differentiableAt_riemannZeta fun h ↦ by subst h; have := hz.2.2; simp at this; linarith
  have hderiv : ∀ z ∈ S, ‖deriv riemannZeta z‖ ≤ 100 * (Real.log t) ^ 2 := fun z hz ↦ by
    have hz_eq : z = ((1 + (z.re - 1) : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hz.2.2]
    rw [hz_eq]
    exact RiemannZeta.norm_deriv_riemannZeta_le_of_re_ge_one
      (by linarith [hz.1]) (by linarith [hz.2.1]) ht
  have h := hS_conv.norm_image_sub_le_of_norm_deriv_le hdiff hderiv
    (show (1 : ℂ) + (τ₁ : ℂ) + (t : ℂ) * Complex.I ∈ S from
      ⟨by simp; linarith, by simp; linarith, by simp⟩)
    (show (1 : ℂ) + (τ₂ : ℂ) + (t : ℂ) * Complex.I ∈ S from
      ⟨by simp; linarith, by simp; linarith, by simp⟩)
  have hnd : ‖(1 : ℂ) + (τ₂ : ℂ) + (t : ℂ) * Complex.I -
      (1 + (τ₁ : ℂ) + (t : ℂ) * Complex.I)‖ = τ₂ - τ₁ := by
    rw [show (1 : ℂ) + (τ₂ : ℂ) + (t : ℂ) * Complex.I -
        (1 + (τ₁ : ℂ) + (t : ℂ) * Complex.I) = ((τ₂ - τ₁ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hτ₁₂)]
  rwa [hnd] at h

private lemma inv_norm_riemannZeta_one_add_le {τ t : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (ht : 4 ≤ t) :
    ‖riemannZeta (1 + (τ : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ ≤
      (16 * 160 * 100 ^ 4 : ℝ) * (Real.log t) ^ 9 := by
  have hlogt_ge1 : 1 ≤ Real.log t := by
    have he4 : Real.exp 1 ≤ 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (he4.trans ht)
  have hlog_pos : 0 < Real.log t := by linarith
  let K : ℝ := 16 * 160 * 100 ^ 4
  let δ₀ : ℝ := 1 / (K * (Real.log t) ^ 9)
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_le : δ₀ ≤ 1 := (div_le_one (by positivity)).mpr <| by
    have : 1 ≤ (Real.log t) ^ 9 := one_le_pow₀ hlogt_ge1
    have : (1 : ℝ) ≤ K := by dsimp only [K]; norm_num
    nlinarith
  let M : ℝ := 100 * (Real.log t) ^ 2
  have hM_ge1 : 1 ≤ M := by dsimp only [M]; nlinarith
  have hlow_of_le : ∀ {σ : ℝ}, δ₀ ≤ σ → σ ≤ 1 →
      2 * (M * δ₀) ≤ ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
    intro σ hδσ hσ1
    have h4 : (2 * (M * δ₀)) ^ 4 ≤ ‖riemannZeta (1 + (σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 := by
      have hid : (2 * (M * δ₀)) ^ 4 = δ₀ ^ 3 / (160 * Real.log t) := by
        dsimp only [M, δ₀, K]; field_simp [hlog_pos.ne']; ring
      have hmono : δ₀ ^ 3 / (160 * Real.log t) ≤ σ ^ 3 / (160 * Real.log t) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hδ₀_pos.le hδσ 3) (by positivity)
      exact hid.le.trans (hmono.trans (riemannZeta_shift_pow4_ge (hδ₀_pos.trans_le hδσ) hσ1 ht))
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (by norm_num : 4 ≠ 0)).mp h4
  have hlow : δ₀ ≤ ‖riemannZeta (1 + (τ : ℂ) + (t : ℂ) * Complex.I)‖ := by
    rcases le_or_gt δ₀ τ with hge | hlt
    · have h1 := hlow_of_le hge hτ1
      have hδ_le : δ₀ ≤ M * δ₀ := le_mul_of_one_le_left hδ₀_pos.le hM_ge1
      linarith
    · have h1 := hlow_of_le le_rfl hδ₀_le
      have hmvt := norm_riemannZeta_segment_sub_le hτ0 hlt.le hδ₀_le ht
      have htri := norm_sub_norm_le (riemannZeta (1 + (δ₀ : ℂ) + (t : ℂ) * Complex.I))
        (riemannZeta (1 + (τ : ℂ) + (t : ℂ) * Complex.I))
      have hM_diff : M * (δ₀ - τ) ≤ M * δ₀ := by nlinarith
      have hδ_le : δ₀ ≤ M * δ₀ := le_mul_of_one_le_left hδ₀_pos.le hM_ge1
      linarith
  exact (inv_anti₀ hδ₀_pos hlow).trans_eq (by dsimp only [δ₀, K]; field_simp [hlog_pos.ne'])

/-- Unconditional polynomial upper bound for `‖riemannZeta s‖⁻¹` on `1 ≤ Re s` and
`4 ≤ |Im s|`. -/
theorem exists_norm_inv_riemannZeta_le_of_one_le_re :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 ≤ s.re → 4 ≤ |s.im| →
      ‖riemannZeta s‖⁻¹ ≤ C * (1 + |s.im|) ^ (9 : ℝ) := by
  let K : ℝ := 16 * 160 * 100 ^ 4
  refine ⟨max K 4, by positivity, fun s hs_re hs_im ↦ ?_⟩
  have hpow1 : 1 ≤ (1 + |s.im|) ^ (9 : ℝ) :=
    Real.one_le_rpow (by linarith [abs_nonneg s.im]) (by norm_num)
  rcases le_or_gt 2 s.re with hs2 | hs2
  · calc ‖riemannZeta s‖⁻¹ ≤ 4 := RiemannZeta.inv_norm_riemannZeta_le_four_of_two_le_re hs2
      _ ≤ max K 4 := le_max_right K 4
      _ = max K 4 * 1 := (mul_one _).symm
      _ ≤ max K 4 * (1 + |s.im|) ^ (9 : ℝ) := by gcongr
  · let τ : ℝ := s.re - 1
    have hτ0 : 0 ≤ τ := by dsimp only [τ]; linarith
    have hτ1 : τ ≤ 1 := by dsimp only [τ]; linarith
    have hpos_t : ∀ t : ℝ, 4 ≤ t →
        ‖riemannZeta (1 + (τ : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ ≤ K * (1 + t) ^ (9 : ℝ) := by
      intro t ht
      have hinv := inv_norm_riemannZeta_one_add_le hτ0 hτ1 ht
      have hlog : Real.log t ≤ 1 + t := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < t)]
      have hpow : (Real.log t) ^ 9 ≤ (1 + t) ^ (9 : ℝ) := by
        have h9 : (1 + t) ^ (9 : ℝ) = (1 + t) ^ (9 : ℕ) := Real.rpow_natCast _ 9
        rw [h9]
        exact pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog 9
      calc ‖riemannZeta (1 + (τ : ℂ) + (t : ℂ) * Complex.I)‖⁻¹
          ≤ K * (Real.log t) ^ 9 := hinv
        _ ≤ K * (1 + t) ^ (9 : ℝ) := by gcongr
    rcases le_or_gt 0 s.im with him_nn | him_neg
    · have him4 : 4 ≤ s.im := by rwa [abs_of_nonneg him_nn] at hs_im
      have hs_eq : s = 1 + (τ : ℂ) + (s.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [τ]
      have hb := hpos_t s.im him4
      have hnorm_s : ‖riemannZeta s‖ = ‖riemannZeta (1 + (τ : ℂ) + (s.im : ℂ) * Complex.I)‖ := by
        rw [← hs_eq]
      rw [hnorm_s, abs_of_nonneg him_nn]
      exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left K 4) (by positivity))
    · have him4 : 4 ≤ -s.im := by rwa [abs_of_neg him_neg] at hs_im
      have hs_ne1 : s ≠ 1 := fun h ↦ absurd (show (4 : ℝ) ≤ 0 by simpa [h] using hs_im)
        (by norm_num)
      have hconj_eq : starRingEnd ℂ s = 1 + (τ : ℂ) + ((-s.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [τ]
      have hnorm_eq : ‖riemannZeta s‖ =
          ‖riemannZeta (1 + (τ : ℂ) + ((-s.im : ℝ) : ℂ) * Complex.I)‖ := by
        rw [← hconj_eq, ExplicitPrimeAbundancy.riemannZeta_conj hs_ne1, Complex.norm_conj]
      have hb := hpos_t (-s.im) him4
      rw [hnorm_eq, abs_of_neg him_neg]
      exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left K 4) (by positivity))

/-- Unconditional polynomial strip bound for `negZetaRatio` on any vertical strip
`1 ≤ a ≤ Re s ≤ b`. -/
theorem exists_norm_negZetaRatio_le_of_one_le_strip {a b : ℝ} (ha : 1 ≤ a) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖negZetaRatio s‖ ≤ C * (1 + |s.im|) ^ A := by
  obtain ⟨C₁, A₁, hC₁, hA₁, hζ⟩ := exists_norm_riemannZeta_le_on_strip_one_le_im (2 - b) (2 - a)
  obtain ⟨C₂, hC₂, hinv⟩ := exists_norm_inv_riemannZeta_le_of_one_le_re
  have hK : IsCompact (Set.Icc a b ×ℂ Set.Icc (-4 : ℝ) 4) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hcont : ContinuousOn negZetaRatio (Set.Icc a b ×ℂ Set.Icc (-4 : ℝ) 4) :=
    differentiableOn_negZetaRatio_of_one_le_re.continuousOn.mono fun s hs ↦ by
      rw [Complex.mem_reProdIm] at hs; exact ha.trans hs.1.1
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hcont
  set C : ℝ := max (C₁ * C₂) M₀
  set A : ℝ := A₁ + 9
  refine ⟨C, A, lt_of_lt_of_le (mul_pos hC₁ hC₂) (le_max_left _ _), by positivity,
    fun s hsa hsb ↦ ?_⟩
  have hbase : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
  by_cases him : 4 ≤ |s.im|
  · have hs1 : s ≠ 1 := fun h ↦ by simp [h] at him; norm_num at him
    have h2s_im : |(2 - s).im| = |s.im| := by simp
    have h1 := hζ (2 - s) (by simp; linarith) (by simp; linarith) (by rw [h2s_im]; linarith)
    rw [h2s_im] at h1
    have h2 := hinv s (ha.trans hsa) him
    rw [← negZetaRatio_eq hs1, norm_div, div_eq_mul_inv]
    calc ‖riemannZeta (2 - s)‖ * ‖riemannZeta s‖⁻¹
        ≤ (C₁ * (1 + |s.im|) ^ A₁) * (C₂ * (1 + |s.im|) ^ (9 : ℝ)) :=
          mul_le_mul h1 h2 (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
      _ = (C₁ * C₂) * ((1 + |s.im|) ^ A₁ * (1 + |s.im|) ^ (9 : ℝ)) := by ring
      _ = (C₁ * C₂) * (1 + |s.im|) ^ A := by rw [← Real.rpow_add (by positivity)]
      _ ≤ C * (1 + |s.im|) ^ A := by gcongr; exact le_max_left _ _
  · push Not at him
    have hmem : s ∈ Set.Icc a b ×ℂ Set.Icc (-4 : ℝ) 4 := by
      rw [Complex.mem_reProdIm]; exact ⟨⟨hsa, hsb⟩, abs_le.mp him.le⟩
    have hrpow : 1 ≤ (1 + |s.im|) ^ A := Real.one_le_rpow hbase (by positivity)
    calc ‖negZetaRatio s‖ ≤ M₀ := hM₀ s hmem
      _ ≤ C := le_max_right _ _
      _ = C * 1 := (mul_one _).symm
      _ ≤ C * (1 + |s.im|) ^ A := by gcongr

end UnconditionalOneStrip

/-! ### Contour invariance and remainder estimates for `termC3Res` and `termC3` -/

section TermC3ResAndRemainder

private lemma termC3Res_verticalIntegrable {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0)
    {x y c₁ : ℝ} (hx : 0 < x) (hy : 0 < y) (hc₁ : 1 ≤ c₁) :
    Complex.VerticalIntegrable
      (fun s₁ ↦ ((y ^ 2 : ℝ) : ℂ) / riemannZeta 2 *
        (negZetaRatio s₁ * ((x ^ 2 / y : ℝ) : ℂ) ^ s₁ *
          mellinW W (2 - s₁) * mellinW W s₁ ^ 2)) c₁ := by
  obtain ⟨Cnz, Anz, hCnz, _, hnz⟩ := exists_norm_negZetaRatio_le_of_one_le_strip hc₁ (b := c₁)
  obtain ⟨Cm2, _, hm2⟩ := norm_mellinW_line_le hW_diff hW_supp hW_pos (2 - c₁)
  obtain ⟨Cm1, _, hm1⟩ := norm_mellinW_line_le hW_diff hW_supp hW_pos c₁
  let K : ℝ := ‖((y ^ 2 : ℝ) : ℂ) / riemannZeta 2‖ * Cnz * (x ^ 2 / y) ^ c₁ * Cm2 * Cm1
  have hcont : Continuous fun t : ℝ ↦
      ((y ^ 2 : ℝ) : ℂ) / riemannZeta 2 *
        (negZetaRatio ((c₁ : ℂ) + (t : ℂ) * Complex.I) *
          ((x ^ 2 / y : ℝ) : ℂ) ^ ((c₁ : ℂ) + (t : ℂ) * Complex.I) *
          mellinW W (2 - ((c₁ : ℂ) + (t : ℂ) * Complex.I)) *
          mellinW W ((c₁ : ℂ) + (t : ℂ) * Complex.I) ^ 2) := by
    have f1 : Continuous fun t : ℝ ↦ negZetaRatio ((c₁ : ℂ) + (t : ℂ) * Complex.I) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (differentiableAt_negZetaRatio_of_one_le_re (by simp; linarith)).continuousAt.comp
          (by fun_prop)
    have f2 := Continuous.const_cpow (b := ((x ^ 2 / y : ℝ) : ℂ))
      (by fun_prop : Continuous fun t : ℝ ↦ (c₁ : ℂ) + (t : ℂ) * Complex.I)
      (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity)))
    have f3 := continuous_mellinW_of hW_diff hW_supp hW_pos
      (by fun_prop : Continuous fun t : ℝ ↦ 2 - ((c₁ : ℂ) + (t : ℂ) * Complex.I))
    have f4 := (continuous_mellinW_of hW_diff hW_supp hW_pos
      (by fun_prop : Continuous fun t : ℝ ↦ (c₁ : ℂ) + (t : ℂ) * Complex.I)).pow 2
    exact continuous_const.mul (((f1.mul f2).mul f3).mul f4)
  refine ((integrable_one_add_abs_rpow_mul_norm_mellinW hW_diff hW_supp hW_pos c₁
    Anz).const_mul K).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  set s₁ : ℂ := (c₁ : ℂ) + (t : ℂ) * Complex.I
  have h1 : ‖negZetaRatio s₁‖ ≤ Cnz * (1 + |t|) ^ Anz := by
    simpa [s₁] using hnz s₁ (by simp [s₁]) (by simp [s₁])
  have h2 : ‖((x ^ 2 / y : ℝ) : ℂ) ^ s₁‖ = (x ^ 2 / y) ^ c₁ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]; simp [s₁]
  have h3 : ‖mellinW W (2 - s₁)‖ ≤ Cm2 := by
    rw [show 2 - s₁ = ((2 - c₁ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I by
      apply Complex.ext <;> simp [s₁]]
    exact hm2 (-t)
  have h4 : ‖mellinW W s₁‖ ≤ Cm1 := hm1 t
  rw [norm_mul, norm_mul, norm_mul, norm_mul, h2, norm_pow, sq (‖mellinW W s₁‖)]
  calc ‖((y ^ 2 : ℝ) : ℂ) / riemannZeta 2‖ * (‖negZetaRatio s₁‖ * (x ^ 2 / y) ^ c₁ *
        ‖mellinW W (2 - s₁)‖ * (‖mellinW W s₁‖ * ‖mellinW W s₁‖))
      ≤ ‖((y ^ 2 : ℝ) : ℂ) / riemannZeta 2‖ * ((Cnz * (1 + |t|) ^ Anz) *
          (x ^ 2 / y) ^ c₁ * Cm2 * (Cm1 * ‖mellinW W s₁‖)) := by gcongr
    _ = K * ((1 + |t|) ^ Anz * ‖mellinW W s₁‖) := by dsimp only [K]; ring

private lemma termC3Res_shift_aux {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0)
    {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (hab : a ≤ b)
    (hdiff : DifferentiableOn ℂ negZetaRatio (Complex.re ⁻¹' Set.Icc a b))
    (hbd : ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖negZetaRatio s‖ ≤ C * (1 + |s.im|) ^ A) :
    termC3Res W x y b = termC3Res W x y a := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · rfl
  · obtain ⟨C, A, _, _, hneg⟩ := hbd
    obtain ⟨Cm_strip, _, hm_strip⟩ := mellinW_vertical_decay hW_diff hW_supp hW_pos
      (show 2 - b ≤ 2 - a by linarith) 0
    obtain ⟨Cdec, _, hmdec⟩ := exists_decay_sq_of_mellin_poly hW_diff hW_supp hW_pos hab_lt.le A
    let Φ : ℂ → ℂ := fun s₁ ↦
      negZetaRatio s₁ * ((x ^ 2 / y : ℝ) : ℂ) ^ s₁ * mellinW W (2 - s₁) * mellinW W s₁ ^ 2
    have hxy0 : ((x ^ 2 / y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hΦ_diff : DifferentiableOn ℂ Φ (Complex.re ⁻¹' Set.Icc a b) := by
      intro s hs
      have d1 := hdiff s hs
      have d2 : DifferentiableAt ℂ (fun z : ℂ ↦ ((x ^ 2 / y : ℝ) : ℂ) ^ z) s :=
        differentiableAt_id.const_cpow (Or.inl hxy0)
      have d3 : DifferentiableAt ℂ (fun z : ℂ ↦ mellinW W (2 - z)) s :=
        (differentiable_mellinW hW_diff hW_supp hW_pos).differentiableAt.comp s
          ((differentiableAt_const 2).sub differentiableAt_id)
      have d4 : DifferentiableAt ℂ (fun z : ℂ ↦ mellinW W z ^ 2) s :=
        (differentiable_mellinW hW_diff hW_supp hW_pos s).pow 2
      exact (((d1.mul d2.differentiableWithinAt).mul d3.differentiableWithinAt).mul
        d4.differentiableWithinAt)
    obtain ⟨M₁, _, hM₁_bd⟩ := mellinW_vertical_decay hW_diff hW_supp hW_pos hab_lt.le 0
    let B : ℝ := C * max ((x ^ 2 / y) ^ a) ((x ^ 2 / y) ^ b) * Cm_strip * M₁ * Cdec + 1
    have hdec : ∃ B₀ T₀ : ℝ, 0 < B₀ ∧ ∀ σ t : ℝ, σ ∈ Set.Icc a b → T₀ ≤ |t| →
        ‖Φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B₀ / (1 + t ^ 2) := by
      refine ⟨B, 0, by positivity, fun σ t hσ _ ↦ ?_⟩
      set s₁ : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
      have hb1 : ‖negZetaRatio s₁‖ ≤ C * (1 + |t|) ^ A := by
        simpa [s₁] using hneg s₁ (by simp [s₁, hσ.1]) (by simp [s₁, hσ.2])
      have hb2 : ‖((x ^ 2 / y : ℝ) : ℂ) ^ s₁‖ ≤ max ((x ^ 2 / y) ^ a) ((x ^ 2 / y) ^ b) :=
        norm_cpow_ofReal_le_max (by positivity) hσ
      have hb3 : ‖mellinW W (2 - s₁)‖ ≤ Cm_strip := by
        have h2 : 2 - s₁ = ((2 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [s₁]
        simpa [h2] using hm_strip (2 - σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ (-t)
      have hb4 : ‖mellinW W s₁‖ ≤ M₁ := by simpa using hM₁_bd σ hσ t
      have hb5 := hmdec σ hσ t
      dsimp only [Φ]
      rw [norm_mul, norm_mul, norm_mul, norm_pow, sq (‖mellinW W s₁‖)]
      calc ‖negZetaRatio s₁‖ * ‖((x ^ 2 / y : ℝ) : ℂ) ^ s₁‖ * ‖mellinW W (2 - s₁)‖ *
            (‖mellinW W s₁‖ * ‖mellinW W s₁‖)
          ≤ (C * (1 + |t|) ^ A) * max ((x ^ 2 / y) ^ a) ((x ^ 2 / y) ^ b) * Cm_strip *
              (M₁ * ‖mellinW W s₁‖) := by gcongr
        _ = C * max ((x ^ 2 / y) ^ a) ((x ^ 2 / y) ^ b) * Cm_strip * M₁ *
              ((1 + |t|) ^ A * ‖mellinW W s₁‖) := by ring
        _ ≤ C * max ((x ^ 2 / y) ^ a) ((x ^ 2 / y) ^ b) * Cm_strip * M₁ * (Cdec / (1 + t ^ 2)) := by
              gcongr
        _ ≤ B / (1 + t ^ 2) := by
              rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by dsimp only [B]; linarith)
                (by positivity)
    rw [termC3Res_def, termC3Res_def, (verticalIntegral_shift_no_pole hab_lt hΦ_diff hdec).2.2]

/-- Unconditional contour-abscissa invariance for `termC3Res` on `1 ≤ a ≤ b`. -/
theorem termC3Res_shift_of_one_le {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0)
    {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 1 ≤ a) (hab : a ≤ b) :
    termC3Res W x y b = termC3Res W x y a :=
  termC3Res_shift_aux hW_diff hW_supp hW_pos hx hy hab
    (differentiableOn_negZetaRatio_of_one_le_re.mono fun _ hs ↦ ha.trans hs.1)
    (exists_norm_negZetaRatio_le_of_one_le_strip ha)

/-- Conditional contour-abscissa invariance for `termC3Res` on `1 / 2 < a ≤ b` assuming
`RiemannHypothesis`. -/
theorem termC3Res_shift_of_rh (hRH : RiemannHypothesis) {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0)
    {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 1 / 2 < a) (hab : a ≤ b) :
    termC3Res W x y b = termC3Res W x y a :=
  termC3Res_shift_aux hW_diff hW_supp hW_pos hx hy hab
    ((differentiableOn_negZetaRatio_of_rh hRH).mono fun _ hs ↦ lt_of_lt_of_le ha hs.1)
    (exists_norm_negZetaRatio_le_of_rh_strip hRH ha)

/-- At `y = x²`, `termC3Res W x (x²) c₁` factors as `x⁴ / ζ(2)` times a constant vertical
integral independent of `x`. -/
theorem termC3Res_x_sq_eq (W : ℝ → ℝ) {x : ℝ} (hx : 0 < x) (c₁ : ℝ) :
    termC3Res W x (x ^ 2) c₁ =
      ((x ^ 4 : ℝ) : ℂ) / riemannZeta 2 *
        verticalIntegral
          (fun s₁ ↦ negZetaRatio s₁ * mellinW W (2 - s₁) * mellinW W s₁ ^ 2) c₁ := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
  rw [termC3Res_def, div_self hx2, Complex.ofReal_one, show (x ^ 2) ^ 2 = x ^ 4 by ring]
  congr 1
  refine verticalIntegral_congr fun t ↦ ?_
  rw [Complex.one_cpow, mul_one]

private lemma termC3_pole_residue_eq {W : ℝ → ℝ} {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {s₁ : ℂ} (hs₁_ne : s₁ ≠ 1) :
    riemannZeta (2 - s₁) * invRiemannZetaAnalytic 2 * (riemannZeta s₁)⁻¹ *
        (y : ℂ) ^ (2 - s₁) * mellinW W (2 - s₁) * (x : ℂ) ^ (s₁ + s₁) *
        mellinW W s₁ * mellinW W s₁ =
      ((y ^ 2 : ℝ) : ℂ) / riemannZeta 2 *
        (negZetaRatio s₁ * ((x ^ 2 / y : ℝ) : ℂ) ^ s₁ * mellinW W (2 - s₁) * mellinW W s₁ ^ 2) := by
  rw [invRiemannZetaAnalytic_eq_inv (by norm_num : (2 : ℂ) ≠ 1)]
  calc riemannZeta (2 - s₁) * (riemannZeta 2)⁻¹ * (riemannZeta s₁)⁻¹ *
        (y : ℂ) ^ (2 - s₁) * mellinW W (2 - s₁) * (x : ℂ) ^ (s₁ + s₁) *
        mellinW W s₁ * mellinW W s₁
      = (riemannZeta (2 - s₁) / riemannZeta s₁) * (riemannZeta 2)⁻¹ *
          ((y : ℂ) ^ (2 - s₁) * (x : ℂ) ^ (s₁ + s₁)) * mellinW W (2 - s₁) * mellinW W s₁ ^ 2 := by
        rw [div_eq_mul_inv, sq]; ring
    _ = ((y ^ 2 : ℝ) : ℂ) / riemannZeta 2 *
          (negZetaRatio s₁ * ((x ^ 2 / y : ℝ) : ℂ) ^ s₁ *
            mellinW W (2 - s₁) * mellinW W s₁ ^ 2) := by
        rw [negZetaRatio_eq hs₁_ne, ← y_sq_mul_x_sq_div_y_cpow hx hy s₁, div_eq_mul_inv]; ring

private noncomputable def termC3Kernel (W : ℝ → ℝ) (x y : ℝ) (s₁ s₂ : ℂ) : ℂ :=
  riemannZeta (2 - s₁) * riemannZeta (1 - s₁ + s₂) /
      (riemannZeta (2 + s₂ - s₁) * riemannZeta s₁) *
    (y : ℂ) ^ (2 - s₁) * mellinW W (2 - s₁) * (x : ℂ) ^ (s₁ + s₂) *
    mellinW W s₁ * mellinW W s₂

private lemma termC3Kernel_cont_and_bound {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0)
    {c₁ c₂' : ℝ} (hc₁ : 1 < c₁) (hc₂'_lo : c₁ - 1 < c₂') (hc₂'_hi : c₂' < c₁) :
    (∀ {x y : ℝ}, 0 < x → 0 < y → Continuous fun p : ℝ × ℝ ↦
      termC3Kernel W x y ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I)
        ((c₂' : ℂ) + (p.2 : ℂ) * Complex.I)) ∧
    ∃ K A₁ A₂ : ℝ, 0 < K ∧ ∀ x y : ℝ, 0 < x → 0 < y → ∀ t₁ t₂ : ℝ,
      ‖termC3Kernel W x y ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I)
          ((c₂' : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
        (K * y ^ (2 - c₁) * x ^ (c₁ + c₂')) *
          ((1 + |t₁|) ^ A₁ * ‖mellinW W ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖) *
          ((1 + |t₂|) ^ A₂ * ‖mellinW W ((c₂' : ℂ) + (t₂ : ℂ) * Complex.I)‖) := by
  constructor
  · intro x y hx hy
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have f1 : Continuous fun p : ℝ × ℝ ↦ riemannZeta (2 - ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I)) :=
      continuous_iff_continuousAt.mpr fun p ↦
        (differentiableAt_riemannZeta fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith).continuousAt.comp (by fun_prop)
    have f2 : Continuous fun p : ℝ × ℝ ↦
        riemannZeta (1 - ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) +
          ((c₂' : ℂ) + (p.2 : ℂ) * Complex.I)) :=
      continuous_iff_continuousAt.mpr fun p ↦
        (differentiableAt_riemannZeta fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith).continuousAt.comp (by fun_prop)
    have f3 : Continuous fun p : ℝ × ℝ ↦
        (riemannZeta (2 + ((c₂' : ℂ) + (p.2 : ℂ) * Complex.I) -
          ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I)))⁻¹ :=
      (continuous_iff_continuousAt.mpr fun p ↦
        (differentiableAt_riemannZeta fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith).continuousAt.comp
          (by fun_prop)).inv₀ fun _ ↦ riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
    have f4 : Continuous fun p : ℝ × ℝ ↦ (riemannZeta ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I))⁻¹ :=
      (continuous_iff_continuousAt.mpr fun p ↦
        (differentiableAt_riemannZeta fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith).continuousAt.comp
          (by fun_prop)).inv₀ fun _ ↦ riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
    have fy := Continuous.const_cpow (b := (y : ℂ))
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ 2 - ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I))
      (Or.inl hy0)
    have fx := Continuous.const_cpow (b := (x : ℂ))
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) + ((c₂' : ℂ) + (p.2 : ℂ) * Complex.I))
      (Or.inl hx0)
    simp only [termC3Kernel, div_eq_mul_inv, mul_inv]
    exact ((((((((f1.mul f2).mul (f3.mul f4)).mul fy).mul
      (continuous_mellinW_of hW_diff hW_supp hW_pos (by fun_prop))).mul fx).mul
      (continuous_mellinW_of hW_diff hW_supp hW_pos (by fun_prop))).mul
      (continuous_mellinW_of hW_diff hW_supp hW_pos (by fun_prop))))
  · obtain ⟨Cz1, Az1, hCz1, _, hζ1⟩ := exists_norm_riemannZeta_le_on_strip_ne_one
      (a := 2 - c₁) (b := 2 - c₁) (fun h ↦ by linarith [h.2])
    obtain ⟨Cz2, Az2, hCz2, hAz2, hζ2⟩ := exists_norm_riemannZeta_le_on_strip_ne_one
      (a := 1 - c₁ + c₂') (b := 1 - c₁ + c₂') (fun h ↦ by linarith [h.2])
    obtain ⟨Cinv1, _, hζinv1⟩ := exists_inv_norm_riemannZeta_le_of_one_lt
      (c := 2 + c₂' - c₁) (by linarith)
    obtain ⟨Cinv2, _, hζinv2⟩ := exists_inv_norm_riemannZeta_le_of_one_lt hc₁
    obtain ⟨Cm, _, hm2⟩ := norm_mellinW_line_le hW_diff hW_supp hW_pos (2 - c₁)
    refine ⟨Cz1 * Cz2 * Cinv1 * Cinv2 * Cm, Az1 + Az2, Az2, by positivity, fun x y hx hy t₁ t₂ ↦ ?_⟩
    set s₁ : ℂ := (c₁ : ℂ) + (t₁ : ℂ) * Complex.I; set s₂ : ℂ := (c₂' : ℂ) + (t₂ : ℂ) * Complex.I
    have hb1 : ‖riemannZeta (2 - s₁)‖ ≤ Cz1 * (1 + |t₁|) ^ Az1 := by
      simpa [s₁] using hζ1 (2 - s₁) (by simp [s₁]) (by simp [s₁])
    have hb2 : ‖riemannZeta (1 - s₁ + s₂)‖ ≤ Cz2 * (1 + |t₁|) ^ Az2 * (1 + |t₂|) ^ Az2 := by
      have h := hζ2 (1 - s₁ + s₂) (by simp [s₁, s₂]) (by simp [s₁, s₂])
      rw [show |(1 - s₁ + s₂).im| = |t₂ - t₁| by simp [s₁, s₂]; ring_nf, abs_sub_comm] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_sub_le hAz2 t₁ t₂)
        hCz2.le).trans_eq (by ring))
    have hb3 : ‖(riemannZeta (2 + s₂ - s₁))⁻¹‖ ≤ Cinv1 := by
      simpa [norm_inv] using hζinv1 (2 + s₂ - s₁) (by simp [s₁, s₂])
    have hb4 : ‖(riemannZeta s₁)⁻¹‖ ≤ Cinv2 := by
      simpa [norm_inv] using hζinv2 s₁ (by simp [s₁])
    have hbm : ‖mellinW W (2 - s₁)‖ ≤ Cm := by
      rw [show 2 - s₁ = ((2 - c₁ : ℝ) : ℂ) + ((-t₁ : ℝ) : ℂ) * Complex.I by
        apply Complex.ext <;> simp [s₁]]
      exact hm2 (-t₁)
    have hy_eq : ‖(y : ℂ) ^ (2 - s₁)‖ = y ^ (2 - c₁) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp [s₁]
    have hx_eq : ‖(x : ℂ) ^ (s₁ + s₂)‖ = x ^ (c₁ + c₂') := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp [s₁, s₂]
    have p1 := rpow_add2 (by positivity : 0 < 1 + |t₁|) Az1 Az2
    simp only [termC3Kernel, norm_mul, div_eq_mul_inv, mul_inv, hy_eq, hx_eq]
    calc ‖riemannZeta (2 - s₁)‖ * ‖riemannZeta (1 - s₁ + s₂)‖ *
          (‖(riemannZeta (2 + s₂ - s₁))⁻¹‖ * ‖(riemannZeta s₁)⁻¹‖) *
          y ^ (2 - c₁) * ‖mellinW W (2 - s₁)‖ * x ^ (c₁ + c₂') * ‖mellinW W s₁‖ * ‖mellinW W s₂‖
        ≤ (Cz1 * (1 + |t₁|) ^ Az1) * (Cz2 * (1 + |t₁|) ^ Az2 * (1 + |t₂|) ^ Az2) *
            (Cinv1 * Cinv2) * y ^ (2 - c₁) * Cm * x ^ (c₁ + c₂') *
            ‖mellinW W s₁‖ * ‖mellinW W s₂‖ := by gcongr
      _ = (Cz1 * Cz2 * Cinv1 * Cinv2 * Cm * y ^ (2 - c₁) * x ^ (c₁ + c₂')) *
            ((1 + |t₁|) ^ (Az1 + Az2) * ‖mellinW W s₁‖) *
            ((1 + |t₂|) ^ Az2 * ‖mellinW W s₂‖) := by rw [← p1]; ring

/-- Unconditional residue extraction from `termC3` at the simple pole `s₂ = s₁`: for `0 < x, y`,
`1 < c₁`, and `c₁ - 1 < c₂' < c₁ < c₂`, `termC3 W x y c₁ c₂` splits as `termC3Res W x y c₁` plus
the shifted double integral over `(c₁, c₂')`. -/
theorem termC3_eq_termC3Res_add_rem {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0)
    {x y c₁ c₂ c₂' : ℝ} (hx : 0 < x) (hy : 0 < y) (hc₁ : 1 < c₁)
    (hc₂'_lo : c₁ - 1 < c₂') (hc₂'_hi : c₂' < c₁) (hc₁₂ : c₁ < c₂) :
    termC3 W x y c₁ c₂ =
      termC3Res W x y c₁ +
        doubleVerticalIntegral
          (fun s₁ s₂ ↦
            riemannZeta (2 - s₁) * riemannZeta (1 - s₁ + s₂) /
                (riemannZeta (2 + s₂ - s₁) * riemannZeta s₁) *
              (y : ℂ) ^ (2 - s₁) * mellinW W (2 - s₁) * (x : ℂ) ^ (s₁ + s₂) *
              mellinW W s₁ * mellinW W s₂)
          c₁ c₂' := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hshift_s₁ : ∀ s₁ : ℂ, s₁.re = c₁ →
      verticalIntegral (fun s₂ ↦ termC3Kernel W x y s₁ s₂) c₂ =
        ((y ^ 2 : ℝ) : ℂ) / riemannZeta 2 *
            (negZetaRatio s₁ * ((x ^ 2 / y : ℝ) : ℂ) ^ s₁ *
              mellinW W (2 - s₁) * mellinW W s₁ ^ 2) +
          verticalIntegral (fun s₂ ↦ termC3Kernel W x y s₁ s₂) c₂' := by
    intro s₁ hs₁
    let h : ℂ → ℂ := fun s₂ ↦
      (riemannZeta (2 - s₁) / riemannZeta s₁) * (riemannZeta (2 + s₂ - s₁))⁻¹ *
        (y : ℂ) ^ (2 - s₁) * mellinW W (2 - s₁) * (x : ℂ) ^ (s₁ + s₂) *
        mellinW W s₁ * mellinW W s₂
    have hh_diff : DifferentiableOn ℂ h {s₂ : ℂ | c₁ - 1 < s₂.re} := by
      intro s₂ hs₂
      have hre : 1 < (2 + s₂ - s₁).re := by simp [hs₁]; linarith [show c₁ - 1 < s₂.re from hs₂]
      have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ (riemannZeta (2 + z - s₁))⁻¹) s₂ := by
        have hne1 : 2 + s₂ - s₁ ≠ 1 := fun h1 ↦ by
          have := congrArg Complex.re h1
          simp only [add_re, re_ofNat, sub_re, one_re, hs₁] at this
          linarith [show c₁ - 1 < s₂.re from hs₂]
        exact ((differentiableAt_riemannZeta hne1).comp s₂
          ((differentiableAt_const 2).add differentiableAt_id |>.sub_const s₁)).inv
          (riemannZeta_ne_zero_of_one_lt_re hre)
      have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ (s₁ + z)) s₂ :=
        (differentiableAt_id.const_add s₁).const_cpow (Or.inl hx0)
      have hd3 := differentiable_mellinW hW_diff hW_supp hW_pos s₂
      exact (((((differentiableAt_const _).mul hd1).mul (differentiableAt_const _)).mul
        (differentiableAt_const _)).mul hd2 |>.mul (differentiableAt_const _)).mul
        hd3 |>.differentiableWithinAt
    obtain ⟨Cnum, Anum, hCnum, hAnum, hζnum⟩ :=
      exists_norm_riemannZeta_le_on_strip_one_le_im (c₂' + 1 - c₁) (c₂ + 1 - c₁)
    obtain ⟨Cden, _, hζden⟩ := exists_inv_norm_riemannZeta_le_of_one_lt
      (c := 2 + c₂' - c₁) (by linarith)
    obtain ⟨Cm, _, hm⟩ := exists_decay_sq_of_mellin_poly hW_diff hW_supp hW_pos
      (hc₂'_hi.trans hc₁₂).le Anum
    have hdec : ∃ B T₀ : ℝ, 0 < B ∧ |(-(1 - s₁)).im| + 1 ≤ T₀ ∧
        ∀ σ t : ℝ, σ ∈ Set.Icc c₂' c₂ → T₀ ≤ |t| →
          ‖riemannZeta (((σ : ℂ) + (t : ℂ) * Complex.I) + (1 - s₁)) *
            h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B / (1 + t ^ 2) := by
      let C₁_const : ℝ := ‖riemannZeta (2 - s₁) / riemannZeta s₁‖ * Cden * y ^ (2 - c₁) *
        ‖mellinW W (2 - s₁)‖ * max (x ^ (c₁ + c₂')) (x ^ (c₁ + c₂)) * ‖mellinW W s₁‖
      let B : ℝ := (Cnum * (1 + |s₁.im|) ^ Anum) * C₁_const * Cm + 1
      refine ⟨B, |(-(1 - s₁)).im| + 1, by positivity, le_rfl, fun σ t hσ ht ↦ ?_⟩
      set s₂ : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
      have him1 : 1 ≤ |(s₂ + (1 - s₁)).im| := by
        have htri := abs_sub_abs_le_abs_sub t s₁.im
        rw [show (s₂ + (1 - s₁)).im = t - s₁.im by simp [s₂]; ring]
        have ht' : |s₁.im| + 1 ≤ |t| := by simpa using ht
        linarith
      have hn1 : ‖riemannZeta (s₂ + (1 - s₁))‖ ≤
          Cnum * (1 + |s₁.im|) ^ Anum * (1 + |t|) ^ Anum := by
        have hbd := hζnum (s₂ + (1 - s₁)) (by simp [s₂, hs₁]; linarith [hσ.1])
          (by simp [s₂, hs₁]; linarith [hσ.2]) him1
        rw [show (s₂ + (1 - s₁)).im = t - s₁.im by simp [s₂]; ring] at hbd
        exact hbd.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_sub_le hAnum t s₁.im)
          hCnum.le).trans_eq (by ring))
      have hn2 : ‖(riemannZeta (2 + s₂ - s₁))⁻¹‖ ≤ Cden := by
        simpa [norm_inv] using hζden (2 + s₂ - s₁) (by simp [s₂, hs₁]; linarith [hσ.1])
      have hy_eq : ‖(y : ℂ) ^ (2 - s₁)‖ = y ^ (2 - c₁) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp [hs₁]
      have hmx : ‖(x : ℂ) ^ (s₁ + s₂)‖ ≤ max (x ^ (c₁ + c₂')) (x ^ (c₁ + c₂)) := by
        have heq : s₁ + s₂ = ((c₁ + σ : ℝ) : ℂ) + ((s₁.im + t : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [s₂, hs₁]
        rw [heq]
        exact norm_cpow_ofReal_le_max hx ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      have hmbd := hm σ hσ t
      simp only [h, norm_mul, hy_eq]
      calc ‖riemannZeta (s₂ + (1 - s₁))‖ * (‖riemannZeta (2 - s₁) / riemannZeta s₁‖ *
            ‖(riemannZeta (2 + s₂ - s₁))⁻¹‖ * y ^ (2 - c₁) * ‖mellinW W (2 - s₁)‖ *
            ‖(x : ℂ) ^ (s₁ + s₂)‖ * ‖mellinW W s₁‖ * ‖mellinW W s₂‖)
          ≤ (Cnum * (1 + |s₁.im|) ^ Anum * (1 + |t|) ^ Anum) *
              (‖riemannZeta (2 - s₁) / riemannZeta s₁‖ * Cden * y ^ (2 - c₁) *
                ‖mellinW W (2 - s₁)‖ * max (x ^ (c₁ + c₂')) (x ^ (c₁ + c₂)) *
                ‖mellinW W s₁‖ * ‖mellinW W s₂‖) := by gcongr
        _ = (Cnum * (1 + |s₁.im|) ^ Anum) * C₁_const * ((1 + |t|) ^ Anum * ‖mellinW W s₂‖) := by
              dsimp only [C₁_const]; ring
        _ ≤ (Cnum * (1 + |s₁.im|) ^ Anum) * C₁_const * (Cm / (1 + t ^ 2)) := by gcongr
        _ ≤ B / (1 + t ^ 2) := by
              rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by dsimp only [B]; linarith)
                (by positivity)
    have hsh := (verticalIntegral_shift_zeta_pole (δ := 1 - s₁) (h := h)
      (haα := hc₂'_lo) (hab := hc₂'_hi.trans hc₁₂) (ha2 := by linarith)
      (hs₀_lo := by rw [sub_sub_cancel, hs₁]; exact hc₂'_hi)
      (hs₀_hi := by rw [sub_sub_cancel, hs₁]; exact hc₁₂)
      hh_diff hdec).2.2
    have hcongr1 : ∀ c : ℝ,
        verticalIntegral (fun s₂ ↦ termC3Kernel W x y s₁ s₂) c =
          verticalIntegral (fun s₂ ↦ riemannZeta (s₂ + (1 - s₁)) * h s₂) c := fun c ↦
      verticalIntegral_congr fun t ↦ by
        simp only [termC3Kernel, h, div_eq_mul_inv, mul_inv,
          show ((c : ℂ) + (t : ℂ) * Complex.I) + (1 - s₁) =
            1 - s₁ + ((c : ℂ) + (t : ℂ) * Complex.I) by ring]
        ring
    rw [hcongr1 c₂, hcongr1 c₂', hsh]
    have hs1_ne : s₁ ≠ 1 := fun h1 ↦ by have := congrArg Complex.re h1; simp [hs₁] at this; linarith
    have hres : h (1 - (1 - s₁)) =
        ((y ^ 2 : ℝ) : ℂ) / riemannZeta 2 *
          (negZetaRatio s₁ * ((x ^ 2 / y : ℝ) : ℂ) ^ s₁ *
            mellinW W (2 - s₁) * mellinW W s₁ ^ 2) := by
      have hmain := termC3_pole_residue_eq (W := W) hx hy hs1_ne
      rw [invRiemannZetaAnalytic_eq_inv (by norm_num : (2 : ℂ) ≠ 1)] at hmain
      dsimp only [h]
      rw [show 1 - (1 - s₁) = s₁ by ring, show 2 + s₁ - s₁ = 2 by ring, div_eq_mul_inv, ← hmain]
      ring
    rw [hres]
  have hint1 := termC3Res_verticalIntegrable hW_diff hW_supp hW_pos hx hy hc₁.le
  obtain ⟨hK_cont, K, A₁, A₂, hK_pos, hK_bd⟩ :=
    termC3Kernel_cont_and_bound hW_diff hW_supp hW_pos hc₁ hc₂'_lo hc₂'_hi
  have hint2 := verticalIntegrable_outer_of_continuous_of_mellin_bound hW_diff hW_supp hW_pos
    (hK_cont hx hy) ⟨K * y ^ (2 - c₁) * x ^ (c₁ + c₂'), A₁, A₂, by positivity, hK_bd x y hx hy⟩
  have hL : termC3 W x y c₁ c₂ = doubleVerticalIntegral (termC3Kernel W x y) c₁ c₂ := rfl
  have hR : doubleVerticalIntegral (fun s₁ s₂ ↦
        riemannZeta (2 - s₁) * riemannZeta (1 - s₁ + s₂) /
            (riemannZeta (2 + s₂ - s₁) * riemannZeta s₁) *
          (y : ℂ) ^ (2 - s₁) * mellinW W (2 - s₁) * (x : ℂ) ^ (s₁ + s₂) *
          mellinW W s₁ * mellinW W s₂) c₁ c₂' =
      doubleVerticalIntegral (termC3Kernel W x y) c₁ c₂' := rfl
  rw [hL, hR, doubleVerticalIntegral_def, verticalIntegral_congr_of_re hshift_s₁,
    verticalIntegral_add hint1 hint2, verticalIntegral_const_mul, ← termC3Res_def,
    ← doubleVerticalIntegral_def]

/-- Unconditional remainder estimate for `termC3 - termC3Res`: for any `1 < c₁ < c₂`,
`‖termC3 W x y c₁ c₂ - termC3Res W x y c₁‖ ≤ C * y ^ (2 - c₁) * x ^ (2 * c₁ - 1 / 2)`
for all `x, y > 0` (at `y = x²`, this is `O(x^{7/2})`). -/
theorem termC3_rem_estimate_no_rh {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0)
    {c₁ c₂ : ℝ} (hc₁ : 1 < c₁) (hc₁₂ : c₁ < c₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      ‖termC3 W x y c₁ c₂ - termC3Res W x y c₁‖ ≤ C * y ^ (2 - c₁) * x ^ (2 * c₁ - 1 / 2) := by
  let c₂' : ℝ := c₁ - 1 / 2
  obtain ⟨_, K, A₁, A₂, _, hbd⟩ := termC3Kernel_cont_and_bound hW_diff hW_supp hW_pos
    hc₁ (by dsimp only [c₂']; linarith : c₁ - 1 < c₂') (by dsimp only [c₂']; linarith : c₂' < c₁)
  let I₁ := ∫ t₁ : ℝ, (1 + |t₁|) ^ A₁ * ‖mellinW W ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖
  let I₂ := ∫ t₂ : ℝ, (1 + |t₂|) ^ A₂ * ‖mellinW W ((c₂' : ℂ) + (t₂ : ℂ) * Complex.I)‖
  let C : ℝ := (2 * Real.pi)⁻¹ ^ 2 * K * I₁ * I₂ + 1
  have _hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ by positivity
  have _hI₂_nn : 0 ≤ I₂ := integral_nonneg fun _ ↦ by positivity
  refine ⟨C, by positivity, fun x y hx hy ↦ ?_⟩
  rw [termC3_eq_termC3Res_add_rem hW_diff hW_supp hW_pos hx hy hc₁
      (c₂' := c₂') (by dsimp only [c₂']; linarith) (by dsimp only [c₂']; linarith) hc₁₂,
    add_sub_cancel_left]
  have hbd' : ∀ t₁ t₂ : ℝ,
      ‖termC3Kernel W x y ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I)
          ((c₂' : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
        (K * y ^ (2 - c₁) * x ^ (2 * c₁ - 1 / 2)) *
          ((1 + |t₁|) ^ A₁ * ‖mellinW W ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖) *
          ((1 + |t₂|) ^ A₂ * ‖mellinW W ((c₂' : ℂ) + (t₂ : ℂ) * Complex.I)‖) := by
    intro t₁ t₂
    simpa only [show c₁ + c₂' = 2 * c₁ - 1 / 2 by dsimp only [c₂']; ring] using hbd x y hx hy t₁ t₂
  have hnb := norm_doubleVerticalIntegral_le_of_mellin_bound hW_diff hW_supp hW_pos
    (G := termC3Kernel W x y) (c₁ := c₁) (c₂ := c₂') hbd'
  refine hnb.trans ?_
  have hyx_nn : 0 ≤ y ^ (2 - c₁) * x ^ (2 * c₁ - 1 / 2) :=
    mul_nonneg (Real.rpow_nonneg hy.le _) (Real.rpow_nonneg hx.le _)
  calc (2 * Real.pi)⁻¹ ^ 2 * (K * y ^ (2 - c₁) * x ^ (2 * c₁ - 1 / 2)) * I₁ * I₂
      = ((2 * Real.pi)⁻¹ ^ 2 * K * I₁ * I₂) * (y ^ (2 - c₁) * x ^ (2 * c₁ - 1 / 2)) := by
          dsimp only [I₁, I₂]; ring
    _ ≤ C * (y ^ (2 - c₁) * x ^ (2 * c₁ - 1 / 2)) :=
          mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hyx_nn
    _ = C * y ^ (2 - c₁) * x ^ (2 * c₁ - 1 / 2) := by ring

/-- Conditional remainder estimate for `termC3 - termC3Res` under `RiemannHypothesis`: for
`0 < ε₀`, `1 < c₁ < 3 / 2 - ε₀ / 2`, and `c₁ < c₂`, shifting `s₂` to `ε₀` and `s₁` to
`3 / 2 - ε₀ / 2` yields `O(y^{1/2 + ε₀/2} x^{3/2 + ε₀/2})`. -/
theorem termC3_sub_termC3Res_estimate_of_rh (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε₀ c₁ c₂ : ℝ} (hε₀ : 0 < ε₀)
    (hc₁ : 1 < c₁) (hc₁_hi : c₁ < 3 / 2 - ε₀ / 2) (hc₁₂ : c₁ < c₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      ‖termC3 W x y c₁ c₂ - termC3Res W x y c₁‖ ≤
        C * y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2) := by
  let c₁' : ℝ := 3 / 2 - ε₀ / 2
  let c₂' : ℝ := ε₀
  have hc₂'_lt_c₁ : c₂' < c₁ := by dsimp only [c₂']; linarith
  have hc₁_lt_c₁' : c₁ < c₁' := hc₁_hi
  obtain ⟨Cz1, Az1, hCz1, _, hζ1⟩ := exists_norm_riemannZeta_le_on_strip_ne_one
    (a := 2 - c₁') (b := 2 - c₁) (fun h ↦ by linarith [h.2])
  obtain ⟨Cz2, Az2, hCz2, hAz2, hζ2⟩ := exists_norm_riemannZeta_le_on_strip_ne_one
    (a := 1 - c₁' + c₂') (b := 1 - c₁ + c₂') (fun h ↦ by linarith [h.2, hc₂'_lt_c₁])
  obtain ⟨Cinv1, Ainv1, hCinv1, hAinv1, hζinv1⟩ :=
    exists_norm_invRiemannZetaAnalytic_le_of_rh_ge hRH (σ₀ := 2 + c₂' - c₁')
      (by dsimp only [c₁', c₂']; linarith)
  obtain ⟨Cinv2, _, hζinv2⟩ := exists_inv_norm_riemannZeta_le_of_one_lt hc₁
  obtain ⟨Cm, _, hm2⟩ := norm_mellinW_line_le hW_diff hW_supp hW_pos (2 - c₁')
  let A₁ : ℝ := Az1 + Az2 + Ainv1
  let A₂ : ℝ := Az2 + Ainv1
  let I₁ := ∫ t₁ : ℝ, (1 + |t₁|) ^ A₁ * ‖mellinW W ((c₁' : ℂ) + (t₁ : ℂ) * Complex.I)‖
  let I₂ := ∫ t₂ : ℝ, (1 + |t₂|) ^ A₂ * ‖mellinW W ((c₂' : ℂ) + (t₂ : ℂ) * Complex.I)‖
  let C : ℝ := (2 * Real.pi)⁻¹ ^ 2 * (Cz1 * Cz2 * Cinv1 * Cinv2 * Cm) * I₂ * I₁ + 1
  have _hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ by positivity
  have _hI₂_nn : 0 ≤ I₂ := integral_nonneg fun _ ↦ by positivity
  refine ⟨C, by positivity, fun x y hx hy ↦ ?_⟩
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  let G : ℂ → ℂ → ℂ := fun s₁ s₂ ↦
    riemannZeta (2 - s₁) * riemannZeta (1 - s₁ + s₂) * invRiemannZetaAnalytic (2 + s₂ - s₁) *
      (riemannZeta s₁)⁻¹ * (y : ℂ) ^ (2 - s₁) * mellinW W (2 - s₁) * (x : ℂ) ^ (s₁ + s₂) *
      mellinW W s₁ * mellinW W s₂
  have hcongr : termC3 W x y c₁ c₂ = doubleVerticalIntegral G c₁ c₂ := by
    rw [termC3_def]
    refine doubleVerticalIntegral_congr_of_re fun s₁ s₂ hs₁ hs₂ ↦ ?_
    have hne : 2 + s₂ - s₁ ≠ 1 := fun h1 ↦ by
      have := congrArg Complex.re h1; simp [hs₁, hs₂] at this; linarith
    simp only [G, div_eq_mul_inv, mul_inv, invRiemannZetaAnalytic_eq_inv hne]; ring
  obtain ⟨Cnum_s₂, Anum_s₂, hCnum_s₂, hAnum_s₂, hζnum_s₂⟩ :=
    exists_norm_riemannZeta_le_on_strip_one_le_im (1 - c₁ + c₂') (1 - c₁ + c₂)
  have hshift_s2 : ∀ s₁ : ℂ, s₁.re = c₁ →
      verticalIntegral (fun s₂ ↦ G s₁ s₂) c₂ =
        ((y ^ 2 : ℝ) : ℂ) / riemannZeta 2 *
            (negZetaRatio s₁ * ((x ^ 2 / y : ℝ) : ℂ) ^ s₁ *
              mellinW W (2 - s₁) * mellinW W s₁ ^ 2) +
          verticalIntegral (fun s₂ ↦ G s₁ s₂) c₂' := by
    intro s₁ hs₁
    let h : ℂ → ℂ := fun s₂ ↦
      riemannZeta (2 - s₁) * invRiemannZetaAnalytic (2 + s₂ - s₁) * (riemannZeta s₁)⁻¹ *
        (y : ℂ) ^ (2 - s₁) * mellinW W (2 - s₁) * (x : ℂ) ^ (s₁ + s₂) *
        mellinW W s₁ * mellinW W s₂
    have hh_diff : DifferentiableOn ℂ h {s₂ : ℂ | c₁ - 3 / 2 < s₂.re} := by
      intro s₂ hs₂
      have hre : 1 / 2 < (2 + s₂ - s₁).re := by
        simp [hs₁]; linarith [show c₁ - 3 / 2 < s₂.re from hs₂]
      have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ invRiemannZetaAnalytic (2 + z - s₁)) s₂ :=
        ((differentiableOn_invRiemannZetaAnalytic_of_rh hRH).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre)).comp s₂
          ((differentiableAt_const 2).add differentiableAt_id |>.sub_const s₁)
      have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ (s₁ + z)) s₂ :=
        (differentiableAt_id.const_add s₁).const_cpow (Or.inl hx0)
      have hd3 := differentiable_mellinW hW_diff hW_supp hW_pos s₂
      exact (((((differentiableAt_const _).mul hd1).mul (differentiableAt_const _)).mul
        (differentiableAt_const _)).mul (differentiableAt_const _) |>.mul hd2 |>.mul
        (differentiableAt_const _)).mul hd3 |>.differentiableWithinAt
    obtain ⟨Cm_s₂, _, hm_s₂⟩ := exists_decay_sq_of_mellin_poly hW_diff hW_supp hW_pos
      (hc₂'_lt_c₁.trans hc₁₂).le (Anum_s₂ + Ainv1)
    have hdec : ∃ B T₀ : ℝ, 0 < B ∧ |(-(1 - s₁)).im| + 1 ≤ T₀ ∧
        ∀ σ t : ℝ, σ ∈ Set.Icc c₂' c₂ → T₀ ≤ |t| →
          ‖riemannZeta (((σ : ℂ) + (t : ℂ) * Complex.I) + (1 - s₁)) *
            h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B / (1 + t ^ 2) := by
      let C_s₁ : ℝ := ‖riemannZeta (2 - s₁)‖ * (Cinv1 * (1 + |s₁.im|) ^ Ainv1) *
        ‖(riemannZeta s₁)⁻¹‖ * y ^ (2 - c₁) * ‖mellinW W (2 - s₁)‖ *
        max (x ^ (c₁ + c₂')) (x ^ (c₁ + c₂)) * ‖mellinW W s₁‖
      let B : ℝ := (Cnum_s₂ * (1 + |s₁.im|) ^ Anum_s₂) * C_s₁ * Cm_s₂ + 1
      refine ⟨B, |(-(1 - s₁)).im| + 1, by positivity, le_rfl, fun σ t hσ ht ↦ ?_⟩
      set s₂ : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
      have him1 : 1 ≤ |(s₂ + (1 - s₁)).im| := by
        have htri := abs_sub_abs_le_abs_sub t s₁.im
        rw [show (s₂ + (1 - s₁)).im = t - s₁.im by simp [s₂]; ring]
        have ht' : |s₁.im| + 1 ≤ |t| := by simpa using ht
        linarith
      have hn1 : ‖riemannZeta (s₂ + (1 - s₁))‖ ≤
          Cnum_s₂ * (1 + |s₁.im|) ^ Anum_s₂ * (1 + |t|) ^ Anum_s₂ := by
        have hbd := hζnum_s₂ (s₂ + (1 - s₁)) (by simp [s₂, hs₁]; linarith [hσ.1])
          (by simp [s₂, hs₁]; linarith [hσ.2]) him1
        rw [show (s₂ + (1 - s₁)).im = t - s₁.im by simp [s₂]; ring] at hbd
        exact hbd.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_sub_le hAnum_s₂ t s₁.im)
          hCnum_s₂.le).trans_eq (by ring))
      have hn2 : ‖invRiemannZetaAnalytic (2 + s₂ - s₁)‖ ≤
          Cinv1 * (1 + |s₁.im|) ^ Ainv1 * (1 + |t|) ^ Ainv1 := by
        have hre : 2 + c₂' - c₁' ≤ (2 + s₂ - s₁).re := by simp [s₂, hs₁]; linarith [hσ.1]
        have hbd := hζinv1 (2 + s₂ - s₁) hre
        rw [show |(2 + s₂ - s₁).im| = |t - s₁.im| by simp [s₂]] at hbd
        exact hbd.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_sub_le hAinv1 t s₁.im)
          hCinv1.le).trans_eq (by ring))
      have hy_eq : ‖(y : ℂ) ^ (2 - s₁)‖ = y ^ (2 - c₁) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp [hs₁]
      have hmx : ‖(x : ℂ) ^ (s₁ + s₂)‖ ≤ max (x ^ (c₁ + c₂')) (x ^ (c₁ + c₂)) := by
        have heq : s₁ + s₂ = ((c₁ + σ : ℝ) : ℂ) + ((s₁.im + t : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [s₂, hs₁]
        rw [heq]
        exact norm_cpow_ofReal_le_max hx ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      have hpt := rpow_add2 (by positivity : 0 < 1 + |t|) Anum_s₂ Ainv1
      have hm_bd := hm_s₂ σ hσ t
      simp only [h, norm_mul, hy_eq]
      calc ‖riemannZeta (s₂ + (1 - s₁))‖ * (‖riemannZeta (2 - s₁)‖ *
            ‖invRiemannZetaAnalytic (2 + s₂ - s₁)‖ * ‖(riemannZeta s₁)⁻¹‖ * y ^ (2 - c₁) *
            ‖mellinW W (2 - s₁)‖ * ‖(x : ℂ) ^ (s₁ + s₂)‖ * ‖mellinW W s₁‖ * ‖mellinW W s₂‖)
          ≤ (Cnum_s₂ * (1 + |s₁.im|) ^ Anum_s₂ * (1 + |t|) ^ Anum_s₂) *
              (‖riemannZeta (2 - s₁)‖ * (Cinv1 * (1 + |s₁.im|) ^ Ainv1 * (1 + |t|) ^ Ainv1) *
                ‖(riemannZeta s₁)⁻¹‖ * y ^ (2 - c₁) * ‖mellinW W (2 - s₁)‖ *
                max (x ^ (c₁ + c₂')) (x ^ (c₁ + c₂)) * ‖mellinW W s₁‖ * ‖mellinW W s₂‖) := by gcongr
        _ = (Cnum_s₂ * (1 + |s₁.im|) ^ Anum_s₂) * C_s₁ *
              ((1 + |t|) ^ (Anum_s₂ + Ainv1) * ‖mellinW W s₂‖) := by
              dsimp only [C_s₁]; rw [← hpt]; ring
        _ ≤ (Cnum_s₂ * (1 + |s₁.im|) ^ Anum_s₂) * C_s₁ * (Cm_s₂ / (1 + t ^ 2)) := by gcongr
        _ ≤ B / (1 + t ^ 2) := by
              rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by dsimp only [B]; linarith)
                (by positivity)
    have hsh := (verticalIntegral_shift_zeta_pole (δ := 1 - s₁) (h := h)
      (haα := by linarith) (hab := hc₂'_lt_c₁.trans hc₁₂) (ha2 := by dsimp [c₂']; linarith)
      (hs₀_lo := by rw [sub_sub_cancel, hs₁]; exact hc₂'_lt_c₁)
      (hs₀_hi := by rw [sub_sub_cancel, hs₁]; exact hc₁₂)
      hh_diff hdec).2.2
    have hcongr1 : ∀ c : ℝ,
        verticalIntegral (fun s₂ ↦ G s₁ s₂) c =
          verticalIntegral (fun s₂ ↦ riemannZeta (s₂ + (1 - s₁)) * h s₂) c := fun c ↦
      verticalIntegral_congr fun t ↦ by
        simp only [G, h, show ((c : ℂ) + (t : ℂ) * Complex.I) + (1 - s₁) =
          1 - s₁ + ((c : ℂ) + (t : ℂ) * Complex.I) by ring]
        ring
    rw [hcongr1 c₂, hcongr1 c₂', hsh]
    have hs1_ne : s₁ ≠ 1 := fun h1 ↦ by have := congrArg Complex.re h1; simp [hs₁] at this; linarith
    have hres := termC3_pole_residue_eq (W := W) hx hy hs1_ne
    congr 1
    dsimp only [h]
    rw [show 1 - (1 - s₁) = s₁ by ring, show 2 + s₁ - s₁ = 2 by ring]
    exact hres
  have hint1 := termC3Res_verticalIntegrable hW_diff hW_supp hW_pos hx hy hc₁.le
  have hG_cont : Continuous fun p : ℝ × ℝ ↦
      G ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) ((c₂' : ℂ) + (p.2 : ℂ) * Complex.I) := by
    have f1 : Continuous fun p : ℝ × ℝ ↦ riemannZeta (2 - ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I)) :=
      continuous_iff_continuousAt.mpr fun p ↦
        (differentiableAt_riemannZeta fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith).continuousAt.comp (by fun_prop)
    have f2 : Continuous fun p : ℝ × ℝ ↦
        riemannZeta (1 - ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) +
          ((c₂' : ℂ) + (p.2 : ℂ) * Complex.I)) :=
      continuous_iff_continuousAt.mpr fun p ↦
        (differentiableAt_riemannZeta fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith [hc₂'_lt_c₁]).continuousAt.comp
          (by fun_prop)
    have f3 := continuous_invRiemannZetaAnalytic_of_rh hRH (f := fun p : ℝ × ℝ ↦
      2 + ((c₂' : ℂ) + (p.2 : ℂ) * Complex.I) - ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I))
      (by fun_prop) (fun _ ↦ by simp [c₂']; linarith)
    have f4 : Continuous fun p : ℝ × ℝ ↦ (riemannZeta ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I))⁻¹ :=
      (continuous_iff_continuousAt.mpr fun p ↦
        (differentiableAt_riemannZeta fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith).continuousAt.comp
          (by fun_prop)).inv₀ fun _ ↦ riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
    have fy := Continuous.const_cpow (b := (y : ℂ))
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ 2 - ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I))
      (Or.inl hy0)
    have fx := Continuous.const_cpow (b := (x : ℂ))
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) + ((c₂' : ℂ) + (p.2 : ℂ) * Complex.I))
      (Or.inl hx0)
    exact ((((((((f1.mul f2).mul f3).mul f4).mul fy).mul
      (continuous_mellinW_of hW_diff hW_supp hW_pos (by fun_prop))).mul fx).mul
      (continuous_mellinW_of hW_diff hW_supp hW_pos (by fun_prop))).mul
      (continuous_mellinW_of hW_diff hW_supp hW_pos (by fun_prop)))
  have hG_bd_of : ∀ {c : ℝ} (_hc_lo : c₁ ≤ c) (_hc_hi : c ≤ c₁') (Cm_c : ℝ)
      (_hm_c : ∀ t : ℝ, ‖mellinW W (((2 - c : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Cm_c),
      ∀ t₁ t₂ : ℝ, ‖G ((c : ℂ) + (t₁ : ℂ) * Complex.I) ((c₂' : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
        (Cz1 * Cz2 * Cinv1 * Cinv2 * y ^ (2 - c) * Cm_c * x ^ (c + c₂')) *
          ((1 + |t₁|) ^ A₁ * ‖mellinW W ((c : ℂ) + (t₁ : ℂ) * Complex.I)‖) *
          ((1 + |t₂|) ^ A₂ * ‖mellinW W ((c₂' : ℂ) + (t₂ : ℂ) * Complex.I)‖) := by
    intro c hc_lo hc_hi Cm_c hm_c t₁ t₂
    set s₁ : ℂ := (c : ℂ) + (t₁ : ℂ) * Complex.I; set s₂ : ℂ := (c₂' : ℂ) + (t₂ : ℂ) * Complex.I
    have hb1 : ‖riemannZeta (2 - s₁)‖ ≤ Cz1 * (1 + |t₁|) ^ Az1 := by
      simpa [s₁] using hζ1 (2 - s₁) (by simp [s₁]; linarith) (by simp [s₁]; linarith)
    have hb2 : ‖riemannZeta (1 - s₁ + s₂)‖ ≤ Cz2 * (1 + |t₁|) ^ Az2 * (1 + |t₂|) ^ Az2 := by
      have h := hζ2 (1 - s₁ + s₂) (by simp [s₁, s₂]; linarith) (by simp [s₁, s₂]; linarith)
      rw [show |(1 - s₁ + s₂).im| = |t₂ - t₁| by simp [s₁, s₂]; ring_nf, abs_sub_comm] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_sub_le hAz2 t₁ t₂)
        hCz2.le).trans_eq (by ring))
    have hb3 : ‖invRiemannZetaAnalytic (2 + s₂ - s₁)‖ ≤
        Cinv1 * (1 + |t₁|) ^ Ainv1 * (1 + |t₂|) ^ Ainv1 := by
      have h := hζinv1 (2 + s₂ - s₁) (by simp [s₁, s₂]; linarith)
      rw [show |(2 + s₂ - s₁).im| = |t₂ - t₁| by simp [s₁, s₂], abs_sub_comm] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_sub_le hAinv1 t₁ t₂)
        hCinv1.le).trans_eq (by ring))
    have hb4 : ‖(riemannZeta s₁)⁻¹‖ ≤ Cinv2 := by
      simpa [norm_inv] using hζinv2 s₁ (by simp [s₁]; linarith)
    have hbm : ‖mellinW W (2 - s₁)‖ ≤ Cm_c := by
      rw [show 2 - s₁ = ((2 - c : ℝ) : ℂ) + ((-t₁ : ℝ) : ℂ) * Complex.I by
        apply Complex.ext <;> simp [s₁]]
      exact hm_c (-t₁)
    have hy_eq : ‖(y : ℂ) ^ (2 - s₁)‖ = y ^ (2 - c) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp [s₁]
    have hx_eq : ‖(x : ℂ) ^ (s₁ + s₂)‖ = x ^ (c + c₂') := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp [s₁, s₂]
    have p1 := rpow_add3 (by positivity : 0 < 1 + |t₁|) Az1 Az2 Ainv1
    have p2 := rpow_add2 (by positivity : 0 < 1 + |t₂|) Az2 Ainv1
    simp only [G, norm_mul, hy_eq, hx_eq]
    calc ‖riemannZeta (2 - s₁)‖ * ‖riemannZeta (1 - s₁ + s₂)‖ *
          ‖invRiemannZetaAnalytic (2 + s₂ - s₁)‖ * ‖(riemannZeta s₁)⁻¹‖ *
          y ^ (2 - c) * ‖mellinW W (2 - s₁)‖ * x ^ (c + c₂') * ‖mellinW W s₁‖ * ‖mellinW W s₂‖
        ≤ (Cz1 * (1 + |t₁|) ^ Az1) * (Cz2 * (1 + |t₁|) ^ Az2 * (1 + |t₂|) ^ Az2) *
            (Cinv1 * (1 + |t₁|) ^ Ainv1 * (1 + |t₂|) ^ Ainv1) * Cinv2 *
            y ^ (2 - c) * Cm_c * x ^ (c + c₂') * ‖mellinW W s₁‖ * ‖mellinW W s₂‖ := by gcongr
      _ = (Cz1 * Cz2 * Cinv1 * Cinv2 * y ^ (2 - c) * Cm_c * x ^ (c + c₂')) *
            ((1 + |t₁|) ^ A₁ * ‖mellinW W s₁‖) * ((1 + |t₂|) ^ A₂ * ‖mellinW W s₂‖) := by
          dsimp only [A₁, A₂]; rw [← p1, ← p2]; ring
  obtain ⟨Cm1, _, hm2_c₁⟩ := norm_mellinW_line_le hW_diff hW_supp hW_pos (2 - c₁)
  have hG_bd : ∃ M B₁ B₂ : ℝ, 0 ≤ M ∧ ∀ t₁ t₂ : ℝ,
      ‖G ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) ((c₂' : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
        M * ((1 + |t₁|) ^ B₁ * ‖mellinW W ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖) *
          ((1 + |t₂|) ^ B₂ * ‖mellinW W ((c₂' : ℂ) + (t₂ : ℂ) * Complex.I)‖) :=
    ⟨Cz1 * Cz2 * Cinv1 * Cinv2 * y ^ (2 - c₁) * Cm1 * x ^ (c₁ + c₂'), A₁, A₂,
      by positivity, hG_bd_of le_rfl hc₁_lt_c₁'.le Cm1 hm2_c₁⟩
  have hint2 := verticalIntegrable_outer_of_continuous_of_mellin_bound hW_diff hW_supp hW_pos
    hG_cont hG_bd
  have hstep1 : termC3 W x y c₁ c₂ - termC3Res W x y c₁ = doubleVerticalIntegral G c₁ c₂' := by
    rw [hcongr, doubleVerticalIntegral_def, verticalIntegral_congr_of_re hshift_s2,
      verticalIntegral_add hint1 hint2, verticalIntegral_const_mul, ← termC3Res_def,
      ← doubleVerticalIntegral_def, add_sub_cancel_left]
  have hswap := doubleVerticalIntegral_swap
    (integrable_prod_of_continuous_of_mellin_bound hW_diff hW_supp hW_pos hG_cont hG_bd)
  change doubleVerticalIntegral G c₁ c₂' = _ at hswap
  have hshift_s1 : ∀ s₂ : ℂ, s₂.re = c₂' →
      verticalIntegral (fun s₁ ↦ G s₁ s₂) c₁ = verticalIntegral (fun s₁ ↦ G s₁ s₂) c₁' := by
    intro s₂ hs₂
    have hdiff1 : DifferentiableOn ℂ (fun s₁ ↦ G s₁ s₂) (Complex.re ⁻¹' Set.Icc c₁ c₁') := by
      intro s₁ hs₁
      change s₁.re ∈ Set.Icc c₁ c₁' at hs₁
      have d1 : DifferentiableAt ℂ (fun z ↦ riemannZeta (2 - z)) s₁ :=
        (differentiableAt_riemannZeta fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith [hs₁.1]).comp
          s₁ ((differentiableAt_const 2).sub differentiableAt_id)
      have d2 : DifferentiableAt ℂ (fun z ↦ riemannZeta (1 + s₂ - z)) s₁ :=
        (differentiableAt_riemannZeta fun h ↦ by
          have := congrArg Complex.re h; simp [hs₂] at this
          linarith [hs₁.1, hc₂'_lt_c₁]).comp
          s₁ ((differentiableAt_const (1 + s₂)).sub differentiableAt_id)
      have d3 : DifferentiableAt ℂ (fun z ↦ invRiemannZetaAnalytic (2 + s₂ - z)) s₁ :=
        (differentiableOn_invRiemannZetaAnalytic_of_rh hRH).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
            (by simp [hs₂]; dsimp only [c₁', c₂'] at hs₁ ⊢; linarith [hs₁.2])) |>.comp
          s₁ ((differentiableAt_const (2 + s₂)).sub differentiableAt_id)
      have d4 : DifferentiableAt ℂ (fun z ↦ (riemannZeta z)⁻¹) s₁ :=
        (differentiableAt_riemannZeta fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith [hs₁.1]).inv
          (riemannZeta_ne_zero_of_one_lt_re (lt_of_lt_of_le hc₁ hs₁.1))
      have dy : DifferentiableAt ℂ (fun z : ℂ ↦ (y : ℂ) ^ (2 - z)) s₁ :=
        ((differentiableAt_const 2).sub differentiableAt_id).const_cpow (Or.inl hy0)
      have dm2 : DifferentiableAt ℂ (fun z : ℂ ↦ mellinW W (2 - z)) s₁ :=
        (differentiable_mellinW hW_diff hW_supp hW_pos).differentiableAt.comp s₁
          ((differentiableAt_const 2).sub differentiableAt_id)
      have dx : DifferentiableAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ (z + s₂)) s₁ :=
        (differentiableAt_id.add_const s₂).const_cpow (Or.inl hx0)
      have dm1 := differentiable_mellinW hW_diff hW_supp hW_pos s₁
      have hrew : (fun z ↦ G z s₂) = fun z ↦
          riemannZeta (2 - z) * riemannZeta (1 + s₂ - z) * invRiemannZetaAnalytic (2 + s₂ - z) *
            (riemannZeta z)⁻¹ * (y : ℂ) ^ (2 - z) * mellinW W (2 - z) * (x : ℂ) ^ (z + s₂) *
            mellinW W z * mellinW W s₂ := by
        ext z; simp only [G, show 1 - z + s₂ = 1 + s₂ - z by ring]
      rw [hrew]
      exact ((((((((d1.mul d2).mul d3).mul d4).mul dy).mul dm2).mul dx).mul dm1).mul
        (differentiableAt_const _)).differentiableWithinAt
    obtain ⟨Cm_lo, _, hm_lo⟩ := exists_decay_sq_of_mellin_poly hW_diff hW_supp hW_pos
      hc₁_lt_c₁'.le A₁
    obtain ⟨Cm2_strip, _, hm2_strip⟩ := mellinW_vertical_decay hW_diff hW_supp hW_pos
      (show 2 - c₁' ≤ 2 - c₁ by linarith) 0
    let K : ℝ := Cz1 * (Cz2 * (1 + |s₂.im|) ^ Az2) * (Cinv1 * (1 + |s₂.im|) ^ Ainv1) * Cinv2 *
      max (y ^ (2 - c₁')) (y ^ (2 - c₁)) * Cm2_strip * max (x ^ (c₁ + c₂')) (x ^ (c₁' + c₂')) *
      ‖mellinW W s₂‖ * Cm_lo + 1
    refine (verticalIntegral_shift_no_pole hc₁_lt_c₁' hdiff1
      ⟨K, 0, by positivity, fun σ t hσ _ ↦ ?_⟩).2.2.symm
    set s₁ : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have hb1 : ‖riemannZeta (2 - s₁)‖ ≤ Cz1 * (1 + |t|) ^ Az1 := by
      simpa [s₁] using hζ1 (2 - s₁) (by simp [s₁]; linarith [hσ.2]) (by simp [s₁]; linarith [hσ.1])
    have hb2 : ‖riemannZeta (1 - s₁ + s₂)‖ ≤ Cz2 * (1 + |s₂.im|) ^ Az2 * (1 + |t|) ^ Az2 := by
      have h := hζ2 (1 - s₁ + s₂) (by simp [s₁, hs₂]; linarith [hσ.2])
        (by simp [s₁, hs₂]; linarith [hσ.1])
      rw [show (1 - s₁ + s₂).im = -(t - s₂.im) by simp [s₁]; ring, abs_neg] at h
      refine h.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_sub_le hAz2 t s₂.im)
        hCz2.le).trans_eq ?_)
      ring
    have hb3 : ‖invRiemannZetaAnalytic (2 + s₂ - s₁)‖ ≤
        Cinv1 * (1 + |s₂.im|) ^ Ainv1 * (1 + |t|) ^ Ainv1 := by
      have h := hζinv1 (2 + s₂ - s₁) (by simp [s₁, hs₂]; linarith [hσ.2])
      rw [show (2 + s₂ - s₁).im = s₂.im - t by simp [s₁], abs_sub_comm] at h
      refine h.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_sub_le hAinv1 t s₂.im)
        hCinv1.le).trans_eq ?_)
      ring
    have hb4 : ‖(riemannZeta s₁)⁻¹‖ ≤ Cinv2 := by
      simpa [norm_inv] using hζinv2 s₁ (by simpa [s₁] using hσ.1)
    have hby : ‖(y : ℂ) ^ (2 - s₁)‖ ≤ max (y ^ (2 - c₁')) (y ^ (2 - c₁)) := by
      rw [show 2 - s₁ = ((2 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I by
        apply Complex.ext <;> simp [s₁]]
      exact norm_cpow_ofReal_le_max hy ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
    have hbm2 : ‖mellinW W (2 - s₁)‖ ≤ Cm2_strip := by
      rw [show 2 - s₁ = ((2 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I by
        apply Complex.ext <;> simp [s₁]]
      simpa using hm2_strip (2 - σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ (-t)
    have hbx : ‖(x : ℂ) ^ (s₁ + s₂)‖ ≤ max (x ^ (c₁ + c₂')) (x ^ (c₁' + c₂')) := by
      rw [show s₁ + s₂ = ((σ + c₂' : ℝ) : ℂ) + ((t + s₂.im : ℝ) : ℂ) * Complex.I by
        apply Complex.ext <;> simp [s₁, hs₂]]
      exact norm_cpow_ofReal_le_max hx ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have hm1 := hm_lo σ hσ t
    have hpt := rpow_add3 (by positivity : 0 < 1 + |t|) Az1 Az2 Ainv1
    simp only [G, norm_mul]
    calc ‖riemannZeta (2 - s₁)‖ * ‖riemannZeta (1 - s₁ + s₂)‖ *
          ‖invRiemannZetaAnalytic (2 + s₂ - s₁)‖ * ‖(riemannZeta s₁)⁻¹‖ *
          ‖(y : ℂ) ^ (2 - s₁)‖ * ‖mellinW W (2 - s₁)‖ * ‖(x : ℂ) ^ (s₁ + s₂)‖ *
          ‖mellinW W s₁‖ * ‖mellinW W s₂‖
        ≤ (Cz1 * (1 + |t|) ^ Az1) * (Cz2 * (1 + |s₂.im|) ^ Az2 * (1 + |t|) ^ Az2) *
            (Cinv1 * (1 + |s₂.im|) ^ Ainv1 * (1 + |t|) ^ Ainv1) * Cinv2 *
            max (y ^ (2 - c₁')) (y ^ (2 - c₁)) * Cm2_strip *
            max (x ^ (c₁ + c₂')) (x ^ (c₁' + c₂')) * ‖mellinW W s₁‖ * ‖mellinW W s₂‖ := by gcongr
      _ = Cz1 * (Cz2 * (1 + |s₂.im|) ^ Az2) * (Cinv1 * (1 + |s₂.im|) ^ Ainv1) * Cinv2 *
            max (y ^ (2 - c₁')) (y ^ (2 - c₁)) * Cm2_strip *
            max (x ^ (c₁ + c₂')) (x ^ (c₁' + c₂')) * ‖mellinW W s₂‖ *
            ((1 + |t|) ^ A₁ * ‖mellinW W s₁‖) := by dsimp only [A₁]; rw [← hpt]; ring
      _ ≤ Cz1 * (Cz2 * (1 + |s₂.im|) ^ Az2) * (Cinv1 * (1 + |s₂.im|) ^ Ainv1) * Cinv2 *
            max (y ^ (2 - c₁')) (y ^ (2 - c₁)) * Cm2_strip *
            max (x ^ (c₁ + c₂')) (x ^ (c₁' + c₂')) * ‖mellinW W s₂‖ * (Cm_lo / (1 + t ^ 2)) := by
          gcongr
      _ ≤ K / (1 + t ^ 2) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by dsimp only [K]; linarith)
            (by positivity)
  rw [hstep1, hswap, doubleVerticalIntegral_def, verticalIntegral_congr_of_re hshift_s1,
    ← doubleVerticalIntegral_def]
  have hfinal : ∀ t₂ t₁ : ℝ,
      ‖G ((c₁' : ℂ) + (t₁ : ℂ) * Complex.I) ((c₂' : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
        (Cz1 * Cz2 * Cinv1 * Cinv2 * Cm * y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2)) *
          ((1 + |t₂|) ^ A₂ * ‖mellinW W ((c₂' : ℂ) + (t₂ : ℂ) * Complex.I)‖) *
          ((1 + |t₁|) ^ A₁ * ‖mellinW W ((c₁' : ℂ) + (t₁ : ℂ) * Complex.I)‖) := by
    intro t₂ t₁
    have hbd := hG_bd_of hc₁_lt_c₁'.le le_rfl Cm hm2 t₁ t₂
    rw [show 2 - c₁' = 1 / 2 + ε₀ / 2 by dsimp only [c₁']; ring,
      show c₁' + c₂' = 3 / 2 + ε₀ / 2 by dsimp only [c₁', c₂']; ring] at hbd
    exact hbd.trans_eq (by ring)
  have hnb := norm_doubleVerticalIntegral_le_of_mellin_bound hW_diff hW_supp hW_pos
    (G := fun s₂ s₁ ↦ G s₁ s₂) (c₁ := c₂') (c₂ := c₁')
    (M := Cz1 * Cz2 * Cinv1 * Cinv2 * Cm * y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2)) hfinal
  refine hnb.trans ?_
  have hyx_nn : 0 ≤ y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2) :=
    mul_nonneg (Real.rpow_nonneg hy.le _) (Real.rpow_nonneg hx.le _)
  calc (2 * Real.pi)⁻¹ ^ 2 *
        (Cz1 * Cz2 * Cinv1 * Cinv2 * Cm * y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2)) * I₂ * I₁
      = ((2 * Real.pi)⁻¹ ^ 2 * (Cz1 * Cz2 * Cinv1 * Cinv2 * Cm) * I₂ * I₁) *
          (y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2)) := by dsimp only [I₁, I₂]; ring
    _ ≤ C * (y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2)) :=
          mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hyx_nn
    _ = C * y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2) := by ring

end TermC3ResAndRemainder

/-! ### Subsection 3.3 Cases 1–3 (`y = x²`, `y < x²`, `y > x²`) under `RiemannHypothesis` -/

section TermC3Cases

private lemma termC3Res_norm_le_aux (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {c : ℝ} (hc : 1 / 2 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      ‖termC3Res W x y c‖ ≤ C * (y ^ (2 - c) * x ^ (2 * c)) := by
  obtain ⟨Cnz, Anz, hCnz, _, hnz⟩ :=
    exists_norm_negZetaRatio_le_of_rh_strip hRH (a := c) (b := c) hc
  obtain ⟨Cm2, _, hm2⟩ := norm_mellinW_line_le hW_diff hW_supp hW_pos (2 - c)
  obtain ⟨Cm1, _, hm1⟩ := norm_mellinW_line_le hW_diff hW_supp hW_pos c
  let I₁ := ∫ t : ℝ, (1 + |t|) ^ Anz * ‖mellinW W ((c : ℂ) + (t : ℂ) * Complex.I)‖
  let K₀ : ℝ := ‖riemannZeta 2‖⁻¹ * Cnz * Cm2 * Cm1
  let C : ℝ := (2 * Real.pi)⁻¹ * K₀ * I₁ + 1
  have _hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ by positivity
  refine ⟨C, by positivity, fun x y hx hy ↦ ?_⟩
  have hn := norm_verticalIntegral_le_of_mellin_bound hW_diff hW_supp hW_pos (c := c)
    (G := fun s₁ ↦ negZetaRatio s₁ * ((x ^ 2 / y : ℝ) : ℂ) ^ s₁ *
      mellinW W (2 - s₁) * mellinW W s₁ ^ 2)
    (M := Cnz * (x ^ 2 / y) ^ c * Cm2 * Cm1) (A := Anz) fun t ↦ by
      set s₁ : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
      have h1 : ‖negZetaRatio s₁‖ ≤ Cnz * (1 + |t|) ^ Anz := by
        simpa [s₁] using hnz s₁ (by simp [s₁]) (by simp [s₁])
      have h2 : ‖((x ^ 2 / y : ℝ) : ℂ) ^ s₁‖ = (x ^ 2 / y) ^ c := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]; simp [s₁]
      have h3 : ‖mellinW W (2 - s₁)‖ ≤ Cm2 := by
        rw [show 2 - s₁ = ((2 - c : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I by
          apply Complex.ext <;> simp [s₁]]
        exact hm2 (-t)
      have h4 : ‖mellinW W s₁‖ ≤ Cm1 := hm1 t
      rw [norm_mul, norm_mul, norm_mul, h2, norm_pow, sq (‖mellinW W s₁‖)]
      calc ‖negZetaRatio s₁‖ * (x ^ 2 / y) ^ c * ‖mellinW W (2 - s₁)‖ *
            (‖mellinW W s₁‖ * ‖mellinW W s₁‖)
          ≤ (Cnz * (1 + |t|) ^ Anz) * (x ^ 2 / y) ^ c * Cm2 * (Cm1 * ‖mellinW W s₁‖) := by
            gcongr
        _ = (Cnz * (x ^ 2 / y) ^ c * Cm2 * Cm1) * ((1 + |t|) ^ Anz * ‖mellinW W s₁‖) := by ring
  have hyx_eq : y ^ 2 * (x ^ 2 / y) ^ c = y ^ (2 - c) * x ^ (2 * c) := by
    have hp : (x ^ 2 / y) ^ c = x ^ (2 * c) * y ^ (-c) := by
      rw [Real.rpow_def_of_pos (by positivity : 0 < x ^ 2 / y),
        Real.log_div (pow_ne_zero 2 hx.ne') hy.ne', Real.log_pow,
        Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy, ← Real.exp_add]
      congr 1; push_cast; ring
    have hy2 : (y : ℝ) ^ (2 : ℝ) = y ^ 2 := by norm_cast
    rw [hp, ← hy2, ← mul_assoc, mul_comm (y ^ (2 : ℝ)), mul_assoc, ← Real.rpow_add hy, mul_comm]
    congr 1
  have hy2_norm : ‖((y ^ 2 : ℝ) : ℂ) / riemannZeta 2‖ = y ^ 2 * ‖riemannZeta 2‖⁻¹ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg y), div_eq_mul_inv]
  rw [termC3Res_def, norm_mul, hy2_norm]
  have hyx_nn : 0 ≤ y ^ (2 - c) * x ^ (2 * c) :=
    mul_nonneg (Real.rpow_nonneg hy.le _) (Real.rpow_nonneg hx.le _)
  calc (y ^ 2 * ‖riemannZeta 2‖⁻¹) *
        ‖verticalIntegral (fun s₁ ↦ negZetaRatio s₁ * ((x ^ 2 / y : ℝ) : ℂ) ^ s₁ *
          mellinW W (2 - s₁) * mellinW W s₁ ^ 2) c‖
      ≤ (y ^ 2 * ‖riemannZeta 2‖⁻¹) *
          ((2 * Real.pi)⁻¹ * (Cnz * (x ^ 2 / y) ^ c * Cm2 * Cm1) * I₁) := by gcongr
    _ = ((2 * Real.pi)⁻¹ * K₀ * I₁) * (y ^ 2 * (x ^ 2 / y) ^ c) := by
          dsimp only [K₀, I₁]; ring
    _ = ((2 * Real.pi)⁻¹ * K₀ * I₁) * (y ^ (2 - c) * x ^ (2 * c)) := by rw [hyx_eq]
    _ ≤ C * (y ^ (2 - c) * x ^ (2 * c)) :=
          mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hyx_nn

/-- **Secondary-term extraction for `termC3` at `y = x²`**: assuming `RiemannHypothesis`, for any
`ε₀ > 0`, `1 < c₁ < 3 / 2 - ε₀ / 2`, `c₁ < c₂`, and any `c₁_res > 1 / 2`,
`termC3 W x (x²) c₁ c₂ = termC3Res W x (x²) c₁_res + O(x^{5/2 + 3ε₀/2})`. -/
theorem termC3_eq_x_sq_of_rh (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε₀ c₁ c₂ : ℝ} (hε₀ : 0 < ε₀) (hc₁ : 1 < c₁)
    (hc₁_hi : c₁ < 3 / 2 - ε₀ / 2) (hc₁₂ : c₁ < c₂) {c₁_res : ℝ} (hc₁_res : 1 / 2 < c₁_res) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x →
      ‖termC3 W x (x ^ 2) c₁ c₂ - termC3Res W x (x ^ 2) c₁_res‖ ≤ C * x ^ (5 / 2 + 3 * ε₀ / 2) := by
  obtain ⟨C, hC, hbd⟩ := termC3_sub_termC3Res_estimate_of_rh hRH hW_diff hW_supp hW_pos hε₀
    hc₁ hc₁_hi hc₁₂
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hshift : termC3Res W x (x ^ 2) c₁ = termC3Res W x (x ^ 2) c₁_res := by
    rcases le_or_gt c₁_res c₁ with hle | hlt
    · exact termC3Res_shift_of_rh hRH hW_diff hW_supp hW_pos hx (sq_pos_of_pos hx) hc₁_res hle
    · exact (termC3Res_shift_of_rh hRH hW_diff hW_supp hW_pos hx (sq_pos_of_pos hx)
        (by linarith) hlt.le).symm
  rw [← hshift]
  have h1 := hbd x (x ^ 2) hx (sq_pos_of_pos hx)
  have hexp : (x ^ 2) ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2) = x ^ (5 / 2 + 3 * ε₀ / 2) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
    congr 1; push_cast; ring
  rwa [mul_assoc, hexp] at h1

/-- **Upper bound for `termC3` at `y = x²`**: under `RiemannHypothesis`,
`‖termC3 W x (x²) c₁ c₂‖ ≤ C * x⁴` for `x ≥ 1`. -/
theorem termC3_estimate_x_sq_of_rh (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε₀ c₁ c₂ : ℝ} (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 4)
    (hc₁ : 1 < c₁) (hc₁_hi : c₁ < 3 / 2 - ε₀ / 2) (hc₁₂ : c₁ < c₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → ‖termC3 W x (x ^ 2) c₁ c₂‖ ≤ C * x ^ 4 := by
  obtain ⟨C₁, _, hbd₁⟩ := termC3_eq_x_sq_of_rh hRH hW_diff hW_supp hW_pos hε₀ hc₁ hc₁_hi hc₁₂
    (c₁_res := 1) (by norm_num)
  let I₀ : ℝ := ‖((1 : ℂ) / riemannZeta 2) * verticalIntegral
      (fun s₁ ↦ negZetaRatio s₁ * mellinW W (2 - s₁) * mellinW W s₁ ^ 2) 1‖
  refine ⟨C₁ + I₀ + 1, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have h1 := hbd₁ x hx_pos
  have hres : ‖termC3Res W x (x ^ 2) 1‖ = I₀ * x ^ 4 := by
    rw [termC3Res_x_sq_eq W hx_pos 1, div_eq_mul_inv, show ((x ^ 4 : ℝ) : ℂ) * (riemannZeta 2)⁻¹ *
      verticalIntegral (fun s₁ ↦ negZetaRatio s₁ * mellinW W (2 - s₁) * mellinW W s₁ ^ 2) 1 =
      (((1 : ℂ) / riemannZeta 2) * verticalIntegral
        (fun s₁ ↦ negZetaRatio s₁ * mellinW W (2 - s₁) * mellinW W s₁ ^ 2) 1) *
        ((x ^ 4 : ℝ) : ℂ) by ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg hx_pos.le 4)]
  have hexp_le : x ^ (5 / 2 + 3 * ε₀ / 2) ≤ x ^ 4 := by
    rw [← Real.rpow_natCast x 4]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num; linarith)
  have htri := norm_le_norm_sub_add (termC3 W x (x ^ 2) c₁ c₂) (termC3Res W x (x ^ 2) 1)
  have h4nn : 0 ≤ x ^ 4 := pow_nonneg hx_pos.le 4
  nlinarith

private lemma termC3_estimate_shift_aux (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε₀ c₁ c₂ c_res : ℝ} (hε₀ : 0 < ε₀)
    (hc₁ : 1 < c₁) (hc₁_hi : c₁ < 3 / 2 - ε₀ / 2) (hc₁₂ : c₁ < c₂) (hc_res : 1 / 2 < c_res) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      ‖termC3 W x y c₁ c₂‖ ≤
        C * (y ^ (2 - c_res) * x ^ (2 * c_res) + y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2)) := by
  obtain ⟨C₁, hC₁, hrem⟩ :=
    termC3_sub_termC3Res_estimate_of_rh hRH hW_diff hW_supp hW_pos hε₀ hc₁ hc₁_hi hc₁₂
  obtain ⟨C₂, _, hres⟩ := termC3Res_norm_le_aux hRH hW_diff hW_supp hW_pos hc_res
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun x y hx hy ↦ ?_⟩
  have hsh : termC3Res W x y c₁ = termC3Res W x y c_res := by
    rcases le_or_gt c_res c₁ with hle | hlt
    · exact termC3Res_shift_of_rh hRH hW_diff hW_supp hW_pos hx hy hc_res hle
    · exact (termC3Res_shift_of_rh hRH hW_diff hW_supp hW_pos hx hy (by linarith) hlt.le).symm
  have h1 := hrem x y hx hy
  have h2 := hres x y hx hy
  rw [← hsh] at h2
  have htri := norm_le_norm_sub_add (termC3 W x y c₁ c₂) (termC3Res W x y c₁)
  have hnn1 : 0 ≤ y ^ (2 - c_res) * x ^ (2 * c_res) :=
    mul_nonneg (Real.rpow_nonneg hy.le _) (Real.rpow_nonneg hx.le _)
  have hnn2 : 0 ≤ y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2) :=
    mul_nonneg (Real.rpow_nonneg hy.le _) (Real.rpow_nonneg hx.le _)
  have hl1 := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hnn2
  have hl2 := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hnn1
  linarith

/-- **Upper bound for `termC3` (`y ≤ x²` regime)**: assuming `RiemannHypothesis`, for `0 < ε₀`,
`1 < c₁ < 3 / 2 - ε₀ / 2`, and `c₁ < c₂`, shifting `termC3Res` to `1 / 2 + ε₀` yields
`‖termC3 W x y c₁ c₂‖ ≤ C * (y^{3/2 - ε₀} x^{1 + 2ε₀} + y^{1/2 + ε₀/2} x^{3/2 + ε₀/2})` for all
`x, y > 0`. -/
theorem termC3_estimate_lt_x_sq_of_rh (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε₀ c₁ c₂ : ℝ} (hε₀ : 0 < ε₀) (hc₁ : 1 < c₁)
    (hc₁_hi : c₁ < 3 / 2 - ε₀ / 2) (hc₁₂ : c₁ < c₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      ‖termC3 W x y c₁ c₂‖ ≤
        C * (y ^ (3 / 2 - ε₀) * x ^ (1 + 2 * ε₀) +
          y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2)) := by
  simpa only [show 2 - (1 / 2 + ε₀) = 3 / 2 - ε₀ by ring,
    show 2 * (1 / 2 + ε₀) = 1 + 2 * ε₀ by ring] using
    termC3_estimate_shift_aux hRH hW_diff hW_supp hW_pos hε₀ hc₁ hc₁_hi hc₁₂
      (c_res := 1 / 2 + ε₀) (by linarith)

/-- **Upper bound for `termC3` (`y ≥ x²` regime)**: assuming `RiemannHypothesis`, for `0 < ε₀`,
`1 < c₁ < 3 / 2 - ε₀ / 2`, and `c₁ < c₂`, shifting `termC3Res` to `2 - ε₀` yields
`‖termC3 W x y c₁ c₂‖ ≤ C * (y^{ε₀} x^{4 - 2ε₀} + y^{1/2 + ε₀/2} x^{3/2 + ε₀/2})` for all
`x, y > 0`. -/
theorem termC3_estimate_ge_x_sq_of_rh (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε₀ c₁ c₂ : ℝ} (hε₀ : 0 < ε₀) (hc₁ : 1 < c₁)
    (hc₁_hi : c₁ < 3 / 2 - ε₀ / 2) (hc₁₂ : c₁ < c₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      ‖termC3 W x y c₁ c₂‖ ≤
        C * (y ^ ε₀ * x ^ (4 - 2 * ε₀) + y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2)) := by
  simpa only [show 2 - (2 - ε₀) = ε₀ by ring, show 2 * (2 - ε₀) = 4 - 2 * ε₀ by ring] using
    termC3_estimate_shift_aux hRH hW_diff hW_supp hW_pos hε₀ hc₁ hc₁_hi hc₁₂
      (c_res := 2 - ε₀) (by linarith)

end TermC3Cases

end Papers.arxiv_2506_18395
