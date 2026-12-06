module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Connes, Walter D. van Suijlekom,
   "Quadratic Forms, Real Zeros and Echoes of the Spectral Action", arXiv:2511.23257v1,
   https://arxiv.org/abs/2511.23257, DOI: https://doi.org/10.1007/s00220-025-05493-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23257.AppendixB.CaseN2Even

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Appendix B.3: Quartic Discriminant and Figure Curves for `N = 2` Even (`arXiv:2511.23257v1`)

Formalization of the quartic polynomial real-roots reduction (Eq. (31)–
Eq. (32)), exact biquadratic discriminant `polyP5Disc`, and figure boundary curve
comparisons (`above.pdf`, `above2.pdf`) from Appendix B.3 of Alain Connes and Walter D. van
Suijlekom, *Quadratic Forms, Real Zeros and Echoes of the Spectral Action* (`arXiv:2511.23257v1`,
`Araki-final-oct25.tex`, lines 1910–1975).

The exact reduction of the four strict positivity conditions lives in
`AppendixB/CaseN2EvenReduce.lean`, and the resulting `N = 2` even real-zeros theorems and
counterexamples live in `AppendixB/CaseN2EvenRealZeros.lean`.

## Main declarations

- **Quartic polynomial & root conditions**: `polyP5`, `polyP5_eq_lagrange5`, `CondRealRooPol`,
  `CondRealRooPol1`.
- **Quartic discriminant & root characterization**: `polyP5Disc`, `polyP5Disc_eq_sq_sub`,
  `polyP5Disc_w_one_param`, `polyP5Disc_pos_of_u_neg`, `polyP5_w_zero`,
  `polyP5_w_zero_roots_real_iff`, `polyP5_roots_real_iff`, `condRealRooPol_w_one_iff`,
  `condRealRooPol1_ne_zero`.
- **Boundary curves & figure inequalities (`above.pdf`, `above2.pdf`)**: `fEvenMinus`,
  `fEvenPlus`, `fEvenPlus_eq_rpow`, `fEvenMinus_param`, `fEvenPlus_param`, `above_comparison`,
  `above2_comparison`, `line_lt_fEvenMinus`, `fEvenMinus_at_three_sqrt2`.

## Source correspondence

Corresponds to `Araki-final-oct25.tex`, lines 1910–1975, together
with Figures `realzeros.pdf`, `above.pdf`, and `above2.pdf`.

## Formalization notes

See `Papers/arxiv_2511_23257/Errata.lean` (`erratum7a_complex_root`) for the missing discriminant
condition `0 ≤ polyP5Disc u v w` in Eqs. (31)–(32).
-/

public section

noncomputable section

open Complex Matrix
open scoped Real

namespace Papers.arxiv_2511_23257.AppendixB

open Papers.arxiv_2511_23257

private lemma sqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
private lemma sqrt2_ne0 : Real.sqrt 2 ≠ 0 := sqrt2_pos.ne'
private lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma sqrt2_mul_self : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)

/-! ### 1. Biquadratic discriminant and exact real-roots characterization for `polyP5` -/

/-- Even `N = 2` polynomial `P(s)` from line 1912 associated to `u e_1 + v e_2 + w e_3`. -/
@[expose] def polyP5 (u v w : ℝ) (s : ℂ) : ℂ :=
  s ^ 4 * u + Real.sqrt 2 * s ^ 4 * v + Real.sqrt 2 * s ^ 4 * w -
    20 * Real.pi ^ 2 * s ^ 2 * u - 16 * Real.sqrt 2 * Real.pi ^ 2 * s ^ 2 * v -
    4 * Real.sqrt 2 * Real.pi ^ 2 * s ^ 2 * w + 64 * Real.pi ^ 4 * u

theorem polyP5_def (u v w : ℝ) (s : ℂ) :
    polyP5 u v w s = s ^ 4 * u + Real.sqrt 2 * s ^ 4 * v + Real.sqrt 2 * s ^ 4 * w -
      20 * Real.pi ^ 2 * s ^ 2 * u - 16 * Real.sqrt 2 * Real.pi ^ 2 * s ^ 2 * v -
      4 * Real.sqrt 2 * Real.pi ^ 2 * s ^ 2 * w + 64 * Real.pi ^ 4 * u := rfl

@[simp, grind =]
theorem polyP5_apply (u v w : ℝ) (s : ℂ) :
    polyP5 u v w s = s ^ 4 * u + Real.sqrt 2 * s ^ 4 * v + Real.sqrt 2 * s ^ 4 * w -
      20 * Real.pi ^ 2 * s ^ 2 * u - 16 * Real.sqrt 2 * Real.pi ^ 2 * s ^ 2 * v -
      4 * Real.sqrt 2 * Real.pi ^ 2 * s ^ 2 * w + 64 * Real.pi ^ 4 * u := rfl

/-- `polyP5 u v w s` coincides with `lagrange5 (evenXi5 u v w) s`. -/
theorem polyP5_eq_lagrange5 (u v w : ℝ) (s : ℂ) :
    polyP5 u v w s = lagrange5 (evenXi5 u v w) s := by
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast sqrt2_sq
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast sqrt2_ne0
  rw [lagrange5_expand, polyP5_def]
  simp only [evenXi5_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Complex.ofReal_div]
  field_simp [hne]; ring_nf; simp [h2]; ring

/-- The inequality pair Eq. (31) (line 1921). -/
@[expose] def CondRealRooPol (u v w : ℝ) : Prop :=
  (5 * u + Real.sqrt 2 * (4 * v + w)) / u > 0 ∧
    (u + Real.sqrt 2 * v + Real.sqrt 2 * w) / u > 0

theorem condRealRooPol_def (u v w : ℝ) :
    CondRealRooPol u v w ↔
      (5 * u + Real.sqrt 2 * (4 * v + w)) / u > 0 ∧
        (u + Real.sqrt 2 * v + Real.sqrt 2 * w) / u > 0 := Iff.rfl

/-- The reduced `w = 1` case disjunction Eq. (32) (line 1926). -/
@[expose] def CondRealRooPol1 (u v : ℝ) : Prop :=
  (u < 0 ∧ v < (-u - Real.sqrt 2) / Real.sqrt 2) ∨
    (0 < u ∧ u < 3 * Real.sqrt 2 ∧ v > (-5 * u - Real.sqrt 2) / (4 * Real.sqrt 2)) ∨
    (u ≥ 3 * Real.sqrt 2 ∧ v > (-u - Real.sqrt 2) / Real.sqrt 2)

theorem condRealRooPol1_def (u v : ℝ) :
    CondRealRooPol1 u v ↔
      (u < 0 ∧ v < (-u - Real.sqrt 2) / Real.sqrt 2) ∨
        (0 < u ∧ u < 3 * Real.sqrt 2 ∧ v > (-5 * u - Real.sqrt 2) / (4 * Real.sqrt 2)) ∨
        (u ≥ 3 * Real.sqrt 2 ∧ v > (-u - Real.sqrt 2) / Real.sqrt 2) := Iff.rfl

/-- Reduced quadratic discriminant `9u² + 24√2 uv - 6√2 uw + 32v² + 16vw + 2w²` for
`polyP5 u v w`. -/
@[expose] def polyP5Disc (u v w : ℝ) : ℝ :=
  9 * u ^ 2 + 24 * Real.sqrt 2 * u * v - 6 * Real.sqrt 2 * u * w +
    32 * v ^ 2 + 16 * v * w + 2 * w ^ 2

/-- Definitional formula for `polyP5Disc`. -/
theorem polyP5Disc_def (u v w : ℝ) :
    polyP5Disc u v w =
      9 * u ^ 2 + 24 * Real.sqrt 2 * u * v - 6 * Real.sqrt 2 * u * w +
        32 * v ^ 2 + 16 * v * w + 2 * w ^ 2 := rfl

/-- `polyP5Disc u v w = (5u + √2(4v + w))² - 16 u (u + √2(v + w))`. -/
theorem polyP5Disc_eq_sq_sub (u v w : ℝ) :
    polyP5Disc u v w = (5 * u + Real.sqrt 2 * (4 * v + w)) ^ 2 -
      16 * u * (u + Real.sqrt 2 * (v + w)) := by
  rw [polyP5Disc_def]; ring_nf; rw [sqrt2_sq]; ring

/-- Factorization `polyP5Disc (√2 r² / 3) v 1 = 2 (4v + (r + 1)²)(4v + (r - 1)²)`. -/
theorem polyP5Disc_w_one_param (r v : ℝ) :
    polyP5Disc (Real.sqrt 2 * r ^ 2 / 3) v 1 =
      2 * (4 * v + (r + 1) ^ 2) * (4 * v + (r - 1) ^ 2) := by
  rw [polyP5Disc_def]; ring_nf; rw [sqrt2_sq]; ring

/-- For `u < 0`, `polyP5Disc u v 1 > 0` unconditionally for every `v : ℝ`. -/
theorem polyP5Disc_pos_of_u_neg {u : ℝ} (hu : u < 0) (v : ℝ) : 0 < polyP5Disc u v 1 := by
  have hsq : 32 * polyP5Disc u v 1 =
      (32 * v + 12 * Real.sqrt 2 * u + 8) ^ 2 + 384 * Real.sqrt 2 * (-u) := by
    rw [polyP5Disc_def]; ring_nf; rw [sqrt2_sq]; ring
  have hpos : 0 < 384 * Real.sqrt 2 * (-u) := by nlinarith [sqrt2_pos]
  nlinarith [sq_nonneg (32 * v + 12 * Real.sqrt 2 * u + 8)]

/-- At `w = 0`, `polyP5` factors out `(s² - 16π²)` and reduces to the `N = 1` type quadratic. -/
theorem polyP5_w_zero (u v : ℝ) (s : ℂ) :
    polyP5 u v 0 s =
      (s ^ 2 - 16 * (Real.pi : ℂ) ^ 2) *
        (((u : ℂ) + Real.sqrt 2 * v) * s ^ 2 - 4 * (Real.pi : ℂ) ^ 2 * u) := by
  rw [polyP5_def]; push_cast; ring

/-- At `w = 0` (`u ≠ 0`, `u + √2 v ≠ 0`), `polyP5 u v 0` has all complex roots real iff
`0 ≤ u * (u + √2 v)`. -/
theorem polyP5_w_zero_roots_real_iff {u v : ℝ} (hu : u ≠ 0) (huv : u + Real.sqrt 2 * v ≠ 0) :
    (∀ s : ℂ, polyP5 u v 0 s = 0 → s.im = 0) ↔ 0 ≤ u * (u + Real.sqrt 2 * v) := by
  have huvC : (u : ℂ) + Real.sqrt 2 * v ≠ 0 := by exact_mod_cast huv
  have hpi : 0 < 4 * Real.pi ^ 2 := by positivity
  have hdiv : (∀ s : ℂ,
      (((u : ℂ) + Real.sqrt 2 * v) * s ^ 2 - 4 * (Real.pi : ℂ) ^ 2 * u = 0 → s.im = 0)) ↔
      0 ≤ u * (u + Real.sqrt 2 * v) := by
    have hiff : ∀ s : ℂ,
        (((u : ℂ) + Real.sqrt 2 * v) * s ^ 2 - 4 * (Real.pi : ℂ) ^ 2 * u = 0 ↔
          s ^ 2 = ((4 * Real.pi ^ 2 * u / (u + Real.sqrt 2 * v) : ℝ) : ℂ)) := fun s ↦ by
      constructor
      · intro h; push_cast; rw [eq_div_iff huvC]; linear_combination h
      · intro h
        have h1 : s ^ 2 * ((u : ℂ) + Real.sqrt 2 * v) = 4 * (Real.pi : ℂ) ^ 2 * u := by
          rw [h]; push_cast; field_simp
        linear_combination h1
    simp_rw [hiff, complex_sq_eq_real_iff_nonneg]
    rw [show 4 * Real.pi ^ 2 * u / (u + Real.sqrt 2 * v) =
      4 * Real.pi ^ 2 * (u * (u + Real.sqrt 2 * v) / (u + Real.sqrt 2 * v) ^ 2) by field_simp,
      mul_nonneg_iff_of_pos_left hpi, div_nonneg_iff]
    exact ⟨fun h ↦ h.elim And.left fun ⟨_, h2⟩ ↦ absurd h2 (not_le.mpr (sq_pos_of_ne_zero huv)),
      fun h ↦ Or.inl ⟨h, sq_nonneg _⟩⟩
  rw [← hdiv]
  constructor
  · intro h s hs; exact h s (by rw [polyP5_w_zero, hs, mul_zero])
  · intro h s hs
    rw [polyP5_w_zero, mul_eq_zero] at hs
    rcases hs with h4 | hquad
    · have hs2 : s ^ 2 = ((16 * Real.pi ^ 2 : ℝ) : ℂ) := by push_cast; linear_combination h4
      exact complex_sq_eq_real_iff_nonneg.mpr (by positivity) s hs2
    · exact h s hquad

/-- Sharp biquadratic real-roots characterization (Eq. (31) plus `0 ≤ polyP5Disc`):
assuming `u ≠ 0` and `u + √2(v + w) ≠ 0`, `polyP5 u v w` has all complex roots on `ℝ` iff
`CondRealRooPol u v w ∧ 0 ≤ polyP5Disc u v w`. -/
theorem polyP5_roots_real_iff {u v w : ℝ} (hu : u ≠ 0) (hlead : u + Real.sqrt 2 * (v + w) ≠ 0) :
    (∀ s : ℂ, polyP5 u v w s = 0 → s.im = 0) ↔
      CondRealRooPol u v w ∧ 0 ≤ polyP5Disc u v w := by
  let A : ℝ := u + Real.sqrt 2 * (v + w)
  let B : ℝ := 5 * u + Real.sqrt 2 * (4 * v + w)
  let C : ℝ := 4 * u
  let D : ℝ := polyP5Disc u v w
  have hA_ne : A ≠ 0 := hlead
  have hAC : (A : ℂ) ≠ 0 := by exact_mod_cast hA_ne
  have hD_eq : D = B ^ 2 - 4 * A * C := by
    dsimp [D, B, A, C]; rw [polyP5Disc_eq_sq_sub u v w]; ring
  have hpi4_pos : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
  have hpi4 : (4 * (Real.pi : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hpi4_pos.ne'
  have hpoly_eq (s : ℂ) :
      polyP5 u v w s =
        16 * (Real.pi : ℂ) ^ 4 *
          ((A : ℂ) * (s ^ 2 / (4 * (Real.pi : ℂ) ^ 2)) ^ 2 -
            (B : ℂ) * (s ^ 2 / (4 * (Real.pi : ℂ) ^ 2)) + (C : ℂ)) := by
    rw [polyP5_def]; dsimp only [A, B, C]; push_cast; field_simp; ring
  have hroot_iff (s : ℂ) :
      polyP5 u v w s = 0 ↔
        (A : ℂ) * (s ^ 2 / (4 * (Real.pi : ℂ) ^ 2)) ^ 2 -
          (B : ℂ) * (s ^ 2 / (4 * (Real.pi : ℂ) ^ 2)) + (C : ℂ) = 0 := by
    rw [hpoly_eq, mul_eq_zero, or_iff_right (by
      exact_mod_cast (by positivity : (0 : ℝ) < 16 * Real.pi ^ 4).ne')]
  constructor
  · intro hreal
    have hD_nn : 0 ≤ D := by
      by_contra hD_lt; push Not at hD_lt
      have hneg : 0 < -D := neg_pos.mpr hD_lt
      let z : ℂ := ⟨B / (2 * A), Real.sqrt (-D) / (2 * |A|)⟩
      have hz_im : 0 < z.im := div_pos (Real.sqrt_pos.mpr hneg) (by positivity)
      have hz_quad : (A : ℂ) * z ^ 2 - (B : ℂ) * z + (C : ℂ) = 0 := by
        have hsqD : Real.sqrt (-D) ^ 2 = -D := Real.sq_sqrt hneg.le
        have hAsq : |A| ^ 2 = A ^ 2 := sq_abs A
        apply Complex.ext
        · simp only [z, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, sq, zero_mul, sub_zero, Complex.zero_re]
          field_simp [hA_ne, abs_ne_zero.mpr hA_ne]
          nlinarith [hsqD, hAsq, hD_eq, show D = polyP5Disc u v w from rfl]
        · simp only [z, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, sq, zero_mul, add_zero, Complex.zero_im]
          field_simp [hA_ne, abs_ne_zero.mpr hA_ne]; ring
      let x₀ : ℂ := 4 * (Real.pi : ℂ) ^ 2 * z
      have hx₀_im : 0 < x₀.im := by
        have hx₀_eq : x₀ = ((4 * Real.pi ^ 2 : ℝ) : ℂ) * z := by dsimp [x₀]; push_cast; ring
        rw [hx₀_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos hpi4_pos hz_im
      let r : ℝ := ‖x₀‖
      have hr : |x₀.re| ≤ r := Complex.abs_re_le_norm x₀
      have hrp : 0 ≤ (r + x₀.re) / 2 := by linarith [neg_le_abs x₀.re, le_abs_self x₀.re, hr]
      have hrm : 0 ≤ (r - x₀.re) / 2 := by linarith [neg_le_abs x₀.re, le_abs_self x₀.re, hr]
      let s₀ : ℂ := ⟨Real.sqrt ((r + x₀.re) / 2), Real.sqrt ((r - x₀.re) / 2)⟩
      have hs₀_sq : s₀ ^ 2 = x₀ := by
        have hns : r ^ 2 = x₀.re ^ 2 + x₀.im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
        have hprod : ((r + x₀.re) / 2) * ((r - x₀.re) / 2) = (x₀.im / 2) ^ 2 := by nlinarith [hns]
        apply Complex.ext
        · simp only [s₀, sq, Complex.mul_re]
          rw [← sq, ← sq, Real.sq_sqrt hrp, Real.sq_sqrt hrm]; ring
        · simp only [s₀, sq, Complex.mul_im]
          rw [mul_comm (Real.sqrt ((r - x₀.re) / 2)), ← two_mul, ← Real.sqrt_mul hrp, hprod,
            Real.sqrt_sq (by linarith)]; ring
      have hs₀_im : s₀.im ≠ 0 := fun him ↦ by
        have h0 : (s₀ ^ 2).im = 0 := by simp [sq, Complex.mul_im, him]
        rw [hs₀_sq] at h0; linarith
      have hs₀_root : polyP5 u v w s₀ = 0 := by
        rw [hroot_iff, show s₀ ^ 2 / (4 * (Real.pi : ℂ) ^ 2) = z by
          rw [hs₀_sq]; dsimp [x₀]; field_simp]
        exact hz_quad
      exact hs₀_im (hreal s₀ hs₀_root)
    let t1 : ℝ := (B + Real.sqrt D) / (2 * A)
    let t2 : ℝ := (B - Real.sqrt D) / (2 * A)
    have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_nn
    have ht1_quad : A * t1 ^ 2 - B * t1 + C = 0 := by
      dsimp [t1]; field_simp [hA_ne]; ring_nf; rw [hsqD, hD_eq]; ring
    have ht2_quad : A * t2 ^ 2 - B * t2 + C = 0 := by
      dsimp [t2]; field_simp [hA_ne]; ring_nf; rw [hsqD, hD_eq]; ring
    have ht_nn : ∀ t : ℝ, A * t ^ 2 - B * t + C = 0 → 0 ≤ t := fun t ht ↦ by
      have hsub : ∀ s : ℂ, s ^ 2 = ((4 * Real.pi ^ 2 * t : ℝ) : ℂ) → s.im = 0 := fun s hs ↦ by
        apply hreal s
        rw [hroot_iff, show s ^ 2 / (4 * (Real.pi : ℂ) ^ 2) = (t : ℂ) by
          rw [hs]; push_cast; field_simp]
        exact_mod_cast ht
      have h4 := complex_sq_eq_real_iff_nonneg.mp hsub
      exact nonneg_of_mul_nonneg_right h4 hpi4_pos
    have ht1_nn := ht_nn t1 ht1_quad
    have ht2_nn := ht_nn t2 ht2_quad
    have hprod : t1 * t2 = 4 * u / A := by
      dsimp [t1, t2]; field_simp [hA_ne]; ring_nf; rw [hsqD, hD_eq]; ring
    have hsum : t1 + t2 = B / A := by dsimp [t1, t2]; field_simp [hA_ne]; ring
    have hprod_ne : t1 * t2 ≠ 0 := by rw [hprod]; exact div_ne_zero (by positivity [hu]) hA_ne
    have ht1_pos : 0 < t1 := lt_of_le_of_ne ht1_nn (left_ne_zero_of_mul hprod_ne).symm
    have ht2_pos : 0 < t2 := lt_of_le_of_ne ht2_nn (right_ne_zero_of_mul hprod_ne).symm
    have hprod_pos : 0 < 4 * u / A := hprod ▸ mul_pos ht1_pos ht2_pos
    have huA_pos : 0 < u / A := by rw [show u / A = (4 * u / A) / 4 by ring]; linarith
    have hAu_pos : 0 < A / u := by rw [← one_div_div]; exact one_div_pos.mpr huA_pos
    have hBA_pos : 0 < B / A := hsum ▸ add_pos ht1_pos ht2_pos
    have hBu_pos : 0 < B / u := by
      rw [show B / u = (B / A) * (A / u) by field_simp [hA_ne, hu]]
      exact mul_pos hBA_pos hAu_pos
    have hAu_eq : (u + Real.sqrt 2 * v + Real.sqrt 2 * w) / u = A / u := by dsimp [A]; ring
    exact ⟨⟨hBu_pos, hAu_eq ▸ hAu_pos⟩, hD_nn⟩
  · rintro ⟨⟨hBu, hAu⟩, hD_nn⟩ s hs
    rw [hroot_iff] at hs
    let t : ℂ := s ^ 2 / (4 * (Real.pi : ℂ) ^ 2)
    have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_nn
    have hcomp : (2 * (A : ℂ) * t - (B : ℂ)) ^ 2 = ((Real.sqrt D : ℝ) : ℂ) ^ 2 := by
      have hs' : (A : ℂ) * s ^ 4 - 4 * (Real.pi : ℂ) ^ 2 * (B : ℂ) * s ^ 2 +
          16 * (Real.pi : ℂ) ^ 4 * (C : ℂ) = 0 := by
        field_simp [hpi4] at hs; linear_combination hs
      rw [← Complex.ofReal_pow, hsqD, hD_eq]
      dsimp [t]; push_cast; field_simp [hpi4]; linear_combination 4 * (A : ℂ) * hs'
    have hprod : ((B + Real.sqrt D) / (2 * A)) * ((B - Real.sqrt D) / (2 * A)) = 4 * u / A := by
      field_simp [hA_ne]; ring_nf; rw [hsqD, hD_eq]; ring
    have hsum : (B + Real.sqrt D) / (2 * A) + (B - Real.sqrt D) / (2 * A) = B / A := by
      field_simp [hA_ne]; ring
    have hAu_pos : 0 < A / u := by
      rw [show A = u + Real.sqrt 2 * v + Real.sqrt 2 * w by dsimp [A]; ring]; exact hAu
    have huA_pos : 0 < u / A := by rw [← one_div_div]; exact one_div_pos.mpr hAu_pos
    have hprod_pos : 0 < 4 * u / A := by
      rw [show 4 * u / A = 4 * (u / A) by ring]; positivity
    have hBA_pos : 0 < B / A := by
      rw [show B / A = (B / u) / (A / u) by field_simp [hA_ne, hu]]
      exact div_pos hBu hAu_pos
    have ht1_pos : 0 < (B + Real.sqrt D) / (2 * A) := by
      by_contra hle; push Not at hle; nlinarith [hprod, hsum]
    have ht2_pos : 0 < (B - Real.sqrt D) / (2 * A) := by
      by_contra hle; push Not at hle; nlinarith [hprod, hsum]
    have hfact : (2 * (A : ℂ) * t - (B : ℂ) - (Real.sqrt D : ℂ)) *
        (2 * (A : ℂ) * t - (B : ℂ) + (Real.sqrt D : ℂ)) = 0 := by
      linear_combination hcomp
    rcases mul_eq_zero.mp hfact with h1 | h2
    · have ht_eq : t = (((B + Real.sqrt D) / (2 * A) : ℝ) : ℂ) := by
        push_cast; rw [eq_div_iff (mul_ne_zero two_ne_zero hAC)]; linear_combination h1
      have hs2 : s ^ 2 = ((4 * Real.pi ^ 2 * ((B + Real.sqrt D) / (2 * A)) : ℝ) : ℂ) := by
        dsimp [t] at ht_eq; push_cast at ht_eq ⊢; rw [← ht_eq]; field_simp
      exact complex_sq_eq_real_iff_nonneg.mpr (by positivity) s hs2
    · have ht_eq : t = (((B - Real.sqrt D) / (2 * A) : ℝ) : ℂ) := by
        push_cast; rw [eq_div_iff (mul_ne_zero two_ne_zero hAC)]; linear_combination h2
      have hs2 : s ^ 2 = ((4 * Real.pi ^ 2 * ((B - Real.sqrt D) / (2 * A)) : ℝ) : ℂ) := by
        dsimp [t] at ht_eq; push_cast at ht_eq ⊢; rw [← ht_eq]; field_simp
      exact complex_sq_eq_real_iff_nonneg.mpr (by positivity) s hs2

/-- Exact equivalence between Eq. (31) at `w = 1` and the case disjunction
Eq. (32) (`CondRealRooPol u v 1 ↔ CondRealRooPol1 u v`). -/
theorem condRealRooPol_w_one_iff (u v : ℝ) : CondRealRooPol u v 1 ↔ CondRealRooPol1 u v := by
  have hs0 := sqrt2_ne0
  have hsp := sqrt2_pos
  rw [condRealRooPol_def, condRealRooPol1_def]
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hdiff : (-5 * u - Real.sqrt 2) / (4 * Real.sqrt 2) -
        (-u - Real.sqrt 2) / Real.sqrt 2 = (3 * Real.sqrt 2 - u) / (4 * Real.sqrt 2) := by
      field_simp; ring
    have hdiff_pos : 0 < (3 * Real.sqrt 2 - u) / (4 * Real.sqrt 2) :=
      div_pos (by linarith) (by positivity)
    constructor
    · rintro ⟨_, h2⟩
      left; refine ⟨hu, ?_⟩
      rw [gt_iff_lt, div_pos_iff] at h2
      have hneg : u + Real.sqrt 2 * v + Real.sqrt 2 * 1 < 0 := by
        rcases h2 with ⟨_, hpos⟩ | ⟨hneg, _⟩
        · exact absurd hpos hu.not_gt
        · exact hneg
      rw [lt_div_iff₀ hsp]; linarith
    · rintro (⟨_, hv⟩ | ⟨h0, _⟩ | ⟨h3, _⟩)
      · have hlt1 : v < (-u - Real.sqrt 2) / Real.sqrt 2 := hv
        have hlt2 : v < (-5 * u - Real.sqrt 2) / (4 * Real.sqrt 2) := by linarith
        refine ⟨div_pos_of_neg_of_neg ?_ hu, div_pos_of_neg_of_neg ?_ hu⟩
        · rw [lt_div_iff₀ (by positivity)] at hlt2; linarith
        · rw [lt_div_iff₀ hsp] at hlt1; linarith
      · linarith
      · linarith [sqrt2_pos]
  · simp
  · constructor
    · rintro ⟨h1, h2⟩
      rw [gt_iff_lt, div_pos_iff_of_pos_right hu] at h1 h2
      by_cases h3 : u < 3 * Real.sqrt 2
      · right; left; refine ⟨hu, h3, ?_⟩
        rw [gt_iff_lt, div_lt_iff₀ (by positivity)]; linarith
      · right; right; refine ⟨le_of_not_gt h3, ?_⟩
        rw [gt_iff_lt, div_lt_iff₀ hsp]; linarith
    · rintro (⟨h0, _⟩ | ⟨_, h3, hv⟩ | ⟨h3, hv⟩)
      · linarith
      · have h1 : 5 * u + Real.sqrt 2 * (4 * v + 1) > 0 := by
          rw [gt_iff_lt, div_lt_iff₀ (by positivity)] at hv; linarith
        have h2 : u + Real.sqrt 2 * v + Real.sqrt 2 * 1 > 0 := by linarith [h3]
        exact ⟨div_pos h1 hu, div_pos h2 hu⟩
      · have h2 : u + Real.sqrt 2 * v + Real.sqrt 2 * 1 > 0 := by
          rw [gt_iff_lt, div_lt_iff₀ hsp] at hv; linarith
        have h1 : 5 * u + Real.sqrt 2 * (4 * v + 1) > 0 := by linarith
        exact ⟨div_pos h1 hu, div_pos h2 hu⟩

/-- Any `(u, v)` satisfying `CondRealRooPol1 u v` has `u ≠ 0` and `u + √2(v + 1) ≠ 0`. -/
theorem condRealRooPol1_ne_zero {u v : ℝ} (h : CondRealRooPol1 u v) :
    u ≠ 0 ∧ u + Real.sqrt 2 * (v + 1) ≠ 0 := by
  have h1 := (condRealRooPol_w_one_iff u v).mpr h
  rcases (condRealRooPol_def u v 1).mp h1 with ⟨_, h2⟩
  have hu : u ≠ 0 := fun hu0 ↦ by simp [hu0] at h2
  have hlead : u + Real.sqrt 2 * (v + 1) ≠ 0 := fun h0 ↦ by
    rw [show u + Real.sqrt 2 * v + Real.sqrt 2 * 1 = u + Real.sqrt 2 * (v + 1) by ring, h0,
      zero_div] at h2
    linarith
  exact ⟨hu, hlead⟩

/-! ### 2. Boundary curves and figure comparisons (`above.pdf`, `above2.pdf`) -/

/-- Lower discriminant boundary curve `f_-(u) = (-3√2 u - 2)/8 - √(3√2 u)/(2√2)` (line 1963). -/
@[expose] def fEvenMinus (u : ℝ) : ℝ :=
  (-3 * Real.sqrt 2 * u - 2) / 8 - Real.sqrt (3 * Real.sqrt 2 * u) / (2 * Real.sqrt 2)

/-- Upper discriminant boundary curve `f_+(u) = (-3√2 u - 2)/8 + √(3√2 u)/(2√2)` (line 1955). -/
@[expose] def fEvenPlus (u : ℝ) : ℝ :=
  (-3 * Real.sqrt 2 * u - 2) / 8 + Real.sqrt (3 * Real.sqrt 2 * u) / (2 * Real.sqrt 2)

theorem fEvenMinus_def (u : ℝ) :
    fEvenMinus u =
      (-3 * Real.sqrt 2 * u - 2) / 8 - Real.sqrt (3 * Real.sqrt 2 * u) / (2 * Real.sqrt 2) := rfl

theorem fEvenPlus_def (u : ℝ) :
    fEvenPlus u =
      (-3 * Real.sqrt 2 * u - 2) / 8 + Real.sqrt (3 * Real.sqrt 2 * u) / (2 * Real.sqrt 2) := rfl

/-- `fEvenPlus u` agrees with the paper's `rpow` formula (line 1955). -/
theorem fEvenPlus_eq_rpow (u : ℝ) :
    fEvenPlus u = (-3 * Real.sqrt 2 * u - 2) / 8 +
      Real.sqrt 3 * Real.sqrt u / (2 * (2 : ℝ) ^ ((1 : ℝ) / 4)) := by
  rw [fEvenPlus_def]; congr 1
  have h14 : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 4) := by positivity
  have hs3 : Real.sqrt (3 * Real.sqrt 2 * u) =
      Real.sqrt 3 * Real.sqrt (Real.sqrt 2) * Real.sqrt u := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
  have hpow : Real.sqrt (Real.sqrt 2) * (2 : ℝ) ^ ((1 : ℝ) / 4) = Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num)]
    norm_num
  rw [hs3, div_eq_div_iff (by positivity) (by positivity)]
  calc Real.sqrt 3 * Real.sqrt (Real.sqrt 2) * Real.sqrt u * (2 * (2 : ℝ) ^ ((1 : ℝ) / 4))
      = 2 * Real.sqrt 3 * Real.sqrt u * (Real.sqrt (Real.sqrt 2) * (2 : ℝ) ^ ((1 : ℝ) / 4)) := by
        ring
    _ = Real.sqrt 3 * Real.sqrt u * (2 * Real.sqrt 2) := by rw [hpow]; ring

/-- Parametric evaluation `fEvenMinus (√2 r² / 3) = -(r + 1)² / 4` for `0 ≤ r`. -/
theorem fEvenMinus_param {r : ℝ} (hr : 0 ≤ r) :
    fEvenMinus (Real.sqrt 2 * r ^ 2 / 3) = -(r + 1) ^ 2 / 4 := by
  have hs0 := sqrt2_ne0
  have hs2 := sqrt2_sq
  have harg : 3 * Real.sqrt 2 * (Real.sqrt 2 * r ^ 2 / 3) = 2 * r ^ 2 := by
    ring_nf; rw [hs2]; ring
  have hsq : Real.sqrt (2 * r ^ 2) = Real.sqrt 2 * r := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hr]
  rw [fEvenMinus_def, harg, hsq]
  field_simp; ring_nf; rw [hs2]; ring

/-- Parametric evaluation `fEvenPlus (√2 r² / 3) = -(r - 1)² / 4` for `0 ≤ r`. -/
theorem fEvenPlus_param {r : ℝ} (hr : 0 ≤ r) :
    fEvenPlus (Real.sqrt 2 * r ^ 2 / 3) = -(r - 1) ^ 2 / 4 := by
  have hs0 := sqrt2_ne0
  have hs2 := sqrt2_sq
  have harg : 3 * Real.sqrt 2 * (Real.sqrt 2 * r ^ 2 / 3) = 2 * r ^ 2 := by
    ring_nf; rw [hs2]; ring
  have hsq : Real.sqrt (2 * r ^ 2) = Real.sqrt 2 * r := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hr]
  rw [fEvenPlus_def, harg, hsq]
  field_simp; ring_nf; rw [hs2]; ring

/-- On `0 ≤ u`, `fEvenPlus u` lies strictly above `-5u/(4√2) - 1/4` for `u > 0` (`above.pdf`). -/
theorem above_comparison {u : ℝ} (hu : 0 < u) :
    -5 * u / (4 * Real.sqrt 2) - 1 / 4 < fEvenPlus u := by
  let r : ℝ := Real.sqrt (3 * u / Real.sqrt 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos (by linarith) sqrt2_pos)
  have hu_eq : u = Real.sqrt 2 * r ^ 2 / 3 := by
    rw [Real.sq_sqrt (div_pos (by linarith) sqrt2_pos).le]; field_simp [sqrt2_ne0]
  rw [hu_eq, fEvenPlus_param hr.le]
  have hs0 := sqrt2_ne0; have hs2 := sqrt2_sq
  have hdiff : -(r - 1) ^ 2 / 4 - (-5 * (Real.sqrt 2 * r ^ 2 / 3) / (4 * Real.sqrt 2) - 1 / 4) =
      r * (r + 3) / 6 := by
    field_simp; ring
  have hpos : 0 < r * (r + 3) / 6 := by positivity
  linarith

/-- On `0 ≤ u`, `fEvenPlus u` lies strictly above `-1 - u / √2` (`above2.pdf`). -/
theorem above2_comparison {u : ℝ} (hu : 0 ≤ u) :
    -1 - u / Real.sqrt 2 < fEvenPlus u := by
  let r : ℝ := Real.sqrt (3 * u / Real.sqrt 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hu_eq : u = Real.sqrt 2 * r ^ 2 / 3 := by
    rw [Real.sq_sqrt (div_nonneg (by linarith) sqrt2_pos.le)]; field_simp [sqrt2_ne0]
  rw [hu_eq, fEvenPlus_param hr]
  have hs0 := sqrt2_ne0
  have hdiff : -(r - 1) ^ 2 / 4 - (-1 - Real.sqrt 2 * r ^ 2 / 3 / Real.sqrt 2) =
      (r + 3) ^ 2 / 12 := by
    field_simp; ring
  have hpos : 0 < (r + 3) ^ 2 / 12 := by positivity
  linarith

/-- For `0 ≤ u` with `u ≠ 3 √2`, `-1 - u / √2 < fEvenMinus u`, and at `u = 3 √2` both equal `-4`. -/
theorem line_lt_fEvenMinus {u : ℝ} (hu : 0 ≤ u) (hne : u ≠ 3 * Real.sqrt 2) :
    -1 - u / Real.sqrt 2 < fEvenMinus u := by
  let r : ℝ := Real.sqrt (3 * u / Real.sqrt 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hu_eq : u = Real.sqrt 2 * r ^ 2 / 3 := by
    rw [Real.sq_sqrt (div_nonneg (by linarith) sqrt2_pos.le)]; field_simp [sqrt2_ne0]
  have hr3 : r ≠ 3 := fun h3 ↦ hne (by rw [hu_eq, h3]; ring)
  rw [hu_eq, fEvenMinus_param hr]
  have hs0 := sqrt2_ne0
  have hdiff : -(r + 1) ^ 2 / 4 - (-1 - Real.sqrt 2 * r ^ 2 / 3 / Real.sqrt 2) =
      (r - 3) ^ 2 / 12 := by
    field_simp; ring
  have hpos : 0 < (r - 3) ^ 2 / 12 :=
    div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hr3)) (by norm_num)
  linarith

/-- `fEvenMinus (3 * √2) = -4`. -/
theorem fEvenMinus_at_three_sqrt2 : fEvenMinus (3 * Real.sqrt 2) = -4 := by
  have h := fEvenMinus_param (r := 3) (by norm_num)
  rwa [show Real.sqrt 2 * (3 : ℝ) ^ 2 / 3 = 3 * Real.sqrt 2 by ring,
    show -((3 : ℝ) + 1) ^ 2 / 4 = -4 by norm_num] at h

end Papers.arxiv_2511_23257.AppendixB
end
