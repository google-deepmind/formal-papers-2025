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

public import Papers.arxiv_2506_18395.ErrorTermEstimates
public import Papers.arxiv_2506_18395.TermC3Estimates

import PaperLib.Analysis.MellinTransform.Convolution
import PaperLib.Analysis.MellinTransform.Plancherel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Main Asymptotic Theorems, Secondary Main Term, and Eq. (3.5) Refutation

This module proves the main results of Hong and Zheng's paper *The second moment of Ramanujan sums*
(`arXiv:2506.18395v3`): Theorem 1.2 (both the `x ≤ y ≤ x²` and `x² ≤ y` regimes), the `y = x²`
secondary main term asymptotic with error `O(x^{5/2 + ε})`, the specialization to smooth cutoff
families `W_U` with `O(1 / U)` main-term constants, non-vacuity and non-degeneracy witnesses, and
the unconditional refutation of eq. (3.5) at `y = x²`.

## Main declarations

- `Papers.arxiv_2506_18395.theorem_1_2_part1_of_rh`,
  `Papers.arxiv_2506_18395.theorem_1_2_part2_of_rh`,
  `Papers.arxiv_2506_18395.theorem_1_2_of_rh`: Theorem 1.2 under `RiemannHypothesis`, generalizing
  `c₂ ∈ (1, 2)` to arbitrary `c₂ : ℝ` and `x < y` to `1 ≤ x ≤ y`.
- `Papers.arxiv_2506_18395.smoothedSecondMoment_x_sq_eq_of_rh`,
  `Papers.arxiv_2506_18395.smoothedSecondMoment_x_sq_eq_factored_of_rh`: the `y = x²` asymptotic
  retaining the secondary main term `termC3Res` of order `x⁴` up to `O(x^{5/2 + ε})`.
- `Papers.arxiv_2506_18395.theorem_1_2_cutoff_family_of_rh`,
  `Papers.arxiv_2506_18395.theorem_1_2_nonvacuity_of_rh`: specialization to the smooth cutoff
  family `W_U` approximating `1_{(0, 1)}` (`O(1 / U)` main-term errors) and explicit
  non-degeneracy of the main term.
- `Papers.arxiv_2506_18395.exists_smoothWeight_not_termC3_eq_3_5`: unconditional witness under
  standard Lean axioms showing that eq. (3.5) fails at `y = x²` for `0 < ε < 1 / 2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.18395v3`):
- Section 1 (`Introduction`): Theorem 1.2 (`\label{y<x^2}`, `\label{y>x^2}`), the `y = x²`
  secondary main term asymptotic with error `x^{5/2 + ε}`, and the `W_U` cutoff family.
- Section 3.3 (`\label{discussion}`): Case 1 secondary term, valid eq. `\eqref{eq:C_3}`
  (eq. (3.4), `main.tex:324`), and refutation of eq. `\eqref{C3}` (eq. (3.5),
  `main.tex:374-381`, branch `line 377`) at `y = x²`.
- Section 4 (`Conclusion`): assembly of `termC1`–`termC4` and `termR` estimates.

## Formalization notes

- In Section 3.3 of `arXiv:2506.18395v3` (Case 2 at `main.tex:354-361` and eq. `\eqref{C3}` /
  eq. (3.5) at `main.tex:374-381`, branch `line 377`; note that eq. (3.4) in v3 is the valid
  `\eqref{eq:C_3}` at `main.tex:324`), the paper claims
  `C₃ ≪ y^{3/2 - ε} x^{1 + ε} + y^{1/2 + ε} x^{3/2 + ε}` for `x < y ≤ x²`, miscomputing
  `x^{1 + 2ε}` as `x^{1 + ε}` and omitting the Case 1 secondary term `∼ c₀ x⁴` at `y = x²`.
  `exists_smoothWeight_not_termC3_eq_3_5` constructs an explicit normalized smooth weight
  `W` supported in `(0, 1)` for which eq. (3.5) fails at `y = x²` for all `1 < c₁ < c₂` and
  `0 < ε < 1 / 2`.
- In `## Source correspondence`: `theorem_1_2_part1_of_rh` and `theorem_1_2_of_rh` prove the
  sharper `O(y^{-1/2 + ε} x^{7/2 - ε})` error bound (from `termC4_estimate_of_rh`, matching
  `arXiv:2506.18395v2`), which implies compiled `arXiv:2506.18395v3`'s `O(y^ε x^{3 - ε})`
  bound (`main.tex:140`) for `1 ≤ x ≤ y` (also proved directly as `theorem_1_2_part1_v3_of_rh`
  and `theorem_1_2_v3_of_rh` in `Theorem13.lean`).
-/

public section

open Complex Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2506_18395

/-! ### Exponent comparison helpers for `1 ≤ x ≤ y ≤ x²` and `1 ≤ x, x² ≤ y` -/

section ExponentHelpers

private lemma rpow_mul_rpow_le_of_le {x y a b c d : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hac : a ≤ c) (hbd : b ≤ d) :
    y ^ a * x ^ b ≤ y ^ c * x ^ d :=
  mul_le_mul (Real.rpow_le_rpow_of_exponent_le hy hac) (Real.rpow_le_rpow_of_exponent_le hx hbd)
    (Real.rpow_nonneg (by linarith) b) (Real.rpow_nonneg (by linarith) c)

private lemma rpow_mul_rpow_le_of_sq {x y a b c d : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hyx2 : y ≤ x ^ 2) (hca : c ≤ a) (hexp : 2 * (a - c) ≤ d - b) :
    y ^ a * x ^ b ≤ y ^ c * x ^ d := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hac : 0 ≤ a - c := sub_nonneg.mpr hca
  have hy_pow : y ^ (a - c) ≤ x ^ (2 * (a - c)) := by
    calc y ^ (a - c) ≤ (x ^ 2) ^ (a - c) := Real.rpow_le_rpow hy0.le hyx2 hac
      _ = x ^ (2 * (a - c)) := by
          rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le]; norm_cast
  have hx_pow : x ^ (2 * (a - c)) ≤ x ^ (d - b) := Real.rpow_le_rpow_of_exponent_le hx hexp
  have hy_split : y ^ a = y ^ c * y ^ (a - c) := by
    rw [← Real.rpow_add hy0]; congr 1; ring
  have hx_split : x ^ d = x ^ b * x ^ (d - b) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  rw [hy_split, hx_split]
  calc y ^ c * y ^ (a - c) * x ^ b
      = y ^ c * x ^ b * y ^ (a - c) := by ring
    _ ≤ y ^ c * x ^ b * x ^ (d - b) :=
        mul_le_mul_of_nonneg_left (hy_pow.trans hx_pow)
          (mul_nonneg (Real.rpow_nonneg hy0.le c) (Real.rpow_nonneg hx0.le b))
    _ = y ^ c * (x ^ b * x ^ (d - b)) := by ring

private lemma rpow_mul_rpow_le_of_x_le_y {x y a b c d : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y)
    (hac : a ≤ c) (hexp : b - d ≤ c - a) :
    y ^ a * x ^ b ≤ y ^ c * x ^ d := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := hx.trans hxy
  rcases le_or_gt b d with hbd | hdb
  · exact rpow_mul_rpow_le_of_le hx hy1 hac hbd
  · have hbd_nn : 0 ≤ b - d := sub_nonneg.mpr hdb.le
    have hx_pow : x ^ (b - d) ≤ y ^ (b - d) := Real.rpow_le_rpow hx0.le hxy hbd_nn
    have hy_pow : y ^ (b - d) ≤ y ^ (c - a) := Real.rpow_le_rpow_of_exponent_le hy1 hexp
    have hy_split : y ^ c = y ^ a * y ^ (c - a) := by
      rw [← Real.rpow_add hy0]; congr 1; ring
    have hx_split : x ^ b = x ^ d * x ^ (b - d) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    rw [hy_split, hx_split]
    calc y ^ a * (x ^ d * x ^ (b - d))
        = y ^ a * x ^ d * x ^ (b - d) := by ring
      _ ≤ y ^ a * x ^ d * y ^ (c - a) :=
          mul_le_mul_of_nonneg_left (hx_pow.trans hy_pow)
            (mul_nonneg (Real.rpow_nonneg hy0.le a) (Real.rpow_nonneg hx0.le d))
      _ = y ^ a * y ^ (c - a) * x ^ d := by ring

private lemma rpow_mul_rpow_le_of_x_sq_le {x y a b c d : ℝ} (hx : 1 ≤ x) (hx2y : x ^ 2 ≤ y)
    (hac : a ≤ c) (hexp : b - d ≤ 2 * (c - a)) :
    y ^ a * x ^ b ≤ y ^ c * x ^ d := by
  have hx0 : 0 < x := by linarith
  have hy1 : 1 ≤ y := (one_le_pow₀ hx).trans hx2y
  have hy0 : 0 < y := by linarith
  rcases le_or_gt b d with hbd | _hdb
  · exact rpow_mul_rpow_le_of_le hx hy1 hac hbd
  · have hca : 0 ≤ c - a := sub_nonneg.mpr hac
    have hx_pow : x ^ (b - d) ≤ x ^ (2 * (c - a)) := Real.rpow_le_rpow_of_exponent_le hx hexp
    have hy_pow : x ^ (2 * (c - a)) ≤ y ^ (c - a) := by
      calc x ^ (2 * (c - a)) = (x ^ 2) ^ (c - a) := by
            rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le]; norm_cast
        _ ≤ y ^ (c - a) := Real.rpow_le_rpow (sq_nonneg x) hx2y hca
    have hy_split : y ^ c = y ^ a * y ^ (c - a) := by
      rw [← Real.rpow_add hy0]; congr 1; ring
    have hx_split : x ^ b = x ^ d * x ^ (b - d) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    rw [hy_split, hx_split]
    calc y ^ a * (x ^ d * x ^ (b - d))
        = y ^ a * x ^ d * x ^ (b - d) := by ring
      _ ≤ y ^ a * x ^ d * y ^ (c - a) :=
          mul_le_mul_of_nonneg_left (hx_pow.trans hy_pow)
            (mul_nonneg (Real.rpow_nonneg hy0.le a) (Real.rpow_nonneg hx0.le d))
      _ = y ^ a * y ^ (c - a) * x ^ d := by ring

private lemma sum_five_terms_norm_le {M₁ M₂ M₃ M₄ M₅ S : ℝ} {C₁ C₂ C₃ C₄ C₅ : ℝ}
    (h1 : M₁ ≤ C₁ * S) (h2 : M₂ ≤ C₂ * S) (h3 : M₃ ≤ C₃ * S)
    (h4 : M₄ ≤ C₄ * S) (h5 : M₅ ≤ C₅ * S) :
    M₁ + M₂ + M₃ + M₄ + M₅ ≤ (C₁ + C₂ + C₃ + C₄ + C₅) * S := by
  linarith

private lemma norm_sub_five_split (A T₁ T₂ T₃ T₄ T₅ M : ℂ) (h : A = T₁ + T₂ + T₃ + T₄ + T₅) :
    ‖A - M‖ ≤ ‖T₁ - M‖ + ‖T₂‖ + ‖T₃‖ + ‖T₄‖ + ‖T₅‖ := by
  rw [h, show T₁ + T₂ + T₃ + T₄ + T₅ - M = (T₁ - M) + T₂ + T₃ + T₄ + T₅ by ring]
  calc ‖(T₁ - M) + T₂ + T₃ + T₄ + T₅‖
      ≤ ‖(T₁ - M) + T₂ + T₃ + T₄‖ + ‖T₅‖ := norm_add_le _ _
    _ ≤ ‖(T₁ - M) + T₂ + T₃‖ + ‖T₄‖ + ‖T₅‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖(T₁ - M) + T₂‖ + ‖T₃‖ + ‖T₄‖ + ‖T₅‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖T₁ - M‖ + ‖T₂‖ + ‖T₃‖ + ‖T₄‖ + ‖T₅‖ := by gcongr; exact norm_add_le _ _

end ExponentHelpers

/-! ### Main Theorem 1.2 (Parts 1 and 2) and the `y = x²` secondary main term -/

section MainTheorems

private lemma smoothedSecondMoment_split_and_bounds (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 8)
    (c₂ : ℝ) :
    ∃ c₁ c₂' K₁ K₂ K₄ K₅ : ℝ,
      1 < c₁ ∧ c₁ < 3 / 2 - ε₀ / 2 ∧ c₁ < c₂' ∧
      0 < K₁ ∧ 0 < K₂ ∧ 0 < K₄ ∧ 0 < K₅ ∧
      (∀ x y : ℝ, 1 ≤ x → 0 < y →
        smoothedSecondMoment W x y =
          termC1 W x y c₁ c₂' + termC2 W x y c₁ c₂' + termC3 W x y c₁ c₂' +
            termC4 W x y c₁ c₂' + termR W x y c₁ c₂' (3 / 4)) ∧
      (∀ x y : ℝ, 1 ≤ x → 0 < y →
        ‖termC1 W x y c₁ c₂' - ((y * x ^ 2 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
            verticalIntegral (fun s ↦ mellinW W (2 - s) * mellinW W s) c₂‖ ≤
          K₁ * y * x ^ (1 / 2 + ε₀)) ∧
      (∀ x y : ℝ, 0 < x → 0 < y →
        ‖termC2 W x y c₁ c₂'‖ ≤ K₂ * y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2)) ∧
      (∀ x y : ℝ, 0 < x → 0 < y →
        ‖termC4 W x y c₁ c₂'‖ ≤ K₄ * y ^ (-1 / 2 + ε₀) * x ^ (7 / 2 - ε₀)) ∧
      (∀ x y : ℝ, 0 < x → 0 < y →
        ‖termR W x y c₁ c₂' (3 / 4)‖ ≤ K₅ * y ^ (3 / 4 : ℝ) * x ^ (1 + ε₀)) := by
  let c₁ : ℝ := 1 + ε₀ / 8
  let c₂' : ℝ := 1 + ε₀ / 4
  have hc₁ : 1 < c₁ := by dsimp only [c₁]; linarith
  have hc₂' : 1 < c₂' := by dsimp only [c₂']; linarith
  have hne : c₁ ≠ c₂' := by dsimp only [c₁, c₂']; linarith
  have hsum : c₁ + c₂' < 3 := by dsimp only [c₁, c₂']; linarith
  have hdiff : |c₁ - c₂'| < 1 := by
    rw [show c₁ - c₂' = -(ε₀ / 8) by dsimp only [c₁, c₂']; ring, abs_neg,
      abs_of_pos (by positivity)]
    linarith
  have hc₁_hi : c₁ < 3 / 2 - ε₀ / 2 := by dsimp only [c₁]; linarith
  have hc₁₂ : c₁ < c₂' := by dsimp only [c₁, c₂']; linarith
  obtain ⟨K₁, hK₁, hb₁⟩ := termC1_estimate_of_rh hRH hW_diff hW_supp hW_pos hε₀ (by linarith) hc₁
    (c₂ := c₂') (by linarith) (by dsimp only [c₁, c₂']; linarith) c₂
  obtain ⟨K₂, hK₂, hb₂⟩ := termC2_estimate_of_rh hRH hW_diff hW_supp hW_pos hε₀ hc₁
    (c₂ := c₂') hc₁₂ (by dsimp only [c₂']; linarith)
  obtain ⟨K₄, hK₄, hb₄⟩ := termC4_estimate_of_rh hRH hW_diff hW_supp hW_pos hε₀ hc₁
    (by dsimp only [c₁]; linarith) hc₂' (by dsimp only [c₂']; linarith) hsum
  obtain ⟨K₅, hK₅, hb₅⟩ := termR_estimate_of_rh hRH hW_diff hW_supp hW_pos hε₀ (by linarith)
    hc₁ hc₂' (by dsimp only [c₁, c₂']; linarith)
  refine ⟨c₁, c₂', K₁, K₂, K₄, K₅, hc₁, hc₁_hi, hc₁₂, hK₁, hK₂, hK₄, hK₅, fun x y hx hy ↦ ?_,
    hb₁, hb₂, hb₄, hb₅⟩
  exact smoothedSecondMoment_eq_sum_terms_of_rh hRH (by linarith) hy hc₁ hc₂' hne hsum hdiff
    (c₃' := 3 / 4) (by norm_num) (by dsimp only [c₁]; linarith) (by dsimp only [c₂']; linarith)
    (by dsimp only [c₁, c₂']; linarith) (by dsimp only [c₁, c₂']; linarith) hW_diff hW_supp hW_pos

/-- **First asymptotic regime (`1 ≤ x ≤ y ≤ x²`)**: assuming `RiemannHypothesis`, for any `ε > 0`,
`c₂ : ℝ`, and smooth compactly supported weight `W` inside `(0, ∞)`,
`smoothedSecondMoment W x y = (y x² / ζ(2)) Ŵ(1) (2πi)⁻¹ ∫_{(c₂)} Ŵ(2 - s₂) Ŵ(s₂) ds₂`
up to `O(y^{-1/2 + ε} x^{7/2 - ε} + y^{3/2 - ε} x^{1 + 2ε})`. -/
theorem theorem_1_2_part1_of_rh (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε : ℝ} (hε : 0 < ε) (c₂ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x ^ 2 →
      ‖smoothedSecondMoment W x y -
        ((y * x ^ 2 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
          verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂‖ ≤
        C * (y ^ (-1 / 2 + ε) * x ^ (7 / 2 - ε) + y ^ (3 / 2 - ε) * x ^ (1 + 2 * ε)) := by
  let ε₀ : ℝ := min (ε / 2) (1 / 8)
  have hε₀ : 0 < ε₀ := lt_min (half_pos hε) (by norm_num)
  have hε₀_half : ε₀ ≤ ε / 2 := min_le_left _ _
  obtain ⟨c₁, c₂', K₁, K₂, K₄, K₅, hc₁, hc₁_hi, hc₁₂, hK₁, hK₂, hK₄, hK₅, hsplit,
    hb₁, hb₂, hb₄, hb₅⟩ :=
    smoothedSecondMoment_split_and_bounds hRH hW_diff hW_supp hW_pos hε₀ (min_le_right _ _) c₂
  obtain ⟨K₃, hK₃, hb₃⟩ := termC3_estimate_lt_x_sq_of_rh hRH hW_diff hW_supp hW_pos hε₀ hc₁ hc₁_hi
    hc₁₂
  refine ⟨K₁ + K₂ + 2 * K₃ + K₄ + K₅, by positivity, fun x y hx hxy hyx2 ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hy1 : 1 ≤ y := hx.trans hxy
  have hy0 : 0 < y := by linarith
  have htri := norm_sub_five_split _ _ _ _ _ _
    (((y * x ^ 2 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
      verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂) (hsplit x y hx hy0)
  set A : ℝ := y ^ (-1 / 2 + ε) * x ^ (7 / 2 - ε)
  set B : ℝ := y ^ (3 / 2 - ε) * x ^ (1 + 2 * ε)
  have hA_nn : 0 ≤ A := mul_nonneg (Real.rpow_nonneg hy0.le _) (Real.rpow_nonneg hx0.le _)
  have hB_nn : 0 ≤ B := mul_nonneg (Real.rpow_nonneg hy0.le _) (Real.rpow_nonneg hx0.le _)
  have hC1_le : y * x ^ (1 / 2 + ε₀) ≤ A + B := by
    have hpow : y ^ (1 : ℝ) * x ^ (1 / 2 + ε₀) ≤ A := by
      rcases le_or_gt ε (3 / 2) with hε_lo | hε_hi
      · exact rpow_mul_rpow_le_of_sq hx hy1 hyx2 (by linarith) (by linarith)
      · exact rpow_mul_rpow_le_of_x_le_y hx hxy (by linarith) (by linarith)
    rw [Real.rpow_one] at hpow
    exact hpow.trans (le_add_of_nonneg_right hB_nn)
  have hC2_le : y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2) ≤ A + B := by
    have hpow : y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2) ≤ A := by
      rcases le_or_gt ε (1 + ε₀ / 2) with hε_lo | hε_hi
      · exact rpow_mul_rpow_le_of_sq hx hy1 hyx2 (by linarith) (by linarith)
      · exact rpow_mul_rpow_le_of_x_le_y hx hxy (by linarith) (by linarith)
    exact hpow.trans (le_add_of_nonneg_right hB_nn)
  have hC3m_le : y ^ (3 / 2 - ε₀) * x ^ (1 + 2 * ε₀) ≤ A + B := by
    have hpow : y ^ (3 / 2 - ε₀) * x ^ (1 + 2 * ε₀) ≤ B :=
      rpow_mul_rpow_le_of_sq hx hy1 hyx2 (by linarith) (by linarith)
    exact hpow.trans (le_add_of_nonneg_left hA_nn)
  have hC4_le : y ^ (-1 / 2 + ε₀) * x ^ (7 / 2 - ε₀) ≤ A + B := by
    have hpow : y ^ (-1 / 2 + ε₀) * x ^ (7 / 2 - ε₀) ≤ A :=
      rpow_mul_rpow_le_of_x_le_y hx hxy (by linarith) (by linarith)
    exact hpow.trans (le_add_of_nonneg_right hB_nn)
  have hR_le : y ^ (3 / 4 : ℝ) * x ^ (1 + ε₀) ≤ A + B := by
    rcases le_or_gt ε (3 / 4) with hε_lo | hε_hi
    · have hpow : y ^ (3 / 4 : ℝ) * x ^ (1 + ε₀) ≤ B :=
        rpow_mul_rpow_le_of_le hx hy1 (by linarith) (by linarith)
      exact hpow.trans (le_add_of_nonneg_left hA_nn)
    · have hpow : y ^ (3 / 4 : ℝ) * x ^ (1 + ε₀) ≤ A := by
        rcases le_or_gt ε (5 / 4) with hε_mid | hε_big
        · exact rpow_mul_rpow_le_of_sq hx hy1 hyx2 (by linarith) (by linarith)
        · exact rpow_mul_rpow_le_of_x_le_y hx hxy (by linarith) (by linarith)
      exact hpow.trans (le_add_of_nonneg_right hB_nn)
  have e1 : ‖termC1 W x y c₁ c₂' - ((y * x ^ 2 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
      verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂‖ ≤ K₁ * (A + B) :=
    (hb₁ x y hx hy0).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hC1_le hK₁.le)
  have e2 : ‖termC2 W x y c₁ c₂'‖ ≤ K₂ * (A + B) :=
    (hb₂ x y hx0 hy0).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hC2_le hK₂.le)
  have e3 : ‖termC3 W x y c₁ c₂'‖ ≤ (2 * K₃) * (A + B) :=
    (hb₃ x y hx0 hy0).trans (by
      calc K₃ * (y ^ (3 / 2 - ε₀) * x ^ (1 + 2 * ε₀) +
            y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2))
          ≤ K₃ * ((A + B) + (A + B)) := mul_le_mul_of_nonneg_left (add_le_add hC3m_le hC2_le) hK₃.le
        _ = (2 * K₃) * (A + B) := by ring)
  have e4 : ‖termC4 W x y c₁ c₂'‖ ≤ K₄ * (A + B) :=
    (hb₄ x y hx0 hy0).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hC4_le hK₄.le)
  have e5 : ‖termR W x y c₁ c₂' (3 / 4)‖ ≤ K₅ * (A + B) :=
    (hb₅ x y hx0 hy0).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hR_le hK₅.le)
  exact htri.trans (sum_five_terms_norm_le e1 e2 e3 e4 e5)

/-- **Second asymptotic regime (`1 ≤ x`, `x² ≤ y`)**: assuming `RiemannHypothesis`, for any `ε > 0`,
`c₂ : ℝ`, and smooth compactly supported weight `W` inside `(0, ∞)`,
`smoothedSecondMoment W x y = (y x² / ζ(2)) Ŵ(1) (2πi)⁻¹ ∫_{(c₂)} Ŵ(2 - s₂) Ŵ(s₂) ds₂`
up to `O(y x^{1/2 + ε} + y^{ε} x^{4 - 2ε})`. -/
theorem theorem_1_2_part2_of_rh (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε : ℝ} (hε : 0 < ε) (c₂ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 1 ≤ x → x ^ 2 ≤ y →
      ‖smoothedSecondMoment W x y -
        ((y * x ^ 2 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
          verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂‖ ≤
        C * (y * x ^ (1 / 2 + ε) + y ^ ε * x ^ (4 - 2 * ε)) := by
  let ε₀ : ℝ := min (ε / 2) (1 / 8)
  have hε₀ : 0 < ε₀ := lt_min (half_pos hε) (by norm_num)
  have hε₀_half : ε₀ ≤ ε / 2 := min_le_left _ _
  obtain ⟨c₁, c₂', K₁, K₂, K₄, K₅, hc₁, hc₁_hi, hc₁₂, hK₁, hK₂, hK₄, hK₅, hsplit,
    hb₁, hb₂, hb₄, hb₅⟩ :=
    smoothedSecondMoment_split_and_bounds hRH hW_diff hW_supp hW_pos hε₀ (min_le_right _ _) c₂
  obtain ⟨K₃, hK₃, hb₃⟩ := termC3_estimate_ge_x_sq_of_rh hRH hW_diff hW_supp hW_pos hε₀ hc₁ hc₁_hi
    hc₁₂
  refine ⟨K₁ + K₂ + 2 * K₃ + K₄ + K₅, by positivity, fun x y hx hx2y ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hy1 : 1 ≤ y := (one_le_pow₀ hx).trans hx2y
  have hy0 : 0 < y := by linarith
  have htri := norm_sub_five_split _ _ _ _ _ _
    (((y * x ^ 2 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
      verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂) (hsplit x y hx hy0)
  set A : ℝ := y * x ^ (1 / 2 + ε)
  set B : ℝ := y ^ ε * x ^ (4 - 2 * ε)
  have hA_nn : 0 ≤ A := mul_nonneg hy0.le (Real.rpow_nonneg hx0.le _)
  have hB_nn : 0 ≤ B := mul_nonneg (Real.rpow_nonneg hy0.le _) (Real.rpow_nonneg hx0.le _)
  have hC1_le : y * x ^ (1 / 2 + ε₀) ≤ A + B := by
    have hpow : y ^ (1 : ℝ) * x ^ (1 / 2 + ε₀) ≤ y ^ (1 : ℝ) * x ^ (1 / 2 + ε) :=
      rpow_mul_rpow_le_of_le hx hy1 le_rfl (by linarith)
    rw [Real.rpow_one] at hpow
    exact hpow.trans (le_add_of_nonneg_right hB_nn)
  have hC2_le : y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2) ≤ A + B := by
    have hpow : y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2) ≤ y ^ (1 : ℝ) * x ^ (1 / 2 + ε) :=
      rpow_mul_rpow_le_of_x_sq_le hx hx2y (by linarith) (by linarith)
    rw [Real.rpow_one] at hpow
    exact hpow.trans (le_add_of_nonneg_right hB_nn)
  have hC3m_le : y ^ ε₀ * x ^ (4 - 2 * ε₀) ≤ A + B := by
    have hpow : y ^ ε₀ * x ^ (4 - 2 * ε₀) ≤ B :=
      rpow_mul_rpow_le_of_x_sq_le hx hx2y (by linarith) (by linarith)
    exact hpow.trans (le_add_of_nonneg_left hA_nn)
  have hC4_le : y ^ (-1 / 2 + ε₀) * x ^ (7 / 2 - ε₀) ≤ A + B := by
    have hpow : y ^ (-1 / 2 + ε₀) * x ^ (7 / 2 - ε₀) ≤ y ^ (1 : ℝ) * x ^ (1 / 2 + ε) :=
      rpow_mul_rpow_le_of_x_sq_le hx hx2y (by linarith) (by linarith)
    rw [Real.rpow_one] at hpow
    exact hpow.trans (le_add_of_nonneg_right hB_nn)
  have hR_le : y ^ (3 / 4 : ℝ) * x ^ (1 + ε₀) ≤ A + B := by
    have hpow : y ^ (3 / 4 : ℝ) * x ^ (1 + ε₀) ≤ y ^ (1 : ℝ) * x ^ (1 / 2 + ε) :=
      rpow_mul_rpow_le_of_x_sq_le hx hx2y (by norm_num) (by linarith)
    rw [Real.rpow_one] at hpow
    exact hpow.trans (le_add_of_nonneg_right hB_nn)
  have e1 : ‖termC1 W x y c₁ c₂' - ((y * x ^ 2 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
      verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂‖ ≤ K₁ * (A + B) :=
    (hb₁ x y hx hy0).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hC1_le hK₁.le)
  have e2 : ‖termC2 W x y c₁ c₂'‖ ≤ K₂ * (A + B) :=
    (hb₂ x y hx0 hy0).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hC2_le hK₂.le)
  have e3 : ‖termC3 W x y c₁ c₂'‖ ≤ (2 * K₃) * (A + B) :=
    (hb₃ x y hx0 hy0).trans (by
      calc K₃ * (y ^ ε₀ * x ^ (4 - 2 * ε₀) + y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2))
          ≤ K₃ * ((A + B) + (A + B)) := mul_le_mul_of_nonneg_left (add_le_add hC3m_le hC2_le) hK₃.le
        _ = (2 * K₃) * (A + B) := by ring)
  have e4 : ‖termC4 W x y c₁ c₂'‖ ≤ K₄ * (A + B) :=
    (hb₄ x y hx0 hy0).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hC4_le hK₄.le)
  have e5 : ‖termR W x y c₁ c₂' (3 / 4)‖ ≤ K₅ * (A + B) :=
    (hb₅ x y hx0 hy0).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hR_le hK₅.le)
  exact htri.trans (sum_five_terms_norm_le e1 e2 e3 e4 e5)

/-- **Combined asymptotic regimes**: assuming `RiemannHypothesis`, for any `ε > 0`, `c₂ : ℝ`, and
smooth compactly supported weight `W` inside `(0, ∞)`, both asymptotic regimes (`1 ≤ x ≤ y ≤ x²` and
`1 ≤ x, x² ≤ y`) hold with a uniform constant `C > 0`. -/
theorem theorem_1_2_of_rh (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε : ℝ} (hε : 0 < ε) (c₂ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x ^ 2 →
        ‖smoothedSecondMoment W x y -
          ((y * x ^ 2 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
            verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂‖ ≤
          C * (y ^ (-1 / 2 + ε) * x ^ (7 / 2 - ε) + y ^ (3 / 2 - ε) * x ^ (1 + 2 * ε))) ∧
      (∀ x y : ℝ, 1 ≤ x → x ^ 2 ≤ y →
        ‖smoothedSecondMoment W x y -
          ((y * x ^ 2 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
            verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂‖ ≤
          C * (y * x ^ (1 / 2 + ε) + y ^ ε * x ^ (4 - 2 * ε))) := by
  obtain ⟨C₁, hC₁, hp1⟩ := theorem_1_2_part1_of_rh hRH hW_diff hW_supp hW_pos hε c₂
  obtain ⟨C₂, _, hp2⟩ := theorem_1_2_part2_of_rh hRH hW_diff hW_supp hW_pos hε c₂
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun x y hx hxy hyx2 ↦ ?_,
    fun x y hx hx2y ↦ ?_⟩
  · have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by linarith
    have hnn : 0 ≤ y ^ (-1 / 2 + ε) * x ^ (7 / 2 - ε) + y ^ (3 / 2 - ε) * x ^ (1 + 2 * ε) :=
      add_nonneg (mul_nonneg (Real.rpow_nonneg hy0.le _) (Real.rpow_nonneg hx0.le _))
        (mul_nonneg (Real.rpow_nonneg hy0.le _) (Real.rpow_nonneg hx0.le _))
    exact (hp1 x y hx hxy hyx2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)
  · have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by linarith [one_le_pow₀ hx (n := 2)]
    have hnn : 0 ≤ y * x ^ (1 / 2 + ε) + y ^ ε * x ^ (4 - 2 * ε) :=
      add_nonneg (mul_nonneg hy0.le (Real.rpow_nonneg hx0.le _))
        (mul_nonneg (Real.rpow_nonneg hy0.le _) (Real.rpow_nonneg hx0.le _))
    exact (hp2 x y hx hx2y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn)

/-- **Secondary main term asymptotic at `y = x²`**: assuming `RiemannHypothesis`, for any `ε > 0`,
`1 / 2 < c₁_res`, `c₂ : ℝ`, and smooth compactly supported weight `W` inside `(0, ∞)`,
`smoothedSecondMoment W x (x²)` equals the sum of the first main term and `termC3Res`
up to `O(x^{5/2 + ε})` for `x ≥ 1`. -/
theorem smoothedSecondMoment_x_sq_eq_of_rh (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε c₁_res : ℝ} (hε : 0 < ε) (hc₁_res : 1 / 2 < c₁_res)
    (c₂ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖smoothedSecondMoment W x (x ^ 2) -
        (((x ^ 4 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
            verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂ +
          termC3Res W x (x ^ 2) c₁_res)‖ ≤
        C * x ^ (5 / 2 + ε) := by
  let ε₀ : ℝ := min (ε / 3) (1 / 8)
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by norm_num)
  have hε₀_third : ε₀ ≤ ε / 3 := min_le_left _ _
  obtain ⟨c₁, c₂', K₁, K₂, K₄, K₅, hc₁, hc₁_hi, hc₁₂, hK₁, hK₂, hK₄, hK₅, hsplit,
    hb₁, hb₂, hb₄, hb₅⟩ :=
    smoothedSecondMoment_split_and_bounds hRH hW_diff hW_supp hW_pos hε₀ (min_le_right _ _) c₂
  obtain ⟨K₃, hK₃, hb₃⟩ := termC3_eq_x_sq_of_rh hRH hW_diff hW_supp hW_pos hε₀ hc₁ hc₁_hi hc₁₂
    hc₁_res
  refine ⟨K₁ + K₂ + K₃ + K₄ + K₅, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hx20 : 0 < x ^ 2 := sq_pos_of_pos hx0
  have hdecomp := hsplit x (x ^ 2) hx hx20
  set M₁ : ℂ := ((x ^ 4 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
    verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂
  set M₂ : ℂ := termC3Res W x (x ^ 2) c₁_res
  have hM₁_eq : ((x ^ 2 * x ^ 2 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
      verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂ = M₁ := by
    rw [show x ^ 2 * x ^ 2 = x ^ 4 by ring]
  have htri : ‖smoothedSecondMoment W x (x ^ 2) - (M₁ + M₂)‖ ≤
      ‖termC1 W x (x ^ 2) c₁ c₂' - M₁‖ + ‖termC2 W x (x ^ 2) c₁ c₂'‖ +
        ‖termC3 W x (x ^ 2) c₁ c₂' - M₂‖ + ‖termC4 W x (x ^ 2) c₁ c₂'‖ +
        ‖termR W x (x ^ 2) c₁ c₂' (3 / 4)‖ := by
    rw [hdecomp, show termC1 W x (x ^ 2) c₁ c₂' + termC2 W x (x ^ 2) c₁ c₂' +
      termC3 W x (x ^ 2) c₁ c₂' + termC4 W x (x ^ 2) c₁ c₂' +
      termR W x (x ^ 2) c₁ c₂' (3 / 4) - (M₁ + M₂) =
      (termC1 W x (x ^ 2) c₁ c₂' - M₁) + termC2 W x (x ^ 2) c₁ c₂' +
        (termC3 W x (x ^ 2) c₁ c₂' - M₂) + termC4 W x (x ^ 2) c₁ c₂' +
        termR W x (x ^ 2) c₁ c₂' (3 / 4) by ring]
    calc ‖(termC1 W x (x ^ 2) c₁ c₂' - M₁) + termC2 W x (x ^ 2) c₁ c₂' +
          (termC3 W x (x ^ 2) c₁ c₂' - M₂) + termC4 W x (x ^ 2) c₁ c₂' +
          termR W x (x ^ 2) c₁ c₂' (3 / 4)‖
        ≤ ‖(termC1 W x (x ^ 2) c₁ c₂' - M₁) + termC2 W x (x ^ 2) c₁ c₂' +
            (termC3 W x (x ^ 2) c₁ c₂' - M₂) + termC4 W x (x ^ 2) c₁ c₂'‖ +
          ‖termR W x (x ^ 2) c₁ c₂' (3 / 4)‖ := norm_add_le _ _
      _ ≤ ‖(termC1 W x (x ^ 2) c₁ c₂' - M₁) + termC2 W x (x ^ 2) c₁ c₂' +
            (termC3 W x (x ^ 2) c₁ c₂' - M₂)‖ + ‖termC4 W x (x ^ 2) c₁ c₂'‖ +
          ‖termR W x (x ^ 2) c₁ c₂' (3 / 4)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖(termC1 W x (x ^ 2) c₁ c₂' - M₁) + termC2 W x (x ^ 2) c₁ c₂'‖ +
            ‖termC3 W x (x ^ 2) c₁ c₂' - M₂‖ + ‖termC4 W x (x ^ 2) c₁ c₂'‖ +
          ‖termR W x (x ^ 2) c₁ c₂' (3 / 4)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖termC1 W x (x ^ 2) c₁ c₂' - M₁‖ + ‖termC2 W x (x ^ 2) c₁ c₂'‖ +
            ‖termC3 W x (x ^ 2) c₁ c₂' - M₂‖ + ‖termC4 W x (x ^ 2) c₁ c₂'‖ +
          ‖termR W x (x ^ 2) c₁ c₂' (3 / 4)‖ := by gcongr; exact norm_add_le _ _
  have hx2_rpow : ∀ p q : ℝ, (x ^ 2) ^ p * x ^ q = x ^ (2 * p + q) := fun p q ↦ by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]; norm_cast
  have e1 : ‖termC1 W x (x ^ 2) c₁ c₂' - M₁‖ ≤ K₁ * x ^ (5 / 2 + ε) := by
    have h := hb₁ x (x ^ 2) hx hx20
    rw [hM₁_eq, mul_assoc, show x ^ 2 * x ^ (1 / 2 + ε₀) = x ^ (5 / 2 + ε₀) by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx0]; congr 1; push_cast; ring] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hK₁.le)
  have e2 : ‖termC2 W x (x ^ 2) c₁ c₂'‖ ≤ K₂ * x ^ (5 / 2 + ε) := by
    have h := hb₂ x (x ^ 2) hx0 hx20
    rw [mul_assoc, hx2_rpow] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hK₂.le)
  have e3 : ‖termC3 W x (x ^ 2) c₁ c₂' - M₂‖ ≤ K₃ * x ^ (5 / 2 + ε) :=
    (hb₃ x hx0).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hK₃.le)
  have e4 : ‖termC4 W x (x ^ 2) c₁ c₂'‖ ≤ K₄ * x ^ (5 / 2 + ε) := by
    have h := hb₄ x (x ^ 2) hx0 hx20
    rw [mul_assoc, hx2_rpow] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hK₄.le)
  have e5 : ‖termR W x (x ^ 2) c₁ c₂' (3 / 4)‖ ≤ K₅ * x ^ (5 / 2 + ε) := by
    have h := hb₅ x (x ^ 2) hx0 hx20
    rw [mul_assoc, hx2_rpow] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hK₅.le)
  exact htri.trans (sum_five_terms_norm_le e1 e2 e3 e4 e5)

/-- Factored `x⁴`-scaling form of `smoothedSecondMoment_x_sq_eq_of_rh`, rewriting `termC3Res`
via `termC3Res_x_sq_eq`. -/
theorem smoothedSecondMoment_x_sq_eq_factored_of_rh (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε c₁_res : ℝ} (hε : 0 < ε) (hc₁_res : 1 / 2 < c₁_res)
    (c₂ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖smoothedSecondMoment W x (x ^ 2) -
        ((x ^ 4 : ℝ) : ℂ) / riemannZeta 2 *
          (mellinW W 1 * verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂ +
            verticalIntegral
              (fun s₁ ↦ negZetaRatio s₁ * mellinW W (2 - s₁) * mellinW W s₁ ^ 2) c₁_res)‖ ≤
        C * x ^ (5 / 2 + ε) := by
  obtain ⟨C, hC, hbd⟩ := smoothedSecondMoment_x_sq_eq_of_rh hRH hW_diff hW_supp hW_pos hε hc₁_res
    c₂
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have h := hbd x hx
  rw [termC3Res_x_sq_eq W (by linarith) c₁_res,
    mul_assoc (((x ^ 4 : ℝ) : ℂ) / riemannZeta 2), ← mul_add] at h
  exact h

/-- **Smooth cutoff-family specialization**: under `RiemannHypothesis`, for any `U ≥ 4`, `ε > 0`,
`c₂ : ℝ`, and `1 / 2 < c₁_res`, there exists a smooth cutoff `W_U` supported inside `(0, 1)` with
`0 ≤ W_U ≤ 1`, `W_U = 1` on `[1 / U, 1 - 1 / U]`, `O(1 / U)` main-term approximations, both
asymptotic regime bounds, and the `y = x²` secondary-term asymptotic. -/
theorem theorem_1_2_cutoff_family_of_rh (hRH : RiemannHypothesis) {U ε c₁_res : ℝ}
    (hU : 4 ≤ U) (hε : 0 < ε) (hc₁_res : 1 / 2 < c₁_res) (c₂ : ℝ) :
    ∃ W_U : ℝ → ℝ, ContDiff ℝ ∞ W_U ∧ HasCompactSupport W_U ∧ tsupport W_U ⊆ Set.Ioo 0 1 ∧
      (∀ t, 0 ≤ W_U t ∧ W_U t ≤ 1) ∧
      (∀ t ∈ Set.Icc (1 / U) (1 - 1 / U), W_U t = 1) ∧
      ‖mellinW W_U 1 - 1‖ ≤ 2 / U ∧
      ‖verticalIntegral (fun s₂ ↦ mellinW W_U (2 - s₂) * mellinW W_U s₂) c₂ - 1 / 2‖ ≤ 2 / U ∧
      (∃ C : ℝ, 0 < C ∧
        (∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x ^ 2 →
          ‖smoothedSecondMoment W_U x y -
            ((y * x ^ 2 : ℝ) : ℂ) / riemannZeta 2 * mellinW W_U 1 *
              verticalIntegral (fun s₂ ↦ mellinW W_U (2 - s₂) * mellinW W_U s₂) c₂‖ ≤
            C * (y ^ (-1 / 2 + ε) * x ^ (7 / 2 - ε) + y ^ (3 / 2 - ε) * x ^ (1 + 2 * ε))) ∧
        (∀ x y : ℝ, 1 ≤ x → x ^ 2 ≤ y →
          ‖smoothedSecondMoment W_U x y -
            ((y * x ^ 2 : ℝ) : ℂ) / riemannZeta 2 * mellinW W_U 1 *
              verticalIntegral (fun s₂ ↦ mellinW W_U (2 - s₂) * mellinW W_U s₂) c₂‖ ≤
            C * (y * x ^ (1 / 2 + ε) + y ^ ε * x ^ (4 - 2 * ε))) ∧
        (∀ x : ℝ, 1 ≤ x →
          ‖smoothedSecondMoment W_U x (x ^ 2) -
            (((x ^ 4 : ℝ) : ℂ) / riemannZeta 2 * mellinW W_U 1 *
                verticalIntegral (fun s₂ ↦ mellinW W_U (2 - s₂) * mellinW W_U s₂) c₂ +
              termC3Res W_U x (x ^ 2) c₁_res)‖ ≤
            C * x ^ (5 / 2 + ε))) := by
  obtain ⟨W_U, hdiff, hsupp, htsupp, hrange, hone, hm1, hm_int⟩ := exists_smoothCutoffFamily hU
  have hpos : tsupport W_U ⊆ Set.Ioi 0 := htsupp.trans Set.Ioo_subset_Ioi_self
  obtain ⟨C₁, hC₁, hp1, hp2⟩ := theorem_1_2_of_rh hRH hdiff hsupp hpos hε c₂
  obtain ⟨C₂, _, hsq⟩ := smoothedSecondMoment_x_sq_eq_of_rh hRH hdiff hsupp hpos hε hc₁_res c₂
  refine ⟨W_U, hdiff, hsupp, htsupp, hrange, hone, hm1, ?_,
    max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_, ?_, ?_⟩
  · simpa only [verticalIntegral_def] using hm_int c₂
  · intro x y hx hxy hyx2
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by linarith
    have hnn : 0 ≤ y ^ (-1 / 2 + ε) * x ^ (7 / 2 - ε) + y ^ (3 / 2 - ε) * x ^ (1 + 2 * ε) :=
      add_nonneg (mul_nonneg (Real.rpow_nonneg hy0.le _) (Real.rpow_nonneg hx0.le _))
        (mul_nonneg (Real.rpow_nonneg hy0.le _) (Real.rpow_nonneg hx0.le _))
    exact (hp1 x y hx hxy hyx2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)
  · intro x y hx hx2y
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by linarith [one_le_pow₀ hx (n := 2)]
    have hnn : 0 ≤ y * x ^ (1 / 2 + ε) + y ^ ε * x ^ (4 - 2 * ε) :=
      add_nonneg (mul_nonneg hy0.le (Real.rpow_nonneg hx0.le _))
        (mul_nonneg (Real.rpow_nonneg hy0.le _) (Real.rpow_nonneg hx0.le _))
    exact (hp2 x y hx hx2y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)
  · intro x hx
    have hnn : 0 ≤ x ^ (5 / 2 + ε) := Real.rpow_nonneg (by linarith) _
    exact (hsq x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn)

/-- **Non-vacuity and non-degeneracy witness**: instantiates `theorem_1_2_of_rh` on the smooth
cutoff `W_U` at `U = 8`, proving jointly that the main-term constant is strictly bounded away from
zero (`‖Ŵ(1) (2πi)⁻¹ ∫ Ŵ(2 - s₂) Ŵ(s₂) ds₂ / ζ(2)‖ ≥ 3 / 16 * ‖ζ(2)‖⁻¹ > 0`). -/
theorem theorem_1_2_nonvacuity_of_rh (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) (c₂ : ℝ) :
    ∃ W : ℝ → ℝ, ∃ c₀ C : ℝ, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioo 0 1 ∧
      (∀ t, 0 ≤ W t ∧ W t ≤ 1) ∧ 0 < c₀ ∧ 0 < C ∧
      c₀ ≤ ‖mellinW W 1 *
        verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂ / riemannZeta 2‖ ∧
      (∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x ^ 2 →
        ‖smoothedSecondMoment W x y -
          ((y * x ^ 2 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
            verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂‖ ≤
          C * (y ^ (-1 / 2 + ε) * x ^ (7 / 2 - ε) + y ^ (3 / 2 - ε) * x ^ (1 + 2 * ε))) ∧
      (∀ x y : ℝ, 1 ≤ x → x ^ 2 ≤ y →
        ‖smoothedSecondMoment W x y -
          ((y * x ^ 2 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
            verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂‖ ≤
          C * (y * x ^ (1 / 2 + ε) + y ^ ε * x ^ (4 - 2 * ε))) := by
  obtain ⟨W, hdiff, hsupp, htsupp, hrange, _, hm1, hmint, C, hC, hp1, hp2, _⟩ :=
    theorem_1_2_cutoff_family_of_rh hRH (U := 8) (c₁_res := 1) (by norm_num) hε (by norm_num) c₂
  have hm1_low : 3 / 4 ≤ ‖mellinW W 1‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (mellinW W 1)
    rw [norm_one, norm_sub_rev] at htri
    linarith [hm1]
  have hmint_low : 1 / 4 ≤ ‖verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂‖ := by
    have htri := norm_sub_norm_le (1 / 2 : ℂ)
      (verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂)
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    rw [hhalf, norm_sub_rev] at htri
    linarith [hmint]
  have hζ2_pos : 0 < ‖riemannZeta 2‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
  refine ⟨W, 3 / 16 * ‖riemannZeta 2‖⁻¹, C, hdiff, hsupp, htsupp, hrange,
    by positivity, hC, ?_, hp1, hp2⟩
  rw [norm_div, norm_mul, div_eq_mul_inv]
  have hmul : (3 / 4 : ℝ) * (1 / 4) ≤ ‖mellinW W 1‖ *
      ‖verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂‖ :=
    mul_le_mul hm1_low hmint_low (by norm_num) (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr (norm_nonneg _))).trans_eq' (by ring)

end MainTheorems

/-! ### Unconditional Subsection 3.3 eq. (3.5) refutation at `y = x²` -/

section Eq35Refutation

private lemma mellinConvergent_of_Icc {g : ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (hg : Continuous g)
    (hzero : ∀ t ∉ Set.Icc a b, g t = 0) (s : ℂ) :
    MellinConvergent g s := by
  have hg_loc : LocallyIntegrableOn g (Set.Ioi 0) :=
    hg.continuousOn.locallyIntegrableOn measurableSet_Ioi
  have htop : g =O[atTop] (· ^ (-(s.re + 1))) :=
    Asymptotics.IsBigO.of_bound 0 ((eventually_gt_atTop b).mono fun t ht ↦ by
      have hgt : g t = 0 := hzero t fun hmem ↦ not_lt_of_ge hmem.2 ht
      simp [hgt])
  have hbot : g =O[𝓝[>] 0] (· ^ (-(s.re - 1))) :=
    Asymptotics.IsBigO.of_bound 0 (Filter.Eventually.mono (Ioo_mem_nhdsGT ha) fun t ht ↦ by
      have hgt : g t = 0 := hzero t fun hmem ↦ not_lt_of_ge hmem.1 ht.2
      simp [hgt])
  exact mellinConvergent_of_isBigO_rpow hg_loc htop (lt_add_one s.re) hbot (sub_one_lt s.re)

private lemma memLp_two_mellinMeasure_of_Icc {g : ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (hg : Continuous g)
    (hzero : ∀ t ∉ Set.Icc a b, g t = 0) (σ : ℝ) :
    MemLp g 2 (mellinMeasure σ) := by
  rw [memLp_two_mellinMeasure_iff_rpow_smul]
  let h : ℝ → ℂ := fun t ↦ t ^ (σ - 1 / 2) • g t
  have hh_cont : Continuous h := by
    rw [continuous_iff_continuousAt]
    intro t
    rcases lt_or_ge t a with hta | hat
    · have hev : h =ᶠ[𝓝 t] 0 := by
        filter_upwards [Iio_mem_nhds hta] with u hu
        simp [h, hzero u fun hm ↦ not_lt_of_ge hm.1 hu]
      exact (continuousAt_const (y := (0 : ℂ))).congr hev.symm
    · have ht_pos : 0 < t := ha.trans_le hat
      have hr : ContinuousAt (fun x : ℝ ↦ x ^ (σ - 1 / 2)) t :=
        Real.continuousAt_rpow_const t (σ - 1 / 2) (Or.inl ht_pos.ne')
      exact hr.smul hg.continuousAt
  have hh_supp : HasCompactSupport h := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b))
      fun t ht ↦ ?_
    by_contra hnt
    exact ht (by simp [h, hzero t hnt])
  exact hh_cont.memLp_of_hasCompactSupport hh_supp

private noncomputable def refutationBaseBump : ContDiffBump (1 / 2 : ℝ) :=
  { rIn := 1 / 4
    rOut := 3 / 8
    rIn_pos := by norm_num
    rIn_lt_rOut := by norm_num }

private lemma refutationBaseBump_tsupp :
    tsupport (refutationBaseBump : ℝ → ℝ) ⊆ Set.Icc (1 / 8) (7 / 8) := by
  rw [refutationBaseBump.tsupport_eq]
  intro t ht
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
  dsimp only [refutationBaseBump] at ht
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma refutationBaseBump_eq_zero_of_notMem {t : ℝ} (ht : t ∉ Set.Icc (1 / 8 : ℝ) (7 / 8)) :
    refutationBaseBump t = 0 := by
  by_contra hne
  exact ht (refutationBaseBump_tsupp (subset_tsupport (refutationBaseBump : ℝ → ℝ)
    (Function.mem_support.mpr hne)))

private lemma refutationBaseBump_eq_one_of_mem {t : ℝ} (ht : t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    refutationBaseBump t = 1 := by
  refine refutationBaseBump.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  dsimp only [refutationBaseBump]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private noncomputable def scaledBumpWeight (L : ℝ) (x : ℝ) : ℝ :=
  if 0 < x then x ^ (1 / L - 1) * refutationBaseBump (x ^ (1 / L)) else 0

private lemma scaledBumpWeight_tsupport {L : ℝ} (hL : 1 ≤ L) :
    tsupport (scaledBumpWeight L) ⊆ Set.Icc ((1 / 8 : ℝ) ^ L) ((7 / 8 : ℝ) ^ L) := by
  have hL0 : 0 < L := by linarith
  have _hpinv : 0 < 1 / L := div_pos zero_lt_one hL0
  refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
  rw [Function.mem_support] at hx
  dsimp only [scaledBumpWeight] at hx
  split_ifs at hx with hx0
  · have hmem : x ^ (1 / L) ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) := by
      by_contra hnot
      rw [refutationBaseBump_eq_zero_of_notMem hnot, mul_zero] at hx
      exact hx rfl
    have hx_eq : x = (x ^ (1 / L)) ^ L := by
      rw [← Real.rpow_mul hx0.le, one_div_mul_cancel hL0.ne', Real.rpow_one]
    rw [hx_eq]
    exact ⟨Real.rpow_le_rpow (by norm_num) hmem.1 hL0.le,
      Real.rpow_le_rpow (by positivity) hmem.2 hL0.le⟩
  · exact absurd rfl hx

private lemma scaledBumpWeight_tsupport_Ioo {L : ℝ} (hL : 1 ≤ L) :
    tsupport (scaledBumpWeight L) ⊆ Set.Ioo 0 1 := by
  have hL0 : 0 < L := by linarith
  refine (scaledBumpWeight_tsupport hL).trans fun x hx ↦ ⟨?_, ?_⟩
  · exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) L) hx.1
  · have h78 : (7 / 8 : ℝ) ^ L < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) hL0
    exact hx.2.trans_lt h78

private lemma scaledBumpWeight_contDiff {L : ℝ} (hL : 1 ≤ L) :
    ContDiff ℝ ∞ (scaledBumpWeight L) := by
  have _hL0 : 0 < L := by linarith
  have ha : 0 < (1 / 8 : ℝ) ^ L := Real.rpow_pos_of_pos (by norm_num) L
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge x ((1 / 8 : ℝ) ^ L) with hx_lo | hx_ge
  · have hzero : scaledBumpWeight L =ᶠ[𝓝 x] 0 := by
      filter_upwards [Iio_mem_nhds hx_lo] with u hu
      by_contra hne
      have hmem : u ∈ tsupport (scaledBumpWeight L) :=
        subset_tsupport (scaledBumpWeight L) (Function.mem_support.mpr hne)
      exact not_lt_of_ge (scaledBumpWeight_tsupport hL hmem).1 hu
    exact contDiffAt_const.congr_of_eventuallyEq hzero
  · have hx0 : 0 < x := ha.trans_le hx_ge
    have hg : ContDiffAt ℝ ∞
        (fun u : ℝ ↦ u ^ (1 / L - 1) * refutationBaseBump (u ^ (1 / L))) x := by
      have h1 := contDiffAt_id.rpow_const_of_ne (n := ∞) (p := 1 / L - 1) hx0.ne'
      have h2 := contDiffAt_id.rpow_const_of_ne (n := ∞) (p := 1 / L) hx0.ne'
      exact h1.mul (refutationBaseBump.contDiff.contDiffAt.comp x h2)
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx0] with u hu
    simp only [scaledBumpWeight, show 0 < u from hu, ↓reduceIte]

private lemma scaledBumpWeight_hasCompactSupport {L : ℝ} (hL : 1 ≤ L) :
    HasCompactSupport (scaledBumpWeight L) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport _).trans (scaledBumpWeight_tsupport hL))

private lemma scaledBumpWeight_bounds {L : ℝ} (hL : 1 ≤ L) (x : ℝ) :
    0 ≤ scaledBumpWeight L x ∧ scaledBumpWeight L x ≤ 8 ^ (L - 1) := by
  dsimp only [scaledBumpWeight]
  split_ifs with hx0
  · have hpos : 0 ≤ x ^ (1 / L - 1) * refutationBaseBump (x ^ (1 / L)) :=
      mul_nonneg (Real.rpow_nonneg hx0.le _) refutationBaseBump.nonneg
    refine ⟨hpos, ?_⟩
    by_cases hmem : x ^ (1 / L) ∈ Set.Icc (1 / 8 : ℝ) (7 / 8)
    · have hL0 : 0 < L := by linarith
      have hx_pow : x ^ (1 / L - 1) ≤ 8 ^ (L - 1) := by
        have h1 : x ^ (1 / L - 1) = (x ^ (1 / L)) ^ (1 - L) := by
          rw [← Real.rpow_mul hx0.le]; congr 1; field_simp [hL0.ne']
        have h2 : (x ^ (1 / L)) ^ (1 - L) ≤ (1 / 8 : ℝ) ^ (1 - L) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hmem.1 (by linarith)
        have h3 : (1 / 8 : ℝ) ^ (1 - L) = 8 ^ (L - 1) := by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
          congr 1; ring
        linarith
      have hble : refutationBaseBump (x ^ (1 / L)) ≤ 1 := refutationBaseBump.le_one
      nlinarith [Real.rpow_nonneg hx0.le (1 / L - 1)]
    · rw [refutationBaseBump_eq_zero_of_notMem hmem, mul_zero]
      exact Real.rpow_nonneg (by norm_num) _
  · exact ⟨le_rfl, Real.rpow_nonneg (by norm_num) _⟩

private lemma mellinW_scaledBumpWeight {L : ℝ} (hL : 0 < L) (z : ℂ) :
    mellinW (scaledBumpWeight L) (1 + z / (L : ℂ)) =
      (L : ℂ) * mellinW refutationBaseBump (1 + z) := by
  let g : ℝ → ℂ := fun u ↦ (u : ℂ) ^ z * (refutationBaseBump u : ℂ)
  have hcomp := MeasureTheory.integral_comp_rpow_Ioi_of_pos (g := g) (p := 1 / L)
    (div_pos zero_lt_one hL)
  rw [mellinW_apply, mellin, mellinW_apply, mellin,
    show (1 : ℂ) + z - 1 = z by ring, show (1 : ℂ) + z / (L : ℂ) - 1 = z / (L : ℂ) by ring]
  simp_rw [smul_eq_mul]
  have hcongr : EqOn (fun x : ℝ ↦ (x : ℂ) ^ (z / (L : ℂ)) * (scaledBumpWeight L x : ℂ))
      (fun x : ℝ ↦ (L : ℂ) * ((1 / L * x ^ (1 / L - 1)) • g (x ^ (1 / L)))) (Set.Ioi 0) := by
    intro x hx
    have hx0 : 0 < x := hx
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    have hxp_pos : 0 < x ^ (1 / L) := Real.rpow_pos_of_pos hx0 _
    have hxp_ne : ((x ^ (1 / L) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxp_pos.ne'
    have hcpow : ((x ^ (1 / L) : ℝ) : ℂ) ^ z = (x : ℂ) ^ (z / (L : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero hxp_ne, Complex.cpow_def_of_ne_zero hx_ne,
        ← Complex.ofReal_log hxp_pos.le, ← Complex.ofReal_log hx0.le, Real.log_rpow hx0]
      congr 1; push_cast; ring
    have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    dsimp only [g]
    simp only [scaledBumpWeight, hx0, ↓reduceIte]
    rw [Complex.ofReal_mul, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_one, hcpow]
    have hcancel : (L : ℂ) * (1 / (L : ℂ)) = 1 := mul_one_div_cancel hL_ne
    calc (x : ℂ) ^ (z / (L : ℂ)) *
          (((x ^ (1 / L - 1) : ℝ) : ℂ) * (refutationBaseBump (x ^ (1 / L)) : ℂ))
        = 1 * (((x ^ (1 / L - 1) : ℝ) : ℂ) *
            ((x : ℂ) ^ (z / (L : ℂ)) * (refutationBaseBump (x ^ (1 / L)) : ℂ))) := by ring
      _ = ((L : ℂ) * (1 / (L : ℂ))) * (((x ^ (1 / L - 1) : ℝ) : ℂ) *
            ((x : ℂ) ^ (z / (L : ℂ)) * (refutationBaseBump (x ^ (1 / L)) : ℂ))) := by
          rw [hcancel]
      _ = (L : ℂ) * ((1 / (L : ℂ) * ((x ^ (1 / L - 1) : ℝ) : ℂ)) *
            ((x : ℂ) ^ (z / (L : ℂ)) * (refutationBaseBump (x ^ (1 / L)) : ℂ))) := by ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, hcomp]

private lemma parseval_product_refutationBaseBump_pos :
    let P : ℂ := (2 * Real.pi : ℂ)⁻¹ * ∫ ξ : ℝ,
      mellinW refutationBaseBump (2 - (1 + (ξ : ℂ) * Complex.I)) *
        mellinW refutationBaseBump (1 + (ξ : ℂ) * Complex.I) ^ 2
    0 < P.re := by
  intro P
  let w1c : ℝ → ℂ := fun t ↦ (refutationBaseBump t : ℂ)
  let conv : ℝ → ℂ := MeasureTheory.mellinMulConv w1c w1c
  let convReal : ℝ → ℝ := fun x ↦
    ∫ t : ℝ in Set.Ioi 0, t⁻¹ * (refutationBaseBump (x / t) * refutationBaseBump t)
  have hw1c_cont : Continuous w1c := Complex.continuous_ofReal.comp refutationBaseBump.continuous
  have hw1c_zero : ∀ t ∉ Set.Icc (1 / 8 : ℝ) (7 / 8), w1c t = 0 := fun t ht ↦ by
    simp [w1c, refutationBaseBump_eq_zero_of_notMem ht]
  have hconv_eq_Icc : ∀ x : ℝ,
      conv x = ∫ t : ℝ in (1 / 8 : ℝ)..(7 / 8), t⁻¹ • (w1c (x / t) * w1c t) := by
    intro x
    dsimp only [conv]
    rw [mellinMulConv_eq_integral]
    have hsub : Set.Ioc (1 / 8 : ℝ) (7 / 8) ⊆ Set.Ioi 0 := fun _ ht ↦ lt_trans (by norm_num) ht.1
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub]
    · rw [intervalIntegral.integral_of_le (by norm_num)]
    · intro t ⟨_, hnot⟩
      by_cases h18 : t = 1 / 8
      · subst h18
        have h0 : refutationBaseBump (1 / 8) = 0 := by
          have hdist : dist (1 / 8 : ℝ) (1 / 2) = 3 / 8 := by rw [Real.dist_eq]; norm_num
          have hsupp := refutationBaseBump.support_eq
          by_contra hne
          have hm : (1 / 8 : ℝ) ∈ Function.support (refutationBaseBump : ℝ → ℝ) :=
            Function.mem_support.mpr hne
          rw [hsupp, Metric.mem_ball, hdist] at hm
          dsimp only [refutationBaseBump] at hm; norm_num at hm
        simp only [w1c, h0, Complex.ofReal_zero, mul_zero, smul_zero]
      · have : t ∉ Set.Icc (1 / 8 : ℝ) (7 / 8) :=
          fun hc ↦ hnot ⟨lt_of_le_of_ne hc.1 (Ne.symm h18), hc.2⟩
        simp [hw1c_zero t this]
  have hconv_cont : Continuous conv := by
    rw [show conv = fun x ↦ ∫ t in (1 / 8 : ℝ)..(7 / 8), t⁻¹ • (w1c (x / t) * w1c t) from
      funext hconv_eq_Icc]
    refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ ↦ (8 : ℝ))
      (fun x ↦ ?_) (fun x ↦ ?_) intervalIntegrable_const ?_
    · have hcontOn : ContinuousOn (fun t : ℝ ↦ t⁻¹ • (w1c (x / t) * w1c t))
          (Set.uIoc (1 / 8) (7 / 8)) := by
        rw [Set.uIoc_of_le (by norm_num)]
        intro t ht
        have ht0 : t ≠ 0 := (lt_trans (by norm_num) ht.1).ne'
        exact (((continuousAt_id.inv₀ ht0).smul
          ((hw1c_cont.continuousAt.comp (continuousAt_const.div continuousAt_id ht0)).mul
            hw1c_cont.continuousAt))).continuousWithinAt
      exact hcontOn.aestronglyMeasurable measurableSet_uIoc
    · refine Eventually.of_forall fun t ht ↦ ?_
      rw [Set.uIoc_of_le (by norm_num)] at ht
      have ht0 : 0 < t := lt_trans (by norm_num) ht.1
      rw [norm_smul, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
      have h1 : t⁻¹ ≤ 8 :=
        (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 8) ht.1.le).trans_eq (by norm_num)
      have h2 : ‖w1c (x / t)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg refutationBaseBump.nonneg]
        exact refutationBaseBump.le_one
      have h3 : ‖w1c t‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg refutationBaseBump.nonneg]
        exact refutationBaseBump.le_one
      calc t⁻¹ * (‖w1c (x / t)‖ * ‖w1c t‖)
          ≤ 8 * (1 * 1) := by gcongr
        _ = 8 := by norm_num
    · refine Eventually.of_forall fun t _ ↦ ?_
      have hcont : Continuous fun x : ℝ ↦ t⁻¹ • (w1c (x / t) * w1c t) := by fun_prop
      exact hcont
  have hconv_zero : ∀ x ∉ Set.Icc (1 / 64 : ℝ) (49 / 64), conv x = 0 := by
    intro x hx
    rw [hconv_eq_Icc]
    refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le (by norm_num)] at ht
    have ht0 : 0 < t := lt_trans (by norm_num) ht.1
    have hdiv_not : x / t ∉ Set.Icc (1 / 8 : ℝ) (7 / 8) := fun hmem ↦ hx <| by
      have hlo : 1 / 64 ≤ x := by
        have := mul_le_mul hmem.1 ht.1.le (by norm_num) (by linarith [hmem.1])
        rw [div_mul_cancel₀ x ht0.ne'] at this; linarith
      have hhi : x ≤ 49 / 64 := by
        have := mul_le_mul hmem.2 ht.2 ht0.le (by norm_num)
        rw [div_mul_cancel₀ x ht0.ne'] at this; linarith
      exact ⟨hlo, hhi⟩
    simp [hw1c_zero (x / t) hdiv_not]
  have hf1 : MellinConvergent conv 1 :=
    mellinConvergent_of_Icc (by norm_num) hconv_cont hconv_zero 1
  have hf2 : MemLp conv 2 (mellinMeasure 1) :=
    memLp_two_mellinMeasure_of_Icc (by norm_num) hconv_cont hconv_zero 1
  have hg1 : MellinConvergent w1c (((2 : ℂ).re : ℂ) - ((1 : ℝ) : ℂ)) := by
    rw [show ((2 : ℂ).re : ℂ) - ((1 : ℝ) : ℂ) = 1 by norm_num]
    exact mellinConvergent_of_Icc (by norm_num) hw1c_cont hw1c_zero 1
  have hg2 : MemLp w1c 2 (mellinMeasure ((2 : ℂ).re - 1)) := by
    rw [show (2 : ℂ).re - 1 = (1 : ℝ) by norm_num]
    exact memLp_two_mellinMeasure_of_Icc (by norm_num) hw1c_cont hw1c_zero 1
  have hparseval := (integral_cpow_mul_eq_mellin_parseval (f := conv) (g := w1c)
    (w := 2) (σ := 1) hf1 hf2 hg1 hg2).symm
  rw [show ((1 : ℝ) : ℂ) = 1 by norm_num] at hparseval
  have hP_eq : P = ∫ t : ℝ in Set.Ioi 0, (t : ℂ) * conv t * w1c t := by
    have hcongr : ∀ ξ : ℝ,
        mellinW refutationBaseBump (2 - (1 + (ξ : ℂ) * Complex.I)) *
          mellinW refutationBaseBump (1 + (ξ : ℂ) * Complex.I) ^ 2 =
        mellin conv (1 + (ξ : ℂ) * Complex.I) *
          mellin w1c (2 - (1 + (ξ : ℂ) * Complex.I)) := fun ξ ↦ by
      have hm_conv := mellinConvergent_of_Icc (by norm_num) hw1c_cont hw1c_zero
        (1 + (ξ : ℂ) * Complex.I)
      have hmul := mellin_mellinMulConv (R := ℂ) hm_conv hm_conv
      rw [mellinW_apply, mellinW_apply]
      change mellin w1c (2 - (1 + (ξ : ℂ) * Complex.I)) * mellin w1c (1 + (ξ : ℂ) * Complex.I) ^ 2 =
        mellin conv (1 + (ξ : ℂ) * Complex.I) * mellin w1c (2 - (1 + (ξ : ℂ) * Complex.I))
      rw [sq, ← hmul]
      ring
    dsimp only [P]
    simp_rw [hcongr]
    rw [hparseval]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [show (2 : ℂ) - 1 = 1 by norm_num, Complex.cpow_one]
  have hconv_real : ∀ t : ℝ, conv t = (convReal t : ℂ) := fun t ↦ by
    dsimp only [conv, convReal]
    rw [mellinMulConv_eq_integral]
    have heq : (∫ u : ℝ in Set.Ioi 0, u⁻¹ • (w1c (t / u) * w1c u)) =
        ∫ u : ℝ in Set.Ioi 0,
          ((u⁻¹ * (refutationBaseBump (t / u) * refutationBaseBump u) : ℝ) : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        simp [w1c, Complex.real_smul]
    rw [heq, integral_complex_ofReal]
  have hint_prod : IntegrableOn (fun t : ℝ ↦ (t : ℂ) * conv t * w1c t) (Set.Ioi 0) := by
    simpa only [show (2 : ℂ) - 1 = 1 by norm_num, Complex.cpow_one] using
      integrableOn_cpow_mul_of_memLp_mellinMeasure hf2 hg2
  have hint_re : IntegrableOn (fun t : ℝ ↦ t * convReal t * refutationBaseBump t) (Set.Ioi 0) := by
    have hre : IntegrableOn (fun t : ℝ ↦ Complex.re ((t : ℂ) * conv t * w1c t)) (Set.Ioi 0) :=
      Complex.reCLM.integrable_comp hint_prod
    refine hre.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [hconv_real, w1c]
    norm_cast
  have hP_re : P.re = ∫ t : ℝ in Set.Ioi 0, t * convReal t * refutationBaseBump t := by
    rw [hP_eq]
    have hre := (Complex.reCLM.integral_comp_comm hint_prod).symm
    dsimp only [Complex.reCLM_apply] at hre
    rw [hre]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [hconv_real, w1c]
    norm_cast
  have hconvReal_nn : ∀ t : ℝ, 0 ≤ convReal t := fun t ↦
    setIntegral_nonneg measurableSet_Ioi fun u hu ↦
      mul_nonneg (inv_nonneg.mpr (le_of_lt hu))
        (mul_nonneg refutationBaseBump.nonneg refutationBaseBump.nonneg)
  have hconvReal_low : ∀ t ∈ Set.Icc (7 / 16 : ℝ) (17 / 32), 1 / 24 ≤ convReal t := by
    intro t ht
    let g_u : ℝ → ℝ := fun u ↦ u⁻¹ * (refutationBaseBump (t / u) * refutationBaseBump u)
    have hg_cont : ContinuousOn g_u (Set.Icc (1 / 8) (7 / 8)) := fun u hu ↦ by
      have hu0 : u ≠ 0 := (lt_of_lt_of_le (by norm_num) hu.1).ne'
      exact ((continuousAt_id.inv₀ hu0).mul
        ((refutationBaseBump.continuous.continuousAt.comp
          (continuousAt_const.div continuousAt_id hu0)).mul
          refutationBaseBump.continuous.continuousAt)).continuousWithinAt
    have hg_int : IntegrableOn g_u (Set.Ioi 0) := by
      have hind : EqOn g_u (Set.indicator (Set.Icc (1 / 8 : ℝ) (7 / 8)) g_u) (Set.Ioi 0) :=
        fun u _ ↦ by
          by_cases hu : u ∈ Set.Icc (1 / 8 : ℝ) (7 / 8)
          · rw [Set.indicator_of_mem hu]
          · rw [Set.indicator_of_notMem hu]
            simp only [g_u, refutationBaseBump_eq_zero_of_notMem hu, mul_zero]
      exact ((hg_cont.integrableOn_Icc).integrable_indicator
        measurableSet_Icc).integrableOn.congr_fun hind.symm measurableSet_Ioi
    have hsub_u : Set.Icc (23 / 32 : ℝ) (3 / 4) ⊆ Set.Ioi 0 :=
      fun _ hu ↦ lt_of_lt_of_le (by norm_num) hu.1
    have hge_const : ∫ u : ℝ in Set.Icc (23 / 32 : ℝ) (3 / 4), g_u u ≤ convReal t :=
      setIntegral_mono_set hg_int (Eventually.of_forall fun u ↦ by
        by_cases hu0 : 0 < u
        · exact mul_nonneg (inv_nonneg.mpr hu0.le)
            (mul_nonneg refutationBaseBump.nonneg refutationBaseBump.nonneg)
        · have : refutationBaseBump u = 0 :=
            refutationBaseBump_eq_zero_of_notMem fun h ↦ hu0 (lt_of_lt_of_le (by norm_num) h.1)
          simp [g_u, this]) (Eventually.of_forall hsub_u)
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ (4 / 3 : ℝ)) (Set.Icc (23 / 32 : ℝ) (3 / 4)) :=
      continuousOn_const.integrableOn_Icc
    have hlow_u : ∫ _ : ℝ in Set.Icc (23 / 32 : ℝ) (3 / 4), (4 / 3 : ℝ) ≤
        ∫ u : ℝ in Set.Icc (23 / 32 : ℝ) (3 / 4), g_u u := by
      refine setIntegral_mono_on hconst_int (hg_int.mono_set hsub_u) measurableSet_Icc
        fun u hu ↦ ?_
      have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
      have hu_in : u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := ⟨by linarith [hu.1], hu.2⟩
      have htu_in : t / u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
        refine ⟨(le_div_iff₀ hu0).mpr (by nlinarith [ht.1, hu.2]),
          (div_le_iff₀ hu0).mpr (by nlinarith [ht.2, hu.1])⟩
      rw [show g_u u = u⁻¹ * (refutationBaseBump (t / u) * refutationBaseBump u) from rfl,
        refutationBaseBump_eq_one_of_mem htu_in, refutationBaseBump_eq_one_of_mem hu_in, mul_one,
        mul_one]
      calc (4 / 3 : ℝ) = (3 / 4 : ℝ)⁻¹ := by norm_num
        _ ≤ u⁻¹ := inv_anti₀ hu0 hu.2
    have hval : ∫ _ : ℝ in Set.Icc (23 / 32 : ℝ) (3 / 4), (4 / 3 : ℝ) = 1 / 24 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    linarith [hval]
  have hsub_t : Set.Icc (7 / 16 : ℝ) (17 / 32) ⊆ Set.Ioi 0 :=
    fun _ ht ↦ lt_of_lt_of_le (by norm_num) ht.1
  have hge_t : ∫ t : ℝ in Set.Icc (7 / 16 : ℝ) (17 / 32), t * convReal t * refutationBaseBump t ≤
      P.re := by
    rw [hP_re]
    refine setIntegral_mono_set hint_re (Eventually.of_forall fun t ↦ ?_)
      (Eventually.of_forall hsub_t)
    by_cases ht0 : 0 < t
    · exact mul_nonneg (mul_nonneg ht0.le (hconvReal_nn t)) refutationBaseBump.nonneg
    · have : refutationBaseBump t = 0 :=
        refutationBaseBump_eq_zero_of_notMem fun h ↦ ht0 (lt_of_lt_of_le (by norm_num) h.1)
      simp [this]
  have hconst_t : IntegrableOn (fun _ : ℝ ↦ (7 / 384 : ℝ)) (Set.Icc (7 / 16 : ℝ) (17 / 32)) :=
    continuousOn_const.integrableOn_Icc
  have hlow_t : ∫ _ : ℝ in Set.Icc (7 / 16 : ℝ) (17 / 32), (7 / 384 : ℝ) ≤
      ∫ t : ℝ in Set.Icc (7 / 16 : ℝ) (17 / 32), t * convReal t * refutationBaseBump t := by
    refine setIntegral_mono_on hconst_t (hint_re.mono_set hsub_t) measurableSet_Icc
      fun t ht ↦ ?_
    have ht_in : t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [refutationBaseBump_eq_one_of_mem ht_in, mul_one]
    have hc := hconvReal_low t ht
    nlinarith [ht.1]
  have hval_t : ∫ _ : ℝ in Set.Icc (7 / 16 : ℝ) (17 / 32), (7 / 384 : ℝ) = 7 / 4096 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  linarith [hval_t]

private lemma exists_scaledBumpWeight_verticalIntegral_ne_zero :
    ∃ L : ℝ, 1 ≤ L ∧
      verticalIntegral
        (fun s₁ ↦ negZetaRatio s₁ * mellinW (scaledBumpWeight L) (2 - s₁) *
          mellinW (scaledBumpWeight L) s₁ ^ 2) 1 ≠ 0 := by
  let P : ℂ := (2 * Real.pi : ℂ)⁻¹ * ∫ ξ : ℝ,
    mellinW refutationBaseBump (2 - (1 + (ξ : ℂ) * Complex.I)) *
      mellinW refutationBaseBump (1 + (ξ : ℂ) * Complex.I) ^ 2
  have hP_pos : 0 < P.re := parseval_product_refutationBaseBump_pos
  have hP_ne : (-P) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  let F : ℕ → ℝ → ℂ := fun n ξ ↦
    negZetaRatio (1 + ((ξ / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) *
      mellinW refutationBaseBump (2 - (1 + (ξ : ℂ) * Complex.I)) *
      mellinW refutationBaseBump (1 + (ξ : ℂ) * Complex.I) ^ 2
  let f_lim : ℝ → ℂ := fun ξ ↦
    (-1 : ℂ) * mellinW refutationBaseBump (2 - (1 + (ξ : ℂ) * Complex.I)) *
      mellinW refutationBaseBump (1 + (ξ : ℂ) * Complex.I) ^ 2
  let bound : ℝ → ℝ := fun ξ ↦
    ‖mellinW refutationBaseBump (2 - (1 + (ξ : ℂ) * Complex.I))‖ *
      ‖mellinW refutationBaseBump (1 + (ξ : ℂ) * Complex.I)‖ ^ 2
  have hb_diff : ContDiff ℝ ∞ (refutationBaseBump : ℝ → ℝ) := refutationBaseBump.contDiff
  have hb_supp := refutationBaseBump.hasCompactSupport
  have hb_pos : tsupport (refutationBaseBump : ℝ → ℝ) ⊆ Set.Ioi 0 :=
    refutationBaseBump_tsupp.trans fun _ ht ↦ lt_of_lt_of_le (by norm_num) ht.1
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n ↦ by
    have c1 : Continuous fun ξ : ℝ ↦
        negZetaRatio (1 + ((ξ / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) :=
      continuous_iff_continuousAt.mpr fun ξ ↦
        (differentiableAt_negZetaRatio_of_one_le_re (by
          rw [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im]
          norm_num)).continuousAt.comp (by fun_prop)
    have c2 := continuous_mellinW_of hb_diff hb_supp hb_pos
      (by fun_prop : Continuous fun ξ : ℝ ↦ 2 - (1 + (ξ : ℂ) * Complex.I))
    have c3 := (continuous_mellinW_of hb_diff hb_supp hb_pos
      (by fun_prop : Continuous fun ξ : ℝ ↦ 1 + (ξ : ℂ) * Complex.I)).pow 2
    exact ((c1.mul c2).mul c3).aestronglyMeasurable
  have hbound_int : Integrable bound volume := by
    obtain ⟨Cm2, _, hm2⟩ := norm_mellinW_line_le hb_diff hb_supp hb_pos 1
    obtain ⟨Cm1, _, hm1⟩ := norm_mellinW_line_le hb_diff hb_supp hb_pos 1
    have hvi : Integrable (fun ξ : ℝ ↦
        ‖mellinW refutationBaseBump (1 + (ξ : ℂ) * Complex.I)‖) volume := by
      simpa using (verticalIntegrable_mellinW hb_diff hb_supp hb_pos 1).norm
    have hmeas : AEStronglyMeasurable bound volume := by
      have c2 := (continuous_mellinW_of hb_diff hb_supp hb_pos
        (by fun_prop : Continuous fun ξ : ℝ ↦ 2 - (1 + (ξ : ℂ) * Complex.I))).norm
      have c3 := ((continuous_mellinW_of hb_diff hb_supp hb_pos
        (by fun_prop : Continuous fun ξ : ℝ ↦ 1 + (ξ : ℂ) * Complex.I)).norm).pow 2
      exact (c2.mul c3).aestronglyMeasurable
    refine (hvi.const_mul (Cm2 * Cm1)).mono' hmeas (Eventually.of_forall fun ξ ↦ ?_)
    have h2 : 2 - (1 + (ξ : ℂ) * Complex.I) = ((1 : ℝ) : ℂ) + ((-ξ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hb2 : ‖mellinW refutationBaseBump (2 - (1 + (ξ : ℂ) * Complex.I))‖ ≤ Cm2 := by
      rw [h2]; exact hm2 (-ξ)
    have hb1 : ‖mellinW refutationBaseBump (1 + (ξ : ℂ) * Complex.I)‖ ≤ Cm1 := by
      simpa using hm1 ξ
    have hnn : 0 ≤ bound ξ := mul_nonneg (norm_nonneg _) (sq_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    dsimp only [bound]
    rw [sq (‖mellinW refutationBaseBump (1 + (ξ : ℂ) * Complex.I)‖)]
    calc ‖mellinW refutationBaseBump (2 - (1 + (ξ : ℂ) * Complex.I))‖ *
          (‖mellinW refutationBaseBump (1 + (ξ : ℂ) * Complex.I)‖ *
            ‖mellinW refutationBaseBump (1 + (ξ : ℂ) * Complex.I)‖)
        ≤ Cm2 * (Cm1 * ‖mellinW refutationBaseBump (1 + (ξ : ℂ) * Complex.I)‖) := by gcongr
      _ = Cm2 * Cm1 * ‖mellinW refutationBaseBump (1 + (ξ : ℂ) * Complex.I)‖ := by ring
  have hF_bd : ∀ n : ℕ, ∀ᵐ ξ ∂volume, ‖F n ξ‖ ≤ bound ξ := fun n ↦
    Eventually.of_forall fun ξ ↦ by
      dsimp only [F, bound]
      rw [norm_mul, norm_mul, norm_negZetaRatio_one_add_mul_I, one_mul, norm_pow]
  have hF_lim : ∀ᵐ ξ ∂volume, Tendsto (fun n : ℕ ↦ F n ξ) atTop (𝓝 (f_lim ξ)) :=
    Eventually.of_forall fun ξ ↦ by
      have ht_arg : Tendsto (fun n : ℕ ↦ (1 : ℂ) + ((ξ / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)
          atTop (𝓝 (1 : ℂ)) := by
        have ht_div : Tendsto (fun n : ℕ ↦ ξ / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have ht_c : Tendsto (fun n : ℕ ↦ ((ξ / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop
            (𝓝 ((0 : ℂ) * Complex.I)) :=
          (Complex.continuous_ofReal.continuousAt.tendsto.comp ht_div).mul_const Complex.I
        simpa using tendsto_const_nhds.add ht_c
      have ht_zeta : Tendsto (fun n : ℕ ↦
          negZetaRatio (1 + ((ξ / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)) atTop (𝓝 (-1 : ℂ)) := by
        rw [← negZetaRatio_one]
        exact (differentiableAt_negZetaRatio_of_one_le_re (by norm_num)).continuousAt.tendsto.comp
          ht_arg
      exact (ht_zeta.mul_const _).mul_const _
  have hDCT := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bd hF_lim
  have hlim_P : Tendsto (fun n : ℕ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ ξ : ℝ, F n ξ) atTop (𝓝 (-P)) := by
    have hflim_eq : (2 * Real.pi : ℂ)⁻¹ * ∫ ξ : ℝ, f_lim ξ = -P := by
      have hrw : (fun ξ : ℝ ↦ f_lim ξ) = fun ξ : ℝ ↦
          (-1 : ℂ) * (mellinW refutationBaseBump (2 - (1 + (ξ : ℂ) * Complex.I)) *
            mellinW refutationBaseBump (1 + (ξ : ℂ) * Complex.I) ^ 2) := by
        ext ξ; simp only [f_lim]; ring
      rw [hrw, integral_const_mul]
      dsimp only [P]; ring
    rw [← hflim_eq]
    exact tendsto_const_nhds.mul hDCT
  have hev_ne : ∀ᶠ n : ℕ in atTop, (2 * Real.pi : ℂ)⁻¹ * ∫ ξ : ℝ, F n ξ ≠ 0 :=
    hlim_P.eventually_ne hP_ne
  obtain ⟨n, hn⟩ := hev_ne.exists
  let L : ℝ := (n : ℝ) + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hL0 : 0 < L := by linarith
  refine ⟨L, hL1, ?_⟩
  have hrescale : verticalIntegral
      (fun s₁ ↦ negZetaRatio s₁ * mellinW (scaledBumpWeight L) (2 - s₁) *
        mellinW (scaledBumpWeight L) s₁ ^ 2) 1 =
      (L ^ 2 : ℂ) * ((2 * Real.pi : ℂ)⁻¹ * ∫ ξ : ℝ, F n ξ) := by
    have hdiv := Measure.integral_comp_div
      (fun y : ℝ ↦ negZetaRatio (1 + (y : ℂ) * Complex.I) *
        mellinW (scaledBumpWeight L) (2 - (1 + (y : ℂ) * Complex.I)) *
        mellinW (scaledBumpWeight L) (1 + (y : ℂ) * Complex.I) ^ 2) L
    have hcongr_F : ∀ ξ : ℝ,
        negZetaRatio (1 + ((ξ / L : ℝ) : ℂ) * Complex.I) *
          mellinW (scaledBumpWeight L) (2 - (1 + ((ξ / L : ℝ) : ℂ) * Complex.I)) *
          mellinW (scaledBumpWeight L) (1 + ((ξ / L : ℝ) : ℂ) * Complex.I) ^ 2 =
        (L : ℂ) ^ 3 * F n ξ := fun ξ ↦ by
      have hm1 : mellinW (scaledBumpWeight L) (1 + ((ξ / L : ℝ) : ℂ) * Complex.I) =
          (L : ℂ) * mellinW refutationBaseBump (1 + (ξ : ℂ) * Complex.I) := by
        simpa only [Complex.ofReal_div, mul_div_right_comm] using
          mellinW_scaledBumpWeight hL0 ((ξ : ℂ) * Complex.I)
      have hm2 : mellinW (scaledBumpWeight L) (2 - (1 + ((ξ / L : ℝ) : ℂ) * Complex.I)) =
          (L : ℂ) * mellinW refutationBaseBump (2 - (1 + (ξ : ℂ) * Complex.I)) := by
        have h21 : 2 - (1 + ((ξ / L : ℝ) : ℂ) * Complex.I) =
            1 + (-((ξ : ℂ) * Complex.I)) / (L : ℂ) := by
          push_cast; ring
        have h22 : 2 - (1 + (ξ : ℂ) * Complex.I) = 1 + (-((ξ : ℂ) * Complex.I)) := by ring
        rw [h21, h22]
        exact mellinW_scaledBumpWeight hL0 (-((ξ : ℂ) * Complex.I))
      change negZetaRatio (1 + ((ξ / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) *
          mellinW (scaledBumpWeight L) (2 - (1 + ((ξ / L : ℝ) : ℂ) * Complex.I)) *
          mellinW (scaledBumpWeight L) (1 + ((ξ / L : ℝ) : ℂ) * Complex.I) ^ 2 = _
      rw [hm1, hm2]
      dsimp only [F]; ring
    simp only [hcongr_F, integral_const_mul, abs_of_pos hL0, Complex.real_smul] at hdiv
    have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL0.ne'
    have hint_eq : ∫ y : ℝ, negZetaRatio (1 + (y : ℂ) * Complex.I) *
        mellinW (scaledBumpWeight L) (2 - (1 + (y : ℂ) * Complex.I)) *
        mellinW (scaledBumpWeight L) (1 + (y : ℂ) * Complex.I) ^ 2 =
        (L : ℂ) ^ 2 * ∫ ξ : ℝ, F n ξ := by
      have := congrArg (fun z : ℂ ↦ (L : ℂ)⁻¹ * z) hdiv.symm
      rw [← mul_assoc, inv_mul_cancel₀ hL_ne, one_mul] at this
      rw [this]
      calc (L : ℂ)⁻¹ * ((L : ℂ) ^ 3 * ∫ ξ : ℝ, F n ξ)
          = ((L : ℂ)⁻¹ * (L : ℂ)) * (L : ℂ) ^ 2 * ∫ ξ : ℝ, F n ξ := by ring
        _ = (L : ℂ) ^ 2 * ∫ ξ : ℝ, F n ξ := by rw [inv_mul_cancel₀ hL_ne, one_mul]
    rw [verticalIntegral_def]
    simp only [Complex.ofReal_one]
    rw [hint_eq]
    ring
  rw [hrescale]
  exact mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL0.ne')) hn

/-- **Counterexample to the `x^{1 + ε}` bound at `y = x²`**: there exists a smooth weight `W`
compactly supported in `(0, 1)` with `0 ≤ W ≤ 1` and `W > 0` somewhere on `(0, 1)` such that
for all `1 < c₁ < c₂` and `0 < ε < 1 / 2`, the bound
`‖termC3 W x y c₁ c₂‖ ≤ C * (y^{3/2 - ε} x^{1 + ε} + y^{1/2 + ε} x^{3/2 + ε})`
fails at `y = x²` (proved under standard Lean axioms, without `RiemannHypothesis`). -/
theorem exists_smoothWeight_not_termC3_eq_3_5 :
    ∃ W : ℝ → ℝ, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioo 0 1 ∧
      (∀ t, 0 ≤ W t ∧ W t ≤ 1) ∧ (∃ t ∈ Set.Ioo 0 1, 0 < W t) ∧
      ∀ {c₁ c₂ ε : ℝ}, 1 < c₁ → c₁ < c₂ → 0 < ε → ε < 1 / 2 →
        ¬ ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → 1 ≤ x →
          ‖termC3 W x (x ^ 2) c₁ c₂‖ ≤
            C * ((x ^ 2) ^ (3 / 2 - ε) * x ^ (1 + ε) +
              (x ^ 2) ^ (1 / 2 + ε) * x ^ (3 / 2 + ε)) := by
  obtain ⟨L, hL1, hI_ne⟩ := exists_scaledBumpWeight_verticalIntegral_ne_zero
  have hL0 : 0 < L := by linarith
  let α : ℝ := 8 ^ (1 - L)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (by norm_num) _
  let W : ℝ → ℝ := fun t ↦ α * scaledBumpWeight L t
  have hW_diff : ContDiff ℝ ∞ W := contDiff_const.mul (scaledBumpWeight_contDiff hL1)
  have hW_supp : HasCompactSupport W := (scaledBumpWeight_hasCompactSupport hL1).mul_left
  have hW_tsupp : tsupport W ⊆ Set.Ioo 0 1 :=
    (closure_mono fun t ht ↦ by
      simp only [Function.mem_support, W, ne_eq, mul_eq_zero, hα_pos.ne', false_or] at ht
      exact ht).trans (scaledBumpWeight_tsupport_Ioo hL1)
  have hW_pos : tsupport W ⊆ Set.Ioi 0 := hW_tsupp.trans Set.Ioo_subset_Ioi_self
  have hW_range : ∀ t, 0 ≤ W t ∧ W t ≤ 1 := fun t ↦ by
    obtain ⟨h0, h1⟩ := scaledBumpWeight_bounds hL1 t
    refine ⟨mul_nonneg hα_pos.le h0, ?_⟩
    have hmul : α * scaledBumpWeight L t ≤ α * 8 ^ (L - 1) := mul_le_mul_of_nonneg_left h1 hα_pos.le
    have hprod : α * 8 ^ (L - 1) = 1 := by
      dsimp only [α]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 8), show (1 - L) + (L - 1) = 0 by ring,
        Real.rpow_zero]
    linarith
  have hW_wit : ∃ t ∈ Set.Ioo 0 1, 0 < W t := by
    let t₀ : ℝ := (1 / 2 : ℝ) ^ L
    have ht₀_mem : t₀ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.rpow_pos_of_pos (by norm_num) L, Real.rpow_lt_one (by norm_num) (by norm_num) hL0⟩
    have ht₀_pow : t₀ ^ (1 / L) = 1 / 2 := by
      dsimp only [t₀]
      rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hL0.ne', Real.rpow_one]
    have hb_half : refutationBaseBump (1 / 2) = 1 :=
      refutationBaseBump_eq_one_of_mem ⟨by norm_num, by norm_num⟩
    have hval : scaledBumpWeight L t₀ = t₀ ^ (1 / L - 1) := by
      simp only [scaledBumpWeight, ht₀_mem.1, ↓reduceIte, ht₀_pow, hb_half, mul_one]
    refine ⟨t₀, ht₀_mem, ?_⟩
    dsimp only [W]
    rw [hval]
    exact mul_pos hα_pos (Real.rpow_pos_of_pos ht₀_mem.1 _)
  have hmellinW_smul : ∀ s : ℂ, mellinW W s = (α : ℂ) * mellinW (scaledBumpWeight L) s :=
    fun s ↦ by
      simp only [mellinW_apply, W, mellin, smul_eq_mul, Complex.ofReal_mul]
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      ring
  have hIW_ne : verticalIntegral
      (fun s₁ ↦ negZetaRatio s₁ * mellinW W (2 - s₁) * mellinW W s₁ ^ 2) 1 ≠ 0 := by
    have hfact : verticalIntegral
        (fun s₁ ↦ negZetaRatio s₁ * mellinW W (2 - s₁) * mellinW W s₁ ^ 2) 1 =
        (α : ℂ) ^ 3 * verticalIntegral
          (fun s₁ ↦ negZetaRatio s₁ * mellinW (scaledBumpWeight L) (2 - s₁) *
            mellinW (scaledBumpWeight L) s₁ ^ 2) 1 := by
      rw [← verticalIntegral_const_mul]
      refine verticalIntegral_congr fun t ↦ ?_
      simp only [hmellinW_smul]; ring
    rw [hfact]
    exact mul_ne_zero (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hα_pos.ne')) hI_ne
  refine ⟨W, hW_diff, hW_supp, hW_tsupp, hW_range, hW_wit, ?_⟩
  rintro c₁ c₂ ε hc₁ hc₁₂ hε0 hε_half ⟨C, x₀, hbd⟩
  obtain ⟨K_rem, _, hrem⟩ := termC3_rem_estimate_no_rh hW_diff hW_supp hW_pos hc₁ hc₁₂
  let I₀ : ℂ := ((1 : ℂ) / riemannZeta 2) * verticalIntegral
    (fun s₁ ↦ negZetaRatio s₁ * mellinW W (2 - s₁) * mellinW W s₁ ^ 2) 1
  have hI₀_ne : I₀ ≠ 0 := mul_ne_zero
    (one_div_ne_zero (riemannZeta_ne_zero_of_one_lt_re (by norm_num))) hIW_ne
  have hI₀_pos : 0 < ‖I₀‖ := norm_pos_iff.mpr hI₀_ne
  let δ : ℝ := min ε (min (1 / 2) (1 / 2 * (3 - 6 * ε)))
  have hδ_pos : 0 < δ := lt_min hε0 (lt_min (by norm_num) (by linarith))
  have hδ1 : δ ≤ ε := min_le_left _ _
  have _hδ2 : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : 3 / 2 - 3 * ε ≥ δ := by
    have hmin1 : δ ≤ min (1 / 2 : ℝ) (1 / 2 * (3 - 6 * ε)) := min_le_right _ _
    have hmin2 : min (1 / 2 : ℝ) (1 / 2 * (3 - 6 * ε)) ≤ 1 / 2 * (3 - 6 * ε) := min_le_right _ _
    linarith
  let M : ℝ := max C 0 * 2 + K_rem
  let X : ℝ := max (max x₀ 1) ((2 * M / ‖I₀‖) ^ (1 / δ) + 1)
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) (le_max_left _ _)
  have hXx₀ : x₀ ≤ X := le_trans (le_max_left _ _) (le_max_left _ _)
  have hX0 : 0 < X := by linarith
  have hX_pow : (2 * M / ‖I₀‖) ^ (1 / δ) < X := by
    linarith [le_max_right (max x₀ 1) ((2 * M / ‖I₀‖) ^ (1 / δ) + 1)]
  have hXδ : 2 * M < ‖I₀‖ * X ^ δ := by
    have hnn : 0 ≤ 2 * M / ‖I₀‖ := by dsimp only [M]; positivity
    have hlt := Real.rpow_lt_rpow (Real.rpow_nonneg hnn _) hX_pow hδ_pos
    rw [← Real.rpow_mul hnn, one_div_mul_cancel hδ_pos.ne', Real.rpow_one] at hlt
    exact ((div_lt_iff₀ hI₀_pos).mp hlt).trans_eq (mul_comm _ _)
  have hres_eq : termC3Res W X (X ^ 2) c₁ = I₀ * ((X ^ 4 : ℝ) : ℂ) := by
    rw [termC3Res_shift_of_one_le hW_diff hW_supp hW_pos hX0 (sq_pos_of_pos hX0) le_rfl hc₁.le,
      termC3Res_x_sq_eq W hX0 1]
    dsimp only [I₀]; ring
  have hres_norm : ‖termC3Res W X (X ^ 2) c₁‖ = ‖I₀‖ * X ^ 4 := by
    rw [hres_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hX0.le 4)]
  have hrem_X : ‖termC3 W X (X ^ 2) c₁ c₂ - termC3Res W X (X ^ 2) c₁‖ ≤
      K_rem * X ^ (7 / 2 : ℝ) := by
    have h := hrem X (X ^ 2) hX0 (sq_pos_of_pos hX0)
    have hexp : (X ^ 2) ^ (2 - c₁) * X ^ (2 * c₁ - 1 / 2) = X ^ (7 / 2 : ℝ) := by
      rw [← Real.rpow_natCast X 2, ← Real.rpow_mul hX0.le, ← Real.rpow_add hX0]
      congr 1; push_cast; ring
    rwa [mul_assoc, hexp] at h
  have hbd_X := hbd X hXx₀ hX1
  have hrpow_id : ∀ e : ℝ, X ^ (4 : ℝ) = X ^ (4 - e) * X ^ e := fun e ↦ by
    rw [← Real.rpow_add hX0]; congr 1; ring
  have hX4_nat : (X ^ 4 : ℝ) = X ^ (4 : ℝ) := (Real.rpow_natCast X 4).symm
  have h1 : (X ^ 2) ^ (3 / 2 - ε) * X ^ (1 + ε) ≤ X ^ (4 - δ) := by
    rw [← Real.rpow_natCast X 2, ← Real.rpow_mul hX0.le, ← Real.rpow_add hX0]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by push_cast; linarith)
  have h2 : (X ^ 2) ^ (1 / 2 + ε) * X ^ (3 / 2 + ε) ≤ X ^ (4 - δ) := by
    rw [← Real.rpow_natCast X 2, ← Real.rpow_mul hX0.le, ← Real.rpow_add hX0]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by push_cast; linarith)
  have h3 : X ^ (7 / 2 : ℝ) ≤ X ^ (4 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hsum_bd : ‖termC3 W X (X ^ 2) c₁ c₂‖ +
      ‖termC3 W X (X ^ 2) c₁ c₂ - termC3Res W X (X ^ 2) c₁‖ ≤ M * X ^ (4 - δ) := by
    have hC_rhs : C * ((X ^ 2) ^ (3 / 2 - ε) * X ^ (1 + ε) +
        (X ^ 2) ^ (1 / 2 + ε) * X ^ (3 / 2 + ε)) ≤ (max C 0 * 2) * X ^ (4 - δ) := by
      have hpos_sum : 0 ≤ (X ^ 2) ^ (3 / 2 - ε) * X ^ (1 + ε) +
          (X ^ 2) ^ (1 / 2 + ε) * X ^ (3 / 2 + ε) :=
        add_nonneg (mul_nonneg (Real.rpow_nonneg (sq_pos_of_pos hX0).le _)
            (Real.rpow_nonneg hX0.le _))
          (mul_nonneg (Real.rpow_nonneg (sq_pos_of_pos hX0).le _) (Real.rpow_nonneg hX0.le _))
      calc C * ((X ^ 2) ^ (3 / 2 - ε) * X ^ (1 + ε) +
            (X ^ 2) ^ (1 / 2 + ε) * X ^ (3 / 2 + ε))
          ≤ max C 0 * ((X ^ 2) ^ (3 / 2 - ε) * X ^ (1 + ε) +
              (X ^ 2) ^ (1 / 2 + ε) * X ^ (3 / 2 + ε)) :=
            mul_le_mul_of_nonneg_right (le_max_left C 0) hpos_sum
        _ ≤ max C 0 * (X ^ (4 - δ) + X ^ (4 - δ)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) (le_max_right C 0)
        _ = (max C 0 * 2) * X ^ (4 - δ) := by ring
    have hK_nn : 0 ≤ K_rem := by
      have := hrem X (X ^ 2) hX0 (sq_pos_of_pos hX0)
      have _hnn1 := norm_nonneg (termC3 W X (X ^ 2) c₁ c₂ - termC3Res W X (X ^ 2) c₁)
      have _hpos2 : 0 < (X ^ 2) ^ (2 - c₁) * X ^ (2 * c₁ - 1 / 2) :=
        mul_pos (Real.rpow_pos_of_pos (sq_pos_of_pos hX0) _) (Real.rpow_pos_of_pos hX0 _)
      nlinarith
    have hrem_le : K_rem * X ^ (7 / 2 : ℝ) ≤ K_rem * X ^ (4 - δ) :=
      mul_le_mul_of_nonneg_left h3 hK_nn
    linarith
  have htri_res : ‖termC3Res W X (X ^ 2) c₁‖ ≤ ‖termC3 W X (X ^ 2) c₁ c₂‖ +
      ‖termC3 W X (X ^ 2) c₁ c₂ - termC3Res W X (X ^ 2) c₁‖ := by
    have hns := norm_sub_le (termC3 W X (X ^ 2) c₁ c₂)
      (termC3 W X (X ^ 2) c₁ c₂ - termC3Res W X (X ^ 2) c₁)
    simpa [sub_sub_cancel] using hns
  have hcontr : ‖I₀‖ * X ^ (4 : ℝ) ≤ M * X ^ (4 - δ) := by
    rw [← hX4_nat, ← hres_norm]
    exact htri_res.trans hsum_bd
  rw [hrpow_id δ] at hcontr
  have hX4δ_pos : 0 < X ^ (4 - δ) := Real.rpow_pos_of_pos hX0 _
  have hcancel : ‖I₀‖ * X ^ δ ≤ M := by
    nlinarith [show ‖I₀‖ * (X ^ (4 - δ) * X ^ δ) = (‖I₀‖ * X ^ δ) * X ^ (4 - δ) by ring]
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  linarith

end Eq35Refutation

end Papers.arxiv_2506_18395
