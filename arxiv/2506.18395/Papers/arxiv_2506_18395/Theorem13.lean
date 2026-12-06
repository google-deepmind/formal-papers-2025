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

public import Papers.arxiv_2506_18395.MainTheorem

/-!
# Theorem 1.3, Remark K (\tilde{κ}), and arXiv v3 Bounds

This module formalizes the refined asymptotic expansion Theorem 1.3 of Hong and Zheng's paper
*The second moment of Ramanujan sums* (`arXiv:2506.18395v3`), including the secondary coefficient
`kappaTilde` ($\tilde{\kappa}(x, y, c_1)$) from Remark `\ref{K}`, its specialization at
`y = 2x²`, the arXiv v3 Theorem 1.2 error-bound formulations, and a joint non-vacuity and
main-term non-degeneracy witness, all proved under standard Lean axioms assuming
`RiemannHypothesis`.

## Main declarations

- `Papers.arxiv_2506_18395.kappaTilde`,
  `Papers.arxiv_2506_18395.kappaTilde_eq_zeta_div`,
  `Papers.arxiv_2506_18395.termC3Res_eq_kappaTilde`,
  `Papers.arxiv_2506_18395.kappaTilde_x_sq_eq`: definition of $\tilde{\kappa}(x, y, c_1)$, its
  ratio-of-zeta-functions form, the exact identity linking it to `termC3Res`, and its
  `x`-independent specialization at `y = x²`.
- `Papers.arxiv_2506_18395.termC3_eq_kappaTilde_add_err_of_rh`: conditional approximation of
  `termC3` by `(y^{2 - c₁} x^{2c₁} / ζ(2)) * kappaTilde W x y c₁`.
- `Papers.arxiv_2506_18395.theorem_1_3_of_rh`: Theorem 1.3 under `RiemannHypothesis`, retaining
  both the main term and `(y^{2 - c₁} x^{2c₁} / ζ(2)) * kappaTilde W x y c₁` for all
  `1 ≤ x ≤ y` and `1 / 2 < c₁`.
- `Papers.arxiv_2506_18395.smoothedSecondMoment_two_mul_x_sq_eq_of_rh`: specialization of
  Theorem 1.3 to `y = 2x²` with error `O(x^{3 + ε})`.
- `Papers.arxiv_2506_18395.theorem_1_2_part1_v3_of_rh`,
  `Papers.arxiv_2506_18395.theorem_1_2_v3_of_rh`: arXiv v3 Theorem 1.2 bounds with the
  `O(y^ε x^{3 - ε} + y^{3/2 - ε} x^{1 + 2ε})` Part 1 error term.
- `Papers.arxiv_2506_18395.theorem_1_3_nonvacuity_of_rh`: joint non-vacuity and main-term
  non-degeneracy witness for `theorem_1_3_of_rh`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.18395v3`):
- Section 1 (`Main result`): eq. `\eqref{y<x^2}` (line 140) and Theorem 1.3 (lines 153–160).
- Section 1 (`Comparison`): the `y = 2x²` error-term improvement to `O(x^{3 + ε})` (lines 175–181).
- Subsection 3.3 (`\label{discussion}`): eq. (3.4) `\eqref{eq:C_3}` (line 324) and Remark `\ref{K}`
  (lines 326–336).

## Formalization notes

- Remark `\ref{K}` (`main.tex:329`) writes `(x²/y)^{Im(s₁)}` omitting the imaginary unit `i` when
  pulling `(x²/y)^{c₁}` out of `(x²/y)^{s₁}` in eq. `(3.4)` `\eqref{eq:C_3}` (`main.tex:324`);
  `kappaTilde` uses the intended factor `(x²/y)^{i Im(s₁)}` so that
  `(y^{2-c₁} x^{2c₁} / ζ(2)) κ̃(x,y,c₁) = termC3Res W x y c₁`.
- `theorem_1_2_part1_v3_of_rh` and `theorem_1_2_v3_of_rh` deduce the exact arXiv v3 Theorem 1.2
  Part 1 bound `O(y^ε x^{3-ε} + y^{3/2-ε} x^{1+2ε})` (`main.tex:140`) from
  `theorem_1_2_part1_of_rh` and `theorem_1_2_of_rh` for `1 ≤ x ≤ y`.
-/

public section

namespace Papers.arxiv_2506_18395

open Complex Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### Smooth secondary coefficient `kappaTilde` and identity with `termC3Res` -/

section KappaTilde

/-- Smooth secondary coefficient integral along `Re s₁ = c₁` with unitary oscillatory factor
`(x² / y)^{i Im(s₁)}` and holomorphic continuation `negZetaRatio` of `ζ(2 - s₁) / ζ(s₁)` across
`s₁ = 1`. -/
@[expose] noncomputable def kappaTilde (W : ℝ → ℝ) (x y c₁ : ℝ) : ℂ :=
  verticalIntegral
    (fun s₁ ↦ negZetaRatio s₁ * ((x ^ 2 / y : ℝ) : ℂ) ^ ((s₁.im : ℂ) * Complex.I) *
      mellinW W (2 - s₁) * mellinW W s₁ ^ 2)
    c₁

/-- Along any vertical line `Re s₁ = c₁`, `kappaTilde W x y c₁` agrees with the vertical integral
written directly using `riemannZeta (2 - s₁) / riemannZeta s₁` (up to the measure-zero point
`s₁ = 1` when `c₁ = 1`). -/
theorem kappaTilde_eq_zeta_div (W : ℝ → ℝ) (x y c₁ : ℝ) :
    kappaTilde W x y c₁ =
      verticalIntegral
        (fun s₁ ↦ (riemannZeta (2 - s₁) / riemannZeta s₁) *
          ((x ^ 2 / y : ℝ) : ℂ) ^ ((s₁.im : ℂ) * Complex.I) *
          mellinW W (2 - s₁) * mellinW W s₁ ^ 2)
        c₁ := by
  rw [kappaTilde, verticalIntegral_def, verticalIntegral_def]
  congr 1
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

/-- Exact relation between `termC3Res` and `kappaTilde` for `0 < x, y`: factoring `(x² / y)^{c₁}`
out of `(x² / y)^{s₁}` yields `(y^{2 - c₁} x^{2 c₁} / ζ(2)) * kappaTilde W x y c₁`. -/
theorem termC3Res_eq_kappaTilde (W : ℝ → ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (c₁ : ℝ) :
    termC3Res W x y c₁ =
      ((y ^ (2 - c₁) * x ^ (2 * c₁) : ℝ) : ℂ) / riemannZeta 2 * kappaTilde W x y c₁ := by
  have hxy_pos : 0 < x ^ 2 / y := by positivity
  have hxy_ne : ((x ^ 2 / y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxy_pos.ne'
  have hc_pow : ((x ^ 2 / y : ℝ) : ℂ) ^ (c₁ : ℂ) = (((x ^ 2 / y) ^ c₁ : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hxy_pos.le]
  have hcongr :
      verticalIntegral
          (fun s₁ ↦ negZetaRatio s₁ * ((x ^ 2 / y : ℝ) : ℂ) ^ s₁ *
            mellinW W (2 - s₁) * mellinW W s₁ ^ 2)
          c₁ =
        (((x ^ 2 / y) ^ c₁ : ℝ) : ℂ) * kappaTilde W x y c₁ := by
    rw [kappaTilde, ← verticalIntegral_const_mul]
    refine verticalIntegral_congr fun t ↦ ?_
    have him : (((c₁ : ℂ) + (t : ℂ) * Complex.I).im : ℂ) * Complex.I = (t : ℂ) * Complex.I := by
      simp
    rw [Complex.cpow_add _ _ hxy_ne, hc_pow, him]
    ring
  have hyx_eq : y ^ 2 * (x ^ 2 / y) ^ c₁ = y ^ (2 - c₁) * x ^ (2 * c₁) := by
    have hp : (x ^ 2 / y) ^ c₁ = x ^ (2 * c₁) * y ^ (-c₁) := by
      rw [Real.div_rpow (sq_nonneg x) hy.le, ← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le,
        div_eq_mul_inv, ← Real.rpow_neg hy.le]
      push_cast; rfl
    have hy2 : (y : ℝ) ^ (2 : ℝ) = y ^ 2 := by norm_cast
    rw [hp, ← hy2, ← mul_assoc, mul_comm (y ^ (2 : ℝ)), mul_assoc, ← Real.rpow_add hy, mul_comm]
    congr 1
  rw [termC3Res_def, hcongr]
  have hmul : ((y ^ 2 : ℝ) : ℂ) / riemannZeta 2 *
      ((((x ^ 2 / y) ^ c₁ : ℝ) : ℂ) * kappaTilde W x y c₁) =
      ((y ^ 2 * (x ^ 2 / y) ^ c₁ : ℝ) : ℂ) / riemannZeta 2 * kappaTilde W x y c₁ := by
    push_cast; ring
  rw [hmul, hyx_eq]

/-- At `y = x²` (`0 < x`), the oscillatory factor `(x² / x²)^{i Im(s₁)}` simplifies to `1`, making
`kappaTilde W x (x²)` independent of `x`. -/
theorem kappaTilde_x_sq_eq (W : ℝ → ℝ) {x : ℝ} (hx : 0 < x) (c₁ : ℝ) :
    kappaTilde W x (x ^ 2) c₁ =
      verticalIntegral (fun s₁ ↦ negZetaRatio s₁ * mellinW W (2 - s₁) * mellinW W s₁ ^ 2) c₁ := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
  rw [kappaTilde, div_self hx2, Complex.ofReal_one]
  refine verticalIntegral_congr fun t ↦ ?_
  rw [Complex.one_cpow, mul_one]

/-- Conditional remainder estimate expressing `termC3` in terms of `kappaTilde` under
`RiemannHypothesis`. -/
theorem termC3_eq_kappaTilde_add_err_of_rh (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε₀ c₁ c₂ : ℝ} (hε₀ : 0 < ε₀) (hc₁ : 1 < c₁)
    (hc₁_hi : c₁ < 3 / 2 - ε₀ / 2) (hc₁₂ : c₁ < c₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      ‖termC3 W x y c₁ c₂ -
        ((y ^ (2 - c₁) * x ^ (2 * c₁) : ℝ) : ℂ) / riemannZeta 2 * kappaTilde W x y c₁‖ ≤
        C * y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2) := by
  obtain ⟨C, hC, hbd⟩ := termC3_sub_termC3Res_estimate_of_rh hRH hW_diff hW_supp hW_pos hε₀
    hc₁ hc₁_hi hc₁₂
  refine ⟨C, hC, fun x y hx hy ↦ ?_⟩
  rw [← termC3Res_eq_kappaTilde W hx hy c₁]
  exact hbd x y hx hy

end KappaTilde

/-! ### Refined asymptotic expansion and specializations (`y = 2x²`, v3 bounds, non-vacuity) -/

section RefinedAsymptotics

private lemma rpow_mul_rpow_le_of_le {x y a b c d : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hac : a ≤ c) (hbd : b ≤ d) :
    y ^ a * x ^ b ≤ y ^ c * x ^ d :=
  mul_le_mul (Real.rpow_le_rpow_of_exponent_le hy hac) (Real.rpow_le_rpow_of_exponent_le hx hbd)
    (Real.rpow_nonneg (by linarith) b) (Real.rpow_nonneg (by linarith) c)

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

private lemma norm_sub_add_five_split (A T₁ T₂ T₃ T₄ T₅ M₁ M₂ : ℂ)
    (h : A = T₁ + T₂ + T₃ + T₄ + T₅) :
    ‖A - (M₁ + M₂)‖ ≤ ‖T₁ - M₁‖ + ‖T₂‖ + ‖T₃ - M₂‖ + ‖T₄‖ + ‖T₅‖ := by
  rw [h, show T₁ + T₂ + T₃ + T₄ + T₅ - (M₁ + M₂) =
    (T₁ - M₁) + T₂ + (T₃ - M₂) + T₄ + T₅ by ring]
  calc ‖(T₁ - M₁) + T₂ + (T₃ - M₂) + T₄ + T₅‖
      ≤ ‖(T₁ - M₁) + T₂ + (T₃ - M₂) + T₄‖ + ‖T₅‖ := norm_add_le _ _
    _ ≤ ‖(T₁ - M₁) + T₂ + (T₃ - M₂)‖ + ‖T₄‖ + ‖T₅‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖(T₁ - M₁) + T₂‖ + ‖T₃ - M₂‖ + ‖T₄‖ + ‖T₅‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖T₁ - M₁‖ + ‖T₂‖ + ‖T₃ - M₂‖ + ‖T₄‖ + ‖T₅‖ := by gcongr; exact norm_add_le _ _

private lemma two_mul_sq_rpow_mul_rpow {x p q : ℝ} (hx : 0 < x) :
    (2 * x ^ 2) ^ p * x ^ q = 2 ^ p * x ^ (2 * p + q) := by
  rw [Real.mul_rpow (by norm_num) (sq_nonneg x), ← Real.rpow_natCast x 2,
    ← Real.rpow_mul hx.le, mul_assoc, ← Real.rpow_add hx]
  push_cast; rfl

/-- **Refined asymptotic expansion with secondary term**: assuming `RiemannHypothesis`, for any
`ε > 0`, `1 / 2 < c₁`, `c₂ : ℝ`, and smooth compactly supported weight `W` inside `(0, ∞)`,
`smoothedSecondMoment W x y` equals the sum of the primary main term and
`(y^{2 - c₁} x^{2c₁} / ζ(2)) * kappaTilde W x y c₁` up to
`O(y x^{1/2 + ε} + y^{1/2 + ε} x^{3/2 + ε} + y^ε x^{3 + ε} + y^{3/4} x^{1 + ε})`
for all `1 ≤ x ≤ y`. -/
theorem theorem_1_3_of_rh (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε c₁ : ℝ} (hε : 0 < ε) (hc₁ : 1 / 2 < c₁) (c₂ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 1 ≤ x → x ≤ y →
      ‖smoothedSecondMoment W x y -
        (((y * x ^ 2 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
            verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂ +
          ((y ^ (2 - c₁) * x ^ (2 * c₁) : ℝ) : ℂ) / riemannZeta 2 * kappaTilde W x y c₁)‖ ≤
        C * (y * x ^ (1 / 2 + ε) + y ^ (1 / 2 + ε) * x ^ (3 / 2 + ε) +
          y ^ ε * x ^ (3 + ε) + y ^ (3 / 4 : ℝ) * x ^ (1 + ε)) := by
  let ε₀ : ℝ := min ε (1 / 8)
  have hε₀ : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_le : ε₀ ≤ 1 / 8 := min_le_right _ _
  have hε₀_le_ε : ε₀ ≤ ε := min_le_left _ _
  let c₁' : ℝ := 1 + ε₀ / 8
  let c₂' : ℝ := 1 + ε₀ / 4
  have hc₁' : 1 < c₁' := by dsimp only [c₁']; linarith
  have hc₂' : 1 < c₂' := by dsimp only [c₂']; linarith
  have hne : c₁' ≠ c₂' := by dsimp only [c₁', c₂']; linarith
  have hsum : c₁' + c₂' < 3 := by dsimp only [c₁', c₂']; linarith
  have hdiff : |c₁' - c₂'| < 1 := by
    rw [show c₁' - c₂' = -(ε₀ / 8) by dsimp only [c₁', c₂']; ring, abs_neg,
      abs_of_pos (by positivity)]
    linarith
  have hc₁'_hi3 : c₁' < 3 / 2 - ε₀ / 2 := by dsimp only [c₁']; linarith
  have hc₁'₂' : c₁' < c₂' := by dsimp only [c₁', c₂']; linarith
  have hc₁'_hi4 : c₁' < 7 / 4 - ε₀ / 2 := by dsimp only [c₁']; linarith
  have hc₂'_hi4 : c₂' < 7 / 4 - ε₀ / 2 := by dsimp only [c₂']; linarith
  have hsumR : c₁' + c₂' < 9 / 4 := by dsimp only [c₁', c₂']; linarith
  obtain ⟨K₁, hK₁, hb₁⟩ := termC1_estimate_of_rh hRH hW_diff hW_supp hW_pos hε₀
    (by linarith) hc₁' (c₂ := c₂') (by dsimp only [c₁']; linarith)
    (by dsimp only [c₁', c₂']; linarith) c₂
  obtain ⟨K₂, hK₂, hb₂⟩ := termC2_estimate_of_rh hRH hW_diff hW_supp hW_pos hε₀ hc₁' hc₁'₂'
    (by dsimp only [c₂']; linarith)
  obtain ⟨K₃, hK₃, hb₃⟩ := termC3_sub_termC3Res_estimate_of_rh hRH hW_diff hW_supp hW_pos hε₀
    hc₁' hc₁'_hi3 hc₁'₂'
  obtain ⟨K₄, hK₄, hb₄⟩ := termC4_estimate_of_rh hRH hW_diff hW_supp hW_pos hε₀ hc₁' hc₁'_hi4
    hc₂' hc₂'_hi4 hsum
  obtain ⟨K₅, hK₅, hb₅⟩ := termR_estimate_of_rh hRH hW_diff hW_supp hW_pos hε₀
    (by linarith) hc₁' hc₂' hsumR
  refine ⟨K₁ + K₂ + K₃ + K₄ + K₅, by positivity, fun x y hx hxy ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hy1 : 1 ≤ y := hx.trans hxy
  have hy0 : 0 < y := by linarith
  have hsplit : smoothedSecondMoment W x y =
      termC1 W x y c₁' c₂' + termC2 W x y c₁' c₂' + termC3 W x y c₁' c₂' +
        termC4 W x y c₁' c₂' + termR W x y c₁' c₂' (3 / 4) :=
    smoothedSecondMoment_eq_sum_terms_of_rh hRH hx0 hy0 hc₁' hc₂' hne hsum hdiff
      (c₃' := 3 / 4) (by norm_num) (by dsimp only [c₁']; linarith)
      (by dsimp only [c₂']; linarith) (by dsimp only [c₁', c₂']; linarith)
      (by dsimp only [c₁', c₂']; linarith) hW_diff hW_supp hW_pos
  have htri := norm_sub_add_five_split _ _ _ _ _ _
    (((y * x ^ 2 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
      verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂)
    (((y ^ (2 - c₁) * x ^ (2 * c₁) : ℝ) : ℂ) / riemannZeta 2 * kappaTilde W x y c₁) hsplit
  have hres_eq : termC3Res W x y c₁' =
      ((y ^ (2 - c₁) * x ^ (2 * c₁) : ℝ) : ℂ) / riemannZeta 2 * kappaTilde W x y c₁ := by
    have hshift : termC3Res W x y c₁' = termC3Res W x y c₁ := by
      rcases le_or_gt c₁ c₁' with hle | hlt
      · exact termC3Res_shift_of_rh hRH hW_diff hW_supp hW_pos hx0 hy0 hc₁ hle
      · exact (termC3Res_shift_of_rh hRH hW_diff hW_supp hW_pos hx0 hy0
          (by linarith) hlt.le).symm
    rw [hshift, termC3Res_eq_kappaTilde W hx0 hy0 c₁]
  set T₁ : ℝ := y * x ^ (1 / 2 + ε)
  set T₂ : ℝ := y ^ (1 / 2 + ε) * x ^ (3 / 2 + ε)
  set T₃ : ℝ := y ^ ε * x ^ (3 + ε)
  set T₄ : ℝ := y ^ (3 / 4 : ℝ) * x ^ (1 + ε)
  set S : ℝ := T₁ + T₂ + T₃ + T₄
  have hT₁_nn : 0 ≤ T₁ := mul_nonneg hy0.le (Real.rpow_nonneg hx0.le _)
  have hT₂_nn : 0 ≤ T₂ := mul_nonneg (Real.rpow_nonneg hy0.le _) (Real.rpow_nonneg hx0.le _)
  have hT₃_nn : 0 ≤ T₃ := mul_nonneg (Real.rpow_nonneg hy0.le _) (Real.rpow_nonneg hx0.le _)
  have hT₄_nn : 0 ≤ T₄ := mul_nonneg (Real.rpow_nonneg hy0.le _) (Real.rpow_nonneg hx0.le _)
  have hC1_le : y * x ^ (1 / 2 + ε₀) ≤ S := by
    have hpow : y * x ^ (1 / 2 + ε₀) ≤ T₁ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hy0.le
    linarith
  have hC2_le : y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2) ≤ S := by
    have hpow : y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2) ≤ T₂ :=
      rpow_mul_rpow_le_of_le hx hy1 (by linarith) (by linarith)
    linarith
  have hC4_le : y ^ (-1 / 2 + ε₀) * x ^ (7 / 2 - ε₀) ≤ S := by
    have hpow : y ^ (-1 / 2 + ε₀) * x ^ (7 / 2 - ε₀) ≤ T₃ :=
      rpow_mul_rpow_le_of_x_le_y hx hxy (by linarith) (by linarith)
    linarith
  have hR_le : y ^ (3 / 4 : ℝ) * x ^ (1 + ε₀) ≤ S := by
    have hpow : y ^ (3 / 4 : ℝ) * x ^ (1 + ε₀) ≤ T₄ :=
      rpow_mul_rpow_le_of_le hx hy1 le_rfl (by linarith)
    linarith
  have e1 : ‖termC1 W x y c₁' c₂' - ((y * x ^ 2 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
      verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂‖ ≤ K₁ * S :=
    (hb₁ x y hx hy0).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hC1_le hK₁.le)
  have e2 : ‖termC2 W x y c₁' c₂'‖ ≤ K₂ * S :=
    (hb₂ x y hx0 hy0).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hC2_le hK₂.le)
  have e3 : ‖termC3 W x y c₁' c₂' -
      ((y ^ (2 - c₁) * x ^ (2 * c₁) : ℝ) : ℂ) / riemannZeta 2 * kappaTilde W x y c₁‖ ≤ K₃ * S := by
    rw [← hres_eq]
    exact (hb₃ x y hx0 hy0).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hC2_le hK₃.le)
  have e4 : ‖termC4 W x y c₁' c₂'‖ ≤ K₄ * S :=
    (hb₄ x y hx0 hy0).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hC4_le hK₄.le)
  have e5 : ‖termR W x y c₁' c₂' (3 / 4)‖ ≤ K₅ * S :=
    (hb₅ x y hx0 hy0).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hR_le hK₅.le)
  exact htri.trans (by linarith)

/-- **Specialization to `y = 2x²`**: assuming `RiemannHypothesis`, for any `ε > 0`, `1 / 2 < c₁`,
`c₂ : ℝ`, and smooth compactly supported weight `W` inside `(0, ∞)`,
`smoothedSecondMoment W x (2x²)` equals the sum of the primary main term and the secondary
`kappaTilde` term up to `O(x^{3 + ε})` for `x ≥ 1`. -/
theorem smoothedSecondMoment_two_mul_x_sq_eq_of_rh (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε c₁ : ℝ} (hε : 0 < ε) (hc₁ : 1 / 2 < c₁) (c₂ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖smoothedSecondMoment W x (2 * x ^ 2) -
        (((2 * x ^ 4 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
            verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂ +
          (((2 * x ^ 2) ^ (2 - c₁) * x ^ (2 * c₁) : ℝ) : ℂ) / riemannZeta 2 *
            kappaTilde W x (2 * x ^ 2) c₁)‖ ≤
        C * x ^ (3 + ε) := by
  obtain ⟨C₀, hC₀, hbd⟩ := theorem_1_3_of_rh hRH hW_diff hW_supp hW_pos
    (div_pos hε (by norm_num : (0 : ℝ) < 3)) hc₁ c₂
  let K : ℝ := 2 + 2 ^ (1 / 2 + ε / 3) + 2 ^ (ε / 3) + 2 ^ (3 / 4 : ℝ)
  refine ⟨C₀ * K, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hxy : x ≤ 2 * x ^ 2 := by nlinarith
  have h := hbd x (2 * x ^ 2) hx hxy
  rw [show 2 * x ^ 2 * x ^ 2 = 2 * x ^ 4 by ring] at h
  have h1 : (2 * x ^ 2) * x ^ (1 / 2 + ε / 3) ≤ 2 * x ^ (3 + ε) := by
    rw [← Real.rpow_one (2 * x ^ 2), two_mul_sq_rpow_mul_rpow hx0, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by norm_num)
  have h2 : (2 * x ^ 2) ^ (1 / 2 + ε / 3) * x ^ (3 / 2 + ε / 3) ≤
      2 ^ (1 / 2 + ε / 3) * x ^ (3 + ε) := by
    rw [two_mul_sq_rpow_mul_rpow hx0]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by positivity)
  have h3 : (2 * x ^ 2) ^ (ε / 3) * x ^ (3 + ε / 3) ≤ 2 ^ (ε / 3) * x ^ (3 + ε) := by
    rw [two_mul_sq_rpow_mul_rpow hx0]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by positivity)
  have h4 : (2 * x ^ 2) ^ (3 / 4 : ℝ) * x ^ (1 + ε / 3) ≤ 2 ^ (3 / 4 : ℝ) * x ^ (3 + ε) := by
    rw [two_mul_sq_rpow_mul_rpow hx0]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by positivity)
  have hsum : (2 * x ^ 2) * x ^ (1 / 2 + ε / 3) +
      (2 * x ^ 2) ^ (1 / 2 + ε / 3) * x ^ (3 / 2 + ε / 3) +
      (2 * x ^ 2) ^ (ε / 3) * x ^ (3 + ε / 3) +
      (2 * x ^ 2) ^ (3 / 4 : ℝ) * x ^ (1 + ε / 3) ≤ K * x ^ (3 + ε) := by
    dsimp only [K]; linarith
  exact h.trans ((mul_le_mul_of_nonneg_left hsum hC₀.le).trans_eq (by ring))

/-- **First asymptotic regime with `y^ε x^{3 - ε}` error bound**: assuming `RiemannHypothesis`,
for any `ε > 0`, `c₂ : ℝ`, and smooth compactly supported weight `W` inside `(0, ∞)`,
`smoothedSecondMoment W x y` equals the main term up to
`O(y^ε x^{3 - ε} + y^{3/2 - ε} x^{1 + 2ε})` for `1 ≤ x ≤ y ≤ x²`. -/
theorem theorem_1_2_part1_v3_of_rh (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε : ℝ} (hε : 0 < ε) (c₂ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x ^ 2 →
      ‖smoothedSecondMoment W x y -
        ((y * x ^ 2 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
          verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂‖ ≤
        C * (y ^ ε * x ^ (3 - ε) + y ^ (3 / 2 - ε) * x ^ (1 + 2 * ε)) := by
  obtain ⟨C, hC, hp1⟩ := theorem_1_2_part1_of_rh hRH hW_diff hW_supp hW_pos hε c₂
  refine ⟨C, hC, fun x y hx hxy hyx2 ↦ ?_⟩
  have hle : y ^ (-1 / 2 + ε) * x ^ (7 / 2 - ε) ≤ y ^ ε * x ^ (3 - ε) :=
    rpow_mul_rpow_le_of_x_le_y hx hxy (by linarith) (by linarith)
  exact (hp1 x y hx hxy hyx2).trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)

/-- **Combined asymptotic regimes (`y^ε x^{3 - ε}` Part 1 formulation)**: assuming
`RiemannHypothesis`, for any `ε > 0`, `c₂ : ℝ`, and smooth compactly supported weight `W` inside
`(0, ∞)`, both asymptotic regimes (`1 ≤ x ≤ y ≤ x²` and `1 ≤ x`, `x² ≤ y`) hold with a uniform
constant `C > 0`. -/
theorem theorem_1_2_v3_of_rh (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε : ℝ} (hε : 0 < ε) (c₂ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x ^ 2 →
        ‖smoothedSecondMoment W x y -
          ((y * x ^ 2 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
            verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂‖ ≤
          C * (y ^ ε * x ^ (3 - ε) + y ^ (3 / 2 - ε) * x ^ (1 + 2 * ε))) ∧
      (∀ x y : ℝ, 1 ≤ x → x ^ 2 ≤ y →
        ‖smoothedSecondMoment W x y -
          ((y * x ^ 2 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
            verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂‖ ≤
          C * (y * x ^ (1 / 2 + ε) + y ^ ε * x ^ (4 - 2 * ε))) := by
  obtain ⟨C, hC, hp1, hp2⟩ := theorem_1_2_of_rh hRH hW_diff hW_supp hW_pos hε c₂
  refine ⟨C, hC, fun x y hx hxy hyx2 ↦ ?_, hp2⟩
  have hle : y ^ (-1 / 2 + ε) * x ^ (7 / 2 - ε) ≤ y ^ ε * x ^ (3 - ε) :=
    rpow_mul_rpow_le_of_x_le_y hx hxy (by linarith) (by linarith)
  exact (hp1 x y hx hxy hyx2).trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)

/-- **Joint non-vacuity and main-term non-degeneracy witness for the refined expansion**:
instantiates `theorem_1_3_of_rh` on the smooth cutoff `W_U` at `U = 8`, proving jointly that the
primary main-term coefficient is bounded away from zero. -/
theorem theorem_1_3_nonvacuity_of_rh (hRH : RiemannHypothesis) {ε c₁ : ℝ} (hε : 0 < ε)
    (hc₁ : 1 / 2 < c₁) (c₂ : ℝ) :
    ∃ W : ℝ → ℝ, ∃ c₀ C : ℝ, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioo 0 1 ∧
      (∀ t, 0 ≤ W t ∧ W t ≤ 1) ∧ 0 < c₀ ∧ 0 < C ∧
      c₀ ≤ ‖mellinW W 1 *
        verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂ / riemannZeta 2‖ ∧
      (∀ x y : ℝ, 1 ≤ x → x ≤ y →
        ‖smoothedSecondMoment W x y -
          (((y * x ^ 2 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
              verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂ +
            ((y ^ (2 - c₁) * x ^ (2 * c₁) : ℝ) : ℂ) / riemannZeta 2 *
              kappaTilde W x y c₁)‖ ≤
          C * (y * x ^ (1 / 2 + ε) + y ^ (1 / 2 + ε) * x ^ (3 / 2 + ε) +
            y ^ ε * x ^ (3 + ε) + y ^ (3 / 4 : ℝ) * x ^ (1 + ε))) := by
  obtain ⟨W, hdiff, hsupp, htsupp, hrange, _, hm1, hmint⟩ :=
    exists_smoothCutoffFamily (U := 8) (by norm_num)
  have hpos : tsupport W ⊆ Set.Ioi 0 := htsupp.trans Set.Ioo_subset_Ioi_self
  obtain ⟨C, hC, hbd⟩ := theorem_1_3_of_rh hRH hdiff hsupp hpos hε hc₁ c₂
  have hm1_low : 3 / 4 ≤ ‖mellinW W 1‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (mellinW W 1)
    rw [norm_one, norm_sub_rev] at htri
    linarith [hm1]
  have hmint_low : 1 / 4 ≤ ‖verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂‖ := by
    have hmint' := hmint c₂
    rw [← verticalIntegral_def (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂] at hmint'
    have htri := norm_sub_norm_le (1 / 2 : ℂ)
      (verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂)
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    rw [hhalf, norm_sub_rev] at htri
    linarith [hmint']
  have hζ2_pos : 0 < ‖riemannZeta 2‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
  refine ⟨W, 3 / 16 * ‖riemannZeta 2‖⁻¹, C, hdiff, hsupp, htsupp, hrange,
    by positivity, hC, ?_, hbd⟩
  rw [norm_div, norm_mul, div_eq_mul_inv]
  have hmul : (3 / 4 : ℝ) * (1 / 4) ≤ ‖mellinW W 1‖ *
      ‖verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂‖ :=
    mul_le_mul hm1_low hmint_low (by norm_num) (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr (norm_nonneg _))).trans_eq' (by ring)

end RefinedAsymptotics

end Papers.arxiv_2506_18395
