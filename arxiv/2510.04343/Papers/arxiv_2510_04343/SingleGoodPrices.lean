module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. G. van Eck, Pieter Kleer, Johan S.
   H. van Leeuwaarden, "Robust Optimality of Bundling Goods Beyond Finite Variance",
   arXiv:2510.04343 (v2), https://arxiv.org/abs/2510.04343v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04343.SingleGoodRevenue
public import Papers.arxiv_2510_04343.SingleGoodCompetitiveRatio
public import Papers.arxiv_2510_04343.SingleGoodRegretUpperInner

/-!
# Single-Good Optimal Robust Prices and Strict Price Ordering

This module solves the outer minimax absolute regret posted-price problems under exact and
upper-bounded mean–MAD ambiguity and establishes the strict single-good price ordering
`p^*_{rev} < p^*_{cr} < p^*_{ar}` from Sections 3.2 and 7, Appendix B.3, and Appendix C of
van Eck, Kleer, and van Leeuwaarden (`arXiv:2510.04343v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_04343.singleGoodOptRegretValue`,
  `Papers.arxiv_2510_04343.singleGoodOptRegretPrice`,
  `Papers.arxiv_2510_04343.singleGoodPaperRegretPrice`: minimax single-good absolute regret
  value, least optimal posted price, and the piecewise price expression printed in the paper.
- `Papers.arxiv_2510_04343.singleGoodMaxRegret_at_optPrice`,
  `Papers.arxiv_2510_04343.singleGoodMaxRegret_at_paperPrice`,
  `Papers.arxiv_2510_04343.singleGoodOptRegretValue_le_singleGoodMaxRegret`,
  `Papers.arxiv_2510_04343.inf_sup_singleGoodRegret_eq`,
  `Papers.arxiv_2510_04343.singleGoodOptRegretPrice_isLeast`: attainment, lower bound, outer
  infimum formula, and least-minimizer characterization for exact-MAD absolute regret.
- `Papers.arxiv_2510_04343.singleGoodMaxRegret_eq_opt_iff_of_lt_threshold`,
  `Papers.arxiv_2510_04343.singleGoodMaxRegret_eq_opt_iff_of_mid`,
  `Papers.arxiv_2510_04343.singleGoodMaxRegret_eq_opt_iff_of_mu_le`,
  `Papers.arxiv_2510_04343.singleGoodOptRegretPrice_lt_singleGoodPaperRegretPrice`: exact
  characterization of the set of minimax-regret optimal prices across all three MAD regimes.
- `Papers.arxiv_2510_04343.tau1_le_singleGoodOptRegretPrice`,
  `Papers.arxiv_2510_04343.tau1_le_singleGoodPaperRegretPrice`,
  `Papers.arxiv_2510_04343.inf_singleGoodRev_at_optRegretPrice_eq_zero`,
  `Papers.arxiv_2510_04343.inf_singleGoodCR_at_optRegretPrice_eq_zero`: zero worst-case expected
  revenue and competitive ratio at the regret-optimal price for `(3 - √5) * μ ≤ d < 2 * μ`.
- `Papers.arxiv_2510_04343.singleGoodOptRegretUpperValue`,
  `Papers.arxiv_2510_04343.singleGoodOptRegretUpperPrice`,
  `Papers.arxiv_2510_04343.singleGoodMaxRegretUpper_at_optPrice`,
  `Papers.arxiv_2510_04343.singleGoodOptRegretUpperValue_lt_of_ne`,
  `Papers.arxiv_2510_04343.inf_sup_singleGoodRegretUpper_eq`,
  `Papers.arxiv_2510_04343.singleGoodOptRegretUpperPrice_isLeast`: outer minimax regret value,
  unique optimal posted price, and attainment under upper-bounded MAD ambiguity.
- `Papers.arxiv_2510_04343.meanMadAmbiguitySet_two_mul_eq_empty`,
  `Papers.arxiv_2510_04343.meanMadAmbiguitySet_one_two_eq_empty`,
  `Papers.arxiv_2510_04343.singleGoodMaxRegretUpper_two_mul_mean`,
  `Papers.arxiv_2510_04343.isLeast_singleGoodMaxRegretUpper_two_mul_mean`: boundary analysis at
  `d = 2 * μ`.
- `Papers.arxiv_2510_04343.singleGoodOptRevPrice_lt_singleGoodOptCRPrice`,
  `Papers.arxiv_2510_04343.singleGoodOptCRPrice_lt_singleGoodOptRegretPrice`,
  `Papers.arxiv_2510_04343.singleGoodOptCRPrice_lt_singleGoodPaperRegretPrice`,
  `Papers.arxiv_2510_04343.singleGoodOptCRPrice_lt_singleGoodOptRegretUpperPrice`,
  `Papers.arxiv_2510_04343.singleGood_prices_strict_lt`,
  `Papers.arxiv_2510_04343.erratum_price_cubic_roots`: strict ordering of optimal single-good
  prices and corrected cubic root factorization.

## Source correspondence

- `Main.tex` (`arXiv:2510.04343v2`):
  - Section 3.2: `singleGood_prices_strict_lt`,
    `singleGoodOptRevPrice_lt_singleGoodOptCRPrice`,
    `singleGoodOptCRPrice_lt_singleGoodOptRegretPrice`,
    `singleGoodOptCRPrice_lt_singleGoodPaperRegretPrice`.
  - Section 7 (, , `\eqref{eq:regret_price}`):
    `singleGoodOptRegretValue`, `singleGoodOptRegretPrice`, `singleGoodPaperRegretPrice`,
    `inf_sup_singleGoodRegret_eq`, `singleGoodOptRegretPrice_isLeast`,
    `inf_singleGoodRev_at_optRegretPrice_eq_zero`, `inf_singleGoodCR_at_optRegretPrice_eq_zero`.
  - Appendix B.3: `singleGoodMaxRegret_eq_opt_iff_of_lt_threshold`,
    `singleGoodMaxRegret_eq_opt_iff_of_mid`, `singleGoodMaxRegret_eq_opt_iff_of_mu_le`.
  - Appendix C Proposition (, `\eqref{eq:regret_price2}`):
    `singleGoodOptRegretUpperValue`, `singleGoodOptRegretUpperPrice`,
    `inf_sup_singleGoodRegretUpper_eq`, `singleGoodOptRegretUpperPrice_isLeast`,
    `singleGoodOptCRPrice_lt_singleGoodOptRegretUpperPrice`.

## Formalization Notes

1. For `μ < d < 2 * μ`, because the true inner worst-case regret in Case 3 has second branch
   `d / 2`, every price `p ∈ [μ, d * μ / (2 * μ - d)]` attains the minimax regret `d / 2`
   (`singleGoodMaxRegret_eq_opt_iff_of_mu_le`). Both `μ` (`singleGoodOptRegretPrice μ d`) and
   `μ * (μ / (2 * μ - d))` (`singleGoodPaperRegretPrice μ d`, printed in `\eqref{eq:regret_price}`)
   belong to this optimal interval, so `\eqref{eq:regret_price}` is indeed a valid minimax-regret
   minimizer (`singleGoodMaxRegret_at_paperPrice`); however, under the smallest-minimizer
   tie-breaking convention stated in Section 7, the least optimal price on `(μ, 2 * μ)` is `μ`
   rather than `μ * (μ / (2 * μ - d))` (`singleGoodOptRegretPrice_isLeast`,
   `singleGoodOptRegretPrice_lt_singleGoodPaperRegretPrice`).
2. In the proof of  in Section 7 (`Main.tex`, line 825), the largest root of
   `h(d) = 2 * μ * (2 * μ + d) ^ 2 - d * (6 * μ - d) ^ 2` is printed as `d_3 = (6 + 2 * √2) * μ`
   instead of `(6 + 4 * √2) * μ` (`erratum_price_cubic_roots`). This does not affect the sign of
   `h(d) < 0` on `((6 - 4 * √2) * μ, 2 * μ)`.
-/

public section

open MeasureTheory
open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2510_04343

/-! ### Algebraic Threshold and Branch Helpers -/

section AlgebraicHelpers

private lemma sqrt_five_props :
    2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 ∧ Real.sqrt 5 ^ 2 = 5 := by
  refine ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num), ?_, Real.sq_sqrt (by norm_num)⟩
  exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

private lemma regret_threshold_pos {μ : ℝ} (hμ : 0 < μ) :
    0 < (3 - Real.sqrt 5) * μ := by
  obtain ⟨_, hlt3, _⟩ := sqrt_five_props
  exact mul_pos (sub_pos.mpr hlt3) hμ

private lemma regret_threshold_lt_mu {μ : ℝ} (hμ : 0 < μ) :
    (3 - Real.sqrt 5) * μ < μ := by
  obtain ⟨hgt2, _, _⟩ := sqrt_five_props
  nlinarith

private lemma cr_threshold_lt_regret_threshold {μ : ℝ} (hμ : 0 < μ) :
    (2 * Real.sqrt 5 - 4) * μ < (3 - Real.sqrt 5) * μ := by
  have h35 : 3 * Real.sqrt 5 < 7 := by
    have hsq : (3 * Real.sqrt 5) ^ 2 < 7 ^ 2 := by
      rw [mul_pow, sqrt_five_props.2.2]
      norm_num
    nlinarith [Real.sqrt_nonneg 5]
  nlinarith

private lemma quad_regret_factor (μ d : ℝ) :
    d ^ 2 - 6 * μ * d + 4 * μ ^ 2 =
      (d - (3 - Real.sqrt 5) * μ) * (d - (3 + Real.sqrt 5) * μ) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := sqrt_five_props.2.2
  calc
    d ^ 2 - 6 * μ * d + 4 * μ ^ 2
        = d ^ 2 - 6 * μ * d + (9 - Real.sqrt 5 ^ 2) * μ ^ 2 := by rw [h5]; ring
    _ = (d - (3 - Real.sqrt 5) * μ) * (d - (3 + Real.sqrt 5) * μ) := by ring

private lemma quad_regret_nonneg_iff {μ d : ℝ} (hμ : 0 < μ) (hd : d < 2 * μ) :
    0 ≤ d ^ 2 - 6 * μ * d + 4 * μ ^ 2 ↔ d ≤ (3 - Real.sqrt 5) * μ := by
  obtain ⟨hgt2, _, _⟩ := sqrt_five_props
  have hneg : d - (3 + Real.sqrt 5) * μ < 0 := by nlinarith
  rw [quad_regret_factor]
  constructor
  · intro h
    by_contra hlt
    have hpos : 0 < d - (3 - Real.sqrt 5) * μ := sub_pos.mpr (not_le.mp hlt)
    nlinarith
  · intro hle
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) hneg.le

private lemma quad_regret_pos_iff {μ d : ℝ} (hμ : 0 < μ) (hd : d < 2 * μ) :
    0 < d ^ 2 - 6 * μ * d + 4 * μ ^ 2 ↔ d < (3 - Real.sqrt 5) * μ := by
  obtain ⟨hgt2, _, _⟩ := sqrt_five_props
  have hneg : d - (3 + Real.sqrt 5) * μ < 0 := by nlinarith
  rw [quad_regret_factor]
  constructor
  · intro h
    by_contra hle
    have hnn : 0 ≤ d - (3 - Real.sqrt 5) * μ := sub_nonneg.mpr (not_lt.mp hle)
    nlinarith
  · intro hlt
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) hneg

private lemma sqrt_half_le_tau1_iff {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d) (hd : d < 2 * μ) :
    Real.sqrt (2 * μ * d) / 2 ≤ μ - d / 2 ↔ d ≤ (3 - Real.sqrt 5) * μ := by
  have h2μd : 0 < 2 * μ - d := sub_pos.mpr hd
  have hsq : Real.sqrt (2 * μ * d) ^ 2 = 2 * μ * d := Real.sq_sqrt (by positivity)
  rw [← quad_regret_nonneg_iff hμ hd]
  constructor
  · intro hle
    have hs : Real.sqrt (2 * μ * d) ≤ 2 * μ - d := by linarith
    have hpow : Real.sqrt (2 * μ * d) ^ 2 ≤ (2 * μ - d) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
    nlinarith
  · intro hq
    have hpow : Real.sqrt (2 * μ * d) ^ 2 ≤ (2 * μ - d) ^ 2 := by nlinarith
    have hs : Real.sqrt (2 * μ * d) ≤ 2 * μ - d := by
      nlinarith [Real.sqrt_nonneg (2 * μ * d)]
    linarith

private lemma sqrt_half_lt_tau1_iff {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d) (hd : d < 2 * μ) :
    Real.sqrt (2 * μ * d) / 2 < μ - d / 2 ↔ d < (3 - Real.sqrt 5) * μ := by
  have h2μd : 0 < 2 * μ - d := sub_pos.mpr hd
  have hsq : Real.sqrt (2 * μ * d) ^ 2 = 2 * μ * d := Real.sq_sqrt (by positivity)
  rw [← quad_regret_pos_iff hμ hd]
  constructor
  · intro hlt
    have hs : Real.sqrt (2 * μ * d) < 2 * μ - d := by linarith
    have hpow : Real.sqrt (2 * μ * d) ^ 2 < (2 * μ - d) ^ 2 :=
      pow_lt_pow_left₀ hs (Real.sqrt_nonneg _) (by decide)
    nlinarith
  · intro hq
    have hpow : Real.sqrt (2 * μ * d) ^ 2 < (2 * μ - d) ^ 2 := by nlinarith
    have hs : Real.sqrt (2 * μ * d) < 2 * μ - d := by
      nlinarith [Real.sqrt_nonneg (2 * μ * d)]
    linarith

private lemma sqrt_half_eq_tau1_at_threshold {μ : ℝ} (hμ : 0 < μ) :
    let d := (3 - Real.sqrt 5) * μ
    Real.sqrt (2 * μ * d) / 2 = μ - d / 2 := by
  intro d
  have hd₀ : 0 ≤ d := (regret_threshold_pos hμ).le
  have hd : d < 2 * μ := (regret_threshold_lt_mu hμ).trans (by linarith)
  refine le_antisymm ((sqrt_half_le_tau1_iff hμ hd₀ hd).mpr le_rfl) ?_
  by_contra hlt
  exact ((sqrt_half_lt_tau1_iff hμ hd₀ hd).mp ( not_le.mp hlt)).ne rfl

private lemma case1_price_branches {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ) :
    let p₁ := μ * ((2 * μ - Real.sqrt (2 * μ * d)) / (2 * μ - d))
    0 < p₁ ∧ p₁ < μ ∧
      d * p₁ / (2 * (μ - p₁)) = Real.sqrt (2 * μ * d) / 2 ∧
      μ - p₁ + d * p₁ / (2 * μ) = Real.sqrt (2 * μ * d) / 2 := by
  dsimp only
  set s : ℝ := Real.sqrt (2 * μ * d)
  set p₁ : ℝ := μ * ((2 * μ - s) / (2 * μ - d))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 2 * μ * d := Real.sq_sqrt (by positivity)
  have hs_lt : s < 2 * μ := by
    have hpow : s ^ 2 < (2 * μ) ^ 2 := by nlinarith
    nlinarith
  have hd_lt_s : d < s := by
    have hpow : d ^ 2 < s ^ 2 := by nlinarith
    nlinarith
  have h2μd : 0 < 2 * μ - d := sub_pos.mpr hd
  have hp₁_pos : 0 < p₁ := mul_pos hμ (div_pos (sub_pos.mpr hs_lt) h2μd)
  have hμ_sub : μ - p₁ = μ * (s - d) / (2 * μ - d) := by
    dsimp [p₁]
    rw [eq_div_iff h2μd.ne', sub_mul, mul_assoc, div_mul_cancel₀ _ h2μd.ne']
    ring
  have hμ_sub_pos : 0 < μ - p₁ := by
    rw [hμ_sub]
    exact div_pos (mul_pos hμ (sub_pos.mpr hd_lt_s)) h2μd
  have hp₁_lt_μ : p₁ < μ := sub_pos.mp hμ_sub_pos
  have hcancel1 : p₁ * (2 * μ - d) = μ * (2 * μ - s) := by
    dsimp [p₁]; rw [mul_assoc, div_mul_cancel₀ _ h2μd.ne']
  refine ⟨hp₁_pos, hp₁_lt_μ, ?_, ?_⟩
  · rw [hμ_sub, div_eq_div_iff (by positivity) two_ne_zero]
    have hcancel2 : (μ * (s - d) / (2 * μ - d)) * (2 * μ - d) = μ * (s - d) :=
      div_mul_cancel₀ _ h2μd.ne'
    apply mul_right_cancel₀ h2μd.ne'
    linear_combination 2 * d * hcancel1 - 2 * s * hcancel2 - 2 * μ * hs_sq
  · apply mul_right_cancel₀ (show 2 * μ ≠ 0 by positivity)
    have hdiv : d * p₁ / (2 * μ) * (2 * μ) = d * p₁ := div_mul_cancel₀ _ (by positivity)
    linear_combination -hcancel1 + hdiv

private lemma case1_price_le_tau1_iff {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ) :
    μ * ((2 * μ - Real.sqrt (2 * μ * d)) / (2 * μ - d)) ≤ μ - d / 2 ↔
      d ≤ (3 - Real.sqrt 5) * μ := by
  obtain ⟨_, hp₁_lt_μ, hfl, _⟩ := case1_price_branches hμ hd₀ hd
  set p₁ := μ * ((2 * μ - Real.sqrt (2 * μ * d)) / (2 * μ - d))
  have hμp : 0 < μ - p₁ := sub_pos.mpr hp₁_lt_μ
  have hid : (μ - d / 2) - d * p₁ / (2 * (μ - p₁)) =
      μ * ((μ - d / 2) - p₁) / (μ - p₁) := by
    rw [eq_div_iff hμp.ne']
    have hcancel : (d * p₁ / (2 * (μ - p₁))) * (μ - p₁) = d * p₁ / 2 := by
      rw [← div_div, div_mul_cancel₀ _ hμp.ne']
    linear_combination -hcancel
  rw [hfl] at hid
  rw [← sqrt_half_le_tau1_iff hμ hd₀.le hd]
  constructor
  · intro hp
    have hnn : 0 ≤ μ * ((μ - d / 2) - p₁) / (μ - p₁) :=
      div_nonneg (mul_nonneg hμ.le (sub_nonneg.mpr hp)) hμp.le
    linarith
  · intro hs
    have hnn : 0 ≤ μ * ((μ - d / 2) - p₁) / (μ - p₁) := by linarith
    have hmul : 0 ≤ μ * ((μ - d / 2) - p₁) := by
      have h := (le_div_iff₀ hμp).mp hnn
      linarith
    nlinarith

private lemma case1_price_eq_mid_at_threshold {μ : ℝ} (hμ : 0 < μ) :
    let d := (3 - Real.sqrt 5) * μ
    μ * ((2 * μ - Real.sqrt (2 * μ * d)) / (2 * μ - d)) = μ * (d / (2 * μ - d)) := by
  intro d
  have hd₀ : 0 < d := regret_threshold_pos hμ
  have hd : d < 2 * μ := (regret_threshold_lt_mu hμ).trans (by linarith)
  have hs : Real.sqrt (2 * μ * d) / 2 = μ - d / 2 := sqrt_half_eq_tau1_at_threshold hμ
  have h2s : 2 * μ - Real.sqrt (2 * μ * d) = d := by linarith
  rw [h2s]

end AlgebraicHelpers

/-! ### Exact-MAD Outer Minimax Absolute Regret -/

section ExactRegretOuter

/-- Optimal minimax single-good absolute regret value over
`ProbabilityTheory.meanMadAmbiguitySet μ d`. -/
noncomputable def singleGoodOptRegretValue (μ d : ℝ) : ℝ :=
  if d ≤ (3 - Real.sqrt 5) * μ then
    Real.sqrt (2 * μ * d) / 2
  else if d ≤ μ then
    μ - d / 2
  else
    d / 2

/-- Unfolding formula for `Papers.arxiv_2510_04343.singleGoodOptRegretValue`. -/
lemma singleGoodOptRegretValue_def (μ d : ℝ) :
    singleGoodOptRegretValue μ d =
      if d ≤ (3 - Real.sqrt 5) * μ then
        Real.sqrt (2 * μ * d) / 2
      else if d ≤ μ then
        μ - d / 2
      else
        d / 2 := by
  rfl

/-- Boundary value of `singleGoodOptRegretValue` at `d = 0`. -/
lemma singleGoodOptRegretValue_zero (μ : ℝ) :
    singleGoodOptRegretValue μ 0 = 0 := by
  rw [singleGoodOptRegretValue_def]
  obtain ⟨_, hlt3, _⟩ := sqrt_five_props
  split_ifs with h1 h2
  · simp
  · exfalso; nlinarith
  · norm_num

/-- Strict positivity of `singleGoodOptRegretValue μ d` for `0 < μ` and `0 < d < 2 * μ`. -/
theorem singleGoodOptRegretValue_pos {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 < d) :
    0 < singleGoodOptRegretValue μ d := by
  rw [singleGoodOptRegretValue_def]
  split_ifs with h1 h2
  · exact div_pos (Real.sqrt_pos.mpr (by positivity)) two_pos
  · linarith
  · positivity

/-- Nonnegativity of `singleGoodOptRegretValue μ d` for `0 < μ` and `0 ≤ d`. -/
theorem singleGoodOptRegretValue_nonneg {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d) :
    0 ≤ singleGoodOptRegretValue μ d := by
  rcases eq_or_lt_of_le hd₀ with rfl | hd_pos
  · simp [singleGoodOptRegretValue_zero]
  · exact (singleGoodOptRegretValue_pos hμ hd_pos).le

/-- Least optimal posted price minimizing worst-case single-good absolute regret over
`ProbabilityTheory.meanMadAmbiguitySet μ d` under the smallest-minimizer tie-breaking rule. -/
noncomputable def singleGoodOptRegretPrice (μ d : ℝ) : ℝ :=
  if d ≤ (3 - Real.sqrt 5) * μ then
    μ * ((2 * μ - Real.sqrt (2 * μ * d)) / (2 * μ - d))
  else if d ≤ μ then
    μ * (d / (2 * μ - d))
  else
    μ

/-- Unfolding formula for `Papers.arxiv_2510_04343.singleGoodOptRegretPrice`. -/
lemma singleGoodOptRegretPrice_def (μ d : ℝ) :
    singleGoodOptRegretPrice μ d =
      if d ≤ (3 - Real.sqrt 5) * μ then
        μ * ((2 * μ - Real.sqrt (2 * μ * d)) / (2 * μ - d))
      else if d ≤ μ then
        μ * (d / (2 * μ - d))
      else
        μ := by
  rfl

/-- Boundary value of `singleGoodOptRegretPrice` at `d = 0` for `0 < μ`. -/
lemma singleGoodOptRegretPrice_zero {μ : ℝ} (hμ : 0 < μ) :
    singleGoodOptRegretPrice μ 0 = μ := by
  rw [singleGoodOptRegretPrice_def,
    ite_eq_left_iff.mpr fun h ↦ absurd (regret_threshold_pos hμ).le h]
  have h2μ : 2 * μ ≠ 0 := by positivity
  simp [h2μ]

/-- Piecewise posted-price formula printed in `\eqref{eq:regret_price}` for single-good absolute
regret over `ProbabilityTheory.meanMadAmbiguitySet μ d`. -/
noncomputable def singleGoodPaperRegretPrice (μ d : ℝ) : ℝ :=
  if d ≤ (3 - Real.sqrt 5) * μ then
    μ * ((2 * μ - Real.sqrt (2 * μ * d)) / (2 * μ - d))
  else if d ≤ μ then
    μ * (d / (2 * μ - d))
  else
    μ * (μ / (2 * μ - d))

/-- Unfolding formula for `Papers.arxiv_2510_04343.singleGoodPaperRegretPrice`. -/
lemma singleGoodPaperRegretPrice_def (μ d : ℝ) :
    singleGoodPaperRegretPrice μ d =
      if d ≤ (3 - Real.sqrt 5) * μ then
        μ * ((2 * μ - Real.sqrt (2 * μ * d)) / (2 * μ - d))
      else if d ≤ μ then
        μ * (d / (2 * μ - d))
      else
        μ * (μ / (2 * μ - d)) := by
  rfl

/-- Boundary value of `singleGoodPaperRegretPrice` at `d = 0` for `0 < μ`. -/
lemma singleGoodPaperRegretPrice_zero {μ : ℝ} (hμ : 0 < μ) :
    singleGoodPaperRegretPrice μ 0 = μ := by
  rw [singleGoodPaperRegretPrice_def,
    ite_eq_left_iff.mpr fun h ↦ absurd (regret_threshold_pos hμ).le h]
  have h2μ : 2 * μ ≠ 0 := by positivity
  simp [h2μ]

/-- Strict positivity of `singleGoodOptRegretPrice μ d` for `0 < μ` and `0 ≤ d < 2 * μ`. -/
theorem singleGoodOptRegretPrice_pos {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d) (hd : d < 2 * μ) :
    0 < singleGoodOptRegretPrice μ d := by
  rcases eq_or_lt_of_le hd₀ with rfl | hd_pos
  · rwa [singleGoodOptRegretPrice_zero hμ]
  · rw [singleGoodOptRegretPrice_def]
    split_ifs with h1 h2
    · exact (case1_price_branches hμ hd_pos hd).1
    · exact mul_pos hμ (div_pos hd_pos (sub_pos.mpr hd))
    · exact hμ

/-- Strict positivity of `singleGoodPaperRegretPrice μ d` for `0 < μ` and `0 ≤ d < 2 * μ`. -/
theorem singleGoodPaperRegretPrice_pos {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d) (hd : d < 2 * μ) :
    0 < singleGoodPaperRegretPrice μ d := by
  rcases eq_or_lt_of_le hd₀ with rfl | hd_pos
  · rwa [singleGoodPaperRegretPrice_zero hμ]
  · rw [singleGoodPaperRegretPrice_def]
    split_ifs with h1 h2
    · exact (case1_price_branches hμ hd_pos hd).1
    · exact mul_pos hμ (div_pos hd_pos (sub_pos.mpr hd))
    · exact mul_pos hμ (div_pos hμ (sub_pos.mpr hd))

/-- For `μ < d < 2 * μ`, `singleGoodOptRegretPrice μ d` is strictly smaller than
`singleGoodPaperRegretPrice μ d`. -/
theorem singleGoodOptRegretPrice_lt_singleGoodPaperRegretPrice {μ d : ℝ} (hμ : 0 < μ)
    (hμd : μ < d) (hd : d < 2 * μ) :
    singleGoodOptRegretPrice μ d < singleGoodPaperRegretPrice μ d := by
  have hnot1 : ¬ d ≤ (3 - Real.sqrt 5) * μ := not_le.mpr ((regret_threshold_lt_mu hμ).trans hμd)
  have hnot2 : ¬ d ≤ μ := not_le.mpr hμd
  rw [singleGoodOptRegretPrice_def, singleGoodPaperRegretPrice_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2)]
  have hgt1 : 1 < μ / (2 * μ - d) := (one_lt_div (sub_pos.mpr hd)).mpr (by linarith)
  exact lt_mul_of_one_lt_right hμ hgt1

private lemma mid_price_bounds {μ d : ℝ} (hμ : 0 < μ) (hd_ge : (3 - Real.sqrt 5) * μ ≤ d)
    (hd_le : d ≤ μ) :
    μ - d / 2 ≤ μ * (d / (2 * μ - d)) ∧ μ * (d / (2 * μ - d)) ≤ μ := by
  have hd : d < 2 * μ := by linarith
  have h2μd : 0 < 2 * μ - d := sub_pos.mpr hd
  have hq : d ^ 2 - 6 * μ * d + 4 * μ ^ 2 ≤ 0 := by
    by_contra hpos
    have hlt := (quad_regret_pos_iff hμ hd).mp (not_le.mp hpos)
    linarith
  refine ⟨?_, ?_⟩
  · have hdiff : μ * (d / (2 * μ - d)) - (μ - d / 2) =
        -(d ^ 2 - 6 * μ * d + 4 * μ ^ 2) / (2 * (2 * μ - d)) := by
      field_simp [h2μd.ne']
      ring
    have hnn : 0 ≤ -(d ^ 2 - 6 * μ * d + 4 * μ ^ 2) / (2 * (2 * μ - d)) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  · have hle1 : d / (2 * μ - d) ≤ 1 := (div_le_one h2μd).mpr (by linarith)
    nlinarith

private lemma singleGoodMaxRegret_eq_mid_on_Icc {μ d p : ℝ} (hμ : 0 < μ)
    (hd_ge : (3 - Real.sqrt 5) * μ ≤ d) (hd_le : d ≤ μ)
    (hp_ge : μ * (d / (2 * μ - d)) ≤ p) (hp_le : p ≤ μ) :
    singleGoodMaxRegret μ d p = μ - d / 2 := by
  have hd₀ : 0 < d := (regret_threshold_pos hμ).trans_le hd_ge
  have hd : d < 2 * μ := by linarith
  have h2μd : 0 < 2 * μ - d := sub_pos.mpr hd
  obtain ⟨hτ₁_le, _⟩ := mid_price_bounds hμ hd_ge hd_le
  have hp₀ : 0 ≤ p := (by linarith : 0 ≤ μ - d / 2).trans (hτ₁_le.trans hp_ge)
  have hfr_diff : (μ - p + d * p / (2 * μ)) - (μ - d / 2) =
      ((2 * μ - d) / (2 * μ)) * (μ * (d / (2 * μ - d)) - p) := by
    have hc : ((2 * μ - d) / (2 * μ)) * (μ * (d / (2 * μ - d))) = d / 2 := by
      apply mul_right_cancel₀ (show (2 * μ) * (2 * μ - d) ≠ 0 by positivity)
      have h1 : (2 * μ - d) / (2 * μ) * (2 * μ) = 2 * μ - d := div_mul_cancel₀ _ (by positivity)
      have h2 : d / (2 * μ - d) * (2 * μ - d) = d := div_mul_cancel₀ _ h2μd.ne'
      calc
        ((2 * μ - d) / (2 * μ)) * (μ * (d / (2 * μ - d))) * ((2 * μ) * (2 * μ - d))
            = ((2 * μ - d) / (2 * μ) * (2 * μ)) * μ * (d / (2 * μ - d) * (2 * μ - d)) := by ring
        _ = (2 * μ - d) * μ * d := by rw [h1, h2]
        _ = (d / 2) * ((2 * μ) * (2 * μ - d)) := by ring
    rw [mul_sub, hc]
    field_simp [hμ.ne']
    ring
  have hfr_le : μ - p + d * p / (2 * μ) ≤ μ - d / 2 := by
    have hnp : ((2 * μ - d) / (2 * μ)) * (μ * (d / (2 * μ - d)) - p) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg h2μd.le (by positivity)) (sub_nonpos.mpr hp_ge)
    linarith
  rw [sup_singleGoodRegret_eq hμ hd₀ hd hp₀]
  split_ifs with h1
  · have hp_eq : p = μ - d / 2 := le_antisymm h1 (hτ₁_le.trans hp_ge)
    have hfl : d * p / (2 * (μ - p)) = μ - d / 2 := by
      rw [hp_eq]
      field_simp [hd₀.ne']
      ring
    rw [hfl, max_eq_left hfr_le]
  · exact max_eq_left hfr_le

private lemma singleGoodMaxRegret_eq_high_on_Icc {μ d p : ℝ} (hμ : 0 < μ)
    (hd_ge : μ ≤ d) (hd : d < 2 * μ)
    (hp_ge : μ ≤ p) (hp_le : p ≤ d * μ / (2 * μ - d)) :
    singleGoodMaxRegret μ d p = d / 2 := by
  have hd₀ : 0 < d := hμ.trans_le hd_ge
  have hp₀ : 0 ≤ p := hμ.le.trans hp_ge
  have h2μd : 0 < 2 * μ - d := sub_pos.mpr hd
  rw [sup_singleGoodRegret_eq hμ hd₀ hd hp₀]
  have hnot1 : ¬ p ≤ μ - d / 2 := by linarith
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1)]
  split_ifs with h2 h3
  · have hp_eq : p = μ := le_antisymm h2 hp_ge
    rw [hp_eq]
    have hr : μ - μ + d * μ / (2 * μ) = d / 2 := by
      rw [sub_self, zero_add, div_eq_div_iff (by positivity) two_ne_zero]; ring
    rw [hr, max_eq_right (by linarith)]
  · have hleft : (μ - d / 2) * (p / μ) ≤ d / 2 := by
      have hid : (μ - d / 2) * (p / μ) = p * (2 * μ - d) / (2 * μ) := by
        field_simp [hμ.ne']
      rw [hid, div_le_div_iff₀ (by positivity) two_pos]
      have hmul : p * (2 * μ - d) ≤ d * μ := (le_div_iff₀ h2μd).mp hp_le
      linarith
    exact max_eq_right hleft
  · exfalso
    have hlt : d * μ / (2 * μ - d) < μ + d * μ / (2 * μ - d) := by linarith
    linarith

/-- At `p = singleGoodOptRegretPrice μ d`, the worst-case single-good absolute regret equals
`singleGoodOptRegretValue μ d` (`0 < μ`, `0 ≤ d < 2 * μ`). -/
theorem singleGoodMaxRegret_at_optPrice {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d) (hd : d < 2 * μ) :
    singleGoodMaxRegret μ d (singleGoodOptRegretPrice μ d) = singleGoodOptRegretValue μ d := by
  rcases eq_or_lt_of_le hd₀ with rfl | hd_pos
  · rw [singleGoodOptRegretPrice_zero hμ, singleGoodOptRegretValue_zero,
      sup_singleGoodRegret_zero_mad hμ hμ.le]
    simp
  · rw [singleGoodOptRegretPrice_def, singleGoodOptRegretValue_def]
    split_ifs with h1 h2
    · obtain ⟨hp₁_pos, _, hfl, hfr⟩ := case1_price_branches hμ hd_pos hd
      have hp₁_le : μ * ((2 * μ - Real.sqrt (2 * μ * d)) / (2 * μ - d)) ≤ μ - d / 2 :=
        (case1_price_le_tau1_iff hμ hd_pos hd).mpr h1
      rw [sup_singleGoodRegret_eq hμ hd_pos hd hp₁_pos.le,
        ite_eq_left_iff.mpr (fun h ↦ absurd hp₁_le h), hfl, hfr, max_self]
    · obtain ⟨_, hp₂_le⟩ := mid_price_bounds hμ (not_le.mp h1).le h2
      exact singleGoodMaxRegret_eq_mid_on_Icc hμ (not_le.mp h1).le h2 le_rfl hp₂_le
    · have hμd : μ < d := not_le.mp h2
      have hμ_le : μ ≤ d * μ / (2 * μ - d) := by
        rw [le_div_iff₀ (sub_pos.mpr hd)]
        nlinarith
      exact singleGoodMaxRegret_eq_high_on_Icc hμ hμd.le hd le_rfl hμ_le

/-- At `p = singleGoodPaperRegretPrice μ d` (`\eqref{eq:regret_price}`), the worst-case
single-good absolute regret also equals `singleGoodOptRegretValue μ d` (`0 < μ`, `0 ≤ d < 2 * μ`).
-/
theorem singleGoodMaxRegret_at_paperPrice {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d) (hd : d < 2 * μ) :
    singleGoodMaxRegret μ d (singleGoodPaperRegretPrice μ d) = singleGoodOptRegretValue μ d := by
  by_cases hle : d ≤ μ
  · have heq : singleGoodPaperRegretPrice μ d = singleGoodOptRegretPrice μ d := by
      rw [singleGoodPaperRegretPrice_def, singleGoodOptRegretPrice_def]
      split_ifs <;> rfl
    rw [heq]
    exact singleGoodMaxRegret_at_optPrice hμ hd₀ hd
  · have hμd : μ < d := not_le.mp hle
    have hnot1 : ¬ d ≤ (3 - Real.sqrt 5) * μ :=
      not_le.mpr ((regret_threshold_lt_mu hμ).trans hμd)
    rw [singleGoodPaperRegretPrice_def, singleGoodOptRegretValue_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hle),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hle)]
    have h2μd : 0 < 2 * μ - d := sub_pos.mpr hd
    have hge_μ : μ ≤ μ * (μ / (2 * μ - d)) :=
      le_mul_of_one_le_right hμ.le ((one_le_div h2μd).mpr (by linarith))
    have hle_top : μ * (μ / (2 * μ - d)) ≤ d * μ / (2 * μ - d) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right h2μd]
      nlinarith
    exact singleGoodMaxRegret_eq_high_on_Icc hμ hμd.le hd hge_μ hle_top

private lemma singleGoodOptRegretValue_lt_of_lt_optPrice {μ d p : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d)
    (hd : d < 2 * μ) (hp : 0 ≤ p) (hlt : p < singleGoodOptRegretPrice μ d) :
    singleGoodOptRegretValue μ d < singleGoodMaxRegret μ d p := by
  rcases eq_or_lt_of_le hd₀ with rfl | hd_pos
  · rw [singleGoodOptRegretPrice_zero hμ] at hlt
    rw [singleGoodOptRegretValue_zero, sup_singleGoodRegret_zero_mad hμ hp,
      ite_eq_left_iff.mpr (fun h ↦ absurd hlt.le h)]
    linarith
  · have h2μd : 0 < 2 * μ - d := sub_pos.mpr hd
    rw [singleGoodOptRegretPrice_def] at hlt
    rw [singleGoodOptRegretValue_def, sup_singleGoodRegret_eq hμ hd_pos hd hp]
    split_ifs at hlt with h1 h2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
      have hp₁_le : μ * ((2 * μ - Real.sqrt (2 * μ * d)) / (2 * μ - d)) ≤ μ - d / 2 :=
        (case1_price_le_tau1_iff hμ hd_pos hd).mpr h1
      have hp_τ₁ : p ≤ μ - d / 2 := hlt.le.trans hp₁_le
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp_τ₁ h)]
      obtain ⟨_, _, _, hfr⟩ := case1_price_branches hμ hd_pos hd
      have hfr_gt : Real.sqrt (2 * μ * d) / 2 < μ - p + d * p / (2 * μ) := by
        rw [← hfr]
        have hdiff : (μ - p + d * p / (2 * μ)) -
            (μ - μ * ((2 * μ - Real.sqrt (2 * μ * d)) / (2 * μ - d)) +
              d * (μ * ((2 * μ - Real.sqrt (2 * μ * d)) / (2 * μ - d))) / (2 * μ)) =
            ((2 * μ - d) / (2 * μ)) *
              (μ * ((2 * μ - Real.sqrt (2 * μ * d)) / (2 * μ - d)) - p) := by
          field_simp [hμ.ne']
          ring
        have hpos : 0 < ((2 * μ - d) / (2 * μ)) *
            (μ * ((2 * μ - Real.sqrt (2 * μ * d)) / (2 * μ - d)) - p) :=
          mul_pos (div_pos h2μd (by positivity)) (sub_pos.mpr hlt)
        linarith
      exact hfr_gt.trans_le (le_max_right _ _)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
      obtain ⟨_, hp₂_le⟩ := mid_price_bounds hμ (not_le.mp h1).le h2
      have hp_le_μ : p ≤ μ := hlt.le.trans hp₂_le
      have hfr_gt : μ - d / 2 < μ - p + d * p / (2 * μ) := by
        have hc : ((2 * μ - d) / (2 * μ)) * (μ * (d / (2 * μ - d))) = d / 2 := by
          apply mul_right_cancel₀ (show (2 * μ) * (2 * μ - d) ≠ 0 by positivity)
          have h1 : (2 * μ - d) / (2 * μ) * (2 * μ) = 2 * μ - d :=
            div_mul_cancel₀ _ (by positivity)
          have h2 : d / (2 * μ - d) * (2 * μ - d) = d := div_mul_cancel₀ _ h2μd.ne'
          calc
            ((2 * μ - d) / (2 * μ)) * (μ * (d / (2 * μ - d))) * ((2 * μ) * (2 * μ - d))
                = ((2 * μ - d) / (2 * μ) * (2 * μ)) * μ * (d / (2 * μ - d) * (2 * μ - d)) := by ring
            _ = (2 * μ - d) * μ * d := by rw [h1, h2]
            _ = (d / 2) * ((2 * μ) * (2 * μ - d)) := by ring
        have hdiff : (μ - p + d * p / (2 * μ)) - (μ - d / 2) =
            ((2 * μ - d) / (2 * μ)) * (μ * (d / (2 * μ - d)) - p) := by
          rw [mul_sub, hc]
          field_simp [hμ.ne']
          ring
        have hpos : 0 < ((2 * μ - d) / (2 * μ)) * (μ * (d / (2 * μ - d)) - p) :=
          mul_pos (div_pos h2μd (by positivity)) (sub_pos.mpr hlt)
        linarith
      split_ifs with hb1
      · exact hfr_gt.trans_le (le_max_right _ _)
      · exact hfr_gt.trans_le (le_max_right _ _)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
      have hp_le_μ : p ≤ μ := hlt.le
      have hfr_gt : d / 2 < μ - p + d * p / (2 * μ) := by
        have hdiff : (μ - p + d * p / (2 * μ)) - d / 2 =
            ((2 * μ - d) / (2 * μ)) * (μ - p) := by
          field_simp [hμ.ne']
          ring
        have hpos : 0 < ((2 * μ - d) / (2 * μ)) * (μ - p) :=
          mul_pos (div_pos h2μd (by positivity)) (sub_pos.mpr hlt)
        linarith
      split_ifs with hb1
      · exact hfr_gt.trans_le (le_max_right _ _)
      · exact hfr_gt.trans_le (le_max_right _ _)

private lemma singleGoodOptRegretValue_lt_of_gt_interval {μ d p : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d)
    (hd : d < 2 * μ) (hp : 0 ≤ p)
    (hgt :
      (d < (3 - Real.sqrt 5) * μ ∧ singleGoodOptRegretPrice μ d < p) ∨
      ((3 - Real.sqrt 5) * μ ≤ d ∧ d ≤ μ ∧ μ < p) ∨
      (μ ≤ d ∧ d * μ / (2 * μ - d) < p)) :
    singleGoodOptRegretValue μ d < singleGoodMaxRegret μ d p := by
  rcases eq_or_lt_of_le hd₀ with rfl | hd_pos
  · rcases hgt with ⟨_, hp_gt⟩ | ⟨hd_ge, _, _⟩ | ⟨hd_ge, _⟩
    · rw [singleGoodOptRegretPrice_zero hμ] at hp_gt
      rw [singleGoodOptRegretValue_zero, sup_singleGoodRegret_zero_mad hμ hp,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hp_gt))]
      exact hμ
    · linarith [regret_threshold_pos hμ]
    · linarith
  · have hτ₁_pos : 0 < μ - d / 2 := by linarith
    have h2μd : 0 < 2 * μ - d := sub_pos.mpr hd
    rw [sup_singleGoodRegret_eq hμ hd_pos hd hp]
    rcases hgt with ⟨hd_lt, hp_gt⟩ | ⟨hd_ge, hd_le, hp_gt⟩ | ⟨hd_ge, hp_gt⟩
    · rw [singleGoodOptRegretPrice_def, ite_eq_left_iff.mpr (fun h ↦ absurd hd_lt.le h)] at hp_gt
      rw [singleGoodOptRegretValue_def, ite_eq_left_iff.mpr (fun h ↦ absurd hd_lt.le h)]
      have hs_lt_τ₁ : Real.sqrt (2 * μ * d) / 2 < μ - d / 2 :=
        (sqrt_half_lt_tau1_iff hμ hd_pos.le hd).mpr hd_lt
      split_ifs with hb1 hb2 hb3
      · obtain ⟨_, hp₁_lt_μ, hfl, _⟩ := case1_price_branches hμ hd_pos hd
        have hp_lt_μ : p < μ := by linarith
        have hfl_gt : Real.sqrt (2 * μ * d) / 2 < d * p / (2 * (μ - p)) := by
          rw [← hfl, div_lt_div_iff₀ (by linarith) (by linarith)]
          have hpos : 0 < 2 * d * μ *
              (p - μ * ((2 * μ - Real.sqrt (2 * μ * d)) / (2 * μ - d))) :=
            mul_pos (by positivity) (sub_pos.mpr hp_gt)
          linarith
        exact hfl_gt.trans_le (le_max_left _ _)
      · exact hs_lt_τ₁.trans_le (le_max_left _ _)
      · have hgt_μ : μ - d / 2 < (μ - d / 2) * (p / μ) :=
          lt_mul_of_one_lt_right hτ₁_pos ((one_lt_div hμ).mpr (not_le.mp hb2))
        exact (hs_lt_τ₁.trans hgt_μ).trans_le (le_max_left _ _)
      · exact hs_lt_τ₁.trans (by linarith)
    · have hval : singleGoodOptRegretValue μ d = μ - d / 2 := by
        rw [singleGoodOptRegretValue_def]
        split_ifs with hc1
        · have hd_eq : d = (3 - Real.sqrt 5) * μ := le_antisymm hc1 hd_ge
          rw [hd_eq]
          exact sqrt_half_eq_tau1_at_threshold hμ
        · rfl
      rw [hval]
      have hnot1 : ¬ p ≤ μ - d / 2 := by linarith
      have hnot2 : ¬ p ≤ μ := not_le.mpr hp_gt
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2)]
      split_ifs with hb3
      · have hgt_μ : μ - d / 2 < (μ - d / 2) * (p / μ) :=
          lt_mul_of_one_lt_right hτ₁_pos ((one_lt_div hμ).mpr hp_gt)
        exact hgt_μ.trans_le (le_max_left _ _)
      · linarith
    · have hval : singleGoodOptRegretValue μ d = d / 2 := by
        rw [singleGoodOptRegretValue_def]
        have hnot1 : ¬ d ≤ (3 - Real.sqrt 5) * μ :=
          not_le.mpr ((regret_threshold_lt_mu hμ).trans_le hd_ge)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1)]
        split_ifs with hc2
        · have hd_eq : d = μ := le_antisymm hc2 hd_ge
          rw [hd_eq]; ring
        · rfl
      rw [hval]
      have hμ_le_top : μ ≤ d * μ / (2 * μ - d) := by
        rw [le_div_iff₀ h2μd]; nlinarith
      have hp_gt_μ : μ < p := hμ_le_top.trans_lt hp_gt
      have hnot1 : ¬ p ≤ μ - d / 2 := by linarith
      have hnot2 : ¬ p ≤ μ := not_le.mpr hp_gt_μ
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2)]
      split_ifs with hb3
      · have hleft_gt : d / 2 < (μ - d / 2) * (p / μ) := by
          have hid : (μ - d / 2) * (p / μ) = p * (2 * μ - d) / (2 * μ) := by
            field_simp [hμ.ne']
          rw [hid, div_lt_div_iff₀ two_pos (by positivity)]
          have hmul : d * μ < p * (2 * μ - d) := (div_lt_iff₀ h2μd).mp hp_gt
          linarith
        exact hleft_gt.trans_le (le_max_left _ _)
      · linarith

/-- Lower bound `singleGoodOptRegretValue μ d ≤ singleGoodMaxRegret μ d p` for every nonnegative
posted price `0 ≤ p` (`0 < μ`, `0 ≤ d < 2 * μ`). -/
theorem singleGoodOptRegretValue_le_singleGoodMaxRegret {μ d p : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d)
    (hd : d < 2 * μ) (hp : 0 ≤ p) :
    singleGoodOptRegretValue μ d ≤ singleGoodMaxRegret μ d p := by
  rcases lt_or_ge p (singleGoodOptRegretPrice μ d) with hlt | hge
  · exact (singleGoodOptRegretValue_lt_of_lt_optPrice hμ hd₀ hd hp hlt).le
  · rcases lt_or_ge d ((3 - Real.sqrt 5) * μ) with hd_lt | hd_ge
    · rcases eq_or_lt_of_le hge with rfl | hgt
      · exact (singleGoodMaxRegret_at_optPrice hμ hd₀ hd).symm.le
      · exact (singleGoodOptRegretValue_lt_of_gt_interval hμ hd₀ hd hp
          (Or.inl ⟨hd_lt, hgt⟩)).le
    · rcases le_or_gt d μ with hd_le | hd_gt
      · rcases le_or_gt p μ with hp_le | hp_gt
        · have hp_ge_mid : μ * (d / (2 * μ - d)) ≤ p := by
            rw [singleGoodOptRegretPrice_def] at hge
            split_ifs at hge with hc1
            · have hd_eq : d = (3 - Real.sqrt 5) * μ := le_antisymm hc1 hd_ge
              rw [hd_eq] at hge ⊢
              rwa [← case1_price_eq_mid_at_threshold hμ]
            · exact hge
          have hval : singleGoodOptRegretValue μ d = μ - d / 2 := by
            rw [singleGoodOptRegretValue_def]
            split_ifs with hc1
            · have hd_eq : d = (3 - Real.sqrt 5) * μ := le_antisymm hc1 hd_ge
              rw [hd_eq]; exact sqrt_half_eq_tau1_at_threshold hμ
            · rfl
          rw [hval, singleGoodMaxRegret_eq_mid_on_Icc hμ hd_ge hd_le hp_ge_mid hp_le]
        · exact (singleGoodOptRegretValue_lt_of_gt_interval hμ hd₀ hd hp
            (Or.inr (Or.inl ⟨hd_ge, hd_le, hp_gt⟩))).le
      · rcases le_or_gt p (d * μ / (2 * μ - d)) with hp_le | hp_gt
        · have hnot1 : ¬ d ≤ (3 - Real.sqrt 5) * μ :=
            not_le.mpr ((regret_threshold_lt_mu hμ).trans hd_gt)
          have hnot2 : ¬ d ≤ μ := not_le.mpr hd_gt
          rw [singleGoodOptRegretPrice_def,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2)] at hge
          rw [singleGoodOptRegretValue_def,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2),
            singleGoodMaxRegret_eq_high_on_Icc hμ hd_gt.le hd hge hp_le]
        · exact (singleGoodOptRegretValue_lt_of_gt_interval hμ hd₀ hd hp
            (Or.inr (Or.inr ⟨hd_gt.le, hp_gt⟩))).le

/-- Outer minimax single-good absolute regret over nonnegative posted prices for `0 < μ` and
`0 ≤ d < 2 * μ`. -/
theorem inf_sup_singleGoodRegret_eq {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d) (hd : d < 2 * μ) :
    (⨅ p : {p : ℝ // 0 ≤ p}, singleGoodMaxRegret μ d p.1) = singleGoodOptRegretValue μ d := by
  have hbdd : BddBelow (Set.range fun p : {p : ℝ // 0 ≤ p} ↦ singleGoodMaxRegret μ d p.1) :=
    ⟨singleGoodOptRegretValue μ d, Set.forall_mem_range.mpr fun ⟨p, hp⟩ ↦
      singleGoodOptRegretValue_le_singleGoodMaxRegret hμ hd₀ hd hp⟩
  refine le_antisymm ?_ (le_ciInf fun ⟨p, hp⟩ ↦
    singleGoodOptRegretValue_le_singleGoodMaxRegret hμ hd₀ hd hp)
  have hp_nn : 0 ≤ singleGoodOptRegretPrice μ d := (singleGoodOptRegretPrice_pos hμ hd₀ hd).le
  have hle := ciInf_le hbdd ⟨singleGoodOptRegretPrice μ d, hp_nn⟩
  dsimp only at hle
  rwa [singleGoodMaxRegret_at_optPrice hμ hd₀ hd] at hle

/-- `singleGoodOptRegretPrice μ d` is the least nonnegative posted price attaining the minimax
single-good absolute regret over `ProbabilityTheory.meanMadAmbiguitySet μ d` (`0 < μ`,
`0 ≤ d < 2 * μ`). -/
theorem singleGoodOptRegretPrice_isLeast {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d) (hd : d < 2 * μ) :
    IsLeast {p : ℝ | 0 ≤ p ∧ singleGoodMaxRegret μ d p =
      ⨅ q : {q : ℝ // 0 ≤ q}, singleGoodMaxRegret μ d q.1}
      (singleGoodOptRegretPrice μ d) := by
  have hp_nn : 0 ≤ singleGoodOptRegretPrice μ d := (singleGoodOptRegretPrice_pos hμ hd₀ hd).le
  refine ⟨⟨hp_nn, ?_⟩, fun p ⟨hp₀, hpeq⟩ ↦ ?_⟩
  · rw [singleGoodMaxRegret_at_optPrice hμ hd₀ hd, inf_sup_singleGoodRegret_eq hμ hd₀ hd]
  · rw [inf_sup_singleGoodRegret_eq hμ hd₀ hd] at hpeq
    by_contra hlt
    exact (singleGoodOptRegretValue_lt_of_lt_optPrice hμ hd₀ hd hp₀ (not_le.mp hlt)).ne hpeq.symm

/-- For `0 < μ` and `0 ≤ d < (3 - √5) * μ`, `singleGoodOptRegretPrice μ d` is the unique
nonnegative minimax-regret optimal price. -/
theorem singleGoodMaxRegret_eq_opt_iff_of_lt_threshold {μ d p : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d)
    (hd_lt : d < (3 - Real.sqrt 5) * μ) :
    (0 ≤ p ∧ singleGoodMaxRegret μ d p = singleGoodOptRegretValue μ d) ↔
      p = singleGoodOptRegretPrice μ d := by
  have hd : d < 2 * μ := hd_lt.trans ((regret_threshold_lt_mu hμ).trans (by linarith))
  constructor
  · rintro ⟨hp₀, heq⟩
    rcases lt_trichotomy p (singleGoodOptRegretPrice μ d) with hlt | rfl | hgt
    · exact absurd heq.symm
        (singleGoodOptRegretValue_lt_of_lt_optPrice hμ hd₀ hd hp₀ hlt).ne
    · rfl
    · exact absurd heq.symm
        (singleGoodOptRegretValue_lt_of_gt_interval hμ hd₀ hd hp₀ (Or.inl ⟨hd_lt, hgt⟩)).ne
  · rintro rfl
    exact ⟨(singleGoodOptRegretPrice_pos hμ hd₀ hd).le,
      singleGoodMaxRegret_at_optPrice hμ hd₀ hd⟩

/-- Exact characterization of minimax-regret optimal posted prices in the intermediate regime
`(3 - √5) * μ ≤ d ≤ μ`: a nonnegative price `p` is optimal if and only if
`p ∈ Set.Icc (μ * (d / (2 * μ - d))) μ`. -/
theorem singleGoodMaxRegret_eq_opt_iff_of_mid {μ d p : ℝ} (hμ : 0 < μ)
    (hd_ge : (3 - Real.sqrt 5) * μ ≤ d) (hd_le : d ≤ μ) :
    (0 ≤ p ∧ singleGoodMaxRegret μ d p = singleGoodOptRegretValue μ d) ↔
      p ∈ Set.Icc (μ * (d / (2 * μ - d))) μ := by
  have hd₀ : 0 < d := (regret_threshold_pos hμ).trans_le hd_ge
  have hd : d < 2 * μ := by linarith
  have hopt_eq : singleGoodOptRegretPrice μ d = μ * (d / (2 * μ - d)) := by
    rw [singleGoodOptRegretPrice_def]
    split_ifs with hc1
    · have hd_eq : d = (3 - Real.sqrt 5) * μ := le_antisymm hc1 hd_ge
      rw [hd_eq]; exact case1_price_eq_mid_at_threshold hμ
    · rfl
  have hval_eq : singleGoodOptRegretValue μ d = μ - d / 2 := by
    rw [singleGoodOptRegretValue_def]
    split_ifs with hc1
    · have hd_eq : d = (3 - Real.sqrt 5) * μ := le_antisymm hc1 hd_ge
      rw [hd_eq]; exact sqrt_half_eq_tau1_at_threshold hμ
    · rfl
  constructor
  · rintro ⟨hp₀, heq⟩
    refine ⟨?_, ?_⟩
    · by_contra hlt
      rw [← hopt_eq] at hlt
      exact (singleGoodOptRegretValue_lt_of_lt_optPrice hμ hd₀.le hd hp₀ (not_le.mp hlt)).ne
        heq.symm
    · by_contra hgt
      exact (singleGoodOptRegretValue_lt_of_gt_interval hμ hd₀.le hd hp₀
        (Or.inr (Or.inl ⟨hd_ge, hd_le, not_le.mp hgt⟩))).ne heq.symm
  · rintro ⟨hp_ge, hp_le⟩
    have hp₀ : 0 ≤ p := (singleGoodOptRegretPrice_pos hμ hd₀.le hd).le.trans (hopt_eq ▸ hp_ge)
    refine ⟨hp₀, ?_⟩
    rw [hval_eq]
    exact singleGoodMaxRegret_eq_mid_on_Icc hμ hd_ge hd_le hp_ge hp_le

/-- Exact characterization of minimax-regret optimal posted prices in the high-dispersion regime
`μ ≤ d < 2 * μ`: a nonnegative price `p` is optimal if and only if
`p ∈ Set.Icc μ (d * μ / (2 * μ - d))`. -/
theorem singleGoodMaxRegret_eq_opt_iff_of_mu_le {μ d p : ℝ} (hμ : 0 < μ)
    (hd_ge : μ ≤ d) (hd : d < 2 * μ) :
    (0 ≤ p ∧ singleGoodMaxRegret μ d p = singleGoodOptRegretValue μ d) ↔
      p ∈ Set.Icc μ (d * μ / (2 * μ - d)) := by
  have hd₀ : 0 < d := hμ.trans_le hd_ge
  have hnot1 : ¬ d ≤ (3 - Real.sqrt 5) * μ :=
    not_le.mpr ((regret_threshold_lt_mu hμ).trans_le hd_ge)
  have hopt_eq : singleGoodOptRegretPrice μ d = μ := by
    rw [singleGoodOptRegretPrice_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1)]
    split_ifs with hc2
    · have hd_eq : d = μ := le_antisymm hc2 hd_ge
      rw [hd_eq]; field_simp [hμ.ne']; ring
    · rfl
  have hval_eq : singleGoodOptRegretValue μ d = d / 2 := by
    rw [singleGoodOptRegretValue_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1)]
    split_ifs with hc2
    · have hd_eq : d = μ := le_antisymm hc2 hd_ge
      rw [hd_eq]; ring
    · rfl
  constructor
  · rintro ⟨hp₀, heq⟩
    refine ⟨?_, ?_⟩
    · by_contra hlt
      rw [← hopt_eq] at hlt
      exact (singleGoodOptRegretValue_lt_of_lt_optPrice hμ hd₀.le hd hp₀ (not_le.mp hlt)).ne
        heq.symm
    · by_contra hgt
      exact (singleGoodOptRegretValue_lt_of_gt_interval hμ hd₀.le hd hp₀
        (Or.inr (Or.inr ⟨hd_ge, not_le.mp hgt⟩))).ne heq.symm
  · rintro ⟨hp_ge, hp_le⟩
    refine ⟨hμ.le.trans hp_ge, ?_⟩
    rw [hval_eq]
    exact singleGoodMaxRegret_eq_high_on_Icc hμ hd_ge hd hp_ge hp_le

/-- For `(3 - √5) * μ ≤ d < 2 * μ`, `singleGoodOptRegretPrice μ d` lies at or above `μ - d / 2`. -/
theorem tau1_le_singleGoodOptRegretPrice {μ d : ℝ} (hμ : 0 < μ)
    (hd_ge : (3 - Real.sqrt 5) * μ ≤ d) (hd : d < 2 * μ) :
    μ - d / 2 ≤ singleGoodOptRegretPrice μ d := by
  have hd₀ : 0 < d := (regret_threshold_pos hμ).trans_le hd_ge
  rw [singleGoodOptRegretPrice_def]
  split_ifs with h1 h2
  · have hd_eq : d = (3 - Real.sqrt 5) * μ := le_antisymm h1 hd_ge
    rw [hd_eq, case1_price_eq_mid_at_threshold hμ]
    exact (mid_price_bounds hμ le_rfl (regret_threshold_lt_mu hμ).le).1
  · exact (mid_price_bounds hμ hd_ge h2).1
  · linarith

/-- For `(3 - √5) * μ ≤ d < 2 * μ`, `singleGoodPaperRegretPrice μ d` lies at or above `μ - d / 2`.
-/
theorem tau1_le_singleGoodPaperRegretPrice {μ d : ℝ} (hμ : 0 < μ)
    (hd_ge : (3 - Real.sqrt 5) * μ ≤ d) (hd : d < 2 * μ) :
    μ - d / 2 ≤ singleGoodPaperRegretPrice μ d := by
  refine (tau1_le_singleGoodOptRegretPrice hμ hd_ge hd).trans ?_
  by_cases hle : d ≤ μ
  · rw [singleGoodOptRegretPrice_def, singleGoodPaperRegretPrice_def]
    split_ifs <;> exact le_rfl
  · exact (singleGoodOptRegretPrice_lt_singleGoodPaperRegretPrice hμ (not_le.mp hle) hd).le

/-- When `(3 - √5) * μ ≤ d < 2 * μ`, optimizing for single-good absolute regret yields zero
worst-case expected revenue at `singleGoodOptRegretPrice μ d`. -/
theorem inf_singleGoodRev_at_optRegretPrice_eq_zero {μ d : ℝ} (hμ : 0 < μ)
    (hd_ge : (3 - Real.sqrt 5) * μ ≤ d) (hd : d < 2 * μ) :
    (⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d,
      singleGoodOptRegretPrice μ d * P.1.real (Set.Ici (singleGoodOptRegretPrice μ d))) = 0 := by
  have hd₀ : 0 < d := (regret_threshold_pos hμ).trans_le hd_ge
  have hp_pos : 0 < singleGoodOptRegretPrice μ d := singleGoodOptRegretPrice_pos hμ hd₀.le hd
  have hge : μ - d / 2 ≤ singleGoodOptRegretPrice μ d :=
    tau1_le_singleGoodOptRegretPrice hμ hd_ge hd
  rw [inf_singleGoodRev_eq hμ hd₀.le hd hp_pos.le,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_ge hge)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hd₀.ne')]

/-- When `(3 - √5) * μ ≤ d < 2 * μ`, optimizing for single-good absolute regret yields zero
worst-case competitive ratio at `singleGoodOptRegretPrice μ d`. -/
theorem inf_singleGoodCR_at_optRegretPrice_eq_zero {μ d : ℝ} (hμ : 0 < μ)
    (hd_ge : (3 - Real.sqrt 5) * μ ≤ d) (hd : d < 2 * μ) :
    (⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d,
      (singleGoodOptRegretPrice μ d * P.1.real (Set.Ici (singleGoodOptRegretPrice μ d))) /
        singleGoodOpt P.1) = 0 := by
  have hd₀ : 0 < d := (regret_threshold_pos hμ).trans_le hd_ge
  exact inf_singleGoodCR_eq_of_ge hμ hd₀ hd (tau1_le_singleGoodOptRegretPrice hμ hd_ge hd)

end ExactRegretOuter

/-! ### Upper-MAD Outer Minimax Absolute Regret -/

section UpperRegretOuter

/-- Optimal minimax single-good absolute regret value over the upper-bounded mean–MAD ambiguity
set `ProbabilityTheory.meanMadUpperAmbiguitySet μ d`. -/
noncomputable def singleGoodOptRegretUpperValue (μ d : ℝ) : ℝ :=
  if d ≤ (3 - Real.sqrt 5) * μ then
    Real.sqrt (2 * μ * d) / 2
  else
    μ * (2 * μ / (4 * μ - d))

/-- Unfolding formula for `Papers.arxiv_2510_04343.singleGoodOptRegretUpperValue`. -/
lemma singleGoodOptRegretUpperValue_def (μ d : ℝ) :
    singleGoodOptRegretUpperValue μ d =
      if d ≤ (3 - Real.sqrt 5) * μ then
        Real.sqrt (2 * μ * d) / 2
      else
        μ * (2 * μ / (4 * μ - d)) := by
  rfl

/-- Boundary value of `singleGoodOptRegretUpperValue` at `d = 0` for `0 ≤ μ`. -/
lemma singleGoodOptRegretUpperValue_zero {μ : ℝ} (hμ : 0 ≤ μ) :
    singleGoodOptRegretUpperValue μ 0 = 0 := by
  obtain ⟨_, hlt3, _⟩ := sqrt_five_props
  have hle : (0 : ℝ) ≤ (3 - Real.sqrt 5) * μ := mul_nonneg (sub_pos.mpr hlt3).le hμ
  rw [singleGoodOptRegretUpperValue_def, ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
  simp

/-- Strict positivity of `singleGoodOptRegretUpperValue μ d` for `0 < μ` and `0 < d < 2 * μ`. -/
theorem singleGoodOptRegretUpperValue_pos {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ) :
    0 < singleGoodOptRegretUpperValue μ d := by
  rw [singleGoodOptRegretUpperValue_def]
  split_ifs with h1
  · exact div_pos (Real.sqrt_pos.mpr (by positivity)) two_pos
  · exact mul_pos hμ (div_pos (by positivity) (by linarith))

/-- Unique optimal posted price minimizing worst-case single-good absolute regret over
`ProbabilityTheory.meanMadUpperAmbiguitySet μ d` (`\eqref{eq:regret_price2}`). -/
noncomputable def singleGoodOptRegretUpperPrice (μ d : ℝ) : ℝ :=
  if d ≤ (3 - Real.sqrt 5) * μ then
    μ * ((2 * μ - Real.sqrt (2 * μ * d)) / (2 * μ - d))
  else
    μ * (2 * μ / (4 * μ - d))

/-- Unfolding formula for `Papers.arxiv_2510_04343.singleGoodOptRegretUpperPrice`. -/
lemma singleGoodOptRegretUpperPrice_def (μ d : ℝ) :
    singleGoodOptRegretUpperPrice μ d =
      if d ≤ (3 - Real.sqrt 5) * μ then
        μ * ((2 * μ - Real.sqrt (2 * μ * d)) / (2 * μ - d))
      else
        μ * (2 * μ / (4 * μ - d)) := by
  rfl

/-- Boundary value of `singleGoodOptRegretUpperPrice` at `d = 0` for `0 < μ`. -/
lemma singleGoodOptRegretUpperPrice_zero {μ : ℝ} (hμ : 0 < μ) :
    singleGoodOptRegretUpperPrice μ 0 = μ := by
  rw [singleGoodOptRegretUpperPrice_def,
    ite_eq_left_iff.mpr fun h ↦ absurd (regret_threshold_pos hμ).le h]
  have h2μ : 2 * μ ≠ 0 := by positivity
  simp [h2μ]

/-- Strict positivity of `singleGoodOptRegretUpperPrice μ d` for `0 < μ` and `0 ≤ d < 2 * μ`. -/
theorem singleGoodOptRegretUpperPrice_pos {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d) (hd : d < 2 * μ) :
    0 < singleGoodOptRegretUpperPrice μ d := by
  rcases eq_or_lt_of_le hd₀ with rfl | hd_pos
  · rwa [singleGoodOptRegretUpperPrice_zero hμ]
  · rw [singleGoodOptRegretUpperPrice_def]
    split_ifs with h1
    · exact (case1_price_branches hμ hd_pos hd).1
    · exact mul_pos hμ (div_pos (by positivity) (by linarith))

private lemma upper_case2_price_props {μ d : ℝ} (hμ : 0 < μ)
    (hd_gt : (3 - Real.sqrt 5) * μ < d) (hd : d < 2 * μ) :
    let p_ub := μ * (2 * μ / (4 * μ - d))
    μ - d / 2 < p_ub ∧ p_ub < μ ∧ μ - p_ub + d * p_ub / (2 * μ) = p_ub := by
  dsimp only
  set p_ub : ℝ := μ * (2 * μ / (4 * μ - d))
  have h4μd : 0 < 4 * μ - d := by linarith
  have hcancel : p_ub * (4 * μ - d) = 2 * μ ^ 2 := by
    dsimp [p_ub]; rw [mul_assoc, div_mul_cancel₀ _ h4μd.ne']; ring
  have hq : d ^ 2 - 6 * μ * d + 4 * μ ^ 2 < 0 := by
    by_contra hnn
    exact not_le_of_gt hd_gt ((quad_regret_nonneg_iff hμ hd).mp (not_lt.mp hnn))
  refine ⟨?_, ?_, ?_⟩
  · have hdiff : p_ub - (μ - d / 2) = -(d ^ 2 - 6 * μ * d + 4 * μ ^ 2) / (2 * (4 * μ - d)) := by
      rw [eq_div_iff (by positivity)]
      linear_combination 2 * hcancel
    have hpos : 0 < -(d ^ 2 - 6 * μ * d + 4 * μ ^ 2) / (2 * (4 * μ - d)) :=
      div_pos (by linarith) (by positivity)
    linarith
  · have hlt1 : 2 * μ / (4 * μ - d) < 1 := (div_lt_one h4μd).mpr (by linarith)
    dsimp [p_ub]; nlinarith
  · apply mul_right_cancel₀ (show 2 * μ ≠ 0 by positivity)
    have hdiv : d * p_ub / (2 * μ) * (2 * μ) = d * p_ub := div_mul_cancel₀ _ (by positivity)
    linear_combination -hcancel + hdiv

/-- At `p = singleGoodOptRegretUpperPrice μ d`, `singleGoodMaxRegretUpper μ d p` equals
`singleGoodOptRegretUpperValue μ d` (`0 < μ`, `0 ≤ d < 2 * μ`). -/
theorem singleGoodMaxRegretUpper_at_optPrice {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d)
    (hd : d < 2 * μ) :
    singleGoodMaxRegretUpper μ d (singleGoodOptRegretUpperPrice μ d) =
      singleGoodOptRegretUpperValue μ d := by
  rcases eq_or_lt_of_le hd₀ with rfl | hd_pos
  · rw [singleGoodOptRegretUpperPrice_zero hμ, singleGoodOptRegretUpperValue_zero hμ.le,
      sup_singleGoodRegretUpper_zero_mad hμ hμ.le]
    simp
  · rw [singleGoodOptRegretUpperPrice_def, singleGoodOptRegretUpperValue_def]
    split_ifs with h1
    · obtain ⟨hp₁_pos, _, hfl, hfr⟩ := case1_price_branches hμ hd_pos hd
      have hp₁_le : μ * ((2 * μ - Real.sqrt (2 * μ * d)) / (2 * μ - d)) ≤ μ - d / 2 :=
        (case1_price_le_tau1_iff hμ hd_pos hd).mpr h1
      rw [sup_singleGoodRegretUpper_eq hμ hd_pos hd hp₁_pos.le,
        ite_eq_left_iff.mpr (fun h ↦ absurd hp₁_le h), hfl, hfr, max_self]
    · obtain ⟨hgt_τ₁, hlt_μ, hfr⟩ := upper_case2_price_props hμ (not_le.mp h1) hd
      have hp_pos : 0 < μ * (2 * μ / (4 * μ - d)) := mul_pos hμ (div_pos (by positivity)
        (by linarith))
      rw [sup_singleGoodRegretUpper_eq hμ hd_pos hd hp_pos.le,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hgt_τ₁)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hlt_μ.le h), hfr, max_self]

/-- Strict suboptimality of every nonnegative posted price `p ≠ singleGoodOptRegretUpperPrice μ d`
for `singleGoodMaxRegretUpper μ d` (`0 < μ`, `0 ≤ d < 2 * μ`). -/
theorem singleGoodOptRegretUpperValue_lt_of_ne {μ d p : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d)
    (hd : d < 2 * μ) (hp : 0 ≤ p) (hne : p ≠ singleGoodOptRegretUpperPrice μ d) :
    singleGoodOptRegretUpperValue μ d < singleGoodMaxRegretUpper μ d p := by
  rcases eq_or_lt_of_le hd₀ with rfl | hd_pos
  · rw [singleGoodOptRegretUpperPrice_zero hμ] at hne
    rw [singleGoodOptRegretUpperValue_zero hμ.le, sup_singleGoodRegretUpper_zero_mad hμ hp]
    split_ifs with hp_le
    · exact sub_pos.mpr (lt_of_le_of_ne hp_le hne)
    · exact hμ
  · have h2μd : 0 < 2 * μ - d := sub_pos.mpr hd
    rw [singleGoodOptRegretUpperPrice_def] at hne
    rw [singleGoodOptRegretUpperValue_def, sup_singleGoodRegretUpper_eq hμ hd_pos hd hp]
    split_ifs at hne with h1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
      obtain ⟨_, hp₁_lt_μ, hfl, hfr⟩ := case1_price_branches hμ hd_pos hd
      have hp₁_le : μ * ((2 * μ - Real.sqrt (2 * μ * d)) / (2 * μ - d)) ≤ μ - d / 2 :=
        (case1_price_le_tau1_iff hμ hd_pos hd).mpr h1
      have hs_le_τ₁ : Real.sqrt (2 * μ * d) / 2 ≤ μ - d / 2 :=
        (sqrt_half_le_tau1_iff hμ hd_pos.le hd).mpr h1
      split_ifs with hb1 hb2
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hfr_gt : Real.sqrt (2 * μ * d) / 2 < μ - p + d * p / (2 * μ) := by
            rw [← hfr]
            have hdiff : (μ - p + d * p / (2 * μ)) -
                (μ - μ * ((2 * μ - Real.sqrt (2 * μ * d)) / (2 * μ - d)) +
                  d * (μ * ((2 * μ - Real.sqrt (2 * μ * d)) / (2 * μ - d))) / (2 * μ)) =
                ((2 * μ - d) / (2 * μ)) *
                  (μ * ((2 * μ - Real.sqrt (2 * μ * d)) / (2 * μ - d)) - p) := by
              field_simp [hμ.ne']; ring
            have hpos : 0 < ((2 * μ - d) / (2 * μ)) *
                (μ * ((2 * μ - Real.sqrt (2 * μ * d)) / (2 * μ - d)) - p) :=
              mul_pos (div_pos h2μd (by positivity)) (sub_pos.mpr hlt)
            linarith
          exact hfr_gt.trans_le (le_max_right _ _)
        · have hp_lt_μ : p < μ := by linarith
          have hfl_gt : Real.sqrt (2 * μ * d) / 2 < d * p / (2 * (μ - p)) := by
            rw [← hfl, div_lt_div_iff₀ (by linarith) (by linarith)]
            have hpos : 0 < 2 * d * μ *
                (p - μ * ((2 * μ - Real.sqrt (2 * μ * d)) / (2 * μ - d))) :=
              mul_pos (by positivity) (sub_pos.mpr hgt)
            linarith
          exact hfl_gt.trans_le (le_max_left _ _)
      · exact (hs_le_τ₁.trans_lt (not_le.mp hb1)).trans_le (le_max_left _ _)
      · exact hs_le_τ₁.trans_lt (by linarith)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
      obtain ⟨hgt_τ₁, hlt_μ, hfr⟩ := upper_case2_price_props hμ (not_le.mp h1) hd
      set p_ub := μ * (2 * μ / (4 * μ - d))
      split_ifs with hb1 hb2
      · have hlt : p < p_ub := hb1.trans_lt hgt_τ₁
        have hfr_gt : p_ub < μ - p + d * p / (2 * μ) := by
          rw [← hfr]
          have hdiff : (μ - p + d * p / (2 * μ)) - (μ - p_ub + d * p_ub / (2 * μ)) =
              ((2 * μ - d) / (2 * μ)) * (p_ub - p) := by
            field_simp [hμ.ne']; ring
          have hpos : 0 < ((2 * μ - d) / (2 * μ)) * (p_ub - p) :=
            mul_pos (div_pos h2μd (by positivity)) (sub_pos.mpr hlt)
          linarith
        exact hfr_gt.trans_le (le_max_right _ _)
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hfr_gt : p_ub < μ - p + d * p / (2 * μ) := by
            rw [← hfr]
            have hdiff : (μ - p + d * p / (2 * μ)) - (μ - p_ub + d * p_ub / (2 * μ)) =
                ((2 * μ - d) / (2 * μ)) * (p_ub - p) := by
              field_simp [hμ.ne']; ring
            have hpos : 0 < ((2 * μ - d) / (2 * μ)) * (p_ub - p) :=
              mul_pos (div_pos h2μd (by positivity)) (sub_pos.mpr hlt)
            linarith
          exact hfr_gt.trans_le (le_max_right _ _)
        · exact hgt.trans_le (le_max_left _ _)
      · exact hlt_μ

/-- Lower bound `singleGoodOptRegretUpperValue μ d ≤ singleGoodMaxRegretUpper μ d p` for every
`0 ≤ p` (`0 < μ`, `0 ≤ d < 2 * μ`). -/
theorem singleGoodOptRegretUpperValue_le_singleGoodMaxRegretUpper {μ d p : ℝ} (hμ : 0 < μ)
    (hd₀ : 0 ≤ d) (hd : d < 2 * μ) (hp : 0 ≤ p) :
    singleGoodOptRegretUpperValue μ d ≤ singleGoodMaxRegretUpper μ d p := by
  rcases eq_or_ne p (singleGoodOptRegretUpperPrice μ d) with rfl | hne
  · exact (singleGoodMaxRegretUpper_at_optPrice hμ hd₀ hd).symm.le
  · exact (singleGoodOptRegretUpperValue_lt_of_ne hμ hd₀ hd hp hne).le

/-- Outer minimax single-good absolute regret over `ProbabilityTheory.meanMadUpperAmbiguitySet μ d`
for `0 < μ` and `0 ≤ d < 2 * μ`. -/
theorem inf_sup_singleGoodRegretUpper_eq {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d) (hd : d < 2 * μ) :
    (⨅ p : {p : ℝ // 0 ≤ p}, singleGoodMaxRegretUpper μ d p.1) =
      singleGoodOptRegretUpperValue μ d := by
  have hbdd : BddBelow (Set.range fun p : {p : ℝ // 0 ≤ p} ↦ singleGoodMaxRegretUpper μ d p.1) :=
    ⟨singleGoodOptRegretUpperValue μ d, Set.forall_mem_range.mpr fun ⟨p, hp⟩ ↦
      singleGoodOptRegretUpperValue_le_singleGoodMaxRegretUpper hμ hd₀ hd hp⟩
  refine le_antisymm ?_ (le_ciInf fun ⟨p, hp⟩ ↦
    singleGoodOptRegretUpperValue_le_singleGoodMaxRegretUpper hμ hd₀ hd hp)
  have hp_nn : 0 ≤ singleGoodOptRegretUpperPrice μ d :=
    (singleGoodOptRegretUpperPrice_pos hμ hd₀ hd).le
  have hle := ciInf_le hbdd ⟨singleGoodOptRegretUpperPrice μ d, hp_nn⟩
  dsimp only at hle
  rwa [singleGoodMaxRegretUpper_at_optPrice hμ hd₀ hd] at hle

/-- `singleGoodOptRegretUpperPrice μ d` is the least (and unique) nonnegative posted price
attaining the minimax single-good absolute regret over
`ProbabilityTheory.meanMadUpperAmbiguitySet μ d` (`0 < μ`, `0 ≤ d < 2 * μ`). -/
theorem singleGoodOptRegretUpperPrice_isLeast {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d)
    (hd : d < 2 * μ) :
    IsLeast {p : ℝ | 0 ≤ p ∧ singleGoodMaxRegretUpper μ d p =
      ⨅ q : {q : ℝ // 0 ≤ q}, singleGoodMaxRegretUpper μ d q.1}
      (singleGoodOptRegretUpperPrice μ d) := by
  have hp_nn : 0 ≤ singleGoodOptRegretUpperPrice μ d :=
    (singleGoodOptRegretUpperPrice_pos hμ hd₀ hd).le
  refine ⟨⟨hp_nn, ?_⟩, fun p ⟨hp₀, hpeq⟩ ↦ ?_⟩
  · rw [singleGoodMaxRegretUpper_at_optPrice hμ hd₀ hd, inf_sup_singleGoodRegretUpper_eq hμ hd₀ hd]
  · rw [inf_sup_singleGoodRegretUpper_eq hμ hd₀ hd] at hpeq
    by_contra hlt
    have hne : p ≠ singleGoodOptRegretUpperPrice μ d := (not_le.mp hlt).ne
    exact (singleGoodOptRegretUpperValue_lt_of_ne hμ hd₀ hd hp₀ hne).ne hpeq.symm

/-- For `0 < μ`, the exact mean–MAD ambiguity set at the boundary dispersion `d = 2 * μ` is empty.
-/
theorem meanMadAmbiguitySet_two_mul_eq_empty {μ : ℝ} (hμ : 0 < μ) :
    ProbabilityTheory.meanMadAmbiguitySet μ (2 * μ) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro P hP
  have hne : (ProbabilityTheory.meanMadAmbiguitySet μ (2 * μ)).Nonempty := ⟨P, hP⟩
  have hlt := ((ProbabilityTheory.nonempty_meanMadAmbiguitySet_iff hμ).mp hne).2
  exact lt_irrefl _ hlt

/-- Specialization of `meanMadAmbiguitySet_two_mul_eq_empty` at `(μ, d) = (1, 2)`. -/
theorem meanMadAmbiguitySet_one_two_eq_empty :
    ProbabilityTheory.meanMadAmbiguitySet 1 2 = ∅ := by
  simpa using meanMadAmbiguitySet_two_mul_eq_empty one_pos

/-- At the boundary MAD upper bound `d = 2 * μ` (`0 < μ`), the upper-bounded worst-case absolute
regret is identically `μ` for every nonnegative posted price `0 ≤ p`. -/
theorem singleGoodMaxRegretUpper_two_mul_mean {μ p : ℝ} (hμ : 0 < μ) (hp : 0 ≤ p) :
    singleGoodMaxRegretUpper μ (2 * μ) p = μ := by
  refine le_antisymm (singleGoodMaxRegretUpper_le_mean hμ.le hp) ?_
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · have hdirac : Measure.dirac μ ∈ ProbabilityTheory.meanMadUpperAmbiguitySet μ (2 * μ) :=
      ProbabilityTheory.dirac_mem_meanMadUpperAmbiguitySet hμ.le (by positivity)
    have hle := le_singleGoodMaxRegretUpper le_rfl hdirac
    rw [singleGoodOpt_dirac hμ.le, zero_mul, sub_zero] at hle
    exact hle
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ : ℝ := min μ (2 * μ * ε / p)
    have hδ_pos : 0 < δ := lt_min hμ (by positivity)
    have hδ_le_μ : δ ≤ μ := min_le_left _ _
    have hδ_le_eps : δ ≤ 2 * μ * ε / p := min_le_right _ _
    set d' : ℝ := 2 * μ - δ
    have hd'_pos : 0 < d' := by dsimp [d']; linarith
    have hd'_lt : d' < 2 * μ := by dsimp [d']; linarith
    have hmono : singleGoodMaxRegretUpper μ d' p ≤ singleGoodMaxRegretUpper μ (2 * μ) p := by
      rw [singleGoodMaxRegretUpper_def]
      refine Real.iSup_le (fun P ↦ le_singleGoodMaxRegretUpper hp
        (ProbabilityTheory.meanMadUpperAmbiguitySet_mono hd'_lt.le P.2))
        (singleGoodMaxRegretUpper_nonneg hp)
    have hval : μ - ε ≤ singleGoodMaxRegretUpper μ d' p := by
      rw [sup_singleGoodRegretUpper_eq hμ hd'_pos hd'_lt hp]
      have hfr : μ - ε ≤ μ - p + d' * p / (2 * μ) := by
        have hid : μ - p + d' * p / (2 * μ) = μ - δ * p / (2 * μ) := by
          dsimp [d']
          field_simp [hμ.ne']
          ring
        rw [hid]
        have h1 : δ * p ≤ 2 * μ * ε := (le_div_iff₀ hp_pos).mp hδ_le_eps
        have h2 : δ * p / (2 * μ) ≤ ε := (div_le_iff₀ (by positivity)).mpr (by linarith)
        linarith
      split_ifs with hb1 hb2
      · exact hfr.trans (le_max_right _ _)
      · exact hfr.trans (le_max_right _ _)
      · linarith
    linarith

/-- Boundary behavior at `d = 2 * μ`: for `0 < μ`,
`ProbabilityTheory.meanMadUpperAmbiguitySet μ (2 * μ)` is nonempty, every `p ≥ 0` has constant
worst-case regret `μ`, and `0` is the least nonnegative minimizer. -/
theorem isLeast_singleGoodMaxRegretUpper_two_mul_mean {μ : ℝ} (hμ : 0 < μ) :
    (ProbabilityTheory.meanMadUpperAmbiguitySet μ (2 * μ)).Nonempty ∧
      singleGoodOptRegretUpperPrice μ (2 * μ) = μ ∧
      IsLeast {p : ℝ | 0 ≤ p ∧ singleGoodMaxRegretUpper μ (2 * μ) p =
        ⨅ q : {q : ℝ // 0 ≤ q}, singleGoodMaxRegretUpper μ (2 * μ) q.1} 0 := by
  have hne : (ProbabilityTheory.meanMadUpperAmbiguitySet μ (2 * μ)).Nonempty :=
    (ProbabilityTheory.nonempty_meanMadUpperAmbiguitySet_iff hμ.le).mpr (by positivity)
  have hprice : singleGoodOptRegretUpperPrice μ (2 * μ) = μ := by
    have hnot1 : ¬ 2 * μ ≤ (3 - Real.sqrt 5) * μ :=
      not_le.mpr ((regret_threshold_lt_mu hμ).trans (by linarith))
    rw [singleGoodOptRegretUpperPrice_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1)]
    have hsub : 4 * μ - 2 * μ = 2 * μ := by ring
    rw [hsub, div_self (by positivity), mul_one]
  have hinf : (⨅ q : {q : ℝ // 0 ≤ q}, singleGoodMaxRegretUpper μ (2 * μ) q.1) = μ := by
    have hconst : (fun q : {q : ℝ // 0 ≤ q} ↦ singleGoodMaxRegretUpper μ (2 * μ) q.1) =
        fun _ ↦ μ := by
      ext ⟨q, hq⟩
      exact singleGoodMaxRegretUpper_two_mul_mean hμ hq
    have : Nonempty {q : ℝ // 0 ≤ q} := ⟨⟨0, le_rfl⟩⟩
    rw [hconst, ciInf_const]
  refine ⟨hne, hprice, ⟨⟨le_rfl, ?_⟩, fun _ hp ↦ hp.1⟩⟩
  rw [singleGoodMaxRegretUpper_two_mul_mean hμ le_rfl, hinf]

end UpperRegretOuter

/-! ### Strict Price Ordering Across Single-Good Objectives -/

section PriceOrdering

private lemma singleGoodOptCRPrice_lt_tau1 {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ) :
    singleGoodOptCRPrice μ d < μ - d / 2 := by
  rw [singleGoodOptCRPrice_def]
  split_ifs with hcase
  · have hdμ : d < μ := by
      have hlt := cr_threshold_lt_regret_threshold hμ
      exact (hcase.trans_lt hlt).trans (regret_threshold_lt_mu hμ)
    have h1 : 3 * d < Real.sqrt (d * (8 * μ + d)) := by
      calc
        3 * d = Real.sqrt ((3 * d) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ < Real.sqrt (d * (8 * μ + d)) := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have heq : μ * (1 - (Real.sqrt (d * (8 * μ + d)) - d) / (4 * μ)) =
        μ - (Real.sqrt (d * (8 * μ + d)) - d) / 4 := by
      field_simp [hμ.ne']
    rw [heq]
    linarith
  · have hne : 2 * μ + d ≠ 0 := by positivity
    have hdiff : (μ - d / 2) - μ * ((2 * μ - d) / (2 * μ + d)) =
        d * (2 * μ - d) / (2 * (2 * μ + d)) := by
      field_simp
      ring
    have hpos : 0 < d * (2 * μ - d) / (2 * (2 * μ + d)) :=
      div_pos (mul_pos hd₀ (sub_pos.mpr hd)) (by positivity)
    linarith

/-- Strict inequality `singleGoodOptRevPrice μ d < singleGoodOptCRPrice μ d` for `0 < μ` and
`0 < d < 2 * μ`. -/
theorem singleGoodOptRevPrice_lt_singleGoodOptCRPrice {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 < d)
    (hd : d < 2 * μ) :
    singleGoodOptRevPrice μ d < singleGoodOptCRPrice μ d := by
  rw [singleGoodOptRevPrice_def, singleGoodOptCRPrice_def]
  split_ifs with hcase
  · refine mul_lt_mul_of_pos_left ?_ hμ
    have hprod : 4 * μ * Real.sqrt (d / (2 * μ)) = Real.sqrt (8 * μ * d) := by
      have h4μ : (4 * μ : ℝ) = Real.sqrt ((4 * μ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      rw [h4μ, ← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp [hμ.ne']
      norm_num
    have hsqrt_lt : Real.sqrt (d * (8 * μ + d)) < Real.sqrt (8 * μ * d) + d := by
      have hsq_lhs : Real.sqrt (d * (8 * μ + d)) ^ 2 = 8 * μ * d + d ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; ring
      have hs : Real.sqrt (8 * μ * d) ^ 2 = 8 * μ * d := Real.sq_sqrt (by positivity)
      have hmid_pos : 0 < 2 * d * Real.sqrt (8 * μ * d) :=
        mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
      have hsq_lt : Real.sqrt (d * (8 * μ + d)) ^ 2 < (Real.sqrt (8 * μ * d) + d) ^ 2 := by
        nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
    have hdiv_lt : (Real.sqrt (d * (8 * μ + d)) - d) / (4 * μ) < Real.sqrt (d / (2 * μ)) := by
      rw [div_lt_iff₀ (by positivity), mul_comm _ (4 * μ), hprod]
      linarith
    linarith
  · refine mul_lt_mul_of_pos_left ?_ hμ
    have hsub : 1 - (2 * μ - d) / (2 * μ + d) = 2 * d / (2 * μ + d) := by
      field_simp [show 2 * μ + d ≠ 0 by positivity]
      ring
    have hsq_lt : (2 * d / (2 * μ + d)) ^ 2 < d / (2 * μ) := by
      have hdiff : d / (2 * μ) - (2 * d / (2 * μ + d)) ^ 2 =
          d * (2 * μ - d) ^ 2 / (2 * μ * (2 * μ + d) ^ 2) := by
        field_simp [hμ.ne', show 2 * μ + d ≠ 0 by positivity]
        ring
      have hpos : 0 < d * (2 * μ - d) ^ 2 / (2 * μ * (2 * μ + d) ^ 2) :=
        div_pos (mul_pos hd₀ (sq_pos_of_pos (sub_pos.mpr hd))) (by positivity)
      linarith
    have hlt_sqrt : 2 * d / (2 * μ + d) < Real.sqrt (d / (2 * μ)) :=
      Real.lt_sqrt_of_sq_lt hsq_lt
    linarith

private lemma singleGoodOptCRPrice_lt_case1RegretPrice {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 < d)
    (h1 : d ≤ (3 - Real.sqrt 5) * μ) :
    singleGoodOptCRPrice μ d < μ * ((2 * μ - Real.sqrt (2 * μ * d)) / (2 * μ - d)) := by
  have hd : d < 2 * μ := (h1.trans_lt (regret_threshold_lt_mu hμ)).trans (by linarith)
  have h2μd : 0 < 2 * μ - d := sub_pos.mpr hd
  rw [singleGoodOptCRPrice_def]
  split_ifs with hcase
  · refine mul_lt_mul_of_pos_left ?_ hμ
    have hrhs_eq : (2 * μ - Real.sqrt (2 * μ * d)) / (2 * μ - d) =
        1 - (Real.sqrt (2 * μ * d) - d) / (2 * μ - d) := by
      rw [eq_sub_iff_add_eq, ← add_div, sub_add_sub_cancel, div_self h2μd.ne']
    rw [hrhs_eq]
    have hstep1 : 2 * Real.sqrt (2 * μ * d) < Real.sqrt (d * (8 * μ + d)) := by
      refine Real.lt_sqrt_of_sq_lt ?_
      have hsq : (2 * Real.sqrt (2 * μ * d)) ^ 2 = 8 * μ * d := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
      nlinarith
    have hstep2 : (Real.sqrt (2 * μ * d) - d) / (2 * μ - d) <
        (2 * Real.sqrt (2 * μ * d) - d) / (4 * μ) := by
      rw [div_lt_div_iff₀ h2μd (by positivity)]
      have hs2μ : Real.sqrt (2 * μ) ^ 2 = 2 * μ := Real.sq_sqrt (by positivity)
      have hsd : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd₀.le
      have hmul : Real.sqrt (2 * μ) * Real.sqrt d = Real.sqrt (2 * μ * d) :=
        (Real.sqrt_mul (by positivity) d).symm
      have hgap : (2 * Real.sqrt (2 * μ * d) - d) * (2 * μ - d) -
          (Real.sqrt (2 * μ * d) - d) * (4 * μ) =
          d * (Real.sqrt (2 * μ) - Real.sqrt d) ^ 2 := by
        linear_combination -d * hs2μ - d * hsd + 2 * d * hmul
      have hne_sqrt : Real.sqrt (2 * μ) - Real.sqrt d ≠ 0 :=
        sub_ne_zero.mpr (Real.sqrt_lt_sqrt hd₀.le hd).ne'
      have hpos : 0 < d * (Real.sqrt (2 * μ) - Real.sqrt d) ^ 2 :=
        mul_pos hd₀ (sq_pos_of_ne_zero hne_sqrt)
      linarith
    have hstep3 : (2 * Real.sqrt (2 * μ * d) - d) / (4 * μ) <
        (Real.sqrt (d * (8 * μ + d)) - d) / (4 * μ) :=
      div_lt_div_of_pos_right (by linarith) (by positivity)
    linarith [hstep2.trans hstep3]
  · refine mul_lt_mul_of_pos_left ?_ hμ
    have hd_gt : (2 * Real.sqrt 5 - 4) * μ < d := not_le.mp hcase
    rw [div_lt_div_iff₀ (by positivity) h2μd]
    suffices hgoal : (2 * μ + d) * Real.sqrt (2 * μ * d) < d * (6 * μ - d) by
      linarith
    have hsq_lhs : ((2 * μ + d) * Real.sqrt (2 * μ * d)) ^ 2 = d * (2 * μ * (2 * μ + d) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hpoly : 2 * μ * (2 * μ + d) ^ 2 - d * (6 * μ - d) ^ 2 =
        (2 * μ - d) * ((6 * μ - d) ^ 2 - 32 * μ ^ 2) := by ring
    have h6d_pos : 0 < 6 * μ - d := by linarith
    have h6d_lt : 6 * μ - d < (10 - 2 * Real.sqrt 5) * μ := by linarith
    have h10_sq : (10 - 2 * Real.sqrt 5) ^ 2 < 32 := by
      have h5 : Real.sqrt 5 ^ 2 = 5 := sqrt_five_props.2.2
      have h11 : (11 : ℝ) < 5 * Real.sqrt 5 := by
        have hsq : (11 : ℝ) ^ 2 < (5 * Real.sqrt 5) ^ 2 := by rw [mul_pow, h5]; norm_num
        nlinarith [Real.sqrt_nonneg 5]
      nlinarith
    have hquad_neg : (6 * μ - d) ^ 2 - 32 * μ ^ 2 < 0 := by
      have hpow1 : (6 * μ - d) ^ 2 < ((10 - 2 * Real.sqrt 5) * μ) ^ 2 :=
        pow_lt_pow_left₀ h6d_lt h6d_pos.le (by decide)
      have hpow2 : ((10 - 2 * Real.sqrt 5) * μ) ^ 2 < 32 * μ ^ 2 := by
        rw [mul_pow]; exact mul_lt_mul_of_pos_right h10_sq (sq_pos_of_pos hμ)
      linarith
    have hcub_neg : 2 * μ * (2 * μ + d) ^ 2 - d * (6 * μ - d) ^ 2 < 0 := by
      rw [hpoly]; exact mul_neg_of_pos_of_neg h2μd hquad_neg
    have hsq_lt : ((2 * μ + d) * Real.sqrt (2 * μ * d)) ^ 2 < (d * (6 * μ - d)) ^ 2 := by
      rw [hsq_lhs]
      have hmul : d * (2 * μ * (2 * μ + d) ^ 2) < d * (d * (6 * μ - d) ^ 2) :=
        mul_lt_mul_of_pos_left (by linarith) hd₀
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (mul_pos hd₀ h6d_pos).le hsq_lt

/-- Strict inequality `singleGoodOptCRPrice μ d < singleGoodOptRegretPrice μ d` for `0 < μ` and
`0 < d < 2 * μ`. -/
theorem singleGoodOptCRPrice_lt_singleGoodOptRegretPrice {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 < d)
    (hd : d < 2 * μ) :
    singleGoodOptCRPrice μ d < singleGoodOptRegretPrice μ d := by
  by_cases h1 : d ≤ (3 - Real.sqrt 5) * μ
  · rw [singleGoodOptRegretPrice_def, ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
    exact singleGoodOptCRPrice_lt_case1RegretPrice hμ hd₀ h1
  · exact (singleGoodOptCRPrice_lt_tau1 hμ hd₀ hd).trans_le
      (tau1_le_singleGoodOptRegretPrice hμ (not_le.mp h1).le hd)

/-- Strict inequality `singleGoodOptCRPrice μ d < singleGoodPaperRegretPrice μ d` for `0 < μ` and
`0 < d < 2 * μ`. -/
theorem singleGoodOptCRPrice_lt_singleGoodPaperRegretPrice {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 < d)
    (hd : d < 2 * μ) :
    singleGoodOptCRPrice μ d < singleGoodPaperRegretPrice μ d := by
  by_cases h1 : d ≤ (3 - Real.sqrt 5) * μ
  · rw [singleGoodPaperRegretPrice_def, ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
    exact singleGoodOptCRPrice_lt_case1RegretPrice hμ hd₀ h1
  · exact (singleGoodOptCRPrice_lt_tau1 hμ hd₀ hd).trans_le
      (tau1_le_singleGoodPaperRegretPrice hμ (not_le.mp h1).le hd)

/-- Strict inequality `singleGoodOptCRPrice μ d < singleGoodOptRegretUpperPrice μ d` under
upper-bounded mean–MAD ambiguity (`0 < μ`, `0 < d < 2 * μ`). -/
theorem singleGoodOptCRPrice_lt_singleGoodOptRegretUpperPrice {μ d : ℝ} (hμ : 0 < μ)
    (hd₀ : 0 < d) (hd : d < 2 * μ) :
    singleGoodOptCRPrice μ d < singleGoodOptRegretUpperPrice μ d := by
  rw [singleGoodOptRegretUpperPrice_def]
  split_ifs with h1
  · exact singleGoodOptCRPrice_lt_case1RegretPrice hμ hd₀ h1
  · exact (singleGoodOptCRPrice_lt_tau1 hμ hd₀ hd).trans
      (upper_case2_price_props hμ (not_le.mp h1) hd).1

/-- Strict ordering of the optimal single-good robust prices for expected revenue, competitive
ratio, and absolute regret (`0 < μ`, `0 < d < 2 * μ`). -/
theorem singleGood_prices_strict_lt {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ) :
    singleGoodOptRevPrice μ d < singleGoodOptCRPrice μ d ∧
      singleGoodOptCRPrice μ d < singleGoodOptRegretPrice μ d :=
  ⟨singleGoodOptRevPrice_lt_singleGoodOptCRPrice hμ hd₀ hd,
    singleGoodOptCRPrice_lt_singleGoodOptRegretPrice hμ hd₀ hd⟩

/-- Exact cubic root factorization for `h(d) = 2 * μ * (2 * μ + d) ^ 2 - d * (6 * μ - d) ^ 2`:
the three real roots are `(6 - 4 * √2) * μ`, `2 * μ`, and `(6 + 4 * √2) * μ`, whereas evaluating
at `(6 + 2 * √2) * μ` with `μ = 1` gives a nonzero value. -/
theorem erratum_price_cubic_roots (μ d : ℝ) :
    2 * μ * (2 * μ + d) ^ 2 - d * (6 * μ - d) ^ 2 =
      -(d - (6 - 4 * Real.sqrt 2) * μ) * (d - 2 * μ) * (d - (6 + 4 * Real.sqrt 2) * μ) ∧
      (let d₃ : ℝ := 6 + 2 * Real.sqrt 2;
        2 * (1 : ℝ) * (2 * 1 + d₃) ^ 2 - d₃ * (6 * 1 - d₃) ^ 2 ≠ 0) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨by linear_combination -16 * (d - 2 * μ) * μ ^ 2 * h2, ?_⟩
  dsimp only
  have hval : 2 * (1 : ℝ) * (2 * 1 + (6 + 2 * Real.sqrt 2)) ^ 2 -
      (6 + 2 * Real.sqrt 2) * (6 * 1 - (6 + 2 * Real.sqrt 2)) ^ 2 =
      96 + 48 * Real.sqrt 2 := by
    linear_combination (-16 - 8 * Real.sqrt 2) * h2
  rw [hval]
  positivity

end PriceOrdering

end Papers.arxiv_2510_04343
