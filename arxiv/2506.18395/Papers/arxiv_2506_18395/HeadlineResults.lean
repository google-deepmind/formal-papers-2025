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

public import Papers.arxiv_2506_18395.Theorem13

import PaperLib.NumberTheory.LSeries.RiemannHypothesis

/-!
# Headline Results with the Registered `RiemannHypothesis` Megatheorem

This module exposes the 42 conditional declarations of `Papers.arxiv_2506_18395` with their
explicit `RiemannHypothesis` hypothesis discharged via the registered `RH` megatheorem
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero` (proved in Lean 4 by Levent Alpöge, Nov 20, 2026),
while preserving all 42 `*_of_rh*` companion theorems under standard Lean axioms in the upstream
modules.

## Main declarations

- Section 3 (`ζ` and `1 / ζ` bounds): `Papers.arxiv_2506_18395.riemannZeta_ne_zero`,
  `Papers.arxiv_2506_18395.exists_inv_norm_riemannZeta_le`,
  `Papers.arxiv_2506_18395.exists_inv_norm_riemannZeta_le_of_ge`,
  `Papers.arxiv_2506_18395.exists_inv_norm_riemannZeta_le_of_strip`,
  `Papers.arxiv_2506_18395.riemannZeta1_ne_zero`,
  `Papers.arxiv_2506_18395.differentiableOn_invRiemannZetaAnalytic`,
  `Papers.arxiv_2506_18395.exists_norm_invRiemannZetaAnalytic_le_of_ge`,
  `Papers.arxiv_2506_18395.differentiableOn_negZetaRatio`,
  `Papers.arxiv_2506_18395.exists_norm_negZetaRatio_le_of_strip`.
- Subsection 3.1 (`ramanujanH` and moment decomposition):
  `Papers.arxiv_2506_18395.exists_norm_ramanujanH_le`,
  `Papers.arxiv_2506_18395.exists_norm_ramanujanH_le_on_lines`,
  `Papers.arxiv_2506_18395.continuousOn_ramanujanH`,
  `Papers.arxiv_2506_18395.continuous_ramanujanH_vertical`,
  `Papers.arxiv_2506_18395.ramanujanH_shift`,
  `Papers.arxiv_2506_18395.smoothedSecondMoment_eq_sum_terms`.
- Subsections 3.2–3.4 (term estimates):
  `Papers.arxiv_2506_18395.differentiableOn_invRiemannZetaAnalytic_add`,
  `Papers.arxiv_2506_18395.differentiableOn_invRiemannZetaAnalytic_sub`,
  `Papers.arxiv_2506_18395.continuous_invRiemannZetaAnalytic`,
  `Papers.arxiv_2506_18395.termC1_estimate`,
  `Papers.arxiv_2506_18395.termC2_estimate`,
  `Papers.arxiv_2506_18395.termC3Res_shift`,
  `Papers.arxiv_2506_18395.termC3_sub_termC3Res_estimate`,
  `Papers.arxiv_2506_18395.termC3_eq_kappaTilde_add_err`,
  `Papers.arxiv_2506_18395.termC3_eq_x_sq`,
  `Papers.arxiv_2506_18395.termC3_estimate_x_sq`,
  `Papers.arxiv_2506_18395.termC3_estimate_lt_x_sq`,
  `Papers.arxiv_2506_18395.termC3_estimate_ge_x_sq`,
  `Papers.arxiv_2506_18395.termC4_estimate`,
  `Papers.arxiv_2506_18395.termC4_estimate_v3`,
  `Papers.arxiv_2506_18395.termR_estimate`.
- Sections 1, 3.3 & 4 (Theorem 1.2, Theorem 1.3, `y = x²`, and `y = 2x²` asymptotics):
  `Papers.arxiv_2506_18395.theorem_1_2_part1`,
  `Papers.arxiv_2506_18395.theorem_1_2_part1_v3`,
  `Papers.arxiv_2506_18395.theorem_1_2_part2`,
  `Papers.arxiv_2506_18395.theorem_1_2`,
  `Papers.arxiv_2506_18395.theorem_1_2_v3`,
  `Papers.arxiv_2506_18395.theorem_1_3`,
  `Papers.arxiv_2506_18395.smoothedSecondMoment_x_sq_eq`,
  `Papers.arxiv_2506_18395.smoothedSecondMoment_x_sq_eq_factored`,
  `Papers.arxiv_2506_18395.smoothedSecondMoment_two_mul_x_sq_eq`,
  `Papers.arxiv_2506_18395.theorem_1_2_cutoff_family`,
  `Papers.arxiv_2506_18395.theorem_1_2_nonvacuity`,
  `Papers.arxiv_2506_18395.theorem_1_3_nonvacuity`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.18395v3`):
- Section 1 (`Introduction`): Theorem 1.2 (`\label{y<x^2}`, `\label{y>x^2}`), Theorem 1.3,
  Subsection 1.2 `y = 2x²` asymptotics, the `y = x²` secondary main term remark, and the `W_U`
  cutoff family.
- Sections 3.1–3.4 (`Proof of Theorem 1.2`): `s₃` contour shift, eq. `\eqref{C1}`,
  Subsection 3.3 (`\label{discussion}`) eq. `(3.4)` `\eqref{eq:C_3}`, Remark `\ref{K}`, and
  eq. `(3.5)` `\eqref{C3}`, and Subsection 3.4 eqs. `\eqref{C2}`, `\eqref{C4}`, `\eqref{R}`. Both
  compiled `arXiv:2506.18395v3` (`*_v3` exports) and sharper `arXiv:2506.18395v2` `C₄` bounds are
  exported.

## Formalization notes

See `README.md` (`## Formalization Notes`) and the upstream modules
(`WeightAndMellin.lean`, `ZetaEstimates.lean`, `TermEstimates.lean`, `TermC3Estimates.lean`,
`MainTheorem.lean`, `Theorem13.lean`) for compiled-source notes (`W` behavior at `0⁺`,
eq. `(3.2)`, Case 2 & eq. `(3.5)` `\eqref{C3}`, and Remark `\ref{K}` missing `i`) and their
unconditional Lean results.
-/

public section

open Complex Filter MeasureTheory PaperLib Set
open scoped ContDiff Topology

namespace Papers.arxiv_2506_18395

/-! ### Section 3 (`ζ` and `1 / ζ` strip bounds) -/

section ZetaEstimatesHeadline

/-- Nonvanishing of `riemannZeta` on `1 / 2 < Re s` (headline form of `riemannZeta_ne_zero_of_rh`,
discharging `RiemannHypothesis` via `RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem riemannZeta_ne_zero {s : ℂ} (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_rh RiemannZeta.re_eq_half_of_eq_zero hs

/-- Polynomial vertical bound on `‖riemannZeta s‖⁻¹` for `σ₀ ≤ Re s`, `1 ≤ |Im s|`
(`σ₀ > 1 / 2`), discharging `RiemannHypothesis` from `exists_inv_norm_riemannZeta_le_of_rh`. -/
theorem exists_inv_norm_riemannZeta_le {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧
      ∀ s : ℂ, σ₀ ≤ s.re → 1 ≤ |s.im| → ‖riemannZeta s‖⁻¹ ≤ C * (1 + |s.im|) ^ A :=
  exists_inv_norm_riemannZeta_le_of_rh RiemannZeta.re_eq_half_of_eq_zero hσ₀

/-- Polynomial vertical bound on `‖riemannZeta s‖⁻¹` for `σ₀ ≤ Re s`, `s ≠ 1` (`σ₀ > 1 / 2`),
discharging `RiemannHypothesis` from `exists_inv_norm_riemannZeta_le_of_rh_ge`. -/
theorem exists_inv_norm_riemannZeta_le_of_ge {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧
      ∀ s : ℂ, σ₀ ≤ s.re → s ≠ 1 → ‖riemannZeta s‖⁻¹ ≤ C * (1 + |s.im|) ^ A :=
  exists_inv_norm_riemannZeta_le_of_rh_ge RiemannZeta.re_eq_half_of_eq_zero hσ₀

/-- Polynomial strip bound on `‖riemannZeta s‖⁻¹` for `a ≤ Re s ≤ b` with `1 / 2 < a` and
`1 ∉ [a, b]`, discharging `RiemannHypothesis` from `exists_inv_norm_riemannZeta_le_of_rh_strip`. -/
theorem exists_inv_norm_riemannZeta_le_of_strip {a b : ℝ} (ha : 1 / 2 < a)
    (h1 : (1 : ℝ) ∉ Set.Icc a b) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖riemannZeta s‖⁻¹ ≤ C * (1 + |s.im|) ^ A :=
  exists_inv_norm_riemannZeta_le_of_rh_strip RiemannZeta.re_eq_half_of_eq_zero ha h1

/-- Nonvanishing of `riemannZeta₁` on `1 / 2 < Re s`, discharging `RiemannHypothesis` from
`riemannZeta1_ne_zero_of_rh`. -/
theorem riemannZeta1_ne_zero {s : ℂ} (hs : 1 / 2 < s.re) : riemannZeta₁ s ≠ 0 :=
  riemannZeta1_ne_zero_of_rh RiemannZeta.re_eq_half_of_eq_zero hs

/-- Holomorphicity of `invRiemannZetaAnalytic` on `1 / 2 < Re w`, discharging `RiemannHypothesis`
from `differentiableOn_invRiemannZetaAnalytic_of_rh`. -/
theorem differentiableOn_invRiemannZetaAnalytic :
    DifferentiableOn ℂ invRiemannZetaAnalytic {w : ℂ | 1 / 2 < w.re} :=
  differentiableOn_invRiemannZetaAnalytic_of_rh RiemannZeta.re_eq_half_of_eq_zero

/-- Polynomial vertical bound on `‖invRiemannZetaAnalytic w‖` for `σ₀ ≤ Re w` (`σ₀ > 1 / 2`),
discharging `RiemannHypothesis` from `exists_norm_invRiemannZetaAnalytic_le_of_rh_ge`. -/
theorem exists_norm_invRiemannZetaAnalytic_le_of_ge {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧
      ∀ w : ℂ, σ₀ ≤ w.re → ‖invRiemannZetaAnalytic w‖ ≤ C * (1 + |w.im|) ^ A :=
  exists_norm_invRiemannZetaAnalytic_le_of_rh_ge RiemannZeta.re_eq_half_of_eq_zero hσ₀

/-- Holomorphicity of `negZetaRatio` on `1 / 2 < Re s`, discharging `RiemannHypothesis` from
`differentiableOn_negZetaRatio_of_rh`. -/
theorem differentiableOn_negZetaRatio :
    DifferentiableOn ℂ negZetaRatio {s : ℂ | 1 / 2 < s.re} :=
  differentiableOn_negZetaRatio_of_rh RiemannZeta.re_eq_half_of_eq_zero

/-- Polynomial vertical bound on `‖negZetaRatio s‖` for `a ≤ Re s ≤ b` (`1 / 2 < a`),
discharging `RiemannHypothesis` from `exists_norm_negZetaRatio_le_of_rh_strip`. -/
theorem exists_norm_negZetaRatio_le_of_strip {a b : ℝ} (ha : 1 / 2 < a) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖negZetaRatio s‖ ≤ C * (1 + |s.im|) ^ A :=
  exists_norm_negZetaRatio_le_of_rh_strip RiemannZeta.re_eq_half_of_eq_zero (b := b) ha

end ZetaEstimatesHeadline

/-! ### Subsection 3.1 (`ramanujanH` bounds and moment decomposition) -/

section ContourShiftsHeadline

/-- Polynomial strip bound on `ramanujanH W s₁ s₂ y c₃'`, discharging `RiemannHypothesis` from
`exists_norm_ramanujanH_le_of_rh`. -/
theorem exists_norm_ramanujanH_le {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0)
    {y c₃' a₁ b₁ a₂ b₂ : ℝ} (hy : 0 < y) (hc₃'_1 : c₃' < 1) (hc₃'_b₁ : c₃' < 2 - b₁)
    (hc₃'_b₂ : c₃' < 2 - b₂) (hc₃'_b₁₂ : c₃' < 3 - (b₁ + b₂))
    (hσ₀ : 1 / 2 < 2 * c₃' + a₁ + a₂ - 2) :
    ∃ C P₁ P₂ : ℝ, 0 < C ∧ 0 ≤ P₁ ∧ 0 ≤ P₂ ∧
      ∀ s₁ s₂ : ℂ, s₁.re ∈ Set.Icc a₁ b₁ → s₂.re ∈ Set.Icc a₂ b₂ →
        ‖ramanujanH W s₁ s₂ y c₃'‖ ≤
          C * y ^ c₃' * (1 + |s₁.im|) ^ P₁ * (1 + |s₂.im|) ^ P₂ :=
  exists_norm_ramanujanH_le_of_rh RiemannZeta.re_eq_half_of_eq_zero hW_diff hW_supp hW_pos hy
    hc₃'_1 hc₃'_b₁ hc₃'_b₂ hc₃'_b₁₂ hσ₀

/-- Specialization of `exists_norm_ramanujanH_le` to fixed vertical lines `Re s₁ = c₁` and
`Re s₂ = c₂`, discharging `RiemannHypothesis` from `exists_norm_ramanujanH_le_on_lines_of_rh`. -/
theorem exists_norm_ramanujanH_le_on_lines {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0) {y c₁ c₂ c₃' : ℝ}
    (hy : 0 < y) (hc₃'_1 : c₃' < 1) (hc₃'_c₁ : c₃' < 2 - c₁) (hc₃'_c₂ : c₃' < 2 - c₂)
    (hc₃'_c₁₂ : c₃' < 3 - (c₁ + c₂)) (hσ₀ : 1 / 2 < 2 * c₃' + c₁ + c₂ - 2) :
    ∃ C P₁ P₂ : ℝ, 0 < C ∧ 0 ≤ P₁ ∧ 0 ≤ P₂ ∧
      ∀ s₁ s₂ : ℂ, s₁.re = c₁ → s₂.re = c₂ →
        ‖ramanujanH W s₁ s₂ y c₃'‖ ≤
          C * y ^ c₃' * (1 + |s₁.im|) ^ P₁ * (1 + |s₂.im|) ^ P₂ :=
  exists_norm_ramanujanH_le_on_lines_of_rh RiemannZeta.re_eq_half_of_eq_zero hW_diff hW_supp
    hW_pos hy hc₃'_1 hc₃'_c₁ hc₃'_c₂ hc₃'_c₁₂ hσ₀

/-- Joint continuity of `(s₁, s₂) ↦ ramanujanH W s₁ s₂ y c₃'` on vertical strips, discharging
`RiemannHypothesis` from `continuousOn_ramanujanH_of_rh`. -/
theorem continuousOn_ramanujanH {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0)
    {y c₃' a₁ b₁ a₂ b₂ : ℝ} (hy : 0 < y) (hc₃'_1 : c₃' < 1) (hc₃'_b₁ : c₃' < 2 - b₁)
    (hc₃'_b₂ : c₃' < 2 - b₂) (hc₃'_b₁₂ : c₃' < 3 - (b₁ + b₂))
    (hσ₀ : 1 / 2 < 2 * c₃' + a₁ + a₂ - 2) :
    ContinuousOn (fun p : ℂ × ℂ ↦ ramanujanH W p.1 p.2 y c₃')
      ((Complex.re ⁻¹' Set.Icc a₁ b₁) ×ˢ (Complex.re ⁻¹' Set.Icc a₂ b₂)) :=
  continuousOn_ramanujanH_of_rh RiemannZeta.re_eq_half_of_eq_zero hW_diff hW_supp hW_pos hy
    hc₃'_1 hc₃'_b₁ hc₃'_b₂ hc₃'_b₁₂ hσ₀

/-- Continuity of `ramanujanH` along vertical lines `Re s₁ = c₁`, `Re s₂ = c₂`, discharging
`RiemannHypothesis` from `continuous_ramanujanH_vertical_of_rh`. -/
theorem continuous_ramanujanH_vertical {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0) {y c₁ c₂ c₃' : ℝ}
    (hy : 0 < y) (hc₃'_1 : c₃' < 1) (hc₃'_c₁ : c₃' < 2 - c₁) (hc₃'_c₂ : c₃' < 2 - c₂)
    (hc₃'_c₁₂ : c₃' < 3 - (c₁ + c₂)) (hσ₀ : 1 / 2 < 2 * c₃' + c₁ + c₂ - 2) :
    Continuous fun p : ℝ × ℝ ↦
      ramanujanH W ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I)
        ((c₂ : ℂ) + (p.2 : ℂ) * Complex.I) y c₃' :=
  continuous_ramanujanH_vertical_of_rh RiemannZeta.re_eq_half_of_eq_zero hW_diff hW_supp hW_pos hy
    hc₃'_1 hc₃'_c₁ hc₃'_c₂ hc₃'_c₁₂ hσ₀

/-- **Contour shift of `ramanujanH`**: shifts `Re s₃` from `c₃ > 1` to `c₃'` across the four
simple poles `1`, `2 - s₂`, `2 - s₁`, and `3 - s₁ - s₂`, discharging `RiemannHypothesis` from
`ramanujanH_shift_of_rh`. -/
theorem ramanujanH_shift {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0) {s₁ s₂ : ℂ}
    {y c₃ c₃' : ℝ} (hy : 0 < y) (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) (hne : s₁.re ≠ s₂.re)
    (hsum : s₁.re + s₂.re < 3) (hdiff : |s₁.re - s₂.re| < 1) (hc₃ : 1 < c₃)
    (hc₃'_lo : -2 < c₃') (hc₃'_1 : c₃' < 2 - s₁.re) (hc₃'_2 : c₃' < 2 - s₂.re)
    (hc₃'_12 : c₃' < 3 - (s₁.re + s₂.re)) (hσ₀ : 1 / 2 < 2 * c₃' + s₁.re + s₂.re - 2) :
    ramanujanH W s₁ s₂ y c₃ =
      riemannZeta s₁ * riemannZeta s₂ * riemannZeta (s₁ + s₂ - 1) / riemannZeta (s₁ + s₂) *
          (y : ℂ) * mellinW W 1 +
        riemannZeta (2 - s₂) * riemannZeta (1 - s₂ + s₁) * riemannZeta s₁ /
            riemannZeta (2 + s₁ - s₂) *
          (y : ℂ) ^ (2 - s₂) * mellinW W (2 - s₂) +
        riemannZeta (2 - s₁) * riemannZeta (1 - s₁ + s₂) * riemannZeta s₂ /
            riemannZeta (2 + s₂ - s₁) *
          (y : ℂ) ^ (2 - s₁) * mellinW W (2 - s₁) +
        riemannZeta (3 - s₁ - s₂) * riemannZeta (2 - s₁) * riemannZeta (2 - s₂) /
            riemannZeta (4 - (s₁ + s₂)) *
          (y : ℂ) ^ (3 - s₁ - s₂) * mellinW W (3 - s₁ - s₂) +
        ramanujanH W s₁ s₂ y c₃' :=
  ramanujanH_shift_of_rh RiemannZeta.re_eq_half_of_eq_zero hW_diff hW_supp hW_pos hy hs₁ hs₂
    hne hsum hdiff hc₃ hc₃'_lo hc₃'_1 hc₃'_2 hc₃'_12 hσ₀

/-- **Five-term contour decomposition**: `smoothedSecondMoment W x y = C₁ + C₂ + C₃ + C₄ + R`,
discharging `RiemannHypothesis` from `smoothedSecondMoment_eq_sum_terms_of_rh`. -/
theorem smoothedSecondMoment_eq_sum_terms {x y c₁ c₂ c₃' : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hc₁ : 1 < c₁) (hc₂ : 1 < c₂) (hne : c₁ ≠ c₂) (hsum : c₁ + c₂ < 3)
    (hdiff : |c₁ - c₂| < 1) (hc₃'_lo : -2 < c₃') (hc₃'_1 : c₃' < 2 - c₁)
    (hc₃'_2 : c₃' < 2 - c₂) (hc₃'_12 : c₃' < 3 - (c₁ + c₂))
    (hσ₀ : 1 / 2 < 2 * c₃' + c₁ + c₂ - 2) {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0) :
    smoothedSecondMoment W x y =
      termC1 W x y c₁ c₂ + termC2 W x y c₁ c₂ + termC3 W x y c₁ c₂ +
        termC4 W x y c₁ c₂ + termR W x y c₁ c₂ c₃' :=
  smoothedSecondMoment_eq_sum_terms_of_rh RiemannZeta.re_eq_half_of_eq_zero hx hy hc₁ hc₂ hne
    hsum hdiff hc₃'_lo hc₃'_1 hc₃'_2 hc₃'_12 hσ₀ hW_diff hW_supp hW_pos

end ContourShiftsHeadline

/-! ### Subsections 3.2–3.4 (term estimates for `C₁`, `C₂`, `C₃`, `C₄`, `R`) -/

section TermAndErrorEstimatesHeadline

/-- Holomorphicity of `s ↦ invRiemannZetaAnalytic (s + δ)` on `1 / 2 - Re δ < Re s`,
discharging `RiemannHypothesis` from `differentiableOn_invRiemannZetaAnalytic_add_of_rh`. -/
theorem differentiableOn_invRiemannZetaAnalytic_add (δ : ℂ) :
    DifferentiableOn ℂ (fun s ↦ invRiemannZetaAnalytic (s + δ))
      {s : ℂ | 1 / 2 - δ.re < s.re} :=
  differentiableOn_invRiemannZetaAnalytic_add_of_rh RiemannZeta.re_eq_half_of_eq_zero δ

/-- Holomorphicity of `s ↦ invRiemannZetaAnalytic (c - s)` on `Re s < Re c - 1 / 2`,
discharging `RiemannHypothesis` from `differentiableOn_invRiemannZetaAnalytic_sub_of_rh`. -/
theorem differentiableOn_invRiemannZetaAnalytic_sub (c : ℂ) :
    DifferentiableOn ℂ (fun s ↦ invRiemannZetaAnalytic (c - s))
      {s : ℂ | s.re < c.re - 1 / 2} :=
  differentiableOn_invRiemannZetaAnalytic_sub_of_rh RiemannZeta.re_eq_half_of_eq_zero c

/-- Continuity of `p ↦ invRiemannZetaAnalytic (f p)` on `1 / 2 < Re (f p)`, discharging
`RiemannHypothesis` from `continuous_invRiemannZetaAnalytic_of_rh`. -/
theorem continuous_invRiemannZetaAnalytic {α : Type*} [TopologicalSpace α] {f : α → ℂ}
    (hf : Continuous f) (hre : ∀ p : α, 1 / 2 < (f p).re) :
    Continuous fun p ↦ invRiemannZetaAnalytic (f p) :=
  continuous_invRiemannZetaAnalytic_of_rh RiemannZeta.re_eq_half_of_eq_zero hf hre

/-- **Main-term extraction and bound for `termC1`**: headline version of
`termC1_estimate_of_rh`, discharging `RiemannHypothesis` via `RiemannZeta.re_eq_half_of_eq_zero`. -/
theorem termC1_estimate {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε₀ c₁ c₂ : ℝ} (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 4)
    (hc₁ : 1 < c₁) (hc₁_hi : c₁ < 3 / 2) (hc₁₂ : 2 - c₁ < c₂) (c₂_main : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 1 ≤ x → 0 < y →
      ‖termC1 W x y c₁ c₂ - ((y * x ^ 2 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
          verticalIntegral (fun s ↦ mellinW W (2 - s) * mellinW W s) c₂_main‖ ≤
        C * y * x ^ (1 / 2 + ε₀) :=
  termC1_estimate_of_rh RiemannZeta.re_eq_half_of_eq_zero hW_diff hW_supp hW_pos hε₀ hε₀_le
    hc₁ hc₁_hi hc₁₂ c₂_main

/-- **Upper bound for `termC2`**: headline version of `termC2_estimate_of_rh`, discharging
`RiemannHypothesis` via `RiemannZeta.re_eq_half_of_eq_zero`. -/
theorem termC2_estimate {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε₀ c₁ c₂ : ℝ} (hε₀ : 0 < ε₀) (hc₁ : 1 < c₁)
    (hc₁₂ : c₁ < c₂) (hc₂_hi : c₂ < 3 / 2 - ε₀ / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      ‖termC2 W x y c₁ c₂‖ ≤ C * y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2) :=
  termC2_estimate_of_rh RiemannZeta.re_eq_half_of_eq_zero hW_diff hW_supp hW_pos hε₀ hc₁ hc₁₂
    hc₂_hi

/-- Contour-abscissa invariance for `termC3Res` on `1 / 2 < a ≤ b`, discharging
`RiemannHypothesis` from `termC3Res_shift_of_rh`. -/
theorem termC3Res_shift {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 1 / 2 < a)
    (hab : a ≤ b) :
    termC3Res W x y b = termC3Res W x y a :=
  termC3Res_shift_of_rh RiemannZeta.re_eq_half_of_eq_zero hW_diff hW_supp hW_pos hx hy ha hab

/-- Remainder estimate for `termC3 - termC3Res`, discharging `RiemannHypothesis` from
`termC3_sub_termC3Res_estimate_of_rh`. -/
theorem termC3_sub_termC3Res_estimate {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε₀ c₁ c₂ : ℝ}
    (hε₀ : 0 < ε₀) (hc₁ : 1 < c₁) (hc₁_hi : c₁ < 3 / 2 - ε₀ / 2) (hc₁₂ : c₁ < c₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      ‖termC3 W x y c₁ c₂ - termC3Res W x y c₁‖ ≤
        C * y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2) :=
  termC3_sub_termC3Res_estimate_of_rh RiemannZeta.re_eq_half_of_eq_zero hW_diff hW_supp hW_pos
    hε₀ hc₁ hc₁_hi hc₁₂

/-- **Remainder estimate for `termC3 - (y^{2 - c₁} x^{2c₁} / ζ(2)) * kappaTilde`**: headline
version of `termC3_eq_kappaTilde_add_err_of_rh`, discharging `RiemannHypothesis`. -/
theorem termC3_eq_kappaTilde_add_err {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε₀ c₁ c₂ : ℝ}
    (hε₀ : 0 < ε₀) (hc₁ : 1 < c₁) (hc₁_hi : c₁ < 3 / 2 - ε₀ / 2) (hc₁₂ : c₁ < c₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      ‖termC3 W x y c₁ c₂ -
        ((y ^ (2 - c₁) * x ^ (2 * c₁) : ℝ) : ℂ) / riemannZeta 2 * kappaTilde W x y c₁‖ ≤
        C * y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2) :=
  termC3_eq_kappaTilde_add_err_of_rh RiemannZeta.re_eq_half_of_eq_zero hW_diff hW_supp hW_pos
    hε₀ hc₁ hc₁_hi hc₁₂

/-- **Secondary-term extraction for `termC3` at `y = x²`**: headline version of
`termC3_eq_x_sq_of_rh`, discharging `RiemannHypothesis`. -/
theorem termC3_eq_x_sq {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε₀ c₁ c₂ : ℝ} (hε₀ : 0 < ε₀) (hc₁ : 1 < c₁)
    (hc₁_hi : c₁ < 3 / 2 - ε₀ / 2) (hc₁₂ : c₁ < c₂) {c₁_res : ℝ} (hc₁_res : 1 / 2 < c₁_res) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x →
      ‖termC3 W x (x ^ 2) c₁ c₂ - termC3Res W x (x ^ 2) c₁_res‖ ≤ C * x ^ (5 / 2 + 3 * ε₀ / 2) :=
  termC3_eq_x_sq_of_rh RiemannZeta.re_eq_half_of_eq_zero hW_diff hW_supp hW_pos hε₀ hc₁ hc₁_hi
    hc₁₂ hc₁_res

/-- **Upper bound for `termC3` at `y = x²`**: headline version of `termC3_estimate_x_sq_of_rh`,
discharging `RiemannHypothesis`. -/
theorem termC3_estimate_x_sq {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε₀ c₁ c₂ : ℝ}
    (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 4) (hc₁ : 1 < c₁) (hc₁_hi : c₁ < 3 / 2 - ε₀ / 2)
    (hc₁₂ : c₁ < c₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → ‖termC3 W x (x ^ 2) c₁ c₂‖ ≤ C * x ^ 4 :=
  termC3_estimate_x_sq_of_rh RiemannZeta.re_eq_half_of_eq_zero hW_diff hW_supp hW_pos hε₀ hε₀_le
    hc₁ hc₁_hi hc₁₂

/-- **Upper bound for `termC3` (`y ≤ x²` regime)**: headline version of
`termC3_estimate_lt_x_sq_of_rh`, discharging `RiemannHypothesis`. -/
theorem termC3_estimate_lt_x_sq {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε₀ c₁ c₂ : ℝ}
    (hε₀ : 0 < ε₀) (hc₁ : 1 < c₁) (hc₁_hi : c₁ < 3 / 2 - ε₀ / 2) (hc₁₂ : c₁ < c₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      ‖termC3 W x y c₁ c₂‖ ≤
        C * (y ^ (3 / 2 - ε₀) * x ^ (1 + 2 * ε₀) +
          y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2)) :=
  termC3_estimate_lt_x_sq_of_rh RiemannZeta.re_eq_half_of_eq_zero hW_diff hW_supp hW_pos hε₀ hc₁
    hc₁_hi hc₁₂

/-- **Upper bound for `termC3` (`y ≥ x²` regime)**: headline version of
`termC3_estimate_ge_x_sq_of_rh`, discharging `RiemannHypothesis`. -/
theorem termC3_estimate_ge_x_sq {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε₀ c₁ c₂ : ℝ}
    (hε₀ : 0 < ε₀) (hc₁ : 1 < c₁) (hc₁_hi : c₁ < 3 / 2 - ε₀ / 2) (hc₁₂ : c₁ < c₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      ‖termC3 W x y c₁ c₂‖ ≤
        C * (y ^ ε₀ * x ^ (4 - 2 * ε₀) + y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2)) :=
  termC3_estimate_ge_x_sq_of_rh RiemannZeta.re_eq_half_of_eq_zero hW_diff hW_supp hW_pos hε₀ hc₁
    hc₁_hi hc₁₂

/-- **Upper bound for `termC4`**: headline version of `termC4_estimate_of_rh`, discharging
`RiemannHypothesis`. -/
theorem termC4_estimate {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε₀ c₁ c₂ : ℝ} (hε₀ : 0 < ε₀) (hc₁ : 1 < c₁)
    (hc₁_hi : c₁ < 7 / 4 - ε₀ / 2) (hc₂ : 1 < c₂) (hc₂_hi : c₂ < 7 / 4 - ε₀ / 2)
    (hsum : c₁ + c₂ < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      ‖termC4 W x y c₁ c₂‖ ≤ C * y ^ (-1 / 2 + ε₀) * x ^ (7 / 2 - ε₀) :=
  termC4_estimate_of_rh RiemannZeta.re_eq_half_of_eq_zero hW_diff hW_supp hW_pos hε₀ hc₁ hc₁_hi
    hc₂ hc₂_hi hsum

/-- **Upper bound for `termC4` (`arXiv:2506.18395v3` contour `3 / 2 - ε₀ / 2`)**: headline version
of `termC4_estimate_v3_of_rh`, discharging `RiemannHypothesis`. -/
theorem termC4_estimate_v3 {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε₀ c₁ c₂ : ℝ} (hε₀ : 0 < ε₀) (hc₁ : 1 < c₁)
    (hc₁_hi : c₁ < 3 / 2 - ε₀ / 2) (hc₂ : 1 < c₂) (hc₂_hi : c₂ < 3 / 2 - ε₀ / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      ‖termC4 W x y c₁ c₂‖ ≤ C * y ^ ε₀ * x ^ (3 - ε₀) :=
  termC4_estimate_v3_of_rh RiemannZeta.re_eq_half_of_eq_zero hW_diff hW_supp hW_pos hε₀ hc₁
    hc₁_hi hc₂ hc₂_hi

/-- **Upper bound for `termR`**: headline version of `termR_estimate_of_rh`, discharging
`RiemannHypothesis`. -/
theorem termR_estimate {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε₀ c₁ c₂ : ℝ} (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 4)
    (hc₁ : 1 < c₁) (hc₂ : 1 < c₂) (hsum : c₁ + c₂ < 9 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      ‖termR W x y c₁ c₂ (3 / 4)‖ ≤ C * y ^ (3 / 4 : ℝ) * x ^ (1 + ε₀) :=
  termR_estimate_of_rh RiemannZeta.re_eq_half_of_eq_zero hW_diff hW_supp hW_pos hε₀ hε₀_le hc₁
    hc₂ hsum

end TermAndErrorEstimatesHeadline

/-! ### Sections 1, 3.3 & 4 (Theorem 1.2, Theorem 1.3, `y = x²`, `y = 2x²`, cutoff family) -/

section MainTheoremHeadline

/-- **First asymptotic regime (`1 ≤ x ≤ y ≤ x²`)**: headline form of `theorem_1_2_part1_of_rh`
with `RiemannHypothesis` discharged via `RiemannZeta.re_eq_half_of_eq_zero`. -/
theorem theorem_1_2_part1 {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε : ℝ} (hε : 0 < ε) (c₂ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x ^ 2 →
      ‖smoothedSecondMoment W x y -
        ((y * x ^ 2 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
          verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂‖ ≤
        C * (y ^ (-1 / 2 + ε) * x ^ (7 / 2 - ε) + y ^ (3 / 2 - ε) * x ^ (1 + 2 * ε)) :=
  theorem_1_2_part1_of_rh RiemannZeta.re_eq_half_of_eq_zero hW_diff hW_supp hW_pos hε c₂

/-- **Second asymptotic regime (`1 ≤ x`, `x² ≤ y`)**: headline form of `theorem_1_2_part2_of_rh`
with `RiemannHypothesis` discharged via `RiemannZeta.re_eq_half_of_eq_zero`. -/
theorem theorem_1_2_part2 {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε : ℝ} (hε : 0 < ε) (c₂ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 1 ≤ x → x ^ 2 ≤ y →
      ‖smoothedSecondMoment W x y -
        ((y * x ^ 2 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
          verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂‖ ≤
        C * (y * x ^ (1 / 2 + ε) + y ^ ε * x ^ (4 - 2 * ε)) :=
  theorem_1_2_part2_of_rh RiemannZeta.re_eq_half_of_eq_zero hW_diff hW_supp hW_pos hε c₂

/-- **Theorem 1.2 (combined asymptotic regimes)**: headline form of `theorem_1_2_of_rh` with
`RiemannHypothesis` discharged via `RiemannZeta.re_eq_half_of_eq_zero`. -/
theorem theorem_1_2 {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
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
          C * (y * x ^ (1 / 2 + ε) + y ^ ε * x ^ (4 - 2 * ε))) :=
  theorem_1_2_of_rh RiemannZeta.re_eq_half_of_eq_zero hW_diff hW_supp hW_pos hε c₂

/-- **Secondary main term asymptotic at `y = x²`**: headline form of
`smoothedSecondMoment_x_sq_eq_of_rh` with `RiemannHypothesis` discharged. -/
theorem smoothedSecondMoment_x_sq_eq {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε c₁_res : ℝ}
    (hε : 0 < ε) (hc₁_res : 1 / 2 < c₁_res) (c₂ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖smoothedSecondMoment W x (x ^ 2) -
        (((x ^ 4 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
            verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂ +
          termC3Res W x (x ^ 2) c₁_res)‖ ≤
        C * x ^ (5 / 2 + ε) :=
  smoothedSecondMoment_x_sq_eq_of_rh RiemannZeta.re_eq_half_of_eq_zero hW_diff hW_supp hW_pos hε
    hc₁_res c₂

/-- Factored `x⁴`-scaling form of `smoothedSecondMoment_x_sq_eq`, discharging `RiemannHypothesis`
from `smoothedSecondMoment_x_sq_eq_factored_of_rh`. -/
theorem smoothedSecondMoment_x_sq_eq_factored {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε c₁_res : ℝ}
    (hε : 0 < ε) (hc₁_res : 1 / 2 < c₁_res) (c₂ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖smoothedSecondMoment W x (x ^ 2) -
        ((x ^ 4 : ℝ) : ℂ) / riemannZeta 2 *
          (mellinW W 1 * verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂ +
            verticalIntegral
              (fun s₁ ↦ negZetaRatio s₁ * mellinW W (2 - s₁) * mellinW W s₁ ^ 2) c₁_res)‖ ≤
        C * x ^ (5 / 2 + ε) :=
  smoothedSecondMoment_x_sq_eq_factored_of_rh RiemannZeta.re_eq_half_of_eq_zero hW_diff hW_supp
    hW_pos hε hc₁_res c₂

/-- **Smooth cutoff-family specialization**: headline form of `theorem_1_2_cutoff_family_of_rh`
with `RiemannHypothesis` discharged. -/
theorem theorem_1_2_cutoff_family {U ε c₁_res : ℝ} (hU : 4 ≤ U) (hε : 0 < ε)
    (hc₁_res : 1 / 2 < c₁_res) (c₂ : ℝ) :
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
            C * x ^ (5 / 2 + ε))) :=
  theorem_1_2_cutoff_family_of_rh RiemannZeta.re_eq_half_of_eq_zero hU hε hc₁_res c₂

/-- **Non-vacuity and non-degeneracy witness**: headline form of `theorem_1_2_nonvacuity_of_rh`
with `RiemannHypothesis` discharged. -/
theorem theorem_1_2_nonvacuity {ε : ℝ} (hε : 0 < ε) (c₂ : ℝ) :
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
          C * (y * x ^ (1 / 2 + ε) + y ^ ε * x ^ (4 - 2 * ε))) :=
  theorem_1_2_nonvacuity_of_rh RiemannZeta.re_eq_half_of_eq_zero hε c₂

/-- **First asymptotic regime (`y^ε x^{3 - ε}` bound)**: headline form of
`theorem_1_2_part1_v3_of_rh` with `RiemannHypothesis` discharged via
`RiemannZeta.re_eq_half_of_eq_zero`. -/
theorem theorem_1_2_part1_v3 {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε : ℝ} (hε : 0 < ε)
    (c₂ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x ^ 2 →
      ‖smoothedSecondMoment W x y -
        ((y * x ^ 2 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
          verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂‖ ≤
        C * (y ^ ε * x ^ (3 - ε) + y ^ (3 / 2 - ε) * x ^ (1 + 2 * ε)) :=
  theorem_1_2_part1_v3_of_rh RiemannZeta.re_eq_half_of_eq_zero hW_diff hW_supp hW_pos hε c₂

/-- **Theorem 1.2 (combined asymptotic regimes, `y^ε x^{3 - ε}` Part 1 formulation)**: headline
form of `theorem_1_2_v3_of_rh` with `RiemannHypothesis` discharged via
`RiemannZeta.re_eq_half_of_eq_zero`. -/
theorem theorem_1_2_v3 {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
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
          C * (y * x ^ (1 / 2 + ε) + y ^ ε * x ^ (4 - 2 * ε))) :=
  theorem_1_2_v3_of_rh RiemannZeta.re_eq_half_of_eq_zero hW_diff hW_supp hW_pos hε c₂

/-- **Theorem 1.3 (refined asymptotic expansion with secondary `kappaTilde` term)**: headline form
of `theorem_1_3_of_rh` with `RiemannHypothesis` discharged via
`RiemannZeta.re_eq_half_of_eq_zero`. -/
theorem theorem_1_3 {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε c₁ : ℝ} (hε : 0 < ε) (hc₁ : 1 / 2 < c₁) (c₂ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 1 ≤ x → x ≤ y →
      ‖smoothedSecondMoment W x y -
        (((y * x ^ 2 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
            verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂ +
          ((y ^ (2 - c₁) * x ^ (2 * c₁) : ℝ) : ℂ) / riemannZeta 2 * kappaTilde W x y c₁)‖ ≤
        C * (y * x ^ (1 / 2 + ε) + y ^ (1 / 2 + ε) * x ^ (3 / 2 + ε) +
          y ^ ε * x ^ (3 + ε) + y ^ (3 / 4 : ℝ) * x ^ (1 + ε)) :=
  theorem_1_3_of_rh RiemannZeta.re_eq_half_of_eq_zero hW_diff hW_supp hW_pos hε hc₁ c₂

/-- **Secondary-term asymptotic at `y = 2x²`**: headline form of
`smoothedSecondMoment_two_mul_x_sq_eq_of_rh` with `RiemannHypothesis` discharged via
`RiemannZeta.re_eq_half_of_eq_zero`. -/
theorem smoothedSecondMoment_two_mul_x_sq_eq {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε c₁ : ℝ} (hε : 0 < ε)
    (hc₁ : 1 / 2 < c₁) (c₂ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖smoothedSecondMoment W x (2 * x ^ 2) -
        (((2 * x ^ 4 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
            verticalIntegral (fun s₂ ↦ mellinW W (2 - s₂) * mellinW W s₂) c₂ +
          (((2 * x ^ 2) ^ (2 - c₁) * x ^ (2 * c₁) : ℝ) : ℂ) / riemannZeta 2 *
            kappaTilde W x (2 * x ^ 2) c₁)‖ ≤
        C * x ^ (3 + ε) :=
  smoothedSecondMoment_two_mul_x_sq_eq_of_rh RiemannZeta.re_eq_half_of_eq_zero hW_diff hW_supp
    hW_pos hε hc₁ c₂

/-- **Joint non-vacuity and main-term non-degeneracy witness for Theorem 1.3**: headline form of
`theorem_1_3_nonvacuity_of_rh` with `RiemannHypothesis` discharged via
`RiemannZeta.re_eq_half_of_eq_zero`. -/
theorem theorem_1_3_nonvacuity {ε c₁ : ℝ} (hε : 0 < ε) (hc₁ : 1 / 2 < c₁) (c₂ : ℝ) :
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
            y ^ ε * x ^ (3 + ε) + y ^ (3 / 4 : ℝ) * x ^ (1 + ε))) :=
  theorem_1_3_nonvacuity_of_rh RiemannZeta.re_eq_half_of_eq_zero hε hc₁ c₂

end MainTheoremHeadline

end Papers.arxiv_2506_18395
