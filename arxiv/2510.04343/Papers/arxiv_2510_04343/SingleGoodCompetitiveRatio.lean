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

public import Papers.arxiv_2510_04343.SingleGoodDualEnvelope

/-!
# Single-Good Worst-Case Competitive Ratio

This module formalizes the single-good worst-case competitive ratio inner infimum and outer
posted-price optimization problem over `ProbabilityTheory.meanMadAmbiguitySet` from Section 7 of
van Eck, Kleer, and van Leeuwaarden (`arXiv:2510.04343v2`), reproducing the closed-form optimal
price and competitive ratio of Kleer and van Leeuwaarden (2024).

## Main declarations

- `Papers.arxiv_2510_04343.singleGoodOptCRValue`,
  `Papers.arxiv_2510_04343.singleGoodOptCRValue_def`,
  `Papers.arxiv_2510_04343.singleGoodOptCRValue_zero`,
  `Papers.arxiv_2510_04343.singleGoodOptCRValue_pos`,
  `Papers.arxiv_2510_04343.singleGoodOptCRValue_lt_one`: optimal worst-case single-good
  competitive ratio value, boundary value at `d = 0`, and strict bounds in `(0, 1)`.
- `Papers.arxiv_2510_04343.singleGoodOptCRPrice`,
  `Papers.arxiv_2510_04343.singleGoodOptCRPrice_def`,
  `Papers.arxiv_2510_04343.singleGoodOptCRPrice_zero`: optimal single-good competitive ratio
  posted price and boundary value at `d = 0`.
- `Papers.arxiv_2510_04343.inf_singleGoodCR_eq_of_lt`,
  `Papers.arxiv_2510_04343.inf_singleGoodCR_eq_of_ge`,
  `Papers.arxiv_2510_04343.inf_singleGoodCR_eq`: closed-form inner worst-case competitive ratio
  infimum over `ProbabilityTheory.meanMadAmbiguitySet μ d`.
- `Papers.arxiv_2510_04343.inf_singleGoodCR_at_optPrice`,
  `Papers.arxiv_2510_04343.inf_singleGoodCR_lt_of_ne`,
  `Papers.arxiv_2510_04343.inf_singleGoodCR_le`,
  `Papers.arxiv_2510_04343.sup_inf_singleGoodCR_eq`,
  `Papers.arxiv_2510_04343.singleGoodOptCRPrice_isLeast`: attainment at `singleGoodOptCRPrice`,
  strict suboptimality away from `singleGoodOptCRPrice`, outer supremum equality, and unique
  maximizer characterization.

## Source correspondence

- `Main.tex` (`arXiv:2510.04343v2`):
  - Section 7: single-good worst-case competitive ratio optimal price
    `p^*_{cr}` (Kleer and van Leeuwaarden, 2024) and optimal competitive ratio characterization.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2510_04343

/-! ### Optimal Single-Good Competitive Ratio Value and Price -/

section OptimalCR

/-- Optimal worst-case competitive ratio for selling a single good under mean–MAD ambiguity
`ProbabilityTheory.meanMadAmbiguitySet μ d`. -/
noncomputable def singleGoodOptCRValue (μ d : ℝ) : ℝ :=
  if d ≤ (2 * Real.sqrt 5 - 4) * μ then
    (Real.sqrt (8 * μ + d) - 3 * Real.sqrt d) / (Real.sqrt (8 * μ + d) - Real.sqrt d)
  else
    ((2 * μ - d) / (2 * μ + d)) ^ 2

/-- Unfolding formula for `Papers.arxiv_2510_04343.singleGoodOptCRValue`. -/
lemma singleGoodOptCRValue_def (μ d : ℝ) :
    singleGoodOptCRValue μ d =
      if d ≤ (2 * Real.sqrt 5 - 4) * μ then
        (Real.sqrt (8 * μ + d) - 3 * Real.sqrt d) / (Real.sqrt (8 * μ + d) - Real.sqrt d)
      else
        ((2 * μ - d) / (2 * μ + d)) ^ 2 :=
  rfl

private lemma zero_le_cr_threshold {μ : ℝ} (hμ : 0 < μ) :
    (0 : ℝ) ≤ (2 * Real.sqrt 5 - 4) * μ := by
  have h5 : 2 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  exact mul_nonneg (sub_nonneg.mpr (by linarith)) hμ.le

/-- Boundary value of `singleGoodOptCRValue` at `d = 0` for `0 < μ`. -/
lemma singleGoodOptCRValue_zero {μ : ℝ} (hμ : 0 < μ) :
    singleGoodOptCRValue μ 0 = 1 := by
  rw [singleGoodOptCRValue_def, ite_eq_left (zero_le_cr_threshold hμ)]
  have hsqrt : Real.sqrt (8 * μ + 0) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (by positivity) le_rfl))
  rw [Real.sqrt_zero, mul_zero, sub_zero, div_self hsqrt]

/-- Optimal posted price maximizing the worst-case competitive ratio for selling a single good
under mean–MAD ambiguity `ProbabilityTheory.meanMadAmbiguitySet μ d`. -/
noncomputable def singleGoodOptCRPrice (μ d : ℝ) : ℝ :=
  if d ≤ (2 * Real.sqrt 5 - 4) * μ then
    μ * (1 - (Real.sqrt (d * (8 * μ + d)) - d) / (4 * μ))
  else
    μ * ((2 * μ - d) / (2 * μ + d))

/-- Unfolding formula for `Papers.arxiv_2510_04343.singleGoodOptCRPrice`. -/
lemma singleGoodOptCRPrice_def (μ d : ℝ) :
    singleGoodOptCRPrice μ d =
      if d ≤ (2 * Real.sqrt 5 - 4) * μ then
        μ * (1 - (Real.sqrt (d * (8 * μ + d)) - d) / (4 * μ))
      else
        μ * ((2 * μ - d) / (2 * μ + d)) :=
  rfl

/-- Boundary value of `singleGoodOptCRPrice` at `d = 0` for `0 < μ`. -/
lemma singleGoodOptCRPrice_zero {μ : ℝ} (hμ : 0 < μ) :
    singleGoodOptCRPrice μ 0 = μ := by
  rw [singleGoodOptCRPrice_def, ite_eq_left (zero_le_cr_threshold hμ)]
  rw [zero_mul, Real.sqrt_zero, sub_self, zero_div, sub_zero, mul_one]

private lemma two_mul_sqrt_five_sub_four_lt_one : 2 * Real.sqrt 5 - 4 < 1 := by
  have h5 : Real.sqrt 5 < 5 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

private lemma three_mul_sqrt_lt {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d)
    (hcase : d ≤ (2 * Real.sqrt 5 - 4) * μ) :
    3 * Real.sqrt d < Real.sqrt (8 * μ + d) := by
  have hdμ : d < μ :=
    lt_of_le_of_lt hcase ((mul_lt_iff_lt_one_left hμ).mpr two_mul_sqrt_five_sub_four_lt_one)
  rw [show (3 : ℝ) * Real.sqrt d = Real.sqrt (9 * d) by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (mul_nonneg (by norm_num) hd₀) (by linarith)

/-- Strict positivity of `singleGoodOptCRValue μ d` for `0 < μ` and `0 < d < 2 * μ`. -/
theorem singleGoodOptCRValue_pos {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ) :
    0 < singleGoodOptCRValue μ d := by
  rw [singleGoodOptCRValue_def]
  split_ifs with hcase
  · have hsqrt_d : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd₀
    have h3d := three_mul_sqrt_lt hμ hd₀.le hcase
    exact div_pos (sub_pos.mpr h3d) (by linarith)
  · exact sq_pos_of_pos (div_pos (sub_pos.mpr hd) (by positivity))

/-- Strict upper bound `singleGoodOptCRValue μ d < 1` for `0 < μ` and `0 < d < 2 * μ`. -/
theorem singleGoodOptCRValue_lt_one {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ) :
    singleGoodOptCRValue μ d < 1 := by
  rw [singleGoodOptCRValue_def]
  split_ifs with hcase
  · have hsqrt_d : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd₀
    have h3d := three_mul_sqrt_lt hμ hd₀.le hcase
    exact (div_lt_one (by linarith)).mpr (by linarith)
  · have hpos : 0 < (2 * μ - d) / (2 * μ + d) := div_pos (sub_pos.mpr hd) (by positivity)
    have hlt1 : (2 * μ - d) / (2 * μ + d) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith

private lemma singleGoodOptCRPrice_bounds {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ) :
    0 < singleGoodOptCRPrice μ d ∧ singleGoodOptCRPrice μ d < μ - d / 2 := by
  rw [singleGoodOptCRPrice_def]
  split_ifs with hcase
  · have hdμ : d < μ :=
      lt_of_le_of_lt hcase ((mul_lt_iff_lt_one_left hμ).mpr two_mul_sqrt_five_sub_four_lt_one)
    have h1 : 3 * d < Real.sqrt (d * (8 * μ + d)) := by
      calc 3 * d = Real.sqrt ((3 * d) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ < Real.sqrt (d * (8 * μ + d)) := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have h2 : Real.sqrt (d * (8 * μ + d)) < 4 * μ := by
      calc Real.sqrt (d * (8 * μ + d)) < Real.sqrt ((4 * μ) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
        _ = 4 * μ := Real.sqrt_sq (by positivity)
    have heq : μ * (1 - (Real.sqrt (d * (8 * μ + d)) - d) / (4 * μ)) =
        μ - (Real.sqrt (d * (8 * μ + d)) - d) / 4 := by
      field_simp [hμ.ne']
    rw [heq]
    constructor <;> linarith
  · refine ⟨mul_pos hμ (div_pos (sub_pos.mpr hd) (by positivity)), ?_⟩
    have hne : 2 * μ + d ≠ 0 := by positivity
    have hdiff : (μ - d / 2) - μ * ((2 * μ - d) / (2 * μ + d)) =
        d * (2 * μ - d) / (2 * (2 * μ + d)) := by
      field_simp
      ring
    have hdiff_pos : 0 < d * (2 * μ - d) / (2 * (2 * μ + d)) :=
      div_pos (mul_pos hd₀ (sub_pos.mpr hd)) (by positivity)
    linarith

end OptimalCR

/-! ### Inner Worst-Case Competitive Ratio Infimum -/

section InnerCR

private lemma cr_lower_bound_of_lt {μ d p : ℝ} (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ)
    (hp₀ : 0 ≤ p) (hp : p < μ - d / 2) :
    min (1 - d / (2 * (μ - p))) (p * (2 * (μ - p) - d) / (2 * μ * (μ - p) - d * p)) ≤
      ⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d,
        (p * P.1.real (Set.Ici p)) / singleGoodOpt P.1 := by
  have hne : Nonempty (ProbabilityTheory.meanMadAmbiguitySet μ d) :=
    Set.nonempty_coe_sort.mpr
      ((ProbabilityTheory.nonempty_meanMadAmbiguitySet_iff hμ).mpr ⟨hd₀.le, hd⟩)
  set c : ℝ :=
    min (1 - d / (2 * (μ - p))) (p * (2 * (μ - p) - d) / (2 * μ * (μ - p) - d * p))
  have hμp : 0 < μ - p := by linarith
  have h2μpd : 0 < 2 * (μ - p) - d := by linarith
  have hden2 : 0 < 2 * μ * (μ - p) - d * p := by nlinarith
  have hc_nn : 0 ≤ c := le_min
    (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith)))
    (div_nonneg (mul_nonneg hp₀ h2μpd.le) hden2.le)
  refine le_ciInf fun P ↦ ?_
  rcases eq_or_lt_of_le hp₀ with rfl | hp_pos
  · have hc0 : c = 0 := by
      dsimp [c]; rw [zero_mul, zero_div]
      exact min_eq_right (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith)))
    rw [hc0]; simp
  · have hopt_pos : 0 < singleGoodOpt P.1 := singleGoodOpt_pos hμ hd₀.le hd P.2
    rw [le_div_iff₀ hopt_pos]
    rcases eq_or_lt_of_le hc_nn with hc0 | hc_pos
    · rw [← hc0, zero_mul]; exact mul_nonneg hp_pos.le ENNReal.toReal_nonneg
    · have hc_le1 : c ≤ 1 - d / (2 * (μ - p)) := min_le_left _ _
      have hc_le2 : c ≤ p * (2 * (μ - p) - d) / (2 * μ * (μ - p) - d * p) := min_le_right _ _
      set τ₂p : ℝ := μ + d * (μ - p) / (2 * (μ - p) - d)
      have hτ₂p_gt : μ < τ₂p := lt_add_of_pos_right μ (div_pos (mul_pos hd₀ hμp) h2μpd)
      have hτ_eq : τ₂p = (2 * μ * (μ - p) - d * p) / (2 * (μ - p) - d) := by
        dsimp [τ₂p]; rw [eq_div_iff h2μpd.ne', add_mul, div_mul_cancel₀ _ h2μpd.ne']; ring
      have hc_τ₂p : c * τ₂p - p ≤ 0 := by
        rw [hτ_eq, mul_div_assoc', sub_nonpos, div_le_iff₀ h2μpd]
        linarith [(le_div_iff₀ hden2).mp hc_le2]
      have hciSup : singleGoodOpt P.1 ≤ (p / c) * P.1.real (Set.Ici p) := by
        refine ciSup_le fun ⟨t, ht⟩ ↦ ?_
        rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos, mul_comm (t * P.1.real (Set.Ici t)) c,
          ← mul_assoc]
        have hgoal : (c * t) * P.1.real (Set.Ici t) - p * P.1.real (Set.Ici p) ≤ 0 := by
          rcases le_or_gt t p with htp | hpt
          · refine dual_bound_left_kink P.2 htp (by linarith) (mul_nonneg hc_pos.le ht)
              hp_pos.le ?_
            have hct : c * t ≤ c * p := mul_le_mul_of_nonneg_left htp hc_pos.le
            have hcp : c * p ≤ p * (1 - d / (2 * (μ - p))) :=
              mul_comm c p ▸ mul_le_mul_of_nonneg_left hc_le1 hp_pos.le
            linarith
          · rcases le_or_gt t τ₂p with htτ | hτt
            · refine dual_bound_of_le_zero P.2 hpt.le (mul_nonneg hc_pos.le ht) ?_
              have hcp : c * p - p ≤ 0 := by
                nlinarith [hc_le1.trans (sub_le_self 1 (by positivity))]
              have hdiff : τ₂p - p = (μ - p) * (2 * (μ - p)) / (2 * (μ - p) - d) := by
                dsimp [τ₂p]
                rw [eq_div_iff h2μpd.ne', sub_mul, add_mul, div_mul_cancel₀ _ h2μpd.ne']
                ring
              have hτp_pos : 0 < τ₂p - p := by rw [hdiff]; positivity
              have hid : (c * t - p) * (τ₂p - p) =
                  (c * p - p) * (τ₂p - t) + (c * τ₂p - p) * (t - p) := by ring
              have h1 : (c * p - p) * (τ₂p - t) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg hcp (sub_nonneg.mpr htτ)
              have h2 : (c * τ₂p - p) * (t - p) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg hc_τ₂p (sub_nonneg.mpr hpt.le)
              nlinarith
            · refine dual_bound_two_kinks P.2 (by linarith) (hτ₂p_gt.trans hτt)
                (mul_nonneg hc_pos.le ht) hp_pos.le ?_
              have htμ : 0 < t - μ := by linarith
              have ht_ratio : t / (t - μ) ≤ (2 * μ * (μ - p) - d * p) / (d * (μ - p)) := by
                have h1 : t / (t - μ) ≤ τ₂p / (τ₂p - μ) := by
                  rw [div_le_div_iff₀ htμ (sub_pos.mpr hτ₂p_gt)]; nlinarith
                have hden : τ₂p - μ = d * (μ - p) / (2 * (μ - p) - d) := add_sub_cancel_left _ _
                rwa [hden, hτ_eq, div_div_div_cancel_right₀ h2μpd.ne'] at h1
              have h2 : c * (d / 2) * (t / (t - μ)) ≤
                  c * (d / 2) * ((2 * μ * (μ - p) - d * p) / (d * (μ - p))) :=
                mul_le_mul_of_nonneg_left ht_ratio (mul_nonneg hc_pos.le (by positivity))
              have hmid_eq : c * (d / 2) * ((2 * μ * (μ - p) - d * p) / (d * (μ - p))) =
                  c * (2 * μ * (μ - p) - d * p) / (2 * (μ - p)) := by
                field_simp [hd₀.ne', hμp.ne']
              have hleft_eq : (c * t) * d / (2 * (t - μ)) = c * (d / 2) * (t / (t - μ)) := by
                field_simp
              have hright_eq : p * (1 - d / (2 * (μ - p))) =
                  p * (2 * (μ - p) - d) / (2 * (μ - p)) := by
                field_simp [hμp.ne']
              have hnum : c * (2 * μ * (μ - p) - d * p) ≤ p * (2 * (μ - p) - d) :=
                (le_div_iff₀ hden2).mp hc_le2
              have h3 : c * (2 * μ * (μ - p) - d * p) / (2 * (μ - p)) ≤
                  p * (2 * (μ - p) - d) / (2 * (μ - p)) :=
                div_le_div_of_nonneg_right hnum (by positivity)
              linarith
        linarith
      have hmul := mul_le_mul_of_nonneg_left hciSup hc_pos.le
      have hcancel : c * ((p / c) * P.1.real (Set.Ici p)) = p * P.1.real (Set.Ici p) := by
        field_simp
      linarith

private lemma cr_upper_branch1 {u d p δ ε denomMin numBound : ℝ}
    (hu_pos : 0 < u) (hd₀ : 0 < d) (h2ud : d < 2 * u) (hp_pos : 0 < p) (hδ_pos : 0 < δ)
    (hδ_le_p : δ ≤ p / 2) (hnumBound_pos : 0 < numBound)
    (hδ_le_eps : δ ≤ ε * denomMin / numBound) (hdenom1 : denomMin ≤ u ^ 2 * p)
    (hnum1 : 2 * u ^ 2 + d * p + u * p ≤ numBound) (hε : 0 < ε) :
    p * ((2 * (u + δ) - d) / (2 * (u + δ))) ≤ (1 - d / (2 * u) + ε) * (p - δ) := by
  have huδ : 2 * (u + δ) ≠ 0 := by positivity
  have hu2 : 2 * u ≠ 0 := by positivity
  have hdiff : p * ((2 * (u + δ) - d) / (2 * (u + δ))) - (1 - d / (2 * u)) * (p - δ) =
      δ * (2 * u ^ 2 + d * p - d * u + (2 * u - d) * δ) / (2 * u * (u + δ)) := by
    field_simp; ring
  have hdu : 0 ≤ d * u := mul_nonneg hd₀.le hu_pos.le
  have hδ_term : (2 * u - d) * δ ≤ u * p := by
    have h1 : (2 * u - d) * δ ≤ (2 * u - d) * (p / 2) :=
      mul_le_mul_of_nonneg_left hδ_le_p (sub_pos.mpr h2ud).le
    have h2 : 0 ≤ d * p / 2 := by positivity
    linarith
  have hnum_le : δ * (2 * u ^ 2 + d * p - d * u + (2 * u - d) * δ) ≤
      δ * (2 * u ^ 2 + d * p + u * p) := mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
  have hbound1 : p * ((2 * (u + δ) - d) / (2 * (u + δ))) - (1 - d / (2 * u)) * (p - δ) ≤
      δ * (2 * u ^ 2 + d * p + u * p) / (2 * u ^ 2) := by
    rw [hdiff]; exact div_le_div₀ (by positivity) hnum_le (by positivity) (by nlinarith)
  have hbound2 : δ * (2 * u ^ 2 + d * p + u * p) / (2 * u ^ 2) ≤ ε * (p / 2) := by
    have h1 : δ * numBound ≤ ε * denomMin := (le_div_iff₀ hnumBound_pos).mp hδ_le_eps
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hnum1 hδ_pos.le, mul_le_mul_of_nonneg_left hdenom1 hε.le,
      show ε * (u ^ 2 * p) = ε * (p / 2) * (2 * u ^ 2) by ring]
  have hbound3 : ε * (p / 2) ≤ ε * (p - δ) := mul_le_mul_of_nonneg_left (by linarith) hε.le
  linarith

private lemma cr_upper_branch2 {μ u d p δ ε D₂ denomMin numBound : ℝ}
    (hμ : 0 < μ) (hd₀ : 0 < d) (hu_pos : 0 < u) (hp_pos : 0 < p) (hδ_pos : 0 < δ)
    (hD₂_def : D₂ = (2 * μ + d) * u - μ * d) (hD₂_pos : 0 < D₂)
    (hnumBound_pos : 0 < numBound) (hδ_le_eps : δ ≤ ε * denomMin / numBound)
    (hdenom2 : denomMin ≤ D₂ ^ 2) (hnum2 : p * d ^ 2 ≤ numBound) (hε : 0 < ε) :
    p * ((2 * (u + δ) - d) / (2 * (u + δ))) / ((D₂ + (2 * μ + d) * δ) / (2 * (u + δ))) ≤
      p * (2 * u - d) / D₂ + ε := by
  have huδ : 2 * (u + δ) ≠ 0 := by positivity
  have hD₂δ : D₂ + (2 * μ + d) * δ ≠ 0 := by positivity
  have hdiff : p * ((2 * (u + δ) - d) / (2 * (u + δ))) /
      ((D₂ + (2 * μ + d) * δ) / (2 * (u + δ))) - p * (2 * u - d) / D₂ =
      p * d ^ 2 * δ / (D₂ * (D₂ + (2 * μ + d) * δ)) := by
    field_simp; rw [hD₂_def]; ring
  have hden_le : D₂ ^ 2 ≤ D₂ * (D₂ + (2 * μ + d) * δ) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left
      (by linarith [mul_nonneg (by positivity : 0 ≤ 2 * μ + d) hδ_pos.le]) hD₂_pos.le
  have hbound1 : p * d ^ 2 * δ / (D₂ * (D₂ + (2 * μ + d) * δ)) ≤ p * d ^ 2 * δ / D₂ ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
  have hbound2 : p * d ^ 2 * δ / D₂ ^ 2 ≤ ε := by
    have h1 : δ * numBound ≤ ε * denomMin := (le_div_iff₀ hnumBound_pos).mp hδ_le_eps
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hnum2 hδ_pos.le,
      mul_le_mul_of_nonneg_left hdenom2 hε.le, show p * d ^ 2 * δ = δ * (p * d ^ 2) by ring]
  linarith

private lemma cr_upper_bound_of_lt {μ d p : ℝ} (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ)
    (hp₀ : 0 ≤ p) (hp : p < μ - d / 2) :
    (⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d,
      (p * P.1.real (Set.Ici p)) / singleGoodOpt P.1) ≤
      min (1 - d / (2 * (μ - p))) (p * (2 * (μ - p) - d) / (2 * μ * (μ - p) - d * p)) := by
  have hne : Nonempty (ProbabilityTheory.meanMadAmbiguitySet μ d) :=
    Set.nonempty_coe_sort.mpr
      ((ProbabilityTheory.nonempty_meanMadAmbiguitySet_iff hμ).mpr ⟨hd₀.le, hd⟩)
  have hbdd : BddBelow (Set.range fun P : ProbabilityTheory.meanMadAmbiguitySet μ d ↦
      (p * P.1.real (Set.Ici p)) / singleGoodOpt P.1) :=
    ⟨0, Set.forall_mem_range.mpr fun P ↦
      div_nonneg (mul_nonneg hp₀ ENNReal.toReal_nonneg) (singleGoodOpt_pos hμ hd₀.le hd P.2).le⟩
  set u : ℝ := μ - p
  have hu : d / 2 < u := by dsimp [u]; linarith
  have hu_pos : 0 < u := by linarith
  set D₂ : ℝ := (2 * μ + d) * u - μ * d
  have hD₂_pos : 0 < D₂ := by dsimp [D₂, u]; nlinarith
  rcases eq_or_lt_of_le hp₀ with rfl | hp_pos
  · obtain ⟨P₀, hP₀⟩ := (ProbabilityTheory.nonempty_meanMadAmbiguitySet_iff hμ).mpr ⟨hd₀.le, hd⟩
    have hci := ciInf_le hbdd ⟨P₀, hP₀⟩
    simp only [zero_mul, zero_div] at hci ⊢
    exact hci.trans (le_min (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith)))
      (by simp))
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set denomMin : ℝ := min (u ^ 2 * p) (D₂ ^ 2)
    have hdenomMin_pos : 0 < denomMin := lt_min (by positivity) (by positivity)
    set numBound : ℝ := 2 * u ^ 2 + d * p + u * p + p * d ^ 2 + 1
    have hnumBound_pos : 0 < numBound := by positivity
    set δ : ℝ := min (p / 2) (ε * denomMin / numBound)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_le_p : δ ≤ p / 2 := min_le_left _ _
    have hδ_le_eps : δ ≤ ε * denomMin / numBound := min_le_right _ _
    set x : ℝ := p - δ
    have hμx : μ - x = u + δ := by dsimp [x, u]; ring
    set α : ℝ := d / (2 * (u + δ))
    have hα_pos : 0 < α := div_pos hd₀ (by positivity)
    have hα_low : d / (2 * μ) ≤ α :=
      div_le_div_of_nonneg_left hd₀.le (by positivity) (by linarith)
    have hα_high : α < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    set Pδ := ProbabilityTheory.twoPointMeanMadMeasure μ d α
    have hPδ_mem : Pδ ∈ ProbabilityTheory.meanMadAmbiguitySet μ d :=
      ProbabilityTheory.twoPointMeanMadMeasure_mem_meanMadAmbiguitySet hd₀.le hα_low hα_high hμ
    have hopt_pos : 0 < singleGoodOpt Pδ := singleGoodOpt_pos hμ hd₀.le hd hPδ_mem
    have huδ_ne : 2 * (u + δ) ≠ 0 := by positivity
    have h2uδd_ne : 2 * (u + δ) - d ≠ 0 := by linarith
    have hleft_atom : μ - d / (2 * α) = x := by
      have hdiv : d / (2 * α) = u + δ := by dsimp [α]; field_simp
      linarith [hμx]
    have h1α : 1 - α = (2 * (u + δ) - d) / (2 * (u + δ)) := by
      dsimp [α]; rw [one_sub_div huδ_ne]
    have hright_atom : μ + d / (2 * (1 - α)) = (D₂ + (2 * μ + d) * δ) / (2 * (u + δ) - d) := by
      rw [h1α, eq_div_iff h2uδd_ne, add_mul]
      have hterm : d / (2 * ((2 * (u + δ) - d) / (2 * (u + δ)))) * (2 * (u + δ) - d) =
          d * (u + δ) := by field_simp
      rw [hterm]; dsimp [D₂, u]; ring
    have hopt_eq : singleGoodOpt Pδ = max x ((D₂ + (2 * μ + d) * δ) / (2 * (u + δ))) := by
      have hprod : (2 * (u + δ) - d) / (2 * (u + δ)) *
          ((D₂ + (2 * μ + d) * δ) / (2 * (u + δ) - d)) =
          (D₂ + (2 * μ + d) * δ) / (2 * (u + δ)) := by field_simp
      rw [singleGoodOpt_twoPointMeanMadMeasure hμ hd₀.le hα_low hα_high,
        hleft_atom, hright_atom, h1α, hprod]
    have htail : Pδ.real (Set.Ici p) = (2 * (u + δ) - d) / (2 * (u + δ)) := by
      have h1 : μ - d / (2 * α) < p := by rw [hleft_atom]; dsimp [x]; linarith
      have h2 : p ≤ μ + d / (2 * (1 - α)) := by
        linarith [div_nonneg hd₀.le (by positivity : 0 ≤ 2 * (1 - α))]
      rw [ProbabilityTheory.twoPointMeanMadMeasure_real_Ici_of_lt_of_le
        hα_pos.le hα_high.le h1 h2, h1α]
    have hgoal_Pδ : (p * Pδ.real (Set.Ici p)) / singleGoodOpt Pδ ≤
        min (1 - d / (2 * u)) (p * (2 * u - d) / D₂) + ε := by
      rw [div_le_iff₀ hopt_pos]
      rcases le_total (1 - d / (2 * u)) (p * (2 * u - d) / D₂) with hle12 | hle21
      · rw [min_eq_left hle12]
        have hx_le : x ≤ singleGoodOpt Pδ := hopt_eq ▸ le_max_left _ _
        have hnum1 : 2 * u ^ 2 + d * p + u * p ≤ numBound := by
          dsimp [numBound]; linarith [show 0 ≤ p * d ^ 2 by positivity]
        have hstep1 : p * Pδ.real (Set.Ici p) ≤ (1 - d / (2 * u) + ε) * x := by
          rw [htail]
          exact cr_upper_branch1 hu_pos hd₀ (by linarith) hp_pos hδ_pos hδ_le_p
            hnumBound_pos hδ_le_eps (min_le_left _ _) hnum1 hε
        have hpos_coef : 0 ≤ 1 - d / (2 * u) + ε :=
          add_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))) hε.le
        exact hstep1.trans (mul_le_mul_of_nonneg_left hx_le hpos_coef)
      · rw [min_eq_right hle21]
        set Rδ : ℝ := (D₂ + (2 * μ + d) * δ) / (2 * (u + δ))
        have hRδ_pos : 0 < Rδ := div_pos (by positivity) (by positivity)
        have hRδ_le : Rδ ≤ singleGoodOpt Pδ := hopt_eq ▸ le_max_right _ _
        have hnum2 : p * d ^ 2 ≤ numBound := by
          dsimp [numBound]; linarith [show 0 ≤ 2 * u ^ 2 + d * p + u * p by positivity]
        have hdiv_le : p * Pδ.real (Set.Ici p) / Rδ ≤ p * (2 * u - d) / D₂ + ε := by
          rw [htail]
          exact cr_upper_branch2 hμ hd₀ hu_pos hp_pos hδ_pos rfl hD₂_pos
            hnumBound_pos hδ_le_eps (min_le_right _ _) hnum2 hε
        have hstep1 : p * Pδ.real (Set.Ici p) ≤ (p * (2 * u - d) / D₂ + ε) * Rδ :=
          (div_le_iff₀ hRδ_pos).mp hdiv_le
        have hpos_coef : 0 ≤ p * (2 * u - d) / D₂ + ε :=
          add_nonneg (div_nonneg (mul_nonneg hp_pos.le (by linarith)) hD₂_pos.le) hε.le
        exact hstep1.trans (mul_le_mul_of_nonneg_left hRδ_le hpos_coef)
    have hci := ciInf_le hbdd ⟨Pδ, hPδ_mem⟩
    dsimp only at hci
    have hid_c : min (1 - d / (2 * u)) (p * (2 * u - d) / D₂) =
        min (1 - d / (2 * (μ - p))) (p * (2 * (μ - p) - d) / (2 * μ * (μ - p) - d * p)) := by
      dsimp [u, D₂]; congr 1; congr 1; ring
    linarith

/-- Worst-case single-good competitive ratio inner infimum for `0 ≤ p < μ - d / 2` (with `0 < μ`
and `0 < d < 2 * μ`). -/
theorem inf_singleGoodCR_eq_of_lt {μ d p : ℝ} (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ)
    (hp₀ : 0 ≤ p) (hp : p < μ - d / 2) :
    (⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d,
      (p * P.1.real (Set.Ici p)) / singleGoodOpt P.1) =
      min (1 - d / (2 * (μ - p)))
        (p * (2 * (μ - p) - d) / (2 * μ * (μ - p) - d * p)) :=
  le_antisymm (cr_upper_bound_of_lt hμ hd₀ hd hp₀ hp) (cr_lower_bound_of_lt hμ hd₀ hd hp₀ hp)

/-- Worst-case single-good competitive ratio inner infimum vanishes for `μ - d / 2 ≤ p` (with
`0 < μ` and `0 < d < 2 * μ`). -/
theorem inf_singleGoodCR_eq_of_ge {μ d p : ℝ} (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ)
    (hp : μ - d / 2 ≤ p) :
    (⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d,
      (p * P.1.real (Set.Ici p)) / singleGoodOpt P.1) = 0 := by
  have hp_pos : 0 < p := by linarith
  have hne : Nonempty (ProbabilityTheory.meanMadAmbiguitySet μ d) :=
    Set.nonempty_coe_sort.mpr
      ((ProbabilityTheory.nonempty_meanMadAmbiguitySet_iff hμ).mpr ⟨hd₀.le, hd⟩)
  have hbdd : BddBelow (Set.range fun P : ProbabilityTheory.meanMadAmbiguitySet μ d ↦
      (p * P.1.real (Set.Ici p)) / singleGoodOpt P.1) :=
    ⟨0, Set.forall_mem_range.mpr fun P ↦
      div_nonneg (mul_nonneg hp_pos.le ENNReal.toReal_nonneg)
        (singleGoodOpt_pos hμ hd₀.le hd P.2).le⟩
  refine le_antisymm ?_ (le_ciInf fun P ↦
    div_nonneg (mul_nonneg hp_pos.le ENNReal.toReal_nonneg)
      (singleGoodOpt_pos hμ hd₀.le hd P.2).le)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  set s : ℝ := Real.sqrt (d / (2 * μ))
  have hs_lt : s < 1 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by simpa using (div_lt_one (by positivity)).mpr hd)
  set c_opt : ℝ := μ * (1 - s) ^ 2
  have hc_opt_pos : 0 < c_opt := mul_pos hμ (sq_pos_of_pos (sub_pos.mpr hs_lt))
  have hpμd : 0 < p - μ + d := by linarith
  set β : ℝ := min ((1 - d / (2 * μ)) / 2)
    (min (d / (4 * (p - μ + d))) (ε * c_opt / (p + 1)))
  have h1dμ : 0 < 1 - d / (2 * μ) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hd)
  have hβ_pos : 0 < β := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hβ_lt : β < 1 - d / (2 * μ) := lt_of_le_of_lt (min_le_left _ _) (half_lt_self h1dμ)
  have hβ_d : β ≤ d / (4 * (p - μ + d)) := (min_le_right _ _).trans (min_le_left _ _)
  have hβ_eps : β ≤ ε * c_opt / (p + 1) := (min_le_right _ _).trans (min_le_right _ _)
  set α : ℝ := 1 - β
  have h1α : 1 - α = β := by dsimp [α]; ring
  have hα_low : d / (2 * μ) ≤ α := by dsimp [α]; linarith
  have hα_high : α < 1 := by dsimp [α]; linarith
  have hα₀ : 0 ≤ α := (div_nonneg hd₀.le (by positivity)).trans hα_low
  set Pα := ProbabilityTheory.twoPointMeanMadMeasure μ d α
  have hPα_mem : Pα ∈ ProbabilityTheory.meanMadAmbiguitySet μ d :=
    ProbabilityTheory.twoPointMeanMadMeasure_mem_meanMadAmbiguitySet hd₀.le hα_low hα_high hμ
  have hα_pos : 0 < α := lt_of_lt_of_le (div_pos hd₀ (by positivity)) hα_low
  have hleft : μ - d / (2 * α) < p := by
    have hlt : d / 2 < d / (2 * α) := div_lt_div_of_pos_left hd₀ (by positivity) (by linarith)
    linarith
  have hright : p ≤ μ + d / (2 * (1 - α)) := by
    rw [h1α]
    have hle1 : 2 * (p - μ + d) ≤ d / (2 * β) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [(le_div_iff₀ (by positivity)).mp hβ_d]
    linarith
  have htail : Pα.real (Set.Ici p) = β := by
    rw [← h1α]
    exact ProbabilityTheory.twoPointMeanMadMeasure_real_Ici_of_lt_of_le hα₀ hα_high.le hleft hright
  have hopt_ge : c_opt ≤ singleGoodOpt Pα :=
    le_singleGoodOpt_of_mem_meanMad hμ hd₀.le hd hPα_mem
  have hci := ciInf_le hbdd ⟨Pα, hPα_mem⟩
  dsimp only at hci
  rw [htail] at hci
  have h1 : (p * β) / singleGoodOpt Pα ≤ (p * β) / c_opt :=
    div_le_div_of_nonneg_left (mul_nonneg hp_pos.le hβ_pos.le) hc_opt_pos hopt_ge
  have h2 : (p * β) / c_opt ≤ (p * (ε * c_opt / (p + 1))) / c_opt :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hβ_eps hp_pos.le) hc_opt_pos.le
  have h3 : (p * (ε * c_opt / (p + 1))) / c_opt ≤ ε := by
    rw [div_le_iff₀ hc_opt_pos, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Piecewise closed-form formula for the single-good worst-case competitive ratio inner infimum
for `0 < μ`, `0 < d < 2 * μ`, and `0 ≤ p`. -/
theorem inf_singleGoodCR_eq {μ d p : ℝ} (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ)
    (hp₀ : 0 ≤ p) :
    (⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d,
      (p * P.1.real (Set.Ici p)) / singleGoodOpt P.1) =
      if p < μ - d / 2 then
        min (1 - d / (2 * (μ - p)))
          (p * (2 * (μ - p) - d) / (2 * μ * (μ - p) - d * p))
      else 0 := by
  split_ifs with hp
  · exact inf_singleGoodCR_eq_of_lt hμ hd₀ hd hp₀ hp
  · exact inf_singleGoodCR_eq_of_ge hμ hd₀ hd (not_lt.mp hp)

end InnerCR

/-! ### Outer Single-Good Competitive Ratio Optimization -/

section OuterCR

private lemma cr_branch_formula {μ d p : ℝ} (hμ : 0 < μ) (hd₀ : 0 < d) (hp : p < μ - d / 2) :
    let u := μ - p
    1 - d / (2 * u) = (2 * u - d) / (2 * u) ∧
      p * (2 * u - d) / (2 * μ * u - d * p) = 1 - 2 * u ^ 2 / ((2 * μ + d) * u - μ * d) ∧
      ((2 * μ - d) / (2 * μ + d)) ^ 2 - (p * (2 * u - d) / (2 * μ * u - d * p)) =
        2 * ((2 * μ + d) * u - 2 * μ * d) ^ 2 /
          (((2 * μ + d) * u - μ * d) * (2 * μ + d) ^ 2) := by
  intro u
  have hu : d / 2 < u := by dsimp [u]; linarith
  have hu_pos : 0 < u := by linarith
  have hu2 : 2 * u ≠ 0 := by positivity
  have hden1 : 2 * μ * u - d * p ≠ 0 := by dsimp [u]; nlinarith
  have hden2 : (2 * μ + d) * u - μ * d ≠ 0 := by dsimp [u]; nlinarith
  have hden3 : 2 * μ + d ≠ 0 := by positivity
  have hp_eq : p = μ - u := by dsimp [u]; ring
  have hD12 : 2 * μ * u - d * p = (2 * μ + d) * u - μ * d := by rw [hp_eq]; ring
  refine ⟨one_sub_div hu2, ?_, ?_⟩
  · rw [← hD12, one_sub_div hden1, div_eq_div_iff hden1 hden1]; congr 1; rw [hp_eq]; ring
  · rw [div_pow, div_sub_div _ _ (pow_ne_zero 2 hden3) hden1, hD12, hp_eq]; congr 1 <;> ring

private lemma cr_quad_eq {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d) :
    let u := (Real.sqrt (d * (8 * μ + d)) - d) / 4
    2 * u ^ 2 + d * u - μ * d = 0 := by
  intro u
  have hsq : Real.sqrt (d * (8 * μ + d)) ^ 2 = d * (8 * μ + d) := Real.sq_sqrt (by positivity)
  calc
    2 * u ^ 2 + d * u - μ * d = (Real.sqrt (d * (8 * μ + d)) ^ 2 - d * (8 * μ + d)) / 8 := by
      dsimp [u]; ring
    _ = 0 := by rw [hsq]; ring

private lemma cr_sqrt_ratio_eq {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 < d) :
    let u := (Real.sqrt (d * (8 * μ + d)) - d) / 4
    1 - d / (2 * u) = (Real.sqrt (8 * μ + d) - 3 * Real.sqrt d) /
      (Real.sqrt (8 * μ + d) - Real.sqrt d) := by
  intro u
  have hu_pos : 0 < u := by
    have h1 : d < Real.sqrt (d * (8 * μ + d)) := by
      calc d = Real.sqrt (d ^ 2) := (Real.sqrt_sq hd₀.le).symm
        _ < Real.sqrt (d * (8 * μ + d)) := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    dsimp [u]; linarith
  have hu2 : 2 * u ≠ 0 := by positivity
  set s : ℝ := Real.sqrt d
  have hs2 : s ^ 2 = d := Real.sq_sqrt hd₀.le
  have hsqrt_prod : Real.sqrt (d * (8 * μ + d)) = s * Real.sqrt (8 * μ + d) :=
    Real.sqrt_mul hd₀.le (8 * μ + d)
  have hden_cr : Real.sqrt (8 * μ + d) - s ≠ 0 :=
    sub_ne_zero.mpr (Real.sqrt_lt_sqrt hd₀.le (by linarith)).ne'
  rw [one_sub_div hu2, div_eq_div_iff hu2 hden_cr]
  dsimp [u]; rw [hsqrt_prod, ← hs2]; ring

/-- At `p = singleGoodOptCRPrice μ d`, the worst-case single-good competitive ratio inner infimum
equals `singleGoodOptCRValue μ d`. -/
theorem inf_singleGoodCR_at_optPrice {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ) :
    (⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d,
      (singleGoodOptCRPrice μ d * P.1.real (Set.Ici (singleGoodOptCRPrice μ d))) /
        singleGoodOpt P.1) =
      singleGoodOptCRValue μ d := by
  obtain ⟨hp_pos, hp_lt⟩ := singleGoodOptCRPrice_bounds hμ hd₀ hd
  rw [inf_singleGoodCR_eq_of_lt hμ hd₀ hd hp_pos.le hp_lt]
  rw [singleGoodOptCRPrice_def, singleGoodOptCRValue_def]
  split_ifs with hcase
  · have hp_lt' : μ * (1 - (Real.sqrt (d * (8 * μ + d)) - d) / (4 * μ)) < μ - d / 2 := by
      simpa [singleGoodOptCRPrice_def, hcase] using hp_lt
    set u : ℝ := μ - μ * (1 - (Real.sqrt (d * (8 * μ + d)) - d) / (4 * μ))
    have hu_gt : d / 2 < u := by dsimp [u]; linarith
    have hu_eq : u = (Real.sqrt (d * (8 * μ + d)) - d) / 4 := by dsimp [u]; field_simp; ring
    have hu_pos : 0 < u := by linarith
    have hu2 : 2 * u ≠ 0 := by positivity
    have hu_quad : 2 * u ^ 2 + d * u - μ * d = 0 := hu_eq ▸ cr_quad_eq hμ hd₀.le
    have hden_pos : 0 < (2 * μ + d) * u - μ * d := by nlinarith
    have heq_branches : 1 - d / (2 * u) =
        (μ * (1 - (Real.sqrt (d * (8 * μ + d)) - d) / (4 * μ))) * (2 * u - d) /
          (2 * μ * u - d * (μ * (1 - (Real.sqrt (d * (8 * μ + d)) - d) / (4 * μ)))) := by
      have hp_eq : μ * (1 - (Real.sqrt (d * (8 * μ + d)) - d) / (4 * μ)) = μ - u := by
        dsimp [u]; ring
      rw [hp_eq]
      have hden1 : 2 * μ * u - d * (μ - u) = (2 * μ + d) * u - μ * d := by ring
      rw [hden1, one_sub_div hu2, div_eq_div_iff hu2 hden_pos.ne']
      linear_combination (2 * u - d) * hu_quad
    rw [← heq_branches, min_self, hu_eq]
    exact cr_sqrt_ratio_eq hμ hd₀
  · set p : ℝ := μ * ((2 * μ - d) / (2 * μ + d))
    set u : ℝ := μ - p
    have hne2 : 2 * μ + d ≠ 0 := by positivity
    have hu_eq : u = 2 * μ * d / (2 * μ + d) := by dsimp [u, p]; field_simp; ring
    have hquad_pos : 0 < d ^ 2 + 8 * μ * d - 4 * μ ^ 2 := by
      have hsq : (2 * Real.sqrt 5 * μ) ^ 2 < (d + 4 * μ) ^ 2 :=
        sq_lt_sq' (by nlinarith [Real.sqrt_nonneg 5]) (by linarith [not_le.mp hcase])
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hden_eq : 2 * μ * u - d * p = d * μ := by rw [hu_eq]; dsimp [p]; field_simp; ring
    have h1 : p * (2 * u - d) / (2 * μ * u - d * p) = ((2 * μ - d) / (2 * μ + d)) ^ 2 := by
      rw [hden_eq, hu_eq]; dsimp [p]; field_simp; ring
    have h2 : ((2 * μ - d) / (2 * μ + d)) ^ 2 ≤ 1 - d / (2 * u) := by
      rw [hu_eq]
      have hdiff : 1 - d / (2 * (2 * μ * d / (2 * μ + d))) - ((2 * μ - d) / (2 * μ + d)) ^ 2 =
          (2 * μ - d) * (d ^ 2 + 8 * μ * d - 4 * μ ^ 2) / (4 * μ * (2 * μ + d) ^ 2) := by
        field_simp; ring
      have hdiff_nn : 0 ≤ (2 * μ - d) * (d ^ 2 + 8 * μ * d - 4 * μ ^ 2) /
          (4 * μ * (2 * μ + d) ^ 2) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hd.le) hquad_pos.le) (by positivity)
      linarith
    rw [h1, min_eq_right h2]

private lemma cr_lt_of_gt_u_cr {μ d u u_cr : ℝ} (hμ : 0 < μ) (hd₀ : 0 < d)
    (hcase : d ≤ (2 * Real.sqrt 5 - 4) * μ) (hu_cr_pos : 0 < u_cr) (hu_gt : u_cr < u)
    (hu_lt_μ : u < μ) (hu_cr_eq : u_cr = (Real.sqrt (d * (8 * μ + d)) - d) / 4)
    (hden2 : 0 < (2 * μ + d) * u - μ * d) :
    1 - 2 * u ^ 2 / ((2 * μ + d) * u - μ * d) < 1 - d / (2 * u_cr) := by
  have hu_pos : 0 < u := hu_cr_pos.trans hu_gt
  have hucr2 : 2 * u_cr ≠ 0 := by positivity
  have hu_cr_quad : 2 * u_cr ^ 2 + d * u_cr - μ * d = 0 := hu_cr_eq ▸ cr_quad_eq hμ hd₀.le
  have hcr_den : 0 < (2 * μ + d) * u_cr - μ * d := by nlinarith
  have hcr_eq : 1 - d / (2 * u_cr) = 1 - 2 * u_cr ^ 2 / ((2 * μ + d) * u_cr - μ * d) := by
    congr 1
    rw [div_eq_div_iff hucr2 hcr_den.ne']
    linear_combination -(2 * u_cr - d) * hu_cr_quad
  have hquad_le : d ^ 2 + 8 * μ * d - 4 * μ ^ 2 ≤ 0 := by
    have hsq : (d + 4 * μ) ^ 2 ≤ (2 * Real.sqrt 5 * μ) ^ 2 :=
      sq_le_sq' (by nlinarith [Real.sqrt_nonneg 5]) (by linarith)
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hu_cr_ge_star : 2 * μ * d ≤ (2 * μ + d) * u_cr := by
    have hpoly_le : 2 * (2 * μ * d) ^ 2 + d * (2 * μ + d) * (2 * μ * d) -
        μ * d * (2 * μ + d) ^ 2 ≤ 0 := by
      rw [show 2 * (2 * μ * d) ^ 2 + d * (2 * μ + d) * (2 * μ * d) -
          μ * d * (2 * μ + d) ^ 2 = μ * d * (d ^ 2 + 8 * μ * d - 4 * μ ^ 2) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hμ.le hd₀.le) hquad_le
    have hdiff : (2 * u_cr ^ 2 + d * u_cr - μ * d) * (2 * μ + d) ^ 2 -
        (2 * (2 * μ * d) ^ 2 + d * (2 * μ + d) * (2 * μ * d) - μ * d * (2 * μ + d) ^ 2) =
        ((2 * μ + d) * u_cr - 2 * μ * d) *
          (2 * ((2 * μ + d) * u_cr + 2 * μ * d) + d * (2 * μ + d)) := by ring
    have hpos_fac : 0 < 2 * ((2 * μ + d) * u_cr + 2 * μ * d) + d * (2 * μ + d) := by positivity
    nlinarith
  have hgap_pos : 0 < (2 * μ + d) * u_cr * u - μ * d * (u_cr + u) := by
    have hmd_pos : 0 < μ * d := mul_pos hμ hd₀
    nlinarith [mul_le_mul_of_nonneg_right hu_cr_ge_star hu_pos.le]
  rw [hcr_eq]
  have hdiff : (1 - 2 * u_cr ^ 2 / ((2 * μ + d) * u_cr - μ * d)) -
      (1 - 2 * u ^ 2 / ((2 * μ + d) * u - μ * d)) =
      2 * (u - u_cr) * ((2 * μ + d) * u_cr * u - μ * d * (u_cr + u)) /
        (((2 * μ + d) * u_cr - μ * d) * ((2 * μ + d) * u - μ * d)) := by
    rw [sub_sub_sub_cancel_left, div_sub_div _ _ hden2.ne' hcr_den.ne']
    congr 1 <;> ring
  linarith [div_pos (mul_pos (mul_pos two_pos (sub_pos.mpr hu_gt)) hgap_pos)
    (mul_pos hcr_den hden2)]

/-- Strict suboptimality of every nonnegative price `p ≠ singleGoodOptCRPrice μ d` for the
worst-case single-good competitive ratio objective (`0 < μ`, `0 < d < 2 * μ`). -/
theorem inf_singleGoodCR_lt_of_ne {μ d p : ℝ} (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ)
    (hp₀ : 0 ≤ p) (hne : p ≠ singleGoodOptCRPrice μ d) :
    (⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d,
      (p * P.1.real (Set.Ici p)) / singleGoodOpt P.1) <
      singleGoodOptCRValue μ d := by
  have hval_pos : 0 < singleGoodOptCRValue μ d := singleGoodOptCRValue_pos hμ hd₀ hd
  rcases le_or_gt (μ - d / 2) p with hp_ge | hp_lt
  · rw [inf_singleGoodCR_eq_of_ge hμ hd₀ hd hp_ge]
    exact hval_pos
  · rcases eq_or_lt_of_le hp₀ with rfl | hp_pos
    · rw [inf_singleGoodCR_eq_of_lt hμ hd₀ hd le_rfl hp_lt]
      have h0 : min (1 - d / (2 * (μ - 0)))
          (0 * (2 * (μ - 0) - d) / (2 * μ * (μ - 0) - d * 0)) ≤ 0 := by simp
      linarith
    · rw [inf_singleGoodCR_eq_of_lt hμ hd₀ hd hp_pos.le hp_lt]
      set u : ℝ := μ - p
      have hu : d / 2 < u := by dsimp [u]; linarith
      have hu_pos : 0 < u := by linarith
      have hu_lt_μ : u < μ := by dsimp [u]; linarith
      have hden2 : 0 < (2 * μ + d) * u - μ * d := by dsimp [u]; nlinarith
      obtain ⟨_, hbr2, hsq_id⟩ := cr_branch_formula hμ hd₀ hp_lt
      rw [singleGoodOptCRValue_def]
      split_ifs with hcase
      · set p_cr := singleGoodOptCRPrice μ d
        have hp_cr_def : p_cr = μ * (1 - (Real.sqrt (d * (8 * μ + d)) - d) / (4 * μ)) := by
          dsimp [p_cr]; rw [singleGoodOptCRPrice_def, ite_eq_left hcase]
        set u_cr : ℝ := μ - p_cr
        have hu_cr_eq : u_cr = (Real.sqrt (d * (8 * μ + d)) - d) / 4 := by
          dsimp [u_cr]; rw [hp_cr_def]; field_simp; ring
        have hu_cr_pos : 0 < u_cr := by
          obtain ⟨hp_cr_pos, _⟩ := singleGoodOptCRPrice_bounds hμ hd₀ hd
          dsimp [u_cr]; linarith
        have hu_ne : u ≠ u_cr := by
          intro heq; apply hne; dsimp [u, u_cr, p_cr] at heq; linarith
        have hval_eq : (Real.sqrt (8 * μ + d) - 3 * Real.sqrt d) /
            (Real.sqrt (8 * μ + d) - Real.sqrt d) = 1 - d / (2 * u_cr) := by
          rw [hu_cr_eq]; exact (cr_sqrt_ratio_eq hμ hd₀).symm
        rw [hval_eq]
        rcases lt_or_gt_of_ne hu_ne with hu_lt | hu_gt
        · refine lt_of_le_of_lt (min_le_left _ _) ?_
          have hlt : d / (2 * u_cr) < d / (2 * u) :=
            div_lt_div_of_pos_left hd₀ (by positivity) (by linarith)
          linarith
        · refine lt_of_le_of_lt (min_le_right _ _) ?_
          rw [hbr2]
          exact cr_lt_of_gt_u_cr hμ hd₀ hcase hu_cr_pos hu_gt hu_lt_μ hu_cr_eq hden2
      · refine lt_of_le_of_lt (min_le_right _ _) ?_
        have hlin_ne : (2 * μ + d) * u - 2 * μ * d ≠ 0 := by
          intro heq; apply hne
          rw [singleGoodOptCRPrice_def, ite_eq_right hcase]
          dsimp [u] at heq; field_simp; linarith
        have hsq_pos : 0 < 2 * ((2 * μ + d) * u - 2 * μ * d) ^ 2 /
            (((2 * μ + d) * u - μ * d) * (2 * μ + d) ^ 2) :=
          div_pos (mul_pos two_pos (sq_pos_of_ne_zero hlin_ne)) (mul_pos hden2 (by positivity))
        linarith

/-- Optimality upper bound for the single-good competitive ratio: for every `p ≥ 0`,
`⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d, (p * P.1.real (Set.Ici p)) / singleGoodOpt P.1`
is at most `singleGoodOptCRValue μ d`. -/
theorem inf_singleGoodCR_le {μ d p : ℝ} (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ)
    (hp₀ : 0 ≤ p) :
    (⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d,
      (p * P.1.real (Set.Ici p)) / singleGoodOpt P.1) ≤
      singleGoodOptCRValue μ d := by
  rcases eq_or_ne p (singleGoodOptCRPrice μ d) with rfl | hne
  · exact (inf_singleGoodCR_at_optPrice hμ hd₀ hd).le
  · exact (inf_singleGoodCR_lt_of_ne hμ hd₀ hd hp₀ hne).le

/-- Optimal worst-case single-good competitive ratio over nonnegative posted prices for `0 < μ`
and `0 < d < 2 * μ`. -/
theorem sup_inf_singleGoodCR_eq {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ) :
    (⨆ p : {p : ℝ // 0 ≤ p}, ⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d,
      (p.1 * P.1.real (Set.Ici p.1)) / singleGoodOpt P.1) =
      singleGoodOptCRValue μ d := by
  refine le_antisymm (ciSup_le fun ⟨p, hp⟩ ↦ inf_singleGoodCR_le hμ hd₀ hd hp) ?_
  have hbdd : BddAbove (Set.range fun p : {p : ℝ // 0 ≤ p} ↦
      ⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d,
        (p.1 * P.1.real (Set.Ici p.1)) / singleGoodOpt P.1) :=
    ⟨singleGoodOptCRValue μ d, Set.forall_mem_range.mpr fun ⟨p, hp⟩ ↦
      inf_singleGoodCR_le hμ hd₀ hd hp⟩
  obtain ⟨hp_pos, _⟩ := singleGoodOptCRPrice_bounds hμ hd₀ hd
  have hle := le_ciSup hbdd ⟨singleGoodOptCRPrice μ d, hp_pos.le⟩
  dsimp only at hle
  rwa [inf_singleGoodCR_at_optPrice hμ hd₀ hd] at hle

/-- `singleGoodOptCRPrice μ d` is the least (and unique) nonnegative posted price attaining the
optimal worst-case single-good competitive ratio for `0 < μ` and `0 < d < 2 * μ`. -/
theorem singleGoodOptCRPrice_isLeast {μ d : ℝ} (hμ : 0 < μ) (hd₀ : 0 < d) (hd : d < 2 * μ) :
    IsLeast {p : ℝ | 0 ≤ p ∧
      (⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d,
        (p * P.1.real (Set.Ici p)) / singleGoodOpt P.1) =
        ⨆ q : {q : ℝ // 0 ≤ q}, ⨅ P : ProbabilityTheory.meanMadAmbiguitySet μ d,
          (q.1 * P.1.real (Set.Ici q.1)) / singleGoodOpt P.1}
      (singleGoodOptCRPrice μ d) := by
  obtain ⟨hp_pos, _⟩ := singleGoodOptCRPrice_bounds hμ hd₀ hd
  refine ⟨⟨hp_pos.le, ?_⟩, fun p ⟨hp₀, hpeq⟩ ↦ ?_⟩
  · rw [inf_singleGoodCR_at_optPrice hμ hd₀ hd, sup_inf_singleGoodCR_eq hμ hd₀ hd]
  · rw [sup_inf_singleGoodCR_eq hμ hd₀ hd] at hpeq
    by_contra hlt
    have hne : p ≠ singleGoodOptCRPrice μ d := fun heq ↦ hlt heq.ge
    exact (inf_singleGoodCR_lt_of_ne hμ hd₀ hd hp₀ hne).ne hpeq

end OuterCR

end Papers.arxiv_2510_04343
