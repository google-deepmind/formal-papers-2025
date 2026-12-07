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

public import Papers.arxiv_2510_04343.SingleGoodBasic

/-!
# Piecewise-Linear Dual-Envelope Bounds for Single-Good Ambiguity Sets

This module establishes piecewise-linear convex majorant dual bounds for differences of upper-tail
probabilities `ct * P.real (Set.Ici t) - cp * P.real (Set.Ici p)` over
`ProbabilityTheory.meanMadAmbiguitySet` and `ProbabilityTheory.meanMadUpperAmbiguitySet`, used in
the single-good competitive ratio and absolute regret inner problems in Section 7 and
Appendices B–C of van Eck, Kleer, and van Leeuwaarden (`arXiv:2510.04343v2`).

## Main declarations

- `Papers.arxiv_2510_04343.dual_envelope_piecewise_exact`,
  `Papers.arxiv_2510_04343.dual_envelope_piecewise_upper`: general two-piece linear majorant
  inequalities with kink at `μ` over exact and upper-bounded mean–MAD ambiguity sets.
- `Papers.arxiv_2510_04343.dual_bound_of_le_zero`,
  `Papers.arxiv_2510_04343.dual_bound_left_kink`,
  `Papers.arxiv_2510_04343.dual_bound_right_kink`,
  `Papers.arxiv_2510_04343.dual_bound_two_kinks`,
  `Papers.arxiv_2510_04343.dual_bound_flat_right_exact`,
  `Papers.arxiv_2510_04343.dual_bound_mid_exact`,
  `Papers.arxiv_2510_04343.dual_bound_const_of_le_upper`,
  `Papers.arxiv_2510_04343.dual_bound_const_of_ge_upper`,
  `Papers.arxiv_2510_04343.dual_bound_linear_upper`: specialized dual bounds across all
  relative orderings of `p`, `t`, and `μ`.

## Source correspondence

- `Main.tex` (`arXiv:2510.04343v2`):
  - Appendix B.2 (, `\eqref{dualsup2}`) & Appendix C:
    piecewise-linear dual envelope inequalities `F(x) = λ₀ + λ₁ x + λ₂ |x - μ| ≥ G(x)`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2510_04343

private lemma integral_affine_abs {P : Measure ℝ} [IsProbabilityMeasure P]
    (hInt : Integrable id P) {μ : ℝ} (hmean : ∫ x, x ∂P = μ) (a b c : ℝ) :
    ∫ x, (a + b * x + c * |x - μ|) ∂P = a + b * μ + c * ∫ x, |x - μ| ∂P := by
  have hint_ab : Integrable (fun x : ℝ ↦ a + b * x) P :=
    (integrable_const a).add (hInt.const_mul b)
  have hint_abs : Integrable (fun x : ℝ ↦ c * |x - μ|) P :=
    (hInt.sub (integrable_const μ)).abs.const_mul c
  rw [integral_add hint_ab hint_abs,
    integral_add (f := fun _ : ℝ ↦ a) (g := fun x : ℝ ↦ b * x)
      (integrable_const a) (hInt.const_mul b),
    integral_const, probReal_univ, one_smul, integral_const_mul, hmean, integral_const_mul]

private lemma dual_envelope_piecewise_integral {P : Measure ℝ} [IsProbabilityMeasure P]
    (hInt : Integrable id P) (hnn : ∀ᵐ x ∂P, 0 ≤ x) {μ : ℝ} (hmean : ∫ x, x ∂P = μ)
    (t p ct cp vμ βL βR : ℝ)
    (hL : ∀ x : ℝ, 0 ≤ x → x ≤ μ →
      ct * Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x -
        cp * Set.indicator (Set.Ici p) (fun _ ↦ (1 : ℝ)) x ≤ vμ + βL * (x - μ))
    (hR : ∀ x : ℝ, μ ≤ x →
      ct * Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x -
        cp * Set.indicator (Set.Ici p) (fun _ ↦ (1 : ℝ)) x ≤ vμ + βR * (x - μ)) :
    ct * P.real (Set.Ici t) - cp * P.real (Set.Ici p) ≤
      vμ + ((βR - βL) / 2) * ∫ x, |x - μ| ∂P := by
  set a : ℝ := vμ - ((βL + βR) / 2) * μ
  set b : ℝ := (βL + βR) / 2
  set c : ℝ := (βR - βL) / 2
  have hint_lhs : Integrable (fun x : ℝ ↦
      ct * Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x -
        cp * Set.indicator (Set.Ici p) (fun _ ↦ (1 : ℝ)) x) P :=
    ((integrable_const (1 : ℝ)).indicator measurableSet_Ici).const_mul ct |>.sub
      (((integrable_const (1 : ℝ)).indicator measurableSet_Ici).const_mul cp)
  have hint_rhs : Integrable (fun x : ℝ ↦ a + b * x + c * |x - μ|) P :=
    ((integrable_const a).add (hInt.const_mul b)).add
      ((hInt.sub (integrable_const μ)).abs.const_mul c)
  have hmono : ∫ x, (ct * Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x -
      cp * Set.indicator (Set.Ici p) (fun _ ↦ (1 : ℝ)) x) ∂P ≤
      ∫ x, (a + b * x + c * |x - μ|) ∂P := by
    refine integral_mono_ae hint_lhs hint_rhs ?_
    filter_upwards [hnn] with x hx
    rcases le_total x μ with hxμ | hμx
    · have habs : |x - μ| = μ - x := by
        rw [abs_sub_comm]
        exact abs_of_nonneg (sub_nonneg.mpr hxμ)
      have hrhs : a + b * x + c * |x - μ| = vμ + βL * (x - μ) := by
        rw [habs]
        dsimp [a, b, c]
        ring
      rw [hrhs]
      exact hL x hx hxμ
    · have habs : |x - μ| = x - μ := abs_of_nonneg (sub_nonneg.mpr hμx)
      have hrhs : a + b * x + c * |x - μ| = vμ + βR * (x - μ) := by
        rw [habs]
        dsimp [a, b, c]
        ring
      rw [hrhs]
      exact hR x hμx
  have hlhs_eq : ∫ x, (ct * Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x -
      cp * Set.indicator (Set.Ici p) (fun _ ↦ (1 : ℝ)) x) ∂P =
      ct * P.real (Set.Ici t) - cp * P.real (Set.Ici p) := by
    rw [integral_sub
      (((integrable_const (1 : ℝ)).indicator measurableSet_Ici).const_mul ct)
      (((integrable_const (1 : ℝ)).indicator measurableSet_Ici).const_mul cp),
      integral_const_mul, integral_const_mul]
    congr 1
    · rw [← integral_indicator_one measurableSet_Ici]
      rfl
    · rw [← integral_indicator_one measurableSet_Ici]
      rfl
  have hrhs_eq : ∫ x, (a + b * x + c * |x - μ|) ∂P =
      vμ + ((βR - βL) / 2) * ∫ x, |x - μ| ∂P := by
    rw [integral_affine_abs hInt hmean a b c]
    have hab : a + b * μ = vμ := by dsimp [a, b]; ring
    rw [hab]
  rw [hlhs_eq, hrhs_eq] at hmono
  exact hmono

/-- Piecewise-linear dual envelope inequality over `ProbabilityTheory.meanMadAmbiguitySet μ d`. -/
theorem dual_envelope_piecewise_exact {P : Measure ℝ} {μ d t p ct cp vμ βL βR B : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadAmbiguitySet μ d)
    (hL : ∀ x : ℝ, 0 ≤ x → x ≤ μ →
      ct * Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x -
        cp * Set.indicator (Set.Ici p) (fun _ ↦ (1 : ℝ)) x ≤ vμ + βL * (x - μ))
    (hR : ∀ x : ℝ, μ ≤ x →
      ct * Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x -
        cp * Set.indicator (Set.Ici p) (fun _ ↦ (1 : ℝ)) x ≤ vμ + βR * (x - μ))
    (hB : vμ + ((βR - βL) / 2) * d ≤ B) :
    ct * P.real (Set.Ici t) - cp * P.real (Set.Ici p) ≤ B := by
  rcases hP with ⟨_, hInt, hnn, hmean, hmad⟩
  have hint := dual_envelope_piecewise_integral hInt hnn hmean t p ct cp vμ βL βR hL hR
  rw [hmad] at hint
  exact hint.trans hB

/-- Piecewise-linear convex dual envelope inequality over
`ProbabilityTheory.meanMadUpperAmbiguitySet μ d`. -/
theorem dual_envelope_piecewise_upper {P : Measure ℝ} {μ d t p ct cp vμ βL βR B : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadUpperAmbiguitySet μ d) (hconv : βL ≤ βR)
    (hL : ∀ x : ℝ, 0 ≤ x → x ≤ μ →
      ct * Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x -
        cp * Set.indicator (Set.Ici p) (fun _ ↦ (1 : ℝ)) x ≤ vμ + βL * (x - μ))
    (hR : ∀ x : ℝ, μ ≤ x →
      ct * Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x -
        cp * Set.indicator (Set.Ici p) (fun _ ↦ (1 : ℝ)) x ≤ vμ + βR * (x - μ))
    (hB : vμ + ((βR - βL) / 2) * d ≤ B) :
    ct * P.real (Set.Ici t) - cp * P.real (Set.Ici p) ≤ B := by
  rcases hP with ⟨_, hInt, hnn, hmean, hmad⟩
  have hint := dual_envelope_piecewise_integral hInt hnn hmean t p ct cp vμ βL βR hL hR
  have hc_nn : 0 ≤ (βR - βL) / 2 := div_nonneg (sub_nonneg.mpr hconv) two_pos.le
  have hmad_mul : ((βR - βL) / 2) * ∫ x, |x - μ| ∂P ≤ ((βR - βL) / 2) * d :=
    mul_le_mul_of_nonneg_left hmad hc_nn
  linarith

private lemma indicator_Ici_of_le {t x : ℝ} (h : t ≤ x) :
    Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x = 1 :=
  Set.indicator_of_mem h 1

private lemma indicator_Ici_of_not_le {t x : ℝ} (h : ¬ t ≤ x) :
    Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x = 0 :=
  Set.indicator_of_notMem h 1

/-- Nonpositivity dual bound when `p ≤ t` and `0 ≤ ct ≤ cp` over
`ProbabilityTheory.meanMadUpperAmbiguitySet μ d`. -/
theorem dual_bound_of_le_zero_upper {P : Measure ℝ} {μ d t p ct cp : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadUpperAmbiguitySet μ d)
    (hpt : p ≤ t) (hct : 0 ≤ ct) (hctp : ct ≤ cp) :
    ct * P.real (Set.Ici t) - cp * P.real (Set.Ici p) ≤ 0 := by
  have hle0 : ∀ x : ℝ, ct * Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x -
      cp * Set.indicator (Set.Ici p) (fun _ ↦ (1 : ℝ)) x ≤ 0 := by
    intro x
    by_cases htx : t ≤ x
    · have hpx : p ≤ x := hpt.trans htx
      rw [indicator_Ici_of_le htx, indicator_Ici_of_le hpx]
      linarith
    · rw [indicator_Ici_of_not_le htx]
      by_cases hpx : p ≤ x
      · rw [indicator_Ici_of_le hpx]
        linarith
      · rw [indicator_Ici_of_not_le hpx]
        linarith
  exact dual_envelope_piecewise_upper hP le_rfl
    (fun x _ _ ↦ by rw [zero_mul, add_zero]; exact hle0 x)
    (fun x _ ↦ by rw [zero_mul, add_zero]; exact hle0 x)
    (by norm_num)

/-- Nonpositivity dual bound when `p ≤ t` and `0 ≤ ct ≤ cp` over
`ProbabilityTheory.meanMadAmbiguitySet μ d`. -/
theorem dual_bound_of_le_zero {P : Measure ℝ} {μ d t p ct cp : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadAmbiguitySet μ d)
    (hpt : p ≤ t) (hct : 0 ≤ ct) (hctp : ct ≤ cp) :
    ct * P.real (Set.Ici t) - cp * P.real (Set.Ici p) ≤ 0 :=
  dual_bound_of_le_zero_upper
    (ProbabilityTheory.meanMadAmbiguitySet_subset_meanMadUpperAmbiguitySet μ d hP) hpt hct hctp

/-- Left-kink dual bound (`t ≤ p < μ`) over `ProbabilityTheory.meanMadUpperAmbiguitySet μ d`. -/
theorem dual_bound_left_kink_upper {P : Measure ℝ} {μ d t p ct cp B : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadUpperAmbiguitySet μ d)
    (htp : t ≤ p) (hpμ : p < μ) (hct : 0 ≤ ct) (hcp : 0 ≤ cp)
    (hB : ct - cp * (1 - d / (2 * (μ - p))) ≤ B) :
    ct * P.real (Set.Ici t) - cp * P.real (Set.Ici p) ≤ B := by
  have hμp : 0 < μ - p := sub_pos.mpr hpμ
  have hconv : -cp / (μ - p) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcp) hμp.le
  refine dual_envelope_piecewise_upper hP hconv (vμ := ct - cp) (βL := -cp / (μ - p))
    (βR := 0) ?_ ?_ ?_
  · intro x _ hxμ
    have hfrac2 : ct - cp + (-cp / (μ - p)) * (x - μ) = ct + cp * (p - x) / (μ - p) := by
      field_simp [hμp.ne']
      ring
    by_cases hpx : p ≤ x
    · have htx : t ≤ x := htp.trans hpx
      rw [indicator_Ici_of_le htx, indicator_Ici_of_le hpx]
      have hnn : 0 ≤ (-cp / (μ - p)) * (x - μ) :=
        mul_nonneg_of_nonpos_of_nonpos hconv (sub_nonpos.mpr hxμ)
      linarith
    · rw [indicator_Ici_of_not_le hpx, hfrac2]
      have hnn : 0 ≤ cp * (p - x) / (μ - p) :=
        div_nonneg (mul_nonneg hcp (sub_nonneg.mpr (not_le.mp hpx).le)) hμp.le
      by_cases htx : t ≤ x
      · rw [indicator_Ici_of_le htx]
        linarith
      · rw [indicator_Ici_of_not_le htx]
        linarith
  · intro x hμx
    have hpx : p ≤ x := hpμ.le.trans hμx
    have htx : t ≤ x := htp.trans hpx
    rw [indicator_Ici_of_le htx, indicator_Ici_of_le hpx]
    linarith
  · have hid : ct - cp + ((0 - -cp / (μ - p)) / 2) * d = ct - cp * (1 - d / (2 * (μ - p))) := by
      field_simp [hμp.ne']
      ring
    linarith

/-- Left-kink dual bound (`t ≤ p < μ`) over `ProbabilityTheory.meanMadAmbiguitySet μ d`. -/
theorem dual_bound_left_kink {P : Measure ℝ} {μ d t p ct cp B : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadAmbiguitySet μ d)
    (htp : t ≤ p) (hpμ : p < μ) (hct : 0 ≤ ct) (hcp : 0 ≤ cp)
    (hB : ct - cp * (1 - d / (2 * (μ - p))) ≤ B) :
    ct * P.real (Set.Ici t) - cp * P.real (Set.Ici p) ≤ B :=
  dual_bound_left_kink_upper
    (ProbabilityTheory.meanMadAmbiguitySet_subset_meanMadUpperAmbiguitySet μ d hP)
    htp hpμ hct hcp hB

/-- Right-kink dual bound (`p ≤ μ < t` and `0 ≤ cp ≤ ct`) over
`ProbabilityTheory.meanMadUpperAmbiguitySet μ d`. -/
theorem dual_bound_right_kink_upper {P : Measure ℝ} {μ d t p ct cp B : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadUpperAmbiguitySet μ d)
    (hpμ : p ≤ μ) (hμt : μ < t) (hcp0 : 0 ≤ cp) (hcp : cp ≤ ct)
    (hB : d * (ct - cp) / (2 * (t - μ)) ≤ B) :
    ct * P.real (Set.Ici t) - cp * P.real (Set.Ici p) ≤ B := by
  have htμ : 0 < t - μ := sub_pos.mpr hμt
  have hconv : 0 ≤ (ct - cp) / (t - μ) := div_nonneg (sub_nonneg.mpr hcp) htμ.le
  refine dual_envelope_piecewise_upper hP hconv (vμ := 0) (βL := 0)
    (βR := (ct - cp) / (t - μ)) ?_ ?_ ?_
  · intro x _ hxμ
    have htx : ¬ t ≤ x := by linarith
    rw [indicator_Ici_of_not_le htx]
    by_cases hpx : p ≤ x
    · rw [indicator_Ici_of_le hpx]
      linarith
    · rw [indicator_Ici_of_not_le hpx]
      linarith
  · intro x hμx
    have hpx : p ≤ x := hpμ.trans hμx
    rw [indicator_Ici_of_le hpx]
    by_cases htx : t ≤ x
    · rw [indicator_Ici_of_le htx]
      have hle : ct - cp ≤ ((ct - cp) / (t - μ)) * (x - μ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ htμ]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right htx μ) (sub_nonneg.mpr hcp)
      linarith
    · rw [indicator_Ici_of_not_le htx]
      have hnn : 0 ≤ ((ct - cp) / (t - μ)) * (x - μ) :=
        mul_nonneg hconv (sub_nonneg.mpr hμx)
      linarith
  · have hid : 0 + (((ct - cp) / (t - μ) - 0) / 2) * d = d * (ct - cp) / (2 * (t - μ)) := by
      field_simp [htμ.ne']
      ring
    linarith

/-- Right-kink dual bound (`p ≤ μ < t` and `0 ≤ cp ≤ ct`) over
`ProbabilityTheory.meanMadAmbiguitySet μ d`. -/
theorem dual_bound_right_kink {P : Measure ℝ} {μ d t p ct cp B : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadAmbiguitySet μ d)
    (hpμ : p ≤ μ) (hμt : μ < t) (hcp0 : 0 ≤ cp) (hcp : cp ≤ ct)
    (hB : d * (ct - cp) / (2 * (t - μ)) ≤ B) :
    ct * P.real (Set.Ici t) - cp * P.real (Set.Ici p) ≤ B :=
  dual_bound_right_kink_upper
    (ProbabilityTheory.meanMadAmbiguitySet_subset_meanMadUpperAmbiguitySet μ d hP)
    hpμ hμt hcp0 hcp hB

/-- Two-kink dual bound (`p < μ < t`) over `ProbabilityTheory.meanMadUpperAmbiguitySet μ d`. -/
theorem dual_bound_two_kinks_upper {P : Measure ℝ} {μ d t p ct cp B : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadUpperAmbiguitySet μ d)
    (hpμ : p < μ) (hμt : μ < t) (hct : 0 ≤ ct) (hcp : 0 ≤ cp)
    (hB : ct * d / (2 * (t - μ)) - cp * (1 - d / (2 * (μ - p))) ≤ B) :
    ct * P.real (Set.Ici t) - cp * P.real (Set.Ici p) ≤ B := by
  have hμp : 0 < μ - p := sub_pos.mpr hpμ
  have htμ : 0 < t - μ := sub_pos.mpr hμt
  have hconv : -cp / (μ - p) ≤ ct / (t - μ) :=
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcp) hμp.le).trans
      (div_nonneg hct htμ.le)
  refine dual_envelope_piecewise_upper hP hconv (vμ := -cp) (βL := -cp / (μ - p))
    (βR := ct / (t - μ)) ?_ ?_ ?_
  · intro x _ hxμ
    have htx : ¬ t ≤ x := by linarith
    rw [indicator_Ici_of_not_le htx]
    by_cases hpx : p ≤ x
    · rw [indicator_Ici_of_le hpx]
      have hnn : 0 ≤ (-cp / (μ - p)) * (x - μ) :=
        mul_nonneg_of_nonpos_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcp) hμp.le)
          (sub_nonpos.mpr hxμ)
      linarith
    · rw [indicator_Ici_of_not_le hpx]
      have hid : -cp + (-cp / (μ - p)) * (x - μ) = cp * (p - x) / (μ - p) := by
        field_simp [hμp.ne']
        ring
      rw [hid]
      have hnn : 0 ≤ cp * (p - x) / (μ - p) :=
        div_nonneg (mul_nonneg hcp (sub_nonneg.mpr (not_le.mp hpx).le)) hμp.le
      linarith
  · intro x hμx
    have hpx : p ≤ x := hpμ.le.trans hμx
    rw [indicator_Ici_of_le hpx]
    by_cases htx : t ≤ x
    · rw [indicator_Ici_of_le htx]
      have hle : ct ≤ (ct / (t - μ)) * (x - μ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ htμ]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right htx μ) hct
      linarith
    · rw [indicator_Ici_of_not_le htx]
      have hnn : 0 ≤ (ct / (t - μ)) * (x - μ) :=
        mul_nonneg (div_nonneg hct htμ.le) (sub_nonneg.mpr hμx)
      linarith
  · have hid : -cp + ((ct / (t - μ) - -cp / (μ - p)) / 2) * d =
        ct * d / (2 * (t - μ)) - cp * (1 - d / (2 * (μ - p))) := by
      field_simp [hμp.ne', htμ.ne']
      ring
    linarith

/-- Two-kink dual bound (`p < μ < t`) over `ProbabilityTheory.meanMadAmbiguitySet μ d`. -/
theorem dual_bound_two_kinks {P : Measure ℝ} {μ d t p ct cp B : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadAmbiguitySet μ d)
    (hpμ : p < μ) (hμt : μ < t) (hct : 0 ≤ ct) (hcp : 0 ≤ cp)
    (hB : ct * d / (2 * (t - μ)) - cp * (1 - d / (2 * (μ - p))) ≤ B) :
    ct * P.real (Set.Ici t) - cp * P.real (Set.Ici p) ≤ B :=
  dual_bound_two_kinks_upper
    (ProbabilityTheory.meanMadAmbiguitySet_subset_meanMadUpperAmbiguitySet μ d hP)
    hpμ hμt hct hcp hB

/-- Constant dual bound when `0 ≤ ct` and `0 ≤ cp` over
`ProbabilityTheory.meanMadUpperAmbiguitySet μ d`. -/
theorem dual_bound_const_of_le_upper {P : Measure ℝ} {μ d t p ct cp B : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadUpperAmbiguitySet μ d)
    (hct : 0 ≤ ct) (hcp : 0 ≤ cp) (hB : ct ≤ B) :
    ct * P.real (Set.Ici t) - cp * P.real (Set.Ici p) ≤ B := by
  have hle : ∀ x : ℝ, ct * Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x -
      cp * Set.indicator (Set.Ici p) (fun _ ↦ (1 : ℝ)) x ≤ ct := by
    intro x
    by_cases htx : t ≤ x
    · rw [indicator_Ici_of_le htx]
      by_cases hpx : p ≤ x
      · rw [indicator_Ici_of_le hpx]; linarith
      · rw [indicator_Ici_of_not_le hpx]; linarith
    · rw [indicator_Ici_of_not_le htx]
      by_cases hpx : p ≤ x
      · rw [indicator_Ici_of_le hpx]; linarith
      · rw [indicator_Ici_of_not_le hpx]; linarith
  exact dual_envelope_piecewise_upper hP le_rfl
    (fun x _ _ ↦ by rw [zero_mul, add_zero]; exact hle x)
    (fun x _ ↦ by rw [zero_mul, add_zero]; exact hle x)
    (by simpa using hB)

/-- Constant dual bound when `p ≤ t` and `0 ≤ cp ≤ ct` over
`ProbabilityTheory.meanMadUpperAmbiguitySet μ d`. -/
theorem dual_bound_const_of_ge_upper {P : Measure ℝ} {μ d t p ct cp B : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadUpperAmbiguitySet μ d)
    (hpt : p ≤ t) (hcp0 : 0 ≤ cp) (hcp : cp ≤ ct) (hB : ct - cp ≤ B) :
    ct * P.real (Set.Ici t) - cp * P.real (Set.Ici p) ≤ B := by
  have hle : ∀ x : ℝ, ct * Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x -
      cp * Set.indicator (Set.Ici p) (fun _ ↦ (1 : ℝ)) x ≤ ct - cp := by
    intro x
    by_cases htx : t ≤ x
    · have hpx : p ≤ x := hpt.trans htx
      rw [indicator_Ici_of_le htx, indicator_Ici_of_le hpx]
      linarith
    · rw [indicator_Ici_of_not_le htx]
      by_cases hpx : p ≤ x
      · rw [indicator_Ici_of_le hpx]; linarith
      · rw [indicator_Ici_of_not_le hpx]; linarith
  exact dual_envelope_piecewise_upper hP le_rfl
    (fun x _ _ ↦ by rw [zero_mul, add_zero]; exact hle x)
    (fun x _ ↦ by rw [zero_mul, add_zero]; exact hle x)
    (by simpa using hB)

/-- Exact-MAD dual bound for `p ≤ μ ≤ t` and `0 ≤ cp ≤ ct` with flat right slope (`βR = 0`). -/
theorem dual_bound_flat_right_exact {P : Measure ℝ} {μ d t p ct cp B : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadAmbiguitySet μ d)
    (hμ : 0 < μ) (hpμ : p ≤ μ) (hμt : μ ≤ t) (hcp0 : 0 ≤ cp) (hcp : 0 ≤ ct - cp)
    (hB : (ct - cp) * (1 - d / (2 * μ)) ≤ B) :
    ct * P.real (Set.Ici t) - cp * P.real (Set.Ici p) ≤ B := by
  refine dual_envelope_piecewise_exact hP (vμ := ct - cp) (βL := (ct - cp) / μ) (βR := 0) ?_ ?_ ?_
  · intro x hx hxμ
    have hid : ct - cp + ((ct - cp) / μ) * (x - μ) = ((ct - cp) / μ) * x := by
      field_simp [hμ.ne']
      ring
    rw [hid]
    have hnn : 0 ≤ ((ct - cp) / μ) * x := mul_nonneg (div_nonneg hcp hμ.le) hx
    by_cases htx' : t ≤ x
    · have hxμ_eq : x = μ := le_antisymm hxμ (hμt.trans htx')
      have hpx' : p ≤ x := hpμ.trans (hμt.trans htx')
      rw [indicator_Ici_of_le htx', indicator_Ici_of_le hpx', hxμ_eq, div_mul_cancel₀ _ hμ.ne']
      linarith
    · rw [indicator_Ici_of_not_le htx']
      by_cases hpx' : p ≤ x
      · rw [indicator_Ici_of_le hpx']; linarith
      · rw [indicator_Ici_of_not_le hpx']; linarith
  · intro x hμx
    have hpx : p ≤ x := hpμ.trans hμx
    rw [indicator_Ici_of_le hpx]
    by_cases htx' : t ≤ x
    · rw [indicator_Ici_of_le htx']; linarith
    · rw [indicator_Ici_of_not_le htx']; linarith
  · have hid : ct - cp + ((0 - (ct - cp) / μ) / 2) * d = (ct - cp) * (1 - d / (2 * μ)) := by
      field_simp [hμ.ne']
      ring
    linarith

/-- Exact-MAD dual bound for `0 < t ≤ μ` and `p ≤ t ∨ cp = 0` with flat right slope (`βR = 0`). -/
theorem dual_bound_mid_exact {P : Measure ℝ} {μ d t p ct cp B : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadAmbiguitySet μ d)
    (ht : 0 < t) (htμ : t ≤ μ) (hp_case : p ≤ t ∨ cp = 0) (hcp0 : 0 ≤ cp) (hcp : 0 ≤ ct - cp)
    (hB : (ct - cp) * (2 * μ - d) / (2 * t) ≤ B) :
    ct * P.real (Set.Ici t) - cp * P.real (Set.Ici p) ≤ B := by
  refine dual_envelope_piecewise_exact hP (vμ := ((ct - cp) / t) * μ)
    (βL := (ct - cp) / t) (βR := 0) ?_ ?_ ?_
  · intro x hx _
    have hid : ((ct - cp) / t) * μ + ((ct - cp) / t) * (x - μ) = ((ct - cp) / t) * x := by
      ring
    rw [hid]
    have hnn : 0 ≤ ((ct - cp) / t) * x := mul_nonneg (div_nonneg hcp ht.le) hx
    by_cases htx : t ≤ x
    · rw [indicator_Ici_of_le htx]
      have hle : ct - cp ≤ ((ct - cp) / t) * x := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ht]
        exact mul_le_mul_of_nonneg_left htx hcp
      by_cases hpx : p ≤ x
      · rw [indicator_Ici_of_le hpx]; linarith
      · rcases hp_case with hpt | rfl
        · exfalso; exact hpx (hpt.trans htx)
        · rw [indicator_Ici_of_not_le hpx]; linarith
    · rw [indicator_Ici_of_not_le htx]
      by_cases hpx : p ≤ x
      · rw [indicator_Ici_of_le hpx]
        rcases hp_case with _ | rfl <;> linarith
      · rw [indicator_Ici_of_not_le hpx]
        linarith
  · intro x hμx
    have htx : t ≤ x := htμ.trans hμx
    have hle : ct - cp ≤ ((ct - cp) / t) * μ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ht]
      exact mul_le_mul_of_nonneg_left htμ hcp
    rw [indicator_Ici_of_le htx]
    by_cases hpx : p ≤ x
    · rw [indicator_Ici_of_le hpx]; linarith
    · rcases hp_case with hpt | rfl
      · exfalso; exact hpx (hpt.trans htx)
      · rw [indicator_Ici_of_not_le hpx]; linarith
  · have hid : ((ct - cp) / t) * μ + ((0 - (ct - cp) / t) / 2) * d =
        (ct - cp) * (2 * μ - d) / (2 * t) := by
      field_simp [ht.ne']
      ring
    linarith

/-- Linear majorant dual bound (`F(x) = ((ct - cp) / t) * x`, so `λ₂ = 0`) over
`ProbabilityTheory.meanMadUpperAmbiguitySet μ d`. -/
theorem dual_bound_linear_upper {P : Measure ℝ} {μ d t p ct cp B : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadUpperAmbiguitySet μ d)
    (hμ : 0 ≤ μ) (ht : 0 < t) (hpt : p ≤ t) (hcp0 : 0 ≤ cp) (hcp : 0 ≤ ct - cp)
    (hB : (ct - cp) * (μ / t) ≤ B) :
    ct * P.real (Set.Ici t) - cp * P.real (Set.Ici p) ≤ B := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x →
      ct * Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x -
        cp * Set.indicator (Set.Ici p) (fun _ ↦ (1 : ℝ)) x ≤
        (ct - cp) * (μ / t) + ((ct - cp) / t) * (x - μ) := by
    intro x hx
    have hid : (ct - cp) * (μ / t) + ((ct - cp) / t) * (x - μ) = ((ct - cp) / t) * x := by
      field_simp [ht.ne']
      ring
    rw [hid]
    have hnn : 0 ≤ ((ct - cp) / t) * x := mul_nonneg (div_nonneg hcp ht.le) hx
    by_cases htx : t ≤ x
    · have hpx : p ≤ x := hpt.trans htx
      rw [indicator_Ici_of_le htx, indicator_Ici_of_le hpx]
      have hle : ct - cp ≤ ((ct - cp) / t) * x := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ht]
        exact mul_le_mul_of_nonneg_left htx hcp
      linarith
    · rw [indicator_Ici_of_not_le htx]
      by_cases hpx : p ≤ x
      · rw [indicator_Ici_of_le hpx]; linarith
      · rw [indicator_Ici_of_not_le hpx]; linarith
  exact dual_envelope_piecewise_upper hP le_rfl (vμ := (ct - cp) * (μ / t))
    (βL := (ct - cp) / t) (βR := (ct - cp) / t)
    (fun x hx _ ↦ hnonneg x hx) (fun x hμx ↦ hnonneg x (hμ.trans hμx)) (by simpa using hB)

end Papers.arxiv_2510_04343
