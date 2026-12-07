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

public import PaperLib.Probability.Concentration.MeanMadAmbiguity

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FinCases

/-!
# Single-Good Full-Information Benchmark and Extremal Two- and Three-Point Laws

This module formalizes the single-good posted-price full-information optimum `singleGoodOpt`,
uniform upper and positive lower bounds over `ProbabilityTheory.meanMadUpperAmbiguitySet` and
`ProbabilityTheory.meanMadAmbiguitySet`, closed-form evaluation on two-point extremal laws, and
the two-point and three-point primal distribution families
from Section 7 and Appendix B.1 of van Eck, Kleer, and van Leeuwaarden (`arXiv:2510.04343v2`).

## Main declarations

- `Papers.arxiv_2510_04343.singleGoodOpt`,
  `Papers.arxiv_2510_04343.le_singleGoodOpt`,
  `Papers.arxiv_2510_04343.singleGoodOpt_le_mean`,
  `Papers.arxiv_2510_04343.singleGoodOpt_dirac`,
  `Papers.arxiv_2510_04343.one_sub_div_le_measureReal_Ici_of_mem_meanMadUpper`,
  `Papers.arxiv_2510_04343.le_singleGoodOpt_of_mem_meanMadUpper`,
  `Papers.arxiv_2510_04343.le_singleGoodOpt_of_mem_meanMad`,
  `Papers.arxiv_2510_04343.singleGoodOpt_pos`,
  `Papers.arxiv_2510_04343.singleGoodOpt_twoPointMeanMadMeasure`: single-good full-information
  optimal revenue, uniform bounds, and closed-form formula on two-point mean–MAD laws.
- `Papers.arxiv_2510_04343.twoPointLeftMeasure`,
  `Papers.arxiv_2510_04343.twoPointRightMeasure`,
  `Papers.arxiv_2510_04343.twoPointLeftMeasure_mem_meanMadAmbiguitySet`,
  `Papers.arxiv_2510_04343.twoPointRightMeasure_mem_meanMadAmbiguitySet`: two-point primal
  distributions `\mathbb{P}_2^x(x)` and `\mathbb{P}_2^y(y)` parameterized by support atom.
- `Papers.arxiv_2510_04343.threePointWeights`,
  `Papers.arxiv_2510_04343.threePointMeasure`,
  `Papers.arxiv_2510_04343.integrable_threePointMeasure`,
  `Papers.arxiv_2510_04343.integral_threePointMeasure`,
  `Papers.arxiv_2510_04343.threePointMeasure_real_apply`,
  `Papers.arxiv_2510_04343.threePointMeasure_real_Ici`,
  `Papers.arxiv_2510_04343.mem_meanMadAmbiguitySet_of_threePoint`,
  `Papers.arxiv_2510_04343.mem_meanMadUpperAmbiguitySet_of_threePoint`,
  `Papers.arxiv_2510_04343.threePointLeftMeasure`,
  `Papers.arxiv_2510_04343.threePointRightMeasure`,
  `Papers.arxiv_2510_04343.threePointLeftMeasure_mem_meanMadAmbiguitySet`,
  `Papers.arxiv_2510_04343.threePointRightMeasure_mem_meanMadAmbiguitySet`: three-point Borel
  probability measures and the primal families `\mathbb{P}_3^-(x, y, z)` and
  `\mathbb{P}_3^+(x, y, z)`.

## Source correspondence

- `Main.tex` (`arXiv:2510.04343v2`):
  - Section 7: `singleGoodOpt` and uniform full-information bounds.
  - Appendix B.1: `twoPointLeftMeasure`,
    `twoPointRightMeasure`, `threePointMeasure`, `threePointLeftMeasure`,
    `threePointRightMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped BigOperators MeasureTheory ProbabilityTheory ENNReal

namespace Papers.arxiv_2510_04343

/-! ### Single-Good Full-Information Optimal Revenue -/

section SingleGoodOpt

/-- Posted-price full-information optimal revenue `sup_{t ≥ 0} t * P(X ≥ t)` for a measure `P` on
`ℝ`. -/
noncomputable def singleGoodOpt (P : Measure ℝ) : ℝ :=
  ⨆ t : {t : ℝ // 0 ≤ t}, t.1 * P.real (Set.Ici t.1)

/-- Unfolding formula for `Papers.arxiv_2510_04343.singleGoodOpt`. -/
lemma singleGoodOpt_def (P : Measure ℝ) :
    singleGoodOpt P = ⨆ t : {t : ℝ // 0 ≤ t}, t.1 * P.real (Set.Ici t.1) :=
  rfl

private lemma mul_measureReal_Ici_le_setIntegral {P : Measure ℝ} [IsFiniteMeasure P]
    (hInt : Integrable id P) (t : ℝ) :
    t * P.real (Set.Ici t) ≤ ∫ x in Set.Ici t, x ∂P := by
  have hconst : t * P.real (Set.Ici t) = ∫ _ in Set.Ici t, t ∂P := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [hconst]
  refine setIntegral_mono_on (integrableOn_const (measure_lt_top P _).ne) hInt.integrableOn
    measurableSet_Ici fun x hx ↦ hx

private lemma setIntegral_Ici_le_integral_of_nonneg {P : Measure ℝ}
    (hInt : Integrable id P) (hnn : ∀ᵐ x ∂P, 0 ≤ x) (t : ℝ) :
    ∫ x in Set.Ici t, x ∂P ≤ ∫ x, x ∂P := by
  rw [← integral_indicator measurableSet_Ici]
  refine integral_mono_ae (hInt.indicator measurableSet_Ici) hInt ?_
  filter_upwards [hnn] with x hx
  by_cases h : x ∈ Set.Ici t <;> simp [h, hx]

private lemma mul_measureReal_Ici_le_mean {P : Measure ℝ} {μ d t : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadUpperAmbiguitySet μ d) :
    t * P.real (Set.Ici t) ≤ μ := by
  rcases hP with ⟨_, hInt, hnn, hmean, _⟩
  calc
    t * P.real (Set.Ici t) ≤ ∫ x in Set.Ici t, x ∂P :=
      mul_measureReal_Ici_le_setIntegral hInt t
    _ ≤ ∫ x, x ∂P := setIntegral_Ici_le_integral_of_nonneg hInt hnn t
    _ = μ := hmean

private lemma bddAbove_singleGoodOpt_range {P : Measure ℝ} {μ d : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadUpperAmbiguitySet μ d) :
    BddAbove (Set.range fun t : {t : ℝ // 0 ≤ t} ↦ t.1 * P.real (Set.Ici t.1)) :=
  ⟨μ, Set.forall_mem_range.mpr fun _t ↦ mul_measureReal_Ici_le_mean hP⟩

/-- Every posted price `t ≥ 0` yields revenue at most `singleGoodOpt P` for any measure `P` in
`ProbabilityTheory.meanMadUpperAmbiguitySet μ d`. -/
theorem le_singleGoodOpt {P : Measure ℝ} {μ d t : ℝ} (ht : 0 ≤ t)
    (hP : P ∈ ProbabilityTheory.meanMadUpperAmbiguitySet μ d) :
    t * P.real (Set.Ici t) ≤ singleGoodOpt P :=
  le_ciSup (bddAbove_singleGoodOpt_range hP) ⟨t, ht⟩

/-- For every `P ∈ ProbabilityTheory.meanMadUpperAmbiguitySet μ d`, the full-information optimal
revenue `singleGoodOpt P` is at most the mean `μ`. -/
theorem singleGoodOpt_le_mean {P : Measure ℝ} {μ d : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadUpperAmbiguitySet μ d) :
    singleGoodOpt P ≤ μ :=
  ciSup_le fun _t ↦ mul_measureReal_Ici_le_mean hP

/-- For `0 ≤ μ`, the full-information optimal revenue of the Dirac mass `Measure.dirac μ` equals
`μ`. -/
theorem singleGoodOpt_dirac {μ : ℝ} (hμ : 0 ≤ μ) :
    singleGoodOpt (Measure.dirac μ) = μ := by
  refine le_antisymm
    (singleGoodOpt_le_mean (ProbabilityTheory.dirac_mem_meanMadUpperAmbiguitySet hμ le_rfl)) ?_
  calc
    μ = μ * (Measure.dirac μ).real (Set.Ici μ) := by simp
    _ ≤ singleGoodOpt (Measure.dirac μ) :=
      le_singleGoodOpt hμ (ProbabilityTheory.dirac_mem_meanMadUpperAmbiguitySet hμ le_rfl)

private lemma indicator_Iio_le_hinge {μ t : ℝ} (ht : t < μ) (x : ℝ) :
    2 * (μ - t) * Set.indicator (Set.Iio t) (fun _ ↦ (1 : ℝ)) x ≤ (μ - x) + |x - μ| := by
  by_cases hx : x < t
  · have hmem : x ∈ Set.Iio t := hx
    have hxm : x - μ ≤ 0 := sub_nonpos.mpr (hx.trans ht).le
    rw [Set.indicator_of_mem hmem, mul_one, abs_of_nonpos hxm]
    linarith
  · have hnmem : x ∉ Set.Iio t := hx
    rw [Set.indicator_of_notMem hnmem, mul_zero]
    rcases le_total x μ with hxm | hmx
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxm)]
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hmx)]
      linarith

/-- Lower-tail probability bound and complementary upper-tail probability bound for any
`P ∈ ProbabilityTheory.meanMadUpperAmbiguitySet μ d` and threshold `t < μ`:
`1 - d / (2 * (μ - t)) ≤ P.real (Set.Ici t)`. -/
theorem one_sub_div_le_measureReal_Ici_of_mem_meanMadUpper {P : Measure ℝ} {μ d t : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadUpperAmbiguitySet μ d) (ht : t < μ) :
    1 - d / (2 * (μ - t)) ≤ P.real (Set.Ici t) := by
  rcases hP with ⟨_, hInt, _, hmean, hmad⟩
  have hμt : 0 < μ - t := sub_pos.mpr ht
  have hint_ind : Integrable (fun x : ℝ ↦
      2 * (μ - t) * Set.indicator (Set.Iio t) (fun _ ↦ (1 : ℝ)) x) P :=
    ((integrable_const (1 : ℝ)).indicator measurableSet_Iio).const_mul _
  have hint_hinge : Integrable (fun x : ℝ ↦ (μ - x) + |x - μ|) P :=
    ((integrable_const μ).sub hInt).add (hInt.sub (integrable_const μ)).abs
  have hbound : 2 * (μ - t) * P.real (Set.Iio t) ≤ d := by
    calc
      2 * (μ - t) * P.real (Set.Iio t)
          = ∫ x, 2 * (μ - t) * Set.indicator (Set.Iio t) (fun _ ↦ (1 : ℝ)) x ∂P := by
            rw [← integral_indicator_one measurableSet_Iio, ← integral_const_mul]
            rfl
      _ ≤ ∫ x, ((μ - x) + |x - μ|) ∂P :=
            integral_mono hint_ind hint_hinge (indicator_Iio_le_hinge ht)
      _ = ∫ x, (μ - x) ∂P + ∫ x, |x - μ| ∂P :=
            integral_add ((integrable_const μ).sub hInt) (hInt.sub (integrable_const μ)).abs
      _ = 0 + ∫ x, |x - μ| ∂P := by
            rw [integral_sub (f := fun _ : ℝ ↦ μ) (g := fun x : ℝ ↦ x)
              (integrable_const μ) hInt, integral_const, probReal_univ, one_smul, hmean, sub_self]
      _ ≤ d := by linarith
  have hIio : P.real (Set.Iio t) ≤ d / (2 * (μ - t)) :=
    (le_div_iff₀' (by positivity)).mpr hbound
  have hcompl : P.real (Set.Ici t) = 1 - P.real (Set.Iio t) := by
    rw [← Set.compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]
  linarith

/-- Uniform positive lower bound on full-information optimal revenue over
`ProbabilityTheory.meanMadUpperAmbiguitySet μ d`: for `0 < μ`, `0 ≤ d < 2 * μ`, and
`P ∈ meanMadUpperAmbiguitySet μ d`, `μ * (1 - Real.sqrt (d / (2 * μ))) ^ 2 ≤ singleGoodOpt P`. -/
theorem le_singleGoodOpt_of_mem_meanMadUpper {P : Measure ℝ} {μ d : ℝ}
    (hμ : 0 < μ) (hd₀ : 0 ≤ d) (hd : d < 2 * μ)
    (hP : P ∈ ProbabilityTheory.meanMadUpperAmbiguitySet μ d) :
    μ * (1 - Real.sqrt (d / (2 * μ))) ^ 2 ≤ singleGoodOpt P := by
  rcases eq_or_lt_of_le hd₀ with rfl | hd_pos
  · have hdirac : P = Measure.dirac μ := ProbabilityTheory.eq_dirac_of_mem_meanMadUpper_zero hP
    rw [hdirac, singleGoodOpt_dirac hμ.le]
    simp
  · set s : ℝ := Real.sqrt (d / (2 * μ))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hd_pos (by positivity))
    have hs_lt : s < 1 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by simpa using (div_lt_one (by positivity)).mpr hd)
    set t : ℝ := μ * (1 - s)
    have ht_nn : 0 ≤ t := mul_nonneg hμ.le (sub_nonneg.mpr hs_lt.le)
    have ht_lt : t < μ := by nlinarith
    have htail := one_sub_div_le_measureReal_Ici_of_mem_meanMadUpper hP ht_lt
    have hs_sq : s ^ 2 = d / (2 * μ) := Real.sq_sqrt (div_nonneg hd₀ (by positivity))
    have hdiv_eq : d / (2 * (μ - t)) = s := by
      have hμt_eq : μ - t = μ * s := by dsimp [t]; ring
      rw [hμt_eq]
      have hd_eq : d = 2 * μ * s ^ 2 := by
        rw [hs_sq]
        field_simp [hμ.ne']
      rw [hd_eq]
      field_simp [hμ.ne', hs_pos.ne']
    rw [hdiv_eq] at htail
    calc
      μ * (1 - s) ^ 2 = t * (1 - s) := by dsimp [t]; ring
      _ ≤ t * P.real (Set.Ici t) := mul_le_mul_of_nonneg_left htail ht_nn
      _ ≤ singleGoodOpt P := le_singleGoodOpt ht_nn hP

/-- Uniform positive lower bound on full-information optimal revenue over
`ProbabilityTheory.meanMadAmbiguitySet μ d`: for `0 < μ`, `0 ≤ d < 2 * μ`, and
`P ∈ meanMadAmbiguitySet μ d`, `μ * (1 - Real.sqrt (d / (2 * μ))) ^ 2 ≤ singleGoodOpt P`. -/
theorem le_singleGoodOpt_of_mem_meanMad {P : Measure ℝ} {μ d : ℝ}
    (hμ : 0 < μ) (hd₀ : 0 ≤ d) (hd : d < 2 * μ)
    (hP : P ∈ ProbabilityTheory.meanMadAmbiguitySet μ d) :
    μ * (1 - Real.sqrt (d / (2 * μ))) ^ 2 ≤ singleGoodOpt P :=
  le_singleGoodOpt_of_mem_meanMadUpper hμ hd₀ hd
    (ProbabilityTheory.meanMadAmbiguitySet_subset_meanMadUpperAmbiguitySet μ d hP)

/-- Strict positivity of `singleGoodOpt P` for any `P ∈ ProbabilityTheory.meanMadAmbiguitySet μ d`
with `0 < μ` and `0 ≤ d < 2 * μ`. -/
theorem singleGoodOpt_pos {P : Measure ℝ} {μ d : ℝ}
    (hμ : 0 < μ) (hd₀ : 0 ≤ d) (hd : d < 2 * μ)
    (hP : P ∈ ProbabilityTheory.meanMadAmbiguitySet μ d) :
    0 < singleGoodOpt P := by
  have hs_lt : Real.sqrt (d / (2 * μ)) < 1 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by simpa using (div_lt_one (by positivity)).mpr hd)
  have hpos : 0 < μ * (1 - Real.sqrt (d / (2 * μ))) ^ 2 :=
    mul_pos hμ (sq_pos_of_pos (sub_pos.mpr hs_lt))
  exact hpos.trans_le (le_singleGoodOpt_of_mem_meanMad hμ hd₀ hd hP)

/-- Closed-form full-information optimal revenue of `ProbabilityTheory.twoPointMeanMadMeasure`:
for `0 < μ`, `0 ≤ d`, and `d / (2 * μ) ≤ α < 1`,
`singleGoodOpt (twoPointMeanMadMeasure μ d α)` equals
`max (μ - d / (2 * α)) ((1 - α) * (μ + d / (2 * (1 - α))))`. -/
theorem singleGoodOpt_twoPointMeanMadMeasure {μ d α : ℝ}
    (hμ : 0 < μ) (hd₀ : 0 ≤ d)
    (hα_low : d / (2 * μ) ≤ α) (hα_high : α < 1) :
    singleGoodOpt (ProbabilityTheory.twoPointMeanMadMeasure μ d α) =
      max (μ - d / (2 * α)) ((1 - α) * (μ + d / (2 * (1 - α)))) := by
  set P := ProbabilityTheory.twoPointMeanMadMeasure μ d α
  have hP_mem : P ∈ ProbabilityTheory.meanMadAmbiguitySet μ d :=
    ProbabilityTheory.twoPointMeanMadMeasure_mem_meanMadAmbiguitySet hd₀ hα_low hα_high hμ
  have hP_ub : P ∈ ProbabilityTheory.meanMadUpperAmbiguitySet μ d :=
    ProbabilityTheory.meanMadAmbiguitySet_subset_meanMadUpperAmbiguitySet μ d hP_mem
  have hα₀ : 0 ≤ α := (div_nonneg hd₀ (by positivity)).trans hα_low
  have hα₁ : α ≤ 1 := hα_high.le
  have h1α : 0 < 1 - α := sub_pos.mpr hα_high
  set x₀ : ℝ := μ - d / (2 * α)
  set x₁ : ℝ := μ + d / (2 * (1 - α))
  have hx₀_nn : 0 ≤ x₀ := by
    dsimp [x₀]
    rcases eq_or_lt_of_le hα₀ with rfl | hα_pos
    · simpa using hμ.le
    · rw [sub_nonneg, div_le_iff₀ (by positivity)]
      have hd_le : d ≤ α * (2 * μ) := (div_le_iff₀ (by positivity)).mp hα_low
      linarith
  have hx₀₁ : x₀ ≤ x₁ := by
    have h1 : 0 ≤ d / (2 * α) := div_nonneg hd₀ (mul_nonneg two_pos.le hα₀)
    have h2 : 0 ≤ d / (2 * (1 - α)) := div_nonneg hd₀ (mul_nonneg two_pos.le h1α.le)
    dsimp [x₀, x₁]
    linarith
  have hx₁_nn : 0 ≤ x₁ := hx₀_nn.trans hx₀₁
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun ⟨t, _ht⟩ ↦ ?_
    rcases le_or_gt t x₀ with htx₀ | hx₀t
    · rw [ProbabilityTheory.twoPointMeanMadMeasure_real_Ici_of_le hα₀ hα₁ hd₀ htx₀, mul_one]
      exact htx₀.trans (le_max_left _ _)
    · rcases le_or_gt t x₁ with htx₁ | hx₁t
      · rw [ProbabilityTheory.twoPointMeanMadMeasure_real_Ici_of_lt_of_le hα₀ hα₁ hx₀t htx₁]
        calc
          t * (1 - α) ≤ x₁ * (1 - α) := mul_le_mul_of_nonneg_right htx₁ h1α.le
          _ = (1 - α) * x₁ := mul_comm _ _
          _ ≤ max x₀ ((1 - α) * x₁) := le_max_right _ _
      · rw [ProbabilityTheory.twoPointMeanMadMeasure_real_Ici_of_gt hα₀ hα₁ hd₀ hx₁t, mul_zero]
        exact hx₀_nn.trans (le_max_left _ _)
  · refine max_le ?_ ?_
    · calc
        x₀ = x₀ * P.real (Set.Ici x₀) := by
          rw [ProbabilityTheory.twoPointMeanMadMeasure_real_Ici_of_le hα₀ hα₁ hd₀ le_rfl, mul_one]
        _ ≤ singleGoodOpt P := le_singleGoodOpt hx₀_nn hP_ub
    · rcases eq_or_lt_of_le hx₀₁ with heq | hlt
      · calc
          (1 - α) * x₁ = (1 - α) * x₀ := by rw [heq]
          _ ≤ 1 * x₀ := mul_le_mul_of_nonneg_right (by linarith) hx₀_nn
          _ = x₀ * P.real (Set.Ici x₀) := by
            rw [ProbabilityTheory.twoPointMeanMadMeasure_real_Ici_of_le hα₀ hα₁ hd₀ le_rfl]
            ring
          _ ≤ singleGoodOpt P := le_singleGoodOpt hx₀_nn hP_ub
      · calc
          (1 - α) * x₁ = x₁ * P.real (Set.Ici x₁) := by
            rw [ProbabilityTheory.twoPointMeanMadMeasure_real_Ici_of_lt_of_le hα₀ hα₁ hlt le_rfl]
            ring
          _ ≤ singleGoodOpt P := le_singleGoodOpt hx₁_nn hP_ub

end SingleGoodOpt

/-! ### Two-Point and Three-Point Primal Distributions -/

section TwoAndThreePointMeasures

/-- Left-atom-parameterized two-point distribution `\mathbb{P}_2^x(x)` with
left support point `x < μ - d / 2` and probability mass `d / (2 * (μ - x))` at `x`. -/
noncomputable def twoPointLeftMeasure (μ d x : ℝ) : Measure ℝ :=
  ProbabilityTheory.twoPointMeanMadMeasure μ d (d / (2 * (μ - x)))

/-- Unfolding formula for `twoPointLeftMeasure`. -/
lemma twoPointLeftMeasure_def (μ d x : ℝ) :
    twoPointLeftMeasure μ d x =
      ProbabilityTheory.twoPointMeanMadMeasure μ d (d / (2 * (μ - x))) :=
  rfl

/-- Right-atom-parameterized two-point distribution `\mathbb{P}_2^y(y)` with
right support point `y ≥ μ + d * μ / (2 * μ - d)` and probability mass `d / (2 * (y - μ))` at
`y`. -/
noncomputable def twoPointRightMeasure (μ d y : ℝ) : Measure ℝ :=
  ProbabilityTheory.twoPointMeanMadMeasure μ d (1 - d / (2 * (y - μ)))

/-- Unfolding formula for `twoPointRightMeasure`. -/
lemma twoPointRightMeasure_def (μ d y : ℝ) :
    twoPointRightMeasure μ d y =
      ProbabilityTheory.twoPointMeanMadMeasure μ d (1 - d / (2 * (y - μ))) :=
  rfl

/-- For `0 < μ`, `0 ≤ d`, and `0 ≤ x < μ - d / 2`, `twoPointLeftMeasure μ d x` belongs to
`ProbabilityTheory.meanMadAmbiguitySet μ d`. -/
theorem twoPointLeftMeasure_mem_meanMadAmbiguitySet {μ d x : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d)
    (hx₀ : 0 ≤ x) (hx_lt : x < μ - d / 2) :
    twoPointLeftMeasure μ d x ∈ ProbabilityTheory.meanMadAmbiguitySet μ d := by
  have hμx : 0 < μ - x := by linarith
  have hα_low : d / (2 * μ) ≤ d / (2 * (μ - x)) := by
    rcases eq_or_lt_of_le hd₀ with rfl | hd_pos
    · simp
    · exact div_le_div_of_nonneg_left hd₀ (by positivity) (by linarith)
  have hα_high : d / (2 * (μ - x)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  exact ProbabilityTheory.twoPointMeanMadMeasure_mem_meanMadAmbiguitySet hd₀ hα_low hα_high hμ

/-- For `0 < μ`, `0 ≤ d < 2 * μ`, and `μ + d * μ / (2 * μ - d) ≤ y`, `twoPointRightMeasure μ d y`
belongs to `ProbabilityTheory.meanMadAmbiguitySet μ d`. -/
theorem twoPointRightMeasure_mem_meanMadAmbiguitySet {μ d y : ℝ} (hμ : 0 < μ) (hd₀ : 0 ≤ d)
    (hd : d < 2 * μ) (hy : μ + d * μ / (2 * μ - d) ≤ y) :
    twoPointRightMeasure μ d y ∈ ProbabilityTheory.meanMadAmbiguitySet μ d := by
  have h2μd : 0 < 2 * μ - d := sub_pos.mpr hd
  have hyμ : d * μ / (2 * μ - d) ≤ y - μ := by linarith
  rcases eq_or_lt_of_le hd₀ with rfl | hd_pos
  · simp only [twoPointRightMeasure_def, zero_div, sub_zero]
    rw [ProbabilityTheory.twoPointMeanMadMeasure_def]
    simpa using ProbabilityTheory.dirac_mem_meanMadAmbiguitySet hμ.le
  · have hy_gt : μ < y := by
      have hpos : 0 < d * μ / (2 * μ - d) := div_pos (mul_pos hd_pos hμ) h2μd
      linarith
    have hyμ_pos : 0 < y - μ := sub_pos.mpr hy_gt
    have hα_high : 1 - d / (2 * (y - μ)) < 1 :=
      sub_lt_self 1 (div_pos hd_pos (by positivity))
    have hα_low : d / (2 * μ) ≤ 1 - d / (2 * (y - μ)) := by
      have hprod : d * μ ≤ (y - μ) * (2 * μ - d) := (div_le_iff₀ h2μd).mp hyμ
      have hle : d / (2 * (y - μ)) ≤ 1 - d / (2 * μ) := by
        rw [sub_div' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    exact ProbabilityTheory.twoPointMeanMadMeasure_mem_meanMadAmbiguitySet hd₀ hα_low hα_high hμ

private lemma map_top_apply {α β : Type*} [MeasurableSpace β]
    (ν : @Measure α ⊤) (f : α → β) {s : Set β} (hs : MeasurableSet s) :
    @Measure.map α β ⊤ _ f ν s = ν (f ⁻¹' s) :=
  @Measure.map_apply α β ⊤ _ ν f (fun _ _ ↦ trivial) s hs

private lemma integrable_map_top {α β E : Type*} [NormedAddCommGroup E] [MeasurableSpace β]
    (ν : @Measure α ⊤) (φ : α → β) (f : β → E)
    (hfm : AEStronglyMeasurable f (@Measure.map α β ⊤ _ φ ν)) :
    Integrable f (@Measure.map α β ⊤ _ φ ν) ↔ Integrable (f ∘ φ) ν :=
  integrable_map_measure (m := ⊤) hfm (Measurable.aemeasurable (m := ⊤) (fun _ _ ↦ trivial))

private lemma integral_map_top {α β E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace β] (ν : @Measure α ⊤) (φ : α → β) (f : β → E)
    (hfm : AEStronglyMeasurable f (@Measure.map α β ⊤ _ φ ν)) :
    ∫ y, f y ∂(@Measure.map α β ⊤ _ φ ν) = ∫ x, f (φ x) ∂ν :=
  integral_map (m := ⊤) (Measurable.aemeasurable (m := ⊤) (fun _ _ ↦ trivial)) hfm

private lemma ae_map_top_iff {α β : Type*} [MeasurableSpace β]
    (ν : @Measure α ⊤) (φ : α → β) {p : β → Prop} (hp : MeasurableSet {x | p x}) :
    (∀ᵐ y ∂(@Measure.map α β ⊤ _ φ ν), p y) ↔ ∀ᵐ x ∂ν, p (φ x) :=
  ae_map_iff (mα := ⊤) (Measurable.aemeasurable (m := ⊤) (fun _ _ ↦ trivial)) hp

/-- Normalized simplex weight triple `(w₁, w₂, w₃)` clamping negative inputs to zero. -/
noncomputable def threePointWeights (w₁ w₂ w₃ : ℝ) : Fin 3 → ℝ :=
  let u₀ := max 0 w₁
  let u₁ := max 0 w₂
  let u₂ := max 0 w₃
  let s := u₀ + u₁ + u₂
  if s = 0 then ![1, 0, 0] else ![u₀ / s, u₁ / s, u₂ / s]

/-- Nonnegativity of `threePointWeights`. -/
lemma threePointWeights_nonneg (w₁ w₂ w₃ : ℝ) :
    ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ threePointWeights w₁ w₂ w₃ i := by
  intro i _
  dsimp [threePointWeights]
  split_ifs with hs
  · fin_cases i <;> norm_num
  · have hu₀ : 0 ≤ max 0 w₁ := le_max_left 0 w₁
    have hu₁ : 0 ≤ max 0 w₂ := le_max_left 0 w₂
    have hu₂ : 0 ≤ max 0 w₃ := le_max_left 0 w₃
    have hs_pos : 0 < max 0 w₁ + max 0 w₂ + max 0 w₃ :=
      lt_of_le_of_ne (by linarith) (Ne.symm hs)
    fin_cases i <;> exact div_nonneg (by assumption) hs_pos.le

/-- Unit-sum property of `threePointWeights`. -/
lemma threePointWeights_sum (w₁ w₂ w₃ : ℝ) :
    ∑ i ∈ (Finset.univ : Finset (Fin 3)), threePointWeights w₁ w₂ w₃ i = 1 := by
  rw [Fin.sum_univ_three]
  dsimp [threePointWeights]
  split_ifs with hs
  · norm_num
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hs]

private lemma threePointWeights_eq_of_nonneg {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1) :
    threePointWeights w₁ w₂ w₃ = ![w₁, w₂, w₃] := by
  have hu₀ : max 0 w₁ = w₁ := max_eq_right hw₁
  have hu₁ : max 0 w₂ = w₂ := max_eq_right hw₂
  have hu₂ : max 0 w₃ = w₃ := max_eq_right hw₃
  have hs : max 0 w₁ + max 0 w₂ + max 0 w₃ = 1 := by linarith
  dsimp [threePointWeights]
  rw [hu₀, hu₁, hu₂, ite_eq_right (by linarith)]
  ext i
  fin_cases i <;> simp [hsum]

/-- General three-point Borel probability measure on `ℝ` placing weights `(w₁, w₂, w₃)` at
`(x, y, z)` (clamping and normalizing weights outside the probability simplex). -/
noncomputable def threePointMeasure (x y z w₁ w₂ w₃ : ℝ) : Measure ℝ :=
  let p := threePointWeights w₁ w₂ w₃
  let pts : Fin 3 → ℝ := ![x, y, z]
  @Measure.map (Finset.univ : Finset (Fin 3)) ℝ ⊤ Real.measurableSpace
    (fun i ↦ pts i.1)
    (ProbabilityTheory.finsetWeightMeasure Finset.univ p
      (threePointWeights_nonneg w₁ w₂ w₃) (threePointWeights_sum w₁ w₂ w₃))

/-- Unfolding formula for `Papers.arxiv_2510_04343.threePointMeasure`. -/
lemma threePointMeasure_def (x y z w₁ w₂ w₃ : ℝ) :
    threePointMeasure x y z w₁ w₂ w₃ =
      let p := threePointWeights w₁ w₂ w₃
      let pts : Fin 3 → ℝ := ![x, y, z]
      @Measure.map (Finset.univ : Finset (Fin 3)) ℝ ⊤ Real.measurableSpace
        (fun i ↦ pts i.1)
        (ProbabilityTheory.finsetWeightMeasure Finset.univ p
          (threePointWeights_nonneg w₁ w₂ w₃) (threePointWeights_sum w₁ w₂ w₃)) :=
  rfl

/-- `Papers.arxiv_2510_04343.threePointMeasure x y z w₁ w₂ w₃` is a Borel probability measure on
`ℝ`. -/
theorem isProbabilityMeasure_threePointMeasure (x y z w₁ w₂ w₃ : ℝ) :
    IsProbabilityMeasure (threePointMeasure x y z w₁ w₂ w₃) := by
  refine ⟨?_⟩
  rw [threePointMeasure_def]
  dsimp only
  rw [map_top_apply _ _ MeasurableSet.univ, Set.preimage_univ]
  exact measure_univ (m0 := ⊤)

/-- Typeclass instance registering `threePointMeasure x y z w₁ w₂ w₃` as a probability measure. -/
instance instIsProbabilityMeasureThreePointMeasure (x y z w₁ w₂ w₃ : ℝ) :
    IsProbabilityMeasure (threePointMeasure x y z w₁ w₂ w₃) :=
  isProbabilityMeasure_threePointMeasure x y z w₁ w₂ w₃

private lemma aestronglyMeasurable_threePointMeasure {E : Type*} [NormedAddCommGroup E]
    (x y z w₁ w₂ w₃ : ℝ) (f : ℝ → E) :
    AEStronglyMeasurable f (threePointMeasure x y z w₁ w₂ w₃) := by
  let g : ℝ → E := fun t ↦ if t = x then f x else if t = y then f y else if t = z then f z else 0
  have hg : StronglyMeasurable g :=
    StronglyMeasurable.ite (measurableSet_singleton x) stronglyMeasurable_const
      (StronglyMeasurable.ite (measurableSet_singleton y) stronglyMeasurable_const
        (StronglyMeasurable.ite (measurableSet_singleton z) stronglyMeasurable_const
          stronglyMeasurable_const))
  have hS : MeasurableSet ({x, y, z} : Set ℝ) :=
    ((measurableSet_singleton z).insert y).insert x
  have hnull : threePointMeasure x y z w₁ w₂ w₃ ({x, y, z} : Set ℝ)ᶜ = 0 := by
    rw [threePointMeasure_def]
    dsimp only
    rw [map_top_apply _ _ hS.compl]
    have hempty :
        ((fun i : (Finset.univ : Finset (Fin 3)) ↦ (![x, y, z] : Fin 3 → ℝ) i.1) ⁻¹'
          ({x, y, z} : Set ℝ)ᶜ) = ∅ := by
      ext i
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_not]
      rcases i with ⟨i, _⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rw [hempty, measure_empty]
  have hae : f =ᵐ[threePointMeasure x y z w₁ w₂ w₃] g := by
    rw [eventuallyEq_iff_exists_mem]
    refine ⟨{x, y, z}, mem_ae_iff.mpr hnull, fun t ht ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    dsimp [g]
    split_ifs <;> simp_all
  exact hg.aestronglyMeasurable.congr hae.symm

/-- Every function `f : ℝ → E` into a normed group is integrable with respect to
`Papers.arxiv_2510_04343.threePointMeasure x y z w₁ w₂ w₃`. -/
theorem integrable_threePointMeasure {E : Type*} [NormedAddCommGroup E]
    (x y z w₁ w₂ w₃ : ℝ) (f : ℝ → E) :
    Integrable f (threePointMeasure x y z w₁ w₂ w₃) := by
  have hfm := aestronglyMeasurable_threePointMeasure x y z w₁ w₂ w₃ f
  rw [threePointMeasure_def] at hfm ⊢
  dsimp only at hfm ⊢
  rw [integrable_map_top _ _ f hfm]
  exact Integrable.of_finite (m := ⊤)

/-- Explicit three-point expectation formula under `Papers.arxiv_2510_04343.threePointMeasure`
for probability weights `0 ≤ w₁, w₂, w₃` with `w₁ + w₂ + w₃ = 1`. -/
theorem integral_threePointMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {x y z w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1) (f : ℝ → E) :
    ∫ t, f t ∂threePointMeasure x y z w₁ w₂ w₃ = w₁ • f x + w₂ • f y + w₃ • f z := by
  rw [threePointMeasure_def]
  dsimp only
  rw [integral_map_top _ _ f (aestronglyMeasurable_threePointMeasure x y z w₁ w₂ w₃ f),
    ProbabilityTheory.finsetWeightMeasure_def,
    @PMF.integral_eq_sum (Finset.univ : Finset (Fin 3))
      (⊤ : MeasurableSpace (Finset.univ : Finset (Fin 3))) _ E _ _ _ _
      (ProbabilityTheory.finsetWeightPMF Finset.univ _ _ _) _]
  simp_rw [ProbabilityTheory.finsetWeightPMF_apply]
  have hp_eq := threePointWeights_eq_of_nonneg hw₁ hw₂ hw₃ hsum
  let g : Fin 3 → E := fun i ↦
    (ENNReal.ofReal (threePointWeights w₁ w₂ w₃ i)).toReal • f ((![x, y, z] : Fin 3 → ℝ) i)
  have hsum_fin : (∑ a : (Finset.univ : Finset (Fin 3)), g a.1) = ∑ i : Fin 3, g i :=
    Fintype.sum_bijective Subtype.val
      ⟨Subtype.val_injective, fun i ↦ ⟨⟨i, Finset.mem_univ i⟩, rfl⟩⟩
      (fun a ↦ g a.1) g (fun _ ↦ rfl)
  refine hsum_fin.trans ?_
  rw [Fin.sum_univ_three]
  simp only [g, hp_eq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ENNReal.toReal_ofReal hw₁, ENNReal.toReal_ofReal hw₂, ENNReal.toReal_ofReal hw₃]

/-- Real-valued measure of a measurable set `s : Set ℝ` under
`Papers.arxiv_2510_04343.threePointMeasure` for probability weights `0 ≤ w₁, w₂, w₃` summing
to `1`. -/
theorem threePointMeasure_real_apply {x y z w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (threePointMeasure x y z w₁ w₂ w₃).real s =
      s.indicator (fun _ ↦ w₁) x + s.indicator (fun _ ↦ w₂) y + s.indicator (fun _ ↦ w₃) z := by
  classical
  rw [← integral_indicator_one hs,
    integral_threePointMeasure hw₁ hw₂ hw₃ hsum (s.indicator 1)]
  simp only [smul_eq_mul, Set.indicator, Pi.one_apply]
  split_ifs <;> ring

/-- Real-valued upper-tail probability `(threePointMeasure x y z w₁ w₂ w₃).real (Set.Ici t)` for
probability weights `0 ≤ w₁, w₂, w₃` summing to `1`. -/
theorem threePointMeasure_real_Ici {x y z w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1) (t : ℝ) :
    (threePointMeasure x y z w₁ w₂ w₃).real (Set.Ici t) =
      (if t ≤ x then w₁ else 0) + (if t ≤ y then w₂ else 0) + (if t ≤ z then w₃ else 0) := by
  rw [threePointMeasure_real_apply hw₁ hw₂ hw₃ hsum measurableSet_Ici]
  simp [Set.indicator_apply]

/-- Sufficient condition for `Papers.arxiv_2510_04343.threePointMeasure x y z w₁ w₂ w₃` to belong
to `ProbabilityTheory.meanMadAmbiguitySet μ d`. -/
theorem mem_meanMadAmbiguitySet_of_threePoint {μ d x y z w₁ w₂ w₃ : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1)
    (hmean : w₁ * x + w₂ * y + w₃ * z = μ)
    (hmad : w₁ * |x - μ| + w₂ * |y - μ| + w₃ * |z - μ| = d) :
    threePointMeasure x y z w₁ w₂ w₃ ∈ ProbabilityTheory.meanMadAmbiguitySet μ d := by
  refine ⟨isProbabilityMeasure_threePointMeasure x y z w₁ w₂ w₃,
    integrable_threePointMeasure x y z w₁ w₂ w₃ id, ?_, ?_, ?_⟩
  · rw [threePointMeasure_def]
    dsimp only
    rw [ae_map_top_iff _ _ measurableSet_Ici]
    refine ae_of_all _ fun i ↦ ?_
    rcases i with ⟨i, _⟩
    fin_cases i <;> simp [hx, hy, hz]
  · rw [integral_threePointMeasure hw₁ hw₂ hw₃ hsum (fun t : ℝ ↦ t)]
    simpa [smul_eq_mul] using hmean
  · rw [integral_threePointMeasure hw₁ hw₂ hw₃ hsum (fun t ↦ |t - μ|)]
    simpa [smul_eq_mul] using hmad

/-- Sufficient condition for `Papers.arxiv_2510_04343.threePointMeasure x y z w₁ w₂ w₃` to belong
to `ProbabilityTheory.meanMadUpperAmbiguitySet μ d`. -/
theorem mem_meanMadUpperAmbiguitySet_of_threePoint {μ d x y z w₁ w₂ w₃ : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1)
    (hmean : w₁ * x + w₂ * y + w₃ * z = μ)
    (hmad : w₁ * |x - μ| + w₂ * |y - μ| + w₃ * |z - μ| ≤ d) :
    threePointMeasure x y z w₁ w₂ w₃ ∈ ProbabilityTheory.meanMadUpperAmbiguitySet μ d := by
  refine ⟨isProbabilityMeasure_threePointMeasure x y z w₁ w₂ w₃,
    integrable_threePointMeasure x y z w₁ w₂ w₃ id, ?_, ?_, ?_⟩
  · rw [threePointMeasure_def]
    dsimp only
    rw [ae_map_top_iff _ _ measurableSet_Ici]
    refine ae_of_all _ fun i ↦ ?_
    rcases i with ⟨i, _⟩
    fin_cases i <;> simp [hx, hy, hz]
  · rw [integral_threePointMeasure hw₁ hw₂ hw₃ hsum (fun t : ℝ ↦ t)]
    simpa [smul_eq_mul] using hmean
  · rw [integral_threePointMeasure hw₁ hw₂ hw₃ hsum (fun t ↦ |t - μ|)]
    simpa [smul_eq_mul] using hmad

/-- Three-point distribution `\mathbb{P}_3^-(x, y, z)` supported on `{x, y, z}`
with `x ≤ y ≤ μ ≤ z`. -/
noncomputable def threePointLeftMeasure (μ d x y z : ℝ) : Measure ℝ :=
  let den := 2 * (z - μ) * (y - x)
  threePointMeasure x y z
    ((d * (z - y) - 2 * (μ - y) * (z - μ)) / den)
    ((2 * (μ - x) * (z - μ) - d * (z - x)) / den)
    (d / (2 * (z - μ)))

/-- Three-point distribution `\mathbb{P}_3^+(x, y, z)` supported on `{x, y, z}`
with `x ≤ μ ≤ y ≤ z`. -/
noncomputable def threePointRightMeasure (μ d x y z : ℝ) : Measure ℝ :=
  let den := 2 * (μ - x) * (z - y)
  threePointMeasure x y z
    (d / (2 * (μ - x)))
    ((2 * (z - μ) * (μ - x) - d * (z - x)) / den)
    ((d * (y - x) - 2 * (y - μ) * (μ - x)) / den)

/-- Membership of `threePointLeftMeasure μ d x y z` in `ProbabilityTheory.meanMadAmbiguitySet μ d`
for `0 ≤ x < y ≤ μ < z` with `x ≤ \bar{\tau}_1(z) ≤ y`. -/
theorem threePointLeftMeasure_mem_meanMadAmbiguitySet {μ d x y z : ℝ}
    (hx₀ : 0 ≤ x) (hxy : x < y) (hyμ : y ≤ μ) (hμz : μ < z)
    (hlow : 0 ≤ d * (z - y) - 2 * (μ - y) * (z - μ))
    (hmid : 0 ≤ 2 * (μ - x) * (z - μ) - d * (z - x)) (hd₀ : 0 ≤ d) :
    threePointLeftMeasure μ d x y z ∈ ProbabilityTheory.meanMadAmbiguitySet μ d := by
  have hyx : 0 < y - x := sub_pos.mpr hxy
  have hzμ : 0 < z - μ := sub_pos.mpr hμz
  have hden : 0 < 2 * (z - μ) * (y - x) := by positivity
  have hy₀ : 0 ≤ y := hx₀.trans hxy.le
  have hz₀ : 0 ≤ z := hy₀.trans (hyμ.trans hμz.le)
  have hw₁ : 0 ≤ (d * (z - y) - 2 * (μ - y) * (z - μ)) / (2 * (z - μ) * (y - x)) :=
    div_nonneg hlow hden.le
  have hw₂ : 0 ≤ (2 * (μ - x) * (z - μ) - d * (z - x)) / (2 * (z - μ) * (y - x)) :=
    div_nonneg hmid hden.le
  have hw₃ : 0 ≤ d / (2 * (z - μ)) := div_nonneg hd₀ (by positivity)
  have hsum :
      (d * (z - y) - 2 * (μ - y) * (z - μ)) / (2 * (z - μ) * (y - x)) +
        (2 * (μ - x) * (z - μ) - d * (z - x)) / (2 * (z - μ) * (y - x)) +
        d / (2 * (z - μ)) = 1 := by
    field_simp [hyx.ne', hzμ.ne']
    ring
  have hmean :
      ((d * (z - y) - 2 * (μ - y) * (z - μ)) / (2 * (z - μ) * (y - x))) * x +
        ((2 * (μ - x) * (z - μ) - d * (z - x)) / (2 * (z - μ) * (y - x))) * y +
        (d / (2 * (z - μ))) * z = μ := by
    field_simp [hyx.ne', hzμ.ne']
    ring
  have hmad :
      ((d * (z - y) - 2 * (μ - y) * (z - μ)) / (2 * (z - μ) * (y - x))) * |x - μ| +
        ((2 * (μ - x) * (z - μ) - d * (z - x)) / (2 * (z - μ) * (y - x))) * |y - μ| +
        (d / (2 * (z - μ))) * |z - μ| = d := by
    rw [abs_of_nonpos (sub_nonpos.mpr (hxy.le.trans hyμ)),
      abs_of_nonpos (sub_nonpos.mpr hyμ),
      abs_of_nonneg (sub_nonneg.mpr hμz.le)]
    field_simp [hyx.ne', hzμ.ne']
    ring
  exact mem_meanMadAmbiguitySet_of_threePoint hx₀ hy₀ hz₀ hw₁ hw₂ hw₃ hsum hmean hmad

/-- Membership of `threePointRightMeasure μ d x y z` in `ProbabilityTheory.meanMadAmbiguitySet μ d`
for `0 ≤ x < μ ≤ y < z` with `y ≤ \bar{\tau}_2(x) ≤ z`. -/
theorem threePointRightMeasure_mem_meanMadAmbiguitySet {μ d x y z : ℝ}
    (hx₀ : 0 ≤ x) (hxμ : x < μ) (hμy : μ ≤ y) (hyz : y < z)
    (hmid : 0 ≤ 2 * (z - μ) * (μ - x) - d * (z - x))
    (hhigh : 0 ≤ d * (y - x) - 2 * (y - μ) * (μ - x)) (hd₀ : 0 ≤ d) :
    threePointRightMeasure μ d x y z ∈ ProbabilityTheory.meanMadAmbiguitySet μ d := by
  have hμx : 0 < μ - x := sub_pos.mpr hxμ
  have hzy : 0 < z - y := sub_pos.mpr hyz
  have hden : 0 < 2 * (μ - x) * (z - y) := by positivity
  have hy₀ : 0 ≤ y := hx₀.trans (hxμ.le.trans hμy)
  have hz₀ : 0 ≤ z := hy₀.trans hyz.le
  have hw₁ : 0 ≤ d / (2 * (μ - x)) := div_nonneg hd₀ (by positivity)
  have hw₂ : 0 ≤ (2 * (z - μ) * (μ - x) - d * (z - x)) / (2 * (μ - x) * (z - y)) :=
    div_nonneg hmid hden.le
  have hw₃ : 0 ≤ (d * (y - x) - 2 * (y - μ) * (μ - x)) / (2 * (μ - x) * (z - y)) :=
    div_nonneg hhigh hden.le
  have hsum :
      d / (2 * (μ - x)) +
        (2 * (z - μ) * (μ - x) - d * (z - x)) / (2 * (μ - x) * (z - y)) +
        (d * (y - x) - 2 * (y - μ) * (μ - x)) / (2 * (μ - x) * (z - y)) = 1 := by
    field_simp [hμx.ne', hzy.ne']
    ring
  have hmean :
      (d / (2 * (μ - x))) * x +
        ((2 * (z - μ) * (μ - x) - d * (z - x)) / (2 * (μ - x) * (z - y))) * y +
        ((d * (y - x) - 2 * (y - μ) * (μ - x)) / (2 * (μ - x) * (z - y))) * z = μ := by
    field_simp [hμx.ne', hzy.ne']
    ring
  have hmad :
      (d / (2 * (μ - x))) * |x - μ| +
        ((2 * (z - μ) * (μ - x) - d * (z - x)) / (2 * (μ - x) * (z - y))) * |y - μ| +
        ((d * (y - x) - 2 * (y - μ) * (μ - x)) / (2 * (μ - x) * (z - y))) * |z - μ| = d := by
    rw [abs_of_nonpos (sub_nonpos.mpr hxμ.le),
      abs_of_nonneg (sub_nonneg.mpr hμy),
      abs_of_nonneg (sub_nonneg.mpr (hμy.trans hyz.le))]
    field_simp [hμx.ne', hzy.ne']
    ring
  exact mem_meanMadAmbiguitySet_of_threePoint hx₀ hy₀ hz₀ hw₁ hw₂ hw₃ hsum hmean hmad

end TwoAndThreePointMeasures

end Papers.arxiv_2510_04343
