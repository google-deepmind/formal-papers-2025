module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hien Duy Nguyen, Mayetri Gupta, Jacob
   Westerhout, TrungTin Nguyen, "On the large-sample limits of some Bayesian model evaluation
   statistics", arXiv:2502.03846, https://arxiv.org/abs/2502.03846. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF

import TauCeti.Probability.Cdf

/-!
# Unique Statistical Medians and `L¹` Location Minimization (`arXiv:2502.03846`)

Formalizes the sharp unique-median characterization used for the Laplace location-scale model in
Section 3.3 and Appendix B.3 of `arXiv:2502.03846` (*On the large-sample limits of some Bayesian
model evaluation statistics*) under standard Lean axioms:

- `IsUniqueMedian ν μ₀`: `1 / 2 ≤ ν.real (Iic μ₀) ∧ 1 / 2 ≤ ν.real (Ici μ₀)` and uniqueness,
  capturing `μ₀ = Med(X)` without requiring continuity of the cumulative distribution function.
- `IsStrictMedian ν μ₀`: the stronger continuous-CDF condition `cdf ν μ₀ = 1 / 2` with strict
  inequalities away from `μ₀`, proved equivalent to `IsUniqueMedian ν μ₀` whenever `cdf ν` is
  continuous (`isStrictMedian_iff_isUniqueMedian_of_continuous_cdf`).
- `isUniqueMedian_iff_forall_lt_integral_abs_sub_measure`: proves that `IsUniqueMedian ν μ₀` is
  both **necessary and sufficient** for `μ ↦ ∫ x, |x - μ| ∂ν` to be strictly minimized at `μ₀`.

## Main declarations

- `Papers.arxiv_2502_03846.IsUniqueMedian`, `Papers.arxiv_2502_03846.IsStrictMedian`
- `Papers.arxiv_2502_03846.IsStrictMedian.isUniqueMedian`
- `Papers.arxiv_2502_03846.isStrictMedian_iff_cdf_eq_half_and_unique`
- `Papers.arxiv_2502_03846.isStrictMedian_iff_unique_median_of_continuous_cdf`
- `Papers.arxiv_2502_03846.isStrictMedian_iff_isUniqueMedian_of_continuous_cdf`
- `Papers.arxiv_2502_03846.lt_integral_abs_sub_of_isUniqueMedian_measure`
- `Papers.arxiv_2502_03846.isUniqueMedian_of_forall_lt_integral_abs_sub_measure`
- `Papers.arxiv_2502_03846.isUniqueMedian_iff_forall_lt_integral_abs_sub_measure`
- `Papers.arxiv_2502_03846.lt_integral_abs_sub_of_isUniqueMedian`,
  `Papers.arxiv_2502_03846.le_integral_abs_sub_of_isUniqueMedian`
- `Papers.arxiv_2502_03846.lt_integral_abs_sub_of_isStrictMedian`,
  `Papers.arxiv_2502_03846.le_integral_abs_sub_of_isStrictMedian`

## Source correspondence

- `main.tex` (`arXiv:2502.03846`):
  - Section 3.3 (line 683) and Appendix B.3 (lines 2068–2070).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2502_03846

/-- Unique statistical median of a Borel measure `ν` on `ℝ`: `1 / 2 ≤ ν.real (Iic μ₀)`,
`1 / 2 ≤ ν.real (Ici μ₀)`, and no other `x ≠ μ₀` satisfies both median inequalities. -/
def IsUniqueMedian (ν : Measure ℝ) (μ₀ : ℝ) : Prop :=
  (1 / 2 ≤ ν.real (Iic μ₀) ∧ 1 / 2 ≤ ν.real (Ici μ₀)) ∧
    ∀ x : ℝ, 1 / 2 ≤ ν.real (Iic x) ∧ 1 / 2 ≤ ν.real (Ici x) → x = μ₀

lemma isUniqueMedian_def (ν : Measure ℝ) (μ₀ : ℝ) :
    IsUniqueMedian ν μ₀ =
      ((1 / 2 ≤ ν.real (Iic μ₀) ∧ 1 / 2 ≤ ν.real (Ici μ₀)) ∧
        ∀ x : ℝ, 1 / 2 ≤ ν.real (Iic x) ∧ 1 / 2 ≤ ν.real (Ici x) → x = μ₀) := by rfl

lemma isUniqueMedian_iff (ν : Measure ℝ) (μ₀ : ℝ) :
    IsUniqueMedian ν μ₀ ↔
      (1 / 2 ≤ ν.real (Iic μ₀) ∧ 1 / 2 ≤ ν.real (Ici μ₀)) ∧
        ∀ x : ℝ, 1 / 2 ≤ ν.real (Iic x) ∧ 1 / 2 ≤ ν.real (Ici x) → x = μ₀ := by rfl

/-- Sharp strict-median condition for a Borel measure `ν` on `ℝ`: `cdf ν μ₀ = 1 / 2`,
`cdf ν x < 1 / 2` for every `x < μ₀`, and `1 / 2 < cdf ν x` for every `x > μ₀`. -/
def IsStrictMedian (ν : Measure ℝ) (μ₀ : ℝ) : Prop :=
  ProbabilityTheory.cdf ν μ₀ = 1 / 2 ∧
    (∀ x < μ₀, ProbabilityTheory.cdf ν x < 1 / 2) ∧
    (∀ x > μ₀, 1 / 2 < ProbabilityTheory.cdf ν x)

lemma isStrictMedian_def (ν : Measure ℝ) (μ₀ : ℝ) :
    IsStrictMedian ν μ₀ =
      (ProbabilityTheory.cdf ν μ₀ = 1 / 2 ∧
        (∀ x < μ₀, ProbabilityTheory.cdf ν x < 1 / 2) ∧
        (∀ x > μ₀, 1 / 2 < ProbabilityTheory.cdf ν x)) := by rfl

lemma isStrictMedian_iff (ν : Measure ℝ) (μ₀ : ℝ) :
    IsStrictMedian ν μ₀ ↔
      ProbabilityTheory.cdf ν μ₀ = 1 / 2 ∧
        (∀ x < μ₀, ProbabilityTheory.cdf ν x < 1 / 2) ∧
        (∀ x > μ₀, 1 / 2 < ProbabilityTheory.cdf ν x) := by rfl

/-- By monotonicity of `cdf ν`, `IsStrictMedian ν μ₀` is equivalent to `cdf ν μ₀ = 1 / 2`
together with uniqueness of the `1 / 2`-level crossing (`∀ x, cdf ν x = 1 / 2 → x = μ₀`). -/
theorem isStrictMedian_iff_cdf_eq_half_and_unique {ν : Measure ℝ} {μ₀ : ℝ} :
    IsStrictMedian ν μ₀ ↔
      ProbabilityTheory.cdf ν μ₀ = 1 / 2 ∧
        ∀ x : ℝ, ProbabilityTheory.cdf ν x = 1 / 2 → x = μ₀ := by
  rw [isStrictMedian_iff]
  refine ⟨fun ⟨h0, hlt, hgt⟩ ↦ ⟨h0, fun x hx ↦ ?_⟩, fun ⟨h0, huniq⟩ ↦ ⟨h0, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩⟩
  · rcases lt_trichotomy x μ₀ with h | rfl | h
    · exact absurd hx (hlt x h).ne
    · rfl
    · exact absurd hx (hgt x h).ne'
  · exact lt_of_le_of_ne (h0 ▸ ProbabilityTheory.monotone_cdf ν hx.le)
      fun heq ↦ hx.ne (huniq x heq)
  · exact lt_of_le_of_ne (h0 ▸ ProbabilityTheory.monotone_cdf ν hx.le)
      fun heq ↦ hx.ne' (huniq x heq.symm)

/-- Every strict median is a unique statistical median (without requiring continuity of `cdf`). -/
theorem IsStrictMedian.isUniqueMedian {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ₀ : ℝ}
    (hmed : IsStrictMedian ν μ₀) : IsUniqueMedian ν μ₀ := by
  obtain ⟨h0, hlt, hgt⟩ := (isStrictMedian_iff ν μ₀).mp hmed
  have hIic0 : ν.real (Iic μ₀) = 1 / 2 := by
    rw [← ProbabilityTheory.cdf_eq_real ν μ₀, h0]
  have hIci0 : 1 / 2 ≤ ν.real (Ici μ₀) := by
    have hsub : ν.real (Ioi μ₀) ≤ ν.real (Ici μ₀) :=
      measureReal_mono Ioi_subset_Ici_self (measure_ne_top ν _)
    rw [MeasureTheory.Measure.measureReal_Ioi_eq_one_sub_cdf ν μ₀, h0] at hsub
    linarith
  refine ⟨⟨hIic0.ge, hIci0⟩, fun x hx ↦ ?_⟩
  rcases lt_trichotomy x μ₀ with h_lt | rfl | h_gt
  · have hc : ν.real (Iic x) < 1 / 2 := by
      rw [← ProbabilityTheory.cdf_eq_real ν x]; exact hlt x h_lt
    linarith [hx.1]
  · rfl
  · let m' : ℝ := (μ₀ + x) / 2
    have hm'_gt : μ₀ < m' := by dsimp [m']; linarith
    have hm'_lt : m' < x := by dsimp [m']; linarith
    have hdisj : Ici x ⊆ (Iic m')ᶜ := fun y hy ↦ by
      simp only [mem_compl_iff, mem_Iic, not_le]; exact hm'_lt.trans_le hy
    have hle : ν.real (Ici x) ≤ 1 - ν.real (Iic m') := by
      have hm := measureReal_mono hdisj (measure_ne_top ν _)
      rwa [measureReal_compl measurableSet_Iic, probReal_univ] at hm
    have hc : 1 / 2 < ν.real (Iic m') := by
      rw [← ProbabilityTheory.cdf_eq_real ν m']; exact hgt m' hm'_gt
    linarith [hx.2]

/-- When `cdf ν` is continuous for a probability measure `ν`, `IsStrictMedian ν μ₀` is equivalent
to `μ₀` being the unique statistical median (`1 / 2 ≤ ν(Iic x)` and `1 / 2 ≤ ν(Ici x)`). -/
theorem isStrictMedian_iff_unique_median_of_continuous_cdf {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hcont : Continuous (ProbabilityTheory.cdf ν)) {μ₀ : ℝ} :
    IsStrictMedian ν μ₀ ↔
      (1 / 2 ≤ ν.real (Iic μ₀) ∧ 1 / 2 ≤ ν.real (Ici μ₀)) ∧
        ∀ x : ℝ, 1 / 2 ≤ ν.real (Iic x) ∧ 1 / 2 ≤ ν.real (Ici x) → x = μ₀ := by
  have hmed_iff : ∀ x : ℝ,
      (1 / 2 ≤ ν.real (Iic x) ∧ 1 / 2 ≤ ν.real (Ici x)) ↔ ProbabilityTheory.cdf ν x = 1 / 2 := by
    intro x
    have hx_zero : ν {x} = 0 :=
      (MeasureTheory.Measure.continuousAt_cdf_iff ν x).mp hcont.continuousAt
    have hunion : Ici x = {x} ∪ Ioi x := by ext y; simp [le_iff_eq_or_lt]
    have hIci : ν.real (Ici x) = 1 - ProbabilityTheory.cdf ν x := by
      rw [hunion, measureReal_union (disjoint_singleton_left.mpr (lt_irrefl x)) measurableSet_Ioi,
        Measure.real_def, hx_zero, ENNReal.toReal_zero, zero_add,
        MeasureTheory.Measure.measureReal_Ioi_eq_one_sub_cdf ν x]
    rw [← ProbabilityTheory.cdf_eq_real ν x, hIci]
    exact ⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩
  rw [isStrictMedian_iff_cdf_eq_half_and_unique]
  simp_rw [hmed_iff]

/-- Continuous-CDF equivalence between `IsStrictMedian` and `IsUniqueMedian`. -/
theorem isStrictMedian_iff_isUniqueMedian_of_continuous_cdf {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hcont : Continuous (ProbabilityTheory.cdf ν)) {μ₀ : ℝ} :
    IsStrictMedian ν μ₀ ↔ IsUniqueMedian ν μ₀ :=
  isStrictMedian_iff_unique_median_of_continuous_cdf hcont

private lemma indicator_step_le_abs_sub_left_closed {μ μ₀ : ℝ} (h_lt : μ < μ₀) (x : ℝ) :
    let m' := (μ + μ₀) / 2
    (μ₀ - μ) * ((Ici μ₀).indicator (1 : ℝ → ℝ) x - (Iic m').indicator (1 : ℝ → ℝ) x) ≤
      |x - μ| - |x - μ₀| := by
  intro m'
  have hm'_lt : m' < μ₀ := by dsimp [m']; linarith
  have hμ_lt_m' : μ < m' := by dsimp [m']; linarith
  by_cases hx1 : x ≤ m'
  · rw [indicator_of_notMem (show x ∉ Ici μ₀ from not_le.mpr (hx1.trans_lt hm'_lt)),
      indicator_of_mem (mem_Iic.mpr hx1), Pi.one_apply]
    linarith [abs_sub_abs_le_abs_sub (x - μ₀) (x - μ),
      show |(x - μ₀) - (x - μ)| = μ₀ - μ from by
        rw [show (x - μ₀) - (x - μ) = -(μ₀ - μ) by ring, abs_neg, abs_of_pos (sub_pos.mpr h_lt)]]
  · push Not at hx1
    by_cases hx2 : x < μ₀
    · rw [indicator_of_notMem (show x ∉ Ici μ₀ from not_le.mpr hx2),
        indicator_of_notMem (show x ∉ Iic m' from not_le.mpr hx1), sub_self, mul_zero]
      have h1 : |x - μ| = x - μ := abs_of_pos (sub_pos.mpr (hμ_lt_m'.trans hx1))
      have h2 : |x - μ₀| = -(x - μ₀) := abs_of_neg (sub_neg.mpr hx2)
      dsimp [m'] at hx1; linarith
    · push Not at hx2
      rw [indicator_of_mem (mem_Ici.mpr hx2),
        indicator_of_notMem (show x ∉ Iic m' from not_le.mpr (hm'_lt.trans_le hx2)), Pi.one_apply]
      have h1 : |x - μ| = x - μ := abs_of_pos (sub_pos.mpr (h_lt.trans_le hx2))
      have h2 : |x - μ₀| = x - μ₀ := abs_of_nonneg (sub_nonneg.mpr hx2)
      linarith

private lemma indicator_step_le_abs_sub_right_closed {μ₀ μ : ℝ} (h_gt : μ₀ < μ) (x : ℝ) :
    let m' := (μ₀ + μ) / 2
    (μ - μ₀) * ((Iic μ₀).indicator (1 : ℝ → ℝ) x - (Ici m').indicator (1 : ℝ → ℝ) x) ≤
      |x - μ| - |x - μ₀| := by
  intro m'
  have hμ₀_lt_m' : μ₀ < m' := by dsimp [m']; linarith
  have hm'_lt_μ : m' < μ := by dsimp [m']; linarith
  by_cases hx1 : x ≤ μ₀
  · rw [indicator_of_mem (mem_Iic.mpr hx1),
      indicator_of_notMem (show x ∉ Ici m' from not_le.mpr (hx1.trans_lt hμ₀_lt_m')),
      Pi.one_apply]
    have h1 : |x - μ| = -(x - μ) := abs_of_neg (sub_neg.mpr (hx1.trans_lt h_gt))
    have h2 : |x - μ₀| = -(x - μ₀) := abs_of_nonpos (sub_nonpos.mpr hx1)
    linarith
  · push Not at hx1
    by_cases hx2 : x < m'
    · rw [indicator_of_notMem (show x ∉ Iic μ₀ from not_le.mpr hx1),
        indicator_of_notMem (show x ∉ Ici m' from not_le.mpr hx2), sub_self, mul_zero]
      have h1 : |x - μ| = -(x - μ) := abs_of_neg (sub_neg.mpr (hx2.trans hm'_lt_μ))
      have h2 : |x - μ₀| = x - μ₀ := abs_of_pos (sub_pos.mpr hx1)
      dsimp [m'] at hx2; linarith
    · push Not at hx2
      rw [indicator_of_notMem (show x ∉ Iic μ₀ from not_le.mpr (hμ₀_lt_m'.trans_le hx2)),
        indicator_of_mem (mem_Ici.mpr hx2), Pi.one_apply]
      linarith [abs_sub_abs_le_abs_sub (x - μ₀) (x - μ),
        show |(x - μ₀) - (x - μ)| = μ - μ₀ from by
          rw [show (x - μ₀) - (x - μ) = μ - μ₀ by ring, abs_of_pos (sub_pos.mpr h_gt)]]

/-- Measure-level strict `L¹` location minimization under `IsUniqueMedian`: if `ν` is an
integrable probability measure on `ℝ` with unique statistical median `μ₀`, then
`∫ x, |x - μ₀| ∂ν < ∫ x, |x - μ| ∂ν` for every `μ ≠ μ₀` (without requiring `cdf` continuity). -/
theorem lt_integral_abs_sub_of_isUniqueMedian_measure {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h_int : Integrable id ν) {μ₀ : ℝ} (hmed : IsUniqueMedian ν μ₀) {μ : ℝ} (hμ : μ ≠ μ₀) :
    ∫ x, |x - μ₀| ∂ν < ∫ x, |x - μ| ∂ν := by
  obtain ⟨⟨hIic₀, hIci₀⟩, huniq⟩ := (isUniqueMedian_iff ν μ₀).mp hmed
  have hint_sub : ∀ c : ℝ, Integrable (fun x : ℝ ↦ |x - c|) ν :=
    fun c ↦ (h_int.sub (integrable_const c)).norm
  rw [← sub_pos, ← integral_sub (hint_sub μ) (hint_sub μ₀)]
  have hc1 : Integrable (1 : ℝ → ℝ) ν := integrable_const (1 : ℝ)
  rcases lt_or_gt_of_ne hμ with h_lt | h_gt
  · set m' : ℝ := (μ + μ₀) / 2
    have hm'_lt : m' < μ₀ := by dsimp [m']; linarith
    have hIci_m' : 1 / 2 ≤ ν.real (Ici m') :=
      hIci₀.trans (measureReal_mono (Ici_subset_Ici.mpr hm'_lt.le) (measure_ne_top ν _))
    have hIic_m' : ν.real (Iic m') < 1 / 2 := by
      by_contra! hge
      exact hm'_lt.ne (huniq m' ⟨hge, hIci_m'⟩)
    have hi1 := (hc1.integrableOn (s := Ici μ₀)).integrable_indicator measurableSet_Ici
    have hi2 := (hc1.integrableOn (s := Iic m')).integrable_indicator measurableSet_Iic
    have hval : ∫ x, (μ₀ - μ) * ((Ici μ₀).indicator (1 : ℝ → ℝ) x -
        (Iic m').indicator (1 : ℝ → ℝ) x) ∂ν =
        (μ₀ - μ) * (ν.real (Ici μ₀) - ν.real (Iic m')) := by
      rw [integral_const_mul, integral_sub hi1 hi2, integral_indicator_one measurableSet_Ici,
        integral_indicator_one measurableSet_Iic]
    have hpos : 0 < (μ₀ - μ) * (ν.real (Ici μ₀) - ν.real (Iic m')) :=
      mul_pos (sub_pos.mpr h_lt) (sub_pos.mpr (hIic_m'.trans_le hIci₀))
    exact (hval ▸ hpos).trans_le (integral_mono ((hi1.sub hi2).const_mul (μ₀ - μ))
      ((hint_sub μ).sub (hint_sub μ₀)) (indicator_step_le_abs_sub_left_closed h_lt))
  · set m' : ℝ := (μ₀ + μ) / 2
    have hm'_gt : μ₀ < m' := by dsimp [m']; linarith
    have hIic_m' : 1 / 2 ≤ ν.real (Iic m') :=
      hIic₀.trans (measureReal_mono (Iic_subset_Iic.mpr hm'_gt.le) (measure_ne_top ν _))
    have hIci_m' : ν.real (Ici m') < 1 / 2 := by
      by_contra! hge
      exact hm'_gt.ne' (huniq m' ⟨hIic_m', hge⟩)
    have hi1 := (hc1.integrableOn (s := Iic μ₀)).integrable_indicator measurableSet_Iic
    have hi2 := (hc1.integrableOn (s := Ici m')).integrable_indicator measurableSet_Ici
    have hval : ∫ x, (μ - μ₀) * ((Iic μ₀).indicator (1 : ℝ → ℝ) x -
        (Ici m').indicator (1 : ℝ → ℝ) x) ∂ν =
        (μ - μ₀) * (ν.real (Iic μ₀) - ν.real (Ici m')) := by
      rw [integral_const_mul, integral_sub hi1 hi2, integral_indicator_one measurableSet_Iic,
        integral_indicator_one measurableSet_Ici]
    have hpos : 0 < (μ - μ₀) * (ν.real (Iic μ₀) - ν.real (Ici m')) :=
      mul_pos (sub_pos.mpr h_gt) (sub_pos.mpr (hIci_m'.trans_le hIic₀))
    exact (hval ▸ hpos).trans_le (integral_mono ((hi1.sub hi2).const_mul (μ - μ₀))
      ((hint_sub μ).sub (hint_sub μ₀)) (indicator_step_le_abs_sub_right_closed h_gt))

/-- Measure-level strict `L¹` location minimization under `IsStrictMedian`. -/
theorem lt_integral_abs_sub_of_isStrictMedian_measure {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h_int : Integrable id ν) {μ₀ : ℝ} (hmed : IsStrictMedian ν μ₀) {μ : ℝ} (hμ : μ ≠ μ₀) :
    ∫ x, |x - μ₀| ∂ν < ∫ x, |x - μ| ∂ν :=
  lt_integral_abs_sub_of_isUniqueMedian_measure h_int hmed.isUniqueMedian hμ

/-- Converse to `lt_integral_abs_sub_of_isUniqueMedian_measure`: strict minimization of
`μ ↦ ∫ x, |x - μ| ∂ν` at `μ₀` implies `IsUniqueMedian ν μ₀`. -/
theorem isUniqueMedian_of_forall_lt_integral_abs_sub_measure {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (h_int : Integrable id ν) {μ₀ : ℝ}
    (hmin : ∀ μ : ℝ, μ ≠ μ₀ → ∫ x, |x - μ₀| ∂ν < ∫ x, |x - μ| ∂ν) :
    IsUniqueMedian ν μ₀ := by
  have hint_sub : ∀ c : ℝ, Integrable (fun x : ℝ ↦ |x - c|) ν :=
    fun c ↦ (h_int.sub (integrable_const c)).norm
  have hc1 : Integrable (1 : ℝ → ℝ) ν := integrable_const (1 : ℝ)
  have hIic0 : 1 / 2 ≤ ν.real (Iic μ₀) := by
    by_contra! hlt
    let s : ℕ → Set ℝ := fun n ↦ Iic (μ₀ + 1 / ((n : ℝ) + 1))
    have hs_anti : Antitone s := fun m n hmn ↦ Iic_subset_Iic.mpr (by gcongr)
    have hs_inter : ⋂ n : ℕ, s n = Iic μ₀ := by
      ext x; simp only [mem_iInter, s, mem_Iic]
      refine ⟨fun hx ↦ ?_, fun hx n ↦ ?_⟩
      · by_contra! hgt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
        linarith [hx n]
      · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have htend : Tendsto (fun n : ℕ ↦ ν.real (s n)) atTop (𝓝 (ν.real (Iic μ₀))) := by
      rw [← hs_inter]
      exact (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp
        (tendsto_measure_iInter_atTop (fun n ↦ measurableSet_Iic.nullMeasurableSet) hs_anti
          ⟨0, measure_ne_top ν _⟩)
    obtain ⟨n, hn⟩ := ((tendsto_order.mp htend).2 (1 / 2) hlt).exists
    set μ : ℝ := μ₀ + 1 / ((n : ℝ) + 1)
    have hμ_gt : μ₀ < μ := lt_add_of_pos_right μ₀ (by positivity)
    have hIoi : ν.real (Ioi μ) = 1 - ν.real (Iic μ) :=
      MeasureTheory.Measure.measureReal_Ioi_eq_one_sub_cdf ν μ ▸
        (ProbabilityTheory.cdf_eq_real ν μ).symm ▸ rfl
    have hpt : ∀ x : ℝ, |x - μ| - |x - μ₀| ≤
        (μ - μ₀) * ((Iic μ).indicator (1 : ℝ → ℝ) x - (Ioi μ).indicator (1 : ℝ → ℝ) x) := by
      intro x
      by_cases hx : x ≤ μ
      · rw [indicator_of_mem (mem_Iic.mpr hx), indicator_of_notMem (not_lt.mpr hx), Pi.one_apply,
          sub_zero, mul_one]
        linarith [abs_sub_abs_le_abs_sub (x - μ) (x - μ₀),
          show |(x - μ) - (x - μ₀)| = μ - μ₀ from by
            rw [show (x - μ) - (x - μ₀) = -(μ - μ₀) by ring, abs_neg,
              abs_of_pos (sub_pos.mpr hμ_gt)]]
      · push Not at hx
        rw [indicator_of_notMem (not_le.mpr hx), indicator_of_mem (mem_Ioi.mpr hx), Pi.one_apply,
          zero_sub, mul_neg_one]
        rw [abs_of_pos (sub_pos.mpr hx), abs_of_pos (sub_pos.mpr (hμ_gt.trans hx))]; linarith
    have hi1 := (hc1.integrableOn (s := Iic μ)).integrable_indicator measurableSet_Iic
    have hi2 := (hc1.integrableOn (s := Ioi μ)).integrable_indicator measurableSet_Ioi
    have hint_le : ∫ x, (|x - μ| - |x - μ₀|) ∂ν ≤
        (μ - μ₀) * (ν.real (Iic μ) - ν.real (Ioi μ)) := by
      have hval : ∫ x, (μ - μ₀) * ((Iic μ).indicator (1 : ℝ → ℝ) x -
          (Ioi μ).indicator (1 : ℝ → ℝ) x) ∂ν =
          (μ - μ₀) * (ν.real (Iic μ) - ν.real (Ioi μ)) := by
        rw [integral_const_mul, integral_sub hi1 hi2, integral_indicator_one measurableSet_Iic,
          integral_indicator_one measurableSet_Ioi]
      exact hval ▸ integral_mono ((hint_sub μ).sub (hint_sub μ₀)) ((hi1.sub hi2).const_mul _) hpt
    have hneg : (μ - μ₀) * (ν.real (Iic μ) - ν.real (Ioi μ)) < 0 := by
      rw [hIoi]; exact mul_neg_of_pos_of_neg (sub_pos.mpr hμ_gt) (by linarith)
    linarith [integral_sub (hint_sub μ) (hint_sub μ₀), hmin μ hμ_gt.ne']
  have hIci0 : 1 / 2 ≤ ν.real (Ici μ₀) := by
    by_contra! hlt
    let s : ℕ → Set ℝ := fun n ↦ Ici (μ₀ - 1 / ((n : ℝ) + 1))
    have hs_anti : Antitone s := fun m n hmn ↦ Ici_subset_Ici.mpr (by gcongr)
    have hs_inter : ⋂ n : ℕ, s n = Ici μ₀ := by
      ext x; simp only [mem_iInter, s, mem_Ici]
      refine ⟨fun hx ↦ ?_, fun hx n ↦ ?_⟩
      · by_contra! hlt_x
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt_x)
        linarith [hx n]
      · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have htend : Tendsto (fun n : ℕ ↦ ν.real (s n)) atTop (𝓝 (ν.real (Ici μ₀))) := by
      rw [← hs_inter]
      exact (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp
        (tendsto_measure_iInter_atTop (fun n ↦ measurableSet_Ici.nullMeasurableSet) hs_anti
          ⟨0, measure_ne_top ν _⟩)
    obtain ⟨n, hn⟩ := ((tendsto_order.mp htend).2 (1 / 2) hlt).exists
    set μ : ℝ := μ₀ - 1 / ((n : ℝ) + 1)
    have hμ_lt : μ < μ₀ := sub_lt_self μ₀ (by positivity)
    have hIio : ν.real (Iio μ) = 1 - ν.real (Ici μ) := by
      rw [show Iio μ = (Ici μ)ᶜ from by ext y; simp, measureReal_compl measurableSet_Ici,
        probReal_univ]
    have hpt : ∀ x : ℝ, |x - μ| - |x - μ₀| ≤
        (μ₀ - μ) * ((Ici μ).indicator (1 : ℝ → ℝ) x - (Iio μ).indicator (1 : ℝ → ℝ) x) := by
      intro x
      by_cases hx : μ ≤ x
      · rw [indicator_of_mem (mem_Ici.mpr hx), indicator_of_notMem (not_lt.mpr hx), Pi.one_apply,
          sub_zero, mul_one]
        linarith [abs_sub_abs_le_abs_sub (x - μ) (x - μ₀),
          show |(x - μ) - (x - μ₀)| = μ₀ - μ from by
            rw [show (x - μ) - (x - μ₀) = μ₀ - μ by ring, abs_of_pos (sub_pos.mpr hμ_lt)]]
      · push Not at hx
        rw [indicator_of_notMem (not_le.mpr hx), indicator_of_mem (mem_Iio.mpr hx), Pi.one_apply,
          zero_sub, mul_neg_one]
        rw [abs_of_neg (sub_neg.mpr hx), abs_of_neg (sub_neg.mpr (hx.trans hμ_lt))]; linarith
    have hi1 := (hc1.integrableOn (s := Ici μ)).integrable_indicator measurableSet_Ici
    have hi2 := (hc1.integrableOn (s := Iio μ)).integrable_indicator measurableSet_Iio
    have hint_le : ∫ x, (|x - μ| - |x - μ₀|) ∂ν ≤
        (μ₀ - μ) * (ν.real (Ici μ) - ν.real (Iio μ)) := by
      have hval : ∫ x, (μ₀ - μ) * ((Ici μ).indicator (1 : ℝ → ℝ) x -
          (Iio μ).indicator (1 : ℝ → ℝ) x) ∂ν =
          (μ₀ - μ) * (ν.real (Ici μ) - ν.real (Iio μ)) := by
        rw [integral_const_mul, integral_sub hi1 hi2, integral_indicator_one measurableSet_Ici,
          integral_indicator_one measurableSet_Iio]
      exact hval ▸ integral_mono ((hint_sub μ).sub (hint_sub μ₀)) ((hi1.sub hi2).const_mul _) hpt
    have hneg : (μ₀ - μ) * (ν.real (Ici μ) - ν.real (Iio μ)) < 0 := by
      rw [hIio]; exact mul_neg_of_pos_of_neg (sub_pos.mpr hμ_lt) (by linarith)
    linarith [integral_sub (hint_sub μ) (hint_sub μ₀), hmin μ hμ_lt.ne]
  refine ⟨⟨hIic0, hIci0⟩, fun μ hμ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h_lt | h_gt
  · have hdisj : Disjoint (Iic μ) (Ici μ₀) := Set.disjoint_left.mpr fun t ht1 ht2 ↦ by
      simp only [mem_Iic, mem_Ici] at ht1 ht2; linarith
    have hunion_le : ν.real (Iic μ ∪ Ici μ₀) ≤ 1 :=
      (measureReal_mono (subset_univ _) (measure_ne_top ν _)).trans_eq probReal_univ
    have hsum : ν.real (Iic μ) + ν.real (Ici μ₀) = ν.real (Iic μ ∪ Ici μ₀) :=
      (measureReal_union hdisj measurableSet_Ici).symm
    have hcompl_eq : ν.real (Ioo μ μ₀) = 0 := by
      have hsub : Ioo μ μ₀ ⊆ (Iic μ ∪ Ici μ₀)ᶜ := fun t ht ↦ by
        simp only [mem_compl_iff, mem_union, mem_Iic, mem_Ici, not_or, not_le]
        exact ht
      have hm := measureReal_mono hsub (measure_ne_top ν _)
      rw [measureReal_compl (measurableSet_Iic.union measurableSet_Ici), probReal_univ] at hm
      linarith [measureReal_nonneg (μ := ν) (s := Ioo μ μ₀)]
    have hpt : ∀ x : ℝ, |x - μ| - |x - μ₀| ≤
        (μ₀ - μ) * ((Ici μ₀).indicator (1 : ℝ → ℝ) x - (Iic μ).indicator (1 : ℝ → ℝ) x +
          (Ioo μ μ₀).indicator (1 : ℝ → ℝ) x) := by
      intro x
      by_cases hx1 : x ≤ μ
      · rw [indicator_of_notMem (not_le.mpr (hx1.trans_lt h_lt)),
          indicator_of_mem (mem_Iic.mpr hx1),
          indicator_of_notMem (fun (h : x ∈ Ioo μ μ₀) ↦ not_le.mpr h.1 hx1), Pi.one_apply]
        rw [abs_of_nonpos (sub_nonpos.mpr hx1), abs_of_neg (sub_neg.mpr (hx1.trans_lt h_lt))]
        linarith
      · push Not at hx1
        by_cases hx2 : x < μ₀
        · rw [indicator_of_notMem (not_le.mpr hx2), indicator_of_notMem (not_le.mpr hx1),
            indicator_of_mem (⟨hx1, hx2⟩ : x ∈ Ioo μ μ₀), Pi.one_apply]
          linarith [abs_sub_abs_le_abs_sub (x - μ) (x - μ₀),
            show |(x - μ) - (x - μ₀)| = μ₀ - μ from by
              rw [show (x - μ) - (x - μ₀) = μ₀ - μ by ring, abs_of_pos (sub_pos.mpr h_lt)]]
        · push Not at hx2
          rw [indicator_of_mem (mem_Ici.mpr hx2),
            indicator_of_notMem (not_le.mpr (h_lt.trans_le hx2)),
            indicator_of_notMem (fun (h : x ∈ Ioo μ μ₀) ↦ not_lt.mpr hx2 h.2), Pi.one_apply]
          rw [abs_of_pos (sub_pos.mpr (h_lt.trans_le hx2)), abs_of_nonneg (sub_nonneg.mpr hx2)]
          linarith
    have hi1 := (hc1.integrableOn (s := Ici μ₀)).integrable_indicator measurableSet_Ici
    have hi2 := (hc1.integrableOn (s := Iic μ)).integrable_indicator measurableSet_Iic
    have hi3 := (hc1.integrableOn (s := Ioo μ μ₀)).integrable_indicator measurableSet_Ioo
    have hint_le : ∫ x, (|x - μ| - |x - μ₀|) ∂ν ≤
        (μ₀ - μ) * (ν.real (Ici μ₀) - ν.real (Iic μ) + ν.real (Ioo μ μ₀)) := by
      have hval : ∫ x, (μ₀ - μ) * ((Ici μ₀).indicator (1 : ℝ → ℝ) x -
          (Iic μ).indicator (1 : ℝ → ℝ) x + (Ioo μ μ₀).indicator (1 : ℝ → ℝ) x) ∂ν =
          (μ₀ - μ) * (ν.real (Ici μ₀) - ν.real (Iic μ) + ν.real (Ioo μ μ₀)) := by
        rw [integral_const_mul,
          integral_add (f := fun x ↦ (Ici μ₀).indicator (1 : ℝ → ℝ) x -
            (Iic μ).indicator (1 : ℝ → ℝ) x) (hi1.sub hi2) hi3,
          integral_sub hi1 hi2,
          integral_indicator_one measurableSet_Ici, integral_indicator_one measurableSet_Iic,
          integral_indicator_one measurableSet_Ioo]
      exact hval ▸ integral_mono ((hint_sub μ).sub (hint_sub μ₀))
        (((hi1.sub hi2).add hi3).const_mul _) hpt
    have hdiff_zero : ν.real (Ici μ₀) - ν.real (Iic μ) = 0 := by linarith
    have hzero : (μ₀ - μ) * (ν.real (Ici μ₀) - ν.real (Iic μ) + ν.real (Ioo μ μ₀)) = 0 := by
      rw [hdiff_zero, hcompl_eq, add_zero, mul_zero]
    linarith [integral_sub (hint_sub μ) (hint_sub μ₀), hmin μ hne]
  · have hdisj : Disjoint (Iic μ₀) (Ici μ) := Set.disjoint_left.mpr fun t ht1 ht2 ↦ by
      simp only [mem_Iic, mem_Ici] at ht1 ht2; linarith
    have hunion_le : ν.real (Iic μ₀ ∪ Ici μ) ≤ 1 :=
      (measureReal_mono (subset_univ _) (measure_ne_top ν _)).trans_eq probReal_univ
    have hsum : ν.real (Iic μ₀) + ν.real (Ici μ) = ν.real (Iic μ₀ ∪ Ici μ) :=
      (measureReal_union hdisj measurableSet_Ici).symm
    have hcompl_eq : ν.real (Ioo μ₀ μ) = 0 := by
      have hsub : Ioo μ₀ μ ⊆ (Iic μ₀ ∪ Ici μ)ᶜ := fun t ht ↦ by
        simp only [mem_compl_iff, mem_union, mem_Iic, mem_Ici, not_or, not_le]
        exact ht
      have hm := measureReal_mono hsub (measure_ne_top ν _)
      rw [measureReal_compl (measurableSet_Iic.union measurableSet_Ici), probReal_univ] at hm
      linarith [measureReal_nonneg (μ := ν) (s := Ioo μ₀ μ)]
    have hpt : ∀ x : ℝ, |x - μ| - |x - μ₀| ≤
        (μ - μ₀) * ((Iic μ₀).indicator (1 : ℝ → ℝ) x - (Ici μ).indicator (1 : ℝ → ℝ) x +
          (Ioo μ₀ μ).indicator (1 : ℝ → ℝ) x) := by
      intro x
      by_cases hx1 : x ≤ μ₀
      · rw [indicator_of_mem (mem_Iic.mpr hx1),
          indicator_of_notMem (not_le.mpr (hx1.trans_lt h_gt)),
          indicator_of_notMem (fun (h : x ∈ Ioo μ₀ μ) ↦ not_le.mpr h.1 hx1), Pi.one_apply]
        rw [abs_of_neg (sub_neg.mpr (hx1.trans_lt h_gt)), abs_of_nonpos (sub_nonpos.mpr hx1)]
        linarith
      · push Not at hx1
        by_cases hx2 : x < μ
        · rw [indicator_of_notMem (not_le.mpr hx1), indicator_of_notMem (not_le.mpr hx2),
            indicator_of_mem (⟨hx1, hx2⟩ : x ∈ Ioo μ₀ μ), Pi.one_apply]
          linarith [abs_sub_abs_le_abs_sub (x - μ) (x - μ₀),
            show |(x - μ) - (x - μ₀)| = μ - μ₀ from by
              rw [show (x - μ) - (x - μ₀) = -(μ - μ₀) by ring, abs_neg,
                abs_of_pos (sub_pos.mpr h_gt)]]
        · push Not at hx2
          rw [indicator_of_notMem (not_le.mpr (h_gt.trans_le hx2)),
            indicator_of_mem (mem_Ici.mpr hx2),
            indicator_of_notMem (fun (h : x ∈ Ioo μ₀ μ) ↦ not_lt.mpr hx2 h.2), Pi.one_apply]
          rw [abs_of_nonneg (sub_nonneg.mpr hx2), abs_of_pos (sub_pos.mpr (h_gt.trans_le hx2))]
          linarith
    have hi1 := (hc1.integrableOn (s := Iic μ₀)).integrable_indicator measurableSet_Iic
    have hi2 := (hc1.integrableOn (s := Ici μ)).integrable_indicator measurableSet_Ici
    have hi3 := (hc1.integrableOn (s := Ioo μ₀ μ)).integrable_indicator measurableSet_Ioo
    have hint_le : ∫ x, (|x - μ| - |x - μ₀|) ∂ν ≤
        (μ - μ₀) * (ν.real (Iic μ₀) - ν.real (Ici μ) + ν.real (Ioo μ₀ μ)) := by
      have hval : ∫ x, (μ - μ₀) * ((Iic μ₀).indicator (1 : ℝ → ℝ) x -
          (Ici μ).indicator (1 : ℝ → ℝ) x + (Ioo μ₀ μ).indicator (1 : ℝ → ℝ) x) ∂ν =
          (μ - μ₀) * (ν.real (Iic μ₀) - ν.real (Ici μ) + ν.real (Ioo μ₀ μ)) := by
        rw [integral_const_mul,
          integral_add (f := fun x ↦ (Iic μ₀).indicator (1 : ℝ → ℝ) x -
            (Ici μ).indicator (1 : ℝ → ℝ) x) (hi1.sub hi2) hi3,
          integral_sub hi1 hi2,
          integral_indicator_one measurableSet_Iic, integral_indicator_one measurableSet_Ici,
          integral_indicator_one measurableSet_Ioo]
      exact hval ▸ integral_mono ((hint_sub μ).sub (hint_sub μ₀))
        (((hi1.sub hi2).add hi3).const_mul _) hpt
    have hdiff_zero : ν.real (Iic μ₀) - ν.real (Ici μ) = 0 := by linarith
    have hzero : (μ - μ₀) * (ν.real (Iic μ₀) - ν.real (Ici μ) + ν.real (Ioo μ₀ μ)) = 0 := by
      rw [hdiff_zero, hcompl_eq, add_zero, mul_zero]
    linarith [integral_sub (hint_sub μ) (hint_sub μ₀), hmin μ hne]

/-- Necessary and sufficient characterization of `L¹` location minimization: for any integrable
probability measure `ν` on `ℝ`, `μ₀` is the unique statistical median if and only if
`∫ x, |x - μ₀| ∂ν < ∫ x, |x - μ| ∂ν` for every `μ ≠ μ₀`. -/
theorem isUniqueMedian_iff_forall_lt_integral_abs_sub_measure {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (h_int : Integrable id ν) (μ₀ : ℝ) :
    IsUniqueMedian ν μ₀ ↔ ∀ μ : ℝ, μ ≠ μ₀ → ∫ x, |x - μ₀| ∂ν < ∫ x, |x - μ| ∂ν :=
  ⟨fun hmed _ hμ ↦ lt_integral_abs_sub_of_isUniqueMedian_measure h_int hmed hμ,
    isUniqueMedian_of_forall_lt_integral_abs_sub_measure h_int⟩

/-- Random-variable strict `L¹` location minimization under `IsUniqueMedian`: if `X₀ : Ω → ℝ` is
`P`-integrable and `P.map X₀` has unique statistical median `μ₀`, then
`∫ ω, |X₀ ω - μ₀| ∂P < ∫ ω, |X₀ ω - μ| ∂P` for `μ ≠ μ₀`. -/
theorem lt_integral_abs_sub_of_isUniqueMedian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hX₀ : Integrable X₀ P)
    {μ₀ : ℝ} (hmed : IsUniqueMedian (P.map X₀) μ₀) {μ : ℝ} (hμ : μ ≠ μ₀) :
    ∫ ω, |X₀ ω - μ₀| ∂P < ∫ ω, |X₀ ω - μ| ∂P := by
  have _ : IsProbabilityMeasure (P.map X₀) :=
    (Measure.isProbabilityMeasure_map_iff hX₀.aemeasurable).mpr inferInstance
  have hid_int : Integrable id (P.map X₀) :=
    (integrable_map_measure aestronglyMeasurable_id hX₀.aemeasurable).mpr hX₀
  have hmap : ∀ c : ℝ, ∫ ω, |X₀ ω - c| ∂P = ∫ x, |x - c| ∂(P.map X₀) := fun c ↦
    (integral_map hX₀.aemeasurable
      (continuous_id.sub continuous_const).abs.aestronglyMeasurable).symm
  rw [hmap μ₀, hmap μ]
  exact lt_integral_abs_sub_of_isUniqueMedian_measure hid_int hmed hμ

/-- Under `IsUniqueMedian (P.map X₀) μ₀`, `∫ ω, |X₀ ω - μ₀| ∂P ≤ ∫ ω, |X₀ ω - μ| ∂P` for all
`μ`. -/
theorem le_integral_abs_sub_of_isUniqueMedian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hX₀ : Integrable X₀ P)
    {μ₀ : ℝ} (hmed : IsUniqueMedian (P.map X₀) μ₀) (μ : ℝ) :
    ∫ ω, |X₀ ω - μ₀| ∂P ≤ ∫ ω, |X₀ ω - μ| ∂P :=
  (eq_or_ne μ μ₀).elim (fun h ↦ h ▸ le_rfl)
    fun hne ↦ (lt_integral_abs_sub_of_isUniqueMedian hX₀ hmed hne).le

/-- Random-variable strict `L¹` location minimization under `IsStrictMedian`. -/
theorem lt_integral_abs_sub_of_isStrictMedian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hX₀ : Integrable X₀ P)
    {μ₀ : ℝ} (hmed : IsStrictMedian (P.map X₀) μ₀) {μ : ℝ} (hμ : μ ≠ μ₀) :
    ∫ ω, |X₀ ω - μ₀| ∂P < ∫ ω, |X₀ ω - μ| ∂P := by
  have _ : IsProbabilityMeasure (P.map X₀) :=
    (Measure.isProbabilityMeasure_map_iff hX₀.aemeasurable).mpr inferInstance
  exact lt_integral_abs_sub_of_isUniqueMedian hX₀ hmed.isUniqueMedian hμ

/-- Under `IsStrictMedian (P.map X₀) μ₀`, `∫ ω, |X₀ ω - μ₀| ∂P ≤ ∫ ω, |X₀ ω - μ| ∂P` for all `μ`.
-/
theorem le_integral_abs_sub_of_isStrictMedian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hX₀ : Integrable X₀ P)
    {μ₀ : ℝ} (hmed : IsStrictMedian (P.map X₀) μ₀) (μ : ℝ) :
    ∫ ω, |X₀ ω - μ₀| ∂P ≤ ∫ ω, |X₀ ω - μ| ∂P :=
  (eq_or_ne μ μ₀).elim (fun h ↦ h ▸ le_rfl)
    fun hne ↦ (lt_integral_abs_sub_of_isStrictMedian hX₀ hmed hne).le

end Papers.arxiv_2502_03846
