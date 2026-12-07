module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anum Fatima, Gesine Reinert, "A Pure
   Hypothesis Test for Inhomogeneous Random Graph Models Based on a Kernelised Stein
   Discrepancy", arXiv:2505.21580 (v3), https://arxiv.org/abs/2505.21580. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21580.AlternativeNormalApprox

import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Asymptotic Power Guarantees and Concrete Gaussian-Kernel Witnesses

This module formalizes the two-sided rejection probability lower bound under an independent-edge
alternative `IRG(p₁)`, the level-`α` asymptotic power lower bounds under open and closed null
acceptance calibration, and a concrete non-degenerate Gaussian-kernel intended-domain witness from
Anum Fatima and Gesine Reinert, *A Pure Hypothesis Test for Inhomogeneous Random Graph Models Based
on a Kernelised Stein Discrepancy* (`arXiv:2505.21580v3`).

## Main declarations

- **Two-sided rejection probability and level-`α` power guarantees**:
  `irgPower_twoSided_ge`, `irgPower_level_alpha_ge`, `irgPower_level_alpha_closed_ge`.
- **Concrete Gaussian-kernel intended-domain witness**:
  `gaussianGraphRKHS_normalApprox_and_power_witness`.

## Source correspondence

`Paper_arXiv.tex` (`arXiv:2505.21580v3`):
- Section 5 Remark 5.3(2) (`\label{rem:sssparse}`, line 439) and Section A Remark A.2
  (`\label{rem:power}`, `\eqref{power1}`, lines 941–968):
  `irgPower_twoSided_ge`, `irgPower_level_alpha_ge`, `irgPower_level_alpha_closed_ge`.

## Formalization Notes

None beyond the symmetric-probability (`p_s = 1 / 2`) non-degeneracy condition documented in
`VarianceBounds` and `NormalApprox`.
-/

@[expose] public section

namespace Papers.arxiv_2505_21580

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Finset InnerProductSpace

/-! ### 1. Two-Sided Rejection Probability and Level-`α` Power Lower Bounds -/

section PowerBounds

variable {V : Type*} [Fintype V] [DecidableEq V]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (SimpleGraph V) ℝ]
  {H_s : Sym2 V → Type*} [∀ s, NormedAddCommGroup (H_s s)]
  [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
  [∀ s, RKHS ℝ (H_s s) Bool ℝ]

/-- **Two-Sided Rejection Probability Lower Bound under an Independent-Edge Alternative
(`\eqref{power1}`, Remark A.2)**: for `x ≤ y`, under `IsProductGraphRKHS`, when both
`irgActivePairs V p₀` and `irgActivePairs V p₁` are nonempty and `p₀ ≠ 1 / 2` on active pairs,
`ℙ₁(W₀ < x ∨ W₀ > y) ≥ 1 - Φ((σ₀ y + μ₀ - μ₁) / σ₁) + Φ((σ₀ x + μ₀ - μ₁) / σ₁) - 4 (R₁ / √N)^{1/2}`.
-/
theorem irgPower_twoSided_ge (hH : IsProductGraphRKHS H H_s)
    {p₀ p₁ : Sym2 V → unitInterval}
    (hA₀ : (irgActivePairs V p₀).Nonempty)
    (hasym₀₀ : ∀ s ∈ irgActivePairs V p₀, (p₀ s : ℝ) ≠ 1 / 2)
    (hA₁ : (irgActivePairs V p₁).Nonempty)
    (hasym₀₁ : ∀ s ∈ irgActivePairs V p₁, (p₀ s : ℝ) ≠ 1 / 2)
    {x y : ℝ} (hxy : x ≤ y) :
    let μ₀ := ∫ G, irgGKSSSq H p₀ G ∂(inhomogeneousRandomMeasure V p₀)
    let σ₀ := Real.sqrt (variance (irgGKSSSq H p₀) (inhomogeneousRandomMeasure V p₀))
    let μ₁ := ∫ G, irgGKSSSq H p₀ G ∂(inhomogeneousRandomMeasure V p₁)
    let σ₁ := Real.sqrt (variance (irgGKSSSq H p₀) (inhomogeneousRandomMeasure V p₁))
    let R₁ := irgAltNormalApproxConst H_s p₀ p₁ *
      (((Fintype.card V).choose 2 : ℝ) / (irgActivePairCount V p₁ : ℝ)) ^ 3
    1 - cdf (gaussianReal 0 1) ((σ₀ * y + μ₀ - μ₁) / σ₁) +
        cdf (gaussianReal 0 1) ((σ₀ * x + μ₀ - μ₁) / σ₁) -
        4 * Real.sqrt (R₁ / Real.sqrt ((Fintype.card V).choose 2)) ≤
      (inhomogeneousRandomMeasure V p₁).real
        {G | irgStandardizedGKSSSq H p₀ G < x ∨ y < irgStandardizedGKSSSq H p₀ G} := by
  intro μ₀ σ₀ μ₁ σ₁ R₁
  have hvar₀ : 0 < variance (irgGKSSSq H p₀) (inhomogeneousRandomMeasure V p₀) :=
    variance_irgGKSSSq_alt_pos hH hA₀ hasym₀₀
  have hvar₁ : 0 < variance (irgGKSSSq H p₀) (inhomogeneousRandomMeasure V p₁) :=
    variance_irgGKSSSq_alt_pos hH hA₁ hasym₀₁
  have hσ₀ : 0 < σ₀ := Real.sqrt_pos.mpr hvar₀
  have hσ₁ : 0 < σ₁ := Real.sqrt_pos.mpr hvar₁
  let x' := (σ₀ * x + μ₀ - μ₁) / σ₁
  let y' := (σ₀ * y + μ₀ - μ₁) / σ₁
  have hx'y' : x' ≤ y' :=
    div_le_div_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hxy hσ₀.le]) hσ₁.le
  have _ : IsProbabilityMeasure
      ((inhomogeneousRandomMeasure V p₁).map (irgAltStandardizedGKSSSq H p₀ p₁)) :=
    ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ]; simp⟩
  have hw₁ : TauCeti.wassersteinEDist 1
      ((inhomogeneousRandomMeasure V p₁).map (irgAltStandardizedGKSSSq H p₀ p₁))
      (gaussianReal 0 1) ≤
      ENNReal.ofReal (R₁ / Real.sqrt ((Fintype.card V).choose 2)) := by
    refine (wassersteinEDist_irgAltStandardizedGKSSSq_le hH hA₁ hasym₀₁).trans_eq ?_
    dsimp only [R₁]; congr 1; ring
  have htail := measureReal_lt_or_gt_ge_of_wassersteinEDist_one_le hw₁ hx'y'
  have hset_eq : ((inhomogeneousRandomMeasure V p₁).map
      (irgAltStandardizedGKSSSq H p₀ p₁)).real {u | u < x' ∨ y' < u} =
      (inhomogeneousRandomMeasure V p₁).real
        {G | irgStandardizedGKSSSq H p₀ G < x ∨ y < irgStandardizedGKSSSq H p₀ G} := by
    rw [show {u : ℝ | u < x' ∨ y' < u} = Set.Iio x' ∪ Set.Ioi y' from rfl,
      measureReal_def, Measure.map_apply Measurable.of_discrete
        (measurableSet_Iio.union measurableSet_Ioi), ← measureReal_def]
    congr 1; ext G
    change (irgAltStandardizedGKSSSq H p₀ p₁ G < x' ∨ y' < irgAltStandardizedGKSSSq H p₀ p₁ G) ↔
      (irgStandardizedGKSSSq H p₀ G < x ∨ y < irgStandardizedGKSSSq H p₀ G)
    have hrel : irgGKSSSq H p₀ G = σ₀ * irgStandardizedGKSSSq H p₀ G + μ₀ := by
      dsimp only [σ₀, μ₀]; rw [irgStandardizedGKSSSq_def]
      field_simp [hσ₀.ne']; ring
    have hrel₁ : irgAltStandardizedGKSSSq H p₀ p₁ G =
        (σ₀ * irgStandardizedGKSSSq H p₀ G + μ₀ - μ₁) / σ₁ := by
      dsimp only [σ₁, μ₁]; rw [irgAltStandardizedGKSSSq_def, hrel]
      field_simp [hσ₁.ne']
    rw [hrel₁]; dsimp only [x', y']
    constructor
    · rintro (hlt | hgt)
      · left
        have := (div_lt_div_iff_of_pos_right hσ₁).mp hlt
        exact lt_of_mul_lt_mul_left (by linarith) hσ₀.le
      · right
        have := (div_lt_div_iff_of_pos_right hσ₁).mp hgt
        exact lt_of_mul_lt_mul_left (by linarith) hσ₀.le
    · rintro (hlt | hgt)
      · left; exact (div_lt_div_iff_of_pos_right hσ₁).mpr (by nlinarith)
      · right; exact (div_lt_div_iff_of_pos_right hσ₁).mpr (by nlinarith)
  rwa [← hset_eq]

/-- **Asymptotic Power Lower Bound for Open-Acceptance Level-`α` Calibration (Remark A.2)**: when
`ℙ₀(x < W₀ < y) = 1 - α`, combining `\eqref{power1}` with the null Kolmogorov–Wasserstein bound
yields the explicit level-`α` power lower bound. -/
theorem irgPower_level_alpha_ge (hH : IsProductGraphRKHS H H_s)
    {p₀ p₁ : Sym2 V → unitInterval}
    (hA₀ : (irgActivePairs V p₀).Nonempty)
    (hasym₀₀ : ∀ s ∈ irgActivePairs V p₀, (p₀ s : ℝ) ≠ 1 / 2)
    (hA₁ : (irgActivePairs V p₁).Nonempty)
    (hasym₀₁ : ∀ s ∈ irgActivePairs V p₁, (p₀ s : ℝ) ≠ 1 / 2)
    {x y α : ℝ} (hxy : x ≤ y)
    (hα : (inhomogeneousRandomMeasure V p₀).real
      {G | x < irgStandardizedGKSSSq H p₀ G ∧ irgStandardizedGKSSSq H p₀ G < y} = 1 - α) :
    let μ₀ := ∫ G, irgGKSSSq H p₀ G ∂(inhomogeneousRandomMeasure V p₀)
    let σ₀ := Real.sqrt (variance (irgGKSSSq H p₀) (inhomogeneousRandomMeasure V p₀))
    let μ₁ := ∫ G, irgGKSSSq H p₀ G ∂(inhomogeneousRandomMeasure V p₁)
    let σ₁ := Real.sqrt (variance (irgGKSSSq H p₀) (inhomogeneousRandomMeasure V p₁))
    let R₀ := irgNormalApproxConst H_s p₀ *
      (((Fintype.card V).choose 2 : ℝ) / (irgActivePairCount V p₀ : ℝ)) ^ 3
    let R₁ := irgAltNormalApproxConst H_s p₀ p₁ *
      (((Fintype.card V).choose 2 : ℝ) / (irgActivePairCount V p₁ : ℝ)) ^ 3
    α + cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) ((σ₀ * y + μ₀ - μ₁) / σ₁) +
        cdf (gaussianReal 0 1) ((σ₀ * x + μ₀ - μ₁) / σ₁) - cdf (gaussianReal 0 1) x -
        4 * Real.sqrt (R₀ / Real.sqrt ((Fintype.card V).choose 2)) -
        4 * Real.sqrt (R₁ / Real.sqrt ((Fintype.card V).choose 2)) ≤
      (inhomogeneousRandomMeasure V p₁).real
        {G | irgStandardizedGKSSSq H p₀ G < x ∨ y < irgStandardizedGKSSSq H p₀ G} := by
  intro μ₀ σ₀ μ₁ σ₁ R₀ R₁
  have hp1 := irgPower_twoSided_ge hH hA₀ hasym₀₀ hA₁ hasym₀₁ hxy
  dsimp only at hp1
  set ν₀ := (inhomogeneousRandomMeasure V p₀).map (irgStandardizedGKSSSq H p₀)
  have _ : IsProbabilityMeasure ν₀ :=
    ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ]; simp⟩
  set δ₀ := R₀ / Real.sqrt ((Fintype.card V).choose 2)
  have hw₀ : TauCeti.wassersteinEDist 1 ν₀ (gaussianReal 0 1) ≤ ENNReal.ofReal δ₀ := by
    refine (wassersteinEDist_irgStandardizedGKSSSq_le hH hA₀ hasym₀₀).trans_eq ?_
    dsimp only [δ₀, R₀]; congr 1; ring
  have hw₀_fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw₀
  have hsqrt_le : Real.sqrt ((TauCeti.wassersteinEDist 1 ν₀ (gaussianReal 0 1)).toReal) ≤
      Real.sqrt δ₀ := by
    rcases le_or_gt δ₀ 0 with hδ | hδ
    · have hw0 : TauCeti.wassersteinEDist 1 ν₀ (gaussianReal 0 1) = 0 :=
        nonpos_iff_eq_zero.mp (hw₀.trans_eq (ENNReal.ofReal_eq_zero.mpr hδ))
      rw [hw0, ENNReal.toReal_zero, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos hδ]
    · exact Real.sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal hδ.le hw₀)
  have hIoo_eq : ν₀.real (Set.Ioo x y) = 1 - α := by
    rw [measureReal_def, Measure.map_apply Measurable.of_discrete measurableSet_Ioo,
      ← measureReal_def]
    exact hα
  have hnull_err : 1 - α - (cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) x) ≥
      -4 * Real.sqrt δ₀ := by
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp only [Set.Ioo_self, measureReal_empty] at hIoo_eq
      have h0 : 0 ≤ 4 * Real.sqrt δ₀ := by positivity
      linarith
    · have hunion : Set.Iic x ∪ Set.Ioo x y = Set.Iio y := by
        ext u; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioo, Set.mem_Iio]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ lt_of_le_of_lt h1 hlt) (fun h2 ↦ h2.2),
          fun hy ↦ by
            by_cases hux : u ≤ x
            · exact Or.inl hux
            · exact Or.inr ⟨lt_of_not_ge hux, hy⟩⟩
      have hdisj : Disjoint (Set.Iic x) (Set.Ioo x y) :=
        Set.disjoint_left.mpr fun _ (h1 : _ ≤ x) h2 ↦ not_lt_of_ge h1 h2.1
      have hsum : cdf ν₀ x + ν₀.real (Set.Ioo x y) = ν₀.real (Set.Iio y) := by
        rw [cdf_eq_real, ← measureReal_union hdisj measurableSet_Ioo, hunion]
      have h1 := (abs_le.mp (abs_measureReal_Iio_sub_cdf_gaussianReal_zero_one_le hw₀_fin y)).1
      have h2 := (abs_le.mp (abs_cdf_sub_gaussianReal_zero_one_le_two_mul_sqrt_wasserstein
        hw₀_fin x)).2
      linarith
  linarith

/-- **Asymptotic Power Lower Bound for Exact Closed-Acceptance Level-`α` Calibration**: when
`ℙ₀(x ≤ W₀ ≤ y) = 1 - α` (the exact complement of `{W₀ < x ∨ W₀ > y}`), the same explicit
level-`α` power lower bound holds for all `x ≤ y`. -/
theorem irgPower_level_alpha_closed_ge (hH : IsProductGraphRKHS H H_s)
    {p₀ p₁ : Sym2 V → unitInterval}
    (hA₀ : (irgActivePairs V p₀).Nonempty)
    (hasym₀₀ : ∀ s ∈ irgActivePairs V p₀, (p₀ s : ℝ) ≠ 1 / 2)
    (hA₁ : (irgActivePairs V p₁).Nonempty)
    (hasym₀₁ : ∀ s ∈ irgActivePairs V p₁, (p₀ s : ℝ) ≠ 1 / 2)
    {x y α : ℝ} (hxy : x ≤ y)
    (hα : (inhomogeneousRandomMeasure V p₀).real
      {G | x ≤ irgStandardizedGKSSSq H p₀ G ∧ irgStandardizedGKSSSq H p₀ G ≤ y} = 1 - α) :
    let μ₀ := ∫ G, irgGKSSSq H p₀ G ∂(inhomogeneousRandomMeasure V p₀)
    let σ₀ := Real.sqrt (variance (irgGKSSSq H p₀) (inhomogeneousRandomMeasure V p₀))
    let μ₁ := ∫ G, irgGKSSSq H p₀ G ∂(inhomogeneousRandomMeasure V p₁)
    let σ₁ := Real.sqrt (variance (irgGKSSSq H p₀) (inhomogeneousRandomMeasure V p₁))
    let R₀ := irgNormalApproxConst H_s p₀ *
      (((Fintype.card V).choose 2 : ℝ) / (irgActivePairCount V p₀ : ℝ)) ^ 3
    let R₁ := irgAltNormalApproxConst H_s p₀ p₁ *
      (((Fintype.card V).choose 2 : ℝ) / (irgActivePairCount V p₁ : ℝ)) ^ 3
    α + cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) ((σ₀ * y + μ₀ - μ₁) / σ₁) +
        cdf (gaussianReal 0 1) ((σ₀ * x + μ₀ - μ₁) / σ₁) - cdf (gaussianReal 0 1) x -
        4 * Real.sqrt (R₀ / Real.sqrt ((Fintype.card V).choose 2)) -
        4 * Real.sqrt (R₁ / Real.sqrt ((Fintype.card V).choose 2)) ≤
      (inhomogeneousRandomMeasure V p₁).real
        {G | irgStandardizedGKSSSq H p₀ G < x ∨ y < irgStandardizedGKSSSq H p₀ G} := by
  intro μ₀ σ₀ μ₁ σ₁ R₀ R₁
  have hp1 := irgPower_twoSided_ge hH hA₀ hasym₀₀ hA₁ hasym₀₁ hxy
  dsimp only at hp1
  set ν₀ := (inhomogeneousRandomMeasure V p₀).map (irgStandardizedGKSSSq H p₀)
  have _ : IsProbabilityMeasure ν₀ :=
    ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ]; simp⟩
  set δ₀ := R₀ / Real.sqrt ((Fintype.card V).choose 2)
  have hw₀ : TauCeti.wassersteinEDist 1 ν₀ (gaussianReal 0 1) ≤ ENNReal.ofReal δ₀ := by
    refine (wassersteinEDist_irgStandardizedGKSSSq_le hH hA₀ hasym₀₀).trans_eq ?_
    dsimp only [δ₀, R₀]; congr 1; ring
  have hw₀_fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw₀
  have hsqrt_le : Real.sqrt ((TauCeti.wassersteinEDist 1 ν₀ (gaussianReal 0 1)).toReal) ≤
      Real.sqrt δ₀ := by
    rcases le_or_gt δ₀ 0 with hδ | hδ
    · have hw0 : TauCeti.wassersteinEDist 1 ν₀ (gaussianReal 0 1) = 0 :=
        nonpos_iff_eq_zero.mp (hw₀.trans_eq (ENNReal.ofReal_eq_zero.mpr hδ))
      rw [hw0, ENNReal.toReal_zero, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos hδ]
    · exact Real.sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal hδ.le hw₀)
  have hIcc_eq : ν₀.real (Set.Icc x y) = 1 - α := by
    rw [measureReal_def, Measure.map_apply Measurable.of_discrete measurableSet_Icc,
      ← measureReal_def]
    exact hα
  have hunion : Set.Iio x ∪ Set.Icc x y = Set.Iic y := by
    ext u; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Iic]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ le_trans h1.le hxy) (fun h2 ↦ h2.2),
      fun hy ↦ by
        by_cases hux : u < x
        · exact Or.inl hux
        · exact Or.inr ⟨le_of_not_gt hux, hy⟩⟩
  have hdisj : Disjoint (Set.Iio x) (Set.Icc x y) :=
    Set.disjoint_left.mpr fun _ (h1 : _ < x) h2 ↦ not_lt_of_ge h2.1 h1
  have hsum : ν₀.real (Set.Iio x) + ν₀.real (Set.Icc x y) = cdf ν₀ y := by
    rw [cdf_eq_real, ← measureReal_union hdisj measurableSet_Icc, hunion]
  have h1 := (abs_le.mp (abs_cdf_sub_gaussianReal_zero_one_le_two_mul_sqrt_wasserstein
    hw₀_fin y)).1
  have h2 := (abs_le.mp (abs_measureReal_Iio_sub_cdf_gaussianReal_zero_one_le hw₀_fin x)).2
  linarith

end PowerBounds

/-! ### 2. Concrete Intended-Domain Gaussian-Kernel Witness -/

section ConcreteWitness

/-- Joint intended-domain witness on `GaussianGraphRKHS (Fin n) 1` (`n ≥ 3`) with null model
`p₀ ≡ 1 / 4` and independent-edge alternative `p₁ ≡ 3 / 4`, simultaneously instantiating
`IsProductGraphRKHS`, active-pair nonemptiness, asymmetry, positive null and alternative variances,
Theorem 5.2's `1`-Wasserstein bound, and Remark A.2's two-sided power bound `\eqref{power1}`. -/
theorem gaussianGraphRKHS_normalApprox_and_power_witness {n : ℕ} (hn : 3 ≤ n)
    {x y : ℝ} (hxy : x ≤ y) :
    let p₀ : Sym2 (Fin n) → unitInterval := fun _ ↦ ⟨1 / 4, by norm_num, by norm_num⟩
    let p₁ : Sym2 (Fin n) → unitInterval := fun _ ↦ ⟨3 / 4, by norm_num, by norm_num⟩
    let H := GaussianGraphRKHS (Fin n) 1
    let H_s : Sym2 (Fin n) → Type := fun _ ↦ GaussianSiteRKHS 1
    IsProductGraphRKHS H H_s ∧
      0 < variance (irgGKSSSq H p₀) (inhomogeneousRandomMeasure (Fin n) p₀) ∧
      0 < variance (irgGKSSSq H p₀) (inhomogeneousRandomMeasure (Fin n) p₁) ∧
      TauCeti.wassersteinEDist 1
          ((inhomogeneousRandomMeasure (Fin n) p₀).map (irgStandardizedGKSSSq H p₀))
          (gaussianReal 0 1) ≤
        ENNReal.ofReal
          ((irgNormalApproxConst H_s p₀ / Real.sqrt ((Fintype.card (Fin n)).choose 2)) *
            (((Fintype.card (Fin n)).choose 2 : ℝ) /
              (irgActivePairCount (Fin n) p₀ : ℝ)) ^ 3) ∧
      1 - cdf (gaussianReal 0 1)
            (((Real.sqrt (variance (irgGKSSSq H p₀) (inhomogeneousRandomMeasure (Fin n) p₀))) * y +
              (∫ G, irgGKSSSq H p₀ G ∂(inhomogeneousRandomMeasure (Fin n) p₀)) -
              (∫ G, irgGKSSSq H p₀ G ∂(inhomogeneousRandomMeasure (Fin n) p₁))) /
              Real.sqrt (variance (irgGKSSSq H p₀) (inhomogeneousRandomMeasure (Fin n) p₁))) +
          cdf (gaussianReal 0 1)
            (((Real.sqrt (variance (irgGKSSSq H p₀) (inhomogeneousRandomMeasure (Fin n) p₀))) * x +
              (∫ G, irgGKSSSq H p₀ G ∂(inhomogeneousRandomMeasure (Fin n) p₀)) -
              (∫ G, irgGKSSSq H p₀ G ∂(inhomogeneousRandomMeasure (Fin n) p₁))) /
              Real.sqrt (variance (irgGKSSSq H p₀) (inhomogeneousRandomMeasure (Fin n) p₁))) -
          4 * Real.sqrt
            ((irgAltNormalApproxConst H_s p₀ p₁ *
                (((Fintype.card (Fin n)).choose 2 : ℝ) /
                  (irgActivePairCount (Fin n) p₁ : ℝ)) ^ 3) /
              Real.sqrt ((Fintype.card (Fin n)).choose 2)) ≤
        (inhomogeneousRandomMeasure (Fin n) p₁).real
          {G | irgStandardizedGKSSSq H p₀ G < x ∨ y < irgStandardizedGKSSSq H p₀ G} := by
  intro p₀ p₁ H H_s
  have hH : IsProductGraphRKHS H H_s :=
    isProductGraphRKHS_gaussianGraphRKHS (Fin n) (σ := 1) one_ne_zero
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have huv : s(u, v) ∈ nonDiagSym2Finset (Fin n) := by
    rw [mem_nonDiagSym2Finset_iff, Sym2.mk_isDiag_iff]
    intro heq
    have := congrArg Fin.val heq
    simp [u, v] at this
  have hA₀ : (irgActivePairs (Fin n) p₀).Nonempty :=
    ⟨s(u, v), mem_irgActivePairs_iff.mpr ⟨huv, by norm_num [p₀], by norm_num [p₀]⟩⟩
  have hA₁ : (irgActivePairs (Fin n) p₁).Nonempty :=
    ⟨s(u, v), mem_irgActivePairs_iff.mpr ⟨huv, by norm_num [p₁], by norm_num [p₁]⟩⟩
  have hasym₀₀ : ∀ s ∈ irgActivePairs (Fin n) p₀, (p₀ s : ℝ) ≠ 1 / 2 := fun _ _ ↦ by norm_num [p₀]
  have hasym₀₁ : ∀ s ∈ irgActivePairs (Fin n) p₁, (p₀ s : ℝ) ≠ 1 / 2 := fun _ _ ↦ by norm_num [p₀]
  exact ⟨hH, variance_irgGKSSSq_alt_pos hH hA₀ hasym₀₀,
    variance_irgGKSSSq_alt_pos hH hA₁ hasym₀₁,
    wassersteinEDist_irgStandardizedGKSSSq_le hH hA₀ hasym₀₀,
    irgPower_twoSided_ge hH hA₀ hasym₀₀ hA₁ hasym₀₁ hxy⟩

end ConcreteWitness

end Papers.arxiv_2505_21580
