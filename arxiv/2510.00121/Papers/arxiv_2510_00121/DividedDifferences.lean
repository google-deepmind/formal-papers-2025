module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curt Healey, "On a comprehensive review of
   a proof of Löwner's theorem", arXiv:2510.00121, https://arxiv.org/abs/2510.00121v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Curt Healey,
"On a comprehensive review of a proof of Löwner's theorem",
arXiv:2510.00121 (v2), https://arxiv.org/abs/2510.00121v2.
Original paper copyright (c) 2025 Curt Healey, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2510_00121.Defs

import PaperLib.Analysis.Matrix.HadamardProduct
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Divided Differences, Hermite–Genocchi Integral Formulas, and Entrywise Matrix Calculus

First part of Section 3.2 ("The Chain Rule and Divided Differences") of Curt Healey's review of
Löwner's theorem (`arXiv:2510.00121v2`), establishing Hermite–Genocchi integral representations,
joint continuity, full `S₃` permutation symmetry, and repeated-node limits for first and second
divided differences, together with entrywise matrix differentiation, positive semidefiniteness of
the Schur (Hadamard) product, unitary spectral conjugation, and monomial divided-difference
identities.

## Main declarations

* `OperatorMonotone.firstDividedDiff_eq_integral`, `OperatorMonotone.continuousOn_firstDividedDiff`,
  `OperatorMonotone.deriv_loewnerTransform_eq_integral`,
  `OperatorMonotone.contDiffOn_one_loewnerTransform`: integral representations, joint continuity,
  and `C¹` regularity of first divided differences and `L_{t₁} f`.
* `OperatorMonotone.secondDividedDiff_eq_double_integral`,
  `OperatorMonotone.continuousOn_secondDividedDiff`,
  `OperatorMonotone.secondDividedDiff_eq_sum_of_pairwise_ne`,
  `OperatorMonotone.secondDividedDiff_comm_left`, `OperatorMonotone.secondDividedDiff_comm_right`,
  `OperatorMonotone.secondDividedDiff_rotate`, `OperatorMonotone.tendsto_secondDividedDiff_right`,
  `OperatorMonotone.tendsto_iterated_secondDividedDiff_self`: Hermite–Genocchi double-integral
  formula, distinct-node partial-fraction identity, full `S₃` symmetry, and repeated-node limits.
* `OperatorMonotone.deriv_matrix_apply`, `OperatorMonotone.posSemidef_hadamard`,
  `OperatorMonotone.hasDerivAt_matrix_mul`, `OperatorMonotone.firstDividedDiff_pow_eq_sum`,
  `OperatorMonotone.secondDividedDiff_pow_eq_sum`: entrywise matrix differentiation, Schur product
  positivity, and monomial divided-difference expansions.

## Source correspondence

Read against Section 3.2 (`loewner_theorem_review.tex`, lines 613–640 & 780–786,
`arXiv:2510.00121v2`):
* Divided differences and repeated-node limits (lines 615–635,
  `\eqref{second-divided-difference-equation}`):
  `OperatorMonotone.firstDividedDiff_eq_integral`,
  `OperatorMonotone.continuousOn_firstDividedDiff`,
  `OperatorMonotone.contDiffOn_one_loewnerTransform`,
  `OperatorMonotone.secondDividedDiff_eq_double_integral`,
  `OperatorMonotone.tendsto_secondDividedDiff_right`,
  `OperatorMonotone.tendsto_iterated_secondDividedDiff_self`.
* Permutation symmetry of `Δ²f` (lines 780–786):
  `OperatorMonotone.secondDividedDiff_eq_sum_of_pairwise_ne`,
  `OperatorMonotone.secondDividedDiff_comm_left`, `OperatorMonotone.secondDividedDiff_comm_right`,
  `OperatorMonotone.secondDividedDiff_rotate`.
* Matrix calculus clarifications (lines 636–640):
  `OperatorMonotone.deriv_matrix_apply`, `OperatorMonotone.posSemidef_hadamard`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_00121

namespace OperatorMonotone

open Set Filter Matrix Polynomial
open scoped Topology MatrixOrder Matrix.Norms.L2Operator Kronecker ComplexOrder

/-! ### Integral Formulas, Symmetry, Continuity, and Limits for Divided Differences -/

section ScalarDividedDifferences

private lemma convex_combo_mem {U : Set ℝ} (hU : Convex ℝ U) {t₁ t₂ u : ℝ}
    (ht₁ : t₁ ∈ U) (ht₂ : t₂ ∈ U) (hu : u ∈ Icc (0 : ℝ) 1) :
    (1 - u) * t₁ + u * t₂ ∈ U :=
  hU ht₁ ht₂ (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)

/-- A 2-simplex combination `(1 - u) * t₁ + (u - v) * t₂ + v * t₃` with `0 ≤ v ≤ u ≤ 1` stays in
any convex set `U ⊆ ℝ`. -/
theorem simplex_uv_mem {U : Set ℝ} (hU : Convex ℝ U) {t₁ t₂ t₃ u v : ℝ}
    (ht₁ : t₁ ∈ U) (ht₂ : t₂ ∈ U) (ht₃ : t₃ ∈ U)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hvu : v ≤ u) :
    (1 - u) * t₁ + (u - v) * t₂ + v * t₃ ∈ U := by
  rcases eq_or_lt_of_le hu0 with rfl | hupos
  · have hvz : v = 0 := le_antisymm hvu hv0
    subst hvz
    simpa using ht₁
  · have hw : v / u ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hv0 hu0, (div_le_one hupos).mpr hvu⟩
    have h23 : (1 - v / u) * t₂ + (v / u) * t₃ ∈ U := convex_combo_mem hU ht₂ ht₃ hw
    have h123 : (1 - u) * t₁ + u * ((1 - v / u) * t₂ + (v / u) * t₃) ∈ U :=
      convex_combo_mem hU ht₁ h23 ⟨hu0, hu1⟩
    have huv : u * (v / u) = v := mul_div_cancel₀ v hupos.ne'
    have heq : (1 - u) * t₁ + (u - v) * t₂ + v * t₃ =
        (1 - u) * t₁ + u * ((1 - v / u) * t₂ + (v / u) * t₃) := by
      calc
        (1 - u) * t₁ + (u - v) * t₂ + v * t₃
          = (1 - u) * t₁ + (u - u * (v / u)) * t₂ + (u * (v / u)) * t₃ := by rw [huv]
        _ = (1 - u) * t₁ + u * ((1 - v / u) * t₂ + (v / u) * t₃) := by ring
    rwa [heq]

private lemma hasDerivAt_affine_right (a b u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - s) * a + s * b) (b - a) u := by
  have h1 : HasDerivAt (fun s : ℝ ↦ a + s * (b - a)) (b - a) u := by
    simpa using ((hasDerivAt_id u).mul_const (b - a)).const_add a
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by dsimp only; ring)

/-- Integral representation of the first divided difference `Δf(t₁, t₂)` of a `C¹` function `f` on
an open convex set `U ⊆ ℝ`. -/
theorem firstDividedDiff_eq_integral {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f U) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ U) (ht₂ : t₂ ∈ U) :
    firstDividedDiff f t₁ t₂ = ∫ u in (0 : ℝ)..1, deriv f ((1 - u) * t₁ + u * t₂) := by
  by_cases h : t₁ = t₂
  · subst h
    have hsimp : ∀ u : ℝ, (1 - u) * t₁ + u * t₁ = t₁ := fun u ↦ by ring
    simp [firstDividedDiff_self, hsimp]
  · rw [firstDividedDiff_of_ne f h]
    have hsub : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hf' : ContinuousOn (deriv f) U := hf.continuousOn_deriv_of_isOpen hU_open le_rfl
    have haff : Continuous fun u : ℝ ↦ (1 - u) * t₁ + u * t₂ := by fun_prop
    have hint : IntervalIntegrable (fun u ↦ deriv f ((1 - u) * t₁ + u * t₂))
        MeasureTheory.volume 0 1 :=
      (hf'.comp haff.continuousOn fun u hu ↦
        convex_combo_mem hU_conv ht₁ ht₂ hu).intervalIntegrable_of_Icc zero_le_one
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ f ((1 - s) * t₁ + s * t₂))
          (deriv f ((1 - u) * t₁ + u * t₂) * (t₂ - t₁)) u := by
      intro u hu
      rw [uIcc_of_le zero_le_one] at hu
      have hxU : (1 - u) * t₁ + u * t₂ ∈ U := convex_combo_mem hU_conv ht₁ ht₂ hu
      have hdf : DifferentiableAt ℝ f ((1 - u) * t₁ + u * t₂) :=
        (hf.differentiableOn one_ne_zero _ hxU).differentiableAt (hU_open.mem_nhds hxU)
      exact hdf.hasDerivAt.comp u (hasDerivAt_affine_right t₁ t₂ u)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint.mul_const (t₂ - t₁))
    simp only [sub_self, zero_mul, one_mul, sub_zero, zero_add, add_zero] at hftc
    rw [intervalIntegral.integral_mul_const] at hftc
    exact (div_eq_iff hsub).mpr hftc.symm

/-- Joint continuity of `(t₁, t₂) ↦ firstDividedDiff f t₁ t₂` on `U ×ˢ U` for `f` continuously
differentiable on an open convex set `U ⊆ ℝ`. -/
theorem continuousOn_firstDividedDiff {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f U) :
    ContinuousOn (fun p : ℝ × ℝ ↦ firstDividedDiff f p.1 p.2) (U ×ˢ U) := by
  have hf' : ContinuousOn (deriv f) U := hf.continuousOn_deriv_of_isOpen hU_open le_rfl
  let F : ℝ × ℝ → ℝ → ℝ := fun p u ↦ deriv f ((1 - u) * p.1 + u * p.2)
  have hmap : Continuous fun q : (ℝ × ℝ) × ℝ ↦ (1 - q.2) * q.1.1 + q.2 * q.1.2 := by fun_prop
  have hF_cont : ContinuousOn F.uncurry ((U ×ˢ U) ×ˢ uIcc (0 : ℝ) 1) := by
    refine hf'.comp hmap.continuousOn ?_
    rintro ⟨⟨t₁, t₂⟩, u⟩ ⟨⟨ht₁, ht₂⟩, hu⟩
    rw [uIcc_of_le zero_le_one] at hu
    exact convex_combo_mem hU_conv ht₁ ht₂ hu
  have hparam : ContDiffOn ℝ 0 (fun p : ℝ × ℝ ↦ ∫ u in (0 : ℝ)..1, F p u) (U ×ˢ U) :=
    (contDiffOn_zero.mpr hF_cont).parametric_intervalIntegral
      (μ := MeasureTheory.volume) (hU_open.prod hU_open)
  refine (contDiffOn_zero.mp hparam).congr ?_
  rintro ⟨t₁, t₂⟩ ⟨ht₁, ht₂⟩
  exact firstDividedDiff_eq_integral hU_open hU_conv hf ht₁ ht₂

/-- Continuous differentiability of `loewnerTransform f t₁` on an open convex set `U ⊆ ℝ` when
`f` is twice continuously differentiable on `U` and `t₁ ∈ U`. -/
theorem contDiffOn_one_loewnerTransform {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) {t₁ : ℝ} (ht₁ : t₁ ∈ U) :
    ContDiffOn ℝ 1 (loewnerTransform f t₁) U := by
  have hf1 : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU_open (by norm_num)
  let F : ℝ → ℝ → ℝ := fun s u ↦ deriv f ((1 - u) * t₁ + u * s)
  have hmap : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (1 - q.2) * t₁ + q.2 * q.1) := by fun_prop
  have hF_cd : ContDiffOn ℝ 1 F.uncurry (U ×ˢ uIcc (0 : ℝ) 1) := by
    refine hf1.comp hmap.contDiffOn ?_
    rintro ⟨s, u⟩ ⟨hs, hu⟩
    rw [uIcc_of_le zero_le_one] at hu
    exact convex_combo_mem hU_conv ht₁ hs hu
  refine (hF_cd.parametric_intervalIntegral (μ := MeasureTheory.volume) hU_open).congr fun s hs ↦ ?_
  rw [loewnerTransform_eq_firstDividedDiff,
    firstDividedDiff_eq_integral hU_open hU_conv (hf.of_le (by norm_num)) ht₁ hs]

/-- Integral formula for `deriv (loewnerTransform f t₁) t` when `f` is twice continuously
differentiable on an open convex set `U ⊆ ℝ`. -/
theorem deriv_loewnerTransform_eq_integral {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) {t₁ t : ℝ} (ht₁ : t₁ ∈ U) (ht : t ∈ U) :
    deriv (loewnerTransform f t₁) t =
      ∫ u in (0 : ℝ)..1, u * deriv (deriv f) ((1 - u) * t₁ + u * t) := by
  have hf1 : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU_open (by norm_num)
  have hf2 : ContinuousOn (deriv (deriv f)) U := hf1.continuousOn_deriv_of_isOpen hU_open le_rfl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open t ht
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hδ_lt : δ < ε := half_lt_self hε
  let K : Set ℝ := Icc (t - δ) (t + δ)
  have htK : t ∈ K := ⟨by linarith, by linarith⟩
  have hK_nhds : K ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hKU : K ⊆ U := fun s hs ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let F : ℝ → ℝ → ℝ := fun s u ↦ deriv f ((1 - u) * t₁ + u * s)
  let F' : ℝ → ℝ → ℝ := fun s u ↦ u * deriv (deriv f) ((1 - u) * t₁ + u * s)
  have hmap : Continuous fun q : ℝ × ℝ ↦ (1 - q.2) * t₁ + q.2 * q.1 := by fun_prop
  have hF'_cont : ContinuousOn F'.uncurry (K ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_snd.mul (hf2.comp hmap.continuousOn fun q hq ↦
      convex_combo_mem hU_conv ht₁ (hKU hq.1) hq.2)
  obtain ⟨C, hC⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    hF'_cont.norm).bddAbove
  have hF_cont : ∀ s ∈ U, ContinuousOn (F s) (Icc (0 : ℝ) 1) := by
    intro s hs
    have hmap_s : Continuous fun u : ℝ ↦ (1 - u) * t₁ + u * s := by fun_prop
    exact hf1.continuousOn.comp hmap_s.continuousOn fun u hu ↦ convex_combo_mem hU_conv ht₁ hs hu
  have hslice : Continuous fun u : ℝ ↦ (t, u) := by fun_prop
  have hF'_t_cont : ContinuousOn (F' t) (Icc (0 : ℝ) 1) :=
    hF'_cont.comp hslice.continuousOn fun u hu ↦ ⟨htK, hu⟩
  have huIoc_sub : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]
    exact Ioc_subset_Icc_self
  have hdom := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1) (bound := fun _ ↦ C) hK_nhds
    (by
      filter_upwards [hU_open.mem_nhds ht] with s hs
      exact ((hF_cont s hs).aestronglyMeasurable measurableSet_Icc).mono_set huIoc_sub)
    ((hF_cont t ht).intervalIntegrable_of_Icc zero_le_one)
    ((hF'_t_cont.aestronglyMeasurable measurableSet_Icc).mono_set huIoc_sub)
    (Eventually.of_forall fun u hu s hs ↦ hC ⟨(s, u), ⟨hs, huIoc_sub hu⟩, rfl⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun u hu s hs ↦ by
      have hxU : (1 - u) * t₁ + u * s ∈ U :=
        convex_combo_mem hU_conv ht₁ (hKU hs) (huIoc_sub hu)
      have hdf1 : DifferentiableAt ℝ (deriv f) ((1 - u) * t₁ + u * s) :=
        (hf1.differentiableOn one_ne_zero _ hxU).differentiableAt (hU_open.mem_nhds hxU)
      have haff : HasDerivAt (fun r : ℝ ↦ (1 - u) * t₁ + u * r) u s := by
        simpa using ((hasDerivAt_id s).const_mul u).const_add ((1 - u) * t₁)
      exact (hdf1.hasDerivAt.comp s haff).congr_deriv (mul_comm _ _))).2
  have heq : loewnerTransform f t₁ =ᶠ[𝓝 t] fun s ↦ ∫ u in (0 : ℝ)..1, F s u := by
    filter_upwards [hU_open.mem_nhds ht] with s hs
    rw [loewnerTransform_eq_firstDividedDiff,
      firstDividedDiff_eq_integral hU_open hU_conv (hf.of_le (by norm_num)) ht₁ hs]
  exact (hdom.congr_of_eventuallyEq heq).deriv

/-- Left-anchored identity `Δ²f(t₁, t₂, t₃) = Δ(L_{t₁} f)(t₂, t₃)` for a `C²` function `f` on an
open convex set `U ⊆ ℝ`, holding across all distinct and confluent node configurations. -/
theorem secondDividedDiff_eq_firstDividedDiff_loewnerTransform_left
    {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) {t₁ t₂ t₃ : ℝ}
    (ht₁ : t₁ ∈ U) (ht₂ : t₂ ∈ U) (ht₃ : t₃ ∈ U) :
    secondDividedDiff f t₁ t₂ t₃ = firstDividedDiff (loewnerTransform f t₁) t₂ t₃ := by
  by_cases h23 : t₂ = t₃
  · subst h23
    rw [firstDividedDiff_self]
    by_cases h12 : t₁ = t₂
    · subst h12
      rw [secondDividedDiff_self, deriv_loewnerTransform_eq_integral hU_open hU_conv hf ht₁ ht₁]
      have hsimp : ∀ u : ℝ, (1 - u) * t₁ + u * t₁ = t₁ := fun u ↦ by ring
      simp_rw [hsimp]
      rw [intervalIntegral.integral_mul_const]
      have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) u u := fun u _ ↦
        ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by norm_num)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 1)]
      ring
    · rw [secondDividedDiff_eq_right_of_ne f h12]
      have hne21 : t₂ ≠ t₁ := Ne.symm h12
      have hopen : IsOpen (U \ {t₁}) := hU_open.sdiff isClosed_singleton
      have heq : loewnerTransform f t₁ =ᶠ[𝓝 t₂] fun s ↦ (f s - f t₁) / (s - t₁) := by
        filter_upwards [hopen.mem_nhds ⟨ht₂, hne21⟩] with s hs
        exact loewnerTransform_of_ne f hs.2
      have hdf : DifferentiableAt ℝ f t₂ :=
        (hf.differentiableOn (by norm_num) _ ht₂).differentiableAt (hU_open.mem_nhds ht₂)
      have hd_quot : HasDerivAt (fun s ↦ (f s - f t₁) / (s - t₁))
          ((deriv f t₂ * (t₂ - t₁) - (f t₂ - f t₁) * 1) / (t₂ - t₁) ^ 2) t₂ :=
        (hdf.hasDerivAt.sub_const (f t₁)).div ((hasDerivAt_id t₂).sub_const t₁)
          (sub_ne_zero.mpr hne21)
      rw [(hd_quot.congr_of_eventuallyEq heq).deriv, firstDividedDiff_of_ne f h12]
      have hsub : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr hne21
      field_simp [hsub]
  · rw [secondDividedDiff_of_ne f t₁ h23, firstDividedDiff_of_ne _ h23,
      loewnerTransform_eq_firstDividedDiff, loewnerTransform_eq_firstDividedDiff,
      firstDividedDiff_comm f t₃ t₁, firstDividedDiff_comm f t₂ t₁]

/-- Hermite–Genocchi double-integral formula for the second divided difference `Δ²f(t₁, t₂, t₃)`
of a `C²` function `f` on an open convex set `U ⊆ ℝ`. -/
theorem secondDividedDiff_eq_double_integral {U : Set ℝ} (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) {t₁ t₂ t₃ : ℝ}
    (ht₁ : t₁ ∈ U) (ht₂ : t₂ ∈ U) (ht₃ : t₃ ∈ U) :
    secondDividedDiff f t₁ t₂ t₃ =
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..u,
        deriv (deriv f) ((1 - u) * t₁ + (u - v) * t₂ + v * t₃) := by
  have hf1 : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU_open (by norm_num)
  have hf2 : ContinuousOn (deriv (deriv f)) U := hf1.continuousOn_deriv_of_isOpen hU_open le_rfl
  by_cases h23 : t₂ = t₃
  · subst h23
    rw [secondDividedDiff_eq_firstDividedDiff_loewnerTransform_left hU_open hU_conv hf
      ht₁ ht₂ ht₂, firstDividedDiff_self,
      deriv_loewnerTransform_eq_integral hU_open hU_conv hf ht₁ ht₂]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hsimp : ∀ v : ℝ, (1 - u) * t₁ + (u - v) * t₂ + v * t₂ = (1 - u) * t₁ + u * t₂ :=
      fun _ ↦ by ring
    simp [hsimp]
  · rw [secondDividedDiff_of_ne f t₁ h23, firstDividedDiff_comm f t₃ t₁,
      firstDividedDiff_comm f t₂ t₁,
      firstDividedDiff_eq_integral hU_open hU_conv (hf.of_le (by norm_num)) ht₁ ht₃,
      firstDividedDiff_eq_integral hU_open hU_conv (hf.of_le (by norm_num)) ht₁ ht₂]
    have hsub : t₃ - t₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm h23)
    have hmap13 : Continuous fun u : ℝ ↦ (1 - u) * t₁ + u * t₃ := by fun_prop
    have hmap12 : Continuous fun u : ℝ ↦ (1 - u) * t₁ + u * t₂ := by fun_prop
    have hint13 : IntervalIntegrable (fun u ↦ deriv f ((1 - u) * t₁ + u * t₃))
        MeasureTheory.volume 0 1 :=
      (hf1.continuousOn.comp hmap13.continuousOn fun u hu ↦
        convex_combo_mem hU_conv ht₁ ht₃ hu).intervalIntegrable_of_Icc zero_le_one
    have hint12 : IntervalIntegrable (fun u ↦ deriv f ((1 - u) * t₁ + u * t₂))
        MeasureTheory.volume 0 1 :=
      (hf1.continuousOn.comp hmap12.continuousOn fun u hu ↦
        convex_combo_mem hU_conv ht₁ ht₂ hu).intervalIntegrable_of_Icc zero_le_one
    rw [← intervalIntegral.integral_sub hint13 hint12, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu
    have hmap_v : Continuous fun v : ℝ ↦ (1 - u) * t₁ + (u - v) * t₂ + v * t₃ := by fun_prop
    have hinner_int : IntervalIntegrable
        (fun v ↦ deriv (deriv f) ((1 - u) * t₁ + (u - v) * t₂ + v * t₃))
        MeasureTheory.volume 0 u :=
      (hf2.comp hmap_v.continuousOn fun v (hv : v ∈ Icc (0 : ℝ) u) ↦
        simplex_uv_mem hU_conv ht₁ ht₂ ht₃ hu.1 hu.2 hv.1 hv.2).intervalIntegrable_of_Icc hu.1
    have hderiv : ∀ v ∈ uIcc (0 : ℝ) u,
        HasDerivAt (fun w ↦ deriv f ((1 - u) * t₁ + (u - w) * t₂ + w * t₃))
          (deriv (deriv f) ((1 - u) * t₁ + (u - v) * t₂ + v * t₃) * (t₃ - t₂)) v := by
      intro v hv
      rw [uIcc_of_le hu.1] at hv
      have hxU : (1 - u) * t₁ + (u - v) * t₂ + v * t₃ ∈ U :=
        simplex_uv_mem hU_conv ht₁ ht₂ ht₃ hu.1 hu.2 hv.1 hv.2
      have hdf1 : DifferentiableAt ℝ (deriv f) ((1 - u) * t₁ + (u - v) * t₂ + v * t₃) :=
        (hf1.differentiableOn one_ne_zero _ hxU).differentiableAt (hU_open.mem_nhds hxU)
      have haff1 : HasDerivAt (fun w : ℝ ↦ ((1 - u) * t₁ + u * t₂) + w * (t₃ - t₂))
          (t₃ - t₂) v := by
        simpa using ((hasDerivAt_id v).mul_const (t₃ - t₂)).const_add ((1 - u) * t₁ + u * t₂)
      have haff : HasDerivAt (fun w : ℝ ↦ (1 - u) * t₁ + (u - w) * t₂ + w * t₃) (t₃ - t₂) v :=
        haff1.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by dsimp only; ring)
      exact hdf1.hasDerivAt.comp v haff
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hinner_int.mul_const (t₃ - t₂))
    rw [intervalIntegral.integral_mul_const] at hftc
    have htop : (1 - u) * t₁ + (u - u) * t₂ + u * t₃ = (1 - u) * t₁ + u * t₃ := by ring
    have hbot : (1 - u) * t₁ + (u - 0) * t₂ + 0 * t₃ = (1 - u) * t₁ + u * t₂ := by ring
    rw [htop, hbot] at hftc
    exact (div_eq_iff hsub).mpr hftc.symm

/-- Joint continuity of `(t₁, t₂, t₃) ↦ secondDividedDiff f t₁ t₂ t₃` on `U ×ˢ U ×ˢ U` when `f`
is twice continuously differentiable on an open convex set `U ⊆ ℝ`. -/
theorem continuousOn_secondDividedDiff {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ secondDividedDiff f p.1 p.2.1 p.2.2)
      (U ×ˢ U ×ˢ U) := by
  have hf2 : ContinuousOn (deriv (deriv f)) U :=
    (hf.deriv_of_isOpen hU_open (by norm_num)).continuousOn_deriv_of_isOpen hU_open le_rfl
  let Φ₁ : ℝ × ℝ → ℝ → ℝ := fun q w ↦ w * deriv (deriv f) ((1 - w) * q.1 + w * q.2)
  have hmap₁ : Continuous fun r : (ℝ × ℝ) × ℝ ↦ (1 - r.2) * r.1.1 + r.2 * r.1.2 := by fun_prop
  have hΦ₁ : ContinuousOn Φ₁.uncurry ((U ×ˢ U) ×ˢ uIcc (0 : ℝ) 1) := by
    refine continuousOn_snd.mul (hf2.comp hmap₁.continuousOn ?_)
    rintro ⟨⟨t₁, s⟩, w⟩ ⟨⟨ht₁, hs⟩, hw⟩
    rw [uIcc_of_le zero_le_one] at hw
    exact convex_combo_mem hU_conv ht₁ hs hw
  let Ψ : ℝ × ℝ → ℝ := fun q ↦ ∫ w in (0 : ℝ)..1, Φ₁ q w
  have hΨ_cont : ContinuousOn Ψ (U ×ˢ U) :=
    contDiffOn_zero.mp ((contDiffOn_zero.mpr hΦ₁).parametric_intervalIntegral
      (μ := MeasureTheory.volume) (hU_open.prod hU_open))
  let Φ₂ : (ℝ × ℝ × ℝ) → ℝ → ℝ := fun p u ↦ Ψ (p.1, (1 - u) * p.2.1 + u * p.2.2)
  have hmap₂ : Continuous fun r : (ℝ × ℝ × ℝ) × ℝ ↦
      (r.1.1, (1 - r.2) * r.1.2.1 + r.2 * r.1.2.2) := by fun_prop
  have hΦ₂ : ContinuousOn Φ₂.uncurry ((U ×ˢ U ×ˢ U) ×ˢ uIcc (0 : ℝ) 1) := by
    refine hΨ_cont.comp hmap₂.continuousOn ?_
    rintro ⟨⟨t₁, t₂, t₃⟩, u⟩ ⟨⟨ht₁, ht₂, ht₃⟩, hu⟩
    rw [uIcc_of_le zero_le_one] at hu
    exact ⟨ht₁, convex_combo_mem hU_conv ht₂ ht₃ hu⟩
  have hparam : ContDiffOn ℝ 0 (fun p : ℝ × ℝ × ℝ ↦ ∫ u in (0 : ℝ)..1, Φ₂ p u)
      (U ×ˢ U ×ˢ U) :=
    (contDiffOn_zero.mpr hΦ₂).parametric_intervalIntegral (μ := MeasureTheory.volume)
      (hU_open.prod (hU_open.prod hU_open))
  refine (contDiffOn_zero.mp hparam).congr ?_
  rintro ⟨t₁, t₂, t₃⟩ ⟨ht₁, ht₂, ht₃⟩
  dsimp only
  rw [secondDividedDiff_eq_firstDividedDiff_loewnerTransform_left hU_open hU_conv hf ht₁ ht₂ ht₃,
    firstDividedDiff_eq_integral hU_open hU_conv
      (contDiffOn_one_loewnerTransform hU_open hU_conv hf ht₁) ht₂ ht₃]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le zero_le_one] at hu
  exact deriv_loewnerTransform_eq_integral hU_open hU_conv hf ht₁
    (convex_combo_mem hU_conv ht₂ ht₃ hu)

/-- Symmetric partial-fraction expansion of the second divided difference `Δ²f(t₁, t₂, t₃)` at
pairwise distinct nodes `t₁, t₂, t₃ : ℝ` for any function `f : ℝ → ℝ`. -/
theorem secondDividedDiff_eq_sum_of_pairwise_ne (f : ℝ → ℝ) {t₁ t₂ t₃ : ℝ}
    (h12 : t₁ ≠ t₂) (h23 : t₂ ≠ t₃) (h13 : t₁ ≠ t₃) :
    secondDividedDiff f t₁ t₂ t₃ =
      f t₃ / ((t₃ - t₁) * (t₃ - t₂)) + f t₁ / ((t₁ - t₂) * (t₁ - t₃)) +
        f t₂ / ((t₂ - t₁) * (t₂ - t₃)) := by
  rw [secondDividedDiff_of_ne f t₁ h23, firstDividedDiff_of_ne f (Ne.symm h13),
    firstDividedDiff_of_ne f (Ne.symm h12)]
  have s12 : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr h12
  have s21 : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
  have s23 : t₂ - t₃ ≠ 0 := sub_ne_zero.mpr h23
  have s32 : t₃ - t₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm h23)
  have s13 : t₁ - t₃ ≠ 0 := sub_ne_zero.mpr h13
  have s31 : t₃ - t₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h13)
  field_simp
  ring

private lemma eventually_perturbation_pairwise_ne {U : Set ℝ} (hU_open : IsOpen U)
    {t₁ t₂ t₃ : ℝ} (ht₁ : t₁ ∈ U) (ht₂ : t₂ ∈ U) (ht₃ : t₃ ∈ U) :
    ∀ᶠ ε : ℝ in 𝓝[≠] 0,
      (t₁ + ε ∈ U ∧ t₂ + 2 * ε ∈ U ∧ t₃ + 3 * ε ∈ U) ∧
        t₁ + ε ≠ t₂ + 2 * ε ∧ t₂ + 2 * ε ≠ t₃ + 3 * ε ∧ t₁ + ε ≠ t₃ + 3 * ε := by
  have hc1 : Continuous fun ε : ℝ ↦ t₁ + ε := by fun_prop
  have hc2 : Continuous fun ε : ℝ ↦ t₂ + 2 * ε := by fun_prop
  have hc3 : Continuous fun ε : ℝ ↦ t₃ + 3 * ε := by fun_prop
  have h1 : ∀ᶠ ε : ℝ in 𝓝[≠] 0, t₁ + ε ∈ U :=
    ((hc1.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (by simpa using hU_open.mem_nhds ht₁)
  have h2 : ∀ᶠ ε : ℝ in 𝓝[≠] 0, t₂ + 2 * ε ∈ U :=
    ((hc2.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (by simpa using hU_open.mem_nhds ht₂)
  have h3 : ∀ᶠ ε : ℝ in 𝓝[≠] 0, t₃ + 3 * ε ∈ U :=
    ((hc3.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (by simpa using hU_open.mem_nhds ht₃)
  have hne_lin (a b c d : ℝ) (hcd : c ≠ d) :
      ∀ᶠ ε : ℝ in 𝓝[≠] 0, a + c * ε ≠ b + d * ε := by
    by_cases hab : a = b
    · subst hab
      filter_upwards [self_mem_nhdsWithin] with ε hε h_eq
      exact hcd (mul_right_cancel₀ hε (add_left_cancel h_eq))
    · have hcdiff : Continuous fun ε : ℝ ↦ (a + c * ε) - (b + d * ε) := by fun_prop
      have htend : Tendsto (fun ε : ℝ ↦ (a + c * ε) - (b + d * ε)) (𝓝[≠] 0) (𝓝 (a - b)) := by
        simpa using (hcdiff.tendsto 0).mono_left nhdsWithin_le_nhds
      filter_upwards [htend.eventually_ne (sub_ne_zero.mpr hab)] with ε hε
      exact sub_ne_zero.mp hε
  filter_upwards [h1, h2, h3, hne_lin t₁ t₂ 1 2 (by norm_num),
    hne_lin t₂ t₃ 2 3 (by norm_num), hne_lin t₁ t₃ 1 3 (by norm_num)] with
    ε h1' h2' h3' h12 h23 h13
  exact ⟨⟨h1', h2', h3'⟩, by simpa using h12, h23, by simpa using h13⟩

/-- Transposition invariance of `secondDividedDiff` in its first two arguments for a `C²` function
on an open convex set `U ⊆ ℝ`. -/
theorem secondDividedDiff_comm_left {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) {t₁ t₂ t₃ : ℝ}
    (ht₁ : t₁ ∈ U) (ht₂ : t₂ ∈ U) (ht₃ : t₃ ∈ U) :
    secondDividedDiff f t₁ t₂ t₃ = secondDividedDiff f t₂ t₁ t₃ := by
  have hcont := continuousOn_secondDividedDiff hU_open hU_conv hf
  have hV_open : IsOpen (U ×ˢ U ×ˢ U) := hU_open.prod (hU_open.prod hU_open)
  have hL : Tendsto (fun ε : ℝ ↦ secondDividedDiff f (t₁ + ε) (t₂ + 2 * ε) (t₃ + 3 * ε))
      (𝓝[≠] 0) (𝓝 (secondDividedDiff f t₁ t₂ t₃)) := by
    have hca := (hcont (t₁, t₂, t₃) ⟨ht₁, ht₂, ht₃⟩).continuousAt
      (hV_open.mem_nhds ⟨ht₁, ht₂, ht₃⟩)
    have hc : Continuous fun ε : ℝ ↦ (t₁ + ε, t₂ + 2 * ε, t₃ + 3 * ε) := by fun_prop
    have hp : Tendsto (fun ε : ℝ ↦ (t₁ + ε, t₂ + 2 * ε, t₃ + 3 * ε)) (𝓝[≠] 0)
        (𝓝 (t₁, t₂, t₃)) := by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hca.tendsto.comp hp
  have hR : Tendsto (fun ε : ℝ ↦ secondDividedDiff f (t₂ + 2 * ε) (t₁ + ε) (t₃ + 3 * ε))
      (𝓝[≠] 0) (𝓝 (secondDividedDiff f t₂ t₁ t₃)) := by
    have hca := (hcont (t₂, t₁, t₃) ⟨ht₂, ht₁, ht₃⟩).continuousAt
      (hV_open.mem_nhds ⟨ht₂, ht₁, ht₃⟩)
    have hc : Continuous fun ε : ℝ ↦ (t₂ + 2 * ε, t₁ + ε, t₃ + 3 * ε) := by fun_prop
    have hp : Tendsto (fun ε : ℝ ↦ (t₂ + 2 * ε, t₁ + ε, t₃ + 3 * ε)) (𝓝[≠] 0)
        (𝓝 (t₂, t₁, t₃)) := by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hca.tendsto.comp hp
  have heq : (fun ε : ℝ ↦ secondDividedDiff f (t₁ + ε) (t₂ + 2 * ε) (t₃ + 3 * ε)) =ᶠ[𝓝[≠] 0]
      fun ε : ℝ ↦ secondDividedDiff f (t₂ + 2 * ε) (t₁ + ε) (t₃ + 3 * ε) := by
    filter_upwards [eventually_perturbation_pairwise_ne hU_open ht₁ ht₂ ht₃] with
      ε ⟨_, h12, h23, h13⟩
    rw [secondDividedDiff_eq_sum_of_pairwise_ne f h12 h23 h13,
      secondDividedDiff_eq_sum_of_pairwise_ne f (Ne.symm h12) h13 h23]
    ring
  exact tendsto_nhds_unique hL (hR.congr' heq.symm)

/-- Transposition invariance of `secondDividedDiff` in its last two arguments for a `C²` function
on an open convex set `U ⊆ ℝ`. -/
theorem secondDividedDiff_comm_right {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) {t₁ t₂ t₃ : ℝ}
    (ht₁ : t₁ ∈ U) (ht₂ : t₂ ∈ U) (ht₃ : t₃ ∈ U) :
    secondDividedDiff f t₁ t₂ t₃ = secondDividedDiff f t₁ t₃ t₂ := by
  rw [secondDividedDiff_eq_firstDividedDiff_loewnerTransform_left hU_open hU_conv hf ht₁ ht₂ ht₃,
    secondDividedDiff_eq_firstDividedDiff_loewnerTransform_left hU_open hU_conv hf ht₁ ht₃ ht₂,
    firstDividedDiff_comm]

/-- Cyclic permutation invariance of `secondDividedDiff` for a `C²` function on an open convex set
`U ⊆ ℝ`. -/
theorem secondDividedDiff_rotate {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) {t₁ t₂ t₃ : ℝ}
    (ht₁ : t₁ ∈ U) (ht₂ : t₂ ∈ U) (ht₃ : t₃ ∈ U) :
    secondDividedDiff f t₁ t₂ t₃ = secondDividedDiff f t₂ t₃ t₁ := by
  rw [secondDividedDiff_comm_left hU_open hU_conv hf ht₁ ht₂ ht₃,
    secondDividedDiff_comm_right hU_open hU_conv hf ht₂ ht₁ ht₃]

/-- Right-hand repeated-node limit `lim_{t → t₂, t ≠ t₂} Δ²f(t₁, t₂, t) = Δ²f(t₁, t₂, t₂)` for a
`C²` function on an open convex set `U ⊆ ℝ`. -/
theorem tendsto_secondDividedDiff_right {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ U) (ht₂ : t₂ ∈ U) :
    Tendsto (fun t ↦ secondDividedDiff f t₁ t₂ t) (𝓝[≠] t₂)
      (𝓝 (secondDividedDiff f t₁ t₂ t₂)) := by
  have hcont := continuousOn_secondDividedDiff hU_open hU_conv hf
  have hV_open : IsOpen (U ×ˢ U ×ˢ U) := hU_open.prod (hU_open.prod hU_open)
  have hca := (hcont (t₁, t₂, t₂) ⟨ht₁, ht₂, ht₂⟩).continuousAt
    (hV_open.mem_nhds ⟨ht₁, ht₂, ht₂⟩)
  have hp : Continuous fun t : ℝ ↦ (t₁, t₂, t) := by fun_prop
  exact (hca.tendsto.comp (hp.tendsto t₂)).mono_left nhdsWithin_le_nhds

/-- Diagonal and iterated repeated-node limits `lim_{s → t₁} Δ²f(t₁, s, t₁) = Δ²f(t₁, t₁, t₁)` and
`lim_{(s, t) → (t₁, t₁)} Δ²f(t₁, s, t) = Δ²f(t₁, t₁, t₁)` for a `C²` function on an open convex set
`U ⊆ ℝ`. -/
theorem tendsto_iterated_secondDividedDiff_self {U : Set ℝ} (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) {t₁ : ℝ} (ht₁ : t₁ ∈ U) :
    Tendsto (fun s ↦ secondDividedDiff f t₁ s t₁) (𝓝[≠] t₁)
        (𝓝 (secondDividedDiff f t₁ t₁ t₁)) ∧
      Tendsto (fun p : ℝ × ℝ ↦ secondDividedDiff f t₁ p.1 p.2) (𝓝 (t₁, t₁))
        (𝓝 (secondDividedDiff f t₁ t₁ t₁)) := by
  have hcont := continuousOn_secondDividedDiff hU_open hU_conv hf
  have hV_open : IsOpen (U ×ˢ U ×ˢ U) := hU_open.prod (hU_open.prod hU_open)
  have hca := (hcont (t₁, t₁, t₁) ⟨ht₁, ht₁, ht₁⟩).continuousAt
    (hV_open.mem_nhds ⟨ht₁, ht₁, ht₁⟩)
  refine ⟨?_, ?_⟩
  · have hp : Continuous fun s : ℝ ↦ (t₁, s, t₁) := by fun_prop
    exact (hca.tendsto.comp (hp.tendsto t₁)).mono_left nhdsWithin_le_nhds
  · have hp : Continuous fun p : ℝ × ℝ ↦ (t₁, p.1, p.2) := by fun_prop
    exact hca.tendsto.comp (hp.tendsto (t₁, t₁))

end ScalarDividedDifferences

/-! ### Entrywise Matrix Calculus, Spectral Conjugation, and Monomial Divided Differences -/

section MatrixCalculusAndMonomials

private noncomputable def matrixEntryCLM {m n : Type*}
    (i : m) (j : n) : Matrix m n ℂ →L[ℝ] ℂ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_id.matrix_elem i j

private noncomputable def matrixEquivPi (m n : Type*) :
    Matrix m n ℂ ≃L[ℝ] (m → n → ℂ) where
  toFun A i j := A i j
  invFun := Matrix.of
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_id.matrix_elem i j
  continuous_invFun := continuous_id.matrixOf

/-- The derivative of a finite complex matrix-valued curve `γ` is computed entrywise. -/
theorem deriv_matrix_apply {m n : Type*} [Finite m] [Finite n]
    {γ : ℝ → Matrix m n ℂ} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) (i : m) (j : n) :
    deriv γ t i j = deriv (fun s ↦ γ s i j) t := by
  classical
  cases nonempty_fintype m
  cases nonempty_fintype n
  exact (((matrixEntryCLM i j).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).deriv).symm

/-- The Schur (Hadamard) product of two positive semidefinite complex matrices is positive
semidefinite, proved via diagonal selection compression of their Kronecker product. -/
theorem posSemidef_hadamard {n : Type*} [Finite n] {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A ⊙ B).PosSemidef := by
  classical
  cases nonempty_fintype n
  rw [Matrix.hadamard_eq_conjTranspose_diagSelect_mul_kronecker_mul]
  exact (hA.kronecker hB).conjTranspose_mul_mul_same (Matrix.diagSelect ℂ n)

private lemma hasDerivAt_matrix_iff {n : ℕ} {γ : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {A : Matrix (Fin n) (Fin n) ℂ} {t : ℝ} :
    HasDerivAt γ A t ↔ ∀ i j, HasDerivAt (fun s ↦ γ s i j) (A i j) t := by
  let e := matrixEquivPi (Fin n) (Fin n)
  exact ⟨fun h i j ↦ (matrixEntryCLM i j).hasFDerivAt.comp_hasDerivAt t h,
    fun h ↦ e.symm.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ h i j)⟩

/-- Product rule `(γ₁ * γ₂)'(t) = γ₁'(t) * γ₂(t) + γ₁(t) * γ₂'(t)` for differentiable matrix
curves `γ₁, γ₂ : ℝ → Matrix (Fin n) (Fin n) ℂ`. -/
theorem hasDerivAt_matrix_mul {n : ℕ} {γ₁ γ₂ : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    (h₁ : HasDerivAt γ₁ A₁ t) (h₂ : HasDerivAt γ₂ A₂ t) :
    HasDerivAt (fun s ↦ γ₁ s * γ₂ s) (A₁ * γ₂ t + γ₁ t * A₂) t := by
  rw [hasDerivAt_matrix_iff] at h₁ h₂ ⊢
  intro i j
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact (HasDerivAt.sum fun k _ ↦ (h₁ i k).mul (h₂ k j)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by simp)

/-- Evaluating a real polynomial `p : ℝ[X]` along a `C^k` matrix curve `γ` produces a `C^k`
matrix curve `t ↦ aeval (γ t) p`. -/
theorem contDiffOn_aeval_matrix {n : ℕ} {k : WithTop ℕ∞} {s : Set ℝ}
    {γ : ℝ → Matrix (Fin n) (Fin n) ℂ} (h : ContDiffOn ℝ k γ s) (p : ℝ[X]) :
    ContDiffOn ℝ k (fun t ↦ aeval (γ t) p) s := by
  let e := matrixEquivPi (Fin n) (Fin n)
  have hmul : ∀ (γ₁ γ₂ : ℝ → Matrix (Fin n) (Fin n) ℂ),
      ContDiffOn ℝ k γ₁ s → ContDiffOn ℝ k γ₂ s → ContDiffOn ℝ k (fun t ↦ γ₁ t * γ₂ t) s := by
    intro γ₁ γ₂ h₁ h₂
    have he₁ := e.contDiff.comp_contDiffOn h₁
    have he₂ := e.contDiff.comp_contDiffOn h₂
    have hpi : ContDiffOn ℝ k (fun t ↦ fun i j : Fin n ↦ ∑ r : Fin n, γ₁ t i r * γ₂ t r j) s :=
      contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦
        ContDiffOn.sum fun r _ ↦
          (contDiffOn_pi.mp (contDiffOn_pi.mp he₁ i) r).mul
            (contDiffOn_pi.mp (contDiffOn_pi.mp he₂ r) j)
    exact e.symm.contDiff.comp_contDiffOn hpi
  have hpow : ∀ m : ℕ, ContDiffOn ℝ k (fun t ↦ γ t ^ m) s := fun m ↦ by
    induction m with
    | zero => simp [contDiffOn_const]
    | succ m ih => simp_rw [pow_succ]; exact hmul _ _ ih h
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp_rw [map_add]; exact hp.add hq
  | monomial m r =>
    have heq : (fun t ↦ aeval (γ t) (monomial m r)) = fun t ↦ r • (γ t ^ m) := by
      ext t; rw [aeval_monomial, Algebra.smul_def, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul]
    rw [heq]
    exact (hpow m).const_smul r

/-- The derivative of a differentiable curve of Hermitian matrices on an open interval `(c, d)`
is again Hermitian at every interior point. -/
theorem isHermitian_deriv_of_Ioo {n : ℕ} {c d : ℝ} {γ : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hγ_diff : DifferentiableOn ℝ γ (Ioo c d))
    (hγ_herm : ∀ s ∈ Ioo c d, (γ s).IsHermitian) {t : ℝ} (ht : t ∈ Ioo c d) :
    (deriv γ t).IsHermitian := by
  have hd : DifferentiableAt ℝ γ t := (hγ_diff t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
  ext i j
  rw [conjTranspose_apply, deriv_matrix_apply hd j i, deriv_matrix_apply hd i j]
  let hstar_clm : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hd_ji : DifferentiableAt ℝ (fun s ↦ γ s j i) t :=
    (matrixEntryCLM j i).differentiableAt.comp t hd
  have hstar_d : star (deriv (fun s ↦ γ s j i) t) = deriv (fun s ↦ star (γ s j i)) t :=
    ((hstar_clm.hasFDerivAt.comp_hasDerivAt t hd_ji.hasDerivAt).deriv).symm
  rw [hstar_d]
  exact Filter.EventuallyEq.deriv_eq <| by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using (hγ_herm s hs).apply i j

/-- The real spectrum of the complex diagonal matrix `diagonal (fun i ↦ (lam i : ℂ))` is
`Set.range lam`. -/
theorem spectrum_diagonal_real {n : ℕ} (lam : Fin n → ℝ) :
    spectrum ℝ (diagonal (fun i : Fin n ↦ (lam i : ℂ))) = Set.range lam := by
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i ↦ (lam i : ℂ))
  ext r
  simp only [spectrum.mem_iff, Set.mem_range, not_iff_comm]
  constructor
  · intro hr
    push Not at hr
    let N : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i ↦ (((r - lam i)⁻¹ : ℝ) : ℂ))
    have hsub : algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) r - D =
        diagonal (fun i ↦ ((r - lam i : ℝ) : ℂ)) := by
      ext i j; by_cases h : i = j <;> simp [D, h, Algebra.algebraMap_eq_smul_one]
    refine isUnit_iff_exists_inv.mpr ⟨N, ?_⟩
    rw [hsub, diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      have hne : (r - lam i : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (hr i).symm
      simp [hne]
    · simp [h]
  · rintro ⟨u, hu⟩ ⟨i, rfl⟩
    have hmul : (algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) (lam i) - D) * (↑u⁻¹ : Matrix _ _ ℂ) = 1 :=
      hu ▸ u.mul_inv
    have hii := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i i) hmul
    have hrow : ∀ j : Fin n,
        (algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) (lam i) - D) i j = 0 := fun j ↦ by
      by_cases h : i = j <;> simp [D, h, Algebra.algebraMap_eq_smul_one]
    simp [Matrix.mul_apply, hrow] at hii

/-- Continuous functional calculus on a unitarily diagonalized Hermitian matrix:
`cfc f (U₀ * diagonal lam * U₀ᴴ) = U₀ * diagonal (f ∘ lam) * U₀ᴴ`. -/
theorem cfc_unitary_diagonal {n : ℕ} {U₀ : Matrix (Fin n) (Fin n) ℂ}
    (hU₀ : U₀ ∈ unitary (Matrix (Fin n) (Fin n) ℂ)) (lam : Fin n → ℝ) (f : ℝ → ℝ) :
    cfc f (U₀ * diagonal (fun i ↦ (lam i : ℂ)) * U₀ᴴ) =
      U₀ * diagonal (fun i ↦ (f (lam i) : ℂ)) * U₀ᴴ := by
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i ↦ (lam i : ℂ))
  have hD_herm : D.IsHermitian := by
    ext i j; by_cases h : i = j <;> simp [D, h, eq_comm]
  have hsp : spectrum ℝ D = Set.range lam := spectrum_diagonal_real lam
  have hmem : ∀ i : Fin n, lam i ∈ spectrum ℝ D := fun i ↦ hsp ▸ ⟨i, rfl⟩
  let α : C(spectrum ℝ D, ℝ) →⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun g ↦ diagonal (fun i ↦ ((g ⟨lam i, hmem i⟩ : ℝ) : ℂ))
      map_one' := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
      map_mul' := fun _ _ ↦ by ext i j; by_cases h : i = j <;> simp [h]
      map_zero' := by ext i j; simp
      map_add' := fun _ _ ↦ by ext i j; by_cases h : i = j <;> simp [h]
      commutes' := fun r ↦ by
        ext i j; by_cases h : i = j <;> simp [h, Algebra.algebraMap_eq_smul_one]
      map_star' := fun _ ↦ by ext i j; by_cases h : i = j <;> simp [h, eq_comm] }
  have hα_cont : Continuous α := Continuous.matrix_diagonal <| continuous_pi fun i ↦
    Complex.continuous_ofReal.comp
      (continuous_eval_const (F := C(spectrum ℝ D, ℝ)) (⟨lam i, hmem i⟩ : spectrum ℝ D))
  have hα_id : α (.restrict (spectrum ℝ D) (.id ℝ)) = D := by
    ext i j; by_cases h : i = j <;> simp [α, D, h]
  have hcfc_hom : cfcHom hD_herm.isSelfAdjoint = α :=
    cfcHom_eq_of_continuous_of_map_id hD_herm.isSelfAdjoint α hα_cont hα_id
  have hf_cont_D : ContinuousOn f (spectrum ℝ D) := hsp ▸ (Set.finite_range lam).continuousOn f
  have hcfc_D : cfc f D = diagonal (fun i ↦ (f (lam i) : ℂ)) := by
    rw [cfc_apply f D hD_herm.isSelfAdjoint hf_cont_D, hcfc_hom]; rfl
  let φ := (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℂ) ⟨U₀, hU₀⟩).toStarAlgHom
  have hφ_cont : Continuous φ := by
    change Continuous fun M : Matrix (Fin n) (Fin n) ℂ ↦ U₀ * M * U₀ᴴ; fun_prop
  have hφ_D : φ D = U₀ * D * U₀ᴴ := rfl
  have hφD_sa : IsSelfAdjoint (φ D) := hD_herm.isSelfAdjoint.map φ
  rw [← hφ_D,
    ← StarAlgHom.map_cfc φ f D hf_cont_D hφ_cont hD_herm.isSelfAdjoint hφD_sa, hcfc_D]
  rfl

/-- The real spectrum of `U₀ * diagonal (fun i ↦ (lam i : ℂ)) * U₀ᴴ` for unitary `U₀` equals
`Set.range lam`. -/
theorem spectrum_unitary_diagonal {n : ℕ} {U₀ : Matrix (Fin n) (Fin n) ℂ}
    (hU₀ : U₀ ∈ unitary (Matrix (Fin n) (Fin n) ℂ)) (lam : Fin n → ℝ) :
    spectrum ℝ (U₀ * diagonal (fun i ↦ (lam i : ℂ)) * U₀ᴴ) = Set.range lam := by
  let φ := (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℂ) ⟨U₀, hU₀⟩).toAlgEquiv
  have hφ : φ (diagonal (fun i ↦ (lam i : ℂ))) = U₀ * diagonal (fun i ↦ (lam i : ℂ)) * U₀ᴴ := rfl
  rw [← hφ, AlgEquiv.spectrum_eq, spectrum_diagonal_real]

private lemma l2_opNorm_unitary_le_one {n : ℕ} {U₀ : Matrix (Fin n) (Fin n) ℂ}
    (hU₀ : U₀ ∈ unitary (Matrix (Fin n) (Fin n) ℂ)) : ‖U₀‖ ≤ 1 := by
  have hmul : U₀ᴴ * U₀ = 1 := Unitary.star_mul_self_of_mem hU₀
  have hsq : ‖U₀‖ * ‖U₀‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self, hmul, ← diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
  nlinarith [norm_nonneg U₀]

/-- Unitary conjugation is contractive in the Euclidean (`ℓ² → ℓ²`) operator norm. -/
theorem norm_unitary_conj_le {n : ℕ} {U₀ : Matrix (Fin n) (Fin n) ℂ}
    (hU₀ : U₀ ∈ unitary (Matrix (Fin n) (Fin n) ℂ)) (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖U₀ * M * U₀ᴴ‖ ≤ ‖M‖ ∧ ‖U₀ᴴ * M * U₀‖ ≤ ‖M‖ := by
  have h1 : ‖U₀‖ ≤ 1 := l2_opNorm_unitary_le_one hU₀
  have h2 : ‖U₀ᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact h1
  refine ⟨?_, ?_⟩
  · calc
      ‖U₀ * M * U₀ᴴ‖ ≤ (‖U₀‖ * ‖M‖) * ‖U₀ᴴ‖ :=
        (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (1 * ‖M‖) * 1 :=
        mul_le_mul (mul_le_mul h1 le_rfl (norm_nonneg _) zero_le_one) h2
          (norm_nonneg _) (by positivity)
      _ = ‖M‖ := by ring
  · calc
      ‖U₀ᴴ * M * U₀‖ ≤ (‖U₀ᴴ‖ * ‖M‖) * ‖U₀‖ :=
        (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (1 * ‖M‖) * 1 :=
        mul_le_mul (mul_le_mul h2 le_rfl (norm_nonneg _) zero_le_one) h1
          (norm_nonneg _) (by positivity)
      _ = ‖M‖ := by ring

/-- Entrywise bound `‖A i j‖ ≤ ε` implies Euclidean operator-norm bound `‖A‖ ≤ n * ε`. -/
theorem l2_opNorm_le_card_mul_of_entry_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {ε : ℝ}
    (hε : 0 ≤ ε) (hentry : ∀ i j, ‖A i j‖ ≤ ε) : ‖A‖ ≤ (n : ℝ) * ε := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  simpa using Matrix.norm_toEuclideanLin_le_of_entry_le_square hentry x

/-- Algebraic formula for the first divided difference of `r ↦ r ^ m`:
`Δ(r ↦ r^m)(x, y) = ∑_{a=0}^{m-1} x^a y^{m-1-a}`. -/
theorem firstDividedDiff_pow_eq_sum (m : ℕ) (x y : ℝ) :
    firstDividedDiff (fun r : ℝ ↦ r ^ m) x y =
      ∑ a ∈ Finset.range m, x ^ a * y ^ (m - 1 - a) := by
  by_cases hxy : x = y
  · subst hxy
    rw [firstDividedDiff_self, (hasDerivAt_pow m x).deriv]
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have hterm : ∀ a ∈ Finset.range (k + 1), x ^ a * x ^ (k - a) = x ^ k := fun a ha ↦ by
        rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
  · rw [firstDividedDiff_of_ne _ hxy]
    have hsub : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    refine (div_eq_iff hsub).mpr ?_
    induction m with
    | zero => simp
    | succ k ih =>
      simp only [Nat.add_sub_cancel]
      rw [Finset.sum_range_succ', add_mul]
      have hshift : (∑ a ∈ Finset.range k, x ^ (a + 1) * y ^ (k - (a + 1))) * (y - x) =
          x * ((∑ a ∈ Finset.range k, x ^ a * y ^ (k - 1 - a)) * (y - x)) := by
        rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hexp : k - (a + 1) = k - 1 - a := by omega
        rw [hexp, pow_succ]
        ring
      rw [hshift, ← ih]
      simp only [pow_zero, Nat.sub_zero, one_mul]
      ring

/-- Algebraic formula for the second divided difference of `r ↦ r ^ m`:
`Δ²(r ↦ r^m)(x, y, z) = ∑_{a=0}^{m-1} ∑_{b=0}^{a-1} x^b z^{a-1-b} y^{m-1-a}`. -/
theorem secondDividedDiff_pow_eq_sum (m : ℕ) (x y z : ℝ) :
    secondDividedDiff (fun r : ℝ ↦ r ^ m) x y z =
      ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range a,
        x ^ b * z ^ (a - 1 - b) * y ^ (m - 1 - a) := by
  have hswap : ∀ (w : ℝ) (m₀ : ℕ), (∑ a ∈ Finset.range m₀, ∑ b ∈ Finset.range a,
        x ^ b * w ^ (a - 1 - b) * y ^ (m₀ - 1 - a)) * (w - y) =
      ∑ b ∈ Finset.range m₀, x ^ b *
        ((∑ c ∈ Finset.range (m₀ - 1 - b), y ^ c * w ^ (m₀ - 1 - b - 1 - c)) * (w - y)) := by
    intro w m₀
    induction m₀ with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul]
      have hih' : (∑ a ∈ Finset.range k, ∑ b ∈ Finset.range a,
            x ^ b * w ^ (a - 1 - b) * y ^ (k + 1 - 1 - a)) * (w - y) =
          y * ((∑ a ∈ Finset.range k, ∑ b ∈ Finset.range a,
            x ^ b * w ^ (a - 1 - b) * y ^ (k - 1 - a)) * (w - y)) := by
        rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hka : k + 1 - 1 - a = (k - 1 - a) + 1 := by have := Finset.mem_range.mp ha; omega
        rw [hka, pow_succ]; ring
      rw [hih', ih, Finset.mul_sum, Finset.sum_range_succ]
      have hzero_last : x ^ k * ((∑ c ∈ Finset.range (k + 1 - 1 - k),
          y ^ c * w ^ (k + 1 - 1 - k - 1 - c)) * (w - y)) = 0 := by simp
      rw [hzero_last, add_zero, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hbk : k + 1 - 1 - b = (k - 1 - b) + 1 := by have := Finset.mem_range.mp hb; omega
      rw [hbk, Finset.sum_range_succ']
      have hlast_y0 : k + 1 - 1 - k = 0 := by omega
      rw [hlast_y0]
      simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_mul]
      have hinner : ∑ c ∈ Finset.range (k - 1 - b), y ^ (c + 1) * w ^ (k - 1 - b - (c + 1)) =
          y * ∑ c ∈ Finset.range (k - 1 - b), y ^ c * w ^ (k - 1 - b - 1 - c) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hexp : k - 1 - b - (c + 1) = k - 1 - b - 1 - c := by omega
        rw [hexp, pow_succ]; ring
      rw [hinner]; ring
  have hfor_ne : ∀ w : ℝ, y ≠ w →
      secondDividedDiff (fun r : ℝ ↦ r ^ m) x y w =
        ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range a,
          x ^ b * w ^ (a - 1 - b) * y ^ (m - 1 - a) := by
    intro w hyw
    rw [secondDividedDiff_of_ne _ x hyw, firstDividedDiff_comm _ w x, firstDividedDiff_comm _ y x,
      firstDividedDiff_pow_eq_sum, firstDividedDiff_pow_eq_sum]
    have hsub : w - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyw)
    refine (div_eq_iff hsub).mpr ?_
    rw [hswap w m, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hgeom := firstDividedDiff_pow_eq_sum (m - 1 - b) y w
    rw [firstDividedDiff_of_ne _ hyw] at hgeom
    have hgeom' : (∑ c ∈ Finset.range (m - 1 - b), y ^ c * w ^ (m - 1 - b - 1 - c)) * (w - y) =
        w ^ (m - 1 - b) - y ^ (m - 1 - b) := ((div_eq_iff hsub).mp hgeom).symm
    rw [hgeom']; ring
  by_cases hyz : y = z
  · subst hyz
    have hpoly : ContDiffOn ℝ 2 (fun r : ℝ ↦ r ^ m) univ := (contDiff_id.pow m).contDiffOn
    have hL := tendsto_secondDividedDiff_right isOpen_univ convex_univ hpoly (mem_univ x)
      (mem_univ y)
    have hc : Continuous fun w : ℝ ↦
        ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range a, x ^ b * w ^ (a - 1 - b) * y ^ (m - 1 - a) :=
      by fun_prop
    have hR := (hc.tendsto y).mono_left (nhdsWithin_le_nhds (s := {y}ᶜ))
    have heq : (fun w ↦ secondDividedDiff (fun r : ℝ ↦ r ^ m) x y w) =ᶠ[𝓝[≠] y]
        fun w ↦ ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range a,
          x ^ b * w ^ (a - 1 - b) * y ^ (m - 1 - a) := by
      filter_upwards [self_mem_nhdsWithin] with w hw using hfor_ne w (Ne.symm hw)
    exact tendsto_nhds_unique hL (hR.congr' heq.symm)
  · exact hfor_ne z hyz

/-- Derivative of a matrix power `s ↦ γ s ^ m`:
`(γ^m)'(t) = ∑_{a=0}^{m-1} γ(t)^a * γ'(t) * γ(t)^{m-1-a}`. -/
theorem hasDerivAt_matrix_pow {n : ℕ} {γ : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {γ' : Matrix (Fin n) (Fin n) ℂ} {t : ℝ} (hγ : HasDerivAt γ γ' t) (m : ℕ) :
    HasDerivAt (fun s ↦ γ s ^ m)
      (∑ a ∈ Finset.range m, γ t ^ a * γ' * γ t ^ (m - 1 - a)) t := by
  induction m with
  | zero => simpa using hasDerivAt_const t (1 : Matrix (Fin n) (Fin n) ℂ)
  | succ k ih =>
    simp_rw [pow_succ]
    refine (hasDerivAt_matrix_mul ih hγ).congr_deriv ?_
    rw [Finset.sum_range_succ, Finset.sum_mul]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.mul_one]
    congr 1
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hak : k - a = (k - 1 - a) + 1 := by have := Finset.mem_range.mp ha; omega
    rw [hak, pow_succ, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Triangular reindexing identity for double matrix sums appearing in the second derivative of
`γ(t) ^ m`. -/
theorem sum_double_matrix_reindex {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
    (∑ a ∈ Finset.range m, ∑ c ∈ Finset.range (m - 1 - a),
      A ^ a * B * A ^ c * B * A ^ (m - 2 - a - c)) =
    ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range a,
      A ^ b * B * A ^ (a - 1 - b) * B * A ^ (m - 1 - a) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hk0 : k + 1 - 1 - k = 0 := by omega
    have hlast_zero : ∑ c ∈ Finset.range (k + 1 - 1 - k),
        A ^ k * B * A ^ c * B * A ^ (k + 1 - 2 - k - c) = 0 := by rw [hk0]; simp
    rw [hlast_zero, add_zero]
    have hsplit : ∑ a ∈ Finset.range k, ∑ c ∈ Finset.range (k + 1 - 1 - a),
          A ^ a * B * A ^ c * B * A ^ (k + 1 - 2 - a - c) =
        (∑ a ∈ Finset.range k, ∑ c ∈ Finset.range (k - 1 - a),
          A ^ a * B * A ^ c * B * A ^ (k - 2 - a - c)) * A +
        ∑ b ∈ Finset.range k, A ^ b * B * A ^ (k - 1 - b) * B * A ^ (k + 1 - 1 - k) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hka : k + 1 - 1 - a = (k - 1 - a) + 1 := by have := Finset.mem_range.mp ha; omega
      rw [hka, Finset.sum_range_succ, Finset.sum_mul]
      have hlast_exp : k + 1 - 2 - a - (k - 1 - a) = k + 1 - 1 - k := by omega
      rw [hlast_exp]
      refine congrArg (· + _) (Finset.sum_congr rfl fun c hc ↦ ?_)
      have hexp : k + 1 - 2 - a - c = (k - 2 - a - c) + 1 := by
        have := Finset.mem_range.mp hc; omega
      rw [hexp, pow_succ]
      simp only [Matrix.mul_assoc]
    rw [hsplit, ih, Finset.sum_mul]
    refine congrArg (· + _) (Finset.sum_congr rfl fun a ha ↦ ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hak : k + 1 - 1 - a = (k - 1 - a) + 1 := by have := Finset.mem_range.mp ha; omega
    rw [hak, pow_succ]
    simp only [Matrix.mul_assoc]

/-- Unitary conjugation commutes with matrix powers: `(U₀ * D * U₀ᴴ) ^ k = U₀ * D ^ k * U₀ᴴ`. -/
theorem unitary_conj_pow {n : ℕ} {U₀ : Matrix (Fin n) (Fin n) ℂ}
    (hU₀ : U₀ ∈ unitary (Matrix (Fin n) (Fin n) ℂ)) (D : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    (U₀ * D * U₀ᴴ) ^ k = U₀ * D ^ k * U₀ᴴ := by
  induction k with
  | zero => simp [show U₀ * U₀ᴴ = 1 from Unitary.mul_star_self_of_mem hU₀]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    have hU : U₀ᴴ * U₀ = 1 := Unitary.star_mul_self_of_mem hU₀
    calc
      U₀ * D ^ k * U₀ᴴ * (U₀ * D * U₀ᴴ)
        = U₀ * D ^ k * (U₀ᴴ * U₀) * D * U₀ᴴ := by simp only [Matrix.mul_assoc]
      _ = U₀ * (D ^ k * D) * U₀ᴴ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]

end MatrixCalculusAndMonomials

end OperatorMonotone

end Papers.arxiv_2510_00121
