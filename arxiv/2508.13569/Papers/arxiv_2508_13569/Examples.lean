module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihun Kim, "Revisiting the Geometrically
   Decaying Step Size: Linear Convergence for Smooth or Non-Smooth Functions", arXiv:2508.13569,
   https://arxiv.org/abs/2508.13569. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13569.ConditionNumber
public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Benchmark Examples Separating Positive Condition Number from Classical Hypotheses

Benchmark functions from Section 2 of `arXiv:2508.13569` demonstrating that a positive Clarke
condition number (`HasPositiveConditionNumber`, with $\bar{\mu} = 1$) does not imply convexity,
weak convexity, quasar convexity, or sharpness:

1. `Papers.arxiv_2508_13569.example1Fun`: $f_1(x) = |3x| + \sin |x|$ on $\mathbb{R}$, which has
   unique global minimizer $0$ and condition number $1$, yet is not convex.
2. `Papers.arxiv_2508_13569.example2Fun`: $f_2(x) = \int_0^{|x|} (3 + \cos(s^3))\,ds$ on
   $\mathbb{R}$, which has unique global minimizer $0$ and condition number $1$, yet fails
   $\rho$-weak convexity (`NonsmoothOptimization.IsWeaklyConvex`) for every $\rho \in \mathbb{R}$.
3. `Papers.arxiv_2508_13569.example3Fun`: $f_3(x) = e^{-1/x^4}$ ($x \neq 0$), $f_3(0) = 0$ on
   $\mathbb{R}$, which has unique global minimizer $0$ and condition number $1$, yet fails
   $\gamma$-quasar convexity (`IsQuasarConvexWith` and `Optimization.IsQuasarConvexAt`) for every
   $\gamma \in \mathbb{R}$.
4. `Papers.arxiv_2508_13569.example4Fun`: $f_4(x_1, x_2) = x_1^2 + x_2^2$ on
   `EuclideanSpace ℝ (Fin 2)`, which has unique global minimizer $0$, quadratic growth
   (`Optimization.HasQuadraticGrowthAt 2`), and condition number $1$, yet lacks sharpness on
   $S \setminus \{0\}$ whenever $x_0 \neq 0$.

## Main declarations

- `Papers.arxiv_2508_13569.example1Fun`, `Papers.arxiv_2508_13569.minimizers_example1Fun`,
  `Papers.arxiv_2508_13569.not_convexOn_example1Fun`,
  `Papers.arxiv_2508_13569.hasPositiveConditionNumber_example1Fun`,
  `Papers.arxiv_2508_13569.clarkeConditionNumber_example1Fun`.
- `Papers.arxiv_2508_13569.example2Fun`, `Papers.arxiv_2508_13569.minimizers_example2Fun`,
  `Papers.arxiv_2508_13569.not_isWeaklyConvex_example2Fun`,
  `Papers.arxiv_2508_13569.hasPositiveConditionNumber_example2Fun`,
  `Papers.arxiv_2508_13569.clarkeConditionNumber_example2Fun`.
- `Papers.arxiv_2508_13569.example3Fun`, `Papers.arxiv_2508_13569.minimizers_example3Fun`,
  `Papers.arxiv_2508_13569.not_quasarConvex_example3Fun`,
  `Papers.arxiv_2508_13569.not_isQuasarConvexAt_example3Fun`,
  `Papers.arxiv_2508_13569.hasPositiveConditionNumber_example3Fun`,
  `Papers.arxiv_2508_13569.clarkeConditionNumber_example3Fun`.
- `Papers.arxiv_2508_13569.example4Fun`, `Papers.arxiv_2508_13569.example4Fun_eq`,
  `Papers.arxiv_2508_13569.minimizers_example4Fun`,
  `Papers.arxiv_2508_13569.quadraticGrowth_example4Fun`,
  `Papers.arxiv_2508_13569.hasQuadraticGrowthAt_example4Fun`,
  `Papers.arxiv_2508_13569.not_sharp_example4Fun`,
  `Papers.arxiv_2508_13569.hasPositiveConditionNumber_example4Fun`,
  `Papers.arxiv_2508_13569.clarkeConditionNumber_example4Fun`.

## Source correspondence

- `revisit.tex` (`arXiv:2508.13569v3`), Section 2:
  - Nonconvex benchmark ($f_1(x) = |3x| + \sin |x|$): `example1Fun`, `minimizers_example1Fun`,
    `not_convexOn_example1Fun`, `hasPositiveConditionNumber_example1Fun`,
    `clarkeConditionNumber_example1Fun`.
  - Non-weakly-convex benchmark ($f_2(x) = \int_0^{|x|} (3 + \cos(s^3))\,ds$): `example2Fun`,
    `minimizers_example2Fun`, `not_isWeaklyConvex_example2Fun`,
    `hasPositiveConditionNumber_example2Fun`, `clarkeConditionNumber_example2Fun`.
  - Non-quasar-convex benchmark ($f_3(x) = e^{-1/x^4}$ for $x \neq 0$, $f_3(0) = 0$):
    `example3Fun`, `minimizers_example3Fun`, `not_quasarConvex_example3Fun`,
    `not_isQuasarConvexAt_example3Fun`, `hasPositiveConditionNumber_example3Fun`,
    `clarkeConditionNumber_example3Fun`.
  - Non-sharp quadratic benchmark ($f_4(x_1, x_2) = x_1^2 + x_2^2$): `example4Fun`,
    `example4Fun_eq`, `minimizers_example4Fun`, `quadraticGrowth_example4Fun`,
    `hasQuadraticGrowthAt_example4Fun`, `not_sharp_example4Fun`,
    `hasPositiveConditionNumber_example4Fun`, `clarkeConditionNumber_example4Fun`.

## Formalization notes

None.
-/

@[expose] public section

namespace Optimization

/-- Local compatibility definition for `γ`-quasar convexity at `xStar` with gradient field
`gradf`. -/
structure IsQuasarConvexAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ : ℝ) (f : E → ℝ) (gradf : E → E) (xStar : E) : Prop where
  gamma_pos : 0 < γ
  gamma_le_one : γ ≤ 1
  hasFDerivAt : ∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x
  add_div_inner_le : ∀ x : E, f x + (1 / γ) * inner ℝ (gradf x) (xStar - x) ≤ f xStar

/-- Local compatibility definition for `μ`-quadratic growth at `xStar`. -/
structure HasQuadraticGrowthAt {E : Type*} [NormedAddCommGroup E]
    (μ : ℝ) (f : E → ℝ) (xStar : E) : Prop where
  pos : 0 < μ
  le_sub : ∀ x : E, (μ / 2) * ‖x - xStar‖ ^ 2 ≤ f x - f xStar

end Optimization

namespace Papers.arxiv_2508_13569

open Filter Set MeasureTheory
open scoped Topology RealInnerProductSpace

section Helpers

private lemma hasStrictFDerivAt_innerSL_of_hasStrictDerivAt {f : ℝ → ℝ} {g' x : ℝ}
    (hf : HasStrictDerivAt f g' x) :
    HasStrictFDerivAt f (innerSL ℝ g') x := by
  convert hf.hasStrictFDerivAt using 1
  exact ContinuousLinearMap.ext fun v ↦ by simp [innerSL_apply_apply, mul_comm]

private lemma isLocallyLipschitzAt_of_hasStrictDerivAt {f : ℝ → ℝ} {g' x : ℝ}
    (hf : HasStrictDerivAt f g' x) :
    VariationalAnalysis.IsLocallyLipschitzAt f x := by
  obtain ⟨K, U, hU, hK⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith
  exact ⟨K, VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
    ⟨U, hU, hK⟩⟩

private lemma clarkeGradSubdiff_eq_singleton_of_hasStrictDerivAt {f : ℝ → ℝ} {g' x : ℝ}
    (hf : HasStrictDerivAt f g' x) :
    VariationalAnalysis.clarkeGradSubdiff f x = {g'} :=
  (hasStrictFDerivAt_innerSL_of_hasStrictDerivAt hf).clarkeGradSubdiff_eq_singleton

private lemma clarkeGradSet_eq_singleton_of_hasStrictDerivAt {f : ℝ → ℝ} {g' x : ℝ}
    (hf : HasStrictDerivAt f g' x) :
    NonsmoothOptimization.clarkeGradSet f x = {g'} := by
  have h : HasStrictFDerivAt f (InnerProductSpace.toDual ℝ ℝ g') x := by
    convert hf.hasStrictFDerivAt using 1
    exact ContinuousLinearMap.ext fun v ↦ by
      simp [InnerProductSpace.toDual_apply_apply, mul_comm]
  exact h.clarkeGradSet_eq_singleton

private lemma isLocallyLipschitzAt_of_lipschitz {E : Type*} [NormedAddCommGroup E]
    {f : E → ℝ} {K : ℝ} (hK : 0 ≤ K) (hlip : ∀ y z : E, |f y - f z| ≤ K * ‖y - z‖)
    (x : E) : VariationalAnalysis.IsLocallyLipschitzAt f x :=
  ⟨K, hK, Set.univ, Filter.univ_mem, fun y _ z _ ↦ hlip y z⟩

private lemma minimizers_eq_singleton_zero_of_pos {E : Type*} [Zero E] {f : E → ℝ}
    (hpos : ∀ x : E, x ≠ 0 → f 0 < f x) :
    minimizers f = {0} := by
  ext x
  rw [mem_minimizers_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ by_contra fun hx0 ↦ (hpos x hx0).not_ge (hx 0), fun h0 y ↦ ?_⟩
  subst h0
  rcases eq_or_ne y 0 with rfl | hy0
  · exact le_rfl
  · exact (hpos y hy0).le

private lemma hasPositiveConditionNumber_of_strict_radial
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} (hmin : minimizers f = {0})
    (hlip : ∀ x : E, VariationalAnalysis.IsLocallyLipschitzAt f x)
    (hgrad : ∀ x : E, x ≠ 0 → ∃ g : E, g ≠ 0 ∧
      VariationalAnalysis.clarkeGradSubdiff f x = {g} ∧ ⟪g, x⟫ = ‖g‖ * ‖x‖)
    (x₀ : E) :
    HasPositiveConditionNumber f x₀ ∧
      (x₀ ≠ 0 → clarkeConditionNumber f x₀ = (1 : ℝ)) := by
  have hone_le : ((1 : ℝ) : EReal) ≤ clarkeConditionNumber f x₀ := by
    rw [coe_le_clarkeConditionNumber_iff]
    intro xStar hxStar x hx u hu hu0
    rw [hmin, Set.mem_singleton_iff] at hxStar; subst hxStar
    have hx0 : x ≠ 0 := fun h0 ↦ hx.2 (by rw [hmin, Set.mem_singleton_iff]; exact h0)
    obtain ⟨g, hg0, hsub, hinner⟩ := hgrad x hx0
    rw [hsub, Set.mem_singleton_iff] at hu; subst hu
    rw [sub_zero, hinner, div_self]
    exact (mul_pos (norm_pos_iff.2 hg0) (norm_pos_iff.2 hx0)).ne'
  have hzero_not : ∀ x ∈ sublevelDistSet f x₀ \ minimizers f,
      (0 : E) ∉ VariationalAnalysis.clarkeGradSubdiff f x := by
    intro x hx
    have hx0 : x ≠ 0 := fun h0 ↦ hx.2 (by rw [hmin, Set.mem_singleton_iff]; exact h0)
    obtain ⟨g, hg0, hsub, _⟩ := hgrad x hx0
    rw [hsub, Set.mem_singleton_iff]; exact hg0.symm
  have hpos : HasPositiveConditionNumber f x₀ :=
    ⟨⟨0, by rw [hmin, Set.mem_singleton_iff]⟩, fun x _ ↦ hlip x, hzero_not,
      lt_of_lt_of_le (by exact_mod_cast zero_lt_one) hone_le⟩
  refine ⟨hpos, fun hx₀ ↦ ?_⟩
  have hx₀_not : x₀ ∉ minimizers f := by rw [hmin, Set.mem_singleton_iff]; exact hx₀
  exact le_antisymm (clarkeConditionNumber_le_one_of_notMem hpos hx₀_not) hone_le

end Helpers

section Example1

/-- Nonconvex nonsmooth benchmark function $f_1(x) = |3x| + \sin |x|$ on $\mathbb{R}$. -/
noncomputable def example1Fun (x : ℝ) : ℝ := |3 * x| + Real.sin |x|

/-- Definitional unfolding of `example1Fun`. -/
theorem example1Fun_def (x : ℝ) : example1Fun x = |3 * x| + Real.sin |x| := rfl

/-- Evaluation formula for `example1Fun`. -/
@[simp] theorem example1Fun_apply (x : ℝ) : example1Fun x = |3 * x| + Real.sin |x| := rfl

/-- The unique global minimizer of `example1Fun` is `0`. -/
theorem minimizers_example1Fun : minimizers example1Fun = {0} := by
  refine minimizers_eq_singleton_zero_of_pos fun x hx ↦ ?_
  rw [example1Fun_apply, example1Fun_apply]
  simp only [mul_zero, abs_zero, Real.sin_zero, add_zero]
  have hx_pos : 0 < |x| := abs_pos.2 hx
  rcases le_or_gt |x| 1 with hle | hgt
  · have hpi : |x| < Real.pi := hle.trans_lt (by linarith [Real.two_le_pi])
    have hsin : 0 < Real.sin |x| := Real.sin_pos_of_pos_of_lt_pi hx_pos hpi
    linarith [abs_nonneg (3 * x)]
  · have h3 : 3 < |3 * x| := by
      rw [abs_mul, abs_of_pos (by norm_num)]
      linarith
    linarith [Real.neg_one_le_sin |x|]

/-- `example1Fun` is not convex on `Set.univ`. -/
theorem not_convexOn_example1Fun : ¬ ConvexOn ℝ Set.univ example1Fun := by
  intro hconv
  rcases hconv with ⟨_, hconv_ineq⟩
  have hineq := hconv_ineq (Set.mem_univ (0 : ℝ)) (Set.mem_univ Real.pi)
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, example1Fun_apply, abs_zero, Real.sin_zero,
    add_zero] at hineq
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hhalf_pos : 0 < 1 / 2 * Real.pi := by positivity
  rw [abs_of_pos (by positivity : 0 < 3 * (1 / 2 * Real.pi)), abs_of_pos hhalf_pos,
    abs_of_pos (by positivity : 0 < 3 * Real.pi), abs_of_pos hpi_pos, Real.sin_pi, add_zero,
    show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.sin_pi_div_two] at hineq
  linarith

private lemma lipschitz_example1Fun :
    ∀ y z : ℝ, |example1Fun y - example1Fun z| ≤ 4 * ‖y - z‖ := by
  intro y z
  rw [example1Fun_apply, example1Fun_apply, Real.norm_eq_abs]
  have h1 : abs (|3 * y| - |3 * z|) ≤ 3 * |y - z| := by
    calc abs (|3 * y| - |3 * z|) ≤ |3 * y - 3 * z| := abs_abs_sub_abs_le _ _
      _ = |3 * (y - z)| := by ring_nf
      _ = 3 * |y - z| := by rw [abs_mul, abs_of_pos (by norm_num)]
  have h2 : abs (Real.sin |y| - Real.sin |z|) ≤ |y - z| :=
    (Real.abs_sin_sub_sin_le |y| |z|).trans (abs_abs_sub_abs_le y z)
  calc abs (|3 * y| + Real.sin |y| - (|3 * z| + Real.sin |z|))
      = |(|3 * y| - |3 * z|) + (Real.sin |y| - Real.sin |z|)| := by ring_nf
    _ ≤ abs (|3 * y| - |3 * z|) + abs (Real.sin |y| - Real.sin |z|) := abs_add_le _ _
    _ ≤ 3 * |y - z| + |y - z| := add_le_add h1 h2
    _ = 4 * |y - z| := by ring

private lemma strictDeriv_example1Fun {x : ℝ} (hx : x ≠ 0) :
    ∃ g : ℝ, g ≠ 0 ∧ HasStrictDerivAt example1Fun g x ∧ ⟪g, x⟫ = ‖g‖ * ‖x‖ := by
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · refine ⟨-(3 + Real.cos x), ?_, ?_, ?_⟩
    · linarith [Real.neg_one_le_cos x]
    · have hd : HasStrictDerivAt (fun y : ℝ ↦ -(3 * y + Real.sin y)) (-(3 + Real.cos x)) x :=
        ((((hasStrictDerivAt_id x).const_mul 3).add
          (Real.hasStrictDerivAt_sin x)).neg).congr_deriv (by ring)
      refine hd.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Iio_mem_nhds hx_neg) fun y hy ↦ ?_)
      have hy_neg : y < 0 := hy
      have h3y_neg : 3 * y < 0 := by linarith
      rw [example1Fun_apply, abs_of_neg h3y_neg, abs_of_neg hy_neg, Real.sin_neg]
      ring
    · have hg_neg : -(3 + Real.cos x) < 0 := by linarith [Real.neg_one_le_cos x]
      rw [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_neg hg_neg, abs_of_neg hx_neg]
      ring
  · refine ⟨3 + Real.cos x, ?_, ?_, ?_⟩
    · linarith [Real.neg_one_le_cos x]
    · have hd : HasStrictDerivAt (fun y : ℝ ↦ 3 * y + Real.sin y) (3 + Real.cos x) x :=
        (((hasStrictDerivAt_id x).const_mul 3).add
          (Real.hasStrictDerivAt_sin x)).congr_deriv (by ring)
      refine hd.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx_pos) fun y hy ↦ ?_)
      have hy_pos : 0 < y := hy
      have h3y_pos : 0 < 3 * y := by linarith
      rw [example1Fun_apply, abs_of_pos h3y_pos, abs_of_pos hy_pos]
    · have hg_pos : 0 < 3 + Real.cos x := by linarith [Real.neg_one_le_cos x]
      rw [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hg_pos, abs_of_pos hx_pos]
      ring

private lemma positiveConditionNumber_and_value_example1Fun (x₀ : ℝ) :
    HasPositiveConditionNumber example1Fun x₀ ∧
      (x₀ ≠ 0 → clarkeConditionNumber example1Fun x₀ = (1 : ℝ)) := by
  refine hasPositiveConditionNumber_of_strict_radial minimizers_example1Fun
    (isLocallyLipschitzAt_of_lipschitz (by norm_num) lipschitz_example1Fun) ?_ x₀
  intro x hx
  obtain ⟨g, hg0, hd, hinner⟩ := strictDeriv_example1Fun hx
  exact ⟨g, hg0, clarkeGradSubdiff_eq_singleton_of_hasStrictDerivAt hd, hinner⟩

/-- `example1Fun` satisfies `HasPositiveConditionNumber` at every initial point `x₀ : ℝ`. -/
theorem hasPositiveConditionNumber_example1Fun (x₀ : ℝ) :
    HasPositiveConditionNumber example1Fun x₀ :=
  (positiveConditionNumber_and_value_example1Fun x₀).1

/-- For every nonzero initial point `x₀ : ℝ`, `clarkeConditionNumber example1Fun x₀ = 1`. -/
theorem clarkeConditionNumber_example1Fun {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    clarkeConditionNumber example1Fun x₀ = (1 : ℝ) :=
  (positiveConditionNumber_and_value_example1Fun x₀).2 hx₀

end Example1

section Example2

/-- Integral benchmark function $f_2(x) = \int_0^{|x|} (3 + \cos(s^3))\,ds$ on $\mathbb{R}$. -/
noncomputable def example2Fun (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..|x|, (3 + Real.cos (s ^ 3))

/-- Definitional unfolding of `example2Fun`. -/
theorem example2Fun_def (x : ℝ) :
    example2Fun x = ∫ s in (0 : ℝ)..|x|, (3 + Real.cos (s ^ 3)) := rfl

private lemma continuous_integrand_example2 :
    Continuous (fun s : ℝ ↦ 3 + Real.cos (s ^ 3)) :=
  continuous_const.add (Real.continuous_cos.comp (continuous_pow 3))

/-- The unique global minimizer of `example2Fun` is `0`. -/
theorem minimizers_example2Fun : minimizers example2Fun = {0} := by
  refine minimizers_eq_singleton_zero_of_pos fun x hx ↦ ?_
  rw [example2Fun_def, example2Fun_def]
  simp only [abs_zero, intervalIntegral.integral_same]
  have hle : ∫ s in (0 : ℝ)..|x|, (2 : ℝ) ≤ ∫ s in (0 : ℝ)..|x|, (3 + Real.cos (s ^ 3)) := by
    refine intervalIntegral.integral_mono_on (abs_nonneg x) intervalIntegrable_const
      (continuous_integrand_example2.intervalIntegrable 0 |x|) fun s _ ↦ ?_
    linarith [Real.neg_one_le_cos (s ^ 3)]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
  have hx_pos : 0 < |x| := abs_pos.2 hx
  linarith

private lemma lipschitz_example2Fun :
    ∀ y z : ℝ, |example2Fun y - example2Fun z| ≤ 4 * ‖y - z‖ := by
  intro y z
  rw [example2Fun_def, example2Fun_def, Real.norm_eq_abs]
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ 3 + Real.cos (s ^ 3)) volume 0 |z| :=
    continuous_integrand_example2.intervalIntegrable 0 |z|
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ 3 + Real.cos (s ^ 3)) volume |z| |y| :=
    continuous_integrand_example2.intervalIntegrable |z| |y|
  have hsub : (∫ s in (0 : ℝ)..|y|, (3 + Real.cos (s ^ 3))) -
      (∫ s in (0 : ℝ)..|z|, (3 + Real.cos (s ^ 3))) =
      ∫ s in |z|..|y|, (3 + Real.cos (s ^ 3)) := by
    linarith [intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  rw [hsub]
  have hnorm : ‖∫ s in |z|..|y|, (3 + Real.cos (s ^ 3))‖ ≤ 4 * abs (|y| - |z|) := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ ?_
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith [Real.neg_one_le_cos (s ^ 3)],
      by linarith [Real.cos_le_one (s ^ 3)]⟩
  rw [Real.norm_eq_abs] at hnorm
  exact hnorm.trans (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le y z) (by norm_num))

private lemma strictDeriv_example2Fun_of_pos {x : ℝ} (hx : 0 < x) :
    HasStrictDerivAt example2Fun (3 + Real.cos (x ^ 3)) x := by
  have hF : HasStrictDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, (3 + Real.cos (s ^ 3)))
      (3 + Real.cos (x ^ 3)) x :=
    intervalIntegral.integral_hasStrictDerivAt_right
      (continuous_integrand_example2.intervalIntegrable 0 x)
      (continuous_integrand_example2.stronglyMeasurableAtFilter volume (𝓝 x))
      continuous_integrand_example2.continuousAt
  refine hF.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun y hy ↦ ?_)
  rw [example2Fun_def, abs_of_pos hy]

private lemma strictDeriv_example2Fun {x : ℝ} (hx : x ≠ 0) :
    ∃ g : ℝ, g ≠ 0 ∧ HasStrictDerivAt example2Fun g x ∧ ⟪g, x⟫ = ‖g‖ * ‖x‖ := by
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · refine ⟨-(3 + Real.cos (x ^ 3)), ?_, ?_, ?_⟩
    · linarith [Real.neg_one_le_cos (x ^ 3)]
    · have hF : HasStrictDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, (3 + Real.cos (s ^ 3)))
          (3 + Real.cos ((-x) ^ 3)) (-x) :=
        intervalIntegral.integral_hasStrictDerivAt_right
          (continuous_integrand_example2.intervalIntegrable 0 (-x))
          (continuous_integrand_example2.stronglyMeasurableAtFilter volume (𝓝 (-x)))
          continuous_integrand_example2.continuousAt
      have hcomp : HasStrictDerivAt (fun y : ℝ ↦ ∫ s in (0 : ℝ)..(-y), (3 + Real.cos (s ^ 3)))
          ((3 + Real.cos ((-x) ^ 3)) * -1) x :=
        hF.comp x (hasStrictDerivAt_neg x)
      have hderiv_eq : (3 + Real.cos ((-x) ^ 3)) * -1 = -(3 + Real.cos (x ^ 3)) := by
        rw [show (-x) ^ 3 = -(x ^ 3) by ring, Real.cos_neg]
        ring
      rw [hderiv_eq] at hcomp
      refine hcomp.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Iio_mem_nhds hx_neg) fun y hy ↦ ?_)
      rw [example2Fun_def, abs_of_neg hy]
    · have hg_neg : -(3 + Real.cos (x ^ 3)) < 0 := by linarith [Real.neg_one_le_cos (x ^ 3)]
      rw [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_neg hg_neg, abs_of_neg hx_neg]
      ring
  · refine ⟨3 + Real.cos (x ^ 3), ?_, strictDeriv_example2Fun_of_pos hx_pos, ?_⟩
    · linarith [Real.neg_one_le_cos (x ^ 3)]
    · have hg_pos : 0 < 3 + Real.cos (x ^ 3) := by linarith [Real.neg_one_le_cos (x ^ 3)]
      rw [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hg_pos, abs_of_pos hx_pos]
      ring

/-- `example2Fun` is not `ρ`-weakly convex for any `ρ : ℝ`. -/
theorem not_isWeaklyConvex_example2Fun :
    ∀ ρ : ℝ, ¬ NonsmoothOptimization.IsWeaklyConvex ρ example2Fun := by
  intro ρ hf
  have hcont : Continuous example2Fun :=
    continuous_iff_continuousAt.2 fun x ↦
      (isLocallyLipschitzAt_of_lipschitz (by norm_num) lipschitz_example2Fun x).continuousAt
  have hhypo : ∀ x y : ℝ, 0 < y → 0 < x →
      -((3 + Real.cos (x ^ 3)) - (3 + Real.cos (y ^ 3))) * (x - y) ≤ ρ * (x - y) ^ 2 := by
    intro x y hy hx
    have hgx : 3 + Real.cos (x ^ 3) ∈ NonsmoothOptimization.clarkeGradSet example2Fun x := by
      rw [clarkeGradSet_eq_singleton_of_hasStrictDerivAt (strictDeriv_example2Fun_of_pos hx)]
      exact Set.mem_singleton _
    have hgy : 3 + Real.cos (y ^ 3) ∈ NonsmoothOptimization.clarkeGradSet example2Fun y := by
      rw [clarkeGradSet_eq_singleton_of_hasStrictDerivAt (strictDeriv_example2Fun_of_pos hy)]
      exact Set.mem_singleton _
    have h1 := hf.subgradient_le hcont hgx y
    have h2 := hf.subgradient_le hcont hgy x
    rw [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs] at h1 h2
    linarith [show (3 + Real.cos (x ^ 3)) * (y - x) + (3 + Real.cos (y ^ 3)) * (x - y) =
      -((3 + Real.cos (x ^ 3)) - (3 + Real.cos (y ^ 3))) * (x - y) by ring,
      show (y - x) ^ 2 = (x - y) ^ 2 by ring]
  let M : ℝ := max ρ 1 + 1
  have hM1 : 1 < M := by linarith [le_max_right ρ 1]
  have hM_pos : 0 < M := by linarith
  have hρM : ρ < M := by linarith [le_max_left ρ 1]
  obtain ⟨k, hk⟩ := exists_nat_gt (M ^ 3)
  have hk_pos : (0 : ℝ) < k := lt_trans (by positivity) hk
  let a : ℝ := (2 * (k : ℝ) + 1 / 2) * Real.pi
  let b : ℝ := (2 * (k : ℝ) + 1) * Real.pi
  have ha_gt : M ^ 3 < a := by
    have hpi2 : 2 ≤ Real.pi := Real.two_le_pi
    have h1 : (k : ℝ) < 4 * (k : ℝ) := by linarith
    have h2 : 4 * (k : ℝ) ≤ 2 * (k : ℝ) * Real.pi := by nlinarith
    have h3 : 2 * (k : ℝ) * Real.pi < a := by dsimp [a]; linarith
    linarith
  have ha_pos : 0 < a := lt_trans (by positivity) ha_gt
  have hab : a < b := by dsimp [a, b]; linarith [Real.pi_pos]
  have hb_pos : 0 < b := lt_trans ha_pos hab
  let y : ℝ := a ^ (1 / 3 : ℝ)
  let x : ℝ := b ^ (1 / 3 : ℝ)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos ha_pos _
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hb_pos _
  have hyx : y < x := Real.rpow_lt_rpow ha_pos.le hab (by norm_num)
  have hy3 : y ^ 3 = a := by
    dsimp [y]; rw [← Real.rpow_natCast (a ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul ha_pos.le]; norm_num
  have hx3 : x ^ 3 = b := by
    dsimp [x]; rw [← Real.rpow_natCast (b ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hb_pos.le]; norm_num
  have hMy : M < y := by
    by_contra hle; push Not at hle
    have hpow : y ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ hy_pos.le hle 3
    linarith
  have hcos_y : Real.cos (y ^ 3) = 0 := by
    rw [hy3, show a = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) by dsimp [a]; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
  have hcos_x : Real.cos (x ^ 3) = -1 := by
    rw [hx3, show b = (k : ℝ) * (2 * Real.pi) + Real.pi by dsimp [b]; ring,
      Real.cos_nat_mul_two_pi_add_pi]
  have hineq := hhypo x y hy_pos hx_pos
  rw [hcos_x, hcos_y] at hineq
  have hxy_pos : 0 < x - y := sub_pos.2 hyx
  have h1 : 1 ≤ ρ * (x - y) := by nlinarith
  have h2 : 1 < M * (x - y) := by nlinarith
  have hpoly : 3 * y ^ 2 < x ^ 2 + x * y + y ^ 2 := by nlinarith
  have hcube : (x - y) * (x ^ 2 + x * y + y ^ 2) = Real.pi / 2 := by
    rw [show (x - y) * (x ^ 2 + x * y + y ^ 2) = x ^ 3 - y ^ 3 by ring, hx3, hy3]
    dsimp [a, b]; ring
  have h3 : 3 * y ^ 2 < M * (Real.pi / 2) := by
    calc 3 * y ^ 2
        = 1 * (3 * y ^ 2) := by ring
      _ < (M * (x - y)) * (3 * y ^ 2) := mul_lt_mul_of_pos_right h2 (by positivity)
      _ = (M * (x - y)) * (3 * y ^ 2) := rfl
      _ < (M * (x - y)) * (x ^ 2 + x * y + y ^ 2) :=
          mul_lt_mul_of_pos_left hpoly (mul_pos hM_pos hxy_pos)
      _ = M * ((x - y) * (x ^ 2 + x * y + y ^ 2)) := by ring
      _ = M * (Real.pi / 2) := by rw [hcube]
  have h4 : M * (Real.pi / 2) ≤ 2 * M := by nlinarith [Real.pi_div_two_le_two]
  have h5 : 2 * M < 3 * y ^ 2 := by nlinarith
  linarith

private lemma positiveConditionNumber_and_value_example2Fun (x₀ : ℝ) :
    HasPositiveConditionNumber example2Fun x₀ ∧
      (x₀ ≠ 0 → clarkeConditionNumber example2Fun x₀ = (1 : ℝ)) := by
  refine hasPositiveConditionNumber_of_strict_radial minimizers_example2Fun
    (isLocallyLipschitzAt_of_lipschitz (by norm_num) lipschitz_example2Fun) ?_ x₀
  intro x hx
  obtain ⟨g, hg0, hd, hinner⟩ := strictDeriv_example2Fun hx
  exact ⟨g, hg0, clarkeGradSubdiff_eq_singleton_of_hasStrictDerivAt hd, hinner⟩

/-- `example2Fun` satisfies `HasPositiveConditionNumber` at every initial point `x₀ : ℝ`. -/
theorem hasPositiveConditionNumber_example2Fun (x₀ : ℝ) :
    HasPositiveConditionNumber example2Fun x₀ :=
  (positiveConditionNumber_and_value_example2Fun x₀).1

/-- For every nonzero initial point `x₀ : ℝ`, `clarkeConditionNumber example2Fun x₀ = 1`. -/
theorem clarkeConditionNumber_example2Fun {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    clarkeConditionNumber example2Fun x₀ = (1 : ℝ) :=
  (positiveConditionNumber_and_value_example2Fun x₀).2 hx₀

end Example2

section Example3

/-- Smooth benchmark function $f_3(x) = e^{-1/x^4}$ for $x \neq 0$ and $f_3(0) = 0$ on
$\mathbb{R}$. -/
noncomputable def example3Fun (x : ℝ) : ℝ := if x = 0 then 0 else Real.exp (-(x ^ 4)⁻¹)

/-- Definitional unfolding of `example3Fun`. -/
theorem example3Fun_def (x : ℝ) :
    example3Fun x = if x = 0 then 0 else Real.exp (-(x ^ 4)⁻¹) := rfl

/-- The unique global minimizer of `example3Fun` is `0`. -/
theorem minimizers_example3Fun : minimizers example3Fun = {0} := by
  refine minimizers_eq_singleton_zero_of_pos fun x hx ↦ ?_
  rw [example3Fun_def, example3Fun_def, ite_eq_left rfl, ite_eq_right hx]
  exact Real.exp_pos _

private lemma exp_neg_inv_pow_four_le {x : ℝ} (hx : x ≠ 0) :
    Real.exp (-(x ^ 4)⁻¹) ≤ 4 * x ^ 8 := by
  have hx4 : 0 < x ^ 4 := by positivity
  let t : ℝ := (x ^ 4)⁻¹ / 2
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hsq : t ^ 2 ≤ Real.exp (x ^ 4)⁻¹ := by
    calc t ^ 2 ≤ (Real.exp t) ^ 2 := sq_le_sq' (by linarith) ht_le
      _ = Real.exp t * Real.exp t := sq _
      _ = Real.exp (t + t) := (Real.exp_add t t).symm
      _ = Real.exp (x ^ 4)⁻¹ := by congr 1; dsimp [t]; ring
  rw [Real.exp_neg]
  calc (Real.exp (x ^ 4)⁻¹)⁻¹
      ≤ (t ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos ht_pos) hsq
    _ = 4 * x ^ 8 := by dsimp [t]; field_simp; ring

private lemma hasDerivAt_example3Fun_ne {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt example3Fun ((4 / x ^ 5) * Real.exp (-(x ^ 4)⁻¹)) x := by
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 4) (4 * x ^ 3) x := by
    simpa using hasDerivAt_pow 4 x
  have hinv : HasDerivAt (fun y : ℝ ↦ (y ^ 4)⁻¹) (-(4 * x ^ 3) / (x ^ 4) ^ 2) x :=
    hpow.inv (pow_ne_zero 4 hx)
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 4)⁻¹))
      (Real.exp (-(x ^ 4)⁻¹) * -(-(4 * x ^ 3) / (x ^ 4) ^ 2)) x :=
    hinv.neg.exp
  have hderiv_eq : Real.exp (-(x ^ 4)⁻¹) * -(-(4 * x ^ 3) / (x ^ 4) ^ 2) =
      (4 / x ^ 5) * Real.exp (-(x ^ 4)⁻¹) := by
    field_simp [hx]
  rw [hderiv_eq] at hexp
  refine hexp.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hx) fun y hy ↦ ?_)
  rw [example3Fun_def, ite_eq_right hy]

private lemma hasDerivAt_example3Fun_zero :
    HasDerivAt example3Fun 0 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff_tendsto']
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ h : ℝ,
        ‖(example3Fun (0 + h) - example3Fun 0 - h • (0 : ℝ)) / h‖ ≤ 4 * |h| ^ 7 := by
      intro h
      rw [zero_add, example3Fun_def 0, ite_eq_left rfl, smul_zero, sub_zero, sub_zero]
      by_cases hh : h = 0
      · subst hh; simp
      · rw [example3Fun_def h, ite_eq_right hh, norm_div, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
        have hle := exp_neg_inv_pow_four_le hh
        have hh_pos : 0 < |h| := abs_pos.2 hh
        rw [div_le_iff₀ hh_pos]
        have h8 : h ^ 8 = |h| ^ 8 := by
          calc h ^ 8 = (h ^ 2) ^ 4 := by ring
            _ = (|h| ^ 2) ^ 4 := by rw [sq_abs]
            _ = |h| ^ 8 := by ring
        calc Real.exp (-(h ^ 4)⁻¹) ≤ 4 * h ^ 8 := hle
          _ = 4 * |h| ^ 8 := by rw [h8]
          _ = 4 * |h| ^ 7 * |h| := by ring
    have htend : Tendsto (fun h : ℝ ↦ (4 : ℝ) * |h| ^ 7) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul ((continuous_abs.pow 7).tendsto 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hbound)
  · filter_upwards with h hh
    simp [hh, example3Fun_def]

private lemma strictDeriv_example3Fun (x : ℝ) :
    HasStrictDerivAt example3Fun
      (if x = 0 then 0 else (4 / x ^ 5) * Real.exp (-(x ^ 4)⁻¹)) x := by
  let g : ℝ → ℝ := fun y ↦ if y = 0 then 0 else (4 / y ^ 5) * Real.exp (-(y ^ 4)⁻¹)
  have hderiv : ∀ y : ℝ, HasDerivAt example3Fun (g y) y := fun y ↦ by
    by_cases hy : y = 0
    · subst hy; simpa [g] using hasDerivAt_example3Fun_zero
    · simpa [g, hy] using hasDerivAt_example3Fun_ne hy
  have hcont : ContinuousAt g x := by
    by_cases hx : x = 0
    · subst hx
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min 1 ((ε / 16) ^ (1 / 3 : ℝ)), lt_min zero_lt_one
        (Real.rpow_pos_of_pos (by positivity) _), fun y hy ↦ ?_⟩
      rw [Real.dist_eq, sub_zero] at hy
      rw [Real.dist_eq]
      have hy2 : |y| < (ε / 16) ^ (1 / 3 : ℝ) := lt_of_lt_of_le hy (min_le_right _ _)
      dsimp [g]
      rw [ite_eq_left rfl, sub_zero]
      by_cases hy0 : y = 0
      · subst hy0; simpa using hε
      · rw [ite_eq_right hy0, abs_mul, abs_div, abs_of_pos (by norm_num),
          abs_of_pos (Real.exp_pos _)]
        have hy_pos : 0 < |y| := abs_pos.2 hy0
        have hle : Real.exp (-(y ^ 4)⁻¹) ≤ 4 * |y| ^ 8 := by
          have h1 := exp_neg_inv_pow_four_le hy0
          rwa [show y ^ 8 = (y ^ 2) ^ 4 by ring, ← sq_abs y,
            show (|y| ^ 2) ^ 4 = |y| ^ 8 by ring] at h1
        have hy5 : |y ^ 5| = |y| ^ 5 := abs_pow y 5
        have hcub : |y| ^ 3 < ε / 16 := by
          have hlt := Real.rpow_lt_rpow (abs_nonneg y) hy2 (by norm_num : (0 : ℝ) < 3)
          rw [← Real.rpow_mul (by positivity)] at hlt
          have h1 : ((1 / 3 : ℝ) * 3) = 1 := by norm_num
          rw [h1, Real.rpow_one] at hlt
          simpa using hlt
        calc (4 / |y ^ 5|) * Real.exp (-(y ^ 4)⁻¹)
            ≤ (4 / |y| ^ 5) * (4 * |y| ^ 8) := by
              rw [hy5]
              exact mul_le_mul_of_nonneg_left hle (by positivity)
          _ = 16 * |y| ^ 3 := by field_simp [hy_pos.ne']; ring
          _ < 16 * (ε / 16) := mul_lt_mul_of_pos_left hcub (by norm_num)
          _ = ε := by ring
    · have hcont_ne : ContinuousAt (fun y : ℝ ↦ (4 / y ^ 5) * Real.exp (-(y ^ 4)⁻¹)) x := by
        refine ContinuousAt.mul (continuousAt_const.div (continuousAt_id.pow 5) (pow_ne_zero 5 hx))
          (Real.continuous_exp.continuousAt.comp
            ((continuousAt_id.pow 4).inv₀ (pow_ne_zero 4 hx)).neg)
      exact hcont_ne.congr (Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hx) fun y hy ↦ by
        simp [g, ite_eq_right hy])
  exact hasStrictDerivAt_of_hasDerivAt_of_continuousAt (Eventually.of_forall hderiv) hcont

/-- `example3Fun` is not `γ`-quasar convex on `Set.univ` with respect to `0` for any `γ : ℝ`. -/
theorem not_quasarConvex_example3Fun :
    ∀ γ : ℝ, ¬ IsQuasarConvexWith γ example3Fun 0 Set.univ := by
  intro γ hq
  rw [isQuasarConvexWith_iff] at hq
  rcases hq with ⟨hγ_pos, _, hineq⟩
  let x : ℝ := 4 / γ + 1
  have hx_gt : 1 < x := by
    have h4γ : 0 < 4 / γ := by positivity
    dsimp [x]
    linarith
  have hx_pos : 0 < x := by linarith
  have hx_ne : x ≠ 0 := hx_pos.ne'
  let g : ℝ := (4 / x ^ 5) * Real.exp (-(x ^ 4)⁻¹)
  have hg_mem : g ∈ VariationalAnalysis.clarkeGradSubdiff example3Fun x := by
    have hd := strictDeriv_example3Fun x
    rw [ite_eq_right hx_ne] at hd
    rw [clarkeGradSubdiff_eq_singleton_of_hasStrictDerivAt hd]
    exact Set.mem_singleton g
  have hle := hineq x (Set.mem_univ x) g hg_mem
  rw [example3Fun_def 0, ite_eq_left rfl, example3Fun_def x, ite_eq_right hx_ne,
    RCLike.inner_apply, conj_trivial] at hle
  have hident : Real.exp (-(x ^ 4)⁻¹) + (1 / γ) * ((0 - x) * g) =
      Real.exp (-(x ^ 4)⁻¹) * (1 - 4 / (γ * x ^ 4)) := by
    dsimp [g]
    field_simp [hx_ne, hγ_pos.ne']
    ring
  rw [hident] at hle
  have hx4_gt : 4 / γ < x ^ 4 := by
    have h1 : x ≤ x ^ 2 := by nlinarith
    have h2 : x ^ 2 ≤ x ^ 4 := by nlinarith [sq_nonneg x]
    have h4γ : 4 / γ < x := by dsimp [x]; linarith
    linarith
  have hmul_gt : 4 < γ * x ^ 4 := by
    rw [div_lt_iff₀ hγ_pos] at hx4_gt
    linarith
  have hdiv_lt : 4 / (γ * x ^ 4) < 1 := (div_lt_one (by positivity)).2 hmul_gt
  have hpos_prod : 0 < Real.exp (-(x ^ 4)⁻¹) * (1 - 4 / (γ * x ^ 4)) :=
    mul_pos (Real.exp_pos _) (sub_pos.2 hdiv_lt)
  linarith

/-- `example3Fun` is not `γ`-quasar convex at `0` (`Optimization.IsQuasarConvexAt`) for any
`γ : ℝ` and gradient field `gradf : ℝ → ℝ`. -/
theorem not_isQuasarConvexAt_example3Fun :
    ∀ (γ : ℝ) (gradf : ℝ → ℝ), ¬ Optimization.IsQuasarConvexAt γ example3Fun gradf 0 := by
  intro γ gradf hq
  refine not_quasarConvex_example3Fun γ ⟨hq.gamma_pos, hq.gamma_le_one, fun x _ u hu ↦ ?_⟩
  have hd := strictDeriv_example3Fun x
  rw [clarkeGradSubdiff_eq_singleton_of_hasStrictDerivAt hd, Set.mem_singleton_iff] at hu
  subst hu
  have hfeq : innerSL ℝ (gradf x) =
      innerSL ℝ (if x = 0 then 0 else (4 / x ^ 5) * Real.exp (-(x ^ 4)⁻¹)) :=
    (hq.hasFDerivAt x).unique (hasStrictFDerivAt_innerSL_of_hasStrictDerivAt hd).hasFDerivAt
  have hinn : ⟪gradf x, 0 - x⟫ =
      ⟪if x = 0 then 0 else (4 / x ^ 5) * Real.exp (-(x ^ 4)⁻¹), 0 - x⟫ := by
    simpa [innerSL_apply_apply] using DFunLike.congr_fun hfeq (0 - x)
  have hle := hq.add_div_inner_le x
  rwa [hinn] at hle

private lemma positiveConditionNumber_and_value_example3Fun (x₀ : ℝ) :
    HasPositiveConditionNumber example3Fun x₀ ∧
      (x₀ ≠ 0 → clarkeConditionNumber example3Fun x₀ = (1 : ℝ)) := by
  refine hasPositiveConditionNumber_of_strict_radial minimizers_example3Fun
    (fun x ↦ isLocallyLipschitzAt_of_hasStrictDerivAt (strictDeriv_example3Fun x)) ?_ x₀
  intro x hx
  have hd := strictDeriv_example3Fun x
  rw [ite_eq_right hx] at hd
  let g : ℝ := (4 / x ^ 5) * Real.exp (-(x ^ 4)⁻¹)
  refine ⟨g, ?_, clarkeGradSubdiff_eq_singleton_of_hasStrictDerivAt hd, ?_⟩
  · exact mul_ne_zero (div_ne_zero (by norm_num) (pow_ne_zero 5 hx)) (Real.exp_ne_zero _)
  · have hgx_nonneg : 0 ≤ g * x := by
      have heq : g * x = (4 / x ^ 4) * Real.exp (-(x ^ 4)⁻¹) := by
        dsimp [g]
        field_simp [hx]
      rw [heq]
      positivity
    rw [RCLike.inner_apply, conj_trivial, mul_comm x g, Real.norm_eq_abs, Real.norm_eq_abs,
      ← abs_mul, abs_of_nonneg hgx_nonneg]

/-- `example3Fun` satisfies `HasPositiveConditionNumber` at every initial point `x₀ : ℝ`. -/
theorem hasPositiveConditionNumber_example3Fun (x₀ : ℝ) :
    HasPositiveConditionNumber example3Fun x₀ :=
  (positiveConditionNumber_and_value_example3Fun x₀).1

/-- For every nonzero initial point `x₀ : ℝ`, `clarkeConditionNumber example3Fun x₀ = 1`. -/
theorem clarkeConditionNumber_example3Fun {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    clarkeConditionNumber example3Fun x₀ = (1 : ℝ) :=
  (positiveConditionNumber_and_value_example3Fun x₀).2 hx₀

end Example3

section Example4

/-- Smooth quadratic benchmark function $f_4(x_1, x_2) = x_1^2 + x_2^2$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def example4Fun (x : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖x‖ ^ 2

/-- Definitional unfolding of `example4Fun`. -/
theorem example4Fun_def (x : EuclideanSpace ℝ (Fin 2)) :
    example4Fun x = ‖x‖ ^ 2 := rfl

/-- Coordinate formula `example4Fun x = x 0 ^ 2 + x 1 ^ 2`. -/
theorem example4Fun_eq (x : EuclideanSpace ℝ (Fin 2)) :
    example4Fun x = x 0 ^ 2 + x 1 ^ 2 := by
  rw [example4Fun_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- The unique global minimizer of `example4Fun` is `0`. -/
theorem minimizers_example4Fun : minimizers example4Fun = {0} := by
  refine minimizers_eq_singleton_zero_of_pos fun x hx ↦ ?_
  rw [example4Fun_def, example4Fun_def, norm_zero, zero_pow two_ne_zero]
  exact sq_pos_of_pos (norm_pos_iff.2 hx)

/-- `example4Fun` satisfies quadratic growth with modulus `1` around `0`. -/
theorem quadraticGrowth_example4Fun (x : EuclideanSpace ℝ (Fin 2)) :
    1 * ‖x - 0‖ ^ 2 ≤ example4Fun x - example4Fun 0 := by
  simp [example4Fun_def]

/-- `example4Fun` satisfies single-point `2`-quadratic growth (`Optimization.HasQuadraticGrowthAt`)
at `0`. -/
theorem hasQuadraticGrowthAt_example4Fun :
    Optimization.HasQuadraticGrowthAt 2 example4Fun 0 :=
  ⟨by norm_num, fun x ↦ by
    rw [show (2 : ℝ) / 2 = 1 by norm_num]
    exact quadraticGrowth_example4Fun x⟩

/-- Whenever `x₀ ≠ 0`, `example4Fun` does not satisfy sharpness on
`sublevelDistSet example4Fun x₀ \ minimizers example4Fun`. -/
theorem not_sharp_example4Fun {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ≠ 0) :
    ¬ ∃ m > 0, ∀ x ∈ sublevelDistSet example4Fun x₀ \ minimizers example4Fun,
      m * ‖x - 0‖ ≤ example4Fun x - example4Fun 0 := by
  rintro ⟨m, hm_pos, hsharp⟩
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀
  let t : ℝ := min 1 (m / (2 * ‖x₀‖))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hm_pos (by positivity))
  let x : EuclideanSpace ℝ (Fin 2) := t • x₀
  have hx_norm : ‖x‖ = t * ‖x₀‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
  have hx_pos : 0 < ‖x‖ := hx_norm ▸ mul_pos ht_pos hx₀_pos
  have hx_ne : x ≠ 0 := norm_pos_iff.1 hx_pos
  have hx_mem : x ∈ sublevelDistSet example4Fun x₀ \ minimizers example4Fun := by
    refine ⟨?_, by rw [minimizers_example4Fun, Set.mem_singleton_iff]; exact hx_ne⟩
    rw [mem_sublevelDistSet_iff, minimizers_example4Fun, Metric.infDist_singleton,
      Metric.infDist_singleton, dist_zero_right, dist_zero_right, hx_norm]
    calc t * ‖x₀‖ ≤ 1 * ‖x₀‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) hx₀_pos.le
      _ = ‖x₀‖ := one_mul _
  have hineq := hsharp x hx_mem
  rw [sub_zero, example4Fun_def x, example4Fun_def 0, norm_zero, zero_pow two_ne_zero,
    sub_zero] at hineq
  have hm_le : m ≤ ‖x‖ := by nlinarith
  have hx_le : ‖x‖ ≤ m / 2 := by
    rw [hx_norm]
    calc t * ‖x₀‖ ≤ (m / (2 * ‖x₀‖)) * ‖x₀‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hx₀_pos.le
      _ = m / 2 := by field_simp [hx₀_pos.ne']
  linarith

private lemma positiveConditionNumber_and_value_example4Fun (x₀ : EuclideanSpace ℝ (Fin 2)) :
    HasPositiveConditionNumber example4Fun x₀ ∧
      (x₀ ≠ 0 → clarkeConditionNumber example4Fun x₀ = (1 : ℝ)) := by
  have hlip : ∀ x : EuclideanSpace ℝ (Fin 2),
      VariationalAnalysis.IsLocallyLipschitzAt example4Fun x := fun x ↦ by
    obtain ⟨K, U, hU, hK⟩ := (hasStrictFDerivAt_norm_sq x).exists_lipschitzOnWith
    exact ⟨K, VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
      ⟨U, hU, hK⟩⟩
  refine hasPositiveConditionNumber_of_strict_radial minimizers_example4Fun hlip ?_ x₀
  intro x hx
  refine ⟨(2 : ℝ) • x, smul_ne_zero (by norm_num) hx, ?_, ?_⟩
  · rw [show example4Fun = fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 from rfl,
      VariationalAnalysis.clarkeGradSubdiff_norm_sq x]
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    ring

/-- `example4Fun` satisfies `HasPositiveConditionNumber` at every initial point
`x₀ : EuclideanSpace ℝ (Fin 2)`. -/
theorem hasPositiveConditionNumber_example4Fun (x₀ : EuclideanSpace ℝ (Fin 2)) :
    HasPositiveConditionNumber example4Fun x₀ :=
  (positiveConditionNumber_and_value_example4Fun x₀).1

/-- For every nonzero initial point `x₀ : EuclideanSpace ℝ (Fin 2)`,
`clarkeConditionNumber example4Fun x₀ = 1`. -/
theorem clarkeConditionNumber_example4Fun {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ≠ 0) :
    clarkeConditionNumber example4Fun x₀ = (1 : ℝ) :=
  (positiveConditionNumber_and_value_example4Fun x₀).2 hx₀

end Example4

end Papers.arxiv_2508_13569
