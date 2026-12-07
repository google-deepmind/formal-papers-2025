module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinesha Peiris, Nadezda Sukhorukova,
   "Nonsmooth Optimisation and neural networks", arXiv:2503.01860,
   https://arxiv.org/abs/2503.01860. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01860.Defs
public import Papers.arxiv_2503_01860.LeakyReLU

import Papers.arxiv_2503_01860.SmoothActivation
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Explicit Counterexamples to Source Discrepancies

Formal counterexamples on canonical Euclidean carriers (`EuclideanSpace ℝ (Fin d)` and
`Optimization.IsInfStationaryAt`) demonstrating the mathematical discrepancies in Peiris and
Sukhorukova (`arXiv:2503.01860`):

1. `counterexample_thm_smooth_zero_deviation` (`main.tex:274, 305-311`): When
   `maxDeviation σ T f W = 0` (exact interpolation), `W` is a global minimizer and hence
   inf-stationary, yet `negActiveStrictSet σ T f W = ∅`, so the convex hulls of the active
   positive-branch and strictly-negative-branch gradients are disjoint.
2. `counterexample_thm_smooth_nonmonotone` (`main.tex:303-326`): When `σ` is smooth (`C¹`) but
   non-monotone, `W` can be inf-stationary with strictly positive maximal deviation while the
   active positive-branch and negative-branch gradient convex hulls remain disjoint.
3. `counterexample_thm_smooth_strictMono_scaled_grad` (`main.tex:305-312`): Even when `σ` is `C¹`
   and strictly increasing (`0 < deriv σ z` everywhere) and `0 < maxDeviation σ T f W`, the
   paper's literal scaled-gradient convex hulls in Theorem 5.1 can still be disjoint at an
   inf-stationary point whenever `deriv σ` takes distinct values on active points.
4. `counterexample_thm_leakyReLU_distinct_weights` (`main.tex:380-385`): Without the strict
   positivity hypothesis `0 < α` on the Leaky ReLU leakage slope (e.g., at `α = 0`, standard ReLU),
   two distinct target functions `f₁ ≠ f₂` and parameter vectors `W₁, W₂` can share identical
   maximal deviation and active index sets while `W₂` is inf-stationary and `W₁` is not.
5. `counterexample_cor_stepbystep_eps_not_stationary` (`main.tex:387-391`): For every `ε > 0`, a
   point `W` whose objective value `maxDeviation (leakyRelu (1 / 2)) T f W` lies strictly within `ε`
   of the global minimum `0` need not be inf-stationary.
6. `counterexample_bisection_bounded_sigmoid_out_of_range` (`main.tex:205, 455-458`): For a bounded
   strictly increasing smooth sigmoid `σ(x) = (1 + exp (-x))⁻¹` with `Set.range σ ⊆ (0, 1)`, a
   feasible bisection level `L` can have shifted targets `f j - L` and `f j + L` outside
   `Set.range σ`, so `σ⁻¹(f j ± L)` has no real preimage while
   `bisectionFeasible_iff_linear_bounds_of_strictMono_continuous` still holds.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2503_01860

open Filter Set
open scoped RealInnerProductSpace Topology

/-! ### Private Helpers for Counterexample 2 -/

private noncomputable def nonmonoAct (z : ℝ) : ℝ :=
  z * (z - 2) ^ 2 * (1 / 4 - z)

private lemma contDiff_nonmonoAct : ContDiff ℝ 1 nonmonoAct := by
  unfold nonmonoAct
  fun_prop

private lemma nonmonoAct_zero : nonmonoAct 0 = 0 := by
  norm_num [nonmonoAct]

private lemma nonmonoAct_one : nonmonoAct 1 = -3 / 4 := by
  norm_num [nonmonoAct]

private lemma nonmonoAct_two : nonmonoAct 2 = 0 := by
  norm_num [nonmonoAct]

private lemma hasDerivAt_nonmonoAct (z : ℝ) :
    HasDerivAt nonmonoAct (-4 * z ^ 3 + (51 / 4) * z ^ 2 - 10 * z + 1) z := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 z := hasDerivAt_id z
  have h2 : HasDerivAt (fun x : ℝ ↦ x - 2) 1 z := h1.sub_const 2
  have h3 : HasDerivAt (fun x : ℝ ↦ (x - 2) ^ 2) (2 * (z - 2) ^ 1 * 1) z := h2.pow 2
  have h4 : HasDerivAt (fun x : ℝ ↦ x * (x - 2) ^ 2)
      (1 * (z - 2) ^ 2 + z * (2 * (z - 2) ^ 1 * 1)) z := h1.mul h3
  have h5 : HasDerivAt (fun x : ℝ ↦ 1 / 4 - x) (-1) z := by
    convert (hasDerivAt_const z (1 / 4)).sub h1 using 1
    norm_num
  have h6 : HasDerivAt nonmonoAct
      ((1 * (z - 2) ^ 2 + z * (2 * (z - 2) ^ 1 * 1)) * (1 / 4 - z) +
        z * (z - 2) ^ 2 * -1) z := h4.mul h5
  convert h6 using 1
  ring

private lemma deriv_nonmonoAct (z : ℝ) :
    deriv nonmonoAct z = -4 * z ^ 3 + (51 / 4) * z ^ 2 - 10 * z + 1 :=
  (hasDerivAt_nonmonoAct z).deriv

private lemma deriv_nonmonoAct_zero : deriv nonmonoAct 0 = 1 := by
  rw [deriv_nonmonoAct]; norm_num

private lemma deriv_nonmonoAct_one : deriv nonmonoAct 1 = -1 / 4 := by
  rw [deriv_nonmonoAct]; norm_num

private lemma deriv_nonmonoAct_two : deriv nonmonoAct 2 = 0 := by
  rw [deriv_nonmonoAct]; norm_num

private lemma nonmonoAct_nonpos_of_quarter_lt {z : ℝ} (hz : 1 / 4 < z) :
    nonmonoAct z ≤ 0 := by
  rw [nonmonoAct]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by linarith) (sq_nonneg (z - 2))) (by linarith)

private lemma isLocallyLipschitzAt_max {E : Type*} [NormedAddCommGroup E] {f₁ f₂ : E → ℝ} {x : E}
    (h₁ : VariationalAnalysis.IsLocallyLipschitzAt f₁ x)
    (h₂ : VariationalAnalysis.IsLocallyLipschitzAt f₂ x) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ max (f₁ z) (f₂ z)) x := by
  obtain ⟨K₁, hK₁⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.1 h₁
  obtain ⟨hK₁0, U₁, hU₁, hlip₁⟩ := VariationalAnalysis.isLocallyLipschitzWithAt_iff.1 hK₁
  obtain ⟨K₂, hK₂⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.1 h₂
  obtain ⟨hK₂0, U₂, hU₂, hlip₂⟩ := VariationalAnalysis.isLocallyLipschitzWithAt_iff.1 hK₂
  refine VariationalAnalysis.isLocallyLipschitzAt_iff.2
    ⟨max K₁ K₂, VariationalAnalysis.isLocallyLipschitzWithAt_iff.2
      ⟨hK₁0.trans (le_max_left K₁ K₂), U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, fun y hy z hz ↦ ?_⟩⟩
  have h1 : |f₁ y - f₁ z| ≤ max K₁ K₂ * ‖y - z‖ :=
    (hlip₁ y hy.1 z hz.1).trans (mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) (norm_nonneg _))
  have h2 : |f₂ y - f₂ z| ≤ max K₁ K₂ * ‖y - z‖ :=
    (hlip₂ y hy.2 z hz.2).trans (mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) (norm_nonneg _))
  rw [abs_le] at h1 h2 ⊢
  constructor
  · have hle : max (f₁ z) (f₂ z) ≤ max (f₁ y) (f₂ y) + max K₁ K₂ * ‖y - z‖ :=
      max_le (by linarith [le_max_left (f₁ y) (f₂ y)]) (by linarith [le_max_right (f₁ y) (f₂ y)])
    linarith
  · have hle : max (f₁ y) (f₂ y) ≤ max (f₁ z) (f₂ z) + max K₁ K₂ * ‖y - z‖ :=
      max_le (by linarith [le_max_left (f₁ z) (f₂ z)]) (by linarith [le_max_right (f₁ z) (f₂ z)])
    linarith

private lemma isQuasidifferentiableAt_max3_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {g₀ g₁ g₂ : E → ℝ} {W : E}
    (hg₀ : ContDiffAt ℝ 1 g₀ W) (hg₁ : ContDiffAt ℝ 1 g₁ W) (hg₂ : ContDiffAt ℝ 1 g₂ W)
    (heq₀ : g₀ W = 1) (heq₁ : g₁ W = 1) (heq₂ : g₂ W = 1) :
    Optimization.IsQuasidifferentiableAt Set.univ
      (fun W' ↦ max (g₀ W') (max (g₁ W') (g₂ W'))) W := by
  have hq₀ := Optimization.hasQuasidifferentialAt_singleton_sub_of_contDiffAt
    isOpen_univ (Set.mem_univ W) hg₀
  have hq₁ := Optimization.hasQuasidifferentialAt_singleton_sub_of_contDiffAt
    isOpen_univ (Set.mem_univ W) hg₁
  have hq₂ := Optimization.hasQuasidifferentialAt_singleton_sub_of_contDiffAt
    isOpen_univ (Set.mem_univ W) hg₂
  let u₀ : E := gradient g₀ W
  let u₁ : E := gradient g₁ W
  let u₂ : E := gradient g₂ W
  let S : Set E := {u₀, u₁, u₂}
  have hS_fin : S.Finite := ((Set.finite_singleton u₂).insert u₁).insert u₀
  have hS_ne : S.Nonempty := ⟨u₀, by simp [S]⟩
  refine ⟨convexHull ℝ S, {0}, ?_⟩
  rw [Optimization.hasQuasidifferentialAt_iff]
  refine ⟨isOpen_univ, Set.mem_univ W,
    isLocallyLipschitzAt_max hq₀.locallyLipschitzAt
      (isLocallyLipschitzAt_max hq₁.locallyLipschitzAt hq₂.locallyLipschitzAt),
    hS_ne.mono (subset_convexHull ℝ S), Set.singleton_nonempty 0,
    hS_fin.isCompact_convexHull (𝕜 := ℝ), isCompact_singleton,
    convex_convexHull ℝ S, convex_singleton 0, fun d ↦ ?_⟩
  rw [Optimization.dirSup_convexHull hS_ne hS_fin.isCompact d, Optimization.dirInf_singleton,
    inner_zero_left, add_zero]
  have hsup_eq : Optimization.dirSup S d = max ⟪u₀, d⟫ (max ⟪u₁, d⟫ ⟪u₂, d⟫) := by
    refine IsGreatest.csSup_eq ⟨?_, ?_⟩
    · rcases le_total ⟪u₁, d⟫ ⟪u₂, d⟫ with h12 | h21
      · rw [max_eq_right h12]
        rcases le_total ⟪u₀, d⟫ ⟪u₂, d⟫ with h02 | h20
        · rw [max_eq_right h02]; exact ⟨u₂, by simp [S], rfl⟩
        · rw [max_eq_left h20]; exact ⟨u₀, by simp [S], rfl⟩
      · rw [max_eq_left h21]
        rcases le_total ⟪u₀, d⟫ ⟪u₁, d⟫ with h01 | h10
        · rw [max_eq_right h01]; exact ⟨u₁, by simp [S], rfl⟩
        · rw [max_eq_left h10]; exact ⟨u₀, by simp [S], rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      rcases Set.mem_insert_iff.1 hu with rfl | hu'
      · exact le_max_left _ _
      · rcases Set.mem_insert_iff.1 hu' with rfl | hu''
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · rw [Set.mem_singleton_iff.1 hu'']
          exact (le_max_right _ _).trans (le_max_right _ _)
  rw [hsup_eq, Optimization.hasDirDerivAt_iff_tendsto]
  have ht₀ : Tendsto (fun t : ℝ ↦ (g₀ (W + t • d) - g₀ W) / t) (𝓝[>] (0 : ℝ)) (𝓝 ⟪u₀, d⟫) :=
    Optimization.hasDirDerivAt_iff_tendsto.1 (by simpa [u₀] using hq₀.hasDirDerivAt d)
  have ht₁ : Tendsto (fun t : ℝ ↦ (g₁ (W + t • d) - g₁ W) / t) (𝓝[>] (0 : ℝ)) (𝓝 ⟪u₁, d⟫) :=
    Optimization.hasDirDerivAt_iff_tendsto.1 (by simpa [u₁] using hq₁.hasDirDerivAt d)
  have ht₂ : Tendsto (fun t : ℝ ↦ (g₂ (W + t • d) - g₂ W) / t) (𝓝[>] (0 : ℝ)) (𝓝 ⟪u₂, d⟫) :=
    Optimization.hasDirDerivAt_iff_tendsto.1 (by simpa [u₂] using hq₂.hasDirDerivAt d)
  refine (ht₀.max (ht₁.max ht₂)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
  have hvalW : max (g₀ W) (max (g₁ W) (g₂ W)) = 1 := by simp [heq₀, heq₁, heq₂]
  rw [hvalW]
  refine le_antisymm ?_ ?_
  · refine max_le ?_ (max_le ?_ ?_)
    · rw [heq₀]
      exact div_le_div_of_nonneg_right (sub_le_sub_right (le_max_left _ _) 1) ht0.le
    · rw [heq₁]
      exact div_le_div_of_nonneg_right
        (sub_le_sub_right ((le_max_left _ _).trans (le_max_right _ _)) 1) ht0.le
    · rw [heq₂]
      exact div_le_div_of_nonneg_right
        (sub_le_sub_right ((le_max_right _ _).trans (le_max_right _ _)) 1) ht0.le
  · refine (div_le_iff₀ ht0).2 (sub_le_iff_le_add.2 (max_le ?_ (max_le ?_ ?_)))
    · have hle : (g₀ (W + t • d) - g₀ W) / t ≤
          max ((g₀ (W + t • d) - g₀ W) / t)
            (max ((g₁ (W + t • d) - g₁ W) / t) ((g₂ (W + t • d) - g₂ W) / t)) :=
        le_max_left _ _
      have hmul := (div_le_iff₀ ht0).1 hle
      linarith [heq₀]
    · have hle : (g₁ (W + t • d) - g₁ W) / t ≤
          max ((g₀ (W + t • d) - g₀ W) / t)
            (max ((g₁ (W + t • d) - g₁ W) / t) ((g₂ (W + t • d) - g₂ W) / t)) :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hmul := (div_le_iff₀ ht0).1 hle
      linarith [heq₁]
    · have hle : (g₂ (W + t • d) - g₂ W) / t ≤
          max ((g₀ (W + t • d) - g₀ W) / t)
            (max ((g₁ (W + t • d) - g₁ W) / t) ((g₂ (W + t • d) - g₂ W) / t)) :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hmul := (div_le_iff₀ ht0).1 hle
      linarith [heq₂]

/-! ### Counterexample 1: Smooth Exact-Interpolation Degeneracy (`Δ(W) = 0`) -/

/-- Counterexample showing that at an exact-interpolation global minimizer (`maxDeviation = 0`)
with smooth strictly increasing activation `id`, `W = 0` is inf-stationary yet
`negActiveStrictSet` is empty, so the convex hulls of the active positive-branch and
strictly-negative-branch gradients are disjoint. -/
theorem counterexample_thm_smooth_zero_deviation :
    let T : Fin 1 → EuclideanSpace ℝ (Fin 0) := fun _ ↦ 0
    let f : Fin 1 → ℝ := fun _ ↦ 0
    let W : EuclideanSpace ℝ (Fin (0 + 1)) := 0
    ContDiff ℝ 1 (id : ℝ → ℝ) ∧ StrictMono (id : ℝ → ℝ) ∧
      maxDeviation id T f W = 0 ∧
      Optimization.IsInfStationaryAt Set.univ (maxDeviation id T f) W ∧
      Disjoint
        (convexHull ℝ ((fun j ↦ deriv id ⟪W, augFeature (T j)⟫ • augFeature (T j)) ''
          (posActiveStrictSet id T f W : Set (Fin 1))))
        (convexHull ℝ ((fun j ↦ deriv id ⟪W, augFeature (T j)⟫ • augFeature (T j)) ''
          (negActiveStrictSet id T f W : Set (Fin 1)))) := by
  intro T f W
  let u : EuclideanSpace ℝ (Fin (0 + 1)) := augFeature (0 : EuclideanSpace ℝ (Fin 0))
  have hdev_eq : ∀ W' : EuclideanSpace ℝ (Fin (0 + 1)),
      maxDeviation id T f W' = |⟪u, W'⟫| := by
    intro W'
    rw [maxDeviation_eq_sup' (by norm_num : 0 < 1)]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup'_singleton, deviation_apply,
      id_eq, T, f, real_inner_comm u W', u, sub_zero]
  have hmax0 : maxDeviation id T f W = 0 := by
    rw [hdev_eq]; simp [W]
  have hstat : Optimization.IsInfStationaryAt Set.univ (maxDeviation id T f) W := by
    have hfun : maxDeviation id T f = fun W' ↦ |⟪u, W'⟫| := funext hdev_eq
    rw [hfun]
    refine ⟨convexHull ℝ {-u, u}, {0}, Optimization.hasQuasidifferentialAt_abs_inner_zero u, ?_⟩
    simp only [Set.neg_singleton, neg_zero, Set.singleton_subset_iff]
    have hzero : (0 : EuclideanSpace ℝ (Fin (0 + 1))) = (1 / 2 : ℝ) • (-u) + (1 / 2 : ℝ) • u := by
      module
    rw [hzero]
    exact (convex_convexHull ℝ {-u, u})
      (subset_convexHull ℝ {-u, u} (by simp))
      (subset_convexHull ℝ {-u, u} (by simp))
      (by norm_num) (by norm_num) (by norm_num)
  have hneg_empty : (negActiveStrictSet id T f W : Set (Fin 1)) = ∅ := by
    ext j
    fin_cases j
    simp [mem_negActiveStrictSet_iff, deviation_apply, W, f]
  refine ⟨contDiff_id, strictMono_id, hmax0, hstat, ?_⟩
  rw [hneg_empty, Set.image_empty, convexHull_empty]
  exact disjoint_bot_right

/-! ### Counterexample 2: Smooth Non-Monotone Activation (`Δ(W) > 0`) -/

/-- Counterexample showing that for a `C¹` smooth non-monotone activation `σ`, a local minimizer
(hence inf-stationary point) `W` with `0 < maxDeviation σ T f W` can have disjoint convex hulls
for the active positive-branch and negative-branch gradients. -/
theorem counterexample_thm_smooth_nonmonotone :
    ∃ (σ : ℝ → ℝ) (T : Fin 3 → EuclideanSpace ℝ (Fin 1)) (f : Fin 3 → ℝ)
      (W : EuclideanSpace ℝ (Fin (1 + 1))),
      ContDiff ℝ 1 σ ∧ ¬Monotone σ ∧ ¬Antitone σ ∧
      0 < maxDeviation σ T f W ∧
      Optimization.IsInfStationaryAt Set.univ (maxDeviation σ T f) W ∧
      Disjoint
        (convexHull ℝ ((fun j ↦ deriv σ ⟪W, augFeature (T j)⟫ • augFeature (T j)) ''
          (posActiveSet σ T f W : Set (Fin 3))))
        (convexHull ℝ ((fun j ↦ deriv σ ⟪W, augFeature (T j)⟫ • augFeature (T j)) ''
          (negActiveSet σ T f W : Set (Fin 3)))) := by
  let T : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
    ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1], WithLp.toLp 2 ![2]]
  let f : Fin 3 → ℝ := ![-1, -7 / 4, 1]
  let W : EuclideanSpace ℝ (Fin (1 + 1)) := WithLp.toLp 2 ![0, 1]
  have hinner0 : ⟪W, augFeature (T 0)⟫ = 0 := by
    rw [inner_augFeature, Fin.sum_univ_one]
    simp [W, T]
  have hinner1 : ⟪W, augFeature (T 1)⟫ = 1 := by
    rw [inner_augFeature, Fin.sum_univ_one]
    simp [W, T]
  have hinner2 : ⟪W, augFeature (T 2)⟫ = 2 := by
    rw [inner_augFeature, Fin.sum_univ_one]
    simp [W, T]
  have hdev0 : deviation nonmonoAct T f W 0 = 1 := by
    rw [deviation_apply, hinner0, nonmonoAct_zero]; simp [f]
  have hdev1 : deviation nonmonoAct T f W 1 = 1 := by
    rw [deviation_apply, hinner1, nonmonoAct_one]; simp [f]; norm_num
  have hdev2 : deviation nonmonoAct T f W 2 = -1 := by
    rw [deviation_apply, hinner2, nonmonoAct_two]; simp [f]
  have hmax : maxDeviation nonmonoAct T f W = 1 := by
    rw [maxDeviation_eq_sup' (by norm_num : 0 < 3)]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      fin_cases j
      · change |deviation nonmonoAct T f W 0| ≤ 1; rw [hdev0]; norm_num
      · change |deviation nonmonoAct T f W 1| ≤ 1; rw [hdev1]; norm_num
      · change |deviation nonmonoAct T f W 2| ≤ 1; rw [hdev2]; norm_num
    · have hle := Finset.le_sup' (f := fun j : Fin 3 ↦ |deviation nonmonoAct T f W j|)
        (Finset.mem_univ (0 : Fin 3))
      rw [hdev0, abs_one] at hle
      exact hle
  have hnot_mono : ¬Monotone nonmonoAct := by
    intro hm
    have hle := hm (zero_le_one : (0 : ℝ) ≤ 1)
    rw [nonmonoAct_zero, nonmonoAct_one] at hle
    norm_num at hle
  have hnot_anti : ¬Antitone nonmonoAct := by
    intro ha
    have hle := ha (one_le_two : (1 : ℝ) ≤ 2)
    rw [nonmonoAct_one, nonmonoAct_two] at hle
    norm_num at hle
  have hlocmin : IsLocalMin (maxDeviation nonmonoAct T f) W := by
    have hopen : IsOpen {W' : EuclideanSpace ℝ (Fin (1 + 1)) |
        1 / 4 < ⟪W', augFeature (T 2)⟫} :=
      isOpen_lt continuous_const (continuous_id.inner continuous_const)
    have hmem : W ∈ {W' : EuclideanSpace ℝ (Fin (1 + 1)) |
        1 / 4 < ⟪W', augFeature (T 2)⟫} := by
      change 1 / 4 < ⟪W, augFeature (T 2)⟫
      rw [hinner2]; norm_num
    refine Filter.eventually_of_mem (hopen.mem_nhds hmem) fun W' hW' ↦ ?_
    change 1 / 4 < ⟪W', augFeature (T 2)⟫ at hW'
    have hact_le : nonmonoAct ⟪W', augFeature (T 2)⟫ ≤ 0 := nonmonoAct_nonpos_of_quarter_lt hW'
    have hf2 : f 2 = 1 := by simp [f]
    have hdev2_le : deviation nonmonoAct T f W' 2 ≤ -1 := by
      rw [deviation_apply, hf2]; linarith
    have habs : 1 ≤ |deviation nonmonoAct T f W' 2| := by
      rw [abs_of_nonpos (by linarith)]; linarith
    rw [hmax]
    exact habs.trans (abs_deviation_le_maxDeviation nonmonoAct T f W' 2)
  have hqd : Optimization.IsQuasidifferentiableAt Set.univ (maxDeviation nonmonoAct T f) W := by
    let g₀ : EuclideanSpace ℝ (Fin (1 + 1)) → ℝ := fun W' ↦ nonmonoAct ⟪W', augFeature (T 0)⟫ - f 0
    let g₁ : EuclideanSpace ℝ (Fin (1 + 1)) → ℝ := fun W' ↦ nonmonoAct ⟪W', augFeature (T 1)⟫ - f 1
    let g₂ : EuclideanSpace ℝ (Fin (1 + 1)) → ℝ :=
      fun W' ↦ -(nonmonoAct ⟪W', augFeature (T 2)⟫ - f 2)
    have hinner_smooth : ∀ u : EuclideanSpace ℝ (Fin (1 + 1)),
        ContDiff ℝ 1 (fun W' : EuclideanSpace ℝ (Fin (1 + 1)) ↦ ⟪W', u⟫) := by
      intro u
      have heq : (fun W' : EuclideanSpace ℝ (Fin (1 + 1)) ↦ ⟪W', u⟫) = innerSL ℝ u := by
        ext W'; simp [real_inner_comm]
      rw [heq]
      exact (innerSL ℝ u).contDiff
    have hg₀_smooth : ContDiff ℝ 1 g₀ :=
      (contDiff_nonmonoAct.comp (hinner_smooth _)).sub contDiff_const
    have hg₁_smooth : ContDiff ℝ 1 g₁ :=
      (contDiff_nonmonoAct.comp (hinner_smooth _)).sub contDiff_const
    have hg₂_smooth : ContDiff ℝ 1 g₂ :=
      ((contDiff_nonmonoAct.comp (hinner_smooth _)).sub contDiff_const).neg
    have hg₀W : g₀ W = 1 := by simpa [g₀, deviation_apply] using hdev0
    have hg₁W : g₁ W = 1 := by simpa [g₁, deviation_apply] using hdev1
    have hg₂W : g₂ W = 1 := by
      have : -(deviation nonmonoAct T f W 2) = 1 := by linarith
      simpa [g₂, deviation_apply] using this
    obtain ⟨U, V, hUV⟩ := isQuasidifferentiableAt_max3_of_contDiffAt
      hg₀_smooth.contDiffAt hg₁_smooth.contDiffAt hg₂_smooth.contDiffAt hg₀W hg₁W hg₂W
    have hopen : IsOpen {W' : EuclideanSpace ℝ (Fin (1 + 1)) |
        0 < g₀ W' ∧ 0 < g₁ W' ∧ 0 < g₂ W'} :=
      (isOpen_lt continuous_const hg₀_smooth.continuous).inter
        ((isOpen_lt continuous_const hg₁_smooth.continuous).inter
          (isOpen_lt continuous_const hg₂_smooth.continuous))
    have hmem : W ∈ {W' : EuclideanSpace ℝ (Fin (1 + 1)) |
        0 < g₀ W' ∧ 0 < g₁ W' ∧ 0 < g₂ W'} :=
      ⟨by linarith, by linarith, by linarith⟩
    have hev : (fun W' ↦ max (g₀ W') (max (g₁ W') (g₂ W'))) =ᶠ[𝓝 W]
        maxDeviation nonmonoAct T f := by
      refine Filter.eventually_of_mem (hopen.mem_nhds hmem) fun W' ⟨h0, h1, h2⟩ ↦ ?_
      rw [maxDeviation_eq_sup' (by norm_num : 0 < 3)]
      have hd₀ : |deviation nonmonoAct T f W' 0| = g₀ W' := by
        rw [deviation_apply]; exact abs_of_pos h0
      have hd₁ : |deviation nonmonoAct T f W' 1| = g₁ W' := by
        rw [deviation_apply]; exact abs_of_pos h1
      have hd₂ : |deviation nonmonoAct T f W' 2| = g₂ W' := by
        rw [deviation_apply]
        exact abs_of_neg (by linarith : nonmonoAct ⟪W', augFeature (T 2)⟫ - f 2 < 0)
      refine le_antisymm ?_ ?_
      · refine max_le ?_ (max_le ?_ ?_)
        · rw [← hd₀]; exact Finset.le_sup' (fun j : Fin 3 ↦ |deviation nonmonoAct T f W' j|)
            (Finset.mem_univ 0)
        · rw [← hd₁]; exact Finset.le_sup' (fun j : Fin 3 ↦ |deviation nonmonoAct T f W' j|)
            (Finset.mem_univ 1)
        · rw [← hd₂]; exact Finset.le_sup' (fun j : Fin 3 ↦ |deviation nonmonoAct T f W' j|)
            (Finset.mem_univ 2)
      · refine Finset.sup'_le _ _ fun j _ ↦ ?_
        fin_cases j
        · exact hd₀.symm ▸ le_max_left _ _
        · exact hd₁.symm ▸ (le_max_left _ _).trans (le_max_right _ _)
        · exact hd₂.symm ▸ (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨U, V, hUV.congr_of_eventuallyEq hev⟩
  have hstat : Optimization.IsInfStationaryAt Set.univ (maxDeviation nonmonoAct T f) W :=
    hlocmin.isInfStationaryAt hqd
  have hpos_set : posActiveSet nonmonoAct T f W = {0, 1} := by
    ext j
    rw [mem_posActiveSet_iff, hmax]
    fin_cases j
    · change deviation nonmonoAct T f W 0 = 1 ↔ (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))
      rw [hdev0]; simp
    · change deviation nonmonoAct T f W 1 = 1 ↔ (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))
      rw [hdev1]; simp
    · change deviation nonmonoAct T f W 2 = 1 ↔ (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))
      rw [hdev2]; simp; norm_num
  have hneg_set : negActiveSet nonmonoAct T f W = {2} := by
    ext j
    rw [mem_negActiveSet_iff, hmax]
    fin_cases j
    · change -deviation nonmonoAct T f W 0 = 1 ↔ (0 : Fin 3) ∈ ({2} : Finset (Fin 3))
      rw [hdev0]; simp; norm_num
    · change -deviation nonmonoAct T f W 1 = 1 ↔ (1 : Fin 3) ∈ ({2} : Finset (Fin 3))
      rw [hdev1]; simp; norm_num
    · change -deviation nonmonoAct T f W 2 = 1 ↔ (2 : Fin 3) ∈ ({2} : Finset (Fin 3))
      rw [hdev2]; simp
  have hpos_img : ((fun j ↦ deriv nonmonoAct ⟪W, augFeature (T j)⟫ • augFeature (T j)) ''
      (posActiveSet nonmonoAct T f W : Set (Fin 3))) =
      {augFeature (T 0), (-1 / 4 : ℝ) • augFeature (T 1)} := by
    rw [hpos_set]
    ext v
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
      hinner0, hinner1, deriv_nonmonoAct_zero, deriv_nonmonoAct_one, one_smul]
  have hneg_img : ((fun j ↦ deriv nonmonoAct ⟪W, augFeature (T j)⟫ • augFeature (T j)) ''
      (negActiveSet nonmonoAct T f W : Set (Fin 3))) = {0} := by
    rw [hneg_set]
    ext v
    simp only [Finset.coe_singleton, Set.image_singleton, hinner2, deriv_nonmonoAct_two, zero_smul]
  have hdisj : Disjoint
      (convexHull ℝ ((fun j ↦ deriv nonmonoAct ⟪W, augFeature (T j)⟫ • augFeature (T j)) ''
        (posActiveSet nonmonoAct T f W : Set (Fin 3))))
      (convexHull ℝ ((fun j ↦ deriv nonmonoAct ⟪W, augFeature (T j)⟫ • augFeature (T j)) ''
        (negActiveSet nonmonoAct T f W : Set (Fin 3)))) := by
    rw [hpos_img, hneg_img, convexHull_singleton, Set.disjoint_singleton_right]
    have hplane : convexHull ℝ ({augFeature (T 0), (-1 / 4 : ℝ) • augFeature (T 1)} :
        Set (EuclideanSpace ℝ (Fin (1 + 1)))) ⊆
        {v : EuclideanSpace ℝ (Fin (1 + 1)) | v 0 - 5 * v 1 = 1} := by
      refine convexHull_min ?_ ?_
      · intro v hv
        rcases Set.mem_insert_iff.1 hv with rfl | hv'
        · change augFeature (T 0) 0 - 5 * augFeature (T 0) 1 = 1
          rw [augFeature_zero, show (1 : Fin 2) = (0 : Fin 1).succ from rfl, augFeature_succ]
          simp [T]
        · rw [Set.mem_singleton_iff.1 hv']
          change ((-1 / 4 : ℝ) • augFeature (T 1)) 0 - 5 * ((-1 / 4 : ℝ) • augFeature (T 1)) 1 = 1
          simp only [PiLp.smul_apply, smul_eq_mul, augFeature_zero,
            show (1 : Fin 2) = (0 : Fin 1).succ from rfl, augFeature_succ]
          simp [T]; norm_num
      · intro x hx y hy a b ha hb hab
        change x 0 - 5 * x 1 = 1 at hx
        change y 0 - 5 * y 1 = 1 at hy
        change (a • x + b • y) 0 - 5 * (a • x + b • y) 1 = 1
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination a * hx + b * hy + hab
    intro h0
    have heq0 := hplane h0
    change (0 : EuclideanSpace ℝ (Fin (1 + 1))) 0 - 5 * (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 = 1
      at heq0
    simp at heq0
  exact ⟨nonmonoAct, T, f, W, contDiff_nonmonoAct, hnot_mono, hnot_anti, by linarith, hstat, hdisj⟩

/-! ### Counterexample 3: Omitted `0 < α` Hypothesis for Leaky ReLU Equivalence -/

/-- Counterexample showing that without `0 < α` on the Leaky ReLU slope (specifically at `α = 0`,
standard ReLU), two distinct target functions `f₁ ≠ f₂` and parameter vectors `W₁, W₂` can have
identical maximal deviation and active index sets (`posActiveSet`, `negActiveSet`,
`posActiveStrictSet`, `negActiveStrictSet`), while `W₂` is inf-stationary and `W₁` is not. -/
theorem counterexample_thm_leakyReLU_distinct_weights :
    let α : ℝ := 0
    let T : Fin 1 → EuclideanSpace ℝ (Fin 0) := fun _ ↦ 0
    let W₁ : EuclideanSpace ℝ (Fin (0 + 1)) := WithLp.toLp 2 ![1]
    let W₂ : EuclideanSpace ℝ (Fin (0 + 1)) := WithLp.toLp 2 ![-1]
    let f₁ : Fin 1 → ℝ := fun _ ↦ 0
    let f₂ : Fin 1 → ℝ := fun _ ↦ -1
    f₁ ≠ f₂ ∧
      maxDeviation (leakyRelu α) T f₁ W₁ = maxDeviation (leakyRelu α) T f₂ W₂ ∧
      posActiveSet (leakyRelu α) T f₁ W₁ = posActiveSet (leakyRelu α) T f₂ W₂ ∧
      negActiveSet (leakyRelu α) T f₁ W₁ = negActiveSet (leakyRelu α) T f₂ W₂ ∧
      posActiveStrictSet (leakyRelu α) T f₁ W₁ = posActiveStrictSet (leakyRelu α) T f₂ W₂ ∧
      negActiveStrictSet (leakyRelu α) T f₁ W₁ = negActiveStrictSet (leakyRelu α) T f₂ W₂ ∧
      ¬Optimization.IsInfStationaryAt Set.univ (maxDeviation (leakyRelu α) T f₁) W₁ ∧
      Optimization.IsInfStationaryAt Set.univ (maxDeviation (leakyRelu α) T f₂) W₂ := by
  intro α T W₁ W₂ f₁ f₂
  have hne : f₁ ≠ f₂ := by
    intro h
    have h0 : f₁ 0 = f₂ 0 := congrFun h 0
    simp [f₁, f₂] at h0
  have hmax₁ : maxDeviation (leakyRelu α) T f₁ W₁ = 1 := by
    rw [maxDeviation_eq_sup' (by norm_num : 0 < 1)]
    simp [deviation_apply, leakyRelu_apply, inner_augFeature, α, W₁, f₁]
  have hmax₂ : maxDeviation (leakyRelu α) T f₂ W₂ = 1 := by
    rw [maxDeviation_eq_sup' (by norm_num : 0 < 1)]
    simp [deviation_apply, leakyRelu_apply, inner_augFeature, α, W₂, f₂]
  have hpos_eq : posActiveSet (leakyRelu α) T f₁ W₁ = posActiveSet (leakyRelu α) T f₂ W₂ := by
    ext j
    fin_cases j
    simp [mem_posActiveSet_iff, deviation_apply, leakyRelu_apply, inner_augFeature, α, W₁, W₂,
      f₁, f₂, hmax₁, hmax₂]
  have hneg_eq : negActiveSet (leakyRelu α) T f₁ W₁ = negActiveSet (leakyRelu α) T f₂ W₂ := by
    ext j
    fin_cases j
    simp [mem_negActiveSet_iff, deviation_apply, leakyRelu_apply, inner_augFeature, α, W₁, W₂,
      f₁, f₂, hmax₁, hmax₂]
  have hpos_strict_eq :
      posActiveStrictSet (leakyRelu α) T f₁ W₁ = posActiveStrictSet (leakyRelu α) T f₂ W₂ := by
    ext j
    fin_cases j
    simp [mem_posActiveStrictSet_iff, deviation_apply, leakyRelu_apply, inner_augFeature, α,
      W₁, W₂, f₁, f₂, hmax₁, hmax₂]
  have hneg_strict_eq :
      negActiveStrictSet (leakyRelu α) T f₁ W₁ = negActiveStrictSet (leakyRelu α) T f₂ W₂ := by
    ext j
    fin_cases j
    simp [mem_negActiveStrictSet_iff, deviation_apply, leakyRelu_apply, inner_augFeature, α,
      W₁, W₂, f₁, f₂, hmax₁, hmax₂]
  let u : EuclideanSpace ℝ (Fin (0 + 1)) := augFeature (0 : EuclideanSpace ℝ (Fin 0))
  have hnot_stat₁ :
      ¬Optimization.IsInfStationaryAt Set.univ (maxDeviation (leakyRelu α) T f₁) W₁ := by
    have hopen : IsOpen {W' : EuclideanSpace ℝ (Fin (0 + 1)) | 0 < ⟪u, W'⟫} :=
      isOpen_lt continuous_const (continuous_const.inner continuous_id)
    have hmem : W₁ ∈ {W' : EuclideanSpace ℝ (Fin (0 + 1)) | 0 < ⟪u, W'⟫} := by
      change (0 : ℝ) < ⟪u, W₁⟫
      rw [real_inner_comm, inner_augFeature, Fin.sum_univ_zero]
      simp [W₁]
    have hev : maxDeviation (leakyRelu α) T f₁ =ᶠ[𝓝 W₁]
        fun W' : EuclideanSpace ℝ (Fin (0 + 1)) ↦ ⟪u, W'⟫ := by
      refine Filter.eventually_of_mem (hopen.mem_nhds hmem) fun W' hW' ↦ ?_
      change 0 < ⟪u, W'⟫ at hW'
      have hW'u : 0 < ⟪W', u⟫ := by rwa [real_inner_comm]
      rw [maxDeviation_eq_sup' (by norm_num : 0 < 1)]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup'_singleton, deviation_apply,
        leakyRelu_apply, α, zero_mul, f₁, sub_zero, T]
      change |max 0 ⟪W', u⟫| = ⟪u, W'⟫
      rw [max_eq_right hW'u.le, abs_of_pos hW'u, real_inner_comm]
    have hlin_qd : Optimization.HasQuasidifferentialAt Set.univ
        (fun W' : EuclideanSpace ℝ (Fin (0 + 1)) ↦ ⟪u, W'⟫) W₁ {u} {0} := by
      have hlip : VariationalAnalysis.IsLocallyLipschitzAt
          (fun W' : EuclideanSpace ℝ (Fin (0 + 1)) ↦ ⟪u, W'⟫) W₁ :=
        VariationalAnalysis.isLocallyLipschitzAt_iff.2
          ⟨‖u‖, VariationalAnalysis.isLocallyLipschitzWithAt_iff.2
            ⟨norm_nonneg u, Set.univ, Filter.univ_mem, fun y _ z _ ↦ by
              rw [← inner_sub_right]
              exact abs_real_inner_le_norm u (y - z)⟩⟩
      exact Optimization.hasQuasidifferentialAt_singleton_sub_of_hasFDerivAt_innerSL
        isOpen_univ (Set.mem_univ W₁) hlip (innerSL ℝ u).hasFDerivAt
    have hqd₁ := hlin_qd.congr_of_eventuallyEq hev.symm
    rw [hqd₁.isInfStationaryAt_iff]
    simp only [Set.neg_singleton, neg_zero, Set.singleton_subset_iff, Set.mem_singleton_iff]
    intro h0
    have hcoord : (0 : EuclideanSpace ℝ (Fin (0 + 1))) 0 = u 0 := congrArg (fun v ↦ v 0) h0
    simp [u] at hcoord
  have hstat₂ :
      Optimization.IsInfStationaryAt Set.univ (maxDeviation (leakyRelu α) T f₂) W₂ := by
    have hopen : IsOpen {W' : EuclideanSpace ℝ (Fin (0 + 1)) | ⟪u, W'⟫ < 0} :=
      isOpen_lt (continuous_const.inner continuous_id) continuous_const
    have hmem : W₂ ∈ {W' : EuclideanSpace ℝ (Fin (0 + 1)) | ⟪u, W'⟫ < 0} := by
      change ⟪u, W₂⟫ < 0
      rw [real_inner_comm, inner_augFeature, Fin.sum_univ_zero]
      simp [W₂]
    have hev : maxDeviation (leakyRelu α) T f₂ =ᶠ[𝓝 W₂]
        fun _ : EuclideanSpace ℝ (Fin (0 + 1)) ↦ (1 : ℝ) := by
      refine Filter.eventually_of_mem (hopen.mem_nhds hmem) fun W' hW' ↦ ?_
      change ⟪u, W'⟫ < 0 at hW'
      have hW'u : ⟪W', u⟫ < 0 := by rwa [real_inner_comm]
      rw [maxDeviation_eq_sup' (by norm_num : 0 < 1)]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup'_singleton, deviation_apply,
        leakyRelu_apply, α, zero_mul, f₂, sub_neg_eq_add, T]
      change |max 0 ⟪W', u⟫ + 1| = 1
      rw [max_eq_left hW'u.le, zero_add, abs_one]
    have hqd₂ :=
      (Optimization.hasQuasidifferentialAt_const isOpen_univ
        (Set.mem_univ W₂) 1).congr_of_eventuallyEq hev.symm
    refine ⟨{0}, {0}, hqd₂, ?_⟩
    simp
  exact ⟨hne, hmax₁.trans hmax₂.symm, hpos_eq, hneg_eq, hpos_strict_eq, hneg_strict_eq,
    hnot_stat₁, hstat₂⟩

/-! ### Counterexample 4: `ε`-Suboptimal Bisection Output Need Not Be Inf-Stationary -/

/-- Counterexample showing that for every `ε > 0`, a parameter vector `W` whose objective value
`maxDeviation (leakyRelu (1 / 2)) T f W` lies within `ε` of the global minimum `0` need not be
inf-stationary. -/
theorem counterexample_cor_stepbystep_eps_not_stationary {ε : ℝ} (hε : 0 < ε) :
    let α : ℝ := 1 / 2
    let T : Fin 1 → EuclideanSpace ℝ (Fin 0) := fun _ ↦ 0
    let f : Fin 1 → ℝ := fun _ ↦ 0
    let W : EuclideanSpace ℝ (Fin (0 + 1)) := WithLp.toLp 2 ![ε / 2]
    maxDeviation (leakyRelu α) T f W < ε ∧
      ¬Optimization.IsInfStationaryAt Set.univ (maxDeviation (leakyRelu α) T f) W := by
  intro α T f W
  have hW0 : W 0 = ε / 2 := by simp [W]
  have hmax : maxDeviation (leakyRelu α) T f W = ε / 2 := by
    rw [maxDeviation_eq_sup' (by norm_num : 0 < 1)]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup'_singleton, deviation_apply,
      leakyRelu_apply, inner_augFeature, Fin.sum_univ_zero, add_zero, hW0, α, f, sub_zero, T]
    rw [max_eq_right (by linarith), abs_of_pos (by linarith)]
  refine ⟨by linarith, ?_⟩
  let u : EuclideanSpace ℝ (Fin (0 + 1)) := augFeature (0 : EuclideanSpace ℝ (Fin 0))
  have hopen : IsOpen {W' : EuclideanSpace ℝ (Fin (0 + 1)) | 0 < ⟪u, W'⟫} :=
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have hmem : W ∈ {W' : EuclideanSpace ℝ (Fin (0 + 1)) | 0 < ⟪u, W'⟫} := by
    change 0 < ⟪u, W⟫
    rw [real_inner_comm, inner_augFeature, Fin.sum_univ_zero, add_zero, hW0]
    linarith
  have hev : maxDeviation (leakyRelu α) T f =ᶠ[𝓝 W]
      fun W' : EuclideanSpace ℝ (Fin (0 + 1)) ↦ ⟪u, W'⟫ := by
    refine Filter.eventually_of_mem (hopen.mem_nhds hmem) fun W' hW' ↦ ?_
    change 0 < ⟪u, W'⟫ at hW'
    have hW'u : 0 < ⟪W', u⟫ := by rwa [real_inner_comm]
    rw [maxDeviation_eq_sup' (by norm_num : 0 < 1)]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup'_singleton, deviation_apply,
      leakyRelu_apply, α, f, sub_zero, T]
    change |max (1 / 2 * ⟪W', u⟫) ⟪W', u⟫| = ⟪u, W'⟫
    rw [max_eq_right (by linarith), abs_of_pos hW'u, real_inner_comm]
  have hlin_qd : Optimization.HasQuasidifferentialAt Set.univ
      (fun W' : EuclideanSpace ℝ (Fin (0 + 1)) ↦ ⟪u, W'⟫) W {u} {0} := by
    have hlip : VariationalAnalysis.IsLocallyLipschitzAt
        (fun W' : EuclideanSpace ℝ (Fin (0 + 1)) ↦ ⟪u, W'⟫) W :=
      VariationalAnalysis.isLocallyLipschitzAt_iff.2
        ⟨‖u‖, VariationalAnalysis.isLocallyLipschitzWithAt_iff.2
          ⟨norm_nonneg u, Set.univ, Filter.univ_mem, fun y _ z _ ↦ by
            rw [← inner_sub_right]
            exact abs_real_inner_le_norm u (y - z)⟩⟩
    exact Optimization.hasQuasidifferentialAt_singleton_sub_of_hasFDerivAt_innerSL
      isOpen_univ (Set.mem_univ W) hlip (innerSL ℝ u).hasFDerivAt
  have hqd := hlin_qd.congr_of_eventuallyEq hev.symm
  rw [hqd.isInfStationaryAt_iff]
  simp only [Set.neg_singleton, neg_zero, Set.singleton_subset_iff, Set.mem_singleton_iff]
  intro h0
  have hcoord : (0 : EuclideanSpace ℝ (Fin (0 + 1))) 0 = u 0 := congrArg (fun v ↦ v 0) h0
  simp [u] at hcoord

/-! ### Counterexample 5: Strictly Increasing Smooth Scaled-Gradient Failure (`Theorem 5.1`) -/

/-- Counterexample showing that even for a `C¹` strictly increasing activation function `σ` with
`0 < deriv σ z` everywhere (here `σ(z) = z ^ 3 + z`), an inf-stationary point `W` with
`0 < maxDeviation σ T f W` can have disjoint convex hulls for the active positive-branch and
negative-branch scaled gradients `deriv σ ⟪W, augFeature (T j)⟫ • augFeature (T j)`. -/
theorem counterexample_thm_smooth_strictMono_scaled_grad :
    ∃ (σ : ℝ → ℝ) (T : Fin 3 → EuclideanSpace ℝ (Fin 1)) (f : Fin 3 → ℝ)
      (W : EuclideanSpace ℝ (Fin (1 + 1))),
      ContDiff ℝ 1 σ ∧ StrictMono σ ∧ (∀ z : ℝ, 0 < deriv σ z) ∧
      0 < maxDeviation σ T f W ∧
      Optimization.IsInfStationaryAt Set.univ (maxDeviation σ T f) W ∧
      Disjoint
        (convexHull ℝ ((fun j ↦ deriv σ ⟪W, augFeature (T j)⟫ • augFeature (T j)) ''
          (posActiveSet σ T f W : Set (Fin 3))))
        (convexHull ℝ ((fun j ↦ deriv σ ⟪W, augFeature (T j)⟫ • augFeature (T j)) ''
          (negActiveSet σ T f W : Set (Fin 3)))) := by
  let σ : ℝ → ℝ := fun z ↦ z ^ 3 + z
  let T : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
    ![WithLp.toLp 2 ![-1], WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]
  let f : Fin 3 → ℝ := ![-3, 1, 1]
  let W : EuclideanSpace ℝ (Fin (1 + 1)) := WithLp.toLp 2 ![0, 1]
  have hσ_cd : ContDiff ℝ 1 σ :=
    (contDiff_id.pow 3).add contDiff_id
  have hhasDeriv : ∀ z : ℝ, HasDerivAt σ (3 * z ^ 2 + 1) z := fun z ↦ by
    simpa [σ, Pi.add_def] using (hasDerivAt_pow 3 z).add (hasDerivAt_id z)
  have hderiv : ∀ z : ℝ, deriv σ z = 3 * z ^ 2 + 1 := fun z ↦ (hhasDeriv z).deriv
  have hderiv_pos : ∀ z : ℝ, 0 < deriv σ z := fun z ↦ by
    rw [hderiv z]; positivity
  have hσ_mono : StrictMono σ := fun a b hab ↦ by
    have hdiff : σ b - σ a = (b - a) * ((a + b / 2) ^ 2 + 3 / 4 * b ^ 2 + 1) := by
      dsimp only [σ]; ring
    have hquad : 0 < (a + b / 2) ^ 2 + 3 / 4 * b ^ 2 + 1 := by positivity
    linarith [mul_pos (sub_pos.2 hab) hquad]
  have hinner0 : ⟪W, augFeature (T 0)⟫ = -1 := by
    rw [inner_augFeature]; simp [W, T]
  have hinner1 : ⟪W, augFeature (T 1)⟫ = 0 := by
    rw [inner_augFeature]; simp [W, T]
  have hinner2 : ⟪W, augFeature (T 2)⟫ = 1 := by
    rw [inner_augFeature]; simp [W, T]
  have hdev0 : deviation σ T f W 0 = 1 := by
    rw [deviation_apply, hinner0]; norm_num [σ, f]
  have hdev1 : deviation σ T f W 1 = -1 := by
    rw [deviation_apply, hinner1]; norm_num [σ, f]
  have hdev2 : deviation σ T f W 2 = 1 := by
    rw [deviation_apply, hinner2]; norm_num [σ, f]
  have hmax : maxDeviation σ T f W = 1 := by
    rw [maxDeviation_eq_sup' (by norm_num : 0 < 3)]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      fin_cases j
      · change |deviation σ T f W 0| ≤ 1; rw [hdev0]; norm_num
      · change |deviation σ T f W 1| ≤ 1; rw [hdev1]; norm_num
      · change |deviation σ T f W 2| ≤ 1; rw [hdev2]; norm_num
    · have hle := Finset.le_sup' (fun j : Fin 3 ↦ |deviation σ T f W j|) (Finset.mem_univ 0)
      rw [hdev0, abs_one] at hle
      exact hle
  have hpos_set : posActiveSet σ T f W = {0, 2} := by
    ext j
    rw [mem_posActiveSet_iff, hmax]
    fin_cases j
    · change deviation σ T f W 0 = 1 ↔ (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3))
      rw [hdev0]; simp
    · change deviation σ T f W 1 = 1 ↔ (1 : Fin 3) ∈ ({0, 2} : Finset (Fin 3))
      rw [hdev1]; simp; norm_num
    · change deviation σ T f W 2 = 1 ↔ (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3))
      rw [hdev2]; simp
  have hneg_set : negActiveSet σ T f W = {1} := by
    ext j
    rw [mem_negActiveSet_iff, hmax]
    fin_cases j
    · change -deviation σ T f W 0 = 1 ↔ (0 : Fin 3) ∈ ({1} : Finset (Fin 3))
      rw [hdev0]; simp; norm_num
    · change -deviation σ T f W 1 = 1 ↔ (1 : Fin 3) ∈ ({1} : Finset (Fin 3))
      rw [hdev1]; simp
    · change -deviation σ T f W 2 = 1 ↔ (2 : Fin 3) ∈ ({1} : Finset (Fin 3))
      rw [hdev2]; simp; norm_num
  have hstat : Optimization.IsInfStationaryAt Set.univ (maxDeviation σ T f) W := by
    rw [thm_smooth (by norm_num : 0 < 3) hσ_cd T f W (fun j _ ↦ hderiv_pos _),
      Set.not_disjoint_iff]
    refine ⟨augFeature (T 1), ?_, ?_⟩
    · have havg : augFeature (T 1) =
          (1 / 2 : ℝ) • augFeature (T 0) + (1 / 2 : ℝ) • augFeature (T 2) := by
        ext i
        fin_cases i
        · simp [augFeature_zero]; norm_num
        · change augFeature (T 1) (0 : Fin 1).succ =
            ((1 / 2 : ℝ) • augFeature (T 0) + (1 / 2 : ℝ) • augFeature (T 2)) (0 : Fin 1).succ
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, augFeature_succ]
          simp [T]
      rw [havg]
      exact (convex_convexHull ℝ
        ((fun i ↦ augFeature (T i)) '' (posActiveSet σ T f W : Set (Fin 3))))
        (subset_convexHull ℝ _ ⟨0, by simp [hpos_set], rfl⟩)
        (subset_convexHull ℝ _ ⟨2, by simp [hpos_set], rfl⟩)
        (by norm_num) (by norm_num) (by norm_num)
    · exact subset_convexHull ℝ _ ⟨1, by simp [hneg_set], rfl⟩
  have hdisj : Disjoint
      (convexHull ℝ ((fun j ↦ deriv σ ⟪W, augFeature (T j)⟫ • augFeature (T j)) ''
        (posActiveSet σ T f W : Set (Fin 3))))
      (convexHull ℝ ((fun j ↦ deriv σ ⟪W, augFeature (T j)⟫ • augFeature (T j)) ''
        (negActiveSet σ T f W : Set (Fin 3)))) := by
    let Hpos : Set (EuclideanSpace ℝ (Fin (1 + 1))) := {v | v 0 = 4}
    let Hneg : Set (EuclideanSpace ℝ (Fin (1 + 1))) := {v | v 0 = 1}
    have hHpos_conv : Convex ℝ Hpos := by
      intro x hx y hy a b _ _ hab
      change (a • x + b • y) 0 = 4
      change x 0 = 4 at hx; change y 0 = 4 at hy
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx, hy]
      linarith
    have hHneg_conv : Convex ℝ Hneg := by
      intro x hx y hy a b _ _ hab
      change (a • x + b • y) 0 = 1
      change x 0 = 1 at hx; change y 0 = 1 at hy
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx, hy]
      linarith
    have hsub_pos :
        ((fun j ↦ deriv σ ⟪W, augFeature (T j)⟫ • augFeature (T j)) ''
          (posActiveSet σ T f W : Set (Fin 3))) ⊆ Hpos := by
      rintro _ ⟨j, hj, rfl⟩
      rw [hpos_set, Finset.coe_insert, Finset.coe_singleton] at hj
      change (deriv σ ⟪W, augFeature (T j)⟫ • augFeature (T j)) 0 = 4
      rw [PiLp.smul_apply, smul_eq_mul, augFeature_zero, mul_one]
      rcases hj with rfl | rfl
      · rw [hinner0, hderiv]; norm_num
      · rw [hinner2, hderiv]; norm_num
    have hsub_neg :
        ((fun j ↦ deriv σ ⟪W, augFeature (T j)⟫ • augFeature (T j)) ''
          (negActiveSet σ T f W : Set (Fin 3))) ⊆ Hneg := by
      rintro _ ⟨j, hj, rfl⟩
      rw [hneg_set, Finset.coe_singleton, Set.mem_singleton_iff] at hj
      subst hj
      change (deriv σ ⟪W, augFeature (T 1)⟫ • augFeature (T 1)) 0 = 1
      rw [PiLp.smul_apply, smul_eq_mul, augFeature_zero, mul_one, hinner1, hderiv]
      norm_num
    rw [Set.disjoint_left]
    intro v hv_pos hv_neg
    have hv4 : v 0 = 4 := convexHull_min hsub_pos hHpos_conv hv_pos
    have hv1 : v 0 = 1 := convexHull_min hsub_neg hHneg_conv hv_neg
    linarith
  exact ⟨σ, T, f, W, hσ_cd, hσ_mono, hderiv_pos, by rw [hmax]; norm_num, hstat, hdisj⟩

/-! ### Counterexample 6: Bounded Sigmoid Out-of-Range Bisection Bounds (`Appendix`) -/

/-- Counterexample showing that for a bounded strictly increasing smooth sigmoid
`σ(x) = (1 + Real.exp (-x))⁻¹` (`main.tex:205`), `bisectionFeasible σ T f L` can hold at a
level `L ≥ 0` even when `f j - L ∉ Set.range σ` and `f j + L ∉ Set.range σ`, so the literal
`σ⁻¹(f j ± L)` bounds (`main.tex:455-458`) have no real preimages while
`bisectionFeasible_iff_linear_bounds_of_strictMono_continuous` applies unconditionally. -/
theorem counterexample_bisection_bounded_sigmoid_out_of_range :
    let σ : ℝ → ℝ := fun x ↦ (1 + Real.exp (-x))⁻¹
    let T : Fin 2 → EuclideanSpace ℝ (Fin 0) := fun _ ↦ 0
    let f : Fin 2 → ℝ := ![0, 1]
    let L : ℝ := 1 / 2
    ContDiff ℝ 1 σ ∧ StrictMono σ ∧ (∀ x : ℝ, 0 < σ x ∧ σ x < 1) ∧
      bisectionFeasible σ T f L ∧
      f 0 - L ∉ Set.range σ ∧ f 1 + L ∉ Set.range σ := by
  intro σ T f L
  have hden_pos : ∀ x : ℝ, 0 < 1 + Real.exp (-x) := fun x ↦ by
    linarith [Real.exp_pos (-x)]
  have hσ_cd : ContDiff ℝ 1 σ := by
    have hden : ContDiff ℝ 1 (fun x : ℝ ↦ 1 + Real.exp (-x)) :=
      contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)
    exact hden.inv (fun x ↦ (hden_pos x).ne')
  have hσ_mono : StrictMono σ := by
    intro a b hab
    have hle : 1 + Real.exp (-b) < 1 + Real.exp (-a) := by
      linarith [Real.exp_lt_exp.2 (neg_lt_neg hab)]
    exact inv_strictAnti₀ (hden_pos b) hle
  have hσ_bounds : ∀ x : ℝ, 0 < σ x ∧ σ x < 1 := fun x ↦ by
    refine ⟨inv_pos.2 (hden_pos x), ?_⟩
    have hgt1 : 1 < 1 + Real.exp (-x) := by linarith [Real.exp_pos (-x)]
    exact inv_lt_one_of_one_lt₀ hgt1
  have hfeas : bisectionFeasible σ T f L := by
    refine bisectionFeasible_iff.2 ⟨0, (maxDeviation_le_iff σ T f 0 (by norm_num [L])).2 fun j ↦ ?_⟩
    have hσ0 : σ 0 = 1 / 2 := by norm_num [σ]
    rw [deviation_apply, inner_zero_left, hσ0]
    fin_cases j
    · simp [f, L]
    · simp [f, L]; norm_num
  have h0_out : f 0 - L ∉ Set.range σ := by
    rintro ⟨x, hx⟩
    have hx_pos := (hσ_bounds x).1
    simp [f, L] at hx
    linarith
  have h1_out : f 1 + L ∉ Set.range σ := by
    rintro ⟨x, hx⟩
    have hx_lt := (hσ_bounds x).2
    simp [f, L] at hx
    linarith
  exact ⟨hσ_cd, hσ_mono, hσ_bounds, hfeas, h0_out, h1_out⟩

end Papers.arxiv_2503_01860
