module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Barker, Le Xuan Dong, Vu Trong
   Luong, Nguyen Duong Toan, "Traveling waves in nonclassical diffusion equations",
   arXiv:2510.22349, https://arxiv.org/abs/2510.22349. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2510_22349.UpperLowerSolutions

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Section 3 (Part IV): Monotone Iteration Method and Traveling-Wave Existence

This module formalizes Subsection 3.1 (*Monotone Iteration method*) of Barker, Dong, Luong, and
Toan, "Traveling waves in nonclassical diffusion equations" (`arXiv:2510.22349`, lines 979–1342):

1. **Weighted profile space `GammaWeighted` and order intervals `GammaOrderInterval`** (Lemma
   3.7): nonemptiness (`gammaWeighted_nonempty`), convexity (`gammaWeighted_convex`),
   and boundedness (`gammaWeighted_bounded`, `norm_le_of_mem_gammaWeighted`) of `GammaWeighted μ K`
   in the Banach space `B_mu μ`. For `μ > 0`, `GammaWeighted μ K` itself is not closed in `B_mu μ`,
   whereas for any ordered pair `underline_ϕ, overline_ϕ : B_mu μ`, the order interval
   `GammaOrderInterval underline_ϕ overline_ϕ` is closed (`gammaOrderInterval_isClosed`), convex
   (`gammaOrderInterval_convex`), nonempty (`gammaOrderInterval_nonempty`), bounded
   (`gammaOrderInterval_isBounded`), and contained in `GammaWeighted μ K` when
   `underline_ϕ, overline_ϕ ∈ GammaWeighted μ K` (`gammaOrderInterval_subset_gammaWeighted`).
2. **Weighted nonlinear operator `F_weighted` and compactness** (Lemma 3.8): global
   Lipschitz continuity of `H_weighted` (`lipschitzWith_H_weighted`), compatibility of `F_weighted`
   with `F_op` (`F_weighted_eq_F_op`) and Green-kernel convolution
   (`F_weighted_eq_greenConvolution`), order preservation (`F_weighted_monotoneOn`) and invariance
   (`F_weighted_mapsTo_gammaWeighted`), global Lipschitz continuity and continuity on `B_mu μ`
   (`F_weighted_lipschitzWith`, `F_weighted_continuous`), and relative compactness of
   `F_weighted '' GammaWeighted μ K` (`F_weighted_isCompact_closure_image`) via Arzelà–Ascoli on
   compact intervals and exponential tail decay.
3. **Existence between ordered upper and lower solutions** (Theorem 3.9):
   `exists_travelingWave_between_upper_lower`, proved via Schauder's fixed-point theorem
   (`TauCeti.schauderFixedPoint_closedConvex_continuousOn`) on `GammaOrderInterval`.
4. **Asymptotic vanishing of derivatives at `+∞`** (Lemma 3.10 and Remark):
   `tendsto_deriv_zero_of_uniformContinuous_of_tendsto` and
   `tendsto_derivs_zero_of_memBCk_three_of_tendsto`.
5. **Existence without lower-solution asymptotics at `-∞`** (Theorem 3.11):
   `exists_travelingWave_of_lowerSolution_limit_pos`, proved via monotone iteration from
   `overline_ϕ`, subsequential convergence in `B_mu μ` from relative compactness, and exclusion of
   intermediate limits `0 < k < K` via `(C1)` and Lemma 3.10.

## Main declarations

* `Papers.arxiv_2510_22349.GammaWeighted`, `Papers.arxiv_2510_22349.gammaWeighted_def`,
  `Papers.arxiv_2510_22349.mem_gammaWeighted_iff`,
  `Papers.arxiv_2510_22349.gammaWeighted_nonempty`,
  `Papers.arxiv_2510_22349.gammaWeighted_convex`,
  `Papers.arxiv_2510_22349.norm_le_of_mem_gammaWeighted`,
  `Papers.arxiv_2510_22349.gammaWeighted_bounded`.
* `Papers.arxiv_2510_22349.GammaOrderInterval`,
  `Papers.arxiv_2510_22349.gammaOrderInterval_def`,
  `Papers.arxiv_2510_22349.mem_gammaOrderInterval_iff`,
  `Papers.arxiv_2510_22349.gammaOrderInterval_isClosed`,
  `Papers.arxiv_2510_22349.gammaOrderInterval_convex`,
  `Papers.arxiv_2510_22349.gammaOrderInterval_nonempty`,
  `Papers.arxiv_2510_22349.gammaOrderInterval_isBounded`,
  `Papers.arxiv_2510_22349.gammaOrderInterval_subset_gammaWeighted`.
* `Papers.arxiv_2510_22349.H_weighted`, `Papers.arxiv_2510_22349.H_weighted_def`,
  `Papers.arxiv_2510_22349.H_weighted_apply`,
  `Papers.arxiv_2510_22349.lipschitzWith_H_weighted`.
* `Papers.arxiv_2510_22349.F_weighted`, `Papers.arxiv_2510_22349.F_weighted_def`,
  `Papers.arxiv_2510_22349.F_weighted_apply`, `Papers.arxiv_2510_22349.F_weighted_eq_F_op`,
  `Papers.arxiv_2510_22349.F_weighted_eq_greenConvolution`,
  `Papers.arxiv_2510_22349.F_weighted_mapsTo_gammaWeighted`,
  `Papers.arxiv_2510_22349.F_weighted_monotoneOn`,
  `Papers.arxiv_2510_22349.F_weighted_lipschitzWith`,
  `Papers.arxiv_2510_22349.F_weighted_continuous`,
  `Papers.arxiv_2510_22349.F_weighted_isCompact_closure_image`.
* `Papers.arxiv_2510_22349.exists_travelingWave_between_upper_lower`.
* `Papers.arxiv_2510_22349.tendsto_deriv_zero_of_uniformContinuous_of_tendsto`,
  `Papers.arxiv_2510_22349.tendsto_derivs_zero_of_memBCk_three_of_tendsto`.
* `Papers.arxiv_2510_22349.exists_travelingWave_of_lowerSolution_limit_pos`.

## Source correspondence

* Subsection 3.1 (*Monotone Iteration method*, lines 979–1342),
  `Traveling_waves_in_nonclassical_diffusion_equations.tex`:
  * Profile space `Γ` and weighted space `B_μ`, Lemma 3.7 (lines 981–1004):
    `GammaWeighted`, `gammaWeighted_nonempty`, `gammaWeighted_convex`, `gammaWeighted_bounded`,
    `GammaOrderInterval`.
  * Weighted operators `H`, `F` and Lemma 3.8 (lines 992, 1009–1191): `H_weighted`,
    `lipschitzWith_H_weighted`, `F_weighted`, `F_weighted_mapsTo_gammaWeighted`,
    `F_weighted_lipschitzWith`, `F_weighted_continuous`, `F_weighted_isCompact_closure_image`.
  * Theorem 3.9 (lines 1194–1217): `exists_travelingWave_between_upper_lower`.
  * Lemma 3.10 and Remark (lines 1224–1262):
    `tendsto_deriv_zero_of_uniformContinuous_of_tendsto`,
    `tendsto_derivs_zero_of_memBCk_three_of_tendsto`.
  * Theorem 3.11 (lines 1265–1342):
    `exists_travelingWave_of_lowerSolution_limit_pos`.

## Formalization notes

* `GammaWeighted` is not closed in `B_μ` (`μ > 0`; `README.md#formalization-notes` §3);
  `GammaOrderInterval` is closed,
  and `exists_travelingWave_of_lowerSolution_limit_pos` clarifies the typo `ϕ` at line 1270.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_22349

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Interval Topology

/-! ### 1. Weighted profile sets `GammaWeighted`, `GammaOrderInterval`, and Lemma 3.7 -/

section WeightedProfileSets

/-- Pointwise partial order on `B_mu μ` used for monotone operator theory. -/
scoped instance instPartialOrderBmu (μ : ℝ) : PartialOrder (B_mu μ) where
  le ϕ ψ := ∀ ξ : ℝ, ϕ ξ ≤ ψ ξ
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ ξ := (h₁ ξ).trans (h₂ ξ)
  le_antisymm _ _ h₁ h₂ := Dynamics.ExpWeightedMap.ext fun ξ ↦ le_antisymm (h₁ ξ) (h₂ ξ)

private def liftBmuOfBounded {μ K : ℝ} (hμ : 0 ≤ μ) (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ)
    (hbd : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K) : B_mu μ :=
  Dynamics.ExpWeightedMap.mkOfBound ϕ hϕ K fun t ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hbd t).1]
    have hexp : Real.exp (-μ * |t|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) (abs_nonneg t))
    calc Real.exp (-μ * |t|) * ϕ t ≤ 1 * K := mul_le_mul hexp (hbd t).2 (hbd t).1 zero_le_one
      _ = K := one_mul K

private lemma coe_liftBmuOfBounded {μ K : ℝ} (hμ : 0 ≤ μ) (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ)
    (hbd : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K) :
    (liftBmuOfBounded hμ ϕ hϕ hbd : ℝ → ℝ) = ϕ :=
  rfl

/-- Exponentially weighted profile set `Γ ⊂ B_μ`: continuous nondecreasing functions in `B_μ`
connecting `0` at `-∞` to `K` at `+∞`. -/
@[expose] def GammaWeighted (μ K : ℝ) : Set (B_mu μ) :=
  {ϕ : B_mu μ | (ϕ : ℝ → ℝ) ∈ Gamma K}

/-- Definitional expansion of `GammaWeighted`. -/
theorem gammaWeighted_def (μ K : ℝ) :
    GammaWeighted μ K = {ϕ : B_mu μ | (ϕ : ℝ → ℝ) ∈ Gamma K} :=
  rfl

/-- Membership characterization for `GammaWeighted`. -/
@[simp, grind =]
theorem mem_gammaWeighted_iff {μ K : ℝ} {ϕ : B_mu μ} :
    ϕ ∈ GammaWeighted μ K ↔ (ϕ : ℝ → ℝ) ∈ Gamma K :=
  Iff.rfl

/-- Lemma 3.7 (nonemptiness): for `μ ≥ 0` and `K > 0`, `GammaWeighted μ K` is
nonempty. -/
theorem gammaWeighted_nonempty {μ K : ℝ} (hμ : 0 ≤ μ) (hK : 0 < K) :
    (GammaWeighted μ K).Nonempty := by
  let g : ℝ → ℝ := fun ξ ↦ K * (1 + Real.exp (-ξ))⁻¹
  have hg_cont : Continuous g :=
    continuous_const.mul ((continuous_const.add (Real.continuous_exp.comp continuous_neg)).inv₀
      fun ξ ↦ (add_pos zero_lt_one (Real.exp_pos (-ξ))).ne')
  have hg_bd : ∀ ξ : ℝ, 0 ≤ g ξ ∧ g ξ ≤ K := fun ξ ↦ ⟨by dsimp [g]; positivity, by
    have hinv : (1 + Real.exp (-ξ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Real.exp_nonneg _))
    simpa [g] using mul_le_mul_of_nonneg_left hinv hK.le⟩
  refine ⟨liftBmuOfBounded hμ g hg_cont hg_bd, hg_cont, fun x y hxy ↦ ?_, ?_, ?_⟩
  · dsimp [liftBmuOfBounded, g]
    have h1 : 1 + Real.exp (-y) ≤ 1 + Real.exp (-x) :=
      add_le_add_right (Real.exp_le_exp.mpr (neg_le_neg hxy)) 1
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h1) hK.le
  · rw [coe_liftBmuOfBounded]
    have hexp : Filter.Tendsto (fun ξ : ℝ ↦ 1 + Real.exp (-ξ)) Filter.atBot Filter.atTop :=
      tendsto_const_nhds.add_atTop (Real.tendsto_exp_atTop.comp Filter.tendsto_neg_atBot_atTop)
    simpa [g] using (tendsto_inv_atTop_zero.comp hexp).const_mul K
  · rw [coe_liftBmuOfBounded]
    have hexp : Filter.Tendsto (fun ξ : ℝ ↦ 1 + Real.exp (-ξ)) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot)
    have hinv : Filter.Tendsto (fun ξ : ℝ ↦ (1 + Real.exp (-ξ))⁻¹) Filter.atTop (nhds 1) := by
      simpa using hexp.inv₀ (by norm_num)
    simpa [g] using hinv.const_mul K

/-- Lemma 3.7 (convexity): `GammaWeighted μ K` is convex in `B_μ`. -/
theorem gammaWeighted_convex (μ K : ℝ) : Convex ℝ (GammaWeighted μ K) := by
  intro ϕ hϕ ψ hψ a b ha hb hab
  have hcoe : ((a • ϕ + b • ψ : B_mu μ) : ℝ → ℝ) = fun ξ : ℝ ↦ a * ϕ ξ + b * ψ ξ := rfl
  refine ⟨(a • ϕ + b • ψ).continuous_toFun, fun x y hxy ↦ ?_, ?_, ?_⟩
  · change a * ϕ x + b * ψ x ≤ a * ϕ y + b * ψ y
    exact add_le_add (mul_le_mul_of_nonneg_left (hϕ.2.1 hxy) ha)
      (mul_le_mul_of_nonneg_left (hψ.2.1 hxy) hb)
  · rw [hcoe]
    simpa using (hϕ.2.2.1.const_mul a).add (hψ.2.2.1.const_mul b)
  · rw [hcoe]
    have hK : a * K + b * K = K := by linear_combination K * hab
    simpa [hK] using (hϕ.2.2.2.const_mul a).add (hψ.2.2.2.const_mul b)

/-- Every `ϕ ∈ GammaWeighted μ K` satisfies `‖ϕ‖ ≤ K` when `μ ≥ 0`. -/
theorem norm_le_of_mem_gammaWeighted {μ K : ℝ} (hμ : 0 ≤ μ) {ϕ : B_mu μ}
    (hϕ : ϕ ∈ GammaWeighted μ K) : ‖ϕ‖ ≤ K := by
  refine Dynamics.ExpWeightedMap.norm_le.2 fun t ↦ ?_
  have hb := mem_gamma_bounds hϕ t
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  have hexp : Real.exp (-μ * |t|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) (abs_nonneg t))
  calc Real.exp (-μ * |t|) * ϕ t ≤ 1 * K := mul_le_mul hexp hb.2 hb.1 zero_le_one
    _ = K := one_mul K

/-- Lemma 3.7 (boundedness): `GammaWeighted μ K` is bounded in `B_μ` when
`μ ≥ 0` and `K ≥ 0`. -/
theorem gammaWeighted_bounded {μ K : ℝ} (hμ : 0 ≤ μ) (hK : 0 ≤ K) :
    Bornology.IsBounded (GammaWeighted μ K) :=
  isBounded_iff_forall_norm_le.2
    ⟨((⟨K, hK⟩ : NNReal) : ℝ), fun _ hϕ ↦ norm_le_of_mem_gammaWeighted hμ hϕ⟩

/-- Order interval `Γ_0 := {ϕ ∈ B_μ | Monotone ϕ ∧ ∀ ξ, underline_ϕ ξ ≤ ϕ ξ ≤ overline_ϕ ξ}`
between an ordered pair `underline_ϕ, overline_ϕ : B_mu μ`. -/
@[expose] def GammaOrderInterval {μ : ℝ} (underline_ϕ overline_ϕ : B_mu μ) : Set (B_mu μ) :=
  {ϕ : B_mu μ | Monotone ϕ ∧ ∀ ξ : ℝ, underline_ϕ ξ ≤ ϕ ξ ∧ ϕ ξ ≤ overline_ϕ ξ}

/-- Definitional expansion of `GammaOrderInterval`. -/
theorem gammaOrderInterval_def {μ : ℝ} (underline_ϕ overline_ϕ : B_mu μ) :
    GammaOrderInterval underline_ϕ overline_ϕ =
      {ϕ : B_mu μ | Monotone ϕ ∧ ∀ ξ : ℝ, underline_ϕ ξ ≤ ϕ ξ ∧ ϕ ξ ≤ overline_ϕ ξ} :=
  rfl

/-- Membership characterization for `GammaOrderInterval`. -/
@[simp, grind =]
theorem mem_gammaOrderInterval_iff {μ : ℝ} (underline_ϕ overline_ϕ ϕ : B_mu μ) :
    ϕ ∈ GammaOrderInterval underline_ϕ overline_ϕ ↔
      Monotone ϕ ∧ ∀ ξ : ℝ, underline_ϕ ξ ≤ ϕ ξ ∧ ϕ ξ ≤ overline_ϕ ξ :=
  Iff.rfl

private lemma continuous_eval_B_mu (μ ξ : ℝ) : Continuous (fun ϕ : B_mu μ ↦ ϕ ξ) := by
  rw [Metric.continuous_iff]
  intro ϕ ε hε
  have hexp_pos : 0 < Real.exp (μ * |ξ|) := Real.exp_pos _
  refine ⟨ε / Real.exp (μ * |ξ|), div_pos hε hexp_pos, fun ψ hψ ↦ ?_⟩
  calc dist (ψ ξ) (ϕ ξ) ≤ Real.exp (μ * |ξ|) * dist ψ ϕ :=
      Dynamics.ExpWeightedMap.dist_apply_le_exp_mul_dist ψ ϕ ξ
    _ < Real.exp (μ * |ξ|) * (ε / Real.exp (μ * |ξ|)) :=
      mul_lt_mul_of_pos_left hψ hexp_pos
    _ = ε := mul_div_cancel₀ ε hexp_pos.ne'

/-- `GammaOrderInterval underline_ϕ overline_ϕ` is closed in `B_μ`. -/
theorem gammaOrderInterval_isClosed {μ : ℝ} (underline_ϕ overline_ϕ : B_mu μ) :
    IsClosed (GammaOrderInterval underline_ϕ overline_ϕ) := by
  have heq : GammaOrderInterval underline_ϕ overline_ϕ =
      (⋂ x : ℝ, ⋂ y : ℝ, ⋂ (_ : x ≤ y), {ϕ : B_mu μ | ϕ x ≤ ϕ y}) ∩
      (⋂ ξ : ℝ, {ϕ : B_mu μ | underline_ϕ ξ ≤ ϕ ξ}) ∩
      (⋂ ξ : ℝ, {ϕ : B_mu μ | ϕ ξ ≤ overline_ϕ ξ}) := by
    ext ϕ
    simp only [mem_gammaOrderInterval_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨⟨fun x y hxy ↦ h.1 hxy, fun ξ ↦ (h.2 ξ).1⟩, fun ξ ↦ (h.2 ξ).2⟩,
      fun ⟨⟨h₁, h₂⟩, h₃⟩ ↦ ⟨fun x y hxy ↦ h₁ x y hxy, fun ξ ↦ ⟨h₂ ξ, h₃ ξ⟩⟩⟩
  rw [heq]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_eval_B_mu μ x) (continuous_eval_B_mu μ y)
  · exact isClosed_iInter fun ξ ↦ isClosed_le continuous_const (continuous_eval_B_mu μ ξ)
  · exact isClosed_iInter fun ξ ↦ isClosed_le (continuous_eval_B_mu μ ξ) continuous_const

/-- `GammaOrderInterval underline_ϕ overline_ϕ` is convex in `B_μ`. -/
theorem gammaOrderInterval_convex {μ : ℝ} (underline_ϕ overline_ϕ : B_mu μ) :
    Convex ℝ (GammaOrderInterval underline_ϕ overline_ϕ) := by
  intro ϕ hϕ ψ hψ a b ha hb hab
  refine ⟨fun x y hxy ↦ ?_, fun ξ ↦ ⟨?_, ?_⟩⟩
  · change a * ϕ x + b * ψ x ≤ a * ϕ y + b * ψ y
    exact add_le_add (mul_le_mul_of_nonneg_left (hϕ.1 hxy) ha)
      (mul_le_mul_of_nonneg_left (hψ.1 hxy) hb)
  · change underline_ϕ ξ ≤ a * ϕ ξ + b * ψ ξ
    calc underline_ϕ ξ = a * underline_ϕ ξ + b * underline_ϕ ξ := by
          linear_combination -underline_ϕ ξ * hab
      _ ≤ a * ϕ ξ + b * ψ ξ :=
          add_le_add (mul_le_mul_of_nonneg_left (hϕ.2 ξ).1 ha)
            (mul_le_mul_of_nonneg_left (hψ.2 ξ).1 hb)
  · change a * ϕ ξ + b * ψ ξ ≤ overline_ϕ ξ
    calc a * ϕ ξ + b * ψ ξ ≤ a * overline_ϕ ξ + b * overline_ϕ ξ :=
          add_le_add (mul_le_mul_of_nonneg_left (hϕ.2 ξ).2 ha)
            (mul_le_mul_of_nonneg_left (hψ.2 ξ).2 hb)
      _ = overline_ϕ ξ := by linear_combination overline_ϕ ξ * hab

/-- `GammaOrderInterval underline_ϕ overline_ϕ` is nonempty when `underline_ϕ` is monotone
and `underline_ϕ ≤ overline_ϕ` pointwise. -/
theorem gammaOrderInterval_nonempty {μ : ℝ} {underline_ϕ overline_ϕ : B_mu μ}
    (hmono : Monotone underline_ϕ) (hle : ∀ ξ : ℝ, underline_ϕ ξ ≤ overline_ϕ ξ) :
    (GammaOrderInterval underline_ϕ overline_ϕ).Nonempty :=
  ⟨underline_ϕ, hmono, fun ξ ↦ ⟨le_rfl, hle ξ⟩⟩

/-- `GammaOrderInterval underline_ϕ overline_ϕ` is bounded in `B_μ`. -/
theorem gammaOrderInterval_isBounded {μ : ℝ} (underline_ϕ overline_ϕ : B_mu μ) :
    Bornology.IsBounded (GammaOrderInterval underline_ϕ overline_ϕ) := by
  refine isBounded_iff_forall_norm_le.2
    ⟨‖underline_ϕ‖ + ‖overline_ϕ‖, fun ϕ hϕ ↦ Dynamics.ExpWeightedMap.norm_le.2 fun t ↦ ?_⟩
  have h1 : -|underline_ϕ t| ≤ ϕ t := (neg_abs_le (underline_ϕ t)).trans (hϕ.2 t).1
  have h2 : ϕ t ≤ |overline_ϕ t| := (hϕ.2 t).2.trans (le_abs_self (overline_ϕ t))
  have habs : |ϕ t| ≤ |underline_ϕ t| + |overline_ϕ t| :=
    abs_le.2 ⟨by linarith [abs_nonneg (overline_ϕ t)], by linarith [abs_nonneg (underline_ϕ t)]⟩
  have hexp : 0 ≤ Real.exp (-μ * |t|) := (Real.exp_pos _).le
  calc Real.exp (-μ * |t|) * ‖ϕ t‖ ≤ Real.exp (-μ * |t|) * (|underline_ϕ t| + |overline_ϕ t|) :=
        mul_le_mul_of_nonneg_left habs hexp
    _ = Real.exp (-μ * |t|) * ‖underline_ϕ t‖ + Real.exp (-μ * |t|) * ‖overline_ϕ t‖ := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_add]
    _ ≤ ‖underline_ϕ‖ + ‖overline_ϕ‖ :=
        add_le_add (Dynamics.ExpWeightedMap.exp_neg_mul_norm_apply_le underline_ϕ t)
          (Dynamics.ExpWeightedMap.exp_neg_mul_norm_apply_le overline_ϕ t)

/-- If `underline_ϕ, overline_ϕ ∈ GammaWeighted μ K`, then
`GammaOrderInterval underline_ϕ overline_ϕ ⊆ GammaWeighted μ K`. -/
theorem gammaOrderInterval_subset_gammaWeighted {μ K : ℝ}
    {underline_ϕ overline_ϕ : B_mu μ}
    (hunder : underline_ϕ ∈ GammaWeighted μ K) (hover : overline_ϕ ∈ GammaWeighted μ K) :
    GammaOrderInterval underline_ϕ overline_ϕ ⊆ GammaWeighted μ K := fun ϕ hϕ ↦
  ⟨ϕ.continuous_toFun, hϕ.1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le hunder.2.2.1 hover.2.2.1
      (fun ξ ↦ (hϕ.2 ξ).1) (fun ξ ↦ (hϕ.2 ξ).2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le hunder.2.2.2 hover.2.2.2
      (fun ξ ↦ (hϕ.2 ξ).1) (fun ξ ↦ (hϕ.2 ξ).2)⟩

end WeightedProfileSets

/-! ### 2. Weighted operators `H_weighted`, `F_weighted`, and Lemma 3.8 -/

section WeightedOperatorsAndSchauder

private lemma continuous_historySegment {r : ℝ} (hr : 0 ≤ r) (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ) :
    Continuous (historySegment r hr ϕ hϕ) := by
  rw [Metric.continuous_iff]
  intro ξ₀ ε hε
  obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := ξ₀ - r - 1) (b := ξ₀ + 1)).uniformContinuousOn_of_continuous
      hϕ.continuousOn) ε hε
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun ξ hξ ↦ ?_⟩
  rw [ContinuousMap.dist_lt_iff hε]
  intro θ
  have hξ1 : |ξ - ξ₀| < 1 := by simpa [Real.dist_eq] using lt_of_lt_of_le hξ (min_le_right _ _)
  rw [abs_lt] at hξ1
  exact huc (ξ + θ.1) ⟨by linarith [θ.2.1, hξ1.1], by linarith [θ.2.2, hξ1.2]⟩
    (ξ₀ + θ.1) ⟨by linarith [θ.2.1], by linarith [θ.2.2]⟩
    (by simpa [Real.dist_eq] using lt_of_lt_of_le hξ (min_le_left _ _))

private lemma abs_H_op_sub_le {c : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ) {β : ℝ} (hβ : 0 < β)
    {f : HistorySpace τ → ℝ} {L : NNReal} (hLip : LipschitzWith L f)
    {μ : ℝ} (hμ : 0 ≤ μ) (ϕ ψ : B_mu μ) (ξ : ℝ) :
    |H_op c β hc hτ f ϕ ϕ.continuous_toFun ξ - H_op c β hc hτ f ψ ψ.continuous_toFun ξ| ≤
      ((L : ℝ) * Real.exp (μ * (c * τ)) + β) * Real.exp (μ * |ξ|) * dist ϕ ψ := by
  simp only [H_op_apply, scaledReaction_apply]
  set seg₁ := scaledHistory c hc
    (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ ϕ.continuous_toFun ξ)
  set seg₂ := scaledHistory c hc
    (historySegment (c * τ) (mul_nonneg hc.le hτ) ψ ψ.continuous_toFun ξ)
  have hseg : dist seg₁ seg₂ ≤ Real.exp (μ * |ξ|) * Real.exp (μ * (c * τ)) * dist ϕ ψ := by
    rw [ContinuousMap.dist_le (by positivity)]
    intro θ
    simp only [seg₁, seg₂, scaledHistory_apply, historySegment_apply]
    have hpt := Dynamics.ExpWeightedMap.dist_apply_le_exp_mul_dist ϕ ψ (ξ + c * θ.1)
    have hθ_abs : |c * θ.1| ≤ c * τ := by
      rw [abs_mul, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨θ.2.1, by linarith [θ.2.2]⟩) hc.le
    have hexp : Real.exp (μ * |ξ + c * θ.1|) ≤ Real.exp (μ * |ξ|) * Real.exp (μ * (c * τ)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith [abs_add_le ξ (c * θ.1)])
    exact hpt.trans (mul_le_mul_of_nonneg_right hexp dist_nonneg)
  have hf_diff : |f seg₁ - f seg₂| ≤
      (L : ℝ) * Real.exp (μ * (c * τ)) * Real.exp (μ * |ξ|) * dist ϕ ψ := by
    rw [← Real.dist_eq]
    calc dist (f seg₁) (f seg₂) ≤ (L : ℝ) * dist seg₁ seg₂ := hLip.dist_le_mul seg₁ seg₂
      _ ≤ (L : ℝ) * (Real.exp (μ * |ξ|) * Real.exp (μ * (c * τ)) * dist ϕ ψ) :=
          mul_le_mul_of_nonneg_left hseg L.coe_nonneg
      _ = (L : ℝ) * Real.exp (μ * (c * τ)) * Real.exp (μ * |ξ|) * dist ϕ ψ := by ring
  have hβ_diff : |β * ϕ ξ - β * ψ ξ| ≤ β * Real.exp (μ * |ξ|) * dist ϕ ψ := by
    rw [← mul_sub, abs_mul, abs_of_pos hβ, ← Real.dist_eq]
    calc β * dist (ϕ ξ) (ψ ξ) ≤ β * (Real.exp (μ * |ξ|) * dist ϕ ψ) :=
        mul_le_mul_of_nonneg_left (Dynamics.ExpWeightedMap.dist_apply_le_exp_mul_dist ϕ ψ ξ) hβ.le
      _ = β * Real.exp (μ * |ξ|) * dist ϕ ψ := by ring
  calc |β * ϕ ξ + f seg₁ - (β * ψ ξ + f seg₂)|
      = |(β * ϕ ξ - β * ψ ξ) + (f seg₁ - f seg₂)| := by ring_nf
    _ ≤ |β * ϕ ξ - β * ψ ξ| + |f seg₁ - f seg₂| := abs_add_le _ _
    _ ≤ β * Real.exp (μ * |ξ|) * dist ϕ ψ +
          (L : ℝ) * Real.exp (μ * (c * τ)) * Real.exp (μ * |ξ|) * dist ϕ ψ :=
        add_le_add hβ_diff hf_diff
    _ = ((L : ℝ) * Real.exp (μ * (c * τ)) + β) * Real.exp (μ * |ξ|) * dist ϕ ψ := by ring

lemma memExpWeighted_H_op {c : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ) {K β : ℝ}
    {f : HistorySpace τ → ℝ} (hC2 : CondC2 c hc hτ K β f) {μ : ℝ} (hμ : 0 ≤ μ)
    (ϕ : B_mu μ) :
    Dynamics.MemExpWeighted μ (H_op c β hc hτ f ϕ ϕ.continuous_toFun) := by
  have ⟨⟨L, _, hLip⟩, hβ, _⟩ := hC2
  refine ⟨(continuous_const.mul ϕ.continuous_toFun).add (hLip.continuous.comp
    ((ContinuousMap.continuous_precomp (scaleTimeMap c hc τ)).comp
      (continuous_historySegment (mul_nonneg hc.le hτ) ϕ ϕ.continuous_toFun))),
    ((L : ℝ) * Real.exp (μ * (c * τ)) + β) * ‖ϕ‖ + |f (ContinuousMap.const _ 0)|, fun ξ ↦ ?_⟩
  have h0 : H_op c β hc hτ f (0 : B_mu μ) (0 : B_mu μ).continuous_toFun ξ =
      f (ContinuousMap.const _ 0) := by
    change β * (0 : ℝ) + scaledReaction c hc hτ f
      (historySegment (c * τ) (mul_nonneg hc.le hτ) (fun _ ↦ 0) continuous_const ξ) = _
    simp only [scaledReaction_apply, historySegment_const, scaledHistory_const, mul_zero, zero_add]
  have hdiff := abs_H_op_sub_le hc hτ hβ hLip hμ ϕ 0 ξ
  rw [h0, dist_zero_right] at hdiff
  have habs : |H_op c β hc hτ f ϕ ϕ.continuous_toFun ξ| ≤
      ((L : ℝ) * Real.exp (μ * (c * τ)) + β) * Real.exp (μ * |ξ|) * ‖ϕ‖ +
        |f (ContinuousMap.const _ 0)| := by
    have h1 := (abs_le.1 hdiff).1
    have h2 := (abs_le.1 hdiff).2
    have h3 := neg_le_abs (f (ContinuousMap.const _ 0))
    have h4 := le_abs_self (f (ContinuousMap.const _ 0))
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  rw [Real.norm_eq_abs]
  have hexp_le : Real.exp (-μ * |ξ|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) (abs_nonneg ξ))
  have hcancel : Real.exp (-μ * |ξ|) * Real.exp (μ * |ξ|) = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp (-μ * |ξ|) * |H_op c β hc hτ f ϕ ϕ.continuous_toFun ξ|
      ≤ Real.exp (-μ * |ξ|) * (((L : ℝ) * Real.exp (μ * (c * τ)) + β) *
          Real.exp (μ * |ξ|) * ‖ϕ‖ + |f (ContinuousMap.const _ 0)|) :=
        mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le
    _ = ((L : ℝ) * Real.exp (μ * (c * τ)) + β) *
          (Real.exp (-μ * |ξ|) * Real.exp (μ * |ξ|)) * ‖ϕ‖ +
          Real.exp (-μ * |ξ|) * |f (ContinuousMap.const _ 0)| := by ring
    _ ≤ ((L : ℝ) * Real.exp (μ * (c * τ)) + β) * 1 * ‖ϕ‖ +
          1 * |f (ContinuousMap.const _ 0)| := by rw [hcancel]; gcongr
    _ = ((L : ℝ) * Real.exp (μ * (c * τ)) + β) * ‖ϕ‖ + |f (ContinuousMap.const _ 0)| := by ring

/-- Weighted shifted reaction operator `H` on `B_μ` under `(C2)`. -/
@[expose] def H_weighted {c : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ) {K β : ℝ}
    {f : HistorySpace τ → ℝ} (hC2 : CondC2 c hc hτ K β f) {μ : ℝ} (hμ : 0 ≤ μ)
    (ϕ : B_mu μ) : B_mu μ :=
  ⟨H_op c β hc hτ f ϕ ϕ.continuous_toFun,
    (memExpWeighted_H_op hc hτ hC2 hμ ϕ).1,
    (memExpWeighted_H_op hc hτ hC2 hμ ϕ).2⟩

/-- Definitional expansion of `H_weighted`. -/
theorem H_weighted_def {c : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ) {K β : ℝ}
    {f : HistorySpace τ → ℝ} (hC2 : CondC2 c hc hτ K β f) {μ : ℝ} (hμ : 0 ≤ μ)
    (ϕ : B_mu μ) :
    (H_weighted hc hτ hC2 hμ ϕ : ℝ → ℝ) = H_op c β hc hτ f ϕ ϕ.continuous_toFun :=
  rfl

/-- Pointwise evaluation of `H_weighted`. -/
@[simp, grind =]
theorem H_weighted_apply {c : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ) {K β : ℝ}
    {f : HistorySpace τ → ℝ} (hC2 : CondC2 c hc hτ K β f) {μ : ℝ} (hμ : 0 ≤ μ)
    (ϕ : B_mu μ) (ξ : ℝ) :
    H_weighted hc hτ hC2 hμ ϕ ξ = H_op c β hc hτ f ϕ ϕ.continuous_toFun ξ :=
  rfl

/-- Global Lipschitz estimate (Eq. (3.10)) for `H_weighted` on `B_μ`:
`‖H(ϕ) - H(ψ)‖_μ ≤ (L e^{μ c τ} + β) ‖ϕ - ψ‖_μ`. -/
theorem lipschitzWith_H_weighted {c : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ) {K β : ℝ}
    {f : HistorySpace τ → ℝ} (hC2 : CondC2 c hc hτ K β f) {μ : ℝ} (hμ : 0 ≤ μ)
    {L : NNReal} (hLip : LipschitzWith L f) :
    LipschitzWith
      ⟨(L : ℝ) * Real.exp (μ * (c * τ)) + β,
        add_nonneg (mul_nonneg L.coe_nonneg (Real.exp_pos _).le) hC2.2.1.le⟩
      (H_weighted hc hτ hC2 hμ) := by
  refine LipschitzWith.of_dist_le_mul fun ϕ ψ ↦ ?_
  rw [Dynamics.ExpWeightedMap.dist_le]
  intro ξ
  rw [Real.dist_eq, H_weighted_apply, H_weighted_apply]
  have hdiff := abs_H_op_sub_le hc hτ hC2.2.1 hLip hμ ϕ ψ ξ
  have hcancel : Real.exp (-μ * |ξ|) * Real.exp (μ * |ξ|) = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp (-μ * |ξ|) *
        |H_op c β hc hτ f ϕ ϕ.continuous_toFun ξ - H_op c β hc hτ f ψ ψ.continuous_toFun ξ|
      ≤ Real.exp (-μ * |ξ|) *
          (((L : ℝ) * Real.exp (μ * (c * τ)) + β) * Real.exp (μ * |ξ|) * dist ϕ ψ) :=
        mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le
    _ = ((L : ℝ) * Real.exp (μ * (c * τ)) + β) *
          (Real.exp (-μ * |ξ|) * Real.exp (μ * |ξ|)) * dist ϕ ψ := by ring
    _ = ((L : ℝ) * Real.exp (μ * (c * τ)) + β) * dist ϕ ψ := by rw [hcancel, mul_one]

/-- Weighted nonlinear integral operator `F = -L⁻¹ ∘ H` on `B_μ` for `0 ≤ μ < μ₀`. -/
@[expose] def F_weighted {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    {τ : ℝ} (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ}
    (hC2 : CondC2 c hc hτ K β f) {μ : ℝ} (hμ : 0 ≤ μ)
    (hgap : ∀ lam : ℂ, charPoly c D β lam = 0 → μ < |lam.re|)
    (ϕ : B_mu μ) : B_mu μ :=
  -(diffOpInvWeighted c D β μ hc hD hβ hμ hgap (H_weighted hc hτ hC2 hμ ϕ)).toB_mu

/-- Definitional expansion of `F_weighted`. -/
theorem F_weighted_def {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    {τ : ℝ} (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ}
    (hC2 : CondC2 c hc hτ K β f) {μ : ℝ} (hμ : 0 ≤ μ)
    (hgap : ∀ lam : ℂ, charPoly c D β lam = 0 → μ < |lam.re|)
    (ϕ : B_mu μ) :
    F_weighted hc hD hβ hτ hC2 hμ hgap ϕ =
      -(diffOpInvWeighted c D β μ hc hD hβ hμ hgap (H_weighted hc hτ hC2 hμ ϕ)).toB_mu :=
  rfl

/-- Pointwise evaluation of `F_weighted`. -/
@[simp, grind =]
theorem F_weighted_apply {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    {τ : ℝ} (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ}
    (hC2 : CondC2 c hc hτ K β f) {μ : ℝ} (hμ : 0 ≤ μ)
    (hgap : ∀ lam : ℂ, charPoly c D β lam = 0 → μ < |lam.re|)
    (ϕ : B_mu μ) (t : ℝ) :
    F_weighted hc hD hβ hτ hC2 hμ hgap ϕ t =
      -(diffOpInvWeighted c D β μ hc hD hβ hμ hgap (H_weighted hc hτ hC2 hμ ϕ) t) := by
  simp [F_weighted_def]

private lemma memBCk_three_of_BC3_mu_zero (u : BC3_mu 0) : MemBCk 3 (u : ℝ → ℝ) := by
  have hu_eq : (u : ℝ → ℝ) = u.1 := rfl
  rw [hu_eq]
  refine ⟨u.2.1, fun j hj ↦ ?_⟩
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · obtain ⟨C, hC⟩ := u.2.2.1.2
    exact ⟨C, by rintro _ ⟨t, rfl⟩; simpa [iteratedDeriv_zero] using hC t⟩
  · obtain ⟨C, hC⟩ := u.2.2.2.1.2
    exact ⟨C, by rintro _ ⟨t, rfl⟩; simpa [iteratedDeriv_one] using hC t⟩
  · obtain ⟨C, hC⟩ := u.2.2.2.2.1.2
    exact ⟨C, by rintro _ ⟨t, rfl⟩; simpa using hC t⟩
  · obtain ⟨C, hC⟩ := u.2.2.2.2.2.2
    exact ⟨C, by rintro _ ⟨t, rfl⟩; simpa using hC t⟩

private lemma F_weighted_eq_neg_diffOpInvWeighted_zero {c D β : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hβ : 0 < β) {τ : ℝ} (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ}
    (hC2 : CondC2 c hc hτ K β f) {μ : ℝ} (hμ : 0 ≤ μ)
    (hgap : ∀ lam : ℂ, charPoly c D β lam = 0 → μ < |lam.re|)
    {ϕ : B_mu μ} (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K) :
    ∃ u₀ : BC3_mu 0,
      (∀ t : ℝ, F_weighted hc hD hβ hτ hC2 hμ hgap ϕ t = -u₀ t) ∧
      (∀ t : ℝ, diffOpWeighted c D β 0 u₀ t = H_op c β hc hτ f ϕ ϕ.continuous_toFun t) := by
  have hK : 0 ≤ K := (hbound 0).1.trans (hbound 0).2
  have hC2' := hC2
  obtain ⟨⟨L, _, hLip⟩, _, _⟩ := hC2'
  let M : ℝ := β * K + (L : ℝ) * K + |f (ContinuousMap.const _ 0)|
  have hH_bound : ∀ ξ : ℝ, Real.exp (-0 * |ξ|) *
      ‖H_op c β hc hτ f ϕ ϕ.continuous_toFun ξ‖ ≤ M := fun ξ ↦ by
    rw [neg_zero, zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs, H_op_apply]
    set seg := scaledHistory c hc
      (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ ϕ.continuous_toFun ξ)
    have h1 : |β * ϕ ξ| ≤ β * K := by
      rw [abs_mul, abs_of_pos hβ, abs_of_nonneg (hbound ξ).1]
      exact mul_le_mul_of_nonneg_left (hbound ξ).2 hβ.le
    have hseg : dist seg (ContinuousMap.const _ 0) ≤ K := by
      rw [ContinuousMap.dist_le hK]
      intro θ
      simp only [seg, scaledHistory_apply, historySegment_apply, ContinuousMap.coe_const,
        Function.const_apply, Real.dist_eq, sub_zero]
      rw [abs_of_nonneg (hbound _).1]; exact (hbound _).2
    have h3 : |f seg - f (ContinuousMap.const _ 0)| ≤ (L : ℝ) * K :=
      (Real.dist_eq _ _ ▸ hLip.dist_le_mul seg _).trans
        (mul_le_mul_of_nonneg_left hseg L.coe_nonneg)
    have h2 : |f seg| ≤ (L : ℝ) * K + |f (ContinuousMap.const _ 0)| := by
      have htri : |f seg| ≤
          |f seg - f (ContinuousMap.const _ 0)| + |f (ContinuousMap.const _ 0)| := by
        simpa using abs_sub_le (f seg) (f (ContinuousMap.const _ 0)) (0 : ℝ)
      linarith
    calc |β * ϕ ξ + f seg| ≤ |β * ϕ ξ| + |f seg| := abs_add_le _ _
      _ ≤ β * K + ((L : ℝ) * K + |f (ContinuousMap.const _ 0)|) := add_le_add h1 h2
      _ = M := by ring
  let H₀ : B_mu 0 := Dynamics.ExpWeightedMap.mkOfBound (H_op c β hc hτ f ϕ ϕ.continuous_toFun)
    (H_weighted hc hτ hC2 hμ ϕ).continuous_toFun M hH_bound
  let u₀ : BC3_mu 0 := diffOpInvWeighted c D β 0 hc hD hβ le_rfl (spectralGap_zero hc hD hβ) H₀
  let u_μ : BC3_mu μ := ⟨u₀, u₀.2.1, u₀.2.2.1.mono hμ, u₀.2.2.2.1.mono hμ,
    u₀.2.2.2.2.1.mono hμ, u₀.2.2.2.2.2.mono hμ⟩
  have hLu : diffOpWeighted c D β μ u_μ = H_weighted hc hτ hC2 hμ ϕ := by
    ext ξ
    have h0 := congrArg (fun m : B_mu 0 ↦ m ξ)
      (diffOpInvWeighted_right_inv hc hD hβ le_rfl (spectralGap_zero hc hD hβ) H₀)
    rw [diffOpWeighted_apply, diffOp_apply] at h0
    rw [diffOpWeighted_apply, diffOp_apply, H_weighted_apply]; exact h0
  have hu_eq : diffOpInvWeighted c D β μ hc hD hβ hμ hgap (H_weighted hc hτ hC2 hμ ϕ) = u_μ := by
    rw [← hLu, diffOpInvWeighted_left_inv]
  refine ⟨u₀, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [F_weighted_apply, hu_eq]; rfl
  · exact congrArg (fun m : B_mu 0 ↦ m t)
      (diffOpInvWeighted_right_inv hc hD hβ le_rfl (spectralGap_zero hc hD hβ) H₀)

/-- On bounded functions `0 ≤ ϕ ≤ K`, `F_weighted` agrees pointwise with `F_op`. -/
theorem F_weighted_eq_F_op {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    {τ : ℝ} (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ}
    (hC2 : CondC2 c hc hτ K β f) (hC3 : CondC3 c hc hτ K β f)
    {μ : ℝ} (hμ : 0 ≤ μ) (hgap : ∀ lam : ℂ, charPoly c D β lam = 0 → μ < |lam.re|)
    {ϕ : B_mu μ} (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K) (t : ℝ) :
    F_weighted hc hD hβ hτ hC2 hμ hgap ϕ t =
      F_op c D β hc hD hβ hτ K f hC3 ϕ ϕ.continuous_toFun hbound t := by
  obtain ⟨u₀, huF, huL⟩ := F_weighted_eq_neg_diffOpInvWeighted_zero hc hD hβ hτ hC2 hμ hgap hbound
  let H₀ : B_mu 0 := diffOpWeighted c D β 0 u₀
  have hF_op := F_op_eq_neg_diffOpInvWeighted hc hD hβ hτ hC3 (ϕ := (ϕ : ℝ → ℝ))
    ϕ.continuous_toFun hbound H₀ huL t
  rw [hF_op, diffOpInvWeighted_left_inv hc hD hβ le_rfl (spectralGap_zero hc hD hβ) u₀, huF t]

private lemma fixedPoint_memBCk_three_and_profileODE {c D β : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hβ : 0 < β) {τ : ℝ} (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ}
    (hC2 : CondC2 c hc hτ K β f) (hC3 : CondC3 c hc hτ K β f)
    {μ : ℝ} (hμ : 0 ≤ μ) (hgap : ∀ lam : ℂ, charPoly c D β lam = 0 → μ < |lam.re|)
    {ϕ_w : B_mu μ} (hfix : F_weighted hc hD hβ hτ hC2 hμ hgap ϕ_w = ϕ_w)
    (hϕ_bd : ∀ t : ℝ, 0 ≤ ϕ_w t ∧ ϕ_w t ≤ K) :
    ∃ hmem : MemBCk 3 (ϕ_w : ℝ → ℝ), profileODE c D hc hτ f ϕ_w hmem.1.continuous := by
  obtain ⟨u₀, huF, _⟩ := F_weighted_eq_neg_diffOpInvWeighted_zero hc hD hβ hτ hC2 hμ hgap hϕ_bd
  have hϕ_eq_u₀ : (ϕ_w : ℝ → ℝ) = ⇑(-u₀) := by
    ext t
    have hft := congrArg (fun m : B_mu μ ↦ m t) hfix
    rw [← hft, huF t, BC3_mu.neg_apply]
  have hmem : MemBCk 3 (ϕ_w : ℝ → ℝ) := hϕ_eq_u₀ ▸ memBCk_three_of_BC3_mu_zero (-u₀)
  refine ⟨hmem, (F_op_eq_self_iff_profileODE hc hD hβ hτ hC3 hmem hϕ_bd).1 fun t ↦ ?_⟩
  have hft := congrArg (fun m : B_mu μ ↦ m t) hfix
  exact (F_weighted_eq_F_op hc hD hβ hτ hC2 hC3 hμ hgap hϕ_bd t).symm.trans hft

/-- Green's kernel convolution representation of `F_weighted` when `charPoly c D β` has three
distinct real roots `λ₁ < λ₂ < 0 < λ₃` and `0 ≤ μ < min (-λ₂) λ₃`:
`F(ϕ)(t) = -∫_{-∞}^∞ G(t - s) H(ϕ)(s) ds`. -/
theorem F_weighted_eq_greenConvolution {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    {τ : ℝ} (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ}
    (hC2 : CondC2 c hc hτ K β f) {lam₁ lam₂ lam₃ : ℝ}
    (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃)
    (hr₁ : charPoly c D β (lam₁ : ℂ) = 0)
    (hr₂ : charPoly c D β (lam₂ : ℂ) = 0)
    (hr₃ : charPoly c D β (lam₃ : ℂ) = 0)
    {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ : μ < min (-lam₂) lam₃)
    (ϕ : B_mu μ) (t : ℝ) :
    F_weighted hc hD hβ hτ hC2 hμ₀
        (spectralGap_of_three_roots hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ) ϕ t =
      -∫ s : ℝ, greenKernel c lam₁ lam₂ lam₃ (t - s) *
        H_op c β hc hτ f ϕ ϕ.continuous_toFun s := by
  rw [F_weighted_apply,
    diffOpInvWeighted_eq_greenConvolution hc hD hβ h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ₀ hμ]
  rfl

private lemma greenKernel_abs_exp_bound {c lam₁ lam₂ lam₃ : ℝ} (h₁₂ : lam₁ < lam₂) :
    ∃ C_G > 0, ∀ ξ : ℝ,
      |greenKernel c lam₁ lam₂ lam₃ ξ| ≤ C_G * Real.exp (-(min (-lam₂) lam₃) * |ξ|) := by
  let A₁ := greenCoeff₁ c lam₁ lam₂ lam₃
  let A₂ := greenCoeff₂ c lam₁ lam₂ lam₃
  let A₃ := greenCoeff₃ c lam₁ lam₂ lam₃
  let γ₀ : ℝ := min (-lam₂) lam₃
  refine ⟨|A₁| + |A₂| + |A₃| + 1, by positivity, fun ξ ↦ ?_⟩
  rw [greenKernel_apply]
  split_ifs with hneg
  · rw [abs_mul, Real.abs_exp, abs_of_neg hneg]
    have hexp : Real.exp (lam₃ * ξ) ≤ Real.exp (-γ₀ * -ξ) :=
      Real.exp_le_exp.2 (by nlinarith [min_le_right (-lam₂) lam₃])
    exact mul_le_mul (by linarith [abs_nonneg A₁, abs_nonneg A₂]) hexp
      (Real.exp_pos _).le (by positivity)
  · have hnonneg : 0 ≤ ξ := not_lt.mp hneg
    rw [abs_neg, abs_of_nonneg hnonneg]
    have hexp1 : Real.exp (lam₁ * ξ) ≤ Real.exp (-γ₀ * ξ) :=
      Real.exp_le_exp.2 (by nlinarith [min_le_left (-lam₂) lam₃, h₁₂])
    have hexp2 : Real.exp (lam₂ * ξ) ≤ Real.exp (-γ₀ * ξ) :=
      Real.exp_le_exp.2 (by nlinarith [min_le_left (-lam₂) lam₃])
    have htri : |A₁ * Real.exp (lam₁ * ξ) + A₂ * Real.exp (lam₂ * ξ)| ≤
        (|A₁| + |A₂|) * Real.exp (-γ₀ * ξ) := by
      calc |A₁ * Real.exp (lam₁ * ξ) + A₂ * Real.exp (lam₂ * ξ)|
          ≤ |A₁ * Real.exp (lam₁ * ξ)| + |A₂ * Real.exp (lam₂ * ξ)| := abs_add_le _ _
        _ = |A₁| * Real.exp (lam₁ * ξ) + |A₂| * Real.exp (lam₂ * ξ) := by
            rw [abs_mul, abs_mul, Real.abs_exp, Real.abs_exp]
        _ ≤ |A₁| * Real.exp (-γ₀ * ξ) + |A₂| * Real.exp (-γ₀ * ξ) :=
            add_le_add (mul_le_mul_of_nonneg_left hexp1 (abs_nonneg A₁))
              (mul_le_mul_of_nonneg_left hexp2 (abs_nonneg A₂))
        _ = (|A₁| + |A₂|) * Real.exp (-γ₀ * ξ) := by ring
    exact htri.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg A₃]) (Real.exp_pos _).le)

private lemma integrable_greenKernel_mul_B_mu {c : ℝ} (hc : 0 < c)
    {lam₁ lam₂ lam₃ : ℝ} (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃)
    {μ : ℝ} (hμ : μ < min (-lam₂) lam₃) (h : B_mu μ) (t : ℝ) :
    Integrable (fun s : ℝ ↦ greenKernel c lam₁ lam₂ lam₃ (t - s) * h s) := by
  have h₂₃ : lam₂ < lam₃ := h₂₀.trans h₀₃
  have h₁₃ : lam₁ < lam₃ := h₁₂.trans h₂₃
  obtain ⟨C_G, _, hG_bd⟩ := greenKernel_abs_exp_bound (c := c) (lam₃ := lam₃) h₁₂
  let γ₀ : ℝ := min (-lam₂) lam₃
  have hcont : Continuous (fun s : ℝ ↦ greenKernel c lam₁ lam₂ lam₃ (t - s) * h s) :=
    ((greenKernel_continuous hc.ne' h₁₂.ne h₁₃.ne h₂₃.ne).comp
      (continuous_const.sub continuous_id)).mul h.continuous_toFun
  have hint_exp : Integrable (fun s : ℝ ↦ Real.exp (-(γ₀ - μ) * |s|)) := by
    convert TauCeti.integrable_exp_neg_mul_abs (sub_pos.mpr hμ) using 3
    ring
  refine (hint_exp.const_mul (C_G * Real.exp (γ₀ * |t|) * ‖h‖)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hh_bd : |h s| ≤ Real.exp (μ * |s|) * ‖h‖ := by
    simpa [Real.norm_eq_abs] using h.norm_apply_le_exp_mul_norm s
  have htri : |s| ≤ |t| + |t - s| := by
    have h := abs_add_le t (s - t)
    simpa [abs_sub_comm s t] using h
  have hexp : Real.exp (-γ₀ * |t - s|) * Real.exp (μ * |s|) ≤
      Real.exp (γ₀ * |t|) * Real.exp (-(γ₀ - μ) * |s|) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hγ₀_pos : 0 < γ₀ := lt_min (neg_pos.mpr h₂₀) h₀₃
    nlinarith
  calc |greenKernel c lam₁ lam₂ lam₃ (t - s)| * |h s|
      ≤ (C_G * Real.exp (-γ₀ * |t - s|)) * (Real.exp (μ * |s|) * ‖h‖) :=
        mul_le_mul (hG_bd (t - s)) hh_bd (abs_nonneg _) (by positivity)
    _ = C_G * (Real.exp (-γ₀ * |t - s|) * Real.exp (μ * |s|)) * ‖h‖ := by ring
    _ ≤ C_G * (Real.exp (γ₀ * |t|) * Real.exp (-(γ₀ - μ) * |s|)) * ‖h‖ := by gcongr
    _ = C_G * Real.exp (γ₀ * |t|) * ‖h‖ * Real.exp (-(γ₀ - μ) * |s|) := by ring

/-- Order preservation of `F_weighted` on `{ϕ : B_mu μ | ∀ ξ, 0 ≤ ϕ ξ ∧ ϕ ξ ≤ K}`. -/
theorem F_weighted_monotoneOn {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    {τ : ℝ} (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ}
    (hC2 : CondC2 c hc hτ K β f) {lam₁ lam₂ lam₃ : ℝ}
    (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃)
    (hr₁ : charPoly c D β (lam₁ : ℂ) = 0)
    (hr₂ : charPoly c D β (lam₂ : ℂ) = 0)
    (hr₃ : charPoly c D β (lam₃ : ℂ) = 0)
    {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ : μ < min (-lam₂) lam₃) :
    MonotoneOn (F_weighted hc hD hβ hτ hC2 hμ₀
        (spectralGap_of_three_roots hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ))
      {ϕ : B_mu μ | ∀ ξ : ℝ, 0 ≤ ϕ ξ ∧ ϕ ξ ≤ K} := by
  intro ϕ hϕ ψ hψ hle t
  rw [F_weighted_eq_greenConvolution hc hD hβ hτ hC2 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ₀ hμ ϕ t,
    F_weighted_eq_greenConvolution hc hD hβ hτ hC2 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ₀ hμ ψ t,
    ← sub_nonneg]
  have hintϕ := integrable_greenKernel_mul_B_mu hc h₁₂ h₂₀ h₀₃ hμ (H_weighted hc hτ hC2 hμ₀ ϕ) t
  have hintψ := integrable_greenKernel_mul_B_mu hc h₁₂ h₂₀ h₀₃ hμ (H_weighted hc hτ hC2 hμ₀ ψ) t
  have hs := integral_sub hintϕ hintψ
  simp only [H_weighted_apply] at hs
  have hfn : (fun s : ℝ ↦
      greenKernel c lam₁ lam₂ lam₃ (t - s) * H_op c β hc hτ f ϕ ϕ.continuous_toFun s -
      greenKernel c lam₁ lam₂ lam₃ (t - s) * H_op c β hc hτ f ψ ψ.continuous_toFun s) =
      fun s : ℝ ↦ (-greenKernel c lam₁ lam₂ lam₃ (t - s)) *
        (H_op c β hc hτ f ψ ψ.continuous_toFun s -
          H_op c β hc hτ f ϕ ϕ.continuous_toFun s) := by ext s; ring
  rw [hfn] at hs
  have hsub : (-∫ s : ℝ, greenKernel c lam₁ lam₂ lam₃ (t - s) *
        H_op c β hc hτ f ψ ψ.continuous_toFun s) -
      (-∫ s : ℝ, greenKernel c lam₁ lam₂ lam₃ (t - s) *
        H_op c β hc hτ f ϕ ϕ.continuous_toFun s) =
      ∫ s : ℝ, (-greenKernel c lam₁ lam₂ lam₃ (t - s)) *
        (H_op c β hc hτ f ψ ψ.continuous_toFun s -
          H_op c β hc hτ f ϕ ϕ.continuous_toFun s) := by linarith
  rw [hsub]
  refine integral_nonneg fun s ↦ mul_nonneg
    (neg_nonneg.mpr (greenKernel_neg hc h₁₂ h₂₀ h₀₃ (t - s)).le)
    (sub_nonneg.mpr (lemma_3_1_order_preserving hc hτ hC2 ϕ ψ
      ϕ.continuous_toFun ψ.continuous_toFun (fun ξ ↦ ⟨(hϕ ξ).1, hle ξ, (hψ ξ).2⟩) s))

private lemma lowerSolution_le_F_weighted {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    {τ : ℝ} (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ}
    (hC2 : CondC2 c hc hτ K β f) (hC3 : CondC3 c hc hτ K β f)
    {lam₁ lam₂ lam₃ : ℝ} (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃)
    (hr₁ : charPoly c D β (lam₁ : ℂ) = 0)
    (hr₂ : charPoly c D β (lam₂ : ℂ) = 0)
    (hr₃ : charPoly c D β (lam₃ : ℂ) = 0)
    {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ : μ < min (-lam₂) lam₃)
    {u : B_mu μ} (hu_bd : ∀ t : ℝ, 0 ≤ u t ∧ u t ≤ K)
    (hlow : IsLowerSolution c D hc hτ f u) (t : ℝ) :
    u t ≤ F_weighted hc hD hβ hτ hC2 hμ₀
      (spectralGap_of_three_roots hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ) u t := by
  have h1 := lowerSolution_imp_le_F hc hD hβ hτ hC3 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃
    hlow.choose hu_bd hlow t
  have h2 := F_weighted_eq_F_op hc hD hβ hτ hC2 hC3 hμ₀
    (spectralGap_of_three_roots hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ) (ϕ := u) hu_bd t
  exact h1.trans_eq h2.symm

private lemma F_weighted_le_upperSolution {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    {τ : ℝ} (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ}
    (hC2 : CondC2 c hc hτ K β f) (hC3 : CondC3 c hc hτ K β f)
    {lam₁ lam₂ lam₃ : ℝ} (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃)
    (hr₁ : charPoly c D β (lam₁ : ℂ) = 0)
    (hr₂ : charPoly c D β (lam₂ : ℂ) = 0)
    (hr₃ : charPoly c D β (lam₃ : ℂ) = 0)
    {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ : μ < min (-lam₂) lam₃)
    {u : B_mu μ} (hu_bd : ∀ t : ℝ, 0 ≤ u t ∧ u t ≤ K)
    (hup : IsUpperSolution c D hc hτ f u) (t : ℝ) :
    F_weighted hc hD hβ hτ hC2 hμ₀
      (spectralGap_of_three_roots hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ) u t ≤ u t := by
  have h1 := upperSolution_imp_F_le hc hD hβ hτ hC3 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃
    hup.choose hu_bd hup t
  have h2 := F_weighted_eq_F_op hc hD hβ hτ hC2 hC3 hμ₀
    (spectralGap_of_three_roots hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ) (ϕ := u) hu_bd t
  exact h2.trans_le h1

private lemma tendsto_H_op_atBot {c β : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    {K : ℝ} {f : HistorySpace τ → ℝ} (hC1 : CondC1 hτ K f) (hC2 : CondC2 c hc hτ K β f)
    {ϕ : ℝ → ℝ} (hϕ : Continuous ϕ) (hbot : Filter.Tendsto ϕ Filter.atBot (nhds 0)) :
    Filter.Tendsto (H_op c β hc hτ f ϕ hϕ) Filter.atBot (nhds 0) := by
  have ⟨⟨_, _, hLip⟩, _, _⟩ := hC2
  let seg : ℝ → HistorySpace τ := fun s ↦
    scaledHistory c hc (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ s)
  have hseg_lim : Filter.Tendsto seg Filter.atBot (nhds (ContinuousMap.const _ 0)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M, hM⟩ := Filter.eventually_atBot.1 (Metric.tendsto_nhds.1 hbot (ε / 2) (half_pos hε))
    refine Filter.eventually_atBot.2 ⟨M, fun s hs ↦ ?_⟩
    have hdist_le : dist (seg s) (ContinuousMap.const _ 0) ≤ ε / 2 := by
      rw [ContinuousMap.dist_le (half_pos hε).le]
      intro θ
      simp only [seg, scaledHistory_apply, historySegment_apply, ContinuousMap.coe_const,
        Function.const_apply]
      exact (hM (s + c * θ.1) (by nlinarith [θ.2.2])).le
    exact lt_of_le_of_lt hdist_le (half_lt_self hε)
  have hf_lim : Filter.Tendsto (fun s ↦ f (seg s)) Filter.atBot (nhds 0) :=
    (hLip.continuous.continuousAt.tendsto.comp hseg_lim).trans (by rw [hC1.2.1])
  rw [H_op_def]
  simpa using (hbot.const_mul β).add hf_lim

private lemma tendsto_H_op_atTop_of_tendsto {c β : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    {K : ℝ} {f : HistorySpace τ → ℝ} (hC2 : CondC2 c hc hτ K β f)
    {ϕ : ℝ → ℝ} (hϕ : Continuous ϕ) {k : ℝ} (htop : Filter.Tendsto ϕ Filter.atTop (nhds k)) :
    Filter.Tendsto (H_op c β hc hτ f ϕ hϕ) Filter.atTop
      (nhds (β * k + f (ContinuousMap.const _ k))) := by
  have ⟨⟨_, _, hLip⟩, _, _⟩ := hC2
  let seg : ℝ → HistorySpace τ := fun s ↦
    scaledHistory c hc (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ s)
  have hseg_lim : Filter.Tendsto seg Filter.atTop (nhds (ContinuousMap.const _ k)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (Metric.tendsto_nhds.1 htop (ε / 2) (half_pos hε))
    refine Filter.eventually_atTop.2 ⟨M + c * τ, fun s hs ↦ ?_⟩
    have hdist_le : dist (seg s) (ContinuousMap.const _ k) ≤ ε / 2 := by
      rw [ContinuousMap.dist_le (half_pos hε).le]
      intro θ
      simp only [seg, scaledHistory_apply, historySegment_apply, ContinuousMap.coe_const,
        Function.const_apply]
      exact (hM (s + c * θ.1) (by nlinarith [θ.2.1])).le
    exact lt_of_le_of_lt hdist_le (half_lt_self hε)
  have hf_lim : Filter.Tendsto (fun s ↦ f (seg s)) Filter.atTop
      (nhds (f (ContinuousMap.const _ k))) :=
    hLip.continuous.continuousAt.tendsto.comp hseg_lim
  rw [H_op_def]
  exact (htop.const_mul β).add hf_lim

private lemma integrable_neg_greenKernel {c lam₁ lam₂ lam₃ : ℝ}
    (hc : 0 < c) (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃) :
    Integrable (fun u : ℝ ↦ -greenKernel c lam₁ lam₂ lam₃ u) := by
  have h₂₃ : lam₂ < lam₃ := h₂₀.trans h₀₃
  have h₁₃ : lam₁ < lam₃ := h₁₂.trans h₂₃
  obtain ⟨C_G, _, hG_bd⟩ := greenKernel_abs_exp_bound (c := c) (lam₃ := lam₃) h₁₂
  have hγ₀ : 0 < min (-lam₂) lam₃ := lt_min (neg_pos.mpr h₂₀) h₀₃
  have hint_exp : Integrable (fun u : ℝ ↦ Real.exp (-min (-lam₂) lam₃ * |u|)) := by
    simpa [neg_mul] using TauCeti.integrable_exp_neg_mul_abs hγ₀
  refine (hint_exp.const_mul C_G).mono'
    (greenKernel_continuous hc.ne' h₁₂.ne h₁₃.ne h₂₃.ne).neg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_neg]
  exact hG_bd u

/-- Lemma 3.8(1): under `(C1)`–`(C3)` and three distinct real roots
`λ₁ < λ₂ < 0 < λ₃` with `0 < μ < min (-λ₂) λ₃`, `F_weighted` maps `GammaWeighted μ K` into
itself. -/
theorem F_weighted_mapsTo_gammaWeighted {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    {τ : ℝ} (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ}
    (hC1 : CondC1 hτ K f) (hC2 : CondC2 c hc hτ K β f) (hC3 : CondC3 c hc hτ K β f)
    {lam₁ lam₂ lam₃ : ℝ} (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃)
    (hr₁ : charPoly c D β (lam₁ : ℂ) = 0)
    (hr₂ : charPoly c D β (lam₂ : ℂ) = 0)
    (hr₃ : charPoly c D β (lam₃ : ℂ) = 0)
    {μ : ℝ} (hμ₀ : 0 < μ) (hμ : μ < min (-lam₂) lam₃) :
    Set.MapsTo (F_weighted hc hD hβ hτ hC2 hμ₀.le
        (spectralGap_of_three_roots hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ))
      (GammaWeighted μ K) (GammaWeighted μ K) := by
  intro ϕ hϕ
  have h₂₃ : lam₂ < lam₃ := h₂₀.trans h₀₃
  have h₁₃ : lam₁ < lam₃ := h₁₂.trans h₂₃
  let F := F_weighted hc hD hβ hτ hC2 hμ₀.le
    (spectralGap_of_three_roots hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ)
  have hF_eq : ∀ t : ℝ, F ϕ t = ∫ u : ℝ, (-greenKernel c lam₁ lam₂ lam₃ u) *
      H_op c β hc hτ f ϕ ϕ.continuous_toFun (t - u) := by
    intro t
    rw [F_weighted_eq_greenConvolution hc hD hβ hτ hC2 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ₀.le hμ ϕ t,
      ← integral_neg]
    have hshift := MeasureTheory.integral_sub_left_eq_self
      (fun u : ℝ ↦ (-greenKernel c lam₁ lam₂ lam₃ u) *
        H_op c β hc hτ f ϕ ϕ.continuous_toFun (t - u))
      (volume : Measure ℝ) t
    rw [← hshift]
    congr 1; ext s; simp
  let M_H : ℝ := sSup (Set.range fun ψ : Gamma K ↦
    sSup (Set.range fun ξ : ℝ ↦ |H_op c β hc hτ f ψ.1 ψ.2.1 ξ|))
  have hH_bd : ∀ ξ : ℝ, |H_op c β hc hτ f ϕ ϕ.continuous_toFun ξ| ≤ M_H := by
    intro ξ
    have hrange_bdd :
        BddAbove (Set.range fun x : ℝ ↦ |H_op c β hc hτ f ϕ ϕ.continuous_toFun x|) := by
      refine ⟨β * K, ?_⟩
      rintro _ ⟨x, rfl⟩
      have hb := lemma_3_1_bounds hc hτ hC1 hC2 ϕ hϕ x
      dsimp only; rw [abs_of_nonneg hb.1]; exact hb.2
    exact (le_csSup hrange_bdd ⟨ξ, rfl⟩).trans (le_csSup hC3.2 ⟨⟨ϕ, hϕ⟩, rfl⟩)
  have hint_bound : Integrable (fun u : ℝ ↦ (-greenKernel c lam₁ lam₂ lam₃ u) * M_H) :=
    (integrable_neg_greenKernel hc h₁₂ h₂₀ h₀₃).mul_const M_H
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (fun u : ℝ ↦ (-greenKernel c lam₁ lam₂ lam₃ u) *
      H_op c β hc hτ f ϕ ϕ.continuous_toFun (t - u)) volume := fun t ↦
    ((greenKernel_continuous hc.ne' h₁₂.ne h₁₃.ne h₂₃.ne).neg.mul
      ((H_weighted hc hτ hC2 hμ₀.le ϕ).continuous_toFun.comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hF_dom : ∀ t : ℝ, ∀ᵐ u ∂volume, ‖(-greenKernel c lam₁ lam₂ lam₃ u) *
      H_op c β hc hτ f ϕ ϕ.continuous_toFun (t - u)‖ ≤
      (-greenKernel c lam₁ lam₂ lam₃ u) * M_H := fun t ↦
    Filter.Eventually.of_forall fun u ↦ by
      have hG_nonneg : 0 ≤ -greenKernel c lam₁ lam₂ lam₃ u :=
        neg_nonneg.mpr (greenKernel_neg hc h₁₂ h₂₀ h₀₃ u).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hG_nonneg]
      exact mul_le_mul_of_nonneg_left (hH_bd (t - u)) hG_nonneg
  refine ⟨(F ϕ).continuous_toFun, fun t₁ t₂ ht ↦ ?_, ?_, ?_⟩
  · rw [hF_eq t₁, hF_eq t₂]
    refine integral_mono (hint_bound.mono' (hF_meas t₁) (hF_dom t₁))
      (hint_bound.mono' (hF_meas t₂) (hF_dom t₂)) fun u ↦ mul_le_mul_of_nonneg_left
      (lemma_3_1_monotone hc hτ hC2 ϕ hϕ (by linarith : t₁ - u ≤ t₂ - u))
      (neg_nonneg.mpr (greenKernel_neg hc h₁₂ h₂₀ h₀₃ u).le)
  · have hH_bot : Filter.Tendsto (H_op c β hc hτ f ϕ ϕ.continuous_toFun) Filter.atBot (nhds 0) :=
      tendsto_H_op_atBot hc hτ hC1 hC2 ϕ.continuous_toFun hϕ.2.2.1
    have hlim : Filter.Tendsto (fun t : ℝ ↦ ∫ u : ℝ, (-greenKernel c lam₁ lam₂ lam₃ u) *
        H_op c β hc hτ f ϕ ϕ.continuous_toFun (t - u)) Filter.atBot (nhds (∫ _ : ℝ, (0 : ℝ))) :=
      MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun u : ℝ ↦ (-greenKernel c lam₁ lam₂ lam₃ u) * M_H)
        (Filter.Eventually.of_forall hF_meas) (Filter.Eventually.of_forall hF_dom) hint_bound
        (Filter.Eventually.of_forall fun u ↦ by
          have hsub : Filter.Tendsto (fun t : ℝ ↦ t - u) Filter.atBot Filter.atBot := by
            simpa [sub_eq_add_neg, add_comm] using
              (tendsto_const_nhds (x := -u)).add_atBot Filter.tendsto_id
          simpa only [Function.comp_def, mul_zero] using
            (hH_bot.comp hsub).const_mul (-greenKernel c lam₁ lam₂ lam₃ u))
    simp only [integral_zero] at hlim
    exact hlim.congr fun t ↦ (hF_eq t).symm
  · have hH_top : Filter.Tendsto (H_op c β hc hτ f ϕ ϕ.continuous_toFun) Filter.atTop
        (nhds (β * K + f (ContinuousMap.const _ K))) :=
      tendsto_H_op_atTop_of_tendsto hc hτ hC2 ϕ.continuous_toFun hϕ.2.2.2
    rw [hC1.2.2.1, add_zero] at hH_top
    have hlim : Filter.Tendsto (fun t : ℝ ↦ ∫ u : ℝ, (-greenKernel c lam₁ lam₂ lam₃ u) *
        H_op c β hc hτ f ϕ ϕ.continuous_toFun (t - u)) Filter.atTop
        (nhds (∫ u : ℝ, (-greenKernel c lam₁ lam₂ lam₃ u) * (β * K))) :=
      MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun u : ℝ ↦ (-greenKernel c lam₁ lam₂ lam₃ u) * M_H)
        (Filter.Eventually.of_forall hF_meas) (Filter.Eventually.of_forall hF_dom) hint_bound
        (Filter.Eventually.of_forall fun u ↦ by
          have hsub : Filter.Tendsto (fun t : ℝ ↦ t - u) Filter.atTop Filter.atTop := by
            simpa [sub_eq_add_neg, add_comm] using
              (tendsto_const_nhds (x := -u)).add_atTop Filter.tendsto_id
          exact (hH_top.comp hsub).const_mul (-greenKernel c lam₁ lam₂ lam₃ u))
    have hint_val : ∫ u : ℝ, (-greenKernel c lam₁ lam₂ lam₃ u) * (β * K) = K := by
      rw [integral_mul_const, integral_neg,
        integral_greenKernel hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃]
      have hβne : β ≠ 0 := hβ.ne'
      field_simp
    rw [hint_val] at hlim
    exact hlim.congr fun t ↦ (hF_eq t).symm

/-- Lemma 3.8(2) (Lipschitz continuity, Eq. (3.12)): `F_weighted` is globally
Lipschitz continuous on `B_μ`. -/
theorem F_weighted_lipschitzWith {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    {τ : ℝ} (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ}
    (hC2 : CondC2 c hc hτ K β f) {μ : ℝ} (hμ : 0 ≤ μ)
    (hgap : ∀ lam : ℂ, charPoly c D β lam = 0 → μ < |lam.re|) :
    ∃ K_lip : NNReal, LipschitzWith K_lip (F_weighted hc hD hβ hτ hC2 hμ hgap) := by
  obtain ⟨C_inv, hC_inv, hbd⟩ := diffOpInvWeighted_bounded hc hD hβ hμ hgap
  have ⟨⟨L, _, hLip⟩, _, _⟩ := hC2
  have hH_lip := lipschitzWith_H_weighted hc hτ hC2 hμ hLip
  let K_H : ℝ := (L : ℝ) * Real.exp (μ * (c * τ)) + β
  have hK_H : 0 ≤ K_H := by positivity
  refine ⟨⟨C_inv * K_H, mul_nonneg hC_inv.le hK_H⟩, LipschitzWith.of_dist_le_mul fun ϕ ψ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hsub_eq : F_weighted hc hD hβ hτ hC2 hμ hgap ϕ - F_weighted hc hD hβ hτ hC2 hμ hgap ψ =
      -(diffOpInvWeighted c D β μ hc hD hβ hμ hgap
        (H_weighted hc hτ hC2 hμ ϕ - H_weighted hc hτ hC2 hμ ψ)).toB_mu := by
    ext t
    simp only [Dynamics.ExpWeightedMap.sub_apply, F_weighted_apply,
      Dynamics.ExpWeightedMap.neg_apply, BC3_mu.toB_mu_apply, map_sub, BC3_mu.sub_apply]
    ring
  rw [hsub_eq, norm_neg]
  have h1 := (BC3_mu.norm_toB_mu_le _).trans
    (hbd (H_weighted hc hτ hC2 hμ ϕ - H_weighted hc hτ hC2 hμ ψ))
  have h2 : ‖H_weighted hc hτ hC2 hμ ϕ - H_weighted hc hτ hC2 hμ ψ‖ ≤ K_H * ‖ϕ - ψ‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact hH_lip.dist_le_mul ϕ ψ
  calc ‖(diffOpInvWeighted c D β μ hc hD hβ hμ hgap
          (H_weighted hc hτ hC2 hμ ϕ - H_weighted hc hτ hC2 hμ ψ)).toB_mu‖
      ≤ C_inv * ‖H_weighted hc hτ hC2 hμ ϕ - H_weighted hc hτ hC2 hμ ψ‖ := h1
    _ ≤ C_inv * (K_H * ‖ϕ - ψ‖) := mul_le_mul_of_nonneg_left h2 hC_inv.le
    _ = C_inv * K_H * ‖ϕ - ψ‖ := by ring

/-- Lemma 3.8(2) (continuity): `F_weighted` is continuous on `B_μ`. -/
theorem F_weighted_continuous {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    {τ : ℝ} (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ}
    (hC2 : CondC2 c hc hτ K β f) {μ : ℝ} (hμ : 0 ≤ μ)
    (hgap : ∀ lam : ℂ, charPoly c D β lam = 0 → μ < |lam.re|) :
    Continuous (F_weighted hc hD hβ hτ hC2 hμ hgap) := by
  obtain ⟨_, hLip⟩ := F_weighted_lipschitzWith hc hD hβ hτ hC2 hμ hgap
  exact hLip.continuous

private lemma norm_deriv_greenKernel_le {c lam₁ lam₂ lam₃ : ℝ}
    (hc : 0 < c) (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃) :
    ∃ γ > 0, ∃ C₁ > 0, ∀ ξ : ℝ,
      ‖deriv (greenKernel c lam₁ lam₂ lam₃) ξ‖ ≤ C₁ * Real.exp (-γ * |ξ|) := by
  have h₂₃ : lam₂ < lam₃ := h₂₀.trans h₀₃
  have h₁₃ : lam₁ < lam₃ := h₁₂.trans h₂₃
  obtain ⟨γ, hγ, hdec⟩ := greenKernel_exp_decay hc h₁₂ h₂₀ h₀₃
  obtain ⟨C₁, hC₁, hbound⟩ := hdec 1 (by norm_num)
  refine ⟨γ, hγ, C₁, hC₁, fun ξ ↦ ?_⟩
  rw [Real.norm_eq_abs]
  by_cases hξ : ξ = 0
  · subst hξ
    let u : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
    have hu_lim : Filter.Tendsto u Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine le_of_tendsto_of_tendsto
      ((greenKernel_deriv_continuous hc.ne' h₁₂.ne h₁₃.ne h₂₃.ne).abs.continuousAt.tendsto.comp
        hu_lim)
      ((by fun_prop : Continuous fun x : ℝ ↦ C₁ * Real.exp (-γ * |x|)).continuousAt.tendsto.comp
        hu_lim)
      (Filter.Eventually.of_forall fun m ↦ by
        simpa [iteratedDeriv_one] using hbound (u m) (one_div_ne_zero (by positivity)))
  · simpa [iteratedDeriv_one] using hbound ξ hξ

private lemma F_weighted_lip_on_Icc {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    {τ : ℝ} (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ}
    (hC1 : CondC1 hτ K f) (hC2 : CondC2 c hc hτ K β f)
    {lam₁ lam₂ lam₃ : ℝ} (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃)
    (hr₁ : charPoly c D β (lam₁ : ℂ) = 0)
    (hr₂ : charPoly c D β (lam₂ : ℂ) = 0)
    (hr₃ : charPoly c D β (lam₃ : ℂ) = 0)
    {μ : ℝ} (hμ₀ : 0 < μ) (hμ : μ < min (-lam₂) lam₃) (n : ℕ) :
    ∃ L_n ≥ 0, ∀ ϕ ∈ GammaWeighted μ K,
      ∀ t₁ ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ t₂ ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
        dist (F_weighted hc hD hβ hτ hC2 hμ₀.le
            (spectralGap_of_three_roots hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ) ϕ t₁)
          (F_weighted hc hD hβ hτ hC2 hμ₀.le
            (spectralGap_of_three_roots hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ) ϕ t₂) ≤
          L_n * dist t₁ t₂ := by
  have h₂₃ : lam₂ < lam₃ := h₂₀.trans h₀₃
  have h₁₃ : lam₁ < lam₃ := h₁₂.trans h₂₃
  obtain ⟨γ, hγ, C₁, hC₁, hderiv_bd⟩ := norm_deriv_greenKernel_le hc h₁₂ h₂₀ h₀₃
  have hG_diff : Differentiable ℝ (greenKernel c lam₁ lam₂ lam₃) :=
    greenKernel_differentiable hc.ne' h₁₂.ne h₁₃.ne h₂₃.ne
  let L_n : ℝ := C₁ * Real.exp (γ * (n : ℝ)) * (β * K) * ∫ s : ℝ, Real.exp (-γ * |s|)
  have hint_exp : Integrable (fun s : ℝ ↦ Real.exp (-γ * |s|)) := by
    simpa [neg_mul] using TauCeti.integrable_exp_neg_mul_abs hγ
  refine ⟨L_n, mul_nonneg (by have hK_nn : 0 ≤ K := hC1.1.le; positivity)
    (integral_nonneg fun s ↦ (Real.exp_pos _).le), fun ϕ hϕ t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq,
    F_weighted_eq_greenConvolution hc hD hβ hτ hC2 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ₀.le hμ ϕ t₁,
    F_weighted_eq_greenConvolution hc hD hβ hτ hC2 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ₀.le hμ ϕ t₂]
  have hs := integral_sub
    (integrable_greenKernel_mul_B_mu hc h₁₂ h₂₀ h₀₃ hμ (H_weighted hc hτ hC2 hμ₀.le ϕ) t₁)
    (integrable_greenKernel_mul_B_mu hc h₁₂ h₂₀ h₀₃ hμ (H_weighted hc hτ hC2 hμ₀.le ϕ) t₂)
  simp only [H_weighted_apply] at hs
  have hsub : (-∫ s : ℝ, greenKernel c lam₁ lam₂ lam₃ (t₁ - s) *
        H_op c β hc hτ f ϕ ϕ.continuous_toFun s) -
      (-∫ s : ℝ, greenKernel c lam₁ lam₂ lam₃ (t₂ - s) *
        H_op c β hc hτ f ϕ ϕ.continuous_toFun s) =
      -(∫ s : ℝ, (greenKernel c lam₁ lam₂ lam₃ (t₁ - s) -
        greenKernel c lam₁ lam₂ lam₃ (t₂ - s)) *
        H_op c β hc hτ f ϕ ϕ.continuous_toFun s) := by
    have hfn : (fun s : ℝ ↦ (greenKernel c lam₁ lam₂ lam₃ (t₁ - s) -
          greenKernel c lam₁ lam₂ lam₃ (t₂ - s)) * H_op c β hc hτ f ϕ ϕ.continuous_toFun s) =
        fun s : ℝ ↦ greenKernel c lam₁ lam₂ lam₃ (t₁ - s) *
          H_op c β hc hτ f ϕ ϕ.continuous_toFun s -
          greenKernel c lam₁ lam₂ lam₃ (t₂ - s) * H_op c β hc hτ f ϕ ϕ.continuous_toFun s := by
      ext s; ring
    rw [hfn, hs]; ring
  rw [hsub, abs_neg]
  have hpt_bd : ∀ s : ℝ,
      |(greenKernel c lam₁ lam₂ lam₃ (t₁ - s) - greenKernel c lam₁ lam₂ lam₃ (t₂ - s)) *
        H_op c β hc hτ f ϕ ϕ.continuous_toFun s| ≤
      (C₁ * Real.exp (γ * (n : ℝ)) * (β * K) * |t₁ - t₂|) * Real.exp (-γ * |s|) := by
    intro s
    rw [abs_mul]
    have hG_mvt : |greenKernel c lam₁ lam₂ lam₃ (t₁ - s) - greenKernel c lam₁ lam₂ lam₃ (t₂ - s)| ≤
        (C₁ * Real.exp (γ * (n : ℝ)) * Real.exp (-γ * |s|)) * |t₁ - t₂| := by
      let a : ℝ := min (t₁ - s) (t₂ - s)
      let b : ℝ := max (t₁ - s) (t₂ - s)
      have hderiv_Icc : ∀ ξ ∈ Set.Icc a b, ‖deriv (greenKernel c lam₁ lam₂ lam₃) ξ‖ ≤
          C₁ * Real.exp (γ * (n : ℝ)) * Real.exp (-γ * |s|) := by
        intro ξ hξ
        have ha_ge : -(n : ℝ) - s ≤ a := le_min (by linarith [ht₁.1]) (by linarith [ht₂.1])
        have hb_le : b ≤ (n : ℝ) - s := max_le (by linarith [ht₁.2]) (by linarith [ht₂.2])
        have hξs : |ξ + s| ≤ (n : ℝ) := abs_le.2 ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
        have hs_le : |s| ≤ (n : ℝ) + |ξ| := by
          have h := abs_add_le (ξ + s) (-ξ)
          rw [show ξ + s + -ξ = s by ring, abs_neg] at h; linarith
        have hexp : Real.exp (-γ * |ξ|) ≤ Real.exp (γ * (n : ℝ)) * Real.exp (-γ * |s|) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
        exact ((hderiv_bd ξ).trans (mul_le_mul_of_nonneg_left hexp hC₁.le)).trans_eq (by ring)
      have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
        (fun x _ ↦ hG_diff.differentiableAt) hderiv_Icc
        ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
      have hsub_eq : ‖(t₁ - s) - (t₂ - s)‖ = |t₁ - t₂| := by rw [Real.norm_eq_abs]; ring_nf
      simpa [Real.norm_eq_abs, hsub_eq, abs_sub_comm] using hmvt
    have hH_bd := lemma_3_1_bounds hc hτ hC1 hC2 ϕ hϕ s
    have hH_abs : |H_op c β hc hτ f ϕ ϕ.continuous_toFun s| ≤ β * K := by
      rw [abs_of_nonneg hH_bd.1]; exact hH_bd.2
    exact (mul_le_mul hG_mvt hH_abs (abs_nonneg _) (by positivity)).trans_eq (by ring)
  calc |∫ s : ℝ, (greenKernel c lam₁ lam₂ lam₃ (t₁ - s) -
          greenKernel c lam₁ lam₂ lam₃ (t₂ - s)) *
          H_op c β hc hτ f ϕ ϕ.continuous_toFun s|
      ≤ ∫ s : ℝ, |(greenKernel c lam₁ lam₂ lam₃ (t₁ - s) -
          greenKernel c lam₁ lam₂ lam₃ (t₂ - s)) *
          H_op c β hc hτ f ϕ ϕ.continuous_toFun s| := abs_integral_le_integral_abs
    _ ≤ ∫ s : ℝ, (C₁ * Real.exp (γ * (n : ℝ)) * (β * K) * |t₁ - t₂|) * Real.exp (-γ * |s|) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (hint_exp.const_mul _) (Filter.Eventually.of_forall hpt_bd)
    _ = L_n * |t₁ - t₂| := by rw [integral_const_mul]; dsimp [L_n]; ring

/-- Lemma 3.8(3) (compactness): under `(C1)`–`(C3)` and three distinct real roots
`λ₁ < λ₂ < 0 < λ₃` with `0 < μ < min (-λ₂) λ₃`, the image `F_weighted '' GammaWeighted μ K` has
compact closure in `B_μ`. -/
theorem F_weighted_isCompact_closure_image {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    {τ : ℝ} (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ}
    (hC1 : CondC1 hτ K f) (hC2 : CondC2 c hc hτ K β f) (hC3 : CondC3 c hc hτ K β f)
    {lam₁ lam₂ lam₃ : ℝ} (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃)
    (hr₁ : charPoly c D β (lam₁ : ℂ) = 0)
    (hr₂ : charPoly c D β (lam₂ : ℂ) = 0)
    (hr₃ : charPoly c D β (lam₃ : ℂ) = 0)
    {μ : ℝ} (hμ₀ : 0 < μ) (hμ : μ < min (-lam₂) lam₃) :
    IsCompact (closure (F_weighted hc hD hβ hτ hC2 hμ₀.le
        (spectralGap_of_three_roots hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ) ''
      GammaWeighted μ K)) := by
  let F := F_weighted hc hD hβ hτ hC2 hμ₀.le
    (spectralGap_of_three_roots hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ)
  have hmaps := F_weighted_mapsTo_gammaWeighted hc hD hβ hτ hC1 hC2 hC3 h₁₂ h₂₀ h₀₃
    hr₁ hr₂ hr₃ hμ₀ hμ
  refine (Metric.totallyBounded_iff.2 fun ε hε ↦ ?_).closure.isCompact_of_isClosed isClosed_closure
  have hexp_lim : Filter.Tendsto (fun n : ℕ ↦ 2 * K * Real.exp (-μ * (n : ℝ)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ -μ * (n : ℝ)) Filter.atTop Filter.atBot :=
      tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hμ₀)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (2 * K)
  obtain ⟨n, hn⟩ := (hexp_lim.eventually (gt_mem_nhds (half_pos hε))).exists
  let I_n : Type := Set.Icc (-(n : ℝ)) (n : ℝ)
  have hcomp_In : CompactSpace I_n := isCompact_iff_compactSpace.1 isCompact_Icc
  let res : B_mu μ → (I_n →ᵇ ℝ) := fun ψ ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : I_n ↦ ψ x.1, ψ.continuous_toFun.comp continuous_subtype_val⟩
  let A_n : Set (I_n →ᵇ ℝ) := res '' (F '' GammaWeighted μ K)
  obtain ⟨L_n, hL_n, hlip_n⟩ := F_weighted_lip_on_Icc hc hD hβ hτ hC1 hC2
    h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ₀ hμ n
  have hcomp_An : IsCompact (closure A_n) := by
    refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (0 : ℝ) K) isCompact_Icc A_n
      (fun g x ⟨ψ, ⟨ϕ, hϕ, hψ⟩, hg⟩ ↦ by rw [← hg, ← hψ]; exact mem_gamma_bounds (hmaps hϕ) x.1)
      fun x₀ ↦ ?_
    rw [Metric.equicontinuousAt_iff]
    refine fun δ hδ ↦ ⟨δ / (L_n + 1), div_pos hδ (by positivity), fun x hx i ↦ ?_⟩
    obtain ⟨ψ, ⟨ϕ, hϕ, hψ⟩, hg⟩ := i.2
    have hgx₀ : i.1 x₀ = F ϕ x₀.1 := by rw [← hg, ← hψ]; rfl
    have hgx : i.1 x = F ϕ x.1 := by rw [← hg, ← hψ]; rfl
    rw [hgx₀, hgx, dist_comm]
    calc dist (F ϕ x.1) (F ϕ x₀.1) ≤ L_n * dist x.1 x₀.1 := hlip_n ϕ hϕ x.1 x.2 x₀.1 x₀.2
      _ ≤ L_n * (δ / (L_n + 1)) := mul_le_mul_of_nonneg_left hx.le hL_n
      _ < δ := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨T₀, hT₀_fin, hT₀_cov⟩ := Metric.totallyBounded_iff.1
    (hcomp_An.totallyBounded.subset subset_closure) (ε / 4) (by positivity)
  let T₁ : Set (I_n →ᵇ ℝ) := {g ∈ T₀ | ∃ ψ ∈ F '' GammaWeighted μ K, res ψ ∈ Metric.ball g (ε / 4)}
  have : Finite T₁ := (hT₀_fin.subset (Set.sep_subset _ _)).to_subtype
  let pick : T₁ → B_mu μ := fun g ↦ g.2.2.choose
  refine ⟨Set.range pick, Set.finite_range pick, fun ψ hψ ↦ ?_⟩
  obtain ⟨g, hgT₀, hg_ball⟩ := Set.mem_iUnion₂.1 (hT₀_cov ⟨ψ, hψ, rfl⟩)
  let g' : T₁ := ⟨g, ⟨hgT₀, ψ, hψ, hg_ball⟩⟩
  let ψ₀ : B_mu μ := pick g'
  have hψ₀_mem : ψ₀ ∈ F '' GammaWeighted μ K := g'.2.2.choose_spec.1
  have hψ₀_ball : dist g (res ψ₀) < ε / 4 := Metric.mem_ball_comm.1 g'.2.2.choose_spec.2
  have hres_dist : dist (res ψ) (res ψ₀) < ε / 2 :=
    (dist_triangle _ g _).trans_lt (add_lt_add (Metric.mem_ball.1 hg_ball) hψ₀_ball |>.trans_eq
      (by ring))
  refine Set.mem_iUnion₂.2 ⟨ψ₀, ⟨g', rfl⟩, Metric.mem_ball.2
    (lt_of_le_of_lt (Dynamics.ExpWeightedMap.dist_le.2 fun t ↦ ?_) (half_lt_self hε))⟩
  by_cases ht : |t| ≤ (n : ℝ)
  · have hexp_le : Real.exp (-μ * |t|) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ₀.le) (abs_nonneg t))
    have hpt : dist (res ψ ⟨t, abs_le.1 ht⟩) (res ψ₀ ⟨t, abs_le.1 ht⟩) ≤
        dist (res ψ) (res ψ₀) := BoundedContinuousFunction.dist_coe_le_dist _
    change Real.exp (-μ * |t|) *
        dist (res ψ ⟨t, abs_le.1 ht⟩) (res ψ₀ ⟨t, abs_le.1 ht⟩) ≤ ε / 2
    exact (mul_le_mul hexp_le hpt dist_nonneg zero_le_one).trans ((one_mul _).trans_le hres_dist.le)
  · have ht_gt : (n : ℝ) < |t| := not_le.1 ht
    rcases hψ with ⟨ϕ₁, hϕ₁, hψ_eq⟩
    rcases hψ₀_mem with ⟨ϕ₂, hϕ₂, hψ₀_eq⟩
    rw [← hψ_eq, ← hψ₀_eq]
    have hb₁ := mem_gamma_bounds (hmaps hϕ₁) t
    have hb₂ := mem_gamma_bounds (hmaps hϕ₂) t
    have hdiff_bd : dist (F ϕ₁ t) (F ϕ₂ t) ≤ 2 * K := by
      rw [Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith⟩
    have hexp_le : Real.exp (-μ * |t|) ≤ Real.exp (-μ * (n : ℝ)) :=
      Real.exp_le_exp.2 (by nlinarith)
    calc Real.exp (-μ * |t|) * dist (F ϕ₁ t) (F ϕ₂ t)
        ≤ Real.exp (-μ * (n : ℝ)) * (2 * K) :=
          mul_le_mul hexp_le hdiff_bd dist_nonneg (Real.exp_pos _).le
      _ = 2 * K * Real.exp (-μ * (n : ℝ)) := by ring
      _ ≤ ε / 2 := hn.le

end WeightedOperatorsAndSchauder

/-! ### 3. Theorem 3.9: Traveling waves between upper and lower solutions -/

section TheoremMain1

/-- Theorem 3.9: under `(C1)`–`(C3)` and three distinct real roots
`λ₁ < λ₂ < 0 < λ₃` of `charPoly c D β`, if `overline_ϕ, underline_ϕ ∈ Γ` are ordered upper and
lower solutions with `0 ≤ underline_ϕ t ≤ overline_ϕ t` for all `t ∈ ℝ`, then there exists a
monotone traveling-wave solution `ϕ ∈ Γ ∩ BC^3(ℝ, ℝ)` of `profileODE` satisfying
`underline_ϕ t ≤ ϕ t ≤ overline_ϕ t` for all `t ∈ ℝ`. -/
theorem exists_travelingWave_between_upper_lower {c D β : ℝ} (hc : 0 < c) (hD : 0 < D)
    {τ : ℝ} (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ}
    (hC1 : CondC1 hτ K f) (hC2 : CondC2 c hc hτ K β f) (hC3 : CondC3 c hc hτ K β f)
    {lam₁ lam₂ lam₃ : ℝ} (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃)
    (hr₁ : charPoly c D β (lam₁ : ℂ) = 0)
    (hr₂ : charPoly c D β (lam₂ : ℂ) = 0)
    (hr₃ : charPoly c D β (lam₃ : ℂ) = 0)
    {overline_ϕ underline_ϕ : ℝ → ℝ}
    (hover : overline_ϕ ∈ Gamma K) (hunder : underline_ϕ ∈ Gamma K)
    (hup : IsUpperSolution c D hc hτ f overline_ϕ)
    (hlow : IsLowerSolution c D hc hτ f underline_ϕ)
    (hle : ∀ t : ℝ, 0 ≤ underline_ϕ t ∧ underline_ϕ t ≤ overline_ϕ t) :
    ∃ (ϕ : ℝ → ℝ) (hmem : MemBCk 3 ϕ), ϕ ∈ Gamma K ∧
      profileODE c D hc hτ f ϕ hmem.1.continuous ∧
      ∀ t : ℝ, underline_ϕ t ≤ ϕ t ∧ ϕ t ≤ overline_ϕ t := by
  have hβ : 0 < β := hC2.2.1
  let μ : ℝ := min (-lam₂) lam₃ / 2
  have hγ₀ : 0 < min (-lam₂) lam₃ := lt_min (neg_pos.mpr h₂₀) h₀₃
  have hμ₀ : 0 < μ := half_pos hγ₀
  have hμ : μ < min (-lam₂) lam₃ := half_lt_self hγ₀
  let u_low : B_mu μ := liftBmuOfBounded hμ₀.le underline_ϕ hunder.1 (mem_gamma_bounds hunder)
  let u_high : B_mu μ := liftBmuOfBounded hμ₀.le overline_ϕ hover.1 (mem_gamma_bounds hover)
  let C : Set (B_mu μ) := GammaOrderInterval u_low u_high
  have hC_sub : C ⊆ GammaWeighted μ K :=
    gammaOrderInterval_subset_gammaWeighted (hunder : u_low ∈ GammaWeighted μ K)
      (hover : u_high ∈ GammaWeighted μ K)
  let F := F_weighted hc hD hβ hτ hC2 hμ₀.le
    (spectralGap_of_three_roots hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ)
  have hF_maps : Set.MapsTo F C C := by
    intro ϕ hϕ
    have hϕ_gam : ϕ ∈ GammaWeighted μ K := hC_sub hϕ
    have hϕ_bd := mem_gamma_bounds hϕ_gam
    have hmono := F_weighted_monotoneOn hc hD hβ hτ hC2 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ₀.le hμ
    refine ⟨(F_weighted_mapsTo_gammaWeighted hc hD hβ hτ hC1 hC2 hC3 h₁₂ h₂₀ h₀₃
        hr₁ hr₂ hr₃ hμ₀ hμ hϕ_gam).2.1, fun t ↦ ⟨?_, ?_⟩⟩
    · exact (lowerSolution_le_F_weighted hc hD hβ hτ hC2 hC3 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃
        hμ₀.le hμ (mem_gamma_bounds hunder) hlow t).trans
        (hmono (mem_gamma_bounds hunder) hϕ_bd (fun ξ ↦ (hϕ.2 ξ).1) t)
    · exact (hmono hϕ_bd (mem_gamma_bounds hover) (fun ξ ↦ (hϕ.2 ξ).2) t).trans
        (F_weighted_le_upperSolution hc hD hβ hτ hC2 hC3 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃
          hμ₀.le hμ (mem_gamma_bounds hover) hup t)
  obtain ⟨ϕ_w, hϕ_C, hfix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    (gammaOrderInterval_isClosed u_low u_high) (gammaOrderInterval_convex u_low u_high)
    (gammaOrderInterval_nonempty hunder.2.1 (fun t ↦ (hle t).2))
    (F_weighted_continuous hc hD hβ hτ hC2 hμ₀.le _).continuousOn hF_maps
    ((F_weighted_isCompact_closure_image hc hD hβ hτ hC1 hC2 hC3 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃
      hμ₀ hμ).of_isClosed_subset isClosed_closure (closure_mono (Set.image_mono hC_sub)))
  have hϕ_gam : ϕ_w ∈ GammaWeighted μ K := hC_sub hϕ_C
  obtain ⟨hmem, hode⟩ := fixedPoint_memBCk_three_and_profileODE hc hD hβ hτ hC2 hC3 hμ₀.le
    (spectralGap_of_three_roots hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ) hfix.eq (mem_gamma_bounds hϕ_gam)
  exact ⟨ϕ_w, hmem, hϕ_gam, hode, hϕ_C.2⟩

end TheoremMain1

/-! ### 4. Lemma 3.10 and Remark: Vanishing derivatives at `+∞` -/

section VanishingDerivatives

/-- Lemma 3.10: if `ϕ : ℝ → ℝ` is differentiable, `deriv ϕ` is uniformly continuous,
and `lim_{t → +∞} ϕ(t) = a`, then `lim_{t → +∞} ϕ'(t) = 0`. -/
theorem tendsto_deriv_zero_of_uniformContinuous_of_tendsto {ϕ : ℝ → ℝ} {a : ℝ}
    (hdiff : Differentiable ℝ ϕ) (huc : UniformContinuous (deriv ϕ))
    (hlim : Filter.Tendsto ϕ Filter.atTop (nhds a)) :
    Filter.Tendsto (deriv ϕ) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, huc_δ⟩ := Metric.uniformContinuous_iff.1 huc (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hlim ((ε * δ) / 8) (by positivity)
  refine ⟨M, fun t ht ↦ ?_⟩
  have ht' : t < t + δ / 2 := lt_add_of_pos_right t (half_pos hδ)
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope ϕ ht'
    hdiff.continuous.continuousOn hdiff.differentiableOn
  have hξ_dist : dist t ξ < δ := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hξ.1)]
    linarith [hξ.2]
  have hd_diff : |deriv ϕ t - deriv ϕ ξ| < ε / 2 := by
    simpa [Real.dist_eq] using huc_δ hξ_dist
  have hnum : |ϕ (t + δ / 2) - ϕ t| < (ε * δ) / 4 := by
    have h1 := hM (t + δ / 2) (by linarith)
    have h2 := hM t ht
    calc |ϕ (t + δ / 2) - ϕ t| = |(ϕ (t + δ / 2) - a) - (ϕ t - a)| := by ring_nf
      _ ≤ |ϕ (t + δ / 2) - a| + |ϕ t - a| := abs_sub _ _
      _ < (ε * δ) / 8 + (ε * δ) / 8 := add_lt_add h1 h2
      _ = (ε * δ) / 4 := by ring
  have hd_ξ : |deriv ϕ ξ| < ε / 2 := by
    rw [hslope, show t + δ / 2 - t = δ / 2 by ring, abs_div, abs_of_pos (half_pos hδ),
      div_lt_iff₀ (half_pos hδ)]
    linarith
  have htri : |deriv ϕ t| ≤ |deriv ϕ t - deriv ϕ ξ| + |deriv ϕ ξ| := by
    have h := abs_add_le (deriv ϕ t - deriv ϕ ξ) (deriv ϕ ξ)
    simpa using h
  simpa [Real.dist_eq] using htri.trans_lt (add_lt_add hd_diff hd_ξ)

private lemma uniformContinuous_of_deriv_bdd {g : ℝ → ℝ} (hdiff : Differentiable ℝ g)
    {C : ℝ} (hC : ∀ t : ℝ, |deriv g t| ≤ C) : UniformContinuous g := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨ε / (|C| + 1), div_pos hε (by positivity), fun x y hxy ↦ ?_⟩
  have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := g)
    (fun z _ ↦ hdiff.differentiableAt)
    (fun z _ ↦ by rw [Real.norm_eq_abs]; exact (hC z).trans (le_abs_self C))
    (Set.mem_univ x) (Set.mem_univ y)
  have hxy' : dist x y < ε / (|C| + 1) := hxy
  calc dist (g x) (g y)
      ≤ |C| * dist x y := by simpa [Real.dist_eq, Real.norm_eq_abs, abs_sub_comm] using hmvt
    _ ≤ |C| * (ε / (|C| + 1)) := mul_le_mul_of_nonneg_left hxy'.le (abs_nonneg C)
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

/-- Remark following Lemma 3.10: if `ϕ ∈ BC^3(ℝ, ℝ)` and `lim_{t → +∞} ϕ(t) = a`,
then both `lim_{t → +∞} ϕ'(t) = 0` and `lim_{t → +∞} ϕ''(t) = 0`. -/
theorem tendsto_derivs_zero_of_memBCk_three_of_tendsto {ϕ : ℝ → ℝ} {a : ℝ}
    (hmem : MemBCk 3 ϕ) (hlim : Filter.Tendsto ϕ Filter.atTop (nhds a)) :
    Filter.Tendsto (deriv ϕ) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (iteratedDeriv 2 ϕ) Filter.atTop (nhds 0) := by
  have hdiff0 : Differentiable ℝ ϕ := hmem.1.differentiable (by norm_num)
  have hcd1 : ContDiff ℝ 2 (deriv ϕ) :=
    ((contDiff_succ_iff_deriv (n := (2 : ℕ))).mp hmem.1).2.2
  have hdiff1 : Differentiable ℝ (deriv ϕ) := hcd1.differentiable (by norm_num)
  have hdiff2 : Differentiable ℝ (iteratedDeriv 2 ϕ) :=
    hmem.1.differentiable_iteratedDeriv 2 (by norm_num)
  obtain ⟨C₂, hC₂⟩ := (memBCk_iff 3 ϕ).1 hmem |>.2 2 (by norm_num)
  have hfn : deriv (deriv ϕ) = iteratedDeriv 2 ϕ := funext fun z ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have huc1 : UniformContinuous (deriv ϕ) := uniformContinuous_of_deriv_bdd hdiff1 fun z ↦ by
    rw [hfn]; exact hC₂ z
  have hlim1 : Filter.Tendsto (deriv ϕ) Filter.atTop (nhds 0) :=
    tendsto_deriv_zero_of_uniformContinuous_of_tendsto hdiff0 huc1 hlim
  obtain ⟨C₃, hC₃⟩ := (memBCk_iff 3 ϕ).1 hmem |>.2 3 le_rfl
  have huc2 : UniformContinuous (deriv (deriv ϕ)) := by
    rw [hfn]
    exact uniformContinuous_of_deriv_bdd hdiff2 fun z ↦ by rw [← iteratedDeriv_succ]; exact hC₃ z
  have hlim2 : Filter.Tendsto (iteratedDeriv 2 ϕ) Filter.atTop (nhds 0) := by
    have h := tendsto_deriv_zero_of_uniformContinuous_of_tendsto hdiff1 huc2 hlim1
    rwa [hfn] at h
  exact ⟨hlim1, hlim2⟩

end VanishingDerivatives

/-! ### 5. Theorem 3.11: Traveling waves without `-∞` lower-solution limit -/

section TheoremMain2

private lemma eq_K_of_profileODE_tendsto {c D : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    {K β : ℝ} {f : HistorySpace τ → ℝ}
    (hC1 : CondC1 hτ K f) (hC2 : CondC2 c hc hτ K β f)
    {ϕ : ℝ → ℝ} (hmem : MemBCk 3 ϕ) (hode : profileODE c D hc hτ f ϕ hmem.1.continuous)
    {a k : ℝ} (ha : 0 < a) (hak : a ≤ k) (hkK : k ≤ K)
    (hlim : Filter.Tendsto ϕ Filter.atTop (nhds k)) :
    k = K := by
  by_contra hne
  have hk_lt : k < K := lt_of_le_of_ne hkK hne
  have hk_pos : 0 < k := lt_of_lt_of_le ha hak
  obtain ⟨hlim1, hlim2⟩ := tendsto_derivs_zero_of_memBCk_three_of_tendsto hmem hlim
  have hH_lim := tendsto_H_op_atTop_of_tendsto hc hτ hC2 hmem.1.continuous hlim
  have hd3_eq : ∀ t : ℝ, iteratedDeriv 3 ϕ t =
      deriv ϕ t - (D / c) * iteratedDeriv 2 ϕ t -
        (1 / c) * (H_op c β hc hτ f ϕ hmem.1.continuous t - β * ϕ t) := fun t ↦ by
    have hode_t := hode t
    change 1 * c * iteratedDeriv 3 ϕ t + D * iteratedDeriv 2 ϕ t - c * deriv ϕ t +
      scaledReaction c hc hτ f
        (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hmem.1.continuous t) = 0 at hode_t
    rw [H_op_apply]
    have hcne : c ≠ 0 := hc.ne'
    field_simp; linarith
  have hd3_lim : Filter.Tendsto (iteratedDeriv 3 ϕ) Filter.atTop
      (nhds (-f (ContinuousMap.const _ k) / c)) := by
    have h := (hlim1.sub (hlim2.const_mul (D / c))).sub
      ((hH_lim.sub (hlim.const_mul β)).const_mul (1 / c))
    refine (h.congr fun t ↦ (hd3_eq t).symm).trans ?_
    rw [show 0 - (D / c) * 0 - (1 / c) * (β * k + f (ContinuousMap.const _ k) - β * k) =
      -f (ContinuousMap.const _ k) / c by ring]
  have hdiff2 : Differentiable ℝ (iteratedDeriv 2 ϕ) :=
    hmem.1.differentiable_iteratedDeriv 2 (by norm_num)
  have hξ_ex : ∀ t : ℝ, ∃ ξ ∈ Set.Ioo t (t + 1),
      iteratedDeriv 3 ϕ ξ = iteratedDeriv 2 ϕ (t + 1) - iteratedDeriv 2 ϕ t := fun t ↦ by
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (iteratedDeriv 2 ϕ) (lt_add_one t)
      hdiff2.continuous.continuousOn hdiff2.differentiableOn
    exact ⟨ξ, hξ, by rw [iteratedDeriv_succ, hslope]; ring⟩
  choose ξ hξ_mem hξ_eq using hξ_ex
  have hξ_top : Filter.Tendsto ξ Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun t ↦ (hξ_mem t).1.le) Filter.tendsto_id
  have hlim_b : Filter.Tendsto (fun t ↦ iteratedDeriv 2 ϕ (t + 1) - iteratedDeriv 2 ϕ t)
      Filter.atTop (nhds 0) := by
    have hadd : Filter.Tendsto (fun t : ℝ ↦ t + 1) Filter.atTop Filter.atTop := by
      simpa [add_comm] using (tendsto_const_nhds (x := (1 : ℝ))).add_atTop Filter.tendsto_id
    simpa using (hlim2.comp hadd).sub hlim2
  have hzero_div : -f (ContinuousMap.const _ k) / c = 0 :=
    tendsto_nhds_unique ((hd3_lim.comp hξ_top).congr hξ_eq) hlim_b
  have hf_zero : f (ContinuousMap.const _ k) = 0 := by
    have hmul := congrArg (fun x ↦ -(x * c)) hzero_div
    have hcne : c ≠ 0 := hc.ne'
    simpa [div_mul_cancel₀ _ hcne] using hmul
  exact (hC1.2.2.2 k hk_pos hk_lt).ne' hf_zero

/-- Theorem 3.11: under `(C1)`–`(C3)` and three distinct real roots
`λ₁ < λ₂ < 0 < λ₃` of `charPoly c D β`, if `overline_ϕ ∈ Γ` is an upper solution and
`underline_ϕ` is a lower solution (not necessarily in `Γ`) satisfying
`0 ≤ underline_ϕ t ≤ overline_ϕ t` for all `t ∈ ℝ` and `lim_{t → +∞} underline_ϕ(t) = a` with
`0 < a ≤ K`, then there exists a monotone traveling-wave solution `ϕ ∈ Γ ∩ BC^3(ℝ, ℝ)` of
`profileODE` satisfying `underline_ϕ t ≤ ϕ t ≤ overline_ϕ t` for all `t ∈ ℝ`. -/
theorem exists_travelingWave_of_lowerSolution_limit_pos {c D β : ℝ} (hc : 0 < c) (hD : 0 < D)
    {τ : ℝ} (hτ : 0 ≤ τ) {K : ℝ} {f : HistorySpace τ → ℝ}
    (hC1 : CondC1 hτ K f) (hC2 : CondC2 c hc hτ K β f) (hC3 : CondC3 c hc hτ K β f)
    {lam₁ lam₂ lam₃ : ℝ} (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃)
    (hr₁ : charPoly c D β (lam₁ : ℂ) = 0)
    (hr₂ : charPoly c D β (lam₂ : ℂ) = 0)
    (hr₃ : charPoly c D β (lam₃ : ℂ) = 0)
    {overline_ϕ underline_ϕ : ℝ → ℝ}
    (hover : overline_ϕ ∈ Gamma K)
    (hup : IsUpperSolution c D hc hτ f overline_ϕ)
    (hlow : IsLowerSolution c D hc hτ f underline_ϕ)
    (hle : ∀ t : ℝ, 0 ≤ underline_ϕ t ∧ underline_ϕ t ≤ overline_ϕ t)
    {a : ℝ} (ha : 0 < a ∧ a ≤ K)
    (hunder_lim : Filter.Tendsto underline_ϕ Filter.atTop (nhds a)) :
    ∃ (ϕ : ℝ → ℝ) (hmem : MemBCk 3 ϕ), ϕ ∈ Gamma K ∧
      profileODE c D hc hτ f ϕ hmem.1.continuous ∧
      ∀ t : ℝ, underline_ϕ t ≤ ϕ t ∧ ϕ t ≤ overline_ϕ t := by
  have hβ : 0 < β := hC2.2.1
  let μ : ℝ := min (-lam₂) lam₃ / 2
  have hγ₀ : 0 < min (-lam₂) lam₃ := lt_min (neg_pos.mpr h₂₀) h₀₃
  have hμ₀ : 0 < μ := half_pos hγ₀
  have hμ : μ < min (-lam₂) lam₃ := half_lt_self hγ₀
  have hu_low_bd : ∀ t : ℝ, 0 ≤ underline_ϕ t ∧ underline_ϕ t ≤ K := fun t ↦
    ⟨(hle t).1, (hle t).2.trans (mem_gamma_bounds hover t).2⟩
  let u_low : B_mu μ := liftBmuOfBounded hμ₀.le underline_ϕ hlow.choose.1.continuous hu_low_bd
  let u_high : B_mu μ := liftBmuOfBounded hμ₀.le overline_ϕ hover.1 (mem_gamma_bounds hover)
  let F := F_weighted hc hD hβ hτ hC2 hμ₀.le
    (spectralGap_of_three_roots hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ)
  have hmaps := F_weighted_mapsTo_gammaWeighted hc hD hβ hτ hC1 hC2 hC3 h₁₂ h₂₀ h₀₃
    hr₁ hr₂ hr₃ hμ₀ hμ
  have hmono := F_weighted_monotoneOn hc hD hβ hτ hC2 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ₀.le hμ
  let ϕ_seq : ℕ → B_mu μ := Nat.rec u_high (fun _ prev ↦ F prev)
  have hseq_prop : ∀ n : ℕ, ϕ_seq n ∈ GammaWeighted μ K ∧
      (∀ t : ℝ, u_low t ≤ ϕ_seq n t) ∧ (∀ t : ℝ, ϕ_seq (n + 1) t ≤ ϕ_seq n t) := by
    intro n
    induction n with
    | zero =>
      exact ⟨hover, fun t ↦ (hle t).2, F_weighted_le_upperSolution hc hD hβ hτ hC2 hC3
        h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ₀.le hμ (mem_gamma_bounds (hover : u_high ∈ GammaWeighted μ K))
        hup⟩
    | succ n ih =>
      rcases ih with ⟨hn_gam, hn_low, hn_step⟩
      have hn_bd := mem_gamma_bounds hn_gam
      have hn1_gam : ϕ_seq (n + 1) ∈ GammaWeighted μ K := hmaps hn_gam
      refine ⟨hn1_gam, fun t ↦ ?_, fun t ↦ hmono (mem_gamma_bounds hn1_gam) hn_bd hn_step t⟩
      exact (lowerSolution_le_F_weighted hc hD hβ hτ hC2 hC3 h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃
        hμ₀.le hμ hu_low_bd hlow t).trans (hmono hu_low_bd hn_bd hn_low t)
  have hseq_antitone : ∀ t : ℝ, Antitone (fun n : ℕ ↦ ϕ_seq n t) := fun t ↦
    antitone_nat_of_succ_le fun n ↦ (hseq_prop n).2.2 t
  let ψ_seq : ℕ → B_mu μ := fun n ↦ ϕ_seq (n + 1)
  obtain ⟨ϕ_w, _, σ, hσ, hψ_lim⟩ := (F_weighted_isCompact_closure_image hc hD hβ hτ hC1 hC2 hC3
    h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ₀ hμ).tendsto_subseq (x := ψ_seq) fun n ↦
      subset_closure ⟨ϕ_seq n, (hseq_prop n).1, rfl⟩
  have hpt_lim : ∀ t : ℝ, Filter.Tendsto (fun n : ℕ ↦ ψ_seq (σ n) t) Filter.atTop (nhds (ϕ_w t)) :=
    fun t ↦ (continuous_eval_B_mu μ t).continuousAt.tendsto.comp hψ_lim
  have hϕ_le_seq : ∀ k : ℕ, ∀ t : ℝ, ϕ_w t ≤ ϕ_seq k t := fun k t ↦
    le_of_tendsto (hpt_lim t) (eventually_atTop.2 ⟨k, fun m hm ↦
      hseq_antitone t (hm.trans ((hσ.id_le m).trans (Nat.le_succ _)))⟩)
  have hsub_lim : Filter.Tendsto (fun n : ℕ ↦ ϕ_seq (σ (n + 1))) Filter.atTop (nhds ϕ_w) := by
    rw [Metric.tendsto_atTop]
    refine fun ε hε ↦ (Metric.tendsto_atTop.1 hψ_lim ε hε).imp fun N hN n hn ↦
      lt_of_le_of_lt (Dynamics.ExpWeightedMap.dist_le.2 fun t ↦ ?_) (hN n hn)
    have h1 : ϕ_w t ≤ ϕ_seq (σ (n + 1)) t := hϕ_le_seq (σ (n + 1)) t
    have h2 : ϕ_seq (σ (n + 1)) t ≤ ψ_seq (σ n) t :=
      hseq_antitone t (hσ.lt_iff_lt.2 (Nat.lt_succ_self n))
    have habs : |ϕ_seq (σ (n + 1)) t - ϕ_w t| ≤ |ψ_seq (σ n) t - ϕ_w t| := by
      rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]; linarith
    exact (mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le).trans (by
      simpa [Dynamics.ExpWeightedMap.sub_apply, Real.dist_eq, dist_eq_norm] using
        Dynamics.ExpWeightedMap.exp_neg_mul_norm_apply_le (ψ_seq (σ n) - ϕ_w) t)
  have hfix : F ϕ_w = ϕ_w := tendsto_nhds_unique
    (((F_weighted_continuous hc hD hβ hτ hC2 hμ₀.le _).continuousAt.tendsto.comp hsub_lim).congr
      fun _ ↦ rfl)
    (hψ_lim.comp (tendsto_add_atTop_nat 1))
  have hϕ_mono : Monotone (ϕ_w : ℝ → ℝ) := fun x y hxy ↦
    le_of_tendsto_of_tendsto (hpt_lim x) (hpt_lim y)
      (Filter.Eventually.of_forall fun n ↦ (hseq_prop (σ n + 1)).1.2.1 hxy)
  have hϕ_bounds : ∀ t : ℝ, underline_ϕ t ≤ ϕ_w t ∧ ϕ_w t ≤ overline_ϕ t := fun t ↦
    ⟨le_of_tendsto_of_tendsto tendsto_const_nhds (hpt_lim t)
      (Filter.Eventually.of_forall fun n ↦ (hseq_prop (σ n + 1)).2.1 t),
     le_of_tendsto_of_tendsto (hpt_lim t) tendsto_const_nhds
      (Filter.Eventually.of_forall fun n ↦ (hseq_antitone t (Nat.zero_le (σ n + 1))).trans_eq rfl)⟩
  have hϕ_bd : ∀ t : ℝ, 0 ≤ ϕ_w t ∧ ϕ_w t ≤ K := fun t ↦
    ⟨(hle t).1.trans (hϕ_bounds t).1, (hϕ_bounds t).2.trans (mem_gamma_bounds hover t).2⟩
  obtain ⟨hmem, hode⟩ := fixedPoint_memBCk_three_and_profileODE hc hD hβ hτ hC2 hC3 hμ₀.le
    (spectralGap_of_three_roots hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ) hfix hϕ_bd
  let k : ℝ := ⨆ t : ℝ, ϕ_w t
  have hk_lim : Filter.Tendsto (ϕ_w : ℝ → ℝ) Filter.atTop (nhds k) :=
    tendsto_atTop_ciSup hϕ_mono ⟨K, Set.forall_mem_range.2 fun t ↦ (hϕ_bd t).2⟩
  have hk_eq : k = K := eq_K_of_profileODE_tendsto hc hτ hC1 hC2 hmem hode ha.1
    (le_of_tendsto_of_tendsto hunder_lim hk_lim (.of_forall fun t ↦ (hϕ_bounds t).1))
    (le_of_tendsto_of_tendsto hk_lim hover.2.2.2 (.of_forall fun t ↦ (hϕ_bounds t).2))
    hk_lim
  exact ⟨ϕ_w, hmem, ⟨ϕ_w.continuous_toFun, hϕ_mono,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hover.2.2.1
      (fun t ↦ (hϕ_bd t).1) (fun t ↦ (hϕ_bounds t).2), hk_eq ▸ hk_lim⟩, hode, hϕ_bounds⟩

end TheoremMain2

end Papers.arxiv_2510_22349

end
