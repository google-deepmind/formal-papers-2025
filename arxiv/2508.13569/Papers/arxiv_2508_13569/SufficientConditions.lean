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

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Sufficient Conditions for Positive Condition Number

Sufficient conditions guaranteeing a strictly positive Clarke condition number $\bar{\mu} > 0$
and `HasPositiveConditionNumber` for `arXiv:2508.13569` (Section 2):

1. **Minimizer uniqueness under sharpness**: any locally Lipschitz function on
   `sublevelDistSet f x₀` with `x₀ ∉ minimizers f` that satisfies linear sharpness with modulus
   `m > 0` admits at most one global minimizer.
2. **Hilbert-space Clarke subdifferential equivalence**: identification of
   `VariationalAnalysis.clarkeGradSubdiff f x` and `NonsmoothOptimization.clarkeGradSet f x` on
   real Hilbert spaces.
3. **Weak convexity and sharpness**: lower bound $\bar{\mu} \ge \frac{m}{2M} > 0$ and
   `HasPositiveConditionNumber` under `ρ`-weak convexity, subgradient bound `M`, sharpness `m`,
   and initial distance condition $\rho\,\mathrm{dist}(x_0, \mathcal{X}^*) \le m$.
4. **Quasar convexity and sharpness**: lower bound $\bar{\mu} \ge \frac{\gamma m}{M} > 0$ and
   `HasPositiveConditionNumber` under `γ`-quasar convexity, subgradient bound `M`, and sharpness
   `m`.
5. **Non-vacuity witnesses**: explicit Hilbert-space norm, nonconvex weakly convex, and nonconvex
   quasar-convex benchmark instantiations.

## Main declarations

- `Papers.arxiv_2508_13569.unique_minimizer_of_sharpness`: uniqueness of global minimizers under
  local Lipschitz continuity and linear sharpness.
- `Papers.arxiv_2508_13569.mem_clarkeGradSubdiff_iff_mem_clarkeGradSet`: membership equivalence
  between `VariationalAnalysis.clarkeGradSubdiff` and `NonsmoothOptimization.clarkeGradSet`.
- `Papers.arxiv_2508_13569.clarkeConditionNumber_ge_of_weaklyConvex_sharp`,
  `Papers.arxiv_2508_13569.hasPositiveConditionNumber_of_weaklyConvex_sharp`,
  `Papers.arxiv_2508_13569.clarkeConditionNumber_ge_of_weaklyConvex_sharp_of_pos`,
  `Papers.arxiv_2508_13569.hasPositiveConditionNumber_of_weaklyConvex_sharp_of_pos`: condition
  number lower bound and `HasPositiveConditionNumber` from subgradient weak convexity and
  sharpness.
- `Papers.arxiv_2508_13569.clarkeConditionNumber_ge_of_isWeaklyConvex`,
  `Papers.arxiv_2508_13569.hasPositiveConditionNumber_of_isWeaklyConvex`: Hilbert-space bridge
  from `NonsmoothOptimization.IsWeaklyConvex` and continuity.
- `Papers.arxiv_2508_13569.clarkeConditionNumber_ge_of_quasarConvex_sharp`,
  `Papers.arxiv_2508_13569.hasPositiveConditionNumber_of_quasarConvex_sharp`: condition number
  lower bound and `HasPositiveConditionNumber` from `γ`-quasar convexity and sharpness.
- `Papers.arxiv_2508_13569.norm_hasPositiveConditionNumber`,
  `Papers.arxiv_2508_13569.weaklyConvex_nonconvex_hasPositiveConditionNumber`,
  `Papers.arxiv_2508_13569.quasarConvex_nonconvex_hasPositiveConditionNumber`: Hilbert-space norm,
  nonconvex weakly convex, and nonconvex quasar-convex benchmark witnesses.

## Source correspondence

- `revisit.tex` (`arXiv:2508.13569v3`), Section 2:
  - `\label{weakly}`: `unique_minimizer_of_sharpness`,
    `clarkeConditionNumber_ge_of_weaklyConvex_sharp`,
    `hasPositiveConditionNumber_of_weaklyConvex_sharp`,
    `clarkeConditionNumber_ge_of_weaklyConvex_sharp_of_pos`,
    `hasPositiveConditionNumber_of_weaklyConvex_sharp_of_pos`,
    `clarkeConditionNumber_ge_of_isWeaklyConvex`,
    `hasPositiveConditionNumber_of_isWeaklyConvex`.
  - `\label{quasar}`: `clarkeConditionNumber_ge_of_quasarConvex_sharp`,
    `hasPositiveConditionNumber_of_quasarConvex_sharp`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_13569

open Filter Set
open scoped Topology RealInnerProductSpace

section SharpnessMinimizerUniqueness

/-- **Uniqueness of global minimizers under linear sharpness**: if `f : E → ℝ` is locally
Lipschitz on `sublevelDistSet f x₀`, `x₀ ∉ minimizers f`, and `f` satisfies `m`-sharpness
(`0 < m`) on `sublevelDistSet f x₀ \ minimizers f`, then `minimizers f` has at most one element
(`Set.Subsingleton`). -/
theorem unique_minimizer_of_sharpness {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {x₀ : E} {m : ℝ} (hm : 0 < m)
    (hlip : ∀ x ∈ sublevelDistSet f x₀, VariationalAnalysis.IsLocallyLipschitzAt f x)
    (hx₀ : x₀ ∉ minimizers f)
    (hsharp : ∀ xStar ∈ minimizers f, ∀ x ∈ sublevelDistSet f x₀ \ minimizers f,
      m * ‖x - xStar‖ ≤ f x - f xStar) :
    (minimizers f).Subsingleton := by
  intro a ha b hb
  by_contra hab
  have hclosed : IsClosed (minimizers f) := isClosed_minimizers_of_locallyLipschitzOn hlip
  have hR₀_pos : 0 < Metric.infDist x₀ (minimizers f) :=
    (hclosed.notMem_iff_infDist_pos ⟨a, ha⟩).1 hx₀
  have hxa_pos : 0 < ‖x₀ - a‖ := norm_pos_iff.2 (sub_ne_zero.2 fun hEq ↦ hx₀ (hEq ▸ ha))
  let U : Set ℝ := {t ∈ Set.Ioc (0 : ℝ) 1 | (1 - t) • a + t • x₀ ∉ minimizers f}
  have h1_eq : (1 - (1 : ℝ)) • a + (1 : ℝ) • x₀ = x₀ := by
    rw [sub_self, zero_smul, zero_add, one_smul]
  have h1_mem : (1 : ℝ) ∈ U := ⟨⟨zero_lt_one, le_rfl⟩, by rw [h1_eq]; exact hx₀⟩
  have hU_ne : U.Nonempty := ⟨1, h1_mem⟩
  have hU_bdd : BddBelow U := ⟨0, fun _ ht ↦ ht.1.1.le⟩
  set t₀ : ℝ := sInf U
  have ht₀_nn : 0 ≤ t₀ := le_csInf hU_ne fun _ ht ↦ ht.1.1.le
  have ht₀_le : t₀ ≤ 1 := csInf_le hU_bdd h1_mem
  set w₀ : E := (1 - t₀) • a + t₀ • x₀
  have hw₀_mem : w₀ ∈ minimizers f := by
    rcases eq_or_lt_of_le ht₀_nn with ht₀_zero | ht₀_pos
    · have hw₀_eq : w₀ = a := by
        dsimp [w₀]
        rw [← ht₀_zero, sub_zero, one_smul, zero_smul, add_zero]
      exact hw₀_eq ▸ ha
    · obtain ⟨N, hN⟩ := exists_nat_one_div_lt ht₀_pos
      have hmem_seq : ∀ k ≥ N,
          (1 - (t₀ - 1 / ((k : ℝ) + 1))) • a + (t₀ - 1 / ((k : ℝ) + 1)) • x₀ ∈
            minimizers f := by
        intro k hk
        have hle_kn : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by
          exact_mod_cast Nat.add_le_add_right hk 1
        have hlt1 : (1 : ℝ) / ((k : ℝ) + 1) < t₀ :=
          lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hle_kn) hN
        have htk_pos : 0 < t₀ - 1 / ((k : ℝ) + 1) := sub_pos.2 hlt1
        have htk_le : t₀ - 1 / ((k : ℝ) + 1) ≤ 1 := by
          linarith [ht₀_le, show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
        by_contra hnot_mem
        have hle_t₀ : t₀ ≤ t₀ - 1 / ((k : ℝ) + 1) :=
          csInf_le hU_bdd ⟨⟨htk_pos, htk_le⟩, hnot_mem⟩
        linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
      have htend : Tendsto (fun k : ℕ ↦
          (1 - (t₀ - 1 / ((k : ℝ) + 1))) • a + (t₀ - 1 / ((k : ℝ) + 1)) • x₀)
          atTop (𝓝 w₀) := by
        have h1 : Tendsto (fun k : ℕ ↦ t₀ - 1 / ((k : ℝ) + 1)) atTop (𝓝 t₀) := by
          simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact ((tendsto_const_nhds.sub h1).smul_const a).add (h1.smul_const x₀)
      exact hclosed.mem_of_tendsto htend (eventually_atTop.2 ⟨N, hmem_seq⟩)
  have hyStar_ex : ∃ yStar ∈ minimizers f, yStar ≠ w₀ := by
    by_cases hwa : w₀ = a
    · exact ⟨b, hb, fun hba ↦ hab (hwa ▸ hba.symm)⟩
    · exact ⟨a, ha, Ne.symm hwa⟩
  obtain ⟨yStar, hyStar_mem, hyStar_ne⟩ := hyStar_ex
  have hyw_pos : 0 < ‖w₀ - yStar‖ := norm_pos_iff.2 (sub_ne_zero.2 hyStar_ne.symm)
  have hcont_w₀ : ContinuousAt f w₀ :=
    (hlip w₀ (minimizers_subset_sublevelDistSet f x₀ hw₀_mem)).continuousAt
  set ε : ℝ := m * (‖w₀ - yStar‖ / 2)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := Metric.continuousAt_iff.1 hcont_w₀ ε hε_pos
  set δ : ℝ := min (δ₁ / ‖x₀ - a‖)
    (min (‖w₀ - yStar‖ / (2 * ‖x₀ - a‖)) (Metric.infDist x₀ (minimizers f) / ‖x₀ - a‖))
  have hδ_pos : 0 < δ := lt_min (div_pos hδ₁_pos hxa_pos)
    (lt_min (div_pos hyw_pos (by positivity)) (div_pos hR₀_pos hxa_pos))
  obtain ⟨t₁, ht₁_mem, ht₁_lt⟩ := exists_lt_of_csInf_lt hU_ne (lt_add_of_pos_right t₀ hδ_pos)
  set z₁ : E := (1 - t₁) • a + t₁ • x₀
  have hz₁_not : z₁ ∉ minimizers f := ht₁_mem.2
  have ht₁_sub_nn : 0 ≤ t₁ - t₀ := sub_nonneg.2 (csInf_le hU_bdd ht₁_mem)
  have hdist_zw : dist z₁ w₀ = (t₁ - t₀) * ‖x₀ - a‖ := by
    have hdiff : z₁ - w₀ = (t₁ - t₀) • (x₀ - a) := by simp only [z₁, w₀]; module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht₁_sub_nn]
  have hz₁_sub : z₁ ∈ sublevelDistSet f x₀ := by
    rw [mem_sublevelDistSet_iff]
    have hle1 : Metric.infDist z₁ (minimizers f) ≤ dist z₁ w₀ :=
      Metric.infDist_le_dist_of_mem hw₀_mem
    have hle2 : (t₁ - t₀) * ‖x₀ - a‖ ≤ Metric.infDist x₀ (minimizers f) := by
      have h1 : t₁ - t₀ ≤ Metric.infDist x₀ (minimizers f) / ‖x₀ - a‖ :=
        (sub_lt_iff_lt_add'.2 ht₁_lt).le.trans ((min_le_right _ _).trans (min_le_right _ _))
      exact (le_div_iff₀ hxa_pos).1 h1
    exact hle1.trans (hdist_zw.le.trans hle2)
  have hsharp_z₁ : m * ‖z₁ - yStar‖ ≤ f z₁ - f yStar :=
    hsharp yStar hyStar_mem z₁ ⟨hz₁_sub, hz₁_not⟩
  have hfy_eq : f yStar = f w₀ :=
    le_antisymm ((mem_minimizers_iff.1 hyStar_mem) w₀) ((mem_minimizers_iff.1 hw₀_mem) yStar)
  have hzw_half : dist z₁ w₀ ≤ ‖w₀ - yStar‖ / 2 := by
    have h1 : t₁ - t₀ ≤ ‖w₀ - yStar‖ / (2 * ‖x₀ - a‖) :=
      (sub_lt_iff_lt_add'.2 ht₁_lt).le.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [hdist_zw]
    calc (t₁ - t₀) * ‖x₀ - a‖
        ≤ (‖w₀ - yStar‖ / (2 * ‖x₀ - a‖)) * ‖x₀ - a‖ :=
          mul_le_mul_of_nonneg_right h1 hxa_pos.le
      _ = ‖w₀ - yStar‖ / 2 := by field_simp [hxa_pos.ne']
  have hzy_ge : ‖w₀ - yStar‖ / 2 ≤ ‖z₁ - yStar‖ := by
    have htri : dist w₀ yStar ≤ dist w₀ z₁ + dist z₁ yStar := dist_triangle w₀ z₁ yStar
    rw [dist_comm w₀ z₁, dist_eq_norm w₀ yStar, dist_eq_norm z₁ yStar] at htri
    linarith
  have hlow : ε ≤ f z₁ - f w₀ := by
    rw [hfy_eq] at hsharp_z₁
    exact (mul_le_mul_of_nonneg_left hzy_ge hm.le).trans hsharp_z₁
  have hzw_lt : dist z₁ w₀ < δ₁ := by
    have h1 : t₁ - t₀ < δ₁ / ‖x₀ - a‖ :=
      (sub_lt_iff_lt_add'.2 ht₁_lt).trans_le (min_le_left _ _)
    rw [hdist_zw, ← lt_div_iff₀ hxa_pos]
    exact h1
  have hhigh : f z₁ - f w₀ < ε := by
    have hdist_f : dist (f z₁) (f w₀) < ε := hball₁ hzw_lt
    rw [Real.dist_eq] at hdist_f
    exact (le_abs_self _).trans_lt hdist_f
  linarith

private lemma norm_sub_le_infDist_of_sharpness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {x₀ xStar x : E} {m : ℝ} (hm : 0 < m)
    (hlip : ∀ y ∈ sublevelDistSet f x₀, VariationalAnalysis.IsLocallyLipschitzAt f y)
    (hsharp : ∀ yStar ∈ minimizers f, ∀ y ∈ sublevelDistSet f x₀ \ minimizers f,
      m * ‖y - yStar‖ ≤ f y - f yStar)
    (hxStar : xStar ∈ minimizers f) (hx : x ∈ sublevelDistSet f x₀ \ minimizers f) :
    ‖x - xStar‖ ≤ Metric.infDist x₀ (minimizers f) := by
  by_cases hx₀ : x₀ ∈ minimizers f
  · have hclosed : IsClosed (minimizers f) := isClosed_minimizers_of_locallyLipschitzOn hlip
    have hinf₀ : Metric.infDist x₀ (minimizers f) = 0 := Metric.infDist_zero_of_mem hx₀
    have hinfx : Metric.infDist x (minimizers f) = 0 :=
      le_antisymm ((mem_sublevelDistSet_iff.1 hx.1).trans_eq hinf₀) Metric.infDist_nonneg
    exact False.elim (hx.2 ((hclosed.mem_iff_infDist_zero ⟨x₀, hx₀⟩).2 hinfx))
  · have hsub : (minimizers f).Subsingleton :=
      unique_minimizer_of_sharpness hm hlip hx₀ hsharp
    have hmin_eq : minimizers f = {xStar} :=
      Set.Subset.antisymm (fun y hy ↦ Set.mem_singleton_iff.2 (hsub hy hxStar))
        (Set.singleton_subset_iff.2 hxStar)
    have hdist_eq : Metric.infDist x (minimizers f) = ‖x - xStar‖ := by
      rw [hmin_eq, Metric.infDist_singleton, dist_eq_norm]
    exact hdist_eq ▸ (mem_sublevelDistSet_iff.1 hx.1)

end SharpnessMinimizerUniqueness

section HilbertSubdifferentialBridge

/-- In a real Hilbert space, membership in `VariationalAnalysis.clarkeGradSubdiff f x` coincides
with membership in `NonsmoothOptimization.clarkeGradSet f x`. -/
theorem mem_clarkeGradSubdiff_iff_mem_clarkeGradSet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x u : E} :
    u ∈ VariationalAnalysis.clarkeGradSubdiff f x ↔
      u ∈ NonsmoothOptimization.clarkeGradSet f x := by
  rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff,
    NonsmoothOptimization.mem_clarkeGradSet_iff]
  have hdual : InnerProductSpace.toDual ℝ E u = innerSL ℝ u := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  rw [hdual]

end HilbertSubdifferentialBridge

section WeakConvexitySufficientCondition

private lemma weaklyConvex_sharp_inner_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {x₀ xStar x u : E} {ρ m : ℝ}
    (hρ : 0 ≤ ρ) (hm : 0 < m)
    (hdist : ρ * Metric.infDist x₀ (minimizers f) ≤ m)
    (hlip : ∀ y ∈ sublevelDistSet f x₀, VariationalAnalysis.IsLocallyLipschitzAt f y)
    (hweak : ∀ yStar ∈ minimizers f, ∀ y ∈ sublevelDistSet f x₀ \ minimizers f,
      ∀ v ∈ VariationalAnalysis.clarkeGradSubdiff f y,
        f y + ⟪v, yStar - y⟫ - (ρ / 2) * ‖yStar - y‖ ^ 2 ≤ f yStar)
    (hsharp : ∀ yStar ∈ minimizers f, ∀ y ∈ sublevelDistSet f x₀ \ minimizers f,
      m * ‖y - yStar‖ ≤ f y - f yStar)
    (hxStar : xStar ∈ minimizers f) (hx : x ∈ sublevelDistSet f x₀ \ minimizers f)
    (hu : u ∈ VariationalAnalysis.clarkeGradSubdiff f x) :
    (m / 2) * ‖x - xStar‖ ≤ ⟪u, x - xStar⟫ := by
  have hnorm_le : ‖x - xStar‖ ≤ Metric.infDist x₀ (minimizers f) :=
    norm_sub_le_infDist_of_sharpness hm hlip hsharp hxStar hx
  have hw := hweak xStar hxStar x hx u hu
  have hs := hsharp xStar hxStar x hx
  have hinner_neg : ⟪u, xStar - x⟫ = -⟪u, x - xStar⟫ := by
    rw [show xStar - x = -(x - xStar) by abel, inner_neg_right]
  rw [hinner_neg, norm_sub_rev xStar x] at hw
  have hrho_le : (ρ / 2) * ‖x - xStar‖ ≤ m / 2 := by
    calc (ρ / 2) * ‖x - xStar‖
        ≤ (ρ / 2) * Metric.infDist x₀ (minimizers f) :=
          mul_le_mul_of_nonneg_left hnorm_le (by positivity)
      _ = (ρ * Metric.infDist x₀ (minimizers f)) / 2 := by ring
      _ ≤ m / 2 := div_le_div_of_nonneg_right hdist (by norm_num)
  have hquad_le : (ρ / 2) * ‖x - xStar‖ ^ 2 ≤ (m / 2) * ‖x - xStar‖ := by
    calc (ρ / 2) * ‖x - xStar‖ ^ 2
        = ((ρ / 2) * ‖x - xStar‖) * ‖x - xStar‖ := by ring
      _ ≤ (m / 2) * ‖x - xStar‖ := mul_le_mul_of_nonneg_right hrho_le (norm_nonneg _)
  linarith

/-- **Condition number lower bound under weak convexity and sharpness**: if `f : E → ℝ` is locally
Lipschitz on `sublevelDistSet f x₀`, satisfies the `ρ`-weak convexity subgradient bound and
`M`-gradient norm bound on `sublevelDistSet f x₀ \ minimizers f` (`0 ≤ ρ`, `0 < M`), has sharpness
`m > 0`, and satisfies `ρ * Metric.infDist x₀ (minimizers f) ≤ m`, then
`((m / (2 * M) : ℝ) : EReal) ≤ clarkeConditionNumber f x₀`. -/
theorem clarkeConditionNumber_ge_of_weaklyConvex_sharp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {x₀ : E} {ρ M m : ℝ}
    (hρ : 0 ≤ ρ) (hM : 0 < M) (hm : 0 < m)
    (hdist : ρ * Metric.infDist x₀ (minimizers f) ≤ m)
    (hlip : ∀ x ∈ sublevelDistSet f x₀, VariationalAnalysis.IsLocallyLipschitzAt f x)
    (hbound : ∀ x ∈ sublevelDistSet f x₀ \ minimizers f,
      ∀ u ∈ VariationalAnalysis.clarkeGradSubdiff f x, ‖u‖ ≤ M)
    (hweak : ∀ xStar ∈ minimizers f, ∀ x ∈ sublevelDistSet f x₀ \ minimizers f,
      ∀ u ∈ VariationalAnalysis.clarkeGradSubdiff f x,
        f x + ⟪u, xStar - x⟫ - (ρ / 2) * ‖xStar - x‖ ^ 2 ≤ f xStar)
    (hsharp : ∀ xStar ∈ minimizers f, ∀ x ∈ sublevelDistSet f x₀ \ minimizers f,
      m * ‖x - xStar‖ ≤ f x - f xStar) :
    ((m / (2 * M) : ℝ) : EReal) ≤ clarkeConditionNumber f x₀ := by
  rw [coe_le_clarkeConditionNumber_iff]
  intro xStar hxStar x hx u hu hu0
  have hinner := weaklyConvex_sharp_inner_ge hρ hm hdist hlip hweak hsharp hxStar hx hu
  have hu_bound : ‖u‖ ≤ M := hbound x hx u hu
  have hxx_pos : 0 < ‖x - xStar‖ := norm_pos_iff.2 (sub_ne_zero.2 fun hEq ↦ hx.2 (hEq ▸ hxStar))
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have hden_pos : 0 < ‖u‖ * ‖x - xStar‖ := mul_pos hu_pos hxx_pos
  rw [le_div_iff₀ hden_pos]
  calc (m / (2 * M)) * (‖u‖ * ‖x - xStar‖)
      ≤ (m / (2 * M)) * (M * ‖x - xStar‖) := by gcongr
    _ = (m / 2) * ‖x - xStar‖ := by field_simp [hM.ne']
    _ ≤ ⟪u, x - xStar⟫ := hinner

/-- **Positive condition number under weak convexity and sharpness**: when `(minimizers f).Nonempty`
and `f` satisfies the weak convexity, subgradient bound, sharpness, and initial distance
hypotheses, `HasPositiveConditionNumber f x₀` holds. -/
theorem hasPositiveConditionNumber_of_weaklyConvex_sharp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {x₀ : E} {ρ M m : ℝ}
    (hne : (minimizers f).Nonempty) (hρ : 0 ≤ ρ) (hM : 0 < M) (hm : 0 < m)
    (hdist : ρ * Metric.infDist x₀ (minimizers f) ≤ m)
    (hlip : ∀ x ∈ sublevelDistSet f x₀, VariationalAnalysis.IsLocallyLipschitzAt f x)
    (hbound : ∀ x ∈ sublevelDistSet f x₀ \ minimizers f,
      ∀ u ∈ VariationalAnalysis.clarkeGradSubdiff f x, ‖u‖ ≤ M)
    (hweak : ∀ xStar ∈ minimizers f, ∀ x ∈ sublevelDistSet f x₀ \ minimizers f,
      ∀ u ∈ VariationalAnalysis.clarkeGradSubdiff f x,
        f x + ⟪u, xStar - x⟫ - (ρ / 2) * ‖xStar - x‖ ^ 2 ≤ f xStar)
    (hsharp : ∀ xStar ∈ minimizers f, ∀ x ∈ sublevelDistSet f x₀ \ minimizers f,
      m * ‖x - xStar‖ ≤ f x - f xStar) :
    HasPositiveConditionNumber f x₀ := by
  rw [hasPositiveConditionNumber_def]
  refine ⟨hne, hlip, ?_, ?_⟩
  · intro x hx h0
    obtain ⟨xStar, hxStar⟩ := hne
    have hinner := weaklyConvex_sharp_inner_ge hρ hm hdist hlip hweak hsharp hxStar hx h0
    rw [inner_zero_left] at hinner
    have hxx_pos : 0 < ‖x - xStar‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 fun hEq ↦ hx.2 (hEq ▸ hxStar))
    have hmul_pos : 0 < (m / 2) * ‖x - xStar‖ := by positivity
    linarith
  · exact lt_clarkeConditionNumber_iff_exists.2
      ⟨m / (2 * M), by positivity,
        clarkeConditionNumber_ge_of_weaklyConvex_sharp hρ hM hm hdist hlip hbound hweak hsharp⟩

/-- **Condition number lower bound under strict weak convexity (`0 < ρ`) and sharpness**:
corollary of `clarkeConditionNumber_ge_of_weaklyConvex_sharp` written with
`Metric.infDist x₀ (minimizers f) ≤ m / ρ`. -/
theorem clarkeConditionNumber_ge_of_weaklyConvex_sharp_of_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {x₀ : E} {ρ M m : ℝ}
    (hρ : 0 < ρ) (hM : 0 < M) (hm : 0 < m)
    (hdist : Metric.infDist x₀ (minimizers f) ≤ m / ρ)
    (hlip : ∀ x ∈ sublevelDistSet f x₀, VariationalAnalysis.IsLocallyLipschitzAt f x)
    (hbound : ∀ x ∈ sublevelDistSet f x₀ \ minimizers f,
      ∀ u ∈ VariationalAnalysis.clarkeGradSubdiff f x, ‖u‖ ≤ M)
    (hweak : ∀ xStar ∈ minimizers f, ∀ x ∈ sublevelDistSet f x₀ \ minimizers f,
      ∀ u ∈ VariationalAnalysis.clarkeGradSubdiff f x,
        f x + ⟪u, xStar - x⟫ - (ρ / 2) * ‖xStar - x‖ ^ 2 ≤ f xStar)
    (hsharp : ∀ xStar ∈ minimizers f, ∀ x ∈ sublevelDistSet f x₀ \ minimizers f,
      m * ‖x - xStar‖ ≤ f x - f xStar) :
    ((m / (2 * M) : ℝ) : EReal) ≤ clarkeConditionNumber f x₀ :=
  clarkeConditionNumber_ge_of_weaklyConvex_sharp hρ.le hM hm
    ((le_div_iff₀' hρ).1 hdist) hlip hbound hweak hsharp

/-- **Positive condition number under strict weak convexity (`0 < ρ`) and sharpness**:
corollary of `hasPositiveConditionNumber_of_weaklyConvex_sharp` written with
`Metric.infDist x₀ (minimizers f) ≤ m / ρ`. -/
theorem hasPositiveConditionNumber_of_weaklyConvex_sharp_of_pos {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {x₀ : E} {ρ M m : ℝ}
    (hne : (minimizers f).Nonempty) (hρ : 0 < ρ) (hM : 0 < M) (hm : 0 < m)
    (hdist : Metric.infDist x₀ (minimizers f) ≤ m / ρ)
    (hlip : ∀ x ∈ sublevelDistSet f x₀, VariationalAnalysis.IsLocallyLipschitzAt f x)
    (hbound : ∀ x ∈ sublevelDistSet f x₀ \ minimizers f,
      ∀ u ∈ VariationalAnalysis.clarkeGradSubdiff f x, ‖u‖ ≤ M)
    (hweak : ∀ xStar ∈ minimizers f, ∀ x ∈ sublevelDistSet f x₀ \ minimizers f,
      ∀ u ∈ VariationalAnalysis.clarkeGradSubdiff f x,
        f x + ⟪u, xStar - x⟫ - (ρ / 2) * ‖xStar - x‖ ^ 2 ≤ f xStar)
    (hsharp : ∀ xStar ∈ minimizers f, ∀ x ∈ sublevelDistSet f x₀ \ minimizers f,
      m * ‖x - xStar‖ ≤ f x - f xStar) :
    HasPositiveConditionNumber f x₀ :=
  hasPositiveConditionNumber_of_weaklyConvex_sharp hne hρ.le hM hm
    ((le_div_iff₀' hρ).1 hdist) hlip hbound hweak hsharp

/-- **Hilbert-space condition number lower bound from `NonsmoothOptimization.IsWeaklyConvex`**:
a continuous `ρ`-weakly convex function (`0 ≤ ρ`) on a real Hilbert space with bounded Clarke
subgradients (`≤ M`), `m`-sharpness, and `ρ * Metric.infDist x₀ (minimizers f) ≤ m` satisfies
`((m / (2 * M) : ℝ) : EReal) ≤ clarkeConditionNumber f x₀`. -/
theorem clarkeConditionNumber_ge_of_isWeaklyConvex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x₀ : E} {ρ M m : ℝ}
    (hρ : 0 ≤ ρ) (hM : 0 < M) (hm : 0 < m)
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hcont : Continuous f)
    (hdist : ρ * Metric.infDist x₀ (minimizers f) ≤ m)
    (hbound : ∀ x ∈ sublevelDistSet f x₀ \ minimizers f,
      ∀ u ∈ VariationalAnalysis.clarkeGradSubdiff f x, ‖u‖ ≤ M)
    (hsharp : ∀ xStar ∈ minimizers f, ∀ x ∈ sublevelDistSet f x₀ \ minimizers f,
      m * ‖x - xStar‖ ≤ f x - f xStar) :
    ((m / (2 * M) : ℝ) : EReal) ≤ clarkeConditionNumber f x₀ :=
  clarkeConditionNumber_ge_of_weaklyConvex_sharp hρ hM hm hdist
    (fun x _ ↦ hf.isLocallyLipschitzAt hcont x) hbound
    (fun xStar _ _ _ _ hu ↦
      hf.subgradient_le hcont (mem_clarkeGradSubdiff_iff_mem_clarkeGradSet.1 hu) xStar)
    hsharp

/-- **Hilbert-space positive condition number from `NonsmoothOptimization.IsWeaklyConvex`**:
a continuous `ρ`-weakly convex function (`0 ≤ ρ`) on a real Hilbert space with nonempty minimizer
set, bounded Clarke subgradients (`≤ M`), `m`-sharpness, and
`ρ * Metric.infDist x₀ (minimizers f) ≤ m` satisfies `HasPositiveConditionNumber f x₀`. -/
theorem hasPositiveConditionNumber_of_isWeaklyConvex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x₀ : E} {ρ M m : ℝ}
    (hne : (minimizers f).Nonempty) (hρ : 0 ≤ ρ) (hM : 0 < M) (hm : 0 < m)
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hcont : Continuous f)
    (hdist : ρ * Metric.infDist x₀ (minimizers f) ≤ m)
    (hbound : ∀ x ∈ sublevelDistSet f x₀ \ minimizers f,
      ∀ u ∈ VariationalAnalysis.clarkeGradSubdiff f x, ‖u‖ ≤ M)
    (hsharp : ∀ xStar ∈ minimizers f, ∀ x ∈ sublevelDistSet f x₀ \ minimizers f,
      m * ‖x - xStar‖ ≤ f x - f xStar) :
    HasPositiveConditionNumber f x₀ :=
  hasPositiveConditionNumber_of_weaklyConvex_sharp hne hρ hM hm hdist
    (fun x _ ↦ hf.isLocallyLipschitzAt hcont x) hbound
    (fun xStar _ _ _ _ hu ↦
      hf.subgradient_le hcont (mem_clarkeGradSubdiff_iff_mem_clarkeGradSet.1 hu) xStar)
    hsharp

end WeakConvexitySufficientCondition

section QuasarConvexitySufficientCondition

/-- **Condition number lower bound under quasar convexity and sharpness**: if
`(minimizers f).Nonempty`, `f : E → ℝ` is `γ`-quasar convex (`0 < γ ≤ 1`) with respect to every
minimizer on `sublevelDistSet f x₀ \ minimizers f`, has Clarke subgradients bounded by `M > 0`,
and satisfies `m`-sharpness (`0 < m`), then
`((γ * m / M : ℝ) : EReal) ≤ clarkeConditionNumber f x₀`. -/
theorem clarkeConditionNumber_ge_of_quasarConvex_sharp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {x₀ : E} {M m γ : ℝ}
    (hne : (minimizers f).Nonempty) (hM : 0 < M) (hm : 0 < m)
    (hbound : ∀ x ∈ sublevelDistSet f x₀ \ minimizers f,
      ∀ u ∈ VariationalAnalysis.clarkeGradSubdiff f x, ‖u‖ ≤ M)
    (hquasar : ∀ xStar ∈ minimizers f,
      IsQuasarConvexWith γ f xStar (sublevelDistSet f x₀ \ minimizers f))
    (hsharp : ∀ xStar ∈ minimizers f, ∀ x ∈ sublevelDistSet f x₀ \ minimizers f,
      m * ‖x - xStar‖ ≤ f x - f xStar) :
    ((γ * m / M : ℝ) : EReal) ≤ clarkeConditionNumber f x₀ := by
  obtain ⟨xStar₀, hxStar₀⟩ := hne
  have hγ_pos : 0 < γ := (hquasar xStar₀ hxStar₀).1
  rw [coe_le_clarkeConditionNumber_iff]
  intro xStar hxStar x hx u hu hu0
  have hq := (isQuasarConvexWith_iff.1 (hquasar xStar hxStar)).2.2 x hx u hu
  have hinner_neg : ⟪u, xStar - x⟫ = -⟪u, x - xStar⟫ := by
    rw [show xStar - x = -(x - xStar) by abel, inner_neg_right]
  rw [hinner_neg] at hq
  have hdiff_le : f x - f xStar ≤ (1 / γ) * ⟪u, x - xStar⟫ := by linarith
  have hmul_inner : γ * (f x - f xStar) ≤ ⟪u, x - xStar⟫ := by
    calc γ * (f x - f xStar)
        ≤ γ * ((1 / γ) * ⟪u, x - xStar⟫) :=
          mul_le_mul_of_nonneg_left hdiff_le hγ_pos.le
      _ = ⟪u, x - xStar⟫ := by field_simp [hγ_pos.ne']
  have hsharp_le : γ * m * ‖x - xStar‖ ≤ γ * (f x - f xStar) := by
    calc γ * m * ‖x - xStar‖
        = γ * (m * ‖x - xStar‖) := by ring
      _ ≤ γ * (f x - f xStar) :=
          mul_le_mul_of_nonneg_left (hsharp xStar hxStar x hx) hγ_pos.le
  have hu_bound : ‖u‖ ≤ M := hbound x hx u hu
  have hxx_pos : 0 < ‖x - xStar‖ := norm_pos_iff.2 (sub_ne_zero.2 fun hEq ↦ hx.2 (hEq ▸ hxStar))
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have hden_pos : 0 < ‖u‖ * ‖x - xStar‖ := mul_pos hu_pos hxx_pos
  rw [le_div_iff₀ hden_pos]
  calc (γ * m / M) * (‖u‖ * ‖x - xStar‖)
      ≤ (γ * m / M) * (M * ‖x - xStar‖) := by gcongr
    _ = γ * m * ‖x - xStar‖ := by field_simp [hM.ne']
    _ ≤ ⟪u, x - xStar⟫ := hsharp_le.trans hmul_inner

/-- **Positive condition number under quasar convexity and sharpness**: when
`(minimizers f).Nonempty`, `f` is locally Lipschitz on `sublevelDistSet f x₀`, `γ`-quasar convex
(`0 < γ ≤ 1`), subgradient-bounded by `M > 0`, and `m`-sharp (`0 < m`),
`HasPositiveConditionNumber f x₀` holds. -/
theorem hasPositiveConditionNumber_of_quasarConvex_sharp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {x₀ : E} {M m γ : ℝ}
    (hne : (minimizers f).Nonempty) (hM : 0 < M) (hm : 0 < m)
    (hlip : ∀ x ∈ sublevelDistSet f x₀, VariationalAnalysis.IsLocallyLipschitzAt f x)
    (hbound : ∀ x ∈ sublevelDistSet f x₀ \ minimizers f,
      ∀ u ∈ VariationalAnalysis.clarkeGradSubdiff f x, ‖u‖ ≤ M)
    (hquasar : ∀ xStar ∈ minimizers f,
      IsQuasarConvexWith γ f xStar (sublevelDistSet f x₀ \ minimizers f))
    (hsharp : ∀ xStar ∈ minimizers f, ∀ x ∈ sublevelDistSet f x₀ \ minimizers f,
      m * ‖x - xStar‖ ≤ f x - f xStar) :
    HasPositiveConditionNumber f x₀ := by
  have hne' : (minimizers f).Nonempty := hne
  obtain ⟨xStar₀, hxStar₀⟩ := hne'
  have hγ_pos : 0 < γ := (hquasar xStar₀ hxStar₀).1
  rw [hasPositiveConditionNumber_def]
  refine ⟨hne, hlip, ?_, ?_⟩
  · intro x hx h0
    have hq := (isQuasarConvexWith_iff.1 (hquasar xStar₀ hxStar₀)).2.2 x hx 0 h0
    rw [inner_zero_left, mul_zero, add_zero] at hq
    have hs := hsharp xStar₀ hxStar₀ x hx
    have hxx_pos : 0 < ‖x - xStar₀‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 fun hEq ↦ hx.2 (hEq ▸ hxStar₀))
    have hmul_pos : 0 < m * ‖x - xStar₀‖ := mul_pos hm hxx_pos
    linarith
  · exact lt_clarkeConditionNumber_iff_exists.2
      ⟨γ * m / M, by positivity,
        clarkeConditionNumber_ge_of_quasarConvex_sharp hne hM hm hbound hquasar hsharp⟩

end QuasarConvexitySufficientCondition

section BenchmarkWitnesses

/-- **Hilbert-space norm benchmark**: in any real Hilbert space `E`, the norm function
`x ↦ ‖x‖` at any `x₀ : E` has unique minimizer `0`, satisfies both `0`-weak convexity with
`1`-sharpness and `1`-quasar convexity with `1`-sharpness, and achieves
`HasPositiveConditionNumber norm x₀` with `((1 / 2 : ℝ) : EReal) ≤ clarkeConditionNumber norm x₀`
and `((1 : ℝ) : EReal) ≤ clarkeConditionNumber norm x₀`. -/
theorem norm_hasPositiveConditionNumber {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x₀ : E) :
    minimizers (norm : E → ℝ) = {0} ∧
      ((1 / 2 : ℝ) : EReal) ≤ clarkeConditionNumber (norm : E → ℝ) x₀ ∧
      ((1 : ℝ) : EReal) ≤ clarkeConditionNumber (norm : E → ℝ) x₀ ∧
      HasPositiveConditionNumber (norm : E → ℝ) x₀ := by
  have hmin : minimizers (norm : E → ℝ) = {0} := by
    ext x
    rw [mem_minimizers_iff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ norm_eq_zero.1 (le_antisymm (by simpa using hx 0) (norm_nonneg x)),
      fun hx y ↦ ?_⟩
    subst hx
    simp
  have hne : (minimizers (norm : E → ℝ)).Nonempty :=
    ⟨0, by rw [hmin, Set.mem_singleton_iff]⟩
  have hwc : NonsmoothOptimization.IsWeaklyConvex 0 (norm : E → ℝ) :=
    (convexOn_norm convex_univ).isWeaklyConvexOn le_rfl
  have hbound : ∀ x ∈ sublevelDistSet (norm : E → ℝ) x₀ \ minimizers (norm : E → ℝ),
      ∀ u ∈ VariationalAnalysis.clarkeGradSubdiff (norm : E → ℝ) x, ‖u‖ ≤ 1 :=
    fun x _ u hu ↦
      (VariationalAnalysis.isLocallyLipschitzWithAt_norm x).norm_le_of_mem_clarkeGradSubdiff hu
  have hsharp : ∀ xStar ∈ minimizers (norm : E → ℝ),
      ∀ x ∈ sublevelDistSet (norm : E → ℝ) x₀ \ minimizers (norm : E → ℝ),
        1 * ‖x - xStar‖ ≤ ‖x‖ - ‖xStar‖ := by
    intro xStar hxStar x _
    rw [hmin, Set.mem_singleton_iff] at hxStar
    subst hxStar
    simp
  have hquasar : ∀ xStar ∈ minimizers (norm : E → ℝ),
      IsQuasarConvexWith 1 (norm : E → ℝ) xStar
        (sublevelDistSet (norm : E → ℝ) x₀ \ minimizers (norm : E → ℝ)) := by
    intro xStar _
    rw [isQuasarConvexWith_iff]
    refine ⟨zero_lt_one, le_rfl, fun x _ u hu ↦ ?_⟩
    rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn
      (convexOn_norm convex_univ) continuous_norm.continuousAt] at hu
    simpa using hu xStar
  have hwc_ge := clarkeConditionNumber_ge_of_isWeaklyConvex (E := E) (f := norm) (x₀ := x₀)
    le_rfl zero_lt_one zero_lt_one hwc continuous_norm (by simp) hbound hsharp
  have hq_ge := clarkeConditionNumber_ge_of_quasarConvex_sharp (E := E) (f := norm) (x₀ := x₀)
    hne zero_lt_one zero_lt_one hbound hquasar hsharp
  have hpos := hasPositiveConditionNumber_of_quasarConvex_sharp (E := E) (f := norm) (x₀ := x₀)
    hne zero_lt_one zero_lt_one
    (fun x _ ↦ (VariationalAnalysis.isLocallyLipschitzWithAt_norm x).isLocallyLipschitzAt)
    hbound hquasar hsharp
  refine ⟨hmin, ?_, ?_, hpos⟩
  · convert hwc_ge using 2
    norm_num
  · convert hq_ge using 2
    norm_num

/-- **Nonconvex weakly convex witness with strict `ρ > 0`**: on `ℝ`, the nonsmooth nonconvex
function $f(x) = |x| - \frac{1}{4} \min(x^2, 4)$ at $x_0 = 1$ has unique minimizer $0$, is
$(1/2)$-weakly convex without being convex, and satisfies
`((1 / 4 : ℝ) : EReal) ≤ clarkeConditionNumber f 1` and `HasPositiveConditionNumber f 1`. -/
theorem weaklyConvex_nonconvex_hasPositiveConditionNumber :
    let f : ℝ → ℝ := fun x ↦ |x| - (1 / 4 : ℝ) * min (x ^ 2) 4
    minimizers f = {0} ∧
      ¬ ConvexOn ℝ Set.univ f ∧
      NonsmoothOptimization.IsWeaklyConvex (1 / 2) f ∧
      ((1 / 4 : ℝ) : EReal) ≤ clarkeConditionNumber f 1 ∧
      HasPositiveConditionNumber f 1 := by
  intro f
  have hlow_all : ∀ y : ℝ, (1 / 2 : ℝ) * |y| ≤ f y := by
    intro y
    have hmin_le : min (y ^ 2) 4 ≤ 2 * |y| := by
      rcases le_total |y| 2 with hy | hy
      · calc min (y ^ 2) 4 ≤ y ^ 2 := min_le_left _ _
          _ = |y| * |y| := by rw [← sq, sq_abs]
          _ ≤ 2 * |y| := mul_le_mul_of_nonneg_right hy (abs_nonneg y)
      · exact (min_le_right _ _).trans (by linarith)
    dsimp [f]
    linarith
  have hmin : minimizers f = {0} := by
    ext x
    rw [mem_minimizers_iff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx y ↦ ?_⟩
    · have h0 : f x ≤ f 0 := hx 0
      have hf0 : f 0 = 0 := by simp [f]
      have hlow := hlow_all x
      have habs : |x| ≤ 0 := by linarith
      exact abs_nonpos_iff.1 habs
    · subst hx
      have hf0 : f 0 = 0 := by simp [f]
      rw [hf0]
      linarith [hlow_all y, abs_nonneg y]
  have hnot_conv : ¬ ConvexOn ℝ Set.univ f := by
    intro hconv
    have hsec := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hf0 : f 0 = 0 := by simp [f]
    have hf2 : f 2 = 1 := by norm_num [f]
    have hf1 : f ((1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (2 : ℝ)) = 3 / 4 := by
      norm_num [f]
    rw [hf0, hf2, hf1] at hsec
    norm_num at hsec
  have hwc : NonsmoothOptimization.IsWeaklyConvex (1 / 2) f := by
    rw [NonsmoothOptimization.isWeaklyConvex_iff]
    have heq : (fun x : ℝ ↦ f x + ((1 / 2 : ℝ) / 2) * ‖x‖ ^ 2) =
        (fun x : ℝ ↦ |x|) + (1 / 4 : ℝ) • ((0 : ℝ → ℝ) ⊔ (fun x : ℝ ↦ x ^ 2 - 4)) := by
      ext x
      simp only [f, Pi.add_apply, Pi.smul_apply, Pi.sup_apply, Pi.zero_apply, smul_eq_mul,
        Real.norm_eq_abs, sq_abs]
      rcases le_total (x ^ 2) 4 with hx2 | hx2
      · rw [min_eq_left hx2, max_eq_left (by linarith)]
        ring
      · rw [min_eq_right hx2, max_eq_right (by linarith)]
        ring
    rw [heq]
    have hquad : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2 - (4 : ℝ)) :=
      (Even.convexOn_pow (by decide : Even 2)).sub (concaveOn_const 4 convex_univ)
    have hsup : ConvexOn ℝ Set.univ ((0 : ℝ → ℝ) ⊔ (fun x : ℝ ↦ x ^ 2 - 4)) :=
      (convexOn_const (0 : ℝ) convex_univ).sup hquad
    exact (convexOn_norm convex_univ).add (hsup.smul (by norm_num))
  have hcont : Continuous f := by
    dsimp [f]
    exact continuous_abs.sub (continuous_const.mul ((continuous_pow 2).min continuous_const))
  have hdist1 : Metric.infDist (1 : ℝ) (minimizers f) = 1 := by
    rw [hmin, Metric.infDist_singleton, Real.dist_eq, sub_zero, abs_one]
  have hx_abs_le : ∀ x ∈ sublevelDistSet f 1, |x| ≤ 1 := by
    intro x hx
    rw [mem_sublevelDistSet_iff, hdist1, hmin, Metric.infDist_singleton, Real.dist_eq, sub_zero]
      at hx
    exact hx
  have hgrad_eq : ∀ x : ℝ, x ≠ 0 → |x| < 2 →
      VariationalAnalysis.clarkeGradSubdiff f x =
        {(if 0 < x then (1 : ℝ) else -1) - x / 2} := by
    intro x hx0 hx2
    have hU_mem : Metric.ball x (min |x| (2 - |x|)) ∈ 𝓝 x :=
      Metric.ball_mem_nhds x (lt_min (abs_pos.2 hx0) (sub_pos.2 hx2))
    let c : ℝ := if 0 < x then 1 else -1
    let g : ℝ → ℝ := fun y ↦ c * y - (1 / 4 : ℝ) * y ^ 2
    have hstrict_g : HasStrictFDerivAt g (innerSL ℝ (c - x / 2)) x := by
      have hid := hasStrictDerivAt_id x
      have hd : HasStrictDerivAt (fun y : ℝ ↦ c * y - (1 / 4 : ℝ) * (y * y))
          (c * 1 - (1 / 4 : ℝ) * (1 * x + x * 1)) x :=
        (hid.const_mul c).fun_sub ((hid.mul hid).const_mul (1 / 4 : ℝ))
      have h1 : HasStrictDerivAt g (c - x / 2) x :=
        (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)).congr_deriv
          (by ring)
      convert h1.hasStrictFDerivAt using 1
      ext
      simp [innerSL_apply_apply]
    have hev_eq : f =ᶠ[𝓝 x] g := by
      filter_upwards [hU_mem] with y hy
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have hy_lt2 : |y| < 2 := by
        have h1 : |y - x| < 2 - |x| := hy.trans_le (min_le_right _ _)
        have htri : |y| ≤ |y - x| + |x| := by
          simpa [sub_add_cancel] using abs_add_le (y - x) x
        linarith
      have hy_sq : min (y ^ 2) 4 = y ^ 2 := by
        apply min_eq_left
        nlinarith [abs_nonneg y, sq_abs y]
      have hy_abs : |y| = c * y := by
        have h1 : |y - x| < |x| := hy.trans_le (min_le_left _ _)
        dsimp [c]
        split_ifs with hx_pos
        · have hx_eq : |x| = x := abs_of_pos hx_pos
          have hy_pos : 0 < y := by linarith [(abs_lt.1 h1).1]
          rw [one_mul, abs_of_pos hy_pos]
        · have hx_neg : x < 0 := lt_of_le_of_ne (le_of_not_gt hx_pos) hx0
          have hx_eq : |x| = -x := abs_of_neg hx_neg
          have hy_neg : y < 0 := by linarith [(abs_lt.1 h1).2]
          rw [neg_one_mul, abs_of_neg hy_neg]
      dsimp [f, g]
      rw [hy_sq, hy_abs]
    exact (hstrict_g.congr_of_eventuallyEq hev_eq.symm).clarkeGradSubdiff_eq_singleton
  have hbound : ∀ x ∈ sublevelDistSet f 1 \ minimizers f,
      ∀ u ∈ VariationalAnalysis.clarkeGradSubdiff f x, ‖u‖ ≤ 3 / 2 := by
    intro x hx u hu
    have hx0 : x ≠ 0 := fun h0 ↦ hx.2 (by rw [hmin, Set.mem_singleton_iff]; exact h0)
    have hx1 : |x| ≤ 1 := hx_abs_le x hx.1
    rw [hgrad_eq x hx0 (by linarith), Set.mem_singleton_iff] at hu
    subst hu
    rw [Real.norm_eq_abs, abs_le]
    split_ifs <;> constructor <;> linarith [(abs_le.1 hx1).1, (abs_le.1 hx1).2]
  have hsharp : ∀ xStar ∈ minimizers f, ∀ x ∈ sublevelDistSet f 1 \ minimizers f,
      (3 / 4 : ℝ) * ‖x - xStar‖ ≤ f x - f xStar := by
    intro xStar hxStar x hx
    rw [hmin, Set.mem_singleton_iff] at hxStar
    subst hxStar
    have hx1 : |x| ≤ 1 := hx_abs_le x hx.1
    have hx2 : min (x ^ 2) 4 = x ^ 2 := min_eq_left (by nlinarith [sq_abs x, abs_nonneg x])
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs]
    dsimp [f]
    rw [hx2, ← sq_abs]
    nlinarith [abs_nonneg x]
  have hne : (minimizers f).Nonempty := ⟨0, by rw [hmin, Set.mem_singleton_iff]⟩
  have hdist_ineq : Metric.infDist (1 : ℝ) (minimizers f) ≤ (3 / 4 : ℝ) / (1 / 2 : ℝ) := by
    rw [hdist1]
    norm_num
  have hge := clarkeConditionNumber_ge_of_weaklyConvex_sharp_of_pos
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 3 / 2)
    (by norm_num : (0 : ℝ) < 3 / 4) hdist_ineq
    (fun x _ ↦ hwc.isLocallyLipschitzAt hcont x) hbound
    (fun xStar _ _ _ _ hu ↦
      hwc.subgradient_le hcont (mem_clarkeGradSubdiff_iff_mem_clarkeGradSet.1 hu) xStar)
    hsharp
  have hpos := hasPositiveConditionNumber_of_isWeaklyConvex
    hne (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) < 3 / 2)
    (by norm_num : (0 : ℝ) < 3 / 4) hwc hcont
    (by rw [hdist1]; norm_num) hbound hsharp
  refine ⟨hmin, hnot_conv, hwc, ?_, hpos⟩
  convert hge using 2
  norm_num

/-- **Nonconvex quasar-convex witness with strict `γ < 1`**: on `ℝ`, the nonsmooth nonconvex
function $f(x) = \log(1 + |x|)$ at $x_0 = 1$ has unique minimizer $0$, is $(1/2)$-quasar
convex on $S \setminus \{0\}$ without being convex, and satisfies
`((1 / 4 : ℝ) : EReal) ≤ clarkeConditionNumber f 1` and `HasPositiveConditionNumber f 1`. -/
theorem quasarConvex_nonconvex_hasPositiveConditionNumber :
    let f : ℝ → ℝ := fun x ↦ Real.log (1 + |x|)
    minimizers f = {0} ∧
      ¬ ConvexOn ℝ Set.univ f ∧
      IsQuasarConvexWith (1 / 2) f 0 (sublevelDistSet f 1 \ minimizers f) ∧
      ((1 / 4 : ℝ) : EReal) ≤ clarkeConditionNumber f 1 ∧
      HasPositiveConditionNumber f 1 := by
  intro f
  have hmin : minimizers f = {0} := by
    ext x
    rw [mem_minimizers_iff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx y ↦ ?_⟩
    · have h0 : Real.log (1 + |x|) ≤ Real.log (1 + |(0 : ℝ)|) := hx 0
      simp only [abs_zero, add_zero, Real.log_one] at h0
      have hle1 : 1 + |x| ≤ 1 := by
        by_contra hgt
        push Not at hgt
        exact not_lt_of_ge h0 (Real.log_pos hgt)
      exact abs_nonpos_iff.1 (by linarith)
    · subst hx
      simp only [f, abs_zero, add_zero, Real.log_one]
      exact Real.log_nonneg (by linarith [abs_nonneg y])
  have hne : (minimizers f).Nonempty := ⟨0, by rw [hmin, Set.mem_singleton_iff]⟩
  have hnot_conv : ¬ ConvexOn ℝ Set.univ f := by
    intro hconv
    have hsec := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hf0 : f 0 = 0 := by simp [f]
    have hf1 : f ((1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (2 : ℝ)) = Real.log 2 := by norm_num [f]
    have hf2 : f 2 = Real.log 3 := by norm_num [f]
    rw [hf0, hf1, hf2] at hsec
    simp only [smul_eq_mul, mul_zero, zero_add] at hsec
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have h := Real.log_pow 2 2
      norm_num at h
      exact h
    have hlt : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  have hx_abs_le : ∀ x ∈ sublevelDistSet f 1, |x| ≤ 1 := by
    intro x hx
    rw [mem_sublevelDistSet_iff, hmin, Metric.infDist_singleton, Metric.infDist_singleton,
      Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_one] at hx
    exact hx
  have hlip : ∀ x ∈ sublevelDistSet f 1, VariationalAnalysis.IsLocallyLipschitzAt f x := by
    have h1 : LipschitzWith 1 f := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro y z
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      wlog hzy : |z| ≤ |y| generalizing y z
      · rw [abs_sub_comm (f y), abs_sub_comm y z]
        exact this z y (le_of_not_ge hzy)
      have hlog_le : Real.log (1 + |z|) ≤ Real.log (1 + |y|) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [abs_of_nonneg (sub_nonneg.2 hlog_le),
        ← Real.log_div (by positivity) (by positivity)]
      have hdiv_le : Real.log ((1 + |y|) / (1 + |z|)) ≤ (1 + |y|) / (1 + |z|) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hsub_le : (1 + |y|) / (1 + |z|) - 1 ≤ |y| - |z| := by
        have hpos_z : 0 < 1 + |z| := by positivity
        rw [div_sub_one hpos_z.ne']
        have hnum : 1 + |y| - (1 + |z|) = |y| - |z| := by ring
        rw [hnum]
        exact div_le_self (sub_nonneg.2 hzy) (by linarith [abs_nonneg z])
      exact (hdiv_le.trans hsub_le).trans (abs_sub_abs_le_abs_sub y z)
    exact fun x _ ↦ ⟨1,
      VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
      ⟨Set.univ, Filter.univ_mem, h1.lipschitzOnWith⟩⟩
  have hgrad_eq : ∀ x : ℝ, x ≠ 0 →
      VariationalAnalysis.clarkeGradSubdiff f x =
        {(if 0 < x then (1 : ℝ) else -1) / (1 + |x|)} := by
    intro x hx0
    let c : ℝ := if 0 < x then 1 else -1
    have hcx : c * x = |x| := by
      dsimp [c]
      split_ifs with hxp
      · rw [one_mul, abs_of_pos hxp]
      · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (le_of_not_gt hxp) hx0)]
    have hstrict_g : HasStrictFDerivAt (fun y : ℝ ↦ Real.log (1 + c * y))
        (innerSL ℝ (c / (1 + |x|))) x := by
      have hd : HasStrictDerivAt (fun y : ℝ ↦ 1 + c * y) c x := by
        simpa using ((hasStrictDerivAt_id x).const_mul c).const_add (1 : ℝ)
      have hlog := hd.log (by rw [hcx]; positivity)
      rw [hcx] at hlog
      convert hlog.hasStrictFDerivAt using 1
      ext
      simp [innerSL_apply_apply]
    have hev_eq : f =ᶠ[𝓝 x] fun y : ℝ ↦ Real.log (1 + c * y) := by
      filter_upwards [Metric.ball_mem_nhds x (abs_pos.2 hx0)] with y hy
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have hy_abs : |y| = c * y := by
        dsimp [c]
        split_ifs with hxp
        · rw [abs_of_pos hxp] at hy
          rw [one_mul, abs_of_pos (by linarith [(abs_lt.1 hy).1])]
        · rw [abs_of_neg (lt_of_le_of_ne (le_of_not_gt hxp) hx0)] at hy
          rw [neg_one_mul, abs_of_neg (by linarith [(abs_lt.1 hy).2])]
      dsimp [f]
      rw [hy_abs]
    exact (hstrict_g.congr_of_eventuallyEq hev_eq.symm).clarkeGradSubdiff_eq_singleton
  have hbound : ∀ x ∈ sublevelDistSet f 1 \ minimizers f,
      ∀ u ∈ VariationalAnalysis.clarkeGradSubdiff f x, ‖u‖ ≤ 1 := by
    intro x hx u hu
    have hx0 : x ≠ 0 := fun h0 ↦ hx.2 (by rw [hmin, Set.mem_singleton_iff]; exact h0)
    rw [hgrad_eq x hx0, Set.mem_singleton_iff] at hu
    subst hu
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1 + |x|)]
    have hc_abs : |(if 0 < x then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
    rw [hc_abs]
    exact div_le_one_of_le₀ (by linarith [abs_nonneg x]) (by positivity)
  have hquasar0 : IsQuasarConvexWith (1 / 2) f 0 (sublevelDistSet f 1 \ minimizers f) := by
    rw [isQuasarConvexWith_iff]
    refine ⟨by norm_num, by norm_num, fun x hx u hu ↦ ?_⟩
    have hx0 : x ≠ 0 := fun h0 ↦ hx.2 (by rw [hmin, Set.mem_singleton_iff]; exact h0)
    have hx1 : |x| ≤ 1 := hx_abs_le x hx.1
    rw [hgrad_eq x hx0, Set.mem_singleton_iff] at hu
    subst hu
    have hcx : (if 0 < x then (1 : ℝ) else -1) * x = |x| := by
      split_ifs with hxp
      · rw [one_mul, abs_of_pos hxp]
      · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (le_of_not_gt hxp) hx0)]
    have hlog_le : Real.log (1 + |x|) ≤ |x| := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + |x|)]
    have hdiv_ge : |x| ≤ 2 * |x| / (1 + |x|) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [abs_nonneg x]
    have hinner : ⟪(if 0 < x then (1 : ℝ) else -1) / (1 + |x|), (0 : ℝ) - x⟫ =
        -|x| / (1 + |x|) := by
      simp only [zero_sub, RCLike.inner_apply, conj_trivial]
      calc -x * ((if 0 < x then (1 : ℝ) else -1) / (1 + |x|))
          = -((if 0 < x then (1 : ℝ) else -1) * x) / (1 + |x|) := by ring
        _ = -|x| / (1 + |x|) := by rw [hcx]
    simp only [f, abs_zero, add_zero, Real.log_one]
    rw [hinner]
    have hmul_div : (1 : ℝ) / (1 / 2) * (-|x| / (1 + |x|)) = -(2 * |x| / (1 + |x|)) := by ring
    rw [hmul_div]
    linarith
  have hquasar : ∀ xStar ∈ minimizers f,
      IsQuasarConvexWith (1 / 2) f xStar (sublevelDistSet f 1 \ minimizers f) := by
    intro xStar hxStar
    rw [hmin, Set.mem_singleton_iff] at hxStar
    exact hxStar ▸ hquasar0
  have hsharp : ∀ xStar ∈ minimizers f, ∀ x ∈ sublevelDistSet f 1 \ minimizers f,
      (1 / 2 : ℝ) * ‖x - xStar‖ ≤ f x - f xStar := by
    intro xStar hxStar x hx
    rw [hmin, Set.mem_singleton_iff] at hxStar
    subst hxStar
    have hx1 : |x| ≤ 1 := hx_abs_le x hx.1
    have h1 : 1 - (1 + |x|)⁻¹ ≤ Real.log (1 + |x|) :=
      Real.one_sub_inv_le_log_of_pos (by positivity)
    have h2 : (1 / 2 : ℝ) * |x| ≤ 1 - (1 + |x|)⁻¹ := by
      have hpos : 0 < 1 + |x| := by positivity
      have hsub_eq : 1 - (1 + |x|)⁻¹ = |x| / (1 + |x|) := by
        field_simp [hpos.ne']
        ring
      rw [hsub_eq, le_div_iff₀ hpos]
      nlinarith [abs_nonneg x]
    simp only [f, sub_zero, abs_zero, add_zero, Real.log_one, Real.norm_eq_abs]
    linarith
  have hge := clarkeConditionNumber_ge_of_quasarConvex_sharp
    hne (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2) hbound hquasar hsharp
  have hpos := hasPositiveConditionNumber_of_quasarConvex_sharp
    hne (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2) hlip hbound hquasar hsharp
  refine ⟨hmin, hnot_conv, hquasar0, ?_, hpos⟩
  convert hge using 2
  norm_num

end BenchmarkWitnesses

end Papers.arxiv_2508_13569
