/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2508_07142.Defs
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.FirstOrder.Katyusha
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Regularity, Moment Bounds, and Strong Convexity Consequences

Consequences of Assumptions 1–3 and the gradient-shrinkage model from "Why Does Stochastic
Gradient Descent Slow Down in Low-Precision Training?" (`arXiv:2508.07142v4`, Sections 3–4 and
Appendix).

## Main declarations

* `Papers.arxiv_2508_07142.smooth_quadratic_upper_bound`: quadratic descent upper bound
  `F w ≤ F wBar + ⟪gradF wBar, w - wBar⟫_ℝ + 1 / 2 * L * ‖w - wBar‖ ^ 2` (Assumption 1, `(1)`).
* `Papers.arxiv_2508_07142.tildeMG_ge_effectiveStepCoeff_sq`,
  `Papers.arxiv_2508_07142.tildeMG_pos`,
  `Papers.arxiv_2508_07142.condExp_norm_sq_le`: positivity and lower bound
  `M̃_G ≥ (q_min * μ) ^ 2 > 0` and conditional second-moment bound
  `μℙ[‖g̃_k‖ ^ 2 | ℱ k] ≤ M̃ + M̃_G * ‖∇F(w_k)‖ ^ 2` (Assumption 2 consequence, `(10)`).
* `Papers.arxiv_2508_07142.hasQuantizedMomentBounds_of_shrinkage`: derivation of Assumption 2
  (`(7)`, `(8)`, `(9)`) from the Section 3 multiplicative-additive shrinkage model
  `g̃_k = q_k • g_k + ε_k` (`q_k ∈ [q_min, q_max]`).
* `Papers.arxiv_2508_07142.strongly_convex_quadratic_lower_bound`,
  `Papers.arxiv_2508_07142.polyak_lojasiewicz_of_strongly_convex`,
  `Papers.arxiv_2508_07142.unique_minimizer_of_strongly_convex`,
  `Papers.arxiv_2508_07142.existsUnique_minimizer_euclidean`,
  `Papers.arxiv_2508_07142.strong_convex_le_smooth`: tangent paraboloid bound `(15)`,
  Polyak–Łojasiewicz inequality `2 * c * (F w - F wStar) ≤ ‖∇F(w)‖ ^ 2` `(16)`, minimizer
  existence/uniqueness, and `c ≤ L` compatibility (Assumption 3).

## Source correspondence

From `contents/3-analysis.tex`,
`contents/4-theory.tex`, and
`contents/appendix.tex` (`arXiv:2508.07142v4`):

* `contents/4-theory.tex` `\label{assum1}`: `smooth_quadratic_upper_bound`.
* `contents/4-theory.tex` `\label{assum2}` and
  `contents/appendix.tex` `\label{eq10}`: `tildeMG_ge_effectiveStepCoeff_sq`, `tildeMG_pos`,
  `condExp_norm_sq_le`, `hasQuantizedMomentBounds_of_shrinkage`.
* `contents/4-theory.tex` `\label{assum3}`:
  `strongly_convex_quadratic_lower_bound`, `polyak_lojasiewicz_of_strongly_convex`,
  `unique_minimizer_of_strongly_convex`, `existsUnique_minimizer_euclidean`,
  `strong_convex_le_smooth`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped MeasureTheory InnerProductSpace

namespace Papers.arxiv_2508_07142

/-! ### Assumption 1: Smoothness descent upper bound -/

section Smoothness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic upper bound `(1)` from `L`-Lipschitz continuity of `gradF`:
`F w ≤ F wBar + ⟪gradF wBar, w - wBar⟫_ℝ + 1 / 2 * L * ‖w - wBar‖ ^ 2`. -/
theorem smooth_quadratic_upper_bound {L : ℝ} {F : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF) (w wBar : E) :
    F w ≤ F wBar + ⟪gradF wBar, w - wBar⟫_ℝ + 1 / 2 * L * ‖w - wBar‖ ^ 2 := by
  have h := hsmooth.apply_le_add_inner_add_div_norm_sq wBar w
  linarith

end Smoothness

/-! ### Assumption 2: Second-moment bound and shrinkage-model bridge -/

section SecondMoment

/-- Lower bound `(q_min * μ) ^ 2 ≤ M̃_G` from `0 < μ ≤ μ_G`, `0 < q_min ≤ q_max`, and
`0 ≤ M_V, M_{ε,V}`. -/
theorem tildeMG_ge_effectiveStepCoeff_sq {μ μG qMin qMax MV MεV : ℝ}
    (hμ : 0 < μ) (hμG : μ ≤ μG) (hqMin : 0 < qMin) (hqMax : qMin ≤ qMax)
    (hMV : 0 ≤ MV) (hMεV : 0 ≤ MεV) :
    (effectiveStepCoeff qMin μ) ^ 2 ≤ tildeMG qMax μG MV MεV := by
  rw [effectiveStepCoeff_def, tildeMG_def, tildeMV_def]
  have hprod : qMin * μ ≤ qMax * μG :=
    mul_le_mul hqMax hμG hμ.le (hqMin.trans_le hqMax).le
  have hsq : (qMin * μ) ^ 2 ≤ (qMax * μG) ^ 2 := by
    nlinarith [mul_pos hqMin hμ]
  have hvar_nonneg : 0 ≤ qMax ^ 2 * MV + MεV := by positivity
  nlinarith [show (qMax * μG) ^ 2 = qMax ^ 2 * μG ^ 2 by ring]

/-- Strict positivity `0 < M̃_G` under Assumption 2 parameter hypotheses. -/
theorem tildeMG_pos {μ μG qMin qMax MV MεV : ℝ}
    (hμ : 0 < μ) (hμG : μ ≤ μG) (hqMin : 0 < qMin) (hqMax : qMin ≤ qMax)
    (hMV : 0 ≤ MV) (hMεV : 0 ≤ MεV) :
    0 < tildeMG qMax μG MV MεV :=
  lt_of_lt_of_le (sq_pos_of_pos (mul_pos hqMin hμ))
    (tildeMG_ge_effectiveStepCoeff_sq hμ hμG hqMin hqMax hMV hMεV)

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Conditional second-moment bound `(10)`: under Assumption 2 (`HasQuantizedMomentBounds`),
`condExp (ℱ k) μℙ (‖g̃_k‖ ^ 2) ω ≤ M̃ + M̃_G * ‖gradF (w k ω)‖ ^ 2` almost everywhere for
`k ≥ 1`. -/
theorem condExp_norm_sq_le {μℙ : Measure Ω} {ℱ : Filtration ℕ m₀}
    {F : E → ℝ} {gradF : E → E} {w tildeG : ℕ → Ω → E}
    {FInf μ μG qMin qMax M MV Mε MεV : ℝ}
    (hmom : HasQuantizedMomentBounds μℙ ℱ F gradF w tildeG FInf μ μG qMin qMax M MV Mε MεV)
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂μℙ,
      condExp (ℱ k) μℙ (fun ω' ↦ ‖tildeG k ω'‖ ^ 2) ω ≤
        tildeM qMax M Mε + tildeMG qMax μG MV MεV * ‖gradF (w k ω)‖ ^ 2 := by
  obtain ⟨_, ⟨hμ, hμG, hqMin, hqMax, _⟩, _, hnorm, _, hvar⟩ := hmom
  have hqMax_pos : 0 < qMax := hqMin.trans_le hqMax
  have hμG_pos : 0 < μG := hμ.trans_le hμG
  filter_upwards [hnorm k hk, hvar k hk] with ω hω_norm hω_var
  have hmean_sq :
      ‖condExp (ℱ k) μℙ (tildeG k) ω‖ ^ 2 ≤ qMax ^ 2 * μG ^ 2 * ‖gradF (w k ω)‖ ^ 2 := by
    have hnonneg_lhs : 0 ≤ ‖condExp (ℱ k) μℙ (tildeG k) ω‖ := norm_nonneg _
    have hnonneg_rhs : 0 ≤ qMax * μG * ‖gradF (w k ω)‖ := by positivity
    have hsq : ‖condExp (ℱ k) μℙ (tildeG k) ω‖ ^ 2 ≤ (qMax * μG * ‖gradF (w k ω)‖) ^ 2 := by
      nlinarith
    calc ‖condExp (ℱ k) μℙ (tildeG k) ω‖ ^ 2
        ≤ (qMax * μG * ‖gradF (w k ω)‖) ^ 2 := hsq
      _ = qMax ^ 2 * μG ^ 2 * ‖gradF (w k ω)‖ ^ 2 := by ring
  rw [tildeMG_def]
  linarith

/-- Bridge from Section 3's multiplicative-additive gradient shrinkage model
`g̃_k = q_k • g_k + ε_k` (`q_k ∈ [q_min, q_max]`) with conditionally mean-zero, conditionally
orthogonal quantization noise `ε_k` to Assumption 2 (`HasQuantizedMomentBounds`). -/
theorem hasQuantizedMomentBounds_of_shrinkage {μℙ : Measure Ω} [IsProbabilityMeasure μℙ]
    {ℱ : Filtration ℕ m₀} {F : E → ℝ} {gradF : E → E}
    {w g tildeG ε : ℕ → Ω → E} {q : ℕ → Ω → ℝ}
    {FInf μ μG qMin qMax M MV Mε MεV : ℝ}
    (hopen : ∃ U : Set E, IsOpen U ∧ (∀ x ∈ U, FInf ≤ F x) ∧ ∀ k ≥ 1, ∀ ω : Ω, w k ω ∈ U)
    (hparam : 0 < μ ∧ μ ≤ μG ∧ 0 ≤ M ∧ 0 ≤ MV ∧ 0 ≤ Mε ∧ 0 ≤ MεV)
    (hshrink : isShrinkageGradient g tildeG q ε qMin qMax)
    (hq_meas : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (q k))
    (hg_int : ∀ k ≥ 1, Integrable (g k) μℙ)
    (hg_sq_int : ∀ k ≥ 1, Integrable (fun ω ↦ ‖g k ω‖ ^ 2) μℙ)
    (hε_int : ∀ k ≥ 1, Integrable (ε k) μℙ)
    (hε_sq_int : ∀ k ≥ 1, Integrable (fun ω ↦ ‖ε k ω‖ ^ 2) μℙ)
    (hinner_int : ∀ k ≥ 1, Integrable (fun ω ↦ ⟪g k ω, ε k ω⟫_ℝ) μℙ)
    (hg_align : ∀ k ≥ 1, ∀ᵐ ω ∂μℙ,
      μ * ‖gradF (w k ω)‖ ^ 2 ≤ ⟪gradF (w k ω), condExp (ℱ k) μℙ (g k) ω⟫_ℝ)
    (hg_norm : ∀ k ≥ 1, ∀ᵐ ω ∂μℙ,
      ‖condExp (ℱ k) μℙ (g k) ω‖ ≤ μG * ‖gradF (w k ω)‖)
    (hg_var : ∀ k ≥ 1, ∀ᵐ ω ∂μℙ,
      condExp (ℱ k) μℙ (fun ω' ↦ ‖g k ω'‖ ^ 2) ω - ‖condExp (ℱ k) μℙ (g k) ω‖ ^ 2 ≤
        M + MV * ‖gradF (w k ω)‖ ^ 2)
    (hε_mean : ∀ k ≥ 1, condExp (ℱ k) μℙ (ε k) =ᵐ[μℙ] 0)
    (hε_orth : ∀ k ≥ 1, condExp (ℱ k) μℙ (fun ω' ↦ ⟪g k ω', ε k ω'⟫_ℝ) =ᵐ[μℙ] 0)
    (hε_var : ∀ k ≥ 1, ∀ᵐ ω ∂μℙ,
      condExp (ℱ k) μℙ (fun ω' ↦ ‖ε k ω'‖ ^ 2) ω ≤ Mε + MεV * ‖gradF (w k ω)‖ ^ 2) :
    HasQuantizedMomentBounds μℙ ℱ F gradF w tildeG FInf μ μG qMin qMax M MV Mε MεV := by
  obtain ⟨hμ, hμG, hM, hMV, hMε, hMεV⟩ := hparam
  obtain ⟨hqMin, hqMax, hq1, hq_step⟩ := hshrink
  have hqMax_pos : 0 < qMax := hqMin.trans_le hqMax
  have hcond_mean : ∀ k ≥ 1,
      condExp (ℱ k) μℙ (tildeG k) =ᵐ[μℙ] fun ω ↦ q k ω • condExp (ℱ k) μℙ (g k) ω := by
    intro k hk
    have hle : ℱ k ≤ m₀ := ℱ.le k
    have hq_bdd : ∀ᵐ ω ∂μℙ, ‖q k ω‖ ≤ 1 := by
      refine ae_of_all μℙ fun ω ↦ ?_
      have hqmem := (hq_step k hk ω).1
      rw [Real.norm_of_nonneg (hqMin.le.trans hqmem.1)]
      exact hqmem.2.trans hq1
    have hsmul_int : Integrable (fun ω ↦ q k ω • g k ω) μℙ := by
      refine (hg_int k hk).norm.mono'
        (((hq_meas k hk).mono hle).aestronglyMeasurable.smul (hg_int k hk).aestronglyMeasurable) ?_
      filter_upwards [hq_bdd] with ω hω
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) hω
    have heq_fn : tildeG k = (fun ω ↦ q k ω • g k ω) + ε k := by
      ext ω; exact (hq_step k hk ω).2
    have hpull :
        condExp (ℱ k) μℙ (fun ω ↦ q k ω • g k ω) =ᵐ[μℙ]
          fun ω ↦ q k ω • condExp (ℱ k) μℙ (g k) ω :=
      condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.lsmul ℝ ℝ) hle
        (hq_meas k hk) (hg_int k hk) 1 hq_bdd
    calc condExp (ℱ k) μℙ (tildeG k)
        = condExp (ℱ k) μℙ ((fun ω ↦ q k ω • g k ω) + ε k) := by rw [heq_fn]
      _ =ᵐ[μℙ] condExp (ℱ k) μℙ (fun ω ↦ q k ω • g k ω) + condExp (ℱ k) μℙ (ε k) :=
          condExp_add hsmul_int (hε_int k hk) (ℱ k)
      _ =ᵐ[μℙ] fun ω ↦ q k ω • condExp (ℱ k) μℙ (g k) ω + 0 :=
          hpull.add (hε_mean k hk)
      _ = fun ω ↦ q k ω • condExp (ℱ k) μℙ (g k) ω := by ext ω; simp
  refine ⟨hopen, ⟨hμ, hμG, hqMin, hqMax, hq1⟩, ?_, ?_, ⟨hM, hMV, hMε, hMεV⟩, ?_⟩
  · intro k hk
    filter_upwards [hcond_mean k hk, hg_align k hk] with ω hω_mean hω_align
    have hqmem := (hq_step k hk ω).1
    rw [hω_mean, real_inner_smul_right]
    have hgrad_nn : 0 ≤ μ * ‖gradF (w k ω)‖ ^ 2 := by positivity
    calc qMin * μ * ‖gradF (w k ω)‖ ^ 2
        = qMin * (μ * ‖gradF (w k ω)‖ ^ 2) := by ring
      _ ≤ q k ω * (μ * ‖gradF (w k ω)‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hqmem.1 hgrad_nn
      _ ≤ q k ω * ⟪gradF (w k ω), condExp (ℱ k) μℙ (g k) ω⟫_ℝ :=
          mul_le_mul_of_nonneg_left hω_align (hqMin.le.trans hqmem.1)
  · intro k hk
    filter_upwards [hcond_mean k hk, hg_norm k hk] with ω hω_mean hω_norm
    have hqmem := (hq_step k hk ω).1
    have hq_nn : 0 ≤ q k ω := hqMin.le.trans hqmem.1
    rw [hω_mean, norm_smul, Real.norm_of_nonneg hq_nn]
    calc q k ω * ‖condExp (ℱ k) μℙ (g k) ω‖
        ≤ qMax * (μG * ‖gradF (w k ω)‖) :=
          mul_le_mul hqmem.2 hω_norm (norm_nonneg _) hqMax_pos.le
      _ = qMax * μG * ‖gradF (w k ω)‖ := by ring
  · intro k hk
    have hle : ℱ k ≤ m₀ := ℱ.le k
    have hq_bdd : ∀ᵐ ω ∂μℙ, ‖q k ω‖ ≤ 1 := by
      refine ae_of_all μℙ fun ω ↦ ?_
      have hqmem := (hq_step k hk ω).1
      rw [Real.norm_of_nonneg (hqMin.le.trans hqmem.1)]
      exact hqmem.2.trans hq1
    have hqsq_meas : StronglyMeasurable[ℱ k] (fun ω ↦ (q k ω) ^ 2) :=
      (hq_meas k hk).pow 2
    have hqsq_bdd : ∀ᵐ ω ∂μℙ, ‖(q k ω) ^ 2‖ ≤ 1 := by
      filter_upwards [hq_bdd] with ω hω
      rw [Real.norm_eq_abs, abs_pow, ← Real.norm_eq_abs]
      nlinarith [norm_nonneg (q k ω)]
    have h2q_meas : StronglyMeasurable[ℱ k] (fun ω ↦ 2 * q k ω) :=
      (hq_meas k hk).const_mul 2
    have h2q_bdd : ∀ᵐ ω ∂μℙ, ‖2 * q k ω‖ ≤ 2 := by
      filter_upwards [hq_bdd] with ω hω
      rw [norm_mul, Real.norm_of_nonneg (by norm_num)]
      linarith
    have ht1_int : Integrable (fun ω ↦ (q k ω) ^ 2 * ‖g k ω‖ ^ 2) μℙ :=
      (hg_sq_int k hk).bdd_mul (hqsq_meas.mono hle).aestronglyMeasurable hqsq_bdd
    have ht2_int : Integrable (fun ω ↦ (2 * q k ω) * ⟪g k ω, ε k ω⟫_ℝ) μℙ :=
      (hinner_int k hk).bdd_mul (h2q_meas.mono hle).aestronglyMeasurable h2q_bdd
    have hdecomp :
        (fun ω' ↦ ‖tildeG k ω'‖ ^ 2) =
          ((fun ω' ↦ (q k ω') ^ 2 * ‖g k ω'‖ ^ 2) +
            (fun ω' ↦ (2 * q k ω') * ⟪g k ω', ε k ω'⟫_ℝ)) +
            (fun ω' ↦ ‖ε k ω'‖ ^ 2) := by
      ext ω'
      simp only [Pi.add_apply]
      rw [(hq_step k hk ω').2, norm_add_sq_real, norm_smul, Real.norm_of_nonneg
        (hqMin.le.trans (hq_step k hk ω').1.1), real_inner_smul_left]
      ring
    have hce1 := condExp_add (ht1_int.add ht2_int) (hε_sq_int k hk) (ℱ k)
    have hce2 := condExp_add ht1_int ht2_int (ℱ k)
    have hpull1 :
        condExp (ℱ k) μℙ (fun ω' ↦ (q k ω') ^ 2 * ‖g k ω'‖ ^ 2) =ᵐ[μℙ]
          fun ω ↦ (q k ω) ^ 2 * condExp (ℱ k) μℙ (fun ω' ↦ ‖g k ω'‖ ^ 2) ω :=
      condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℝ) hle
        hqsq_meas (hg_sq_int k hk) 1 hqsq_bdd
    have hpull2 :
        condExp (ℱ k) μℙ (fun ω' ↦ (2 * q k ω') * ⟪g k ω', ε k ω'⟫_ℝ) =ᵐ[μℙ]
          fun ω ↦ (2 * q k ω) * condExp (ℱ k) μℙ (fun ω' ↦ ⟪g k ω', ε k ω'⟫_ℝ) ω :=
      condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℝ) hle
        h2q_meas (hinner_int k hk) 2 h2q_bdd
    filter_upwards [hce1, hce2, hpull1, hpull2, hε_orth k hk, hcond_mean k hk,
      hg_var k hk, hε_var k hk] with ω h1 h2 h3 h4 h5 h6 h7 h8
    have hqmem := (hq_step k hk ω).1
    have hq_nn : 0 ≤ q k ω := hqMin.le.trans hqmem.1
    have hce_expand :
        condExp (ℱ k) μℙ (fun ω' ↦ ‖tildeG k ω'‖ ^ 2) ω =
          (q k ω) ^ 2 * condExp (ℱ k) μℙ (fun ω' ↦ ‖g k ω'‖ ^ 2) ω +
            condExp (ℱ k) μℙ (fun ω' ↦ ‖ε k ω'‖ ^ 2) ω := by
      rw [hdecomp]
      have h1' := h1
      have h2' := h2
      have h5' := h5
      simp only [Pi.add_apply] at h1' h2'
      simp only [Pi.zero_apply] at h5'
      rw [h1', h2', h3, h4, h5']
      ring
    have hmean_norm_sq :
        ‖condExp (ℱ k) μℙ (tildeG k) ω‖ ^ 2 = (q k ω) ^ 2 * ‖condExp (ℱ k) μℙ (g k) ω‖ ^ 2 := by
      rw [h6, norm_smul, Real.norm_of_nonneg hq_nn, mul_pow]
    have hqsq_le : (q k ω) ^ 2 ≤ qMax ^ 2 := by nlinarith [hqmem.2]
    have hg_part :
        (q k ω) ^ 2 * (condExp (ℱ k) μℙ (fun ω' ↦ ‖g k ω'‖ ^ 2) ω -
            ‖condExp (ℱ k) μℙ (g k) ω‖ ^ 2) ≤
          qMax ^ 2 * (M + MV * ‖gradF (w k ω)‖ ^ 2) := by
      have h1_mul := mul_le_mul_of_nonneg_left h7 (sq_nonneg (q k ω))
      have h2_mul := mul_le_mul_of_nonneg_right hqsq_le
        (show 0 ≤ M + MV * ‖gradF (w k ω)‖ ^ 2 by positivity)
      exact h1_mul.trans h2_mul
    rw [hce_expand, hmean_norm_sq, tildeM_def, tildeMV_def]
    linarith

end SecondMoment

/-! ### Assumption 3: Strong convexity, Polyak–Łojasiewicz bound, and minimizers -/

section StrongConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First-order tangent paraboloid lower bound `(15)` for `c`-strongly convex `F`:
`F wBar ≥ F w + ⟪gradF w, wBar - w⟫_ℝ + 1 / 2 * c * ‖wBar - w‖ ^ 2`. -/
theorem strongly_convex_quadratic_lower_bound {c : ℝ} {F : E → ℝ} {gradF : E → E} {w : E}
    (hconv : StrongConvexOn univ c F) (hd : HasFDerivAt F (innerSL ℝ (gradF w)) w) (wBar : E) :
    F wBar ≥ F w + ⟪gradF w, wBar - w⟫_ℝ + 1 / 2 * c * ‖wBar - w‖ ^ 2 := by
  have h := hconv.add_inner_add_half_le_of_hasFDerivAt hd wBar
  linarith

/-- Polyak–Łojasiewicz suboptimality inequality `(16)` for differentiable `c`-strongly convex `F`
(`0 < c`): `2 * c * (F w - F wStar) ≤ ‖gradF w‖ ^ 2` for every global minimizer `wStar`. -/
theorem polyak_lojasiewicz_of_strongly_convex {c : ℝ} {F : E → ℝ} {gradF : E → E}
    (hc : 0 < c) (hconv : StrongConvexOn univ c F)
    (hd : ∀ x : E, HasFDerivAt F (innerSL ℝ (gradF x)) x) (w wStar : E) :
    2 * c * (F w - F wStar) ≤ ‖gradF w‖ ^ 2 := by
  have h := TauCeti.sub_le_norm_grad_sq_div_two_mul_of_strongConvexOn hc hconv hd w wStar
  rw [le_div_iff₀ (by positivity : 0 < 2 * c)] at h
  linarith

/-- Uniqueness of the global minimizer of a `c`-strongly convex function (`0 < c`) on a real
inner product space. -/
theorem unique_minimizer_of_strongly_convex {c : ℝ} {F : E → ℝ}
    (hc : 0 < c) (hconv : StrongConvexOn univ c F) {w₁ w₂ : E}
    (hmin₁ : IsMinOn F univ w₁) (hmin₂ : IsMinOn F univ w₂) :
    w₁ = w₂ := by
  have h1 := hconv.half_mul_norm_sub_sq_le_of_isMin hmin₂ w₁
  have h2 : F w₁ ≤ F w₂ := hmin₁ (mem_univ w₂)
  have hnonpos : c / 2 * ‖w₁ - w₂‖ ^ 2 ≤ 0 := by linarith
  have hsq_zero : ‖w₁ - w₂‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖w₁ - w₂‖, half_pos hc]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))

/-- On a nontrivial real inner product space, the strong convexity modulus `c > 0` of a
differentiable function cannot exceed its gradient Lipschitz constant `L`. -/
theorem strong_convex_le_smooth [Nontrivial E] {c L : ℝ} {F : E → ℝ} {gradF : E → E}
    (hc : 0 < c) (hconv : StrongConvexOn univ c F)
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF) :
    c ≤ L ∧ 0 < L := by
  have hcL : c ≤ L := hconv.le_of_hasLipschitzGrad hsmooth
  exact ⟨hcL, hc.trans_le hcL⟩

/-- Existence and uniqueness of the global minimizer `w_* ∈ ℝ^d` of a differentiable `c`-strongly
convex function `F : EuclideanSpace ℝ (Fin d) → ℝ` (`0 < c`). -/
theorem existsUnique_minimizer_euclidean {d : ℕ} {c : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hc : 0 < c) (hconv : StrongConvexOn univ c F)
    (hd : ∀ x : EuclideanSpace ℝ (Fin d), HasFDerivAt F (innerSL ℝ (gradF x)) x) :
    ∃! wStar : EuclideanSpace ℝ (Fin d), IsMinOn F univ wStar := by
  have hcont : Continuous F := continuous_iff_continuousAt.2 fun x ↦ (hd x).continuousAt
  let R : ℝ := 2 * (‖gradF 0‖ + 1) / c + 1
  have hR_pos : 0 < R := by positivity
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨wStar, hwStar_mem, hwStar_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_isMinOn hne hcont.continuousOn
  have hglobal : IsMinOn F univ wStar := by
    intro x _
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    · exact hwStar_min hx
    · have hnorm_gt : R < ‖x‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hlow := strongly_convex_quadratic_lower_bound hconv (hd 0) x
      have hcs : -(‖gradF 0‖ * ‖x‖) ≤ ⟪gradF 0, x - 0⟫_ℝ := by
        rw [sub_zero]
        linarith [abs_real_inner_le_norm (gradF 0) x, neg_abs_le ⟪gradF 0, x⟫_ℝ]
      have hx_pos : 0 < ‖x‖ := hR_pos.trans hnorm_gt
      have hquad : ‖gradF 0‖ * ‖x‖ < 1 / 2 * c * ‖x‖ ^ 2 := by
        have h1 : 2 * (‖gradF 0‖ + 1) < c * ‖x‖ := by
          have hR_lt : 2 * (‖gradF 0‖ + 1) / c < ‖x‖ := by linarith
          linarith [(div_lt_iff₀ hc).mp hR_lt]
        nlinarith
      have hF0_lt : F 0 < F x := by
        have hzero_norm : ‖x - 0‖ = ‖x‖ := by rw [sub_zero]
        rw [hzero_norm] at hlow
        linarith
      exact (hwStar_min (Metric.mem_closedBall_self hR_pos.le)).trans hF0_lt.le
  exact ⟨wStar, hglobal, fun y hy ↦ unique_minimizer_of_strongly_convex hc hconv hy hglobal⟩

end StrongConvexity

end Papers.arxiv_2508_07142
