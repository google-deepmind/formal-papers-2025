module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Zhen Shao, Edward Tansley,
   "Random Subspace Cubic-Regularization Methods, with Applications to Low-Rank Functions",
   arXiv:2501.09734 (v1), https://arxiv.org/abs/2501.09734. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09734.Defs

import PaperLib.Probability.Concentration.SequentialChernoff
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# Generic Random-Model Optimization Framework Analysis (`arXiv:2501.09734v1`, §2)

This module proves the step-size trajectory invariants, threshold bounds, rate-prefactor
feasibility inequalities, and high-probability iteration-complexity theorem for the generic
random-model optimization framework from Section 2 of
`arXiv:2501.09734v1`, together with a predictable-exceptions extension supporting the dynamic
sketch-size variant R-ARC-D in Section 5. All results are proved under standard Lean axioms.

## Main declarations

* Step-size trajectory invariants: `GenericAlgConfig.γ₂_pos`, `GenericAlgConfig.one_lt_γ₂`,
  `GenericAlgConfig.α₀_pos`, `GenericAlgConfig.α₀_le_αMax`, `GenericAlgConfig.α₀_div_γ₂_eq`,
  `GenericAlgConfig.αMax_eq_α₀_mul_zpow`, `stepSizeExp`, `stepSizeExp_ge_neg_p`,
  `IsGenericExecution.α_eq_α₀_mul_zpow`, `IsGenericExecution.α_pos`,
  `IsGenericExecution.α_le_αMax`.
* Threshold step-size bounds: `tauAlpha_ge_c`, `tauAlpha_pos`,
  `alphaMin_pos`, `alphaMin_le_αLow`, `alphaMin_le_α₀_div_γ₂`,
  `α₀_mul_γ₁_pow_c_add_tauAlpha_eq`, `exists_tauAlpha_alphaMin`.
* Rate-prefactor inequalities (`\label{eqn::deltaSConditionThmTwo}`,
  `main.tex:334-336`): `div_add_one_sq_mem_Ioc`, `δS_lt_one_fourth_of_lt_div_add_one_sq`,
  `iterationPrefactor_pos_iff`, `δS_lt_div_add_one_sq_of_iterationPrefactor_pos`,
  `exists_δ₁_iterationPrefactor_pos_iff`.
* High-probability iteration complexity (`\label{thm2}` and dynamic-sketching extensions):
  `measureReal_reachesCriticalityBy_with_predictable_exceptions`,
  `measureReal_reachesCriticalityBy_generic`, `measureReal_reachesCriticalityBy_after_burnIn`.

## Source correspondence

* `main.tex` (`arXiv:2501.09734v1`):
  `\label{alg:generic}` (`main.tex:192-215`), `\label{lem::alphaMin}` (`main.tex:284-299`),
  `\label{thm2}` (`main.tex:304-330`), `\label{eqn::deltaSConditionThmTwo}` (`main.tex:308`),
  `\label{eqn:tmp32}` (`main.tex:314`), `\label{eqn::n_upper_2}` (`main.tex:322-324`),
  `\label{eqn:tmp33}` (`main.tex:328`), unlabelled remark (`main.tex:334-336`).

## Formalization Notes

* None in Section 2 itself; see `README.md#formalization-notes` for downstream dynamic-sketch
  bound notes in Section 5.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_09734

open Filter MeasureTheory ProbabilityTheory Set

/-! ### 1. Step-size configuration properties and integer-grid trajectory invariants -/

/-- The expansion factor `γ₂ = 1 / γ₁ ^ c` is strictly positive. -/
theorem GenericAlgConfig.γ₂_pos {d : ℕ} (cfg : GenericAlgConfig d) : 0 < cfg.γ₂ := by
  rw [GenericAlgConfig.γ₂_def]
  exact div_pos one_pos (pow_pos cfg.hγ₁_pos cfg.c)

/-- The expansion factor `γ₂ = 1 / γ₁ ^ c` satisfies `1 < γ₂` since `γ₁ ∈ (0, 1)` and `1 ≤ c`. -/
theorem GenericAlgConfig.one_lt_γ₂ {d : ℕ} (cfg : GenericAlgConfig d) : 1 < cfg.γ₂ := by
  have hc : cfg.c ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one cfg.hc_pos)
  rw [GenericAlgConfig.γ₂_def, one_lt_div (pow_pos cfg.hγ₁_pos cfg.c)]
  exact pow_lt_one₀ cfg.hγ₁_pos.le cfg.hγ₁_lt_one hc

/-- The initial step-size parameter `α₀ = α_max * γ₁ ^ p` is strictly positive. -/
theorem GenericAlgConfig.α₀_pos {d : ℕ} (cfg : GenericAlgConfig d) : 0 < cfg.α₀ := by
  rw [GenericAlgConfig.α₀_def]
  exact mul_pos cfg.hαMax_pos (pow_pos cfg.hγ₁_pos cfg.p)

/-- The initial step-size parameter satisfies `α₀ ≤ α_max`. -/
theorem GenericAlgConfig.α₀_le_αMax {d : ℕ} (cfg : GenericAlgConfig d) : cfg.α₀ ≤ cfg.αMax := by
  rw [GenericAlgConfig.α₀_def]
  calc
    cfg.αMax * cfg.γ₁ ^ cfg.p ≤ cfg.αMax * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ cfg.hγ₁_pos.le cfg.hγ₁_lt_one.le) cfg.hαMax_pos.le
    _ = cfg.αMax := mul_one _

/-- Dividing `α₀` by `γ₂ = 1 / γ₁ ^ c` yields `α₀ * γ₁ ^ c`. -/
theorem GenericAlgConfig.α₀_div_γ₂_eq {d : ℕ} (cfg : GenericAlgConfig d) :
    cfg.α₀ / cfg.γ₂ = cfg.α₀ * cfg.γ₁ ^ cfg.c := by
  rw [GenericAlgConfig.γ₂_def, one_div, div_inv_eq_mul]

/-- The step-size ceiling `α_max` equals `α₀ * γ₁ ^ (-p)`. -/
theorem GenericAlgConfig.αMax_eq_α₀_mul_zpow {d : ℕ} (cfg : GenericAlgConfig d) :
    cfg.αMax = cfg.α₀ * cfg.γ₁ ^ (-(cfg.p : ℤ)) := by
  rw [GenericAlgConfig.α₀_def, mul_assoc, ← zpow_natCast cfg.γ₁ cfg.p,
    ← zpow_add₀ cfg.hγ₁_pos.ne']
  simp

/-- Integer-grid exponent `b_k` tracking the step-size trajectory of `\label{alg:generic}` via
`α_k = α₀ * γ₁ ^ b_k`: `b_0 = 0`, `b_{k+1} = max (-p) (b_k - c)` on successful iterations, and
`b_{k+1} = b_k + 1` on unsuccessful iterations. -/
def stepSizeExp {Ω : Type*} {d : ℕ} (cfg : GenericAlgConfig d) (succ : ℕ → Ω → Prop) :
    ℕ → Ω → ℤ
  | 0, _ => 0
  | k + 1, ω =>
    have := Classical.propDecidable (succ k ω)
    if succ k ω then max (-(cfg.p : ℤ)) (stepSizeExp cfg succ k ω - (cfg.c : ℤ))
    else stepSizeExp cfg succ k ω + 1

@[simp, grind =]
theorem stepSizeExp_zero {Ω : Type*} {d : ℕ} (cfg : GenericAlgConfig d) (succ : ℕ → Ω → Prop)
    (ω : Ω) : stepSizeExp cfg succ 0 ω = 0 := by
  rw [stepSizeExp]

theorem stepSizeExp_succ_of_succ {Ω : Type*} {d : ℕ} {cfg : GenericAlgConfig d}
    {succ : ℕ → Ω → Prop} {k : ℕ} {ω : Ω} (h : succ k ω) :
    stepSizeExp cfg succ (k + 1) ω =
      max (-(cfg.p : ℤ)) (stepSizeExp cfg succ k ω - (cfg.c : ℤ)) := by
  rw [stepSizeExp]
  classical simp [h]

theorem stepSizeExp_succ_of_not_succ {Ω : Type*} {d : ℕ} {cfg : GenericAlgConfig d}
    {succ : ℕ → Ω → Prop} {k : ℕ} {ω : Ω} (h : ¬ succ k ω) :
    stepSizeExp cfg succ (k + 1) ω = stepSizeExp cfg succ k ω + 1 := by
  rw [stepSizeExp]
  classical simp [h]

/-- The integer step-size exponent never drops below `-p` (corresponding to `α_k ≤ α_max`). -/
theorem stepSizeExp_ge_neg_p {Ω : Type*} {d : ℕ} (cfg : GenericAlgConfig d)
    (succ : ℕ → Ω → Prop) (k : ℕ) (ω : Ω) :
    -(cfg.p : ℤ) ≤ stepSizeExp cfg succ k ω := by
  induction k with
  | zero => rw [stepSizeExp_zero]; omega
  | succ k ih =>
    by_cases hs : succ k ω
    · rw [stepSizeExp_succ_of_succ hs]; exact le_max_left _ _
    · rw [stepSizeExp_succ_of_not_succ hs]; omega

section StepSizeInvariants

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {cfg : GenericAlgConfig d}
  {ℱ : ℕ → MeasurableSpace Ω} {x s : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {α : ℕ → Ω → ℝ} {succ : ℕ → Ω → Prop}

/-- Exact integer-grid representation of the step-size sequence in `\label{alg:generic}`:
`α k ω = cfg.α₀ * cfg.γ₁ ^ stepSizeExp cfg succ k ω` for all `k` and `ω`. -/
theorem IsGenericExecution.α_eq_α₀_mul_zpow (hgen : IsGenericExecution cfg ℱ x s α succ)
    (k : ℕ) (ω : Ω) : α k ω = cfg.α₀ * cfg.γ₁ ^ stepSizeExp cfg succ k ω := by
  have hne : cfg.γ₁ ≠ 0 := cfg.hγ₁_pos.ne'
  induction k with
  | zero => rw [hgen.hα_zero ω, stepSizeExp_zero, zpow_zero, mul_one]
  | succ k ih =>
    by_cases hs : succ k ω
    · rw [(hgen.hα_succ k ω).1 hs, ih, stepSizeExp_succ_of_succ hs]
      have hmul : cfg.γ₂ * (cfg.α₀ * cfg.γ₁ ^ stepSizeExp cfg succ k ω) =
          cfg.α₀ * cfg.γ₁ ^ (stepSizeExp cfg succ k ω - (cfg.c : ℤ)) := by
        rw [GenericAlgConfig.γ₂_def, one_div, ← zpow_natCast cfg.γ₁ cfg.c, ← zpow_neg,
          show cfg.γ₁ ^ (-(cfg.c : ℤ)) * (cfg.α₀ * cfg.γ₁ ^ stepSizeExp cfg succ k ω) =
            cfg.α₀ * (cfg.γ₁ ^ stepSizeExp cfg succ k ω * cfg.γ₁ ^ (-(cfg.c : ℤ))) by ring,
          ← zpow_add₀ hne, sub_eq_add_neg]
      rw [cfg.αMax_eq_α₀_mul_zpow, hmul]
      rcases le_total (-(cfg.p : ℤ)) (stepSizeExp cfg succ k ω - (cfg.c : ℤ)) with hab | hba
      · rw [max_eq_right hab, min_eq_right]
        exact mul_le_mul_of_nonneg_left
          (zpow_le_zpow_right_of_le_one₀ cfg.hγ₁_pos cfg.hγ₁_lt_one.le hab) cfg.α₀_pos.le
      · rw [max_eq_left hba, min_eq_left]
        exact mul_le_mul_of_nonneg_left
          (zpow_le_zpow_right_of_le_one₀ cfg.hγ₁_pos cfg.hγ₁_lt_one.le hba) cfg.α₀_pos.le
    · rw [(hgen.hα_succ k ω).2 hs, ih, stepSizeExp_succ_of_not_succ hs,
        show cfg.γ₁ * (cfg.α₀ * cfg.γ₁ ^ stepSizeExp cfg succ k ω) =
          cfg.α₀ * (cfg.γ₁ ^ stepSizeExp cfg succ k ω * cfg.γ₁) by ring,
        ← zpow_add_one₀ hne]

/-- Every step-size iterate `α k ω` of `\label{alg:generic}` is strictly positive. -/
theorem IsGenericExecution.α_pos (hgen : IsGenericExecution cfg ℱ x s α succ) (k : ℕ) (ω : Ω) :
    0 < α k ω := by
  rw [hgen.α_eq_α₀_mul_zpow k ω]
  exact mul_pos cfg.α₀_pos (zpow_pos cfg.hγ₁_pos _)

/-- Every step-size iterate `α k ω` of `\label{alg:generic}` is bounded above by `cfg.αMax`. -/
theorem IsGenericExecution.α_le_αMax (hgen : IsGenericExecution cfg ℱ x s α succ)
    (k : ℕ) (ω : Ω) : α k ω ≤ cfg.αMax := by
  rw [hgen.α_eq_α₀_mul_zpow k ω, cfg.αMax_eq_α₀_mul_zpow]
  exact mul_le_mul_of_nonneg_left
    (zpow_le_zpow_right_of_le_one₀ cfg.hγ₁_pos cfg.hγ₁_lt_one.le
      (stepSizeExp_ge_neg_p cfg succ k ω))
    cfg.α₀_pos.le

end StepSizeInvariants

/-! ### 2. Threshold step-size bounds -/

private lemma min_ratio_pos {d : ℕ} (cfg : GenericAlgConfig d) {αLow : ℝ} (hαLow : 0 < αLow) :
    0 < min (αLow / cfg.α₀) (1 / cfg.γ₂) :=
  lt_min (div_pos hαLow cfg.α₀_pos) (div_pos one_pos cfg.γ₂_pos)

private lemma γ₁_pow_tauAlpha_le_min {d : ℕ} (cfg : GenericAlgConfig d) {αLow : ℝ}
    (hαLow : 0 < αLow) :
    cfg.γ₁ ^ tauAlpha cfg αLow ≤ min (αLow / cfg.α₀) (1 / cfg.γ₂) := by
  have hlog_neg : Real.log cfg.γ₁ < 0 := Real.log_neg cfg.hγ₁_pos cfg.hγ₁_lt_one
  have hceil :
      Real.log (min (αLow / cfg.α₀) (1 / cfg.γ₂)) / Real.log cfg.γ₁ ≤ (tauAlpha cfg αLow : ℝ) := by
    rw [tauAlpha_def]; exact Nat.le_ceil _
  have hlog_le :
      (tauAlpha cfg αLow : ℝ) * Real.log cfg.γ₁ ≤ Real.log (min (αLow / cfg.α₀) (1 / cfg.γ₂)) := by
    have hmul := mul_le_mul_of_nonpos_right hceil hlog_neg.le
    rwa [div_mul_cancel₀ _ hlog_neg.ne] at hmul
  rw [← Real.log_pow] at hlog_le
  exact (Real.log_le_log_iff (pow_pos cfg.hγ₁_pos _) (min_ratio_pos cfg hαLow)).mp hlog_le

/-- The threshold exponent `τ_α` satisfies `c ≤ τ_α` whenever `α_low > 0`. -/
theorem tauAlpha_ge_c {d : ℕ} (cfg : GenericAlgConfig d) {αLow : ℝ} (hαLow : 0 < αLow) :
    cfg.c ≤ tauAlpha cfg αLow := by
  have hlog_neg : Real.log cfg.γ₁ < 0 := Real.log_neg cfg.hγ₁_pos cfg.hγ₁_lt_one
  have hM_le : min (αLow / cfg.α₀) (1 / cfg.γ₂) ≤ cfg.γ₁ ^ cfg.c := by
    have h1 : 1 / cfg.γ₂ = cfg.γ₁ ^ cfg.c := by rw [GenericAlgConfig.γ₂_def, one_div_one_div]
    rw [← h1]; exact min_le_right _ _
  have hlog_le : Real.log (min (αLow / cfg.α₀) (1 / cfg.γ₂)) ≤ (cfg.c : ℝ) * Real.log cfg.γ₁ := by
    rw [← Real.log_pow]; exact Real.log_le_log (min_ratio_pos cfg hαLow) hM_le
  have hc_le_cast : (cfg.c : ℝ) ≤ (tauAlpha cfg αLow : ℝ) := by
    rw [tauAlpha_def]
    exact ((le_div_iff_of_neg hlog_neg).mpr hlog_le).trans (Nat.le_ceil _)
  exact Nat.cast_le.mp hc_le_cast

/-- The threshold exponent `τ_α` is positive (`1 ≤ τ_α`) whenever `α_low > 0`. -/
theorem tauAlpha_pos {d : ℕ} (cfg : GenericAlgConfig d) {αLow : ℝ} (hαLow : 0 < αLow) :
    1 ≤ tauAlpha cfg αLow :=
  cfg.hc_pos.trans (tauAlpha_ge_c cfg hαLow)

/-- The threshold step size `α_min = α₀ * γ₁ ^ τ_α` is strictly positive. -/
theorem alphaMin_pos {d : ℕ} (cfg : GenericAlgConfig d) (αLow : ℝ) : 0 < alphaMin cfg αLow := by
  rw [alphaMin_def]; exact mul_pos cfg.α₀_pos (pow_pos cfg.hγ₁_pos _)

/-- The threshold step size satisfies `α_min ≤ α_low` whenever `α_low > 0`. -/
theorem alphaMin_le_αLow {d : ℕ} (cfg : GenericAlgConfig d) {αLow : ℝ} (hαLow : 0 < αLow) :
    alphaMin cfg αLow ≤ αLow := by
  rw [alphaMin_def]
  calc
    cfg.α₀ * cfg.γ₁ ^ tauAlpha cfg αLow ≤ cfg.α₀ * (αLow / cfg.α₀) :=
      mul_le_mul_of_nonneg_left ((γ₁_pow_tauAlpha_le_min cfg hαLow).trans (min_le_left _ _))
        cfg.α₀_pos.le
    _ = αLow := mul_div_cancel₀ αLow cfg.α₀_pos.ne'

/-- The threshold step size satisfies `α_min ≤ α₀ / γ₂` whenever `α_low > 0`. -/
theorem alphaMin_le_α₀_div_γ₂ {d : ℕ} (cfg : GenericAlgConfig d) {αLow : ℝ} (hαLow : 0 < αLow) :
    alphaMin cfg αLow ≤ cfg.α₀ / cfg.γ₂ := by
  rw [alphaMin_def]
  calc
    cfg.α₀ * cfg.γ₁ ^ tauAlpha cfg αLow ≤ cfg.α₀ * (1 / cfg.γ₂) :=
      mul_le_mul_of_nonneg_left ((γ₁_pow_tauAlpha_le_min cfg hαLow).trans (min_le_right _ _))
        cfg.α₀_pos.le
    _ = cfg.α₀ / cfg.γ₂ := by rw [mul_one_div]

/-- Algebraic relation `α₀ * γ₁ ^ (c + τ_α) = γ₁ ^ c * α_min`. -/
theorem α₀_mul_γ₁_pow_c_add_tauAlpha_eq {d : ℕ} (cfg : GenericAlgConfig d) (αLow : ℝ) :
    cfg.α₀ * cfg.γ₁ ^ (cfg.c + tauAlpha cfg αLow) = cfg.γ₁ ^ cfg.c * alphaMin cfg αLow := by
  rw [alphaMin_def, pow_add]; ring

/-- Threshold step-size existence and success guarantee: under
`\label{AA3}` with `α_low > 0`, `τ_α = tauAlpha cfg αLow` and `α_min = alphaMin cfg αLow` satisfy
`1 ≤ τ_α`, `0 < α_min`, `α_min ≤ α_low`, `α_min ≤ α₀ / γ₂`, and every true iteration before
criticality with `α_k ≤ α_min` is successful. -/
theorem exists_tauAlpha_alphaMin {Ω : Type*} {d : ℕ} (cfg : GenericAlgConfig d)
    {crit : ℕ → Ω → ℝ} {isTrue succ : ℕ → Ω → Prop} {α : ℕ → Ω → ℝ} {ε αLow : ℝ}
    (hAA3 : SatisfiesSuccessBelowThreshold crit isTrue succ α ε αLow) :
    1 ≤ tauAlpha cfg αLow ∧
      0 < alphaMin cfg αLow ∧
      alphaMin cfg αLow ≤ αLow ∧
      alphaMin cfg αLow ≤ cfg.α₀ / cfg.γ₂ ∧
      ∀ k ω, isTrue k ω → BeforeCriticality crit ε k ω →
        α k ω ≤ alphaMin cfg αLow → succ k ω := by
  rw [satisfiesSuccessBelowThreshold_iff] at hAA3
  exact ⟨tauAlpha_pos cfg hAA3.1, alphaMin_pos cfg αLow, alphaMin_le_αLow cfg hAA3.1,
    alphaMin_le_α₀_div_γ₂ cfg hAA3.1,
    fun k ω htrue hbef hα ↦ hAA3.2 k ω htrue hbef (hα.trans (alphaMin_le_αLow cfg hAA3.1))⟩

/-! ### 3. Rate-prefactor feasibility and threshold inequalities (`main.tex:334-336`) -/

/-- For every positive integer `c ≥ 1`, `c / (c + 1)² ∈ (0, 1 / 4]` (`main.tex:335`). -/
theorem div_add_one_sq_mem_Ioc {c : ℕ} (hc : 1 ≤ c) :
    (0 : ℝ) < (c : ℝ) / ((c : ℝ) + 1) ^ 2 ∧ (c : ℝ) / ((c : ℝ) + 1) ^ 2 ≤ 1 / 4 := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hden_pos : (0 : ℝ) < ((c : ℝ) + 1) ^ 2 := by positivity
  refine ⟨div_pos hc_pos hden_pos, ?_⟩
  rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4)]
  nlinarith [sq_nonneg ((c : ℝ) - 1)]

/-- Any failure probability `δ_S` satisfying `δ_S < c / (c + 1)²` for some `c ≥ 1` necessarily
satisfies `δ_S < 1 / 4` (`main.tex:335`). -/
theorem δS_lt_one_fourth_of_lt_div_add_one_sq {c : ℕ} {δS : ℝ} (hc : 1 ≤ c)
    (hδS : δS < (c : ℝ) / ((c : ℝ) + 1) ^ 2) : δS < 1 / 4 :=
  lt_of_lt_of_le hδS (div_add_one_sq_mem_Ioc hc).2

/-- Positivity characterization of `g(δ_S, δ₁)`. -/
theorem iterationPrefactor_pos_iff {c : ℕ} {δS δ₁ : ℝ} :
    0 < iterationPrefactor c δS δ₁ ↔
      0 < (1 - δS) * (1 - δ₁) - 1 + (c : ℝ) / ((c : ℝ) + 1) ^ 2 := by
  rw [iterationPrefactor_def, inv_pos]

/-- If `δ_S < 1`, `0 < δ₁`, and `g(δ_S, δ₁) > 0`, then `δ_S < c / (c + 1)²`
(`\label{eqn::deltaSConditionThmTwo}`, `main.tex:335`). -/
theorem δS_lt_div_add_one_sq_of_iterationPrefactor_pos {c : ℕ} {δS δ₁ : ℝ}
    (hδS : δS < 1) (hδ₁ : 0 < δ₁) (hg : 0 < iterationPrefactor c δS δ₁) :
    δS < (c : ℝ) / ((c : ℝ) + 1) ^ 2 := by
  rw [iterationPrefactor_pos_iff] at hg; nlinarith

/-- For `δ_S < 1`, there exists `δ₁ ∈ (0, 1)` making `g(δ_S, δ₁) > 0` if and only if
`δ_S < c / (c + 1)²`. -/
theorem exists_δ₁_iterationPrefactor_pos_iff {c : ℕ} {δS : ℝ} (hδS1 : δS < 1) :
    (∃ δ₁ ∈ Set.Ioo (0 : ℝ) 1, 0 < iterationPrefactor c δS δ₁) ↔
      δS < (c : ℝ) / ((c : ℝ) + 1) ^ 2 := by
  constructor
  · rintro ⟨δ₁, hδ₁, hg⟩
    exact δS_lt_div_add_one_sq_of_iterationPrefactor_pos hδS1 hδ₁.1 hg
  · intro hδS
    set gap : ℝ := (c : ℝ) / ((c : ℝ) + 1) ^ 2 - δS
    have hgap : 0 < gap := sub_pos.mpr hδS
    have h1s : 0 < 1 - δS := sub_pos.mpr hδS1
    set δ₁ : ℝ := min (1 / 2 : ℝ) (gap / (2 * (1 - δS)))
    refine ⟨δ₁, ⟨lt_min (by norm_num) (div_pos hgap (by positivity)),
      (min_le_left _ _).trans_lt (by norm_num)⟩, ?_⟩
    rw [iterationPrefactor_pos_iff]
    have hprod : (1 - δS) * δ₁ ≤ gap / 2 := calc
      (1 - δS) * δ₁ ≤ (1 - δS) * (gap / (2 * (1 - δS))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) h1s.le
      _ = gap / 2 := by field_simp [h1s.ne']
    linarith

/-! ### 4. Piecewise-linear Lyapunov potential on the step-size exponent grid -/

private def rawLyapunovPot (c τ : ℕ) (b : ℤ) : ℝ :=
  if b ≤ (τ : ℤ) then (c : ℝ) * ((τ : ℝ) - (b : ℝ)) else (b : ℝ) - (τ : ℝ)

private def lyapunovPot (c τ : ℕ) (b : ℤ) : ℝ :=
  rawLyapunovPot c τ b / ((c : ℝ) + 1) ^ 2

private lemma rawLyapunovPot_nonneg (c τ : ℕ) (b : ℤ) : 0 ≤ rawLyapunovPot c τ b := by
  unfold rawLyapunovPot
  split_ifs with h
  · have hb : (b : ℝ) ≤ (τ : ℝ) := by exact_mod_cast h
    have hc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    nlinarith
  · have hb : (τ : ℝ) < (b : ℝ) := by exact_mod_cast (Int.not_le.mp h)
    linarith

private lemma lyapunovPot_nonneg (c τ : ℕ) (b : ℤ) : 0 ≤ lyapunovPot c τ b :=
  div_nonneg (rawLyapunovPot_nonneg c τ b) (sq_nonneg _)

private lemma lyapunovPot_zero (c τ : ℕ) :
    lyapunovPot c τ 0 = (c : ℝ) * (τ : ℝ) / ((c : ℝ) + 1) ^ 2 := by
  unfold lyapunovPot rawLyapunovPot
  simp [Int.natCast_nonneg τ]

private lemma rawLyapunovPot_add_one_of_lt (c τ : ℕ) {b : ℤ} (hb : b < (τ : ℤ)) :
    rawLyapunovPot c τ (b + 1) - rawLyapunovPot c τ b = -(c : ℝ) := by
  unfold rawLyapunovPot
  have h1 : b + 1 ≤ (τ : ℤ) := by omega
  have h2 : b ≤ (τ : ℤ) := by omega
  simp only [h1, h2, ↓reduceIte, Int.cast_add, Int.cast_one]
  ring

private lemma rawLyapunovPot_add_one_le_sq {c : ℕ} (hc : 1 ≤ c) (τ : ℕ) (b : ℤ) :
    rawLyapunovPot c τ (b + 1) - rawLyapunovPot c τ b ≤ (c : ℝ) ^ 2 := by
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  by_cases hlt : b < (τ : ℤ)
  · rw [rawLyapunovPot_add_one_of_lt c τ hlt]; nlinarith
  · unfold rawLyapunovPot
    have hnot : ¬ (b + 1 ≤ (τ : ℤ)) := by omega
    by_cases hle : b ≤ (τ : ℤ)
    · have heq : b = (τ : ℤ) := by omega
      subst heq
      simp only [hnot, le_refl, ↓reduceIte, Int.cast_add, Int.cast_one, Int.cast_natCast]
      nlinarith
    · simp only [hnot, hle, ↓reduceIte, Int.cast_add, Int.cast_one]
      nlinarith

private lemma rawLyapunovPot_max_sub_of_gt {c p : ℕ} (hp : 1 ≤ p) (τ : ℕ) {b : ℤ}
    (hb : (τ : ℤ) + (c : ℤ) < b) :
    rawLyapunovPot c τ (max (-(p : ℤ)) (b - (c : ℤ))) - rawLyapunovPot c τ b = -(c : ℝ) := by
  rw [max_eq_right (by omega : -(p : ℤ) ≤ b - (c : ℤ))]
  unfold rawLyapunovPot
  have h1 : ¬ (b - (c : ℤ) ≤ (τ : ℤ)) := by omega
  have h2 : ¬ (b ≤ (τ : ℤ)) := by omega
  simp only [h1, h2, ↓reduceIte, Int.cast_sub, Int.cast_natCast]
  ring

private lemma rawLyapunovPot_max_sub_le_sq {c p : ℕ} (hp : 1 ≤ p) (τ : ℕ) (b : ℤ) :
    rawLyapunovPot c τ (max (-(p : ℤ)) (b - (c : ℤ))) - rawLyapunovPot c τ b ≤ (c : ℝ) ^ 2 := by
  set b' : ℤ := max (-(p : ℤ)) (b - (c : ℤ))
  have hb'_geR : (b : ℝ) - (c : ℝ) ≤ (b' : ℝ) := by exact_mod_cast (le_max_right (-(p : ℤ)) _)
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  by_cases hgt : (τ : ℤ) < b'
  · have hb'_eq : b' = b - (c : ℤ) := max_eq_right (by
      rcases max_choice (-(p : ℤ)) (b - (c : ℤ)) with h | h <;> omega)
    rw [rawLyapunovPot_max_sub_of_gt hp τ (by omega : (τ : ℤ) + (c : ℤ) < b)]
    nlinarith
  · have hb'_le : b' ≤ (τ : ℤ) := Int.not_lt.mp hgt
    unfold rawLyapunovPot
    simp only [hb'_le, ↓reduceIte]
    split_ifs with hb_le
    · nlinarith
    · have hτb : (τ : ℝ) < (b : ℝ) := by exact_mod_cast (Int.not_le.mp hb_le)
      nlinarith

private def adjustedIndicator {Ω : Type*} (isTrue exc : ℕ → Ω → Prop) (k : ℕ) (ω : Ω) : ℝ :=
  {ω | exc k ω}.indicator (fun _ ↦ (1 : ℝ)) ω +
    {ω | exc k ω}ᶜ.indicator (trueIndicator isTrue k) ω

private lemma adjustedIndicator_of_exc {Ω : Type*} {isTrue exc : ℕ → Ω → Prop} {k : ℕ} {ω : Ω}
    (h : exc k ω) : adjustedIndicator isTrue exc k ω = 1 := by
  unfold adjustedIndicator
  have hnm : ω ∉ {ω | exc k ω}ᶜ := by simp [h]
  rw [Set.indicator_of_mem (s := {ω | exc k ω}) h, Set.indicator_of_notMem hnm, add_zero]

private lemma adjustedIndicator_of_not_exc {Ω : Type*} {isTrue exc : ℕ → Ω → Prop} {k : ℕ} {ω : Ω}
    (h : ¬ exc k ω) : adjustedIndicator isTrue exc k ω = trueIndicator isTrue k ω := by
  unfold adjustedIndicator
  rw [Set.indicator_of_notMem (s := {ω | exc k ω}) h,
    Set.indicator_of_mem (s := {ω | exc k ω}ᶜ) h, zero_add]

private lemma trueIndicator_eq_indicator {Ω : Type*} (isTrue : ℕ → Ω → Prop) (k : ℕ) :
    trueIndicator isTrue k = {ω | isTrue k ω}.indicator (fun _ ↦ (1 : ℝ)) := by
  funext ω
  by_cases h : isTrue k ω
  · rw [trueIndicator_of_true h, Set.indicator_of_mem h]
  · rw [trueIndicator_of_false h, Set.indicator_of_notMem h]

private lemma trueIndicator_mem_Icc {Ω : Type*} (isTrue : ℕ → Ω → Prop) (k : ℕ) (ω : Ω) :
    trueIndicator isTrue k ω ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : isTrue k ω <;> simp [h]

private lemma adjustedIndicator_mem_Icc {Ω : Type*} (isTrue exc : ℕ → Ω → Prop) (k : ℕ) (ω : Ω) :
    adjustedIndicator isTrue exc k ω ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : exc k ω
  · simp [adjustedIndicator_of_exc h]
  · rw [adjustedIndicator_of_not_exc h]; exact trueIndicator_mem_Icc isTrue k ω

private def bigGoodIndicator {Ω : Type*} {d : ℕ} (cfg : GenericAlgConfig d)
    (isTrue succ exc : ℕ → Ω → Prop) (αLow : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  {ω | ¬ exc k ω ∧ isTrue k ω ∧ succ k ω ∧
    stepSizeExp cfg succ k ω ≤ (cfg.c : ℤ) + (tauAlpha cfg αLow : ℤ)}.indicator (fun _ ↦ (1 : ℝ)) ω

section LyapunovAnalysis

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {cfg : GenericAlgConfig d}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar : ℝ} {ℱ : ℕ → MeasurableSpace Ω}
  {x s : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℕ → Ω → ℝ} {crit : ℕ → Ω → ℝ}
  {isTrue succ exc : ℕ → Ω → Prop} {h : ℝ → ℝ → ℝ} {ε δS δ₁ αLow : ℝ} {N B : ℕ}

private lemma one_step_lyapunov_ineq (hgen : IsGenericExecution cfg ℱ x s α succ)
    (hAA3 : SatisfiesSuccessBelowThreshold crit isTrue succ α ε αLow)
    {k : ℕ} {ω : Ω} (hbef : BeforeCriticality crit ε k ω) :
    adjustedIndicator isTrue exc k ω - (1 - (cfg.c : ℝ) / ((cfg.c : ℝ) + 1) ^ 2) ≤
      bigGoodIndicator cfg isTrue succ exc αLow k ω +
        {ω | exc k ω}.indicator (fun _ ↦ (cfg.c : ℝ) / ((cfg.c : ℝ) + 1)) ω +
        (lyapunovPot cfg.c (tauAlpha cfg αLow) (stepSizeExp cfg succ k ω) -
          lyapunovPot cfg.c (tauAlpha cfg αLow) (stepSizeExp cfg succ (k + 1) ω)) := by
  set τ : ℕ := tauAlpha cfg αLow
  set cR : ℝ := (cfg.c : ℝ)
  set D : ℝ := (cR + 1) ^ 2
  set b : ℤ := stepSizeExp cfg succ k ω
  set b' : ℤ := stepSizeExp cfg succ (k + 1) ω
  have hD_pos : 0 < D := by positivity
  have hc0 : (0 : ℝ) ≤ cR := Nat.cast_nonneg cfg.c
  have hstep_raw : rawLyapunovPot cfg.c τ b' - rawLyapunovPot cfg.c τ b ≤ cR ^ 2 := by
    by_cases hs : succ k ω
    · rw [show b' = max (-(cfg.p : ℤ)) (b - (cfg.c : ℤ)) from stepSizeExp_succ_of_succ hs]
      exact rawLyapunovPot_max_sub_le_sq cfg.hp_pos τ b
    · rw [show b' = b + 1 from stepSizeExp_succ_of_not_succ hs]
      exact rawLyapunovPot_add_one_le_sq cfg.hc_pos τ b
  have hstep_pot : lyapunovPot cfg.c τ b' - lyapunovPot cfg.c τ b ≤ cR ^ 2 / D := by
    unfold lyapunovPot; rw [← sub_div]; exact div_le_div_of_nonneg_right hstep_raw hD_pos.le
  have hsub : cR ^ 2 / D ≤ 1 - cR / D := by
    have h2 : cR ^ 2 / D ≤ (D - cR) / D :=
      div_le_div_of_nonneg_right (by dsimp only [D]; nlinarith) hD_pos.le
    rwa [sub_div, div_self hD_pos.ne'] at h2
  have hq_sub : cR / D + cR ^ 2 / D = cR / (cR + 1) := by dsimp only [D]; field_simp; ring
  by_cases hexc : exc k ω
  · have hbg : bigGoodIndicator cfg isTrue succ exc αLow k ω = 0 := by
      unfold bigGoodIndicator; simp [hexc]
    rw [adjustedIndicator_of_exc hexc, hbg, Set.indicator_of_mem (s := {ω | exc k ω}) hexc]
    linarith
  · rw [adjustedIndicator_of_not_exc hexc, Set.indicator_of_notMem (s := {ω | exc k ω}) hexc]
    by_cases htrue : isTrue k ω
    · rw [trueIndicator_of_true htrue]
      by_cases hs : succ k ω
      · by_cases hble : b ≤ (cfg.c : ℤ) + (τ : ℤ)
        · have hbg : bigGoodIndicator cfg isTrue succ exc αLow k ω = 1 := by
            unfold bigGoodIndicator; simp [hexc, htrue, hs, hble, b, τ]
          rw [hbg]; linarith
        · have hbg : bigGoodIndicator cfg isTrue succ exc αLow k ω = 0 := by
            unfold bigGoodIndicator; simp [hble, b, τ]
          have hdiff_raw : rawLyapunovPot cfg.c τ b' - rawLyapunovPot cfg.c τ b = -cR := by
            rw [show b' = max (-(cfg.p : ℤ)) (b - (cfg.c : ℤ)) from stepSizeExp_succ_of_succ hs]
            exact rawLyapunovPot_max_sub_of_gt cfg.hp_pos τ (by omega)
          have hdiff_pot : lyapunovPot cfg.c τ b' - lyapunovPot cfg.c τ b = -(cR / D) := by
            unfold lyapunovPot; rw [← sub_div, hdiff_raw, neg_div]
          rw [hbg]; linarith
      · have hbg : bigGoodIndicator cfg isTrue succ exc αLow k ω = 0 := by
          unfold bigGoodIndicator; simp [hs]
        have hlt : b < (τ : ℤ) := by
          by_contra hge
          have hα_le : α k ω ≤ alphaMin cfg αLow := by
            rw [hgen.α_eq_α₀_mul_zpow k ω, alphaMin_def, ← zpow_natCast cfg.γ₁ τ]
            exact mul_le_mul_of_nonneg_left
              (zpow_le_zpow_right_of_le_one₀ cfg.hγ₁_pos cfg.hγ₁_lt_one.le (Int.not_lt.mp hge))
              cfg.α₀_pos.le
          exact hs ((exists_tauAlpha_alphaMin cfg hAA3).2.2.2.2 k ω htrue hbef hα_le)
        have hdiff_raw : rawLyapunovPot cfg.c τ b' - rawLyapunovPot cfg.c τ b = -cR := by
          rw [show b' = b + 1 from stepSizeExp_succ_of_not_succ hs]
          exact rawLyapunovPot_add_one_of_lt cfg.c τ hlt
        have hdiff_pot : lyapunovPot cfg.c τ b' - lyapunovPot cfg.c τ b = -(cR / D) := by
          unfold lyapunovPot; rw [← sub_div, hdiff_raw, neg_div]
        rw [hbg]; linarith
    · have hbg : bigGoodIndicator cfg isTrue succ exc αLow k ω = 0 := by
        unfold bigGoodIndicator; simp [htrue]
      rw [trueIndicator_of_false htrue, hbg]; linarith

private lemma sum_bigGoodIndicator_le (hgen : IsGenericExecution cfg ℱ x s α succ)
    (hfStar : ∀ y, fStar ≤ f y) (hε : 0 < ε)
    (hAA4 : SatisfiesModelDecrease f crit isTrue succ x s α h ε)
    (hAA5 : SatisfiesMonotoneObjective f x) {ω : Ω} (hbef : BeforeCriticality crit ε N ω) :
    ∑ k ∈ Finset.range N, bigGoodIndicator cfg isTrue succ exc αLow k ω ≤
      (f cfg.x₀ - fStar) / h ε (cfg.α₀ * cfg.γ₁ ^ (cfg.c + tauAlpha cfg αLow)) := by
  rw [satisfiesModelDecrease_iff] at hAA4
  rw [satisfiesMonotoneObjective_iff] at hAA5
  set αThresh : ℝ := cfg.α₀ * cfg.γ₁ ^ (cfg.c + tauAlpha cfg αLow)
  have hαThresh_pos : 0 < αThresh := mul_pos cfg.α₀_pos (pow_pos cfg.hγ₁_pos _)
  have hh_pos : 0 < h ε αThresh := hAA4.2.2.1 ε αThresh hε hαThresh_pos
  rw [le_div_iff₀ hh_pos, mul_comm, Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range N,
      h ε αThresh * bigGoodIndicator cfg isTrue succ exc αLow k ω ≤
        f (x k ω) - f (x (k + 1) ω) := by
    intro k hk
    have hbef_k : BeforeCriticality crit ε k ω := by
      rw [beforeCriticality_iff] at hbef ⊢
      exact fun j hj ↦ hbef j (hj.trans (Finset.mem_range.mp hk).le)
    by_cases hcond : ¬ exc k ω ∧ isTrue k ω ∧ succ k ω ∧
        stepSizeExp cfg succ k ω ≤ (cfg.c : ℤ) + (tauAlpha cfg αLow : ℤ)
    · have hbg : bigGoodIndicator cfg isTrue succ exc αLow k ω = 1 := by
        unfold bigGoodIndicator; simp [hcond]
      rw [hbg, mul_one, (hgen.hx_succ k ω).1 hcond.2.2.1]
      have hα_ge : αThresh ≤ α k ω := by
        rw [hgen.α_eq_α₀_mul_zpow k ω]
        have hzle : cfg.γ₁ ^ (cfg.c + tauAlpha cfg αLow) ≤ cfg.γ₁ ^ stepSizeExp cfg succ k ω := by
          rw [← zpow_natCast, Nat.cast_add]
          exact zpow_le_zpow_right_of_le_one₀ cfg.hγ₁_pos cfg.hγ₁_lt_one.le hcond.2.2.2
        exact mul_le_mul_of_nonneg_left hzle cfg.α₀_pos.le
      exact (hAA4.2.1 ε ε αThresh (α k ω) hε le_rfl hαThresh_pos hα_ge).trans
        (hAA4.2.2.2 k ω hcond.2.1 hcond.2.2.1 hbef_k)
    · have hbg : bigGoodIndicator cfg isTrue succ exc αLow k ω = 0 := by
        unfold bigGoodIndicator; simp [hcond]
      rw [hbg, mul_zero]; linarith [hAA5 k ω]
  calc
    ∑ k ∈ Finset.range N, h ε αThresh * bigGoodIndicator cfg isTrue succ exc αLow k ω
      ≤ ∑ k ∈ Finset.range N, (f (x k ω) - f (x (k + 1) ω)) := Finset.sum_le_sum hterm
    _ = f (x 0 ω) - f (x N ω) := Finset.sum_range_sub' (fun k ↦ f (x k ω)) N
    _ ≤ f cfg.x₀ - fStar := by rw [hgen.hx_zero ω]; linarith [hfStar (x N ω)]

private lemma sum_adjustedIndicator_le_of_beforeCriticality
    (hgen : IsGenericExecution cfg ℱ x s α succ) (hfStar : ∀ y, fStar ≤ f y) (hε : 0 < ε)
    (hAA3 : SatisfiesSuccessBelowThreshold crit isTrue succ α ε αLow)
    (hAA4 : SatisfiesModelDecrease f crit isTrue succ x s α h ε)
    (hAA5 : SatisfiesMonotoneObjective f x) (hg_pos : 0 < iterationPrefactor cfg.c δS δ₁)
    (hN : iterationPrefactor cfg.c δS δ₁ *
      ((f cfg.x₀ - fStar) / h ε (cfg.α₀ * cfg.γ₁ ^ (cfg.c + tauAlpha cfg αLow)) +
        ((tauAlpha cfg αLow : ℝ) + (cfg.c : ℝ) * (B : ℝ)) / (1 + (cfg.c : ℝ))) ≤ (N : ℝ))
    {ω : Ω} (hbef : BeforeCriticality crit ε N ω)
    (hcard : Set.ncard {k : ℕ | k < N ∧ exc k ω} ≤ B) :
    ∑ k ∈ Finset.range N, adjustedIndicator isTrue exc k ω ≤
      (1 - δS) * (1 - δ₁) * (N : ℝ) := by
  classical
  set τ : ℕ := tauAlpha cfg αLow
  set cR : ℝ := (cfg.c : ℝ)
  set q : ℝ := 1 - cR / (cR + 1) ^ 2
  have hsum_step :
      ∑ k ∈ Finset.range N, (adjustedIndicator isTrue exc k ω - q) ≤
        ∑ k ∈ Finset.range N,
          (bigGoodIndicator cfg isTrue succ exc αLow k ω +
            {ω | exc k ω}.indicator (fun _ ↦ cR / (cR + 1)) ω +
            (lyapunovPot cfg.c τ (stepSizeExp cfg succ k ω) -
              lyapunovPot cfg.c τ (stepSizeExp cfg succ (k + 1) ω))) := by
    refine Finset.sum_le_sum fun k hk ↦ one_step_lyapunov_ineq hgen hAA3 ?_
    rw [beforeCriticality_iff] at hbef ⊢
    exact fun j hj ↦ hbef j (hj.trans (Finset.mem_range.mp hk).le)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_range_sub' (fun k ↦ lyapunovPot cfg.c τ (stepSizeExp cfg succ k ω)) N,
    stepSizeExp_zero, lyapunovPot_zero] at hsum_step
  have hbg_le := sum_bigGoodIndicator_le (exc := exc) (αLow := αLow) hgen hfStar hε hAA4 hAA5 hbef
  have hexc_sum :
      ∑ k ∈ Finset.range N, {ω | exc k ω}.indicator (fun _ ↦ cR / (cR + 1)) ω ≤
        (B : ℝ) * (cR / (cR + 1)) := by
    have hfilt :
        ∑ k ∈ Finset.range N, {ω | exc k ω}.indicator (fun _ ↦ cR / (cR + 1)) ω =
          (((Finset.range N).filter (fun k ↦ exc k ω)).card : ℝ) * (cR / (cR + 1)) := by
      have hterm : ∀ k, {ω | exc k ω}.indicator (fun _ ↦ cR / (cR + 1)) ω =
          if exc k ω then cR / (cR + 1) else 0 := fun k ↦ by by_cases hk : exc k ω <;> simp [hk]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [hfilt]
    have hcard_fin : ((Finset.range N).filter (fun k ↦ exc k ω)).card ≤ B := by
      have hset : (((Finset.range N).filter (fun k ↦ exc k ω) : Finset ℕ) : Set ℕ) =
          {k : ℕ | k < N ∧ exc k ω} := by ext k; simp
      rw [← Set.ncard_coe_finset, hset]; exact hcard
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_fin) (by positivity)
  have hpot_le :
      cR * (τ : ℝ) / (cR + 1) ^ 2 - lyapunovPot cfg.c τ (stepSizeExp cfg succ N ω) ≤
        (τ : ℝ) / (1 + cR) := by
    have hfrac : cR * (τ : ℝ) / (cR + 1) ^ 2 ≤ (τ : ℝ) / (1 + cR) := by
      rw [div_le_div_iff₀ (by positivity : 0 < (cR + 1) ^ 2) (by positivity : 0 < 1 + cR)]
      nlinarith [Nat.cast_nonneg (α := ℝ) τ, Nat.cast_nonneg (α := ℝ) cfg.c]
    linarith [lyapunovPot_nonneg cfg.c τ (stepSizeExp cfg succ N ω)]
  have hdenom_pos : 0 < (1 - δS) * (1 - δ₁) - q := by
    have hg' := iterationPrefactor_pos_iff.mp hg_pos; dsimp only [q, cR]; linarith
  have hN_mul :
      (f cfg.x₀ - fStar) / h ε (cfg.α₀ * cfg.γ₁ ^ (cfg.c + τ)) +
          ((τ : ℝ) + cR * (B : ℝ)) / (1 + cR) ≤
        ((1 - δS) * (1 - δ₁) - q) * (N : ℝ) := by
    have hinv : iterationPrefactor cfg.c δS δ₁ = ((1 - δS) * (1 - δ₁) - q)⁻¹ := by
      rw [iterationPrefactor_def]; congr 1; dsimp only [q, cR]; ring
    rw [hinv] at hN
    have hmul := mul_le_mul_of_nonneg_left hN hdenom_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hdenom_pos.ne', one_mul] at hmul
  have hcomb :
      (B : ℝ) * (cR / (cR + 1)) + (τ : ℝ) / (1 + cR) = ((τ : ℝ) + cR * (B : ℝ)) / (1 + cR) := by
    field_simp [(by positivity : (1 + cR : ℝ) ≠ 0), (by positivity : (cR + 1 : ℝ) ≠ 0)]; ring
  linarith

end LyapunovAnalysis

/-! ### 5. High-probability iteration complexity (`\label{thm2}` and dynamic extensions) -/

private lemma stronglyMeasurable_adjustedIndicator {Ω : Type*} {ℱ : ℕ → MeasurableSpace Ω}
    {isTrue exc : ℕ → Ω → Prop} (hℱ_mono : ∀ k, ℱ k ≤ ℱ (k + 1))
    (hisTrue_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | isTrue k ω})
    (hexc_meas : ∀ k, MeasurableSet[ℱ k] {ω | exc k ω}) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (adjustedIndicator isTrue exc k) := by
  unfold adjustedIndicator
  have hE : MeasurableSet[ℱ (k + 1)] {ω | exc k ω} := hℱ_mono k _ (hexc_meas k)
  have hT : StronglyMeasurable[ℱ (k + 1)] (trueIndicator isTrue k) := by
    rw [trueIndicator_eq_indicator]; exact stronglyMeasurable_const.indicator (hisTrue_meas k)
  exact (stronglyMeasurable_const.indicator hE).add (hT.indicator hE.compl)

private lemma condExp_adjustedIndicator_ge {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω} {isTrue exc : ℕ → Ω → Prop} {δS : ℝ}
    (hℱ_le : ∀ k, ℱ k ≤ mΩ) (hδS_nonneg : 0 ≤ δS)
    (hisTrue_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | isTrue k ω})
    (hexc_meas : ∀ k, MeasurableSet[ℱ k] {ω | exc k ω}) {k : ℕ}
    (hcond : ∀ᵐ ω ∂P, ¬ exc k ω → 1 - δS ≤ P[trueIndicator isTrue k | ℱ k] ω) :
    ∀ᵐ ω ∂P, 1 - δS ≤ P[adjustedIndicator isTrue exc k | ℱ k] ω := by
  set E : Set Ω := {ω | exc k ω}
  have hE : MeasurableSet[ℱ k] E := hexc_meas k
  have hE_mΩ : MeasurableSet E := hℱ_le k _ hE
  have hT_sm : StronglyMeasurable[ℱ (k + 1)] (trueIndicator isTrue k) := by
    rw [trueIndicator_eq_indicator]; exact stronglyMeasurable_const.indicator (hisTrue_meas k)
  have hT_int : Integrable (trueIndicator isTrue k) P :=
    Integrable.of_mem_Icc 0 1 (hT_sm.mono (hℱ_le (k + 1))).measurable.aemeasurable
      (Eventually.of_forall (trueIndicator_mem_Icc isTrue k))
  have hadd : P[adjustedIndicator isTrue exc k | ℱ k] =ᵐ[P]
      P[E.indicator (fun _ ↦ (1 : ℝ)) | ℱ k] + P[Eᶜ.indicator (trueIndicator isTrue k) | ℱ k] :=
    condExp_add ((integrable_const (1 : ℝ)).indicator hE_mΩ) (hT_int.indicator hE_mΩ.compl) (ℱ k)
  have hc1 : P[E.indicator (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[P] E.indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [condExp_indicator (integrable_const (1 : ℝ)) hE] with ω hω
    rw [hω, condExp_const (hℱ_le k) (1 : ℝ)]
  have hc2 : P[Eᶜ.indicator (trueIndicator isTrue k) | ℱ k] =ᵐ[P]
      Eᶜ.indicator (P[trueIndicator isTrue k | ℱ k]) :=
    condExp_indicator hT_int hE.compl
  filter_upwards [hadd, hc1, hc2, hcond] with ω hω_add hω_c1 hω_c2 hω_cond
  rw [hω_add, Pi.add_apply, hω_c1, hω_c2]
  by_cases hω : ω ∈ E
  · have hnm : ω ∉ Eᶜ := by simp [hω]
    rw [Set.indicator_of_mem hω, Set.indicator_of_notMem hnm, add_zero]; linarith
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_mem (show ω ∈ Eᶜ from hω), zero_add]
    exact hω_cond hω

private lemma one_sub_measureReal_compl_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Set Ω) : 1 - P.real sᶜ ≤ P.real s := by
  have h1 : (1 : ℝ) ≤ P.real s + P.real sᶜ := by
    have hle : P Set.univ ≤ P s + P sᶜ := by
      simpa [Set.union_compl_self] using measure_union_le (μ := P) s sᶜ
    have htoReal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top P s, measure_ne_top P sᶜ⟩) hle
    simpa [Measure.real, ENNReal.toReal_add (measure_ne_top P s) (measure_ne_top P sᶜ)]
      using htoReal
  linarith

section HighProbBounds

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {d : ℕ} {cfg : GenericAlgConfig d} {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar : ℝ}
  {ℱ : ℕ → MeasurableSpace Ω} {x s : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {α crit : ℕ → Ω → ℝ} {isTrue succ exc : ℕ → Ω → Prop}
  {h : ℝ → ℝ → ℝ} {ε δS δ₁ αLow : ℝ} {N B : ℕ}

/-- Generalized high-probability iteration-complexity bound for `\label{alg:generic}` allowing up
to `B` `ℱ_k`-predictable exceptional iterations on which the conditional true-iteration probability
bound `\label{AA2}` may fail. When `N ≥ g(δ_S, δ₁) * ((f(x₀) - f*) / h(ε, α₀ γ₁^{c + τ_α}) +
(τ_α + c B) / (1 + c))`, criticality is reached within `N` iterations with probability at least
`1 - exp (-(δ₁² / 2) * (1 - δ_S) * N)`. -/
theorem measureReal_reachesCriticalityBy_with_predictable_exceptions
    (hgen : IsGenericExecution cfg ℱ x s α succ) (hfStar : ∀ y, fStar ≤ f y) (hε : 0 < ε)
    (hδS_pos : 0 < δS) (hδS_lt : δS < 1)
    (hisTrue_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | isTrue k ω})
    (hexc_meas : ∀ k, MeasurableSet[ℱ k] {ω | exc k ω})
    (hcond : ∀ k < N, ∀ᵐ ω ∂P, ¬ exc k ω → 1 - δS ≤ P[trueIndicator isTrue k | ℱ k] ω)
    (hB : ∀ᵐ ω ∂P, BeforeCriticality crit ε N ω → Set.ncard {k : ℕ | k < N ∧ exc k ω} ≤ B)
    (hAA3 : SatisfiesSuccessBelowThreshold crit isTrue succ α ε αLow)
    (hAA4 : SatisfiesModelDecrease f crit isTrue succ x s α h ε)
    (hAA5 : SatisfiesMonotoneObjective f x) (hδ₁_pos : 0 < δ₁)
    (hg_pos : 0 < iterationPrefactor cfg.c δS δ₁)
    (hN : iterationPrefactor cfg.c δS δ₁ *
      ((f cfg.x₀ - fStar) / h ε (cfg.α₀ * cfg.γ₁ ^ (cfg.c + tauAlpha cfg αLow)) +
        ((tauAlpha cfg αLow : ℝ) + (cfg.c : ℝ) * (B : ℝ)) / (1 + (cfg.c : ℝ))) ≤ (N : ℝ)) :
    1 - Real.exp (-(δ₁ ^ 2 / 2) * (1 - δS) * (N : ℝ)) ≤
      P.real {ω | ReachesCriticalityBy crit ε N ω} := by
  set p : ℝ := 1 - δS
  set εc : ℝ := δ₁ * (1 - δS)
  have hp0 : 0 < p := sub_pos.mpr hδS_lt
  have hsub_ae :
      ({ω | ReachesCriticalityBy crit ε N ω}ᶜ : Set Ω) ≤ᵐ[P]
        {ω | ∑ k ∈ Finset.range N, adjustedIndicator isTrue exc k ω ≤ (p - εc) * (N : ℝ)} := by
    filter_upwards [hB] with ω hω hnot
    have hbef : BeforeCriticality crit ε N ω :=
      not_reachesCriticalityBy_iff_beforeCriticality.mp hnot
    have hpe : (p - εc) * (N : ℝ) = (1 - δS) * (1 - δ₁) * (N : ℝ) := by dsimp only [p, εc]; ring
    rw [hpe]
    exact sum_adjustedIndicator_le_of_beforeCriticality hgen hfStar hε hAA3 hAA4 hAA5 hg_pos hN
      hbef (hω hbef)
  have hchernoff := measureReal_sum_range_le_le_exp_of_le_condExp (P := P)
    hgen.hℱ_mono hgen.hℱ_le
    (stronglyMeasurable_adjustedIndicator hgen.hℱ_mono hisTrue_meas hexc_meas)
    (fun k ↦ Eventually.of_forall (adjustedIndicator_mem_Icc isTrue exc k))
    hp0 (by linarith) (mul_nonneg hδ₁_pos.le hp0.le) N
    (fun k hk ↦ condExp_adjustedIndicator_ge hgen.hℱ_le hδS_pos.le hisTrue_meas hexc_meas
      (hcond k hk))
  have hexp_eq : -(N : ℝ) * εc ^ 2 / (2 * p) = -(δ₁ ^ 2 / 2) * (1 - δS) * (N : ℝ) := by
    dsimp only [p, εc]; field_simp [hp0.ne']
  rw [hexp_eq] at hchernoff
  have hcompl_le :
      P.real ({ω | ReachesCriticalityBy crit ε N ω}ᶜ) ≤
        Real.exp (-(δ₁ ^ 2 / 2) * (1 - δS) * (N : ℝ)) :=
    (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)).trans hchernoff
  linarith [one_sub_measureReal_compl_le (P := P) {ω | ReachesCriticalityBy crit ε N ω}]

/-- High-probability iteration-complexity bound for the generic random-model optimization framework
(`\label{thm2}`, `main.tex:304-330`): under `\label{AA2}`, and
`\label{AA5}`, if `f` is bounded below by `fStar`, `ε > 0`, `δ₁ > 0`, `g(δ_S, δ₁) > 0`, and
`N ≥ g(δ_S, δ₁) * ((f(x₀) - f*) / h(ε, α₀ γ₁^{c + τ_α}) + τ_α / (1 + c))`, then
`P.real {ω | ReachesCriticalityBy crit ε N ω} ≥ 1 - exp (-(δ₁² / 2) * (1 - δ_S) * N)`. -/
theorem measureReal_reachesCriticalityBy_generic
    (hgen : IsGenericExecution cfg ℱ x s α succ) (hfStar : ∀ y, fStar ≤ f y) (hε : 0 < ε)
    (hAA2 : SatisfiesTrueProbAssumption P ℱ isTrue δS)
    (hAA3 : SatisfiesSuccessBelowThreshold crit isTrue succ α ε αLow)
    (hAA4 : SatisfiesModelDecrease f crit isTrue succ x s α h ε)
    (hAA5 : SatisfiesMonotoneObjective f x) (hδ₁_pos : 0 < δ₁)
    (hg_pos : 0 < iterationPrefactor cfg.c δS δ₁)
    (hN : iterationPrefactor cfg.c δS δ₁ *
      ((f cfg.x₀ - fStar) / h ε (cfg.α₀ * cfg.γ₁ ^ (cfg.c + tauAlpha cfg αLow)) +
        (tauAlpha cfg αLow : ℝ) / (1 + (cfg.c : ℝ))) ≤ (N : ℝ)) :
    1 - Real.exp (-(δ₁ ^ 2 / 2) * (1 - δS) * (N : ℝ)) ≤
      P.real {ω | ReachesCriticalityBy crit ε N ω} := by
  rw [satisfiesTrueProbAssumption_iff] at hAA2
  refine measureReal_reachesCriticalityBy_with_predictable_exceptions (exc := fun _ _ ↦ False)
    (B := 0) hgen hfStar hε hAA2.1 hAA2.2.1 hAA2.2.2.1
    (fun k ↦ @MeasurableSet.empty _ (ℱ k))
    (fun k _ ↦ (hAA2.2.2.2 k).mono fun _ hω _ ↦ hω)
    (Eventually.of_forall fun _ _ ↦ by simp)
    hAA3 hAA4 hAA5 hδ₁_pos hg_pos ?_
  simpa using hN

/-- Deterministic burn-in specialization of the predictable-exceptions complexity bound: when the
conditional true-iteration probability bound `1 - δ_S ≤ P[T_k | ℱ_k]` holds for all `B ≤ k < N`,
criticality is reached within `N` iterations with probability at least
`1 - exp (-(δ₁² / 2) * (1 - δ_S) * N)` once
`N ≥ g(δ_S, δ₁) * ((f(x₀) - f*) / h(ε, α₀ γ₁^{c + τ_α}) + (τ_α + c B) / (1 + c))`. -/
theorem measureReal_reachesCriticalityBy_after_burnIn
    (hgen : IsGenericExecution cfg ℱ x s α succ) (hfStar : ∀ y, fStar ≤ f y) (hε : 0 < ε)
    (hδS_pos : 0 < δS) (hδS_lt : δS < 1)
    (hisTrue_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | isTrue k ω})
    (hcond : ∀ k, B ≤ k → k < N → ∀ᵐ ω ∂P, 1 - δS ≤ P[trueIndicator isTrue k | ℱ k] ω)
    (hAA3 : SatisfiesSuccessBelowThreshold crit isTrue succ α ε αLow)
    (hAA4 : SatisfiesModelDecrease f crit isTrue succ x s α h ε)
    (hAA5 : SatisfiesMonotoneObjective f x) (hδ₁_pos : 0 < δ₁)
    (hg_pos : 0 < iterationPrefactor cfg.c δS δ₁)
    (hN : iterationPrefactor cfg.c δS δ₁ *
      ((f cfg.x₀ - fStar) / h ε (cfg.α₀ * cfg.γ₁ ^ (cfg.c + tauAlpha cfg αLow)) +
        ((tauAlpha cfg αLow : ℝ) + (cfg.c : ℝ) * (B : ℝ)) / (1 + (cfg.c : ℝ))) ≤ (N : ℝ)) :
    1 - Real.exp (-(δ₁ ^ 2 / 2) * (1 - δS) * (N : ℝ)) ≤
      P.real {ω | ReachesCriticalityBy crit ε N ω} := by
  refine measureReal_reachesCriticalityBy_with_predictable_exceptions (exc := fun k _ ↦ k < B)
    (B := B) hgen hfStar hε hδS_pos hδS_lt hisTrue_meas
    (fun k ↦ by
      by_cases hk : k < B
      · simp [hk]
      · simp [hk])
    (fun k hk ↦ by
      by_cases hlt : k < B
      · exact Eventually.of_forall fun _ hnot ↦ (hnot hlt).elim
      · exact (hcond k (Nat.not_lt.mp hlt) hk).mono fun _ hω _ ↦ hω)
    (Eventually.of_forall fun _ _ ↦ by
      have hsub : {k : ℕ | k < N ∧ k < B} ⊆ ((Finset.range B : Finset ℕ) : Set ℕ) :=
        fun k hk ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr hk.2)
      calc
        Set.ncard {k : ℕ | k < N ∧ k < B} ≤ Set.ncard ((Finset.range B : Finset ℕ) : Set ℕ) :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        _ = B := by rw [Set.ncard_coe_finset, Finset.card_range])
    hAA3 hAA4 hAA5 hδ₁_pos hg_pos hN

end HighProbBounds

end Papers.arxiv_2501_09734
