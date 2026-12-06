module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanata Oowada, Hideaki Iiduka, "Faster
   Convergence of Riemannian Stochastic Gradient Descent with Increasing Batch Size",
   arXiv:2501.18164 (v1), https://arxiv.org/abs/2501.18164. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2501_18164.DecayConvergence

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# SFO Complexity, Critical Batch Size, and Hyperparameter Trade-Offs (`arXiv:2501.18164v1`)

Formalization of Section 4.3 (Theorem 7, `main.tex:332` and Remark 1, `main.tex:335`), Appendix A.1
(`main.tex:378–480`), and Appendix B (`main.tex:494–503`) of Kanata Oowada and Hideaki Iiduka,
*Faster Convergence of Riemannian Stochastic Gradient Descent with Increasing Batch Size*,
`arXiv:2501.18164v1`, proved under standard Lean axioms:

1. **Constant and increasing batch-size SFO complexity calculus (Section 4.3 & Appendix A.1)**:
   * Constant batch size complexity `sfoConst`, target horizon `iterConstEps`, resulting complexity
     `sfoConstEps`, exact derivative `hasDerivAt_sfoConstEps`, critical batch size
     `criticalBatchSize`, global optimality `sfoConstEps_criticalBatchSize_le` (with uniqueness
     `sfoConstEps_eq_criticalBatchSize_iff`), and optimal $O(\epsilon^{-4})$ value
     `sfoConstEps_criticalBatchSize`.
   * Increasing (exponential growth) batch size horizon `iterIncrEps`, cumulative SFO complexity
     `sfoIncr` (`sfoIncr_eq`), fixed-$K$ dynamic-$M$ complexity `sfoIncrDynEps`, finite-horizon
     reciprocal sum bound `sum_div_expBatchSize_le`, fixed-$M$ dynamic-$K$ step count
     `stepPerPhaseEps` (`eq_stepPerPhaseEps_iff`), complexity `sfoIncrExpEps`, and continuous
     $O(\epsilon^{-4})$ vs. $O(\epsilon^{-2})$ comparison (`sfoComplexity_const_vs_incr`).
2. **End-to-end discrete RSGD trajectory SFO complexity (Theorem 7 & Remark 1)**:
   * Discrete cumulative oracle-count bridges `totalSFO_constBS`, `cast_totalSFO_constBS`, and
     `cast_totalSFO_expGrowthBSNat` connecting `totalSFO` to `sfoConst` and `sfoIncr`.
   * End-to-end $O(\epsilon^{-4})$ constant-batch-size trajectory complexity
     `rsgd_constBS_totalSFO_le_inv_fourth` achieving `minExpectedGradNormSq ... < ε ^ 2`,
     instantiated for `constLR`, `cosineAnnealingLR`, and `polyDecayLR`.
   * End-to-end $O(\epsilon^{-2})$ exponential-growth-batch-size trajectory complexity in the
     fixed-$M$ regime (`rsgd_expGrowthBSNat_totalSFO_le_add_one` and
     `rsgd_expGrowthBSNat_totalSFO_le_inv_sq`) achieving `minExpectedGradNormSq ... < ε ^ 2`,
     instantiated for `constLR`, `cosineAnnealingLR`, and `polyDecayLR`.
3. **Hyperparameter trade-off derivatives and monotonicity (Section 4.3 & Appendix B)**:
   * Growth rate $\gamma$ (`gammaGradFactor`, `strictAntiOn_gammaGradFactor`,
     `strictMonoOn_gammaPow`), initial batch size $b_0$ (`b0GradFactor`, `b0SfoFactor`,
     `antitoneOn_b0SfoFactor_Ioc`, `monotoneOn_b0SfoFactor_Ici`,
     `strictMonoOn_b0SfoFactor_Ici_two`), and phase count $M$ (`mGradFactor`, `mSfoFactor`,
     `monotoneOn_mSfoFactor_Ici_inv_log`, `monotoneOn_mSfoFactor_Ici`).

## Main declarations

* `Papers.arxiv_2501_18164.sfoConst`, `Papers.arxiv_2501_18164.iterConstEps`,
  `Papers.arxiv_2501_18164.sfoConstEps`, `Papers.arxiv_2501_18164.criticalBatchSize`,
  `Papers.arxiv_2501_18164.sfoConstEps_criticalBatchSize_le`,
  `Papers.arxiv_2501_18164.sfoConstEps_criticalBatchSize`
* `Papers.arxiv_2501_18164.sfoIncr`, `Papers.arxiv_2501_18164.sfoIncrDynEps`,
  `Papers.arxiv_2501_18164.stepPerPhaseEps`, `Papers.arxiv_2501_18164.sfoIncrExpEps`,
  `Papers.arxiv_2501_18164.sfoIncrExpEps_le_inv_sq`,
  `Papers.arxiv_2501_18164.sfoComplexity_const_vs_incr`,
  `Papers.arxiv_2501_18164.stepPerPhaseEps_neg_of_lt`,
  `Papers.arxiv_2501_18164.sfoIncrExpEps_neg_of_lt`,
  `Papers.arxiv_2501_18164.incr_bound_gt_eps_sq_of_lt`,
  `Papers.arxiv_2501_18164.sfoIncrExpEps_gt_inv_pow_four`,
  `Papers.arxiv_2501_18164.sfoIncrExpEps_gt_inv_pow_four_of_one_lt`
* `Papers.arxiv_2501_18164.totalSFO_constBS`, `Papers.arxiv_2501_18164.cast_totalSFO_constBS`,
  `Papers.arxiv_2501_18164.cast_totalSFO_expGrowthBSNat`,
  `Papers.arxiv_2501_18164.rsgd_constBS_totalSFO_le_inv_fourth`,
  `Papers.arxiv_2501_18164.rsgd_constBS_constLR_sfo_complexity`,
  `Papers.arxiv_2501_18164.rsgd_constBS_cosineAnnealingLR_sfo_complexity`,
  `Papers.arxiv_2501_18164.rsgd_constBS_polyDecayLR_sfo_complexity`,
  `Papers.arxiv_2501_18164.rsgd_expGrowthBSNat_totalSFO_le_add_one`,
  `Papers.arxiv_2501_18164.rsgd_expGrowthBSNat_totalSFO_le_inv_sq`,
  `Papers.arxiv_2501_18164.rsgd_expGrowthBSNat_constLR_sfo_complexity`,
  `Papers.arxiv_2501_18164.rsgd_expGrowthBSNat_cosineAnnealingLR_sfo_complexity`,
  `Papers.arxiv_2501_18164.rsgd_expGrowthBSNat_polyDecayLR_sfo_complexity`,
  `Papers.arxiv_2501_18164.le_minExpectedGradNormSq_quadRealComp`,
  `Papers.arxiv_2501_18164.rsgd_expGrowthBSNat_constLR_fixedM_eps_counterexample`,
  `Papers.arxiv_2501_18164.rsgd_expGrowthBSNat_constLR_sfoIncrExpEps_omega_inv_pow_four`
* `Papers.arxiv_2501_18164.gammaGradFactor`, `Papers.arxiv_2501_18164.b0GradFactor`,
  `Papers.arxiv_2501_18164.b0SfoFactor`, `Papers.arxiv_2501_18164.mGradFactor`,
  `Papers.arxiv_2501_18164.mSfoFactor`,
  `Papers.arxiv_2501_18164.monotoneOn_mSfoFactor_Ici_inv_log`,
  `Papers.arxiv_2501_18164.monotoneOn_mSfoFactor_Ici`

## Source correspondence

* Section 4.3, Theorem 7 (`main.tex:332`) and Remark 1 (`main.tex:335–337`):
  `sfoComplexity_const_vs_incr`, `stepPerPhaseEps_neg_of_lt`, `sfoIncrExpEps_neg_of_lt`,
  `incr_bound_gt_eps_sq_of_lt`, `sfoIncrExpEps_gt_inv_pow_four`,
  `sfoIncrExpEps_gt_inv_pow_four_of_one_lt`,
  `rsgd_expGrowthBSNat_constLR_fixedM_eps_counterexample`,
  `rsgd_expGrowthBSNat_constLR_sfoIncrExpEps_omega_inv_pow_four`,
  `rsgd_constBS_totalSFO_le_inv_fourth`, `rsgd_constBS_constLR_sfo_complexity`,
  `rsgd_constBS_cosineAnnealingLR_sfo_complexity`, `rsgd_constBS_polyDecayLR_sfo_complexity`,
  `rsgd_expGrowthBSNat_totalSFO_le_add_one`, `rsgd_expGrowthBSNat_totalSFO_le_inv_sq`,
  `rsgd_expGrowthBSNat_constLR_sfo_complexity`,
  `rsgd_expGrowthBSNat_cosineAnnealingLR_sfo_complexity`,
  `rsgd_expGrowthBSNat_polyDecayLR_sfo_complexity`.
* Appendix A.1 (`main.tex:378–480`):
  `sfoConst`, `iterConstEps`, `sfoConstEps`, `hasDerivAt_sfoConstEps`, `criticalBatchSize`,
  `sfoConstEps_criticalBatchSize_le`, `sfoIncr`, `sfoIncr_eq`, `sfoIncrDynEps`,
  `stepPerPhaseEps`, `sfoIncrExpEps`, `sfoIncrExpEps_le_inv_sq`.
* Appendix B (`main.tex:494–503`):
  `gammaGradFactor`, `strictAntiOn_gammaGradFactor`, `strictMonoOn_gammaPow`, `b0GradFactor`,
  `b0SfoFactor`, `antitoneOn_b0SfoFactor_Ioc`, `monotoneOn_b0SfoFactor_Ici`,
  `strictMonoOn_b0SfoFactor_Ici_two`, `mGradFactor`, `mSfoFactor`,
  `monotoneOn_mSfoFactor_Ici_inv_log`, `monotoneOn_mSfoFactor_Ici`.

## Formalization notes

* In Section 4.3 (`main.tex:332–334`) and Appendix A.1 (`main.tex:471–478`), the unconditional
  `O(ε⁻²)` increasing-BS SFO complexity claim fails as `ε → 0⁺`: (i) on the concrete RSGD instance
  `(realAddRetraction, quadRealObj, quadRealComp σ, PMF.uniformFintype (Fin 2))` with `L_r = 1`
  and `constLR η_max` (`0 < η_max < 2`), for fixed `M ≥ 1` and `b₀ > 0`, both `stepPerPhaseEps`
  and `sfoIncrExpEps` become strictly negative whenever `M * ε² < Q₃ * σ² * b₀⁻¹`, the Theorem 4
  upper bound stays above `ε²`, and **every** `K > 0` fails to achieve
  `minExpectedGradNormSq < ε²` once `ε² < epsBound`
  (`rsgd_expGrowthBSNat_constLR_fixedM_eps_counterexample`, alongside algebraic lemmas
  `stepPerPhaseEps_neg_of_lt`, `sfoIncrExpEps_neg_of_lt`, `incr_bound_gt_eps_sq_of_lt`);
  (ii) even when `M ≥ 1` and `b₀ > 0` vary freely with `ε` subject to
  `Q₃ * σ² * b₀⁻¹ < M * ε²`, on the same grounded RSGD witness for every `γ ≥ 2` we have
  `((3 / 4) * Q₁ * Q₃ * σ²) / ε⁴ < sfoIncrExpEps Q₁ Q₃ σ b₀ γ M ε`
  (`rsgd_expGrowthBSNat_constLR_sfoIncrExpEps_omega_inv_pow_four`,
  `sfoIncrExpEps_gt_inv_pow_four`), and for every real `γ > 1` we have
  `(min 1 ((γ - 1) / 4) * Q₁ * Q₃ * σ²) / ε⁴ < sfoIncrExpEps Q₁ Q₃ σ b₀ γ M ε`
  (`sfoIncrExpEps_gt_inv_pow_four_of_one_lt`), so Appendix A.1's formula is universally `Ω(ε⁻⁴)`.
  The `O(ε⁻²)` upper bounds (`sfoIncrExpEps_le_inv_sq`, `sfoComplexity_const_vs_incr`,
  `rsgd_expGrowthBSNat_*_sfo_complexity`) hold in the non-asymptotic regime
  `2 * Q₃ * σ² * b₀⁻¹ ≤ M * ε²`. See `README.md#formalization-notes`.
-/

public section

open Bundle Filter Finset Manifold Metric Module Set Topology TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2501_18164

/-! ### 1. Constant Batch Size SFO Complexity Calculus (Section 4.3 & Appendix A.1) -/

/-- Stochastic first-order oracle (SFO) complexity `b * T` of Riemannian SGD with a constant batch
size `b` over `T` iterations. -/
def sfoConst (b T : ℝ) : ℝ := b * T

@[simp, grind =]
theorem sfoConst_def (b T : ℝ) : sfoConst b T = b * T := by unfold sfoConst; rfl

/-- Iteration threshold `T = Q₁ / (ε² - Q₂ σ² b⁻¹)` required to reach squared gradient norm bound
`ε²` under a constant batch size `b` for non-diminishing learning-rate schedules. -/
def iterConstEps (Q₁ Q₂ σ ε b : ℝ) : ℝ := Q₁ / (ε ^ 2 - Q₂ * σ ^ 2 * b⁻¹)

@[simp, grind =]
theorem iterConstEps_def (Q₁ Q₂ σ ε b : ℝ) :
    iterConstEps Q₁ Q₂ σ ε b = Q₁ / (ε ^ 2 - Q₂ * σ ^ 2 * b⁻¹) := by unfold iterConstEps; rfl

/-- When `0 < Q₁`, `0 < ε`, `0 < b`, and `Q₂ * σ ^ 2 / ε ^ 2 < b`, the required iteration count
`iterConstEps Q₁ Q₂ σ ε b` is strictly positive. -/
theorem iterConstEps_pos {Q₁ Q₂ σ ε b : ℝ} (hQ₁ : 0 < Q₁) (hε : 0 < ε) (hb₀ : 0 < b)
    (hb : Q₂ * σ ^ 2 / ε ^ 2 < b) : 0 < iterConstEps Q₁ Q₂ σ ε b := by
  rw [iterConstEps_def]
  have hlt : Q₂ * σ ^ 2 < b * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hb
  exact div_pos hQ₁ (by rw [← div_eq_mul_inv, sub_pos, div_lt_iff₀ hb₀]; linarith)

/-- At `T = iterConstEps Q₁ Q₂ σ ε b`, the constant-batch-size upper bound
`Q₁ / T + Q₂ * σ ^ 2 / b` equals `ε ^ 2`. -/
theorem iterConstEps_spec {Q₁ Q₂ σ ε b : ℝ} (hQ₁ : Q₁ ≠ 0) (hε : 0 < ε) (hb₀ : 0 < b)
    (hb : Q₂ * σ ^ 2 / ε ^ 2 < b) :
    Q₁ / iterConstEps Q₁ Q₂ σ ε b + Q₂ * σ ^ 2 / b = ε ^ 2 := by
  rw [iterConstEps_def]
  have hlt : Q₂ * σ ^ 2 < b * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hb
  have hden : ε ^ 2 - Q₂ * σ ^ 2 * b⁻¹ ≠ 0 := by
    rw [← div_eq_mul_inv]
    exact sub_ne_zero.mpr (ne_of_gt ((div_lt_iff₀ hb₀).mpr (by linarith)))
  rw [div_div_cancel₀ hQ₁, div_eq_mul_inv, sub_add_cancel]

/-- SFO complexity `b * iterConstEps Q₁ Q₂ σ ε b` required to achieve `‖G_T‖² ≤ ε²` under a
constant batch size `b`. -/
def sfoConstEps (Q₁ Q₂ σ ε b : ℝ) : ℝ := b * iterConstEps Q₁ Q₂ σ ε b

/-- Unfolding lemma for `sfoConstEps`. -/
theorem sfoConstEps_def (Q₁ Q₂ σ ε b : ℝ) :
    sfoConstEps Q₁ Q₂ σ ε b = b * iterConstEps Q₁ Q₂ σ ε b := by unfold sfoConstEps; rfl

/-- Rational expression `(b ^ 2 * Q₁) / (b * ε ^ 2 - Q₂ * σ ^ 2)` for `sfoConstEps` for any
nonzero batch size `b ≠ 0`. -/
theorem sfoConstEps_eq (Q₁ Q₂ σ ε : ℝ) {b : ℝ} (hb : b ≠ 0) :
    sfoConstEps Q₁ Q₂ σ ε b = (b ^ 2 * Q₁) / (b * ε ^ 2 - Q₂ * σ ^ 2) := by
  rw [sfoConstEps_def, iterConstEps_def]
  have h1 : ε ^ 2 - Q₂ * σ ^ 2 * b⁻¹ = (b * ε ^ 2 - Q₂ * σ ^ 2) / b := by
    rw [sub_div, mul_div_cancel_left₀ _ hb, div_eq_mul_inv]
  rw [h1, div_div_eq_mul_div, ← mul_div_assoc]; ring

private theorem sfoConstEps_eq_all (Q₁ Q₂ σ ε b : ℝ) :
    sfoConstEps Q₁ Q₂ σ ε b = (b ^ 2 * Q₁) / (b * ε ^ 2 - Q₂ * σ ^ 2) := by
  by_cases hb : b = 0
  · subst hb; simp [sfoConstEps_def]
  · exact sfoConstEps_eq Q₁ Q₂ σ ε hb

/-- Exact derivative of the constant-batch-size SFO complexity `sfoConstEps Q₁ Q₂ σ ε` with respect
to `b`: `d/db sfoConstEps(b) = b * Q₁ * (b * ε ^ 2 - 2 * Q₂ * σ ^ 2) / (b * ε ^ 2 - Q₂ * σ ^ 2)^2`.
-/
theorem hasDerivAt_sfoConstEps (Q₁ Q₂ σ ε : ℝ) {b : ℝ} (h : b * ε ^ 2 ≠ Q₂ * σ ^ 2) :
    HasDerivAt (sfoConstEps Q₁ Q₂ σ ε)
      ((b * Q₁ * (b * ε ^ 2 - 2 * Q₂ * σ ^ 2)) / (b * ε ^ 2 - Q₂ * σ ^ 2) ^ 2) b := by
  rw [funext (sfoConstEps_eq_all Q₁ Q₂ σ ε)]
  have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 2 * Q₁) ((2 * b ^ (2 - 1) * 1) * Q₁) b :=
    ((hasDerivAt_id b).pow 2).mul_const Q₁
  have hden : HasDerivAt (fun x : ℝ ↦ x * ε ^ 2 - Q₂ * σ ^ 2) (1 * ε ^ 2) b :=
    ((hasDerivAt_id b).mul_const (ε ^ 2)).sub_const (Q₂ * σ ^ 2)
  exact (hnum.div hden (sub_ne_zero.mpr h)).congr_deriv (by ring)

/-- Value of `deriv (sfoConstEps Q₁ Q₂ σ ε) b` whenever `b * ε ^ 2 ≠ Q₂ * σ ^ 2`. -/
theorem deriv_sfoConstEps (Q₁ Q₂ σ ε : ℝ) {b : ℝ} (h : b * ε ^ 2 ≠ Q₂ * σ ^ 2) :
    deriv (sfoConstEps Q₁ Q₂ σ ε) b =
      (b * Q₁ * (b * ε ^ 2 - 2 * Q₂ * σ ^ 2)) / (b * ε ^ 2 - Q₂ * σ ^ 2) ^ 2 :=
  (hasDerivAt_sfoConstEps Q₁ Q₂ σ ε h).deriv

/-- On `(Q₂ * σ ^ 2 / ε ^ 2, 2 * Q₂ * σ ^ 2 / ε ^ 2]`, `deriv (sfoConstEps Q₁ Q₂ σ ε) b ≤ 0`. -/
theorem deriv_sfoConstEps_nonpos {Q₁ Q₂ σ ε b : ℝ} (hQ₁ : 0 < Q₁) (hε : 0 < ε)
    (hb : Q₂ * σ ^ 2 / ε ^ 2 < b) (hle : b ≤ 2 * Q₂ * σ ^ 2 / ε ^ 2) :
    deriv (sfoConstEps Q₁ Q₂ σ ε) b ≤ 0 := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hlt : Q₂ * σ ^ 2 < b * ε ^ 2 := (div_lt_iff₀ hε2).mp hb
  have hle' : b * ε ^ 2 ≤ 2 * Q₂ * σ ^ 2 := (le_div_iff₀ hε2).mp hle
  have hb₀ : 0 < b := lt_trans (div_pos (by linarith) hε2) hb
  rw [deriv_sfoConstEps Q₁ Q₂ σ ε (ne_of_gt hlt)]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hb₀.le hQ₁.le) (by linarith)) (sq_nonneg _)

/-- For `b ≥ 2 * Q₂ * σ ^ 2 / ε ^ 2` with `b > Q₂ * σ ^ 2 / ε ^ 2` and `0 < b`,
`0 ≤ deriv (sfoConstEps Q₁ Q₂ σ ε) b`. -/
theorem deriv_sfoConstEps_nonneg {Q₁ Q₂ σ ε b : ℝ} (hQ₁ : 0 < Q₁) (hε : 0 < ε) (hb₀ : 0 < b)
    (hb : Q₂ * σ ^ 2 / ε ^ 2 < b) (hle : 2 * Q₂ * σ ^ 2 / ε ^ 2 ≤ b) :
    0 ≤ deriv (sfoConstEps Q₁ Q₂ σ ε) b := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hlt : Q₂ * σ ^ 2 < b * ε ^ 2 := (div_lt_iff₀ hε2).mp hb
  have hle' : 2 * Q₂ * σ ^ 2 ≤ b * ε ^ 2 := (div_le_iff₀ hε2).mp hle
  rw [deriv_sfoConstEps Q₁ Q₂ σ ε (ne_of_gt hlt)]
  exact div_nonneg (mul_nonneg (mul_nonneg hb₀.le hQ₁.le) (by linarith)) (sq_nonneg _)

/-- Critical batch size `b⋆ = 2 * Q₂ * σ ^ 2 / ε ^ 2` minimizing `sfoConstEps Q₁ Q₂ σ ε`. -/
def criticalBatchSize (Q₂ σ ε : ℝ) : ℝ := 2 * Q₂ * σ ^ 2 / ε ^ 2

@[simp, grind =]
theorem criticalBatchSize_def (Q₂ σ ε : ℝ) :
    criticalBatchSize Q₂ σ ε = 2 * Q₂ * σ ^ 2 / ε ^ 2 := by unfold criticalBatchSize; rfl

/-- The critical batch size is strictly positive when `0 < Q₂`, `0 < σ`, and `0 < ε`. -/
theorem criticalBatchSize_pos {Q₂ σ ε : ℝ} (hQ₂ : 0 < Q₂) (hσ : 0 < σ) (hε : 0 < ε) :
    0 < criticalBatchSize Q₂ σ ε := by rw [criticalBatchSize_def]; positivity

/-- At `criticalBatchSize Q₂ σ ε`, the derivative of `sfoConstEps Q₁ Q₂ σ ε` vanishes. -/
theorem deriv_sfoConstEps_criticalBatchSize (Q₁ : ℝ) {Q₂ σ ε : ℝ}
    (hQ₂ : Q₂ ≠ 0) (hσ : σ ≠ 0) (hε : ε ≠ 0) :
    deriv (sfoConstEps Q₁ Q₂ σ ε) (criticalBatchSize Q₂ σ ε) = 0 := by
  have hmul : criticalBatchSize Q₂ σ ε * ε ^ 2 = 2 * Q₂ * σ ^ 2 := by
    rw [criticalBatchSize_def, div_mul_cancel₀ _ (pow_ne_zero 2 hε)]
  have hne : criticalBatchSize Q₂ σ ε * ε ^ 2 ≠ Q₂ * σ ^ 2 := by
    rw [hmul]; exact fun hEq ↦ mul_ne_zero hQ₂ (pow_ne_zero 2 hσ) (by linarith)
  rw [deriv_sfoConstEps Q₁ Q₂ σ ε hne, hmul, sub_self, mul_zero, zero_div]

/-- Exact $O(\epsilon^{-4})$ SFO complexity at the critical batch size:
`sfoConstEps Q₁ Q₂ σ ε (criticalBatchSize Q₂ σ ε) = 4 * Q₁ * Q₂ * σ ^ 2 / ε ^ 4`. -/
theorem sfoConstEps_criticalBatchSize (Q₁ : ℝ) {Q₂ σ ε : ℝ} (hQ₂ : Q₂ ≠ 0) (hσ : σ ≠ 0) :
    sfoConstEps Q₁ Q₂ σ ε (criticalBatchSize Q₂ σ ε) = 4 * Q₁ * Q₂ * σ ^ 2 / ε ^ 4 := by
  by_cases hε : ε = 0
  · subst hε; simp [sfoConstEps_def, criticalBatchSize_def]
  · rw [sfoConstEps_eq_all, criticalBatchSize_def]
    have hden : 2 * Q₂ * σ ^ 2 / ε ^ 2 * ε ^ 2 - Q₂ * σ ^ 2 = Q₂ * σ ^ 2 := by
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hε)]; ring
    rw [hden]; field_simp [hε, hQ₂, hσ]; ring

/-- Exact quadratic difference identity between `sfoConstEps` at `b` and at
`criticalBatchSize Q₂ σ ε` whenever `b * ε ^ 2 ≠ Q₂ * σ ^ 2`. -/
theorem sfoConstEps_sub_criticalBatchSize (Q₁ : ℝ) {Q₂ σ ε b : ℝ}
    (hQ₂ : Q₂ ≠ 0) (hσ : σ ≠ 0) (hε : ε ≠ 0) (hb : b * ε ^ 2 ≠ Q₂ * σ ^ 2) :
    sfoConstEps Q₁ Q₂ σ ε b - sfoConstEps Q₁ Q₂ σ ε (criticalBatchSize Q₂ σ ε) =
      Q₁ * (b - criticalBatchSize Q₂ σ ε) ^ 2 / (b * ε ^ 2 - Q₂ * σ ^ 2) := by
  rw [sfoConstEps_eq_all, sfoConstEps_criticalBatchSize Q₁ hQ₂ hσ, criticalBatchSize_def]
  field_simp [hε, sub_ne_zero.mpr hb]; ring

/-- Global optimality of `criticalBatchSize Q₂ σ ε` over all admissible batch sizes
`b > Q₂ * σ ^ 2 / ε ^ 2`. -/
theorem sfoConstEps_criticalBatchSize_le {Q₁ Q₂ σ ε b : ℝ}
    (hQ₁ : 0 < Q₁) (hQ₂ : 0 < Q₂) (hσ : 0 < σ) (hε : 0 < ε) (hb : Q₂ * σ ^ 2 / ε ^ 2 < b) :
    sfoConstEps Q₁ Q₂ σ ε (criticalBatchSize Q₂ σ ε) ≤ sfoConstEps Q₁ Q₂ σ ε b := by
  have hlt : Q₂ * σ ^ 2 < b * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hb
  rw [← sub_nonneg, sfoConstEps_sub_criticalBatchSize Q₁ hQ₂.ne' hσ.ne' hε.ne' (ne_of_gt hlt)]
  exact div_nonneg (mul_nonneg hQ₁.le (sq_nonneg _)) (sub_nonneg.mpr hlt.le)

/-- For `b > Q₂ * σ ^ 2 / ε ^ 2`, `sfoConstEps Q₁ Q₂ σ ε b` attains its minimum
`sfoConstEps Q₁ Q₂ σ ε (criticalBatchSize Q₂ σ ε)` if and only if `b = criticalBatchSize Q₂ σ ε`. -/
theorem sfoConstEps_eq_criticalBatchSize_iff {Q₁ Q₂ σ ε b : ℝ}
    (hQ₁ : 0 < Q₁) (hQ₂ : 0 < Q₂) (hσ : 0 < σ) (hε : 0 < ε) (hb : Q₂ * σ ^ 2 / ε ^ 2 < b) :
    sfoConstEps Q₁ Q₂ σ ε b = sfoConstEps Q₁ Q₂ σ ε (criticalBatchSize Q₂ σ ε) ↔
      b = criticalBatchSize Q₂ σ ε := by
  have hlt : Q₂ * σ ^ 2 < b * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hb
  rw [← sub_eq_zero, sfoConstEps_sub_criticalBatchSize Q₁ hQ₂.ne' hσ.ne' hε.ne' (ne_of_gt hlt),
    div_eq_zero_iff, or_iff_left (sub_ne_zero.mpr (ne_of_gt hlt)), mul_eq_zero,
    or_iff_right hQ₁.ne', sq_eq_zero_iff, sub_eq_zero]

/-! ### 2. Increasing Batch Size SFO Complexity Calculus (Section 4.3 & Appendix A.1) -/

/-- Required iteration count `T = (Q₁ + Q₂ σ² b₀⁻¹) / ε²` to achieve `‖G_T‖² ≤ ε²` under an
increasing batch size with initial batch size `b₀`. -/
def iterIncrEps (Q₁ Q₂ σ b₀ ε : ℝ) : ℝ := (Q₁ + Q₂ * σ ^ 2 * b₀⁻¹) / ε ^ 2

@[simp, grind =]
theorem iterIncrEps_def (Q₁ Q₂ σ b₀ ε : ℝ) :
    iterIncrEps Q₁ Q₂ σ b₀ ε = (Q₁ + Q₂ * σ ^ 2 * b₀⁻¹) / ε ^ 2 := by unfold iterIncrEps; rfl

/-- Total SFO complexity `(∑ m ∈ range M, b₀ * γ ^ m) * K` of an exponential growth batch size
over `M` phases of `K` steps each. -/
def sfoIncr (b₀ γ K : ℝ) (M : ℕ) : ℝ := (∑ m ∈ Finset.range M, b₀ * γ ^ m) * K

@[simp, grind =]
theorem sfoIncr_def (b₀ γ K : ℝ) (M : ℕ) :
    sfoIncr b₀ γ K M = (∑ m ∈ Finset.range M, b₀ * γ ^ m) * K := by unfold sfoIncr; rfl

/-- Closed-form geometric series formula `sfoIncr b₀ γ K M = (b₀ / (γ - 1)) * K * (γ ^ M - 1)` when
`γ ≠ 1`. -/
theorem sfoIncr_eq (b₀ : ℝ) {γ : ℝ} (hγ : γ ≠ 1) (K : ℝ) (M : ℕ) :
    sfoIncr b₀ γ K M = (b₀ / (γ - 1)) * K * (γ ^ M - 1) := by
  rw [sfoIncr_def, ← mul_sum, geom_sum_eq hγ]; ring

/-- Theoretical fixed-`K`, dynamic-`M` SFO complexity of an exponential growth batch size for
achieving `‖G_T‖² ≤ ε²`, where `M = T / K = (Q₁ + Q₂ σ² b₀⁻¹) / (K ε²)`. -/
def sfoIncrDynEps (Q₁ Q₂ σ b₀ γ K ε : ℝ) : ℝ :=
  (b₀ * K / (γ - 1)) * (γ ^ ((Q₁ + Q₂ * σ ^ 2 * b₀⁻¹) / (K * ε ^ 2)) - 1)

@[simp, grind =]
theorem sfoIncrDynEps_def (Q₁ Q₂ σ b₀ γ K ε : ℝ) :
    sfoIncrDynEps Q₁ Q₂ σ b₀ γ K ε =
      (b₀ * K / (γ - 1)) * (γ ^ ((Q₁ + Q₂ * σ ^ 2 * b₀⁻¹) / (K * ε ^ 2)) - 1) := by
  unfold sfoIncrDynEps; rfl

/-- When `(M : ℝ) = iterIncrEps Q₁ Q₂ σ b₀ ε / K` and `γ ≠ 1`, `sfoIncr b₀ γ K M` coincides with
`sfoIncrDynEps Q₁ Q₂ σ b₀ γ K ε`. -/
theorem sfoIncr_eq_sfoIncrDynEps {Q₁ Q₂ σ b₀ γ K ε : ℝ} {M : ℕ}
    (hγ₁ : γ ≠ 1) (hM : (M : ℝ) = iterIncrEps Q₁ Q₂ σ b₀ ε / K) :
    sfoIncr b₀ γ K M = sfoIncrDynEps Q₁ Q₂ σ b₀ γ K ε := by
  rw [sfoIncr_eq b₀ hγ₁ K M, sfoIncrDynEps_def, ← Real.rpow_natCast γ M, hM,
    iterIncrEps_def, div_div, div_mul_eq_mul_div, mul_comm (ε ^ 2) K]

/-- Finite-horizon upper bound on the reciprocal exponential-batch-size sum:
`∑ m ∈ range (M + 1), K / (b₀ * γ ^ m) ≤ K * γ / (b₀ * (γ - 1))` for `0 < b₀`, `1 < γ`, `0 ≤ K`. -/
theorem sum_div_expBatchSize_le {b₀ γ K : ℝ} (hb₀ : 0 < b₀) (hγ : 1 < γ) (hK : 0 ≤ K) (M : ℕ) :
    ∑ m ∈ Finset.range (M + 1), K / (b₀ * γ ^ m) ≤ K * γ / (b₀ * (γ - 1)) := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hrew : (∑ m ∈ Finset.range (M + 1), K / (b₀ * γ ^ m)) =
      (K / b₀) * ∑ m ∈ Finset.range (M + 1), (γ⁻¹) ^ m := by
    rw [mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inv_pow, div_mul_eq_div_div, div_eq_mul_inv (K / b₀)]
  rw [hrew, geom_sum_eq (inv_ne_one.mpr hγ.ne')]
  have hsub : γ⁻¹ - 1 = -((γ - 1) / γ) := by
    rw [← neg_div, neg_sub, sub_div, div_self hγ0.ne', inv_eq_one_div]
  have hdiv : ((γ⁻¹) ^ (M + 1) - 1) / (γ⁻¹ - 1) = (1 - (γ⁻¹) ^ (M + 1)) * γ / (γ - 1) := by
    rw [hsub, div_neg, div_div_eq_mul_div, ← neg_div, ← neg_mul, neg_sub]
  rw [hdiv]
  have hpow : 0 ≤ (γ⁻¹) ^ (M + 1) := by positivity
  have hle : (1 - (γ⁻¹) ^ (M + 1)) * γ / (γ - 1) ≤ 1 * γ / (γ - 1) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hγ0.le) hγ1.le
  exact (mul_le_mul_of_nonneg_left hle (div_nonneg hK hb₀.le)).trans_eq
    (by rw [one_mul, div_mul_div_comm])

/-- Step count per batch-size phase `K = Q₁ / (M * ε² - Q₃ * σ² * b₀⁻¹)` in the fixed-`M`,
dynamic-`K` regime where `Q₂ = K * Q₃` and `T = M * K`. -/
def stepPerPhaseEps (Q₁ Q₃ σ b₀ : ℝ) (M : ℕ) (ε : ℝ) : ℝ :=
  Q₁ / ((M : ℝ) * ε ^ 2 - Q₃ * σ ^ 2 * b₀⁻¹)

@[simp, grind =]
theorem stepPerPhaseEps_def (Q₁ Q₃ σ b₀ : ℝ) (M : ℕ) (ε : ℝ) :
    stepPerPhaseEps Q₁ Q₃ σ b₀ M ε = Q₁ / ((M : ℝ) * ε ^ 2 - Q₃ * σ ^ 2 * b₀⁻¹) := by
  unfold stepPerPhaseEps; rfl

/-- Equivalence between `K = stepPerPhaseEps Q₁ Q₃ σ b₀ M ε` and the fixed-`M` horizon equation
`M * K = (Q₁ + Q₃ * K * σ ^ 2 * b₀⁻¹) / ε ^ 2`. -/
theorem eq_stepPerPhaseEps_iff {Q₁ Q₃ σ b₀ K ε : ℝ} {M : ℕ}
    (hM : (M : ℝ) * ε ^ 2 ≠ Q₃ * σ ^ 2 * b₀⁻¹) (hε : ε ≠ 0) :
    K = stepPerPhaseEps Q₁ Q₃ σ b₀ M ε ↔
      (M : ℝ) * K = (Q₁ + Q₃ * K * σ ^ 2 * b₀⁻¹) / ε ^ 2 := by
  rw [stepPerPhaseEps_def, eq_div_iff (sub_ne_zero.mpr hM), eq_div_iff (pow_ne_zero 2 hε)]
  constructor <;> intro h <;> linarith

/-- SFO complexity `(b₀ * (γ ^ M - 1) / (γ - 1)) * stepPerPhaseEps Q₁ Q₃ σ b₀ M ε` of an
exponential growth batch size in the fixed-`M`, dynamic-`K` regime. -/
def sfoIncrExpEps (Q₁ Q₃ σ b₀ γ : ℝ) (M : ℕ) (ε : ℝ) : ℝ :=
  (b₀ * (γ ^ M - 1) / (γ - 1)) * stepPerPhaseEps Q₁ Q₃ σ b₀ M ε

/-- Unfolding lemma for `sfoIncrExpEps`. -/
theorem sfoIncrExpEps_def (Q₁ Q₃ σ b₀ γ : ℝ) (M : ℕ) (ε : ℝ) :
    sfoIncrExpEps Q₁ Q₃ σ b₀ γ M ε =
      (b₀ * (γ ^ M - 1) / (γ - 1)) * stepPerPhaseEps Q₁ Q₃ σ b₀ M ε := by
  unfold sfoIncrExpEps; rfl

/-- When `K = stepPerPhaseEps Q₁ Q₃ σ b₀ M ε` and `γ ≠ 1`, `sfoIncr b₀ γ K M` equals
`sfoIncrExpEps Q₁ Q₃ σ b₀ γ M ε`. -/
theorem sfoIncr_stepPerPhaseEps (Q₁ Q₃ σ b₀ : ℝ) {γ : ℝ} (hγ : γ ≠ 1) (M : ℕ) (ε : ℝ) :
    sfoIncr b₀ γ (stepPerPhaseEps Q₁ Q₃ σ b₀ M ε) M = sfoIncrExpEps Q₁ Q₃ σ b₀ γ M ε := by
  rw [sfoIncr_eq b₀ hγ, sfoIncrExpEps_def]; ring

/-- Explicit $O(\epsilon^{-2})$ upper bound on `sfoIncrExpEps` whenever
`2 * (Q₃ * σ ^ 2 * b₀⁻¹) ≤ M * ε ^ 2`. -/
theorem sfoIncrExpEps_le_inv_sq {Q₁ Q₃ σ b₀ γ ε : ℝ} {M : ℕ}
    (hQ₁ : 0 ≤ Q₁) (hb₀ : 0 < b₀) (hγ : 1 < γ) (hM : 0 < M) (hε : 0 < ε)
    (hMε : 2 * (Q₃ * σ ^ 2 * b₀⁻¹) ≤ (M : ℝ) * ε ^ 2) :
    sfoIncrExpEps Q₁ Q₃ σ b₀ γ M ε ≤
      (2 * b₀ * (γ ^ M - 1) * Q₁ / ((γ - 1) * (M : ℝ))) * (1 / ε ^ 2) := by
  rw [sfoIncrExpEps_def, stepPerPhaseEps_def]
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hMε2_pos : 0 < (M : ℝ) * ε ^ 2 / 2 := by positivity
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hpref : 0 ≤ b₀ * (γ ^ M - 1) / (γ - 1) :=
    div_nonneg (mul_nonneg hb₀.le (sub_nonneg.mpr (one_le_pow₀ hγ.le))) hγ1.le
  have hstep : Q₁ / ((M : ℝ) * ε ^ 2 - Q₃ * σ ^ 2 * b₀⁻¹) ≤ Q₁ / ((M : ℝ) * ε ^ 2 / 2) :=
    div_le_div_of_nonneg_left hQ₁ hMε2_pos (by linarith)
  refine (mul_le_mul_of_nonneg_left hstep hpref).trans_eq ?_
  field_simp [hγ1.ne', hM_pos.ne', hε2_pos.ne']

/-- Continuous SFO complexity scaling comparison between constant batch size and increasing batch
size: the optimal constant-batch-size SFO complexity equals $(4 Q_1 Q_2 \sigma^2) \epsilon^{-4}$
whereas the fixed-$M$ increasing-batch-size SFO complexity is bounded above by
$\frac{2 b_0 (\gamma^M - 1) Q_1}{(\gamma - 1) M} \epsilon^{-2}$. -/
theorem sfoComplexity_const_vs_incr {Q₁ Q₂ Q₃ σ b₀ γ ε : ℝ} {M : ℕ}
    (hQ₁ : 0 ≤ Q₁) (hQ₂ : 0 < Q₂) (hσ : 0 < σ) (hb₀ : 0 < b₀) (hγ : 1 < γ)
    (hM : 0 < M) (hε : 0 < ε) (hMε : 2 * (Q₃ * σ ^ 2 * b₀⁻¹) ≤ (M : ℝ) * ε ^ 2) :
    sfoConstEps Q₁ Q₂ σ ε (criticalBatchSize Q₂ σ ε) = (4 * Q₁ * Q₂ * σ ^ 2) * (1 / ε ^ 4) ∧
    sfoIncrExpEps Q₁ Q₃ σ b₀ γ M ε ≤
      (2 * b₀ * (γ ^ M - 1) * Q₁ / ((γ - 1) * (M : ℝ))) * (1 / ε ^ 2) :=
  ⟨by rw [sfoConstEps_criticalBatchSize Q₁ hQ₂.ne' hσ.ne', mul_one_div],
    sfoIncrExpEps_le_inv_sq hQ₁ hb₀ hγ hM hε hMε⟩

/-- **Asymptotic pole / negativity disproof for `stepPerPhaseEps` (Theorem 7 / Appendix A.1,
`main.tex:471–478`)**: for any fixed `M : ℕ`, `b₀ > 0`, `Q₁ > 0`, whenever
`(M : ℝ) * ε ^ 2 < Q₃ * σ ^ 2 * b₀⁻¹` (which holds for all sufficiently small `ε > 0` when
`Q₃ * σ ^ 2 > 0`), the Appendix A.1 step-count formula `stepPerPhaseEps Q₁ Q₃ σ b₀ M ε` is
strictly negative. -/
theorem stepPerPhaseEps_neg_of_lt {Q₁ Q₃ σ b₀ ε : ℝ} {M : ℕ}
    (hQ₁ : 0 < Q₁) (hMε : (M : ℝ) * ε ^ 2 < Q₃ * σ ^ 2 * b₀⁻¹) :
    stepPerPhaseEps Q₁ Q₃ σ b₀ M ε < 0 := by
  rw [stepPerPhaseEps_def]
  exact div_neg_of_pos_of_neg hQ₁ (sub_neg.mpr hMε)

/-- **Asymptotic negativity disproof for `sfoIncrExpEps` (Theorem 7 / Appendix A.1,
`main.tex:475–478`)**: for fixed `M ≥ 1`, `b₀ > 0`, `γ > 1`, `Q₁ > 0`, whenever
`(M : ℝ) * ε ^ 2 < Q₃ * σ ^ 2 * b₀⁻¹`, Appendix A.1's `sfoIncrExpEps Q₁ Q₃ σ b₀ γ M ε` is
strictly negative. -/
theorem sfoIncrExpEps_neg_of_lt {Q₁ Q₃ σ b₀ γ ε : ℝ} {M : ℕ}
    (hQ₁ : 0 < Q₁) (hb₀ : 0 < b₀) (hγ : 1 < γ) (hM : 0 < M)
    (hMε : (M : ℝ) * ε ^ 2 < Q₃ * σ ^ 2 * b₀⁻¹) :
    sfoIncrExpEps Q₁ Q₃ σ b₀ γ M ε < 0 := by
  rw [sfoIncrExpEps_def]
  have hγM : 1 < γ ^ M := one_lt_pow₀ hγ hM.ne'
  have hpref : 0 < b₀ * (γ ^ M - 1) / (γ - 1) :=
    div_pos (mul_pos hb₀ (sub_pos.mpr hγM)) (sub_pos.mpr hγ)
  exact mul_neg_of_pos_of_neg hpref (stepPerPhaseEps_neg_of_lt hQ₁ hMε)

/-- **Impossibility of driving the Theorem 4 upper bound below `ε ^ 2` for fixed `(M, b₀)` as
`ε → 0⁺` (Theorem 7 / Appendix A.1, `main.tex:455–472`)**: whenever
`(M : ℝ) * ε ^ 2 < Q₃ * σ ^ 2 * b₀⁻¹` (`0 ≤ Q₁`, `0 < M`), for every `K > 0` the fixed-`M`
Theorem 4 bound `(Q₁ + K * Q₃ * σ ^ 2 * b₀⁻¹) / ((M : ℝ) * K)` stays strictly above `ε ^ 2`. -/
theorem incr_bound_gt_eps_sq_of_lt {Q₁ Q₃ σ b₀ K ε : ℝ} {M : ℕ}
    (hQ₁ : 0 ≤ Q₁) (hM : 0 < M) (hK : 0 < K)
    (hMε : (M : ℝ) * ε ^ 2 < Q₃ * σ ^ 2 * b₀⁻¹) :
    ε ^ 2 < (Q₁ + K * Q₃ * σ ^ 2 * b₀⁻¹) / ((M : ℝ) * K) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMK : 0 < (M : ℝ) * K := mul_pos hM_pos hK
  rw [lt_div_iff₀ hMK]
  have h1 : ε ^ 2 * ((M : ℝ) * K) = K * ((M : ℝ) * ε ^ 2) := by ring
  have h2 : K * ((M : ℝ) * ε ^ 2) < K * (Q₃ * σ ^ 2 * b₀⁻¹) :=
    mul_lt_mul_of_pos_left hMε hK
  linarith

private lemma three_mul_sq_add_four_le_four_mul_two_pow :
    ∀ M : ℕ, 1 ≤ M → 3 * M ^ 2 + 4 ≤ 4 * 2 ^ M := by
  intro M hM
  induction M with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; norm_num
    · by_cases hn1 : n = 1
      · subst hn1; norm_num
      · have hih := ih (by omega)
        have hn2 : 2 ≤ n := by omega
        have hsq : 3 * (n + 1) ^ 2 + 4 ≤ 2 * (3 * n ^ 2 + 4) := by nlinarith
        have hpow : 4 * 2 ^ (n + 1) = 2 * (4 * 2 ^ n) := by ring
        linarith

/-- **Universal `Ω(ε⁻⁴)` lower bound on Appendix A.1's `sfoIncrExpEps` (Theorem 7 / Appendix A.1,
`main.tex:475–478`)**: even if `M ≥ 1` and `b₀ > 0` vary freely with `ε > 0` subject to the
positivity condition `Q₃ * σ ^ 2 * b₀⁻¹ < M * ε ^ 2`, for every `γ ≥ 2` we have
`((3 / 4 : ℝ) * Q₁ * Q₃ * σ ^ 2) / ε ^ 4 < sfoIncrExpEps Q₁ Q₃ σ b₀ γ M ε`. Hence Appendix A.1's
formula is never `O(ε⁻²)` as `ε → 0⁺`, and `sfoIncrExpEps_le_inv_sq` holds strictly in the
non-asymptotic regime `2 * Q₃ * σ ^ 2 * b₀⁻¹ ≤ M * ε ^ 2`. -/
theorem sfoIncrExpEps_gt_inv_pow_four {Q₁ Q₃ σ b₀ γ ε : ℝ} {M : ℕ}
    (hQ₁ : 0 < Q₁) (hQ₃ : 0 < Q₃) (hσ : 0 < σ) (hb₀ : 0 < b₀)
    (hγ : 2 ≤ γ) (hM : 1 ≤ M) (hε : 0 < ε)
    (hpos : Q₃ * σ ^ 2 * b₀⁻¹ < (M : ℝ) * ε ^ 2) :
    ((3 / 4 : ℝ) * Q₁ * Q₃ * σ ^ 2) / ε ^ 4 < sfoIncrExpEps Q₁ Q₃ σ b₀ γ M ε := by
  rw [sfoIncrExpEps_def, stepPerPhaseEps_def]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hγ1 : 0 < γ - 1 := by linarith
  have hD_pos : 0 < (M : ℝ) * ε ^ 2 - Q₃ * σ ^ 2 * b₀⁻¹ := sub_pos.mpr hpos
  have hD_lt : (M : ℝ) * ε ^ 2 - Q₃ * σ ^ 2 * b₀⁻¹ < (M : ℝ) * ε ^ 2 := by
    have : 0 < Q₃ * σ ^ 2 * b₀⁻¹ := by positivity
    linarith
  have hb₀_gt : Q₃ * σ ^ 2 / ((M : ℝ) * ε ^ 2) < b₀ := by
    rw [div_lt_iff₀ (mul_pos hM_pos hε2_pos)]
    have hmul := mul_lt_mul_of_pos_right hpos hb₀
    rw [mul_assoc, inv_mul_cancel₀ hb₀.ne', mul_one] at hmul
    linarith
  have hK_gt : Q₁ / ((M : ℝ) * ε ^ 2) < Q₁ / ((M : ℝ) * ε ^ 2 - Q₃ * σ ^ 2 * b₀⁻¹) :=
    div_lt_div_of_pos_left hQ₁ hD_pos hD_lt
  have hgeom_ge : (2 : ℝ) ^ M - 1 ≤ (γ ^ M - 1) / (γ - 1) := by
    have hsum_γ : (γ ^ M - 1) / (γ - 1) = ∑ i ∈ Finset.range M, γ ^ i := by
      rw [geom_sum_eq (by linarith)]
    have hsum_2 : (2 : ℝ) ^ M - 1 = ∑ i ∈ Finset.range M, (2 : ℝ) ^ i := by
      rw [geom_sum_eq (by norm_num)]; norm_num
    rw [hsum_γ, hsum_2]
    exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (by norm_num) hγ i
  have hpoly : (3 / 4 : ℝ) * (M : ℝ) ^ 2 ≤ (2 : ℝ) ^ M - 1 := by
    have hnat : (3 * M ^ 2 + 4 : ℝ) ≤ (4 * 2 ^ M : ℝ) := by
      exact_mod_cast three_mul_sq_add_four_le_four_mul_two_pow M hM
    linarith
  have hratio : (3 / 4 : ℝ) ≤ (γ ^ M - 1) / ((γ - 1) * (M : ℝ) ^ 2) := by
    rw [le_div_iff₀ (mul_pos hγ1 (sq_pos_of_pos hM_pos))]
    have h1 : (3 / 4 : ℝ) * (M : ℝ) ^ 2 ≤ (γ ^ M - 1) / (γ - 1) := hpoly.trans hgeom_ge
    have h2 := mul_le_mul_of_nonneg_right h1 hγ1.le
    rw [div_mul_cancel₀ _ hγ1.ne'] at h2
    linarith
  have hgeom_pos : 0 < (γ ^ M - 1) / (γ - 1) := by
    have h1 : (0 : ℝ) < (3 / 4 : ℝ) * (M : ℝ) ^ 2 := by positivity
    exact lt_of_lt_of_le h1 (hpoly.trans hgeom_ge)
  have hpref_gt :
      (Q₃ * σ ^ 2 / ((M : ℝ) * ε ^ 2)) * ((γ ^ M - 1) / (γ - 1)) <
        b₀ * (γ ^ M - 1) / (γ - 1) := by
    rw [mul_div_assoc b₀]
    exact mul_lt_mul_of_pos_right hb₀_gt hgeom_pos
  have hprod_gt :
      ((Q₃ * σ ^ 2 / ((M : ℝ) * ε ^ 2)) * ((γ ^ M - 1) / (γ - 1))) *
          (Q₁ / ((M : ℝ) * ε ^ 2)) <
        (b₀ * (γ ^ M - 1) / (γ - 1)) * (Q₁ / ((M : ℝ) * ε ^ 2 - Q₃ * σ ^ 2 * b₀⁻¹)) :=
    mul_lt_mul'' hpref_gt hK_gt (by positivity) (by positivity)
  refine lt_of_le_of_lt ?_ hprod_gt
  have heq :
      ((Q₃ * σ ^ 2 / ((M : ℝ) * ε ^ 2)) * ((γ ^ M - 1) / (γ - 1))) *
          (Q₁ / ((M : ℝ) * ε ^ 2)) =
        ((γ ^ M - 1) / ((γ - 1) * (M : ℝ) ^ 2)) * ((Q₁ * Q₃ * σ ^ 2) / ε ^ 4) := by
    field_simp [hγ1.ne', hM_pos.ne', hε.ne']
  rw [heq, show ((3 / 4 : ℝ) * Q₁ * Q₃ * σ ^ 2) / ε ^ 4 =
    (3 / 4 : ℝ) * ((Q₁ * Q₃ * σ ^ 2) / ε ^ 4) by ring]
  exact mul_le_mul_of_nonneg_right hratio (by positivity)

/-- **Universal `Ω(ε⁻⁴)` lower bound on Appendix A.1's `sfoIncrExpEps` for any real `1 < γ`
(Theorem 7 / Appendix A.1, `main.tex:332–334, 475–478`)**: even if `M ≥ 1` and `b₀ > 0` vary
freely with `ε > 0` subject to `Q₃ * σ ^ 2 * b₀⁻¹ < M * ε ^ 2`, for every `1 < γ` we have
`(min 1 ((γ - 1) / 4) * Q₁ * Q₃ * σ ^ 2) / ε ^ 4 < sfoIncrExpEps Q₁ Q₃ σ b₀ γ M ε`. -/
theorem sfoIncrExpEps_gt_inv_pow_four_of_one_lt {Q₁ Q₃ σ b₀ γ ε : ℝ} {M : ℕ}
    (hQ₁ : 0 < Q₁) (hQ₃ : 0 < Q₃) (hσ : 0 < σ) (hb₀ : 0 < b₀)
    (hγ : 1 < γ) (hM : 1 ≤ M) (hε : 0 < ε)
    (hpos : Q₃ * σ ^ 2 * b₀⁻¹ < (M : ℝ) * ε ^ 2) :
    (min 1 ((γ - 1) / 4) * Q₁ * Q₃ * σ ^ 2) / ε ^ 4 <
      sfoIncrExpEps Q₁ Q₃ σ b₀ γ M ε := by
  rw [sfoIncrExpEps_def, stepPerPhaseEps_def]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hD_pos : 0 < (M : ℝ) * ε ^ 2 - Q₃ * σ ^ 2 * b₀⁻¹ := sub_pos.mpr hpos
  have hD_lt : (M : ℝ) * ε ^ 2 - Q₃ * σ ^ 2 * b₀⁻¹ < (M : ℝ) * ε ^ 2 := by
    have : 0 < Q₃ * σ ^ 2 * b₀⁻¹ := by positivity
    linarith
  have hb₀_gt : Q₃ * σ ^ 2 / ((M : ℝ) * ε ^ 2) < b₀ := by
    rw [div_lt_iff₀ (mul_pos hM_pos hε2_pos)]
    have hmul := mul_lt_mul_of_pos_right hpos hb₀
    rw [mul_assoc, inv_mul_cancel₀ hb₀.ne', mul_one] at hmul
    linarith
  have hK_gt : Q₁ / ((M : ℝ) * ε ^ 2) < Q₁ / ((M : ℝ) * ε ^ 2 - Q₃ * σ ^ 2 * b₀⁻¹) :=
    div_lt_div_of_pos_left hQ₁ hD_pos hD_lt
  have hbern : ∀ i : ℕ, 1 + (i : ℝ) * (γ - 1) ≤ γ ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ]
      nlinarith [mul_nonneg hγ1.le (Nat.cast_nonneg (α := ℝ) k)]
  have hgeom_sum : (γ ^ M - 1) / (γ - 1) = ∑ i ∈ Finset.range M, γ ^ i := by
    rw [geom_sum_eq hγ.ne']
  have hgeom_pos : 0 < (γ ^ M - 1) / (γ - 1) :=
    div_pos (sub_pos.mpr (one_lt_pow₀ hγ (by omega))) hγ1
  have hratio : min 1 ((γ - 1) / 4) ≤ (γ ^ M - 1) / ((γ - 1) * (M : ℝ) ^ 2) := by
    rcases eq_or_lt_of_le hM with rfl | hM2
    · have h1 : (γ ^ 1 - 1) / ((γ - 1) * ((1 : ℕ) : ℝ) ^ 2) = 1 := by
        field_simp [hγ1.ne']; simp
      rw [h1]
      exact min_le_left _ _
    · refine (min_le_right _ _).trans ?_
      rw [le_div_iff₀ (mul_pos hγ1 (sq_pos_of_pos hM_pos))]
      have hid : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        intro n
        induction n with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
          ring
      have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
      have hsum_id_ge : (M : ℝ) ^ 2 / 4 ≤ ∑ i ∈ Finset.range M, (i : ℝ) := by
        have h1 : (M : ℝ) ^ 2 / 2 ≤ (M : ℝ) * ((M : ℝ) - 1) := by nlinarith
        linarith [hid M]
      have hsum_ge :
          (γ - 1) / 4 * (M : ℝ) ^ 2 ≤ ∑ i ∈ Finset.range M, γ ^ i := by
        have hlin : ∑ i ∈ Finset.range M, (1 + (i : ℝ) * (γ - 1)) =
            (M : ℝ) + (γ - 1) * ∑ i ∈ Finset.range M, (i : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
            ← Finset.sum_mul, mul_comm]
        have hterm :
            ∑ i ∈ Finset.range M, (1 + (i : ℝ) * (γ - 1)) ≤ ∑ i ∈ Finset.range M, γ ^ i :=
          Finset.sum_le_sum fun i _ ↦ hbern i
        rw [hlin] at hterm
        have hmul := mul_le_mul_of_nonneg_left hsum_id_ge hγ1.le
        linarith
      have h1 : (γ - 1) / 4 * (M : ℝ) ^ 2 ≤ (γ ^ M - 1) / (γ - 1) := by
        rw [hgeom_sum]
        exact hsum_ge
      have hmul := mul_le_mul_of_nonneg_right h1 hγ1.le
      rw [div_mul_cancel₀ _ hγ1.ne'] at hmul
      nlinarith
  have hpref_gt :
      (Q₃ * σ ^ 2 / ((M : ℝ) * ε ^ 2)) * ((γ ^ M - 1) / (γ - 1)) <
        b₀ * (γ ^ M - 1) / (γ - 1) := by
    rw [mul_div_assoc b₀]
    exact mul_lt_mul_of_pos_right hb₀_gt hgeom_pos
  have hprod_gt :
      ((Q₃ * σ ^ 2 / ((M : ℝ) * ε ^ 2)) * ((γ ^ M - 1) / (γ - 1))) *
          (Q₁ / ((M : ℝ) * ε ^ 2)) <
        (b₀ * (γ ^ M - 1) / (γ - 1)) * (Q₁ / ((M : ℝ) * ε ^ 2 - Q₃ * σ ^ 2 * b₀⁻¹)) :=
    mul_lt_mul'' hpref_gt hK_gt (by positivity) (by positivity)
  refine lt_of_le_of_lt ?_ hprod_gt
  have heq :
      ((Q₃ * σ ^ 2 / ((M : ℝ) * ε ^ 2)) * ((γ ^ M - 1) / (γ - 1))) *
          (Q₁ / ((M : ℝ) * ε ^ 2)) =
        ((γ ^ M - 1) / ((γ - 1) * (M : ℝ) ^ 2)) * ((Q₁ * Q₃ * σ ^ 2) / ε ^ 4) := by
    field_simp [hγ1.ne', hM_pos.ne', hε.ne']
  rw [heq, show (min 1 ((γ - 1) / 4) * Q₁ * Q₃ * σ ^ 2) / ε ^ 4 =
    min 1 ((γ - 1) / 4) * ((Q₁ * Q₃ * σ ^ 2) / ε ^ 4) by ring]
  exact mul_le_mul_of_nonneg_right hratio (by positivity)

/-! ### 3. End-to-End Discrete RSGD Trajectory SFO Complexity (Theorem 7 & Remark 1) -/

section DiscreteTrajectorySFO

/-- Discrete cumulative SFO count of `constBS b` over `T` steps is `b * T`. -/
@[simp]
theorem totalSFO_constBS (b T : ℕ) : totalSFO (constBS b) T = b * T := by
  rw [totalSFO_def]; simp [Nat.mul_comm]

/-- Coercing `totalSFO (constBS b) T` to `ℝ` yields `sfoConst (b : ℝ) (T : ℝ)`. -/
theorem cast_totalSFO_constBS (b T : ℕ) :
    (totalSFO (constBS b) T : ℝ) = sfoConst (b : ℝ) (T : ℝ) := by
  rw [totalSFO_constBS, Nat.cast_mul, sfoConst_def]

/-- Over `M * K` steps (`0 < K`), coercing `totalSFO (expGrowthBSNat b₀ γ K) (M * K)` to `ℝ` yields
`sfoIncr (b₀ : ℝ) (γ : ℝ) (K : ℝ) M`. -/
theorem cast_totalSFO_expGrowthBSNat (b₀ γ : ℕ) {K : ℕ} (hK : 0 < K) (M : ℕ) :
    (totalSFO (expGrowthBSNat b₀ γ K) (M * K) : ℝ) =
      sfoIncr (b₀ : ℝ) (γ : ℝ) (K : ℝ) M := by
  rw [totalSFO_def, Nat.cast_sum]
  simp only [expGrowthBSNat_apply, Nat.cast_mul, Nat.cast_pow]
  rw [sum_range_mul_div hK (fun m ↦ (b₀ : ℝ) * (γ : ℝ) ^ m) M, sfoIncr_def, mul_comm]

private lemma two_sub_lr_mul_pos {L_r η_max : ℝ} (hLr : 0 < L_r) (hη_max : η_max < 2 / L_r) :
    0 < 2 - L_r * η_max := by
  have : L_r * η_max < 2 := (lt_div_iff₀' hLr).mp hη_max
  linarith

private lemma expGrowthBS_rhs_rearrange (N_η D_η A B γ σ b₀ K T : ℝ) :
    (N_η / D_η) * (A + (B * K * γ / (γ - 1)) * (σ ^ 2 / b₀)) * (1 / T) =
      ((N_η * A / D_η) + K * (N_η * B * γ / (D_η * (γ - 1))) * σ ^ 2 / b₀) / T := by
  rw [div_mul_eq_div_div (N_η * B * γ) D_η (γ - 1)]; ring

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M_man : Type*} [TopologicalSpace M_man] [ChartedSpace H M_man] [IsManifold I 1 M_man]
  [RiemannianBundle (fun x : M_man ↦ TangentSpace I x)]
  {N : ℕ} {P : PMF (Fin N)} {R : (x : M_man) → TangentSpace I x → M_man}
  {f : M_man → ℝ} {f_comp : Fin N → M_man → ℝ}

/-- **End-to-End Constant-BS $O(\epsilon^{-4})$ Trajectory SFO Complexity**. For any learning-rate
family `η_fam : ℕ → ℕ → ℝ` satisfying
`minExpectedGradNormSq I P R f f_comp x₀ (η_fam T) (constBS b) T ≤ Q₁ / T + Q₂ * σ^2 / b`
(`0 ≤ Q₁`, `0 < Q₂`, `0 < σ`), whenever `0 < ε` and `ε ^ 2 ≤ 2 * Q₂ * σ ^ 2`, choosing
`b = ⌊criticalBatchSize Q₂ σ ε⌋₊ + 1` and `T = ⌊iterConstEps Q₁ Q₂ σ ε b⌋₊ + 1` achieves
`minExpectedGradNormSq ... < ε ^ 2` with `(totalSFO (constBS b) T : ℝ) ≤`
`(8 * Q₁ * Q₂ * σ ^ 2 + 8 * Q₂ ^ 2 * σ ^ 4) / ε ^ 4`. -/
theorem rsgd_constBS_totalSFO_le_inv_fourth {Q₁ Q₂ σ ε : ℝ} (x₀ : M_man) (η_fam : ℕ → ℕ → ℝ)
    (hQ₁ : 0 ≤ Q₁) (hQ₂ : 0 < Q₂) (hσ : 0 < σ) (hε : 0 < ε) (hε_le : ε ^ 2 ≤ 2 * Q₂ * σ ^ 2)
    (hconv : ∀ {b T : ℕ}, 0 < b → 0 < T →
      minExpectedGradNormSq I P R f f_comp x₀ (η_fam T) (constBS b) T ≤
        Q₁ / (T : ℝ) + Q₂ * σ ^ 2 / (b : ℝ)) :
    let b : ℕ := ⌊criticalBatchSize Q₂ σ ε⌋₊ + 1
    let T : ℕ := ⌊iterConstEps Q₁ Q₂ σ ε (b : ℝ)⌋₊ + 1
    0 < b ∧ 0 < T ∧
      minExpectedGradNormSq I P R f f_comp x₀ (η_fam T) (constBS b) T < ε ^ 2 ∧
      (totalSFO (constBS b) T : ℝ) ≤ (8 * Q₁ * Q₂ * σ ^ 2 + 8 * Q₂ ^ 2 * σ ^ 4) / ε ^ 4 := by
  intro b T
  have hb_nat : 0 < b := Nat.succ_pos _
  have hT_nat : 0 < T := Nat.succ_pos _
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_nat
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_nat
  have hb_gt : 2 * Q₂ * σ ^ 2 / ε ^ 2 < (b : ℝ) := by
    simpa [b, criticalBatchSize_def] using Nat.lt_floor_add_one (criticalBatchSize Q₂ σ ε)
  have hb_le1 : (b : ℝ) ≤ 2 * Q₂ * σ ^ 2 / ε ^ 2 + 1 := by
    have hfl := Nat.floor_le (criticalBatchSize_pos hQ₂ hσ hε).le
    simp only [b, Nat.cast_add, Nat.cast_one, criticalBatchSize_def] at hfl ⊢; linarith
  have hmul_gt : 2 * Q₂ * σ ^ 2 < (b : ℝ) * ε ^ 2 := (div_lt_iff₀ hε2).mp hb_gt
  have hvar_lt : Q₂ * σ ^ 2 / (b : ℝ) < ε ^ 2 / 2 := (div_lt_iff₀ hb_pos).mpr (by linarith)
  let D : ℝ := ε ^ 2 - Q₂ * σ ^ 2 * (b : ℝ)⁻¹
  have hD_gt : ε ^ 2 / 2 < D := by dsimp [D]; rw [← div_eq_mul_inv]; linarith
  have hD_pos : 0 < D := lt_trans (half_pos hε2) hD_gt
  have hT_gt : Q₁ / D < (T : ℝ) := by
    simpa [T, iterConstEps_def, D] using Nat.lt_floor_add_one (iterConstEps Q₁ Q₂ σ ε (b : ℝ))
  have hQ₁_lt : Q₁ < (T : ℝ) * D := by
    have := mul_lt_mul_of_pos_right hT_gt hD_pos
    rwa [div_mul_cancel₀ _ hD_pos.ne'] at this
  have hdiv_lt : Q₁ / (T : ℝ) < D := (div_lt_iff₀ hT_pos).mpr (by linarith)
  have hgrad_lt : minExpectedGradNormSq I P R f f_comp x₀ (η_fam T) (constBS b) T < ε ^ 2 := by
    refine (hconv hb_nat hT_nat).trans_lt ?_
    dsimp [D] at hdiv_lt; rw [← div_eq_mul_inv] at hdiv_lt; linarith
  have hT_le1 : (T : ℝ) ≤ Q₁ / D + 1 := by
    have hfl := Nat.floor_le (div_nonneg hQ₁ hD_pos.le)
    simp only [T, Nat.cast_add, Nat.cast_one, iterConstEps_def, D] at hfl ⊢; linarith
  have hQD_le : Q₁ / D ≤ 2 * Q₁ / ε ^ 2 :=
    (div_le_div_of_nonneg_left hQ₁ (half_pos hε2) hD_gt.le).trans_eq (by ring)
  have hone_le : 1 ≤ 2 * Q₂ * σ ^ 2 / ε ^ 2 := (one_le_div hε2).mpr hε_le
  have hb_le : (b : ℝ) ≤ 4 * Q₂ * σ ^ 2 / ε ^ 2 := by
    have : 2 * Q₂ * σ ^ 2 / ε ^ 2 + 2 * Q₂ * σ ^ 2 / ε ^ 2 = 4 * Q₂ * σ ^ 2 / ε ^ 2 := by ring
    linarith
  have hT_le : (T : ℝ) ≤ (2 * Q₁ + 2 * Q₂ * σ ^ 2) / ε ^ 2 := by
    have : 2 * Q₁ / ε ^ 2 + 2 * Q₂ * σ ^ 2 / ε ^ 2 = (2 * Q₁ + 2 * Q₂ * σ ^ 2) / ε ^ 2 := by ring
    linarith
  refine ⟨hb_nat, hT_nat, hgrad_lt, ?_⟩
  rw [cast_totalSFO_constBS, sfoConst_def]
  exact (mul_le_mul hb_le hT_le hT_pos.le (by positivity)).trans_eq (by field_simp [hε.ne']; ring)

/-- **Constant-BS + Constant-LR $O(\epsilon^{-4})$ Trajectory SFO Complexity**. Under retraction
`L_r`-smoothness, bounded variance `σ`, lower bound `f_star ≤ f x`, `0 < η_max < 2 / L_r`, and
`0 < ε` with `ε ^ 2 ≤ 2 * Q₂ * σ ^ 2`, choosing `b = ⌊criticalBatchSize Q₂ σ ε⌋₊ + 1` and
`T = ⌊iterConstEps Q₁ Q₂ σ ε b⌋₊ + 1` for `constLR η_max` achieves
`minExpectedGradNormSq ... < ε ^ 2` with `totalSFO (constBS b) T ≤ (8 Q₁ Q₂ σ² + 8 Q₂² σ⁴) / ε⁴`.
-/
theorem rsgd_constBS_constLR_sfo_complexity {L_r σ f_star η_max ε : ℝ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M_man, f_star ≤ f x) (x₀ : M_man)
    (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r) (hε : 0 < ε)
    (hε_le : ε ^ 2 ≤ 2 * (L_r * η_max / (2 - L_r * η_max)) * σ ^ 2) :
    let Q₁ : ℝ := 2 * (f x₀ - f_star) / ((2 - L_r * η_max) * η_max)
    let Q₂ : ℝ := L_r * η_max / (2 - L_r * η_max)
    let b : ℕ := ⌊criticalBatchSize Q₂ σ ε⌋₊ + 1
    let T : ℕ := ⌊iterConstEps Q₁ Q₂ σ ε (b : ℝ)⌋₊ + 1
    0 < b ∧ 0 < T ∧
      minExpectedGradNormSq I P R f f_comp x₀ (constLR η_max) (constBS b) T < ε ^ 2 ∧
      (totalSFO (constBS b) T : ℝ) ≤ (8 * Q₁ * Q₂ * σ ^ 2 + 8 * Q₂ ^ 2 * σ ^ 4) / ε ^ 4 := by
  have hLr : 0 < L_r := hsm.pos
  have hdenom : 0 < 2 - L_r * η_max := two_sub_lr_mul_pos hLr hη_max
  have hfx : 0 ≤ f x₀ - f_star := sub_nonneg.mpr (hstar x₀)
  refine rsgd_constBS_totalSFO_le_inv_fourth x₀ (fun _ ↦ constLR η_max)
    (by positivity) (by positivity) hest.pos hε hε_le fun {b T} hb hT ↦
      (rsgd_constBS_constLR hsm hest hstar x₀ hb hT hη_pos hη_max).trans_eq (by ring)

/-- **Constant-BS + Cosine-Annealing-LR $O(\epsilon^{-4})$ Trajectory SFO Complexity**. Under
`0 ≤ η_min ≤ η_max < 2 / L_r`, `0 < η_max`, and `0 < ε` with `ε ^ 2 ≤ 2 * Q₂ * σ ^ 2`, choosing
`b = ⌊criticalBatchSize Q₂ σ ε⌋₊ + 1` and `T = ⌊iterConstEps Q₁ Q₂ σ ε b⌋₊ + 1` for
`cosineAnnealingLR η_min η_max T` achieves `minExpectedGradNormSq ... < ε ^ 2` with
`totalSFO (constBS b) T ≤ (8 Q₁ Q₂ σ² + 8 Q₂² σ⁴) / ε⁴`. -/
theorem rsgd_constBS_cosineAnnealingLR_sfo_complexity {L_r σ f_star η_min η_max ε : ℝ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M_man, f_star ≤ f x) (x₀ : M_man)
    (hmin : 0 ≤ η_min) (hη : η_min ≤ η_max) (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r)
    (hε : 0 < ε)
    (hε_le : ε ^ 2 ≤ 2 * (2 * L_r * η_max ^ 2 / ((2 - L_r * η_max) * (η_max + η_min))) * σ ^ 2) :
    let Q₁ : ℝ := 4 * (f x₀ - f_star) / ((2 - L_r * η_max) * (η_max + η_min))
    let Q₂ : ℝ := 2 * L_r * η_max ^ 2 / ((2 - L_r * η_max) * (η_max + η_min))
    let b : ℕ := ⌊criticalBatchSize Q₂ σ ε⌋₊ + 1
    let T : ℕ := ⌊iterConstEps Q₁ Q₂ σ ε (b : ℝ)⌋₊ + 1
    0 < b ∧ 0 < T ∧
      minExpectedGradNormSq I P R f f_comp x₀
        (cosineAnnealingLR η_min η_max T) (constBS b) T < ε ^ 2 ∧
      (totalSFO (constBS b) T : ℝ) ≤ (8 * Q₁ * Q₂ * σ ^ 2 + 8 * Q₂ ^ 2 * σ ^ 4) / ε ^ 4 := by
  have hLr : 0 < L_r := hsm.pos
  have hdenom : 0 < 2 - L_r * η_max := two_sub_lr_mul_pos hLr hη_max
  have hsum : 0 < η_max + η_min := by linarith
  have hfx : 0 ≤ f x₀ - f_star := sub_nonneg.mpr (hstar x₀)
  refine rsgd_constBS_totalSFO_le_inv_fourth x₀ (cosineAnnealingLR η_min η_max)
    (by positivity) (by positivity) hest.pos hε hε_le fun {b T} hb hT ↦
      (rsgd_constBS_cosineAnnealingLR hsm hest hstar x₀ hb hT hmin hη hη_pos hη_max).trans_eq
        (by ring)

/-- **Constant-BS + Polynomial-Decay-LR $O(\epsilon^{-4})$ Trajectory SFO Complexity**. Under
`0 ≤ η_min ≤ η_max < 2 / L_r`, `0 < η_max`, `0 ≤ p`, and `0 < ε` with `ε ^ 2 ≤ 2 * Q₂ * σ ^ 2`,
choosing `b = ⌊criticalBatchSize Q₂ σ ε⌋₊ + 1` and `T = ⌊iterConstEps Q₁ Q₂ σ ε b⌋₊ + 1` for
`polyDecayLR η_min η_max p T` achieves `minExpectedGradNormSq ... < ε ^ 2` with
`totalSFO (constBS b) T ≤ (8 Q₁ Q₂ σ² + 8 Q₂² σ⁴) / ε⁴`. -/
theorem rsgd_constBS_polyDecayLR_sfo_complexity {L_r σ f_star η_min η_max p ε : ℝ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M_man, f_star ≤ f x) (x₀ : M_man)
    (hmin : 0 ≤ η_min) (hη : η_min ≤ η_max) (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r)
    (hp : 0 ≤ p) (hε : 0 < ε)
    (hε_le :
      ε ^ 2 ≤ 2 * (L_r * (p + 1) * η_max ^ 2 / ((2 - L_r * η_max) * (η_max + p * η_min))) * σ ^ 2) :
    let Q₁ : ℝ := 2 * (f x₀ - f_star) * (p + 1) / ((2 - L_r * η_max) * (η_max + p * η_min))
    let Q₂ : ℝ := L_r * (p + 1) * η_max ^ 2 / ((2 - L_r * η_max) * (η_max + p * η_min))
    let b : ℕ := ⌊criticalBatchSize Q₂ σ ε⌋₊ + 1
    let T : ℕ := ⌊iterConstEps Q₁ Q₂ σ ε (b : ℝ)⌋₊ + 1
    0 < b ∧ 0 < T ∧
      minExpectedGradNormSq I P R f f_comp x₀
        (polyDecayLR η_min η_max p T) (constBS b) T < ε ^ 2 ∧
      (totalSFO (constBS b) T : ℝ) ≤ (8 * Q₁ * Q₂ * σ ^ 2 + 8 * Q₂ ^ 2 * σ ^ 4) / ε ^ 4 := by
  have hLr : 0 < L_r := hsm.pos
  have hdenom : 0 < 2 - L_r * η_max := two_sub_lr_mul_pos hLr hη_max
  have hp1 : 0 < p + 1 := by linarith
  have hηp : 0 < η_max + p * η_min := by nlinarith
  have hfx : 0 ≤ f x₀ - f_star := sub_nonneg.mpr (hstar x₀)
  refine rsgd_constBS_totalSFO_le_inv_fourth x₀ (polyDecayLR η_min η_max p)
    (by positivity) (by positivity) hest.pos hε hε_le fun {b T} hb hT ↦
      (rsgd_constBS_polyDecayLR hsm hest hstar x₀ hb hT hmin hη hη_pos hη_max hp).trans_eq (by ring)

/-- **End-to-End Increasing-BS (`expGrowthBSNat`) Trajectory SFO Complexity in the Fixed-$M$ Regime
(general $\epsilon > 0$ form)**. For `0 < b₀`, `2 ≤ γ`, `0 < M`, and any learning-rate family
`η_fam : ℕ → ℕ → ℝ` achieving the $O((M K)^{-1})$ rate on `T = M * K`, whenever `0 < ε` and
`2 * (Q₃ * σ^2 / b₀) ≤ M * ε^2`, choosing `K = ⌊stepPerPhaseEps Q₁ Q₃ σ b₀ M ε⌋₊ + 1` achieves
`minExpectedGradNormSq ... < ε ^ 2` with
`totalSFO (expGrowthBSNat b₀ γ K) (M * K) ≤ (b₀ (γ^M - 1) / (γ - 1)) * ((2 Q₁ / M) / ε^2 + 1)`. -/
theorem rsgd_expGrowthBSNat_totalSFO_le_add_one {b₀ γ M : ℕ} {Q₁ Q₃ σ ε : ℝ}
    (x₀ : M_man) (η_fam : ℕ → ℕ → ℝ)
    (hb₀ : 0 < b₀) (hγ : 2 ≤ γ) (hM : 0 < M) (hQ₁ : 0 ≤ Q₁) (hε : 0 < ε)
    (hMε : 2 * (Q₃ * σ ^ 2 / (b₀ : ℝ)) ≤ (M : ℝ) * ε ^ 2)
    (hconv : ∀ {K : ℕ}, 0 < K →
      minExpectedGradNormSq I P R f f_comp x₀ (η_fam (M * K)) (expGrowthBSNat b₀ γ K) (M * K) ≤
        (Q₁ + (K : ℝ) * Q₃ * σ ^ 2 / (b₀ : ℝ)) / ((M * K : ℕ) : ℝ)) :
    let K : ℕ := ⌊stepPerPhaseEps Q₁ Q₃ σ (b₀ : ℝ) M ε⌋₊ + 1
    0 < K ∧ (∀ t : ℕ, 0 < expGrowthBSNat b₀ γ K t) ∧
      minExpectedGradNormSq I P R f f_comp x₀
        (η_fam (M * K)) (expGrowthBSNat b₀ γ K) (M * K) < ε ^ 2 ∧
      (totalSFO (expGrowthBSNat b₀ γ K) (M * K) : ℝ) ≤
        ((b₀ : ℝ) * ((γ : ℝ) ^ M - 1) / ((γ : ℝ) - 1)) * ((2 * Q₁ / (M : ℝ)) / ε ^ 2 + 1) := by
  intro K
  have hK : 0 < K := Nat.succ_pos _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMK_pos : (0 : ℝ) < ((M * K : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hM hK)
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hγ_gt1 : (1 : ℝ) < (γ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hγ)
  let D : ℝ := (M : ℝ) * ε ^ 2 - Q₃ * σ ^ 2 * (b₀ : ℝ)⁻¹
  have hD_ge : (M : ℝ) * ε ^ 2 / 2 ≤ D := by dsimp [D]; rw [← div_eq_mul_inv]; linarith
  have hMε_half : 0 < (M : ℝ) * ε ^ 2 / 2 := by positivity
  have hD_pos : 0 < D := lt_of_lt_of_le hMε_half hD_ge
  have hK_gt : Q₁ / D < (K : ℝ) := by
    simpa [K, stepPerPhaseEps_def, D] using
      Nat.lt_floor_add_one (stepPerPhaseEps Q₁ Q₃ σ (b₀ : ℝ) M ε)
  have hQ₁_lt : Q₁ < (K : ℝ) * D := by
    have := mul_lt_mul_of_pos_right hK_gt hD_pos
    rwa [div_mul_cancel₀ _ hD_pos.ne'] at this
  have hnum_lt : Q₁ + (K : ℝ) * Q₃ * σ ^ 2 / (b₀ : ℝ) < ε ^ 2 * ((M * K : ℕ) : ℝ) := by
    have : (K : ℝ) * D = ε ^ 2 * ((M * K : ℕ) : ℝ) - (K : ℝ) * Q₃ * σ ^ 2 / (b₀ : ℝ) := by
      dsimp [D]; push_cast; rw [← div_eq_mul_inv]; ring
    linarith
  have hgrad_lt : minExpectedGradNormSq I P R f f_comp x₀
      (η_fam (M * K)) (expGrowthBSNat b₀ γ K) (M * K) < ε ^ 2 :=
    (hconv hK).trans_lt ((div_lt_iff₀ hMK_pos).mpr hnum_lt)
  have hK_le1 : (K : ℝ) ≤ Q₁ / D + 1 := by
    have hfl := Nat.floor_le (div_nonneg hQ₁ hD_pos.le)
    simp only [K, Nat.cast_add, Nat.cast_one, stepPerPhaseEps_def, D] at hfl ⊢; linarith
  have hQD_le : Q₁ / D ≤ (2 * Q₁ / (M : ℝ)) / ε ^ 2 :=
    (div_le_div_of_nonneg_left hQ₁ hMε_half hD_ge).trans_eq (by ring)
  have hγ_sub : 0 < (γ : ℝ) - 1 := sub_pos.mpr hγ_gt1
  have hγ_pow : 0 ≤ (γ : ℝ) ^ M - 1 := sub_nonneg.mpr (one_le_pow₀ hγ_gt1.le)
  refine ⟨hK, expGrowthBSNat_pos hb₀ (lt_of_lt_of_le Nat.zero_lt_two hγ) K, hgrad_lt, ?_⟩
  rw [cast_totalSFO_expGrowthBSNat b₀ γ hK M, sfoIncr_eq (b₀ : ℝ) hγ_gt1.ne' (K : ℝ) M]
  have hrew : ((b₀ : ℝ) / ((γ : ℝ) - 1)) * (K : ℝ) * ((γ : ℝ) ^ M - 1) =
      ((b₀ : ℝ) * ((γ : ℝ) ^ M - 1) / ((γ : ℝ) - 1)) * (K : ℝ) := by ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **End-to-End Increasing-BS (`expGrowthBSNat`) Pure $O(\epsilon^{-2})$ Trajectory SFO
Complexity**. When `0 < ε` and `ε ^ 2 ≤ 1` with `2 * (Q₃ * σ^2 / b₀) ≤ M * ε^2`, choosing
`K = ⌊stepPerPhaseEps Q₁ Q₃ σ b₀ M ε⌋₊ + 1` achieves `minExpectedGradNormSq ... < ε ^ 2` with pure
$O(\epsilon^{-2})$ cumulative oracle count
`totalSFO (expGrowthBSNat b₀ γ K) (M * K) ≤ ((b₀ (γ^M - 1) / (γ - 1)) * (2 Q₁ / M + 1)) / ε^2`. -/
theorem rsgd_expGrowthBSNat_totalSFO_le_inv_sq {b₀ γ M : ℕ} {Q₁ Q₃ σ ε : ℝ}
    (x₀ : M_man) (η_fam : ℕ → ℕ → ℝ)
    (hb₀ : 0 < b₀) (hγ : 2 ≤ γ) (hM : 0 < M) (hQ₁ : 0 ≤ Q₁) (hε : 0 < ε) (hε1 : ε ^ 2 ≤ 1)
    (hMε : 2 * (Q₃ * σ ^ 2 / (b₀ : ℝ)) ≤ (M : ℝ) * ε ^ 2)
    (hconv : ∀ {K : ℕ}, 0 < K →
      minExpectedGradNormSq I P R f f_comp x₀ (η_fam (M * K)) (expGrowthBSNat b₀ γ K) (M * K) ≤
        (Q₁ + (K : ℝ) * Q₃ * σ ^ 2 / (b₀ : ℝ)) / ((M * K : ℕ) : ℝ)) :
    let K : ℕ := ⌊stepPerPhaseEps Q₁ Q₃ σ (b₀ : ℝ) M ε⌋₊ + 1
    0 < K ∧ (∀ t : ℕ, 0 < expGrowthBSNat b₀ γ K t) ∧
      minExpectedGradNormSq I P R f f_comp x₀
        (η_fam (M * K)) (expGrowthBSNat b₀ γ K) (M * K) < ε ^ 2 ∧
      (totalSFO (expGrowthBSNat b₀ γ K) (M * K) : ℝ) ≤
        (((b₀ : ℝ) * ((γ : ℝ) ^ M - 1) / ((γ : ℝ) - 1)) * (2 * Q₁ / (M : ℝ) + 1)) / ε ^ 2 := by
  obtain ⟨hK, hb_pos, hgrad, hsfo⟩ :=
    rsgd_expGrowthBSNat_totalSFO_le_add_one x₀ η_fam hb₀ hγ hM hQ₁ hε hMε hconv
  refine ⟨hK, hb_pos, hgrad, hsfo.trans ?_⟩
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hone_le : 1 ≤ 1 / ε ^ 2 := (one_le_div hε2).mpr hε1
  have hγ_gt1 : (1 : ℝ) < (γ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hγ)
  have hγ_sub : 0 < (γ : ℝ) - 1 := sub_pos.mpr hγ_gt1
  have hγ_pow : 0 ≤ (γ : ℝ) ^ M - 1 := sub_nonneg.mpr (one_le_pow₀ hγ_gt1.le)
  have hfac_le : (2 * Q₁ / (M : ℝ)) / ε ^ 2 + 1 ≤ (2 * Q₁ / (M : ℝ) + 1) / ε ^ 2 := by
    rw [add_div]; linarith
  exact (mul_le_mul_of_nonneg_left hfac_le (by positivity)).trans_eq (mul_div_assoc _ _ _).symm

/-- **Increasing-BS (`expGrowthBSNat`) + Constant-LR $O(\epsilon^{-2})$ Trajectory SFO Complexity**.
Under `0 < b₀`, `2 ≤ γ`, `0 < M`, `0 < η_max < 2 / L_r`, `0 < ε`, `ε ^ 2 ≤ 1`, and
`2 * (Q₃ * σ^2 / b₀) ≤ M * ε^2`, choosing `K = ⌊stepPerPhaseEps Q₁ Q₃ σ b₀ M ε⌋₊ + 1` for
`constLR η_max` achieves `minExpectedGradNormSq ... < ε ^ 2` over `M * K` steps with
`O(ε⁻²)` discrete cumulative oracle count `totalSFO (expGrowthBSNat b₀ γ K) (M * K)`. -/
theorem rsgd_expGrowthBSNat_constLR_sfo_complexity {L_r σ f_star η_max ε : ℝ} {b₀ γ M : ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M_man, f_star ≤ f x) (x₀ : M_man)
    (hb₀ : 0 < b₀) (hγ : 2 ≤ γ) (hM : 0 < M)
    (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r) (hε : 0 < ε) (hε1 : ε ^ 2 ≤ 1)
    (hMε : 2 * ((L_r * η_max ^ 2 * (γ : ℝ) / (((2 - L_r * η_max) * η_max) * ((γ : ℝ) - 1))) *
      σ ^ 2 / (b₀ : ℝ)) ≤ (M : ℝ) * ε ^ 2) :
    let Q₁ : ℝ := 2 * (f x₀ - f_star) / ((2 - L_r * η_max) * η_max)
    let Q₃ : ℝ := L_r * η_max ^ 2 * (γ : ℝ) / (((2 - L_r * η_max) * η_max) * ((γ : ℝ) - 1))
    let K : ℕ := ⌊stepPerPhaseEps Q₁ Q₃ σ (b₀ : ℝ) M ε⌋₊ + 1
    0 < K ∧ (∀ t : ℕ, 0 < expGrowthBSNat b₀ γ K t) ∧
      minExpectedGradNormSq I P R f f_comp x₀
        (constLR η_max) (expGrowthBSNat b₀ γ K) (M * K) < ε ^ 2 ∧
      (totalSFO (expGrowthBSNat b₀ γ K) (M * K) : ℝ) ≤
        (((b₀ : ℝ) * ((γ : ℝ) ^ M - 1) / ((γ : ℝ) - 1)) * (2 * Q₁ / (M : ℝ) + 1)) / ε ^ 2 := by
  have hdenom : 0 < 2 - L_r * η_max := two_sub_lr_mul_pos hsm.pos hη_max
  have hfx : 0 ≤ f x₀ - f_star := sub_nonneg.mpr (hstar x₀)
  have hγ_gt1 : (1 : ℝ) < (γ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hγ)
  refine rsgd_expGrowthBSNat_totalSFO_le_inv_sq x₀ (fun _ ↦ constLR η_max)
    hb₀ hγ hM (by positivity) hε hε1 hMε fun {K} hK ↦ ?_
  refine (rsgd_expGrowthBS_constLR hsm hest hstar x₀ (Nat.cast_pos.mpr hb₀) hγ_gt1 hK
    (Nat.mul_pos hM hK) hη_pos hη_max fun t _ ↦ (cast_expGrowthBSNat b₀ γ K t).ge).trans_eq ?_
  exact (expGrowthBS_rhs_rearrange 1 ((2 - L_r * η_max) * η_max) (2 * (f x₀ - f_star))
    (L_r * η_max ^ 2) (γ : ℝ) σ (b₀ : ℝ) (K : ℝ) ((M * K : ℕ) : ℝ)).trans (by ring)

/-- **Increasing-BS (`expGrowthBSNat`) + Cosine-Annealing-LR $O(\epsilon^{-2})$ Trajectory SFO
Complexity**. Under `0 < b₀`, `2 ≤ γ`, `0 < M`, `0 ≤ η_min ≤ η_max < 2 / L_r`, `0 < η_max`, `0 < ε`,
`ε ^ 2 ≤ 1`, and `2 * (Q₃ * σ^2 / b₀) ≤ M * ε^2`, choosing
`K = ⌊stepPerPhaseEps Q₁ Q₃ σ b₀ M ε⌋₊ + 1` for `cosineAnnealingLR η_min η_max (M * K)` achieves
`minExpectedGradNormSq ... < ε ^ 2` with $O(\epsilon^{-2})$ cumulative SFO count. -/
theorem rsgd_expGrowthBSNat_cosineAnnealingLR_sfo_complexity
    {L_r σ f_star η_min η_max ε : ℝ} {b₀ γ M : ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M_man, f_star ≤ f x) (x₀ : M_man)
    (hb₀ : 0 < b₀) (hγ : 2 ≤ γ) (hM : 0 < M)
    (hmin : 0 ≤ η_min) (hη : η_min ≤ η_max) (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r)
    (hε : 0 < ε) (hε1 : ε ^ 2 ≤ 1)
    (hMε : 2 * ((2 * L_r * η_max ^ 2 * (γ : ℝ) /
      (((2 - L_r * η_max) * (η_max + η_min)) * ((γ : ℝ) - 1))) * σ ^ 2 / (b₀ : ℝ)) ≤
      (M : ℝ) * ε ^ 2) :
    let Q₁ : ℝ := 4 * (f x₀ - f_star) / ((2 - L_r * η_max) * (η_max + η_min))
    let Q₃ : ℝ :=
      2 * L_r * η_max ^ 2 * (γ : ℝ) / (((2 - L_r * η_max) * (η_max + η_min)) * ((γ : ℝ) - 1))
    let K : ℕ := ⌊stepPerPhaseEps Q₁ Q₃ σ (b₀ : ℝ) M ε⌋₊ + 1
    0 < K ∧ (∀ t : ℕ, 0 < expGrowthBSNat b₀ γ K t) ∧
      minExpectedGradNormSq I P R f f_comp x₀
        (cosineAnnealingLR η_min η_max (M * K)) (expGrowthBSNat b₀ γ K) (M * K) < ε ^ 2 ∧
      (totalSFO (expGrowthBSNat b₀ γ K) (M * K) : ℝ) ≤
        (((b₀ : ℝ) * ((γ : ℝ) ^ M - 1) / ((γ : ℝ) - 1)) * (2 * Q₁ / (M : ℝ) + 1)) / ε ^ 2 := by
  have hdenom : 0 < 2 - L_r * η_max := two_sub_lr_mul_pos hsm.pos hη_max
  have hsum : 0 < η_max + η_min := by linarith
  have hfx : 0 ≤ f x₀ - f_star := sub_nonneg.mpr (hstar x₀)
  have hγ_gt1 : (1 : ℝ) < (γ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hγ)
  refine rsgd_expGrowthBSNat_totalSFO_le_inv_sq x₀ (cosineAnnealingLR η_min η_max)
    hb₀ hγ hM (by positivity) hε hε1 hMε fun {K} hK ↦ ?_
  refine (rsgd_expGrowthBS_cosineAnnealingLR hsm hest hstar x₀ (Nat.cast_pos.mpr hb₀) hγ_gt1 hK
    (Nat.mul_pos hM hK) hmin hη hη_pos hη_max
    fun t _ ↦ (cast_expGrowthBSNat b₀ γ K t).ge).trans_eq ?_
  exact (expGrowthBS_rhs_rearrange 2 ((2 - L_r * η_max) * (η_max + η_min)) (2 * (f x₀ - f_star))
    (L_r * η_max ^ 2) (γ : ℝ) σ (b₀ : ℝ) (K : ℝ) ((M * K : ℕ) : ℝ)).trans (by ring)

/-- **Increasing-BS (`expGrowthBSNat`) + Polynomial-Decay-LR $O(\epsilon^{-2})$ Trajectory SFO
Complexity**. Under `0 < b₀`, `2 ≤ γ`, `0 < M`, `0 ≤ η_min ≤ η_max < 2 / L_r`, `0 < η_max`, `0 ≤ p`,
`0 < ε`, `ε ^ 2 ≤ 1`, and `2 * (Q₃ * σ^2 / b₀) ≤ M * ε^2`, choosing
`K = ⌊stepPerPhaseEps Q₁ Q₃ σ b₀ M ε⌋₊ + 1` for `polyDecayLR η_min η_max p (M * K)` achieves
`minExpectedGradNormSq ... < ε ^ 2` with $O(\epsilon^{-2})$ cumulative SFO count. -/
theorem rsgd_expGrowthBSNat_polyDecayLR_sfo_complexity
    {L_r σ f_star η_min η_max p ε : ℝ} {b₀ γ M : ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M_man, f_star ≤ f x) (x₀ : M_man)
    (hb₀ : 0 < b₀) (hγ : 2 ≤ γ) (hM : 0 < M)
    (hmin : 0 ≤ η_min) (hη : η_min ≤ η_max) (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r)
    (hp : 0 ≤ p) (hε : 0 < ε) (hε1 : ε ^ 2 ≤ 1)
    (hMε : 2 * (((p + 1) * L_r * η_max ^ 2 * (γ : ℝ) /
      (((2 - L_r * η_max) * (η_max + p * η_min)) * ((γ : ℝ) - 1))) * σ ^ 2 / (b₀ : ℝ)) ≤
      (M : ℝ) * ε ^ 2) :
    let Q₁ : ℝ := 2 * (p + 1) * (f x₀ - f_star) / ((2 - L_r * η_max) * (η_max + p * η_min))
    let Q₃ : ℝ := (p + 1) * L_r * η_max ^ 2 * (γ : ℝ) /
      (((2 - L_r * η_max) * (η_max + p * η_min)) * ((γ : ℝ) - 1))
    let K : ℕ := ⌊stepPerPhaseEps Q₁ Q₃ σ (b₀ : ℝ) M ε⌋₊ + 1
    0 < K ∧ (∀ t : ℕ, 0 < expGrowthBSNat b₀ γ K t) ∧
      minExpectedGradNormSq I P R f f_comp x₀
        (polyDecayLR η_min η_max p (M * K)) (expGrowthBSNat b₀ γ K) (M * K) < ε ^ 2 ∧
      (totalSFO (expGrowthBSNat b₀ γ K) (M * K) : ℝ) ≤
        (((b₀ : ℝ) * ((γ : ℝ) ^ M - 1) / ((γ : ℝ) - 1)) * (2 * Q₁ / (M : ℝ) + 1)) / ε ^ 2 := by
  have hdenom : 0 < 2 - L_r * η_max := two_sub_lr_mul_pos hsm.pos hη_max
  have hp1 : 0 < p + 1 := by linarith
  have hηp : 0 < η_max + p * η_min := by nlinarith
  have hfx : 0 ≤ f x₀ - f_star := sub_nonneg.mpr (hstar x₀)
  have hγ_gt1 : (1 : ℝ) < (γ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hγ)
  refine rsgd_expGrowthBSNat_totalSFO_le_inv_sq x₀ (polyDecayLR η_min η_max p)
    hb₀ hγ hM (by positivity) hε hε1 hMε fun {K} hK ↦ ?_
  refine (rsgd_expGrowthBS_polyDecayLR hsm hest hstar x₀ (Nat.cast_pos.mpr hb₀) hγ_gt1 hK
    (Nat.mul_pos hM hK) hmin hη hη_pos hη_max hp
    fun t _ ↦ (cast_expGrowthBSNat b₀ γ K t).ge).trans_eq ?_
  exact (expGrowthBS_rhs_rearrange (p + 1) ((2 - L_r * η_max) * (η_max + p * η_min))
    (2 * (f x₀ - f_star)) (L_r * η_max ^ 2) (γ : ℝ) σ (b₀ : ℝ) (K : ℝ)
    ((M * K : ℕ) : ℝ)).trans (by ring)

end DiscreteTrajectorySFO

section Theorem7RSGDDisproofs

/-- Trajectory lower bound on the 1D quadratic RSGD model `(realAddRetraction, quadRealObj,
quadRealComp σ)`: for any `T > 0`, learning rate `η` bounded below by `0 ≤ η_lo ≤ η t` on
`{0, ..., T - 1}`, and positive batch size `b` bounded above by `B_max > 0` on `{0, ..., T - 1}`,
`min (x₀ ^ 2) (η_lo ^ 2 * σ ^ 2 / B_max) ≤ minExpectedGradNormSq ... T`. -/
theorem le_minExpectedGradNormSq_quadRealComp {σ : ℝ} (x₀ : ℝ) {η_lo : ℝ} {B_max T : ℕ}
    (hσ : 0 < σ) (hη_lo : 0 ≤ η_lo) (hT : 0 < T)
    (η : ℕ → ℝ) (b : ℕ → ℕ)
    (hη : ∀ t < T, η_lo ≤ η t)
    (hb_pos : ∀ t < T, 0 < b t) (hb_hi : ∀ t < T, b t ≤ B_max) :
    min (x₀ ^ 2) (η_lo ^ 2 * σ ^ 2 / (B_max : ℝ)) ≤
      minExpectedGradNormSq 𝓘(ℝ, ℝ) (PMF.uniformFintype (Fin 2)) realAddRetraction
        quadRealObj (quadRealComp σ) x₀ η b T := by
  rw [minExpectedGradNormSq_def]
  refine le_minExpectedGradNormSqFrom _ _ _ _ _ _ _ hT fun t ht ↦ ?_
  have htT : t < T := (Finset.mem_Ico.mp ht).2
  cases t with
  | zero =>
    rw [expectedGradNormSq_def, rsgdExpect_zero, mgradient_norm_sq_quadRealObj]
    exact min_le_left _ _
  | succ k =>
    have hkT : k < T := Nat.lt_of_succ_lt htT
    rw [expectedGradNormSq_quadRealComp_succ hσ x₀ η b (hb_pos k hkT)]
    have hfirst : 0 ≤ (1 - η k) ^ 2 * expectedGradNormSq 𝓘(ℝ, ℝ)
        (PMF.uniformFintype (Fin 2)) realAddRetraction quadRealObj (quadRealComp σ) x₀ η b k :=
      mul_nonneg (sq_nonneg _)
        (expectedGradNormSq_nonneg 𝓘(ℝ, ℝ) (PMF.uniformFintype (Fin 2))
          realAddRetraction quadRealObj (quadRealComp σ) x₀ η b k)
    have hη_sq : η_lo ^ 2 ≤ (η k) ^ 2 := pow_le_pow_left₀ hη_lo (hη k hkT) 2
    have hb_cast_pos : (0 : ℝ) < (b k : ℝ) := Nat.cast_pos.mpr (hb_pos k hkT)
    have hb_cast_le : (b k : ℝ) ≤ (B_max : ℝ) := Nat.cast_le.mpr (hb_hi k hkT)
    have hnoise : η_lo ^ 2 * σ ^ 2 / (B_max : ℝ) ≤ (η k) ^ 2 * (σ ^ 2 / (b k : ℝ)) := by
      rw [mul_div_assoc]
      exact mul_le_mul hη_sq
        (div_le_div_of_nonneg_left (sq_nonneg σ) hb_cast_pos hb_cast_le)
        (div_nonneg (sq_nonneg σ) (Nat.cast_nonneg B_max)) (sq_nonneg _)
    exact le_trans (min_le_right _ _) (by linarith)

/-- **Concrete RSGD Disproof of Fixed-`(M, b₀)` Asymptotic Reachability in Theorem 7 &
Appendix A.1 (`main.tex:332–334, 458–478`)**: on `(ℝ, 𝓘(ℝ, ℝ))` with `R = realAddRetraction`,
`f = quadRealObj`, `f_comp = quadRealComp σ`, `P = PMF.uniformFintype (Fin 2)`, `L_r = 1`,
`f_star = 0`, `x₀ = 1`, and constant learning rate `constLR η_max` (`0 < η_max < 2`), for any
fixed `0 < b₀`, `2 ≤ γ`, and `0 < M`:
1. All standing RSGD hypotheses hold (`IsRetraction`, `IsRetractionSmooth`,
   `IsBoundedVarianceEstimator`, `∀ x, 0 ≤ f x`, and positive Theorem 4 constants `Q₁ > 0`,
   `Q₃ > 0`);
2. The non-empty small-`ε` threshold `epsBound` is strictly positive, and for every `0 < ε` with
   `ε ^ 2 < epsBound`, both `stepPerPhaseEps` and `sfoIncrExpEps` are strictly negative, the
   Theorem 4 upper bound exceeds `ε ^ 2` for every `K > 0`, and **every** `K > 0` fails to
   achieve `‖G_{M * K}‖² < ε²` (`ε ^ 2 < minExpectedGradNormSq`). -/
theorem rsgd_expGrowthBSNat_constLR_fixedM_eps_counterexample
    {σ η_max : ℝ} {b₀ γ M : ℕ}
    (hσ : 0 < σ) (hη_pos : 0 < η_max) (hη_max : η_max < 2)
    (hb₀ : 0 < b₀) (hγ : 2 ≤ γ) (hM : 0 < M) :
    let P := PMF.uniformFintype (Fin 2)
    let R := realAddRetraction
    let f := quadRealObj
    let f_comp := quadRealComp σ
    let x₀ : ℝ := 1
    let L_r : ℝ := 1
    let f_star : ℝ := 0
    let Q₁ : ℝ := 2 * (f x₀ - f_star) / ((2 - L_r * η_max) * η_max)
    let Q₃ : ℝ := L_r * η_max ^ 2 * (γ : ℝ) / (((2 - L_r * η_max) * η_max) * ((γ : ℝ) - 1))
    let epsBound : ℝ :=
      min 1 (min (η_max ^ 2 * σ ^ 2 / ((b₀ : ℝ) * (γ : ℝ) ^ (M - 1)))
        (Q₃ * σ ^ 2 / ((b₀ : ℝ) * (M : ℝ))))
    IsRetraction 𝓘(ℝ, ℝ) R ∧
      IsRetractionSmooth 𝓘(ℝ, ℝ) R f L_r ∧
      IsBoundedVarianceEstimator 𝓘(ℝ, ℝ) P f f_comp σ ∧
      (∀ x : ℝ, f_star ≤ f x) ∧
      0 < Q₁ ∧ 0 < Q₃ ∧ 0 < epsBound ∧
      ∀ {ε : ℝ}, 0 < ε → ε ^ 2 < epsBound →
        stepPerPhaseEps Q₁ Q₃ σ (b₀ : ℝ) M ε < 0 ∧
          sfoIncrExpEps Q₁ Q₃ σ (b₀ : ℝ) (γ : ℝ) M ε < 0 ∧
          (∀ {K : ℕ}, 0 < K →
            ε ^ 2 < (Q₁ + (K : ℝ) * Q₃ * σ ^ 2 * (b₀ : ℝ)⁻¹) / ((M : ℝ) * (K : ℝ)) ∧
            ε ^ 2 < minExpectedGradNormSq 𝓘(ℝ, ℝ) P R f f_comp x₀
              (constLR η_max) (expGrowthBSNat b₀ γ K) (M * K)) := by
  dsimp only
  have hγ_pos : 0 < γ := lt_of_lt_of_le Nat.zero_lt_two hγ
  have hγ_gt1 : (1 : ℝ) < (γ : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.one_lt_two hγ
  have hγ1 : 0 < (γ : ℝ) - 1 := sub_pos.mpr hγ_gt1
  have hdenom : 0 < 2 - (1 : ℝ) * η_max := by linarith
  have hb₀_pos : (0 : ℝ) < (b₀ : ℝ) := Nat.cast_pos.mpr hb₀
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hfx : quadRealObj 1 - 0 = 1 / 2 := by rw [quadRealObj_def]; norm_num
  have hQ₁ : 0 < 2 * (quadRealObj 1 - 0) / ((2 - 1 * η_max) * η_max) := by
    rw [hfx]; positivity
  have hQ₃ :
      0 < 1 * η_max ^ 2 * (γ : ℝ) / (((2 - 1 * η_max) * η_max) * ((γ : ℝ) - 1)) := by
    positivity
  refine ⟨isRetraction_realAddRetraction, isRetractionSmooth_quadRealObj,
    isBoundedVarianceEstimator_quadRealComp hσ, quadRealObj_nonneg, hQ₁, hQ₃,
    lt_min one_pos (lt_min (by positivity) (by positivity)), fun {ε} hε hε_lt ↦ ?_⟩
  have hε1 : ε ^ 2 < 1 := (lt_min_iff.mp hε_lt).1
  have hε_rest := (lt_min_iff.mp hε_lt).2
  have hε_floor : ε ^ 2 < η_max ^ 2 * σ ^ 2 / ((b₀ : ℝ) * (γ : ℝ) ^ (M - 1)) :=
    (lt_min_iff.mp hε_rest).1
  have hε_Q₃ :
      ε ^ 2 < (1 * η_max ^ 2 * (γ : ℝ) / (((2 - 1 * η_max) * η_max) * ((γ : ℝ) - 1))) *
        σ ^ 2 / ((b₀ : ℝ) * (M : ℝ)) :=
    (lt_min_iff.mp hε_rest).2
  have hMε :
      (M : ℝ) * ε ^ 2 <
        (1 * η_max ^ 2 * (γ : ℝ) / (((2 - 1 * η_max) * η_max) * ((γ : ℝ) - 1))) *
          σ ^ 2 * (b₀ : ℝ)⁻¹ := by
    have hmul := (lt_div_iff₀ (mul_pos hb₀_pos hM_pos)).mp hε_Q₃
    have hmul' : (M : ℝ) * ε ^ 2 * (b₀ : ℝ) <
        (1 * η_max ^ 2 * (γ : ℝ) / (((2 - 1 * η_max) * η_max) * ((γ : ℝ) - 1))) * σ ^ 2 := by
      linarith
    exact (lt_div_iff₀ hb₀_pos).mpr hmul' |>.trans_eq (div_eq_mul_inv _ _)
  refine ⟨stepPerPhaseEps_neg_of_lt hQ₁ hMε,
    sfoIncrExpEps_neg_of_lt hQ₁ hb₀_pos hγ_gt1 hM hMε, fun {K} hK ↦ ?_⟩
  refine ⟨incr_bound_gt_eps_sq_of_lt hQ₁.le hM (Nat.cast_pos.mpr hK) hMε, ?_⟩
  have hlow := le_minExpectedGradNormSq_quadRealComp (1 : ℝ) (B_max := b₀ * γ ^ (M - 1))
    hσ hη_pos.le (Nat.mul_pos hM hK) (constLR η_max) (expGrowthBSNat b₀ γ K)
    (fun _ _ ↦ by rw [constLR_apply]) (fun t _ ↦ expGrowthBSNat_pos hb₀ hγ_pos K t)
    fun t ht ↦ by
      rw [expGrowthBSNat_apply]
      have ht_lt : t < K * M := by simpa [Nat.mul_comm] using ht
      have hdiv_lt : t / K < M := Nat.div_lt_of_lt_mul ht_lt
      exact Nat.mul_le_mul_left b₀ (Nat.pow_le_pow_right hγ_pos (by omega))
  have hcast : ((b₀ * γ ^ (M - 1) : ℕ) : ℝ) = (b₀ : ℝ) * (γ : ℝ) ^ (M - 1) := by push_cast; rfl
  rw [hcast] at hlow
  have hmin_lt :
      ε ^ 2 < min ((1 : ℝ) ^ 2) (η_max ^ 2 * σ ^ 2 / ((b₀ : ℝ) * (γ : ℝ) ^ (M - 1))) :=
    lt_min (by linarith) hε_floor
  exact lt_of_lt_of_le hmin_lt hlow

/-- **Concrete RSGD Grounding of the Universal `Ω(ε⁻⁴)` Lower Bound on Appendix A.1's Formula
(`main.tex:332–334, 475–478`)**: on `(ℝ, 𝓘(ℝ, ℝ))` with `R = realAddRetraction`, `f = quadRealObj`,
`f_comp = quadRealComp σ`, `P = PMF.uniformFintype (Fin 2)`, `L_r = 1`, `f_star = 0`, `x₀ = 1`,
and `constLR η_max` (`0 < η_max < 2`):
1. All standing RSGD hypotheses hold with `0 < Q₁` and `0 < Q₃Base` (and every `(b₀, γ, M, K)` with
   `0 < b₀`, `2 ≤ γ`, `0 < M`, `0 < K` satisfies the exact Theorem 4 bound with `Q₃`);
2. Whenever `(b₀, γ, M, ε)` (`0 < b₀`, `2 ≤ γ`, `1 ≤ M`, `0 < ε`) satisfies Appendix A.1's
   positivity condition `Q₃ * σ ^ 2 * (b₀ : ℝ)⁻¹ < (M : ℝ) * ε ^ 2` (which is inhabited for
   every `γ ≥ 2`, `M ≥ 1`, `ε > 0` by taking `b₀` sufficiently large), Appendix A.1's
   `sfoIncrExpEps` satisfies the universal `Ω(ε⁻⁴)` lower bound
   `((3 / 4) * Q₁ * Q₃Base * σ ^ 2) / ε ^ 4 < sfoIncrExpEps Q₁ Q₃ σ (b₀ : ℝ) (γ : ℝ) M ε`
   with problem-fixed constant `(3 / 4) * Q₁ * Q₃Base * σ ^ 2 > 0`. -/
theorem rsgd_expGrowthBSNat_constLR_sfoIncrExpEps_omega_inv_pow_four
    {σ η_max : ℝ} (hσ : 0 < σ) (hη_pos : 0 < η_max) (hη_max : η_max < 2) :
    let P := PMF.uniformFintype (Fin 2)
    let R := realAddRetraction
    let f := quadRealObj
    let f_comp := quadRealComp σ
    let x₀ : ℝ := 1
    let L_r : ℝ := 1
    let f_star : ℝ := 0
    let Q₁ : ℝ := 2 * (f x₀ - f_star) / ((2 - L_r * η_max) * η_max)
    let Q₃Base : ℝ := L_r * η_max ^ 2 / ((2 - L_r * η_max) * η_max)
    IsRetraction 𝓘(ℝ, ℝ) R ∧
      IsRetractionSmooth 𝓘(ℝ, ℝ) R f L_r ∧
      IsBoundedVarianceEstimator 𝓘(ℝ, ℝ) P f f_comp σ ∧
      (∀ x : ℝ, f_star ≤ f x) ∧
      0 < Q₁ ∧ 0 < Q₃Base ∧
      (∀ {γ M : ℕ} {ε : ℝ}, 2 ≤ γ → 1 ≤ M → 0 < ε →
        let Q₃ : ℝ := L_r * η_max ^ 2 * (γ : ℝ) / (((2 - L_r * η_max) * η_max) * ((γ : ℝ) - 1))
        ∃ b₀ : ℕ, 0 < b₀ ∧ Q₃ * σ ^ 2 * (b₀ : ℝ)⁻¹ < (M : ℝ) * ε ^ 2) ∧
      ∀ {b₀ γ M : ℕ} {ε : ℝ}, 0 < b₀ → 2 ≤ γ → 1 ≤ M → 0 < ε →
        let Q₃ : ℝ := L_r * η_max ^ 2 * (γ : ℝ) / (((2 - L_r * η_max) * η_max) * ((γ : ℝ) - 1))
        (∀ {K : ℕ}, 0 < K →
          minExpectedGradNormSq 𝓘(ℝ, ℝ) P R f f_comp x₀
            (constLR η_max) (expGrowthBSNat b₀ γ K) (M * K) ≤
            (Q₁ + (K : ℝ) * Q₃ * σ ^ 2 / (b₀ : ℝ)) / ((M * K : ℕ) : ℝ)) ∧
        (Q₃ * σ ^ 2 * (b₀ : ℝ)⁻¹ < (M : ℝ) * ε ^ 2 →
          ((3 / 4 : ℝ) * Q₁ * Q₃Base * σ ^ 2) / ε ^ 4 <
            ((3 / 4 : ℝ) * Q₁ * Q₃ * σ ^ 2) / ε ^ 4 ∧
          ((3 / 4 : ℝ) * Q₁ * Q₃ * σ ^ 2) / ε ^ 4 <
            sfoIncrExpEps Q₁ Q₃ σ (b₀ : ℝ) (γ : ℝ) M ε) := by
  dsimp only
  have hdenom : 0 < 2 - (1 : ℝ) * η_max := by linarith
  have hfx : quadRealObj 1 - 0 = 1 / 2 := by rw [quadRealObj_def]; norm_num
  have hQ₁ : 0 < 2 * (quadRealObj 1 - 0) / ((2 - 1 * η_max) * η_max) := by
    rw [hfx]; positivity
  have hQ₃Base : 0 < 1 * η_max ^ 2 / ((2 - 1 * η_max) * η_max) := by positivity
  refine ⟨isRetraction_realAddRetraction, isRetractionSmooth_quadRealObj,
    isBoundedVarianceEstimator_quadRealComp hσ, quadRealObj_nonneg, hQ₁, hQ₃Base, ?_, ?_⟩
  · intro γ M ε hγ hM hε
    have hγ_gt1 : (1 : ℝ) < (γ : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.one_lt_two hγ
    have hγ1 : 0 < (γ : ℝ) - 1 := sub_pos.mpr hγ_gt1
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    let Q₃ : ℝ := 1 * η_max ^ 2 * (γ : ℝ) / (((2 - 1 * η_max) * η_max) * ((γ : ℝ) - 1))
    have hQ₃ : 0 < Q₃ := by dsimp [Q₃]; positivity
    let b₀ : ℕ := ⌊Q₃ * σ ^ 2 / ((M : ℝ) * ε ^ 2)⌋₊ + 1
    refine ⟨b₀, Nat.succ_pos _, ?_⟩
    have hb_gt : Q₃ * σ ^ 2 / ((M : ℝ) * ε ^ 2) < (b₀ : ℝ) := by
      simpa [b₀] using Nat.lt_floor_add_one (Q₃ * σ ^ 2 / ((M : ℝ) * ε ^ 2))
    have hmul := (div_lt_iff₀ (mul_pos hM_pos (sq_pos_of_pos hε))).mp hb_gt
    have hb_pos : (0 : ℝ) < (b₀ : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    exact ((div_lt_iff₀ hb_pos).mpr (by linarith)).trans_eq' (div_eq_mul_inv _ _).symm
  · intro b₀ γ M ε hb₀ hγ hM hε
    have hγ_gt1 : (1 : ℝ) < (γ : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.one_lt_two hγ
    have hγ1 : 0 < (γ : ℝ) - 1 := sub_pos.mpr hγ_gt1
    have hγ_real : (2 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hγ
    have hb₀_pos : (0 : ℝ) < (b₀ : ℝ) := Nat.cast_pos.mpr hb₀
    let Q₃ : ℝ := 1 * η_max ^ 2 * (γ : ℝ) / (((2 - 1 * η_max) * η_max) * ((γ : ℝ) - 1))
    have hQ₃ : 0 < Q₃ := by dsimp [Q₃]; positivity
    refine ⟨fun {K} hK ↦ ?_, fun hpos ↦ ?_⟩
    · refine (rsgd_expGrowthBS_constLR isRetractionSmooth_quadRealObj
        (isBoundedVarianceEstimator_quadRealComp hσ) quadRealObj_nonneg 1
        hb₀_pos hγ_gt1 hK (Nat.mul_pos hM hK) hη_pos
        (by simpa using hη_max : η_max < 2 / (1 : ℝ))
        fun t _ ↦ (cast_expGrowthBSNat b₀ γ K t).ge).trans_eq ?_
      refine (expGrowthBS_rhs_rearrange 1 ((2 - 1 * η_max) * η_max) (2 * (quadRealObj 1 - 0))
        (1 * η_max ^ 2) (γ : ℝ) σ (b₀ : ℝ) (K : ℝ) ((M * K : ℕ) : ℝ)).trans ?_
      field_simp [hdenom.ne', hη_pos.ne', hγ1.ne', hb₀_pos.ne',
        (Nat.cast_ne_zero.mpr (Nat.mul_pos hM hK).ne')]
    · have hQ₃_lt : 1 * η_max ^ 2 / ((2 - 1 * η_max) * η_max) < Q₃ := by
        dsimp [Q₃]
        rw [show (1 : ℝ) * η_max ^ 2 * (γ : ℝ) / (((2 - 1 * η_max) * η_max) * ((γ : ℝ) - 1)) =
            (1 * η_max ^ 2 / ((2 - 1 * η_max) * η_max)) * ((γ : ℝ) / ((γ : ℝ) - 1)) by
          field_simp [hdenom.ne', hη_pos.ne', hγ1.ne']]
        exact lt_mul_of_one_lt_right hQ₃Base ((one_lt_div hγ1).mpr (by linarith))
      have hε4 : 0 < ε ^ 4 := pow_pos hε 4
      have hbase_lt :
          ((3 / 4 : ℝ) * (2 * (quadRealObj 1 - 0) / ((2 - 1 * η_max) * η_max)) *
              (1 * η_max ^ 2 / ((2 - 1 * η_max) * η_max)) * σ ^ 2) / ε ^ 4 <
            ((3 / 4 : ℝ) * (2 * (quadRealObj 1 - 0) / ((2 - 1 * η_max) * η_max)) *
              Q₃ * σ ^ 2) / ε ^ 4 := by
        refine div_lt_div_of_pos_right ?_ hε4
        have hfac : 0 < (3 / 4 : ℝ) * (2 * (quadRealObj 1 - 0) / ((2 - 1 * η_max) * η_max)) := by
          positivity
        exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hQ₃_lt hfac) (sq_pos_of_pos hσ)
      exact ⟨hbase_lt, sfoIncrExpEps_gt_inv_pow_four hQ₁ hQ₃ hσ hb₀_pos hγ_real hM hε hpos⟩

end Theorem7RSGDDisproofs

/-! ### 4. Hyperparameter Trade-Off Analysis (Section 4.3 & Appendix B) -/

/-- Gradient-norm factor `f(γ) = 1 + γ / (γ - 1)` for the exponential batch-size growth base `γ`. -/
def gammaGradFactor (γ : ℝ) : ℝ := 1 + γ / (γ - 1)

@[simp, grind =]
theorem gammaGradFactor_def (γ : ℝ) : gammaGradFactor γ = 1 + γ / (γ - 1) := by
  unfold gammaGradFactor; rfl

/-- Exact derivative `f'(γ) = -1 / (γ - 1) ^ 2` of `gammaGradFactor` for `γ ≠ 1`. -/
theorem hasDerivAt_gammaGradFactor {γ : ℝ} (hγ : γ ≠ 1) :
    HasDerivAt gammaGradFactor (-1 / (γ - 1) ^ 2) γ :=
  (((hasDerivAt_id γ).div ((hasDerivAt_id γ).sub_const 1)
    (sub_ne_zero.mpr hγ)).const_add 1).congr_deriv (by dsimp; ring)

/-- Value of `deriv gammaGradFactor γ` for `γ ≠ 1`. -/
theorem deriv_gammaGradFactor {γ : ℝ} (hγ : γ ≠ 1) :
    deriv gammaGradFactor γ = -1 / (γ - 1) ^ 2 :=
  (hasDerivAt_gammaGradFactor hγ).deriv

/-- For `1 < γ`, the derivative of `gammaGradFactor` is strictly negative. -/
theorem deriv_gammaGradFactor_lt_zero {γ : ℝ} (hγ : 1 < γ) : deriv gammaGradFactor γ < 0 := by
  rw [deriv_gammaGradFactor hγ.ne']
  exact div_neg_of_neg_of_pos neg_one_lt_zero (sq_pos_of_pos (sub_pos.mpr hγ))

/-- The gradient-norm factor `gammaGradFactor` is strictly decreasing on `(1, ∞)`. -/
theorem strictAntiOn_gammaGradFactor : StrictAntiOn gammaGradFactor (Set.Ioi 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 1)
    (fun x hx ↦ (hasDerivAt_gammaGradFactor (ne_of_gt hx)).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx; exact deriv_gammaGradFactor_lt_zero hx

/-- The SFO growth factor `γ ↦ γ ^ M` (`0 < M`) is strictly increasing on `(1, ∞)`. -/
theorem strictMonoOn_gammaPow {M : ℕ} (hM : 0 < M) :
    StrictMonoOn (fun γ : ℝ ↦ γ ^ M) (Set.Ioi 1) :=
  fun _ ha _ _ hab ↦ pow_lt_pow_left₀ hab (zero_le_one.trans (mem_Ioi.mp ha).le) hM.ne'

/-- Gradient-norm factor `1 + b₀⁻¹` with respect to the initial batch size `b₀`. -/
def b0GradFactor (b₀ : ℝ) : ℝ := 1 + b₀⁻¹

@[simp, grind =]
theorem b0GradFactor_def (b₀ : ℝ) : b0GradFactor b₀ = 1 + b₀⁻¹ := by unfold b0GradFactor; rfl

/-- The initial-batch-size gradient factor `b0GradFactor` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_b0GradFactor : StrictAntiOn b0GradFactor (Set.Ioi 0) := by
  intro a ha b _ hab; rw [b0GradFactor_def, b0GradFactor_def]; linarith [inv_strictAnti₀ ha hab]

/-- SFO complexity factor `g(x) = x ^ 3 / (x ^ 2 - 1)` with respect to the initial batch size
parameter `x = b₀`. -/
def b0SfoFactor (x : ℝ) : ℝ := x ^ 3 / (x ^ 2 - 1)

@[simp, grind =]
theorem b0SfoFactor_def (x : ℝ) : b0SfoFactor x = x ^ 3 / (x ^ 2 - 1) := by unfold b0SfoFactor; rfl

/-- Exact factored derivative `g'(x) = x ^ 2 * (x - √3) * (x + √3) / (x ^ 2 - 1) ^ 2` of
`b0SfoFactor` for `x ^ 2 ≠ 1`. -/
theorem hasDerivAt_b0SfoFactor {x : ℝ} (hx : x ^ 2 ≠ 1) :
    HasDerivAt b0SfoFactor
      (x ^ 2 * (x - Real.sqrt 3) * (x + Real.sqrt 3) / (x ^ 2 - 1) ^ 2) x := by
  have hdiv : HasDerivAt b0SfoFactor
      ((3 * x ^ (3 - 1) * 1 * (x ^ 2 - 1) - x ^ 3 * (2 * x ^ (2 - 1) * 1)) / (x ^ 2 - 1) ^ 2) x :=
    ((hasDerivAt_id x).pow 3).div (((hasDerivAt_id x).pow 2).sub_const 1) (sub_ne_zero.mpr hx)
  have hsqrt : (x - Real.sqrt 3) * (x + Real.sqrt 3) = x ^ 2 - 3 := by
    calc (x - Real.sqrt 3) * (x + Real.sqrt 3) = x ^ 2 - Real.sqrt 3 ^ 2 := by ring
      _ = x ^ 2 - 3 := by rw [Real.sq_sqrt (by norm_num)]
  exact hdiv.congr_deriv (by rw [mul_assoc (x ^ 2), hsqrt]; ring)

/-- Value of `deriv b0SfoFactor x` for `x ^ 2 ≠ 1`. -/
theorem deriv_b0SfoFactor {x : ℝ} (hx : x ^ 2 ≠ 1) :
    deriv b0SfoFactor x = x ^ 2 * (x - Real.sqrt 3) * (x + Real.sqrt 3) / (x ^ 2 - 1) ^ 2 :=
  (hasDerivAt_b0SfoFactor hx).deriv

/-- `b0SfoFactor` is decreasing (antitone) on `(1, √3]`. -/
theorem antitoneOn_b0SfoFactor_Ioc : AntitoneOn b0SfoFactor (Set.Ioc 1 (Real.sqrt 3)) := by
  have h_ne : ∀ x ∈ Set.Ioc 1 (Real.sqrt 3), x ^ 2 ≠ 1 := fun x hx ↦ ne_of_gt (by nlinarith [hx.1])
  refine antitoneOn_of_deriv_nonpos (convex_Ioc 1 (Real.sqrt 3))
    (fun x hx ↦ (hasDerivAt_b0SfoFactor (h_ne x hx)).continuousAt.continuousWithinAt) ?_
    fun x hx ↦ ?_
  · intro x hx; rw [interior_Ioc] at hx
    exact (hasDerivAt_b0SfoFactor (ne_of_gt (by nlinarith [hx.1]))).differentiableAt
      |>.differentiableWithinAt
  · rw [interior_Ioc] at hx; rw [deriv_b0SfoFactor (ne_of_gt (by nlinarith [hx.1]))]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (by linarith [hx.2]))
      (by linarith [hx.1, Real.sqrt_nonneg 3])

/-- `b0SfoFactor` is increasing (monotone) on `[√3, ∞)`. -/
theorem monotoneOn_b0SfoFactor_Ici : MonotoneOn b0SfoFactor (Set.Ici (Real.sqrt 3)) := by
  have hsqrt_gt : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h_ne : ∀ x ∈ Set.Ici (Real.sqrt 3), x ^ 2 ≠ 1 := fun x hx ↦
    ne_of_gt (by nlinarith [lt_of_lt_of_le hsqrt_gt hx])
  refine monotoneOn_of_deriv_nonneg (convex_Ici (Real.sqrt 3))
    (fun x hx ↦ (hasDerivAt_b0SfoFactor (h_ne x hx)).continuousAt.continuousWithinAt) ?_
    fun x hx ↦ ?_
  · intro x hx; rw [interior_Ici] at hx
    exact (hasDerivAt_b0SfoFactor (h_ne x hx.le)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hx; rw [deriv_b0SfoFactor (h_ne x hx.le)]
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg x) (by linarith [mem_Ioi.mp hx]))
      (by linarith [mem_Ioi.mp hx, hsqrt_gt])) (sq_nonneg _)

/-- `b0SfoFactor` is strictly increasing on `[2, ∞)` (the integer domain `b₀ ≥ 2` of initial
batch sizes). -/
theorem strictMonoOn_b0SfoFactor_Ici_two : StrictMonoOn b0SfoFactor (Set.Ici 2) := by
  have hsqrt_lt : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h_ne : ∀ x ∈ Set.Ici (2 : ℝ), x ^ 2 ≠ 1 := fun x hx ↦ ne_of_gt (by nlinarith [mem_Ici.mp hx])
  refine strictMonoOn_of_deriv_pos (convex_Ici 2)
    (fun x hx ↦ (hasDerivAt_b0SfoFactor (h_ne x hx)).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx_gt : 2 < x := hx
  have hx_ne : x ^ 2 ≠ 1 := ne_of_gt (by nlinarith)
  rw [deriv_b0SfoFactor hx_ne]
  exact div_pos (mul_pos (mul_pos (by positivity) (by linarith)) (by positivity))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hx_ne))

/-- Gradient-norm factor `x⁻¹` with respect to the number of batch-size increases `x = M`. -/
def mGradFactor (x : ℝ) : ℝ := x⁻¹

@[simp, grind =]
theorem mGradFactor_def (x : ℝ) : mGradFactor x = x⁻¹ := by unfold mGradFactor; rfl

/-- The phase-count gradient factor `mGradFactor` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_mGradFactor : StrictAntiOn mGradFactor (Set.Ioi 0) :=
  fun _ ha _ _ hab ↦ inv_strictAnti₀ ha hab

/-- SFO complexity factor `h(x) = γ ^ x / x` with respect to the number of batch-size increases
`x = M`. -/
def mSfoFactor (γ x : ℝ) : ℝ := (γ ^ x) / x

@[simp, grind =]
theorem mSfoFactor_def (γ x : ℝ) : mSfoFactor γ x = (γ ^ x) / x := by unfold mSfoFactor; rfl

/-- Exact derivative `h'(x) = γ ^ x * (x * log γ - 1) / x ^ 2` of `mSfoFactor γ` for `0 < γ` and
`x ≠ 0`. -/
theorem hasDerivAt_mSfoFactor {γ x : ℝ} (hγ : 0 < γ) (hx : x ≠ 0) :
    HasDerivAt (mSfoFactor γ) ((γ ^ x) * (x * Real.log γ - 1) / x ^ 2) x :=
  ((HasDerivAt.const_rpow hγ (hasDerivAt_id x)).div (hasDerivAt_id x) hx).congr_deriv
    (by dsimp; ring)

/-- Value of `deriv (mSfoFactor γ) x` for `0 < γ` and `x ≠ 0`. -/
theorem deriv_mSfoFactor {γ x : ℝ} (hγ : 0 < γ) (hx : x ≠ 0) :
    deriv (mSfoFactor γ) x = (γ ^ x) * (x * Real.log γ - 1) / x ^ 2 :=
  (hasDerivAt_mSfoFactor hγ hx).deriv

/-- When `1 < γ` and `(Real.log γ)⁻¹ ≤ x`, `0 ≤ deriv (mSfoFactor γ) x`. -/
theorem deriv_mSfoFactor_nonneg_of_inv_log_le {γ x : ℝ} (hγ : 1 < γ)
    (hx : (Real.log γ)⁻¹ ≤ x) : 0 ≤ deriv (mSfoFactor γ) x := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hlog : 0 < Real.log γ := Real.log_pos hγ
  have hx0 : 0 < x := lt_of_lt_of_le (inv_pos.mpr hlog) hx
  rw [deriv_mSfoFactor hγ0 hx0.ne']
  refine div_nonneg (mul_nonneg (Real.rpow_pos_of_pos hγ0 x).le ?_) (sq_nonneg x)
  have h1 : 1 ≤ x * Real.log γ :=
    (inv_mul_cancel₀ hlog.ne').symm.trans_le (mul_le_mul_of_nonneg_right hx hlog.le)
  linarith

/-- For any `1 < γ`, `mSfoFactor γ` is increasing (monotone) on `[(Real.log γ)⁻¹, ∞)`. -/
theorem monotoneOn_mSfoFactor_Ici_inv_log {γ : ℝ} (hγ : 1 < γ) :
    MonotoneOn (mSfoFactor γ) (Set.Ici (Real.log γ)⁻¹) := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hlog_pos : 0 < (Real.log γ)⁻¹ := inv_pos.mpr (Real.log_pos hγ)
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ fun x hx ↦ ?_
  · intro x hx; have hx1 : (Real.log γ)⁻¹ ≤ x := hx
    exact (hasDerivAt_mSfoFactor hγ0 (by linarith)).continuousAt.continuousWithinAt
  · intro x hx; rw [interior_Ici] at hx; have hx1 : (Real.log γ)⁻¹ < x := hx
    exact (hasDerivAt_mSfoFactor hγ0 (by linarith)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hx; exact deriv_mSfoFactor_nonneg_of_inv_log_le hγ hx.le

/-- When `Real.exp 1 ≤ γ` and `1 ≤ x`, `0 ≤ deriv (mSfoFactor γ) x`. -/
theorem deriv_mSfoFactor_nonneg {γ x : ℝ} (hγ : Real.exp 1 ≤ γ) (hx : 1 ≤ x) :
    0 ≤ deriv (mSfoFactor γ) x := by
  have hγ1 : 1 < γ := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos) hγ
  have hlog : 1 ≤ Real.log γ := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hγ
  exact deriv_mSfoFactor_nonneg_of_inv_log_le hγ1 ((inv_le_one_of_one_le₀ hlog).trans hx)

/-- When `Real.exp 1 ≤ γ`, `mSfoFactor γ` is increasing (monotone) on `[1, ∞)`. -/
theorem monotoneOn_mSfoFactor_Ici {γ : ℝ} (hγ : Real.exp 1 ≤ γ) :
    MonotoneOn (mSfoFactor γ) (Set.Ici 1) := by
  have hγ1 : 1 < γ := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos) hγ
  have hlog : 1 ≤ Real.log γ := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hγ
  exact (monotoneOn_mSfoFactor_Ici_inv_log hγ1).mono
    (fun _ hx ↦ (inv_le_one_of_one_le₀ hlog).trans hx)

end Papers.arxiv_2501_18164
