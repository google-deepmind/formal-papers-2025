module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barron Han, Danil Akhtiamov, Reza Ghane,
   Babak Hassibi, "Robust Mean Estimation With Auxiliary Samples", arXiv:2501.18095 (v2),
   https://arxiv.org/abs/2501.18095v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18095.Formulation
public import Papers.arxiv_2501_18095.MatrixOptimization

/-!
# Asymptotic Limits, Gaussian Location Dominance, and Statement Discrepancy Witnesses

This module formalizes univariate norm unification, Wasserstein-radius limits, relative efficiency
against the target-only sample mean, the isotropic Gaussian location comparison, and concrete
witnesses for statement discrepancies under standard Lean axioms for Barron Han, Danil Akhtiamov,
Reza Ghane, and Babak Hassibi, *Robust Mean Estimation With Auxiliary Samples*
(`arXiv:2501.18095v2`).

## Main declarations

- **Univariate (`d = 1`) norm unification**:
  `optWeightFrobenius_one`, `optWeightOp_one`, `optRiskFrobenius_one`, `optRiskOp_one`,
  `exactOptWeightFrobenius_one`, `exactOptWeightOp_one`, `exactOptRiskFrobenius_one`,
  `exactOptRiskOp_one`.
- **Wasserstein-radius limits (`ε → ∞` and `ε → 0⁺`)**:
  `tendsto_optWeightFrobenius_atTop`, `tendsto_optWeightTrace_atTop`, `tendsto_optWeightOp_atTop`,
  `tendsto_optWeightFrobenius_nhdsWithin_zero`, `tendsto_optWeightTrace_nhdsWithin_zero`,
  `tendsto_optWeightOp_nhdsWithin_zero`.
- **Relative efficiency and strict improvement over target-only averaging**:
  `mul_optRiskTrace_eq_ratio`, `worstCaseRiskFrobenius_targetOnly`, `worstCaseRiskTrace_targetOnly`,
  `worstCaseRiskOp_targetOnly`, `mul_optRiskTrace_lt_one`, `mul_exactOptRiskTrace_lt_one`,
  `optRiskFrobenius_lt_sqrt_div`, `exactOptRiskFrobenius_lt_sqrt_div`, `optRiskOp_lt_dim_div`,
  `exactOptRiskOp_lt_dim_div`.
- **Gaussian location model, estimator MSE formulas, and dominance**:
  `targetOnlyEstimator`, `pooledSampleEstimator`, `optimalFrobeniusEstimator`,
  `isHomoscedasticFeasibleFrobenius_gaussianLocation`, `estimatorMSE_targetOnly_gaussianLocation`,
  `estimatorMSE_pooled_gaussianLocation`, `estimatorMSE_optimalFrobenius_gaussianLocation`,
  `estimatorMSE_optimalFrobenius_lt_targetOnly`, `estimatorMSE_optimalFrobenius_lt_pooled`,
  `section5_gaussianLocation_benchmark`.
- **Standing-assumption-compliant statement discrepancy witnesses**:
  `paperReportedRiskFrobenius_counterexample`, `unrestricted_minimax_strict_gap_section5`.

## Source correspondence

- `template_isit25.tex`, Section III (`\label{sec:main}`,
  lines 276–285): dimension-dependence discussion, `ε → ∞` behavior, relative efficiency display
  equation (12) (lines 281–283), and strict improvement over the target sample mean (line 576).
- `template_isit25.tex`, Section V (`\label{sec:sim}`, lines 563–572): isotropic Gaussian
  location comparison at
  `d = 200, n = 20, N = 1000, ε = 1, δ = 1` and `ε → 0⁺` / `ε → ∞` regimes.

## Formalization Notes

- In display equation (7) of `\label{thm: main}` (line 246), clearing `\epsilon^2 / \delta^2` from
  `\label{eq: second_obj}` introduces an extra `\epsilon^2` factor in `\epsilon^2 n N`
  (`paperReportedRiskFrobenius_counterexample`).
- In `\label{thm: main}`, and `\label{cor: op}` (lines 237–274), the stated
  closed-form risk expressions reflect the homoscedastic `N → ∞` covariance approximation in
  Section IV (line 349); for every finite `N ≥ 1` (including `d = 200, n = 20, N = 1000, ε = 1,
  δ = 1`), the unrestricted finite-`N` minimax risk strictly exceeds `optRisk*` and the
  homoscedastic weight is strictly suboptimal (`unrestricted_minimax_strict_gap_section5`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal NNReal InnerProductSpace MatrixOrder

namespace Papers.arxiv_2501_18095

/-! ### 1. Univariate (`d = 1`) Norm Unification, Radius Limits, and Relative Efficiency -/

/-- In dimension `d = 1`, `optWeightFrobenius` coincides with `optWeightTrace`. -/
@[simp]
theorem optWeightFrobenius_one (n N : ℕ) (ε δ : ℝ) :
    optWeightFrobenius 1 n N ε δ = optWeightTrace n N ε δ := by
  rw [optWeightFrobenius_eq_homAuxPenalty, optWeightTrace_eq_homAuxPenalty, Nat.cast_one,
    Real.sqrt_one]

/-- In dimension `d = 1`, `optWeightOp` coincides with `optWeightTrace`. -/
@[simp]
theorem optWeightOp_one (n N : ℕ) (ε δ : ℝ) :
    optWeightOp 1 n N ε δ = optWeightTrace n N ε δ := by
  rw [optWeightOp_eq_homAuxPenalty, optWeightTrace_eq_homAuxPenalty, Nat.cast_one]

/-- In dimension `d = 1`, `optRiskFrobenius` coincides with `optRiskTrace`. -/
@[simp]
theorem optRiskFrobenius_one (n N : ℕ) (ε δ : ℝ) :
    optRiskFrobenius 1 n N ε δ = optRiskTrace n N ε δ := by
  rw [optRiskFrobenius_def, optRiskTrace_def, Nat.cast_one, Real.sqrt_one, one_mul, mul_one]

/-- In dimension `d = 1`, `optRiskOp` coincides with `optRiskTrace`. -/
@[simp]
theorem optRiskOp_one (n N : ℕ) (ε δ : ℝ) :
    optRiskOp 1 n N ε δ = optRiskTrace n N ε δ := by
  rw [optRiskOp_def, optRiskTrace_def, Nat.cast_one, one_mul, mul_one]

/-- In dimension `d = 1`, `exactOptWeightFrobenius` coincides with `exactOptWeightTrace`. -/
@[simp]
theorem exactOptWeightFrobenius_one (n N : ℕ) (ε δ : ℝ) :
    exactOptWeightFrobenius 1 n N ε δ = exactOptWeightTrace n N ε δ := by
  rw [exactOptWeightFrobenius_def, exactOptWeightTrace_def, Nat.cast_one, Real.sqrt_one]

/-- In dimension `d = 1`, `exactOptWeightOp` coincides with `exactOptWeightTrace`. -/
@[simp]
theorem exactOptWeightOp_one (n N : ℕ) (ε δ : ℝ) :
    exactOptWeightOp 1 n N ε δ = exactOptWeightTrace n N ε δ := by
  rw [exactOptWeightOp_def, exactOptWeightTrace_def, Nat.cast_one]

/-- In dimension `d = 1`, `exactOptRiskFrobenius` coincides with `exactOptRiskTrace`. -/
@[simp]
theorem exactOptRiskFrobenius_one (n N : ℕ) (ε δ : ℝ) :
    exactOptRiskFrobenius 1 n N ε δ = exactOptRiskTrace n N ε δ := by
  rw [exactOptRiskFrobenius_def, exactOptRiskTrace_def, Nat.cast_one, Real.sqrt_one]

/-- In dimension `d = 1`, `exactOptRiskOp` coincides with `exactOptRiskTrace`. -/
@[simp]
theorem exactOptRiskOp_one (n N : ℕ) (ε δ : ℝ) :
    exactOptRiskOp 1 n N ε δ = exactOptRiskTrace n N ε δ := by
  rw [exactOptRiskOp_def, exactOptRiskTrace_def, Nat.cast_one]

private lemma tendsto_homWeight_atTop {n N : ℕ} {c δ : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hc : 0 < c) (hδ : 0 < δ) :
    Tendsto (fun ε : ℝ ↦ homAuxPenalty N c ε δ / (homAuxPenalty N c ε δ + c / n))
      atTop (nhds 1) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hq : 0 < c / n := div_pos hc hn'
  have hr : 0 < c / N := div_pos hc hN'
  have hinv_sq : Tendsto (fun ε : ℝ ↦ (ε⁻¹ : ℝ) ^ 2) atTop (nhds 0) := by
    simpa only [zero_pow two_ne_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  have hlow : Tendsto (fun ε : ℝ ↦ 1 - c / n * δ ^ 2 * (ε⁻¹ : ℝ) ^ 2) atTop (nhds 1) := by
    simpa only [mul_zero, sub_zero] using
      tendsto_const_nhds.sub (hinv_sq.const_mul (c / n * δ ^ 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
    have hp : 0 < homAuxPenalty N c ε δ := homAuxPenalty_pos hN hc.le hε hδ
    have hden : 0 < homAuxPenalty N c ε δ + c / n := add_pos hp hq
    have hεd : 0 < ε ^ 2 / δ ^ 2 := div_pos (sq_pos_of_pos hε) (sq_pos_of_pos hδ)
    have hle : (c / n) / (homAuxPenalty N c ε δ + c / n) ≤ (c / n) / (ε ^ 2 / δ ^ 2) := by
      refine div_le_div_of_nonneg_left hq.le hεd ?_
      rw [homAuxPenalty_def]
      linarith
    have h1 : 1 - homAuxPenalty N c ε δ / (homAuxPenalty N c ε δ + c / n) =
        (c / n) / (homAuxPenalty N c ε δ + c / n) := by
      field_simp [hden.ne']
      ring
    have h2 : (c / n) / (ε ^ 2 / δ ^ 2) = c / n * δ ^ 2 * (ε⁻¹ : ℝ) ^ 2 := by
      field_simp [hε.ne', hδ.ne']
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
    have hp : 0 < homAuxPenalty N c ε δ := homAuxPenalty_pos hN hc.le hε hδ
    exact (div_le_one (add_pos hp hq)).mpr (le_add_of_nonneg_right hq.le)

private lemma homWeight_sub_pooled {n N : ℕ} {c ε δ : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hc : 0 < c) (hε : 0 < ε) (hδ : 0 < δ) :
    homAuxPenalty N c ε δ / (homAuxPenalty N c ε δ + c / n) - (n : ℝ) / (n + N) =
      (ε ^ 2 / δ ^ 2) * (c / n) /
        ((homAuxPenalty N c ε δ + c / n) * (c / N + c / n)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hden : 0 < homAuxPenalty N c ε δ + c / n :=
    add_pos (homAuxPenalty_pos hN hc.le hε hδ) (div_pos hc hn')
  have hden0 : 0 < c / N + c / n := add_pos (div_pos hc hN') (div_pos hc hn')
  rw [homAuxPenalty_def]
  field_simp [hden.ne', hden0.ne', (add_pos hn' hN').ne', hc.ne', hn'.ne', hN'.ne', hδ.ne']
  ring

private lemma tendsto_homWeight_nhdsWithin_zero {n N : ℕ} {c δ : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hc : 0 < c) (hδ : 0 < δ) :
    Tendsto (fun ε : ℝ ↦ homAuxPenalty N c ε δ / (homAuxPenalty N c ε δ + c / n))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((n : ℝ) / (n + N))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hden0 : 0 < c / N + c / n := add_pos (div_pos hc hN') (div_pos hc hn')
  have hsq : Tendsto (fun ε : ℝ ↦ ε ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [zero_pow two_ne_zero] using
      ((continuous_pow 2 : Continuous fun ε : ℝ ↦ ε ^ 2).tendsto 0).mono_left nhdsWithin_le_nhds
  let K : ℝ := (c / n) / (δ ^ 2 * (c / N + c / n) ^ 2)
  have hup : Tendsto (fun ε : ℝ ↦ (n : ℝ) / (n + N) + K * ε ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((n : ℝ) / (n + N))) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hsq.const_mul K)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hpos : 0 < (ε ^ 2 / δ ^ 2) * (c / n) /
        ((homAuxPenalty N c ε δ + c / n) * (c / N + c / n)) :=
      div_pos (mul_pos (div_pos (sq_pos_of_pos hε) (sq_pos_of_pos hδ)) (div_pos hc hn'))
        (mul_pos (add_pos (homAuxPenalty_pos hN hc.le hε hδ) (div_pos hc hn')) hden0)
    linarith [homWeight_sub_pooled hn hN hc hε hδ]
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hεd : 0 < ε ^ 2 / δ ^ 2 := div_pos (sq_pos_of_pos hε) (sq_pos_of_pos hδ)
    have hden_ge : (c / N + c / n) ^ 2 ≤ (homAuxPenalty N c ε δ + c / n) * (c / N + c / n) := by
      rw [sq, homAuxPenalty_def]
      exact mul_le_mul_of_nonneg_right (by linarith) hden0.le
    have hle : (ε ^ 2 / δ ^ 2) * (c / n) / ((homAuxPenalty N c ε δ + c / n) * (c / N + c / n)) ≤
        K * ε ^ 2 := by
      refine (div_le_div_of_nonneg_left (mul_pos hεd (div_pos hc hn')).le
        (sq_pos_of_pos hden0) hden_ge).trans_eq ?_
      dsimp only [K]
      field_simp [hδ.ne', hden0.ne']
    linarith [homWeight_sub_pooled hn hN hc hε hδ]

/-- As `ε → ∞`, `optWeightFrobenius d n N ε δ` converges to `1` (disregarding auxiliary samples). -/
theorem tendsto_optWeightFrobenius_atTop {d n N : ℕ} {δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hδ : 0 < δ) :
    Tendsto (fun ε : ℝ ↦ optWeightFrobenius d n N ε δ) atTop (nhds 1) := by
  simp_rw [optWeightFrobenius_eq_homAuxPenalty]
  exact tendsto_homWeight_atTop hn hN (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)) hδ

/-- As `ε → ∞`, `optWeightTrace n N ε δ` converges to `1` (disregarding auxiliary samples). -/
theorem tendsto_optWeightTrace_atTop {n N : ℕ} {δ : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hδ : 0 < δ) :
    Tendsto (fun ε : ℝ ↦ optWeightTrace n N ε δ) atTop (nhds 1) := by
  simp_rw [optWeightTrace_eq_homAuxPenalty]
  exact tendsto_homWeight_atTop hn hN one_pos hδ

/-- As `ε → ∞`, `optWeightOp d n N ε δ` converges to `1` (disregarding auxiliary samples). -/
theorem tendsto_optWeightOp_atTop {d n N : ℕ} {δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hδ : 0 < δ) :
    Tendsto (fun ε : ℝ ↦ optWeightOp d n N ε δ) atTop (nhds 1) := by
  simp_rw [optWeightOp_eq_homAuxPenalty]
  exact tendsto_homWeight_atTop hn hN (Nat.cast_pos.mpr hd) hδ

/-- As `ε → 0⁺`, `optWeightFrobenius d n N ε δ` converges to the pooled sample weight
`n / (n + N)`. -/
theorem tendsto_optWeightFrobenius_nhdsWithin_zero {d n N : ℕ} {δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hδ : 0 < δ) :
    Tendsto (fun ε : ℝ ↦ optWeightFrobenius d n N ε δ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((n : ℝ) / (n + N))) := by
  simp_rw [optWeightFrobenius_eq_homAuxPenalty]
  exact tendsto_homWeight_nhdsWithin_zero hn hN (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)) hδ

/-- As `ε → 0⁺`, `optWeightTrace n N ε δ` converges to the pooled sample weight `n / (n + N)`. -/
theorem tendsto_optWeightTrace_nhdsWithin_zero {n N : ℕ} {δ : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hδ : 0 < δ) :
    Tendsto (fun ε : ℝ ↦ optWeightTrace n N ε δ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((n : ℝ) / (n + N))) := by
  simp_rw [optWeightTrace_eq_homAuxPenalty]
  exact tendsto_homWeight_nhdsWithin_zero hn hN one_pos hδ

/-- As `ε → 0⁺`, `optWeightOp d n N ε δ` converges to the pooled sample weight `n / (n + N)`. -/
theorem tendsto_optWeightOp_nhdsWithin_zero {d n N : ℕ} {δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hδ : 0 < δ) :
    Tendsto (fun ε : ℝ ↦ optWeightOp d n N ε δ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((n : ℝ) / (n + N))) := by
  simp_rw [optWeightOp_eq_homAuxPenalty]
  exact tendsto_homWeight_nhdsWithin_zero hn hN (Nat.cast_pos.mpr hd) hδ

/-- **Relative efficiency identity**: for `0 < n, N, ε, δ`, the ratio `n * optRiskTrace n N ε δ`
between optimal robust trace risk and the target-only sample-mean risk `1 / n` equals
`(δ² / ε² + N) / (δ² / ε² * (1 + N / n) + N)`. -/
theorem mul_optRiskTrace_eq_ratio {n N : ℕ} {ε δ : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    (n : ℝ) * optRiskTrace n N ε δ =
      (δ ^ 2 / ε ^ 2 + N) / (δ ^ 2 / ε ^ 2 * (1 + (N : ℝ) / n) + N) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hden₁ : 0 < δ ^ 2 / ε ^ 2 * ((n : ℝ) + N) + n * N := by positivity
  have hden₂ : 0 < δ ^ 2 / ε ^ 2 * (1 + (N : ℝ) / n) + N := by positivity
  rw [optRiskTrace_def, mul_div_assoc', div_eq_div_iff hden₁.ne' hden₂.ne']
  field_simp [hn'.ne', hε.ne']

private lemma momentMSE_targetOnly_eq {d : ℕ} (n N : ℕ)
    (μX μZ : EuclideanSpace ℝ (Fin d)) (SX SZ : Matrix (Fin d) (Fin d) ℝ) :
    momentMSE n N (1 : Matrix (Fin d) (Fin d) ℝ) 0 μX μZ SX SZ = (n : ℝ)⁻¹ * SX.trace := by
  rw [momentMSE_def]
  simp [Matrix.toLpLin_one]

private lemma iSup_moment_targetOnly_eq {d n N : ℕ} {c : ℝ} (ε : ℝ) {δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hc : 0 < c) (hδ : 0 < δ)
    (Φ : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (htr : ∀ SX : Matrix (Fin d) (Fin d) ℝ, SX.PosSemidef → SX.trace ≤ c * Φ SX)
    (hS0 : ((c * δ ^ 2 / d) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
      Φ ((c * δ ^ 2 / d) • 1) = δ ^ 2) :
    (⨆ (μX : EuclideanSpace ℝ (Fin d)) (μZ : EuclideanSpace ℝ (Fin d))
      (SX : Matrix (Fin d) (Fin d) ℝ) (SZ : Matrix (Fin d) (Fin d) ℝ)
      (_ : IsMomentFeasible ε μX μZ SX SZ) (_ : δ ^ 2 ≤ Φ SX),
      ENNReal.ofReal (momentMSE n N 1 0 μX μZ SX SZ / Φ SX)) = ENNReal.ofReal (c / n) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun μX μZ ↦ iSup₂_le fun SX SZ ↦ iSup_le fun hfeas ↦ iSup_le fun hΦ ↦ ?_
    have hΦ_pos : 0 < Φ SX := (sq_pos_of_pos hδ).trans_le hΦ
    refine ENNReal.ofReal_le_ofReal ?_
    rw [momentMSE_targetOnly_eq, mul_div_assoc, div_eq_inv_mul c n]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hΦ_pos).mpr (htr SX hfeas.1))
      (inv_nonneg.mpr hn'.le)
  · let S₀ : Matrix (Fin d) (Fin d) ℝ := (c * δ ^ 2 / d) • 1
    have hfeas0 : IsMomentFeasible ε 0 0 S₀ S₀ := by
      rw [isMomentFeasible_iff]
      refine ⟨hS0.1, hS0.1, ?_⟩
      rw [MeasureTheory.gaussianWassersteinSq_self hS0.1]
      exact sq_nonneg ε
    have htr0 : S₀.trace = c * δ ^ 2 := by
      dsimp only [S₀]
      rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
        div_mul_cancel₀ _ hd'.ne']
    have hval : momentMSE n N 1 0 0 0 S₀ S₀ / Φ S₀ = c / n := by
      rw [momentMSE_targetOnly_eq, htr0, hS0.2]
      field_simp [hδ.ne', hn'.ne']
    rw [← hval]
    exact le_iSup_of_le 0 <| le_iSup_of_le 0 <| le_iSup_of_le S₀ <| le_iSup_of_le S₀ <|
      le_iSup_of_le hfeas0 <| le_iSup_of_le hS0.2.symm.le le_rfl

/-- Worst-case Frobenius-normalized risk of the target-only sample mean `linearEstimator 1 0`
equals `√d / n`. -/
theorem worstCaseRiskFrobenius_targetOnly {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 ≤ ε) (hδ : 0 < δ) :
    worstCaseRiskFrobenius n N ε δ (1 : Matrix (Fin d) (Fin d) ℝ) 0 =
      ENNReal.ofReal (Real.sqrt d / n) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd'
  have hf : (Real.sqrt d * δ ^ 2 / d : ℝ) = δ ^ 2 / Real.sqrt d := by
    conv_lhs => arg 2; rw [(Real.sq_sqrt hd'.le).symm]
    field_simp [hsd.ne']
  obtain ⟨hpsd, hnorm, -⟩ := trace_smul_one_eq_sqrt_dim_mul_frobeniusNorm hd (sq_nonneg δ)
  rw [worstCaseRiskFrobenius_eq_iSup_moment hn hN hε δ 1 0]
  exact iSup_moment_targetOnly_eq ε hd hn hsd hδ frobeniusNorm
    (fun SX _ ↦ trace_le_sqrt_dim_mul_frobeniusNorm SX)
    ⟨hf ▸ hpsd, by rw [frobeniusNorm_def, hf]; exact hnorm⟩

/-- Worst-case trace-normalized risk of the target-only sample mean `linearEstimator 1 0`
equals `1 / n`. -/
theorem worstCaseRiskTrace_targetOnly {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 ≤ ε) (hδ : 0 < δ) :
    worstCaseRiskTrace n N ε δ (1 : Matrix (Fin d) (Fin d) ℝ) 0 = ENNReal.ofReal (1 / n) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [worstCaseRiskTrace_eq_iSup_moment hn hN hε δ 1 0]
  refine iSup_moment_targetOnly_eq ε hd hn one_pos hδ Matrix.trace
    (fun SX _ ↦ by rw [one_mul]) ⟨Matrix.PosSemidef.one.smul (by positivity), ?_⟩
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, one_mul,
    div_mul_cancel₀ _ hd'.ne']

/-- Worst-case operator-norm-normalized risk of the target-only sample mean `linearEstimator 1 0`
equals `d / n`. -/
theorem worstCaseRiskOp_targetOnly {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 ≤ ε) (hδ : 0 < δ) :
    worstCaseRiskOp n N ε δ (1 : Matrix (Fin d) (Fin d) ℝ) 0 =
      ENNReal.ofReal ((d : ℝ) / n) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hop : ((d : ℝ) * δ ^ 2 / d : ℝ) = δ ^ 2 := mul_div_cancel_left₀ (δ ^ 2) hd'.ne'
  obtain ⟨hpsd, hnorm, -, -⟩ :=
    trace_mul_smul_one_eq_trace_mul_spectralNorm hd (1 : Matrix (Fin d) (Fin d) ℝ) (sq_nonneg δ)
  rw [worstCaseRiskOp_eq_iSup_moment hn hN hε δ 1 0]
  exact iSup_moment_targetOnly_eq ε hd hn hd' hδ spectralNorm
    (fun _ hX ↦ trace_le_dim_mul_spectralNorm hX)
    ⟨hop.symm ▸ hpsd, by rw [spectralNorm_def, hop]; exact hnorm⟩

private lemma harmonic_lt_right {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p * q / (p + q) < q := by
  rw [div_lt_iff₀ (add_pos hp hq)]
  nlinarith [sq_pos_of_pos hq]

/-- Optimal auxiliary weighting strictly improves normalized Frobenius risk over target-only
averaging (`optRiskFrobenius d n N ε δ < √d / n`) in the homoscedastic regime. -/
theorem optRiskFrobenius_lt_sqrt_div {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    optRiskFrobenius d n N ε δ < Real.sqrt d / n := by
  have hc : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  rw [optRiskFrobenius_eq_homAuxPenalty hd hn hN hε hδ]
  exact harmonic_lt_right (homAuxPenalty_pos hN hc.le hε hδ) (div_pos hc (Nat.cast_pos.mpr hn))

/-- Optimal auxiliary weighting strictly improves normalized Frobenius risk over target-only
averaging (`exactOptRiskFrobenius d n N ε δ < √d / n`) in the unrestricted finite-`N` regime. -/
theorem exactOptRiskFrobenius_lt_sqrt_div {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    exactOptRiskFrobenius d n N ε δ < Real.sqrt d / n := by
  have hc : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  rw [exactOptRiskFrobenius_def, exactOptRiskGen_def]
  exact harmonic_lt_right (exactAuxPenalty_pos hN hc hε hδ) (div_pos hc (Nat.cast_pos.mpr hn))

/-- Optimal auxiliary weighting strictly improves normalized trace risk over target-only averaging
(`optRiskTrace n N ε δ < 1 / n`) in the homoscedastic regime. -/
theorem optRiskTrace_lt_one_div {n N : ℕ} {ε δ : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    optRiskTrace n N ε δ < 1 / n := by
  rw [optRiskTrace_eq_homAuxPenalty hn hN hε hδ]
  exact harmonic_lt_right (homAuxPenalty_pos hN zero_le_one hε hδ)
    (div_pos one_pos (Nat.cast_pos.mpr hn))

/-- Optimal auxiliary weighting strictly improves normalized trace risk over target-only averaging
(`exactOptRiskTrace n N ε δ < 1 / n`) in the unrestricted finite-`N` regime. -/
theorem exactOptRiskTrace_lt_one_div {n N : ℕ} {ε δ : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    exactOptRiskTrace n N ε δ < 1 / n := by
  rw [exactOptRiskTrace_def, exactOptRiskGen_def]
  exact harmonic_lt_right (exactAuxPenalty_pos hN one_pos hε hδ)
    (div_pos one_pos (Nat.cast_pos.mpr hn))

/-- Relative efficiency `n * optRiskTrace n N ε δ < 1` for all positive parameters. -/
theorem mul_optRiskTrace_lt_one {n N : ℕ} {ε δ : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    (n : ℝ) * optRiskTrace n N ε δ < 1 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact (lt_div_iff₀' hn').mp (optRiskTrace_lt_one_div hn hN hε hδ)

/-- Relative efficiency `n * exactOptRiskTrace n N ε δ < 1` for all positive parameters in the
unrestricted finite-`N` regime. -/
theorem mul_exactOptRiskTrace_lt_one {n N : ℕ} {ε δ : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    (n : ℝ) * exactOptRiskTrace n N ε δ < 1 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact (lt_div_iff₀' hn').mp (exactOptRiskTrace_lt_one_div hn hN hε hδ)

/-- Optimal auxiliary weighting strictly improves normalized operator-norm risk over target-only
averaging (`optRiskOp d n N ε δ < d / n`) in the homoscedastic regime. -/
theorem optRiskOp_lt_dim_div {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    optRiskOp d n N ε δ < (d : ℝ) / n := by
  have hc : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [optRiskOp_eq_homAuxPenalty hd hn hN hε hδ]
  exact harmonic_lt_right (homAuxPenalty_pos hN hc.le hε hδ) (div_pos hc (Nat.cast_pos.mpr hn))

/-- Optimal auxiliary weighting strictly improves normalized operator-norm risk over target-only
averaging (`exactOptRiskOp d n N ε δ < d / n`) in the unrestricted finite-`N` regime. -/
theorem exactOptRiskOp_lt_dim_div {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    exactOptRiskOp d n N ε δ < (d : ℝ) / n := by
  have hc : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [exactOptRiskOp_def, exactOptRiskGen_def]
  exact harmonic_lt_right (exactAuxPenalty_pos hN hc hε hδ) (div_pos hc (Nat.cast_pos.mpr hn))

/-! ### 2. Isotropic Gaussian Location Model and Estimator Dominance -/

/-- Target-only sample-mean estimator `X̄ = linearEstimator 1 0 X Z`. -/
def targetOnlyEstimator (d n N : ℕ) :
    (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) :=
  linearEstimator 1 0

/-- Definitional expansion of `targetOnlyEstimator`. -/
theorem targetOnlyEstimator_def (d n N : ℕ) :
    targetOnlyEstimator d n N = linearEstimator (d := d) (n := n) (N := N) 1 0 := rfl

/-- Evaluation of `targetOnlyEstimator` on sample tuples `X` and `Z`. -/
@[simp, grind =]
theorem targetOnlyEstimator_apply {d n N : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Z : Fin N → EuclideanSpace ℝ (Fin d)) :
    targetOnlyEstimator d n N X Z = sampleAverage X := by
  rw [targetOnlyEstimator_def, linearEstimator_apply]
  simp [Matrix.toLpLin_one]

/-- Naive pooled sample-mean estimator `(n / (n + N)) X̄ + (N / (n + N)) Z̄`. -/
def pooledSampleEstimator (d n N : ℕ) :
    (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) :=
  linearEstimator (((n : ℝ) / (n + N)) • 1) (((N : ℝ) / (n + N)) • 1)

/-- Definitional expansion of `pooledSampleEstimator`. -/
theorem pooledSampleEstimator_def (d n N : ℕ) :
    pooledSampleEstimator d n N =
      linearEstimator (d := d) (n := n) (N := N)
        (((n : ℝ) / (n + N)) • 1) (((N : ℝ) / (n + N)) • 1) := rfl

/-- Evaluation of `pooledSampleEstimator` on sample tuples `X` and `Z`. -/
@[simp, grind =]
theorem pooledSampleEstimator_apply {d n N : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Z : Fin N → EuclideanSpace ℝ (Fin d)) :
    pooledSampleEstimator d n N X Z =
      ((n : ℝ) / (n + N)) • sampleAverage X + ((N : ℝ) / (n + N)) • sampleAverage Z := by
  rw [pooledSampleEstimator_def, linearEstimator_apply]
  simp [Matrix.toLpLin_one]

/-- Optimal Frobenius-normalized weighted linear estimator `s X̄ + (1 - s) Z̄` with
`s = optWeightFrobenius d n N ε δ`. -/
def optimalFrobeniusEstimator (d n N : ℕ) (ε δ : ℝ) :
    (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) :=
  linearEstimator (optWeightFrobenius d n N ε δ • 1) ((1 - optWeightFrobenius d n N ε δ) • 1)

/-- Definitional expansion of `optimalFrobeniusEstimator`. -/
theorem optimalFrobeniusEstimator_def (d n N : ℕ) (ε δ : ℝ) :
    optimalFrobeniusEstimator d n N ε δ =
      linearEstimator (d := d) (n := n) (N := N)
        (optWeightFrobenius d n N ε δ • 1) ((1 - optWeightFrobenius d n N ε δ) • 1) := rfl

/-- Evaluation of `optimalFrobeniusEstimator` on sample tuples `X` and `Z`. -/
@[simp, grind =]
theorem optimalFrobeniusEstimator_apply {d n N : ℕ} {ε δ : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Z : Fin N → EuclideanSpace ℝ (Fin d)) :
    optimalFrobeniusEstimator d n N ε δ X Z =
      optWeightFrobenius d n N ε δ • sampleAverage X +
        (1 - optWeightFrobenius d n N ε δ) • sampleAverage Z := by
  rw [optimalFrobeniusEstimator_def, linearEstimator_apply]
  simp [Matrix.toLpLin_one]

private lemma memLp_two_id_multivariateGaussian {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    MemLp id 2 (multivariateGaussian μ S) :=
  ((isFeasiblePair_multivariateGaussian_iff le_rfl hS hS).mpr
    (by rw [MeasureTheory.gaussianWassersteinSq_self hS, zero_pow two_ne_zero])).2.2.1

private lemma gaussianLocation_cov_props {d : ℕ} (hd : 0 < d) (δ : ℝ) :
    let σ : ℝ := δ ^ 2 / Real.sqrt d
    let S : Matrix (Fin d) (Fin d) ℝ := σ • 1
    S.PosSemidef ∧ frobeniusNorm S = δ ^ 2 ∧ S.trace = Real.sqrt d * δ ^ 2 := by
  obtain ⟨hpsd, hnorm, htr⟩ := trace_smul_one_eq_sqrt_dim_mul_frobeniusNorm hd (sq_nonneg δ)
  exact ⟨hpsd, by rw [frobeniusNorm_def]; exact hnorm, htr⟩

private lemma estimatorMSE_scalar_gaussianLocation {d n N : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hN : 0 < N) (μP μQ : EuclideanSpace ℝ (Fin d)) (δ s : ℝ) :
    let σ : ℝ := δ ^ 2 / Real.sqrt d
    let P := multivariateGaussian μP (σ • 1)
    let Q := multivariateGaussian μQ (σ • 1)
    estimatorMSE n N P Q (linearEstimator (s • 1) ((1 - s) • 1)) =
      (n : ℝ)⁻¹ * s ^ 2 * (Real.sqrt d * δ ^ 2) +
        (N : ℝ)⁻¹ * (1 - s) ^ 2 * (Real.sqrt d * δ ^ 2) +
        (1 - s) ^ 2 * ‖μP - μQ‖ ^ 2 := by
  intro σ P Q
  obtain ⟨hS_psd, -, hS_tr⟩ := gaussianLocation_cov_props hd δ
  rw [estimatorMSE_linearEstimator_eq_momentMSE hn hN _ _
      (memLp_two_id_multivariateGaussian μP hS_psd)
      (memLp_two_id_multivariateGaussian μQ hS_psd),
    integral_id_multivariateGaussian, integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian _ hS_psd,
    TauCeti.Probability.covMatrix_multivariateGaussian _ hS_psd, momentMSE_def]
  have hbias : (s • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin μP +
      ((1 - s) • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin μQ - μP =
      -(1 - s) • (μP - μQ) := by
    simp only [map_smul, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply]
    module
  have hnorm : ‖-(1 - s) • (μP - μQ)‖ ^ 2 = (1 - s) ^ 2 * ‖μP - μQ‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
  have hsmul (t : ℝ) :
      ((t • (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ * (t • 1) * (σ • 1)).trace =
        t ^ 2 * (Real.sqrt d * δ ^ 2) := by
    rw [Matrix.transpose_smul, Matrix.transpose_one, smul_mul_smul_comm, Matrix.one_mul, ← sq,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, hS_tr]
  rw [hbias, hnorm, hsmul s, hsmul (1 - s)]
  ring

/-- **Isotropic Gaussian location feasibility and exact invariants**: for `P = N(μP, σ I)` and
`Q = N(μQ, σ I)` with `σ = δ² / √d` and `‖μP - μQ‖ = ε` (`0 < d`), the pair `(P, Q)` satisfies
`IsHomoscedasticFeasibleFrobenius ε δ P Q` (and hence `IsFeasibleFrobenius ε δ P Q`), with exact
Wasserstein distance `W₂(P, Q) = ε` and covariance Frobenius norm `‖S_X‖_F = δ²`. -/
theorem isHomoscedasticFeasibleFrobenius_gaussianLocation {d : ℕ} {ε δ : ℝ}
    {μP μQ : EuclideanSpace ℝ (Fin d)} (hd : 0 < d) (hμ : ‖μP - μQ‖ = ε) :
    let σ : ℝ := δ ^ 2 / Real.sqrt d
    let P := multivariateGaussian μP (σ • 1)
    let Q := multivariateGaussian μQ (σ • 1)
    IsHomoscedasticFeasibleFrobenius ε δ P Q ∧ IsFeasibleFrobenius ε δ P Q ∧
      (TauCeti.wassersteinEDist 2 P Q).toReal = ε ∧
      frobeniusNorm (TauCeti.covMatrix P) = δ ^ 2 := by
  intro σ P Q
  have hε_nn : 0 ≤ ε := hμ ▸ norm_nonneg (μP - μQ)
  obtain ⟨hS_psd, hS_norm, -⟩ := gaussianLocation_cov_props hd δ
  have hcovP : TauCeti.covMatrix P = σ • 1 :=
    TauCeti.Probability.covMatrix_multivariateGaussian μP hS_psd
  have hcovQ : TauCeti.covMatrix Q = σ • 1 :=
    TauCeti.Probability.covMatrix_multivariateGaussian μQ hS_psd
  have hgw : TauCeti.gaussianWassersteinSq μP μQ (σ • 1) (σ • 1) = ε ^ 2 := by
    rw [gaussianWassersteinSq_same_cov μP μQ hS_psd, hμ]
  have hw_edist : TauCeti.wassersteinEDist 2 P Q = ENNReal.ofReal ε := by
    rw [MeasureTheory.wassersteinEDist_two_multivariateGaussian_of_posSemidef hS_psd hS_psd μP μQ,
      hgw, Real.sqrt_sq hε_nn]
  have hpair : IsFeasiblePair ε P Q :=
    (isFeasiblePair_multivariateGaussian_iff hε_nn hS_psd hS_psd).mpr hgw.le
  have hfnorm : frobeniusNorm (TauCeti.covMatrix P) = δ ^ 2 := by rw [hcovP, hS_norm]
  have hfeas : IsFeasibleFrobenius ε δ P Q := ⟨hpair, hfnorm.symm.le⟩
  refine ⟨⟨hfeas, hcovQ.trans hcovP.symm⟩, hfeas, ?_, hfnorm⟩
  rw [hw_edist, ENNReal.toReal_ofReal hε_nn]

/-- **Exact MSE of `targetOnlyEstimator` in the isotropic Gaussian location model**:
`MSE(X̄) = √d * δ² / n` (`= d * σ / n`). -/
theorem estimatorMSE_targetOnly_gaussianLocation {d n N : ℕ} (hd : 0 < d) (hn : 0 < n)
    (μP μQ : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    let σ : ℝ := δ ^ 2 / Real.sqrt d
    let P := multivariateGaussian μP (σ • 1)
    let Q := multivariateGaussian μQ (σ • 1)
    estimatorMSE n N P Q (targetOnlyEstimator d n N) = Real.sqrt d * δ ^ 2 / n := by
  intro σ P Q
  obtain ⟨hS_psd, -, hS_tr⟩ := gaussianLocation_cov_props hd δ
  rw [targetOnlyEstimator_def,
    estimatorMSE_targetSampleMean hn (memLp_two_id_multivariateGaussian μP hS_psd),
    TauCeti.Probability.covMatrix_multivariateGaussian μP hS_psd, hS_tr, div_eq_inv_mul]

/-- **Exact MSE of `pooledSampleEstimator` in the isotropic Gaussian location model**:
`MSE = √d * δ² / (n + N) + (N / (n + N))² * ε²`. -/
theorem estimatorMSE_pooled_gaussianLocation {d n N : ℕ} {ε δ : ℝ}
    {μP μQ : EuclideanSpace ℝ (Fin d)} (hd : 0 < d) (hn : 0 < n) (hN : 0 < N)
    (hμ : ‖μP - μQ‖ = ε) :
    let σ : ℝ := δ ^ 2 / Real.sqrt d
    let P := multivariateGaussian μP (σ • 1)
    let Q := multivariateGaussian μQ (σ • 1)
    estimatorMSE n N P Q (pooledSampleEstimator d n N) =
      Real.sqrt d * δ ^ 2 / (n + N) + ((N : ℝ) / (n + N)) ^ 2 * ε ^ 2 := by
  intro σ P Q
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum_pos : (0 : ℝ) < n + N := add_pos hn' hN'
  have h1s : (N : ℝ) / (n + N) = 1 - (n : ℝ) / (n + N) := by
    field_simp [hsum_pos.ne']; ring
  rw [pooledSampleEstimator_def, h1s,
    estimatorMSE_scalar_gaussianLocation hd hn hN μP μQ δ ((n : ℝ) / (n + N)), hμ, ← h1s]
  field_simp [hn'.ne', hN'.ne', hsum_pos.ne']

private lemma quad_penalty_min_eq {P Q t : ℝ} (hPQ : P + Q ≠ 0) :
    P * (1 - t) ^ 2 + Q * t ^ 2 = P * Q / (P + Q) + (P + Q) * (t - P / (P + Q)) ^ 2 := by
  field_simp [hPQ]; ring

/-- **Exact MSE of `optimalFrobeniusEstimator` in the isotropic Gaussian location model**:
`MSE = δ² * optRiskFrobenius d n N ε δ`. -/
theorem estimatorMSE_optimalFrobenius_gaussianLocation {d n N : ℕ} {ε δ : ℝ}
    {μP μQ : EuclideanSpace ℝ (Fin d)} (hd : 0 < d) (hn : 0 < n) (hN : 0 < N)
    (hε : 0 < ε) (hδ : 0 < δ) (hμ : ‖μP - μQ‖ = ε) :
    let σ : ℝ := δ ^ 2 / Real.sqrt d
    let P := multivariateGaussian μP (σ • 1)
    let Q := multivariateGaussian μQ (σ • 1)
    estimatorMSE n N P Q (optimalFrobeniusEstimator d n N ε δ) =
      δ ^ 2 * optRiskFrobenius d n N ε δ := by
  intro σ P Q
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  set s := optWeightFrobenius d n N ε δ
  set pen := homAuxPenalty N (Real.sqrt d) ε δ
  have hden : 0 < pen + Real.sqrt d / n :=
    add_pos (homAuxPenalty_pos hN hc.le hε hδ) (div_pos hc hn')
  have hquad : pen * (1 - s) ^ 2 + (Real.sqrt d / n) * s ^ 2 = optRiskFrobenius d n N ε δ := by
    rw [quad_penalty_min_eq hden.ne', ← optWeightFrobenius_eq_homAuxPenalty d n N ε δ,
      sub_self, zero_pow two_ne_zero, mul_zero, add_zero,
      optRiskFrobenius_eq_homAuxPenalty hd hn hN hε hδ]
  rw [optimalFrobeniusEstimator_def, estimatorMSE_scalar_gaussianLocation hd hn hN μP μQ δ s, hμ,
    ← hquad]
  dsimp only [pen]
  rw [homAuxPenalty_def]
  field_simp [hn'.ne', hN'.ne', hδ.ne']
  ring

/-- **Strict dominance of `optimalFrobeniusEstimator` over `targetOnlyEstimator`** across all
positive parameters `0 < d, n, N, ε, δ` in the isotropic Gaussian location model. -/
theorem estimatorMSE_optimalFrobenius_lt_targetOnly {d n N : ℕ} {ε δ : ℝ}
    {μP μQ : EuclideanSpace ℝ (Fin d)} (hd : 0 < d) (hn : 0 < n) (hN : 0 < N)
    (hε : 0 < ε) (hδ : 0 < δ) (hμ : ‖μP - μQ‖ = ε) :
    let σ : ℝ := δ ^ 2 / Real.sqrt d
    let P := multivariateGaussian μP (σ • 1)
    let Q := multivariateGaussian μQ (σ • 1)
    estimatorMSE n N P Q (optimalFrobeniusEstimator d n N ε δ) <
      estimatorMSE n N P Q (targetOnlyEstimator d n N) := by
  intro σ P Q
  rw [estimatorMSE_optimalFrobenius_gaussianLocation hd hn hN hε hδ hμ,
    estimatorMSE_targetOnly_gaussianLocation hd hn μP μQ δ]
  have hlt := mul_lt_mul_of_pos_left (optRiskFrobenius_lt_sqrt_div hd hn hN hε hδ)
    (sq_pos_of_pos hδ)
  linarith [show δ ^ 2 * (Real.sqrt d / n) = Real.sqrt d * δ ^ 2 / n by ring]

/-- **Strict dominance of `optimalFrobeniusEstimator` over `pooledSampleEstimator`** across all
positive parameters `0 < d, n, N, ε, δ` in the isotropic Gaussian location model. -/
theorem estimatorMSE_optimalFrobenius_lt_pooled {d n N : ℕ} {ε δ : ℝ}
    {μP μQ : EuclideanSpace ℝ (Fin d)} (hd : 0 < d) (hn : 0 < n) (hN : 0 < N)
    (hε : 0 < ε) (hδ : 0 < δ) (hμ : ‖μP - μQ‖ = ε) :
    let σ : ℝ := δ ^ 2 / Real.sqrt d
    let P := multivariateGaussian μP (σ • 1)
    let Q := multivariateGaussian μQ (σ • 1)
    estimatorMSE n N P Q (optimalFrobeniusEstimator d n N ε δ) <
      estimatorMSE n N P Q (pooledSampleEstimator d n N) := by
  intro σ P Q
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hsum_pos : (0 : ℝ) < n + N := add_pos hn' hN'
  set pen := homAuxPenalty N (Real.sqrt d) ε δ
  set sp : ℝ := (n : ℝ) / (n + N)
  set so : ℝ := optWeightFrobenius d n N ε δ
  have hden : 0 < pen + Real.sqrt d / n :=
    add_pos (homAuxPenalty_pos hN hc.le hε hδ) (div_pos hc hn')
  have hden0 : 0 < Real.sqrt d / N + Real.sqrt d / n := add_pos (div_pos hc hN') (div_pos hc hn')
  have hso : so = pen / (pen + Real.sqrt d / n) := optWeightFrobenius_eq_homAuxPenalty d n N ε δ
  have hpool_eq : estimatorMSE n N P Q (pooledSampleEstimator d n N) =
      δ ^ 2 * (pen * (1 - sp) ^ 2 + (Real.sqrt d / n) * sp ^ 2) := by
    have h1s : (N : ℝ) / (n + N) = 1 - sp := by dsimp only [sp]; field_simp [hsum_pos.ne']; ring
    rw [pooledSampleEstimator_def, h1s, estimatorMSE_scalar_gaussianLocation hd hn hN μP μQ δ sp,
      hμ]
    dsimp only [pen]
    rw [homAuxPenalty_def]
    field_simp [hn'.ne', hN'.ne', hδ.ne']
    ring
  have hdiff : pen * (1 - sp) ^ 2 + (Real.sqrt d / n) * sp ^ 2 =
      optRiskFrobenius d n N ε δ + (pen + Real.sqrt d / n) * (sp - so) ^ 2 := by
    rw [quad_penalty_min_eq hden.ne', ← hso,
      optRiskFrobenius_eq_homAuxPenalty hd hn hN hε hδ]
  have hne : so - sp ≠ 0 := by
    rw [hso, homWeight_sub_pooled hn hN hc hε hδ]
    exact (div_pos (mul_pos (div_pos (sq_pos_of_pos hε) (sq_pos_of_pos hδ)) (div_pos hc hn'))
      (mul_pos hden hden0)).ne'
  have hsp_ne : sp - so ≠ 0 := fun h0 ↦ hne (by linarith)
  have hpos : 0 < δ ^ 2 * ((pen + Real.sqrt d / n) * (sp - so) ^ 2) :=
    mul_pos (sq_pos_of_pos hδ) (mul_pos hden (sq_pos_of_ne_zero hsp_ne))
  rw [estimatorMSE_optimalFrobenius_gaussianLocation hd hn hN hε hδ hμ, hpool_eq, hdiff, mul_add]
  linarith

/-- **Concrete Gaussian location benchmark (`d = 200, n = 20, N = 1000, ε = 1, δ = 1`)**:
joint intended-domain non-vacuity and strict MSE dominance at the paper's numerical simulation
parameters. -/
theorem section5_gaussianLocation_benchmark :
    let μP : EuclideanSpace ℝ (Fin 200) := 0
    let μQ : EuclideanSpace ℝ (Fin 200) := EuclideanSpace.single ⟨0, by decide⟩ 1
    let σ : ℝ := 1 / Real.sqrt 200
    let P : Measure (EuclideanSpace ℝ (Fin 200)) := multivariateGaussian μP (σ • 1)
    let Q : Measure (EuclideanSpace ℝ (Fin 200)) := multivariateGaussian μQ (σ • 1)
    IsHomoscedasticFeasibleFrobenius 1 1 P Q ∧ IsFeasibleFrobenius 1 1 P Q ∧
      (TauCeti.wassersteinEDist 2 P Q).toReal = 1 ∧
      frobeniusNorm (TauCeti.covMatrix P) = 1 ∧
      estimatorMSE 20 1000 P Q (optimalFrobeniusEstimator 200 20 1000 1 1) <
        estimatorMSE 20 1000 P Q (pooledSampleEstimator 200 20 1000) ∧
      estimatorMSE 20 1000 P Q (optimalFrobeniusEstimator 200 20 1000 1 1) <
        estimatorMSE 20 1000 P Q (targetOnlyEstimator 200 20 1000) := by
  intro μP μQ σ P Q
  have hd : 0 < (200 : ℕ) := by decide
  have hn : 0 < (20 : ℕ) := by decide
  have hN : 0 < (1000 : ℕ) := by decide
  have hμ : ‖μP - μQ‖ = 1 := by
    dsimp only [μP, μQ]
    rw [zero_sub, norm_neg]
    exact (PiLp.norm_single (p := 2) (β := fun _ : Fin 200 ↦ ℝ) ⟨0, hd⟩ (1 : ℝ)).trans norm_one
  have hσ : σ = (1 : ℝ) ^ 2 / Real.sqrt (200 : ℕ) := by
    dsimp only [σ]; norm_num
  have hfeas := isHomoscedasticFeasibleFrobenius_gaussianLocation (δ := 1) hd hμ
  have hpool := estimatorMSE_optimalFrobenius_lt_pooled hd hn hN one_pos one_pos hμ
  have htarg := estimatorMSE_optimalFrobenius_lt_targetOnly hd hn hN one_pos one_pos hμ
  dsimp only at hfeas hpool htarg
  rw [← hσ] at hfeas hpool htarg
  exact ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2.trans (one_pow 2), hpool, htarg⟩

/-! ### 3. Standing-Assumption-Compliant Statement Discrepancy Witnesses -/

private lemma momentMSE_eq_bias_add_var {d : ℕ} (n N : ℕ) (A B : Matrix (Fin d) (Fin d) ℝ)
    (μX μZ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) :
    momentMSE n N A B μX μZ S₁ S₂ =
      ‖A.toEuclideanLin μX + B.toEuclideanLin μZ - μX‖ ^ 2 +
        (n : ℝ)⁻¹ * (Aᵀ * A * S₁).trace + (N : ℝ)⁻¹ * (Bᵀ * B * S₂).trace := by
  rw [momentMSE_def]; ring

private lemma iInf_unrestricted_eq_and_lt_of_ne {d n N : ℕ} {ε δ sOpt rOpt : ℝ}
    (hr_pos : 0 < rOpt)
    {wcRisk : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ≥0∞}
    {Φ Φraw : Matrix (Fin d) (Fin d) ℝ → ℝ} (hΦ : ∀ S, Φ S = Φraw S)
    (hmom : ∀ A B, wcRisk A B =
      ⨆ (μX : EuclideanSpace ℝ (Fin d)) (μZ : EuclideanSpace ℝ (Fin d))
        (SX : Matrix (Fin d) (Fin d) ℝ) (SZ : Matrix (Fin d) (Fin d) ℝ)
        (_ : IsMomentFeasible ε μX μZ SX SZ) (_ : δ ^ 2 ≤ Φ SX),
        ENNReal.ofReal (momentMSE n N A B μX μZ SX SZ / Φ SX))
    (hgreat : IsGreatest
      { y : ℝ | ∃ (μX μZ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ),
          S₁.PosSemidef ∧ S₂.PosSemidef ∧
          TauCeti.gaussianWassersteinSq μX μZ S₁ S₂ ≤ ε ^ 2 ∧ δ ^ 2 ≤ Φraw S₁ ∧
          y = (‖(sOpt • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin μX +
              (1 - sOpt • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin μZ - μX‖ ^ 2 +
            (n : ℝ)⁻¹ * ((sOpt • 1)ᵀ * (sOpt • 1) * S₁).trace +
            (N : ℝ)⁻¹ * ((1 - sOpt • 1)ᵀ * (1 - sOpt • 1) * S₂).trace) / Φraw S₁ } rOpt)
    (huniq : ∀ {A B : Matrix (Fin d) (Fin d) ℝ},
      (A, B) ≠ (sOpt • 1, 1 - sOpt • 1) →
      ∃ (μX μZ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ),
        S₁.PosSemidef ∧ S₂.PosSemidef ∧
        TauCeti.gaussianWassersteinSq μX μZ S₁ S₂ ≤ ε ^ 2 ∧ δ ^ 2 ≤ Φraw S₁ ∧
        rOpt < (‖A.toEuclideanLin μX + B.toEuclideanLin μZ - μX‖ ^ 2 +
          (n : ℝ)⁻¹ * (Aᵀ * A * S₁).trace + (N : ℝ)⁻¹ * (Bᵀ * B * S₂).trace) / Φraw S₁) :
    (⨅ (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ), wcRisk A B) =
        ENNReal.ofReal rOpt ∧
      (∀ {A B : Matrix (Fin d) (Fin d) ℝ}, (A, B) ≠ (sOpt • 1, 1 - sOpt • 1) →
        (⨅ (A' : Matrix (Fin d) (Fin d) ℝ) (B' : Matrix (Fin d) (Fin d) ℝ), wcRisk A' B') <
          wcRisk A B) := by
  have hwc_opt_le : wcRisk (sOpt • 1) (1 - sOpt • 1) ≤ ENNReal.ofReal rOpt := by
    rw [hmom]
    refine iSup₂_le fun μX μZ ↦ iSup₂_le fun SX SZ ↦ iSup_le fun hfeas ↦ iSup_le fun hδΦ ↦ ?_
    exact ENNReal.ofReal_le_ofReal (hgreat.2 ⟨μX, μZ, SX, SZ, hfeas.1, hfeas.2.1, hfeas.2.2,
      hΦ SX ▸ hδΦ, by rw [momentMSE_eq_bias_add_var, hΦ]⟩)
  have hlt_of_ne : ∀ {A B : Matrix (Fin d) (Fin d) ℝ}, (A, B) ≠ (sOpt • 1, 1 - sOpt • 1) →
      ENNReal.ofReal rOpt < wcRisk A B := fun {A B} hne ↦ by
    obtain ⟨μX, μZ, S₁, S₂, hX, hZ, hw, hδS, hgt⟩ := huniq hne
    rw [hmom]
    have hlt_enn : ENNReal.ofReal rOpt < ENNReal.ofReal (momentMSE n N A B μX μZ S₁ S₂ / Φ S₁) := by
      rw [momentMSE_eq_bias_add_var, hΦ]
      exact (ENNReal.ofReal_lt_ofReal_iff (hr_pos.trans hgt)).mpr hgt
    exact hlt_enn.trans_le (le_iSup_of_le μX <| le_iSup_of_le μZ <| le_iSup_of_le S₁ <|
      le_iSup_of_le S₂ <| le_iSup_of_le ⟨hX, hZ, hw⟩ <| le_iSup_of_le (by rwa [hΦ]) le_rfl)
  have hmin_eq :
      (⨅ (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ), wcRisk A B) =
        ENNReal.ofReal rOpt := by
    refine le_antisymm ((iInf₂_le (sOpt • 1) (1 - sOpt • 1)).trans hwc_opt_le)
      (le_iInf₂ fun A B ↦ ?_)
    by_cases hAB : (A, B) = (sOpt • 1, 1 - sOpt • 1)
    · rcases Prod.mk.inj hAB with ⟨rfl, rfl⟩
      obtain ⟨μX, μZ, S₁, S₂, hX, hZ, hw, hδS, heq⟩ := hgreat.1
      rw [hmom, show ENNReal.ofReal rOpt =
          ENNReal.ofReal (momentMSE n N (sOpt • 1) (1 - sOpt • 1) μX μZ S₁ S₂ / Φ S₁) by
        rw [momentMSE_eq_bias_add_var, hΦ, ← heq]]
      exact le_iSup_of_le μX <| le_iSup_of_le μZ <| le_iSup_of_le S₁ <| le_iSup_of_le S₂ <|
        le_iSup_of_le ⟨hX, hZ, hw⟩ <| le_iSup_of_le (by rwa [hΦ]) le_rfl
    · exact (hlt_of_ne hAB).le
  exact ⟨hmin_eq, fun hne ↦ hmin_eq ▸ hlt_of_ne hne⟩

private lemma homMinimaxFrobenius_ge_optRisk {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    ENNReal.ofReal (optRiskFrobenius d n N ε δ) ≤
      homoscedasticMinimaxRiskFrobenius d n N ε δ := by
  set sOpt := optWeightFrobenius d n N ε δ
  set rOpt := optRiskFrobenius d n N ε δ
  rw [homoscedasticMinimaxRiskFrobenius_def]
  refine le_iInf₂ fun A B ↦ ?_
  rw [homoscedasticWorstCaseRiskFrobenius_eq_iSup_moment hn hN hε.le δ A B]
  by_cases hAB : (A, B) = (sOpt • 1, 1 - sOpt • 1)
  · rcases Prod.mk.inj hAB with ⟨rfl, rfl⟩
    obtain ⟨μX, μZ, S₁, hX, hμ, hδS, heq⟩ :=
      (isGreatest_homoscedastic_frobenius hd hn hN hε hδ).1
    rw [show ENNReal.ofReal rOpt =
        ENNReal.ofReal (momentMSE n N (sOpt • 1) (1 - sOpt • 1) μX μZ S₁ S₁ / frobeniusNorm S₁) by
      rw [momentMSE_eq_bias_add_var, frobeniusNorm_def, ← heq]]
    exact le_iSup_of_le μX <| le_iSup_of_le μZ <| le_iSup_of_le S₁ <| le_iSup_of_le hX <|
      le_iSup_of_le hμ <| le_iSup_of_le (by rwa [frobeniusNorm_def]) le_rfl
  · obtain ⟨μX, μZ, S₁, hX, hμ, hδS, hgt⟩ :=
      exists_homoscedastic_pair_gt_optRiskFrobenius hd hn hN hε hδ hAB
    have hle : ENNReal.ofReal rOpt ≤
        ENNReal.ofReal (momentMSE n N A B μX μZ S₁ S₁ / frobeniusNorm S₁) := by
      rw [momentMSE_eq_bias_add_var, frobeniusNorm_def]; exact ENNReal.ofReal_le_ofReal hgt.le
    exact hle.trans (le_iSup_of_le μX <| le_iSup_of_le μZ <| le_iSup_of_le S₁ <|
      le_iSup_of_le hX <| le_iSup_of_le hμ <| le_iSup_of_le (by rwa [frobeniusNorm_def]) le_rfl)

private lemma homWeight_pair_ne_exact {d n N : ℕ} {c ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hc : 0 < c) (hε : 0 < ε) (hδ : 0 < δ) :
    ((homAuxPenalty N c ε δ / (homAuxPenalty N c ε δ + c / n)) • (1 : Matrix (Fin d) (Fin d) ℝ),
      (1 : Matrix (Fin d) (Fin d) ℝ) -
        (homAuxPenalty N c ε δ / (homAuxPenalty N c ε δ + c / n)) • 1) ≠
      (exactOptWeightGen n N c ε δ • 1, 1 - exactOptWeightGen n N c ε δ • 1) := by
  have hp₁ : 0 < homAuxPenalty N c ε δ := homAuxPenalty_pos hN hc.le hε hδ
  have hq : 0 < c / n := div_pos hc (Nat.cast_pos.mpr hn)
  have hlt_pen : homAuxPenalty N c ε δ < exactAuxPenalty N c ε δ :=
    homAuxPenalty_lt_exactAuxPenalty hN hc hε hδ
  have hlt_w : homAuxPenalty N c ε δ / (homAuxPenalty N c ε δ + c / n) <
      exactOptWeightGen n N c ε δ := by
    rw [exactOptWeightGen_def, div_lt_div_iff₀ (add_pos hp₁ hq) (add_pos (hp₁.trans hlt_pen) hq)]
    nlinarith [mul_pos (sub_pos.mpr hlt_pen) hq]
  intro heq
  have hent := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M ⟨0, hd⟩ ⟨0, hd⟩) (Prod.mk.inj heq).1
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hent
  exact hlt_w.ne hent

/-- **Concrete witness for the extra `ε²` denominator factor in `paperReportedRiskFrobenius`**:
at `d = 1, n = 1, N = 1000, ε = 2, δ = 1` (satisfying `d ≥ 1`, `n ≥ 1`, `N = 1000 ≫ 1`, `ε > 0`,
`δ > 0`), `paperReportedRiskFrobenius 1 1 1000 2 1 = 4001 / 17001` strictly understates
`optRiskFrobenius 1 1 1000 2 1 = 4001 / 5001` and disagrees with both
`homoscedasticMinimaxRiskFrobenius` and `minimaxRiskFrobenius`. -/
theorem paperReportedRiskFrobenius_counterexample :
    paperReportedRiskFrobenius 1 1 1000 2 1 = 4001 / 17001 ∧
      optRiskFrobenius 1 1 1000 2 1 = 4001 / 5001 ∧
      paperReportedRiskFrobenius 1 1 1000 2 1 < optRiskFrobenius 1 1 1000 2 1 ∧
      homoscedasticMinimaxRiskFrobenius 1 1 1000 2 1 ≠
        ENNReal.ofReal (paperReportedRiskFrobenius 1 1 1000 2 1) ∧
      minimaxRiskFrobenius 1 1 1000 2 1 ≠
        ENNReal.ofReal (paperReportedRiskFrobenius 1 1 1000 2 1) := by
  have hpap : paperReportedRiskFrobenius 1 1 1000 2 1 = 4001 / 17001 := by
    rw [paperReportedRiskFrobenius_def, Nat.cast_one, Real.sqrt_one]; norm_num
  have hopt : optRiskFrobenius 1 1 1000 2 1 = 4001 / 5001 := by
    rw [optRiskFrobenius_def, Nat.cast_one, Real.sqrt_one]; norm_num
  have hlt : paperReportedRiskFrobenius 1 1 1000 2 1 < optRiskFrobenius 1 1 1000 2 1 := by
    rw [hpap, hopt]; norm_num
  have hlt_enn : ENNReal.ofReal (paperReportedRiskFrobenius 1 1 1000 2 1) <
      ENNReal.ofReal (optRiskFrobenius 1 1 1000 2 1) :=
    (ENNReal.ofReal_lt_ofReal_iff (by rw [hopt]; norm_num)).mpr hlt
  have hhom_gt : ENNReal.ofReal (paperReportedRiskFrobenius 1 1 1000 2 1) <
      homoscedasticMinimaxRiskFrobenius 1 1 1000 2 1 :=
    hlt_enn.trans_le (homMinimaxFrobenius_ge_optRisk (by decide) (by decide) (by decide)
      (by norm_num) one_pos)
  have hmin_gt : ENNReal.ofReal (paperReportedRiskFrobenius 1 1 1000 2 1) <
      minimaxRiskFrobenius 1 1 1000 2 1 :=
    hhom_gt.trans_le (homoscedasticMinimaxRiskFrobenius_le_minimaxRiskFrobenius 1 1 1000 2 1)
  exact ⟨hpap, hopt, hlt, hhom_gt.ne', hmin_gt.ne'⟩

/-- **Strict finite-`N` gap between homoscedastic expressions and unrestricted minimax risk at
`d = 200, n = 20, N = 1000, ε = 1, δ = 1`**: under all standing assumptions of the paper
(`d = 200 ≥ 1`, `n = 20 ≥ 1`, `N = 1000 ≫ 1`, `ε = 1 > 0`, `δ = 1 > 0`), the unrestricted minimax
risks strictly exceed `optRisk*` across all three covariance normalizations (with exact rational
values `1001 / 21020 < 1000 / 20999` in the trace case), and each homoscedastic weight `optWeight*`
is strictly suboptimal for the unrestricted finite-`N` objective. -/
theorem unrestricted_minimax_strict_gap_section5 :
    ENNReal.ofReal (optRiskFrobenius 200 20 1000 1 1) < minimaxRiskFrobenius 200 20 1000 1 1 ∧
      optRiskTrace 20 1000 1 1 = 1001 / 21020 ∧
      exactOptRiskTrace 20 1000 1 1 = 1000 / 20999 ∧
      ENNReal.ofReal (optRiskTrace 20 1000 1 1) < minimaxRiskTrace 200 20 1000 1 1 ∧
      ENNReal.ofReal (optRiskOp 200 20 1000 1 1) < minimaxRiskOp 200 20 1000 1 1 ∧
      minimaxRiskFrobenius 200 20 1000 1 1 <
        worstCaseRiskFrobenius 20 1000 1 1
          (optWeightFrobenius 200 20 1000 1 1 • (1 : Matrix (Fin 200) (Fin 200) ℝ))
          (1 - optWeightFrobenius 200 20 1000 1 1 • 1) ∧
      minimaxRiskTrace 200 20 1000 1 1 <
        worstCaseRiskTrace 20 1000 1 1
          (optWeightTrace 20 1000 1 1 • (1 : Matrix (Fin 200) (Fin 200) ℝ))
          (1 - optWeightTrace 20 1000 1 1 • 1) ∧
      minimaxRiskOp 200 20 1000 1 1 <
        worstCaseRiskOp 20 1000 1 1
          (optWeightOp 200 20 1000 1 1 • (1 : Matrix (Fin 200) (Fin 200) ℝ))
          (1 - optWeightOp 200 20 1000 1 1 • 1) := by
  have hd : 0 < (200 : ℕ) := by decide
  have hn : 0 < (20 : ℕ) := by decide
  have hN : 0 < (1000 : ℕ) := by decide
  obtain ⟨hminF, hsubF⟩ := iInf_unrestricted_eq_and_lt_of_ne
    (exactOptRiskFrobenius_pos hd hn hN one_pos one_pos) frobeniusNorm_def
    (fun A B ↦ worstCaseRiskFrobenius_eq_iSup_moment hn hN zero_le_one 1 A B)
    (isGreatest_unrestricted_frobenius hd hn hN one_pos one_pos)
    (fun hne ↦ exists_unrestricted_pair_gt_exactOptRiskFrobenius hd hn hN one_pos one_pos hne)
  obtain ⟨hminT, hsubT⟩ := iInf_unrestricted_eq_and_lt_of_ne
    (exactOptRiskTrace_pos hn hN one_pos one_pos) (fun _ ↦ rfl)
    (fun A B ↦ worstCaseRiskTrace_eq_iSup_moment (d := 200) hn hN zero_le_one 1 A B)
    (isGreatest_unrestricted_trace hd hn hN one_pos one_pos)
    (fun hne ↦ exists_unrestricted_pair_gt_exactOptRiskTrace hd hn hN one_pos one_pos hne)
  obtain ⟨hminO, hsubO⟩ := iInf_unrestricted_eq_and_lt_of_ne
    (exactOptRiskOp_pos hd hn hN one_pos one_pos) spectralNorm_def
    (fun A B ↦ worstCaseRiskOp_eq_iSup_moment hn hN zero_le_one 1 A B)
    (isGreatest_unrestricted_op hd hn hN one_pos one_pos)
    (fun hne ↦ exists_unrestricted_pair_gt_exactOptRiskOp hd hn hN one_pos one_pos hne)
  rw [← minimaxRiskFrobenius_def] at hminF hsubF
  rw [← minimaxRiskTrace_def] at hminT hsubT
  rw [← minimaxRiskOp_def] at hminO hsubO
  have htr_ex : exactOptRiskTrace 20 1000 1 1 = 1000 / 20999 := by
    rw [exactOptRiskTrace_eq_optRiskTrace_sub_one hn (by decide) one_pos one_pos (by norm_num),
      show 1000 - 1 = 999 by rfl, optRiskTrace_def]
    norm_num
  refine ⟨?_, by rw [optRiskTrace_def]; norm_num, htr_ex, ?_, ?_, hsubF ?_, hsubT ?_, hsubO ?_⟩
  · rw [hminF]
    exact (ENNReal.ofReal_lt_ofReal_iff (exactOptRiskFrobenius_pos hd hn hN one_pos one_pos)).mpr
      (optRiskFrobenius_lt_exactOptRiskFrobenius hd hn hN one_pos one_pos)
  · rw [hminT]
    exact (ENNReal.ofReal_lt_ofReal_iff (exactOptRiskTrace_pos hn hN one_pos one_pos)).mpr
      (optRiskTrace_lt_exactOptRiskTrace hn hN one_pos one_pos)
  · rw [hminO]
    exact (ENNReal.ofReal_lt_ofReal_iff (exactOptRiskOp_pos hd hn hN one_pos one_pos)).mpr
      (optRiskOp_lt_exactOptRiskOp hd hn hN one_pos one_pos)
  · rw [optWeightFrobenius_eq_homAuxPenalty, exactOptWeightFrobenius_def]
    exact homWeight_pair_ne_exact hd hn hN (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)) one_pos one_pos
  · rw [optWeightTrace_eq_homAuxPenalty, exactOptWeightTrace_def]
    exact homWeight_pair_ne_exact hd hn hN one_pos one_pos one_pos
  · rw [optWeightOp_eq_homAuxPenalty, exactOptWeightOp_def]
    exact homWeight_pair_ne_exact hd hn hN (Nat.cast_pos.mpr hd) one_pos one_pos

end Papers.arxiv_2501_18095

end

end
