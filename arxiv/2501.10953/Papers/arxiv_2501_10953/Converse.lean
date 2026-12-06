/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, Aaron B. Wagner, "Channel
   Coding for Gaussian Channels With Mean and Variance Constraints", arXiv:2501.10953v2,
   https://arxiv.org/abs/2501.10953v2, DOI: https://doi.org/10.1109/tit.2025.3614670. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10953.ConverseBounds
public import Papers.arxiv_2501_10953.KFunction

/-!
# Converse Result for AWGN Channels with Mean and Variance Cost Constraints

Lean 4 formalization under standard Lean axioms of the asymptotic converse result in Section IV of
`main.tex` (`arXiv:2501.10953`, Theorem 2,
`\label{Converse_Theorem}`, `(\ref{upper_bound_V=0})` and `(\ref{lower_bound_V=0})`) for all
`V ≥ 0`, building on the finite-blocklength meta-converse, partition, and Berry–Esseen bounds in
`Papers.«arxiv-2501.10953».ConverseBounds`.

## Main declarations

In `namespace Papers.«arxiv-2501.10953»`:
* `exists_metaConverseSupInf_awgn_tail_le`: uniform minimax information-spectrum tail upper bound
  (`(\ref{iskosocrmain})`) in terms of `KFun` for all `V ≥ 0`.
* `converse_rate_eventually_le`: eventual second-order upper bound on
  `(log M*(n, ε, Γ, V) - n * C(Γ)) / √n` for `ε ∈ (0, 1)`, `0 < N`, `0 < Γ`, and `0 ≤ V`.
* `converse_rate_limsup_le_of_bounded`: `Filter.limsup` second-order rate converse
  (`(\ref{upper_bound_V=0})`) given lower boundedness (`IsBoundedUnder (· ≥ ·)`).
* `converse_errorProb_ge`: unconditional `Filter.liminf` lower bound on minimum average error
  probability `infAvgErrorProb n (C(Γ) + r / √n) Γ V N` (`(\ref{lower_bound_V=0})`).

## Source correspondence

In `namespace Papers.«arxiv-2501.10953»`:
* Mean/variance shift and `KFun` bound (`(\ref{aaronerr1})`, `(\ref{aaronerr2})`, `(\ref{bzuyv})`,
  `(\ref{finbhikarle})`, `(\ref{iskosocrmain})`): `exists_metaConverseSupInf_awgn_tail_le`.
* Theorem 2 (`\label{Converse_Theorem}`, `(\ref{upper_bound_V=0})`, `(\ref{lower_bound_V=0})`):
  `converse_rate_eventually_le`, `converse_rate_limsup_le_of_bounded`, `converse_errorProb_ge`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2501_10953

open InformationTheory

/-! ### 1. Mean/variance shift and uniform `KFun` tail bound (`(\ref{iskosocrmain})`) -/

section KFunTailBound

private lemma exists_beta_pos_of_pos {N Γ V Δ η₀ : ℝ} (hN : 0 < N) (hΓ : 0 < Γ) (hV : 0 < V)
    (hΔ : 0 < Δ) (hη₀ : 0 < η₀) :
    ∃ β : ℝ, 0 < β ∧ tauBeta N Γ β ≤ η₀ ∧ tauBeta N Γ β < awgnDispersion N Γ ∧
      (∀ t : ℝ, |1 / √(awgnDispersion N Γ) - 1 / √(psiBeta N Γ β t)| ≤
        Δ / (awgnCapacityCostDeriv N Γ * √V)) ∧
      (∀ t : ℝ, |1 / awgnDispersion N Γ - 1 / psiBeta N Γ β t| ≤
        (Δ / 2) / (awgnCapacityCostDeriv N Γ ^ 2 * V)) := by
  have hVΓ : 0 < awgnDispersion N Γ := awgnDispersion_pos hN hΓ
  have hGN : 0 < N + Γ := add_pos hN hΓ
  have hC' : 0 < awgnCapacityCostDeriv N Γ := awgnCapacityCostDeriv_pos (add_pos hΓ hN)
  let e1 : ℝ := Δ / (awgnCapacityCostDeriv N Γ * √V)
  let e2 : ℝ := (Δ / 2) / (awgnCapacityCostDeriv N Γ ^ 2 * V)
  have he1 : 0 < e1 := by positivity
  have he2 : 0 < e2 := by positivity
  have hc_inv : ContinuousAt (fun x : ℝ ↦ (1 : ℝ) / x) (awgnDispersion N Γ) :=
    continuousAt_const.div continuousAt_id hVΓ.ne'
  have hc_sqrt_inv : ContinuousAt (fun x : ℝ ↦ (1 : ℝ) / √x) (awgnDispersion N Γ) :=
    continuousAt_const.div (continuousAt_id.sqrt) (Real.sqrt_pos.mpr hVΓ).ne'
  obtain ⟨δ1, hδ1, hbd1⟩ := Metric.continuousAt_iff.mp hc_sqrt_inv e1 he1
  obtain ⟨δ2, hδ2, hbd2⟩ := Metric.continuousAt_iff.mp hc_inv e2 he2
  let τ : ℝ := min (min η₀ (awgnDispersion N Γ / 2)) (min (δ1 / 2) (δ2 / 2))
  have hτ_pos : 0 < τ :=
    lt_min (lt_min hη₀ (half_pos hVΓ)) (lt_min (half_pos hδ1) (half_pos hδ2))
  let β : ℝ := τ * (N + Γ) ^ 2 / N
  have hβ_pos : 0 < β := by positivity
  have hτ_eq : tauBeta N Γ β = τ := by
    rw [tauBeta_eq hN hΓ.le hβ_pos.le]; dsimp only [β]; field_simp [hN.ne', hGN.ne']
  refine ⟨β, hβ_pos, ?_, ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [hτ_eq]; exact (min_le_left _ _).trans (min_le_left _ _)
  · rw [hτ_eq]
    linarith [min_le_left (min η₀ (awgnDispersion N Γ / 2)) (min (δ1 / 2) (δ2 / 2)),
      min_le_right η₀ (awgnDispersion N Γ / 2)]
  · have hdist : dist (psiBeta N Γ β t) (awgnDispersion N Γ) < δ1 := by
      rw [Real.dist_eq]
      have habs : |psiBeta N Γ β t - awgnDispersion N Γ| = τ := by
        rw [psiBeta_def, ← hτ_eq]
        split_ifs <;> [simp [abs_of_nonneg (tauBeta_nonneg N Γ β)];
          simp [sub_sub_cancel_left, abs_neg, abs_of_nonneg (tauBeta_nonneg N Γ β)]]
      rw [habs]
      linarith [min_le_right (min η₀ (awgnDispersion N Γ / 2)) (min (δ1 / 2) (δ2 / 2)),
        min_le_left (δ1 / 2) (δ2 / 2)]
    rw [abs_sub_comm]
    exact (Real.dist_eq _ _ ▸ hbd1 hdist).le
  · have hdist : dist (psiBeta N Γ β t) (awgnDispersion N Γ) < δ2 := by
      rw [Real.dist_eq]
      have habs : |psiBeta N Γ β t - awgnDispersion N Γ| = τ := by
        rw [psiBeta_def, ← hτ_eq]
        split_ifs <;> [simp [abs_of_nonneg (tauBeta_nonneg N Γ β)];
          simp [sub_sub_cancel_left, abs_neg, abs_of_nonneg (tauBeta_nonneg N Γ β)]]
      rw [habs]
      linarith [min_le_right (min η₀ (awgnDispersion N Γ / 2)) (min (δ1 / 2) (δ2 / 2)),
        min_le_right (δ1 / 2) (δ2 / 2)]
    rw [abs_sub_comm]
    exact (Real.dist_eq _ _ ▸ hbd2 hdist).le

private lemma exists_beta_pos_of_zero {N Γ η₀ : ℝ} (hN : 0 < N) (hΓ : 0 < Γ) (hη₀ : 0 < η₀) :
    ∃ β : ℝ, 0 < β ∧ tauBeta N Γ β ≤ η₀ ∧ tauBeta N Γ β < awgnDispersion N Γ := by
  have hVΓ : 0 < awgnDispersion N Γ := awgnDispersion_pos hN hΓ
  have hGN : 0 < N + Γ := add_pos hN hΓ
  let τ : ℝ := min η₀ (awgnDispersion N Γ / 2)
  have hτ_pos : 0 < τ := lt_min hη₀ (half_pos hVΓ)
  let β : ℝ := τ * (N + Γ) ^ 2 / N
  have hβ_pos : 0 < β := by positivity
  have hτ_eq : tauBeta N Γ β = τ := by
    rw [tauBeta_eq hN hΓ.le hβ_pos.le]; dsimp only [β]; field_simp [hN.ne', hGN.ne']
  exact ⟨β, hβ_pos, hτ_eq ▸ min_le_left _ _,
    hτ_eq ▸ by linarith [min_le_right η₀ (awgnDispersion N Γ / 2)]⟩

private lemma integral_abs_le_sqrt_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg : MemLp g 2 μ) :
    ∫ x, |g x| ∂μ ≤ √(∫ x, g x ^ 2 ∂μ) := by
  let c : ℝ := ∫ x, |g x| ∂μ
  have hc_nn : 0 ≤ c := integral_nonneg fun _ ↦ abs_nonneg _
  have h1 : Integrable (fun x ↦ g x ^ 2) μ := hg.integrable_sq
  have h2 : Integrable (fun x ↦ 2 * c * |g x|) μ := (hg.abs.integrable one_le_two).const_mul _
  have h3 : Integrable (fun _ : α ↦ c ^ 2) μ := integrable_const _
  have hint : 0 ≤ ∫ x, (g x ^ 2 - 2 * c * |g x| + c ^ 2) ∂μ :=
    integral_nonneg fun x ↦ by
      have hsq : g x ^ 2 - 2 * c * |g x| + c ^ 2 = (|g x| - c) ^ 2 := by
        rw [sub_sq, sq_abs]; ring
      rw [hsq]; exact sq_nonneg _
  have hlin : ∫ x, (g x ^ 2 - 2 * c * |g x| + c ^ 2) ∂μ =
      (∫ x, g x ^ 2 ∂μ) - (∫ x, 2 * c * |g x| ∂μ) + ∫ _ : α, c ^ 2 ∂μ := by
    simpa only [Pi.add_apply, Pi.sub_apply] using
      (integral_add (h1.sub h2) h3).trans (congrArg (· + ∫ _ : α, c ^ 2 ∂μ) (integral_sub h1 h2))
  rw [hlin, integral_const_mul, integral_const, probReal_univ, one_smul] at hint
  change 0 ≤ (∫ x, g x ^ 2 ∂μ) - 2 * c * c + c ^ 2 at hint
  exact Real.le_sqrt_of_sq_le (by linarith)

private lemma kfun_le_integral_cdf_of_pos {n : ℕ} (hn : 1 ≤ n) {N Γ V β Δ r : ℝ} (hN : 0 < N)
    (hΓ : 0 < Γ) (hV : 0 < V) (hΔ : 0 < Δ) (hτ : tauBeta N Γ β < awgnDispersion N Γ)
    (herr1 : ∀ t : ℝ, |1 / √(awgnDispersion N Γ) - 1 / √(psiBeta N Γ β t)| ≤
      Δ / (awgnCapacityCostDeriv N Γ * √V))
    (herr2 : ∀ t : ℝ, |1 / awgnDispersion N Γ - 1 / psiBeta N Γ β t| ≤
      (Δ / 2) / (awgnCapacityCostDeriv N Γ ^ 2 * V))
    {Pbar : Measure (EuclideanSpace ℝ (Fin n))} (hPbar : IsMVCostInputDist n Γ V Pbar) :
    KFun (-Δ + r / √(phiBeta N Γ β r))
        (awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ + Δ) ≤
      ∫ x, cdf (gaussianReal 0 1)
        (√(n : ℝ) * awgnCapacityCostDeriv N Γ * (Γ - blockCost n x) /
            √(psiBeta N Γ β (blockCost n x)) +
          r / √(phiBeta N Γ β r)) ∂Pbar := by
  have hprob : IsProbabilityMeasure Pbar := hPbar.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hC'_pos : 0 < awgnCapacityCostDeriv N Γ := awgnCapacityCostDeriv_pos (add_pos hΓ hN)
  have hVΓ_pos : 0 < awgnDispersion N Γ := awgnDispersion_pos hN hΓ
  let d : ℝ := Γ - ∫ x, blockCost n x ∂Pbar
  have hd_nn : 0 ≤ d := sub_nonneg.mpr hPbar.2.2.1
  let Y : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ blockCost n x + d
  have hY_Lp : MemLp Y 2 Pbar := hPbar.2.1.add (memLp_const d)
  have hY_mean : ∫ x, Y x ∂Pbar = Γ := by
    rw [integral_add hPbar.integrable_blockCost (integrable_const d), integral_const,
      probReal_univ, one_smul]
    dsimp only [d]; ring
  have hY_var : Var[Y; Pbar] ≤ V / (n : ℝ) := by
    have hvar_eq : Var[Y; Pbar] = Var[blockCost n; Pbar] :=
      variance_add_const hPbar.2.1.aestronglyMeasurable d
    exact hvar_eq ▸ hPbar.2.2.2
  let X' : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Γ - Y x
  have hX'_Lp : MemLp X' 2 Pbar := (memLp_const Γ).sub hY_Lp
  have hX'_mean : ∫ x, X' x ∂Pbar = 0 := by
    rw [integral_sub (integrable_const Γ) (hY_Lp.integrable one_le_two), integral_const,
      probReal_univ, one_smul, hY_mean, sub_self]
  have hX'_sq : ∫ x, X' x ^ 2 ∂Pbar ≤ V / (n : ℝ) := by
    have h1 : Var[X'; Pbar] = ∫ x, X' x ^ 2 ∂Pbar :=
      variance_of_integral_eq_zero hX'_Lp.aemeasurable hX'_mean
    have h2 : Var[X'; Pbar] = Var[Y; Pbar] := by
      have hneg : X' = fun x ↦ (-Y) x + Γ := funext fun x ↦ by simp [X']; ring
      rw [hneg, variance_add_const hY_Lp.neg.aestronglyMeasurable Γ, variance_neg]
    linarith
  let v_low : ℝ := awgnDispersion N Γ - tauBeta N Γ β
  have hv_low : 0 < v_low := sub_pos.mpr hτ
  let m : ℝ := √(n : ℝ) * awgnCapacityCostDeriv N Γ
  have hm_nn : 0 ≤ m := by positivity
  let U : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ X' x / √(psiBeta N Γ β (Y x))
  let Z : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ m * U x
  have hU_meas : Measurable U :=
    ((measurable_const.sub ((measurable_blockCost n).add measurable_const)).div
      (((measurable_psiBeta N Γ β).comp ((measurable_blockCost n).add measurable_const)).sqrt))
  have hU_Lp : MemLp U 2 Pbar := by
    refine MemLp.mono' (hX'_Lp.abs.const_mul (√v_low)⁻¹) hU_meas.aestronglyMeasurable
      (ae_of_all Pbar fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp only [U]
    rw [div_eq_inv_mul, abs_mul,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (psiBeta_pos hτ _)))]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (Real.sqrt_pos.mpr hv_low) (Real.sqrt_le_sqrt (sub_le_psiBeta _))) (abs_nonneg _)
  have hZ_Lp : MemLp Z 2 Pbar := hU_Lp.const_mul m
  have hZ_mean : -Δ ≤ ∫ x, Z x ∂Pbar := by
    let diff : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ m * (X' x * (1 / √(psiBeta N Γ β (Y x)) - 1 / √(awgnDispersion N Γ)))
    have hdiff_eq : Z = fun x ↦ diff x + (m / √(awgnDispersion N Γ)) * X' x := by
      ext x; dsimp only [Z, U, diff]; ring
    have hdiff_int : Integrable diff Pbar :=
      ((hZ_Lp.integrable one_le_two).sub
        ((hX'_Lp.integrable one_le_two).const_mul (m / √(awgnDispersion N Γ)))).congr
        (ae_of_all Pbar fun x ↦ by simp only [Pi.sub_apply, Z, U, diff]; ring)
    have hZ_int_eq : ∫ x, Z x ∂Pbar = ∫ x, diff x ∂Pbar := by
      rw [hdiff_eq, integral_add hdiff_int ((hX'_Lp.integrable one_le_two).const_mul _),
        integral_const_mul (m / √(awgnDispersion N Γ)) X', hX'_mean, mul_zero, add_zero]
    have habs_le : |∫ x, diff x ∂Pbar| ≤ Δ := by
      calc |∫ x, diff x ∂Pbar|
          ≤ ∫ x, |diff x| ∂Pbar := abs_integral_le_integral_abs
        _ ≤ ∫ x, m * (Δ / (awgnCapacityCostDeriv N Γ * √V)) * |X' x| ∂Pbar := by
            refine integral_mono hdiff_int.abs
              ((hX'_Lp.abs.integrable one_le_two).const_mul _) fun x ↦ ?_
            dsimp only [diff]
            rw [abs_mul, abs_of_nonneg hm_nn, abs_mul]
            have herr := herr1 (Y x)
            rw [abs_sub_comm] at herr
            have h1 := mul_le_mul_of_nonneg_left herr (abs_nonneg (X' x))
            have h2 := mul_le_mul_of_nonneg_left h1 hm_nn
            linarith [show m * (|X' x| * (Δ / (awgnCapacityCostDeriv N Γ * √V))) =
              m * (Δ / (awgnCapacityCostDeriv N Γ * √V)) * |X' x| by ring]
        _ = m * (Δ / (awgnCapacityCostDeriv N Γ * √V)) * ∫ x, |X' x| ∂Pbar :=
            integral_const_mul _ _
        _ ≤ m * (Δ / (awgnCapacityCostDeriv N Γ * √V)) * √(∫ x, X' x ^ 2 ∂Pbar) := by
            gcongr; exact integral_abs_le_sqrt_integral_sq hX'_Lp
        _ ≤ m * (Δ / (awgnCapacityCostDeriv N Γ * √V)) * √(V / (n : ℝ)) := by
            gcongr
        _ = Δ := by
            dsimp only [m]
            rw [Real.sqrt_div hV.le]
            field_simp [hC'_pos.ne', (Real.sqrt_pos.mpr hV).ne',
              (Real.sqrt_pos.mpr hn_pos).ne']
    linarith [(abs_le.mp habs_le).1]
  have hZ_var : Var[Z; Pbar] ≤ awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ + Δ := by
    have hU_var : Var[U; Pbar] ≤ ∫ x, U x ^ 2 ∂Pbar := by
      rw [variance_eq_sub hU_Lp]; simp only [Pi.pow_apply]; linarith [sq_nonneg (∫ x, U x ∂Pbar)]
    have hW_int : Integrable (fun x ↦ X' x ^ 2 / awgnDispersion N Γ) Pbar :=
      hX'_Lp.integrable_sq.div_const _
    have hU_sq_int : Integrable (fun x ↦ U x ^ 2) Pbar := hU_Lp.integrable_sq
    have hdiff_sq : ∫ x, (U x ^ 2 - X' x ^ 2 / awgnDispersion N Γ) ∂Pbar ≤
        (Δ / 2) / (awgnCapacityCostDeriv N Γ ^ 2 * n) := by
      have hmono : ∫ x, (U x ^ 2 - X' x ^ 2 / awgnDispersion N Γ) ∂Pbar ≤
          ∫ x, ((Δ / 2) / (awgnCapacityCostDeriv N Γ ^ 2 * V)) * X' x ^ 2 ∂Pbar := by
        refine integral_mono (hU_sq_int.sub hW_int) (hX'_Lp.integrable_sq.const_mul _) fun x ↦ ?_
        have hsq : U x ^ 2 - X' x ^ 2 / awgnDispersion N Γ =
            X' x ^ 2 * (1 / psiBeta N Γ β (Y x) - 1 / awgnDispersion N Γ) := by
          dsimp only [U]
          rw [div_pow, Real.sq_sqrt (psiBeta_pos hτ _).le]; ring
        rw [hsq]
        have herr := herr2 (Y x)
        rw [abs_sub_comm] at herr
        calc X' x ^ 2 * (1 / psiBeta N Γ β (Y x) - 1 / awgnDispersion N Γ)
            ≤ X' x ^ 2 * |1 / psiBeta N Γ β (Y x) - 1 / awgnDispersion N Γ| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
          _ ≤ X' x ^ 2 * ((Δ / 2) / (awgnCapacityCostDeriv N Γ ^ 2 * V)) :=
              mul_le_mul_of_nonneg_left herr (sq_nonneg _)
          _ = ((Δ / 2) / (awgnCapacityCostDeriv N Γ ^ 2 * V)) * X' x ^ 2 := by ring
      refine hmono.trans ?_
      rw [integral_const_mul]
      calc ((Δ / 2) / (awgnCapacityCostDeriv N Γ ^ 2 * V)) * ∫ x, X' x ^ 2 ∂Pbar
          ≤ ((Δ / 2) / (awgnCapacityCostDeriv N Γ ^ 2 * V)) * (V / (n : ℝ)) := by gcongr
        _ = (Δ / 2) / (awgnCapacityCostDeriv N Γ ^ 2 * (n : ℝ)) := by
            field_simp [hC'_pos.ne', hV.ne', hn_pos.ne']
    have hZ_var_eq : Var[Z; Pbar] = m ^ 2 * Var[U; Pbar] := variance_const_mul m U Pbar
    have hW_int_le :
        ∫ x, X' x ^ 2 / awgnDispersion N Γ ∂Pbar ≤ V / ((n : ℝ) * awgnDispersion N Γ) := by
      rw [integral_div]
      exact (div_le_div_of_nonneg_right hX'_sq hVΓ_pos.le).trans_eq (div_div _ _ _)
    rw [hZ_var_eq]
    have h_sub_add : ∫ x, U x ^ 2 ∂Pbar =
        (∫ x, (U x ^ 2 - X' x ^ 2 / awgnDispersion N Γ) ∂Pbar) +
          ∫ x, X' x ^ 2 / awgnDispersion N Γ ∂Pbar := by
      rw [integral_sub hU_sq_int hW_int, sub_add_cancel]
    have hm_sq : m ^ 2 = (n : ℝ) * awgnCapacityCostDeriv N Γ ^ 2 := by
      dsimp only [m]; rw [mul_pow, Real.sq_sqrt hn_pos.le]
    calc m ^ 2 * Var[U; Pbar]
        ≤ m ^ 2 * ∫ x, U x ^ 2 ∂Pbar := mul_le_mul_of_nonneg_left hU_var (sq_nonneg m)
      _ ≤ m ^ 2 * ((Δ / 2) / (awgnCapacityCostDeriv N Γ ^ 2 * (n : ℝ)) +
            V / ((n : ℝ) * awgnDispersion N Γ)) := by
          gcongr; linarith
      _ = awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ + Δ / 2 := by
          rw [hm_sq]; field_simp [hC'_pos.ne', hn_pos.ne', hVΓ_pos.ne']; ring
      _ ≤ awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ + Δ := by linarith
  let piRV : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Z x + r / √(phiBeta N Γ β r)
  have hpi_meas : Measurable piRV := by
    change Measurable fun x ↦ m * U x + r / √(phiBeta N Γ β r)
    exact (measurable_const.mul hU_meas).add measurable_const
  have hpi_Lp : MemLp piRV 2 Pbar := hZ_Lp.add (memLp_const _)
  let P_pi : Measure ℝ := Pbar.map piRV
  have hP_pi_prob : IsProbabilityMeasure P_pi :=
    (Measure.isProbabilityMeasure_map_iff hpi_meas.aemeasurable).mpr inferInstance
  have hP_pi_Lp : MemLp id 2 P_pi :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable hpi_meas.aemeasurable).mpr hpi_Lp
  have hP_pi_mean : -Δ + r / √(phiBeta N Γ β r) ≤ ∫ t, t ∂P_pi := by
    rw [show (∫ t, t ∂P_pi) = ∫ t, id t ∂P_pi from rfl,
      integral_map hpi_meas.aemeasurable measurable_id.aestronglyMeasurable]
    change -Δ + r / √(phiBeta N Γ β r) ≤ ∫ x, (Z x + r / √(phiBeta N Γ β r)) ∂Pbar
    rw [integral_add (hZ_Lp.integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul]
    linarith
  have hP_pi_var : Var[id; P_pi] ≤ awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ + Δ := by
    rw [variance_id_map hpi_meas.aemeasurable]
    have hvar_add : Var[piRV; Pbar] = Var[Z; Pbar] :=
      variance_add_const hZ_Lp.aestronglyMeasurable _
    exact hvar_add ▸ hZ_var
  have hv_nn : 0 ≤ awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ + Δ := by positivity
  have hK_le : KFun (-Δ + r / √(phiBeta N Γ β r))
        (awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ + Δ) ≤
      ∫ x, (cdf (gaussianReal 0 1)) (piRV x) ∂Pbar := by
    rw [KFun_eq_sInf_ge_mean _ hv_nn]
    have hcdf_eq : ∫ t, (cdf (gaussianReal 0 1)) t ∂P_pi =
        ∫ x, (cdf (gaussianReal 0 1)) (piRV x) ∂Pbar :=
      integral_map hpi_meas.aemeasurable
        (monotone_cdf (gaussianReal 0 1)).measurable.aestronglyMeasurable
    rw [← hcdf_eq]
    exact csInf_le
      ⟨0, by rintro _ ⟨Q, _, _, _, _, rfl⟩; exact integral_nonneg fun _ ↦ cdf_nonneg _ _⟩
      ⟨P_pi, hP_pi_prob, hP_pi_Lp, hP_pi_mean, hP_pi_var, rfl⟩
  have hint_mono : ∫ x, (cdf (gaussianReal 0 1)) (piRV x) ∂Pbar ≤
      ∫ x, (cdf (gaussianReal 0 1))
        (√(n : ℝ) * awgnCapacityCostDeriv N Γ * (Γ - blockCost n x) /
            √(psiBeta N Γ β (blockCost n x)) +
          r / √(phiBeta N Γ β r)) ∂Pbar := by
    have hu_meas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
        √(n : ℝ) * awgnCapacityCostDeriv N Γ * (Γ - blockCost n x) /
            √(psiBeta N Γ β (blockCost n x)) +
          r / √(phiBeta N Γ β r)) :=
      ((measurable_const.mul (measurable_const.sub (measurable_blockCost n))).div
        (((measurable_psiBeta N Γ β).comp (measurable_blockCost n)).sqrt)).add measurable_const
    refine integral_mono
      (Integrable.of_mem_Icc 0 1
        ((monotone_cdf (gaussianReal 0 1)).measurable.comp hpi_meas).aemeasurable
        (ae_of_all _ fun _ ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩))
      (Integrable.of_mem_Icc 0 1
        ((monotone_cdf (gaussianReal 0 1)).measurable.comp hu_meas).aemeasurable
        (ae_of_all _ fun _ ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩))
      fun x ↦ monotone_cdf _ ?_
    have hanti :=
      sub_div_sqrt_psiBeta_antitone hτ (le_add_of_nonneg_right hd_nn : blockCost n x ≤ Y x)
    dsimp only [piRV, Z, U, X', m]
    rw [mul_div_assoc]
    gcongr
  exact hK_le.trans hint_mono

private lemma kfun_le_integral_cdf_of_zero {n : ℕ} {N Γ β r : ℝ} (hN : 0 < N) (hΓ : 0 < Γ)
    {Pbar : Measure (EuclideanSpace ℝ (Fin n))} (hPbar : IsMVCostInputDist n Γ 0 Pbar) :
    KFun (r / √(phiBeta N Γ β r)) 0 ≤
      ∫ x, cdf (gaussianReal 0 1)
        (√(n : ℝ) * awgnCapacityCostDeriv N Γ * (Γ - blockCost n x) /
            √(psiBeta N Γ β (blockCost n x)) +
          r / √(phiBeta N Γ β r)) ∂Pbar := by
  have hprob : IsProbabilityMeasure Pbar := hPbar.1
  rw [KFun_eq_cdf_at_zero]
  have hu_meas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      √(n : ℝ) * awgnCapacityCostDeriv N Γ * (Γ - blockCost n x) /
          √(psiBeta N Γ β (blockCost n x)) +
        r / √(phiBeta N Γ β r)) :=
    ((measurable_const.mul (measurable_const.sub (measurable_blockCost n))).div
      (((measurable_psiBeta N Γ β).comp (measurable_blockCost n)).sqrt)).add measurable_const
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (cdf (gaussianReal 0 1))
        (√(n : ℝ) * awgnCapacityCostDeriv N Γ * (Γ - blockCost n x) /
            √(psiBeta N Γ β (blockCost n x)) +
          r / √(phiBeta N Γ β r))) Pbar :=
    Integrable.of_mem_Icc 0 1
      ((monotone_cdf (gaussianReal 0 1)).measurable.comp hu_meas).aemeasurable
      (ae_of_all _ fun _ ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
  calc (cdf (gaussianReal 0 1)) (r / √(phiBeta N Γ β r))
      = ∫ _ : EuclideanSpace ℝ (Fin n),
          (cdf (gaussianReal 0 1)) (r / √(phiBeta N Γ β r)) ∂Pbar := by
          rw [integral_const, probReal_univ, one_smul]
    _ ≤ ∫ x, (cdf (gaussianReal 0 1))
          (√(n : ℝ) * awgnCapacityCostDeriv N Γ * (Γ - blockCost n x) /
              √(psiBeta N Γ β (blockCost n x)) +
            r / √(phiBeta N Γ β r)) ∂Pbar := by
        refine integral_mono_ae (integrable_const _) hint ?_
        filter_upwards [ae_blockCost_le_of_variance_zero hPbar] with x hx
        refine monotone_cdf (gaussianReal 0 1) (le_add_of_nonneg_left ?_)
        have hC' : 0 ≤ awgnCapacityCostDeriv N Γ :=
          (awgnCapacityCostDeriv_pos (add_pos hΓ hN)).le
        exact div_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC') (sub_nonneg.mpr hx))
          (Real.sqrt_nonneg _)

/-- **Uniform minimax information-spectrum tail bound**: for all `V ≥ 0`, `r : ℝ`, and
`b < KFun (r / √(awgnDispersion N Γ)) (awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ)`,
there exist `Kval > b`, `C ≥ 0`, and `N₀ ≥ 1` such that `metaConverseSupInf n N Γ V
(exp (n * C(Γ) + √n * r)) ≤ 1 + C / √n - Kval` for all `n ≥ N₀`. -/
theorem exists_metaConverseSupInf_awgn_tail_le {N Γ V r b : ℝ} (hN : 0 < N) (hΓ : 0 < Γ)
    (hV : 0 ≤ V)
    (hb : b < KFun (r / √(awgnDispersion N Γ))
      (awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ)) :
    ∃ (Kval C : ℝ) (N₀ : ℕ), b < Kval ∧ 0 ≤ C ∧ 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      metaConverseSupInf n N Γ V
        (Real.exp ((n : ℝ) * awgnCapacityCost N Γ + √(n : ℝ) * r)) ≤
          1 + C / √(n : ℝ) - Kval := by
  have hVΓ : 0 < awgnDispersion N Γ := awgnDispersion_pos hN hΓ
  let v₀ : ℝ := awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ
  have hv₀ : 0 ≤ v₀ := by positivity
  let phiT : ℝ → ℝ := fun τ ↦ if r ≤ 0 then awgnDispersion N Γ - τ else awgnDispersion N Γ + τ
  have hphiT_cont : ContinuousAt phiT 0 := by
    dsimp only [phiT]
    split_ifs
    · exact continuousAt_const.sub continuousAt_id
    · exact continuousAt_const.add continuousAt_id
  have hphiT_0 : phiT 0 = awgnDispersion N Γ := by dsimp only [phiT]; split_ifs <;> simp
  let G : ℝ × ℝ → ℝ := fun p ↦ KFun (-p.1 + r / √(phiT p.2)) (v₀ + p.1)
  have hG_cont : ContinuousWithinAt G (Ici 0 ×ˢ Ici 0) (0, 0) := by
    have h_inner : ContinuousWithinAt (fun p : ℝ × ℝ ↦ (-p.1 + r / √(phiT p.2), v₀ + p.1))
        (Ici 0 ×ˢ Ici 0) (0, 0) := by
      refine ContinuousWithinAt.prodMk ?_ ?_
      · have hden : ContinuousAt (fun p : ℝ × ℝ ↦ √(phiT p.2)) (0, 0) :=
          (hphiT_cont.comp_of_eq continuous_snd.continuousAt rfl).sqrt
        exact (continuousAt_fst.neg.add (continuousAt_const.div hden
          (by rw [hphiT_0]; exact (Real.sqrt_pos.mpr hVΓ).ne'))).continuousWithinAt
      · exact (continuousAt_const.add continuousAt_fst).continuousWithinAt
    have hK : ContinuousWithinAt (Function.uncurry KFun) (univ ×ˢ Ici (0 : ℝ))
        (-(0 : ℝ) + r / √(phiT 0), v₀ + 0) :=
      continuousOn_KFun _ ⟨trivial, by simp [hv₀]⟩
    exact ContinuousWithinAt.comp (f := fun p : ℝ × ℝ ↦ (-p.1 + r / √(phiT p.2), v₀ + p.1))
      (g := Function.uncurry KFun) hK h_inner
      fun p hp ↦ ⟨trivial, show 0 ≤ v₀ + p.1 by linarith [mem_Ici.mp hp.1]⟩
  have hG_0 : G (0, 0) = KFun (r / √(awgnDispersion N Γ)) v₀ := by
    dsimp only [G]; simp [hphiT_0]
  have hnhds := hG_cont (Ioi_mem_nhds (hG_0 ▸ hb))
  rw [Filter.mem_map, Metric.mem_nhdsWithin_iff] at hnhds
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := hnhds
  have hchoose_tau : ∀ (Δ β : ℝ), 0 ≤ Δ → Δ < η₀ → 0 < β → tauBeta N Γ β < η₀ →
      tauBeta N Γ β < awgnDispersion N Γ →
      b < KFun (-Δ + r / √(phiBeta N Γ β r)) (v₀ + Δ) := by
    intro Δ β hΔ0 hΔη hβ hτη _
    have hmem_ball : (Δ, tauBeta N Γ β) ∈ Metric.ball (0, 0) η₀ ∩ (Ici 0 ×ˢ Ici 0) := by
      refine ⟨?_, ⟨hΔ0, tauBeta_nonneg N Γ β⟩⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero,
        sub_zero, abs_of_nonneg hΔ0, abs_of_nonneg (tauBeta_nonneg N Γ β)]
      exact ⟨hΔη, hτη⟩
    have hlt := hη₀ hmem_ball
    change b < KFun (-Δ + r / √(phiT (tauBeta N Γ β))) (v₀ + Δ) at hlt
    simpa only [phiT, phiBeta_def] using hlt
  have hfinish : ∀ {Δ β : ℝ}, 0 ≤ Δ → 0 < β → tauBeta N Γ β < awgnDispersion N Γ →
      b < KFun (-Δ + r / √(phiBeta N Γ β r)) (v₀ + Δ) →
      (∀ (n : ℕ), 1 ≤ n → ∀ Pbar : Measure (EuclideanSpace ℝ (Fin n)),
        IsMVCostInputDist n Γ V Pbar →
        KFun (-Δ + r / √(phiBeta N Γ β r)) (v₀ + Δ) ≤
          ∫ x, (cdf (gaussianReal 0 1))
            (√(n : ℝ) * awgnCapacityCostDeriv N Γ * (Γ - blockCost n x) /
                √(psiBeta N Γ β (blockCost n x)) +
              r / √(phiBeta N Γ β r)) ∂Pbar) →
      ∃ (Kval C : ℝ) (N₀ : ℕ), b < Kval ∧ 0 ≤ C ∧ 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
        metaConverseSupInf n N Γ V
          (Real.exp ((n : ℝ) * awgnCapacityCost N Γ + √(n : ℝ) * r)) ≤
            1 + C / √(n : ℝ) - Kval := by
    intro Δ β _ hβ_pos hβ_V hb_lt hK_all
    obtain ⟨κ, hκ_nn, hκ⟩ :=
      compProd_awgnVectorKernel_tail_le_integral_cdf hN hΓ (V := V) hβ_pos hβ_V
    let A : ℝ := 4 * awgnDispersion N Γ / (awgnCapacityCostDeriv N Γ ^ 2 * β ^ 2) + V / β ^ 2
    let C : ℝ := A + κ
    have hA_nn : 0 ≤ A := by positivity
    have hC_nn : 0 ≤ C := by positivity
    let N₀ : ℕ := max 1 (Nat.ceil ((2 * |r| / (awgnCapacityCostDeriv N Γ * β)) ^ 2))
    refine ⟨KFun (-Δ + r / √(phiBeta N Γ β r)) (v₀ + Δ), C, N₀, hb_lt, hC_nn, le_max_left _ _,
      fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsqrt_le : 2 * |r| / (awgnCapacityCostDeriv N Γ * β) ≤ √(n : ℝ) :=
      Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))
    refine metaConverseSupInf_le_of_forall_awgnInfoDensity hN hΓ.le hV (Real.exp_pos _)
      fun Pbar hPbar ↦ ?_
    rw [Real.log_exp]
    have htail := hκ n hn1 r hsqrt_le Pbar hPbar
    have hK := hK_all n hn1 Pbar hPbar
    have hsq_le : √(n : ℝ) ≤ (n : ℝ) := by
      calc √(n : ℝ) = 1 * √(n : ℝ) := (one_mul _).symm
        _ ≤ √(n : ℝ) * √(n : ℝ) :=
            mul_le_mul_of_nonneg_right
              (Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hn1 : (1 : ℝ) ≤ n))
              (Real.sqrt_nonneg _)
        _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hinv_le : 1 / (n : ℝ) ≤ 1 / √(n : ℝ) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn_pos) hsq_le
    have hdiv_le : A / (n : ℝ) ≤ A / √(n : ℝ) := by
      rw [div_eq_mul_one_div, div_eq_mul_one_div _ (√(n : ℝ))]
      exact mul_le_mul_of_nonneg_left hinv_le hA_nn
    change (Pbar ⊗ₘ awgnVectorKernel n N).real
        { p | (n : ℝ) * awgnCapacityCost N Γ + √(n : ℝ) * r < awgnInfoDensity n N Γ p.1 p.2 } ≤
      1 + A / (n : ℝ) + κ / √(n : ℝ) - _ at htail
    change (Pbar ⊗ₘ awgnVectorKernel n N).real
        { p | (n : ℝ) * awgnCapacityCost N Γ + √(n : ℝ) * r < awgnInfoDensity n N Γ p.1 p.2 } ≤
      1 + (A + κ) / √(n : ℝ) - _
    rw [add_div]
    linarith
  rcases hV.eq_or_lt with rfl | hV_pos
  · obtain ⟨β, hβ_pos, hβ_η, hβ_V⟩ := exists_beta_pos_of_zero hN hΓ (half_pos hη₀_pos)
    refine hfinish le_rfl hβ_pos hβ_V
      (hchoose_tau 0 β le_rfl hη₀_pos hβ_pos (by linarith) hβ_V)
      fun n _ Pbar hPbar ↦ ?_
    simpa [v₀] using kfun_le_integral_cdf_of_zero hN hΓ hPbar
  · let Δ : ℝ := η₀ / 2
    have hΔ_pos : 0 < Δ := half_pos hη₀_pos
    obtain ⟨β, hβ_pos, hβ_η, hβ_V, herr1, herr2⟩ :=
      exists_beta_pos_of_pos hN hΓ hV_pos hΔ_pos (half_pos hη₀_pos)
    exact hfinish hΔ_pos.le hβ_pos hβ_V
      (hchoose_tau Δ β hΔ_pos.le (by dsimp only [Δ]; linarith) hβ_pos (by linarith) hβ_V)
      fun n hn1 Pbar hPbar ↦ kfun_le_integral_cdf_of_pos hn1 hN hΓ hV_pos hΔ_pos hβ_V herr1 herr2
        hPbar

end KFunTailBound

/-! ### 2. Theorem 2 (`\label{Converse_Theorem}`) -/

section ConverseTheorem

private lemma sSup_kfun_rate_eq {N Γ V ε : ℝ} (hN : 0 < N) (hΓ : 0 < Γ) (hV : 0 ≤ V)
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    let v₀ := awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ
    let rStar := sSup { r : ℝ | KFun (r / √(awgnDispersion N Γ)) v₀ ≤ ε }
    KFun (rStar / √(awgnDispersion N Γ)) v₀ = ε := by
  intro v₀ rStar
  have hVΓ : 0 < awgnDispersion N Γ := awgnDispersion_pos hN hΓ
  have hs₀ : 0 < √(awgnDispersion N Γ) := Real.sqrt_pos.mpr hVΓ
  have hv₀ : 0 ≤ v₀ := by dsimp only [v₀]; positivity
  obtain ⟨uStar, huStar, _⟩ := existsUnique_KFun_eq hv₀ hε
  have hset : { r : ℝ | KFun (r / √(awgnDispersion N Γ)) v₀ ≤ ε } =
      Set.Iic (√(awgnDispersion N Γ) * uStar) := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, ← huStar,
      (strictMono_KFun_left hv₀).le_iff_le, div_le_iff₀ hs₀, mul_comm]
  have hrStar : rStar = √(awgnDispersion N Γ) * uStar := by
    dsimp only [rStar]; rw [hset, csSup_Iic]
  rw [hrStar, mul_div_cancel_left₀ _ hs₀.ne', huStar]

/-- **Eventual second-order coding rate converse**: for all `ε ∈ (0, 1)`, `0 < N`, `0 < Γ`,
`0 ≤ V`, and `δ > 0`, eventually
`(log M*(n, ε, Γ, V) - n * C(Γ)) / √n ≤ max { r | K(r / √V(Γ), C'(Γ)² V / V(Γ)) ≤ ε } + δ`. -/
theorem converse_rate_eventually_le {ε N Γ V δ : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hN : 0 < N)
    (hΓ : 0 < Γ) (hV : 0 ≤ V) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (Real.log (maxCodeSize n ε Γ V N : ℝ) - (n : ℝ) * awgnCapacityCost N Γ) / √(n : ℝ) ≤
        sSup { r : ℝ | KFun (r / √(awgnDispersion N Γ))
          (awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ) ≤ ε } + δ := by
  have hVΓ : 0 < awgnDispersion N Γ := awgnDispersion_pos hN hΓ
  have hs₀ : 0 < √(awgnDispersion N Γ) := Real.sqrt_pos.mpr hVΓ
  let v₀ : ℝ := awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ
  have hv₀ : 0 ≤ v₀ := by dsimp only [v₀]; positivity
  let rStar : ℝ := sSup { r : ℝ | KFun (r / √(awgnDispersion N Γ)) v₀ ≤ ε }
  have hK_rStar : KFun (rStar / √(awgnDispersion N Γ)) v₀ = ε :=
    sSup_kfun_rate_eq hN hΓ hV hε
  let r : ℝ := rStar + δ / 2
  have hr_gt : rStar < r := by dsimp only [r]; linarith
  have hK_gt : ε < KFun (r / √(awgnDispersion N Γ)) v₀ := by
    rw [← hK_rStar]
    exact strictMono_KFun_left hv₀ (div_lt_div_of_pos_right hr_gt hs₀)
  obtain ⟨Kval, C, N₀, hK_lt, hC_nn, hN₀_pos, htail⟩ :=
    exists_metaConverseSupInf_awgn_tail_le hN hΓ hV hK_gt
  let gap : ℝ := Kval - ε
  have hgap_pos : 0 < gap := sub_pos.mpr hK_lt
  have htend_sqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hC_ev : ∀ᶠ n : ℕ in atTop, C / √(n : ℝ) ≤ gap / 2 :=
    (tendsto_const_nhds.div_atTop htend_sqrt).eventually (Iic_mem_nhds (half_pos hgap_pos))
  have hlog_ev : ∀ᶠ n : ℕ in atTop, -(Real.log (gap / 2) / √(n : ℝ)) ≤ δ / 2 := by
    have hlim : Tendsto (fun n : ℕ ↦ (-Real.log (gap / 2)) / √(n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop htend_sqrt
    refine (hlim.eventually (Iic_mem_nhds (half_pos hδ))).mono fun n hn ↦ ?_
    rw [← neg_div]; exact hn
  filter_upwards [eventually_ge_atTop N₀, hC_ev, hlog_ev] with n hn hC_n hlog_n
  have hn1 : 1 ≤ n := hN₀_pos.trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hmeta := htail n hn
  have hpos : 0 < 1 - ε - metaConverseSupInf n N Γ V
      (Real.exp ((n : ℝ) * awgnCapacityCost N Γ + √(n : ℝ) * r)) := by
    have h1 : gap / 2 ≤ 1 - ε - metaConverseSupInf n N Γ V
        (Real.exp ((n : ℝ) * awgnCapacityCost N Γ + √(n : ℝ) * r)) := by
      dsimp only [gap] at hC_n ⊢; linarith
    linarith
  have hlog_mc := mostgenconv hn1 hN hΓ.le hV (Real.exp_pos _) hε.1.le hε.2 hpos
  rw [Real.log_exp] at hlog_mc
  have hlog_gap : Real.log (gap / 2) ≤
      Real.log (max 0 (1 - ε - metaConverseSupInf n N Γ V
        (Real.exp ((n : ℝ) * awgnCapacityCost N Γ + √(n : ℝ) * r)))) := by
    refine Real.log_le_log (half_pos hgap_pos) (le_trans ?_ (le_max_right 0 _))
    dsimp only [gap] at hC_n ⊢; linarith
  have hdiv : (Real.log (maxCodeSize n ε Γ V N : ℝ) - (n : ℝ) * awgnCapacityCost N Γ) / √(n : ℝ) ≤
      r - Real.log (gap / 2) / √(n : ℝ) := by
    rw [div_le_iff₀ hsqrt_pos]
    have hmul : (r - Real.log (gap / 2) / √(n : ℝ)) * √(n : ℝ) =
        √(n : ℝ) * r - Real.log (gap / 2) := by field_simp [hsqrt_pos.ne']
    rw [hmul]; linarith
  dsimp only [r] at hdiv
  linarith

/-- **Conditional second-order coding rate converse**: under lower boundedness of the second-order
rate sequence,
`Filter.limsup (fun n ↦ (log M*(n, ε, Γ, V) - n * C(Γ)) / √n) atTop ≤
  max { r | K(r / √V(Γ), C'(Γ)² V / V(Γ)) ≤ ε }`. -/
theorem converse_rate_limsup_le_of_bounded {ε N Γ V : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hN : 0 < N)
    (hΓ : 0 < Γ) (hV : 0 ≤ V)
    (hbdd : Filter.IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦
      (Real.log (maxCodeSize n ε Γ V N : ℝ) - (n : ℝ) * awgnCapacityCost N Γ) / √(n : ℝ))) :
    Filter.limsup (fun n : ℕ ↦
        (Real.log (maxCodeSize n ε Γ V N : ℝ) - (n : ℝ) * awgnCapacityCost N Γ) / √(n : ℝ))
      atTop ≤
      sSup { r : ℝ | KFun (r / √(awgnDispersion N Γ))
        (awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ) ≤ ε } := by
  let rStar := sSup { r : ℝ | KFun (r / √(awgnDispersion N Γ))
    (awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ) ≤ ε }
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  have hle : Filter.limsup (fun n : ℕ ↦
      (Real.log (maxCodeSize n ε Γ V N : ℝ) - (n : ℝ) * awgnCapacityCost N Γ) / √(n : ℝ)) atTop ≤
      rStar + δ / 2 :=
    Filter.limsup_le_of_le hbdd.isCoboundedUnder_le
      (converse_rate_eventually_le hε hN hΓ hV (half_pos hδ))
  linarith

/-- **Unconditional average error probability converse**: for all `r : ℝ`, `0 < N`, `0 < Γ`, and
`0 ≤ V`,
`KFun (r / √V(Γ)) (C'(Γ)² V / V(Γ)) ≤ liminf_{n → ∞} infAvgErrorProb n (C(Γ) + r / √n) Γ V N`. -/
theorem converse_errorProb_ge (r : ℝ) {N Γ V : ℝ} (hN : 0 < N) (hΓ : 0 < Γ) (hV : 0 ≤ V) :
    KFun (r / √(awgnDispersion N Γ)) (awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ) ≤
      Filter.liminf (fun n : ℕ ↦
        infAvgErrorProb n (awgnCapacityCost N Γ + r / √(n : ℝ)) Γ V N) atTop := by
  have hVΓ : 0 < awgnDispersion N Γ := awgnDispersion_pos hN hΓ
  have hs₀ : 0 < √(awgnDispersion N Γ) := Real.sqrt_pos.mpr hVΓ
  let v₀ : ℝ := awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ
  have hv₀ : 0 ≤ v₀ := by dsimp only [v₀]; positivity
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
      infAvgErrorProb n (awgnCapacityCost N Γ + r / √(n : ℝ)) Γ V N) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun n ↦ infAvgErrorProb_le_one n _ Γ V N)⟩
  by_contra! hlt
  obtain ⟨b, hb_gt, hb⟩ := exists_between hlt
  suffices hle : b ≤ Filter.liminf (fun n : ℕ ↦
      infAvgErrorProb n (awgnCapacityCost N Γ + r / √(n : ℝ)) Γ V N) atTop from
    hb_gt.not_ge hle
  refine Filter.le_liminf_of_le hbdd.isCoboundedUnder_ge ?_
  have hcont : Continuous (fun t : ℝ ↦ KFun (t / √(awgnDispersion N Γ)) v₀) :=
    continuousOn_KFun.comp_continuous
      ((continuous_id.div_const _).prodMk continuous_const) fun _ ↦ ⟨trivial, hv₀⟩
  obtain ⟨d, hd_pos, hd⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
    (KFun (r / √(awgnDispersion N Γ)) v₀ - b) (sub_pos.mpr hb)
  let r' : ℝ := r - d / 2
  have hr'_lt : r' < r := by dsimp only [r']; linarith
  have hb_lt : b < KFun (r' / √(awgnDispersion N Γ)) v₀ := by
    have hdist : dist r' r < d := by
      rw [Real.dist_eq]; dsimp only [r']
      rw [show r - d / 2 - r = -(d / 2) by ring, abs_neg, abs_of_pos (half_pos hd_pos)]
      linarith
    have h1 := hd hdist
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).1]
  obtain ⟨Kval, C, N₀, hK_lt, hC_nn, hN₀_pos, htail⟩ :=
    exists_metaConverseSupInf_awgn_tail_le hN hΓ hV hb_lt
  let η : ℝ := Kval - b
  have hη_pos : 0 < η := sub_pos.mpr hK_lt
  have htend_sqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hC_ev : ∀ᶠ n : ℕ in atTop, C / √(n : ℝ) ≤ η / 2 :=
    (tendsto_const_nhds.div_atTop htend_sqrt).eventually (Iic_mem_nhds (half_pos hη_pos))
  have hexp_ev : ∀ᶠ n : ℕ in atTop, Real.exp (-(r - r') * √(n : ℝ)) ≤ η / 2 := by
    have hmul : Tendsto (fun n : ℕ ↦ -(r - r') * √(n : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (sub_pos.mpr hr'_lt)) htend_sqrt
    exact (Real.tendsto_exp_atBot.comp hmul).eventually (Iic_mem_nhds (half_pos hη_pos))
  filter_upwards [eventually_ge_atTop N₀, hC_ev, hexp_ev] with n hn hC_n hexp_n
  have hn1 : 1 ≤ n := hN₀_pos.trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let R : ℝ := awgnCapacityCost N Γ + r / √(n : ℝ)
  let ρ : ℝ := Real.exp ((n : ℝ) * awgnCapacityCost N Γ + √(n : ℝ) * r')
  have hmc := (le_max_right 0 _).trans
    (mostgenconv_msgCount_mul n hN hΓ.le hV (ρ := ρ) (Real.exp_pos _) (R := R)
      (ε := infAvgErrorProb n R Γ V N) le_rfl)
  have hM_ge : Real.exp ((n : ℝ) * R) ≤ (msgCount n R : ℝ) :=
    (Real.exp_le_exp.mpr (log_msgCount_ge n R)).trans_eq
      (Real.exp_log (Nat.cast_pos.mpr (msgCount_pos n R)))
  have hnR : (n : ℝ) * R = (n : ℝ) * awgnCapacityCost N Γ + √(n : ℝ) * r := by
    calc (n : ℝ) * (awgnCapacityCost N Γ + r / √(n : ℝ))
        = (n : ℝ) * awgnCapacityCost N Γ + (√(n : ℝ) * √(n : ℝ)) * (r / √(n : ℝ)) := by
            rw [mul_add, Real.mul_self_sqrt hn_pos.le]
      _ = (n : ℝ) * awgnCapacityCost N Γ + √(n : ℝ) * r := by
            field_simp [hsqrt_pos.ne']
  have hdiv_le : ρ / (msgCount n R : ℝ) ≤ Real.exp (-(r - r') * √(n : ℝ)) := by
    calc ρ / (msgCount n R : ℝ)
        ≤ ρ / Real.exp ((n : ℝ) * R) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hM_ge
      _ = Real.exp (-(r - r') * √(n : ℝ)) := by
          dsimp only [ρ]; rw [hnR, ← Real.exp_sub]; congr 1; ring
  have hmeta := htail n hn
  change metaConverseSupInf n N Γ V ρ ≤ 1 + C / √(n : ℝ) - Kval at hmeta
  dsimp only [η] at hC_n hexp_n
  linarith

end ConverseTheorem

end Papers.arxiv_2501_10953
