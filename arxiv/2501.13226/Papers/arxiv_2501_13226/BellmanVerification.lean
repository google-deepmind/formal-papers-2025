module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Saad Kriouile, Mohamad Assaad, and Touraj Soleymani, "Semantics of Instability in Networked
Control", arXiv:2501.13226 (v1), https://arxiv.org/abs/2501.13226. Original paper copyright (c)
2025 Saad Kriouile, Mohamad Assaad, and Touraj Soleymani, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2501_13226.BellmanOptimality
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Bellman Optimality Verification and Existence of Monotone Bellman Solutions

This module completes the Bellman-equation analysis of Section III.A (Eq. (2)) of Kriouile,
Assaad, and Soleymani (`arXiv:2501.13226v1`):

* Lower-bound and greedy-attainment verification connecting any linearly bounded solution `(θ, V)`
  of `IsBellmanSolution` to the infinite-horizon average cost `longRunAvgCost`
  (`bellmanSolution_le_longRunAvgCost`, `bellmanSolution_greedy_tendsto`,
  `bellmanSolution_greedy_longRunAvgCost`).
* Constructive existence of a monotone, linearly bounded solution `(θ, V)` to the average-cost
  Bellman equation via vanishing-discount contraction on a weighted sequence space and Tychonoff
  sequential compactness (`exists_monotone_bellmanSolution`).

## Main declarations

* `Papers.arxiv_2501_13226.bellmanSolution_le_longRunAvgCost`,
  `Papers.arxiv_2501_13226.bellmanSolution_greedy_tendsto`,
  `Papers.arxiv_2501_13226.bellmanSolution_greedy_longRunAvgCost`,
  `Papers.arxiv_2501_13226.exists_monotone_bellmanSolution`.

## Source correspondence

`arXiv:2501.13226v1` (`main_appendix_conf.tex`), Section III.A (Eq. (2)).

## Formalization notes

See `README.md` regarding average-cost Bellman existence under `r₁ < 1` and vanishing-discount
compactness versus Appendix A's uncentered value-iteration recursion.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_13226

open Filter Finset MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal Topology

/-! ### Bellman Verification for Long-Run Average Cost -/

private lemma integral_abs_eval_le_of_linear_bound
    {r₀ r₁ ρ p q : ℝ} (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁₁ : r₁ ≤ 1)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hsum : 1 ≤ r₀ + r₁) (hr₁lt : r₁ < 1)
    {V : ℕ → ℝ} {C : ℝ} (hbound : ∀ s : ℕ, |V s| ≤ C * ((s : ℝ) + 1))
    (s₀ : ℕ) (π : CausalSchedulingPolicy) (t : ℕ) :
    |∫ ω, V (ω t)
        ∂(aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π)| ≤
      C * ((s₀ : ℝ) + r₁ / (1 - r₁) + 1) := by
  let μ := aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π
  have hC : 0 ≤ C := by
    have h0 := hbound 0; simp only [Nat.cast_zero, zero_add, mul_one] at h0
    exact (abs_nonneg _).trans h0
  have hintS : Integrable (fun ω : ℕ → ℕ ↦ (ω t : ℝ)) μ :=
    integrable_eval_aosiTrajLaw s₀ π (fun n ↦ (n : ℝ)) t
  have hmono : ∫ ω, |V (ω t)| ∂μ ≤ ∫ ω, C * ((ω t : ℝ) + 1) ∂μ :=
    integral_mono (integrable_eval_aosiTrajLaw s₀ π V t).abs
      ((hintS.add (integrable_const 1)).const_mul C) fun ω ↦ hbound (ω t)
  have hcalc : ∫ ω, C * ((ω t : ℝ) + 1) ∂μ = C * ((∫ ω, (ω t : ℝ) ∂μ) + 1) := by
    rw [integral_const_mul, integral_add hintS (integrable_const 1), integral_const,
      probReal_univ, one_smul]
  have hs_le : ∫ ω, (ω t : ℝ) ∂μ ≤ (s₀ : ℝ) + r₁ / (1 - r₁) :=
    integral_state_le_aosiTrajLaw hsum hr₁lt s₀ π t
  calc |∫ ω, V (ω t) ∂μ| ≤ ∫ ω, |V (ω t)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, C * ((ω t : ℝ) + 1) ∂μ := hmono
    _ = C * ((∫ ω, (ω t : ℝ) ∂μ) + 1) := hcalc
    _ ≤ C * ((s₀ : ℝ) + r₁ / (1 - r₁) + 1) := mul_le_mul_of_nonneg_left (by linarith) hC

private lemma sum_integral_eval_succ_sub
    {r₀ r₁ ρ p q : ℝ} {hr₀ : 0 ≤ r₀} {hr₀₁ : r₀ ≤ 1} {hr₁ : 0 ≤ r₁} {hr₁₁ : r₁ ≤ 1}
    {hρ₀ : 0 ≤ ρ} {hρ₁ : ρ ≤ 1} {hp₀ : 0 ≤ p} {hp₁ : p ≤ 1} {hq₀ : 0 ≤ q} {hq₁ : q ≤ 1}
    (s₀ : ℕ) (π : CausalSchedulingPolicy) (V : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        ∫ ω, V (ω (t + 1))
          ∂(aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π) -
      ∑ t ∈ Finset.range T,
        ∫ ω, V (ω t)
          ∂(aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π) =
      ∫ ω, V (ω T)
        ∂(aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π) - V s₀ := by
  rw [← Finset.sum_sub_distrib,
    Finset.sum_range_sub
      (fun t ↦ ∫ ω, V (ω t)
        ∂(aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π)) T,
    integral_eval_zero_aosiTrajLaw s₀ π V]

/-- Bellman lower-bound verification: if `(θ, V)` solves the average-cost Bellman equation with
linearly bounded `V`, then `θ ≤ longRunAvgCost ... s₀ π` for every initial state `s₀` and every
causal scheduling policy `π`. -/
theorem bellmanSolution_le_longRunAvgCost
    {r₀ r₁ ρ p q lam₁ lam₂ θ C : ℝ}
    {hr₀ : 0 ≤ r₀} {hr₀₁ : r₀ ≤ 1} {hr₁ : 0 ≤ r₁} {hr₁₁ : r₁ ≤ 1}
    {hρ₀ : 0 ≤ ρ} {hρ₁ : ρ ≤ 1} {hp₀ : 0 ≤ p} {hp₁ : p ≤ 1} {hq₀ : 0 ≤ q} {hq₁ : q ≤ 1}
    (hsum : 1 ≤ r₀ + r₁) (hr₁lt : r₁ < 1)
    {V : ℕ → ℝ} (hsol : IsBellmanSolution r₀ r₁ ρ p q lam₁ lam₂ θ V)
    (hbound : ∀ s : ℕ, |V s| ≤ C * ((s : ℝ) + 1))
    (s₀ : ℕ) (π : CausalSchedulingPolicy) :
    θ ≤ longRunAvgCost r₀ r₁ ρ p q lam₁ lam₂
      hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π := by
  rw [isBellmanSolution_def] at hsol
  let μ := aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π
  have hstep : ∀ t : ℕ,
      θ + ∫ ω, V (ω t) ∂μ ≤
        (∫ ω, aosiStageCost lam₁ lam₂ (ω t) (π t (Preorder.frestrictLe t ω)) ∂μ) +
          ∫ ω, V (ω (t + 1)) ∂μ := by
    intro t
    have hpt : ∀ ω : ℕ → ℕ,
        θ + V (ω t) ≤
          aosiStageCost lam₁ lam₂ (ω t) (π t (Preorder.frestrictLe t ω)) +
            (aosiIncrementProb r₀ r₁ ρ p q (ω t) (π t (Preorder.frestrictLe t ω)) * V (ω t + 1) +
              aosiResetProb r₀ r₁ ρ p q (ω t) (π t (Preorder.frestrictLe t ω)) * V 0) := by
      intro ω; rw [hsol (ω t), ← add_assoc, ← bellmanActionVal_eq]
      exact bellmanOp_le_actionVal r₀ r₁ ρ p q lam₁ lam₂ V (ω t) _
    have hint1 : Integrable (fun ω : ℕ → ℕ ↦ θ + V (ω t)) μ :=
      (integrable_const θ).add (integrable_eval_aosiTrajLaw s₀ π V t)
    have hint2 : Integrable _ μ :=
      integrable_eval_action_aosiTrajLaw s₀ π (fun s δ ↦ aosiStageCost lam₁ lam₂ s δ) t
    have hint3 : Integrable _ μ :=
      integrable_eval_action_aosiTrajLaw s₀ π
        (fun s δ ↦ aosiIncrementProb r₀ r₁ ρ p q s δ * V (s + 1) +
          aosiResetProb r₀ r₁ ρ p q s δ * V 0) t
    have hmono := integral_mono hint1 (hint2.add hint3) hpt
    dsimp only [μ] at hmono ⊢
    rw [integral_add (integrable_const θ) (integrable_eval_aosiTrajLaw s₀ π V t),
      integral_const, probReal_univ, one_smul] at hmono
    have hadd := integral_add hint2 hint3
    exact hmono.trans_eq (hadd.trans (by rw [← integral_eval_succ_aosiTrajLaw s₀ π V t]))
  let B : ℝ := C * ((s₀ : ℝ) + r₁ / (1 - r₁) + 1) + |V s₀|
  have hfinite : ∀ T : ℕ, 0 < T →
      θ - B / (T : ℝ) ≤
        expectedFiniteAvgCost r₀ r₁ ρ p q lam₁ lam₂
          hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π T := by
    intro T hT
    have hsum_le := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hstep t
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hsum_le
    have htel := sum_integral_eval_succ_sub
      (hr₀ := hr₀) (hr₀₁ := hr₀₁) (hr₁ := hr₁) (hr₁₁ := hr₁₁)
      (hρ₀ := hρ₀) (hρ₁ := hρ₁) (hp₀ := hp₀) (hp₁ := hp₁) (hq₀ := hq₀) (hq₁ := hq₁) s₀ π V T
    have hVT_le := integral_abs_eval_le_of_linear_bound hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁
      hsum hr₁lt hbound s₀ π T
    have hdiff_le : ∫ ω, V (ω T) ∂μ - V s₀ ≤ B := by
      dsimp only [B]; linarith [le_abs_self (∫ ω, V (ω T) ∂μ), neg_le_abs (V s₀)]
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    rw [expectedFiniteAvgCost_eq_sum_integral]
    have hdiv := mul_le_mul_of_nonneg_left
      (by linarith : (T : ℝ) * θ - B ≤ ∑ t ∈ Finset.range T,
        ∫ ω, aosiStageCost lam₁ lam₂ (ω t) (π t (Preorder.frestrictLe t ω)) ∂μ)
      (one_div_nonneg.mpr hTpos.le)
    rwa [mul_sub, ← mul_assoc, one_div_mul_cancel hTpos.ne', one_mul, one_div_mul_eq_div] at hdiv
  have hlim_lhs : Filter.Tendsto (fun T : ℕ ↦ θ - B / (T : ℝ)) Filter.atTop (𝓝 θ) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := θ)).sub
      ((tendsto_const_nhds (x := B)).div_atTop tendsto_natCast_atTop_atTop)
  have hcob : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (expectedFiniteAvgCost r₀ r₁ ρ p q lam₁ lam₂
        hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π) := by
    refine Filter.isCoboundedUnder_ge_of_le Filter.atTop
      (x := (s₀ : ℝ) + r₁ / (1 - r₁) + max (|lam₁|) (|lam₂|)) fun T ↦ ?_
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · rw [expectedFiniteAvgCost_zero]
      have h1r₁ : 0 ≤ 1 - r₁ := sub_nonneg.mpr hr₁lt.le; positivity
    · rw [expectedFiniteAvgCost_eq_sum_integral]
      have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
      have hterm : ∀ t ∈ Finset.range T,
          ∫ ω, aosiStageCost lam₁ lam₂ (ω t) (π t (Preorder.frestrictLe t ω)) ∂μ ≤
            (s₀ : ℝ) + r₁ / (1 - r₁) + max (|lam₁|) (|lam₂|) := by
        intro t _
        have hs_int : Integrable _ μ := integrable_eval_aosiTrajLaw s₀ π (fun n ↦ (n : ℝ)) t
        have ha_int : Integrable _ μ :=
          integrable_eval_action_aosiTrajLaw s₀ π (fun _ δ ↦ actionEnergy lam₁ lam₂ δ) t
        have ha_le : ∫ ω, actionEnergy lam₁ lam₂ (π t (Preorder.frestrictLe t ω)) ∂μ ≤
            max (|lam₁|) (|lam₂|) :=
          (integral_mono ha_int (integrable_const (max (|lam₁|) (|lam₂|))) fun ω ↦ by
            generalize π t (Preorder.frestrictLe t ω) = δ
            fin_cases δ
            · simp only [Fin.zero_eta, Fin.isValue, actionEnergy_zero]
              exact le_max_of_le_left (abs_nonneg lam₁)
            · simp only [Fin.mk_one, Fin.isValue, actionEnergy_one]
              exact le_max_of_le_left (le_abs_self lam₁)
            · simp only [Fin.reduceFinMk, actionEnergy_two]
              exact le_max_of_le_right (le_abs_self lam₂)).trans_eq
            (by rw [integral_const, probReal_univ, one_smul])
        have hs_le : ∫ ω, (ω t : ℝ) ∂μ ≤ (s₀ : ℝ) + r₁ / (1 - r₁) :=
          integral_state_le_aosiTrajLaw hsum hr₁lt s₀ π t
        have hsplit : ∫ ω, aosiStageCost lam₁ lam₂ (ω t) (π t (Preorder.frestrictLe t ω)) ∂μ =
            (∫ ω, (ω t : ℝ) ∂μ) +
              ∫ ω, actionEnergy lam₁ lam₂ (π t (Preorder.frestrictLe t ω)) ∂μ := by
          simpa only [aosiStageCost_apply] using integral_add hs_int ha_int
        rw [hsplit]; linarith
      have hsum_le : ∑ t ∈ Finset.range T,
          ∫ ω, aosiStageCost lam₁ lam₂ (ω t) (π t (Preorder.frestrictLe t ω)) ∂μ ≤
          (T : ℝ) * ((s₀ : ℝ) + r₁ / (1 - r₁) + max (|lam₁|) (|lam₂|)) :=
        (Finset.sum_le_sum hterm).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      exact (mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hTpos.le)).trans_eq
        (by rw [← mul_assoc, one_div_mul_cancel hTpos.ne', one_mul])
  rw [longRunAvgCost_def]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hsub_le : θ - ε ≤
      Filter.liminf (expectedFiniteAvgCost r₀ r₁ ρ p q lam₁ lam₂
        hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π) Filter.atTop := by
    refine Filter.le_liminf_of_le hcob ?_
    rcases ((tendsto_order.1 hlim_lhs).1 (θ - ε) (by linarith)).exists_forall_of_atTop
      with ⟨N₁, hN₁⟩
    refine Filter.eventually_atTop.mpr ⟨max N₁ 1, fun T hT ↦ ?_⟩
    exact (hN₁ T ((le_max_left N₁ 1).trans hT)).le.trans
      (hfinite T (Nat.succ_le_iff.mp ((le_max_right N₁ 1).trans hT)))
  linarith

/-- Bellman optimality verification: any stationary greedy policy `σ` attaining `bellmanOp` at
every state has finite-horizon expected average cost converging to `θ`. -/
theorem bellmanSolution_greedy_tendsto
    {r₀ r₁ ρ p q lam₁ lam₂ θ C : ℝ}
    {hr₀ : 0 ≤ r₀} {hr₀₁ : r₀ ≤ 1} {hr₁ : 0 ≤ r₁} {hr₁₁ : r₁ ≤ 1}
    {hρ₀ : 0 ≤ ρ} {hρ₁ : ρ ≤ 1} {hp₀ : 0 ≤ p} {hp₁ : p ≤ 1} {hq₀ : 0 ≤ q} {hq₁ : q ≤ 1}
    (hsum : 1 ≤ r₀ + r₁) (hr₁lt : r₁ < 1)
    {V : ℕ → ℝ} (hsol : IsBellmanSolution r₀ r₁ ρ p q lam₁ lam₂ θ V)
    (hbound : ∀ s : ℕ, |V s| ≤ C * ((s : ℝ) + 1))
    {σ : ℕ → Fin 3}
    (hgreedy : ∀ s : ℕ,
      bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s (σ s) =
        bellmanOp r₀ r₁ ρ p q lam₁ lam₂ V s)
    (s₀ : ℕ) :
    Filter.Tendsto
      (expectedFiniteAvgCost r₀ r₁ ρ p q lam₁ lam₂
        hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ (stationaryCausalPolicy σ))
      Filter.atTop (𝓝 θ) := by
  rw [isBellmanSolution_def] at hsol
  let π := stationaryCausalPolicy σ
  let μ := aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π
  have hstep : ∀ t : ℕ,
      θ + ∫ ω, V (ω t) ∂μ =
        (∫ ω, aosiStageCost lam₁ lam₂ (ω t) (π t (Preorder.frestrictLe t ω)) ∂μ) +
          ∫ ω, V (ω (t + 1)) ∂μ := by
    intro t
    have hpt : ∀ ω : ℕ → ℕ,
        θ + V (ω t) =
          aosiStageCost lam₁ lam₂ (ω t) (π t (Preorder.frestrictLe t ω)) +
            (aosiIncrementProb r₀ r₁ ρ p q (ω t) (π t (Preorder.frestrictLe t ω)) * V (ω t + 1) +
              aosiResetProb r₀ r₁ ρ p q (ω t) (π t (Preorder.frestrictLe t ω)) * V 0) := by
      intro ω; rw [hsol (ω t), ← hgreedy (ω t), bellmanActionVal_eq, add_assoc]
      simp only [π, stationaryCausalPolicy_frestrictLe]
    have hint2 : Integrable _ μ :=
      integrable_eval_action_aosiTrajLaw s₀ π (fun s δ ↦ aosiStageCost lam₁ lam₂ s δ) t
    have hint3 : Integrable _ μ :=
      integrable_eval_action_aosiTrajLaw s₀ π
        (fun s δ ↦ aosiIncrementProb r₀ r₁ ρ p q s δ * V (s + 1) +
          aosiResetProb r₀ r₁ ρ p q s δ * V 0) t
    have heq := integral_congr_ae (ae_of_all
      (aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π) hpt)
    dsimp only [μ] at heq ⊢
    rw [integral_add (integrable_const θ) (integrable_eval_aosiTrajLaw s₀ π V t),
      integral_const, probReal_univ, one_smul] at heq
    have hadd := integral_add hint2 hint3
    exact heq.trans (hadd.trans (by rw [← integral_eval_succ_aosiTrajLaw s₀ π V t]))
  let B : ℝ := C * ((s₀ : ℝ) + r₁ / (1 - r₁) + 1) + |V s₀|
  have hbound_diff : ∀ T : ℕ, 0 < T →
      |expectedFiniteAvgCost r₀ r₁ ρ p q lam₁ lam₂
          hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π T - θ| ≤ B / (T : ℝ) := by
    intro T hT
    have hsum_eq := Finset.sum_congr rfl fun t (_ : t ∈ Finset.range T) ↦ hstep t
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hsum_eq
    have htel := sum_integral_eval_succ_sub
      (hr₀ := hr₀) (hr₀₁ := hr₀₁) (hr₁ := hr₁) (hr₁₁ := hr₁₁)
      (hρ₀ := hρ₀) (hρ₁ := hρ₁) (hp₀ := hp₀) (hp₁ := hp₁) (hq₀ := hq₀) (hq₁ := hq₁) s₀ π V T
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    rw [expectedFiniteAvgCost_eq_sum_integral]
    have hdiff_eq :
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
            ∫ ω, aosiStageCost lam₁ lam₂ (ω t) (π t (Preorder.frestrictLe t ω)) ∂μ - θ =
          (V s₀ - ∫ ω, V (ω T) ∂μ) / (T : ℝ) := by
      have hlin : ∑ t ∈ Finset.range T,
          ∫ ω, aosiStageCost lam₁ lam₂ (ω t) (π t (Preorder.frestrictLe t ω)) ∂μ =
          (T : ℝ) * θ + (V s₀ - ∫ ω, V (ω T) ∂μ) := by linarith
      rw [hlin, mul_add, ← mul_assoc, one_div_mul_cancel hTpos.ne', one_mul, one_div_mul_eq_div,
        add_sub_cancel_left]
    rw [hdiff_eq, abs_div, Nat.abs_cast]
    have hVT_le := integral_abs_eval_le_of_linear_bound hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁
      hsum hr₁lt hbound s₀ π T
    exact div_le_div_of_nonneg_right
      ((abs_sub _ _).trans (by dsimp only [B]; linarith)) hTpos.le
  rw [Metric.tendsto_atTop]; intro ε hε
  have hB : 0 ≤ B := by
    have h0 := hbound 0; simp only [Nat.cast_zero, zero_add, mul_one] at h0
    have hC : 0 ≤ C := (abs_nonneg _).trans h0
    have h1r₁ : 0 ≤ 1 - r₁ := sub_nonneg.mpr hr₁lt.le
    dsimp only [B]; positivity
  rcases exists_nat_gt (B / ε) with ⟨N, hN⟩
  refine ⟨max N 1, fun T hT ↦ ?_⟩
  have hT1 : 1 ≤ T := (le_max_right N 1).trans hT
  have hTN : (N : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr ((le_max_left N 1).trans hT)
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hT1)
  rw [Real.dist_eq]
  refine (hbound_diff T (Nat.succ_le_iff.mp hT1)).trans_lt ?_
  rw [div_lt_iff₀ hTpos]
  have hB_lt : B < ε * (N : ℝ) := by linarith [(div_lt_iff₀ hε).mp hN, mul_comm (N : ℝ) ε]
  nlinarith

/-- Bellman optimality corollary: for any stationary greedy policy `σ` attaining `bellmanOp`,
`longRunAvgCost ... s₀ (stationaryCausalPolicy σ) = θ`. -/
theorem bellmanSolution_greedy_longRunAvgCost
    {r₀ r₁ ρ p q lam₁ lam₂ θ C : ℝ}
    {hr₀ : 0 ≤ r₀} {hr₀₁ : r₀ ≤ 1} {hr₁ : 0 ≤ r₁} {hr₁₁ : r₁ ≤ 1}
    {hρ₀ : 0 ≤ ρ} {hρ₁ : ρ ≤ 1} {hp₀ : 0 ≤ p} {hp₁ : p ≤ 1} {hq₀ : 0 ≤ q} {hq₁ : q ≤ 1}
    (hsum : 1 ≤ r₀ + r₁) (hr₁lt : r₁ < 1)
    {V : ℕ → ℝ} (hsol : IsBellmanSolution r₀ r₁ ρ p q lam₁ lam₂ θ V)
    (hbound : ∀ s : ℕ, |V s| ≤ C * ((s : ℝ) + 1))
    {σ : ℕ → Fin 3}
    (hgreedy : ∀ s : ℕ,
      bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s (σ s) =
        bellmanOp r₀ r₁ ρ p q lam₁ lam₂ V s)
    (s₀ : ℕ) :
    longRunAvgCost r₀ r₁ ρ p q lam₁ lam₂
      hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ (stationaryCausalPolicy σ) = θ :=
  tendsto_longRunAvgCost_eq
    (bellmanSolution_greedy_tendsto hsum hr₁lt hsol hbound hgreedy s₀)

/-! ### Constructive Existence of a Monotone Bellman Solution -/

private structure WeightedSeq (B : ℝ) (hB : 0 < B) where
  val : ℕ → ℝ
  bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℕ, |val s| ≤ M * ((s : ℝ) + B)

private instance instNonemptyWeightedSeq (B : ℝ) (hB : 0 < B) : Nonempty (WeightedSeq B hB) :=
  ⟨⟨fun _ ↦ 0, ⟨0, le_rfl, fun _ ↦ by simp⟩⟩⟩

@[ext] private lemma WeightedSeq.ext {B : ℝ} {hB : 0 < B} {u v : WeightedSeq B hB}
    (h : ∀ s : ℕ, u.val s = v.val s) : u = v := by
  cases u; cases v; simp only [WeightedSeq.mk.injEq]; exact funext h

private lemma WeightedSeq.bddAbove_diff {B : ℝ} {hB : 0 < B} (u v : WeightedSeq B hB) :
    BddAbove (Set.range fun s : ℕ ↦ |u.val s - v.val s| / ((s : ℝ) + B)) := by
  rcases u.bound with ⟨M₁, _, hM₁⟩; rcases v.bound with ⟨M₂, _, hM₂⟩
  refine ⟨M₁ + M₂, ?_⟩; rintro _ ⟨s, rfl⟩; rw [div_le_iff₀ (by positivity)]
  have htri := abs_sub_le (u.val s) (0 : ℝ) (v.val s)
  simp only [sub_zero, zero_sub, abs_neg] at htri; nlinarith [hM₁ s, hM₂ s]

private noncomputable def WeightedSeq.dist {B : ℝ} {hB : 0 < B} (u v : WeightedSeq B hB) : ℝ :=
  sSup (Set.range fun s : ℕ ↦ |u.val s - v.val s| / ((s : ℝ) + B))

private lemma WeightedSeq.dist_nonneg {B : ℝ} {hB : 0 < B} (u v : WeightedSeq B hB) :
    0 ≤ WeightedSeq.dist u v :=
  (by positivity : 0 ≤ |u.val 0 - v.val 0| / ((0 : ℕ) + B)).trans
    (le_csSup (WeightedSeq.bddAbove_diff u v) ⟨0, rfl⟩)

private lemma WeightedSeq.dist_comm {B : ℝ} {hB : 0 < B} (u v : WeightedSeq B hB) :
    WeightedSeq.dist u v = WeightedSeq.dist v u := by
  unfold WeightedSeq.dist; congr 1; ext y; simp only [Set.mem_range]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, by rw [abs_sub_comm]; exact hs⟩,
    fun ⟨s, hs⟩ ↦ ⟨s, by rw [abs_sub_comm]; exact hs⟩⟩

private lemma WeightedSeq.abs_sub_le_dist {B : ℝ} {hB : 0 < B} (u v : WeightedSeq B hB) (s : ℕ) :
    |u.val s - v.val s| ≤ WeightedSeq.dist u v * ((s : ℝ) + B) :=
  (div_le_iff₀ (by positivity)).mp (le_csSup (WeightedSeq.bddAbove_diff u v) ⟨s, rfl⟩)

private lemma WeightedSeq.dist_le_of {B : ℝ} {hB : 0 < B} (u v : WeightedSeq B hB)
    {d : ℝ} (h : ∀ s : ℕ, |u.val s - v.val s| ≤ d * ((s : ℝ) + B)) :
    WeightedSeq.dist u v ≤ d := by
  refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨s, rfl⟩
  exact (div_le_iff₀ (by positivity)).mpr (h s)

private instance instMetricSpaceWeightedSeq (B : ℝ) (hB : 0 < B) :
    MetricSpace (WeightedSeq B hB) where
  dist := WeightedSeq.dist
  dist_self u := le_antisymm
    (WeightedSeq.dist_le_of u u fun s ↦ by simp) (WeightedSeq.dist_nonneg u u)
  dist_comm := WeightedSeq.dist_comm
  dist_triangle u v w := by
    refine WeightedSeq.dist_le_of u w fun s ↦ ?_
    have htri := abs_sub_le (u.val s) (v.val s) (w.val s)
    linarith [WeightedSeq.abs_sub_le_dist u v s, WeightedSeq.abs_sub_le_dist v w s]
  eq_of_dist_eq_zero {u v} h := by
    ext s
    have h1 := WeightedSeq.abs_sub_le_dist u v s
    rw [h, zero_mul] at h1
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h1)

private instance instCompleteSpaceWeightedSeq (B : ℝ) (hB : 0 < B) :
    CompleteSpace (WeightedSeq B hB) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  have hf_coord : ∀ s : ℕ, CauchySeq (fun n : ℕ ↦ (f n).val s) := by
    intro s; rw [Metric.cauchySeq_iff] at hf ⊢; intro ε hε
    have hw : 0 < (s : ℝ) + B := by positivity
    rcases hf (ε / ((s : ℝ) + B)) (div_pos hε hw) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [Real.dist_eq]
    calc
      |(f m).val s - (f n).val s| ≤ dist (f m) (f n) * ((s : ℝ) + B) :=
        WeightedSeq.abs_sub_le_dist (f m) (f n) s
      _ < (ε / ((s : ℝ) + B)) * ((s : ℝ) + B) := mul_lt_mul_of_pos_right (hN m hm n hn) hw
      _ = ε := div_mul_cancel₀ ε hw.ne'
  let v : ℕ → ℝ := fun s ↦ Classical.choose (cauchySeq_tendsto_of_complete (hf_coord s))
  have hv_lim : ∀ s : ℕ, Filter.Tendsto (fun n : ℕ ↦ (f n).val s) Filter.atTop (𝓝 (v s)) :=
    fun s ↦ Classical.choose_spec (cauchySeq_tendsto_of_complete (hf_coord s))
  rcases Metric.cauchySeq_iff.mp hf 1 zero_lt_one with ⟨N₀, hN₀⟩
  let R : ℝ := 1 + (Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    fun n ↦ dist (f n) (f N₀)
  have hR : ∀ n : ℕ, dist (f n) (f N₀) ≤ R := by
    intro n; by_cases hn : N₀ ≤ n
    · have h1 := (hN₀ n hn N₀ le_rfl).le
      have h2 : 0 ≤ (Finset.range (N₀ + 1)).sup'
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ fun m ↦ dist (f m) (f N₀) :=
        le_trans dist_nonneg (Finset.le_sup' (fun m ↦ dist (f m) (f N₀))
          (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
      dsimp only [R]; linarith
    · have h1 := Finset.le_sup' (fun m ↦ dist (f m) (f N₀))
        (Finset.mem_range.mpr (show n < N₀ + 1 by omega))
      dsimp only [R]; linarith
  rcases (f N₀).bound with ⟨M₀, hM₀_nn, hM₀⟩
  have hv_bound : ∀ s : ℕ, |v s| ≤ (R + M₀) * ((s : ℝ) + B) := by
    intro s
    refine le_of_tendsto ((hv_lim s).abs) (Eventually.of_forall fun n ↦ ?_)
    have h1 : |(f n).val s - (f N₀).val s| ≤ dist (f n) (f N₀) * ((s : ℝ) + B) :=
      WeightedSeq.abs_sub_le_dist (f n) (f N₀) s
    have h2 : dist (f n) (f N₀) * ((s : ℝ) + B) ≤ R * ((s : ℝ) + B) :=
      mul_le_mul_of_nonneg_right (hR n) (by positivity)
    have htri := abs_sub_le ((f n).val s) ((f N₀).val s) (0 : ℝ)
    simp only [sub_zero] at htri; linarith [hM₀ s]
  let uLim : WeightedSeq B hB :=
    ⟨v, ⟨R + M₀, add_nonneg (dist_nonneg.trans (hR 0)) hM₀_nn, hv_bound⟩⟩
  refine ⟨uLim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  rcases Metric.cauchySeq_iff.mp hf (ε / 2) (half_pos hε) with ⟨N, hN⟩
  refine ⟨N, fun m hm ↦ ?_⟩
  have hdist_le : dist (f m) uLim ≤ ε / 2 := by
    refine WeightedSeq.dist_le_of (f m) uLim fun s ↦ ?_
    refine le_of_tendsto ((tendsto_const_nhds.sub (hv_lim s)).abs)
      (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    exact (WeightedSeq.abs_sub_le_dist (f m) (f n) s).trans
      (mul_le_mul_of_nonneg_right (hN m hm n hn).le (by positivity))
  linarith

private lemma continuous_weightedSeq_eval (B : ℝ) (hB : 0 < B) (s : ℕ) :
    Continuous (fun u : WeightedSeq B hB ↦ u.val s) := by
  rw [Metric.continuous_iff]; intro u ε hε
  have hw : 0 < (s : ℝ) + B := by positivity
  refine ⟨ε / ((s : ℝ) + B), div_pos hε hw, fun v hv ↦ ?_⟩; rw [Real.dist_eq]
  calc
    |v.val s - u.val s| ≤ dist v u * ((s : ℝ) + B) := WeightedSeq.abs_sub_le_dist v u s
    _ < (ε / ((s : ℝ) + B)) * ((s : ℝ) + B) := mul_lt_mul_of_pos_right hv hw
    _ = ε := div_mul_cancel₀ ε hw.ne'

private lemma isClosed_weightedSeq_nonneg (B : ℝ) (hB : 0 < B) :
    IsClosed {u : WeightedSeq B hB | ∀ s : ℕ, 0 ≤ u.val s} := by
  have heq : {u : WeightedSeq B hB | ∀ s : ℕ, 0 ≤ u.val s} =
      ⋂ s : ℕ, {u : WeightedSeq B hB | 0 ≤ u.val s} := by ext; simp
  rw [heq]
  exact isClosed_iInter fun s ↦ isClosed_le continuous_const (continuous_weightedSeq_eval B hB s)

private lemma isClosed_weightedSeq_monotone (B : ℝ) (hB : 0 < B) :
    IsClosed {u : WeightedSeq B hB | Monotone u.val} := by
  have heq : {u : WeightedSeq B hB | Monotone u.val} =
      ⋂ (s₁ : ℕ) (s₂ : ℕ) (_ : s₁ ≤ s₂), {u : WeightedSeq B hB | u.val s₁ ≤ u.val s₂} := by
    ext; simp [Monotone]
  rw [heq]
  exact isClosed_iInter fun s₁ ↦ isClosed_iInter fun s₂ ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_weightedSeq_eval B hB s₁) (continuous_weightedSeq_eval B hB s₂)

private def discBellmanOp (r₀ r₁ ρ p q lam₁ lam₂ γ : ℝ) (V : ℕ → ℝ) (s : ℕ) : ℝ :=
  bellmanOp r₀ r₁ ρ p q lam₁ lam₂ (fun s' ↦ γ * V s') s

private lemma abs_min2_sub_min2_le (b₁ c₁ b₂ c₂ : ℝ) :
    |min b₁ c₁ - min b₂ c₂| ≤ max |b₁ - b₂| |c₁ - c₂| := by
  rcases le_total b₁ c₁ with h1 | h1 <;> rcases le_total b₂ c₂ with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]; exact le_max_left _ _
  · rw [min_eq_left h1, min_eq_right h2, abs_le]
    have hb := abs_le.mp (le_max_left |b₁ - b₂| |c₁ - c₂|)
    have hc := abs_le.mp (le_max_right |b₁ - b₂| |c₁ - c₂|)
    exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right h1, min_eq_left h2, abs_le]
    have hb := abs_le.mp (le_max_left |b₁ - b₂| |c₁ - c₂|)
    have hc := abs_le.mp (le_max_right |b₁ - b₂| |c₁ - c₂|)
    exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right h1, min_eq_right h2]; exact le_max_right _ _

private lemma abs_min3_sub_min3_le (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    |min a₁ (min b₁ c₁) - min a₂ (min b₂ c₂)| ≤
      max |a₁ - a₂| (max |b₁ - b₂| |c₁ - c₂|) :=
  (abs_min2_sub_min2_le a₁ (min b₁ c₁) a₂ (min b₂ c₂)).trans
    (max_le_max_left _ (abs_min2_sub_min2_le b₁ c₁ b₂ c₂))

private lemma discBellmanOp_abs_sub_le
    {r₀ r₁ ρ p q lam₁ lam₂ γ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁₁ : r₁ ≤ 1)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {B : ℝ} (hB_eq : B = 2 * γ / (1 - γ) + 1)
    {V W : ℕ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hVW : ∀ s : ℕ, |V s - W s| ≤ d * ((s : ℝ) + B)) (s : ℕ) :
    |discBellmanOp r₀ r₁ ρ p q lam₁ lam₂ γ V s -
        discBellmanOp r₀ r₁ ρ p q lam₁ lam₂ γ W s| ≤
      ((1 + γ) / 2) * d * ((s : ℝ) + B) := by
  have hB_pos : 0 < B := by rw [hB_eq]; positivity
  have hact : ∀ δ : Fin 3,
      |bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ (fun s' ↦ γ * V s') s δ -
          bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ (fun s' ↦ γ * W s') s δ| ≤
        ((1 + γ) / 2) * d * ((s : ℝ) + B) := by
    intro δ; rw [bellmanActionVal_eq, bellmanActionVal_eq]
    have hp_nn := aosiIncrementProb_nonneg hr₀₁ hr₁ hρ₀ hρ₁ hp₁ hq₁ s δ
    have hp_le := aosiIncrementProb_le_one hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hp₀ hq₀ s δ
    have hq_nn := aosiResetProb_nonneg hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hp₀ hq₀ s δ
    have hdiff_eq :
        (aosiStageCost lam₁ lam₂ s δ + aosiIncrementProb r₀ r₁ ρ p q s δ * (γ * V (s + 1)) +
            aosiResetProb r₀ r₁ ρ p q s δ * (γ * V 0)) -
          (aosiStageCost lam₁ lam₂ s δ + aosiIncrementProb r₀ r₁ ρ p q s δ * (γ * W (s + 1)) +
            aosiResetProb r₀ r₁ ρ p q s δ * (γ * W 0)) =
          γ * (aosiIncrementProb r₀ r₁ ρ p q s δ * (V (s + 1) - W (s + 1)) +
            aosiResetProb r₀ r₁ ρ p q s δ * (V 0 - W 0)) := by ring
    rw [hdiff_eq, abs_mul, abs_of_nonneg hγ₀]
    have h1 := hVW (s + 1); push_cast at h1
    have h0 := hVW 0; simp only [Nat.cast_zero, zero_add] at h0
    have htri : |aosiIncrementProb r₀ r₁ ρ p q s δ * (V (s + 1) - W (s + 1)) +
        aosiResetProb r₀ r₁ ρ p q s δ * (V 0 - W 0)| ≤
        aosiIncrementProb r₀ r₁ ρ p q s δ * (d * ((s : ℝ) + 1 + B)) +
          aosiResetProb r₀ r₁ ρ p q s δ * (d * B) := by
      calc
        |aosiIncrementProb r₀ r₁ ρ p q s δ * (V (s + 1) - W (s + 1)) +
            aosiResetProb r₀ r₁ ρ p q s δ * (V 0 - W 0)| ≤
            |aosiIncrementProb r₀ r₁ ρ p q s δ * (V (s + 1) - W (s + 1))| +
              |aosiResetProb r₀ r₁ ρ p q s δ * (V 0 - W 0)| := abs_add_le _ _
        _ = aosiIncrementProb r₀ r₁ ρ p q s δ * |V (s + 1) - W (s + 1)| +
              aosiResetProb r₀ r₁ ρ p q s δ * |V 0 - W 0| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hp_nn, abs_of_nonneg hq_nn]
        _ ≤ aosiIncrementProb r₀ r₁ ρ p q s δ * (d * ((s : ℝ) + 1 + B)) +
              aosiResetProb r₀ r₁ ρ p q s δ * (d * B) := by gcongr
    have hw_le : aosiIncrementProb r₀ r₁ ρ p q s δ * (d * ((s : ℝ) + 1 + B)) +
        aosiResetProb r₀ r₁ ρ p q s δ * (d * B) ≤ d * ((s : ℝ) + 1 + B) := by
      have hid : aosiIncrementProb r₀ r₁ ρ p q s δ * (d * ((s : ℝ) + 1 + B)) +
          aosiResetProb r₀ r₁ ρ p q s δ * (d * B) =
          d * B + d * ((s : ℝ) + 1) * aosiIncrementProb r₀ r₁ ρ p q s δ := by
        linear_combination (d * B) * aosiIncrementProb_add_aosiResetProb r₀ r₁ ρ p q s δ
      rw [hid]
      linarith [mul_le_of_le_one_right (by positivity : 0 ≤ d * ((s : ℝ) + 1)) hp_le]
    have hγ_step : γ * (d * ((s : ℝ) + 1 + B)) ≤ ((1 + γ) / 2) * d * ((s : ℝ) + B) := by
      have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
      have h_inner : γ * ((s : ℝ) + 1 + B) ≤ ((1 + γ) / 2) * ((s : ℝ) + B) := by
        rw [hB_eq]
        have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
        have hdiff_id : ((1 + γ) / 2) * ((s : ℝ) + (2 * γ / (1 - γ) + 1)) -
            γ * ((s : ℝ) + 1 + (2 * γ / (1 - γ) + 1)) = (1 - γ) / 2 * ((s : ℝ) + 1) := by
          field_simp [h1γ.ne']; ring
        have hpos : 0 ≤ (1 - γ) / 2 * ((s : ℝ) + 1) := by positivity
        linarith
      calc
        γ * (d * ((s : ℝ) + 1 + B)) = d * (γ * ((s : ℝ) + 1 + B)) := by ring
        _ ≤ d * (((1 + γ) / 2) * ((s : ℝ) + B)) := mul_le_mul_of_nonneg_left h_inner hd
        _ = ((1 + γ) / 2) * d * ((s : ℝ) + B) := by ring
    exact (mul_le_mul_of_nonneg_left (htri.trans hw_le) hγ₀).trans hγ_step
  dsimp only [discBellmanOp]; rw [bellmanOp_def, bellmanOp_def]
  exact (abs_min3_sub_min3_le _ _ _ _ _ _).trans (max_le (hact 0) (max_le (hact 1) (hact 2)))

private noncomputable def discBellmanMap
    {r₀ r₁ ρ p q : ℝ} (lam₁ lam₂ : ℝ) {γ B : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁₁ : r₁ ≤ 1)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hB_eq : B = 2 * γ / (1 - γ) + 1) (hB : 0 < B)
    (u : WeightedSeq B hB) : WeightedSeq B hB where
  val := discBellmanOp r₀ r₁ ρ p q lam₁ lam₂ γ u.val
  bound := by
    let M₀ : ℝ := 1 + |lam₁| + |lam₂|
    have hM₀_nn : 0 ≤ M₀ := by dsimp only [M₀]; positivity
    have h0_bound : ∀ s : ℕ, |discBellmanOp r₀ r₁ ρ p q lam₁ lam₂ γ (fun _ ↦ 0) s| ≤
        M₀ * ((s : ℝ) + B) := by
      intro s
      have hB_ge : 1 ≤ B := by rw [hB_eq]; linarith [show 0 ≤ 2 * γ / (1 - γ) by positivity]
      have hact : ∀ δ : Fin 3,
          |bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ (fun _ ↦ γ * 0) s δ| ≤
            M₀ * ((s : ℝ) + B) := by
        intro δ; rw [bellmanActionVal_eq, aosiStageCost_apply]; simp only [mul_zero, add_zero]
        have ha_le : |actionEnergy lam₁ lam₂ δ| ≤ |lam₁| + |lam₂| := by
          fin_cases δ
          · simp only [Fin.zero_eta, Fin.isValue, actionEnergy_zero, abs_zero]; positivity
          · simp [abs_nonneg]
          · simp [abs_nonneg]
        have habs : |(s : ℝ) + actionEnergy lam₁ lam₂ δ| ≤ (s : ℝ) + |lam₁| + |lam₂| :=
          (abs_add_le _ _).trans (by rw [Nat.abs_cast]; linarith)
        have hB_ge : 1 ≤ B := by rw [hB_eq]; linarith [show 0 ≤ 2 * γ / (1 - γ) by positivity]
        dsimp only [M₀]; nlinarith [Nat.cast_nonneg (α := ℝ) s, abs_nonneg lam₁, abs_nonneg lam₂]
      dsimp only [discBellmanOp]; rw [bellmanOp_def, abs_le]
      have h0 := abs_le.mp (hact 0); have h1 := abs_le.mp (hact 1); have h2 := abs_le.mp (hact 2)
      exact ⟨by rw [le_min_iff, le_min_iff]; exact ⟨h0.1, h1.1, h2.1⟩, (min_le_left _ _).trans h0.2⟩
    let z : WeightedSeq B hB := ⟨fun _ ↦ 0, ⟨0, le_rfl, fun _ ↦ by simp⟩⟩
    refine ⟨((1 + γ) / 2) * dist u z + M₀, by positivity, fun s ↦ ?_⟩
    have hdiff := discBellmanOp_abs_sub_le (lam₁ := lam₁) (lam₂ := lam₂)
      hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ hγ₀ hγ₁
      hB_eq (dist_nonneg (x := u) (y := z)) (fun s' ↦ WeightedSeq.abs_sub_le_dist u z s') s
    have htri := abs_sub_le (discBellmanOp r₀ r₁ ρ p q lam₁ lam₂ γ u.val s)
      (discBellmanOp r₀ r₁ ρ p q lam₁ lam₂ γ z.val s) (0 : ℝ)
    simp only [sub_zero] at htri; have h0 := h0_bound s; dsimp only [z] at hdiff htri; linarith

private lemma contractingWith_discBellmanMap
    {r₀ r₁ ρ p q : ℝ} (lam₁ lam₂ : ℝ) {γ B : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁₁ : r₁ ≤ 1)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hB_eq : B = 2 * γ / (1 - γ) + 1) (hB : 0 < B) :
    ContractingWith ⟨(1 + γ) / 2, by positivity⟩
      (discBellmanMap lam₁ lam₂ hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ hγ₀ hγ₁ hB_eq hB) :=
  ⟨NNReal.coe_lt_coe.mp (show ((1 + γ) / 2 : ℝ) < 1 by linarith),
    LipschitzWith.of_dist_le_mul fun u v ↦ WeightedSeq.dist_le_of _ _ fun s ↦
      discBellmanOp_abs_sub_le (lam₁ := lam₁) (lam₂ := lam₂)
        hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ hγ₀ hγ₁
        hB_eq dist_nonneg (fun s' ↦ WeightedSeq.abs_sub_le_dist u v s') s⟩

private lemma tendsto_nat_add_one_mul_pow_zero {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * r ^ n) Filter.atTop (𝓝 0) := by
  by_cases hr : r = 0
  · subst hr; exact tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ by
      rw [zero_pow (by omega), mul_zero]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr₀ (Ne.symm hr)
    let q : ℝ := (1 + r) / 2
    have hq_pos : 0 < q := by dsimp only [q]; linarith
    have hq_lt : q < 1 := by dsimp only [q]; linarith
    have hratio : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1))
        Filter.atTop (𝓝 1) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [add_zero] at h1; refine h1.congr fun n ↦ ?_
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn1]; ring
    rcases ((tendsto_order.1 hratio).2 (q / r)
      ((one_lt_div hr_pos).mpr (by dsimp only [q]; linarith))).exists_forall_of_atTop with ⟨N, hN⟩
    have hbound : ∀ k : ℕ, ((N + k : ℕ) : ℝ) + 1 ≤ ((N : ℝ) + 1) * (q / r) ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hpos : (0 : ℝ) < ((N + k : ℕ) : ℝ) + 1 := by positivity
        have hmul := (div_le_iff₀ hpos).mp (hN (N + k) (Nat.le_add_right N k)).le
        push_cast at hmul ih ⊢
        calc (N : ℝ) + ((k : ℝ) + 1) + 1 = (N : ℝ) + (k : ℝ) + 2 := by ring
          _ ≤ (q / r) * ((N : ℝ) + (k : ℝ) + 1) := hmul
          _ ≤ (q / r) * (((N : ℝ) + 1) * (q / r) ^ k) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
          _ = ((N : ℝ) + 1) * (q / r) ^ (k + 1) := by rw [pow_succ]; ring
    have hlim_q : Filter.Tendsto (fun k : ℕ ↦ (((N : ℝ) + 1) * r ^ N) * q ^ k)
        Filter.atTop (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt)
    rw [Metric.tendsto_atTop] at hlim_q ⊢; intro ε hε
    rcases hlim_q ε hε with ⟨K, hK⟩; refine ⟨N + K, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N K) hn)
    have hpow : (q / r) ^ k * r ^ (N + k) = r ^ N * q ^ k := by
      rw [div_pow, pow_add]; field_simp [pow_ne_zero k hr_pos.ne']
    have hle_k : (((N + k : ℕ) : ℝ) + 1) * r ^ (N + k) ≤ (((N : ℝ) + 1) * r ^ N) * q ^ k :=
      (mul_le_mul_of_nonneg_right (hbound k) (pow_nonneg hr₀ _)).trans_eq
        (by rw [mul_assoc, hpow]; ring)
    have hK_k := hK k (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hK_k ⊢; exact hle_k.trans_lt hK_k

/-- Constructive existence of a monotone solution `(θ, V)` to the average-cost Bellman
equation with linearly bounded relative value function `V`, obtained via vanishing-discount
contraction on a weighted sequence space and Tychonoff sequential compactness. -/
theorem exists_monotone_bellmanSolution
    {r₀ r₁ ρ p q lam₁ lam₂ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁lt : r₁ < 1) (hsum : 1 ≤ r₀ + r₁)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) :
    ∃ (θ : ℝ) (V : ℕ → ℝ) (C : ℝ),
      IsBellmanSolution r₀ r₁ ρ p q lam₁ lam₂ θ V ∧
      Monotone V ∧
      ∀ s : ℕ, |V s| ≤ C * ((s : ℝ) + 1) := by
  have hr₁₁ : r₁ ≤ 1 := hr₁lt.le
  have h1r₁ : 0 < 1 - r₁ := sub_pos.mpr hr₁lt
  let γ : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hγ_bounds : ∀ k : ℕ, 0 < γ k ∧ γ k < 1 := fun k ↦ by
    dsimp only [γ]; have hdiv_pos : 0 < 1 / ((k : ℝ) + 2) := by positivity
    have hdiv_le : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact ⟨by linarith, by linarith⟩
  let B : ℕ → ℝ := fun k ↦ 2 * γ k / (1 - γ k) + 1
  have hB_pos : ∀ k : ℕ, 0 < B k := fun k ↦ by
    have ⟨h1, h2⟩ := hγ_bounds k; dsimp only [B]; have : 0 < 1 - γ k := sub_pos.mpr h2; positivity
  let T : ∀ k : ℕ, WeightedSeq (B k) (hB_pos k) → WeightedSeq (B k) (hB_pos k) :=
    fun k ↦ discBellmanMap lam₁ lam₂ hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁
      (hγ_bounds k).1.le (hγ_bounds k).2 rfl (hB_pos k)
  have hT_contr : ∀ k : ℕ,
      ContractingWith ⟨(1 + γ k) / 2, by have := (hγ_bounds k).1; positivity⟩ (T k) :=
    fun k ↦ contractingWith_discBellmanMap lam₁ lam₂ hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁
      (hγ_bounds k).1.le (hγ_bounds k).2 rfl (hB_pos k)
  let uFix : ∀ k : ℕ, WeightedSeq (B k) (hB_pos k) := fun k ↦ (hT_contr k).fixedPoint (T k)
  have huFix_eq : ∀ k s,
      (uFix k).val s = discBellmanOp r₀ r₁ ρ p q lam₁ lam₂ (γ k) (uFix k).val s :=
    fun k s ↦ (congrFun (congrArg WeightedSeq.val ((hT_contr k).fixedPoint_isFixedPt)) s).symm
  let z₀ : ∀ k : ℕ, WeightedSeq (B k) (hB_pos k) :=
    fun k ↦ ⟨fun _ ↦ 0, ⟨0, le_rfl, fun _ ↦ by simp⟩⟩
  have huFix_nonneg : ∀ k s, 0 ≤ (uFix k).val s := by
    intro k; refine (isClosed_weightedSeq_nonneg (B k) (hB_pos k)).mem_of_tendsto
      ((hT_contr k).tendsto_iterate_fixedPoint (z₀ k)) (Eventually.of_forall fun n ↦ ?_)
    induction n with
    | zero => intro s; simp [z₀]
    | succ n ih =>
      intro s; rw [Function.iterate_succ_apply']
      change 0 ≤ discBellmanOp r₀ r₁ ρ p q lam₁ lam₂ (γ k) ((T k)^[n] (z₀ k)).val s
      dsimp only [discBellmanOp]; rw [le_bellmanOp_iff]; intro δ; rw [bellmanActionVal_eq]
      have hc := aosiStageCost_nonneg hlam₁ hlam₂ s δ
      have hp := aosiIncrementProb_nonneg hr₀₁ hr₁ hρ₀ hρ₁ hp₁ hq₁ s δ
      have hq := aosiResetProb_nonneg hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hp₀ hq₀ s δ
      have hγ := (hγ_bounds k).1.le; have hu1 := ih (s + 1); have hu0 := ih 0; positivity
  have huFix_mono : ∀ k, Monotone (uFix k).val := by
    intro k; refine (isClosed_weightedSeq_monotone (B k) (hB_pos k)).mem_of_tendsto
      ((hT_contr k).tendsto_iterate_fixedPoint (z₀ k)) (Eventually.of_forall fun n ↦ ?_)
    induction n with
    | zero => intro _ _ _; simp [z₀]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact monotone_bellmanOp hr₀ hr₀₁ hr₁ hr₁₁ hsum hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁
        (fun _ _ hs ↦ mul_le_mul_of_nonneg_left (ih hs) (hγ_bounds k).1.le)
  let Vtilde : ℕ → ℕ → ℝ := fun k s ↦ (uFix k).val s - (uFix k).val 0
  have hVtilde_nn : ∀ k s, 0 ≤ Vtilde k s :=
    fun k s ↦ sub_nonneg.mpr (huFix_mono k (Nat.zero_le s))
  have hVtilde_rec : ∀ k s,
      (1 - γ k) * (uFix k).val 0 + Vtilde k s ≤ (s : ℝ) + r₁ * Vtilde k (s + 1) := by
    intro k s
    have hle0 : (uFix k).val s ≤
        bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ (fun s' ↦ γ k * (uFix k).val s') s 0 := by
      rw [huFix_eq k s]; exact bellmanOp_le_actionVal r₀ r₁ ρ p q lam₁ lam₂ _ s 0
    rw [bellmanActionVal_zero] at hle0
    have hprod_le : γ k * baseInstabilityProb r₀ r₁ s ≤ r₁ :=
      (mul_le_mul_of_nonneg_right (hγ_bounds k).2.le
        (baseInstabilityProb_nonneg hr₀₁ hr₁ s)).trans
        ((one_mul _).trans_le (baseInstabilityProb_le hsum s))
    have h1 := mul_le_mul_of_nonneg_right hprod_le (hVtilde_nn k (s + 1))
    dsimp only [Vtilde] at h1 ⊢; linarith
  let A : ℝ := 1 / (1 - r₁)
  let B₀ : ℝ := r₁ / (1 - r₁) ^ 2
  have hVtilde_lin : ∀ k s, Vtilde k s ≤ A * (s : ℝ) + B₀ := by
    intro k
    have hstep_lin : ∀ s : ℕ,
        Vtilde k s - (A * (s : ℝ) + B₀) ≤
          r₁ * (Vtilde k (s + 1) - (A * ((s + 1 : ℕ) : ℝ) + B₀)) := by
      intro s
      have h0_nn : 0 ≤ (1 - γ k) * (uFix k).val 0 :=
        mul_nonneg (sub_nonneg.mpr (hγ_bounds k).2.le) (huFix_nonneg k 0)
      have hid : (s : ℝ) + r₁ * (A * ((s + 1 : ℕ) : ℝ) + B₀) = A * (s : ℝ) + B₀ := by
        push_cast; dsimp only [A, B₀]; field_simp [h1r₁.ne']; ring
      linarith [hVtilde_rec k s]
    have hiter : ∀ n s : ℕ,
        Vtilde k s - (A * (s : ℝ) + B₀) ≤
          r₁ ^ n * |Vtilde k (s + n) - (A * ((s + n : ℕ) : ℝ) + B₀)| := by
      intro n; induction n with
      | zero => intro s; simp only [pow_zero, one_mul, add_zero]; exact le_abs_self _
      | succ n ih =>
        intro s; have hmul := mul_le_mul_of_nonneg_left (ih (s + 1)) hr₁
        rw [show s + 1 + n = s + (n + 1) by omega] at hmul
        exact (hstep_lin s).trans (hmul.trans_eq (by rw [pow_succ']; ring))
    rcases (uFix k).bound with ⟨M_k, hM_k_nn, hM_k⟩; intro s
    let K : ℝ := M_k + A
    let L : ℝ := M_k * ((s : ℝ) + B k) + |(uFix k).val 0| + A * (s : ℝ) + B₀
    have hlim_rhs : Filter.Tendsto
        (fun n : ℕ ↦ r₁ ^ n * |Vtilde k (s + n) - (A * ((s + n : ℕ) : ℝ) + B₀)|)
        Filter.atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [mul_zero] using
          (tendsto_const_nhds (x := K + L)).mul (tendsto_nat_add_one_mul_pow_zero hr₁ hr₁lt))
        (Eventually.of_forall fun n ↦ mul_nonneg (pow_nonneg hr₁ n) (abs_nonneg _))
        (Eventually.of_forall fun n ↦ ?_)
      have hb1 := hM_k (s + n)
      have htri1 := abs_sub_le ((uFix k).val (s + n)) (0 : ℝ) ((uFix k).val 0)
      have htri2 := abs_sub_le (Vtilde k (s + n)) (0 : ℝ) (A * ((s + n : ℕ) : ℝ) + B₀)
      have habs_lin : |A * ((s + n : ℕ) : ℝ) + B₀| = A * ((s + n : ℕ) : ℝ) + B₀ :=
        abs_of_nonneg (by dsimp only [A, B₀]; positivity)
      simp only [sub_zero, zero_sub, abs_neg] at htri1 htri2
      push_cast at hb1 htri1 htri2 habs_lin ⊢
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hB_nn : 0 ≤ (s : ℝ) + B k := by have := (hB_pos k).le; positivity
      have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
      have hB₀_nn : 0 ≤ B₀ := by dsimp only [B₀]; positivity
      have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      have h1 : |(uFix k).val (s + n) - (uFix k).val 0| ≤
          (M_k + M_k * ((s : ℝ) + B k) + |(uFix k).val 0|) * ((n : ℝ) + 1) := by
        have hM_prod : 0 ≤ M_k * ((s : ℝ) + B k) := mul_nonneg hM_k_nn hB_nn
        nlinarith [abs_nonneg ((uFix k).val 0)]
      have h2 : A * ((s : ℝ) + (n : ℝ)) + B₀ ≤ (A + A * (s : ℝ) + B₀) * ((n : ℝ) + 1) := by
        nlinarith [mul_nonneg hA_nn hs_nn]
      have habs_tot : |Vtilde k (s + n) - (A * ((s : ℝ) + (n : ℝ)) + B₀)| ≤
          (K + L) * ((n : ℝ) + 1) := by
        dsimp only [Vtilde, K, L] at htri2 ⊢; linarith
      exact (mul_le_mul_of_nonneg_left habs_tot (pow_nonneg hr₁ n)).trans_eq (by ring)
    linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs
      (Eventually.of_forall fun n ↦ hiter n s)]
  let C₀ : ℝ := 1 / (1 - r₁) ^ 2
  have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hVtilde_unif : ∀ k s, Vtilde k s ≤ C₀ * ((s : ℝ) + 1) := by
    intro k s; have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    refine (hVtilde_lin k s).trans ?_; dsimp only [A, B₀, C₀]
    have hid : 1 / (1 - r₁) * (s : ℝ) + r₁ / (1 - r₁) ^ 2 =
        ((1 - r₁) * (s : ℝ) + r₁) / (1 - r₁) ^ 2 := by field_simp [h1r₁.ne']
    rw [hid, div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hθ_unif : ∀ k, 0 ≤ (1 - γ k) * (uFix k).val 0 ∧
      (1 - γ k) * (uFix k).val 0 ≤ 2 * C₀ := by
    intro k; refine ⟨mul_nonneg (sub_nonneg.mpr (hγ_bounds k).2.le) (huFix_nonneg k 0), ?_⟩
    have hrec0 := hVtilde_rec k 0; simp only [Vtilde, sub_self, Nat.cast_zero, zero_add] at hrec0
    have hv1 := hVtilde_unif k 1; simp only [Nat.cast_one] at hv1
    have hrv1 : r₁ * Vtilde k 1 ≤ 2 * C₀ :=
      (mul_le_mul hr₁₁ hv1 (hVtilde_nn k 1) zero_le_one).trans (by linarith)
    linarith
  let Kset : Set (ℕ → ℝ) := Set.pi Set.univ fun m : ℕ ↦ Set.Icc 0 (2 * C₀ * ((m : ℝ) + 1))
  let x : ℕ → ℕ → ℝ := fun k m ↦ match m with
    | 0 => (1 - γ k) * (uFix k).val 0 | s + 1 => Vtilde k s
  have hx_mem : ∀ k : ℕ, x k ∈ Kset := fun k m _ ↦ match m with
    | 0 => by simp only [x, Set.mem_Icc, Nat.cast_zero, zero_add, mul_one]; exact hθ_unif k
    | s + 1 => by
      simp only [x, Set.mem_Icc]
      refine ⟨hVtilde_nn k s, (hVtilde_unif k s).trans ?_⟩; push_cast; nlinarith
  rcases (isCompact_univ_pi fun _ ↦ isCompact_Icc).tendsto_subseq hx_mem with
    ⟨x_lim, hx_lim_mem, φ, hφ_mono, hφ_lim⟩
  have hγ_lim : Filter.Tendsto (fun k ↦ γ (φ k)) Filter.atTop (𝓝 1) := by
    have hbase : Filter.Tendsto γ Filter.atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [sub_zero] at hbase; exact hbase.comp hφ_mono.tendsto_atTop
  have hx_coord : ∀ m : ℕ, Filter.Tendsto (fun k ↦ x (φ k) m) Filter.atTop (𝓝 (x_lim m)) :=
    fun m ↦ ((continuous_apply m).tendsto x_lim).comp hφ_lim
  let θ : ℝ := x_lim 0; let V : ℕ → ℝ := fun s ↦ x_lim (s + 1)
  refine ⟨θ, V, 4 * C₀, ?_, ?_, ?_⟩
  · rw [isBellmanSolution_def]; intro s
    have h_eq_k : ∀ k : ℕ,
        (1 - γ (φ k)) * (uFix (φ k)).val 0 + Vtilde (φ k) s =
          discBellmanOp r₀ r₁ ρ p q lam₁ lam₂ (γ (φ k)) (Vtilde (φ k)) s := by
      intro k; have hfix := huFix_eq (φ k) s
      have hshift : discBellmanOp r₀ r₁ ρ p q lam₁ lam₂ (γ (φ k)) (uFix (φ k)).val s =
          discBellmanOp r₀ r₁ ρ p q lam₁ lam₂ (γ (φ k)) (Vtilde (φ k)) s +
            γ (φ k) * (uFix (φ k)).val 0 := by
        dsimp only [discBellmanOp, Vtilde]
        have hfun : (fun s' ↦ γ (φ k) * (uFix (φ k)).val s') =
            fun s' ↦ γ (φ k) * ((uFix (φ k)).val s' - (uFix (φ k)).val 0) +
              γ (φ k) * (uFix (φ k)).val 0 := by funext s'; ring
        rw [hfun, bellmanOp_add_const]
      dsimp only [Vtilde]; linarith
    have h_act_lim : ∀ δ : Fin 3,
        Filter.Tendsto
          (fun k ↦ bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂
            (fun s' ↦ γ (φ k) * Vtilde (φ k) s') s δ)
          Filter.atTop (𝓝 (bellmanActionVal r₀ r₁ ρ p q lam₁ lam₂ V s δ)) := by
      intro δ; simp only [bellmanActionVal_eq]
      simpa only [one_mul] using (tendsto_const_nhds.add
        (tendsto_const_nhds.mul (hγ_lim.mul (hx_coord (s + 2))))).add
        (tendsto_const_nhds.mul (hγ_lim.mul (hx_coord 1)))
    have h_rhs_lim : Filter.Tendsto
        (fun k ↦ discBellmanOp r₀ r₁ ρ p q lam₁ lam₂ (γ (φ k)) (Vtilde (φ k)) s)
        Filter.atTop (𝓝 (bellmanOp r₀ r₁ ρ p q lam₁ lam₂ V s)) := by
      dsimp only [discBellmanOp]; simp_rw [bellmanOp_def]
      exact (h_act_lim 0).min ((h_act_lim 1).min (h_act_lim 2))
    exact tendsto_nhds_unique (((hx_coord 0).add (hx_coord (s + 1))).congr h_eq_k) h_rhs_lim
  · intro s₁ s₂ hs
    exact le_of_tendsto_of_tendsto (hx_coord (s₁ + 1)) (hx_coord (s₂ + 1))
      (Eventually.of_forall fun k ↦ sub_le_sub_right (huFix_mono (φ k) hs) _)
  · intro s
    have hmem := hx_lim_mem (s + 1) trivial; simp only [Set.mem_Icc] at hmem
    dsimp only [V]; rw [abs_of_nonneg hmem.1]; push_cast at hmem; nlinarith

end Papers.arxiv_2501_13226
