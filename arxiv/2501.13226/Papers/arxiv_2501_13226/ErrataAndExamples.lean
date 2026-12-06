module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Saad Kriouile, Mohamad Assaad, and Touraj Soleymani, "Semantics of Instability in Networked
Control", arXiv:2501.13226 (v1), https://arxiv.org/abs/2501.13226. Original paper copyright (c)
2025 Saad Kriouile, Mohamad Assaad, and Touraj Soleymani, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2501_13226.BellmanVerification
public import Papers.arxiv_2501_13226.ClosedFormObjective

/-!
# Errata Counterexamples and Section IV Benchmark Verification

This module provides concrete machine-checked witnesses on the Section IV parameter suite
(`r₀ = 0.1`, `r₁ = 0.9`, `ρ = 0.1`, `p = 0.5`, `q = 0.9`) of Kriouile, Assaad, and Soleymani
(`arXiv:2501.13226v1`):

* Joint satisfaction of all standing assumptions (`sectionIVParams_nonvacuous`), guaranteeing
  existence of a monotone Bellman solution and an optimal multi-threshold policy.
* Disproof of the literal Section III.B.1 (line 361) transition-parameter formula
  `f = (1 - r₀)(1 - ρ)` (`erratum_dtmcFPaper_ne_aosiIncrementProb`) and failure of the induced
  distribution `paperZeroCaseDist` to satisfy the stationary balance equation at state `0`
  (`erratum_paperZeroCaseDist_not_stationary`).
* Exact evaluation of `closedFormCost` at `(n₁, n₂) = (0, 0)` and formal proof of Section IV's
  `λ₂ = 0` invariance property (`longRunAvgCost_zero_zero_le_of_snd_zero`).

## Main declarations

* `Papers.arxiv_2501_13226.sectionIVParams_nonvacuous`
* `Papers.arxiv_2501_13226.erratum_dtmcFPaper_ne_aosiIncrementProb`
* `Papers.arxiv_2501_13226.erratum_paperZeroCaseDist_not_stationary`
* `Papers.arxiv_2501_13226.sectionIV_benchmark_closedFormCost_zero_zero`
* `Papers.arxiv_2501_13226.longRunAvgCost_zero_zero_le_of_snd_zero`
* `Papers.arxiv_2501_13226.closedFormCost_zero_zero_le_of_snd_zero`

## Source correspondence

`arXiv:2501.13226v1` (`main_appendix_conf.tex`), Section III.B.1 (line 361) and Section IV
(`Numerical Results`, lines 505–543).

## Formalization notes

Documents and disproves the Section III.B.1 (line 361) formula `f = (1 - r_0)(1 - ρ)`
(`dtmcFPaper`), which omits the stabilization probability `q` present in Section II.B (line 250)
`f = (1 - r_0)(1 - ρ q)` (`dtmcF`). See `README.md` for full details.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_13226

open Finset Filter Topology

/-! ### Non-Vacuity on the Section IV Benchmark Parameters -/

/-- The Section IV benchmark parameters (`r₀ = 0.1`, `r₁ = 0.9`, `ρ = 0.1`, `p = 1/2`, `q = 0.9`)
jointly satisfy all standing assumptions of the paper and admit a monotone Bellman solution and an
optimal multi-threshold policy `(n₁, n₂)` with `n₁ ≤ n₂` for every `λ₁, λ₂ ≥ 0`. -/
theorem sectionIVParams_nonvacuous {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) :
    let r₀ : ℝ := 1 / 10; let r₁ : ℝ := 9 / 10; let ρ : ℝ := 1 / 10
    let p : ℝ := 1 / 2; let q : ℝ := 9 / 10
    (0 ≤ r₀ ∧ r₀ ≤ 1 ∧ 0 ≤ r₁ ∧ r₁ < 1 ∧ 1 ≤ r₀ + r₁ ∧
      0 ≤ ρ ∧ ρ ≤ 1 ∧ 0 ≤ p ∧ p ≤ q ∧ q ≤ 1) ∧
    ∃ (n₁ n₂ : ℕ), n₁ ≤ n₂ ∧
      ∀ (s₀ : ℕ) (π : CausalSchedulingPolicy),
        longRunAvgCost r₀ r₁ ρ p q lam₁ lam₂
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) s₀
          (stationaryCausalPolicy (multiThresholdPolicy n₁ n₂)) ≤
        longRunAvgCost r₀ r₁ ρ p q lam₁ lam₂
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) s₀ π := by
  dsimp only
  refine ⟨by norm_num, ?_⟩
  obtain ⟨θ, V, C, hsol, hmono, hlin⟩ :=
    exists_monotone_bellmanSolution (r₀ := 1 / 10) (r₁ := 9 / 10) (ρ := 1 / 10)
      (p := 1 / 2) (q := 9 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hlam₁ hlam₂
  obtain ⟨n₁, n₂, hn, hgreedy⟩ :=
    bellmanSolution_optimal_multiThresholdPolicy (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmono hsol
  refine ⟨n₁, n₂, hn, fun s₀ π ↦ ?_⟩
  rw [bellmanSolution_greedy_longRunAvgCost (by norm_num) (by norm_num) hsol hlin hgreedy s₀]
  exact bellmanSolution_le_longRunAvgCost (by norm_num) (by norm_num) hsol hlin s₀ π

/-! ### Counterexamples for Section III.B.1 (Line 361) `f = (1 - r₀)(1 - ρ)` -/

/-- Under the Section IV parameters (`r₀ = 0.1`, `r₁ = 0.9`, `ρ = 0.1`, `p = 0.5`, `q = 0.9`),
the literal Section III.B.1 (line 361) expression `dtmcFPaper (1/10) (1/10) = 81/100` disagrees
with the true transition probability `aosiIncrementProb ... 0 2 = dtmcF ... = 819/1000`. -/
theorem erratum_dtmcFPaper_ne_aosiIncrementProb :
    dtmcFPaper (1 / 10) (1 / 10) ≠
      aosiIncrementProb (1 / 10) (9 / 10) (1 / 10) (1 / 2) (9 / 10) 0 2 := by
  rw [dtmcFPaper_def, aosiIncrementProb_zero_two]
  norm_num

/-- Under the Section IV parameters and the `(n₁, n₂) = (0, 0)` multi-threshold policy, the
literal line-361 formula `paperZeroCaseDist (1/10) (9/10) (1/10) (9/10)` violates the full balance
equation at AoSI state `0`. -/
theorem erratum_paperZeroCaseDist_not_stationary :
    (∑' j : ℕ,
      paperZeroCaseDist (1 / 10) (9 / 10) (1 / 10) (9 / 10) j *
        aosiTransProb (1 / 10) (9 / 10) (1 / 10) (1 / 2) (9 / 10) j
          (multiThresholdPolicy 0 0 j) 0) ≠
      paperZeroCaseDist (1 / 10) (9 / 10) (1 / 10) (9 / 10) 0 := by
  let r₀ : ℝ := 1 / 10; let r₁ : ℝ := 9 / 10; let ρ : ℝ := 1 / 10
  let p : ℝ := 1 / 2; let q : ℝ := 9 / 10
  let c : ℝ := dtmcC r₁ ρ q
  let fp : ℝ := dtmcFPaper r₀ ρ
  let u₀ : ℝ := (1 - c) / (1 - c + fp)
  have hc_val : c = 819 / 1000 := by dsimp [c, r₁, ρ, q]; rw [dtmcC_def]; norm_num
  have hfp_val : fp = 81 / 100 := by dsimp [fp, r₀, ρ]; rw [dtmcFPaper_def]; norm_num
  have hu₀_val : u₀ = 181 / 991 := by dsimp [u₀]; rw [hc_val, hfp_val]; norm_num
  have hgeom : Summable (fun k : ℕ ↦ (u₀ * fp * (1 - c)) * c ^ k) :=
    (summable_geometric_of_lt_one (by rw [hc_val]; norm_num) (by rw [hc_val]; norm_num)).mul_left _
  have hterm_succ : ∀ k : ℕ,
      paperZeroCaseDist r₀ r₁ ρ q (k + 1) *
        aosiTransProb r₀ r₁ ρ p q (k + 1) (multiThresholdPolicy 0 0 (k + 1)) 0 =
        (u₀ * fp * (1 - c)) * c ^ k := by
    intro k
    rw [paperZeroCaseDist_def, multiThresholdPolicy_of_ge 0 0 le_rfl (Nat.zero_le _),
      aosiTransProb_zero]
    dsimp only [c, fp, u₀]
    simp [aosiIncrementProb_def, baseInstabilityProb_succ, dtmcC_def]
    ring
  have hsumm :
      Summable (fun j : ℕ ↦
        paperZeroCaseDist r₀ r₁ ρ q j *
          aosiTransProb r₀ r₁ ρ p q j (multiThresholdPolicy 0 0 j) 0) := by
    rw [← summable_nat_add_iff 1]
    exact hgeom.congr fun k ↦ (hterm_succ k).symm
  rw [hsumm.tsum_eq_zero_add]
  have htail :
      (∑' k : ℕ,
        paperZeroCaseDist r₀ r₁ ρ q (k + 1) *
          aosiTransProb r₀ r₁ ρ p q (k + 1) (multiThresholdPolicy 0 0 (k + 1)) 0) =
        u₀ * fp := by
    simp_rw [hterm_succ]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by rw [hc_val]; norm_num)
      (by rw [hc_val]; norm_num)]
    rw [hc_val]; field_simp
  rw [htail]
  have h0_term :
      paperZeroCaseDist r₀ r₁ ρ q 0 *
        aosiTransProb r₀ r₁ ρ p q 0 (multiThresholdPolicy 0 0 0) 0 =
        u₀ * (1 - dtmcF r₀ ρ q) := by
    rw [paperZeroCaseDist_def, multiThresholdPolicy_of_ge 0 0 le_rfl le_rfl,
      aosiTransProb_zero, aosiResetProb_def, aosiIncrementProb_zero_two, dtmcF_def]
    simp only [↓reduceIte, c, fp, u₀]
    ring
  have h0_rhs : paperZeroCaseDist r₀ r₁ ρ q 0 = u₀ := by simp [paperZeroCaseDist_def, c, fp, u₀]
  rw [h0_term, h0_rhs, hu₀_val, hfp_val, dtmcF_def]
  dsimp [r₀, ρ, q]
  norm_num

/-! ### Section IV Closed-Form Evaluation and `λ₂ = 0` Invariance -/

/-- Exact evaluation of Table I's closed-form objective `closedFormCost` at `(n₁, n₂) = (0, 0)` on
the Section IV benchmark parameters (`r₀ = 0.1`, `r₁ = 0.9`, `ρ = 0.1`, `p = 0.5`, `q = 0.9`). -/
theorem sectionIV_benchmark_closedFormCost_zero_zero (lam₁ lam₂ : ℝ) :
    closedFormCost (1 / 10) (9 / 10) (1 / 10) (1 / 2) (9 / 10) lam₁ lam₂ 0 0 =
      819 / 181 + lam₂ := by
  rw [closedFormCost_def]
  simp only [lt_self_iff_false, true_and, and_self, ↓reduceIte, dtmcC_def, dtmcF_def]
  norm_num

/-- Section IV `λ₂ = 0` invariance (line 510): when uncompressed transmissions carry zero energy
cost (`λ₂ = 0`) and `0 ≤ λ₁`, the always-uncompressed policy `(n₁, n₂) = (0, 0)` achieves the
minimum long-run average cost among all causal scheduling policies from every initial AoSI state
`s₀`, independent of `λ₁`. -/
theorem longRunAvgCost_zero_zero_le_of_snd_zero {r₀ r₁ ρ p q lam₁ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁lt : r₁ < 1) (hsum : 1 ≤ r₀ + r₁)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hpq : p ≤ q) (hq₁ : q ≤ 1)
    (hlam₁ : 0 ≤ lam₁) (s₀ : ℕ) (π : CausalSchedulingPolicy) :
    longRunAvgCost r₀ r₁ ρ p q lam₁ 0
      hr₀ hr₀₁ hr₁ hr₁lt.le hρ₀ hρ₁ hp₀ (hpq.trans hq₁) (hp₀.trans hpq) hq₁ s₀
      (stationaryCausalPolicy (multiThresholdPolicy 0 0)) ≤
    longRunAvgCost r₀ r₁ ρ p q lam₁ 0
      hr₀ hr₀₁ hr₁ hr₁lt.le hρ₀ hρ₁ hp₀ (hpq.trans hq₁) (hp₀.trans hpq) hq₁ s₀ π := by
  have hp₁ : p ≤ 1 := hpq.trans hq₁
  have hq₀ : 0 ≤ q := hp₀.trans hpq
  obtain ⟨θ, V, C, hsol, hmono, hlin⟩ :=
    exists_monotone_bellmanSolution hr₀ hr₀₁ hr₁ hr₁lt hsum hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ hlam₁ le_rfl
  have hgreedy : ∀ s : ℕ,
      bellmanActionVal r₀ r₁ ρ p q lam₁ 0 V s (multiThresholdPolicy 0 0 s) =
        bellmanOp r₀ r₁ ρ p q lam₁ 0 V s := by
    intro s
    rw [multiThresholdPolicy_of_ge 0 0 le_rfl (Nat.zero_le s), bellmanOp_def]
    have hle : ∀ δ : Fin 3,
        bellmanActionVal r₀ r₁ ρ p q lam₁ 0 V s 2 ≤ bellmanActionVal r₀ r₁ ρ p q lam₁ 0 V s δ := by
      intro δ
      rw [bellmanActionVal_eq, bellmanActionVal_eq, aosiResetProb_def, aosiResetProb_def]
      have hcost : aosiStageCost lam₁ 0 s 2 ≤ aosiStageCost lam₁ 0 s δ := by
        fin_cases δ <;> simp [hlam₁]
      have hprob : aosiIncrementProb r₀ r₁ ρ p q s 2 ≤ aosiIncrementProb r₀ r₁ ρ p q s δ := by
        have hb : 0 ≤ baseInstabilityProb r₀ r₁ s := baseInstabilityProb_nonneg hr₀₁ hr₁ s
        fin_cases δ
        · suffices (1 - ρ) * baseInstabilityProb r₀ r₁ s +
              ρ * (1 - q) * baseInstabilityProb r₀ r₁ s ≤ baseInstabilityProb r₀ r₁ s by
            simpa [aosiIncrementProb_def]
          have hρq : 0 ≤ ρ * q := mul_nonneg hρ₀ hq₀
          nlinarith
        · suffices (1 - ρ) * baseInstabilityProb r₀ r₁ s +
              ρ * (1 - q) * baseInstabilityProb r₀ r₁ s ≤
              (1 - ρ) * baseInstabilityProb r₀ r₁ s +
                ρ * (1 - p) * baseInstabilityProb r₀ r₁ s by
            simpa [aosiIncrementProb_def]
          have hρqp : 0 ≤ ρ * (q - p) := mul_nonneg hρ₀ (sub_nonneg.mpr hpq)
          nlinarith
        · exact le_rfl
      have hVdiff : 0 ≤ V (s + 1) - V 0 := sub_nonneg.mpr (hmono (Nat.zero_le (s + 1)))
      have hmul : aosiIncrementProb r₀ r₁ ρ p q s 2 * (V (s + 1) - V 0) ≤
          aosiIncrementProb r₀ r₁ ρ p q s δ * (V (s + 1) - V 0) :=
        mul_le_mul_of_nonneg_right hprob hVdiff
      linarith
    exact le_antisymm (le_min (hle 0) (le_min (hle 1) (hle 2)))
      ((min_le_right _ _).trans (min_le_right _ _))
  rw [bellmanSolution_greedy_longRunAvgCost hsum hr₁lt hsol hlin hgreedy s₀]
  exact bellmanSolution_le_longRunAvgCost hsum hr₁lt hsol hlin s₀ π

/-- Closed-form corollary of `longRunAvgCost_zero_zero_le_of_snd_zero`: at `λ₂ = 0` and `0 ≤ λ₁`,
`closedFormCost r₀ r₁ ρ p q lam₁ 0 0 0 ≤ closedFormCost r₀ r₁ ρ p q lam₁ 0 n₁ n₂` for every
`n₁ ≤ n₂`. -/
theorem closedFormCost_zero_zero_le_of_snd_zero {r₀ r₁ ρ p q lam₁ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁lt : r₁ < 1) (hsum : 1 ≤ r₀ + r₁)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hpq : p ≤ q) (hq₁ : q ≤ 1)
    (hlam₁ : 0 ≤ lam₁) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    closedFormCost r₀ r₁ ρ p q lam₁ 0 0 0 ≤ closedFormCost r₀ r₁ ρ p q lam₁ 0 n₁ n₂ := by
  have hp₁ : p ≤ 1 := hpq.trans hq₁
  have hq₀ : 0 ≤ q := hp₀.trans hpq
  rw [← longRunAvgCost_multiThresholdPolicy lam₁ 0 hr₀ hr₀₁ hr₁ hr₁lt hsum hρ₀ hρ₁
      hp₀ hp₁ hq₀ hq₁ le_rfl 0,
    ← longRunAvgCost_multiThresholdPolicy lam₁ 0 hr₀ hr₀₁ hr₁ hr₁lt hsum hρ₀ hρ₁
      hp₀ hp₁ hq₀ hq₁ hn 0]
  exact longRunAvgCost_zero_zero_le_of_snd_zero hr₀ hr₀₁ hr₁ hr₁lt hsum hρ₀ hρ₁ hp₀ hpq hq₁
    hlam₁ 0 (stationaryCausalPolicy (multiThresholdPolicy n₁ n₂))

end Papers.arxiv_2501_13226
