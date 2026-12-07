module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chetkar Jha, Mingyao Li, Ian Barnett,
   "Multiple Hypothesis Testing To Estimate The Number Of Communities in Stochastic Block
   Models", arXiv:2507.15471 (v2), https://arxiv.org/abs/2507.15471. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15471.CommunityRecovery

/-!
# Community-Count Growth Rates for Common-Neighbor Recovery

Asymptotic growth rate verifications showing `(K n)^2 * log (n + 2) / (n + 1) → 0` for
constant `K = 2`, logarithmic growth `K = O(log n)`, and polynomial growth
`K = O(n^(1/4 - τ))` (`0 < τ < 1/4`).

## Main declarations

* `Papers.arxiv_2507_15471.real_log_add_two_le_rpow`: `Real.log (n + 2) ≤ (1 / δ) * (n + 2)^δ`.
* `Papers.arxiv_2507_15471.tendsto_two_sq_log_div`: constant `K = 2` rate verification.
* `Papers.arxiv_2507_15471.tendsto_log_sq_log_div`: `K = O(log n)` rate verification.
* `Papers.arxiv_2507_15471.tendsto_rpow_sq_log_div`: `K = O(n^(1/4 - τ))` rate verification.

## Source correspondence

* `main.tex` (`arXiv:2507.15471v2`):
  Theorem `\label{est.TW.thm}` (`main.tex:348-356`), Corollary `\label{cor.est.TW}`
  (`main.tex:364-371`), and Corollary `\label{hatk}` (`main.tex:432-437`).
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2507_15471

/-- Auxiliary power-bound on logarithm: for `0 < δ` and `0 ≤ n`,
`Real.log (n + 2) ≤ (1 / δ) * (n + 2) ^ δ`. -/
lemma real_log_add_two_le_rpow {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    Real.log ((n : ℝ) + 2) ≤ (1 / δ) * ((n : ℝ) + 2) ^ δ := by
  have hpos : 0 < (n : ℝ) + 2 := by positivity
  have hr_pos : 0 < ((n : ℝ) + 2) ^ δ := Real.rpow_pos_of_pos hpos δ
  have hlog : Real.log (((n : ℝ) + 2) ^ δ) = δ * Real.log ((n : ℝ) + 2) :=
    Real.log_rpow hpos δ
  have hle : δ * Real.log ((n : ℝ) + 2) ≤ ((n : ℝ) + 2) ^ δ - 1 := by
    rw [← hlog]
    exact Real.log_le_sub_one_of_pos hr_pos
  have hle2 : δ * Real.log ((n : ℝ) + 2) ≤ ((n : ℝ) + 2) ^ δ := by linarith
  have := div_le_div_of_nonneg_right hle2 hδ.le
  rw [mul_div_cancel_left₀ _ hδ.ne'] at this
  exact this.trans_eq (by ring)

/-- For constant `K = 2`, `(K^2 * log(n + 2)) / (n + 1) → 0`. -/
theorem tendsto_two_sq_log_div :
    Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
  have hup : ∀ n : ℕ, (2 : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / ((n : ℝ) + 1) ≤
      16 * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
    intro n
    have hlog := real_log_add_two_le_rpow (by norm_num : (0 : ℝ) < 1 / 2) n
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2_le : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow_le : ((n : ℝ) + 2) ^ (1 / 2 : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) :=
      (Real.rpow_le_rpow (by positivity) hn2_le (by norm_num)).trans
        (by rw [Real.mul_rpow (by norm_num) hn1_pos.le]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity))
    have h1 : (2 : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) ≤ 16 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right h1 hn1_pos.le
    refine hdiv.trans_eq ?_
    have hhalf : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) / ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
      conv_lhs => rhs; rw [← Real.rpow_one ((n : ℝ) + 1)]
      rw [← Real.rpow_sub hn1_pos]
      norm_num
    rw [mul_div_assoc, hhalf]
  have hzero : Tendsto (fun n : ℕ ↦ 16 * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa [neg_div] using (tendsto_const_nhds (x := (16 : ℝ))).mul ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun n ↦ div_nonneg (mul_nonneg (by positivity)
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))) (by positivity))
    hup

/-- Whenever `K n ≤ C * log(n + 2)`, `(K n)^2 * log(n + 2) / (n + 1) → 0`. -/
theorem tendsto_log_sq_log_div {K : ℕ → ℕ} {C : ℝ}
    (hK : ∀ n, (K n : ℝ) ≤ C * Real.log ((n : ℝ) + 2)) :
    Tendsto (fun n : ℕ ↦ (K n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / ((n : ℝ) + 1))
      atTop (𝓝 0) := by
  have hup : ∀ n : ℕ, (K n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / ((n : ℝ) + 1) ≤
      (512 * C ^ 2) * ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ)) := by
    intro n
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlog_nonneg : 0 ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hlog_rpow := real_log_add_two_le_rpow (by norm_num : (0 : ℝ) < 1 / 4) n
    have hn2_le : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow2 : ((n : ℝ) + 2) ^ (1 / 4 : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) :=
      (Real.rpow_le_rpow (by positivity) hn2_le (by norm_num)).trans
        (by rw [Real.mul_rpow (by norm_num) hn1_pos.le]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity))
    have hlog_ub : Real.log ((n : ℝ) + 2) ≤ 8 * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) := by
      calc Real.log ((n : ℝ) + 2) ≤ 4 * ((n : ℝ) + 2) ^ (1 / 4 : ℝ) := by linarith
        _ ≤ 4 * (2 * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) := by linarith
        _ = 8 * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) := by ring
    have hK_sq : (K n : ℝ) ^ 2 ≤ C ^ 2 * (Real.log ((n : ℝ) + 2)) ^ 2 := by
      have h1 : (K n : ℝ) ^ 2 ≤ (C * Real.log ((n : ℝ) + 2)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (hK n) 2
      linarith [show (C * Real.log ((n : ℝ) + 2)) ^ 2 = C ^ 2 * (Real.log ((n : ℝ) + 2)) ^ 2
        by ring]
    have hcube : (Real.log ((n : ℝ) + 2)) ^ 3 ≤ 512 * ((n : ℝ) + 1) ^ (3 / 4 : ℝ) := by
      have h1 : (Real.log ((n : ℝ) + 2)) ^ 3 ≤ (8 * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ hlog_nonneg hlog_ub 3
      have h2 : (((n : ℝ) + 1) ^ (1 / 4 : ℝ)) ^ (3 : ℕ) = ((n : ℝ) + 1) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn1_pos.le]
        norm_num
      calc (Real.log ((n : ℝ) + 2)) ^ 3 ≤ 512 * (((n : ℝ) + 1) ^ (1 / 4 : ℝ)) ^ (3 : ℕ) := by
            linarith [show (8 * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) ^ 3 =
              512 * (((n : ℝ) + 1) ^ (1 / 4 : ℝ)) ^ (3 : ℕ) by ring]
        _ = 512 * ((n : ℝ) + 1) ^ (3 / 4 : ℝ) := by rw [h2]
    have hnum : (K n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) ≤
        512 * C ^ 2 * ((n : ℝ) + 1) ^ (3 / 4 : ℝ) := by
      have h1 : (K n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) ≤
          C ^ 2 * (Real.log ((n : ℝ) + 2)) ^ 3 := by
        have := mul_le_mul_of_nonneg_right hK_sq hlog_nonneg
        linarith [show C ^ 2 * (Real.log ((n : ℝ) + 2)) ^ 2 * Real.log ((n : ℝ) + 2) =
          C ^ 2 * (Real.log ((n : ℝ) + 2)) ^ 3 by ring]
      exact h1.trans (by
        have := mul_le_mul_of_nonneg_left hcube (sq_nonneg C)
        linarith)
    have hdiv := div_le_div_of_nonneg_right hnum hn1_pos.le
    refine hdiv.trans_eq ?_
    have h34 : ((n : ℝ) + 1) ^ (3 / 4 : ℝ) / ((n : ℝ) + 1) =
        ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ)) := by
      conv_lhs => rhs; rw [← Real.rpow_one ((n : ℝ) + 1)]
      rw [← Real.rpow_sub hn1_pos]
      norm_num
    rw [mul_div_assoc, h34]
  have hzero : Tendsto (fun n : ℕ ↦ (512 * C ^ 2) * ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ)))
      atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa [neg_div] using (tendsto_const_nhds (x := 512 * C ^ 2)).mul ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun n ↦ div_nonneg (mul_nonneg (sq_nonneg _)
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))) (by positivity))
    hup

/-- Whenever `0 < τ < 1/4` and `K n ≤ C * (n + 1)^(1/4 - τ)`,
`(K n)^2 * log(n + 2) / (n + 1) → 0`. -/
theorem tendsto_rpow_sq_log_div {K : ℕ → ℕ} {C τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) (1 / 4))
    (hK : ∀ n, (K n : ℝ) ≤ C * ((n : ℝ) + 1) ^ (1 / 4 - τ)) :
    Tendsto (fun n : ℕ ↦ (K n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / ((n : ℝ) + 1))
      atTop (𝓝 0) := by
  have hτ_pos : 0 < τ := hτ.1
  have hup : ∀ n : ℕ, (K n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / ((n : ℝ) + 1) ≤
      (2 * C ^ 2 / τ) * ((n : ℝ) + 1) ^ (-(1 / 2 + τ)) := by
    intro n
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlog_nonneg : 0 ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hlog_rpow := real_log_add_two_le_rpow hτ.1 n
    have hn2_le : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow2 : ((n : ℝ) + 2) ^ τ ≤ 2 * ((n : ℝ) + 1) ^ τ :=
      (Real.rpow_le_rpow (by positivity) hn2_le hτ.1.le).trans
        (by rw [Real.mul_rpow (by norm_num) hn1_pos.le]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_self_of_one_le (by norm_num) (by linarith [hτ.2])) (by positivity))
    have hlog_ub : Real.log ((n : ℝ) + 2) ≤ (2 / τ) * ((n : ℝ) + 1) ^ τ := by
      have h1 : (1 / τ) * ((n : ℝ) + 2) ^ τ ≤ (1 / τ) * (2 * ((n : ℝ) + 1) ^ τ) :=
        mul_le_mul_of_nonneg_left hpow2 (by positivity)
      exact hlog_rpow.trans (h1.trans_eq (by ring))
    have hK_sq : (K n : ℝ) ^ 2 ≤ C ^ 2 * ((n : ℝ) + 1) ^ (1 / 2 - 2 * τ) := by
      have h1 : (K n : ℝ) ^ 2 ≤ (C * ((n : ℝ) + 1) ^ (1 / 4 - τ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (hK n) 2
      have h2 : (((n : ℝ) + 1) ^ (1 / 4 - τ)) ^ (2 : ℕ) = ((n : ℝ) + 1) ^ (1 / 2 - 2 * τ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn1_pos.le]
        ring_nf
      calc (K n : ℝ) ^ 2 ≤ C ^ 2 * (((n : ℝ) + 1) ^ (1 / 4 - τ)) ^ (2 : ℕ) := by
            linarith [show (C * ((n : ℝ) + 1) ^ (1 / 4 - τ)) ^ 2 =
              C ^ 2 * (((n : ℝ) + 1) ^ (1 / 4 - τ)) ^ (2 : ℕ) by ring]
        _ = C ^ 2 * ((n : ℝ) + 1) ^ (1 / 2 - 2 * τ) := by rw [h2]
    have hmul : (K n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) ≤
        (2 * C ^ 2 / τ) * ((n : ℝ) + 1) ^ (1 / 2 - τ) := by
      have h1 := mul_le_mul hK_sq hlog_ub hlog_nonneg (by positivity)
      have hadd : ((n : ℝ) + 1) ^ (1 / 2 - 2 * τ) * ((n : ℝ) + 1) ^ τ =
          ((n : ℝ) + 1) ^ (1 / 2 - τ) := by
        rw [← Real.rpow_add hn1_pos]
        ring_nf
      refine h1.trans_eq ?_
      calc C ^ 2 * ((n : ℝ) + 1) ^ (1 / 2 - 2 * τ) * ((2 / τ) * ((n : ℝ) + 1) ^ τ)
          = (2 * C ^ 2 / τ) * (((n : ℝ) + 1) ^ (1 / 2 - 2 * τ) * ((n : ℝ) + 1) ^ τ) := by ring
        _ = (2 * C ^ 2 / τ) * ((n : ℝ) + 1) ^ (1 / 2 - τ) := by rw [hadd]
    have hdiv := div_le_div_of_nonneg_right hmul hn1_pos.le
    refine hdiv.trans_eq ?_
    have hsub : ((n : ℝ) + 1) ^ (1 / 2 - τ) / ((n : ℝ) + 1) =
        ((n : ℝ) + 1) ^ (-(1 / 2 + τ)) := by
      conv_lhs => rhs; rw [← Real.rpow_one ((n : ℝ) + 1)]
      rw [← Real.rpow_sub hn1_pos]
      ring_nf
    rw [mul_div_assoc, hsub]
  have hzero : Tendsto (fun n : ℕ ↦ (2 * C ^ 2 / τ) * ((n : ℝ) + 1) ^ (-(1 / 2 + τ)))
      atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop (by linarith [hτ.1] : (0 : ℝ) < 1 / 2 + τ)).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa [neg_div] using (tendsto_const_nhds (x := 2 * C ^ 2 / τ)).mul ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun n ↦ div_nonneg (mul_nonneg (sq_nonneg _)
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))) (by positivity))
    hup

end Papers.arxiv_2507_15471
