module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pawan Singh Mehta and Biswajyoti Saha, "Multiple polylogarithms, a regularisation process and an
admissible open domain of convergence", arXiv:2511.00889 (v1), https://arxiv.org/abs/2511.00889.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2511_00889.Defs

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Translation Identities and Absolute Convergence on $U_r$

Binomial shift identities, partial-tail translation formulas, absolute convergence on $U_r$, and
whole-sum translation formulas for multiple polylogarithms (`arXiv:2511.00889v1`).

## Main declarations

- `norm_ascPochhammer_eval_le`, `hasSum_sub_cpow_ascPochhammer`, `sub_cpow_eq_tsum_ascPochhammer`,
  `summable_norm_ascPochhammer_div_factorial_mul_cpow`: binomial shift expansion of
  $(n_1 - 1)^{1 - s_1} - n_1^{1 - s_1}$ and norm bounds for $n_1 \ge 2$.
- `hasSum_trans_tail_one`, `trans_tail_one`, `hasSum_trans_tail_finOne`, `trans_tail_finOne`,
  `hasSum_trans_tail_succ`, `trans_tail_succ`, `hasSum_trans_tail_gen_finOne`,
  `trans_tail_gen_finOne`, `hasSum_trans_tail_gen_succ`, `trans_tail_gen_succ`: partial-tail
  translation identities in depth $1$ and depth $r + 2$ (both unshifted and $\delta$-shifted).
- `summable_norm_mplTerm_of_mem_domainU`, `mem_domainU_of_one_lt_re`,
  `tendsto_mplPartialSum_of_mem_domainU`, `mplSeries_eq_tsum_of_mem_domainU`,
  `hasSum_mplTerm_of_mem_domainU`, `tendsto_mplPartialSum_mplSeries_of_mem_domainU`:
  absolute convergence and partial-sum limits on $U_r$.
- `hasSum_whole_trans_finOne`, `whole_trans_finOne`, `hasSum_whole_trans_succ`,
  `whole_trans_succ`: whole-sum translation identities on $\{s : \forall i,\, \Re(s_i) > 2\}$.

## Source correspondence

All references are to `MP-Domain.tex` (`arXiv:2511.00889v1`):
- Section 1 (line 257) and Section 3 (lines 533–646): binomial shift identity, `lem-trans-tail`
  (`trans-tail-1`, `trans-tail-r`), `trans-tail-gen`, and whole-sum translation identities.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_00889

open scoped Topology

/-! ### Binomial Shift Identity and Pochhammer Norm Bounds -/

private lemma finOne_eq_vecCons (x : Fin 1 → ℂ) : x = ![x 0] := by
  ext i; fin_cases i; rfl

private lemma choose_add_sub_one_eq_ascPochhammer (a : ℂ) (n : ℕ) :
    Ring.choose (a + n - 1) n = (ascPochhammer ℂ n).eval a / (n.factorial : ℂ) := by
  rw [← Ring.multichoose_eq]
  have h := congrArg ((n.factorial : ℂ)⁻¹ * ·) (by
    simpa [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] using
      Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n)
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simpa [div_eq_mul_inv, mul_comm, hfac] using h

private lemma norm_ascPochhammer_eval_le_aux (s₁ : ℂ) : ∀ m : ℕ,
    ‖(ascPochhammer ℂ m).eval (s₁ - 1)‖ ≤ (ascPochhammer ℝ m).eval (‖s₁‖ + 1)
  | 0 => by simp
  | m + 1 => by
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    have hpos : 0 ≤ (ascPochhammer ℝ m).eval (‖s₁‖ + 1) :=
      (ascPochhammer_pos m (‖s₁‖ + 1) (by positivity)).le
    have hlin : ‖s₁ - 1 + (m : ℂ)‖ ≤ ‖s₁‖ + 1 + (m : ℝ) :=
      (norm_add_le _ _).trans (add_le_add (by simpa using norm_sub_le s₁ 1) (by simp))
    exact mul_le_mul (norm_ascPochhammer_eval_le_aux s₁ m) hlin (norm_nonneg _) hpos

/-- Norm upper bound `‖(s₁ - 1)_{k+1}‖ ≤ (‖s₁‖ + 1)_{k+1}` for ascending Pochhammer symbols. -/
theorem norm_ascPochhammer_eval_le (s₁ : ℂ) (k : ℕ) :
    ‖(ascPochhammer ℂ (k + 1)).eval (s₁ - 1)‖ ≤ (ascPochhammer ℝ (k + 1)).eval (‖s₁‖ + 1) :=
  norm_ascPochhammer_eval_le_aux s₁ (k + 1)

private lemma inv_natCast_mem_eball_one {n₁ : ℕ} (hn : 2 ≤ n₁) :
    ((n₁ : ℂ)⁻¹) ∈ Metric.eball (0 : ℂ) 1 := by
  rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right, norm_inv,
    Complex.norm_natCast]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n₁))

private lemma binom_shift_term_eq (s₁ : ℂ) {n₁ : ℕ} (hn : 2 ≤ n₁) (k : ℕ) :
    (n₁ : ℂ) ^ (1 - s₁) * (Ring.choose ((s₁ - 1) + ((k + 1 : ℕ) : ℂ) - 1) (k + 1) *
        ((n₁ : ℂ)⁻¹) ^ (k + 1)) =
      (ascPochhammer ℂ (k + 1)).eval (s₁ - 1) / ((k + 1).factorial : ℂ) *
        (n₁ : ℂ) ^ (-(s₁ + k)) := by
  rw [choose_add_sub_one_eq_ascPochhammer]
  have hpow : (n₁ : ℂ) ^ (1 - s₁) * ((n₁ : ℂ)⁻¹) ^ (k + 1) = (n₁ : ℂ) ^ (-(s₁ + k)) := by
    rw [inv_pow, ← Complex.cpow_natCast (n₁ : ℂ) (k + 1), ← Complex.cpow_neg,
      ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (by omega))]
    congr 1; push_cast; ring
  rw [← hpow]; ring

/-- Binomial shift identity `(n₁ - 1)^{1 - s₁} - n₁^{1 - s₁}` as a convergent series for
`s₁ : ℂ` and `2 ≤ n₁`. -/
theorem hasSum_sub_cpow_ascPochhammer (s₁ : ℂ) {n₁ : ℕ} (hn : 2 ≤ n₁) :
    HasSum
      (fun k : ℕ ↦ (ascPochhammer ℂ (k + 1)).eval (s₁ - 1) / ((k + 1).factorial : ℂ) *
        (n₁ : ℂ) ^ (-(s₁ + k)))
      ((n₁ - 1 : ℂ) ^ (1 - s₁) - (n₁ : ℂ) ^ (1 - s₁)) := by
  have hseries := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (s₁ - 1)).hasSum
    (inv_natCast_mem_eball_one hn)
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hseries
  have hmul := hseries.mul_left ((n₁ : ℂ) ^ (1 - s₁))
  have hrhs : (n₁ : ℂ) ^ (1 - s₁) * (1 / (1 - (n₁ : ℂ)⁻¹) ^ (s₁ - 1)) =
      (n₁ - 1 : ℂ) ^ (1 - s₁) := by
    rw [one_div, ← Complex.cpow_neg, neg_sub]
    have hnonneg : (0 : ℝ) ≤ 1 - (n₁ : ℝ)⁻¹ :=
      sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n₁)))
    have hcp := Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg n₁) hnonneg (1 - s₁)
    push_cast at hcp; rw [← hcp]; congr 1
    rw [mul_sub, mul_one, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
  rw [hrhs, ← hasSum_nat_add_iff' 1] at hmul
  have h0 : Finset.sum (Finset.range 1) (fun n : ℕ ↦ (n₁ : ℂ) ^ (1 - s₁) *
      (Ring.choose ((s₁ - 1) + n - 1) n * ((n₁ : ℂ)⁻¹) ^ n)) = (n₁ : ℂ) ^ (1 - s₁) := by
    simp [choose_add_sub_one_eq_ascPochhammer]
  rw [h0] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  simpa only [Nat.cast_add, Nat.cast_one] using (binom_shift_term_eq s₁ hn k).symm

/-- Binomial shift `tsum` identity `(n₁ - 1)^{1 - s₁} - n₁^{1 - s₁}` for `s₁ : ℂ` and `2 ≤ n₁`. -/
theorem sub_cpow_eq_tsum_ascPochhammer (s₁ : ℂ) {n₁ : ℕ} (hn : 2 ≤ n₁) :
    (n₁ - 1 : ℂ) ^ (1 - s₁) - (n₁ : ℂ) ^ (1 - s₁) =
      ∑' k : ℕ, (ascPochhammer ℂ (k + 1)).eval (s₁ - 1) / ((k + 1).factorial : ℂ) *
        (n₁ : ℂ) ^ (-(s₁ + k)) :=
  (hasSum_sub_cpow_ascPochhammer s₁ hn).tsum_eq.symm

/-- Absolute summability of the binomial shift series for `s₁ : ℂ` and `2 ≤ n₁`. -/
theorem summable_norm_ascPochhammer_div_factorial_mul_cpow (s₁ : ℂ) {n₁ : ℕ} (hn : 2 ≤ n₁) :
    Summable fun k : ℕ ↦
      ‖(ascPochhammer ℂ (k + 1)).eval (s₁ - 1) / ((k + 1).factorial : ℂ) *
        (n₁ : ℂ) ^ (-(s₁ + k))‖ := by
  have hfps := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (s₁ - 1)
  have hsum := FormalMultilinearSeries.summable_norm_apply _
    (Metric.eball_subset_eball hfps.r_le (inv_natCast_mem_eball_one hn))
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hsum
  have hmul := hsum.mul_left ‖(n₁ : ℂ) ^ (1 - s₁)‖
  simp only [← norm_mul] at hmul
  exact ((summable_nat_add_iff 1).mpr hmul).congr fun k ↦ by rw [binom_shift_term_eq s₁ hn k]

/-! ### Partial-Tail Translation Identities -/

private lemma hasSum_Ico_cpow_shift (z₁ s₁ : ℂ) {L M : ℕ} (hL : 2 ≤ L) (hLM : L < M) :
    HasSum
      (fun k : ℕ ↦
        ((ascPochhammer ℂ (k + 1)).eval (s₁ - 1) / ((k + 1).factorial : ℂ)) *
          ∑ n₁ ∈ Finset.Ico L M, z₁ ^ n₁ / (n₁ : ℂ) ^ (s₁ + k))
      ((z₁ - 1) * (∑ n₁ ∈ Finset.Ico L M, z₁ ^ n₁ / (n₁ : ℂ) ^ (s₁ - 1)) +
        z₁ ^ L / (L - 1 : ℂ) ^ (s₁ - 1) - z₁ ^ M / (M - 1 : ℂ) ^ (s₁ - 1)) := by
  have hterm : ∀ n₁ ∈ Finset.Ico L M,
      HasSum (fun k : ℕ ↦
        ((ascPochhammer ℂ (k + 1)).eval (s₁ - 1) / ((k + 1).factorial : ℂ)) *
          (z₁ ^ n₁ / (n₁ : ℂ) ^ (s₁ + k)))
        (z₁ ^ n₁ / (n₁ - 1 : ℂ) ^ (s₁ - 1) - z₁ ^ n₁ / (n₁ : ℂ) ^ (s₁ - 1)) := by
    intro n₁ hn₁
    have hmul := (hasSum_sub_cpow_ascPochhammer s₁ (hL.trans (Finset.mem_Ico.mp hn₁).1)).mul_left
      (z₁ ^ n₁)
    have hr : z₁ ^ n₁ * ((n₁ - 1 : ℂ) ^ (1 - s₁) - (n₁ : ℂ) ^ (1 - s₁)) =
        z₁ ^ n₁ / (n₁ - 1 : ℂ) ^ (s₁ - 1) - z₁ ^ n₁ / (n₁ : ℂ) ^ (s₁ - 1) := by
      rw [mul_sub, div_eq_mul_inv, div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.cpow_neg, neg_sub]
    rw [hr] at hmul
    exact hmul.congr_fun fun k ↦ by simp only [div_eq_mul_inv, ← Complex.cpow_neg]; ring
  have hsum := hasSum_sum hterm
  have hsum_lhs : (fun k : ℕ ↦ ∑ n₁ ∈ Finset.Ico L M,
      ((ascPochhammer ℂ (k + 1)).eval (s₁ - 1) / ((k + 1).factorial : ℂ)) *
        (z₁ ^ n₁ / (n₁ : ℂ) ^ (s₁ + k))) =
      fun k : ℕ ↦ ((ascPochhammer ℂ (k + 1)).eval (s₁ - 1) / ((k + 1).factorial : ℂ)) *
        ∑ n₁ ∈ Finset.Ico L M, z₁ ^ n₁ / (n₁ : ℂ) ^ (s₁ + k) := by ext k; rw [Finset.mul_sum]
  rw [hsum_lhs] at hsum
  let f : ℕ → ℂ := fun n ↦ z₁ ^ n / (n : ℂ) ^ (s₁ - 1)
  have hreindex : ∑ n₁ ∈ Finset.Ico L M, z₁ ^ n₁ / (n₁ - 1 : ℂ) ^ (s₁ - 1) =
      z₁ * ∑ m ∈ Finset.Ico (L - 1) (M - 1), f m := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun n₁ _ ↦ n₁ - 1) (fun n₁ hn₁ ↦ ?_) (fun n₁ hn₁ n₂ hn₂ h ↦ ?_)
      (fun m hm ↦ ?_) (fun n₁ hn₁ ↦ ?_)
    · simp only [Finset.mem_Ico] at hn₁ ⊢; omega
    · simp only [Finset.mem_Ico] at hn₁ hn₂; omega
    · simp only [Finset.mem_Ico] at hm
      exact ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · have hn1 : 1 ≤ n₁ := by simp only [Finset.mem_Ico] at hn₁; omega
      have hpow : z₁ ^ n₁ = z₁ * z₁ ^ (n₁ - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
      dsimp only [f]
      rw [show ((n₁ - 1 : ℕ) : ℂ) = (n₁ : ℂ) - 1 by rw [Nat.cast_sub hn1, Nat.cast_one],
        hpow, mul_div_assoc]
  have hbot : ∑ m ∈ Finset.Ico (L - 1) M, f m = f (L - 1) + ∑ m ∈ Finset.Ico L M, f m := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : L - 1 < M), Nat.sub_add_cancel (by omega)]
  have htop : ∑ m ∈ Finset.Ico (L - 1) M, f m =
      (∑ m ∈ Finset.Ico (L - 1) (M - 1), f m) + f (M - 1) := by
    rw [← Finset.sum_Ico_succ_top (by omega : L - 1 ≤ M - 1) f, Nat.sub_add_cancel (by omega)]
  have hpowL : z₁ * f (L - 1) = z₁ ^ L / (L - 1 : ℂ) ^ (s₁ - 1) := by
    dsimp only [f]; rw [← mul_div_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ L),
      Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
  have hpowM : z₁ * f (M - 1) = z₁ ^ M / (M - 1 : ℂ) ^ (s₁ - 1) := by
    dsimp only [f]; rw [← mul_div_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ M),
      Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
  have hrhs : ∑ n₁ ∈ Finset.Ico L M,
      (z₁ ^ n₁ / (n₁ - 1 : ℂ) ^ (s₁ - 1) - z₁ ^ n₁ / (n₁ : ℂ) ^ (s₁ - 1)) =
      (z₁ - 1) * (∑ n₁ ∈ Finset.Ico L M, z₁ ^ n₁ / (n₁ : ℂ) ^ (s₁ - 1)) +
        z₁ ^ L / (L - 1 : ℂ) ^ (s₁ - 1) - z₁ ^ M / (M - 1 : ℂ) ^ (s₁ - 1) := by
    rw [Finset.sum_sub_distrib, hreindex,
      show ∑ m ∈ Finset.Ico (L - 1) (M - 1), f m = f (L - 1) + ∑ m ∈ Finset.Ico L M, f m -
        f (M - 1) from eq_sub_of_add_eq (htop.symm.trans hbot)]
    calc z₁ * (f (L - 1) + ∑ m ∈ Finset.Ico L M, f m - f (M - 1)) - ∑ m ∈ Finset.Ico L M, f m
        = (z₁ - 1) * ∑ m ∈ Finset.Ico L M, f m + z₁ * f (L - 1) - z₁ * f (M - 1) := by ring
      _ = (z₁ - 1) * ∑ m ∈ Finset.Ico L M, f m + z₁ ^ L / (L - 1 : ℂ) ^ (s₁ - 1) -
            z₁ ^ M / (M - 1 : ℂ) ^ (s₁ - 1) := by rw [hpowL, hpowM]
  rwa [hrhs] at hsum

private lemma mplTailSum_finOne_eq (z s : Fin 1 → ℂ) {M N : ℕ} (hN : 1 ≤ N) :
    mplTailSum z s M N = ∑ n₁ ∈ Finset.Ico N M, z 0 ^ n₁ / (n₁ : ℂ) ^ s 0 := by
  rw [mplTailSum_def]
  refine Finset.sum_bij (fun n _ ↦ n 0) (fun n hn ↦ ?_) (fun n₁ _ n₂ _ h ↦ ?_)
    (fun n₁ hn₁ ↦ ?_) (fun n _ ↦ by simp)
  · obtain ⟨hb, _, htail⟩ := mem_mplTailTupleSet_iff.mp hn
    exact Finset.mem_Ico.mpr ⟨htail Nat.zero_lt_one, (hb 0).2⟩
  · ext i; fin_cases i; exact h
  · refine ⟨![n₁], mem_mplTailTupleSet_iff.mpr ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun _ ↦ ?_⟩, rfl⟩
    · fin_cases i; simp only [Fin.zero_eta, Matrix.cons_val_zero]
      exact ⟨by have := (Finset.mem_Ico.mp hn₁).1; omega, (Finset.mem_Ico.mp hn₁).2⟩
    · fin_cases i; fin_cases j; exact absurd hij (by decide)
    · exact (Finset.mem_Ico.mp hn₁).1

/-- Depth-$1$ partial-tail translation identity in `HasSum` form. -/
theorem hasSum_trans_tail_one (z₁ s₁ : ℂ) {M N : ℕ} (hN : 2 ≤ N) (hNM : N < M) :
    HasSum
      (fun k : ℕ ↦ ((ascPochhammer ℂ (k + 1)).eval (s₁ - 1) / ((k + 1).factorial : ℂ)) *
        mplTailSum ![z₁] ![s₁ + k] M N)
      ((z₁ - 1) * mplTailSum ![z₁] ![s₁ - 1] M N + z₁ ^ N / (N - 1 : ℂ) ^ (s₁ - 1) -
        z₁ ^ M / (M - 1 : ℂ) ^ (s₁ - 1)) := by
  simpa only [mplTailSum_finOne_eq _ _ (by omega : 1 ≤ N), Matrix.cons_val_zero] using
    hasSum_Ico_cpow_shift z₁ s₁ hN hNM

/-- Depth-$1$ partial-tail translation identity. -/
theorem trans_tail_one (z₁ s₁ : ℂ) {M N : ℕ} (hN : 2 ≤ N) (hNM : N < M) :
    (z₁ - 1) * mplTailSum ![z₁] ![s₁ - 1] M N + z₁ ^ N / (N - 1 : ℂ) ^ (s₁ - 1) -
        z₁ ^ M / (M - 1 : ℂ) ^ (s₁ - 1) =
      ∑' k : ℕ, ((ascPochhammer ℂ (k + 1)).eval (s₁ - 1) / ((k + 1).factorial : ℂ)) *
        mplTailSum ![z₁] ![s₁ + k] M N :=
  (hasSum_trans_tail_one z₁ s₁ hN hNM).tsum_eq.symm

/-- Depth-$1$ partial-tail translation identity on `Fin 1 → ℂ` in `HasSum` form. -/
theorem hasSum_trans_tail_finOne (z s : Fin 1 → ℂ) {M N : ℕ} (hN : 2 ≤ N) (hNM : N < M) :
    HasSum
      (fun k : ℕ ↦ ((ascPochhammer ℂ (k + 1)).eval (s 0 - 1) / ((k + 1).factorial : ℂ)) *
        mplTailSum z ![s 0 + k] M N)
      ((z 0 - 1) * mplTailSum z ![s 0 - 1] M N + z 0 ^ N / (N - 1 : ℂ) ^ (s 0 - 1) -
        z 0 ^ M / (M - 1 : ℂ) ^ (s 0 - 1)) := by
  conv => congr; ext k; rw [finOne_eq_vecCons z]
  rw [finOne_eq_vecCons z]
  exact hasSum_trans_tail_one (z 0) (s 0) hN hNM

/-- Depth-$1$ partial-tail translation identity on `Fin 1 → ℂ`. -/
theorem trans_tail_finOne (z s : Fin 1 → ℂ) {M N : ℕ} (hN : 2 ≤ N) (hNM : N < M) :
    (z 0 - 1) * mplTailSum z ![s 0 - 1] M N + z 0 ^ N / (N - 1 : ℂ) ^ (s 0 - 1) -
        z 0 ^ M / (M - 1 : ℂ) ^ (s 0 - 1) =
      ∑' k : ℕ, ((ascPochhammer ℂ (k + 1)).eval (s 0 - 1) / ((k + 1).factorial : ℂ)) *
        mplTailSum z ![s 0 + k] M N :=
  (hasSum_trans_tail_finOne z s hN hNM).tsum_eq.symm

/-- Shifted depth-$1$ partial-tail translation identity using `deltaInd (z 0)` in `HasSum` form. -/
theorem hasSum_trans_tail_gen_finOne (z s : Fin 1 → ℂ) {M N : ℕ} (hN : 2 ≤ N) (hNM : N < M) :
    HasSum
      (fun k : ℕ ↦
        ((ascPochhammer ℂ (k + 1)).eval (s 0 + (deltaInd (z 0) : ℂ) - 1) /
          ((k + 1).factorial : ℂ)) *
          mplTailSum z ![s 0 + (deltaInd (z 0) : ℂ) + k] M N)
      ((z 0 - 1) * mplTailSum z ![s 0 + (deltaInd (z 0) : ℂ) - 1] M N +
        z 0 ^ N / (N - 1 : ℂ) ^ (s 0 + (deltaInd (z 0) : ℂ) - 1) -
        z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (deltaInd (z 0) : ℂ) - 1)) :=
  hasSum_trans_tail_finOne z ![s 0 + (deltaInd (z 0) : ℂ)] hN hNM

/-- Shifted depth-$1$ partial-tail translation identity using `deltaInd (z 0)`. -/
theorem trans_tail_gen_finOne (z s : Fin 1 → ℂ) {M N : ℕ} (hN : 2 ≤ N) (hNM : N < M) :
    (z 0 - 1) * mplTailSum z ![s 0 + (deltaInd (z 0) : ℂ) - 1] M N +
        z 0 ^ N / (N - 1 : ℂ) ^ (s 0 + (deltaInd (z 0) : ℂ) - 1) -
        z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (deltaInd (z 0) : ℂ) - 1) =
      ∑' k : ℕ,
        ((ascPochhammer ℂ (k + 1)).eval (s 0 + (deltaInd (z 0) : ℂ) - 1) /
          ((k + 1).factorial : ℂ)) *
          mplTailSum z ![s 0 + (deltaInd (z 0) : ℂ) + k] M N :=
  (hasSum_trans_tail_gen_finOne z s hN hNM).tsum_eq.symm

private lemma strictAnti_fin_cons_succ {r a : ℕ} {m : Fin (r + 1) → ℕ} (hm : StrictAnti m)
    (ha : m 0 < a) : StrictAnti (Fin.cons a m) := by
  intro i j hij
  refine Fin.cases (fun j h ↦ Fin.cases (fun h0 ↦ absurd h0 (lt_irrefl _)) (fun l _ ↦ by
    have hle : m l ≤ m 0 := (Nat.eq_zero_or_pos l.1).elim
      (fun hl ↦ by have hl0 : l = 0 := Fin.ext hl; subst hl0; exact le_rfl)
      fun hl ↦ (hm (Fin.mk_lt_mk.mpr hl)).le
    simp only [Fin.cons_zero, Fin.cons_succ]; omega) j h)
    (fun k j h ↦ Fin.cases (fun h0 ↦ absurd h0 (not_lt_of_gt (Fin.succ_pos _)))
      (fun l hkl ↦ hm (Fin.succ_lt_succ_iff.mp hkl)) j h) i j hij

private lemma sum_mplTailTupleSet_succ (r M N : ℕ) (F : (Fin (r + 2) → ℕ) → ℂ) :
    ∑ n ∈ mplTailTupleSet (r + 2) M N, F n = ∑ m ∈ mplTupleSet (r + 1) (M - 1),
      ∑ n₀ ∈ Finset.Ico (max N (m 0 + 1)) M, F (Fin.cons n₀ m) := by
  rw [Finset.sum_sigma' (mplTupleSet (r + 1) (M - 1))
      (fun m ↦ Finset.Ico (max N (m 0 + 1)) M) (fun m n₀ ↦ F (Fin.cons n₀ m))]
  refine Finset.sum_bij (fun n _ ↦ ⟨Fin.tail n, n 0⟩) (fun n hn ↦ ?_) (fun n₁ _ n₂ _ h ↦ ?_)
    (fun p hp ↦ ?_) (fun n _ ↦ by simp [Fin.cons_self_tail])
  · obtain ⟨hb, ha, htail⟩ := mem_mplTailTupleSet_iff.mp hn
    refine Finset.mem_sigma.mpr ⟨mem_mplTupleSet_iff.mpr ⟨fun i ↦ ?_, fun _ _ hij ↦ ?_⟩, ?_⟩
    · dsimp only [Fin.tail]; have := (hb 0).2; have := ha (Fin.succ_pos i)
      exact ⟨(hb i.succ).1, by omega⟩
    · exact ha (Fin.succ_lt_succ_iff.mpr hij)
    · dsimp only [Fin.tail]; have := ha (Fin.succ_pos 0)
      exact Finset.mem_Ico.mpr ⟨max_le (htail (Nat.succ_pos _)) (by omega), (hb 0).2⟩
  · have hfst := congrArg Sigma.fst h; have hsnd := congrArg Sigma.snd h
    dsimp at hfst hsnd; ext i
    exact Fin.cases hsnd (fun j ↦ by simpa [Fin.tail] using congrFun hfst j) i
  · obtain ⟨hm, hn₀⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hmb, hma⟩ := mem_mplTupleSet_iff.mp hm
    obtain ⟨hn₀L, hn₀M⟩ := Finset.mem_Ico.mp hn₀
    have hNle : N ≤ p.2 := (le_max_left _ _).trans hn₀L
    have hm0lt : p.1 0 + 1 ≤ p.2 := (le_max_right _ _).trans hn₀L
    refine ⟨Fin.cons p.2 p.1, mem_mplTailTupleSet_iff.mpr ⟨fun i ↦ ?_,
      strictAnti_fin_cons_succ hma (by omega), fun _ ↦ hNle⟩, by ext <;> simp⟩
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simp only [Fin.cons_zero]; exact ⟨by omega, hn₀M⟩
    · simp only [Fin.cons_succ]; exact ⟨(hmb k).1, by have := (hmb k).2; omega⟩

private lemma mplTailSum_succ_eq {r : ℕ} (z s : Fin (r + 2) → ℂ) (M N : ℕ) :
    mplTailSum z s M N = ∑ m ∈ mplTupleSet (r + 1) (M - 1),
      (∑ n₀ ∈ Finset.Ico (max N (m 0 + 1)) M, z 0 ^ n₀ / (n₀ : ℂ) ^ s 0) *
        mplTerm (Fin.tail z) (Fin.tail s) m := by
  rw [mplTailSum_def, sum_mplTailTupleSet_succ r M N]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun n₀ _ ↦ by rw [mplTerm_succ, Fin.cons_zero, Fin.tail_cons]

/-- Partial-tail translation identity in depth `r + 2` in `HasSum` form. -/
theorem hasSum_trans_tail_succ {r : ℕ} (z s : Fin (r + 2) → ℂ) {M N : ℕ}
    (hN : 2 ≤ N) (hNM : N < M) :
    HasSum
      (fun k : ℕ ↦
        ((ascPochhammer ℂ (k + 1)).eval (s 0 - 1) / ((k + 1).factorial : ℂ)) *
          mplTailSum z (Fin.cons (s 0 + k) (Fin.tail s)) M N)
      (z 0 * mplTailSum (Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z)))
          (Fin.cons (s 0 + s 1 - 1) (Fin.tail (Fin.tail s))) (M - 1) N +
        (z 0 - 1) * mplTailSum z (Fin.cons (s 0 - 1) (Fin.tail s)) M N +
        (z 0 ^ N / (N - 1 : ℂ) ^ (s 0 - 1)) * mplPartialSum (Fin.tail z) (Fin.tail s) N -
        (z 0 ^ M / (M - 1 : ℂ) ^ (s 0 - 1)) *
          mplPartialSum (Fin.tail z) (Fin.tail s) (M - 1)) := by
  let zMerge : Fin (r + 1) → ℂ := Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z))
  let sMerge : Fin (r + 1) → ℂ := Fin.cons (s 0 + s 1 - 1) (Fin.tail (Fin.tail s))
  let sDec : Fin (r + 2) → ℂ := Fin.cons (s 0 - 1) (Fin.tail s)
  have hterm : ∀ m ∈ mplTupleSet (r + 1) (M - 1),
      HasSum (fun k : ℕ ↦
        (((ascPochhammer ℂ (k + 1)).eval (s 0 - 1) / ((k + 1).factorial : ℂ)) *
          ∑ n₀ ∈ Finset.Ico (max N (m 0 + 1)) M, z 0 ^ n₀ / (n₀ : ℂ) ^ (s 0 + k)) *
          mplTerm (Fin.tail z) (Fin.tail s) m)
        (((z 0 - 1) * (∑ n₀ ∈ Finset.Ico (max N (m 0 + 1)) M, z 0 ^ n₀ / (n₀ : ℂ) ^ (s 0 - 1)) +
          z 0 ^ (max N (m 0 + 1)) / ((max N (m 0 + 1) : ℕ) - 1 : ℂ) ^ (s 0 - 1) -
          z 0 ^ M / (M - 1 : ℂ) ^ (s 0 - 1)) * mplTerm (Fin.tail z) (Fin.tail s) m) := by
    intro m hm
    have hm0 := ((mem_mplTupleSet_iff.mp hm).1 0).2
    exact (hasSum_Ico_cpow_shift (z 0) (s 0) (le_trans hN (le_max_left _ _))
      (max_lt hNM (by omega))).mul_right _
  have hsum := hasSum_sum hterm
  have hsum_lhs : (fun k : ℕ ↦ ∑ m ∈ mplTupleSet (r + 1) (M - 1),
      (((ascPochhammer ℂ (k + 1)).eval (s 0 - 1) / ((k + 1).factorial : ℂ)) *
        ∑ n₀ ∈ Finset.Ico (max N (m 0 + 1)) M, z 0 ^ n₀ / (n₀ : ℂ) ^ (s 0 + k)) *
        mplTerm (Fin.tail z) (Fin.tail s) m) =
      fun k : ℕ ↦ ((ascPochhammer ℂ (k + 1)).eval (s 0 - 1) / ((k + 1).factorial : ℂ)) *
        mplTailSum z (Fin.cons (s 0 + k) (Fin.tail s)) M N := by
    ext k; simp only [mul_assoc, ← Finset.mul_sum]; congr 1
    rw [mplTailSum_succ_eq]
    simp only [Fin.cons_zero, Fin.tail_cons]
  rw [hsum_lhs] at hsum
  have hdec : ∑ m ∈ mplTupleSet (r + 1) (M - 1), ((z 0 - 1) *
      ∑ n₀ ∈ Finset.Ico (max N (m 0 + 1)) M, z 0 ^ n₀ / (n₀ : ℂ) ^ (s 0 - 1)) *
      mplTerm (Fin.tail z) (Fin.tail s) m = (z 0 - 1) * mplTailSum z sDec M N := by
    rw [mplTailSum_succ_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [sDec, Fin.cons_zero, Fin.tail_cons, mul_assoc]
  have hMterm : ∑ m ∈ mplTupleSet (r + 1) (M - 1),
      (z 0 ^ M / (M - 1 : ℂ) ^ (s 0 - 1)) * mplTerm (Fin.tail z) (Fin.tail s) m =
      (z 0 ^ M / (M - 1 : ℂ) ^ (s 0 - 1)) * mplPartialSum (Fin.tail z) (Fin.tail s) (M - 1) := by
    rw [← Finset.mul_sum, ← mplPartialSum_def]
  have hsplit : ∑ m ∈ mplTupleSet (r + 1) (M - 1),
      (z 0 ^ (max N (m 0 + 1)) / ((max N (m 0 + 1) : ℕ) - 1 : ℂ) ^ (s 0 - 1)) *
        mplTerm (Fin.tail z) (Fin.tail s) m =
      z 0 * mplTailSum zMerge sMerge (M - 1) N +
        (z 0 ^ N / (N - 1 : ℂ) ^ (s 0 - 1)) * mplPartialSum (Fin.tail z) (Fin.tail s) N := by
    rw [← Finset.sum_filter_add_sum_filter_not (mplTupleSet (r + 1) (M - 1)) (fun m ↦ N ≤ m 0)]
    have hmerge_set : (mplTupleSet (r + 1) (M - 1)).filter (fun m ↦ N ≤ m 0) =
        mplTailTupleSet (r + 1) (M - 1) N := by ext m; simp [mplTailTupleSet_def]
    have hinit_set : (mplTupleSet (r + 1) (M - 1)).filter (fun m ↦ ¬N ≤ m 0) =
        mplTupleSet (r + 1) N := by
      ext m; simp only [Finset.mem_filter, mem_mplTupleSet_iff, not_le]
      refine ⟨fun ⟨⟨hb, ha⟩, hm0⟩ ↦ ⟨fun i ↦ ⟨(hb i).1, ?_⟩, ha⟩, fun ⟨hb, ha⟩ ↦
        ⟨⟨fun i ↦ ⟨(hb i).1, (hb i).2.trans_le (by omega)⟩, ha⟩, (hb 0).2⟩⟩
      rcases Nat.eq_zero_or_pos i.1 with hi | hi
      · obtain rfl : i = 0 := Fin.ext hi; exact hm0
      · exact (ha (Fin.mk_lt_mk.mpr hi)).trans hm0
    rw [hmerge_set, hinit_set]; congr 1
    · rw [mplTailSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_mem := mem_mplTailTupleSet_iff.mp hm
      have hm0_ge : N ≤ m 0 := hm_mem.2.2 (Nat.succ_pos r)
      have hm0_ne : (m 0 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hm_mem.1 0).1.ne'
      rw [max_eq_right (by omega : N ≤ m 0 + 1), Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      rw [mplTerm_succ (Fin.tail z) (Fin.tail s) m, mplTerm_succ zMerge sMerge m]
      simp only [zMerge, sMerge, Fin.cons_zero, Fin.tail_cons, Fin.tail, Fin.succ_zero_eq_one]
      have hpow : z 0 ^ (m 0 + 1) * z 1 ^ m 0 = z 0 * (z 0 * z 1) ^ m 0 := by
        rw [pow_succ', mul_pow]; ring
      have hcpow : (m 0 : ℂ) ^ (s 0 - 1) * (m 0 : ℂ) ^ s 1 = (m 0 : ℂ) ^ (s 0 + s 1 - 1) := by
        rw [← Complex.cpow_add _ _ hm0_ne]; congr 1; ring
      rw [← mul_assoc, div_mul_div_comm, hpow, hcpow, mul_div_assoc, mul_assoc]
    · rw [mplPartialSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [max_eq_left (by have := ((mem_mplTupleSet_iff.mp hm).1 0).2; omega)]
  have h1 (a b c d : ℂ) : (a + b - c) * d = a * d + b * d - c * d := by ring
  have hrhs : ∑ m ∈ mplTupleSet (r + 1) (M - 1),
      ((z 0 - 1) * (∑ n₀ ∈ Finset.Ico (max N (m 0 + 1)) M, z 0 ^ n₀ / (n₀ : ℂ) ^ (s 0 - 1)) +
        z 0 ^ (max N (m 0 + 1)) / ((max N (m 0 + 1) : ℕ) - 1 : ℂ) ^ (s 0 - 1) -
        z 0 ^ M / (M - 1 : ℂ) ^ (s 0 - 1)) * mplTerm (Fin.tail z) (Fin.tail s) m =
      z 0 * mplTailSum zMerge sMerge (M - 1) N + (z 0 - 1) * mplTailSum z sDec M N +
        (z 0 ^ N / (N - 1 : ℂ) ^ (s 0 - 1)) * mplPartialSum (Fin.tail z) (Fin.tail s) N -
        (z 0 ^ M / (M - 1 : ℂ) ^ (s 0 - 1)) *
          mplPartialSum (Fin.tail z) (Fin.tail s) (M - 1) := by
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, hdec, hMterm, hsplit]; ring
  rwa [hrhs] at hsum

/-- Partial-tail translation identity in depth `r + 2`. -/
theorem trans_tail_succ {r : ℕ} (z s : Fin (r + 2) → ℂ) {M N : ℕ}
    (hN : 2 ≤ N) (hNM : N < M) :
    z 0 * mplTailSum (Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z)))
          (Fin.cons (s 0 + s 1 - 1) (Fin.tail (Fin.tail s))) (M - 1) N +
        (z 0 - 1) * mplTailSum z (Fin.cons (s 0 - 1) (Fin.tail s)) M N +
        (z 0 ^ N / (N - 1 : ℂ) ^ (s 0 - 1)) * mplPartialSum (Fin.tail z) (Fin.tail s) N -
        (z 0 ^ M / (M - 1 : ℂ) ^ (s 0 - 1)) *
          mplPartialSum (Fin.tail z) (Fin.tail s) (M - 1) =
      ∑' k : ℕ, ((ascPochhammer ℂ (k + 1)).eval (s 0 - 1) / ((k + 1).factorial : ℂ)) *
        mplTailSum z (Fin.cons (s 0 + k) (Fin.tail s)) M N :=
  (hasSum_trans_tail_succ z s hN hNM).tsum_eq.symm

/-- Shifted depth-`(r + 2)` partial-tail translation identity using `deltaInd (z 0)` in `HasSum`
form. -/
theorem hasSum_trans_tail_gen_succ {r : ℕ} (z s : Fin (r + 2) → ℂ) {M N : ℕ}
    (hN : 2 ≤ N) (hNM : N < M) :
    HasSum
      (fun k : ℕ ↦
        ((ascPochhammer ℂ (k + 1)).eval (s 0 + (deltaInd (z 0) : ℂ) - 1) /
          ((k + 1).factorial : ℂ)) *
          mplTailSum z (Fin.cons (s 0 + (deltaInd (z 0) : ℂ) + k) (Fin.tail s)) M N)
      (z 0 * mplTailSum (Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z)))
          (Fin.cons (s 0 + s 1 + (deltaInd (z 0) : ℂ) - 1) (Fin.tail (Fin.tail s))) (M - 1) N +
        (z 0 - 1) * mplTailSum z (Fin.cons (s 0 + (deltaInd (z 0) : ℂ) - 1) (Fin.tail s)) M N +
        (z 0 ^ N / (N - 1 : ℂ) ^ (s 0 + (deltaInd (z 0) : ℂ) - 1)) *
          mplPartialSum (Fin.tail z) (Fin.tail s) N -
        (z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (deltaInd (z 0) : ℂ) - 1)) *
          mplPartialSum (Fin.tail z) (Fin.tail s) (M - 1)) := by
  have h := hasSum_trans_tail_succ z (Fin.cons (s 0 + (deltaInd (z 0) : ℂ)) (Fin.tail s)) hN hNM
  have h1 : Fin.cons (s 0 + (deltaInd (z 0) : ℂ)) (Fin.tail s) 1 = s 1 := rfl
  simp only [Fin.cons_zero, Fin.tail_cons, h1] at h
  simpa only [show s 0 + (deltaInd (z 0) : ℂ) + s 1 - 1 =
    s 0 + s 1 + (deltaInd (z 0) : ℂ) - 1 by ring] using h

/-- Shifted depth-`(r + 2)` partial-tail translation identity using `deltaInd (z 0)`. -/
theorem trans_tail_gen_succ {r : ℕ} (z s : Fin (r + 2) → ℂ) {M N : ℕ}
    (hN : 2 ≤ N) (hNM : N < M) :
    z 0 * mplTailSum (Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z)))
          (Fin.cons (s 0 + s 1 + (deltaInd (z 0) : ℂ) - 1) (Fin.tail (Fin.tail s))) (M - 1) N +
        (z 0 - 1) * mplTailSum z (Fin.cons (s 0 + (deltaInd (z 0) : ℂ) - 1) (Fin.tail s)) M N +
        (z 0 ^ N / (N - 1 : ℂ) ^ (s 0 + (deltaInd (z 0) : ℂ) - 1)) *
          mplPartialSum (Fin.tail z) (Fin.tail s) N -
        (z 0 ^ M / (M - 1 : ℂ) ^ (s 0 + (deltaInd (z 0) : ℂ) - 1)) *
          mplPartialSum (Fin.tail z) (Fin.tail s) (M - 1) =
      ∑' k : ℕ,
        ((ascPochhammer ℂ (k + 1)).eval (s 0 + (deltaInd (z 0) : ℂ) - 1) /
          ((k + 1).factorial : ℂ)) *
          mplTailSum z (Fin.cons (s 0 + (deltaInd (z 0) : ℂ) + k) (Fin.tail s)) M N :=
  (hasSum_trans_tail_gen_succ z s hN hNM).tsum_eq.symm

/-! ### Absolute Convergence on `domainU` and Whole-Sum Translation Identities -/

private lemma sum_Ico_rpow_neg_le_of_lt_one {a : ℝ} (ha : a < 1) (N : ℕ) :
    ∑ k ∈ Finset.Ico 1 N, (k : ℝ) ^ (-a) ≤ max 1 (1 - a)⁻¹ * (N : ℝ) ^ (1 - a) := by
  by_cases hN : N ≤ 1
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h1a : 0 < 1 - a := sub_pos.mpr ha
  by_cases ha0 : a ≤ 0
  · calc ∑ k ∈ Finset.Ico 1 N, (k : ℝ) ^ (-a)
        ≤ ∑ _k ∈ Finset.Ico 1 N, (N : ℝ) ^ (-a) := Finset.sum_le_sum fun k hk ↦
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (Finset.mem_Ico.mp hk).2.le)
            (by linarith)
      _ = ((N - 1 : ℕ) : ℝ) * (N : ℝ) ^ (-a) := by simp [Nat.card_Ico]
      _ ≤ (N : ℝ) * (N : ℝ) ^ (-a) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.sub_le N 1) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = (N : ℝ) ^ (1 - a) := by
          rw [← Real.rpow_one_add' (Nat.cast_nonneg N) (by linarith : (1 : ℝ) + (-a) ≠ 0),
            ← sub_eq_add_neg]
      _ ≤ max 1 (1 - a)⁻¹ * (N : ℝ) ^ (1 - a) :=
          le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (le_max_left _ _)
  have hstep : ∀ k ∈ Finset.Ico 1 N,
      (1 - a) * (k : ℝ) ^ (-a) ≤ (k : ℝ) ^ (1 - a) - ((k - 1 : ℕ) : ℝ) ^ (1 - a) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hsub : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast Nat.sub_lt hk1 zero_lt_one
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (1 - a))
      (fun x ↦ (1 - a) * x ^ (-a)) hsub (Real.continuous_rpow_const h1a.le).continuousOn
      fun x hx ↦ by
        have hx0 : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg _) hx.1
        simpa [show (1 - a) - 1 = -a by ring] using
          Real.hasDerivAt_rpow_const (p := 1 - a) (Or.inl hx0.ne')
    have hc_pos : 0 < c := lt_of_le_of_lt (Nat.cast_nonneg _) hc.1
    have hpow := Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith : -a ≤ 0)
    rw [show ((k : ℝ) - ((k - 1 : ℕ) : ℝ)) = 1 by rw [Nat.cast_sub hk1, Nat.cast_one]; ring,
      div_one] at hslope
    exact (mul_le_mul_of_nonneg_left hpow h1a.le).trans_eq hslope
  have htele : ∑ k ∈ Finset.Ico 1 N, ((k : ℝ) ^ (1 - a) - ((k - 1 : ℕ) : ℝ) ^ (1 - a)) =
      ((N - 1 : ℕ) : ℝ) ^ (1 - a) := by
    have hshift : ∑ k ∈ Finset.Ico 1 N, ((k : ℝ) ^ (1 - a) - ((k - 1 : ℕ) : ℝ) ^ (1 - a)) =
        ∑ j ∈ Finset.range (N - 1), (((j + 1 : ℕ) : ℝ) ^ (1 - a) - (j : ℝ) ^ (1 - a)) := by
      refine Finset.sum_bij (fun k _ ↦ k - 1) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
        (fun j hj ↦ ?_) (fun k hk ↦ ?_)
      · simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega
      · simp only [Finset.mem_Ico] at hk₁ hk₂; omega
      · simp only [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · rw [Nat.sub_add_cancel (Finset.mem_Ico.mp hk).1]
    rw [hshift, Finset.sum_range_sub (fun j : ℕ ↦ (j : ℝ) ^ (1 - a)) (N - 1)]
    simp [Real.zero_rpow h1a.ne']
  have hsum_le : (1 - a) * ∑ k ∈ Finset.Ico 1 N, (k : ℝ) ^ (-a) ≤ (N : ℝ) ^ (1 - a) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hstep).trans (htele ▸
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le N 1) h1a.le)
  exact ((le_inv_mul_iff₀ h1a).mpr hsum_le).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma sum_Iic_castSucc_eq {r : ℕ} (σ : Fin (r + 1) → ℝ) (j : Fin r) :
    ∑ k ∈ Finset.Iic j.castSucc, σ k = ∑ k ∈ Finset.Iic j, σ k.castSucc := by
  refine (Finset.sum_bij (fun k _ ↦ k.castSucc) (fun k hk ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)).symm
  · simp only [Finset.mem_Iic, Fin.le_def] at hk ⊢; exact hk
  · simp only [Finset.mem_Iic, Fin.le_def] at hk
    exact ⟨⟨k.1, Nat.lt_of_le_of_lt hk j.2⟩, Finset.mem_Iic.mpr hk, rfl⟩

private lemma Iic_last_eq_univ (r : ℕ) :
    Finset.Iic (Fin.last r) = (Finset.univ : Finset (Fin (r + 1))) := by
  ext k; simp [Fin.le_last]

private lemma summable_rpow_of_domainU : ∀ (r : ℕ) (σ : Fin r → ℝ),
    (∀ m : Fin r, (m.1 + 1 : ℝ) < ∑ k ∈ Finset.Iic m, σ k) →
    Summable fun n : {n : Fin r → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n} ↦
      ∏ i : Fin r, (n.1 i : ℝ) ^ (-σ i)
  | 0, _, _ => Summable.of_finite
  | 1, σ, hσ => by
    have hgt : 1 < σ 0 := by simpa [show Finset.Iic (0 : Fin 1) = {0} by decide] using hσ 0
    have hsum : Summable fun m : ℕ ↦ (m : ℝ) ^ (-σ 0) := by
      simpa only [one_div, Real.rpow_neg (Nat.cast_nonneg _)] using
        Real.summable_one_div_nat_rpow.mpr hgt
    have hinj : Function.Injective (fun n : {n : Fin 1 → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n} ↦
        n.1 0) := fun n₁ n₂ h ↦ Subtype.ext (by ext i; fin_cases i; exact h)
    exact (hsum.comp_injective hinj).congr fun n ↦ by simp
  | r + 2, σ, hσ => by
    let T2 := {n : Fin (r + 2) → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n}
    let T1 := {m : Fin (r + 1) → ℕ // (∀ i, 0 < m i) ∧ StrictAnti m}
    let e : T2 ≃ Σ m : T1, ↥(Finset.Ioo 0 (m.1 (Fin.last r))) :=
      { toFun := fun n ↦ ⟨⟨Fin.init n.1, fun i ↦ n.2.1 i.castSucc,
          fun _ _ hij ↦ n.2.2 (Fin.castSucc_lt_castSucc_iff.mpr hij)⟩,
          ⟨n.1 (Fin.last (r + 1)), Finset.mem_Ioo.mpr
            ⟨n.2.1 _, n.2.2 (Fin.lt_def.mpr (by simp))⟩⟩⟩
        invFun := fun p ↦ ⟨Fin.snoc p.1.1 p.2.1,
          fun i ↦ Fin.lastCases (by simpa using (Finset.mem_Ioo.mp p.2.2).1)
            (fun j ↦ by simpa using p.1.2.1 j) i, by
          rw [Fin.strictAnti_iff_succ_lt]; intro i
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ i.2) with hi | hi
          · rw [show i.castSucc = (Fin.last r).castSucc from Fin.ext (by simp [hi]),
              show i.succ = Fin.last (r + 1) from Fin.ext (by simp [hi]),
              Fin.snoc_castSucc, Fin.snoc_last]
            exact (Finset.mem_Ioo.mp p.2.2).2
          · rw [show i.castSucc = (⟨i.1, hi⟩ : Fin r).castSucc.castSucc from Fin.ext rfl,
              show i.succ = (⟨i.1, hi⟩ : Fin r).succ.castSucc from Fin.ext rfl,
              Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact p.1.2.2 Fin.castSucc_lt_succ⟩
        left_inv := fun n ↦ Subtype.ext (Fin.snoc_init_self n.1)
        right_inv := fun p ↦ by rcases p with ⟨⟨m, hm⟩, ⟨k, hk⟩⟩; ext <;> simp [Fin.init_snoc] }
    let f : (Σ m : T1, ↥(Finset.Ioo 0 (m.1 (Fin.last r)))) → ℝ := fun p ↦
      (∏ i : Fin (r + 1), (p.1.1 i : ℝ) ^ (-σ i.castSucc)) *
        (p.2.1 : ℝ) ^ (-σ (Fin.last (r + 1)))
    have hf_eq : ∀ p, (∏ i : Fin (r + 2), ((e.symm p).1 i : ℝ) ^ (-σ i)) = f p := fun p ↦ by
      dsimp only [e, f, Equiv.coe_fn_symm_mk]
      rw [Fin.prod_univ_castSucc, Fin.snoc_last]
      congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [Fin.snoc_castSucc]
    refine e.symm.summable_iff.mp (Summable.congr ?_ fun p ↦ (hf_eq p).symm)
    rw [summable_sigma_of_nonneg fun p ↦ by positivity]
    refine ⟨fun _ ↦ Summable.of_finite, ?_⟩
    have hsum_inner : ∀ m : T1, ∑' k : ↥(Finset.Ioo 0 (m.1 (Fin.last r))), f ⟨m, k⟩ =
        (∏ i : Fin (r + 1), (m.1 i : ℝ) ^ (-σ i.castSucc)) *
          ∑ k ∈ Finset.Ico 1 (m.1 (Fin.last r)), (k : ℝ) ^ (-σ (Fin.last (r + 1))) := fun m ↦ by
      dsimp only [f]
      rw [tsum_fintype, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_coe_sort (Finset.Ioo 0 (m.1 (Fin.last r)))
        (fun k : ℕ ↦ (k : ℝ) ^ (-σ (Fin.last (r + 1)))),
        show Finset.Ioo 0 (m.1 (Fin.last r)) = Finset.Ico 1 (m.1 (Fin.last r)) by
          ext; simp; omega]
    simp_rw [hsum_inner]
    let a := σ (Fin.last (r + 1))
    by_cases ha : 1 < a
    · let C := ∑' k : ℕ, 1 / (k : ℝ) ^ a
      have hCsum : Summable fun k : ℕ ↦ 1 / (k : ℝ) ^ a := Real.summable_one_div_nat_rpow.mpr ha
      have houter := (summable_rpow_of_domainU (r + 1) (fun i ↦ σ i.castSucc) fun j ↦ by
        rw [← sum_Iic_castSucc_eq]; exact hσ j.castSucc).mul_left C
      refine .of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) houter
      rw [mul_comm C]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∑ k ∈ Finset.Ico 1 (m.1 (Fin.last r)), (k : ℝ) ^ (-a)
          = ∑ k ∈ Finset.Ico 1 (m.1 (Fin.last r)), 1 / (k : ℝ) ^ a := by
            simp [one_div, Real.rpow_neg (Nat.cast_nonneg _)]
        _ ≤ C := hCsum.sum_le_tsum _ (fun _ _ ↦ by positivity)
    · have ha_le : a ≤ 1 := not_lt.mp ha
      let η := (∑ k : Fin (r + 2), σ k) - (r + 2)
      have hη : 0 < η := sub_pos.mpr (by
        have hlast := hσ (Fin.last (r + 1))
        rw [Iic_last_eq_univ] at hlast
        simp only [Fin.val_last] at hlast
        push_cast at hlast; linarith)
      let a' := min a (1 - η / 2)
      have ha'a : a' ≤ a := min_le_left _ _
      have ha'_lt : a' < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      let C := max 1 (1 - a')⁻¹
      let σ' : Fin (r + 1) → ℝ := fun i ↦ σ i.castSucc + if i = Fin.last r then a' - 1 else 0
      have hσ' : ∀ j : Fin (r + 1), (j.1 + 1 : ℝ) < ∑ k ∈ Finset.Iic j, σ' k := fun j ↦ by
        rcases eq_or_lt_of_le (Fin.le_last j) with rfl | hj
        · rw [Iic_last_eq_univ]
          simp only [σ', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hcast : ∑ k : Fin (r + 1), σ k.castSucc = (∑ k : Fin (r + 2), σ k) - a := by
            conv_rhs => rw [Fin.sum_univ_castSucc]
            dsimp only [a]; ring
          rw [hcast, Fin.val_last]
          dsimp only [a']
          rcases min_choice a (1 - η / 2) with hmin | hmin <;> rw [hmin]
          · dsimp only [η] at hη; linarith
          · dsimp only [η] at *; linarith
        · have hsub : ∑ k ∈ Finset.Iic j, σ' k = ∑ k ∈ Finset.Iic j, σ k.castSucc :=
            Finset.sum_congr rfl fun k hk ↦ by
              simp [σ', (lt_of_le_of_lt (Finset.mem_Iic.mp hk) hj).ne]
          rw [hsub, ← sum_Iic_castSucc_eq]; exact hσ j.castSucc
      have houter := (summable_rpow_of_domainU (r + 1) σ' hσ').mul_left C
      refine .of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) houter
      have hinner : ∑ k ∈ Finset.Ico 1 (m.1 (Fin.last r)), (k : ℝ) ^ (-a) ≤
          C * (m.1 (Fin.last r) : ℝ) ^ (1 - a') :=
        (Finset.sum_le_sum fun k hk ↦ Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast (Finset.mem_Ico.mp hk).1) (by linarith)).trans
          (sum_Ico_rpow_neg_le_of_lt_one ha'_lt _)
      have hsplit_prod : (∏ i : Fin (r + 1), (m.1 i : ℝ) ^ (-σ' i)) =
          (∏ i : Fin (r + 1), (m.1 i : ℝ) ^ (-σ i.castSucc)) *
            (m.1 (Fin.last r) : ℝ) ^ (1 - a') := by
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
        have herase : ∏ i : Fin r, (m.1 i.castSucc : ℝ) ^ (-σ' i.castSucc) =
            ∏ i : Fin r, (m.1 i.castSucc : ℝ) ^ (-σ i.castSucc.castSucc) :=
          Finset.prod_congr rfl fun i _ ↦ by simp [σ', (Fin.castSucc_lt_last i).ne]
        have hlast : (m.1 (Fin.last r) : ℝ) ^ (-σ' (Fin.last r)) =
            (m.1 (Fin.last r) : ℝ) ^ (-σ (Fin.last r).castSucc) *
              (m.1 (Fin.last r) : ℝ) ^ (1 - a') := by
          simp only [σ', ↓reduceIte, neg_add, neg_sub]
          rw [← Real.rpow_add (Nat.cast_pos.mpr (m.2.1 _))]
        rw [herase, hlast]; ring
      rw [hsplit_prod]
      calc (∏ i : Fin (r + 1), (m.1 i : ℝ) ^ (-σ i.castSucc)) *
            ∑ k ∈ Finset.Ico 1 (m.1 (Fin.last r)), (k : ℝ) ^ (-a)
          ≤ (∏ i : Fin (r + 1), (m.1 i : ℝ) ^ (-σ i.castSucc)) *
              (C * (m.1 (Fin.last r) : ℝ) ^ (1 - a')) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = C * ((∏ i : Fin (r + 1), (m.1 i : ℝ) ^ (-σ i.castSucc)) *
              (m.1 (Fin.last r) : ℝ) ^ (1 - a')) := by ring

/-- Absolute summability of `mplTerm z s` over strictly decreasing positive tuples when
`∀ i, ‖z i‖ ≤ 1` and `s ∈ domainU r`. -/
theorem summable_norm_mplTerm_of_mem_domainU {r : ℕ} {z s : Fin r → ℂ}
    (hz : ∀ i, ‖z i‖ ≤ 1) (hs : s ∈ domainU r) :
    Summable fun n : {n : Fin r → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n} ↦ ‖mplTerm z s n.1‖ := by
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_rpow_of_domainU r (fun i ↦ (s i).re) (mem_domainU_iff.mp hs))
  rw [mplTerm_def, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  rw [norm_div, norm_pow, Complex.norm_natCast_cpow_of_pos (n.2.1 i),
    Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (pow_le_one₀ (norm_nonneg _) (hz i))

/-- Every point `s` with `∀ i, 1 < (s i).re` belongs to `domainU r`. -/
theorem mem_domainU_of_one_lt_re {r : ℕ} {s : Fin r → ℂ} (hs : ∀ i, 1 < (s i).re) :
    s ∈ domainU r := by
  rw [mem_domainU_iff]; intro m
  calc (m.1 + 1 : ℝ) = ∑ _k ∈ Finset.Iic m, (1 : ℝ) := by simp [Fin.card_Iic]
    _ < ∑ k ∈ Finset.Iic m, (s k).re :=
      Finset.sum_lt_sum_of_nonempty ⟨m, Finset.mem_Iic.mpr le_rfl⟩ fun k _ ↦ hs k

/-- On `domainU r`, `mplPartialSum z s` converges to the unconditional `tsum` over strictly
decreasing positive tuples when `∀ i, ‖z i‖ ≤ 1`. -/
theorem tendsto_mplPartialSum_of_mem_domainU {r : ℕ} {z s : Fin r → ℂ}
    (hz : ∀ i, ‖z i‖ ≤ 1) (hs : s ∈ domainU r) :
    Filter.Tendsto (mplPartialSum z s) Filter.atTop
      (𝓝 (∑' n : {n : Fin r → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n}, mplTerm z s n.1)) := by
  let T := {n : Fin r → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n}
  have hsum : HasSum (fun n : T ↦ mplTerm z s n.1) (∑' n : T, mplTerm z s n.1) :=
    (summable_norm_mplTerm_of_mem_domainU hz hs).of_norm.hasSum
  let emb : ∀ N, ↥(mplTupleSet r N) ↪ T := fun N ↦
    ⟨fun n ↦ ⟨n.1, fun i ↦ ((mem_mplTupleSet_iff.mp n.2).1 i).1,
        (mem_mplTupleSet_iff.mp n.2).2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : T → _) h)⟩
  let F : ℕ → Finset T := fun N ↦ (mplTupleSet r N).attach.map (emb N)
  have hF : Filter.Tendsto F Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro S
    refine ⟨(S.sup fun n ↦ Finset.univ.sup fun i ↦ n.1 i) + 1,
      fun M hM n hn ↦ Finset.mem_map.mpr ?_⟩
    have hn_mem : n.1 ∈ mplTupleSet r M := mem_mplTupleSet_iff.mpr ⟨fun i ↦ ⟨n.2.1 i, by
      have h1 : n.1 i ≤ Finset.univ.sup fun j ↦ n.1 j := Finset.le_sup (Finset.mem_univ i)
      have h2 := Finset.le_sup (f := fun m : T ↦ Finset.univ.sup fun j ↦ m.1 j) hn
      omega⟩, n.2.2⟩
    exact ⟨⟨n.1, hn_mem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  refine (hsum.comp hF).congr fun N ↦ ?_
  dsimp only [Function.comp_def, F]
  rw [Finset.sum_map, mplPartialSum_def, ← Finset.sum_attach (mplTupleSet r N)]
  rfl

/-- On `domainU r`, `mplSeries z s` equals the unconditional `tsum` of `mplTerm z s` over
strictly decreasing positive tuples when `∀ i, ‖z i‖ ≤ 1`. -/
theorem mplSeries_eq_tsum_of_mem_domainU {r : ℕ} {z s : Fin r → ℂ}
    (hz : ∀ i, ‖z i‖ ≤ 1) (hs : s ∈ domainU r) :
    mplSeries z s =
      ∑' n : {n : Fin r → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n}, mplTerm z s n.1 := by
  rw [mplSeries_def]; exact (tendsto_mplPartialSum_of_mem_domainU hz hs).limUnder_eq

/-- On `domainU r`, `mplTerm z s` is unconditionally summable to `mplSeries z s` when
`∀ i, ‖z i‖ ≤ 1`. -/
theorem hasSum_mplTerm_of_mem_domainU {r : ℕ} {z s : Fin r → ℂ}
    (hz : ∀ i, ‖z i‖ ≤ 1) (hs : s ∈ domainU r) :
    HasSum (fun n : {n : Fin r → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n} ↦ mplTerm z s n.1)
      (mplSeries z s) := by
  rw [mplSeries_eq_tsum_of_mem_domainU hz hs]
  exact (summable_norm_mplTerm_of_mem_domainU hz hs).of_norm.hasSum

/-- On `domainU r`, `mplPartialSum z s` tends to `mplSeries z s` when `∀ i, ‖z i‖ ≤ 1`. -/
theorem tendsto_mplPartialSum_mplSeries_of_mem_domainU {r : ℕ} {z s : Fin r → ℂ}
    (hz : ∀ i, ‖z i‖ ≤ 1) (hs : s ∈ domainU r) :
    Filter.Tendsto (mplPartialSum z s) Filter.atTop (𝓝 (mplSeries z s)) := by
  rw [mplSeries_eq_tsum_of_mem_domainU hz hs]
  exact tendsto_mplPartialSum_of_mem_domainU hz hs

private lemma summable_norm_pochhammer_pow_two (s₀ : ℂ) :
    Summable fun k : ℕ ↦
      ‖(ascPochhammer ℂ (k + 1)).eval (s₀ - 1) / ((k + 1).factorial : ℂ)‖ *
        (2 : ℝ) ^ (-(k : ℝ)) := by
  have h2 := (summable_norm_ascPochhammer_div_factorial_mul_cpow s₀ (n₁ := 2) le_rfl).mul_left
    ((2 : ℝ) ^ s₀.re)
  refine h2.congr fun k ↦ ?_
  have h2p : (0 : ℝ) < 2 := by norm_num
  have hpow : (2 : ℝ) ^ s₀.re * ‖((2 : ℕ) : ℂ) ^ (-(s₀ + k))‖ = (2 : ℝ) ^ (-(k : ℝ)) := by
    rw [Complex.norm_natCast_cpow_of_pos (by decide), Complex.neg_re, Complex.add_re,
      Complex.natCast_re, Nat.cast_ofNat, ← Real.rpow_add h2p]
    congr 1; ring
  rw [norm_mul, ← mul_assoc, mul_comm ((2 : ℝ) ^ s₀.re), mul_assoc, hpow]

private lemma norm_mplTerm_cons_add_le {r : ℕ} {z s : Fin (r + 1) → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1)
    {n : Fin (r + 1) → ℕ} (hn_pos : ∀ i, 0 < n i) (hn0 : 2 ≤ n 0) (k : ℕ) :
    ‖mplTerm z (Fin.cons (s 0 + k) (Fin.tail s)) n‖ ≤
      (∏ i : Fin (r + 1), (n i : ℝ) ^ (-(s i).re)) * (2 : ℝ) ^ (-(k : ℝ)) := by
  rw [mplTerm_def, norm_prod, Fin.prod_univ_succ,
    Fin.prod_univ_succ (fun i ↦ (n i : ℝ) ^ (-(s i).re))]
  have h0 : ‖z 0 ^ n 0 / (n 0 : ℂ) ^ Fin.cons (s 0 + k) (Fin.tail s) 0‖ ≤
      (n 0 : ℝ) ^ (-(s 0).re) * (2 : ℝ) ^ (-(k : ℝ)) := by
    rw [Fin.cons_zero, norm_div, norm_pow, Complex.norm_natCast_cpow_of_pos (hn_pos 0),
      Complex.add_re, Complex.natCast_re, Real.rpow_add (Nat.cast_pos.mpr (hn_pos 0)),
      div_eq_mul_inv, mul_inv, ← Real.rpow_neg (Nat.cast_nonneg _),
      ← Real.rpow_neg (Nat.cast_nonneg _)]
    calc ‖z 0‖ ^ n 0 * ((n 0 : ℝ) ^ (-(s 0).re) * (n 0 : ℝ) ^ (-(k : ℝ)))
        ≤ 1 * ((n 0 : ℝ) ^ (-(s 0).re) * (n 0 : ℝ) ^ (-(k : ℝ))) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) (hz 0)) (by positivity)
      _ ≤ (n 0 : ℝ) ^ (-(s 0).re) * (2 : ℝ) ^ (-(k : ℝ)) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hn0)
              (by simp)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have htail :
      ∏ i : Fin r,
          ‖z i.succ ^ n i.succ / (n i.succ : ℂ) ^ Fin.cons (s 0 + k) (Fin.tail s) i.succ‖ ≤
        ∏ i : Fin r, (n i.succ : ℝ) ^ (-(s i.succ).re) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    simp only [Fin.cons_succ, Fin.tail]
    rw [norm_div, norm_pow, Complex.norm_natCast_cpow_of_pos (hn_pos i.succ),
      Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (pow_le_one₀ (norm_nonneg _) (hz i.succ))
  calc ‖z 0 ^ n 0 / (n 0 : ℂ) ^ Fin.cons (s 0 + k) (Fin.tail s) 0‖ *
        ∏ i : Fin r,
          ‖z i.succ ^ n i.succ / (n i.succ : ℂ) ^ Fin.cons (s 0 + k) (Fin.tail s) i.succ‖
      ≤ ((n 0 : ℝ) ^ (-(s 0).re) * (2 : ℝ) ^ (-(k : ℝ))) *
          ∏ i : Fin r, (n i.succ : ℝ) ^ (-(s i.succ).re) :=
        mul_le_mul h0 htail (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    _ = ((n 0 : ℝ) ^ (-(s 0).re) * ∏ i : Fin r, (n i.succ : ℝ) ^ (-(s i.succ).re)) *
          (2 : ℝ) ^ (-(k : ℝ)) := by ring

private lemma norm_mplTailSum_cons_add_le {r : ℕ} {z s : Fin (r + 1) → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1)
    (hs : s ∈ domainU (r + 1)) (M k : ℕ) :
    ‖mplTailSum z (Fin.cons (s 0 + k) (Fin.tail s)) M 2‖ ≤
      (∑' n : {n : Fin (r + 1) → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n},
        ∏ i : Fin (r + 1), (n.1 i : ℝ) ^ (-(s i).re)) * (2 : ℝ) ^ (-(k : ℝ)) := by
  let T := {n : Fin (r + 1) → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n}
  rw [mplTailSum_def]
  refine (norm_sum_le _ _).trans ?_
  have hsum :
      ∑ n ∈ mplTailTupleSet (r + 1) M 2, ‖mplTerm z (Fin.cons (s 0 + k) (Fin.tail s)) n‖ ≤
        ∑ n ∈ mplTailTupleSet (r + 1) M 2,
          (∏ i : Fin (r + 1), (n i : ℝ) ^ (-(s i).re)) * (2 : ℝ) ^ (-(k : ℝ)) := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    obtain ⟨hb, ha, htail⟩ := mem_mplTailTupleSet_iff.mp hn
    exact norm_mplTerm_cons_add_le hz (fun i ↦ (hb i).1) (htail (Nat.succ_pos r)) k
  refine hsum.trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  let emb : ↥(mplTailTupleSet (r + 1) M 2) ↪ T :=
    ⟨fun n ↦ ⟨n.1, fun i ↦ ((mem_mplTailTupleSet_iff.mp n.2).1 i).1,
        (mem_mplTailTupleSet_iff.mp n.2).2.1⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : T → _) h)⟩
  let S : Finset T := (mplTailTupleSet (r + 1) M 2).attach.map emb
  have hS : ∑ n ∈ mplTailTupleSet (r + 1) M 2, ∏ i : Fin (r + 1), (n i : ℝ) ^ (-(s i).re) =
      ∑ n ∈ S, ∏ i : Fin (r + 1), (n.1 i : ℝ) ^ (-(s i).re) := by
    rw [Finset.sum_map, ← Finset.sum_attach (mplTailTupleSet (r + 1) M 2)]; rfl
  rw [hS]
  exact (summable_rpow_of_domainU (r + 1) (fun i ↦ (s i).re)
    (mem_domainU_iff.mp hs)).sum_le_tsum S fun _ _ ↦ by positivity

private lemma tendsto_cpow_tail_zero {z₀ α : ℂ} (hz : ‖z₀‖ ≤ 1) (hα : 1 < α.re) :
    Filter.Tendsto (fun M : ℕ ↦ z₀ ^ M / (M - 1 : ℂ) ^ α) Filter.atTop (𝓝 0) := by
  have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ α.re) Filter.atTop (𝓝 0) :=
    (Real.summable_one_div_nat_rpow.mpr hα).tendsto_atTop_zero
  have hsub : Filter.Tendsto (fun M : ℕ ↦ 1 / ((M - 1 : ℕ) : ℝ) ^ α.re) Filter.atTop (𝓝 0) :=
    h0.comp (Filter.tendsto_sub_atTop_nat 1)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsub)
  filter_upwards [Filter.eventually_ge_atTop 2] with M hM
  rw [show (M : ℂ) - 1 = ((M - 1 : ℕ) : ℂ) by rw [Nat.cast_sub (by omega), Nat.cast_one],
    norm_div, norm_pow, Complex.norm_natCast_cpow_of_pos (by omega)]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hz) (by positivity)

private lemma mplPartialSum_finOne_two (z s : Fin 1 → ℂ) : mplPartialSum z s 2 = z 0 := by
  have hset : mplTupleSet 1 2 = {![1]} := by
    ext n; simp only [mem_mplTupleSet_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hb, _⟩ ↦ ?_, by rintro rfl; exact ⟨fun i ↦ by fin_cases i; simp,
      fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd hij (by decide)⟩⟩
    ext i; fin_cases i; simp only [Fin.zero_eta, Matrix.cons_val_zero]
    have := hb 0; omega
  rw [mplPartialSum_def, hset, Finset.sum_singleton, mplTerm_def]
  simp

/-- Whole-sum depth-$1$ translation identity on `{s | 2 < (s 0).re}` for `‖z 0‖ ≤ 1`. -/
theorem hasSum_whole_trans_finOne {z s : Fin 1 → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1)
    (hs : ∀ i, 2 < (s i).re) :
    HasSum
      (fun k : ℕ ↦ ((ascPochhammer ℂ (k + 1)).eval (s 0 - 1) / ((k + 1).factorial : ℂ)) *
        (mplSeries z ![s 0 + k] - z 0))
      ((z 0 - 1) * mplSeries z ![s 0 - 1] + z 0) := by
  let c : ℕ → ℂ := fun k ↦ (ascPochhammer ℂ (k + 1)).eval (s 0 - 1) / ((k + 1).factorial : ℂ)
  let C : ℝ := ∑' n : {n : Fin 1 → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n},
    ∏ i : Fin 1, (n.1 i : ℝ) ^ (-(s i).re)
  let bound : ℕ → ℝ := fun k ↦ ‖c k‖ * (C * (2 : ℝ) ^ (-(k : ℝ)))
  have hs0 : 2 < (s 0).re := hs 0
  have hsU : s ∈ domainU 1 := mem_domainU_of_one_lt_re fun i ↦ (hs i).trans' (by norm_num)
  have hsDecU : ![s 0 - 1] ∈ domainU 1 := mem_domainU_of_one_lt_re fun i ↦ by
    fin_cases i; simp only [Fin.zero_eta, Matrix.cons_val_zero, Complex.sub_re, Complex.one_re]
    linarith
  have hsIncU : ∀ k : ℕ, ![s 0 + k] ∈ domainU 1 := fun k ↦ mem_domainU_of_one_lt_re fun i ↦ by
    fin_cases i; simp only [Fin.zero_eta, Matrix.cons_val_zero, Complex.add_re, Complex.natCast_re]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hcons : ∀ k : ℕ, Fin.cons (s 0 + k) (Fin.tail s) = ![s 0 + k] := fun k ↦ by
    ext i; fin_cases i; simp
  have hbound_sum : Summable bound :=
    ((summable_norm_pochhammer_pow_two (s 0)).mul_left C).congr fun k ↦ by
      simp only [bound]; ring
  have htail_eq : ∀ s' : Fin 1 → ℂ, ∀ {M : ℕ}, 2 ≤ M →
      mplTailSum z s' M 2 = mplPartialSum z s' M - z 0 := fun s' {M} hM ↦ by
    rw [← mplPartialSum_sub_eq_mplTailSum (hr := le_rfl) (hN := by omega) (hNM := hM),
      mplPartialSum_finOne_two]
  have hab : ∀ k : ℕ, Filter.Tendsto (fun M : ℕ ↦ c k * mplTailSum z ![s 0 + k] M 2)
      Filter.atTop (𝓝 (c k * (mplSeries z ![s 0 + k] - z 0))) := fun k ↦ by
    refine Filter.Tendsto.congr' ?_
      (((tendsto_mplPartialSum_mplSeries_of_mem_domainU hz (hsIncU k)).sub
        tendsto_const_nhds).const_mul (c k))
    filter_upwards [Filter.eventually_ge_atTop 2] with M hM
    rw [htail_eq ![s 0 + k] hM]
  have h_bound : ∀ᶠ M in Filter.atTop, ∀ k : ℕ,
      ‖c k * mplTailSum z ![s 0 + k] M 2‖ ≤ bound k :=
    Filter.Eventually.of_forall fun M k ↦ by
      rw [norm_mul, ← hcons k]
      exact mul_le_mul_of_nonneg_left (norm_mplTailSum_cons_add_le hz hsU M k) (norm_nonneg _)
  have hR := tendsto_tsum_of_dominated_convergence hbound_sum hab h_bound
  have hL : Filter.Tendsto (fun M : ℕ ↦ ∑' k : ℕ, c k * mplTailSum z ![s 0 + k] M 2)
      Filter.atTop (𝓝 ((z 0 - 1) * mplSeries z ![s 0 - 1] + z 0)) := by
    have htend : Filter.Tendsto (fun M : ℕ ↦ (z 0 - 1) * mplPartialSum z ![s 0 - 1] M + z 0 -
        z 0 ^ M / (M - 1 : ℂ) ^ (s 0 - 1)) Filter.atTop
        (𝓝 ((z 0 - 1) * mplSeries z ![s 0 - 1] + z 0)) := by
      simpa only [sub_zero] using
        ((((tendsto_mplPartialSum_mplSeries_of_mem_domainU hz hsDecU).const_mul
          (z 0 - 1)).add tendsto_const_nhds).sub
          (tendsto_cpow_tail_zero (hz 0) (by simp only [Complex.sub_re, Complex.one_re]; linarith)))
    refine htend.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with M hM
    rw [← trans_tail_finOne z s (N := 2) le_rfl (by omega), htail_eq ![s 0 - 1] (by omega),
      show ((2 : ℕ) - 1 : ℂ) ^ (s 0 - 1) = 1 by norm_num, div_one]
    ring
  have hEq : (z 0 - 1) * mplSeries z ![s 0 - 1] + z 0 =
      ∑' k : ℕ, c k * (mplSeries z ![s 0 + k] - z 0) := tendsto_nhds_unique hL hR
  have hsum : Summable fun k : ℕ ↦ c k * (mplSeries z ![s 0 + k] - z 0) :=
    hbound_sum.of_norm_bounded fun k ↦ le_of_tendsto (hab k).norm
      (h_bound.mono fun _ h ↦ h k)
  rw [hEq]
  exact hsum.hasSum

/-- Whole-sum depth-$1$ translation equality on `{s | 2 < (s 0).re}` for `‖z 0‖ ≤ 1`. -/
theorem whole_trans_finOne {z s : Fin 1 → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1)
    (hs : ∀ i, 2 < (s i).re) :
    (z 0 - 1) * mplSeries z ![s 0 - 1] + z 0 =
      ∑' k : ℕ, ((ascPochhammer ℂ (k + 1)).eval (s 0 - 1) / ((k + 1).factorial : ℂ)) *
        (mplSeries z ![s 0 + k] - z 0) :=
  (hasSum_whole_trans_finOne hz hs).tsum_eq.symm

private lemma mplPartialSum_two_cancel {r : ℕ} (z s : Fin (r + 2) → ℂ) :
    z 0 * mplPartialSum (Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z)))
        (Fin.cons (s 0 + s 1 - 1) (Fin.tail (Fin.tail s))) 2 =
      (z 0 ^ 2 / (2 - 1 : ℂ) ^ (s 0 - 1)) * mplPartialSum (Fin.tail z) (Fin.tail s) 2 := by
  rw [show (2 - 1 : ℂ) ^ (s 0 - 1) = 1 by norm_num, div_one]
  rcases r with _ | r
  · rw [mplPartialSum_finOne_two, mplPartialSum_finOne_two]
    simp only [Fin.cons_zero, Fin.tail, Fin.succ_zero_eq_one]; ring
  · rw [mplPartialSum_eq_zero_of_le (by omega) (by omega),
      mplPartialSum_eq_zero_of_le (by omega) (by omega), mul_zero, mul_zero]

/-- Whole-sum translation identity in depth `r + 2` on `{s | ∀ i, 2 < (s i).re}` for
`∀ i, ‖z i‖ ≤ 1`. -/
theorem hasSum_whole_trans_succ {r : ℕ} {z s : Fin (r + 2) → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1)
    (hs : ∀ i, 2 < (s i).re) :
    HasSum
      (fun k : ℕ ↦ ((ascPochhammer ℂ (k + 1)).eval (s 0 - 1) / ((k + 1).factorial : ℂ)) *
        mplSeries z (Fin.cons (s 0 + k) (Fin.tail s)))
      (z 0 * mplSeries (Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z)))
          (Fin.cons (s 0 + s 1 - 1) (Fin.tail (Fin.tail s))) +
        (z 0 - 1) * mplSeries z (Fin.cons (s 0 - 1) (Fin.tail s))) := by
  let c : ℕ → ℂ := fun k ↦ (ascPochhammer ℂ (k + 1)).eval (s 0 - 1) / ((k + 1).factorial : ℂ)
  let sInc : ℕ → Fin (r + 2) → ℂ := fun k ↦ Fin.cons (s 0 + k) (Fin.tail s)
  let sDec : Fin (r + 2) → ℂ := Fin.cons (s 0 - 1) (Fin.tail s)
  let zMerge : Fin (r + 1) → ℂ := Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z))
  let sMerge : Fin (r + 1) → ℂ := Fin.cons (s 0 + s 1 - 1) (Fin.tail (Fin.tail s))
  let C : ℝ := ∑' n : {n : Fin (r + 2) → ℕ // (∀ i, 0 < n i) ∧ StrictAnti n},
    ∏ i : Fin (r + 2), (n.1 i : ℝ) ^ (-(s i).re)
  let bound : ℕ → ℝ := fun k ↦ ‖c k‖ * (C * (2 : ℝ) ^ (-(k : ℝ)))
  have hzMerge : ∀ i, ‖zMerge i‖ ≤ 1 := fun i ↦ Fin.cases (by
    calc ‖z 0 * z 1‖ = ‖z 0‖ * ‖z 1‖ := norm_mul _ _
      _ ≤ 1 * 1 := mul_le_mul (hz 0) (hz 1) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1) (fun j ↦ hz j.succ.succ) i
  have hsMerge : sMerge ∈ domainU (r + 1) := mem_domainU_of_one_lt_re fun i ↦
    Fin.cases (by
        simp only [sMerge, Fin.cons_zero, Complex.sub_re, Complex.add_re, Complex.one_re]
        linarith [hs 0, hs 1])
      (fun j ↦ by simp only [sMerge, Fin.cons_succ, Fin.tail]; linarith [hs j.succ.succ]) i
  have hsDec : sDec ∈ domainU (r + 2) := mem_domainU_of_one_lt_re fun i ↦
    Fin.cases (by simp only [sDec, Fin.cons_zero, Complex.sub_re, Complex.one_re]; linarith [hs 0])
      (fun j ↦ by simp only [sDec, Fin.cons_succ, Fin.tail]; linarith [hs j.succ]) i
  have hsInc : ∀ k : ℕ, sInc k ∈ domainU (r + 2) := fun k ↦ mem_domainU_of_one_lt_re fun i ↦
    Fin.cases (by
        simp only [sInc, Fin.cons_zero, Complex.add_re, Complex.natCast_re]
        linarith [hs 0, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      (fun j ↦ by simp only [sInc, Fin.cons_succ, Fin.tail]; linarith [hs j.succ]) i
  have hsU : s ∈ domainU (r + 2) := mem_domainU_of_one_lt_re fun i ↦ (hs i).trans' (by norm_num)
  have hsTail : Fin.tail s ∈ domainU (r + 1) :=
    mem_domainU_of_one_lt_re fun i ↦ by simp only [Fin.tail]; linarith [hs i.succ]
  have hbound_sum : Summable bound :=
    ((summable_norm_pochhammer_pow_two (s 0)).mul_left C).congr fun k ↦ by
      simp only [bound]; ring
  have hab : ∀ k : ℕ, Filter.Tendsto (fun M : ℕ ↦ c k * mplTailSum z (sInc k) M 2)
      Filter.atTop (𝓝 (c k * mplSeries z (sInc k))) := fun k ↦ by
    refine Filter.Tendsto.congr' ?_
      ((tendsto_mplPartialSum_mplSeries_of_mem_domainU hz (hsInc k)).const_mul (c k))
    filter_upwards [Filter.eventually_ge_atTop 2] with M hM
    rw [← mplPartialSum_sub_eq_mplTailSum (by omega) (by omega) hM,
      mplPartialSum_eq_zero_of_le (N := 2) (by omega) (by omega), sub_zero]
  have h_bound : ∀ᶠ M in Filter.atTop, ∀ k : ℕ, ‖c k * mplTailSum z (sInc k) M 2‖ ≤ bound k :=
    Filter.Eventually.of_forall fun M k ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_mplTailSum_cons_add_le hz hsU M k) (norm_nonneg _)
  have hR := tendsto_tsum_of_dominated_convergence hbound_sum hab h_bound
  have hL : Filter.Tendsto (fun M : ℕ ↦ ∑' k : ℕ, c k * mplTailSum z (sInc k) M 2)
      Filter.atTop (𝓝 (z 0 * mplSeries zMerge sMerge + (z 0 - 1) * mplSeries z sDec)) := by
    have htend : Filter.Tendsto (fun M : ℕ ↦
        z 0 * mplPartialSum zMerge sMerge (M - 1) + (z 0 - 1) * mplPartialSum z sDec M -
          (z 0 ^ M / (M - 1 : ℂ) ^ (s 0 - 1)) *
            mplPartialSum (Fin.tail z) (Fin.tail s) (M - 1)) Filter.atTop
        (𝓝 (z 0 * mplSeries zMerge sMerge + (z 0 - 1) * mplSeries z sDec)) := by
      have hM1 := ((tendsto_mplPartialSum_mplSeries_of_mem_domainU hzMerge hsMerge).comp
        (Filter.tendsto_sub_atTop_nat 1)).const_mul (z 0)
      have hM2 := (tendsto_mplPartialSum_mplSeries_of_mem_domainU hz hsDec).const_mul (z 0 - 1)
      have hM3 := (tendsto_cpow_tail_zero (α := s 0 - 1) (hz 0) (by
        simp only [Complex.sub_re, Complex.one_re]; linarith [hs 0])).mul
        ((tendsto_mplPartialSum_mplSeries_of_mem_domainU (z := Fin.tail z)
          (fun i ↦ hz i.succ) hsTail).comp (Filter.tendsto_sub_atTop_nat 1))
      simpa only [Function.comp_apply, zero_mul, sub_zero] using (hM1.add hM2).sub hM3
    refine htend.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with M hM
    rw [← trans_tail_succ z s (N := 2) le_rfl (by omega),
      ← mplPartialSum_sub_eq_mplTailSum (by omega) (by omega) (by omega : 2 ≤ M - 1),
      ← mplPartialSum_sub_eq_mplTailSum (by omega) (by omega) (by omega : 2 ≤ M),
      mplPartialSum_eq_zero_of_le (N := 2) (by omega) (by omega : 2 ≤ r + 2), sub_zero,
      Nat.cast_ofNat, mul_sub, sub_add_eq_add_sub, add_sub_assoc, mplPartialSum_two_cancel z s]
    ring
  have hEq : z 0 * mplSeries zMerge sMerge + (z 0 - 1) * mplSeries z sDec =
      ∑' k : ℕ, c k * mplSeries z (sInc k) := tendsto_nhds_unique hL hR
  have hsum : Summable fun k : ℕ ↦ c k * mplSeries z (sInc k) :=
    hbound_sum.of_norm_bounded fun k ↦ le_of_tendsto (hab k).norm
      (h_bound.mono fun _ h ↦ h k)
  rw [hEq]
  exact hsum.hasSum

/-- Whole-sum translation equality in depth `r + 2` on `{s | ∀ i, 2 < (s i).re}` for
`∀ i, ‖z i‖ ≤ 1`. -/
theorem whole_trans_succ {r : ℕ} {z s : Fin (r + 2) → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1)
    (hs : ∀ i, 2 < (s i).re) :
    z 0 * mplSeries (Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z)))
          (Fin.cons (s 0 + s 1 - 1) (Fin.tail (Fin.tail s))) +
        (z 0 - 1) * mplSeries z (Fin.cons (s 0 - 1) (Fin.tail s)) =
      ∑' k : ℕ, ((ascPochhammer ℂ (k + 1)).eval (s 0 - 1) / ((k + 1).factorial : ℂ)) *
        mplSeries z (Fin.cons (s 0 + k) (Fin.tail s)) :=
  (hasSum_whole_trans_succ hz hs).tsum_eq.symm

end Papers.arxiv_2511_00889
