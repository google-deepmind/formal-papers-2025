module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bart Jacobs, "Discrete Boltzmann distributions via multisets and their coefficients",
arXiv:2507.05719 (2025), https://arxiv.org/abs/2507.05719. Original paper copyright (c) 2025
Bart Jacobs, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Algebra.Field.Defs
public import Papers.arxiv_2507_05719.Multichoose
public import Papers.arxiv_2507_05719.NnomialSeq

import Mathlib.Algebra.BigOperators.Intervals

/-!
# Below-Threshold $N$-nomial Identities

This module formalizes the simplification of $N$-nomial coefficients $C_N(K, i)$ and their partial
sums below the energy-level threshold $N$. When $i < N$, the upper bound on individual entries of
sequences in `Fin K → Fin N` imposes no constraint on sequences summing to $i$, so $C_N(K, i)$
collapses to the multichoose coefficient `Nat.multichoose K i`, and partial sums over
`0 ≤ i < n ≤ N` admit closed multichoose and rational forms.

## Main declarations

- `Papers.arxiv_2507_05719.sum_range_nnomial_eq_multichoose`: Direct `ℕ` partial-sum formula
  `∑ i ∈ Finset.range n, nnomial N K i = Nat.multichoose n K` for `1 ≤ N`, `1 ≤ K`, and `n ≤ N`.
- `Papers.arxiv_2507_05719.mul_sum_range_nnomial_eq`: Exact product form
  `K * ∑ i ∈ Finset.range n, nnomial N K i = n * Nat.multichoose K n` for `1 ≤ N`, `1 ≤ K`, and
  `n ≤ N`.
- `Papers.arxiv_2507_05719.sum_range_nnomial_eq_div`: Field form over any characteristic-zero
  field `α`,
  `∑ i ∈ Finset.range n, (nnomial N K i : α) = (n : α) / (K : α) * (Nat.multichoose K n : α)`.
- `Papers.arxiv_2507_05719.nnomial_eq_multichoose`: Below-threshold identity
  `nnomial N K i = Nat.multichoose K i` for `1 ≤ N`, `1 ≤ K`, and `i < N`.
- `Papers.arxiv_2507_05719.nnomial_eq_multichoose_of_lt`: Unconditional below-threshold identity
  `nnomial N K i = Nat.multichoose K i` for `i < N`.
- `Papers.arxiv_2507_05719.nnomial_four_four_three`,
  `Papers.arxiv_2507_05719.nnomial_nine_six_eight`,
  `Papers.arxiv_2507_05719.sum_range_nnomial_four_four`: Concrete evaluations
  `nnomial 4 4 3 = 20`, `nnomial 9 6 8 = 1287`, and `∑ i ∈ Finset.range 4, nnomial 4 4 i = 35`.

## Source correspondence

Formalizes Theorem `\label{BelowThm}` of Section `\label{BoltzmannEneSec}` and concrete physics
evaluations from Bart Jacobs, *"Discrete Boltzmann distributions via multisets and their
coefficients"*, `arXiv:2507.05719` (`boltzmann-coefficients.tex`):

- `\label{BelowThm}` item `\label{BelowThmSum}`:
  `Papers.arxiv_2507_05719.mul_sum_range_nnomial_eq`,
  `Papers.arxiv_2507_05719.sum_range_nnomial_eq_multichoose`,
  `Papers.arxiv_2507_05719.sum_range_nnomial_eq_div`.
- `\label{BelowThm}` item `\label{BelowThmNomial}`:
  `Papers.arxiv_2507_05719.nnomial_eq_multichoose`,
  `Papers.arxiv_2507_05719.nnomial_eq_multichoose_of_lt`.
- Example `\label{PhysicsMltEx}` and Appendix (`Table BD-1`):
  `Papers.arxiv_2507_05719.nnomial_four_four_three`,
  `Papers.arxiv_2507_05719.nnomial_nine_six_eight`.

## Formalization Notes

Both items of `\label{BelowThm}` are exact as stated. In the paper's proof of item
`\label{BelowThmSum}`, the `K = 1` base-case sum is printed as `0 \le i \le n` rather than
`0 \le i < n`, and the inductive step prints `\sum_{1 \le i < n} \bibinom{K+1}{i}` with lower
bound `1 \le i` rather than `0 \le i`; in item `\label{BelowThmNomial}`, the factorial expansion
writes `(i - 1)!` without separating the `i = 0` boundary case. None of these proof typos affect
the theorem statements.
-/

public section

namespace Papers.arxiv_2507_05719

private lemma multichoose_succ_symm (a b : ℕ) :
    Nat.multichoose (a + 1) b = Nat.multichoose (b + 1) a := by
  rw [Nat.multichoose_eq, Nat.multichoose_eq]
  have h1 : a + 1 + b - 1 = a + b := by omega
  have h2 : b + 1 + a - 1 = a + b := by omega
  rw [h1, h2]
  exact Nat.choose_symm_add.symm

/-! ### Below-threshold partial sums -/

/-- Direct `ℕ` below-threshold partial-sum identity: for `1 ≤ N`, `1 ≤ K`, and `n ≤ N`,
`∑ i ∈ Finset.range n, nnomial N K i = Nat.multichoose n K`. -/
theorem sum_range_nnomial_eq_multichoose {N K n : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (hn : n ≤ N) :
    ∑ i ∈ Finset.range n, nnomial N K i = Nat.multichoose n K := by
  obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le' hN
  obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le' hK
  clear hN hK
  induction K' generalizing n with
  | zero =>
    have hterm : ∀ i ∈ Finset.range n, nnomial (N' + 1) 1 i = 1 := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [nnomial_one_mid]
      simp [show i < N' + 1 by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      Nat.multichoose_one_right]
  | succ K' ih =>
    have hstep : ∀ i ∈ Finset.range n,
        nnomial (N' + 1) (K' + 2) i = Nat.multichoose (K' + 2) i := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [nnomial_succ, Nat.min_eq_right (by omega : i + 1 ≤ N' + 1)]
      have hrefl :
          ∑ j ∈ Finset.range (i + 1), nnomial (N' + 1) (K' + 1) (i - j) =
            ∑ j ∈ Finset.range (i + 1), nnomial (N' + 1) (K' + 1) j := by
        simpa [Nat.add_sub_cancel] using
          Finset.sum_range_reflect (fun j ↦ nnomial (N' + 1) (K' + 1) j) (i + 1)
      rw [hrefl, ih (by omega : i + 1 ≤ N' + 1)]
      exact multichoose_succ_symm i (K' + 1)
    rw [Finset.sum_congr rfl hstep]
    cases n with
    | zero => simp
    | succ n =>
      exact sum_range_multichoose_eq (by omega) (by omega)

/-- Product form of the below-threshold partial-sum identity: for `1 ≤ N`, `1 ≤ K`, and `n ≤ N`,
`K * ∑ i ∈ Finset.range n, nnomial N K i = n * Nat.multichoose K n`. -/
theorem mul_sum_range_nnomial_eq {N K n : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (hn : n ≤ N) :
    K * ∑ i ∈ Finset.range n, nnomial N K i = n * Nat.multichoose K n := by
  rw [sum_range_nnomial_eq_multichoose hN hK hn, mul_multichoose_comm]

/-- Below-threshold partial-sum identity over any characteristic-zero field `α`: for `1 ≤ N`,
`1 ≤ K`, and `n ≤ N`,
`∑ i ∈ Finset.range n, (nnomial N K i : α) = (n : α) / (K : α) * (Nat.multichoose K n : α)`. -/
theorem sum_range_nnomial_eq_div {α : Type*} [Field α] [CharZero α] {N K n : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hn : n ≤ N) :
    ∑ i ∈ Finset.range n, (nnomial N K i : α) =
      (n : α) / (K : α) * (Nat.multichoose K n : α) := by
  have hmul :
      (K : α) * ∑ i ∈ Finset.range n, (nnomial N K i : α) =
        (n : α) * (Nat.multichoose K n : α) := by
    rw [← Nat.cast_sum]
    exact_mod_cast mul_sum_range_nnomial_eq hN hK hn
  have hK_ne : (K : α) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    ∑ i ∈ Finset.range n, (nnomial N K i : α)
        = ((K : α) * ∑ i ∈ Finset.range n, (nnomial N K i : α)) / (K : α) := by
          rw [mul_div_cancel_left₀ _ hK_ne]
    _ = (n : α) * (Nat.multichoose K n : α) / (K : α) := by rw [hmul]
    _ = (n : α) / (K : α) * (Nat.multichoose K n : α) := by rw [div_mul_eq_mul_div₀]

/-! ### Below-threshold multichoose identity -/

/-- Below-threshold $N$-nomial identity: for `1 ≤ N`, `1 ≤ K`, and `i < N`,
`nnomial N K i = Nat.multichoose K i`. -/
theorem nnomial_eq_multichoose {N K i : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (hi : i < N) :
    nnomial N K i = Nat.multichoose K i := by
  obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le' hK
  have h1 := sum_range_nnomial_eq_multichoose hN (by omega : 1 ≤ K' + 1) (by omega : i + 1 ≤ N)
  have h2 := sum_range_nnomial_eq_multichoose hN (by omega : 1 ≤ K' + 1) (by omega : i ≤ N)
  rw [Finset.sum_range_succ, h2] at h1
  rw [Nat.multichoose_succ_succ, multichoose_succ_symm i K'] at h1
  omega

/-- For all `N K i : ℕ` with `i < N`, the $N$-nomial coefficient equals the multichoose
coefficient: `nnomial N K i = Nat.multichoose K i`. -/
theorem nnomial_eq_multichoose_of_lt {N K i : ℕ} (hi : i < N) :
    nnomial N K i = Nat.multichoose K i := by
  cases K with
  | zero =>
    rw [nnomial_zero_mid]
    cases i <;> simp
  | succ K =>
    exact nnomial_eq_multichoose (by omega) (by omega) hi

/-! ### Concrete verification checks -/

/-- Concrete evaluation of the quadrinomial coefficient `nnomial 4 4 3 = 20`. -/
theorem nnomial_four_four_three : nnomial 4 4 3 = 20 := by
  rw [nnomial_eq_multichoose (by omega) (by omega) (by omega), Nat.multichoose_eq]
  decide

/-- Concrete evaluation of the $9$-nomial coefficient `nnomial 9 6 8 = 1287`. -/
theorem nnomial_nine_six_eight : nnomial 9 6 8 = 1287 := by
  rw [nnomial_eq_multichoose (by omega) (by omega) (by omega), Nat.multichoose_eq]
  decide

/-- Concrete evaluation of the partial sum `∑ i ∈ Finset.range 4, nnomial 4 4 i = 35`. -/
theorem sum_range_nnomial_four_four : ∑ i ∈ Finset.range 4, nnomial 4 4 i = 35 := by
  rw [sum_range_nnomial_eq_multichoose (by omega) (by omega) (by omega), Nat.multichoose_eq]
  decide

end Papers.arxiv_2507_05719
