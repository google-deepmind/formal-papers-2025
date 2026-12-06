module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng-Yan Guo, Ze-Chun Hu, Run-Yu Wang, "A
   note on the binomial distribution motivated by Chvátal's theorem and Tomasewski's theorem",
   arXiv:2503.15899, https://arxiv.org/abs/2503.15899v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15899.Defs

/-!
# Minimum of `stdDevProb` for Small Sample Sizes (`n < 40`)

Formalization of Subsection 2.4 of *A note on the binomial distribution motivated by Chvátal's
theorem and Tomasewski's theorem* (`arXiv:2503.15899`), establishing that for every `1 ≤ n < 40`
and `k ∈ {0, ..., n}`, the one-standard-deviation concentration probability `f_n(k)` attains its
minimum at `k = 1` and `k = n - 1`.

## Main declarations

* `Papers.arxiv_2503_15899.natScaledProb_symm`: reflection symmetry
  `natScaledProb n (n - k) = natScaledProb n k` for `k ≤ n`.
* `Papers.arxiv_2503_15899.natScaledProb_one_le_of_lt_forty_of_le_half`: kernel-verified
  inequality `natScaledProb n 1 ≤ natScaledProb n k` for `1 ≤ n < 40` and `1 ≤ k ≤ n / 2`.
* `Papers.arxiv_2503_15899.stdDevProb_one_le_of_lt_forty`: main Subsection 2.4 bound
  `stdDevProb n 1 hn1 ≤ stdDevProb n k hk` for all `1 ≤ n < 40` and `k ≤ n`.

## Source correspondence

Corresponds to `main.tex`, Subsection 2.4 (lines 345–496):
* Case `n = 1, 2`, direct numerical evaluation for `n = 39` (`k = 1, ..., 19`), and Tables 1–2
  (`n = 3, ..., 38`, `k = 1, ..., ⌊n / 2⌋`), combined with Proposition 2.1 (`stdDevProb_symm`)
  and `f_n(0) = f_n(n) = 1` (`stdDevProb_zero`, `stdDevProb_le_one`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_15899

private def scaledNumerator (n k : ℕ) : ℕ :=
  ∑ j ∈ Finset.Iic n,
    if n * (j - k) ^ 2 + n * (k - j) ^ 2 ≤ k * (n - k) then
      n.choose j * k ^ j * (n - k) ^ (n - j)
    else 0

private lemma stdDevProb_eq_scaledNumerator_div {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    stdDevProb n k hk = (scaledNumerator n k : ℝ) / (n : ℝ) ^ n := by
  rw [stdDevProb_eq_sum hn hk, scaledNumerator]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Finset.mem_Iic.mp hj
  split_ifs with h
  · simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hk]
    have h1 : (1 : ℝ) - (k : ℝ) / (n : ℝ) = ((n : ℝ) - (k : ℝ)) / (n : ℝ) := by
      field_simp [hn_ne]
    rw [h1, div_pow, div_pow]
    have hmul :
        (n.choose j : ℝ) * ((k : ℝ) ^ j / (n : ℝ) ^ j) *
            (((n : ℝ) - (k : ℝ)) ^ (n - j) / (n : ℝ) ^ (n - j)) =
          (n.choose j : ℝ) * (k : ℝ) ^ j * ((n : ℝ) - (k : ℝ)) ^ (n - j) /
            ((n : ℝ) ^ j * (n : ℝ) ^ (n - j)) := by ring
    rw [hmul, ← pow_add, Nat.add_sub_of_le hjn]
  · simp

private lemma natScaledProb_eq_scaledNumerator {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    natScaledProb n k = scaledNumerator n k := by
  have h1 := stdDevProb_eq_natScaledProb_div hn hk
  rw [stdDevProb_eq_scaledNumerator_div hn hk] at h1
  have hpow_ne : ((n : ℝ) ^ n) ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))
  have hmul : (natScaledProb n k : ℝ) * (n : ℝ) ^ n = (scaledNumerator n k : ℝ) * (n : ℝ) ^ n :=
    (div_eq_div_iff hpow_ne hpow_ne).mp h1.symm
  exact Nat.cast_injective (mul_right_cancel₀ hpow_ne hmul)

private lemma scaledNumerator_symm {n k : ℕ} (hk : k ≤ n) :
    scaledNumerator n (n - k) = scaledNumerator n k := by
  unfold scaledNumerator
  refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_Iic.mpr (Nat.sub_le n j)
  · intro j₁ hj₁ j₂ hj₂ h
    have h1 := Finset.mem_Iic.mp hj₁
    have h2 := Finset.mem_Iic.mp hj₂
    omega
  · intro m hm
    have hmn := Finset.mem_Iic.mp hm
    exact ⟨n - m, Finset.mem_Iic.mpr (Nat.sub_le n m), by omega⟩
  · intro j hj
    have hjn := Finset.mem_Iic.mp hj
    have hsub_k : n - (n - k) = k := Nat.sub_sub_self hk
    have hsub_j : n - (n - j) = j := Nat.sub_sub_self hjn
    have hcond :
        (n * ((n - j) - k) ^ 2 + n * (k - (n - j)) ^ 2 ≤ k * (n - k)) ↔
          (n * (j - (n - k)) ^ 2 + n * ((n - k) - j) ^ 2 ≤ (n - k) * (n - (n - k))) := by
      have h1 : (n - j) - k = (n - k) - j := by omega
      have h2 : k - (n - j) = j - (n - k) := by omega
      rw [h1, h2, hsub_k, add_comm (n * ((n - k) - j) ^ 2), mul_comm k (n - k)]
    simp only [hcond]
    split_ifs with h
    · rw [Nat.choose_symm hjn, hsub_j, hsub_k]
      ring
    · rfl

/-- Exact integer reflection symmetry `n ^ n * f_n(n - k) = n ^ n * f_n(k)` for `k ≤ n`. -/
theorem natScaledProb_symm {n k : ℕ} (hk : k ≤ n) :
    natScaledProb n (n - k) = natScaledProb n k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    rfl
  · rw [natScaledProb_eq_scaledNumerator hn (Nat.sub_le n k),
      natScaledProb_eq_scaledNumerator hn hk, scaledNumerator_symm hk]

private lemma scaledNumerator_one_le_block1 :
    ∀ n ∈ Finset.Icc 1 15, ∀ k ∈ Finset.Icc 1 (n / 2),
      scaledNumerator n 1 ≤ scaledNumerator n k := by
  decide

private lemma scaledNumerator_one_le_block2 :
    ∀ n ∈ Finset.Icc 16 25, ∀ k ∈ Finset.Icc 1 (n / 2),
      scaledNumerator n 1 ≤ scaledNumerator n k := by
  decide

private lemma scaledNumerator_one_le_block3 :
    ∀ n ∈ Finset.Icc 26 33, ∀ k ∈ Finset.Icc 1 (n / 2),
      scaledNumerator n 1 ≤ scaledNumerator n k := by
  decide

private lemma scaledNumerator_one_le_block4 :
    ∀ n ∈ Finset.Icc 34 39, ∀ k ∈ Finset.Icc 1 (n / 2),
      scaledNumerator n 1 ≤ scaledNumerator n k := by
  decide

/-- For `1 ≤ n < 40` and `1 ≤ k ≤ ⌊n / 2⌋`, the scaled numerator `n ^ n * f_n(k)` is
minimized at `k = 1` (Tables 1–2 and `n = 39` evaluation in Subsection 2.4). -/
theorem natScaledProb_one_le_of_lt_forty_of_le_half {n k : ℕ}
    (hn1 : 1 ≤ n) (hn40 : n < 40) (hk1 : 1 ≤ k) (hkhalf : k ≤ n / 2) :
    natScaledProb n 1 ≤ natScaledProb n k := by
  rw [natScaledProb_eq_scaledNumerator hn1 hn1,
    natScaledProb_eq_scaledNumerator hn1 (by omega)]
  have hk_mem : k ∈ Finset.Icc 1 (n / 2) := Finset.mem_Icc.mpr ⟨hk1, hkhalf⟩
  by_cases h15 : n ≤ 15
  · exact scaledNumerator_one_le_block1 n (Finset.mem_Icc.mpr ⟨hn1, h15⟩) k hk_mem
  · by_cases h25 : n ≤ 25
    · exact scaledNumerator_one_le_block2 n (Finset.mem_Icc.mpr ⟨by omega, h25⟩) k hk_mem
    · by_cases h33 : n ≤ 33
      · exact scaledNumerator_one_le_block3 n (Finset.mem_Icc.mpr ⟨by omega, h33⟩) k hk_mem
      · exact scaledNumerator_one_le_block4 n (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) k hk_mem

/-- For `1 ≤ n < 40` and `1 ≤ k ≤ ⌊n / 2⌋`, `f_n(1) ≤ f_n(k)`. -/
theorem stdDevProb_one_le_of_lt_forty_of_le_half {n k : ℕ}
    (hn1 : 1 ≤ n) (hn40 : n < 40) (hk1 : 1 ≤ k) (hkhalf : k ≤ n / 2) :
    stdDevProb n 1 hn1 ≤ stdDevProb n k (by omega) := by
  rw [stdDevProb_eq_natScaledProb_div hn1 hn1,
    stdDevProb_eq_natScaledProb_div hn1 (by omega)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact Nat.cast_le.mpr (natScaledProb_one_le_of_lt_forty_of_le_half hn1 hn40 hk1 hkhalf)

/-- **Subsection 2.4** (`main.tex`, lines 345–496):
for every `1 ≤ n < 40` and every `k ∈ {0, ..., n}`, `f_n(1) ≤ f_n(k)`. -/
theorem stdDevProb_one_le_of_lt_forty {n k : ℕ}
    (hn1 : 1 ≤ n) (hn40 : n < 40) (hk : k ≤ n) :
    stdDevProb n 1 hn1 ≤ stdDevProb n k hk := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [stdDevProb_zero hn1]
    exact stdDevProb_le_one n 1 hn1
  · rcases eq_or_lt_of_le hk with hkn_eq | hkn
    · subst k
      rw [stdDevProb_self hn1]
      exact stdDevProb_le_one n 1 hn1
    · rcases le_or_gt k (n / 2) with hkhalf | hgt
      · exact stdDevProb_one_le_of_lt_forty_of_le_half hn1 hn40 hk1 hkhalf
      · have hsub1 : 1 ≤ n - k := by omega
        have hsub_half : n - k ≤ n / 2 := Nat.sub_le_iff_le_add.mpr (by omega)
        rw [← stdDevProb_symm hn1 hk]
        exact stdDevProb_one_le_of_lt_forty_of_le_half hn1 hn40 hsub1 hsub_half

/-- For every `1 ≤ n < 40` and `k ∈ {0, ..., n}`, `f_n(n - 1) ≤ f_n(k)`. -/
theorem stdDevProb_sub_one_le_of_lt_forty {n k : ℕ}
    (hn1 : 1 ≤ n) (hn40 : n < 40) (hk : k ≤ n) :
    stdDevProb n (n - 1) (Nat.sub_le n 1) ≤ stdDevProb n k hk := by
  rw [stdDevProb_sub_one hn1]
  exact stdDevProb_one_le_of_lt_forty hn1 hn40 hk

end Papers.arxiv_2503_15899
