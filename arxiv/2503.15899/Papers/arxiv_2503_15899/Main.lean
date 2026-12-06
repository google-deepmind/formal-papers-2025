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
public import Papers.arxiv_2503_15899.LargeK
public import Papers.arxiv_2503_15899.SmallK
public import Papers.arxiv_2503_15899.SmallN

/-!
# Minimum Concentration Probability for the Binomial Distribution (Theorem 1.1)

Main theorem of *A note on the binomial distribution motivated by Chvátal's theorem and
Tomasewski's theorem* (`arXiv:2503.15899`), establishing that for every positive integer `n ≥ 1`,
as `k` ranges over `{0, 1, ..., n}`, the one-standard-deviation concentration probability
`f_n(k) = P(|B(n, k/n) - k| ≤ √Var(B(n, k/n)))` attains its minimum at `k = 1` and `k = n - 1`,
with minimum value `1` for `n = 1` and `((n - 1) / n) ^ (n - 1)` for all `n ≥ 1`.

## Main declarations

* `Papers.arxiv_2503_15899.stdDevProb_one_le`: pointwise lower bound `f_n(1) ≤ f_n(k)` for all
  `1 ≤ n` and `k ≤ n`.
* `Papers.arxiv_2503_15899.stdDevProb_sub_one_le`: pointwise lower bound `f_n(n - 1) ≤ f_n(k)` for
  all `1 ≤ n` and `k ≤ n`.
* `Papers.arxiv_2503_15899.min_stdDevProb_eq_stdDevProb_one`,
  `Papers.arxiv_2503_15899.min_stdDevProb_eq_stdDevProb_sub_one`,
  `Papers.arxiv_2503_15899.min_stdDevProb_eq_closed_form`,
  `Papers.arxiv_2503_15899.min_stdDevProb_eq_piecewise`: exact `Finset.inf'` minimum
  identities of **Theorem 1.1**.

## Source correspondence

Corresponds to `main.tex`, Section 1, Theorem 1.1
(`\label{main-thm}`, lines 88–98), proved by combining Subsections 2.1–2.4 (`stdDevProb_symm`,
`stdDevProb_one_le_of_forty_le_of_ten_le`, `stdDevProb_one_le_of_forty_le_of_lt_ten`, and
`stdDevProb_one_le_of_lt_forty`).

## Formalization Notes

See `README.md#formalization-notes` for two minor numerical/index discrepancies in
`main.tex` (`f_{40}(1) = (39/40)^{39} \approx 0.37255` vs.
`0.36323244` at line 188, and the upper summation limit `9` vs. `11` in eq. `(2.15)` / line 335),
both with compiling Lean 4 counterexamples and repaired bounds.
-/

public section

namespace Papers.arxiv_2503_15899

/-- Pointwise lower bound `f_n(1) ≤ f_n(k)` for every `1 ≤ n` and every `k ∈ {0, ..., n}`,
combining Subsections 2.1–2.4. -/
theorem stdDevProb_one_le {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    stdDevProb n 1 hn ≤ stdDevProb n k hk := by
  by_cases hn40 : n < 40
  · exact stdDevProb_one_le_of_lt_forty hn hn40 hk
  · have hn_ge40 : 40 ≤ n := Nat.not_lt.mp hn40
    by_cases hk10 : k < 10
    · exact stdDevProb_one_le_of_forty_le_of_lt_ten hn_ge40 hk10
    · have hk_ge10 : 10 ≤ k := Nat.not_lt.mp hk10
      by_cases hkhalf : 2 * k ≤ n
      · exact stdDevProb_one_le_of_forty_le_of_ten_le hn_ge40 hk_ge10 hkhalf
      · have hsub_le : n - k ≤ n := Nat.sub_le n k
        rw [← stdDevProb_symm hn hk]
        by_cases hsub10 : n - k < 10
        · exact stdDevProb_one_le_of_forty_le_of_lt_ten hn_ge40 hsub10
        · have hsub_ge10 : 10 ≤ n - k := Nat.not_lt.mp hsub10
          have hsub_half : 2 * (n - k) ≤ n := by omega
          exact stdDevProb_one_le_of_forty_le_of_ten_le hn_ge40 hsub_ge10 hsub_half

/-- Pointwise lower bound `f_n(n - 1) ≤ f_n(k)` for every `1 ≤ n` and every `k ∈ {0, ..., n}`. -/
theorem stdDevProb_sub_one_le {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    stdDevProb n (n - 1) (Nat.sub_le n 1) ≤ stdDevProb n k hk := by
  rw [stdDevProb_sub_one hn]
  exact stdDevProb_one_le hn hk

/-- Nonemptiness of the subtype `{k // k ∈ Finset.Iic n}` for `Finset.inf'`. -/
theorem attach_Iic_nonempty (n : ℕ) : (Finset.Iic n).attach.Nonempty :=
  ⟨⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩, Finset.mem_attach _ _⟩

/-- **Theorem 1.1** (`\label{main-thm}`, first equality): for every `n ≥ 1`, the minimum of
`f_n(k)` over `k ∈ {0, 1, ..., n}` equals `f_n(1)`. -/
theorem min_stdDevProb_eq_stdDevProb_one {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Iic n).attach.inf' (attach_Iic_nonempty n)
        (fun k ↦ stdDevProb n k.1 (Finset.mem_Iic.mp k.2)) =
      stdDevProb n 1 hn := by
  refine le_antisymm ?_ ?_
  · exact Finset.inf'_le
      (f := fun k : {x // x ∈ Finset.Iic n} ↦ stdDevProb n k.1 (Finset.mem_Iic.mp k.2))
      (Finset.mem_attach _ ⟨1, Finset.mem_Iic.mpr hn⟩)
  · refine (Finset.le_inf'_iff (attach_Iic_nonempty n) _).mpr fun k _ ↦ ?_
    exact stdDevProb_one_le hn (Finset.mem_Iic.mp k.2)

/-- **Theorem 1.1** (`\label{main-thm}`, second equality): for every `n ≥ 1`, the minimum of
`f_n(k)` over `k ∈ {0, 1, ..., n}` equals `f_n(n - 1)`. -/
theorem min_stdDevProb_eq_stdDevProb_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Iic n).attach.inf' (attach_Iic_nonempty n)
        (fun k ↦ stdDevProb n k.1 (Finset.mem_Iic.mp k.2)) =
      stdDevProb n (n - 1) (Nat.sub_le n 1) := by
  rw [min_stdDevProb_eq_stdDevProb_one hn, stdDevProb_sub_one hn]

/-- **Theorem 1.1** (`\label{main-thm}`, closed-form minimum): for every `n ≥ 1`,
`min_{k=0,...,n} f_n(k) = ((n - 1) / n) ^ (n - 1)`. -/
theorem min_stdDevProb_eq_closed_form {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Iic n).attach.inf' (attach_Iic_nonempty n)
        (fun k ↦ stdDevProb n k.1 (Finset.mem_Iic.mp k.2)) =
      (((n : ℝ) - 1) / (n : ℝ)) ^ (n - 1) := by
  rw [min_stdDevProb_eq_stdDevProb_one hn, stdDevProb_one hn]

/-- **Theorem 1.1** (`\label{main-thm}`, piecewise minimum): for every `n ≥ 1`,
`min_{k=0,...,n} f_n(k)` equals `1` if `n = 1`, and `((n - 1) / n) ^ (n - 1)` for all `n ≥ 1`. -/
theorem min_stdDevProb_eq_piecewise {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Iic n).attach.inf' (attach_Iic_nonempty n)
        (fun k ↦ stdDevProb n k.1 (Finset.mem_Iic.mp k.2)) =
      if n = 1 then (1 : ℝ) else (((n : ℝ) - 1) / (n : ℝ)) ^ (n - 1) := by
  rw [min_stdDevProb_eq_closed_form hn]
  split_ifs with hn1
  · subst hn1; norm_num
  · rfl

end Papers.arxiv_2503_15899
