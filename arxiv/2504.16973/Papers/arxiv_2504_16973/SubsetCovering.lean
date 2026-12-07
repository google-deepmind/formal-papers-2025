module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jozsef Solymosi, "On the Turán number of the $G_{3\times 3}$ in linear hypergraphs",
arXiv:2504.16973v3, https://arxiv.org/abs/2504.16973. Original paper copyright (c) 2025 Jozsef
Solymosi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Subset-Covering Double Counting and Section 2 Covering Bound

Formalization of the probabilistic ratio optimization and the Section 2 subset-covering lemma from
József Solymosi, *On the Turán number of the $G_{3\times 3}$ in linear hypergraphs*
(`arXiv:2504.16973v3`):

1. **Random-subset density optimization**: maximization of `(2 * p - p^2) / (4 * (1 + p)^2)` at
   `p = 1/2` (`probabilistic_ratio_le_one_twelfth`, `probabilistic_ratio_eq_one_twelfth_iff`).
2. **Subset-covering double counting**: `coveringCount H S`, exact binomial identity
   `choose_mul_sub_eq_mul_choose_sub_two`, double-counting identity
   `sum_coveringCount_powersetCard`, uniform expectation identity `expected_coveringCount_eq`,
   averaging lower bounds (`exists_subset_coveringCount_ge_mul`,
   `exists_subset_coveringCount_mul_ge`, `exists_subset_coveringCount_ge_real`), and Johnson-graph
   intermediate-value sandwich (`exists_subset_coveringCount_between`).
3. **Section 2 Covering Lemma & exact density formulas**: `covering_lemma`, exact even and odd
   densities (`coveringExpectationDensity_even`, `coveringExpectationDensity_odd`), uniform `O(1/N)`
   deficit bounds (`coveringExpectationDensity_error_bounds`), positive `N = 4` witness, and `N = 9`
   error-term discrepancy witness.

## Main declarations

All declarations live in `namespace Papers.arxiv_2504_16973`:

- `probabilistic_ratio_le_one_twelfth`, `probabilistic_ratio_eq_one_twelfth_iff`
- `coveringCount`, `coveringCount_def`, `coveringCount_empty_left`, `coveringCount_empty_right`,
  `coveringCount_le_card`
- `choose_mul_sub_eq_mul_choose_sub_two`, `sum_coveringCount_powersetCard`,
  `expected_coveringCount_eq`, `exists_subset_coveringCount_ge_mul`,
  `exists_subset_coveringCount_mul_ge`, `exists_subset_coveringCount_ge_real`,
  `exists_subset_coveringCount_between`
- `coveringExpectationDensity_even`, `coveringExpectationDensity_odd`,
  `coveringExpectationDensity_error_bounds`, `covering_lemma`, `covering_lemma_exact`,
  `covering_lemma_fin_four_witness`, `covering_lemma_error_nine_gt`

## Source correspondence

- `main.tex` (Section 2, lines 133--189):
  - Probabilistic ratio `(2p - p^2) / (4(1+p)^2) ≤ 1/12` (lines 133--137):
    `probabilistic_ratio_le_one_twelfth`, `probabilistic_ratio_eq_one_twelfth_iff`.
  - Section 2 Lemma (lines 141--189): `coveringCount`, `choose_mul_sub_eq_mul_choose_sub_two`,
    `sum_coveringCount_powersetCard`, `expected_coveringCount_eq`,
    `exists_subset_coveringCount_ge_mul`, `covering_lemma`, `covering_lemma_exact`,
    `coveringExpectationDensity_even`, `coveringExpectationDensity_odd`,
    `coveringExpectationDensity_error_bounds`.

## Formalization Notes

- In Section 2 (`main.tex`, lines 180--187), the proof writes
  $\lceil (2kN - k^2 - k)/4 \rceil / (N + k)^2 = 1/12 - \delta_N$ with
  $\delta_N = (\lceil (2kN - k^2 - k)/4 \rceil - (2kN - k^2 - k)/4) / (N + k)^2 \le 4/(9N^2)$.
  For $k = \lfloor N/2 \rfloor$, the actual deficit $1/12 - (2kN - k^2 - k)/(4(N+k)^2)$ is
  $\Theta(1/N)$ (`1/(18N)` for even `N`, `1/(6(3N - 1))` for odd `N`, bounded uniformly by
  `1/(12N)`; see `coveringExpectationDensity_even`, `coveringExpectationDensity_odd`,
  `coveringExpectationDensity_error_bounds`, and `covering_lemma_error_nine_gt`).
- Minor typo in `main.tex`, line 144: "$S \subset H$" stands for "$S \subset [N]$" (line 150).
-/

public section

namespace Papers.arxiv_2504_16973

open Finset

/-! ### Probabilistic density ratio optimization -/

section ProbabilisticRatio

/-- For every `p ≠ -1`, the random-subset density ratio `(2p - p^2) / (4(1 + p)^2)` is bounded
above by `1 / 12` (`main.tex`, lines 134--137). -/
theorem probabilistic_ratio_le_one_twelfth {p : ℝ} (hp : 1 + p ≠ 0) :
    (2 * p - p ^ 2) / (4 * (1 + p) ^ 2) ≤ 1 / 12 := by
  have hden : 0 < 12 * (1 + p) ^ 2 := by positivity
  have hid : 1 / 12 - (2 * p - p ^ 2) / (4 * (1 + p) ^ 2) =
      (2 * p - 1) ^ 2 / (12 * (1 + p) ^ 2) := by
    field_simp; ring
  have hnn : 0 ≤ (2 * p - 1) ^ 2 / (12 * (1 + p) ^ 2) := by positivity
  linarith

/-- For `1 + p ≠ 0`, the random-subset density ratio `(2p - p^2) / (4(1 + p)^2)` attains `1 / 12`
if and only if `p = 1 / 2` (`main.tex`, line 137). -/
theorem probabilistic_ratio_eq_one_twelfth_iff {p : ℝ} (hp : 1 + p ≠ 0) :
    (2 * p - p ^ 2) / (4 * (1 + p) ^ 2) = 1 / 12 ↔ p = 1 / 2 := by
  have hden : 12 * (1 + p) ^ 2 ≠ 0 := by positivity
  have hid : 1 / 12 - (2 * p - p ^ 2) / (4 * (1 + p) ^ 2) =
      (2 * p - 1) ^ 2 / (12 * (1 + p) ^ 2) := by
    field_simp; ring
  constructor
  · intro heq
    have h0 : (2 * p - 1) ^ 2 / (12 * (1 + p) ^ 2) = 0 := by linarith
    have hsq : (2 * p - 1) ^ 2 = 0 := (div_eq_zero_iff.mp h0).resolve_right hden
    linarith [sq_eq_zero_iff.mp hsq]
  · rintro rfl; norm_num

end ProbabilisticRatio

/-! ### Subset-covering counting, binomial identity, and Section 2 covering lemma -/

section SubsetCovering

/-- Number of pairs `e ∈ H` that intersect `S` nonemptily (`|G(S)|` in Section 2). -/
def coveringCount {α : Type*} [DecidableEq α]
    (H : Finset (Finset α)) (S : Finset α) : ℕ :=
  #(H.filter fun e ↦ (S ∩ e).Nonempty)

/-- Definitional unfolding of `coveringCount`. -/
lemma coveringCount_def {α : Type*} [DecidableEq α]
    (H : Finset (Finset α)) (S : Finset α) :
    coveringCount H S = #(H.filter fun e ↦ (S ∩ e).Nonempty) := by rfl

/-- Covering count of an empty family is `0`. -/
@[simp, grind =]
theorem coveringCount_empty_left {α : Type*} [DecidableEq α] (S : Finset α) :
    coveringCount ∅ S = 0 := by simp [coveringCount_def]

/-- Covering count with an empty set `∅` is `0`. -/
@[simp, grind =]
theorem coveringCount_empty_right {α : Type*} [DecidableEq α]
    (H : Finset (Finset α)) : coveringCount H ∅ = 0 := by simp [coveringCount_def]

/-- Covering count never exceeds `#H`. -/
theorem coveringCount_le_card {α : Type*} [DecidableEq α]
    (H : Finset (Finset α)) (S : Finset α) : coveringCount H S ≤ #H := by
  rw [coveringCount_def]; exact card_filter_le _ _

private lemma choose_sub_two_mul_eq_mul_choose (N k : ℕ) :
    (N - 2).choose k * (N * (N - 1)) = N.choose k * ((N - k) * (N - k - 1)) := by
  rcases Nat.lt_or_ge N 2 with hN | hN
  · interval_cases N
    · simp
    · cases k <;> simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
    have h1 := Nat.choose_mul_succ_eq m k
    have h2 := Nat.choose_mul_succ_eq (m + 1) k
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - k - 1 = m + 1 - k by omega]
    calc m.choose k * ((m + 2) * (m + 1)) = (m.choose k * (m + 1)) * (m + 2) := by ring
      _ = ((m + 1).choose k * (m + 1 - k)) * (m + 2) := by rw [h1]
      _ = ((m + 1).choose k * (m + 2)) * (m + 1 - k) := by ring
      _ = ((m + 2).choose k * (m + 2 - k)) * (m + 1 - k) := by rw [h2]
      _ = (m + 2).choose k * ((m + 2 - k) * (m + 1 - k)) := by ring

/-- Exact binomial identity relating `N.choose k - (N - 2).choose k` to `2 * k * N - k ^ 2 - k`. -/
theorem choose_mul_sub_eq_mul_choose_sub_two (N k : ℕ) :
    N.choose k * (2 * k * N - k ^ 2 - k) =
      N * (N - 1) * (N.choose k - (N - 2).choose k) := by
  rcases Nat.lt_or_ge N k with hNk | hkN
  · rw [Nat.choose_eq_zero_of_lt hNk,
      Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (Nat.sub_le N 2) hNk)]
    simp
  · rcases eq_or_lt_of_le hkN with rfl | hklt
    · rw [Nat.choose_self]
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      · rw [Nat.choose_eq_zero_of_lt (by omega : k - 2 < k), Nat.sub_zero, one_mul, mul_one,
          ← Nat.sub_add_eq (2 * k * k) (k ^ 2) k]
        zify [hkpos, show k ^ 2 + k ≤ 2 * k * k by nlinarith]; ring
    · have hle_ch : (N - 2).choose k ≤ N.choose k := Nat.choose_le_choose k (Nat.sub_le N 2)
      have hle_sq : k ^ 2 + k ≤ 2 * k * N := by nlinarith
      have hmul_id := choose_sub_two_mul_eq_mul_choose N k
      rw [← Nat.sub_add_eq (2 * k * N) (k ^ 2) k]
      zify [hle_ch, show 1 ≤ N by omega, hkN, show 1 ≤ N - k by omega, hle_sq] at hmul_id ⊢
      linear_combination hmul_id

/-- Double-counting sum of `coveringCount H S` over all `k`-element subsets `S`. -/
theorem sum_coveringCount_powersetCard {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) {H : Finset (Finset α)} (hH : H ⊆ (Finset.univ : Finset α).powersetCard 2) :
    ∑ S ∈ (Finset.univ : Finset α).powersetCard k, coveringCount H S =
      #H * ((Fintype.card α).choose k - (Fintype.card α - 2).choose k) := by
  let P := (Finset.univ : Finset α).powersetCard k
  have h1 : ∀ S ∈ P, coveringCount H S = ∑ e ∈ H, if (S ∩ e).Nonempty then 1 else 0 :=
    fun S _ ↦ by rw [coveringCount_def, ← sum_filter, ← card_eq_sum_ones]
  rw [sum_congr rfl h1, sum_comm]
  have he : ∀ e ∈ H, (∑ S ∈ P, if (S ∩ e).Nonempty then 1 else 0) =
      (Fintype.card α).choose k - (Fintype.card α - 2).choose k := fun e heH ↦ by
    have he2 : #e = 2 := (mem_powersetCard.mp (hH heH)).2
    have hsplit : #{S ∈ P | (S ∩ e).Nonempty} + #{S ∈ P | ¬ (S ∩ e).Nonempty} = #P := by
      rw [card_filter_add_card_filter_not]
    have hPcard : #P = (Fintype.card α).choose k := by rw [card_powersetCard, card_univ]
    have hdisj_eq : P.filter (fun S ↦ ¬ (S ∩ e).Nonempty) = (univ \ e).powersetCard k := by
      ext S
      simp only [P, mem_filter, mem_powersetCard, subset_univ, true_and,
        not_nonempty_iff_eq_empty, subset_sdiff, disjoint_iff_inter_eq_empty, inter_comm, and_comm]
    have hmiss : #{S ∈ P | ¬ (S ∩ e).Nonempty} = (Fintype.card α - 2).choose k := by
      rw [hdisj_eq, card_powersetCard, card_sdiff_of_subset (subset_univ e), card_univ, he2]
    rw [← sum_filter, ← card_eq_sum_ones]; omega
  rw [sum_congr rfl he, sum_const, smul_eq_mul]

/-- Exact uniform expectation identity (`main.tex`, lines 163--166): the average of
`coveringCount H S` over all `k`-element subsets `S ⊆ Fin N` (`k ≤ N`, `2 ≤ N`,
`2 * #H = N.choose 2`) equals `(2 * k * N - k^2 - k) / 4`. -/
theorem expected_coveringCount_eq {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N)
    {H : Finset (Finset (Fin N))} (hH : H ⊆ (Finset.univ : Finset (Fin N)).powersetCard 2)
    (hHcard : 2 * #H = N.choose 2) :
    (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, (coveringCount H S : ℝ)) /
        ((N.choose k : ℕ) : ℝ) =
      (2 * (k : ℝ) * (N : ℝ) - (k : ℝ) ^ 2 - (k : ℝ)) / 4 := by
  have hsum : (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, coveringCount H S) =
      #H * (N.choose k - (N - 2).choose k) := by
    simpa only [Fintype.card_fin] using sum_coveringCount_powersetCard k hH
  have hle_ch : (N - 2).choose k ≤ N.choose k := Nat.choose_le_choose k (Nat.sub_le N 2)
  have hsumR : (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, (coveringCount H S : ℝ)) =
      (#H : ℝ) * ((N.choose k : ℝ) - ((N - 2).choose k : ℝ)) := by
    have h := congrArg (Nat.cast (R := ℝ)) hsum
    rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hle_ch] at h
    exact h
  have hle_sq : k ^ 2 + k ≤ 2 * k * N := by nlinarith
  have hid : (N.choose k : ℝ) * (2 * (k : ℝ) * (N : ℝ) - (k : ℝ) ^ 2 - (k : ℝ)) =
      (N : ℝ) * ((N : ℝ) - 1) * ((N.choose k : ℝ) - ((N - 2).choose k : ℝ)) := by
    have h := congrArg (Nat.cast (R := ℝ)) (choose_mul_sub_eq_mul_choose_sub_two N k)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, ← Nat.sub_add_eq, Nat.cast_sub hle_sq,
      Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub hle_ch] at h
    push_cast at h; rw [sub_add_eq_sub_sub] at h; exact h
  have h4H : 4 * #H = N * (N - 1) := by
    have hch : 2 * N.choose 2 = N * (N - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self N))
    linarith
  have h4HR : (4 : ℝ) * (#H : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
    have h := congrArg (Nat.cast (R := ℝ)) h4H
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N)] at h
    push_cast at h; exact h
  have hch_ne : ((N.choose k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  rw [hsumR, div_eq_div_iff hch_ne (by norm_num)]
  calc (#H : ℝ) * ((N.choose k : ℝ) - ((N - 2).choose k : ℝ)) * 4
      = ((4 : ℝ) * (#H : ℝ)) * ((N.choose k : ℝ) - ((N - 2).choose k : ℝ)) := by ring
    _ = (N : ℝ) * ((N : ℝ) - 1) * ((N.choose k : ℝ) - ((N - 2).choose k : ℝ)) := by rw [h4HR]
    _ = (N.choose k : ℝ) * (2 * (k : ℝ) * (N : ℝ) - (k : ℝ) ^ 2 - (k : ℝ)) := hid.symm
    _ = (2 * (k : ℝ) * (N : ℝ) - (k : ℝ) ^ 2 - (k : ℝ)) * ((N.choose k : ℕ) : ℝ) := by ring

/-- **Double-counting pair-covering lower bound**: for any `k ≤ |α|` and graph `H` on `α`, some
`k`-element subset `S` hits at least the average fraction of pairs in `H`. -/
theorem exists_subset_coveringCount_ge_mul {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : k ≤ Fintype.card α) {H : Finset (Finset α)}
    (hH : H ⊆ (Finset.univ : Finset α).powersetCard 2) :
    ∃ S : Finset α, #S = k ∧
      #H * ((Fintype.card α).choose k - (Fintype.card α - 2).choose k) ≤
        (Fintype.card α).choose k * coveringCount H S := by
  let P := (Finset.univ : Finset α).powersetCard k
  have hPne : P.Nonempty := by
    rw [← card_pos, card_powersetCard, card_univ]; exact Nat.choose_pos hk
  obtain ⟨S, hSP, hSmax⟩ := P.exists_max_image (coveringCount H) hPne
  refine ⟨S, (mem_powersetCard.mp hSP).2, ?_⟩
  calc #H * ((Fintype.card α).choose k - (Fintype.card α - 2).choose k)
      = ∑ T ∈ P, coveringCount H T := (sum_coveringCount_powersetCard k hH).symm
    _ ≤ ∑ _T ∈ P, coveringCount H S := sum_le_sum hSmax
    _ = (Fintype.card α).choose k * coveringCount H S := by
      rw [sum_const, card_powersetCard, card_univ, smul_eq_mul]

/-- Converts a binomial lower bound into a natural-number polynomial inequality. -/
theorem nat_poly_mul_le_of_choose_mul_le {N k a b : ℕ} (hk : k ≤ N)
    (h : a * (N.choose k - (N - 2).choose k) ≤ N.choose k * b) :
    a * (2 * k * N - k ^ 2 - k) ≤ b * N * (N - 1) := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.choose_pos hk)
  calc N.choose k * (a * (2 * k * N - k ^ 2 - k))
      = N * (N - 1) * (a * (N.choose k - (N - 2).choose k)) := by
        rw [← mul_assoc, mul_comm (N.choose k), mul_assoc, choose_mul_sub_eq_mul_choose_sub_two]
        ring
    _ ≤ N * (N - 1) * (N.choose k * b) := Nat.mul_le_mul_left _ h
    _ = N.choose k * (b * N * (N - 1)) := by ring

/-- Converts a binomial upper bound into a natural-number polynomial inequality. -/
theorem nat_mul_le_poly_add_of_choose_mul_le {N k a b r : ℕ} (hk : k ≤ N)
    (h : N.choose k * b ≤ a * (N.choose k - (N - 2).choose k) + N.choose k * r) :
    b * N * (N - 1) ≤ a * (2 * k * N - k ^ 2 - k) + r * N * (N - 1) := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.choose_pos hk)
  calc N.choose k * (b * N * (N - 1)) = N * (N - 1) * (N.choose k * b) := by ring
    _ ≤ N * (N - 1) * (a * (N.choose k - (N - 2).choose k) + N.choose k * r) :=
        Nat.mul_le_mul_left _ h
    _ = N.choose k * (a * (2 * k * N - k ^ 2 - k) + r * N * (N - 1)) := by
        have hid := choose_mul_sub_eq_mul_choose_sub_two N k
        nlinarith

/-- Real cast of `nat_poly_mul_le_of_choose_mul_le`. -/
theorem cast_poly_mul_le {k q : ℕ} (hk : k ≤ q) (hq : 1 ≤ q) {a b : ℕ}
    (h : a * (2 * k * q - k ^ 2 - k) ≤ b * q * (q - 1)) :
    (a : ℝ) * (2 * (k : ℝ) * (q : ℝ) - (k : ℝ) ^ 2 - (k : ℝ)) ≤
      (b : ℝ) * ((q : ℝ) * ((q : ℝ) - 1)) := by
  have hk_sq : k ^ 2 + k ≤ 2 * k * q := by nlinarith
  have hR : ((a * (2 * k * q - k ^ 2 - k) : ℕ) : ℝ) ≤ ((b * q * (q - 1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, ← Nat.sub_add_eq,
    Nat.cast_sub hk_sq, Nat.cast_sub hq] at hR
  push_cast at hR; linarith

/-- Real cast of `nat_mul_le_poly_add_of_choose_mul_le`. -/
theorem cast_mul_le_poly_add {k q : ℕ} (hk : k ≤ q) (hq : 1 ≤ q) {a b r : ℕ}
    (h : b * q * (q - 1) ≤ a * (2 * k * q - k ^ 2 - k) + r * q * (q - 1)) :
    (b : ℝ) * ((q : ℝ) * ((q : ℝ) - 1)) ≤
      (a : ℝ) * (2 * (k : ℝ) * (q : ℝ) - (k : ℝ) ^ 2 - (k : ℝ)) +
        (r : ℝ) * (q : ℝ) * ((q : ℝ) - 1) := by
  have hk_sq : k ^ 2 + k ≤ 2 * k * q := by nlinarith
  have hR : ((b * q * (q - 1) : ℕ) : ℝ) ≤
      ((a * (2 * k * q - k ^ 2 - k) + r * q * (q - 1) : ℕ) : ℝ) := Nat.cast_le.mpr h
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    ← Nat.sub_add_eq, Nat.cast_sub hk_sq, Nat.cast_sub hq] at hR
  push_cast at hR; linarith

/-- Polynomial consequence of `exists_subset_coveringCount_ge_mul`:
`#H * (2 * k * N - k ^ 2 - k) ≤ coveringCount H S * N * (N - 1)`. -/
theorem exists_subset_coveringCount_mul_ge {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : k ≤ Fintype.card α) {H : Finset (Finset α)}
    (hH : H ⊆ (Finset.univ : Finset α).powersetCard 2) :
    ∃ S : Finset α, #S = k ∧
      #H * (2 * k * Fintype.card α - k ^ 2 - k) ≤
        coveringCount H S * Fintype.card α * (Fintype.card α - 1) := by
  obtain ⟨S, hS, hmul⟩ := exists_subset_coveringCount_ge_mul hk hH
  exact ⟨S, hS, nat_poly_mul_le_of_choose_mul_le hk hmul⟩

/-- Real-valued density consequence of `exists_subset_coveringCount_mul_ge` for `2 ≤ |α|`. -/
theorem exists_subset_coveringCount_ge_real {α : Type*} [Fintype α] [DecidableEq α]
    (hN : 2 ≤ Fintype.card α) {k : ℕ} (hk : k ≤ Fintype.card α) {H : Finset (Finset α)}
    (hH : H ⊆ (Finset.univ : Finset α).powersetCard 2) :
    ∃ S : Finset α, #S = k ∧
      (#H : ℝ) * (2 * (k : ℝ) * Fintype.card α - (k : ℝ) ^ 2 - k) /
          ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1)) ≤
        (coveringCount H S : ℝ) := by
  obtain ⟨S, hS, hnat⟩ := exists_subset_coveringCount_mul_ge hk hH
  have hden : (0 : ℝ) < (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) := by
    have hN2 : (2 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hN
    nlinarith
  exact ⟨S, hS, (div_le_iff₀ hden).mpr (cast_poly_mul_le hk (by omega) hnat)⟩

private lemma coveringCount_swap_le {α : Type*} [Fintype α] [DecidableEq α]
    {H : Finset (Finset α)} (hH : H ⊆ (Finset.univ : Finset α).powersetCard 2)
    (S : Finset α) (x y : α) :
    coveringCount H (insert y (S.erase x)) ≤ coveringCount H S + Fintype.card α := by
  have hsub : H.filter (fun e ↦ ((insert y (S.erase x)) ∩ e).Nonempty) ⊆
      H.filter (fun e ↦ (S ∩ e).Nonempty) ∪ H.filter (fun e ↦ y ∈ e) := by
    intro e he
    rcases mem_filter.mp he with ⟨heH, ⟨z, hz⟩⟩
    rcases mem_inter.mp hz with ⟨hzS', hze⟩
    rcases mem_insert.mp hzS' with rfl | hzx
    · exact mem_union_right _ (mem_filter.mpr ⟨heH, hze⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨heH, ⟨z, mem_inter.mpr ⟨erase_subset x S hzx, hze⟩⟩⟩)
  have hdeg : #(H.filter (fun e ↦ y ∈ e)) ≤ Fintype.card α := by
    have himg : H.filter (fun e ↦ y ∈ e) ⊆ (Finset.univ : Finset α).image (fun z ↦ {y, z}) := by
      intro e he
      rcases mem_filter.mp he with ⟨heH, hye⟩
      obtain ⟨z, hz⟩ := card_eq_one.mp
        (by rw [card_erase_of_mem hye, (mem_powersetCard.mp (hH heH)).2])
      exact mem_image.mpr ⟨z, mem_univ z, by rw [← insert_erase hye, hz]⟩
    exact (card_le_card himg).trans (card_image_le.trans_eq card_univ)
  rw [coveringCount_def, coveringCount_def]
  exact ((card_le_card hsub).trans (card_union_le _ _)).trans (Nat.add_le_add_left hdeg _)

/-- **Discrete intermediate-value covering bound** on the Johnson graph: some `k`-element subset
`S` achieves `coveringCount H S` at or within `|α|` above the double-counting average. -/
theorem exists_subset_coveringCount_between {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : k ≤ Fintype.card α) {H : Finset (Finset α)}
    (hH : H ⊆ (Finset.univ : Finset α).powersetCard 2) :
    ∃ S : Finset α, #S = k ∧
      #H * ((Fintype.card α).choose k - (Fintype.card α - 2).choose k) ≤
        (Fintype.card α).choose k * coveringCount H S ∧
      (Fintype.card α).choose k * coveringCount H S ≤
        #H * ((Fintype.card α).choose k - (Fintype.card α - 2).choose k) +
          (Fintype.card α).choose k * (Fintype.card α + 1) := by
  let P := (Finset.univ : Finset α).powersetCard k
  set C : ℕ := (Fintype.card α).choose k
  set M : ℕ := #H * (C - (Fintype.card α - 2).choose k)
  set T : ℕ := (M + C - 1) / C
  have hCpos : 0 < C := Nat.choose_pos hk
  have hPne : P.Nonempty := by rw [← card_pos, card_powersetCard, card_univ]; exact hCpos
  have hT_iff : ∀ x : ℕ, M ≤ C * x ↔ T ≤ x := fun x ↦ by
    dsimp only [T]
    rw [Iff.comm, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hCpos, Nat.succ_eq_add_one, add_mul,
      one_mul, mul_comm x C]; omega
  have hCT_le : C * T ≤ M + C := by dsimp only [T]; have := Nat.mul_div_le (M + C - 1) C; omega
  obtain ⟨S₁, hS₁P, hS₁min⟩ := P.exists_min_image (coveringCount H) hPne
  obtain ⟨S₂, hS₂P, hS₂max⟩ := P.exists_max_image (coveringCount H) hPne
  have hS₁_le : coveringCount H S₁ ≤ T := Nat.le_of_mul_le_mul_left (by
    calc C * coveringCount H S₁ = ∑ _S ∈ P, coveringCount H S₁ := by
          rw [sum_const, card_powersetCard, card_univ, smul_eq_mul]
      _ ≤ ∑ S ∈ P, coveringCount H S := sum_le_sum hS₁min
      _ = M := sum_coveringCount_powersetCard k hH
      _ ≤ C * T := (hT_iff T).mpr le_rfl) hCpos
  have hS₂_ge : T ≤ coveringCount H S₂ := (hT_iff _).mp (by
    calc M = ∑ S ∈ P, coveringCount H S := (sum_coveringCount_powersetCard k hH).symm
      _ ≤ ∑ _S ∈ P, coveringCount H S₂ := sum_le_sum hS₂max
      _ = C * coveringCount H S₂ := by rw [sum_const, card_powersetCard, card_univ, smul_eq_mul])
  have hivt : ∀ d : ℕ, ∀ A B : Finset α, A ∈ P → B ∈ P → #(B \ A) = d →
      coveringCount H A ≤ T → T ≤ coveringCount H B →
      ∃ S ∈ P, T ≤ coveringCount H S ∧ coveringCount H S ≤ T + Fintype.card α := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro A B hAP hBP hd hAT hTB
      rcases le_or_gt T (coveringCount H A) with hTA | hATlt
      · exact ⟨A, hAP, hTA, hAT.trans (Nat.le_add_right _ _)⟩
      · have hne : A ≠ B := fun hEq ↦ by rw [hEq] at hATlt; omega
        have hAcard : #A = k := (mem_powersetCard.mp hAP).2
        have hBcard : #B = k := (mem_powersetCard.mp hBP).2
        have hne_diff : ∀ U V : Finset α, #U = k → #V = k → U ≠ V → (U \ V).Nonempty :=
          fun U V hU hV hUV ↦ by_contra fun hemp ↦ hUV <| eq_of_subset_of_card_le
            (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hemp)) (by rw [hU, hV])
        obtain ⟨y, hy⟩ := hne_diff B A hBcard hAcard hne.symm
        obtain ⟨x, hx⟩ := hne_diff A B hAcard hBcard hne
        have hkpos : 1 ≤ k := hAcard ▸ card_pos.mpr ⟨x, (mem_sdiff.mp hx).1⟩
        let A' : Finset α := insert y (A.erase x)
        have hA'P : A' ∈ P := mem_powersetCard.mpr ⟨subset_univ _, by
          rw [card_insert_of_notMem (fun h ↦ (mem_sdiff.mp hy).2 (erase_subset x A h)),
            card_erase_of_mem (mem_sdiff.mp hx).1, hAcard]; omega⟩
        have hdiff_eq : B \ A' = (B \ A).erase y := by
          ext z; simp only [A', mem_sdiff, mem_erase, mem_insert]
          exact ⟨fun ⟨hzB, hnot⟩ ↦ ⟨fun hzy ↦ hnot (Or.inl hzy), hzB, fun hzA ↦
            hnot (Or.inr ⟨fun hzx ↦ (mem_sdiff.mp hx).2 (hzx ▸ hzB), hzA⟩)⟩,
            fun ⟨hzy, hzB, hzA⟩ ↦ ⟨hzB, fun h ↦ h.elim hzy (fun h2 ↦ hzA h2.2)⟩⟩
        have hd' : #(B \ A') = d - 1 := by rw [hdiff_eq, card_erase_of_mem hy, hd]
        have hd_pos : 0 < d := by rw [← hd, card_pos]; exact ⟨y, hy⟩
        rcases le_or_gt T (coveringCount H A') with hTA' | hA'Tlt
        · exact ⟨A', hA'P, hTA',
            (coveringCount_swap_le hH A x y).trans (Nat.add_le_add_right hAT _)⟩
        · exact ih (d - 1) (by omega) A' B hA'P hBP hd' hA'Tlt.le hTB
  obtain ⟨S, hSP, hTS, hST⟩ := hivt #(S₂ \ S₁) S₁ S₂ hS₁P hS₂P rfl hS₁_le hS₂_ge
  refine ⟨S, (mem_powersetCard.mp hSP).2, (hT_iff _).mpr hTS, ?_⟩
  calc C * coveringCount H S ≤ C * (T + Fintype.card α) := Nat.mul_le_mul_left C hST
    _ ≤ (M + C) + C * Fintype.card α := by rw [mul_add]; exact Nat.add_le_add_right hCT_le _
    _ = M + C * (Fintype.card α + 1) := by ring

/-- Exact density formula for `(2 * k * N - k ^ 2 - k) / (4 * (N + k) ^ 2)` when `N` is even and
`k = N / 2`: `1 / 12 - 1 / (18 * N)`. -/
theorem coveringExpectationDensity_even {N k : ℕ} (hN : 1 ≤ N) (heven : Even N) (hk : k = N / 2) :
    (2 * (k : ℝ) * (N : ℝ) - (k : ℝ) ^ 2 - (k : ℝ)) / (4 * ((N : ℝ) + (k : ℝ)) ^ 2) =
      1 / 12 - 1 / (18 * (N : ℝ)) := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 1 ≤ m := by omega
  have hk_eq : k = m := by rw [hk]; omega
  rw [hk_eq]
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  push_cast; field_simp; ring

/-- Exact density formula for `(2 * k * N - k ^ 2 - k) / (4 * (N + k) ^ 2)` when `N` is odd and
`k = N / 2`: `1 / 12 - 1 / (6 * (3 * N - 1))`. -/
theorem coveringExpectationDensity_odd {N k : ℕ} (hN : 1 ≤ N) (hodd : Odd N) (hk : k = N / 2) :
    (2 * (k : ℝ) * (N : ℝ) - (k : ℝ) ^ 2 - (k : ℝ)) / (4 * ((N : ℝ) + (k : ℝ)) ^ 2) =
      1 / 12 - 1 / (6 * (3 * (N : ℝ) - 1)) := by
  obtain ⟨m, rfl⟩ := hodd
  have hk_eq : k = m := by rw [hk]; omega
  rw [hk_eq]
  have h1 : (0 : ℝ) < 3 * (m : ℝ) + 1 := by positivity
  have h3 : (3 * ((2 * m + 1 : ℕ) : ℝ) - 1) = 2 * (3 * (m : ℝ) + 1) := by push_cast; ring
  rw [h3]; push_cast; field_simp; ring

/-- Sharp uniform error bounds on the expected covering density for all `N ≥ 2` and `k = N / 2`:
`0 < 1 / 12 - (2 * k * N - k ^ 2 - k) / (4 * (N + k) ^ 2) ≤ 1 / (12 * N)`. -/
theorem coveringExpectationDensity_error_bounds {N k : ℕ} (hN : 2 ≤ N) (hk : k = N / 2) :
    0 < 1 / 12 - (2 * (k : ℝ) * (N : ℝ) - (k : ℝ) ^ 2 - (k : ℝ)) /
        (4 * ((N : ℝ) + (k : ℝ)) ^ 2) ∧
      1 / 12 - (2 * (k : ℝ) * (N : ℝ) - (k : ℝ) ^ 2 - (k : ℝ)) /
        (4 * ((N : ℝ) + (k : ℝ)) ^ 2) ≤ 1 / (12 * (N : ℝ)) := by
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rcases Nat.even_or_odd N with heven | hodd
  · rw [coveringExpectationDensity_even (by omega) heven hk, sub_sub_cancel]
    exact ⟨by positivity, (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)⟩
  · rw [coveringExpectationDensity_odd (by omega) hodd hk, sub_sub_cancel]
    have hden : (0 : ℝ) < 6 * (3 * (N : ℝ) - 1) := by linarith
    exact ⟨by positivity, (div_le_div_iff₀ hden (by positivity)).mpr (by linarith)⟩

/-- **Section 2 Covering Lemma** (lines 141--189 of `main.tex`):
for `N ≥ 2`, `H ⊆ (univ : Finset (Fin N)).powersetCard 2` with `2 * #H = N.choose 2`, and
`k = N / 2`, there exists `S : Finset (Fin N)` of size `k` hitting at least
`⌈(2 * k * N - k ^ 2 - k) / 4⌉` pairs of `H`, with density at least `1 / 12 - 1 / (12 * N)`. -/
theorem covering_lemma {N k : ℕ} (hN : 2 ≤ N) (hk : k = N / 2)
    {H : Finset (Finset (Fin N))} (hH : H ⊆ (Finset.univ : Finset (Fin N)).powersetCard 2)
    (hHcard : 2 * #H = N.choose 2) :
    ∃ S : Finset (Fin N), #S = k ∧
      ⌈(2 * (k : ℝ) * (N : ℝ) - (k : ℝ) ^ 2 - (k : ℝ)) / 4⌉ ≤ (coveringCount H S : ℤ) ∧
      1 / 12 - 1 / (12 * (N : ℝ)) ≤ (coveringCount H S : ℝ) / ((N : ℝ) + (k : ℝ)) ^ 2 := by
  have hk_le : k ≤ Fintype.card (Fin N) := by rw [Fintype.card_fin, hk]; exact Nat.div_le_self N 2
  obtain ⟨S, hS, hmul⟩ := exists_subset_coveringCount_mul_ge hk_le hH
  rw [Fintype.card_fin] at hmul
  have h4H : 4 * #H = N * (N - 1) := by
    have hch : 2 * N.choose 2 = N * (N - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self N))
    linarith
  have h4cov : 2 * k * N - k ^ 2 - k ≤ 4 * coveringCount H S := by
    have hpos : 0 < N * (N - 1) := Nat.mul_pos (by omega) (by omega)
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc N * (N - 1) * (2 * k * N - k ^ 2 - k) = 4 * (#H * (2 * k * N - k ^ 2 - k)) := by
          rw [← h4H]; ring
      _ ≤ 4 * (coveringCount H S * N * (N - 1)) := Nat.mul_le_mul_left 4 hmul
      _ = N * (N - 1) * (4 * coveringCount H S) := by ring
  have hle_sq : k ^ 2 + k ≤ 2 * k * N := by
    have hk_le' : k ≤ N := by rw [hk]; exact Nat.div_le_self N 2
    nlinarith
  have hreal_cov : (2 * (k : ℝ) * (N : ℝ) - (k : ℝ) ^ 2 - (k : ℝ)) / 4 ≤
      (coveringCount H S : ℝ) := by
    have hR : ((2 * k * N - k ^ 2 - k : ℕ) : ℝ) ≤ ((4 * coveringCount H S : ℕ) : ℝ) :=
      Nat.cast_le.mpr h4cov
    rw [← Nat.sub_add_eq, Nat.cast_sub hle_sq] at hR; push_cast at hR; linarith
  have hNk_pos : (0 : ℝ) < ((N : ℝ) + (k : ℝ)) ^ 2 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    positivity
  have herr := (coveringExpectationDensity_error_bounds hN hk).2
  have hdiv := div_le_div_of_nonneg_right hreal_cov hNk_pos.le
  rw [div_div] at hdiv
  exact ⟨S, hS, Int.ceil_le.mpr (by exact_mod_cast hreal_cov), by linarith⟩

/-- **Unrestricted Section 2 Covering Lemma** (lines 141--146 of
`main.tex`): for every `N : ℕ`,
`H ⊆ (univ : Finset (Fin N)).powersetCard 2` with `2 * #H = N.choose 2`, and `k = N / 2`,
there exists `S : Finset (Fin N)` of size `k` hitting at least
`⌈(2 * k * N - k ^ 2 - k) / 4⌉` pairs of `H`. -/
theorem covering_lemma_exact {N k : ℕ} (hk : k = N / 2)
    {H : Finset (Finset (Fin N))} (hH : H ⊆ (Finset.univ : Finset (Fin N)).powersetCard 2)
    (hHcard : 2 * #H = N.choose 2) :
    ∃ S : Finset (Fin N), #S = k ∧
      ⌈(2 * (k : ℝ) * (N : ℝ) - (k : ℝ) ^ 2 - (k : ℝ)) / 4⌉ ≤ (coveringCount H S : ℤ) := by
  rcases Nat.lt_or_ge N 2 with hN | hN
  · have hk0 : k = 0 := by omega
    subst hk0
    refine ⟨∅, card_empty, ?_⟩
    simp
  · obtain ⟨S, hS, hceil, _⟩ := covering_lemma hN hk hH hHcard
    exact ⟨S, hS, hceil⟩

/-- Non-vacuity witness for `covering_lemma` at `N = 4`, `k = 2`: `H = {{0, 1}, {0, 2}, {1, 2}}`
satisfies `2 * #H = 4.choose 2`, and `S = {0, 1}` hits all `3` edges (`3 / 36 = 1/12`). -/
theorem covering_lemma_fin_four_witness :
    let H : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {1, 2}}
    H ⊆ (Finset.univ : Finset (Fin 4)).powersetCard 2 ∧
      2 * #H = (4 : ℕ).choose 2 ∧
      ∃ S : Finset (Fin 4), #S = 2 ∧
        ⌈(2 * (2 : ℝ) * 4 - (2 : ℝ) ^ 2 - 2) / 4⌉ ≤ (coveringCount H S : ℤ) ∧
        coveringCount H S = 3 := by
  refine ⟨by decide, by decide, {0, 1}, by decide, ?_, by decide⟩
  have hcov : (coveringCount ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 4))) {0, 1} : ℤ) =
      3 := by decide
  rw [hcov]; norm_num

/-- Concrete erratum witness at `N = 9`, `k = 4`: the ceiling lower bound divided by `(N + k)^2` is
`13 / 169 = 1/13`, whose gap from `1/12` is `1/156 > 4 / (9 * 9^2)`. -/
theorem covering_lemma_error_nine_gt :
    (4 : ℝ) / (9 * (9 : ℝ) ^ 2) <
      1 / 12 - (⌈(2 * (4 : ℝ) * 9 - (4 : ℝ) ^ 2 - 4) / 4⌉ : ℝ) / ((9 : ℝ) + 4) ^ 2 := by
  rw [show (2 * (4 : ℝ) * 9 - (4 : ℝ) ^ 2 - 4) / 4 = ((13 : ℤ) : ℝ) by norm_num,
    Int.ceil_intCast]
  norm_num

end SubsetCovering

end Papers.arxiv_2504_16973
