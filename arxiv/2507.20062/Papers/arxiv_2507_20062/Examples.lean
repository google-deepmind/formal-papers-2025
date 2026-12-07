module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polymath Jr. 2020 Collaboration (Hadi Hammoud,
   Andrew D Harsh, Antonio Marino, Assaf Marzan, Daniil Nikolievich Shaposhnikov, Kealan Vasquez,
   Hui Xiao, Yunus Zeytuncu), "Type R $\lambda$-Permutation Approach to Velleman's Open Problem",
   arXiv:2507.20062, https://arxiv.org/abs/2507.20062v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20062.Defs

import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2507_20062.MainTheorem
import Papers.arxiv_2507_20062.RiemannRearrangement
import Papers.arxiv_2507_20062.SignBlocks

/-!
# Concrete Series Realizing Each Type R $\lambda$-Permutation Regime

This module constructs explicit conditionally divergent real series witnessing all three regimes for
the achievable Type R $\lambda$-permutation limit set $Z_R$ — a singleton $\{0\}$, the full real
line $\mathbb{R}$ under both substantial properties $ST_P$ and $ST_N$, and the empty set $\emptyset$
— under standard Lean axioms.

All three examples are built from a common parameterized reciprocal-block construction
`recipBlockSeries pLen nLen`, whose `m`-th group (`m : ℕ`, corresponding to denominator `m + 1`)
consists of `pLen m` copies of `+1 / (m + 1)` followed by `nLen m` copies of `-1 / (m + 1)`.
When `pLen = nLen = L` with `1 ≤ L m` for all `m`, the explicit pairwise-interleaving bijection
`interleaveBlockPerm L` is a Type R permutation with bounded block number `2` that rearranges the
series to converge to `0`.

## Main declarations

* `Papers.arxiv_2507_20062.groupOffset`, `Papers.arxiv_2507_20062.groupOf`,
  `Papers.arxiv_2507_20062.recipBlockSeries`, `Papers.arxiv_2507_20062.interleaveBlockPerm`:
  parameterized reciprocal-block series and the bounded-block-number-`2` interleaving permutation
  for symmetric block lengths.
* `Papers.arxiv_2507_20062.squareBlockLen`, `Papers.arxiv_2507_20062.squareBlockSeries`,
  `Papers.arxiv_2507_20062.isConditionallyDivergent_squareBlockSeries`,
  `Papers.arxiv_2507_20062.exists_typeRLambdaPerm_blockNumber_two_squareBlockSeries`,
  `Papers.arxiv_2507_20062.zero_mem_typeRLambdaSumSet_squareBlockSeries`,
  `Papers.arxiv_2507_20062.not_hasPosSubstantialProp_squareBlockSeries`,
  `Papers.arxiv_2507_20062.not_hasNegSubstantialProp_squareBlockSeries`,
  `Papers.arxiv_2507_20062.typeRLambdaSumSet_squareBlockSeries`: the square/non-square
  reciprocal-block series that is conditionally divergent, rearranged to `0` by a Type R
  $\lambda$-permutation of block number `2`, violates both $ST_P$ and $ST_N$, and satisfies
  `typeRLambdaSumSet squareBlockSeries = {0}`.
* `Papers.arxiv_2507_20062.hasSubstantialProps_of_unit_block_bounds`,
  `Papers.arxiv_2507_20062.harmonicBlockSeries`,
  `Papers.arxiv_2507_20062.isConditionallyDivergent_harmonicBlockSeries`,
  `Papers.arxiv_2507_20062.zero_mem_typeRLambdaSumSet_harmonicBlockSeries`,
  `Papers.arxiv_2507_20062.typeRLambdaSumSet_harmonicBlockSeries_nonempty`,
  `Papers.arxiv_2507_20062.hasPosSubstantialProp_harmonicBlockSeries`,
  `Papers.arxiv_2507_20062.hasNegSubstantialProp_harmonicBlockSeries`,
  `Papers.arxiv_2507_20062.typeRLambdaSumSet_harmonicBlockSeries`: Velleman's general
  unit-magnitude block bound criterion (Remark 2.8) and the concrete harmonic-block series jointly
  satisfying `typeRLambdaSumSet.Nonempty`, `HasPosSubstantialProp`, and `HasNegSubstantialProp`,
  with `typeRLambdaSumSet harmonicBlockSeries = Set.univ`.
* `Papers.arxiv_2507_20062.imbalancedBlockSeries`,
  `Papers.arxiv_2507_20062.isConditionallyDivergent_imbalancedBlockSeries`,
  `Papers.arxiv_2507_20062.typeRLambdaSumSet_imbalancedBlockSeries`,
  `Papers.arxiv_2507_20062.exists_conditionallyDivergent_all_three_regimes`: concrete
  conditionally divergent series whose Type R $\lambda$-permutation limit set is empty, together
  with joint realization of all three trichotomy regimes.

## Source correspondence

* `TypeRLambda_draft.tex`, Section 2, Remark following Definition 2.7
  (lines 134–139): series with unit-magnitude positive and negative block sums satisfying $ST_P$
  and $ST_N$.
* `TypeRLambda_draft.tex`, Section 3, Theorem 3.1 and concluding
  Remark (lines 242–252): examples for $Z_R = \emptyset$, $Z_R = \mathbb{R}$, and the explicit
  square/non-square reciprocal-block series witnessing $Z_R = \{0\}$ with block number `2` while
  violating both $ST_P$ and $ST_N$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_20062

/-! ### Parameterized Reciprocal-Block Series and Same-Sign Block API -/

/-- Cumulative starting index $\sum_{j=0}^{m-1} (\mathrm{pLen}(j) + \mathrm{nLen}(j))$ of the
`m`-th reciprocal block pair. -/
def groupOffset (pLen nLen : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, (pLen j + nLen j)

/-- Unfolding identity for `groupOffset`. -/
theorem groupOffset_def (pLen nLen : ℕ → ℕ) (m : ℕ) :
    groupOffset pLen nLen m = ∑ j ∈ Finset.range m, (pLen j + nLen j) := by rfl

@[simp, grind =]
theorem groupOffset_zero (pLen nLen : ℕ → ℕ) : groupOffset pLen nLen 0 = 0 := by
  simp [groupOffset]

@[simp, grind =]
theorem groupOffset_succ (pLen nLen : ℕ → ℕ) (m : ℕ) :
    groupOffset pLen nLen (m + 1) = groupOffset pLen nLen m + (pLen m + nLen m) :=
  Finset.sum_range_succ (fun j ↦ pLen j + nLen j) m

private theorem two_mul_le_groupOffset {pLen nLen : ℕ → ℕ} (hp : ∀ m, 1 ≤ pLen m)
    (hn : ∀ m, 1 ≤ nLen m) (m : ℕ) : 2 * m ≤ groupOffset pLen nLen m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := hp m
    have h2 := hn m
    rw [groupOffset_succ]
    omega

private theorem strictMono_groupOffset {pLen nLen : ℕ → ℕ} (hp : ∀ m, 1 ≤ pLen m)
    (hn : ∀ m, 1 ≤ nLen m) : StrictMono (groupOffset pLen nLen) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    have h1 := hp m
    have h2 := hn m
    rw [groupOffset_succ]
    omega

/-- Index `m` of the reciprocal block pair containing term index `n`. -/
def groupOf (pLen nLen : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Finset.Iic n).filter (fun m ↦ groupOffset pLen nLen m ≤ n)).sup id

/-- Unfolding identity for `groupOf`. -/
theorem groupOf_def (pLen nLen : ℕ → ℕ) (n : ℕ) :
    groupOf pLen nLen n =
      ((Finset.Iic n).filter (fun m ↦ groupOffset pLen nLen m ≤ n)).sup id := by rfl

theorem groupOffset_groupOf_le {pLen nLen : ℕ → ℕ} (n : ℕ) :
    groupOffset pLen nLen (groupOf pLen nLen n) ≤ n := by
  let S := (Finset.Iic n).filter (fun m ↦ groupOffset pLen nLen m ≤ n)
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le n), by simp⟩
  have hne : S.Nonempty := ⟨0, h0⟩
  have hsup : S.sup id = S.max' hne :=
    le_antisymm (Finset.sup_le fun m hm ↦ Finset.le_max' S m hm)
      (Finset.le_sup (f := id) (Finset.max'_mem S hne))
  change groupOffset pLen nLen (S.sup id) ≤ n
  rw [hsup]
  exact (Finset.mem_filter.mp (Finset.max'_mem S hne)).2

theorem lt_groupOffset_groupOf_succ {pLen nLen : ℕ → ℕ} (hp : ∀ m, 1 ≤ pLen m)
    (hn : ∀ m, 1 ≤ nLen m) (n : ℕ) :
    n < groupOffset pLen nLen (groupOf pLen nLen n + 1) := by
  by_contra! hle
  have hm_le : groupOf pLen nLen n + 1 ≤ n := by
    have h2 := two_mul_le_groupOffset hp hn (groupOf pLen nLen n + 1)
    omega
  have hmem : groupOf pLen nLen n + 1 ∈
      (Finset.Iic n).filter (fun m ↦ groupOffset pLen nLen m ≤ n) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hm_le, hle⟩
  have hsup := Finset.le_sup (f := id) hmem
  change groupOf pLen nLen n + 1 ≤ groupOf pLen nLen n at hsup
  omega

/-- Unique interval characterization of `groupOf pLen nLen n` when all block lengths are
positive. -/
theorem groupOf_eq_iff {pLen nLen : ℕ → ℕ} (hp : ∀ m, 1 ≤ pLen m) (hn : ∀ m, 1 ≤ nLen m)
    {n m : ℕ} :
    groupOf pLen nLen n = m ↔
      groupOffset pLen nLen m ≤ n ∧ n < groupOffset pLen nLen (m + 1) := by
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨groupOffset_groupOf_le n, lt_groupOffset_groupOf_succ hp hn n⟩
  · set M := groupOf pLen nLen n
    have hM1 : groupOffset pLen nLen M ≤ n := groupOffset_groupOf_le n
    have hM2 : n < groupOffset pLen nLen (M + 1) := lt_groupOffset_groupOf_succ hp hn n
    have hmono := (strictMono_groupOffset hp hn).monotone
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hmono (by omega : M + 1 ≤ m)
      omega
    · have := hmono (by omega : m + 1 ≤ M)
      omega

/-- Reciprocal-block series whose `m`-th group consists of `pLen m` terms equal to
`1 / (m + 1 : ℝ)` followed by `nLen m` terms equal to `-1 / (m + 1 : ℝ)`. -/
noncomputable def recipBlockSeries (pLen nLen : ℕ → ℕ) (n : ℕ) : ℝ :=
  let m := groupOf pLen nLen n
  if n < groupOffset pLen nLen m + pLen m then
    1 / ((m : ℝ) + 1)
  else
    -(1 / ((m : ℝ) + 1))

/-- Unfolding identity for `recipBlockSeries`. -/
theorem recipBlockSeries_def (pLen nLen : ℕ → ℕ) (n : ℕ) :
    recipBlockSeries pLen nLen n =
      if n < groupOffset pLen nLen (groupOf pLen nLen n) + pLen (groupOf pLen nLen n) then
        1 / ((groupOf pLen nLen n : ℝ) + 1)
      else
        -(1 / ((groupOf pLen nLen n : ℝ) + 1)) := by rfl

theorem recipBlockSeries_pos_of_mem {pLen nLen : ℕ → ℕ} (hp : ∀ m, 1 ≤ pLen m)
    (hn : ∀ m, 1 ≤ nLen m) {m n : ℕ}
    (h1 : groupOffset pLen nLen m ≤ n) (h2 : n < groupOffset pLen nLen m + pLen m) :
    recipBlockSeries pLen nLen n = 1 / ((m : ℝ) + 1) := by
  have hm : groupOf pLen nLen n = m := (groupOf_eq_iff hp hn).mpr
    ⟨h1, by have := hn m; rw [groupOffset_succ]; omega⟩
  rw [recipBlockSeries_def, hm, ite_eq_left_iff.mpr fun h ↦ (h h2).elim]

theorem recipBlockSeries_neg_of_mem {pLen nLen : ℕ → ℕ} (hp : ∀ m, 1 ≤ pLen m)
    (hn : ∀ m, 1 ≤ nLen m) {m n : ℕ}
    (h1 : groupOffset pLen nLen m + pLen m ≤ n) (h2 : n < groupOffset pLen nLen (m + 1)) :
    recipBlockSeries pLen nLen n = -(1 / ((m : ℝ) + 1)) := by
  have hm : groupOf pLen nLen n = m := (groupOf_eq_iff hp hn).mpr ⟨by omega, h2⟩
  rw [recipBlockSeries_def, hm, ite_eq_right_iff.mpr fun h ↦ by omega]

private theorem recipBlockSeries_pos_iff {pLen nLen : ℕ → ℕ} (n : ℕ) :
    0 < recipBlockSeries pLen nLen n ↔
      n < groupOffset pLen nLen (groupOf pLen nLen n) + pLen (groupOf pLen nLen n) := by
  have hpos : (0 : ℝ) < 1 / ((groupOf pLen nLen n : ℝ) + 1) := by positivity
  rw [recipBlockSeries_def]
  split_ifs with h
  · exact iff_of_true hpos h
  · exact iff_of_false (by linarith) h

private theorem recipBlockSeries_nonpos_iff {pLen nLen : ℕ → ℕ} (n : ℕ) :
    recipBlockSeries pLen nLen n ≤ 0 ↔
      groupOffset pLen nLen (groupOf pLen nLen n) + pLen (groupOf pLen nLen n) ≤ n := by
  rw [← not_lt, recipBlockSeries_pos_iff, not_lt]

private theorem abs_recipBlockSeries (pLen nLen : ℕ → ℕ) (n : ℕ) :
    |recipBlockSeries pLen nLen n| = 1 / ((groupOf pLen nLen n : ℝ) + 1) := by
  have hpos : (0 : ℝ) < 1 / ((groupOf pLen nLen n : ℝ) + 1) := by positivity
  rw [recipBlockSeries_def]
  split_ifs
  · exact abs_of_pos hpos
  · rw [abs_neg, abs_of_pos hpos]

private theorem tendsto_recipBlockSeries_zero {pLen nLen : ℕ → ℕ} (hp : ∀ m, 1 ≤ pLen m)
    (hn : ∀ m, 1 ≤ nLen m) :
    Filter.Tendsto (recipBlockSeries pLen nLen) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  refine ⟨groupOffset pLen nLen M, fun n hn_ge ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_recipBlockSeries]
  set m := groupOf pLen nLen n
  have hMm : M ≤ m := by
    by_contra! hlt
    have h1 : n < groupOffset pLen nLen (m + 1) := lt_groupOffset_groupOf_succ hp hn n
    have h2 := (strictMono_groupOffset hp hn).monotone (by omega : m + 1 ≤ M)
    omega
  have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hm_ge : (M : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hMm 1
  have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := one_div_le_one_div_of_le hMpos hm_ge
  have hlt_eps : 1 / ((M : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hMpos]
    have h1 : 1 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
    linarith
  exact lt_of_le_of_lt hle hlt_eps

theorem hasAlternatingBlocks_recipBlockSeries {pLen nLen : ℕ → ℕ} (hp : ∀ m, 1 ≤ pLen m)
    (hn : ∀ m, 1 ≤ nLen m) : HasAlternatingBlocks (recipBlockSeries pLen nLen) := by
  rw [hasAlternatingBlocks_def]
  refine ⟨Set.infinite_iff_exists_gt.mpr fun N ↦ ?_, Set.infinite_iff_exists_gt.mpr fun N ↦ ?_⟩
  · have hx_gt : N < groupOffset pLen nLen (N + 1) := by
      have := two_mul_le_groupOffset hp hn (N + 1); omega
    have hx_pos : 0 < recipBlockSeries pLen nLen (groupOffset pLen nLen (N + 1)) := by
      rw [recipBlockSeries_pos_of_mem hp hn (m := N + 1) le_rfl (by have := hp (N + 1); omega)]
      positivity
    exact ⟨groupOffset pLen nLen (N + 1), mem_posIndices_iff.mpr hx_pos, hx_gt⟩
  · have hy_gt : N < groupOffset pLen nLen (N + 1) + pLen (N + 1) := by
      have := two_mul_le_groupOffset hp hn (N + 1); omega
    have hy_lt : groupOffset pLen nLen (N + 1) + pLen (N + 1) <
        groupOffset pLen nLen (N + 1 + 1) := by
      have := hn (N + 1)
      rw [groupOffset_succ pLen nLen (N + 1)]
      omega
    have hy_neg :
        recipBlockSeries pLen nLen (groupOffset pLen nLen (N + 1) + pLen (N + 1)) ≤ 0 := by
      rw [recipBlockSeries_neg_of_mem hp hn (m := N + 1) le_rfl hy_lt]
      have : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) + 1 := by positivity
      linarith [one_div_pos.mpr this]
    exact ⟨groupOffset pLen nLen (N + 1) + pLen (N + 1), mem_negIndices_iff.mpr hy_neg, hy_gt⟩

private theorem blockIndexOf_eq_of_no_re {A : Set ℕ} {u v : ℕ} (huv : u ≤ v)
    (hno : ∀ k, u ≤ k → k < v → ¬ (k ∈ A ∧ k + 1 ∉ A)) :
    blockIndexOf A v = blockIndexOf A u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, blockIndexOf_succ_of_not_rightEndpoint (hno (u + d) (by omega) (by omega))]
    exact ih (by omega) fun k h1 h2 ↦ hno k h1 (by omega)

private theorem blockIndexOf_posIndices_groupOffset {pLen nLen : ℕ → ℕ}
    (hp : ∀ m, 1 ≤ pLen m) (hn : ∀ m, 1 ≤ nLen m) (m : ℕ) :
    blockIndexOf (posIndices (recipBlockSeries pLen nLen)) (groupOffset pLen nLen m) = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp_m := hp m
    have hn_m := hn m
    have hr_eq := blockIndexOf_eq_of_no_re (A := posIndices (recipBlockSeries pLen nLen))
      (u := groupOffset pLen nLen m) (v := groupOffset pLen nLen m + pLen m - 1) (by omega)
      fun k h1 h2 ⟨_, hk1⟩ ↦ hk1 <| mem_posIndices_iff.mpr <| by
        rw [recipBlockSeries_pos_of_mem hp hn (m := m) (by omega) (by omega)]; positivity
    have hr_mem :
        groupOffset pLen nLen m + pLen m - 1 ∈ posIndices (recipBlockSeries pLen nLen) :=
      mem_posIndices_iff.mpr <| by
        rw [recipBlockSeries_pos_of_mem hp hn (m := m) (by omega) (by omega)]; positivity
    have hr1_not :
        groupOffset pLen nLen m + pLen m - 1 + 1 ∉ posIndices (recipBlockSeries pLen nLen) := by
      rw [not_mem_posIndices_iff_mem_negIndices, mem_negIndices_iff,
        (by omega : groupOffset pLen nLen m + pLen m - 1 + 1 = groupOffset pLen nLen m + pLen m),
        recipBlockSeries_neg_of_mem hp hn (m := m) le_rfl
          (by rw [groupOffset_succ pLen nLen m]; omega)]
      have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      linarith [one_div_pos.mpr this]
    have hmid :
        blockIndexOf (posIndices (recipBlockSeries pLen nLen))
          (groupOffset pLen nLen m + pLen m) = m + 1 := by
      rw [(by omega : groupOffset pLen nLen m + pLen m =
            groupOffset pLen nLen m + pLen m - 1 + 1),
        blockIndexOf_succ_of_rightEndpoint hr_mem hr1_not, hr_eq, ih]
    have hend := blockIndexOf_eq_of_no_re (A := posIndices (recipBlockSeries pLen nLen))
      (u := groupOffset pLen nLen m + pLen m) (v := groupOffset pLen nLen (m + 1))
      (by rw [groupOffset_succ pLen nLen m]; omega) fun k h1 h2 ⟨hk, _⟩ ↦ by
        have hle : recipBlockSeries pLen nLen k ≤ 0 := by
          rw [recipBlockSeries_neg_of_mem hp hn (m := m) h1 h2]
          have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          linarith [one_div_pos.mpr this]
        exact not_lt_of_ge hle (mem_posIndices_iff.mp hk)
    exact hend.trans hmid

private theorem blockIndexOf_posIndices_of_mem {pLen nLen : ℕ → ℕ}
    (hp : ∀ m, 1 ≤ pLen m) (hn : ∀ m, 1 ≤ nLen m) {m n : ℕ}
    (h1 : groupOffset pLen nLen m ≤ n) (h2 : n < groupOffset pLen nLen m + pLen m) :
    blockIndexOf (posIndices (recipBlockSeries pLen nLen)) n = m := by
  refine (blockIndexOf_eq_of_no_re h1 fun k hk1 hk2 ⟨_, hk_next⟩ ↦ hk_next ?_).trans
    (blockIndexOf_posIndices_groupOffset hp hn m)
  rw [mem_posIndices_iff, recipBlockSeries_pos_of_mem hp hn (m := m) (by omega) (by omega)]
  positivity

private theorem blockIndexOf_negIndices_groupOffset {pLen nLen : ℕ → ℕ}
    (hp : ∀ m, 1 ≤ pLen m) (hn : ∀ m, 1 ≤ nLen m) (m : ℕ) :
    blockIndexOf (negIndices (recipBlockSeries pLen nLen)) (groupOffset pLen nLen m) = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp_m := hp m
    have hn_m := hn m
    have hv_eq := groupOffset_succ pLen nLen m
    have hmid := blockIndexOf_eq_of_no_re (A := negIndices (recipBlockSeries pLen nLen))
      (u := groupOffset pLen nLen m) (v := groupOffset pLen nLen m + pLen m) (by omega)
      fun k h1 h2 ⟨hk, _⟩ ↦ by
        have hpos : 0 < recipBlockSeries pLen nLen k := by
          rw [recipBlockSeries_pos_of_mem hp hn (m := m) h1 h2]; positivity
        exact not_lt_of_ge (mem_negIndices_iff.mp hk) hpos
    have hr_eq := blockIndexOf_eq_of_no_re (A := negIndices (recipBlockSeries pLen nLen))
      (u := groupOffset pLen nLen m + pLen m) (v := groupOffset pLen nLen (m + 1) - 1) (by omega)
      fun k h1 h2 ⟨_, hk1⟩ ↦ hk1 <| mem_negIndices_iff.mpr <| by
        rw [recipBlockSeries_neg_of_mem hp hn (m := m) (by omega) (by omega)]
        have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        linarith [one_div_pos.mpr this]
    have hr_mem :
        groupOffset pLen nLen (m + 1) - 1 ∈ negIndices (recipBlockSeries pLen nLen) :=
      mem_negIndices_iff.mpr <| by
        rw [recipBlockSeries_neg_of_mem hp hn (m := m) (by omega) (by omega)]
        have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        linarith [one_div_pos.mpr this]
    have hr1_not :
        groupOffset pLen nLen (m + 1) - 1 + 1 ∉ negIndices (recipBlockSeries pLen nLen) :=
      fun hneg ↦ by
        have hpos : 0 < recipBlockSeries pLen nLen (groupOffset pLen nLen (m + 1)) := by
          rw [recipBlockSeries_pos_of_mem hp hn (m := m + 1) le_rfl
            (by have := hp (m + 1); omega)]; positivity
        rw [(by omega : groupOffset pLen nLen (m + 1) - 1 + 1 =
              groupOffset pLen nLen (m + 1))] at hneg
        exact not_lt_of_ge (mem_negIndices_iff.mp hneg) hpos
    rw [(by omega : groupOffset pLen nLen (m + 1) = groupOffset pLen nLen (m + 1) - 1 + 1),
      blockIndexOf_succ_of_rightEndpoint hr_mem hr1_not, hr_eq, hmid, ih]

private theorem blockIndexOf_negIndices_of_mem {pLen nLen : ℕ → ℕ}
    (hp : ∀ m, 1 ≤ pLen m) (hn : ∀ m, 1 ≤ nLen m) {m n : ℕ}
    (h1 : groupOffset pLen nLen m + pLen m ≤ n) (h2 : n < groupOffset pLen nLen (m + 1)) :
    blockIndexOf (negIndices (recipBlockSeries pLen nLen)) n = m := by
  have hmid := blockIndexOf_eq_of_no_re (A := negIndices (recipBlockSeries pLen nLen))
    (u := groupOffset pLen nLen m) (v := groupOffset pLen nLen m + pLen m) (by omega)
    fun k hk1 hk2 ⟨hk, _⟩ ↦ by
      have hpos : 0 < recipBlockSeries pLen nLen k := by
        rw [recipBlockSeries_pos_of_mem hp hn (m := m) hk1 hk2]; positivity
      exact not_lt_of_ge (mem_negIndices_iff.mp hk) hpos
  refine (blockIndexOf_eq_of_no_re h1 fun k hk1 hk2 ⟨_, hk_next⟩ ↦ hk_next ?_).trans
    (hmid.trans (blockIndexOf_negIndices_groupOffset hp hn m))
  rw [mem_negIndices_iff, recipBlockSeries_neg_of_mem hp hn (m := m) (by omega) (by omega)]
  have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  linarith [one_div_pos.mpr this]

theorem posBlockSet_recipBlockSeries {pLen nLen : ℕ → ℕ} (hp : ∀ m, 1 ≤ pLen m)
    (hn : ∀ m, 1 ≤ nLen m) (m : ℕ) :
    posBlockSet (recipBlockSeries pLen nLen) m =
      (Finset.Ico (groupOffset pLen nLen m) (groupOffset pLen nLen m + pLen m) : Set ℕ) := by
  ext n; rw [mem_posBlockSet_iff, Finset.mem_coe, Finset.mem_Ico]
  refine ⟨fun ⟨hpos, hidx⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · let m' := groupOf pLen nLen n
    have hm'1 := groupOffset_groupOf_le (pLen := pLen) (nLen := nLen) n
    have hm'2 := (recipBlockSeries_pos_iff n).mp hpos
    have hm_eq : m' = m := (blockIndexOf_posIndices_of_mem hp hn hm'1 hm'2).symm.trans hidx
    exact hm_eq ▸ ⟨hm'1, hm'2⟩
  · refine ⟨?_, blockIndexOf_posIndices_of_mem hp hn h1 h2⟩
    rw [recipBlockSeries_pos_of_mem hp hn h1 h2]; positivity

theorem negBlockSet_recipBlockSeries {pLen nLen : ℕ → ℕ} (hp : ∀ m, 1 ≤ pLen m)
    (hn : ∀ m, 1 ≤ nLen m) (m : ℕ) :
    negBlockSet (recipBlockSeries pLen nLen) m =
      (Finset.Ico (groupOffset pLen nLen m + pLen m)
        (groupOffset pLen nLen (m + 1)) : Set ℕ) := by
  ext n; rw [mem_negBlockSet_iff, Finset.mem_coe, Finset.mem_Ico]
  refine ⟨fun ⟨hneg, hidx⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · let m' := groupOf pLen nLen n
    have hm'1 := (recipBlockSeries_nonpos_iff n).mp hneg
    have hm'2 := lt_groupOffset_groupOf_succ hp hn n
    have hm_eq : m' = m := (blockIndexOf_negIndices_of_mem hp hn hm'1 hm'2).symm.trans hidx
    exact hm_eq ▸ ⟨hm'1, hm'2⟩
  · refine ⟨?_, blockIndexOf_negIndices_of_mem hp hn h1 h2⟩
    rw [recipBlockSeries_neg_of_mem hp hn h1 h2]
    have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    linarith [one_div_pos.mpr this]

private theorem sum_ico_pos_recipBlockSeries {pLen nLen : ℕ → ℕ} (hp : ∀ m, 1 ≤ pLen m)
    (hn : ∀ m, 1 ≤ nLen m) (m : ℕ) :
    ∑ n ∈ Finset.Ico (groupOffset pLen nLen m) (groupOffset pLen nLen m + pLen m),
      recipBlockSeries pLen nLen n = (pLen m : ℝ) / ((m : ℝ) + 1) := by
  have hcongr := Finset.sum_congr (s₁ := Finset.Ico (groupOffset pLen nLen m)
      (groupOffset pLen nLen m + pLen m)) (f := recipBlockSeries pLen nLen)
      (g := fun _ ↦ 1 / ((m : ℝ) + 1)) rfl fun n hnF ↦
    recipBlockSeries_pos_of_mem hp hn (Finset.mem_Ico.mp hnF).1 (Finset.mem_Ico.mp hnF).2
  rw [hcongr, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one_div]

private theorem sum_ico_neg_recipBlockSeries {pLen nLen : ℕ → ℕ} (hp : ∀ m, 1 ≤ pLen m)
    (hn : ∀ m, 1 ≤ nLen m) (m : ℕ) :
    ∑ n ∈ Finset.Ico (groupOffset pLen nLen m + pLen m) (groupOffset pLen nLen (m + 1)),
      recipBlockSeries pLen nLen n = -((nLen m : ℝ) / ((m : ℝ) + 1)) := by
  have hcongr := Finset.sum_congr (s₁ := Finset.Ico (groupOffset pLen nLen m + pLen m)
      (groupOffset pLen nLen (m + 1))) (f := recipBlockSeries pLen nLen)
      (g := fun _ ↦ -(1 / ((m : ℝ) + 1))) rfl fun n hnG ↦
    recipBlockSeries_neg_of_mem hp hn (Finset.mem_Ico.mp hnG).1 (Finset.mem_Ico.mp hnG).2
  have hcard :
      (Finset.Ico (groupOffset pLen nLen m + pLen m) (groupOffset pLen nLen (m + 1))).card =
        nLen m := by rw [Nat.card_Ico, groupOffset_succ]; omega
  rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul]; ring

theorem posBlockSum_recipBlockSeries {pLen nLen : ℕ → ℕ} (hp : ∀ m, 1 ≤ pLen m)
    (hn : ∀ m, 1 ≤ nLen m) (m : ℕ) :
    posBlockSum (recipBlockSeries pLen nLen) m = (pLen m : ℝ) / ((m : ℝ) + 1) := by
  let F := Finset.Ico (groupOffset pLen nLen m) (groupOffset pLen nLen m + pLen m)
  have hfin : (posBlockSet (recipBlockSeries pLen nLen) m).Finite := by
    rw [posBlockSet_recipBlockSeries hp hn]; exact Finset.finite_toSet F
  have htoFin : hfin.toFinset = F := by ext n; simp [posBlockSet_recipBlockSeries hp hn, F]
  rw [posBlockSum_eq_sum_toFinset hfin, htoFin]
  exact sum_ico_pos_recipBlockSeries hp hn m

theorem negBlockSum_recipBlockSeries {pLen nLen : ℕ → ℕ} (hp : ∀ m, 1 ≤ pLen m)
    (hn : ∀ m, 1 ≤ nLen m) (m : ℕ) :
    negBlockSum (recipBlockSeries pLen nLen) m = -((nLen m : ℝ) / ((m : ℝ) + 1)) := by
  let G := Finset.Ico (groupOffset pLen nLen m + pLen m) (groupOffset pLen nLen (m + 1))
  have hfin : (negBlockSet (recipBlockSeries pLen nLen) m).Finite := by
    rw [negBlockSet_recipBlockSeries hp hn]; exact Finset.finite_toSet G
  have htoFin : hfin.toFinset = G := by ext n; simp [negBlockSet_recipBlockSeries hp hn, G]
  rw [negBlockSum_eq_sum_toFinset hfin, htoFin]
  exact sum_ico_neg_recipBlockSeries hp hn m

private theorem seriesDiverges_recipBlockSeries_of_unbounded_pos {pLen nLen : ℕ → ℕ}
    (hp : ∀ m, 1 ≤ pLen m) (hn : ∀ m, 1 ≤ nLen m)
    (hbig : ∀ N : ℕ, ∃ m ≥ N, pLen m = m + 1) :
    SeriesDiverges (recipBlockSeries pLen nLen) := by
  rw [seriesDiverges_iff]; intro hc
  obtain ⟨N, hN⟩ := seriesConverges_iff_cauchy.mp hc (1 / 2) (by norm_num)
  obtain ⟨m, hmN, hm_eq⟩ := hbig N
  let u := groupOffset pLen nLen m
  let v := u + pLen m - 1
  have huN : N ≤ u := by have := two_mul_le_groupOffset hp hn m; omega
  have huv : u ≤ v := by have := hp m; omega
  have hIcc : Finset.Icc u v = Finset.Ico u (u + pLen m) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; have := hp m; omega
  have hsum : ∑ k ∈ Finset.Icc u v, recipBlockSeries pLen nLen k = 1 := by
    have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
    rw [hIcc, sum_ico_pos_recipBlockSeries hp hn m, hm_eq, Nat.cast_add, Nat.cast_one,
      div_self hne]
  have hlt := hN u v huN huv
  rw [hsum, abs_one] at hlt; linarith

/-! ### Interleaving Permutation for Symmetric Equal-Length Reciprocal Blocks -/

private def interleaveFwd (L : ℕ → ℕ) (n : ℕ) : ℕ :=
  if (n - groupOffset L L (groupOf L L n)) % 2 = 0 then
    groupOffset L L (groupOf L L n) + (n - groupOffset L L (groupOf L L n)) / 2
  else
    groupOffset L L (groupOf L L n) + L (groupOf L L n) +
      (n - groupOffset L L (groupOf L L n)) / 2

private def interleaveBwd (L : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x < groupOffset L L (groupOf L L x) + L (groupOf L L x) then
    groupOffset L L (groupOf L L x) + 2 * (x - groupOffset L L (groupOf L L x))
  else
    groupOffset L L (groupOf L L x) +
      2 * (x - (groupOffset L L (groupOf L L x) + L (groupOf L L x))) + 1

/-- Explicit permutation of `ℕ` that interleaves the `L m` positive and `L m` negative indices
within each group `[groupOffset L L m, groupOffset L L (m + 1))`, mapping local offset `2 * j` to
`offset + j` and `2 * j + 1` to `offset + L m + j`. -/
def interleaveBlockPerm (L : ℕ → ℕ) (hL : ∀ m, 1 ≤ L m) : Equiv.Perm ℕ where
  toFun := interleaveFwd L
  invFun := interleaveBwd L
  left_inv n := by
    set m := groupOf L L n with hm_def
    have hm1 : groupOffset L L m ≤ n := groupOffset_groupOf_le n
    have hm2 : n < groupOffset L L (m + 1) := lt_groupOffset_groupOf_succ hL hL n
    rw [groupOffset_succ] at hm2
    unfold interleaveFwd; rw [← hm_def]
    split_ifs with heven
    · have hx_grp : groupOf L L (groupOffset L L m + (n - groupOffset L L m) / 2) = m :=
        (groupOf_eq_iff hL hL).mpr ⟨by omega, by rw [groupOffset_succ]; omega⟩
      unfold interleaveBwd; rw [hx_grp, ite_eq_left_iff.mpr fun h ↦ by omega]; omega
    · have hx_grp : groupOf L L (groupOffset L L m + L m + (n - groupOffset L L m) / 2) = m :=
        (groupOf_eq_iff hL hL).mpr ⟨by omega, by rw [groupOffset_succ]; omega⟩
      unfold interleaveBwd; rw [hx_grp, ite_eq_right_iff.mpr fun h ↦ by omega]; omega
  right_inv x := by
    set m := groupOf L L x with hm_def
    have hm1 : groupOffset L L m ≤ x := groupOffset_groupOf_le x
    have hm2 : x < groupOffset L L (m + 1) := lt_groupOffset_groupOf_succ hL hL x
    rw [groupOffset_succ] at hm2
    unfold interleaveBwd; rw [← hm_def]
    split_ifs with hx_lt
    · have hn_grp : groupOf L L (groupOffset L L m + 2 * (x - groupOffset L L m)) = m :=
        (groupOf_eq_iff hL hL).mpr ⟨by omega, by rw [groupOffset_succ]; omega⟩
      unfold interleaveFwd; rw [hn_grp, ite_eq_left_iff.mpr fun h ↦ by omega]; omega
    · have hn_grp :
          groupOf L L (groupOffset L L m + 2 * (x - (groupOffset L L m + L m)) + 1) = m :=
        (groupOf_eq_iff hL hL).mpr ⟨by omega, by rw [groupOffset_succ]; omega⟩
      unfold interleaveFwd; rw [hn_grp, ite_eq_right_iff.mpr fun h ↦ by omega]; omega

theorem interleaveBlockPerm_apply (L : ℕ → ℕ) (hL : ∀ m, 1 ≤ L m) (n : ℕ) :
    interleaveBlockPerm L hL n =
      if (n - groupOffset L L (groupOf L L n)) % 2 = 0 then
        groupOffset L L (groupOf L L n) + (n - groupOffset L L (groupOf L L n)) / 2
      else
        groupOffset L L (groupOf L L n) + L (groupOf L L n) +
          (n - groupOffset L L (groupOf L L n)) / 2 := by rfl

theorem interleaveBlockPerm_symm_apply (L : ℕ → ℕ) (hL : ∀ m, 1 ≤ L m) (x : ℕ) :
    (interleaveBlockPerm L hL).symm x =
      if x < groupOffset L L (groupOf L L x) + L (groupOf L L x) then
        groupOffset L L (groupOf L L x) + 2 * (x - groupOffset L L (groupOf L L x))
      else
        groupOffset L L (groupOf L L x) +
          2 * (x - (groupOffset L L (groupOf L L x) + L (groupOf L L x))) + 1 := by rfl

theorem isTypeRPerm_interleaveBlockPerm (L : ℕ → ℕ) (hL : ∀ m, 1 ≤ L m) :
    IsTypeRPerm (recipBlockSeries L L) (interleaveBlockPerm L hL) := by
  have hgrp_mono : Monotone (groupOf L L) := fun u v huv ↦ by
    by_contra! hgt
    set mv := groupOf L L v
    have h1 : v < groupOffset L L (mv + 1) := lt_groupOffset_groupOf_succ hL hL v
    have h2 := (strictMono_groupOffset hL hL).monotone (by omega : mv + 1 ≤ groupOf L L u)
    have h3 := groupOffset_groupOf_le (pLen := L) (nLen := L) u
    omega
  rw [isTypeRPerm_iff_strictMonoOn_symm]
  refine ⟨fun u hu v hv huv ↦ ?_, fun u hu v hv huv ↦ ?_⟩
  · have hup : u < groupOffset L L (groupOf L L u) + L (groupOf L L u) :=
      (recipBlockSeries_pos_iff u).mp (mem_posIndices_iff.mp hu)
    have hvp : v < groupOffset L L (groupOf L L v) + L (groupOf L L v) :=
      (recipBlockSeries_pos_iff v).mp (mem_posIndices_iff.mp hv)
    have hu_ge := groupOffset_groupOf_le (pLen := L) (nLen := L) u
    have hv_ge := groupOffset_groupOf_le (pLen := L) (nLen := L) v
    rw [interleaveBlockPerm_symm_apply, interleaveBlockPerm_symm_apply,
      ite_eq_left_iff.mpr fun h ↦ (h hup).elim, ite_eq_left_iff.mpr fun h ↦ (h hvp).elim]
    have hle_grp := hgrp_mono huv.le
    set mu := groupOf L L u
    set mv := groupOf L L v
    rcases eq_or_lt_of_le hle_grp with heq | hlt
    · rw [heq] at hu_ge hup ⊢; omega
    · have hstep := (strictMono_groupOffset hL hL).monotone (by omega : mu + 1 ≤ mv)
      rw [groupOffset_succ] at hstep
      omega
  · have hun : groupOffset L L (groupOf L L u) + L (groupOf L L u) ≤ u :=
      (recipBlockSeries_nonpos_iff u).mp (mem_negIndices_iff.mp hu)
    have hvn : groupOffset L L (groupOf L L v) + L (groupOf L L v) ≤ v :=
      (recipBlockSeries_nonpos_iff v).mp (mem_negIndices_iff.mp hv)
    have hu_lt := lt_groupOffset_groupOf_succ hL hL u
    rw [groupOffset_succ] at hu_lt
    rw [interleaveBlockPerm_symm_apply, interleaveBlockPerm_symm_apply,
      ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]
    have hle_grp := hgrp_mono huv.le
    set mu := groupOf L L u
    set mv := groupOf L L v
    rcases eq_or_lt_of_le hle_grp with heq | hlt
    · rw [heq] at hun hu_lt ⊢; omega
    · have hstep := (strictMono_groupOffset hL hL).monotone (by omega : mu + 1 ≤ mv)
      rw [groupOffset_succ] at hstep
      omega

theorem isBoundedBlockNumber_interleaveBlockPerm (L : ℕ → ℕ) (hL : ∀ m, 1 ≤ L m) :
    IsBoundedBlockNumber (interleaveBlockPerm L hL) 2 := by
  rw [isBoundedBlockNumber_def]
  intro n
  rw [blockNumberSeq_def]
  set m := groupOf L L n with hm_def
  set off := groupOffset L L m with hoff_def
  set r := n - off with hr_def
  have hn1 : off ≤ n := groupOffset_groupOf_le n
  have hn2 : n < groupOffset L L (m + 1) := lt_groupOffset_groupOf_succ hL hL n
  rw [groupOffset_succ, ← hoff_def] at hn2
  have hmem_char : ∀ x : ℕ, x ∈ permPrefix (interleaveBlockPerm L hL) n ↔
      x ≤ off + r / 2 ∨ (1 ≤ r ∧ off + L m ≤ x ∧ x ≤ off + L m + (r - 1) / 2) := by
    intro x
    rw [mem_permPrefix_iff, interleaveBlockPerm_symm_apply]
    set mx := groupOf L L x with hmx_def
    have hx1 : groupOffset L L mx ≤ x := groupOffset_groupOf_le x
    have hx2 : x < groupOffset L L (mx + 1) := lt_groupOffset_groupOf_succ hL hL x
    rw [groupOffset_succ] at hx2
    rcases lt_trichotomy mx m with hlt | heq | hgt
    · have hstep := (strictMono_groupOffset hL hL).monotone (by omega : mx + 1 ≤ m)
      rw [groupOffset_succ, ← hoff_def] at hstep
      split_ifs <;> omega
    · rw [heq, ← hoff_def] at hx1 hx2 ⊢
      split_ifs <;> omega
    · have hstep := (strictMono_groupOffset hL hL).monotone (by omega : m + 1 ≤ mx)
      rw [groupOffset_succ, ← hoff_def] at hstep
      split_ifs <;> omega
  rcases eq_or_ne r 0 with hr0 | hr0
  · have hpre : permPrefix (interleaveBlockPerm L hL) n = Finset.Icc 0 (off + r / 2) := by
      ext x; rw [hmem_char, Finset.mem_Icc]; omega
    rw [hpre, finsetBlockCount_icc (Nat.zero_le _)]
    omega
  · have hpre : permPrefix (interleaveBlockPerm L hL) n =
        Finset.Icc 0 (off + r / 2) ∪ Finset.Icc (off + L m) (off + L m + (r - 1) / 2) := by
      ext x; rw [hmem_char, Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]; omega
    rw [hpre]
    have hle := finsetBlockCount_union_le (Finset.Icc 0 (off + r / 2))
      (Finset.Icc (off + L m) (off + L m + (r - 1) / 2))
    rw [finsetBlockCount_icc (Nat.zero_le _),
      finsetBlockCount_icc (Nat.le_add_right _ _)] at hle
    omega

private theorem groupOffset_sym_mod_two (L : ℕ → ℕ) (m : ℕ) :
    groupOffset L L m % 2 = 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [groupOffset_succ]; omega

theorem seriesTendsto_interleaveBlockPerm (L : ℕ → ℕ) (hL : ∀ m, 1 ≤ L m) :
    SeriesTendsto (recipBlockSeries L L ∘ interleaveBlockPerm L hL) 0 := by
  have hpair : ∀ q : ℕ,
      (recipBlockSeries L L ∘ interleaveBlockPerm L hL) (2 * q) =
        1 / ((groupOf L L (2 * q) : ℝ) + 1) ∧
      (recipBlockSeries L L ∘ interleaveBlockPerm L hL) (2 * q + 1) =
        -(1 / ((groupOf L L (2 * q) : ℝ) + 1)) := by
    intro q
    set m := groupOf L L (2 * q) with hm_def
    have hm1 : groupOffset L L m ≤ 2 * q := groupOffset_groupOf_le (2 * q)
    have hm2 : 2 * q < groupOffset L L (m + 1) := lt_groupOffset_groupOf_succ hL hL (2 * q)
    have hev_m : groupOffset L L m % 2 = 0 := groupOffset_sym_mod_two L m
    have hev_m1 : groupOffset L L (m + 1) % 2 = 0 := groupOffset_sym_mod_two L (m + 1)
    have hm_odd : groupOf L L (2 * q + 1) = m :=
      (groupOf_eq_iff hL hL).mpr ⟨by omega, by omega⟩
    rw [groupOffset_succ] at hm2
    have hσ_even : interleaveBlockPerm L hL (2 * q) =
        groupOffset L L m + (2 * q - groupOffset L L m) / 2 := by
      rw [interleaveBlockPerm_apply, ← hm_def, ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim]
    have hσ_odd : interleaveBlockPerm L hL (2 * q + 1) =
        groupOffset L L m + L m + (2 * q + 1 - groupOffset L L m) / 2 := by
      rw [interleaveBlockPerm_apply, hm_odd, ite_eq_right_iff.mpr fun h ↦ by omega]
    refine ⟨?_, ?_⟩
    · change recipBlockSeries L L (interleaveBlockPerm L hL (2 * q)) = _
      rw [hσ_even]
      exact recipBlockSeries_pos_of_mem hL hL (m := m) (by omega) (by omega)
    · change recipBlockSeries L L (interleaveBlockPerm L hL (2 * q + 1)) = _
      rw [hσ_odd]
      exact recipBlockSeries_neg_of_mem hL hL (m := m) (by omega)
        (by rw [groupOffset_succ]; omega)
  have hsum_even :
      ∀ q : ℕ, partialSum (recipBlockSeries L L ∘ interleaveBlockPerm L hL) (2 * q) = 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hp := hpair q
      have h2q : 2 * (q + 1) = 2 * q + 1 + 1 := by omega
      rw [h2q, partialSum_succ, partialSum_succ, ih, hp.1, hp.2]
      ring
  rw [seriesTendsto_def, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  refine ⟨groupOffset L L M + 1, fun n hn_ge ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  by_cases hn_mod : n % 2 = 0
  · have hn_eq : n = 2 * (n / 2) := by omega
    rw [hn_eq, hsum_even, abs_zero]
    exact hε
  · set q := n / 2
    have hn_eq : n = 2 * q + 1 := by omega
    rw [hn_eq, partialSum_succ, hsum_even q, zero_add, (hpair q).1]
    set m := groupOf L L (2 * q)
    have hMm : M ≤ m := by
      by_contra! hlt
      have h1 : 2 * q < groupOffset L L (m + 1) := lt_groupOffset_groupOf_succ hL hL (2 * q)
      have h2 := (strictMono_groupOffset hL hL).monotone (by omega : m + 1 ≤ M)
      omega
    have hpos_q : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    rw [abs_of_pos (one_div_pos.mpr hpos_q)]
    have hm_ge : (M : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hMm 1
    have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := one_div_le_one_div_of_le hMpos hm_ge
    have hlt_eps : 1 / ((M : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hMpos]
      have h1 : 1 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
      linarith
    exact lt_of_le_of_lt hle hlt_eps

private theorem isConditionallyDivergent_sym_of_unbounded {L : ℕ → ℕ}
    (hL : ∀ m, 1 ≤ L m) (hbig : ∀ N : ℕ, ∃ m ≥ N, L m = m + 1) :
    IsConditionallyDivergent (recipBlockSeries L L) := by
  rw [isConditionallyDivergent_def]
  refine ⟨seriesDiverges_recipBlockSeries_of_unbounded_pos hL hL hbig,
    interleaveBlockPerm L hL, ?_⟩
  exact ((fixesSeriesTo_def _ _ 0).mpr (seriesTendsto_interleaveBlockPerm L hL)).fixesSeries

private theorem zero_mem_typeRLambdaSumSet_sym {L : ℕ → ℕ} (hL : ∀ m, 1 ≤ L m) :
    (0 : ℝ) ∈ typeRLambdaSumSet (recipBlockSeries L L) := by
  rw [mem_typeRLambdaSumSet_iff]
  exact ⟨interleaveBlockPerm L hL, isTypeRPerm_interleaveBlockPerm L hL,
    (hasBoundedBlockNumber_def _).mpr ⟨2, isBoundedBlockNumber_interleaveBlockPerm L hL⟩,
    seriesTendsto_interleaveBlockPerm L hL⟩

private theorem negBlockRangeSum_sym_eq_neg {L : ℕ → ℕ} (hL : ∀ m, 1 ≤ L m) (i j : ℕ) :
    negBlockRangeSum (recipBlockSeries L L) i j =
      -posBlockRangeSum (recipBlockSeries L L) i j := by
  have ha := hasAlternatingBlocks_recipBlockSeries hL hL
  rw [negBlockRangeSum_eq_sum ha, posBlockRangeSum_eq_sum ha, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [negBlockSum_recipBlockSeries hL hL, posBlockSum_recipBlockSeries hL hL]

private theorem hasNegSubstantialProp_sym_iff {L : ℕ → ℕ} (hL : ∀ m, 1 ≤ L m) :
    HasNegSubstantialProp (recipBlockSeries L L) ↔
      HasPosSubstantialProp (recipBlockSeries L L) := by
  rw [hasNegSubstantialProp_def, hasPosSubstantialProp_def]
  refine exists_congr fun k ↦ exists_congr fun ε ↦ and_congr_right fun _ ↦
    exists_congr fun i₀ ↦ forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
  rw [negBlockRangeSum_sym_eq_neg hL]
  constructor <;> intro h <;> linarith

/-! ### Concrete Series 1: Square/Non-Square Reciprocal-Block Series ($Z_R = \{0\}$) -/

/-- Half-length of the `m`-th reciprocal block pair in `squareBlockSeries` (corresponding to
denominator `m + 1`): equals `m + 1` when `m + 1` is a square and `1` otherwise. -/
def squareBlockLen (m : ℕ) : ℕ :=
  if Nat.sqrt (m + 1) * Nat.sqrt (m + 1) = m + 1 then m + 1 else 1

/-- Unfolding identity for `squareBlockLen`. -/
theorem squareBlockLen_def (m : ℕ) :
    squareBlockLen m =
      if Nat.sqrt (m + 1) * Nat.sqrt (m + 1) = m + 1 then m + 1 else 1 := by rfl

private theorem sqrt_mul_sqrt_eq_iff_isSquare (k : ℕ) :
    Nat.sqrt k * Nat.sqrt k = k ↔ IsSquare k := by
  refine ⟨fun h ↦ ⟨Nat.sqrt k, h.symm⟩, ?_⟩
  rintro ⟨r, rfl⟩
  rw [Nat.sqrt_eq]

theorem squareBlockLen_of_isSquare {m : ℕ} (h : IsSquare (m + 1)) :
    squareBlockLen m = m + 1 := by
  rw [squareBlockLen_def, ite_eq_left_iff.mpr fun hnot ↦
    (hnot ((sqrt_mul_sqrt_eq_iff_isSquare (m + 1)).mpr h)).elim]

theorem squareBlockLen_of_not_isSquare {m : ℕ} (h : ¬ IsSquare (m + 1)) :
    squareBlockLen m = 1 := by
  rw [squareBlockLen_def, ite_eq_right_iff.mpr fun heq ↦
    (h ((sqrt_mul_sqrt_eq_iff_isSquare (m + 1)).mp heq)).elim]

theorem one_le_squareBlockLen (m : ℕ) : 1 ≤ squareBlockLen m := by
  rw [squareBlockLen_def]
  split_ifs <;> omega

private theorem exists_ge_squareBlockLen_eq (N : ℕ) :
    ∃ m ≥ N, squareBlockLen m = m + 1 := by
  let m := (N + 1) * (N + 1) - 1
  have hsq_pos : N + 1 ≤ (N + 1) * (N + 1) := Nat.le_mul_self (N + 1)
  have hm1 : m + 1 = (N + 1) * (N + 1) := by omega
  refine ⟨m, by omega, squareBlockLen_of_isSquare ⟨N + 1, hm1⟩⟩

/-- Reciprocal-block series whose `(m + 1)`-st reciprocal group is `(1/(m+1)) - (1/(m+1))` when
`m + 1` is not a square and consists of `m + 1` copies of `+1/(m+1)` followed by `m + 1` copies of
`-1/(m+1)` when `m + 1` is a square. -/
noncomputable def squareBlockSeries : ℕ → ℝ :=
  recipBlockSeries squareBlockLen squareBlockLen

/-- Unfolding identity for `squareBlockSeries`. -/
theorem squareBlockSeries_def :
    squareBlockSeries = recipBlockSeries squareBlockLen squareBlockLen := by rfl

theorem posBlockSum_squareBlockSeries (m : ℕ) :
    posBlockSum squareBlockSeries m = (squareBlockLen m : ℝ) / ((m : ℝ) + 1) := by
  rw [squareBlockSeries_def]
  exact posBlockSum_recipBlockSeries one_le_squareBlockLen one_le_squareBlockLen m

theorem negBlockSum_squareBlockSeries (m : ℕ) :
    negBlockSum squareBlockSeries m = -((squareBlockLen m : ℝ) / ((m : ℝ) + 1)) := by
  rw [squareBlockSeries_def]
  exact negBlockSum_recipBlockSeries one_le_squareBlockLen one_le_squareBlockLen m

/-- `squareBlockSeries` is conditionally divergent. -/
theorem isConditionallyDivergent_squareBlockSeries :
    IsConditionallyDivergent squareBlockSeries := by
  rw [squareBlockSeries_def]
  exact isConditionallyDivergent_sym_of_unbounded one_le_squareBlockLen exists_ge_squareBlockLen_eq

/-- There exists an explicit Type R permutation of `squareBlockSeries` with bounded block number `2`
that fixes `squareBlockSeries` to `0`. -/
theorem exists_typeRLambdaPerm_blockNumber_two_squareBlockSeries :
    ∃ σ : Equiv.Perm ℕ,
      IsTypeRPerm squareBlockSeries σ ∧
        IsBoundedBlockNumber σ 2 ∧
        FixesSeriesTo squareBlockSeries σ 0 := by
  rw [squareBlockSeries_def]
  exact ⟨interleaveBlockPerm squareBlockLen one_le_squareBlockLen,
    isTypeRPerm_interleaveBlockPerm squareBlockLen one_le_squareBlockLen,
    isBoundedBlockNumber_interleaveBlockPerm squareBlockLen one_le_squareBlockLen,
    (fixesSeriesTo_def _ _ 0).mpr
      (seriesTendsto_interleaveBlockPerm squareBlockLen one_le_squareBlockLen)⟩

/-- `0` belongs to the achievable Type R $\lambda$-permutation limit set of `squareBlockSeries`. -/
theorem zero_mem_typeRLambdaSumSet_squareBlockSeries :
    (0 : ℝ) ∈ typeRLambdaSumSet squareBlockSeries := by
  rw [squareBlockSeries_def]
  exact zero_mem_typeRLambdaSumSet_sym one_le_squareBlockLen

/-- `squareBlockSeries` does not satisfy the positive substantial property $ST_P$. -/
theorem not_hasPosSubstantialProp_squareBlockSeries :
    ¬ HasPosSubstantialProp squareBlockSeries := by
  rw [hasPosSubstantialProp_def]
  rintro ⟨k, ε, hε, i₀, hi₀⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((k + 1 : ℕ) : ℝ) / ε)
  let n : ℕ := N₀ + i₀ + k + 2
  let i : ℕ := n * n
  have hn_ge2 : 2 ≤ n := by omega
  have hn_le_i : n ≤ i := Nat.le_mul_self n
  have hi₀_lt : i₀ < i := by
    have : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn_ge2
    omega
  have hge_eps : ε ≤ posBlockRangeSum squareBlockSeries i (i + k) := hi₀ i hi₀_lt
  have ha : HasAlternatingBlocks squareBlockSeries := by
    rw [squareBlockSeries_def]
    exact hasAlternatingBlocks_recipBlockSeries one_le_squareBlockLen one_le_squareBlockLen
  have hterm_le : ∀ m ∈ Finset.Icc i (i + k),
      posBlockSum squareBlockSeries m ≤ 1 / ((i : ℝ) + 1) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hnot_sq : ¬ IsSquare (m + 1) := by
      rintro ⟨r, hr⟩
      rcases le_or_gt r n with hrn | hrn
      · have hle : r * r ≤ n * n := Nat.mul_le_mul hrn hrn
        have : n * n < m + 1 := by omega
        omega
      · have hrn1 : n + 1 ≤ r := hrn
        have hge : (n + 1) * (n + 1) ≤ r * r := Nat.mul_le_mul hrn1 hrn1
        have hexp : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by ring
        omega
    rw [posBlockSum_squareBlockSeries, squareBlockLen_of_not_isSquare hnot_sq, Nat.cast_one]
    have hipos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have him : (i : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm.1 1
    exact one_div_le_one_div_of_le hipos him
  have hrng_le : posBlockRangeSum squareBlockSeries i (i + k) ≤
      ((k + 1 : ℕ) : ℝ) / ((i : ℝ) + 1) := by
    rw [posBlockRangeSum_eq_sum ha]
    have hsum_le := Finset.sum_le_sum hterm_le
    have hcard : (Finset.Icc i (i + k)).card = k + 1 := by
      rw [Nat.card_Icc]; omega
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one_div] at hsum_le
    exact hsum_le
  have hipos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hlt_eps : ((k + 1 : ℕ) : ℝ) / ((i : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hipos]
    have h1 : ((k + 1 : ℕ) : ℝ) < (N₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₀
    have hN₀_lt : (N₀ : ℝ) < (i : ℝ) + 1 := by
      have : N₀ < i + 1 := by omega
      exact_mod_cast this
    have h2 : (N₀ : ℝ) * ε < ((i : ℝ) + 1) * ε := mul_lt_mul_of_pos_right hN₀_lt hε
    linarith
  linarith

/-- `squareBlockSeries` does not satisfy the negative substantial property $ST_N$. -/
theorem not_hasNegSubstantialProp_squareBlockSeries :
    ¬ HasNegSubstantialProp squareBlockSeries := by
  rw [squareBlockSeries_def, hasNegSubstantialProp_sym_iff one_le_squareBlockLen,
    ← squareBlockSeries_def]
  exact not_hasPosSubstantialProp_squareBlockSeries

/-! ### Concrete Series 2: Harmonic Block Series ($Z_R \neq \emptyset$, $ST_P$, $ST_N$) -/

private abbrev imbPosLen (m : ℕ) : ℕ := m + 1

private theorem one_le_imbPosLen (m : ℕ) : 1 ≤ imbPosLen m := Nat.succ_pos m

/-- Symmetric harmonic-block series whose `m`-th group consists of `m + 1` terms equal to
`1 / (m + 1 : ℝ)` followed by `m + 1` terms equal to `-1 / (m + 1 : ℝ)`. -/
noncomputable def harmonicBlockSeries : ℕ → ℝ :=
  recipBlockSeries (fun m ↦ m + 1) (fun m ↦ m + 1)

/-- Unfolding identity for `harmonicBlockSeries`. -/
theorem harmonicBlockSeries_def :
    harmonicBlockSeries = recipBlockSeries (fun m ↦ m + 1) (fun m ↦ m + 1) := by rfl

theorem posBlockSum_harmonicBlockSeries (m : ℕ) :
    posBlockSum harmonicBlockSeries m = 1 := by
  have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [harmonicBlockSeries_def, posBlockSum_recipBlockSeries one_le_imbPosLen one_le_imbPosLen,
    Nat.cast_add, Nat.cast_one, div_self hne]

theorem negBlockSum_harmonicBlockSeries (m : ℕ) :
    negBlockSum harmonicBlockSeries m = -1 := by
  have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [harmonicBlockSeries_def, negBlockSum_recipBlockSeries one_le_imbPosLen one_le_imbPosLen,
    Nat.cast_add, Nat.cast_one, div_self hne]

/-- `harmonicBlockSeries` is conditionally divergent. -/
theorem isConditionallyDivergent_harmonicBlockSeries :
    IsConditionallyDivergent harmonicBlockSeries := by
  rw [harmonicBlockSeries_def]
  exact isConditionallyDivergent_sym_of_unbounded one_le_imbPosLen fun N ↦ ⟨N, le_rfl, rfl⟩

/-- `0` belongs to the achievable Type R $\lambda$-permutation limit set of
`harmonicBlockSeries`. -/
theorem zero_mem_typeRLambdaSumSet_harmonicBlockSeries :
    (0 : ℝ) ∈ typeRLambdaSumSet harmonicBlockSeries := by
  rw [harmonicBlockSeries_def]
  exact zero_mem_typeRLambdaSumSet_sym one_le_imbPosLen

/-- The achievable Type R $\lambda$-permutation limit set of `harmonicBlockSeries` is nonempty. -/
theorem typeRLambdaSumSet_harmonicBlockSeries_nonempty :
    (typeRLambdaSumSet harmonicBlockSeries).Nonempty :=
  ⟨0, zero_mem_typeRLambdaSumSet_harmonicBlockSeries⟩

/-- Sufficient condition from Section 2, Remark 2.8: any series `a : ℕ → ℝ` whose single-block
positive sums satisfy `1 ≤ posBlockSum a i` for all `i : ℕ` satisfies `HasPosSubstantialProp a`. -/
theorem hasPosSubstantialProp_of_one_le_posBlockSum {a : ℕ → ℝ}
    (hpos : ∀ i : ℕ, 1 ≤ posBlockSum a i) : HasPosSubstantialProp a := by
  rw [hasPosSubstantialProp_def]
  refine ⟨0, 1, zero_lt_one, 0, fun i _ ↦ ?_⟩
  rw [Nat.add_zero, posBlockRangeSum_self]
  exact hpos i

/-- Sufficient condition from Section 2, Remark 2.8: any series `a : ℕ → ℝ` whose single-block
negative sums satisfy `negBlockSum a i ≤ -1` for all `i : ℕ` satisfies `HasNegSubstantialProp a`. -/
theorem hasNegSubstantialProp_of_negBlockSum_le_neg_one {a : ℕ → ℝ}
    (hneg : ∀ i : ℕ, negBlockSum a i ≤ -1) : HasNegSubstantialProp a := by
  rw [hasNegSubstantialProp_def]
  refine ⟨0, 1, zero_lt_one, 0, fun i _ ↦ ?_⟩
  rw [Nat.add_zero, negBlockRangeSum_self]
  exact hneg i

/-- Section 2, Remark 2.8: any series `a : ℕ → ℝ` with `1 ≤ posBlockSum a i` and
`negBlockSum a i ≤ -1` for all `i : ℕ` satisfies both `HasPosSubstantialProp a` and
`HasNegSubstantialProp a`. -/
theorem hasSubstantialProps_of_unit_block_bounds {a : ℕ → ℝ}
    (hpos : ∀ i : ℕ, 1 ≤ posBlockSum a i) (hneg : ∀ i : ℕ, negBlockSum a i ≤ -1) :
    HasPosSubstantialProp a ∧ HasNegSubstantialProp a :=
  ⟨hasPosSubstantialProp_of_one_le_posBlockSum hpos,
    hasNegSubstantialProp_of_negBlockSum_le_neg_one hneg⟩

/-- `harmonicBlockSeries` satisfies the positive substantial property $ST_P$. -/
theorem hasPosSubstantialProp_harmonicBlockSeries :
    HasPosSubstantialProp harmonicBlockSeries :=
  hasPosSubstantialProp_of_one_le_posBlockSum fun i ↦
    le_of_eq (posBlockSum_harmonicBlockSeries i).symm

/-- `harmonicBlockSeries` satisfies the negative substantial property $ST_N$. -/
theorem hasNegSubstantialProp_harmonicBlockSeries :
    HasNegSubstantialProp harmonicBlockSeries := by
  rw [harmonicBlockSeries_def, hasNegSubstantialProp_sym_iff one_le_imbPosLen,
    ← harmonicBlockSeries_def]
  exact hasPosSubstantialProp_harmonicBlockSeries

/-! ### Concrete Series 3: Imbalanced Reciprocal-Block Series ($Z_R = \emptyset$) -/

private abbrev imbNegLen (m : ℕ) : ℕ := 2 * (m + 1)

private theorem one_le_imbNegLen (m : ℕ) : 1 ≤ imbNegLen m := by dsimp [imbNegLen]; omega

/-- Imbalanced harmonic-block series whose `m`-th group consists of `m + 1` terms equal to
`1 / (m + 1 : ℝ)` followed by `2 * (m + 1)` terms equal to `-1 / (m + 1 : ℝ)`. -/
noncomputable def imbalancedBlockSeries : ℕ → ℝ :=
  recipBlockSeries (fun m ↦ m + 1) (fun m ↦ 2 * (m + 1))

/-- Unfolding identity for `imbalancedBlockSeries`. -/
theorem imbalancedBlockSeries_def :
    imbalancedBlockSeries = recipBlockSeries (fun m ↦ m + 1) (fun m ↦ 2 * (m + 1)) := by rfl

private theorem imbalancedBlockSeries_eq_imb :
    imbalancedBlockSeries = recipBlockSeries imbPosLen imbNegLen := by
  rw [imbalancedBlockSeries_def]

theorem posBlockSum_imbalancedBlockSeries (m : ℕ) :
    posBlockSum imbalancedBlockSeries m = 1 := by
  have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [imbalancedBlockSeries_eq_imb, posBlockSum_recipBlockSeries one_le_imbPosLen one_le_imbNegLen,
    Nat.cast_add, Nat.cast_one, div_self hne]

theorem negBlockSum_imbalancedBlockSeries (m : ℕ) :
    negBlockSum imbalancedBlockSeries m = -2 := by
  have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [imbalancedBlockSeries_eq_imb, negBlockSum_recipBlockSeries one_le_imbPosLen one_le_imbNegLen]
  change -((((2 * (m + 1) : ℕ) : ℝ)) / ((m : ℝ) + 1)) = -2
  push_cast; field_simp

private theorem sum_ico_pos_imbalanced (m : ℕ) :
    ∑ k ∈ Finset.Ico (groupOffset imbPosLen imbNegLen m)
        (groupOffset imbPosLen imbNegLen m + imbPosLen m), imbalancedBlockSeries k = 1 := by
  have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [imbalancedBlockSeries_eq_imb,
    sum_ico_pos_recipBlockSeries one_le_imbPosLen one_le_imbNegLen m]
  change (((m + 1 : ℕ) : ℝ)) / ((m : ℝ) + 1) = 1
  rw [Nat.cast_add, Nat.cast_one, div_self hne]

private theorem sum_ico_neg_imbalanced (m : ℕ) :
    ∑ k ∈ Finset.Ico (groupOffset imbPosLen imbNegLen m + imbPosLen m)
        (groupOffset imbPosLen imbNegLen (m + 1)), imbalancedBlockSeries k = -2 := by
  have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [imbalancedBlockSeries_eq_imb,
    sum_ico_neg_recipBlockSeries one_le_imbPosLen one_le_imbNegLen m]
  change -((((2 * (m + 1) : ℕ) : ℝ)) / ((m : ℝ) + 1)) = -2
  push_cast; field_simp

private theorem partialSum_imbalancedBlockSeries_offset (m : ℕ) :
    partialSum imbalancedBlockSeries (groupOffset imbPosLen imbNegLen m) = -(m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let u := groupOffset imbPosLen imbNegLen m
    let mid := u + imbPosLen m
    let v := groupOffset imbPosLen imbNegLen (m + 1)
    have hv_eq : v = u + (imbPosLen m + imbNegLen m) := groupOffset_succ imbPosLen imbNegLen m
    have hsplit : Finset.Ico u v = Finset.Ico u mid ∪ Finset.Ico mid v :=
      (Finset.Ico_union_Ico_eq_Ico (by dsimp [mid]; omega)
        (by dsimp [mid, imbNegLen] at hv_eq ⊢; omega)).symm
    have hdisj := Finset.Ico_disjoint_Ico_consecutive u mid v
    have hstep := partialSum_add_le (a := imbalancedBlockSeries) (m := u) (n := v)
      (by dsimp [imbPosLen, imbNegLen] at hv_eq; omega)
    rw [← hstep, ih, hsplit, Finset.sum_union hdisj, sum_ico_pos_imbalanced m,
      sum_ico_neg_imbalanced m, Nat.cast_add, Nat.cast_one]
    ring

private theorem isRiemannRearrangeable_imbalancedBlockSeries :
    IsRiemannRearrangeable imbalancedBlockSeries := by
  have htend : Filter.Tendsto imbalancedBlockSeries Filter.atTop (nhds 0) := by
    rw [imbalancedBlockSeries_eq_imb]
    exact tendsto_recipBlockSeries_zero one_le_imbPosLen one_le_imbNegLen
  rw [isRiemannRearrangeable_def]
  refine ⟨htend, fun B N ↦ ?_, fun B N ↦ ?_⟩
  · obtain ⟨K, hK⟩ := exists_nat_gt B
    set M := groupOffset imbPosLen imbNegLen (N + K)
    have hNM : N ≤ M := by
      have := two_mul_le_groupOffset one_le_imbPosLen one_le_imbNegLen (N + K); omega
    refine ⟨M, hNM, ?_⟩
    let fp : ℕ → Finset ℕ := fun m ↦
      Finset.Ico (groupOffset imbPosLen imbNegLen m)
        (groupOffset imbPosLen imbNegLen m + imbPosLen m)
    have hdisj : ((Finset.Ico N (N + K) : Finset ℕ) : Set ℕ).PairwiseDisjoint fp := by
      intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_
      rw [Finset.mem_Ico] at hxi hxj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle := (strictMono_groupOffset one_le_imbPosLen one_le_imbNegLen).monotone
          (by omega : i + 1 ≤ j)
        rw [groupOffset_succ] at hle; dsimp [imbNegLen] at hle; omega
      · have hle := (strictMono_groupOffset one_le_imbPosLen one_le_imbNegLen).monotone
          (by omega : j + 1 ≤ i)
        rw [groupOffset_succ] at hle; dsimp [imbNegLen] at hle; omega
    have hsub : (Finset.Ico N (N + K)).biUnion fp ⊆
        (Finset.Ico N M).filter (fun n ↦ 0 < imbalancedBlockSeries n) := by
      intro x hx
      obtain ⟨m, hm, hxm⟩ := Finset.mem_biUnion.mp hx
      rw [Finset.mem_Ico] at hm hxm
      have hNu : N ≤ groupOffset imbPosLen imbNegLen m := by
        have := two_mul_le_groupOffset one_le_imbPosLen one_le_imbNegLen m; omega
      have hvM := (strictMono_groupOffset one_le_imbPosLen one_le_imbNegLen).monotone
        (by omega : m + 1 ≤ N + K)
      rw [groupOffset_succ] at hvM
      have hpos : 0 < imbalancedBlockSeries x := by
        rw [imbalancedBlockSeries_eq_imb,
          recipBlockSeries_pos_of_mem one_le_imbPosLen one_le_imbNegLen hxm.1 hxm.2]
        positivity
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, by dsimp [imbNegLen] at hvM; omega⟩, hpos⟩
    have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ hn _ ↦
      le_of_lt (Finset.mem_filter.mp hn).2
    have hbi_eq : ∑ x ∈ (Finset.Ico N (N + K)).biUnion fp, imbalancedBlockSeries x = (K : ℝ) := by
      rw [Finset.sum_biUnion hdisj, Finset.sum_congr rfl (fun m _ ↦ sum_ico_pos_imbalanced m),
        Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one]
    linarith
  · obtain ⟨K, hK⟩ := exists_nat_gt (-B)
    set M := groupOffset imbPosLen imbNegLen (N + K)
    have hNM : N ≤ M := by
      have := two_mul_le_groupOffset one_le_imbPosLen one_le_imbNegLen (N + K); omega
    refine ⟨M, hNM, ?_⟩
    let fn : ℕ → Finset ℕ := fun m ↦
      Finset.Ico (groupOffset imbPosLen imbNegLen m + imbPosLen m)
        (groupOffset imbPosLen imbNegLen (m + 1))
    have hdisj : ((Finset.Ico N (N + K) : Finset ℕ) : Set ℕ).PairwiseDisjoint fn := by
      intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_
      rw [Finset.mem_Ico] at hxi hxj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have := (strictMono_groupOffset one_le_imbPosLen one_le_imbNegLen).monotone
          (by omega : i + 1 ≤ j)
        omega
      · have := (strictMono_groupOffset one_le_imbPosLen one_le_imbNegLen).monotone
          (by omega : j + 1 ≤ i)
        omega
    have hsub : (Finset.Ico N (N + K)).biUnion fn ⊆
        (Finset.Ico N M).filter (fun n ↦ imbalancedBlockSeries n ≤ 0) := by
      intro x hx
      obtain ⟨m, hm, hxm⟩ := Finset.mem_biUnion.mp hx
      rw [Finset.mem_Ico] at hm hxm
      have hNu : N ≤ groupOffset imbPosLen imbNegLen m := by
        have := two_mul_le_groupOffset one_le_imbPosLen one_le_imbNegLen m; omega
      have hvM := (strictMono_groupOffset one_le_imbPosLen one_le_imbNegLen).monotone
        (by omega : m + 1 ≤ N + K)
      have hneg : imbalancedBlockSeries x ≤ 0 := by
        rw [imbalancedBlockSeries_eq_imb,
          recipBlockSeries_neg_of_mem one_le_imbPosLen one_le_imbNegLen hxm.1 hxm.2]
        have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        linarith [one_div_pos.mpr this]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hneg⟩
    have hge_sum := Finset.sum_le_sum_of_subset_of_nonpos hsub fun _ hn _ ↦
      (Finset.mem_filter.mp hn).2
    have hbi_eq :
        ∑ x ∈ (Finset.Ico N (N + K)).biUnion fn, imbalancedBlockSeries x = -2 * (K : ℝ) := by
      rw [Finset.sum_biUnion hdisj, Finset.sum_congr rfl (fun m _ ↦ sum_ico_neg_imbalanced m),
        Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
      ring
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    linarith

/-- `imbalancedBlockSeries` is conditionally divergent. -/
theorem isConditionallyDivergent_imbalancedBlockSeries :
    IsConditionallyDivergent imbalancedBlockSeries := by
  refine isRiemannRearrangeable_imbalancedBlockSeries.isConditionallyDivergent_of_seriesDiverges ?_
  rw [imbalancedBlockSeries_eq_imb]
  exact seriesDiverges_recipBlockSeries_of_unbounded_pos one_le_imbPosLen one_le_imbNegLen
    fun N ↦ ⟨N, le_rfl, rfl⟩

private theorem negBlockEnd_prependZero_imbalanced (i : ℕ) :
    negBlockEnd (prependZero imbalancedBlockSeries) i = groupOffset imbPosLen imbNegLen i := by
  have ha_alt : HasAlternatingBlocks imbalancedBlockSeries := by
    rw [imbalancedBlockSeries_eq_imb]
    exact hasAlternatingBlocks_recipBlockSeries one_le_imbPosLen one_le_imbNegLen
  have hb_alt := hasAlternatingBlocks_prependZero_iff.mpr ha_alt
  have hb0 := prependZero_zero_nonpos imbalancedBlockSeries
  induction i with
  | zero =>
    change negBlockEnd (prependZero imbalancedBlockSeries) 0 = 0
    by_contra hne0
    have h1_mem : 1 ∈ negBlock (prependZero imbalancedBlockSeries) 0 := by
      rw [negBlock_eq_icc hb_alt 0, negBlockStart_zero hb_alt hb0, Finset.mem_Icc]; omega
    have h1_nonpos := nonpos_of_mem_negBlock hb_alt h1_mem
    have h1_pos : 0 < prependZero imbalancedBlockSeries 1 := by
      rw [prependZero_succ, imbalancedBlockSeries_eq_imb,
        recipBlockSeries_pos_of_mem one_le_imbPosLen one_le_imbNegLen (m := 0) (by simp)
          (by dsimp [imbPosLen]; simp)]
      positivity
    linarith
  | succ i ih =>
    let u := groupOffset imbPosLen imbNegLen i
    have hps : posBlockStart (prependZero imbalancedBlockSeries) i = u + 1 := by
      rw [posBlockStart_eq_negBlockEnd_succ hb_alt hb0 i, ih]
    have hpe : posBlockEnd (prependZero imbalancedBlockSeries) i = u + imbPosLen i := by
      set pe := posBlockEnd (prependZero imbalancedBlockSeries) i
      refine le_antisymm ?_ ?_
      · by_contra! hgt
        have hmem : u + imbPosLen i + 1 ∈ posBlock (prependZero imbalancedBlockSeries) i := by
          rw [posBlock_eq_icc hb_alt i, hps, Finset.mem_Icc]
          exact ⟨by dsimp [imbPosLen]; omega, hgt⟩
        have hpos := pos_of_mem_posBlock hb_alt hmem
        have hneg : prependZero imbalancedBlockSeries (u + imbPosLen i + 1) ≤ 0 := by
          rw [prependZero_succ, imbalancedBlockSeries_eq_imb,
            recipBlockSeries_neg_of_mem one_le_imbPosLen one_le_imbNegLen (m := i) le_rfl
              (by rw [groupOffset_succ]; dsimp [imbNegLen]; omega)]
          have : (0 : ℝ) < (i : ℝ) + 1 := by positivity
          linarith [one_div_pos.mpr this]
        linarith
      · by_contra! hlt
        have hn_idx := mem_negIndices_iff.mp (posBlockEnd_succ_mem_negIndices hb_alt i)
        have hle_ps : u + 1 ≤ pe := hps ▸ posBlockStart_le_posBlockEnd hb_alt i
        have hpos : 0 < prependZero imbalancedBlockSeries (pe + 1) := by
          rw [prependZero_succ, imbalancedBlockSeries_eq_imb,
            recipBlockSeries_pos_of_mem one_le_imbPosLen one_le_imbNegLen (m := i) (by omega) hlt]
          positivity
        linarith
    have hns : negBlockStart (prependZero imbalancedBlockSeries) (i + 1) = u + imbPosLen i + 1 := by
      rw [negBlockStart_succ_eq_posBlockEnd_succ hb_alt hb0 i, hpe]
    let v := groupOffset imbPosLen imbNegLen (i + 1)
    have hv_eq : v = u + (imbPosLen i + imbNegLen i) := groupOffset_succ imbPosLen imbNegLen i
    set ne := negBlockEnd (prependZero imbalancedBlockSeries) (i + 1)
    change ne = v
    refine le_antisymm ?_ ?_
    · by_contra! hgt
      have hmem : v + 1 ∈ negBlock (prependZero imbalancedBlockSeries) (i + 1) := by
        rw [negBlock_eq_icc hb_alt (i + 1), hns, Finset.mem_Icc]
        exact ⟨by dsimp [imbNegLen] at hv_eq; omega, hgt⟩
      have hnonpos := nonpos_of_mem_negBlock hb_alt hmem
      have hpos : 0 < prependZero imbalancedBlockSeries (v + 1) := by
        rw [prependZero_succ, imbalancedBlockSeries_eq_imb,
          recipBlockSeries_pos_of_mem one_le_imbPosLen one_le_imbNegLen (m := i + 1) le_rfl
            (by dsimp [imbPosLen]; omega)]
        positivity
      linarith
    · by_contra! hlt
      have hp_idx := mem_posIndices_iff.mp (negBlockEnd_succ_mem_posIndices hb_alt (i + 1))
      have hle_ns : u + imbPosLen i + 1 ≤ ne := hns ▸ negBlockStart_le_negBlockEnd hb_alt (i + 1)
      have hnonpos : prependZero imbalancedBlockSeries (ne + 1) ≤ 0 := by
        rw [prependZero_succ, imbalancedBlockSeries_eq_imb,
          recipBlockSeries_neg_of_mem one_le_imbPosLen one_le_imbNegLen (m := i) (by omega) hlt]
        have : (0 : ℝ) < (i : ℝ) + 1 := by positivity
        linarith [one_div_pos.mpr this]
      linarith

/-- The achievable Type R $\lambda$-permutation limit set of `imbalancedBlockSeries` is empty. -/
theorem typeRLambdaSumSet_imbalancedBlockSeries :
    typeRLambdaSumSet imbalancedBlockSeries = ∅ := by
  rw [← typeRLambdaSumSet_prependZero]
  refine Set.eq_empty_iff_forall_notMem.mpr fun r hr ↦ ?_
  let b := prependZero imbalancedBlockSeries
  obtain ⟨σ, hR, hB_ex, hlim⟩ := mem_typeRLambdaSumSet_iff.mp hr
  obtain ⟨C, hB⟩ := (hasBoundedBlockNumber_def σ).mp hB_ex
  have hC1 : 1 ≤ C := hB.one_le
  have ha_alt : HasAlternatingBlocks imbalancedBlockSeries := by
    rw [imbalancedBlockSeries_eq_imb]
    exact hasAlternatingBlocks_recipBlockSeries one_le_imbPosLen one_le_imbNegLen
  have hb_alt : HasAlternatingBlocks b := hasAlternatingBlocks_prependZero_iff.mpr ha_alt
  have hb0 : b 0 ≤ 0 := prependZero_zero_nonpos imbalancedBlockSeries
  have hupper : ∀ i : ℕ, permutedSumUpTo b σ (negBlockEnd b i) ≤ -(i : ℝ) + (C : ℝ) := by
    intro i
    have hup := permutedSumUpTo_negBlockEnd_orig_upper hb_alt hb0 hR hB i
    have horig : partialSumIic b (negBlockEnd b i) = -(i : ℝ) := by
      rw [partialSumIic_eq_partialSum_succ, negBlockEnd_prependZero_imbalanced i,
        partialSum_prependZero_succ, partialSum_imbalancedBlockSeries_offset]
    have hrng : posBlockRangeSum b i (i + C - 1) = (C : ℝ) := by
      rw [posBlockRangeSum_prependZero ha_alt, posBlockRangeSum_eq_sum ha_alt]
      have hcard : (Finset.Icc i (i + C - 1)).card = C := by rw [Nat.card_Icc]; omega
      rw [Finset.sum_congr rfl (fun k _ ↦ posBlockSum_imbalancedBlockSeries k),
        Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
    linarith
  have htend : Filter.Tendsto (fun i ↦ permutedSumUpTo b σ (negBlockEnd b i))
      Filter.atTop (nhds r) :=
    tendsto_permutedSumUpTo_of_injective (strictMono_negBlockEnd hb_alt).injective hlim
  obtain ⟨I₀, hI₀⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  obtain ⟨K, hK⟩ := exists_nat_gt ((C : ℝ) - r + 1)
  let i := max I₀ K
  have hdist : |permutedSumUpTo b σ (negBlockEnd b i) - r| < 1 := by
    simpa [Real.dist_eq] using hI₀ i (le_max_left I₀ K)
  have hlow : r - 1 < permutedSumUpTo b σ (negBlockEnd b i) := by linarith [(abs_lt.mp hdist).1]
  have hKi : (K : ℝ) ≤ (i : ℝ) := by exact_mod_cast le_max_right I₀ K
  linarith [hupper i]

/-! ### Exact Limit-Set Evaluations and Joint Realization of All Three Regimes -/

/-- The Type R $\lambda$-permutation limit set of `squareBlockSeries` is the singleton `{0}`. -/
theorem typeRLambdaSumSet_squareBlockSeries :
    typeRLambdaSumSet squareBlockSeries = {0} := by
  have hsub : (typeRLambdaSumSet squareBlockSeries).Subsingleton :=
    typeRLambdaSumSet_subsingleton isConditionallyDivergent_squareBlockSeries
      (Or.inl not_hasPosSubstantialProp_squareBlockSeries)
  exact Set.Subset.antisymm
    (fun r hr ↦ Set.mem_singleton_iff.mpr (hsub hr zero_mem_typeRLambdaSumSet_squareBlockSeries))
    (Set.singleton_subset_iff.mpr zero_mem_typeRLambdaSumSet_squareBlockSeries)

/-- The Type R $\lambda$-permutation limit set of `harmonicBlockSeries` is `Set.univ`. -/
theorem typeRLambdaSumSet_harmonicBlockSeries :
    typeRLambdaSumSet harmonicBlockSeries = Set.univ :=
  typeRLambdaSumSet_eq_univ isConditionallyDivergent_harmonicBlockSeries
    typeRLambdaSumSet_harmonicBlockSeries_nonempty
    hasPosSubstantialProp_harmonicBlockSeries
    hasNegSubstantialProp_harmonicBlockSeries

/-- Concrete conditionally divergent series exist realizing each of the three possible outcomes
`∅`, `{0}`, and `Set.univ` in the trichotomy for `typeRLambdaSumSet`. -/
theorem exists_conditionallyDivergent_all_three_regimes :
    (∃ a : ℕ → ℝ, IsConditionallyDivergent a ∧ typeRLambdaSumSet a = ∅) ∧
    (∃ a : ℕ → ℝ, IsConditionallyDivergent a ∧
      ¬ HasPosSubstantialProp a ∧ ¬ HasNegSubstantialProp a ∧
      typeRLambdaSumSet a = {0}) ∧
    (∃ a : ℕ → ℝ, IsConditionallyDivergent a ∧
      (typeRLambdaSumSet a).Nonempty ∧ HasPosSubstantialProp a ∧ HasNegSubstantialProp a ∧
      typeRLambdaSumSet a = Set.univ) :=
  ⟨⟨imbalancedBlockSeries, isConditionallyDivergent_imbalancedBlockSeries,
      typeRLambdaSumSet_imbalancedBlockSeries⟩,
   ⟨squareBlockSeries, isConditionallyDivergent_squareBlockSeries,
      not_hasPosSubstantialProp_squareBlockSeries, not_hasNegSubstantialProp_squareBlockSeries,
      typeRLambdaSumSet_squareBlockSeries⟩,
   ⟨harmonicBlockSeries, isConditionallyDivergent_harmonicBlockSeries,
      typeRLambdaSumSet_harmonicBlockSeries_nonempty,
      hasPosSubstantialProp_harmonicBlockSeries, hasNegSubstantialProp_harmonicBlockSeries,
      typeRLambdaSumSet_harmonicBlockSeries⟩⟩

end Papers.arxiv_2507_20062
