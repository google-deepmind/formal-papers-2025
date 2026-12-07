module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon,
   "Bounding User Contributions for User-Level Differentially Private Mean Estimation",
   arXiv:2502.04749 (v5), https://arxiv.org/abs/2502.04749v5. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04749.WorstCaseError
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal Clipping Threshold, Lemma III.4, and KKT Optimality

This module formalizes Subsection III-B (`bounding.tex:138-215`) of V. Arvind Rameshwar and
Anshoo Tandon, *Bounding User Contributions for User-Level Differentially Private Mean Estimation*
(`arXiv:2502.04749v5`):

1. **Order statistics and $T_\varepsilon$ (`bounding.tex:138`)**: `kthLargest`, counting bounds
   `exists_finset_card_eq_ge_kthLargest` and `card_filter_gt_kthLargest_le`, and `optThreshold`.
2. **Optimal clipping parameters $f^\star$ (`bounding.tex:141-148`)**:
   `optClippingParamsDimOne` ($d = 1$) and `optClippingParamsOfTwoLe` ($d \ge 2$).
3. **Lemma III.4 (`\label{lem:helper}`, `bounding.tex:152-158`) and errata**:
   repaired $d = 1$ midpoint symmetrization `exists_symmetric_clippingParams_dim_one_le`,
   `errata_lem_helper_naive_shift_invalid`, repaired $d \ge 2$ reduction
   `exists_zero_lower_clippingParams_of_two_le`, `a_le_sub_b_of_min_worstCaseError_of_two_le`,
   and counterexample `errata_lem_helper_d_ge_two_counterexample`.
4. **Simplified objectives and KKT optimality
   (`\label{eq:opt}`, `bounding.tex:159-215`)**: `worstCaseError_dim_one_of_symmetric_eq`,
   `worstCaseError_of_two_le_eq_simplified`, `IsOptLPFeasible`, `SatisfiesOptKKT`,
   `kkt_sufficient_for_optLP`, `lambdaTauStar`/`lambdaStar`/`muStar`, and
   `optAssignment_satisfiesOptKKT`.

## Main declarations

- `Papers.arxiv_2502_04749.kthLargest`, `Papers.arxiv_2502_04749.optThreshold`,
  `Papers.arxiv_2502_04749.exists_finset_card_eq_ge_kthLargest`,
  `Papers.arxiv_2502_04749.card_filter_gt_kthLargest_le`
- `Papers.arxiv_2502_04749.optClippingParamsDimOne`,
  `Papers.arxiv_2502_04749.optClippingParamsOfTwoLe`
- `Papers.arxiv_2502_04749.exists_symmetric_clippingParams_dim_one_le`,
  `Papers.arxiv_2502_04749.exists_zero_lower_clippingParams_of_two_le`,
  `Papers.arxiv_2502_04749.a_le_sub_b_of_min_worstCaseError_of_two_le`,
  `Papers.arxiv_2502_04749.errata_lem_helper_naive_shift_invalid`,
  `Papers.arxiv_2502_04749.errata_lem_helper_d_ge_two_counterexample`
- `Papers.arxiv_2502_04749.worstCaseError_dim_one_of_symmetric_eq`,
  `Papers.arxiv_2502_04749.worstCaseError_of_two_le_eq_simplified`,
  `Papers.arxiv_2502_04749.IsOptLPFeasible`, `Papers.arxiv_2502_04749.SatisfiesOptKKT`,
  `Papers.arxiv_2502_04749.kkt_sufficient_for_optLP`,
  `Papers.arxiv_2502_04749.lambdaTauStar`, `Papers.arxiv_2502_04749.lambdaStar`,
  `Papers.arxiv_2502_04749.muStar`, `Papers.arxiv_2502_04749.optAssignment_satisfiesOptKKT`

## Source correspondence

- `bounding.tex:138` ($T_\varepsilon$): `kthLargest`, `optThreshold`,
  `exists_finset_card_eq_ge_kthLargest`, `card_filter_gt_kthLargest_le`.
- `bounding.tex:141-148` ($f^\star$): `optClippingParamsDimOne`, `optClippingParamsOfTwoLe`.
- `bounding.tex:152-158`: `exists_symmetric_clippingParams_dim_one_le`,
  `exists_zero_lower_clippingParams_of_two_le`, `a_le_sub_b_of_min_worstCaseError_of_two_le`.
- `bounding.tex:159-215`:
  `worstCaseError_dim_one_of_symmetric_eq`, `worstCaseError_of_two_le_eq_simplified`,
  `IsOptLPFeasible`, `SatisfiesOptKKT`, `kkt_sufficient_for_optLP`,
  `optAssignment_satisfiesOptKKT`.

## Formalization Notes

- `bounding.tex:157`: shifting only $b \gets U - a$ fails $a \le b$ when $a > U/2$
  (`errata_lem_helper_naive_shift_invalid`); midpoint symmetrization repairs this.
- `bounding.tex:154`: for $d \ge 2$, minimality only requires $a_j^{(\ell)} \le U - b_j^{(\ell)}$
  (`a_le_sub_b_of_min_worstCaseError_of_two_le`), not $a_j^{(\ell)} = 0$
  (`errata_lem_helper_d_ge_two_counterexample`).
- `bounding.tex:187`: prints $d/\varepsilon$ instead of $1/\varepsilon$ for $d = 1$, and tied users
  at $U m_\ell = T_\varepsilon$ require fractional multipliers in $[0, 1/r]$ (`lambdaStar`,
  `optAssignment_satisfiesOptKKT`).
-/

public section

open Set
open scoped BigOperators

namespace Papers.arxiv_2502_04749

/-! ### Order statistics and optimal threshold $T_\varepsilon$ -/

/-- The $k$-th largest entry of `v : Fin L → ℝ` for $1 \le k \le L$, and `0` otherwise. -/
noncomputable def kthLargest {L : ℕ} (v : Fin L → ℝ) (k : ℕ) : ℝ :=
  if h : 1 ≤ k ∧ k ≤ L then TauCeti.orderStatistic ⟨L - k, by omega⟩ v else 0

/-- Unfolding formula for `kthLargest`. -/
lemma kthLargest_def {L : ℕ} (v : Fin L → ℝ) (k : ℕ) :
    kthLargest v k =
      if h : 1 ≤ k ∧ k ≤ L then TauCeti.orderStatistic ⟨L - k, by omega⟩ v else 0 := by
  unfold kthLargest; rfl

/-- When $k = 0$ or $L < k$, `kthLargest v k` equals `0`. -/
lemma kthLargest_eq_zero_of_not_mem {L : ℕ} (v : Fin L → ℝ) {k : ℕ} (hk : ¬ (1 ≤ k ∧ k ≤ L)) :
    kthLargest v k = 0 := by
  rw [kthLargest_def]; exact dite_eq_right_iff.mpr fun h ↦ absurd h hk

/-- Nonnegativity of `kthLargest` when all entries of `v` are nonnegative. -/
lemma kthLargest_nonneg {L : ℕ} {v : Fin L → ℝ} (hv : ∀ l : Fin L, 0 ≤ v l) (k : ℕ) :
    0 ≤ kthLargest v k := by
  rw [kthLargest_def]; split_ifs with h
  · rw [TauCeti.orderStatistic_def]; exact hv _
  · exact le_rfl

/-- For nonempty `Fin L`, the $1$-st largest entry equals the maximum of `v`. -/
lemma kthLargest_eq_sup'_of_one {L : ℕ} [NeZero L] (v : Fin L → ℝ) :
    kthLargest v 1 = Finset.univ.sup' Finset.univ_nonempty v := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  rw [kthLargest_def]; split_ifs with h
  · have hidx : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := by ext; simp
    rw [hidx, TauCeti.orderStatistic_last]
  · exact absurd ⟨le_rfl, Nat.succ_pos n⟩ h

/-- For nonempty `Fin L`, the $L$-th largest entry equals the minimum of `v`. -/
lemma kthLargest_eq_inf'_of_card {L : ℕ} [NeZero L] (v : Fin L → ℝ) :
    kthLargest v L = Finset.univ.inf' Finset.univ_nonempty v := by
  have hL : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
  rw [kthLargest_def]; split_ifs with h
  · have hidx : (⟨L - L, by omega⟩ : Fin L) = 0 := by ext; simp
    rw [hidx, TauCeti.orderStatistic_zero]
  · exact absurd ⟨hL, le_rfl⟩ h

private lemma card_filter_add_card_filter_not {L : ℕ} (p : Fin L → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card + (Finset.univ.filter fun l ↦ ¬ p l).card = L := by
  simpa [Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_add_card_filter_not p (s := (Finset.univ : Finset (Fin L)))

/-- Counting characterization of `kthLargest v k ≤ c` for $1 \le k \le L$. -/
lemma kthLargest_le_iff {L : ℕ} (v : Fin L → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkL : k ≤ L) (c : ℝ) :
    kthLargest v k ≤ c ↔ (Finset.univ.filter fun l : Fin L ↦ c < v l).card < k := by
  classical
  rw [kthLargest_def]; split_ifs with h
  · rw [TauCeti.orderStatistic_le_iff]
    have hsum := card_filter_add_card_filter_not (fun l : Fin L ↦ v l ≤ c)
    rw [show (Finset.univ.filter fun l : Fin L ↦ ¬ v l ≤ c) =
      Finset.univ.filter fun l : Fin L ↦ c < v l from by ext l; simp [not_le]] at hsum
    change L - k < (Finset.univ.filter fun l : Fin L ↦ v l ≤ c).card ↔
      (Finset.univ.filter fun l : Fin L ↦ c < v l).card < k
    omega
  · exact absurd ⟨hk1, hkL⟩ h

/-- Counting characterization of `c ≤ kthLargest v k` for $1 \le k \le L$. -/
lemma le_kthLargest_iff {L : ℕ} (v : Fin L → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkL : k ≤ L) (c : ℝ) :
    c ≤ kthLargest v k ↔ k ≤ (Finset.univ.filter fun l : Fin L ↦ c ≤ v l).card := by
  classical
  rw [← not_lt, kthLargest_def]; split_ifs with h
  · rw [TauCeti.orderStatistic_lt_iff]
    have hsum := card_filter_add_card_filter_not (fun l : Fin L ↦ v l < c)
    rw [show (Finset.univ.filter fun l : Fin L ↦ ¬ v l < c) =
      Finset.univ.filter fun l : Fin L ↦ c ≤ v l from by ext l; simp [not_lt]] at hsum
    change ¬ (L - k < (Finset.univ.filter fun l : Fin L ↦ v l < c).card) ↔
      k ≤ (Finset.univ.filter fun l : Fin L ↦ c ≤ v l).card
    omega
  · exact absurd ⟨hk1, hkL⟩ h

/-- If fewer than $k$ entries of `v` strictly exceed `c` (with $1 \le k \le L$), then
`kthLargest v k ≤ c`. -/
lemma kthLargest_le_of_card_lt {L : ℕ} {v : Fin L → ℝ} {k : ℕ} {c : ℝ}
    (hk1 : 1 ≤ k) (hkL : k ≤ L)
    (hcard : (Finset.univ.filter fun l : Fin L ↦ c < v l).card < k) :
    kthLargest v k ≤ c :=
  (kthLargest_le_iff v hk1 hkL c).mpr hcard

/-- If every entry of `v` is at most `c ≥ 0`, then `kthLargest v k ≤ c`. -/
lemma kthLargest_le_of_le {L : ℕ} {v : Fin L → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hv : ∀ l : Fin L, v l ≤ c) (k : ℕ) : kthLargest v k ≤ c := by
  by_cases hk : 1 ≤ k ∧ k ≤ L
  · refine kthLargest_le_of_card_lt hk.1 hk.2 ?_
    rw [show (Finset.univ.filter fun l : Fin L ↦ c < v l) = ∅ from by
      ext l; simp [not_lt.mpr (hv l)], Finset.card_empty]
    exact hk.1
  · rw [kthLargest_eq_zero_of_not_mem v hk]; exact hc

/-- For $1 \le k \le L$, there exist $k$ indices whose entries are at least `kthLargest v k`. -/
lemma exists_finset_card_eq_ge_kthLargest {L : ℕ} (v : Fin L → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkL : k ≤ L) :
    ∃ S : Finset (Fin L), S.card = k ∧ ∀ l ∈ S, kthLargest v k ≤ v l := by
  have hcard := (le_kthLargest_iff v hk1 hkL (kthLargest v k)).mp le_rfl
  obtain ⟨S, hsub, hScard⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨S, hScard, fun l hl ↦ (Finset.mem_filter.mp (hsub hl)).2⟩

/-- For $1 \le k \le L$, at most $k - 1$ indices strictly exceed `kthLargest v k`. -/
lemma card_filter_gt_kthLargest_le {L : ℕ} (v : Fin L → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkL : k ≤ L) :
    (Finset.univ.filter fun l : Fin L ↦ kthLargest v k < v l).card ≤ k - 1 := by
  have hlt := (kthLargest_le_iff v hk1 hkL (kthLargest v k)).mp le_rfl
  omega

/-- The optimal threshold $T_\varepsilon$: `0` if $\varepsilon < 2d / L$, and otherwise the
$\lceil 2d / \varepsilon \rceil$-th largest value in $\{U m_0, \dots, U m_{L-1}\}$. -/
noncomputable def optThreshold {L : ℕ} (m : Fin L → ℕ) (U ε : ℝ) (d : ℕ) : ℝ :=
  if ε < 2 * (d : ℝ) / (L : ℝ) then 0
  else kthLargest (fun l ↦ U * (m l : ℝ)) ⌈2 * (d : ℝ) / ε⌉₊

/-- Unfolding formula for `optThreshold`. -/
lemma optThreshold_def {L : ℕ} (m : Fin L → ℕ) (U ε : ℝ) (d : ℕ) :
    optThreshold m U ε d =
      if ε < 2 * (d : ℝ) / (L : ℝ) then 0
      else kthLargest (fun l ↦ U * (m l : ℝ)) ⌈2 * (d : ℝ) / ε⌉₊ := by
  unfold optThreshold; rfl

/-- When $0 \le U$, the optimal threshold $T_\varepsilon$ is nonnegative. -/
lemma optThreshold_nonneg {L : ℕ} (m : Fin L → ℕ) {U : ℝ} (hU : 0 ≤ U) (ε : ℝ) (d : ℕ) :
    0 ≤ optThreshold m U ε d := by
  rw [optThreshold_def]; split_ifs
  · exact le_rfl
  · exact kthLargest_nonneg (fun l ↦ mul_nonneg hU (Nat.cast_nonneg (m l))) _

/-- Characterization of `optThreshold` when $\varepsilon < 2d/L$. -/
lemma optThreshold_eq_zero_of_lt {L : ℕ} (m : Fin L → ℕ) (U : ℝ) {ε : ℝ} {d : ℕ}
    (hε : ε < 2 * (d : ℝ) / (L : ℝ)) : optThreshold m U ε d = 0 := by
  rw [optThreshold_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hε h

/-- Characterization of `optThreshold` when $2d / L \le \varepsilon$. -/
lemma optThreshold_eq_kthLargest {L : ℕ} (m : Fin L → ℕ) (U : ℝ) {ε : ℝ} {d : ℕ}
    (hε : 2 * (d : ℝ) / (L : ℝ) ≤ ε) :
    optThreshold m U ε d = kthLargest (fun l ↦ U * (m l : ℝ)) ⌈2 * (d : ℝ) / ε⌉₊ := by
  rw [optThreshold_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hε)

/-! ### Optimal clipping parameters $f^\star$ -/

/-- Optimal clipping parameters for $d = 1$:
$a_j^{(\ell)} = \max\left\{\frac{U m_\ell - T_\varepsilon}{2 m_\ell}, 0\right\}$ and
$b_j^{(\ell)} = \min\left\{\frac{U m_\ell + T_\varepsilon}{2 m_\ell}, U\right\}$. -/
noncomputable def optClippingParamsDimOne {L : ℕ} (m : Fin L → ℕ) (U ε : ℝ) (hU : 0 ≤ U) :
    ClippingParams L m U where
  a l _ := max ((U * (m l : ℝ) - optThreshold m U ε 1) / (2 * (m l : ℝ))) 0
  b l _ := min ((U * (m l : ℝ) + optThreshold m U ε 1) / (2 * (m l : ℝ))) U
  a_nonneg _ _ := le_max_right _ 0
  a_le_b l j := by
    have hm_pos : (0 : ℝ) < (m l : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
    have hT : 0 ≤ optThreshold m U ε 1 := optThreshold_nonneg m hU ε 1
    have hden : 0 < 2 * (m l : ℝ) := by positivity
    have h1 : (U * (m l : ℝ) - optThreshold m U ε 1) / (2 * (m l : ℝ)) ≤
        (U * (m l : ℝ) + optThreshold m U ε 1) / (2 * (m l : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) hden.le
    have h2 : (U * (m l : ℝ) - optThreshold m U ε 1) / (2 * (m l : ℝ)) ≤ U := by
      rw [div_le_iff₀ hden]; nlinarith [hU, hm_pos, hT]
    have h3 : 0 ≤ (U * (m l : ℝ) + optThreshold m U ε 1) / (2 * (m l : ℝ)) :=
      div_nonneg (add_nonneg (mul_nonneg hU hm_pos.le) hT) hden.le
    exact max_le (le_min h1 h2) (le_min h3 hU)
  b_le_U _ _ := min_le_right _ U

/-- Evaluation formula for the lower radii of `optClippingParamsDimOne`. -/
@[simp]
lemma optClippingParamsDimOne_a_apply {L : ℕ} (m : Fin L → ℕ) (U ε : ℝ) (hU : 0 ≤ U)
    (l : Fin L) (j : Fin (m l)) :
    (optClippingParamsDimOne m U ε hU).a l j =
      max ((U * (m l : ℝ) - optThreshold m U ε 1) / (2 * (m l : ℝ))) 0 := by
  unfold optClippingParamsDimOne; rfl

/-- Evaluation formula for the upper radii of `optClippingParamsDimOne`. -/
@[simp]
lemma optClippingParamsDimOne_b_apply {L : ℕ} (m : Fin L → ℕ) (U ε : ℝ) (hU : 0 ≤ U)
    (l : Fin L) (j : Fin (m l)) :
    (optClippingParamsDimOne m U ε hU).b l j =
      min ((U * (m l : ℝ) + optThreshold m U ε 1) / (2 * (m l : ℝ))) U := by
  unfold optClippingParamsDimOne; rfl

/-- Symmetry of the $d = 1$ optimal clipping intervals: $a_j^{(\ell)} + b_j^{(\ell)} = U$. -/
lemma optClippingParamsDimOne_symm {L : ℕ} (m : Fin L → ℕ) (U ε : ℝ) (hU : 0 ≤ U)
    (l : Fin L) (j : Fin (m l)) :
    (optClippingParamsDimOne m U ε hU).a l j +
      (optClippingParamsDimOne m U ε hU).b l j = U := by
  have hm_ne : (m l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt))
  rw [optClippingParamsDimOne_a_apply, optClippingParamsDimOne_b_apply]
  have hsum : (U * (m l : ℝ) - optThreshold m U ε 1) / (2 * (m l : ℝ)) +
      (U * (m l : ℝ) + optThreshold m U ε 1) / (2 * (m l : ℝ)) = U := by
    field_simp [hm_ne]; ring
  rcases le_total ((U * (m l : ℝ) - optThreshold m U ε 1) / (2 * (m l : ℝ))) 0 with hle | hge
  · rw [max_eq_right hle, min_eq_right (by linarith [hsum]), zero_add]
  · rw [max_eq_left hge, min_eq_left (by linarith [hsum]), hsum]

/-- Per-user lower-radius sum for `optClippingParamsDimOne`:
$\sum_{j=1}^{m_\ell} a_j^{(\ell)} = \max\left\{\frac{U m_\ell - T_\varepsilon}{2}, 0\right\}$. -/
lemma optClippingParamsDimOne_sum_a {L : ℕ} (m : Fin L → ℕ) (U ε : ℝ) (hU : 0 ≤ U)
    (l : Fin L) :
    (∑ j : Fin (m l), (optClippingParamsDimOne m U ε hU).a l j) =
      max ((U * (m l : ℝ) - optThreshold m U ε 1) / 2) 0 := by
  by_cases hm0 : m l = 0
  · have hT : 0 ≤ optThreshold m U ε 1 := optThreshold_nonneg m hU ε 1
    rw [Finset.sum_eq_zero (fun j _ ↦ Fin.elim0 (hm0 ▸ j)), hm0, Nat.cast_zero, mul_zero,
      zero_sub, eq_comm, max_eq_right_iff]
    linarith
  · have hm_pos : (0 : ℝ) < (m l : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    simp only [optClippingParamsDimOne_a_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [mul_max_of_nonneg _ _ hm_pos.le, mul_zero]
    congr 1; field_simp [hm_pos.ne']

/-- Optimal clipping parameters for $d \ge 2$:
$a_j^{(\ell)} = 0$ and $b_j^{(\ell)} = \min\left\{\frac{T_\varepsilon}{m_\ell}, U\right\}$. -/
noncomputable def optClippingParamsOfTwoLe {L : ℕ} (m : Fin L → ℕ) (U ε : ℝ) (d : ℕ)
    (hU : 0 ≤ U) : ClippingParams L m U where
  a _ _ := 0
  b l _ := min (optThreshold m U ε d / (m l : ℝ)) U
  a_nonneg _ _ := le_rfl
  a_le_b l _ := le_min (div_nonneg (optThreshold_nonneg m hU ε d) (Nat.cast_nonneg (m l))) hU
  b_le_U _ _ := min_le_right _ U

/-- Evaluation formula for the lower radii of `optClippingParamsOfTwoLe`. -/
@[simp]
lemma optClippingParamsOfTwoLe_a_apply {L : ℕ} (m : Fin L → ℕ) (U ε : ℝ) (d : ℕ)
    (hU : 0 ≤ U) (l : Fin L) (j : Fin (m l)) :
    (optClippingParamsOfTwoLe m U ε d hU).a l j = 0 := by
  unfold optClippingParamsOfTwoLe; rfl

/-- Evaluation formula for the upper radii of `optClippingParamsOfTwoLe`. -/
@[simp]
lemma optClippingParamsOfTwoLe_b_apply {L : ℕ} (m : Fin L → ℕ) (U ε : ℝ) (d : ℕ)
    (hU : 0 ≤ U) (l : Fin L) (j : Fin (m l)) :
    (optClippingParamsOfTwoLe m U ε d hU).b l j =
      min (optThreshold m U ε d / (m l : ℝ)) U := by
  unfold optClippingParamsOfTwoLe; rfl

/-- Per-user complementary upper-radius sum for `optClippingParamsOfTwoLe`:
$\sum_{j=1}^{m_\ell} (U - b_j^{(\ell)}) = \max\{U m_\ell - T_\varepsilon, 0\}$. -/
lemma optClippingParamsOfTwoLe_sum_sub_b {L : ℕ} (m : Fin L → ℕ) (U ε : ℝ) (d : ℕ)
    (hU : 0 ≤ U) (l : Fin L) :
    (∑ j : Fin (m l), (U - (optClippingParamsOfTwoLe m U ε d hU).b l j)) =
      max (U * (m l : ℝ) - optThreshold m U ε d) 0 := by
  by_cases hm0 : m l = 0
  · have hT : 0 ≤ optThreshold m U ε d := optThreshold_nonneg m hU ε d
    rw [Finset.sum_eq_zero (fun j _ ↦ Fin.elim0 (hm0 ▸ j)), hm0, Nat.cast_zero, mul_zero,
      zero_sub, eq_comm, max_eq_right_iff]
    linarith
  · have hm_pos : (0 : ℝ) < (m l : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    simp only [optClippingParamsOfTwoLe_b_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rcases le_total (optThreshold m U ε d / (m l : ℝ)) U with hle | hge
    · rw [min_eq_left hle, max_eq_left (sub_nonneg.mpr ((div_le_iff₀ hm_pos).mp hle))]
      field_simp [hm_pos.ne']
    · rw [min_eq_right hge, sub_self, mul_zero,
        max_eq_right (sub_nonpos.mpr ((le_div_iff₀ hm_pos).mp hge))]

/-! ### Symmetrization and zero-lower-radius reductions -/

/-- Repaired $d = 1$ symmetrization: midpoint shift
$a_j^{(\ell),\prime} = \frac{U + a_j^{(\ell)} - b_j^{(\ell)}}{2}$,
$b_j^{(\ell),\prime} = \frac{U - a_j^{(\ell)} + b_j^{(\ell)}}{2}$ yields symmetric intervals
($a' + b' = U$) without increasing `worstCaseError` or `paperWorstCaseErrorDimOne`. -/
theorem exists_symmetric_clippingParams_dim_one_le {L : ℕ} [NeZero L] {m : Fin L → ℕ}
    (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) (P : ClippingParams L m U) :
    ∃ Q : ClippingParams L m U,
      (∀ l j, Q.a l j + Q.b l j = U) ∧
      worstCaseError U ε (clippedMeanEstimator (d := 1) Q) ≤
        worstCaseError U ε (clippedMeanEstimator (d := 1) P) ∧
      paperWorstCaseErrorDimOne U ε Q ≤ paperWorstCaseErrorDimOne U ε P := by
  let Q : ClippingParams L m U :=
    { a := fun l j ↦ (U + P.a l j - P.b l j) / 2
      b := fun l j ↦ (U - P.a l j + P.b l j) / 2
      a_nonneg := fun l j ↦ by linarith [P.a_nonneg l j, P.b_le_U l j]
      a_le_b := fun l j ↦ by linarith [P.a_le_b l j]
      b_le_U := fun l j ↦ by linarith [P.a_nonneg l j, P.b_le_U l j] }
  have hsym : ∀ l j, Q.a l j + Q.b l j = U := fun l j ↦ by dsimp [Q]; ring
  have hnoise : noiseError U ε (clippedMeanEstimator (d := 1) Q) =
      noiseError U ε (clippedMeanEstimator (d := 1) P) := by
    rw [noiseError_clippedMeanEstimator_dim_one hm hU hε Q,
      noiseError_clippedMeanEstimator_dim_one hm hU hε P]
    simp_rw [show ∀ l j, Q.b l j - Q.a l j = P.b l j - P.a l j from fun l j ↦ by dsimp [Q]; ring]
  have htot_nonneg : (0 : ℝ) ≤ (totalSamples m : ℝ) := Nat.cast_nonneg (totalSamples m)
  refine ⟨Q, hsym, ?_, ?_⟩
  · rw [worstCaseError_def, worstCaseError_def, hnoise,
      biasError_clippedMeanEstimator_dim_one hU.le Q,
      biasError_clippedMeanEstimator_dim_one hU.le P]
    refine add_le_add_left (div_le_div_of_nonneg_right ?_ htot_nonneg) _
    have hQa : (∑ l : Fin L, ∑ j : Fin (m l), Q.a l j) =
        (∑ l : Fin L, ∑ j : Fin (m l), P.a l j +
          ∑ l : Fin L, ∑ j : Fin (m l), (U - P.b l j)) / 2 := by
      dsimp [Q]; rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hQb : (∑ l : Fin L, ∑ j : Fin (m l), (U - Q.b l j)) =
        ∑ l : Fin L, ∑ j : Fin (m l), Q.a l j :=
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by linarith [hsym l j]
    rw [hQb, max_self, hQa]
    linarith [le_max_left (∑ l : Fin L, ∑ j : Fin (m l), P.a l j)
        (∑ l : Fin L, ∑ j : Fin (m l), (U - P.b l j)),
      le_max_right (∑ l : Fin L, ∑ j : Fin (m l), P.a l j)
        (∑ l : Fin L, ∑ j : Fin (m l), (U - P.b l j))]
  · rw [paperWorstCaseErrorDimOne_def, paperWorstCaseErrorDimOne_def,
      ← noiseError_clippedMeanEstimator_dim_one hm hU hε Q,
      ← noiseError_clippedMeanEstimator_dim_one hm hU hε P, hnoise]
    refine add_le_add_left (div_le_div_of_nonneg_right ?_ htot_nonneg) _
    refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rw [show U - Q.b l j = Q.a l j from by linarith [hsym l j], max_self,
      show Q.a l j = (P.a l j + (U - P.b l j)) / 2 from by dsimp [Q]; ring]
    linarith [le_max_left (P.a l j) (U - P.b l j), le_max_right (P.a l j) (U - P.b l j)]

/-- Failure of the one-sided shift $b \gets b - (a + b - U)$ when $a > U/2$: the shifted upper
endpoint becomes strictly smaller than $a$, violating $a \le b$. -/
theorem errata_lem_helper_naive_shift_invalid :
    ∃ (U : ℝ) (P : ClippingParams 1 (fun _ ↦ 1) U),
      0 < U ∧ U < P.a 0 0 + P.b 0 0 ∧ P.b 0 0 - (P.a 0 0 + P.b 0 0 - U) < P.a 0 0 := by
  let P : ClippingParams 1 (fun _ ↦ 1) 2 :=
    { a := fun _ _ ↦ 3 / 2, b := fun _ _ ↦ 3 / 2,
      a_nonneg := fun _ _ ↦ by norm_num, a_le_b := fun _ _ ↦ by norm_num,
      b_le_U := fun _ _ ↦ by norm_num }
  exact ⟨2, P, by norm_num, by dsimp [P]; norm_num, by dsimp [P]; norm_num⟩

/-- Repaired $d \ge 2$ lower-radius reduction: setting $a_j^{(\ell)} = 0$ with $b_j^{(\ell)}$
unchanged preserves validity and does not increase $E_{\overline{f}}^{(d)}$. -/
theorem exists_zero_lower_clippingParams_of_two_le {L d : ℕ} [NeZero L] [NeZero d] (hd : 2 ≤ d)
    {m : Fin L → ℕ} (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε)
    (P : ClippingParams L m U) :
    ∃ Q : ClippingParams L m U, (∀ l j, Q.a l j = 0) ∧
      worstCaseError U ε (clippedMeanEstimator (d := d) Q) ≤
        worstCaseError U ε (clippedMeanEstimator (d := d) P) := by
  let Q : ClippingParams L m U :=
    { a := fun _ _ ↦ 0, b := P.b, a_nonneg := fun _ _ ↦ le_rfl,
      a_le_b := fun l j ↦ P.b_nonneg l j, b_le_U := P.b_le_U }
  refine ⟨Q, fun _ _ ↦ rfl, ?_⟩
  rw [worstCaseError_clippedMeanEstimator_of_two_le hd hm hU hε Q,
    worstCaseError_clippedMeanEstimator_of_two_le hd hm hU hε P]
  refine add_le_add_left (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (α := ℝ) _)) _
  refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  exact max_le (le_max_of_le_right (sub_nonneg.mpr (P.b_le_U l j)))
    (le_max_right (P.a l j) (U - P.b l j))

/-- Necessary condition for $d \ge 2$ optimality: any minimizer of $E_{\overline{f}}^{(d)}$ must
satisfy $a_j^{(\ell)} \le U - b_j^{(\ell)}$ for all $\ell$ and $j$. -/
theorem a_le_sub_b_of_min_worstCaseError_of_two_le {L d : ℕ} [NeZero L] [NeZero d] (hd : 2 ≤ d)
    {m : Fin L → ℕ} (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε)
    (P : ClippingParams L m U)
    (hmin : ∀ Q : ClippingParams L m U,
      worstCaseError U ε (clippedMeanEstimator (d := d) P) ≤
        worstCaseError U ε (clippedMeanEstimator (d := d) Q)) :
    ∀ l j, P.a l j ≤ U - P.b l j := by
  intro l₀ j₀
  by_contra hlt
  rw [not_le] at hlt
  let Q : ClippingParams L m U :=
    { a := fun _ _ ↦ 0, b := P.b, a_nonneg := fun _ _ ↦ le_rfl,
      a_le_b := fun l j ↦ P.b_nonneg l j, b_le_U := P.b_le_U }
  have hQ_lt : worstCaseError U ε (clippedMeanEstimator (d := d) Q) <
      worstCaseError U ε (clippedMeanEstimator (d := d) P) := by
    rw [worstCaseError_clippedMeanEstimator_of_two_le hd hm hU hε Q,
      worstCaseError_clippedMeanEstimator_of_two_le hd hm hU hε P]
    refine add_lt_add_left (div_lt_div_of_pos_right ?_
      (Nat.cast_pos.mpr (totalSamples_pos hm))) _
    refine Finset.sum_lt_sum (fun l _ ↦ Finset.sum_le_sum fun j _ ↦
      max_le (le_max_of_le_right (sub_nonneg.mpr (P.b_le_U l j)))
        (le_max_right (P.a l j) (U - P.b l j))) ?_
    refine ⟨l₀, Finset.mem_univ l₀, Finset.sum_lt_sum (fun j _ ↦
      max_le (le_max_of_le_right (sub_nonneg.mpr (P.b_le_U l₀ j)))
        (le_max_right (P.a l₀ j) (U - P.b l₀ j))) ?_⟩
    refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
    dsimp [Q]; rw [max_eq_right (sub_nonneg.mpr (P.b_le_U l₀ j₀)), max_eq_left hlt.le]; exact hlt
  exact (not_le_of_gt hQ_lt) (hmin Q)

/-- Counterexample showing $a_j^{(\ell)} = 0$ is not necessary for $d \ge 2$ optimality: for
$d = 2, L = 2, m = (2, 1), U = 2, \varepsilon = 2$, taking $a_0^{(0)} = 1 \ne 0$ with
$b^{(0)} = (1, 1)$ and $b^{(1)} = (2)$ achieves the same global minimum $2$. -/
theorem errata_lem_helper_d_ge_two_counterexample :
    ∃ (P_alt : ClippingParams 2 ![2, 1] 2),
      P_alt.a 0 ⟨0, by decide⟩ ≠ 0 ∧
      worstCaseError 2 2
        (clippedMeanEstimator (d := 2) (optClippingParamsOfTwoLe ![2, 1] 2 2 2 (by norm_num))) =
        2 ∧
      worstCaseError 2 2 (clippedMeanEstimator (d := 2) P_alt) = 2 ∧
      (∀ P : ClippingParams 2 ![2, 1] 2,
        worstCaseError 2 2 (clippedMeanEstimator (d := 2) P_alt) ≤
          worstCaseError 2 2 (clippedMeanEstimator (d := 2) P)) := by
  let m : Fin 2 → ℕ := ![2, 1]
  have hm : ∀ l : Fin 2, 0 < m l := fun l ↦ by fin_cases l <;> decide
  have hT : optThreshold m 2 2 2 = 2 := by
    rw [optThreshold_eq_kthLargest m 2 (by norm_num),
      show ⌈2 * ((2 : ℕ) : ℝ) / (2 : ℝ)⌉₊ = 2 from by
        rw [show (2 * ((2 : ℕ) : ℝ) / (2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast],
      kthLargest_eq_inf'_of_card]
    refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 1)).trans (by simp [m]))
      (Finset.le_inf' _ _ fun l _ ↦ by fin_cases l <;> norm_num [m])
  let Q := optClippingParamsOfTwoLe m 2 2 2 (by norm_num)
  have hQb0 : ∀ j : Fin (m 0), Q.b 0 j = 1 := fun j ↦ by
    rw [optClippingParamsOfTwoLe_b_apply, hT]; norm_num [m]
  have hQb1 : ∀ j : Fin (m 1), Q.b 1 j = 2 := fun j ↦ by
    rw [optClippingParamsOfTwoLe_b_apply, hT]; norm_num [m]
  have hQsum0 : (∑ j : Fin (m 0), Q.b 0 j) = 2 := by simp_rw [hQb0]; norm_num [m]
  have hQsum1 : (∑ j : Fin (m 1), Q.b 1 j) = 2 := by simp_rw [hQb1]; norm_num [m]
  let P_alt : ClippingParams 2 m 2 :=
    { a := fun l j ↦ if l = 0 ∧ j.val = 0 then 1 else 0, b := Q.b,
      a_nonneg := fun l j ↦ by split_ifs <;> norm_num,
      a_le_b := fun l j ↦ by
        fin_cases l <;> dsimp only
        · change _ ≤ Q.b 0 j; rw [hQb0 j]; split_ifs <;> norm_num
        · change _ ≤ Q.b 1 j; rw [hQb1 j]; split_ifs <;> norm_num,
      b_le_U := Q.b_le_U }
  have htot : (totalSamples m : ℝ) = 3 := by
    rw [totalSamples_def, Fin.sum_univ_two]; norm_num [m]
  have hQ_sup :
      (Finset.univ.sup' Finset.univ_nonempty fun l : Fin 2 ↦ ∑ j : Fin (m l), Q.b l j) = 2 :=
    le_antisymm (Finset.sup'_le _ _ fun l _ ↦ by
        fin_cases l <;> dsimp only <;> [exact hQsum0.le; exact hQsum1.le])
      (hQsum1.symm.le.trans (Finset.le_sup' (fun l : Fin 2 ↦ ∑ j : Fin (m l), Q.b l j)
        (Finset.mem_univ 1)))
  have hQ_err : worstCaseError 2 2 (clippedMeanEstimator (d := 2) Q) = 2 := by
    rw [worstCaseError_clippedMeanEstimator_of_two_le (by norm_num) hm (by norm_num) (by norm_num)
      Q, htot, hQ_sup, Fin.sum_univ_two]
    have hs0 : (∑ j : Fin (m 0), max (Q.a 0 j) (2 - Q.b 0 j)) = 2 := by
      simp_rw [hQb0]; simp [Q]; norm_num [m]
    have hs1 : (∑ j : Fin (m 1), max (Q.a 1 j) (2 - Q.b 1 j)) = 0 := by
      simp_rw [hQb1]; simp [Q]
    rw [hs0, hs1]; norm_num
  have hP_alt_err : worstCaseError 2 2 (clippedMeanEstimator (d := 2) P_alt) = 2 := by
    rw [worstCaseError_clippedMeanEstimator_of_two_le (by norm_num) hm (by norm_num) (by norm_num)
      P_alt, htot, show (Finset.univ.sup' Finset.univ_nonempty fun l : Fin 2 ↦
        ∑ j : Fin (m l), P_alt.b l j) = 2 from hQ_sup, Fin.sum_univ_two]
    have hm0 : m 0 = 2 := rfl
    have hs0 : (∑ j : Fin (m 0), max (P_alt.a 0 j) (2 - P_alt.b 0 j)) = 2 := by
      rw [Fintype.sum_equiv (Fin.castOrderIso hm0).toEquiv
        (fun j : Fin (m 0) ↦ max (P_alt.a 0 j) (2 - P_alt.b 0 j))
        (fun j : Fin 2 ↦ max (P_alt.a 0 (Fin.cast hm0.symm j))
          (2 - P_alt.b 0 (Fin.cast hm0.symm j))) fun _ ↦ rfl, Fin.sum_univ_two]
      simp only [P_alt, hQb0]; norm_num
    have hs1 : (∑ j : Fin (m 1), max (P_alt.a 1 j) (2 - P_alt.b 1 j)) = 0 := by
      simp [P_alt, hQb1]
    rw [hs0, hs1]; norm_num
  have hmin : ∀ P : ClippingParams 2 m 2,
      2 ≤ worstCaseError 2 2 (clippedMeanEstimator (d := 2) P) := by
    intro P
    rw [worstCaseError_clippedMeanEstimator_of_two_le (by norm_num) hm (by norm_num) (by norm_num)
      P, htot]
    have hbias : ∑ l : Fin 2, ∑ j : Fin (m l), (2 - P.b l j) ≤
        ∑ l : Fin 2, ∑ j : Fin (m l), max (P.a l j) (2 - P.b l j) :=
      Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun j _ ↦ le_max_right _ _
    have hsum_b : (∑ l : Fin 2, ∑ j : Fin (m l), P.b l j) ≤
        2 * Finset.univ.sup' Finset.univ_nonempty fun l : Fin 2 ↦ ∑ j : Fin (m l), P.b l j := by
      rw [Fin.sum_univ_two]
      linarith [Finset.le_sup' (fun l : Fin 2 ↦ ∑ j : Fin (m l), P.b l j) (Finset.mem_univ 0),
        Finset.le_sup' (fun l : Fin 2 ↦ ∑ j : Fin (m l), P.b l j) (Finset.mem_univ 1)]
    have hsum_sub : (∑ l : Fin 2, ∑ j : Fin (m l), (2 - P.b l j)) =
        6 - ∑ l : Fin 2, ∑ j : Fin (m l), P.b l j := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Fin.sum_univ_two]
      norm_num [m]
    nlinarith [hbias, hsum_b, hsum_sub]
  exact ⟨P_alt, by simp [P_alt], hQ_err, hP_alt_err, fun P ↦ by rw [hP_alt_err]; exact hmin P⟩

/-! ### Simplified objectives and LP / KKT optimality -/

/-- Simplified worst-case error formula in dimension $d = 1$ for symmetric clipping intervals
$a_j^{(\ell)} + b_j^{(\ell)} = U$. -/
theorem worstCaseError_dim_one_of_symmetric_eq {L : ℕ} [NeZero L] {m : Fin L → ℕ}
    (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε)
    (P : ClippingParams L m U) (hsym : ∀ l j, P.a l j + P.b l j = U) :
    worstCaseError U ε (clippedMeanEstimator (d := 1) P) =
      ((∑ l : Fin L, ∑ j : Fin (m l), P.a l j) +
        (1 / ε) * (Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦
          U * (m l : ℝ) - 2 * ∑ j : Fin (m l), P.a l j)) / (totalSamples m : ℝ) := by
  rw [worstCaseError_clippedMeanEstimator_dim_one_eq_of_symmetric hm hU hε P hsym,
    paperWorstCaseErrorDimOne_def]
  have hmax : ∀ l j, max (P.a l j) (U - P.b l j) = P.a l j := fun l j ↦ by
    rw [show U - P.b l j = P.a l j from by linarith [hsym l j], max_self]
  have hdiff : ∀ l : Fin L, (∑ j : Fin (m l), (P.b l j - P.a l j)) =
      U * (m l : ℝ) - 2 * ∑ j : Fin (m l), P.a l j := fun l ↦ by
    simp_rw [show ∀ j : Fin (m l), P.b l j - P.a l j = U - 2 * P.a l j from
        fun j ↦ by linarith [hsym l j],
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  simp_rw [hmax, hdiff]; ring

/-- Simplified worst-case error formula for $d \ge 2$ and zero lower radii $a_j^{(\ell)} = 0$. -/
theorem worstCaseError_of_two_le_eq_simplified {L d : ℕ} [NeZero L] [NeZero d] (hd : 2 ≤ d)
    {m : Fin L → ℕ} (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε)
    (P : ClippingParams L m U) (ha : ∀ l j, P.a l j = 0) :
    worstCaseError U ε (clippedMeanEstimator (d := d) P) =
      ((∑ l : Fin L, ∑ j : Fin (m l), (U - P.b l j)) +
        (2 * (d : ℝ) / ε) * (Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦
          U * (m l : ℝ) - ∑ j : Fin (m l), (U - P.b l j))) / (totalSamples m : ℝ) := by
  rw [worstCaseError_clippedMeanEstimator_of_two_le hd hm hU hε P]
  have hmax : ∀ l j, max (P.a l j) (U - P.b l j) = U - P.b l j := fun l j ↦ by
    rw [ha l j, max_eq_right (sub_nonneg.mpr (P.b_le_U l j))]
  have hsum : ∀ l : Fin L, (∑ j : Fin (m l), P.b l j) =
      U * (m l : ℝ) - ∑ j : Fin (m l), (U - P.b l j) := fun l ↦ by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  simp_rw [hmax, hsum]; ring

/-- Feasibility predicate for the generalized linear program
$\min \sum_\ell S_\ell + \frac{c}{\varepsilon} \tau$ subject to
$U m_\ell - r S_\ell \le \tau$, $S_\ell \ge 0$, $\tau \ge 0$. -/
def IsOptLPFeasible {L : ℕ} (m : Fin L → ℕ) (U r : ℝ) (S : Fin L → ℝ) (τ : ℝ) : Prop :=
  (∀ l : Fin L, U * (m l : ℝ) - r * S l ≤ τ) ∧ (∀ l : Fin L, 0 ≤ S l) ∧ 0 ≤ τ

/-- Unfolding formula for `IsOptLPFeasible`. -/
lemma isOptLPFeasible_def {L : ℕ} (m : Fin L → ℕ) (U r : ℝ) (S : Fin L → ℝ) (τ : ℝ) :
    IsOptLPFeasible m U r S τ =
      ((∀ l : Fin L, U * (m l : ℝ) - r * S l ≤ τ) ∧ (∀ l : Fin L, 0 ≤ S l) ∧ 0 ≤ τ) := by
  unfold IsOptLPFeasible; rfl

/-- Characterization of `IsOptLPFeasible`. -/
@[simp, grind =]
lemma isOptLPFeasible_iff {L : ℕ} (m : Fin L → ℕ) (U r : ℝ) (S : Fin L → ℝ) (τ : ℝ) :
    IsOptLPFeasible m U r S τ ↔
      (∀ l : Fin L, U * (m l : ℝ) - r * S l ≤ τ) ∧ (∀ l : Fin L, 0 ≤ S l) ∧ 0 ≤ τ := by
  rw [isOptLPFeasible_def]

/-- Karush--Kuhn--Tucker stationarity and complementary slackness conditions for the generalized
clipping linear program with constraint slope $r$ and noise weight $c / \varepsilon$. -/
def SatisfiesOptKKT {L : ℕ} (m : Fin L → ℕ) (U r c ε : ℝ)
    (S : Fin L → ℝ) (τ lambdaTau : ℝ) (lam mu : Fin L → ℝ) : Prop :=
  0 ≤ lambdaTau ∧ (∀ l : Fin L, 0 ≤ lam l) ∧ (∀ l : Fin L, 0 ≤ mu l) ∧
  lambdaTau + ∑ l : Fin L, lam l = c / ε ∧ (∀ l : Fin L, r * lam l + mu l = 1) ∧
  lambdaTau * τ = 0 ∧ (∀ l : Fin L, lam l * (U * (m l : ℝ) - r * S l - τ) = 0) ∧
  (∀ l : Fin L, mu l * S l = 0)

/-- Unfolding formula for `SatisfiesOptKKT`. -/
lemma satisfiesOptKKT_def {L : ℕ} (m : Fin L → ℕ) (U r c ε : ℝ)
    (S : Fin L → ℝ) (τ lambdaTau : ℝ) (lam mu : Fin L → ℝ) :
    SatisfiesOptKKT m U r c ε S τ lambdaTau lam mu =
      (0 ≤ lambdaTau ∧ (∀ l : Fin L, 0 ≤ lam l) ∧ (∀ l : Fin L, 0 ≤ mu l) ∧
      lambdaTau + ∑ l : Fin L, lam l = c / ε ∧ (∀ l : Fin L, r * lam l + mu l = 1) ∧
      lambdaTau * τ = 0 ∧ (∀ l : Fin L, lam l * (U * (m l : ℝ) - r * S l - τ) = 0) ∧
      (∀ l : Fin L, mu l * S l = 0)) := by
  unfold SatisfiesOptKKT; rfl

/-- Characterization of `SatisfiesOptKKT`. -/
@[simp, grind =]
lemma satisfiesOptKKT_iff {L : ℕ} (m : Fin L → ℕ) (U r c ε : ℝ)
    (S : Fin L → ℝ) (τ lambdaTau : ℝ) (lam mu : Fin L → ℝ) :
    SatisfiesOptKKT m U r c ε S τ lambdaTau lam mu ↔
      0 ≤ lambdaTau ∧ (∀ l : Fin L, 0 ≤ lam l) ∧ (∀ l : Fin L, 0 ≤ mu l) ∧
      lambdaTau + ∑ l : Fin L, lam l = c / ε ∧ (∀ l : Fin L, r * lam l + mu l = 1) ∧
      lambdaTau * τ = 0 ∧ (∀ l : Fin L, lam l * (U * (m l : ℝ) - r * S l - τ) = 0) ∧
      (∀ l : Fin L, mu l * S l = 0) := by
  rw [satisfiesOptKKT_def]

/-- Sufficiency of the KKT conditions (LP duality): any pair `(SStar, tauStar)` admitting KKT
multipliers `(lambdaTau, lam, mu)` minimizes $\sum_\ell S_\ell + \frac{c}{\varepsilon} \tau$ over
all `IsOptLPFeasible` pairs `(S, τ)`. -/
theorem kkt_sufficient_for_optLP {L : ℕ} {m : Fin L → ℕ} {U r c ε : ℝ}
    {SStar : Fin L → ℝ} {tauStar lambdaTau : ℝ} {lam mu : Fin L → ℝ}
    (hKKT : SatisfiesOptKKT m U r c ε SStar tauStar lambdaTau lam mu)
    {S : Fin L → ℝ} {τ : ℝ} (hFeas : IsOptLPFeasible m U r S τ) :
    (∑ l : Fin L, SStar l) + (c / ε) * tauStar ≤ (∑ l : Fin L, S l) + (c / ε) * τ := by
  rcases hKKT with ⟨hlτ, hlam, hmu, hstat_τ, hstat_S, hcomp_τ, hcomp_lam, hcomp_mu⟩
  rcases hFeas with ⟨hcon, hS, hτ⟩
  have hid : ∀ (S' : Fin L → ℝ) (τ' : ℝ),
      lambdaTau * τ' + ∑ l : Fin L, lam l * (τ' - (U * (m l : ℝ) - r * S' l)) +
        ∑ l : Fin L, mu l * S' l =
      (∑ l : Fin L, S' l) + (c / ε) * τ' - ∑ l : Fin L, lam l * (U * (m l : ℝ)) := by
    intro S' τ'
    have hS_eq : ∑ l : Fin L, S' l = ∑ l : Fin L, (r * lam l * S' l + mu l * S' l) :=
      Finset.sum_congr rfl fun l _ ↦ by
        calc S' l = (r * lam l + mu l) * S' l := by rw [hstat_S l, one_mul]
          _ = r * lam l * S' l + mu l * S' l := by ring
    rw [hS_eq, ← hstat_τ]
    simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [Finset.sum_congr rfl fun l _ ↦ show lam l * (r * S' l) = r * lam l * S' l by ring]; ring
  have hstar_zero :
      (∑ l : Fin L, SStar l) + (c / ε) * tauStar - ∑ l : Fin L, lam l * (U * (m l : ℝ)) = 0 := by
    rw [← hid SStar tauStar, hcomp_τ, zero_add]
    have hlam0 : ∑ l : Fin L, lam l * (tauStar - (U * (m l : ℝ) - r * SStar l)) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by linarith [hcomp_lam l]
    rw [hlam0, Finset.sum_eq_zero fun l _ ↦ hcomp_mu l, add_zero]
  have hfeas_nonneg :
      0 ≤ (∑ l : Fin L, S l) + (c / ε) * τ - ∑ l : Fin L, lam l * (U * (m l : ℝ)) := by
    rw [← hid S τ]
    exact add_nonneg (add_nonneg (mul_nonneg hlτ hτ)
      (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hlam l) (sub_nonneg.mpr (hcon l))))
      (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hmu l) (hS l))
  linarith

/-- Generalized threshold $T_\varepsilon(r, c)$ matching `optThreshold m U ε 1` when
$(r, c) = (2, 1)$ and `optThreshold m U ε d` when $(r, c) = (1, 2d)$. -/
noncomputable def optLPThreshold {L : ℕ} (m : Fin L → ℕ) (U r c ε : ℝ) : ℝ :=
  if ε < r * c / (L : ℝ) then 0 else kthLargest (fun l ↦ U * (m l : ℝ)) ⌈r * c / ε⌉₊

/-- Unfolding formula for `optLPThreshold`. -/
lemma optLPThreshold_def {L : ℕ} (m : Fin L → ℕ) (U r c ε : ℝ) :
    optLPThreshold m U r c ε =
      if ε < r * c / (L : ℝ) then 0 else kthLargest (fun l ↦ U * (m l : ℝ)) ⌈r * c / ε⌉₊ := by
  unfold optLPThreshold; rfl

/-- Specialization of `optLPThreshold` to $d = 1$ ($r = 2, c = 1$). -/
lemma optLPThreshold_dim_one {L : ℕ} (m : Fin L → ℕ) (U ε : ℝ) :
    optLPThreshold m U 2 1 ε = optThreshold m U ε 1 := by
  rw [optLPThreshold_def, optThreshold_def]; simp

/-- Specialization of `optLPThreshold` to $d \ge 2$ ($r = 1, c = 2d$). -/
lemma optLPThreshold_of_two_le {L : ℕ} (m : Fin L → ℕ) (U ε : ℝ) (d : ℕ) :
    optLPThreshold m U 1 (2 * (d : ℝ)) ε = optThreshold m U ε d := by
  rw [optLPThreshold_def, optThreshold_def]; simp

/-- Explicit KKT multiplier $\lambda_\tau^\star$ for the constraint $\tau \ge 0$. -/
noncomputable def lambdaTauStar (L : ℕ) (r c ε : ℝ) : ℝ :=
  if ε < r * c / (L : ℝ) then c / ε - (L : ℝ) / r else 0

/-- Unfolding formula for `lambdaTauStar`. -/
lemma lambdaTauStar_def (L : ℕ) (r c ε : ℝ) :
    lambdaTauStar L r c ε = if ε < r * c / (L : ℝ) then c / ε - (L : ℝ) / r else 0 := by
  unfold lambdaTauStar; rfl

/-- Explicit KKT multiplier $\lambda_\ell^\star$ for $U m_\ell - r S_\ell \le \tau$, splitting
weight uniformly across users tied at $U m_\ell = T_\varepsilon$. -/
noncomputable def lambdaStar {L : ℕ} (m : Fin L → ℕ) (U r c ε : ℝ) (l : Fin L) : ℝ :=
  if ε < r * c / (L : ℝ) then 1 / r
  else
    let T := kthLargest (fun l' ↦ U * (m l' : ℝ)) ⌈r * c / ε⌉₊
    if T < U * (m l : ℝ) then 1 / r
    else if U * (m l : ℝ) = T then
      (c / ε - ((Finset.univ.filter fun l' : Fin L ↦ T < U * (m l' : ℝ)).card : ℝ) / r) /
        ((Finset.univ.filter fun l' : Fin L ↦ U * (m l' : ℝ) = T).card : ℝ)
    else 0

/-- Unfolding formula for `lambdaStar`. -/
lemma lambdaStar_def {L : ℕ} (m : Fin L → ℕ) (U r c ε : ℝ) (l : Fin L) :
    lambdaStar m U r c ε l =
      if ε < r * c / (L : ℝ) then 1 / r
      else
        let T := kthLargest (fun l' ↦ U * (m l' : ℝ)) ⌈r * c / ε⌉₊
        if T < U * (m l : ℝ) then 1 / r
        else if U * (m l : ℝ) = T then
          (c / ε - ((Finset.univ.filter fun l' : Fin L ↦ T < U * (m l' : ℝ)).card : ℝ) / r) /
            ((Finset.univ.filter fun l' : Fin L ↦ U * (m l' : ℝ) = T).card : ℝ)
        else 0 := by
  unfold lambdaStar; rfl

/-- Explicit KKT multiplier $\mu_\ell^\star := 1 - r \lambda_\ell^\star$ for $S_\ell \ge 0$. -/
noncomputable def muStar {L : ℕ} (m : Fin L → ℕ) (U r c ε : ℝ) (l : Fin L) : ℝ :=
  1 - r * lambdaStar m U r c ε l

/-- Unfolding formula for `muStar`. -/
lemma muStar_def {L : ℕ} (m : Fin L → ℕ) (U r c ε : ℝ) (l : Fin L) :
    muStar m U r c ε l = 1 - r * lambdaStar m U r c ε l := by
  unfold muStar; rfl

/-- Feasibility of the optimal LP assignment $\tau^\star = T_\varepsilon(r, c)$ and
$S_\ell^\star = \max\{(U m_\ell - T_\varepsilon(r, c)) / r, 0\}$. -/
theorem optAssignment_isOptLPFeasible {L : ℕ} (m : Fin L → ℕ) {U r c ε : ℝ}
    (hU : 0 ≤ U) (hr : 0 < r) :
    IsOptLPFeasible m U r
      (fun l ↦ max ((U * (m l : ℝ) - optLPThreshold m U r c ε) / r) 0)
      (optLPThreshold m U r c ε) := by
  rw [isOptLPFeasible_iff]
  have hT_nonneg : 0 ≤ optLPThreshold m U r c ε := by
    rw [optLPThreshold_def]; split_ifs
    · exact le_rfl
    · exact kthLargest_nonneg (fun l ↦ mul_nonneg hU (Nat.cast_nonneg (m l))) _
  refine ⟨fun l ↦ ?_, fun _ ↦ le_max_right _ 0, hT_nonneg⟩
  have hmul := mul_le_mul_of_nonneg_left
    (le_max_left ((U * (m l : ℝ) - optLPThreshold m U r c ε) / r) 0) hr.le
  rw [mul_div_cancel₀ _ hr.ne'] at hmul; linarith

private lemma sum_three_disjoint_filters {L : ℕ} (v : Fin L → ℝ) (T : ℝ) (f : Fin L → ℝ) :
    (∑ l : Fin L, f l) =
      (∑ l ∈ Finset.univ.filter fun l : Fin L ↦ T < v l, f l) +
      (∑ l ∈ Finset.univ.filter fun l : Fin L ↦ v l = T, f l) +
      (∑ l ∈ Finset.univ.filter fun l : Fin L ↦ v l < T, f l) := by
  classical
  let G := Finset.univ.filter fun l : Fin L ↦ T < v l
  let E := Finset.univ.filter fun l : Fin L ↦ v l = T
  let B := Finset.univ.filter fun l : Fin L ↦ v l < T
  have hGE : Disjoint G E := Finset.disjoint_left.mpr fun l hl1 hl2 ↦ by
    simp only [G, E, Finset.mem_filter] at hl1 hl2; linarith [hl1.2, hl2.2]
  have hGEB : Disjoint (G ∪ E) B := Finset.disjoint_left.mpr fun l hl1 hl2 ↦ by
    simp only [G, E, B, Finset.mem_union, Finset.mem_filter] at hl1 hl2
    rcases hl1 with h | h <;> linarith [h.2, hl2.2]
  have huniv : Finset.univ = (G ∪ E) ∪ B := by
    ext l
    simp only [G, E, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    rcases lt_trichotomy T (v l) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h.symm)
    · exact Or.inr h
  conv_lhs => rw [huniv, Finset.sum_union hGEB, Finset.sum_union hGE]

/-- Verification of the KKT conditions for $\tau^\star = T_\varepsilon(r, c)$,
$S_\ell^\star = \max\{(U m_\ell - T_\varepsilon(r, c)) / r, 0\}$, and multipliers
`lambdaTauStar`, `lambdaStar`, `muStar`. -/
theorem optAssignment_satisfiesOptKKT {L : ℕ} [NeZero L] (m : Fin L → ℕ) {U r c ε : ℝ}
    (hU : 0 ≤ U) (hr : 0 < r) (hc : 0 < c) (hε : 0 < ε) :
    SatisfiesOptKKT m U r c ε
      (fun l ↦ max ((U * (m l : ℝ) - optLPThreshold m U r c ε) / r) 0)
      (optLPThreshold m U r c ε)
      (lambdaTauStar L r c ε) (lambdaStar m U r c ε) (muStar m U r c ε) := by
  classical
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  rw [satisfiesOptKKT_iff]
  by_cases hlow : ε < r * c / (L : ℝ)
  · have hT : optLPThreshold m U r c ε = 0 := by
      rw [optLPThreshold_def, ite_eq_left_iff.mpr fun h ↦ absurd hlow h]
    have hlτ : lambdaTauStar L r c ε = c / ε - (L : ℝ) / r := by
      rw [lambdaTauStar_def, ite_eq_left_iff.mpr fun h ↦ absurd hlow h]
    have hlτ_nonneg : 0 ≤ lambdaTauStar L r c ε := by
      rw [hlτ, sub_nonneg, div_le_div_iff₀ hr hε]
      nlinarith [(lt_div_iff₀ hL_pos).mp hlow]
    have hlam_eq : ∀ l : Fin L, lambdaStar m U r c ε l = 1 / r := fun l ↦ by
      rw [lambdaStar_def, ite_eq_left_iff.mpr fun h ↦ absurd hlow h]
    have hmu_eq : ∀ l : Fin L, muStar m U r c ε l = 0 := fun l ↦ by
      rw [muStar_def, hlam_eq l]; field_simp [hr.ne']; ring
    refine ⟨hlτ_nonneg, fun l ↦ by rw [hlam_eq l]; positivity,
      fun l ↦ by rw [hmu_eq l], ?_, fun l ↦ ?_, by rw [hT, mul_zero], fun l ↦ ?_,
      fun l ↦ by rw [hmu_eq l, zero_mul]⟩
    · simp_rw [hlτ, hlam_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    · rw [hlam_eq l, hmu_eq l]; field_simp [hr.ne']; ring
    · have hS_eq : max ((U * (m l : ℝ) - optLPThreshold m U r c ε) / r) 0 =
          U * (m l : ℝ) / r := by
        rw [hT, sub_zero, max_eq_left (div_nonneg (mul_nonneg hU (Nat.cast_nonneg _)) hr.le)]
      rw [hS_eq, hT, show U * (m l : ℝ) - r * (U * (m l : ℝ) / r) - 0 = 0 from by
        field_simp [hr.ne']; ring, mul_zero]
  · have hhigh : r * c / (L : ℝ) ≤ ε := not_lt.mp hlow
    let k : ℕ := ⌈r * c / ε⌉₊
    have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (div_pos (mul_pos hr hc) hε))
    have hkL : k ≤ L := Nat.ceil_le.mpr (by
      rw [div_le_iff₀ hε]; linarith [(div_le_iff₀ hL_pos).mp hhigh])
    let v : Fin L → ℝ := fun l ↦ U * (m l : ℝ)
    have hT : optLPThreshold m U r c ε = kthLargest v k := by
      rw [optLPThreshold_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlow]
    let G := Finset.univ.filter fun l : Fin L ↦ kthLargest v k < v l
    let E := Finset.univ.filter fun l : Fin L ↦ v l = kthLargest v k
    let B := Finset.univ.filter fun l : Fin L ↦ v l < kthLargest v k
    have hG_le : G.card ≤ k - 1 := card_filter_gt_kthLargest_le v hk1 hkL
    have hG_lt_rc : (G.card : ℝ) < r * c / ε :=
      (Nat.cast_le.mpr hG_le : (G.card : ℝ) ≤ ((k - 1 : ℕ) : ℝ)).trans_lt
        (Nat.lt_ceil.mp (Nat.sub_one_lt_of_le hk1 le_rfl))
    obtain ⟨Sset, hSset_card, hSset_ge⟩ := exists_finset_card_eq_ge_kthLargest v hk1 hkL
    have hk_le_GE : k ≤ G.card + E.card := by
      have hGE : Disjoint G E := Finset.disjoint_left.mpr fun l hl1 hl2 ↦ by
        simp only [G, E, Finset.mem_filter] at hl1 hl2; linarith [hl1.2, hl2.2]
      have hsub : Sset ⊆ G ∪ E := fun l hl ↦ by
        simp only [G, E, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (lt_or_eq_of_le (hSset_ge l hl)).imp id Eq.symm
      simpa [hSset_card, Finset.card_union_of_disjoint hGE] using Finset.card_le_card hsub
    have hE_pos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrc_le_GE : r * c / ε ≤ (G.card : ℝ) + (E.card : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hk_le_GE)
    let lamE : ℝ := (c / ε - (G.card : ℝ) / r) / (E.card : ℝ)
    have hlamE_nonneg : 0 ≤ lamE := by
      refine div_nonneg ?_ hE_pos.le
      have h1 : (G.card : ℝ) / r < (r * c / ε) / r := div_lt_div_of_pos_right hG_lt_rc hr
      have h2 : (r * c / ε) / r = c / ε := by field_simp [hr.ne', hε.ne']
      linarith
    have hlamE_le : lamE ≤ 1 / r := by
      rw [div_le_div_iff₀ hE_pos hr]
      have h1 : r * (c / ε - (G.card : ℝ) / r) = r * c / ε - (G.card : ℝ) := by field_simp [hr.ne']
      nlinarith
    have hlam_G : ∀ l ∈ G, lambdaStar m U r c ε l = 1 / r := fun l hl ↦ by
      rw [lambdaStar_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlow]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hl).2 h
    have hlam_E : ∀ l ∈ E, lambdaStar m U r c ε l = lamE := fun l hl ↦ by
      have heq : v l = kthLargest v k := (Finset.mem_filter.mp hl).2
      rw [lambdaStar_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlow,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)]
      exact ite_eq_left_iff.mpr fun h ↦ absurd heq h
    have hlam_B : ∀ l ∈ B, lambdaStar m U r c ε l = 0 := fun l hl ↦ by
      have hlt : v l < kthLargest v k := (Finset.mem_filter.mp hl).2
      rw [lambdaStar_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlow,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)]
    have hlam_range : ∀ l : Fin L,
        0 ≤ lambdaStar m U r c ε l ∧ lambdaStar m U r c ε l ≤ 1 / r := fun l ↦ by
      rw [lambdaStar_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlow]; dsimp only
      split_ifs <;> [exact ⟨by positivity, le_rfl⟩; exact ⟨hlamE_nonneg, hlamE_le⟩;
        exact ⟨le_rfl, by positivity⟩]
    have hlτ_zero : lambdaTauStar L r c ε = 0 := by
      rw [lambdaTauStar_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlow]
    refine ⟨by rw [hlτ_zero], fun l ↦ (hlam_range l).1, fun l ↦ ?_, ?_, fun l ↦ ?_,
      by rw [hlτ_zero, zero_mul], fun l ↦ ?_, fun l ↦ ?_⟩
    · rw [muStar_def, sub_nonneg, ← le_div_iff₀' hr]; exact (hlam_range l).2
    · rw [hlτ_zero, zero_add, sum_three_disjoint_filters v (kthLargest v k) (lambdaStar m U r c ε)]
      have hSG : ∑ l ∈ G, lambdaStar m U r c ε l = (G.card : ℝ) / r := by
        rw [Finset.sum_congr rfl hlam_G, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      have hSE : ∑ l ∈ E, lambdaStar m U r c ε l = c / ε - (G.card : ℝ) / r := by
        rw [Finset.sum_congr rfl hlam_E, Finset.sum_const, nsmul_eq_mul]
        dsimp only [lamE]; field_simp [hE_pos.ne']
      have hSB : ∑ l ∈ B, lambdaStar m U r c ε l = 0 := Finset.sum_eq_zero hlam_B
      change (∑ l ∈ G, lambdaStar m U r c ε l) + (∑ l ∈ E, lambdaStar m U r c ε l) +
          (∑ l ∈ B, lambdaStar m U r c ε l) = c / ε
      rw [hSG, hSE, hSB]; ring
    · rw [muStar_def]; ring
    · rw [hT]
      rcases lt_trichotomy (kthLargest v k) (v l) with hlt | heq | hgt
      · change lambdaStar m U r c ε l *
            (v l - r * max ((v l - kthLargest v k) / r) 0 - kthLargest v k) = 0
        rw [max_eq_left (div_nonneg (sub_nonneg.mpr hlt.le) hr.le),
          show v l - r * ((v l - kthLargest v k) / r) - kthLargest v k = 0 from by
            field_simp [hr.ne']; ring, mul_zero]
      · change lambdaStar m U r c ε l *
            (v l - r * max ((v l - kthLargest v k) / r) 0 - kthLargest v k) = 0
        rw [← heq, sub_self, zero_div, max_self, mul_zero, sub_zero, sub_self, mul_zero]
      · rw [hlam_B l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hgt⟩), zero_mul]
    · rw [hT]
      rcases lt_trichotomy (kthLargest v k) (v l) with hlt | heq | hgt
      · rw [muStar_def, hlam_G l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩),
          show 1 - r * (1 / r) = 0 from by field_simp [hr.ne']; ring, zero_mul]
      · change muStar m U r c ε l * max ((v l - kthLargest v k) / r) 0 = 0
        rw [← heq, sub_self, zero_div, max_self, mul_zero]
      · change muStar m U r c ε l * max ((v l - kthLargest v k) / r) 0 = 0
        rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hgt.le) hr.le), mul_zero]

/-- Specialization of `optAssignment_satisfiesOptKKT` to $d = 1$ ($r = 2, c = 1$):
$\tau^\star = T_\varepsilon$ and $S^{(\ell),\star} = \max\{(U m_\ell - T_\varepsilon)/2, 0\}$. -/
theorem optAssignmentDimOne_satisfiesOptKKT {L : ℕ} [NeZero L] (m : Fin L → ℕ) {U ε : ℝ}
    (hU : 0 ≤ U) (hε : 0 < ε) :
    IsOptLPFeasible m U 2 (fun l ↦ max ((U * (m l : ℝ) - optThreshold m U ε 1) / 2) 0)
      (optThreshold m U ε 1) ∧
    SatisfiesOptKKT m U 2 1 ε (fun l ↦ max ((U * (m l : ℝ) - optThreshold m U ε 1) / 2) 0)
      (optThreshold m U ε 1) (lambdaTauStar L 2 1 ε) (lambdaStar m U 2 1 ε)
      (muStar m U 2 1 ε) := by
  have hFeas := optAssignment_isOptLPFeasible m (r := 2) (c := 1) (ε := ε) hU (by norm_num)
  have hKKT := optAssignment_satisfiesOptKKT m (r := 2) (c := 1) (ε := ε) hU
    (by norm_num) (by norm_num) hε
  rw [optLPThreshold_dim_one] at hFeas hKKT; exact ⟨hFeas, hKKT⟩

/-- Specialization of `optAssignment_satisfiesOptKKT` to $d \ge 2$ ($r = 1, c = 2d$):
$\tau^\star = T_\varepsilon$ and
$\overline{S}^{(\ell),\star} = \max\{U m_\ell - T_\varepsilon, 0\}$. -/
theorem optAssignmentOfTwoLe_satisfiesOptKKT {L d : ℕ} [NeZero L] [NeZero d] (m : Fin L → ℕ)
    {U ε : ℝ} (hU : 0 ≤ U) (hε : 0 < ε) :
    IsOptLPFeasible m U 1 (fun l ↦ max (U * (m l : ℝ) - optThreshold m U ε d) 0)
      (optThreshold m U ε d) ∧
    SatisfiesOptKKT m U 1 (2 * (d : ℝ)) ε
      (fun l ↦ max (U * (m l : ℝ) - optThreshold m U ε d) 0)
      (optThreshold m U ε d) (lambdaTauStar L 1 (2 * (d : ℝ)) ε)
      (lambdaStar m U 1 (2 * (d : ℝ)) ε) (muStar m U 1 (2 * (d : ℝ)) ε) := by
  have hd_pos : 0 < 2 * (d : ℝ) := by
    have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    positivity
  have hFeas := optAssignment_isOptLPFeasible m (r := 1) (c := 2 * (d : ℝ)) (ε := ε) hU
    (by norm_num)
  have hKKT := optAssignment_satisfiesOptKKT m (r := 1) (c := 2 * (d : ℝ)) (ε := ε) hU
    (by norm_num) hd_pos hε
  rw [optLPThreshold_of_two_le] at hFeas hKKT
  simpa using And.intro hFeas hKKT

end Papers.arxiv_2502_04749
