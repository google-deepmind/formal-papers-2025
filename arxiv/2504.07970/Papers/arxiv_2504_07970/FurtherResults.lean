module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franciszek Kobus, "Certain Representation
   of the Rationals With Bounded Partial Quotients", arXiv:2504.07970 (v4),
   https://arxiv.org/abs/2504.07970. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07970.DensityApproximation
public import PaperLib.NumberTheory.Collatz.Basic
public import PaperLib.NumberTheory.Collatz.Cycles
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Further Results on Bounded-Quotient Collatz Representations

This module formalizes Section 4 of *Collatz Representations With Bounded Partial Quotients*
(`arXiv:2504.07970v4`):

1. **Theorem 4.1 (`main.tex:361`)**: Every `z ≤ -1` is the limit of
   `C⁻¹[a₁, ..., aₙ, (1)]` for an infinite `{1, 2}`-sequence `a`; for `z = -1` the representing
   `{1, 2}`-sequence is uniquely `[(1)]`, whereas for every `z < -1` there exist at least two
   distinct `{1, 2}`-sequences representing `z`.
2. **Theorem 4.2 & Remark 4.3 (`main.tex:368, 374`)**: For every finite sequence `A`,
   the points `(1, -1), P(A), P(A, A), P(A, A, A), ...` are collinear; for `A ≠ []`, the unique
   line through `(1, -1)` and `P(A)` intersects `y = x` precisely at `P((A))`, even when
   `2 ^ wordSum A > 3 ^ A.length` so that the coordinates of `P((A))` are positive while the
   iterates `P(A^[k])` diverge to `(-∞, -∞)`.
3. **Remark 4.4 (`main.tex:376`)**: Explicit diagonal construction of an infinite
   `{1, 2}`-sequence not equal to `collatzRep q` for any `q : ℚ` (hence no `q ∈ QOdd`).
4. **Remark 4.5 (`main.tex:378`)**: Exact weighted-average identity for
   `periodicRat (A ++ B)` (`A, B ≠ []`), counterexamples to the unguarded claim (`A = [1], B = [2]`
   and `A = [1], B = [1, 1]`), and the sharp repaired theorem when `periodicRat A ≠ periodicRat B`
   and `2 ^ wordSum A - 3 ^ A.length` and `2 ^ wordSum B - 3 ^ B.length` have the same sign.
5. **Remark 4.6 (`main.tex:380`)**: Exact equivalence between
   `Nat.WeakCollatzConjecture` and the statement that `1` is the unique positive odd integer
   whose Collatz representation is absolutely periodic (`weakCollatzConjecture_iff_absPeriodicRat`),
   together with its corollary `weakCollatz_of_collatzConjecture`.

## Main declarations

- `Papers.«arxiv-2504.07970».exists_oneTwoSeq_tendsto_of_le_neg_one`,
  `Papers.«arxiv-2504.07970».unique_oneTwoSeq_tendsto_neg_one`,
  `Papers.«arxiv-2504.07970».not_unique_oneTwoSeq_tendsto_of_lt_neg_one`: Theorem 4.1.
- `Papers.«arxiv-2504.07970».repeatWord`,
  `Papers.«arxiv-2504.07970».collinear_pointRelated_repeatWord`,
  `Papers.«arxiv-2504.07970».line_pointRelated_inter_diag_eq_periodicRat`: Theorem 4.2 and
  Remark 4.3.
- `Papers.«arxiv-2504.07970».diagOneTwoSeq`,
  `Papers.«arxiv-2504.07970».diagOneTwoSeq_not_in_range_collatzRep`: Remark 4.4.
- `Papers.«arxiv-2504.07970».periodicRat_append_eq`,
  `Papers.«arxiv-2504.07970».periodicRat_concat_strict_between`,
  `Papers.«arxiv-2504.07970».periodicRat_concat_counterexample_opposite_sign`,
  `Papers.«arxiv-2504.07970».periodicRat_concat_counterexample_equal_limit`: Remark 4.5.
- `Papers.«arxiv-2504.07970».weakCollatzConjecture_iff_absPeriodicRat`,
  `Papers.«arxiv-2504.07970».weakCollatz_of_collatzConjecture`: Remark 4.6.

## Source correspondence

- `main.tex` Section 4:
  - Theorem (line 361): `exists_oneTwoSeq_tendsto_of_le_neg_one`,
    `unique_oneTwoSeq_tendsto_neg_one`, `not_unique_oneTwoSeq_tendsto_of_lt_neg_one`.
  - Theorem (line 368) & Remark (line 374): `collinear_pointRelated_repeatWord`,
    `line_pointRelated_inter_diag_eq_periodicRat`, `remark_positive_limit_divergent_iterates`.
  - Remark (line 376): `diagOneTwoSeq_not_in_range_collatzRep`.
  - Remark (line 378): `periodicRat_concat_strict_between`,
    `periodicRat_concat_counterexample_opposite_sign`,
    `periodicRat_concat_counterexample_equal_limit`.
  - Remark (line 380): `weakCollatzConjecture_iff_absPeriodicRat`,
    `weakCollatz_of_collatzConjecture`.

## Formalization notes

- Theorem (line 368) requires `A ≠ []` so that `P(A) ≠ (1, -1)` defines a unique line; for
  `A = []`, `P(A^[k]) = (1, -1)` for all `k` while `P(())` is undefined (`2^0 - 3^0 = 0`).
- Remark (line 378) omits the hypothesis that `C⁻¹[(A)]` and `C⁻¹[(B)]` have the same sign (i.e.,
  `2 ^ wordSum A - 3 ^ A.length` and `2 ^ wordSum B - 3 ^ B.length` have the same sign) and are
  distinct; see `periodicRat_concat_counterexample_opposite_sign` and
  `periodicRat_concat_counterexample_equal_limit`.
-/

public section

namespace Papers.arxiv_2504_07970

/-! ### 1. Theorem 4.1: Infinite `{1, 2}` Representations and Non-Uniqueness -/

private lemma approxSeqFrom_isOneTwoSeq {B₀ : List ℕ+} (hB₀ : IsOneTwoList B₀) {z : ℝ}
    (hz : z ≤ (pointRelatedY B₀ : ℝ)) :
    IsOneTwoSeq (approxSeqFrom B₀ z) := by
  rw [isOneTwoSeq_def]
  intro n
  have h12 : IsOneTwoList (approxPrefixFrom B₀ z (n + 1)) :=
    (approxPrefixFrom_spec hB₀ hz (n + 1)).1
  have htake := take_approxSeqFrom_eq_take_prefix B₀ z (n + 1)
  have hmem : approxSeqFrom B₀ z n ∈
      List.ofFn (fun i : Fin (n + 1) ↦ approxSeqFrom B₀ z i) :=
    List.mem_ofFn.mpr ⟨⟨n, by omega⟩, rfl⟩
  rw [htake] at hmem
  exact (isOneTwoList_def _).mp h12 _ (List.mem_of_mem_take hmem)

/-- **Theorem 4.1 (Existence, `main.tex:361`)**: Every real number `z ≤ -1` is the
limit of `C⁻¹[a₁, ..., aₙ, (1)]` for an infinite sequence `a : ℕ → ℕ+` taking values in
`{1, 2}`. -/
theorem exists_oneTwoSeq_tendsto_of_le_neg_one {z : ℝ} (hz : z ≤ -1) :
    ∃ s : ℕ → ℕ+, IsOneTwoSeq s ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (evPeriodicRat (List.ofFn fun i : Fin n ↦ s i) [1] : ℝ))
        Filter.atTop (nhds z) := by
  have hz0 : z ≤ (pointRelatedY [] : ℝ) := by
    rw [pointRelatedY_nil]
    simpa using hz
  exact ⟨approxSeqFrom [] z, approxSeqFrom_isOneTwoSeq isOneTwoList_nil hz0,
    tendsto_approxSeqFrom isOneTwoList_nil hz0⟩

/-- **Theorem 4.1 (Boundary uniqueness at `z = -1`)**: The only `{1, 2}`-sequence whose
eventually-periodic approximants converge to `-1` is the constant sequence `[(1)]`. -/
theorem unique_oneTwoSeq_tendsto_neg_one {s : ℕ → ℕ+} (hs : IsOneTwoSeq s)
    (htend : Filter.Tendsto
      (fun n : ℕ ↦ (evPeriodicRat (List.ofFn fun i : Fin n ↦ s i) [1] : ℝ))
      Filter.atTop (nhds (-1 : ℝ))) :
    s = fun _ ↦ 1 := by
  rw [isOneTwoSeq_def] at hs
  funext k
  by_contra hne
  have hsk : s k = 2 := by
    rcases (isOneTwo_iff (s k)).mp (hs k) with h1 | h2
    · exact absurd h1 hne
    · exact h2
  let B : List ℕ+ := List.ofFn fun i : Fin k ↦ s i
  have hB : IsOneTwoList B := by
    rw [isOneTwoList_def]
    intro c hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    exact hs i
  have hlt : (pointRelatedY (B ++ [2]) : ℝ) < -1 := by
    have h1 : pointRelatedY (B ++ [2]) < pointRelatedY B := pointRelatedY_append_two_lt B
    have h2 : pointRelatedY B ≤ pointRelatedY [] := by
      simpa using pointRelatedY_append_le (B := []) hB
    rw [pointRelatedY_nil] at h2
    exact_mod_cast lt_of_lt_of_le h1 h2
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (evPeriodicRat (List.ofFn fun i : Fin n ↦ s i) [1] : ℝ) ≤
        (pointRelatedY (B ++ [2]) : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨k + 1, fun n hn ↦ ?_⟩
    have hsplit : (List.ofFn fun i : Fin n ↦ s i) =
        (B ++ [2]) ++ List.ofFn (fun j : Fin (n - (k + 1)) ↦ s (k + 1 + j.1)) := by
      apply List.ext_getElem
      · simp [B]
        omega
      · intro m hm1 hm2
        simp only [List.getElem_ofFn, B, List.getElem_append, List.length_append,
          List.length_ofFn, List.length_singleton]
        split_ifs with hlt1 hlt2
        · rfl
        · have hmk : m = k := by omega
          subst hmk
          simp [hsk]
        · congr 1
          omega
    rw [← pointRelatedY_def, hsplit]
    have hext : IsOneTwoList
        (List.ofFn fun j : Fin (n - (k + 1)) ↦ s (k + 1 + j.1)) := by
      rw [isOneTwoList_def]
      intro c hc
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
      exact hs _
    exact_mod_cast pointRelatedY_append_le hext
  have hlim_le : (-1 : ℝ) ≤ (pointRelatedY (B ++ [2]) : ℝ) :=
    le_of_tendsto htend hev
  linarith

private lemma pointRelatedY_replicate_one_append_two (k : ℕ) :
    pointRelatedY (List.replicate k 1 ++ [2]) = -1 - (2 / 3 : ℚ) ^ (k + 1) := by
  have h2 : invWord [2] (-1) = -5 / 3 := by
    simp [invStep_def]
    norm_num
  have h1 : invWord (List.replicate k 1) (-1) = -1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, invWord_cons, ih]
      simp [invStep_def]
      norm_num
  have hdiff := invWord_sub_invWord (List.replicate k 1) (-5 / 3) (-1)
  rw [wordSum_replicate, List.length_replicate, h1, PNat.val_ofNat, mul_one] at hdiff
  rw [pointRelatedY_def, evPeriodicRat_def, invWord_append, periodicRat_singleton_one, h2]
  have hpow : ((2 : ℚ) / 3) ^ (k + 1) = ((2 : ℚ) ^ k / (3 : ℚ) ^ k) * (2 / 3) := by
    rw [pow_succ, div_pow]
  linarith

/-- **Theorem 4.1 (Non-uniqueness for `z < -1`, `main.tex:361`)**: Every real number
`z < -1` admits at least two distinct infinite `{1, 2}`-sequences whose eventually-periodic
approximants converge to `z`. -/
theorem not_unique_oneTwoSeq_tendsto_of_lt_neg_one {z : ℝ} (hz : z < -1) :
    ∃ s₁ s₂ : ℕ → ℕ+, s₁ ≠ s₂ ∧ IsOneTwoSeq s₁ ∧ IsOneTwoSeq s₂ ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (evPeriodicRat (List.ofFn fun i : Fin n ↦ s₁ i) [1] : ℝ))
        Filter.atTop (nhds z) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (evPeriodicRat (List.ofFn fun i : Fin n ↦ s₂ i) [1] : ℝ))
        Filter.atTop (nhds z) := by
  have hpos : (0 : ℝ) < -1 - z := by linarith
  have hpow : Filter.Tendsto (fun k : ℕ ↦ ((2 / 3 : ℝ) ^ (k + 1)))
      Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨k, hk⟩ := (hpow.eventually (gt_mem_nhds hpos)).exists
  let B₁ : List ℕ+ := List.replicate k 1 ++ [2]
  let B₂ : List ℕ+ := List.replicate (k + 1) 1 ++ [2]
  have hB₁_ot : IsOneTwoList B₁ :=
    isOneTwoList_append.mpr ⟨isOneTwoList_replicate isOneTwo_one,
      isOneTwoList_cons.mpr ⟨isOneTwo_two, isOneTwoList_nil⟩⟩
  have hB₂_ot : IsOneTwoList B₂ :=
    isOneTwoList_append.mpr ⟨isOneTwoList_replicate isOneTwo_one,
      isOneTwoList_cons.mpr ⟨isOneTwo_two, isOneTwoList_nil⟩⟩
  have hB₁_lt : z < (pointRelatedY B₁ : ℝ) := by
    have hq0 := congrArg (fun x : ℚ ↦ (x : ℝ)) (pointRelatedY_replicate_one_append_two k)
    push_cast at hq0
    change z < (pointRelatedY (List.replicate k 1 ++ [2]) : ℝ)
    linarith
  have hB₂_lt : z < (pointRelatedY B₂ : ℝ) := by
    have hq0 := congrArg (fun x : ℚ ↦ (x : ℝ)) (pointRelatedY_replicate_one_append_two (k + 1))
    push_cast at hq0
    have hpow_le : (2 / 3 : ℝ) ^ (k + 1 + 1) ≤ (2 / 3 : ℝ) ^ (k + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    change z < (pointRelatedY (List.replicate (k + 1) 1 ++ [2]) : ℝ)
    linarith
  let s₁ := approxSeqFrom B₁ z
  let s₂ := approxSeqFrom B₂ z
  refine ⟨s₁, s₂, ?_, approxSeqFrom_isOneTwoSeq hB₁_ot hB₁_lt.le,
    approxSeqFrom_isOneTwoSeq hB₂_ot hB₂_lt.le,
    tendsto_approxSeqFrom hB₁_ot hB₁_lt.le,
    tendsto_approxSeqFrom hB₂_ot hB₂_lt.le⟩
  intro hseq
  have hp1 := take_approxSeqFrom_eq_take_prefix B₁ z (k + 1)
  have hp2 := take_approxSeqFrom_eq_take_prefix B₂ z (k + 1)
  obtain ⟨ext1, hext1⟩ := approxPrefixFrom_prefix_of_le B₁ z (Nat.zero_le (k + 1))
  obtain ⟨ext2, hext2⟩ := approxPrefixFrom_prefix_of_le B₂ z (Nat.zero_le (k + 1))
  rw [approxPrefixFrom_zero] at hext1 hext2
  have htake1 : (approxPrefixFrom B₁ z (k + 1)).take (k + 1) = B₁ := by
    rw [← hext1, List.take_append_of_le_length (by simp [B₁]),
      List.take_of_length_le (by simp [B₁])]
  have htake2 : (approxPrefixFrom B₂ z (k + 1)).take (k + 1) = List.replicate (k + 1) 1 := by
    rw [← hext2, List.take_append_of_le_length (by simp [B₂])]
    simp [B₂]
  rw [htake1] at hp1
  rw [htake2] at hp2
  have hfn : (List.ofFn fun i : Fin (k + 1) ↦ s₁ i) =
      (List.ofFn fun i : Fin (k + 1) ↦ s₂ i) := by
    rw [hseq]
  have heq : B₁ = List.replicate (k + 1) 1 := hp1.symm.trans (hfn.trans hp2)
  have hk_mem : B₁[k]'(by simp [B₁]) = (List.replicate (k + 1) (1 : ℕ+))[k]'(by simp) := by
    simp [heq]
  simp [B₁] at hk_mem

/-! ### 2. Theorem 4.2 & Remark 4.3: Collinearity and Diagonal Intersection of `P(A^[k])` -/

/-- `k`-fold concatenation `A^[k] = A ++ ... ++ A` (`k` copies of `A`). -/
def repeatWord (A : List ℕ+) (k : ℕ) : List ℕ+ :=
  List.flatten (List.replicate k A)

@[simp]
theorem repeatWord_zero (A : List ℕ+) : repeatWord A 0 = [] := by
  rfl

@[simp]
theorem repeatWord_succ (A : List ℕ+) (k : ℕ) :
    repeatWord A (k + 1) = A ++ repeatWord A k := by
  rfl

@[simp]
theorem repeatWord_length (A : List ℕ+) (k : ℕ) :
    (repeatWord A k).length = k * A.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [repeatWord_succ, List.length_append, ih]
    ring

@[simp]
theorem wordSum_repeatWord (A : List ℕ+) (k : ℕ) :
    wordSum (repeatWord A k) = k * wordSum A := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [repeatWord_succ, wordSum_append, ih]
    ring

private lemma invWord_sub_periodicRat {A : List ℕ+} (hA : A ≠ []) (y : ℚ) :
    invWord A y - periodicRat A =
      ((2 : ℚ) ^ wordSum A / (3 : ℚ) ^ A.length) * (y - periodicRat A) := by
  have hper : invWord A (periodicRat A) = periodicRat A := invWord_periodicRat hA
  calc invWord A y - periodicRat A
      = invWord A y - invWord A (periodicRat A) := by rw [hper]
    _ = ((2 : ℚ) ^ wordSum A / (3 : ℚ) ^ A.length) * (y - periodicRat A) :=
        invWord_sub_invWord A y (periodicRat A)

private lemma invWord_repeatWord_sub_periodicRat {A : List ℕ+} (hA : A ≠ []) (k : ℕ) (y : ℚ) :
    invWord (repeatWord A k) y - periodicRat A =
      ((2 : ℚ) ^ wordSum A / (3 : ℚ) ^ A.length) ^ k * (y - periodicRat A) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [repeatWord_succ, invWord_append, invWord_sub_periodicRat hA, ih, pow_succ']
    ring

private lemma pointRelated_repeatWord_eq {A : List ℕ+} (hA : A ≠ []) (k : ℕ) :
    pointRelated (repeatWord A k) =
      (((2 : ℝ) ^ wordSum A / (3 : ℝ) ^ A.length) ^ k) •
        (!₂[(1 : ℝ), -1] - !₂[(periodicRat A : ℝ), (periodicRat A : ℝ)]) +
      !₂[(periodicRat A : ℝ), (periodicRat A : ℝ)] := by
  have hx : (pointRelatedX (repeatWord A k) : ℝ) =
      ((2 : ℝ) ^ wordSum A / (3 : ℝ) ^ A.length) ^ k * (1 - (periodicRat A : ℝ)) +
        (periodicRat A : ℝ) := by
    have hq := invWord_repeatWord_sub_periodicRat hA k (periodicRat [2])
    rw [periodicRat_singleton_two] at hq
    have hqR := congrArg (fun x : ℚ ↦ (x : ℝ)) hq
    push_cast at hqR
    rw [pointRelatedX_def, evPeriodicRat_def, periodicRat_singleton_two]
    linarith
  have hy : (pointRelatedY (repeatWord A k) : ℝ) =
      ((2 : ℝ) ^ wordSum A / (3 : ℝ) ^ A.length) ^ k * (-1 - (periodicRat A : ℝ)) +
        (periodicRat A : ℝ) := by
    have hq := invWord_repeatWord_sub_periodicRat hA k (periodicRat [1])
    rw [periodicRat_singleton_one] at hq
    have hqR := congrArg (fun x : ℚ ↦ (x : ℝ)) hq
    push_cast at hqR
    rw [pointRelatedY_def, evPeriodicRat_def, periodicRat_singleton_one]
    linarith
  ext i
  fin_cases i
  · simpa [pointRelated_apply_zero] using hx
  · simpa [pointRelated_apply_one] using hy

/-- **Theorem 4.2 (Collinearity, `main.tex:368`)**: For every finite sequence
`A : List ℕ+`, the points `(1, -1) = P([])`, `P(A)`, `P(A, A)`, `P(A, A, A)`, ... all lie on a
single line in `ℝ²`. -/
theorem collinear_pointRelated_repeatWord (A : List ℕ+) :
    Collinear ℝ (Set.range fun k : ℕ ↦ pointRelated (repeatWord A k)) := by
  by_cases hA : A = []
  · subst hA
    have hrange : (Set.range fun k : ℕ ↦ pointRelated (repeatWord [] k)) =
        {pointRelated []} := by
      ext p
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, rfl⟩
        have hrep : repeatWord [] k = [] := by
          induction k with
          | zero => rfl
          | succ k ih => simp [repeatWord_succ, ih]
        rw [hrep]
      · rintro rfl
        exact ⟨0, rfl⟩
    rw [hrange]
    exact collinear_singleton ℝ _
  · have hmem0 : !₂[(periodicRat A : ℝ), (periodicRat A : ℝ)] +
        (!₂[(1 : ℝ), -1] - !₂[(periodicRat A : ℝ), (periodicRat A : ℝ)]) ∈
        Set.range fun k : ℕ ↦ pointRelated (repeatWord A k) := by
      refine ⟨0, ?_⟩
      change pointRelated (repeatWord A 0) = _
      rw [pointRelated_repeatWord_eq hA]
      simp [add_comm]
    rw [collinear_iff_of_mem hmem0]
    refine ⟨!₂[(1 : ℝ), -1] - !₂[(periodicRat A : ℝ), (periodicRat A : ℝ)], ?_⟩
    rintro _ ⟨k, rfl⟩
    refine ⟨((2 : ℝ) ^ wordSum A / (3 : ℝ) ^ A.length) ^ k - 1, ?_⟩
    dsimp only
    rw [pointRelated_repeatWord_eq hA]
    simp only [vadd_eq_add, sub_smul, one_smul]
    abel

private lemma two_pow_div_three_pow_ne_one {A : List ℕ+} (hA : A ≠ []) :
    ((2 : ℝ) ^ wordSum A / (3 : ℝ) ^ A.length) ≠ 1 := by
  intro heq
  have h3 : (3 : ℝ) ^ A.length ≠ 0 := by positivity
  have h23 : (2 : ℝ) ^ wordSum A = (3 : ℝ) ^ A.length := (div_eq_one_iff_eq h3).mp heq
  have hnat : 2 ^ wordSum A = 3 ^ A.length := by exact_mod_cast h23
  have hlen : 1 ≤ A.length := List.length_pos_of_ne_nil hA
  have hsum : 1 ≤ wordSum A := le_trans hlen (length_le_wordSum A)
  have heven : Even (2 ^ wordSum A) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  have hodd : Odd (3 ^ A.length) := Odd.pow (by decide)
  rw [hnat] at heven
  exact (Nat.not_odd_iff_even.mpr heven) hodd

/-- **Theorem 4.2 (Intersection with `y = x`, `main.tex:368`)**: For every nonempty
finite sequence `A ≠ []`, `P(A) ≠ (1, -1)` so `(1, -1)` and `P(A)` span a unique line, all
iterates `P(A^[k])` lie on this line, and its unique intersection with the diagonal `y = x` is
precisely `P((A)) = (C⁻¹[(A)], C⁻¹[(A)])`. -/
theorem line_pointRelated_inter_diag_eq_periodicRat {A : List ℕ+} (hA : A ≠ []) :
    pointRelated A ≠ !₂[(1 : ℝ), -1] ∧
      (∀ k : ℕ, ∃ t : ℝ,
        pointRelated (repeatWord A k) =
          !₂[(1 : ℝ), -1] + t • (pointRelated A - !₂[(1 : ℝ), -1])) ∧
      {p : EuclideanSpace ℝ (Fin 2) |
        (∃ t : ℝ, p = !₂[(1 : ℝ), -1] + t • (pointRelated A - !₂[(1 : ℝ), -1])) ∧
        p 1 = p 0} =
      {!₂[(periodicRat A : ℝ), (periodicRat A : ℝ)]} := by
  have hne : pointRelated A ≠ !₂[(1 : ℝ), -1] := by
    intro h
    apply hA
    apply pointRelated_injective
    rw [h]
    ext i
    fin_cases i
    · simp [pointRelated_apply_zero, pointRelatedX_nil]
    · simp [pointRelated_apply_one, pointRelatedY_nil]
  let r : ℝ := (2 : ℝ) ^ wordSum A / (3 : ℝ) ^ A.length
  let d : EuclideanSpace ℝ (Fin 2) :=
    !₂[(1 : ℝ), -1] - !₂[(periodicRat A : ℝ), (periodicRat A : ℝ)]
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr (two_pow_div_three_pow_ne_one hA)
  have hPA : pointRelated A - !₂[(1 : ℝ), -1] = (r - 1) • d := by
    have h1 := pointRelated_repeatWord_eq hA 1
    simp only [repeatWord_succ, repeatWord_zero, List.append_nil, pow_one] at h1
    change pointRelated A = r • d + !₂[(periodicRat A : ℝ), (periodicRat A : ℝ)] at h1
    have h0 : !₂[(1 : ℝ), -1] =
        (1 : ℝ) • d + !₂[(periodicRat A : ℝ), (periodicRat A : ℝ)] := by
      simp [d]
    rw [h1, h0]
    simp only [sub_smul, one_smul]
    abel
  refine ⟨hne, ?_, ?_⟩
  · intro k
    refine ⟨(r ^ k - 1) / (r - 1), ?_⟩
    rw [pointRelated_repeatWord_eq hA, hPA, ← mul_smul, div_mul_cancel₀ _ hr1]
    change r ^ k • d + !₂[(periodicRat A : ℝ), (periodicRat A : ℝ)] =
      !₂[(1 : ℝ), -1] + (r ^ k - 1) • d
    simp only [d, sub_smul, one_smul]
    abel
  · apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨⟨⟨-1 / (r - 1), ?_⟩, rfl⟩, ?_⟩
    · rw [hPA, ← mul_smul, div_mul_cancel₀ _ hr1]
      simp [d]
    · rintro p ⟨⟨t, rfl⟩, hdiag⟩
      rw [hPA, ← mul_smul] at hdiag ⊢
      have hc0 : (!₂[(1 : ℝ), -1] + (t * (r - 1)) • d) 0 =
          1 + (t * (r - 1)) * (1 - (periodicRat A : ℝ)) := by
        simp [d]
      have hc1 : (!₂[(1 : ℝ), -1] + (t * (r - 1)) • d) 1 =
          -1 + (t * (r - 1)) * (-1 - (periodicRat A : ℝ)) := by
        simp [d]
      rw [hc0, hc1] at hdiag
      have htr : t * (r - 1) = -1 := by linarith
      rw [htr]
      simp [d]

/-- **Remark 4.3 (`main.tex:374`)**: Concrete witness `A = [1, 2, 2]` where
`P((A)) = (23/5, 23/5)` has strictly positive coordinates while the coordinates of `P(A^[k])`
tend to `-∞` as `k → ∞` (since `2^5 / 3^3 = 32 / 27 > 1`), yet Theorem 4.2 still recovers `P((A))`
as the intersection of the line through `(1, -1)` and `P(A)` with `y = x`. -/
theorem remark_positive_limit_divergent_iterates :
    periodicRat ([1, 2, 2] : List ℕ+) = 23 / 5 ∧
      0 < periodicRat ([1, 2, 2] : List ℕ+) ∧
      Filter.Tendsto (fun k : ℕ ↦ (pointRelatedX (repeatWord ([1, 2, 2] : List ℕ+) k) : ℝ))
        Filter.atTop Filter.atBot ∧
      Filter.Tendsto (fun k : ℕ ↦ (pointRelatedY (repeatWord ([1, 2, 2] : List ℕ+) k) : ℝ))
        Filter.atTop Filter.atBot := by
  have hAne : ([1, 2, 2] : List ℕ+) ≠ [] := List.cons_ne_nil _ _
  have hp : periodicRat ([1, 2, 2] : List ℕ+) = 23 / 5 := by
    symm
    rw [eq_periodicRat_iff_invWord_eq hAne]
    simp [invStep_def]
    norm_num
  have hsum : wordSum ([1, 2, 2] : List ℕ+) = 5 := by simp
  have hlen : ([1, 2, 2] : List ℕ+).length = 3 := by simp
  have hgrow : Filter.Tendsto (fun k : ℕ ↦ ((32 / 27 : ℝ) ^ k))
      Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine ⟨hp, by rw [hp]; norm_num, ?_, ?_⟩
  · have hmul : Filter.Tendsto (fun k : ℕ ↦ (18 / 5 : ℝ) * (32 / 27 : ℝ) ^ k)
        Filter.atTop Filter.atTop :=
      hgrow.const_mul_atTop (by positivity)
    rw [Filter.tendsto_atBot]
    intro M
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hmul.eventually_ge_atTop (23 / 5 - M))
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0)
      (pointRelated_repeatWord_eq hAne k)
    simp only [pointRelated_apply_zero, hsum, hlen, hp, Rat.cast_div, Rat.cast_ofNat] at h
    have hcoord : (((2 : ℝ) ^ 5 / (3 : ℝ) ^ 3) ^ k •
        (!₂[(1 : ℝ), -1] - !₂[(23 / 5 : ℝ), 23 / 5]) +
        !₂[(23 / 5 : ℝ), 23 / 5]) 0 =
        23 / 5 - (18 / 5 : ℝ) * (32 / 27 : ℝ) ^ k := by
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, Matrix.cons_val_zero,
        smul_eq_mul]
      norm_num
      ring
    rw [h, hcoord]
    linarith [hN k hk]
  · have hmul : Filter.Tendsto (fun k : ℕ ↦ (28 / 5 : ℝ) * (32 / 27 : ℝ) ^ k)
        Filter.atTop Filter.atTop :=
      hgrow.const_mul_atTop (by positivity)
    rw [Filter.tendsto_atBot]
    intro M
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hmul.eventually_ge_atTop (23 / 5 - M))
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1)
      (pointRelated_repeatWord_eq hAne k)
    simp only [pointRelated_apply_one, hsum, hlen, hp, Rat.cast_div, Rat.cast_ofNat] at h
    have hcoord : (((2 : ℝ) ^ 5 / (3 : ℝ) ^ 3) ^ k •
        (!₂[(1 : ℝ), -1] - !₂[(23 / 5 : ℝ), 23 / 5]) +
        !₂[(23 / 5 : ℝ), 23 / 5]) 1 =
        23 / 5 - (28 / 5 : ℝ) * (32 / 27 : ℝ) ^ k := by
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul]
      norm_num
      ring
    rw [h, hcoord]
    linarith [hN k hk]

/-! ### 3. Remark 4.4: Non-Surjectivity of `C` onto `{1, 2}^ℕ` -/

/-- Explicit diagonal `{1, 2}`-sequence avoiding `collatzRep q` for every `q : ℚ`. -/
noncomputable def diagOneTwoSeq (n : ℕ) : ℕ+ :=
  match Encodable.decode (α := ℚ) n with
  | some q => if collatzRep q n = 1 then 2 else 1
  | none => 1

/-- **Remark 4.4 (`main.tex:376`)**: There exist infinite sequences consisting solely
of `1`'s and `2`'s that are not equal to `collatzRep q` for any rational `q : ℚ` (hence not in
the image of `QOdd` under `C`). -/
theorem diagOneTwoSeq_not_in_range_collatzRep :
    IsOneTwoSeq diagOneTwoSeq ∧ ∀ q : ℚ, diagOneTwoSeq ≠ collatzRep q := by
  rw [isOneTwoSeq_def]
  refine ⟨fun n ↦ ?_, fun q heq ↦ ?_⟩
  · unfold diagOneTwoSeq
    cases Encodable.decode (α := ℚ) n with
    | none => exact isOneTwo_one
    | some r =>
      dsimp only
      split_ifs
      · exact isOneTwo_two
      · exact isOneTwo_one
  · have hval := congrFun heq (Encodable.encode q)
    unfold diagOneTwoSeq at hval
    rw [Encodable.encodek] at hval
    dsimp only at hval
    split_ifs at hval with h1
    · rw [h1] at hval
      exact absurd hval (by decide)
    · exact h1 hval.symm

/-! ### 4. Remark 4.5: Concatenation of Periodic Blocks -/

/-- Exact concatenation law for `invOffset`:
`invOffset (A ++ B) = 3 ^ B.length * invOffset A + 2 ^ wordSum A * invOffset B`. -/
theorem invOffset_append (A B : List ℕ+) :
    invOffset (A ++ B) = 3 ^ B.length * invOffset A + 2 ^ wordSum A * invOffset B := by
  induction A with
  | nil => simp
  | cons c A ih =>
    simp only [List.cons_append, invOffset_cons, List.length_append, wordSum_cons, ih]
    rw [pow_add, pow_add]
    ring

/-- Exact weighted-average formula for `periodicRat (A ++ B)` (`A, B ≠ []`):
`C⁻¹[(A, B)]` is the weighted combination of `C⁻¹[(A)]` and `C⁻¹[(B)]` with weights
`w_A = 3 ^ B.length * (2 ^ wordSum A - 3 ^ A.length)` and
`w_B = 2 ^ wordSum A * (2 ^ wordSum B - 3 ^ B.length)`. -/
theorem periodicRat_append_eq {A B : List ℕ+} (hA : A ≠ []) (hB : B ≠ []) :
    let wA : ℚ := (3 : ℚ) ^ B.length * ((2 : ℚ) ^ wordSum A - (3 : ℚ) ^ A.length)
    let wB : ℚ := (2 : ℚ) ^ wordSum A * ((2 : ℚ) ^ wordSum B - (3 : ℚ) ^ B.length)
    periodicRat (A ++ B) = (wA * periodicRat A + wB * periodicRat B) / (wA + wB) := by
  intro wA wB
  have hdenA : (2 : ℚ) ^ wordSum A - (3 : ℚ) ^ A.length ≠ 0 :=
    two_pow_wordSum_sub_three_pow_ne_zero hA
  have hdenB : (2 : ℚ) ^ wordSum B - (3 : ℚ) ^ B.length ≠ 0 :=
    two_pow_wordSum_sub_three_pow_ne_zero hB
  have hAB : A ++ B ≠ [] := List.append_ne_nil_of_left_ne_nil hA B
  have hdenAB : (2 : ℚ) ^ wordSum (A ++ B) - (3 : ℚ) ^ (A ++ B).length ≠ 0 :=
    two_pow_wordSum_sub_three_pow_ne_zero hAB
  have hw_sum : wA + wB = (2 : ℚ) ^ wordSum (A ++ B) - (3 : ℚ) ^ (A ++ B).length := by
    simp only [wA, wB, wordSum_append, List.length_append, pow_add]
    ring
  have hw_num : wA * periodicRat A + wB * periodicRat B = (invOffset (A ++ B) : ℚ) := by
    simp only [wA, wB, periodicRat_def, invOffset_append, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  rw [periodicRat_def, hw_sum, hw_num]

/-- **Remark 4.5 (Repaired, `main.tex:378`)**: For nonempty words `A, B ≠ []`, when
`periodicRat A ≠ periodicRat B` and the denominators `2 ^ wordSum A - 3 ^ A.length` and
`2 ^ wordSum B - 3 ^ B.length` have the same strict sign, both `C⁻¹[(A, B)]` and `C⁻¹[(B, A)]`
lie strictly between `min (C⁻¹[(A)]) (C⁻¹[(B)])` and `max (C⁻¹[(A)]) (C⁻¹[(B)])`. -/
theorem periodicRat_concat_strict_between {A B : List ℕ+} (hA : A ≠ []) (hB : B ≠ [])
    (hne : periodicRat A ≠ periodicRat B)
    (hsign : 0 < ((2 : ℚ) ^ wordSum A - (3 : ℚ) ^ A.length) *
      ((2 : ℚ) ^ wordSum B - (3 : ℚ) ^ B.length)) :
    (min (periodicRat A) (periodicRat B) < periodicRat (A ++ B) ∧
      periodicRat (A ++ B) < max (periodicRat A) (periodicRat B)) ∧
    (min (periodicRat A) (periodicRat B) < periodicRat (B ++ A) ∧
      periodicRat (B ++ A) < max (periodicRat A) (periodicRat B)) := by
  suffices h : ∀ X Y : List ℕ+, X ≠ [] → Y ≠ [] → periodicRat X ≠ periodicRat Y →
      0 < ((2 : ℚ) ^ wordSum X - (3 : ℚ) ^ X.length) *
        ((2 : ℚ) ^ wordSum Y - (3 : ℚ) ^ Y.length) →
      min (periodicRat X) (periodicRat Y) < periodicRat (X ++ Y) ∧
        periodicRat (X ++ Y) < max (periodicRat X) (periodicRat Y) by
    refine ⟨h A B hA hB hne hsign, ?_⟩
    have h1 := h B A hB hA hne.symm (by linarith)
    rwa [min_comm, max_comm] at h1
  intro X Y hX hY hneXY hsignXY
  let dX : ℚ := (2 : ℚ) ^ wordSum X - (3 : ℚ) ^ X.length
  let dY : ℚ := (2 : ℚ) ^ wordSum Y - (3 : ℚ) ^ Y.length
  let wX : ℚ := (3 : ℚ) ^ Y.length * dX
  let wY : ℚ := (2 : ℚ) ^ wordSum X * dY
  have hw_prod : 0 < wX * wY := by
    have h3 : (0 : ℚ) < (3 : ℚ) ^ Y.length := by positivity
    have h2 : (0 : ℚ) < (2 : ℚ) ^ wordSum X := by positivity
    have : wX * wY = ((3 : ℚ) ^ Y.length * (2 : ℚ) ^ wordSum X) * (dX * dY) := by
      dsimp [wX, wY]; ring
    rw [this]
    exact mul_pos (mul_pos h3 h2) hsignXY
  have heq : periodicRat (X ++ Y) = (wX * periodicRat X + wY * periodicRat Y) / (wX + wY) :=
    periodicRat_append_eq hX hY
  rw [heq]
  rcases mul_pos_iff.mp hw_prod with ⟨hwX, hwY⟩ | ⟨hwX, hwY⟩
  · have hsum : 0 < wX + wY := add_pos hwX hwY
    rcases lt_or_gt_of_ne hneXY with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le, lt_div_iff₀ hsum, div_lt_iff₀ hsum]
      constructor <;> nlinarith
    · rw [min_eq_right hgt.le, max_eq_left hgt.le, lt_div_iff₀ hsum, div_lt_iff₀ hsum]
      constructor <;> nlinarith
  · have hsum : wX + wY < 0 := add_neg hwX hwY
    rcases lt_or_gt_of_ne hneXY with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le, lt_div_iff_of_neg hsum,
        div_lt_iff_of_neg hsum]
      constructor <;> nlinarith
    · rw [min_eq_right hgt.le, max_eq_left hgt.le, lt_div_iff_of_neg hsum,
        div_lt_iff_of_neg hsum]
      constructor <;> nlinarith

/-- **Counterexample 1 to unguarded Remark 4.5 (`main.tex:378`)**: For `A = [1]` and
`B = [2]`, `C⁻¹[(A)] = -1` and `C⁻¹[(B)] = 1`, yet `C⁻¹[(1, 2)] = -5` and `C⁻¹[(2, 1)] = -7`,
neither of which lies between `-1` and `1`. -/
theorem periodicRat_concat_counterexample_opposite_sign :
    periodicRat [1] = -1 ∧ periodicRat [2] = 1 ∧
      periodicRat ([1] ++ [2]) = -5 ∧ periodicRat ([2] ++ [1]) = -7 := by
  refine ⟨periodicRat_singleton_one, periodicRat_singleton_two, ?_, ?_⟩
  · simp [periodicRat_def, invOffset_cons, invOffset_nil, wordSum_cons, wordSum_nil]
    norm_num
  · simp [periodicRat_def, invOffset_cons, invOffset_nil, wordSum_cons, wordSum_nil]
    norm_num

/-- **Counterexample 2 to unguarded Remark 4.5 (`main.tex:378`)**: For distinct
sequences `A = [1] ≠ [1, 1] = B`, `C⁻¹[(A)] = C⁻¹[(B)] = C⁻¹[(A, B)] = -1`, so strict
inequality fails whenever `A` and `B` are powers of the same primitive word. -/
theorem periodicRat_concat_counterexample_equal_limit :
    ([1] : List ℕ+) ≠ [1, 1] ∧
      periodicRat [1] = -1 ∧ periodicRat [1, 1] = -1 ∧
      periodicRat ([1] ++ [1, 1]) = -1 := by
  refine ⟨by decide, periodicRat_singleton_one, ?_, ?_⟩
  · simp [periodicRat_def, invOffset_cons, invOffset_nil, wordSum_cons, wordSum_nil]
    norm_num
  · simp [periodicRat_def, invOffset_cons, invOffset_nil, wordSum_cons, wordSum_nil]
    norm_num

/-! ### 5. Remark 4.6: Reformulation of the Weak Collatz Conjecture -/

/-- **Remark 4.6 (`main.tex:380`)**: The Weak Collatz Conjecture is equivalent to
the statement that `1` is the unique odd natural number whose Collatz representation is
absolutely periodic. -/
theorem weakCollatzConjecture_iff_absPeriodicRat :
    Nat.WeakCollatzConjecture ↔
      ∀ n : ℕ, Odd n → (IsAbsPeriodicRat (n : ℚ) ↔ n = 1) := by
  rw [Nat.weakCollatzConjecture_iff_syracuse]
  constructor
  · intro hs n hnodd
    refine ⟨fun hper ↦ ?_, fun h1 ↦ h1 ▸ collatzRep_one.1⟩
    obtain ⟨_, p, hp1, hfix⟩ := (isAbsPeriodicRat_def (n : ℚ)).mp hper
    have hsyr_p : Nat.collatzSyracuseStep^[p] n = n := by
      have hq : (Nat.collatzSyracuseStep^[p] n : ℚ) = (n : ℚ) := by
        rw [← collatzNext_iterate_natCast]
        exact hfix
      exact_mod_cast hq
    exact hs n hnodd ⟨p, hp1, hsyr_p⟩
  · intro habs n hnodd ⟨p, hp1, hsyr_p⟩
    refine (habs n hnodd).mp ?_
    rw [isAbsPeriodicRat_def]
    refine ⟨isCollatzAdmissible_natCast hnodd, p, hp1, ?_⟩
    rw [collatzNext_iterate_natCast, hsyr_p]

/-- Under `Nat.WeakCollatzConjecture`, `1` is the unique odd natural number whose Collatz
representation is absolutely periodic. -/
theorem weakCollatz_of_collatzConjecture (hcc : Nat.WeakCollatzConjecture)
    {n : ℕ} (hnodd : Odd n) :
    IsAbsPeriodicRat (n : ℚ) ↔ n = 1 :=
  (weakCollatzConjecture_iff_absPeriodicRat.mp hcc) n hnodd

end Papers.arxiv_2504_07970
