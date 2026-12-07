module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Salehi,
   "Cantor's Non-Equinumerosity Theorems, Inductively", arXiv:2510.15321
   (2026-08-25 source), https://arxiv.org/abs/2510.15321v3. Original paper
   copyright (c) 2026 Saeed Salehi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Mathlib.Data.Set.Countable

import Mathlib.Data.List.OfFn

/-!
# Uncountability of Infinite Binary Sequences via Strong Induction

This module formalizes Section 2.1 ("Binary Sequences") of Saeed Salehi,
*Cantor's Non-Equinumerosity Theorems, Inductively* (`arXiv:2510.15321`,
`Cantor-Induction-1.tex`, lines 95–124) under standard Lean axioms.

Infinite binary sequences are modeled on the canonical type `ℕ → Fin 2` (with 0-based indices
`0, 1, 2, ...` corresponding to `1, 2, 3, ...` in the 1-indexed prose). Given a sequence
`s : ℕ → ℕ → Fin 2` of infinite binary sequences, we formalize:

1. **Finite initial segments** (`Papers.arxiv_2510_15321.binaryInitSeg`): the prefix of length
   `n` of a binary sequence `u : ℕ → Fin 2` as `List.ofFn fun i : Fin n ↦ u i`, together with its
   concatenation step and indexwise equality criterion.
2. **Cantor's classical diagonal sequence** (`Papers.arxiv_2510_15321.cantorBinaryDiag`): defined
   pointwise by `c i = 1 - s i i`, which differs from each `s i` at index `i`.
3. **Salehi's strong-inductive binary sequence** (`Papers.arxiv_2510_15321.inductiveBinaryDiag`):
   defined by strong recursion on `n` so that its `n`-th bit is `0` if extending the already
   constructed prefix of length `n` by `0` differs from the length-`(n + 1)` prefix of `s n`, and
   `1` otherwise. Every length-`(n + 1)` initial segment of `inductiveBinaryDiag s` differs from
   the corresponding initial segment of `s n`, so `inductiveBinaryDiag s ∉ Set.range s`.
4. **Comparison with Cantor's diagonal sequence**
   (`Papers.arxiv_2510_15321.shiftedUnitBinarySeq`,
   `Papers.arxiv_2510_15321.exists_injective_inductiveBinaryDiag_ne_cantorBinaryDiag`):
   an explicit injective enumeration of binary sequences for which
   `inductiveBinaryDiag s ≠ cantorBinaryDiag s` and `inductiveBinaryDiag s 1 = s 1 1`, witnessing
   that prefix separation need not occur at the diagonal coordinate.
5. **Uncountability of infinite binary sequences**
   (`Papers.arxiv_2510_15321.not_countable_finTwo_seq`,
   `Papers.arxiv_2510_15321.not_countable_univ_finTwo_seq`): deduced directly from
   `Papers.arxiv_2510_15321.inductiveBinaryDiag_notMem_range`.

## Main declarations

* `Papers.arxiv_2510_15321.binaryInitSeg`, `Papers.arxiv_2510_15321.binaryInitSeg_def`,
  `Papers.arxiv_2510_15321.binaryInitSeg_zero`, `Papers.arxiv_2510_15321.binaryInitSeg_succ`,
  `Papers.arxiv_2510_15321.length_binaryInitSeg`,
  `Papers.arxiv_2510_15321.binaryInitSeg_eq_iff`: length-`n` initial segments of infinite binary
  sequences `ℕ → Fin 2`.
* `Papers.arxiv_2510_15321.cantorBinaryDiag`,
  `Papers.arxiv_2510_15321.cantorBinaryDiag_def`,
  `Papers.arxiv_2510_15321.cantorBinaryDiag_apply`,
  `Papers.arxiv_2510_15321.cantorBinaryDiag_apply_ne`,
  `Papers.arxiv_2510_15321.cantorBinaryDiag_ne`,
  `Papers.arxiv_2510_15321.cantorBinaryDiag_notMem_range`: Cantor's classical anti-diagonal binary
  sequence.
* `Papers.arxiv_2510_15321.inductiveBinaryDiag`,
  `Papers.arxiv_2510_15321.inductiveBinaryDiag_apply`,
  `Papers.arxiv_2510_15321.inductiveBinaryDiag_zero`,
  `Papers.arxiv_2510_15321.binaryInitSeg_inductiveBinaryDiag_ne`,
  `Papers.arxiv_2510_15321.inductiveBinaryDiag_ne`,
  `Papers.arxiv_2510_15321.inductiveBinaryDiag_notMem_range`: Salehi's strong-inductive binary
  sequence and its prefix-separation properties.
* `Papers.arxiv_2510_15321.shiftedUnitBinarySeq`,
  `Papers.arxiv_2510_15321.inductiveBinaryDiag_shiftedUnitBinarySeq_ne_cantorBinaryDiag`,
  `Papers.arxiv_2510_15321.exists_injective_inductiveBinaryDiag_ne_cantorBinaryDiag`: concrete
  injective witness separating `Papers.arxiv_2510_15321.inductiveBinaryDiag` from
  `Papers.arxiv_2510_15321.cantorBinaryDiag`.
* `Papers.arxiv_2510_15321.not_countable_finTwo_seq`,
  `Papers.arxiv_2510_15321.not_countable_univ_finTwo_seq`: uncountability of the space of
  infinite binary sequences `ℕ → Fin 2`.

## Source correspondence

`Cantor-Induction-1.tex` (Section 2.1, lines 95–124):

* Initial segments `s|_{≤ n}` (line 96): `Papers.arxiv_2510_15321.binaryInitSeg`,
  `Papers.arxiv_2510_15321.binaryInitSeg_succ`, `Papers.arxiv_2510_15321.binaryInitSeg_eq_iff`.
* Classical diagonal sequence `c|_i = 1 - s_i|_i` (lines 96–97):
  `Papers.arxiv_2510_15321.cantorBinaryDiag`,
  `Papers.arxiv_2510_15321.cantorBinaryDiag_eq_ite`,
  `Papers.arxiv_2510_15321.cantorBinaryDiag_notMem_range`.
* Strong-inductive sequence `σ = ⟨σ_n⟩_{n > 0}` and base case `σ_1 = 1 - s_1|_1` (lines 96–106):
  `Papers.arxiv_2510_15321.inductiveBinaryDiag`,
  `Papers.arxiv_2510_15321.inductiveBinaryDiag_apply`,
  `Papers.arxiv_2510_15321.inductiveBinaryDiag_zero`.
* Theorem 1 (`[Cantor, 1890]`, lines 108–121):
  `Papers.arxiv_2510_15321.binaryInitSeg_inductiveBinaryDiag_ne`,
  `Papers.arxiv_2510_15321.inductiveBinaryDiag_ne`,
  `Papers.arxiv_2510_15321.inductiveBinaryDiag_notMem_range`,
  `Papers.arxiv_2510_15321.not_countable_finTwo_seq`,
  `Papers.arxiv_2510_15321.not_countable_univ_finTwo_seq`.
* Remark on non-diagonal disagreement vs prefix disagreement (line 123):
  `Papers.arxiv_2510_15321.shiftedUnitBinarySeq`,
  `Papers.arxiv_2510_15321.inductiveBinaryDiag_shiftedUnitBinarySeq_eq_at_one`,
  `Papers.arxiv_2510_15321.exists_injective_inductiveBinaryDiag_ne_cantorBinaryDiag`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_15321

open Function

/-! ### Finite initial segments of infinite binary sequences -/

/-- The initial segment of length `n` of an infinite binary sequence `s : ℕ → Fin 2`, represented
as the list `[s 0, s 1, ..., s (n - 1)]`. -/
def binaryInitSeg (s : ℕ → Fin 2) (n : ℕ) : List (Fin 2) :=
  List.ofFn fun i : Fin n ↦ s i

/-- Explicit unfolding of `Papers.arxiv_2510_15321.binaryInitSeg`. -/
theorem binaryInitSeg_def (s : ℕ → Fin 2) (n : ℕ) :
    binaryInitSeg s n = List.ofFn fun i : Fin n ↦ s i :=
  rfl

/-- The length-`0` initial segment of any infinite binary sequence is empty. -/
@[simp, grind =]
theorem binaryInitSeg_zero (s : ℕ → Fin 2) : binaryInitSeg s 0 = [] :=
  List.ofFn_zero

/-- The length-`(n + 1)` initial segment of `s` is obtained by appending `[s n]` to its length-`n`
initial segment. -/
theorem binaryInitSeg_succ (s : ℕ → Fin 2) (n : ℕ) :
    binaryInitSeg s (n + 1) = binaryInitSeg s n ++ [s n] := by
  rw [binaryInitSeg_def, List.ofFn_succ', List.concat_eq_append]
  rfl

/-- The length-`1` initial segment of `s` is the singleton list `[s 0]`. -/
theorem binaryInitSeg_one (s : ℕ → Fin 2) : binaryInitSeg s 1 = [s 0] := by
  rw [binaryInitSeg_succ, binaryInitSeg_zero, List.nil_append]

/-- The initial segment `binaryInitSeg s n` has length `n`. -/
@[simp, grind =]
theorem length_binaryInitSeg (s : ℕ → Fin 2) (n : ℕ) : (binaryInitSeg s n).length = n := by
  simp [binaryInitSeg_def]

/-- Indexing into `binaryInitSeg s n` at position `i` recovers `s i`. -/
@[simp, grind =]
theorem getElem_binaryInitSeg (s : ℕ → Fin 2) (n i : ℕ) (hi : i < (binaryInitSeg s n).length) :
    (binaryInitSeg s n)[i] = s i := by
  simp [binaryInitSeg_def]

/-- Two infinite binary sequences have equal initial segments of length `n` if and only if they
agree at every index `i < n`. -/
theorem binaryInitSeg_eq_iff {s t : ℕ → Fin 2} {n : ℕ} :
    binaryInitSeg s n = binaryInitSeg t n ↔ ∀ i < n, s i = t i := by
  rw [binaryInitSeg_def, binaryInitSeg_def, List.ofFn_inj, funext_iff, Fin.forall_iff]

/-- Congruence of `Papers.arxiv_2510_15321.binaryInitSeg` from agreement below `n`. -/
theorem binaryInitSeg_congr {s t : ℕ → Fin 2} {n : ℕ} (h : ∀ i < n, s i = t i) :
    binaryInitSeg s n = binaryInitSeg t n :=
  binaryInitSeg_eq_iff.mpr h

/-! ### Cantor's classical anti-diagonal binary sequence -/

/-- Cantor's classical diagonal binary sequence associated to a sequence `s : ℕ → ℕ → Fin 2` of
infinite binary sequences, defined pointwise by `i ↦ 1 - s i i`. -/
def cantorBinaryDiag (s : ℕ → ℕ → Fin 2) : ℕ → Fin 2 :=
  fun i ↦ 1 - s i i

/-- Explicit unfolding of `Papers.arxiv_2510_15321.cantorBinaryDiag`. -/
theorem cantorBinaryDiag_def (s : ℕ → ℕ → Fin 2) :
    cantorBinaryDiag s = fun i ↦ 1 - s i i :=
  rfl

/-- Evaluation of `Papers.arxiv_2510_15321.cantorBinaryDiag` at index `i`. -/
@[simp, grind =]
theorem cantorBinaryDiag_apply (s : ℕ → ℕ → Fin 2) (i : ℕ) :
    cantorBinaryDiag s i = 1 - s i i :=
  rfl

/-- Case-split characterization of `Papers.arxiv_2510_15321.cantorBinaryDiag`:
its `i`-th entry is `0` when `s i i = 1` and `1` when `s i i = 0`. -/
theorem cantorBinaryDiag_eq_ite (s : ℕ → ℕ → Fin 2) (i : ℕ) :
    cantorBinaryDiag s i = if s i i = 1 then 0 else 1 := by
  rw [cantorBinaryDiag_apply]
  match s i i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- Cantor's diagonal binary sequence differs from `s i` at the `i`-th coordinate. -/
theorem cantorBinaryDiag_apply_ne (s : ℕ → ℕ → Fin 2) (i : ℕ) :
    cantorBinaryDiag s i ≠ s i i := by
  rw [cantorBinaryDiag_eq_ite]
  split_ifs with h
  · rw [h]
    decide
  · exact Ne.symm h

/-- Cantor's diagonal binary sequence differs from every sequence `s i` in the given list. -/
theorem cantorBinaryDiag_ne (s : ℕ → ℕ → Fin 2) (i : ℕ) : cantorBinaryDiag s ≠ s i := by
  intro h
  exact cantorBinaryDiag_apply_ne s i (congrFun h i)

/-- Cantor's diagonal binary sequence does not belong to the range of `s`. -/
theorem cantorBinaryDiag_notMem_range (s : ℕ → ℕ → Fin 2) :
    cantorBinaryDiag s ∉ Set.range s := by
  rintro ⟨i, hi⟩
  exact cantorBinaryDiag_ne s i hi.symm

/-! ### Strong-inductive binary sequence construction -/

/-- Salehi's strong-inductive binary sequence associated to `s : ℕ → ℕ → Fin 2`: at index `n`,
its bit is `0` if appending `0` to the length-`n` prefix already constructed differs from the
length-`(n + 1)` initial segment of `s n`, and `1` otherwise. -/
def inductiveBinaryDiag (s : ℕ → ℕ → Fin 2) (n : ℕ) : Fin 2 :=
  if (List.ofFn fun i : Fin n ↦ inductiveBinaryDiag s i.1) ++ [0] ≠
      binaryInitSeg (s n) (n + 1) then
    0
  else
    1
termination_by n
decreasing_by exact i.2

/-- Exact strong-recursive unfolding equation for
`Papers.arxiv_2510_15321.inductiveBinaryDiag` in terms of
`Papers.arxiv_2510_15321.binaryInitSeg`. -/
theorem inductiveBinaryDiag_apply (s : ℕ → ℕ → Fin 2) (n : ℕ) :
    inductiveBinaryDiag s n =
      if binaryInitSeg (inductiveBinaryDiag s) n ++ [0] ≠
          binaryInitSeg (s n) (n + 1) then
        0
      else
        1 := by
  conv_lhs => unfold inductiveBinaryDiag
  rfl

/-- At index `0`, the strong-inductive sequence agrees with `1 - s 0 0` (the empty prefix
concatenated with `[0]` is compared against `[s 0 0]`). -/
@[simp, grind =]
theorem inductiveBinaryDiag_zero (s : ℕ → ℕ → Fin 2) :
    inductiveBinaryDiag s 0 = 1 - s 0 0 := by
  rw [inductiveBinaryDiag_apply, binaryInitSeg_zero, binaryInitSeg_one, List.nil_append]
  match s 0 0 with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- For every `n : ℕ`, the length-`(n + 1)` initial segment of `inductiveBinaryDiag s` differs
from the length-`(n + 1)` initial segment of `s n`. -/
theorem binaryInitSeg_inductiveBinaryDiag_ne (s : ℕ → ℕ → Fin 2) (n : ℕ) :
    binaryInitSeg (inductiveBinaryDiag s) (n + 1) ≠ binaryInitSeg (s n) (n + 1) := by
  rw [binaryInitSeg_succ, inductiveBinaryDiag_apply]
  split_ifs with h
  · exact h
  · push Not at h
    rw [← h, ne_eq, List.append_cancel_left_eq]
    decide

/-- For every `n : ℕ`, the strong-inductive sequence `inductiveBinaryDiag s` is distinct from
`s n`. -/
theorem inductiveBinaryDiag_ne (s : ℕ → ℕ → Fin 2) (n : ℕ) :
    inductiveBinaryDiag s ≠ s n := by
  intro h
  exact binaryInitSeg_inductiveBinaryDiag_ne s n (congrArg (binaryInitSeg · (n + 1)) h)

/-- The strong-inductive sequence `inductiveBinaryDiag s` lies outside `Set.range s`. -/
theorem inductiveBinaryDiag_notMem_range (s : ℕ → ℕ → Fin 2) :
    inductiveBinaryDiag s ∉ Set.range s := by
  rintro ⟨n, hn⟩
  exact inductiveBinaryDiag_ne s n hn.symm

/-! ### Separation from Cantor's classical diagonal sequence -/

/-- Explicit family of infinite binary sequences sending `n` to the indicator of `{n + 1}`. All
sequences in the family are pairwise distinct, yet `inductiveBinaryDiag` and `cantorBinaryDiag`
produce different sequences on it. -/
def shiftedUnitBinarySeq (n k : ℕ) : Fin 2 :=
  if k = n + 1 then 1 else 0

/-- Explicit unfolding of `Papers.arxiv_2510_15321.shiftedUnitBinarySeq`. -/
theorem shiftedUnitBinarySeq_def (n k : ℕ) :
    shiftedUnitBinarySeq n k = if k = n + 1 then 1 else 0 :=
  rfl

/-- Evaluation of `Papers.arxiv_2510_15321.shiftedUnitBinarySeq`. -/
@[simp, grind =]
theorem shiftedUnitBinarySeq_apply (n k : ℕ) :
    shiftedUnitBinarySeq n k = if k = n + 1 then 1 else 0 :=
  rfl

/-- The family `Papers.arxiv_2510_15321.shiftedUnitBinarySeq` consists of pairwise distinct
binary sequences. -/
theorem shiftedUnitBinarySeq_injective : Injective shiftedUnitBinarySeq := by
  intro m n hmn
  have hval := congrFun hmn (m + 1)
  simp only [shiftedUnitBinarySeq_apply, ↓reduceIte] at hval
  split_ifs at hval with h
  · omega
  · exact absurd hval (by decide)

/-- On `Papers.arxiv_2510_15321.shiftedUnitBinarySeq`, the strong-inductive sequence takes
value `0` at index `1` because the length-`2` candidate prefix `[1, 0]` already differs from
`[0, 0]`. -/
theorem inductiveBinaryDiag_shiftedUnitBinarySeq_one :
    inductiveBinaryDiag shiftedUnitBinarySeq 1 = 0 := by
  rw [inductiveBinaryDiag_apply, binaryInitSeg_one, inductiveBinaryDiag_zero, binaryInitSeg_succ,
    binaryInitSeg_one]
  decide

/-- On `Papers.arxiv_2510_15321.shiftedUnitBinarySeq`, `inductiveBinaryDiag` agrees with the
`1`-st sequence at index `1`, illustrating that separation occurs on the length-`2` initial
segment rather than at the `1`-st coordinate itself. -/
theorem inductiveBinaryDiag_shiftedUnitBinarySeq_eq_at_one :
    inductiveBinaryDiag shiftedUnitBinarySeq 1 = shiftedUnitBinarySeq 1 1 := by
  rw [inductiveBinaryDiag_shiftedUnitBinarySeq_one]
  decide

/-- On `Papers.arxiv_2510_15321.shiftedUnitBinarySeq`, Cantor's diagonal sequence differs from
Salehi's strong-inductive sequence. -/
theorem inductiveBinaryDiag_shiftedUnitBinarySeq_ne_cantorBinaryDiag :
    inductiveBinaryDiag shiftedUnitBinarySeq ≠ cantorBinaryDiag shiftedUnitBinarySeq := by
  intro h
  have h1 := congrFun h 1
  rw [inductiveBinaryDiag_shiftedUnitBinarySeq_one, cantorBinaryDiag_apply] at h1
  revert h1
  decide

/-- There exists an injective sequence `s` of infinite binary sequences on which
`inductiveBinaryDiag s ≠ cantorBinaryDiag s` and `inductiveBinaryDiag s n = s n n` for some `n`. -/
theorem exists_injective_inductiveBinaryDiag_ne_cantorBinaryDiag :
    ∃ s : ℕ → ℕ → Fin 2, Injective s ∧ inductiveBinaryDiag s ≠ cantorBinaryDiag s ∧
      ∃ n, inductiveBinaryDiag s n = s n n :=
  ⟨shiftedUnitBinarySeq, shiftedUnitBinarySeq_injective,
    inductiveBinaryDiag_shiftedUnitBinarySeq_ne_cantorBinaryDiag,
    1, inductiveBinaryDiag_shiftedUnitBinarySeq_eq_at_one⟩

/-! ### Uncountability of infinite binary sequences -/

/-- The type `ℕ → Fin 2` of infinite binary sequences is not countable, proved directly from the
strong-inductive prefix-separation construction
`Papers.arxiv_2510_15321.inductiveBinaryDiag`. -/
theorem not_countable_finTwo_seq : ¬ Countable (ℕ → Fin 2) := by
  intro h
  obtain ⟨s, hs⟩ := exists_surjective_nat (ℕ → Fin 2)
  exact inductiveBinaryDiag_notMem_range s (hs (inductiveBinaryDiag s))

/-- The set of all infinite binary sequences `(Set.univ : Set (ℕ → Fin 2))` is not countable. -/
theorem not_countable_univ_finTwo_seq : ¬ (Set.univ : Set (ℕ → Fin 2)).Countable := by
  rw [Set.countable_univ_iff]
  exact not_countable_finTwo_seq

end Papers.arxiv_2510_15321

end
