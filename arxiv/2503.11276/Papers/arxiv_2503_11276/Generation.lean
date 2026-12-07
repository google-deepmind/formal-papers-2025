module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Pearce-Crump, "Permutation
   Equivariant Neural Networks for Symmetric Tensors", arXiv:2503.11276 (v2),
   https://arxiv.org/abs/2503.11276v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BoundedWeakComposition
public import Papers.arxiv_2503_11276.Bipartitions
public import TauCeti.Combinatorics.Young.OfRowLens

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Sym.Card

/-!
# Generating All $(k,l)$-Bipartitions Having at Most $n$ Blocks (Appendix B)

This module formalizes Appendix B of `arXiv:2503.11276` (`v1`), giving the constructive
bijection between valid pairs `(\lambda, \mu)` and $(k,l)$-bipartitions having at most `n`
blocks, together with a fast computable enumerator verifying the worked examples and
Table `\ref{p(k,l)values}` under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2503_11276.BoundedPartition`: integer partitions of `q` into `n` parts
  (allowing zero parts), represented as antitone tuples `Fin n → ℕ` summing to `q`.
- `Papers.arxiv_2503_11276.BoundedPartition.toYoungDiagram`,
  `Papers.arxiv_2503_11276.BoundedPartition.equivYoungDiagram`: canonical Young diagram
  embedding via `YoungDiagram.ofRowLensFin`.
- `Papers.arxiv_2503_11276.WeakComposition`, `Papers.arxiv_2503_11276.IsPartitionOrder`,
  `Papers.arxiv_2503_11276.WeakComposition.equivBoundedWeakCompositions`: weak compositions of
  `m` into `n` parts and equivalence with `Combinatorics.boundedWeakCompositions`.
- `Papers.arxiv_2503_11276.FitsInside`, `Papers.arxiv_2503_11276.PassesSupportTest`,
  `Papers.arxiv_2503_11276.PassesDuplicationTest`,
  `Papers.arxiv_2503_11276.IsValidPair`: Steps 4–6 and the Duplication Test (Orange Box).
- `Papers.arxiv_2503_11276.pairToBipartition`,
  `Papers.arxiv_2503_11276.validPairEquivBipartition`: Step 7 leg-turning bijection.
- `Papers.arxiv_2503_11276.computePBounded`, `Papers.arxiv_2503_11276.computePTotal`:
  computable recursive counters for $p_n(k,l)$ and $p(k,l)$.

## Main results

- `Papers.arxiv_2503_11276.card_weakComposition`: stars-and-bars count
  $\binom{m + n - 1}{m}$.
- `Papers.arxiv_2503_11276.fitsInside_iff_mem_boundedWeakCompositions`,
  `Papers.arxiv_2503_11276.fitsInside_iff_cells_subset`,
  `Papers.arxiv_2503_11276.passesSupportTest_of_fitsInside`: Young diagram containment and
  support-test implications.
- `Papers.arxiv_2503_11276.pBounded_eq_card_validPairs`,
  `Papers.arxiv_2503_11276.pTotal_eq_card_validPairs`: exact cardinality formulas for
  $p_n(k,l)$ and $p(k,l)$.
- `Papers.arxiv_2503_11276.computePBounded_eq_pBounded`,
  `Papers.arxiv_2503_11276.computePTotal_eq_pTotal`: correctness of the computable counters.
- `Papers.arxiv_2503_11276.pBounded_three_three_two`,
  `Papers.arxiv_2503_11276.duplicationTest_example_two_two_one_zero_two_zero`,
  `Papers.arxiv_2503_11276.table_pTotal_values`: Appendix B examples and all 36 entries of
  Table `\ref{p(k,l)values}` (`0 ≤ k, l ≤ 5`), including `pTotal 5 5 = 339`.
-/

@[expose] public section

namespace Papers.arxiv_2503_11276

/-! ### Bounded Integer Partitions and Weak Compositions -/

/-- Integer partitions of `q` into at most `n` positive parts, extended by trailing zeros to an
antitone `n`-tuple `Fin n → ℕ` summing to `q`. -/
abbrev BoundedPartition (q n : ℕ) : Type :=
  {lam : Fin n → ℕ // Antitone lam ∧ ∑ i, lam i = q}

/-- Equivalence between `BoundedPartition q n` and a subtype of `Fin n → Fin (q + 1)`, providing
a computable `Fintype` instance. -/
def boundedPartitionEquivFin (q n : ℕ) :
    BoundedPartition q n ≃
      {f : Fin n → Fin (q + 1) // Antitone (fun i => (f i).1) ∧ ∑ i, (f i).1 = q} where
  toFun lam :=
    ⟨fun i => ⟨lam.1 i, Nat.lt_succ_of_le (by
      calc
        lam.1 i ≤ ∑ j, lam.1 j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        _ = q := lam.2.2)⟩,
      lam.2⟩
  invFun f := ⟨fun i => (f.1 i).1, f.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (funext fun _ => Fin.ext rfl)

instance instFintypeBoundedPartition (q n : ℕ) : Fintype (BoundedPartition q n) :=
  Fintype.ofEquiv _ (boundedPartitionEquivFin q n).symm

namespace BoundedPartition

/-- The Young diagram associated with a bounded partition `lam`, constructed via
`YoungDiagram.ofRowLensFin`. -/
def toYoungDiagram {q n : ℕ} (lam : BoundedPartition q n) : YoungDiagram :=
  YoungDiagram.ofRowLensFin lam.1 lam.2.1

theorem toYoungDiagram_def {q n : ℕ} (lam : BoundedPartition q n) :
    lam.toYoungDiagram = YoungDiagram.ofRowLensFin lam.1 lam.2.1 := rfl

@[simp]
theorem rowLen_toYoungDiagram {q n : ℕ} (lam : BoundedPartition q n) (i : Fin n) :
    lam.toYoungDiagram.rowLen i = lam.1 i :=
  YoungDiagram.rowLen_ofRowLensFin lam.1 lam.2.1 i

@[simp]
theorem colLen_zero_toYoungDiagram_le {q n : ℕ} (lam : BoundedPartition q n) :
    lam.toYoungDiagram.colLen 0 ≤ n :=
  YoungDiagram.colLen_zero_ofRowLensFin_le lam.1 lam.2.1

@[simp]
theorem card_toYoungDiagram {q n : ℕ} (lam : BoundedPartition q n) :
    lam.toYoungDiagram.card = q := by
  rw [toYoungDiagram_def, YoungDiagram.card_ofRowLensFin, lam.2.2]

/-- Bijection between `BoundedPartition q n` and Young diagrams with at most `n` rows and `q`
cells. -/
def equivYoungDiagram (q n : ℕ) :
    BoundedPartition q n ≃ {d : YoungDiagram // d.colLen 0 ≤ n ∧ d.card = q} where
  toFun lam := ⟨lam.toYoungDiagram, lam.colLen_zero_toYoungDiagram_le, lam.card_toYoungDiagram⟩
  invFun d :=
    ⟨fun i => d.1.rowLen i,
      ⟨fun _ _ h => d.1.rowLen_anti _ _ h, by
        rw [Fin.sum_univ_eq_sum_range, ← YoungDiagram.card_eq_sum_range_rowLen d.1 d.2.1, d.2.2]⟩⟩
  left_inv lam := Subtype.ext (funext fun i => lam.rowLen_toYoungDiagram i)
  right_inv d := Subtype.ext (YoungDiagram.ofRowLensFin_rowLen d.1 d.2.1)

end BoundedPartition

/-- Weak compositions of `m` into `n` nonnegative parts. -/
abbrev WeakComposition (m n : ℕ) : Type :=
  {mu : Fin n → ℕ // ∑ i, mu i = m}

/-- A tuple `mu : Fin n → ℕ` is in partition order when its entries are weakly decreasing. -/
def IsPartitionOrder {n : ℕ} (mu : Fin n → ℕ) : Prop :=
  Antitone mu

theorem isPartitionOrder_def {n : ℕ} (mu : Fin n → ℕ) :
    IsPartitionOrder mu ↔ Antitone mu := Iff.rfl

/-- Equivalence between `WeakComposition m n` and a subtype of `Fin n → Fin (m + 1)`, providing
a computable `Fintype` instance. -/
def weakCompositionEquivFin (m n : ℕ) :
    WeakComposition m n ≃ {f : Fin n → Fin (m + 1) // ∑ i, (f i).1 = m} where
  toFun mu :=
    ⟨fun i => ⟨mu.1 i, Nat.lt_succ_of_le (by
      calc
        mu.1 i ≤ ∑ j, mu.1 j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        _ = m := mu.2)⟩,
      mu.2⟩
  invFun f := ⟨fun i => (f.1 i).1, f.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (funext fun _ => Fin.ext rfl)

instance instFintypeWeakComposition (m n : ℕ) : Fintype (WeakComposition m n) :=
  Fintype.ofEquiv _ (weakCompositionEquivFin m n).symm

namespace WeakComposition

/-- Equivalence between `WeakComposition m n` and
`Combinatorics.boundedWeakCompositions (fun _ : Fin n => m) m`. -/
noncomputable def equivBoundedWeakCompositions (m n : ℕ) :
    WeakComposition m n ≃ Combinatorics.boundedWeakCompositions (fun _ : Fin n => m) m where
  toFun mu :=
    ⟨mu.1, Combinatorics.mem_boundedWeakCompositions_iff.mpr
      ⟨fun i => by
        calc
          mu.1 i ≤ ∑ j, mu.1 j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          _ = m := mu.2, mu.2⟩⟩
  invFun x := ⟨x.1, (Combinatorics.mem_boundedWeakCompositions_iff.mp x.2).2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Bijection between weak compositions of `m` into `n` parts and unordered `m`-tuples
`Sym (Fin n) m`. -/
def equivSym (m n : ℕ) : WeakComposition m n ≃ Sym (Fin n) m where
  toFun mu :=
    ⟨(Finset.univ : Finset (Fin n)).val.bind fun i => Multiset.replicate (mu.1 i) i, by
      simp only [Multiset.card_bind, Function.comp_def, Multiset.card_replicate]
      exact mu.2⟩
  invFun s :=
    ⟨fun i => Multiset.count i s.1, by
      calc
        ∑ i : Fin n, Multiset.count i s.1 =
            ∑ i ∈ s.1.toFinset, Multiset.count i s.1 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
          exact Multiset.count_eq_zero.mpr (by simpa using hi)
        _ = s.1.card := Multiset.toFinset_sum_count_eq _
        _ = m := s.2⟩
  left_inv mu := by
    ext i
    simp only [Multiset.count_bind, Multiset.count_replicate]
    rw [← Finset.sum_eq_multiset_sum]
    simp
  right_inv s := by
    apply Sym.coe_injective
    ext a
    change Multiset.count a
      ((Finset.univ : Finset (Fin n)).val.bind fun i =>
        Multiset.replicate (Multiset.count i s.1) i) = Multiset.count a s.1
    rw [Multiset.count_bind]
    simp only [Multiset.count_replicate]
    rw [← Finset.sum_eq_multiset_sum]
    simp

end WeakComposition

/-- Stars-and-bars count of weak compositions of `m` into `n` parts:
`Nat.choose (m + n - 1) m` (which is `1` when `n = 0 ∧ m = 0` and `0` when `n = 0 ∧ m > 0`). -/
theorem card_weakComposition (m n : ℕ) :
    Fintype.card (WeakComposition m n) = Nat.choose (m + n - 1) m := by
  rw [Fintype.card_congr (WeakComposition.equivSym m n), Sym.card_sym_eq_choose, Fintype.card_fin,
    add_comm n m]

theorem card_weakComposition_zero_right_zero :
    Fintype.card (WeakComposition 0 0) = 1 := by
  rw [card_weakComposition]
  decide

theorem card_weakComposition_zero_right_pos {m : ℕ} (hm : 0 < m) :
    Fintype.card (WeakComposition m 0) = 0 := by
  rw [card_weakComposition]
  exact Nat.choose_eq_zero_of_lt (by omega)

/-! ### Fits-Inside, Support Test, Duplication Test, and Valid Pairs -/

/-- A weak composition `mu` fits inside a bounded partition `lam` when `mu.1 i ≤ lam.1 i` for
all indices `i : Fin n`. -/
def FitsInside {m q n : ℕ} (mu : WeakComposition m n) (lam : BoundedPartition q n) : Prop :=
  ∀ i : Fin n, mu.1 i ≤ lam.1 i

instance instDecidableFitsInside {m q n : ℕ} (mu : WeakComposition m n)
    (lam : BoundedPartition q n) : Decidable (FitsInside mu lam) :=
  inferInstanceAs (Decidable (∀ i : Fin n, mu.1 i ≤ lam.1 i))

theorem fitsInside_def {m q n : ℕ} (mu : WeakComposition m n) (lam : BoundedPartition q n) :
    FitsInside mu lam ↔ ∀ i : Fin n, mu.1 i ≤ lam.1 i := Iff.rfl

theorem fitsInside_iff_mem_boundedWeakCompositions {m q n : ℕ}
    (mu : WeakComposition m n) (lam : BoundedPartition q n) :
    FitsInside mu lam ↔ mu.1 ∈ Combinatorics.boundedWeakCompositions lam.1 m := by
  rw [fitsInside_def, Combinatorics.mem_boundedWeakCompositions_iff]
  exact ⟨fun h => ⟨h, mu.2⟩, fun h => h.1⟩

theorem fitsInside_iff_cells_subset {m q n : ℕ}
    (mu : WeakComposition m n) (lam : BoundedPartition q n) :
    FitsInside mu lam ↔ ∀ (i : Fin n) (j : ℕ), j < mu.1 i → (i.1, j) ∈ lam.toYoungDiagram := by
  constructor
  · intro h i j hj
    rw [BoundedPartition.toYoungDiagram_def, YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.rowLen_ofRowLensFin]
    exact lt_of_lt_of_le hj (h i)
  · intro h i
    rcases Nat.eq_zero_or_pos (mu.1 i) with h0 | hpos
    · omega
    · have hmem := h i (mu.1 i - 1) (by omega)
      rw [BoundedPartition.toYoungDiagram_def, YoungDiagram.mem_iff_lt_rowLen,
        YoungDiagram.rowLen_ofRowLensFin] at hmem
      omega

theorem fitsInside_iff_youngDiagram_le {m q n : ℕ}
    (mu : WeakComposition m n) (lam : BoundedPartition q n)
    (hmu : IsPartitionOrder mu.1) :
    FitsInside mu lam ↔ YoungDiagram.ofRowLensFin mu.1 hmu ≤ lam.toYoungDiagram := by
  rw [BoundedPartition.toYoungDiagram_def, YoungDiagram.le_iff_forall_rowLen_le]
  constructor
  · intro h i
    by_cases hi : i < n
    · rw [YoungDiagram.rowLen_ofRowLensFin mu.1 hmu ⟨i, hi⟩,
        YoungDiagram.rowLen_ofRowLensFin lam.1 lam.2.1 ⟨i, hi⟩]
      exact h ⟨i, hi⟩
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le mu.1 hmu (Nat.le_of_not_lt hi)]
      exact Nat.zero_le _
  · intro h i
    have hi := h i.1
    rwa [YoungDiagram.rowLen_ofRowLensFin mu.1 hmu i,
      YoungDiagram.rowLen_ofRowLensFin lam.1 lam.2.1 i] at hi

theorem le_of_fitsInside {m q n : ℕ} {mu : WeakComposition m n} {lam : BoundedPartition q n}
    (h : FitsInside mu lam) : m ≤ q := by
  rw [← mu.2, ← lam.2.2]
  exact Finset.sum_le_sum fun i _ => h i

/-- Step 4 (Support Test): `mu` has zeros wherever `lam` has zeros. -/
def PassesSupportTest {m q n : ℕ} (lam : BoundedPartition q n) (mu : WeakComposition m n) : Prop :=
  ∀ i : Fin n, lam.1 i = 0 → mu.1 i = 0

instance instDecidablePassesSupportTest {m q n : ℕ} (lam : BoundedPartition q n)
    (mu : WeakComposition m n) : Decidable (PassesSupportTest lam mu) :=
  inferInstanceAs (Decidable (∀ i : Fin n, lam.1 i = 0 → mu.1 i = 0))

theorem passesSupportTest_def {m q n : ℕ} (lam : BoundedPartition q n)
    (mu : WeakComposition m n) :
    PassesSupportTest lam mu ↔ ∀ i : Fin n, lam.1 i = 0 → mu.1 i = 0 := Iff.rfl

theorem passesSupportTest_of_fitsInside {m q n : ℕ} {mu : WeakComposition m n}
    {lam : BoundedPartition q n} (h : FitsInside mu lam) : PassesSupportTest lam mu := by
  intro i hi
  have hle := h i
  omega

/-- Because `lam.1` is antitone, its nonzero entries occupy an initial prefix `{i | i.1 < t}`. -/
private lemma antitone_pos_iff_lt_card {n : ℕ} {f : Fin n → ℕ} (hf : Antitone f) :
    ∀ i : Fin n, 0 < f i ↔ i.1 < (Finset.univ.filter fun j : Fin n => 0 < f j).card := by
  set S := Finset.univ.filter fun j : Fin n => 0 < f j
  intro i
  constructor
  · intro hi
    have hsub : Finset.univ.filter (fun j : Fin n => j.1 ≤ i.1) ⊆ S := by
      intro j hj
      rw [Finset.mem_filter] at hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_lt_of_le hi (hf hj.2)⟩
    have hcard_le : (Finset.univ.filter fun j : Fin n => j.1 ≤ i.1).card = i.1 + 1 := by
      have himg : Finset.univ.filter (fun j : Fin n => j.1 ≤ i.1) =
          (Finset.range (i.1 + 1)).attach.map
            ⟨fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩,
              fun _ _ h => Subtype.ext (congrArg Fin.val h)⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
        constructor
        · intro hj
          exact ⟨j.1, by omega, rfl⟩
        · rintro ⟨a, ha, rfl⟩
          omega
      rw [himg, Finset.card_map, Finset.card_attach, Finset.card_range]
    have hle := Finset.card_le_card hsub
    omega
  · intro hi
    by_contra hnot
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin n => j.1 < i.1) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ j, ?_⟩
      by_contra hij
      have hle : i ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hij)
      have hpos : 0 < f i := lt_of_lt_of_le hj.2 (hf hle)
      exact hnot hpos
    have hcard_lt : (Finset.univ.filter fun j : Fin n => j.1 < i.1).card = i.1 := by
      have himg : Finset.univ.filter (fun j : Fin n => j.1 < i.1) =
          (Finset.range i.1).attach.map
            ⟨fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩,
              fun _ _ h => Subtype.ext (congrArg Fin.val h)⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
        constructor
        · intro hj
          exact ⟨j.1, hj, rfl⟩
        · rintro ⟨a, ha, rfl⟩
          exact ha
      rw [himg, Finset.card_map, Finset.card_attach, Finset.card_range]
    have hle := Finset.card_le_card hsub
    omega

theorem passesSupportTest_iff_zero_ge_numParts {m q n : ℕ}
    (lam : BoundedPartition q n) (mu : WeakComposition m n) :
    PassesSupportTest lam mu ↔
      ∀ i : Fin n, (Finset.univ.filter fun j : Fin n => 0 < lam.1 j).card ≤ i.1 → mu.1 i = 0 := by
  refine ⟨fun h i hi => h i ?_, fun h i hi => h i ?_⟩
  · by_contra hpos
    have hlt := (antitone_pos_iff_lt_card lam.2.1 i).mp (Nat.pos_of_ne_zero hpos)
    omega
  · by_contra hlt
    have hpos : 0 < lam.1 i := (antitone_pos_iff_lt_card lam.2.1 i).mpr (Nat.lt_of_not_le hlt)
    omega

/-- Step 5 / Orange Box (Duplication Test): on every block of indices where `lam` takes the same
value, the entries of `mu` are in partition order (weakly decreasing). -/
def PassesDuplicationTest {m q n : ℕ} (lam : BoundedPartition q n)
    (mu : WeakComposition m n) : Prop :=
  ∀ {i j : Fin n}, i ≤ j → lam.1 i = lam.1 j → mu.1 j ≤ mu.1 i

instance instDecidablePassesDuplicationTest {m q n : ℕ} (lam : BoundedPartition q n)
    (mu : WeakComposition m n) : Decidable (PassesDuplicationTest lam mu) :=
  inferInstanceAs (Decidable (∀ i j : Fin n, i ≤ j → lam.1 i = lam.1 j → mu.1 j ≤ mu.1 i))

theorem passesDuplicationTest_def {m q n : ℕ} (lam : BoundedPartition q n)
    (mu : WeakComposition m n) :
    PassesDuplicationTest lam mu ↔
      ∀ {i j : Fin n}, i ≤ j → lam.1 i = lam.1 j → mu.1 j ≤ mu.1 i := Iff.rfl

theorem passesDuplicationTest_iff_nonzero {m q n : ℕ} (lam : BoundedPartition q n)
    (mu : WeakComposition m n) (hs : PassesSupportTest lam mu) :
    PassesDuplicationTest lam mu ↔
      ∀ {i j : Fin n}, 0 < lam.1 i → i ≤ j → lam.1 i = lam.1 j → mu.1 j ≤ mu.1 i := by
  refine ⟨fun h _ _ _ hij heq => h hij heq, fun h i j hij heq => ?_⟩
  rcases Nat.eq_zero_or_pos (lam.1 i) with hi0 | hipos
  · have hj0 : lam.1 j = 0 := heq.symm.trans hi0
    rw [hs i hi0, hs j hj0]
  · exact h hipos hij heq

/-- Valid `(lam, mu)` pairs in Appendix B Step 6: passing the Support Test, the Duplication Test,
and fitting inside `lam`. -/
def IsValidPair (k l : ℕ) {n : ℕ} (lam : BoundedPartition (k + l) n)
    (mu : WeakComposition (min k l) n) : Prop :=
  PassesSupportTest lam mu ∧ PassesDuplicationTest lam mu ∧ FitsInside mu lam

instance instDecidableIsValidPair (k l : ℕ) {n : ℕ} (lam : BoundedPartition (k + l) n)
    (mu : WeakComposition (min k l) n) : Decidable (IsValidPair k l lam mu) :=
  inferInstanceAs
    (Decidable (PassesSupportTest lam mu ∧ PassesDuplicationTest lam mu ∧ FitsInside mu lam))

theorem isValidPair_def (k l : ℕ) {n : ℕ} (lam : BoundedPartition (k + l) n)
    (mu : WeakComposition (min k l) n) :
    IsValidPair k l lam mu ↔
      PassesSupportTest lam mu ∧ PassesDuplicationTest lam mu ∧ FitsInside mu lam := Iff.rfl

/-! ### Leg-Turning Construction and Generation Bijection -/

/-- Chooses the coordinate whose sum equals `min k l` (`p.2` when `l ≤ k`, else `p.1`). -/
def smallLeg (k l : ℕ) (p : ℕ × ℕ) : ℕ :=
  if l ≤ k then p.2 else p.1

/-- Constructs a block `(x, y)` with total wires `a` and `smallLeg k l = b`. -/
def makePair (k l : ℕ) (a b : ℕ) : ℕ × ℕ :=
  if l ≤ k then (a - b, b) else (b, a - b)

private lemma makePair_add {k l a b : ℕ} (h : b ≤ a) :
    (makePair k l a b).1 + (makePair k l a b).2 = a := by
  simp only [makePair]
  split_ifs <;> omega

private lemma smallLeg_makePair (k l a b : ℕ) :
    smallLeg k l (makePair k l a b) = b := by
  simp only [smallLeg, makePair]
  split_ifs <;> rfl

private lemma makePair_smallLeg (k l : ℕ) (p : ℕ × ℕ) :
    makePair k l (p.1 + p.2) (smallLeg k l p) = p := by
  rcases p with ⟨x, y⟩
  simp only [makePair, smallLeg]
  split_ifs <;> exact Prod.ext (by omega) (by omega)

private lemma makePair_ne_zero {k l a b : ℕ} (ha : 0 < a) (hb : b ≤ a) :
    makePair k l a b ≠ (0, 0) := by
  simp only [makePair]
  split_ifs <;> intro h <;> have h1 := congrArg Prod.fst h <;>
    have h2 := congrArg Prod.snd h <;> omega

/-- Total order on bipartition blocks: decreasing total wire count `p.1 + p.2`, breaking ties
by decreasing `smallLeg k l`. -/
def pairGe (k l : ℕ) (p q : ℕ × ℕ) : Prop :=
  q.1 + q.2 < p.1 + p.2 ∨ (p.1 + p.2 = q.1 + q.2 ∧ smallLeg k l q ≤ smallLeg k l p)

/-- Decidability of `pairGe k l`. -/
local instance instDecidableRelPairGe (k l : ℕ) : DecidableRel (pairGe k l) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

local instance instIsTransPairGe (k l : ℕ) : IsTrans (ℕ × ℕ) (pairGe k l) where
  trans p q r hpq hqr := by
    rcases hpq with hpq | ⟨heq1, hle1⟩ <;> rcases hqr with hqr | ⟨heq2, hle2⟩
    · exact Or.inl (lt_trans hqr hpq)
    · exact Or.inl (heq2 ▸ hpq)
    · exact Or.inl (heq1 ▸ hqr)
    · exact Or.inr ⟨heq1.trans heq2, le_trans hle2 hle1⟩

local instance instAntisymmPairGe (k l : ℕ) : Std.Antisymm (pairGe k l) where
  antisymm p q hpq hqp := by
    have hsum : p.1 + p.2 = q.1 + q.2 := by
      rcases hpq with h1 | ⟨h1, _⟩ <;> rcases hqp with h2 | ⟨h2, _⟩ <;> omega
    have hs : smallLeg k l p = smallLeg k l q := by
      rcases hpq with h1 | ⟨_, hs1⟩ <;> rcases hqp with h2 | ⟨_, hs2⟩ <;> omega
    rw [← makePair_smallLeg k l p, ← makePair_smallLeg k l q, hsum, hs]

local instance instTotalPairGe (k l : ℕ) : Std.Total (pairGe k l) where
  total p q := by
    rcases lt_trichotomy (p.1 + p.2) (q.1 + q.2) with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · rcases le_total (smallLeg k l q) (smallLeg k l p) with hs | hs
      · exact Or.inl (Or.inr ⟨heq, hs⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hs⟩)
    · exact Or.inl (Or.inl hgt)

private lemma sum_fin_getElem_eq_list_sum {n : ℕ} {α : Type*} (L : List α) (hL : L.length ≤ n)
    (f : α → ℕ) :
    ∑ i : Fin n, (if h : i.1 < L.length then f L[i.1] else 0) = (L.map f).sum := by
  rw [Fin.sum_univ_eq_sum_range (fun x => if h : x < L.length then f L[x] else 0) n]
  have hsub : Finset.range L.length ⊆ Finset.range n := Finset.range_mono hL
  have hsum :
      ∑ i ∈ Finset.range n, (if h : i < L.length then f L[i] else 0) =
        ∑ i ∈ Finset.range L.length, (if h : i < L.length then f L[i] else 0) := by
    symm
    refine Finset.sum_subset_zero_on_sdiff hsub (fun i hi => ?_) (fun _ _ => rfl)
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
    simp [hi.2]
  rw [hsum, ← Fin.sum_univ_eq_sum_range (fun x => if h : x < L.length then f L[x] else 0)
    L.length, ← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

private lemma finset_univ_val_map_ofFn {t : ℕ} {α : Type*} (f : Fin t → α) :
    (Finset.univ : Finset (Fin t)).val.map f = ↑(List.ofFn f) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, List.ofFn_succ, ← Multiset.cons_coe]
    congr 1
    rw [Finset.map_val, Multiset.map_map]
    exact ih (f ∘ Fin.succ)

private lemma pairToBipartition_sums {k l n : ℕ} (lam : BoundedPartition (k + l) n)
    (mu : WeakComposition (min k l) n) (hs : PassesSupportTest lam mu)
    (hf : FitsInside mu lam) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < lam.1 i),
        (makePair k l (lam.1 i) (mu.1 i)).1) = k ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < lam.1 i),
        (makePair k l (lam.1 i) (mu.1 i)).2) = l := by
  have hsub_sum : ∑ i : Fin n, (lam.1 i - mu.1 i) + ∑ i : Fin n, mu.1 i = k + l := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ i : Fin n, (lam.1 i - mu.1 i + mu.1 i) = ∑ i : Fin n, lam.1 i :=
        Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hf i)
      _ = k + l := lam.2.2
  have hfilt : ∀ g : ℕ × ℕ → ℕ, g (0, 0) = 0 →
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < lam.1 i),
        g (makePair k l (lam.1 i) (mu.1 i))) =
      ∑ i : Fin n, g (makePair k l (lam.1 i) (mu.1 i)) := by
    intro g hg
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    have hlam0 : lam.1 i = 0 := by
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hne⟩)
    have hmu0 : mu.1 i = 0 := hs i hlam0
    simp [makePair, hlam0, hmu0, hg]
  have hmu : ∑ i : Fin n, mu.1 i = min k l := mu.2
  rw [hfilt Prod.fst rfl, hfilt Prod.snd rfl]
  simp only [makePair]
  split_ifs with hlk <;> dsimp only
  · have hmin : min k l = l := min_eq_right hlk
    exact ⟨by omega, by omega⟩
  · have hmin : min k l = k := min_eq_left (Nat.le_of_not_ge hlk)
    exact ⟨by omega, by omega⟩

/-- Step 7: construct the `(k, l)`-bipartition having at most `n` blocks from a valid pair
`(lam, mu)`. -/
def pairToBipartition (k l n : ℕ) (lam : BoundedPartition (k + l) n)
    (mu : WeakComposition (min k l) n) (h : IsValidPair k l lam mu) :
    {π : Bipartition k l // π.parts.card ≤ n} where
  val :=
    { parts := (Finset.univ.filter fun i : Fin n => 0 < lam.1 i).val.map fun i =>
        makePair k l (lam.1 i) (mu.1 i)
      parts_ne_zero := by
        intro p hp
        rcases Multiset.mem_map.mp hp with ⟨i, hi, rfl⟩
        have hpos : 0 < lam.1 i := (Finset.mem_filter.mp (Finset.mem_val.mp hi)).2
        exact makePair_ne_zero hpos (h.2.2 i)
      sum_fst := by
        rw [Multiset.map_map]
        exact (pairToBipartition_sums lam mu h.1 h.2.2).1
      sum_snd := by
        rw [Multiset.map_map]
        exact (pairToBipartition_sums lam mu h.1 h.2.2).2 }
  property := by
    simp only [Multiset.card_map]
    exact (Finset.card_filter_le _ _).trans (by simp)

@[simp]
theorem pairToBipartition_parts (k l n : ℕ) (lam : BoundedPartition (k + l) n)
    (mu : WeakComposition (min k l) n) (h : IsValidPair k l lam mu) :
    (pairToBipartition k l n lam mu h).1.parts =
      (Finset.univ.filter fun i : Fin n => 0 < lam.1 i).val.map fun i =>
        if l ≤ k then (lam.1 i - mu.1 i, mu.1 i) else (mu.1 i, lam.1 i - mu.1 i) := by
  simp only [pairToBipartition, makePair]

/-- Inverse of `pairToBipartition`: sorts the blocks of `π` in `pairGe k l` order and extracts
`(lam, mu)` padded with zeros to length `n`. -/
def bipartitionToPair (k l n : ℕ) (x : {π : Bipartition k l // π.parts.card ≤ n}) :
    {p : BoundedPartition (k + l) n × WeakComposition (min k l) n //
      IsValidPair k l p.1 p.2} :=
  let L := x.1.parts.sort (pairGe k l)
  have hLlen : L.length ≤ n := by
    simpa [L] using x.2
  have hLsort : L.Pairwise (pairGe k l) := Multiset.pairwise_sort x.1.parts (pairGe k l)
  have hLcoe : (L : Multiset (ℕ × ℕ)) = x.1.parts := Multiset.sort_eq x.1.parts (pairGe k l)
  let lamFun : Fin n → ℕ := fun i => if h : i.1 < L.length then L[i.1].1 + L[i.1].2 else 0
  let muFun : Fin n → ℕ := fun i => if h : i.1 < L.length then smallLeg k l L[i.1] else 0
  have hlamAnti : Antitone lamFun := by
    intro i j hij
    dsimp only [lamFun]
    by_cases hi : i.1 < L.length <;> by_cases hj : j.1 < L.length
    · simp only [hi, hj, ↓reduceDIte]
      rcases eq_or_lt_of_le (Fin.le_def.mp hij) with heq | hlt
      · simp [heq]
      · have hp := List.pairwise_iff_getElem.mp hLsort i.1 j.1 hi hj hlt
        rcases hp with hlt' | ⟨heq', _⟩ <;> omega
    · simp only [hi, hj, ↓reduceDIte]
      exact Nat.zero_le _
    · exact False.elim (hi (lt_of_le_of_lt (Fin.le_def.mp hij) hj))
    · simp only [hi, hj, ↓reduceDIte]
      exact le_rfl
  have hlamSum : ∑ i : Fin n, lamFun i = k + l := by
    rw [sum_fin_getElem_eq_list_sum L hLlen (fun p : ℕ × ℕ => p.1 + p.2), ← Multiset.sum_coe,
      ← Multiset.map_coe, hLcoe, x.1.sum_add_eq]
  have hmuSum : ∑ i : Fin n, muFun i = min k l := by
    rw [sum_fin_getElem_eq_list_sum L hLlen (smallLeg k l), ← Multiset.sum_coe,
      ← Multiset.map_coe, hLcoe]
    by_cases hlk : l ≤ k
    · have hmap : x.1.parts.map (smallLeg k l) = x.1.parts.map Prod.snd :=
        Multiset.map_congr rfl fun p _ => by simp [smallLeg, hlk]
      rw [hmap, min_eq_right hlk, x.1.sum_snd]
    · have hmap : x.1.parts.map (smallLeg k l) = x.1.parts.map Prod.fst :=
        Multiset.map_congr rfl fun p _ => by simp [smallLeg, hlk]
      rw [hmap, min_eq_left (Nat.le_of_not_ge hlk), x.1.sum_fst]
  let lam : BoundedPartition (k + l) n := ⟨lamFun, ⟨hlamAnti, hlamSum⟩⟩
  let mu : WeakComposition (min k l) n := ⟨muFun, hmuSum⟩
  have hFits : FitsInside mu lam := by
    intro i
    dsimp only [lam, mu, lamFun, muFun, smallLeg]
    split_ifs with hi hlk <;> omega
  have hSupp : PassesSupportTest lam mu := by
    intro i hi
    dsimp only [lam, mu, lamFun, muFun] at hi ⊢
    by_cases hlt : i.1 < L.length
    · simp only [hlt, ↓reduceDIte] at hi ⊢
      have hmem : L[i.1] ∈ x.1.parts := hLcoe ▸ Multiset.mem_coe.mpr (List.getElem_mem hlt)
      exact False.elim ((x.1.pos_add_of_mem hmem).ne' hi)
    · simp only [hlt, ↓reduceDIte]
  have hDup : PassesDuplicationTest lam mu := by
    intro i j hij heq
    dsimp only [lam, mu, lamFun, muFun] at heq ⊢
    by_cases hi : i.1 < L.length <;> by_cases hj : j.1 < L.length
    · simp only [hi, hj, ↓reduceDIte] at heq ⊢
      rcases eq_or_lt_of_le (Fin.le_def.mp hij) with heqi | hlti
      · simp [heqi]
      · have hp := List.pairwise_iff_getElem.mp hLsort i.1 j.1 hi hj hlti
        rcases hp with hlt' | ⟨_, hle'⟩
        · omega
        · exact hle'
    · simp only [hi, hj, ↓reduceDIte]
      exact Nat.zero_le _
    · exact False.elim (hi (lt_of_le_of_lt (Fin.le_def.mp hij) hj))
    · simp only [hi, hj, ↓reduceDIte]
      exact le_rfl
  ⟨(lam, mu), ⟨hSupp, hDup, hFits⟩⟩

/-- Appendix B Generation Bijection: valid `(lam, mu)` pairs of size `(k + l, min k l)` and
length `n` correspond bijectively to `(k, l)`-bipartitions with at most `n` blocks. -/
def validPairEquivBipartition (k l n : ℕ) :
    {p : BoundedPartition (k + l) n × WeakComposition (min k l) n //
      IsValidPair k l p.1 p.2} ≃ {π : Bipartition k l // π.parts.card ≤ n} where
  toFun p := pairToBipartition k l n p.1.1 p.1.2 p.2
  invFun x := bipartitionToPair k l n x
  left_inv p := by
    rcases p with ⟨⟨lam, mu⟩, h⟩
    let S := Finset.univ.filter fun i : Fin n => 0 < lam.1 i
    have ht_le : S.card ≤ n := (Finset.card_le_univ _).trans (by simp)
    have hiff : ∀ i : Fin n, 0 < lam.1 i ↔ i.1 < S.card := antitone_pos_iff_lt_card lam.2.1
    let g : Fin S.card → ℕ × ℕ := fun j =>
      makePair k l (lam.1 (Fin.castLE ht_le j)) (mu.1 (Fin.castLE ht_le j))
    let L₀ : List (ℕ × ℕ) := List.ofFn g
    have hSval : S.val.map (fun i => makePair k l (lam.1 i) (mu.1 i)) = ↑L₀ := by
      have hS_eq : S = (Finset.univ : Finset (Fin S.card)).map
          ⟨Fin.castLE ht_le, Fin.castLE_injective ht_le⟩ := by
        ext i
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.ext_iff]
        constructor
        · intro hi
          have hlt : i.1 < S.card := (hiff i).mp hi
          exact ⟨⟨i.1, hlt⟩, rfl⟩
        · rintro ⟨j, hj⟩
          have hij : i = Fin.castLE ht_le j := Fin.ext hj.symm
          rw [hij]
          exact (hiff _).mpr j.2
      rw [hS_eq, Finset.map_val, Multiset.map_map]
      exact finset_univ_val_map_ofFn g
    have hL₀_pw : L₀.Pairwise (pairGe k l) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      have ha' : a < S.card := by simpa [L₀] using ha
      have hb' : b < S.card := by simpa [L₀] using hb
      simp only [L₀, List.getElem_ofFn, g]
      have hfitA : mu.1 (Fin.castLE ht_le ⟨a, ha'⟩) ≤ lam.1 (Fin.castLE ht_le ⟨a, ha'⟩) :=
        h.2.2 _
      have hfitB : mu.1 (Fin.castLE ht_le ⟨b, hb'⟩) ≤ lam.1 (Fin.castLE ht_le ⟨b, hb'⟩) :=
        h.2.2 _
      have hanti : lam.1 ⟨b, lt_of_lt_of_le hb' ht_le⟩ ≤ lam.1 ⟨a, lt_of_lt_of_le ha' ht_le⟩ :=
        lam.2.1 (Fin.le_def.mpr hab.le)
      dsimp only [pairGe]
      rw [makePair_add hfitA, makePair_add hfitB, smallLeg_makePair, smallLeg_makePair]
      rcases lt_or_eq_of_le hanti with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq.symm, h.2.1 (Fin.le_def.mpr hab.le) heq.symm⟩
    have hsort_eq : (pairToBipartition k l n lam mu h).1.parts.sort (pairGe k l) = L₀ := by
      have hperm : ((pairToBipartition k l n lam mu h).1.parts.sort (pairGe k l)).Perm L₀ := by
        rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
        dsimp only [pairToBipartition]
        exact hSval
      exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hL₀_pw
    apply Subtype.ext
    ext1
    · ext i
      dsimp only [bipartitionToPair]
      simp only [hsort_eq]
      split_ifs with hlt
      · have hlt' : i.1 < S.card := by simpa [L₀] using hlt
        simp only [L₀, List.getElem_ofFn, g]
        exact makePair_add (h.2.2 ⟨i.1, i.2⟩)
      · have hlt' : ¬ i.1 < S.card := by simpa [L₀] using hlt
        symm
        by_contra hne
        exact hlt' ((hiff i).mp (Nat.pos_of_ne_zero hne))
    · ext i
      dsimp only [bipartitionToPair]
      simp only [hsort_eq]
      split_ifs with hlt
      · have hlt' : i.1 < S.card := by simpa [L₀] using hlt
        simp only [L₀, List.getElem_ofFn, g]
        exact smallLeg_makePair k l _ _
      · have hlt' : ¬ i.1 < S.card := by simpa [L₀] using hlt
        have hlam0 : lam.1 i = 0 := by
          by_contra hne
          exact hlt' ((hiff i).mp (Nat.pos_of_ne_zero hne))
        exact (h.1 i hlam0).symm
  right_inv x := by
    rcases x with ⟨π, hπ⟩
    let L := π.parts.sort (pairGe k l)
    have hLlen : L.length ≤ n := by simpa [L] using hπ
    have hLcoe : (L : Multiset (ℕ × ℕ)) = π.parts := Multiset.sort_eq π.parts (pairGe k l)
    have hpos : ∀ i : Fin L.length, 0 < L[i.1].1 + L[i.1].2 := fun i => by
      have hmem : L[i.1] ∈ π.parts :=
        (Multiset.mem_sort (pairGe k l)).mp (List.getElem_mem i.2)
      exact π.pos_add_of_mem hmem
    apply Subtype.ext
    ext1
    dsimp only [bipartitionToPair, pairToBipartition]
    have hfilt : (Finset.univ.filter fun i : Fin n =>
        0 < (if hi : i.1 < L.length then L[i.1].1 + L[i.1].2 else 0)) =
        (Finset.univ : Finset (Fin L.length)).map
          ⟨Fin.castLE hLlen, Fin.castLE_injective hLlen⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.ext_iff]
      constructor
      · intro hi
        by_cases hlt : i.1 < L.length
        · exact ⟨⟨i.1, hlt⟩, rfl⟩
        · simp [hlt] at hi
      · rintro ⟨j, hj⟩
        have hij : i = Fin.castLE hLlen j := Fin.ext hj.symm
        rw [hij]
        simpa [j.2] using hpos j
    rw [hfilt, Finset.map_val, Multiset.map_map, finset_univ_val_map_ofFn]
    conv_rhs => rw [← hLcoe]
    congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_ofFn, Function.comp_apply, Function.Embedding.coeFn_mk,
      Fin.val_castLE]
    split_ifs with hlt
    · exact makePair_smallLeg k l L[i]
    · exact False.elim (hlt h2)

theorem pBounded_eq_card_validPairs (n k l : ℕ) :
    pBounded n k l =
      Fintype.card {p : BoundedPartition (k + l) n × WeakComposition (min k l) n //
        IsValidPair k l p.1 p.2} := by
  change Fintype.card {π : Bipartition k l // π.parts.card ≤ n} = _
  exact (Fintype.card_congr (validPairEquivBipartition k l n)).symm

theorem pTotal_eq_card_validPairs (k l : ℕ) :
    pTotal k l =
      Fintype.card {p : BoundedPartition (k + l) (k + l) × WeakComposition (min k l) (k + l) //
        IsValidPair k l p.1 p.2} := by
  rw [pTotal_eq_pBounded_add, pBounded_eq_card_validPairs]

/-! ### Fast Computable Bipartition Enumerator and Table `\ref{p(k,l)values}` -/

private lemma list_sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- Reverse lexicographic total order on pairs `(x, y) : ℕ × ℕ`. -/
private def pairLexGe (p q : ℕ × ℕ) : Prop :=
  q.1 < p.1 ∨ (p.1 = q.1 ∧ q.2 ≤ p.2)

/-- Decidability of `pairLexGe`. -/
private instance instDecidableRelPairLexGe : DecidableRel pairLexGe :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

private instance instIsTransPairLexGe : IsTrans (ℕ × ℕ) pairLexGe where
  trans p q r hpq hqr := by
    rcases hpq with h1 | ⟨h1, h2⟩ <;> rcases hqr with h3 | ⟨h3, h4⟩
    · exact Or.inl (lt_trans h3 h1)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1 ▸ h3)
    · exact Or.inr ⟨h1.trans h3, le_trans h4 h2⟩

private instance instAntisymmPairLexGe : Std.Antisymm pairLexGe where
  antisymm p q hpq hqp := by
    rcases hpq with h1 | ⟨h1, h2⟩ <;> rcases hqp with h3 | ⟨h3, h4⟩ <;>
      exact Prod.ext (by omega) (by omega)

private instance instTotalPairLexGe : Std.Total pairLexGe where
  total p q := by
    rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · rcases le_total q.2 p.2 with h2 | h2
      · exact Or.inl (Or.inr ⟨heq, h2⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, h2⟩)
    · exact Or.inl (Or.inl hgt)

/-- Recursive counter for `(rk, rl)`-bipartitions having at most `b` blocks, all bounded above
lexicographically by `(mx, my)`. -/
def countBipartAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, rk, rl, _, _ => if rk = 0 ∧ rl = 0 then 1 else 0
  | b + 1, rk, rl, mx, my =>
    if rk = 0 ∧ rl = 0 then 1
    else
      ((List.range (min rk mx + 1)).map fun x =>
        let yCap := if x = mx then min rl my else rl
        ((List.range (yCap + 1)).map fun y =>
          if x = 0 ∧ y = 0 then 0
          else countBipartAux b (rk - x) (rl - y) x y).sum).sum

/-- Computable counter for $p_n(k, l)$. -/
def computePBounded (n k l : ℕ) : ℕ :=
  countBipartAux n k l k l

/-- Computable counter for $p(k, l)$. -/
def computePTotal (k l : ℕ) : ℕ :=
  computePBounded (k + l) k l

private abbrev BoundedBipart (b rk rl mx my : ℕ) : Type :=
  {π : Bipartition rk rl // π.parts.card ≤ b ∧ ∀ p ∈ π.parts, pairLexGe (mx, my) p}

/-- Decidability of the bounded-bipartition predicate. -/
private instance instDecidableBoundedBipartPred (b rk rl mx my : ℕ) (π : Bipartition rk rl) :
    Decidable (π.parts.card ≤ b ∧ ∀ p ∈ π.parts, pairLexGe (mx, my) p) :=
  inferInstanceAs (Decidable (π.parts.card ≤ b ∧ ∀ p ∈ π.parts, pairLexGe (mx, my) p))

private noncomputable instance instFintypeBoundedBipart (b rk rl mx my : ℕ) :
    Fintype (BoundedBipart b rk rl mx my) :=
  Subtype.fintype _

/-- Predicate characterizing admissible head blocks `(x, y)` bounded by `(rk, rl)` and
lexicographically at most `(mx, my)`. -/
def HeadCond (rk rl mx my x y : ℕ) : Prop :=
  x ≤ min rk mx ∧ y ≤ (if x = mx then min rl my else rl) ∧ ¬ (x = 0 ∧ y = 0)

/-- Decidability of `HeadCond`. -/
local instance instDecidableHeadCond (rk rl mx my x y : ℕ) :
    Decidable (HeadCond rk rl mx my x y) :=
  inferInstanceAs
    (Decidable (x ≤ min rk mx ∧ y ≤ (if x = mx then min rl my else rl) ∧ ¬ (x = 0 ∧ y = 0)))

private lemma headCond_iff (rk rl mx my x y : ℕ) :
    HeadCond rk rl mx my x y ↔
      x ≤ rk ∧ y ≤ rl ∧ pairLexGe (mx, my) (x, y) ∧ (x, y) ≠ (0, 0) := by
  simp only [HeadCond, pairLexGe, ne_eq, Prod.ext_iff]
  constructor
  · rintro ⟨hx, hy, hne⟩
    have hx1 : x ≤ rk := le_trans hx (min_le_left _ _)
    have hx2 : x ≤ mx := le_trans hx (min_le_right _ _)
    split_ifs at hy with heq
    · exact ⟨hx1, le_trans hy (min_le_left _ _), Or.inr ⟨heq.symm, le_trans hy (min_le_right _ _)⟩,
        hne⟩
    · exact ⟨hx1, hy, Or.inl (lt_of_le_of_ne hx2 heq), hne⟩
  · rintro ⟨hx, hy, hlex, hne⟩
    refine ⟨le_min hx ?_, ?_, hne⟩
    · rcases hlex with hlt | ⟨heq, _⟩ <;> omega
    · split_ifs with heq
      · rcases hlex with hlt | ⟨_, hle⟩
        · omega
        · exact le_min hy hle
      · exact hy

private def stepTo (b rk rl mx my : ℕ) (hne : ¬ (rk = 0 ∧ rl = 0))
    (x : BoundedBipart (b + 1) rk rl mx my) :
    Σ p : {p : ℕ × ℕ // HeadCond rk rl mx my p.1 p.2},
      BoundedBipart b (rk - p.1.1) (rl - p.1.2) p.1.1 p.1.2 :=
  match hL : x.1.parts.sort pairLexGe with
  | [] =>
    False.elim (by
      have hcard : (x.1.parts.sort pairLexGe).length = x.1.parts.card :=
        Multiset.length_sort _
      rw [hL] at hcard
      have hparts0 : x.1.parts = 0 := Multiset.card_eq_zero.mp hcard.symm
      have hk : rk = 0 := by simpa [hparts0] using x.1.sum_fst.symm
      have hl : rl = 0 := by simpa [hparts0] using x.1.sum_snd.symm
      exact hne ⟨hk, hl⟩)
  | p :: L' =>
    have hp_mem : p ∈ x.1.parts := by
      rw [← Multiset.mem_sort pairLexGe, hL]
      exact List.mem_cons_self
    have hLcoe : (p :: L' : Multiset (ℕ × ℕ)) = x.1.parts := by
      rw [← hL, Multiset.sort_eq]
    have hLpw : (p :: L').Pairwise pairLexGe := by
      rw [← hL]
      exact Multiset.pairwise_sort x.1.parts pairLexGe
    have hp_cond : HeadCond rk rl mx my p.1 p.2 :=
      (headCond_iff rk rl mx my p.1 p.2).mpr
        ⟨x.1.fst_le_of_mem hp_mem, x.1.snd_le_of_mem hp_mem,
          x.2.2 p hp_mem, x.1.parts_ne_zero hp_mem⟩
    let π' : Bipartition (rk - p.1) (rl - p.2) :=
      { parts := (L' : Multiset (ℕ × ℕ))
        parts_ne_zero := fun hmem =>
          x.1.parts_ne_zero (hLcoe ▸ Multiset.mem_cons_of_mem hmem)
        sum_fst := by
          have hsf := x.1.sum_fst
          rw [← hLcoe, ← Multiset.cons_coe, Multiset.map_cons, Multiset.sum_cons] at hsf
          omega
        sum_snd := by
          have hss := x.1.sum_snd
          rw [← hLcoe, ← Multiset.cons_coe, Multiset.map_cons, Multiset.sum_cons] at hss
          omega }
    have hcard' : π'.parts.card ≤ b := by
      have hc := x.2.1
      rw [← hLcoe, ← Multiset.cons_coe, Multiset.card_cons] at hc
      change (L' : Multiset (ℕ × ℕ)).card ≤ b
      omega
    have hlex' : ∀ q ∈ π'.parts, pairLexGe p q := fun q hq =>
      (List.pairwise_cons.mp hLpw).1 q (Multiset.mem_coe.mp hq)
    ⟨⟨p, hp_cond⟩, ⟨π', hcard', hlex'⟩⟩

private def stepInv (b rk rl mx my : ℕ)
    (y : Σ p : {p : ℕ × ℕ // HeadCond rk rl mx my p.1 p.2},
      BoundedBipart b (rk - p.1.1) (rl - p.1.2) p.1.1 p.1.2) :
    BoundedBipart (b + 1) rk rl mx my :=
  have hp := (headCond_iff rk rl mx my y.1.1.1 y.1.1.2).mp y.1.2
  let π : Bipartition rk rl :=
    { parts := y.1.1 ::ₘ y.2.1.parts
      parts_ne_zero := by
        intro q hq
        rcases Multiset.mem_cons.mp hq with rfl | hq'
        · exact hp.2.2.2
        · exact y.2.1.parts_ne_zero hq'
      sum_fst := by
        rw [Multiset.map_cons, Multiset.sum_cons, y.2.1.sum_fst]
        exact Nat.add_sub_of_le hp.1
      sum_snd := by
        rw [Multiset.map_cons, Multiset.sum_cons, y.2.1.sum_snd]
        exact Nat.add_sub_of_le hp.2.1 }
  have hcard : π.parts.card ≤ b + 1 := by
    simpa [π, Multiset.card_cons] using Nat.succ_le_succ y.2.2.1
  have hlex : ∀ q ∈ π.parts, pairLexGe (mx, my) q := by
    intro q hq
    rcases Multiset.mem_cons.mp hq with rfl | hq'
    · exact hp.2.2.1
    · exact IsTrans.trans (mx, my) y.1.1 q hp.2.2.1 (y.2.2.2 q hq')
  ⟨π, hcard, hlex⟩

private def stepEquivBoundedBipart (b rk rl mx my : ℕ) (hne : ¬ (rk = 0 ∧ rl = 0)) :
    BoundedBipart (b + 1) rk rl mx my ≃
      Σ p : {p : ℕ × ℕ // HeadCond rk rl mx my p.1 p.2},
        BoundedBipart b (rk - p.1.1) (rl - p.1.2) p.1.1 p.1.2 where
  toFun := stepTo b rk rl mx my hne
  invFun := stepInv b rk rl mx my
  left_inv x := by
    dsimp only [stepTo, stepInv]
    split
    next hL =>
      exfalso
      have hcard : (x.1.parts.sort pairLexGe).length = x.1.parts.card :=
        Multiset.length_sort _
      rw [hL] at hcard
      have hparts0 : x.1.parts = 0 := Multiset.card_eq_zero.mp hcard.symm
      have hk : rk = 0 := by simpa [hparts0] using x.1.sum_fst.symm
      have hl : rl = 0 := by simpa [hparts0] using x.1.sum_snd.symm
      exact hne ⟨hk, hl⟩
    next p L' hL =>
      apply Subtype.ext
      ext1
      change p ::ₘ (L' : Multiset (ℕ × ℕ)) = x.1.parts
      rw [Multiset.cons_coe, ← hL, Multiset.sort_eq]
  right_inv y := by
    rcases y with ⟨⟨p, hp⟩, ⟨π', hcard', hlex'⟩⟩
    dsimp only [stepTo, stepInv]
    have hsort : (p ::ₘ π'.parts).sort pairLexGe = p :: π'.parts.sort pairLexGe :=
      Multiset.sort_cons (a := p) (s := π'.parts) (r := pairLexGe) hlex'
    split
    next hL =>
      exfalso
      have heq : ([] : List (ℕ × ℕ)) = p :: π'.parts.sort pairLexGe := hL.symm.trans hsort
      exact absurd heq (List.cons_ne_nil _ _).symm
    next p' L' hL =>
      have heq : p' :: L' = p :: π'.parts.sort pairLexGe := hL.symm.trans hsort
      have hp' : p' = p := (List.cons.inj heq).1
      have hL' : L' = π'.parts.sort pairLexGe := (List.cons.inj heq).2
      subst hp'
      refine Sigma.ext (Subtype.ext rfl) ?_
      refine heq_of_eq (Subtype.ext (Bipartition.ext ?_))
      change (L' : Multiset (ℕ × ℕ)) = π'.parts
      rw [hL', Multiset.sort_eq]

private lemma card_boundedBipart_zero (b mx my : ℕ) :
    Fintype.card (BoundedBipart b 0 0 mx my) = 1 := by
  have huniq : Unique (BoundedBipart b 0 0 mx my) :=
    { default :=
        ⟨{ parts := 0
           parts_ne_zero := by simp
           sum_fst := by simp
           sum_snd := by simp }, Nat.zero_le _, by simp⟩
      uniq := fun ⟨π, _⟩ => by
        apply Subtype.ext
        ext1
        refine Multiset.eq_zero_iff_forall_notMem.mpr fun p hp => ?_
        have h1 : p.1 = 0 := Nat.eq_zero_of_le_zero (π.fst_le_of_mem hp)
        have h2 : p.2 = 0 := Nat.eq_zero_of_le_zero (π.snd_le_of_mem hp)
        exact π.parts_ne_zero hp (Prod.ext h1 h2) }
  exact Fintype.card_unique

private def headCondEquiv (rk rl mx my : ℕ) :
    {p : ℕ × ℕ // HeadCond rk rl mx my p.1 p.2} ≃
      Σ x : Fin (min rk mx + 1),
        {y : Fin ((if x.1 = mx then min rl my else rl) + 1) // ¬ (x.1 = 0 ∧ y.1 = 0)} where
  toFun p := ⟨⟨p.1.1, Nat.lt_succ_of_le p.2.1⟩,
    ⟨⟨p.1.2, Nat.lt_succ_of_le p.2.2.1⟩, p.2.2.2⟩⟩
  invFun q := ⟨(q.1.1, q.2.1.1),
    ⟨Nat.lt_succ_iff.mp q.1.2, Nat.lt_succ_iff.mp q.2.1.2, q.2.2⟩⟩
  left_inv _ := Subtype.ext (Prod.ext rfl rfl)
  right_inv _ := Sigma.ext (Fin.ext rfl) (heq_of_eq (Subtype.ext (Fin.ext rfl)))

private noncomputable instance instFintypeHeadCond (rk rl mx my : ℕ) :
    Fintype {p : ℕ × ℕ // HeadCond rk rl mx my p.1 p.2} :=
  Fintype.ofEquiv _ (headCondEquiv rk rl mx my).symm

private lemma countBipartAux_eq_card (b rk rl mx my : ℕ) :
    countBipartAux b rk rl mx my = Fintype.card (BoundedBipart b rk rl mx my) := by
  induction b generalizing rk rl mx my with
  | zero =>
    rw [countBipartAux]
    split_ifs with h0
    · rcases h0 with ⟨rfl, rfl⟩
      exact (card_boundedBipart_zero 0 mx my).symm
    · symm
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun x => ?_⟩
      have hcard0 : x.1.parts.card = 0 := Nat.eq_zero_of_le_zero x.2.1
      have hparts0 : x.1.parts = 0 := Multiset.card_eq_zero.mp hcard0
      have hk : rk = 0 := by simpa [hparts0] using x.1.sum_fst.symm
      have hl : rl = 0 := by simpa [hparts0] using x.1.sum_snd.symm
      exact h0 ⟨hk, hl⟩
  | succ b ih =>
    rw [countBipartAux]
    split_ifs with h0
    · rcases h0 with ⟨rfl, rfl⟩
      exact (card_boundedBipart_zero (b + 1) mx my).symm
    · rw [Fintype.card_congr (stepEquivBoundedBipart b rk rl mx my h0)]
      have hsigma :
          Fintype.card (Σ p : {p : ℕ × ℕ // HeadCond rk rl mx my p.1 p.2},
            BoundedBipart b (rk - p.1.1) (rl - p.1.2) p.1.1 p.1.2) =
            ∑ p : {p : ℕ × ℕ // HeadCond rk rl mx my p.1 p.2},
              countBipartAux b (rk - p.1.1) (rl - p.1.2) p.1.1 p.1.2 := by
        rw [Fintype.card_sigma]
        refine Finset.sum_congr rfl fun p _ => (ih _ _ _ _).symm
      rw [hsigma, ← Fintype.sum_equiv (headCondEquiv rk rl mx my).symm
        (fun q => countBipartAux b (rk - q.1.1) (rl - q.2.1.1) q.1.1 q.2.1.1)
        (fun p => countBipartAux b (rk - p.1.1) (rl - p.1.2) p.1.1 p.1.2)
        (fun _ => rfl), Fintype.sum_sigma]
      rw [list_sum_map_range, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [list_sum_map_range, ← Fin.sum_univ_eq_sum_range]
      symm
      let P : Fin ((if x.1 = mx then min rl my else rl) + 1) → Prop :=
        fun y => ¬ (x.1 = 0 ∧ y.1 = 0)
      have hsub :
          ∑ y : {y : Fin ((if x.1 = mx then min rl my else rl) + 1) // P y},
              countBipartAux b (rk - x.1) (rl - y.1.1) x.1 y.1.1 =
            ∑ y ∈ Finset.univ.filter P,
              countBipartAux b (rk - x.1) (rl - y.1) x.1 y.1 :=
        (Finset.sum_subtype (Finset.univ.filter P) (fun _ => by simp)
          (fun y => countBipartAux b (rk - x.1) (rl - y.1) x.1 y.1)).symm
      have hcongr :
          ∑ y ∈ Finset.univ.filter P,
              countBipartAux b (rk - x.1) (rl - y.1) x.1 y.1 =
            ∑ y ∈ Finset.univ.filter P,
              (if x.1 = 0 ∧ y.1 = 0 then 0 else countBipartAux b (rk - x.1) (rl - y.1) x.1 y.1) :=
        Finset.sum_congr rfl fun y hy =>
          (ite_eq_right_iff.mpr fun h => absurd h (Finset.mem_filter.mp hy).2).symm
      have hzero :
          ∑ y ∈ Finset.univ.filter (fun y => ¬ P y),
              (if x.1 = 0 ∧ y.1 = 0 then 0
                else countBipartAux b (rk - x.1) (rl - y.1) x.1 y.1) = 0 := by
        refine Finset.sum_eq_zero fun y hy => ?_
        have hy' : x.1 = 0 ∧ y.1 = 0 := not_not.mp (Finset.mem_filter.mp hy).2
        exact ite_eq_left_iff.mpr fun h => absurd hy' h
      calc
        ∑ y : {y : Fin ((if x.1 = mx then min rl my else rl) + 1) // P y},
            countBipartAux b (rk - x.1) (rl - y.1.1) x.1 y.1.1
          = ∑ y ∈ Finset.univ.filter P,
              (if x.1 = 0 ∧ y.1 = 0 then 0
                else countBipartAux b (rk - x.1) (rl - y.1) x.1 y.1) := hsub.trans hcongr
        _ = ∑ y ∈ Finset.univ.filter P,
              (if x.1 = 0 ∧ y.1 = 0 then 0
                else countBipartAux b (rk - x.1) (rl - y.1) x.1 y.1) +
            ∑ y ∈ Finset.univ.filter (fun y => ¬ P y),
              (if x.1 = 0 ∧ y.1 = 0 then 0
                else countBipartAux b (rk - x.1) (rl - y.1) x.1 y.1) := by
          rw [hzero, add_zero]
        _ = ∑ y : Fin ((if x.1 = mx then min rl my else rl) + 1),
              (if x.1 = 0 ∧ y.1 = 0 then 0
                else countBipartAux b (rk - x.1) (rl - y.1) x.1 y.1) :=
          Finset.sum_filter_add_sum_filter_not Finset.univ P _

theorem computePBounded_eq_pBounded (n k l : ℕ) :
    computePBounded n k l = pBounded n k l := by
  rw [computePBounded, countBipartAux_eq_card]
  change Fintype.card (BoundedBipart n k l k l) =
    Fintype.card {π : Bipartition k l // π.parts.card ≤ n}
  refine Fintype.card_congr ?_
  refine
    { toFun := fun x => ⟨x.1, x.2.1⟩
      invFun := fun x => ⟨x.1, x.2, fun p hp => ?_⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  rcases lt_or_eq_of_le (x.1.fst_le_of_mem hp) with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq.symm, x.1.snd_le_of_mem hp⟩

theorem computePTotal_eq_pTotal (k l : ℕ) :
    computePTotal k l = pTotal k l := by
  rw [computePTotal, computePBounded_eq_pBounded, pTotal_eq_pBounded_add]

/-! ### Worked Examples (Appendix B) and Table `\ref{p(k,l)values}` -/

/-- Appendix B partition example: `(4, 2, 2, 0, 0)` is a bounded partition of `8` into `5` parts.
-/
def exampleBoundedPartitionEightFive : BoundedPartition 8 5 :=
  ⟨![4, 2, 2, 0, 0], ⟨by decide, by decide⟩⟩

/-- Appendix B weak composition example: `(2, 0, 4, 0, 2)` is a weak composition of `8` into `5`
parts that is not in partition order. -/
def exampleWeakCompositionEightFive : WeakComposition 8 5 :=
  ⟨![2, 0, 4, 0, 2], by decide⟩

theorem not_isPartitionOrder_exampleWeakCompositionEightFive :
    ¬ IsPartitionOrder exampleWeakCompositionEightFive.1 := by
  intro h
  have hle : exampleWeakCompositionEightFive.1 2 ≤ exampleWeakCompositionEightFive.1 1 :=
    h (by decide : (1 : Fin 5) ≤ 2)
  simp [exampleWeakCompositionEightFive] at hle

/-- Appendix B Young diagram containment example (`skewyoungframe` and `skewyoungframe2`):
`(2, 3, 0, 2, 0, 0)` fits inside `(6, 4, 4, 2, 0, 0)`, whereas `(3, 5, 3, 2, 0, 1)` does not. -/
theorem example_fitsInside_and_not_fitsInside :
    let lam : BoundedPartition 16 6 := ⟨![6, 4, 4, 2, 0, 0], ⟨by decide, by decide⟩⟩
    let mu₁ : WeakComposition 7 6 := ⟨![2, 3, 0, 2, 0, 0], by decide⟩
    let mu₂ : WeakComposition 14 6 := ⟨![3, 5, 3, 2, 0, 1], by decide⟩
    FitsInside mu₁ lam ∧ ¬ FitsInside mu₂ lam := by
  refine ⟨by decide, ?_⟩
  intro h
  have h1 := h 1
  simp at h1

/-- Exact value $p_3(3, 2) = 12$ for the `(3, 2)`-bipartitions with at most `3` blocks. -/
theorem pBounded_three_three_two : pBounded 3 3 2 = 12 := by
  rw [← computePBounded_eq_pBounded]
  rfl

/-- Concrete verification in the `(3, 2)` example with `n = 3`: for `lam = (2, 2, 1)`, the
composition `mu₁ = (2, 0, 0)` passes the Duplication Test and yields `{[0,2], [2,0], [1,0]}`,
whereas `mu₂ = (0, 2, 0)` fails the Duplication Test (its subtuple on `{0, 1}` is `(0, 2)`),
despite having the same nonzero leg-turning multiset. -/
theorem duplicationTest_example_two_two_one_zero_two_zero :
    let lam : BoundedPartition (3 + 2) 3 := ⟨![2, 2, 1], ⟨by decide, by decide⟩⟩
    let mu₁ : WeakComposition (min 3 2) 3 := ⟨![2, 0, 0], by decide⟩
    let mu₂ : WeakComposition (min 3 2) 3 := ⟨![0, 2, 0], by decide⟩
    IsValidPair 3 2 lam mu₁ ∧
      ¬ PassesDuplicationTest lam mu₂ ∧
      ((Finset.univ.filter fun i : Fin 3 => 0 < lam.1 i).val.map
          fun i => (lam.1 i - mu₁.1 i, mu₁.1 i)) =
        ((Finset.univ.filter fun i : Fin 3 => 0 < lam.1 i).val.map
          fun i => (lam.1 i - mu₂.1 i, mu₂.1 i)) := by
  refine ⟨⟨by decide, by decide, by decide⟩, ?_, ?_⟩
  · intro h
    have h01 := h (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide) (by decide)
    simp at h01
  · decide

private lemma pTotal_of_compute {k l v : ℕ} (h : computePTotal k l = v) : pTotal k l = v := by
  rw [← computePTotal_eq_pTotal, h]

/-- Verification of all 36 entries of Table `\ref{p(k,l)values}` (`0 ≤ k, l ≤ 5`), including
`pTotal 5 5 = 339`. -/
theorem table_pTotal_values :
    (pTotal 0 0 = 1 ∧ pTotal 0 1 = 1 ∧ pTotal 0 2 = 2 ∧
      pTotal 0 3 = 3 ∧ pTotal 0 4 = 5 ∧ pTotal 0 5 = 7) ∧
    (pTotal 1 0 = 1 ∧ pTotal 1 1 = 2 ∧ pTotal 1 2 = 4 ∧
      pTotal 1 3 = 7 ∧ pTotal 1 4 = 12 ∧ pTotal 1 5 = 19) ∧
    (pTotal 2 0 = 2 ∧ pTotal 2 1 = 4 ∧ pTotal 2 2 = 9 ∧
      pTotal 2 3 = 16 ∧ pTotal 2 4 = 29 ∧ pTotal 2 5 = 47) ∧
    (pTotal 3 0 = 3 ∧ pTotal 3 1 = 7 ∧ pTotal 3 2 = 16 ∧
      pTotal 3 3 = 31 ∧ pTotal 3 4 = 57 ∧ pTotal 3 5 = 97) ∧
    (pTotal 4 0 = 5 ∧ pTotal 4 1 = 12 ∧ pTotal 4 2 = 29 ∧
      pTotal 4 3 = 57 ∧ pTotal 4 4 = 109 ∧ pTotal 4 5 = 189) ∧
    (pTotal 5 0 = 7 ∧ pTotal 5 1 = 19 ∧ pTotal 5 2 = 47 ∧
      pTotal 5 3 = 97 ∧ pTotal 5 4 = 189 ∧ pTotal 5 5 = 339) := by
  refine ⟨⟨pTotal_of_compute rfl, pTotal_of_compute rfl, pTotal_of_compute rfl,
      pTotal_of_compute rfl, pTotal_of_compute rfl, pTotal_of_compute rfl⟩,
    ⟨pTotal_of_compute rfl, pTotal_of_compute rfl, pTotal_of_compute rfl,
      pTotal_of_compute rfl, pTotal_of_compute rfl, pTotal_of_compute rfl⟩,
    ⟨pTotal_of_compute rfl, pTotal_of_compute rfl, pTotal_of_compute rfl,
      pTotal_of_compute rfl, pTotal_of_compute rfl, pTotal_of_compute rfl⟩,
    ⟨pTotal_of_compute rfl, pTotal_of_compute rfl, pTotal_of_compute rfl,
      pTotal_of_compute rfl, pTotal_of_compute rfl, pTotal_of_compute rfl⟩,
    ⟨pTotal_of_compute rfl, pTotal_of_compute rfl, pTotal_of_compute rfl,
      pTotal_of_compute rfl, pTotal_of_compute rfl, pTotal_of_compute rfl⟩,
    ⟨pTotal_of_compute rfl, pTotal_of_compute rfl, pTotal_of_compute rfl,
      pTotal_of_compute rfl, pTotal_of_compute rfl, pTotal_of_compute rfl⟩⟩

end Papers.arxiv_2503_11276
