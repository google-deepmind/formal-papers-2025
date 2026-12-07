module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TOM HUTCHCROFT, NICOLAS MONOD, OMER TAMUZ,
   "A fixed-point theorem for face maps, or deletion-tolerant random finite sets",
   arXiv:2505.21484v2 (arXiv:2505.21484), https://arxiv.org/abs/2505.21484, DOI:
   https://doi.org/10.1017/s0305004126101868. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Amenable.ArensDayMazur
public import PaperLib.GroupTheory.Amenable.DiscreteMean
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.PNat.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Deletion-Invariant Walk Means and Deletion-Tolerant Random Finite Sets

Formalization of Section 2 (`\label{sec:idem}`, lines 183--290), Theorem A
(`\label{thm:random-sets}`, lines 125--129), and the Section 1 order-only poset generalization
(lines 131--132) of Tom Hutchcroft, Nicolas Monod, and Omer Tamuz, *A fixed-point theorem for face
maps, or deletion-tolerant random finite sets*, `arXiv:2505.21484v2` (`arXiv:2505.21484`; compiled
source `sums.tex`).

Starting from strictly increasing sequences `IncrSeq k` in `ℕ+` and their bijection
`incrSeqEquivFinsetCard k` onto `k`-element subsets of `ℕ+`, we define the deletion face maps
`alphaSeq` and `alphaFinset`, construct the recursive Arens walk means `arensWalkMean ν k`, prove
the increment-cylinder product formula and exact deletion invariance `(arensWalkMean ν (k + 1)).map
(alphaSeq j) = arensWalkMean ν k` for additively idempotent `ν`, deduce via Cesàro averaging and
Day–Mazur approximation the existence of deletion-tolerant random finite sets in `ℕ+`, and extend
the result to any partially ordered set containing finite chains of arbitrary length as well as any
infinite linearly ordered set. All results in this module are proved under standard Lean axioms.

## Main declarations and source correspondence

- Remark 2.1 (`\label{rem:subset}`, `sums.tex`, lines 186--188): `meanSubtypeEquiv`.
- Deletion maps (`sums.tex`, lines 194--200): `IncrSeq`, `incrSeqEquivFinsetCard`, `alphaSeq`,
  `alphaFinset`, `alphaAtLeast`, `incrSeqEquivFinsetCard_alphaSeq`.
- Recursive walk means & Remark 2.2 (`\label{rem:RW}`, `sums.tex`, lines 201--214):
  `incrAppendStep`, `arensWalkMean`, `incrDiff`, `incrCylinder`,
  `setMeasure_arensWalkMean_incrCylinder`.
- Theorem 2.3 (`\label{thm:omega-invariant}`, `sums.tex`, lines 226--278):
  `map_alphaSeq_arensWalkMean`, `map_alphaFinset_arensFinsetMean`.
- Theorem A (`\label{thm:random-sets}`, `sums.tex`, lines 125--129, 280--286):
  `exists_alphaAtLeast_invariant_mean`, `exists_deletion_tolerant_finset_prob`.
- Order-only poset and linear-order generalization (`sums.tex`, lines 131--132):
  `PosetChain`, `chainOrderEmb`, `alphaChain`, `mapPosetChain`,
  `exists_deletion_tolerant_chain_prob`, `alphaLinearFinset`,
  `exists_deletion_tolerant_linearOrder_prob`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_21484

open Filter Finset Function Topology
open scoped lp ENNReal NNReal

/-! ## Strictly Increasing Sequences and Finite Subsets of `ℕ+` -/

/-- The type of strictly increasing sequences of length `k` in `ℕ+`. -/
abbrev IncrSeq (k : ℕ) : Type := {y : Fin k → ℕ+ // StrictMono y}
/-- Extensionality for `IncrSeq k`. -/
@[scoped ext] theorem IncrSeq.ext {k : ℕ} {y z : IncrSeq k} (h : ∀ j : Fin k, y.1 j = z.1 j) :
    y = z :=
  Subtype.ext (funext h)
/-- Canonical equivalence between strictly increasing sequences of length `1` and `ℕ+`. -/
def incrSeqOneEquiv : IncrSeq 1 ≃ ℕ+ where
  toFun y := y.1 0
  invFun x := ⟨fun _ ↦ x, Subsingleton.strictMono _⟩
  left_inv y := IncrSeq.ext fun j ↦ by fin_cases j; rfl
  right_inv _ := rfl
/-- Evaluation of `incrSeqOneEquiv` at `0 : Fin 1`. -/
@[simp, grind =] theorem incrSeqOneEquiv_apply (y : IncrSeq 1) : incrSeqOneEquiv y = y.1 0 := by rfl
/-- Evaluation of `incrSeqOneEquiv.symm`. -/
@[simp, grind =] theorem incrSeqOneEquiv_symm_apply (x : ℕ+) (j : Fin 1) :
    (incrSeqOneEquiv.symm x).1 j = x := by rfl
/-- Canonical bijection between `IncrSeq k` and `k`-element finite subsets of `ℕ+`. -/
def incrSeqEquivFinsetCard (k : ℕ) : IncrSeq k ≃ {E : Finset ℕ+ // E.card = k} where
  toFun y := ⟨Finset.univ.map ⟨y.1, y.2.injective⟩, by simp⟩
  invFun E := ⟨fun j ↦ E.1.orderEmbOfFin E.2 j, (E.1.orderEmbOfFin E.2).strictMono⟩
  left_inv y := Subtype.ext <| Eq.symm <|
    Finset.orderEmbOfFin_unique (by simp) (fun j ↦ Finset.mem_map.2 ⟨j, Finset.mem_univ j, rfl⟩) y.2
  right_inv E := Subtype.ext <| Finset.ext fun x ↦ by
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
    change x ∈ Set.range (E.1.orderEmbOfFin E.2) ↔ x ∈ E.1
    rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe
/-- Membership in the finite set `(incrSeqEquivFinsetCard k y).1`. -/
@[simp, grind =] theorem mem_incrSeqEquivFinsetCard_iff {k : ℕ} (y : IncrSeq k) (x : ℕ+) :
    x ∈ (incrSeqEquivFinsetCard k y).1 ↔ ∃ j : Fin k, y.1 j = x := by simp [incrSeqEquivFinsetCard]
/-- Coordinatewise formula for `(incrSeqEquivFinsetCard k).symm`. -/
@[simp, grind =] theorem incrSeqEquivFinsetCard_symm_apply {k : ℕ}
    (E : {E : Finset ℕ+ // E.card = k}) (j : Fin k) :
    ((incrSeqEquivFinsetCard k).symm E).1 j = E.1.orderEmbOfFin E.2 j := by rfl
/-- Recovering the `j`-th coordinate of `y : IncrSeq k` via `orderEmbOfFin` on its image finset. -/
@[simp, grind =] theorem orderEmbOfFin_incrSeqEquivFinsetCard {k : ℕ} (y : IncrSeq k)
    (h : (incrSeqEquivFinsetCard k y).1.card = k) (j : Fin k) :
    (incrSeqEquivFinsetCard k y).1.orderEmbOfFin h j = y.1 j := by
  cases Subsingleton.elim h (incrSeqEquivFinsetCard k y).2
  exact congrFun (congrArg Subtype.val ((incrSeqEquivFinsetCard k).symm_apply_apply y)) j

/-! ## Deletion Maps and Intertwining -/

/-- Entry-deletion face map on strictly increasing sequences, deleting the `j`-th entry. -/
def alphaSeq {k : ℕ} (j : Fin (k + 1)) (y : IncrSeq (k + 1)) : IncrSeq k :=
  ⟨y.1 ∘ j.succAbove, y.2.comp (Fin.strictMono_succAbove j)⟩
/-- Unapplied definitional equation for `alphaSeq`. -/
theorem alphaSeq_def {k : ℕ} (j : Fin (k + 1)) : alphaSeq j = fun y : IncrSeq (k + 1) ↦
    ⟨y.1 ∘ j.succAbove, y.2.comp (Fin.strictMono_succAbove j)⟩ := by rfl
/-- Coordinatewise evaluation of `alphaSeq`. -/
@[simp, grind =] theorem alphaSeq_apply {k : ℕ} (j : Fin (k + 1)) (y : IncrSeq (k + 1))
    (m : Fin k) : (alphaSeq j y).1 m = y.1 (j.succAbove m) := by rfl
/-- Deletion operation on `Finset ℕ+` deleting the `i`-th smallest element when `(i : ℕ) ≤ E.card`
and leaving `E` unchanged otherwise. -/
def alphaFinset (i : ℕ+) (E : Finset ℕ+) : Finset ℕ+ :=
  if h : (i : ℕ) ≤ E.card then
    E.erase (E.orderEmbOfFin rfl ⟨(i : ℕ) - 1, Nat.sub_one_lt_of_le i.pos h⟩)
  else E
/-- Unapplied definitional equation for `alphaFinset`. -/
theorem alphaFinset_def (i : ℕ+) :
    alphaFinset i = fun E : Finset ℕ+ ↦ if h : (i : ℕ) ≤ E.card then
      E.erase (E.orderEmbOfFin rfl ⟨(i : ℕ) - 1, Nat.sub_one_lt_of_le i.pos h⟩) else E := by rfl
/-- Formula for `alphaFinset i E` when `(i : ℕ) ≤ E.card`. -/
theorem alphaFinset_of_le {i : ℕ+} {E : Finset ℕ+} (h : (i : ℕ) ≤ E.card) :
    alphaFinset i E =
      E.erase (E.orderEmbOfFin rfl ⟨(i : ℕ) - 1, Nat.sub_one_lt_of_le i.pos h⟩) := by
  rw [alphaFinset_def]; simp only [h, ↓reduceDIte]
/-- Formula for `alphaFinset i E` when `E.card < (i : ℕ)`. -/
theorem alphaFinset_of_gt {i : ℕ+} {E : Finset ℕ+} (h : E.card < (i : ℕ)) :
    alphaFinset i E = E := by rw [alphaFinset_def]; simp only [not_le.2 h, ↓reduceDIte]
/-- Deleting the `i`-th smallest element from `E` (`i ≤ E.card`) decreases cardinality by one. -/
@[simp, grind =] theorem card_alphaFinset_of_le {i : ℕ+} {E : Finset ℕ+} (h : (i : ℕ) ≤ E.card) :
    (alphaFinset i E).card = E.card - 1 := by
  rw [alphaFinset_of_le h]; exact Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem E rfl _)
/-- `alphaFinset i E` is always a subset of `E`. -/
theorem alphaFinset_subset (i : ℕ+) (E : Finset ℕ+) : alphaFinset i E ⊆ E := by
  by_cases h : (i : ℕ) ≤ E.card
  · rw [alphaFinset_of_le h]; exact Finset.erase_subset _ _
  · rw [alphaFinset_of_gt (not_le.1 h)]
/-- The `(i + 1)`-st deletion map on finite subsets of `ℕ+` of cardinality at least `k`. -/
def alphaAtLeast {k : ℕ} (i : Fin k) (E : {E : Finset ℕ+ // k ≤ E.card}) : Finset ℕ+ :=
  alphaFinset i.1.succPNat E.1
/-- Unapplied definitional equation for `alphaAtLeast`. -/
theorem alphaAtLeast_def {k : ℕ} (i : Fin k) :
    alphaAtLeast i = fun E : {E : Finset ℕ+ // k ≤ E.card} ↦ alphaFinset i.1.succPNat E.1 := by rfl
/-- Evaluation formula for `alphaAtLeast`. -/
@[simp, grind =] theorem alphaAtLeast_apply {k : ℕ} (i : Fin k)
    (E : {E : Finset ℕ+ // k ≤ E.card}) : alphaAtLeast i E = alphaFinset i.1.succPNat E.1 := by rfl
/-- Exact intertwining between `alphaSeq` and `alphaFinset` under `incrSeqEquivFinsetCard`. -/
theorem incrSeqEquivFinsetCard_alphaSeq {k : ℕ} (j : Fin (k + 1)) (y : IncrSeq (k + 1)) :
    (incrSeqEquivFinsetCard k (alphaSeq j y)).1 =
      alphaFinset j.1.succPNat (incrSeqEquivFinsetCard (k + 1) y).1 := by
  have hle : (j.1.succPNat : ℕ) ≤ (incrSeqEquivFinsetCard (k + 1) y).1.card := by
    rw [(incrSeqEquivFinsetCard (k + 1) y).2]; exact Nat.succ_le_of_lt j.2
  rw [alphaFinset_of_le hle]
  have hord : (incrSeqEquivFinsetCard (k + 1) y).1.orderEmbOfFin rfl
      ⟨(j.1.succPNat : ℕ) - 1, Nat.sub_one_lt_of_le j.1.succPNat.pos hle⟩ = y.1 j := by
    let E := (incrSeqEquivFinsetCard (k + 1) y).1
    have hcard : E.card = k + 1 := (incrSeqEquivFinsetCard (k + 1) y).2
    have hunique : (fun i : Fin E.card ↦ E.orderEmbOfFin hcard (Fin.cast hcard i)) =
        E.orderEmbOfFin rfl :=
      Finset.orderEmbOfFin_unique rfl (fun i ↦ Finset.orderEmbOfFin_mem E hcard _)
        ((E.orderEmbOfFin hcard).strictMono.comp (Fin.castOrderIso hcard).strictMono)
    have hj := congrFun hunique ⟨(j.1.succPNat : ℕ) - 1, Nat.sub_one_lt_of_le j.1.succPNat.pos hle⟩
    have hcast : Fin.cast hcard
        (⟨(j.1.succPNat : ℕ) - 1, Nat.sub_one_lt_of_le j.1.succPNat.pos hle⟩ : Fin E.card) = j := by
      ext; simp
    rw [← hj, hcast]; exact orderEmbOfFin_incrSeqEquivFinsetCard y hcard j
  rw [hord]; ext x
  simp only [mem_incrSeqEquivFinsetCard_iff, alphaSeq_apply, Finset.mem_erase]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨fun heq ↦ Fin.succAbove_ne j m (y.2.injective (hm.trans heq)),
    ⟨j.succAbove m, hm⟩⟩, fun ⟨hne, r, hr⟩ ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq (fun h : r = j ↦ hne (hr.symm.trans (congrArg y.1 h)))
  exact ⟨m, hr⟩
/-- Symmetrized intertwining of `alphaSeq` and `alphaFinset` via `incrSeqEquivFinsetCard.symm`. -/
theorem alphaSeq_incrSeqEquivFinsetCard_symm {k : ℕ} (j : Fin (k + 1))
    (E : {E : Finset ℕ+ // E.card = k + 1}) :
    alphaSeq j ((incrSeqEquivFinsetCard (k + 1)).symm E) =
      (incrSeqEquivFinsetCard k).symm
        ⟨alphaFinset j.1.succPNat E.1, by
          have hle : (j.1.succPNat : ℕ) ≤ E.1.card := by rw [E.2]; exact Nat.succ_le_of_lt j.2
          rw [card_alphaFinset_of_le hle, E.2]; omega⟩ := by
  apply (incrSeqEquivFinsetCard k).injective; apply Subtype.ext
  rw [incrSeqEquivFinsetCard_alphaSeq]; simp

/-! ## Subset Correspondence for Discrete Means -/

/-- Canonical bijection between discrete means on `X` assigning measure `1` to `Y : Set X` and
discrete means on the subtype `Y`. -/
noncomputable def meanSubtypeEquiv {X : Type*} (Y : Set X) :
    {ν : lp.DiscreteMean X // ν.setMeasure Y = 1} ≃ lp.DiscreteMean Y :=
  lp.DiscreteMean.subtypeEquiv Y
/-- Definitional unfolding of `meanSubtypeEquiv`. -/
theorem meanSubtypeEquiv_def {X : Type*} (Y : Set X) :
    meanSubtypeEquiv Y = lp.DiscreteMean.subtypeEquiv Y := by rfl
/-- Evaluation of `meanSubtypeEquiv` via zero-extension. -/
@[simp, grind =] theorem meanSubtypeEquiv_apply {X : Type*} (Y : Set X)
    (ν : {ν : lp.DiscreteMean X // ν.setMeasure Y = 1}) (f : ℓ^∞(Y, ℝ)) :
    meanSubtypeEquiv Y ν f = ν.1 (lp.DiscreteMean.extendZeroInfty Y f) := by
  rw [meanSubtypeEquiv_def, lp.DiscreteMean.subtypeEquiv_apply]
/-- Inverse of `meanSubtypeEquiv` as pushforward along `Subtype.val`. -/
@[simp, grind =] theorem meanSubtypeEquiv_symm_coe {X : Type*} (Y : Set X)
    (μ : lp.DiscreteMean Y) :
    ((meanSubtypeEquiv Y).symm μ : lp.DiscreteMean X) = μ.map Subtype.val := by
  rw [meanSubtypeEquiv_def, lp.DiscreteMean.subtypeEquiv_symm_coe]
/-- Subset measure on `Y` under `meanSubtypeEquiv`. -/
@[simp, grind =] theorem setMeasure_meanSubtypeEquiv {X : Type*} (Y : Set X)
    (ν : {ν : lp.DiscreteMean X // ν.setMeasure Y = 1}) (B : Set Y) :
    (meanSubtypeEquiv Y ν).setMeasure B = ν.1.setMeasure (Subtype.val '' B) := by
  rw [meanSubtypeEquiv_def, lp.DiscreteMean.setMeasure_subtypeEquiv]

/-! ## Recursive Arens Walk Means and the Increment Cylinder Formula -/

/-- Appending a positive step `x : ℕ+` to `y : IncrSeq (k + 1)` by setting the new last entry to
`y (Fin.last k) + x`. -/
def incrAppendStep {k : ℕ} (x : ℕ+) (y : IncrSeq (k + 1)) : IncrSeq (k + 2) :=
  ⟨Fin.snoc y.1 (y.1 (Fin.last k) + x), fun i j hij ↦ by
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j hij
    · intro hi
      obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last hi.ne
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact (y.2.monotone (Fin.le_last i')).trans_lt (PNat.lt_add_right _ _)
    · intro hi
      obtain ⟨i₀, rfl⟩ := Fin.eq_castSucc_of_ne_last (hi.trans_le (Fin.le_last _)).ne
      simp only [Fin.snoc_castSucc]; exact y.2 (Fin.castSucc_lt_castSucc_iff.1 hi)⟩
/-- Unapplied definitional equation for `incrAppendStep`. -/
theorem incrAppendStep_def {k : ℕ} (x : ℕ+) (y : IncrSeq (k + 1)) :
    (incrAppendStep x y).1 = Fin.snoc y.1 (y.1 (Fin.last k) + x) := by rfl
/-- Value of `incrAppendStep x y` on `m.castSucc`. -/
@[simp, grind =] theorem incrAppendStep_castSucc {k : ℕ} (x : ℕ+) (y : IncrSeq (k + 1))
    (m : Fin (k + 1)) : (incrAppendStep x y).1 m.castSucc = y.1 m := by
  rw [incrAppendStep_def, Fin.snoc_castSucc]
/-- Value of `incrAppendStep x y` at `Fin.last (k + 1)`. -/
@[simp, grind =] theorem incrAppendStep_last {k : ℕ} (x : ℕ+) (y : IncrSeq (k + 1)) :
    (incrAppendStep x y).1 (Fin.last (k + 1)) = y.1 (Fin.last k) + x := by
  rw [incrAppendStep_def, Fin.snoc_last]
/-- Deleting the newly appended last entry recovers the original sequence. -/
@[simp, grind =] theorem alphaSeq_last_incrAppendStep {k : ℕ} (x : ℕ+) (y : IncrSeq (k + 1)) :
    alphaSeq (Fin.last (k + 1)) (incrAppendStep x y) = y := by ext m; simp [Fin.succAbove_last]
/-- Deleting the first entry of `[a, a + x]` leaves `[a + x]`. -/
@[simp, grind =] theorem alphaSeq_zero_incrAppendStep (x a : ℕ+) :
    alphaSeq 0 (incrAppendStep x (incrSeqOneEquiv.symm a)) = incrSeqOneEquiv.symm (a + x) := by
  ext m; fin_cases m
  change (incrAppendStep x (incrSeqOneEquiv.symm a)).1 (Fin.last 1) = a + x
  rw [incrAppendStep_last]; rfl
/-- Deleting the penultimate entry after steps `x'` and `x` merges the steps into `x + x'`. -/
@[simp, grind =] theorem alphaSeq_castSucc_last_incrAppendStep {k : ℕ} (x x' : ℕ+)
    (y : IncrSeq (k + 1)) :
    alphaSeq (Fin.last (k + 1)).castSucc (incrAppendStep x (incrAppendStep x' y)) =
      incrAppendStep (x + x') y := by
  ext m; refine Fin.lastCases ?_ (fun m₀ ↦ ?_) m
  · have hsucc : ((Fin.last (k + 1)).castSucc).succAbove (Fin.last (k + 1)) = Fin.last (k + 2) :=
      Fin.succAbove_of_le_castSucc _ _ (le_refl _)
    rw [alphaSeq_apply, hsucc, incrAppendStep_last, incrAppendStep_last, incrAppendStep_last,
      add_assoc, add_comm x' x]
  · have hlt : m₀.castSucc.castSucc < (Fin.last (k + 1)).castSucc :=
      Fin.castSucc_lt_castSucc_iff.2 (Fin.castSucc_lt_last m₀)
    rw [alphaSeq_apply, Fin.succAbove_of_castSucc_lt _ _ hlt, incrAppendStep_castSucc,
      incrAppendStep_castSucc, incrAppendStep_castSucc]
/-- Deleting an entry strictly before the last entry commutes with `incrAppendStep`. -/
@[simp, grind =] theorem alphaSeq_castSucc_castSucc_incrAppendStep {k : ℕ} (i : Fin (k + 1))
    (x : ℕ+) (y : IncrSeq (k + 2)) :
    alphaSeq i.castSucc.castSucc (incrAppendStep x y) =
      incrAppendStep x (alphaSeq i.castSucc y) := by
  ext m; refine Fin.lastCases ?_ (fun m₀ ↦ ?_) m
  · have hsucc1 : (i.castSucc.castSucc).succAbove (Fin.last (k + 1)) = Fin.last (k + 2) :=
      Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i.castSucc))
    have hsucc2 : (i.castSucc).succAbove (Fin.last k) = Fin.last (k + 1) :=
      Fin.succAbove_of_le_castSucc _ _ (Fin.le_last i)
    rw [alphaSeq_apply, hsucc1, incrAppendStep_last, incrAppendStep_last, alphaSeq_apply, hsucc2]
  · rw [alphaSeq_apply, incrAppendStep_castSucc, alphaSeq_apply]
    by_cases hmi : m₀ < i
    · have h1 : m₀.castSucc.castSucc < i.castSucc.castSucc :=
        Fin.castSucc_lt_castSucc_iff.2 (Fin.castSucc_lt_castSucc_iff.2 hmi)
      rw [Fin.succAbove_of_castSucc_lt _ _ h1,
        Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 hmi),
        incrAppendStep_castSucc]
    · have hle : i ≤ m₀ := not_lt.1 hmi
      have h1 : i.castSucc.castSucc ≤ m₀.castSucc.castSucc :=
        Fin.castSucc_le_castSucc_iff.2 (Fin.castSucc_le_castSucc_iff.2 hle)
      rw [Fin.succAbove_of_le_castSucc _ _ h1,
        Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 hle)]
      exact incrAppendStep_castSucc x y m₀.succ
/-- Bounded slice function `x ↦ μ (f^x)` on `ℕ+`, where `f^x y = f (incrAppendStep x y)`. -/
noncomputable def arensStepIntrovert {k : ℕ} (μ : lp.DiscreteMean (IncrSeq (k + 1)))
    (f : ℓ^∞(IncrSeq (k + 2), ℝ)) : ℓ^∞(ℕ+, ℝ) :=
  lp.ofForallNormLe (fun x ↦ μ (lp.compRightInfty (incrAppendStep x) f)) ‖f‖ fun x ↦ by
    rw [Real.norm_eq_abs]; exact (μ.abs_apply_le_norm _).trans (lp.norm_compRightInfty_le _ f)
/-- Unapplied definitional equation for `arensStepIntrovert`. -/
theorem arensStepIntrovert_def {k : ℕ} (μ : lp.DiscreteMean (IncrSeq (k + 1)))
    (f : ℓ^∞(IncrSeq (k + 2), ℝ)) :
    (arensStepIntrovert μ f : ℕ+ → ℝ) = fun x ↦ μ (lp.compRightInfty (incrAppendStep x) f) :=
  lp.ofForallNormLe_def _ _ _
/-- Pointwise evaluation of `arensStepIntrovert`. -/
@[simp, grind =] theorem arensStepIntrovert_apply {k : ℕ} (μ : lp.DiscreteMean (IncrSeq (k + 1)))
    (f : ℓ^∞(IncrSeq (k + 2), ℝ)) (x : ℕ+) :
    arensStepIntrovert μ f x = μ (lp.compRightInfty (incrAppendStep x) f) :=
  lp.ofForallNormLe_apply _ _ _ _
/-- Single Arens walk step extending a mean `μ` on `IncrSeq (k + 1)` by `ν` on `ℕ+`. -/
noncomputable def arensStep (ν : lp.DiscreteMean ℕ+) {k : ℕ}
    (μ : lp.DiscreteMean (IncrSeq (k + 1))) : lp.DiscreteMean (IncrSeq (k + 2)) :=
  lp.DiscreteMean.mk₀
    { toFun := fun f ↦ ν (arensStepIntrovert μ f)
      map_add' := fun f g ↦ by
        have h : arensStepIntrovert μ (f + g) = arensStepIntrovert μ f + arensStepIntrovert μ g :=
          lp.ext <| funext fun x ↦ by simp [lp.compRightInfty_add]
        rw [h, map_add]
      map_smul' := fun c f ↦ by
        have h : arensStepIntrovert μ (c • f) = c • arensStepIntrovert μ f :=
          lp.ext <| funext fun x ↦ by simp [lp.compRightInfty_smul]
        rw [h, map_smul]; rfl }
    (fun f hf ↦ ν.apply_nonneg <| lp.nonneg_def.2 fun x ↦ by
      rw [arensStepIntrovert_apply]
      have h0 := lp.compRightInfty_mono (incrAppendStep x) hf
      rw [lp.compRightInfty_zero] at h0; exact μ.apply_nonneg h0)
    (by
      have h1 : arensStepIntrovert μ 1 = 1 := lp.ext <| funext fun x ↦ by simp
      change ν (arensStepIntrovert μ 1) = 1; rw [h1, ν.map_one])
/-- Pointwise evaluation of `arensStep`. -/
@[simp, grind =] theorem arensStep_apply (ν : lp.DiscreteMean ℕ+) {k : ℕ}
    (μ : lp.DiscreteMean (IncrSeq (k + 1))) (f : ℓ^∞(IncrSeq (k + 2), ℝ)) :
    arensStep ν μ f = ν (arensStepIntrovert μ f) := lp.DiscreteMean.mk₀_apply _ _ _ f
/-- Recursive Arens walk means on `IncrSeq (k + 1)` generated by `ν : lp.DiscreteMean ℕ+`. -/
noncomputable def arensWalkMean (ν : lp.DiscreteMean ℕ+) :
    (k : ℕ) → lp.DiscreteMean (IncrSeq (k + 1))
  | 0 => ν.map incrSeqOneEquiv.symm
  | k + 1 => arensStep ν (arensWalkMean ν k)
/-- Base-case equation for `arensWalkMean ν 0`. -/
@[simp, grind =] theorem arensWalkMean_zero (ν : lp.DiscreteMean ℕ+) :
    arensWalkMean ν 0 = ν.map incrSeqOneEquiv.symm := by rfl
/-- Recursive step equation for `arensWalkMean ν (k + 1)`. -/
@[simp, grind =] theorem arensWalkMean_succ (ν : lp.DiscreteMean ℕ+) (k : ℕ) :
    arensWalkMean ν (k + 1) = arensStep ν (arensWalkMean ν k) := by rfl
/-- Pointwise formula for `arensWalkMean ν (k + 1) f`. -/
theorem arensWalkMean_succ_apply (ν : lp.DiscreteMean ℕ+) (k : ℕ)
    (f : ℓ^∞(IncrSeq (k + 2), ℝ)) :
    arensWalkMean ν (k + 1) f = ν (arensStepIntrovert (arensWalkMean ν k) f) := by
  rw [arensWalkMean_succ, arensStep_apply]
/-- Successive positive increments of `y : IncrSeq (k + 1)`. -/
def incrDiff {k : ℕ} (y : IncrSeq (k + 1)) (j : Fin (k + 1)) : ℕ+ :=
  Fin.cases (y.1 0)
    (fun i ↦ ⟨(y.1 i.succ : ℕ) - (y.1 i.castSucc : ℕ), Nat.sub_pos_of_lt (y.2 i.castSucc_lt_succ)⟩)
    j
/-- Initial increment `incrDiff y 0 = y.1 0`. -/
@[simp, grind =] theorem incrDiff_zero {k : ℕ} (y : IncrSeq (k + 1)) :
    incrDiff y 0 = y.1 0 := by rfl
/-- Step increment `incrDiff y i.succ`. -/
@[simp, grind =] theorem coe_incrDiff_succ {k : ℕ} (y : IncrSeq (k + 1)) (i : Fin k) :
    (incrDiff y i.succ : ℕ) = (y.1 i.succ : ℕ) - (y.1 i.castSucc : ℕ) := by rfl
/-- Adding `incrDiff y i.succ` to `y.1 i.castSucc` recovers `y.1 i.succ`. -/
@[simp, grind =] theorem add_incrDiff_succ {k : ℕ} (y : IncrSeq (k + 1)) (i : Fin k) :
    y.1 i.castSucc + incrDiff y i.succ = y.1 i.succ := by
  apply PNat.eq
  have hle : (y.1 i.castSucc : ℕ) ≤ (y.1 i.succ : ℕ) := le_of_lt (y.2 i.castSucc_lt_succ)
  simp [PNat.add_coe, hle]
/-- Increments of `incrAppendStep x y` on the first `k + 1` positions agree with those of `y`. -/
@[simp, grind =] theorem incrDiff_incrAppendStep_castSucc {k : ℕ} (x : ℕ+)
    (y : IncrSeq (k + 1)) (m : Fin (k + 1)) :
    incrDiff (incrAppendStep x y) m.castSucc = incrDiff y m := by
  refine Fin.cases ?_ (fun i ↦ ?_) m
  · change incrDiff (incrAppendStep x y) 0 = incrDiff y 0
    rw [incrDiff_zero, incrDiff_zero]; exact incrAppendStep_castSucc x y 0
  · apply PNat.eq
    rw [Fin.castSucc_succ, coe_incrDiff_succ, coe_incrDiff_succ, ← Fin.castSucc_succ,
      incrAppendStep_castSucc, incrAppendStep_castSucc]
/-- Final increment of `incrAppendStep x y` equals `x`. -/
@[simp, grind =] theorem incrDiff_incrAppendStep_last {k : ℕ} (x : ℕ+) (y : IncrSeq (k + 1)) :
    incrDiff (incrAppendStep x y) (Fin.last (k + 1)) = x := by
  apply PNat.eq
  have hlast : (Fin.last (k + 1)) = (Fin.last k).succ := (Fin.succ_last k).symm
  rw [hlast, coe_incrDiff_succ, Fin.succ_last, incrAppendStep_last, incrAppendStep_castSucc]
  simp [PNat.add_coe]
/-- Increment cylinder set `{y : IncrSeq (k + 1) | ∀ j, incrDiff y j ∈ A j}`. -/
def incrCylinder {k : ℕ} (A : Fin (k + 1) → Set ℕ+) : Set (IncrSeq (k + 1)) :=
  {y | ∀ j : Fin (k + 1), incrDiff y j ∈ A j}
/-- Membership in `incrCylinder A`. -/
theorem mem_incrCylinder_iff {k : ℕ} (A : Fin (k + 1) → Set ℕ+) (y : IncrSeq (k + 1)) :
    y ∈ incrCylinder A ↔ ∀ j : Fin (k + 1), incrDiff y j ∈ A j := by rfl
/-- Appending `x` to `y` lands in `incrCylinder A` iff `y` lies in the prefix cylinder and `x` lies
in the last coordinate set. -/
@[simp, grind =] theorem incrAppendStep_mem_incrCylinder_iff {k : ℕ}
    (A : Fin (k + 2) → Set ℕ+) (x : ℕ+) (y : IncrSeq (k + 1)) :
    incrAppendStep x y ∈ incrCylinder A ↔
      y ∈ incrCylinder (A ∘ Fin.castSucc) ∧ x ∈ A (Fin.last (k + 1)) := by
  rw [mem_incrCylinder_iff, mem_incrCylinder_iff, Fin.forall_fin_succ']; simp
/-- Product formula on increment cylinders: `arensWalkMean ν k` assigns measure
`∏ j, ν.setMeasure (A j)` to `incrCylinder A`. -/
theorem setMeasure_arensWalkMean_incrCylinder (ν : lp.DiscreteMean ℕ+) (k : ℕ)
    (A : Fin (k + 1) → Set ℕ+) :
    (arensWalkMean ν k).setMeasure (incrCylinder A) = ∏ j : Fin (k + 1), ν.setMeasure (A j) := by
  induction k with
  | zero =>
    rw [arensWalkMean_zero, lp.DiscreteMean.setMeasure_map, Fin.prod_univ_one]
    congr 1; ext x; simp [incrCylinder, Fin.forall_fin_one]
  | succ k ih =>
    have hih : ∏ i : Fin (k + 1), ν.setMeasure (A i.castSucc) =
        (arensWalkMean ν k).setMeasure (incrCylinder (A ∘ Fin.castSucc)) :=
      (ih (A ∘ Fin.castSucc)).symm
    rw [Fin.prod_univ_castSucc, hih, lp.DiscreteMean.setMeasure_def, arensWalkMean_succ_apply]
    have hslice : arensStepIntrovert (arensWalkMean ν k)
        (lp.DiscreteMean.indicatorInfty (incrCylinder A)) =
          ((arensWalkMean ν k).setMeasure (incrCylinder (A ∘ Fin.castSucc))) •
            lp.DiscreteMean.indicatorInfty (A (Fin.last (k + 1))) :=
      lp.ext <| funext fun x ↦ by
        rw [arensStepIntrovert_apply, lp.DiscreteMean.compRightInfty_indicatorInfty,
          lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.DiscreteMean.indicatorInfty_apply]
        by_cases hx : x ∈ A (Fin.last (k + 1))
        · have hpre : incrAppendStep x ⁻¹' incrCylinder A = incrCylinder (A ∘ Fin.castSucc) := by
            ext y; simp [hx]
          rw [hpre, ← lp.DiscreteMean.setMeasure_def, Set.indicator_of_mem hx, Pi.one_apply,
            mul_one]
        · have hpre : incrAppendStep x ⁻¹' incrCylinder A = ∅ := by ext y; simp [hx]
          rw [hpre, lp.DiscreteMean.indicatorInfty_empty, map_zero, Set.indicator_of_notMem hx,
            mul_zero]
    rw [hslice, map_smul, smul_eq_mul, ← lp.DiscreteMean.setMeasure_def]

/-! ## Exact Deletion Invariance of Walk Means -/

/-- Deleting the final entry of `arensWalkMean ν (k + 1)` recovers `arensWalkMean ν k`. -/
theorem map_alphaSeq_last_arensWalkMean (ν : lp.DiscreteMean ℕ+) (k : ℕ) :
    (arensWalkMean ν (k + 1)).map (alphaSeq (Fin.last (k + 1))) = arensWalkMean ν k := by
  ext f; rw [lp.DiscreteMean.map_apply, arensWalkMean_succ_apply]
  have hconst : arensStepIntrovert (arensWalkMean ν k)
      (lp.compRightInfty (alphaSeq (Fin.last (k + 1))) f) =
        (arensWalkMean ν k f) • (1 : ℓ^∞(ℕ+, ℝ)) :=
    lp.ext <| funext fun x ↦ by
      rw [arensStepIntrovert_apply, lp.compRightInfty_comp,
        show alphaSeq (Fin.last (k + 1)) ∘ incrAppendStep x = id from
          funext (alphaSeq_last_incrAppendStep x), lp.compRightInfty_id]; simp
  rw [hconst, ν.map_const]
/-- Deleting the penultimate entry of `arensWalkMean ν (k + 1)` recovers `arensWalkMean ν k`
whenever `ν` is additively idempotent. -/
theorem map_alphaSeq_castSucc_last_arensWalkMean {ν : lp.DiscreteMean ℕ+}
    (hν : ν.IsAddIdempotent) (k : ℕ) :
    (arensWalkMean ν (k + 1)).map (alphaSeq (Fin.last k).castSucc) = arensWalkMean ν k := by
  have hidem : ν.addConv ν = ν := (lp.DiscreteMean.isAddIdempotent_iff ν).1 hν
  cases k with
  | zero =>
    ext f; change (arensWalkMean ν 1).map (alphaSeq 0) f = arensWalkMean ν 0 f
    rw [lp.DiscreteMean.map_apply, arensWalkMean_succ_apply, arensWalkMean_zero,
      lp.DiscreteMean.map_apply]
    let g : ℓ^∞(ℕ+, ℝ) := lp.compRightInfty incrSeqOneEquiv.symm f
    have hintro : arensStepIntrovert (ν.map incrSeqOneEquiv.symm)
        (lp.compRightInfty (alphaSeq 0) f) = lp.DiscreteMean.addIntrovert ν g :=
      lp.ext <| funext fun x ↦ by
        rw [arensStepIntrovert_apply, lp.DiscreteMean.map_apply,
          lp.DiscreteMean.addIntrovert_apply, lp.compRightInfty_comp, lp.compRightInfty_comp]
        congr 1; apply lp.ext; funext a
        simp only [lp.compRightInfty_apply, g, Function.comp_apply]
        rw [alphaSeq_zero_incrAppendStep, add_comm a x]
    rw [hintro, ← lp.DiscreteMean.addConv_apply, hidem]
  | succ k =>
    ext f; rw [lp.DiscreteMean.map_apply, arensWalkMean_succ_apply, arensWalkMean_succ_apply]
    let g : ℓ^∞(ℕ+, ℝ) := arensStepIntrovert (arensWalkMean ν k) f
    have hintro : arensStepIntrovert (arensWalkMean ν (k + 1))
        (lp.compRightInfty (alphaSeq (Fin.last (k + 1)).castSucc) f) =
          lp.DiscreteMean.addIntrovert ν g :=
      lp.ext <| funext fun x ↦ by
        rw [arensStepIntrovert_apply, arensWalkMean_succ_apply, lp.DiscreteMean.addIntrovert_apply]
        congr 1; apply lp.ext; funext x'; dsimp only [g]
        rw [arensStepIntrovert_apply, lp.compRightInfty_apply, arensStepIntrovert_apply,
          lp.compRightInfty_comp, lp.compRightInfty_comp]
        congr 1; apply lp.ext; funext y
        simp only [lp.compRightInfty_apply, Function.comp_apply]
        rw [alphaSeq_castSucc_last_incrAppendStep]
    rw [hintro, ← lp.DiscreteMean.addConv_apply, hidem]
/-- Exact deletion invariance of the recursive Arens walk means for additively idempotent `ν`. -/
theorem map_alphaSeq_arensWalkMean {ν : lp.DiscreteMean ℕ+} (hν : ν.IsAddIdempotent) :
    ∀ (k : ℕ) (j : Fin (k + 2)), (arensWalkMean ν (k + 1)).map (alphaSeq j) = arensWalkMean ν k
  | 0, j => by
    refine Fin.lastCases (map_alphaSeq_last_arensWalkMean ν 0) (fun j₀ ↦ ?_) j
    fin_cases j₀; exact map_alphaSeq_castSucc_last_arensWalkMean hν 0
  | k + 1, j => by
    refine Fin.lastCases (map_alphaSeq_last_arensWalkMean ν (k + 1)) (fun j' ↦ ?_) j
    refine Fin.lastCases (map_alphaSeq_castSucc_last_arensWalkMean hν (k + 1)) (fun i ↦ ?_) j'
    ext f; rw [lp.DiscreteMean.map_apply, arensWalkMean_succ_apply, arensWalkMean_succ_apply]
    congr 1; apply lp.ext; funext x
    rw [arensStepIntrovert_apply, arensStepIntrovert_apply,
      ← map_alphaSeq_arensWalkMean hν k i.castSucc, lp.DiscreteMean.map_apply,
      lp.compRightInfty_comp, lp.compRightInfty_comp]
    congr 1; apply lp.ext; funext y
    simp only [lp.compRightInfty_apply, Function.comp_apply]
    rw [alphaSeq_castSucc_castSucc_incrAppendStep]
/-- Pushforward of `arensWalkMean ν k` to `{E : Finset ℕ+ // E.card = k + 1}`. -/
noncomputable def arensFinsetCardMean (ν : lp.DiscreteMean ℕ+) (k : ℕ) :
    lp.DiscreteMean {E : Finset ℕ+ // E.card = k + 1} :=
  (arensWalkMean ν k).map (incrSeqEquivFinsetCard (k + 1))
/-- Definitional equation for `arensFinsetCardMean`. -/
theorem arensFinsetCardMean_def (ν : lp.DiscreteMean ℕ+) (k : ℕ) :
    arensFinsetCardMean ν k = (arensWalkMean ν k).map (incrSeqEquivFinsetCard (k + 1)) := by rfl
/-- Pushforward of `arensWalkMean ν k` to `Finset ℕ+`. -/
noncomputable def arensFinsetMean (ν : lp.DiscreteMean ℕ+) (k : ℕ) : lp.DiscreteMean (Finset ℕ+) :=
  (arensFinsetCardMean ν k).map Subtype.val
/-- Definitional equation for `arensFinsetMean`. -/
theorem arensFinsetMean_def (ν : lp.DiscreteMean ℕ+) (k : ℕ) :
    arensFinsetMean ν k = (arensFinsetCardMean ν k).map Subtype.val := by rfl
/-- `arensFinsetMean ν k` assigns measure `1` to `{E : Finset ℕ+ | E.card = k + 1}`. -/
@[simp, grind =] theorem setMeasure_card_arensFinsetMean (ν : lp.DiscreteMean ℕ+) (k : ℕ) :
    (arensFinsetMean ν k).setMeasure {E : Finset ℕ+ | E.card = k + 1} = 1 := by
  rw [arensFinsetMean_def, lp.DiscreteMean.setMeasure_map]
  have hpre : (Subtype.val : {E : Finset ℕ+ // E.card = k + 1} → Finset ℕ+) ⁻¹'
      {E : Finset ℕ+ | E.card = k + 1} = Set.univ := Set.ext fun E ↦ ⟨fun _ ↦ trivial, fun _ ↦ E.2⟩
  rw [hpre, lp.DiscreteMean.setMeasure_univ]
/-- Deletion invariance of `arensFinsetMean` on `Finset ℕ+` for additively idempotent `ν`. -/
theorem map_alphaFinset_arensFinsetMean {ν : lp.DiscreteMean ℕ+} (hν : ν.IsAddIdempotent)
    (k : ℕ) {i : ℕ+} (hi : (i : ℕ) ≤ k + 2) :
    (arensFinsetMean ν (k + 1)).map (alphaFinset i) = arensFinsetMean ν k := by
  let j : Fin (k + 2) := ⟨(i : ℕ) - 1, Nat.sub_one_lt_of_le i.pos hi⟩
  have hij : j.1.succPNat = i := PNat.eq (Nat.sub_add_cancel i.pos)
  rw [arensFinsetMean_def, arensFinsetCardMean_def, lp.DiscreteMean.map_comp,
    lp.DiscreteMean.map_comp, arensFinsetMean_def, arensFinsetCardMean_def,
    lp.DiscreteMean.map_comp, ← map_alphaSeq_arensWalkMean hν k j, lp.DiscreteMean.map_comp]
  congr 1; funext y; simp only [Function.comp_apply, ← hij]
  exact (incrSeqEquivFinsetCard_alphaSeq j y).symm

/-! ## Deletion-Tolerant Random Finite Subsets of `ℕ+` -/

/-- Existence of a discrete mean on `{E : Finset ℕ+ // k ≤ E.card}` invariant under the first `k`
deletion maps `alphaAtLeast i`. -/
theorem exists_alphaAtLeast_invariant_mean {k : ℕ} (hk : 1 ≤ k) :
    ∃ m : lp.DiscreteMean {E : Finset ℕ+ // k ≤ E.card},
      ∀ i : Fin k, m.map (alphaAtLeast i) = m.map Subtype.val := by
  obtain ⟨ν, -, hν, -⟩ := lp.DiscreteMean.exists_shiftInvariant_pnat
  let liftMean (r : ℕ) : lp.DiscreteMean {E : Finset ℕ+ // k ≤ E.card} :=
    (arensFinsetCardMean ν (k - 1 + r)).map fun E ↦ ⟨E.1, by omega⟩
  have hval (r : ℕ) : (liftMean r).map Subtype.val = arensFinsetMean ν (k - 1 + r) := by
    rw [arensFinsetMean_def, lp.DiscreteMean.map_comp]; rfl
  have hstep (r : ℕ) (i : Fin k) :
      (liftMean (r + 1)).map (alphaAtLeast i) = (liftMean r).map Subtype.val := by
    have hcomp : (alphaAtLeast i ∘ fun E : {E : Finset ℕ+ // E.card = k - 1 + (r + 1) + 1} ↦
        (⟨E.1, by omega⟩ : {E : Finset ℕ+ // k ≤ E.card})) =
          alphaFinset i.1.succPNat ∘ Subtype.val := rfl
    rw [lp.DiscreteMean.map_comp, hcomp, ← lp.DiscreteMean.map_comp, ← arensFinsetMean_def, hval,
      show k - 1 + (r + 1) = (k - 1 + r) + 1 by omega]
    exact map_alphaFinset_arensFinsetMean hν (k - 1 + r) (by change i.1 + 1 ≤ k - 1 + r + 2; omega)
  let barMean (n : ℕ) : lp.DiscreteMean {E : Finset ℕ+ // k ≤ E.card} :=
    lp.DiscreteMean.finsetAvg (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero n))
      fun r ↦ liftMean (r + 1)
  have htend (i : Fin k) (f : ℓ^∞(Finset ℕ+, ℝ)) :
      Tendsto (fun n : ℕ ↦ (barMean n).map (alphaAtLeast i) f - (barMean n).map Subtype.val f)
        atTop (𝓝 0) := by
    have hdiff (n : ℕ) : (barMean n).map (alphaAtLeast i) f - (barMean n).map Subtype.val f =
        ((n + 1 : ℝ))⁻¹ *
          ((liftMean 0).map Subtype.val f - (liftMean (n + 1)).map Subtype.val f) := by
      simp only [barMean, lp.DiscreteMean.map_apply, lp.DiscreteMean.finsetAvg_apply,
        Finset.card_range]
      push_cast; rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
      have hterm (r : ℕ) : liftMean (r + 1) (lp.compRightInfty (alphaAtLeast i) f) -
          liftMean (r + 1) (lp.compRightInfty Subtype.val f) =
            (liftMean r).map Subtype.val f - (liftMean (r + 1)).map Subtype.val f := by
        rw [← lp.DiscreteMean.map_apply, ← lp.DiscreteMean.map_apply, hstep r i]
      rw [Finset.sum_congr rfl fun r _ ↦ hterm r]
      simpa only [lp.DiscreteMean.map_apply] using
        Finset.sum_range_sub' (fun r ↦ (liftMean r).map Subtype.val f) (n + 1)
    have hbound (n : ℕ) : ‖(barMean n).map (alphaAtLeast i) f - (barMean n).map Subtype.val f‖ ≤
        (2 * ‖f‖) * ((n + 1 : ℝ))⁻¹ := by
      rw [hdiff n, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), mul_comm]; gcongr
      refine (abs_sub _ _).trans ?_
      linarith [((liftMean 0).map Subtype.val).abs_apply_le_norm f,
        ((liftMean (n + 1)).map Subtype.val).abs_apply_le_norm f]
    refine squeeze_zero_norm hbound ?_
    have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa only [mul_zero] using hinv.const_mul (2 * ‖f‖)
  obtain ⟨m, -, hm⟩ := lp.DiscreteMean.exists_mapClusterPt_map_eq (l := (atTop : Filter ℕ))
    (ms := barMean) (g := alphaAtLeast) (h := fun _ ↦ Subtype.val) htend
  exact ⟨m, hm⟩

private theorem abs_finsupp_ite_le_half_l1 {α : Type*} (d : α →₀ ℝ)
    (hd : d.sum (fun _ w ↦ w) = 0) (S : Set α) [DecidablePred (· ∈ S)] :
    |d.sum (fun x w ↦ if x ∈ S then w else 0)| ≤ (1 / 2 : ℝ) * ∑ x ∈ d.support, |d x| := by
  classical
  have hsum0 : (∑ x ∈ d.support, if x ∈ S then d x else 0) +
      (∑ x ∈ d.support, if x ∉ S then d x else 0) = 0 := by
    rw [← Finset.sum_add_distrib,
      Finset.sum_congr rfl (g := fun x ↦ d x) fun x _ ↦ by by_cases hx : x ∈ S <;> simp [hx]]
    exact hd
  have hneg := eq_neg_of_add_eq_zero_right hsum0
  have h2 : 2 * |∑ x ∈ d.support, if x ∈ S then d x else 0| ≤ ∑ x ∈ d.support, |d x| :=
    calc 2 * |∑ x ∈ d.support, if x ∈ S then d x else 0|
        = |∑ x ∈ d.support, if x ∈ S then d x else 0| +
            |∑ x ∈ d.support, if x ∉ S then d x else 0| := by rw [hneg, abs_neg]; ring
      _ ≤ (∑ x ∈ d.support, |if x ∈ S then d x else 0|) +
            (∑ x ∈ d.support, |if x ∉ S then d x else 0|) :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ x ∈ d.support, |d x| := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ S <;> simp [hx]
  change |∑ x ∈ d.support, if x ∈ S then d x else 0| ≤ _; linarith

/-- Existence of deletion-tolerant random finite sets: for every `k ≥ 2` and every `ε > 0`, there
exists a finitely supported probability distribution `μ : Finset ℕ+ →₀ ℝ` supported on finite sets
of cardinality at least `k` such that for all `1 ≤ i ≤ k`, `μ.mapDomain (alphaFinset i)` is within
`ε` of `μ` in total variation distance. -/
theorem exists_deletion_tolerant_finset_prob {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : Finset ℕ+ →₀ ℝ,
      0 ≤ μ ∧ μ.sum (fun _ w ↦ w) = 1 ∧ (∀ E ∈ μ.support, k ≤ E.card) ∧
      ∀ i : ℕ+, (i : ℕ) ≤ k →
        (1 / 2 : ℝ) * ∑ F ∈ (μ.mapDomain (alphaFinset i) - μ).support,
            |(μ.mapDomain (alphaFinset i) - μ) F| < ε ∧
          ∀ (S : Set (Finset ℕ+)) [DecidablePred (· ∈ S)],
            |(∑ F ∈ μ.support, if alphaFinset i F ∈ S then μ F else 0) -
              (∑ F ∈ μ.support, if F ∈ S then μ F else 0)| < ε := by
  classical
  obtain ⟨m, hm⟩ := exists_alphaAtLeast_invariant_mean (k := k) (by omega)
  obtain ⟨p, hp0, hp1, hp⟩ := m.exists_finsupp_map_sub_l1_lt Finset.univ alphaAtLeast Subtype.val
    (fun i _ ↦ hm i) (ε := 2 * ε) (by linarith)
  let μ : Finset ℕ+ →₀ ℝ := p.mapDomain Subtype.val
  have hμsum : μ.sum (fun _ w ↦ w) = 1 := by
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; exact hp1
  refine ⟨μ, fun E ↦ ?_, hμsum, fun E hE ↦ ?_, fun i hik ↦ ?_⟩
  · change 0 ≤ (Finsupp.lapply E : (Finset ℕ+ →₀ ℝ) →ₗ[ℝ] ℝ) (p.mapDomain Subtype.val)
    rw [Finsupp.mapDomain, Finsupp.sum, map_sum]; refine Finset.sum_nonneg fun y _ ↦ ?_
    change 0 ≤ Finsupp.single y.1 (p y) E
    by_cases hy : y.1 = E
    · subst hy; simpa using hp0 y
    · simp [hy]
  · by_contra hlt
    refine Finsupp.mem_support_iff.1 hE ?_
    change (Finsupp.lapply E : (Finset ℕ+ →₀ ℝ) →ₗ[ℝ] ℝ) (p.mapDomain Subtype.val) = 0
    rw [Finsupp.mapDomain, Finsupp.sum, map_sum]
    exact Finset.sum_eq_zero fun y _ ↦ Finsupp.single_eq_of_ne (fun h : E = y.1 ↦ hlt (h ▸ y.2))
  · let i' : Fin k := ⟨(i : ℕ) - 1, Nat.sub_one_lt_of_le i.pos hik⟩
    have hi' : i'.1.succPNat = i := PNat.eq (Nat.sub_add_cancel i.pos)
    have hmap : μ.mapDomain (alphaFinset i) = p.mapDomain (alphaAtLeast i') := by
      change (p.mapDomain Subtype.val).mapDomain (alphaFinset i) = _
      rw [← Finsupp.mapDomain_comp]; congr 1; funext y; simp [alphaAtLeast, hi']
    have htv : (1 / 2 : ℝ) * ∑ F ∈ (μ.mapDomain (alphaFinset i) - μ).support,
        |(μ.mapDomain (alphaFinset i) - μ) F| < ε := by
      have hl1 := hp i' (Finset.mem_univ i'); rw [← hmap] at hl1; linarith
    refine ⟨htv, fun S _ ↦ ?_⟩
    have hmapsum : (μ.mapDomain (alphaFinset i)).sum (fun _ w ↦ w) = 1 := by
      rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; exact hμsum
    let d : Finset ℕ+ →₀ ℝ := μ.mapDomain (alphaFinset i) - μ
    have hd0 : d.sum (fun _ w ↦ w) = 0 := by
      rw [Finsupp.sum_sub_index (fun _ _ _ ↦ rfl), hmapsum, hμsum, sub_self]
    have hev : (∑ F ∈ μ.support, if alphaFinset i F ∈ S then μ F else 0) -
        (∑ F ∈ μ.support, if F ∈ S then μ F else 0) =
          d.sum (fun F w ↦ if F ∈ S then w else 0) := by
      have hpush : (μ.mapDomain (alphaFinset i)).sum (fun F w ↦ if F ∈ S then w else 0) =
          ∑ F ∈ μ.support, if alphaFinset i F ∈ S then μ F else 0 := by
        rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun F _ _ ↦ by split_ifs <;> ring)]; rfl
      rw [Finsupp.sum_sub_index (fun F _ _ ↦ by split_ifs <;> ring), hpush]; rfl
    rw [hev]; exact (abs_finsupp_ite_le_half_l1 d hd0 S).trans_lt htv

/-! ## Poset Chains and Order-Only Generalization -/

/-- The type of finite chains in a partially ordered set `P`. -/
abbrev PosetChain (P : Type*) [PartialOrder P] : Type _ :=
  {C : Finset P // IsChain (· ≤ ·) (C : Set P)}

/-- Canonical strictly increasing enumeration of a finite chain `C : PosetChain P` as an order
embedding `Fin C.1.card ↪o P`. -/
noncomputable def chainOrderEmb {P : Type*} [PartialOrder P] (C : PosetChain P) :
    Fin C.1.card ↪o P :=
  let instDec : DecidableLE P := Classical.decRel _
  let instLin : LinearOrder ↥C.1 := @IsChain.linearOrder P _ instDec _ C.2.lt_of_le
  (@Finset.orderEmbOfFin ↥C.1 instLin Finset.univ C.1.card (Fintype.card_coe C.1)).trans
    (OrderEmbedding.subtype _)

/-- Every entry of `chainOrderEmb C` belongs to `C.1`. -/
@[simp] theorem chainOrderEmb_mem {P : Type*} [PartialOrder P] (C : PosetChain P)
    (j : Fin C.1.card) : chainOrderEmb C j ∈ C.1 := by
  let instDec : DecidableLE P := Classical.decRel _
  let instLin : LinearOrder ↥C.1 := @IsChain.linearOrder P _ instDec _ C.2.lt_of_le
  exact ((@Finset.orderEmbOfFin ↥C.1 instLin Finset.univ C.1.card (Fintype.card_coe C.1)) j).2

/-- `chainOrderEmb C` is the unique strictly increasing map `Fin C.1.card → P` taking values in
`C.1`. -/
theorem chainOrderEmb_unique {P : Type*} [PartialOrder P] (C : PosetChain P)
    {f : Fin C.1.card → P} (hfC : ∀ j, f j ∈ C.1) (hf : StrictMono f) :
    f = chainOrderEmb C := by
  let instDec : DecidableLE P := Classical.decRel _
  let instLin : LinearOrder ↥C.1 := @IsChain.linearOrder P _ instDec _ C.2.lt_of_le
  have hsub : (fun j ↦ (⟨f j, hfC j⟩ : ↥C.1)) =
      @Finset.orderEmbOfFin ↥C.1 instLin Finset.univ C.1.card (Fintype.card_coe C.1) :=
    @Finset.orderEmbOfFin_unique ↥C.1 instLin Finset.univ C.1.card (Fintype.card_coe C.1)
      (fun j ↦ ⟨f j, hfC j⟩) (fun _ ↦ Finset.mem_univ _) hf
  funext j
  exact congrArg Subtype.val (congrFun hsub j)

/-- The range of `chainOrderEmb C` is `(C.1 : Set P)`. -/
@[simp, grind =] theorem range_chainOrderEmb {P : Type*} [PartialOrder P] (C : PosetChain P) :
    Set.range (chainOrderEmb C) = (C.1 : Set P) := by
  let instDec : DecidableLE P := Classical.decRel _
  let instLin : LinearOrder ↥C.1 := @IsChain.linearOrder P _ instDec _ C.2.lt_of_le
  ext x
  refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ chainOrderEmb_mem C j, fun hx ↦ ?_⟩
  have hmem : (⟨x, hx⟩ : ↥C.1) ∈ Set.range
      (@Finset.orderEmbOfFin ↥C.1 instLin Finset.univ C.1.card (Fintype.card_coe C.1)) := by
    rw [@Finset.range_orderEmbOfFin ↥C.1 instLin Finset.univ C.1.card (Fintype.card_coe C.1)]
    exact Finset.mem_coe.2 (Finset.mem_univ _)
  rcases hmem with ⟨j, hj⟩
  exact ⟨j, congrArg Subtype.val hj⟩

/-- Deletion operation on finite chains `PosetChain P` deleting the `i`-th smallest element when
`(i : ℕ) ≤ C.1.card` and leaving `C` unchanged otherwise. -/
noncomputable def alphaChain {P : Type*} [PartialOrder P] (i : ℕ+) (C : PosetChain P) :
    PosetChain P :=
  let _ : DecidableEq P := Classical.decEq P
  if h : (i : ℕ) ≤ C.1.card then
    ⟨C.1.erase (chainOrderEmb C ⟨(i : ℕ) - 1, Nat.sub_one_lt_of_le i.pos h⟩),
      C.2.mono (Finset.coe_subset.2 (Finset.erase_subset _ _))⟩
  else C

/-- Membership in `(alphaChain i C).1` when `(i : ℕ) ≤ C.1.card`: all elements of `C.1` except its
`i`-th smallest element. -/
theorem mem_alphaChain_of_le {P : Type*} [PartialOrder P] {i : ℕ+} {C : PosetChain P}
    (h : (i : ℕ) ≤ C.1.card) (x : P) :
    x ∈ (alphaChain i C).1 ↔
      x ∈ C.1 ∧ x ≠ chainOrderEmb C ⟨(i : ℕ) - 1, Nat.sub_one_lt_of_le i.pos h⟩ := by
  dsimp [alphaChain]
  simp only [h, ↓reduceDIte, Finset.mem_erase, and_comm]

/-- Set-level formula for `(alphaChain i C).1` when `(i : ℕ) ≤ C.1.card`. -/
theorem coe_alphaChain_of_le {P : Type*} [PartialOrder P] {i : ℕ+} {C : PosetChain P}
    (h : (i : ℕ) ≤ C.1.card) :
    ((alphaChain i C).1 : Set P) =
      (C.1 : Set P) \ {chainOrderEmb C ⟨(i : ℕ) - 1, Nat.sub_one_lt_of_le i.pos h⟩} := by
  ext x
  simp [mem_alphaChain_of_le h]

/-- `Finset.erase` formula for `(alphaChain i C).1` when `(i : ℕ) ≤ C.1.card`. -/
theorem val_alphaChain_of_le {P : Type*} [PartialOrder P] [DecidableEq P] {i : ℕ+}
    {C : PosetChain P} (h : (i : ℕ) ≤ C.1.card) :
    (alphaChain i C).1 =
      C.1.erase (chainOrderEmb C ⟨(i : ℕ) - 1, Nat.sub_one_lt_of_le i.pos h⟩) := by
  ext x
  rw [mem_alphaChain_of_le h, Finset.mem_erase, and_comm]

/-- `alphaChain i C` leaves `C` unchanged when `C.1.card < (i : ℕ)`. -/
theorem alphaChain_of_gt {P : Type*} [PartialOrder P] {i : ℕ+} {C : PosetChain P}
    (h : C.1.card < (i : ℕ)) : alphaChain i C = C := by
  dsimp [alphaChain]
  simp only [not_le.2 h, ↓reduceDIte]

/-- Deleting the `i`-th smallest element from a chain `C` (`i ≤ C.1.card`) decreases its
cardinality by one. -/
@[simp, grind =] theorem card_alphaChain_of_le {P : Type*} [PartialOrder P] {i : ℕ+}
    {C : PosetChain P} (h : (i : ℕ) ≤ C.1.card) :
    (alphaChain i C).1.card = C.1.card - 1 := by
  classical
  rw [val_alphaChain_of_le h]
  exact Finset.card_erase_of_mem (chainOrderEmb_mem C _)

/-- `(alphaChain i C).1` is always a subset of `C.1`. -/
theorem alphaChain_subset {P : Type*} [PartialOrder P] (i : ℕ+) (C : PosetChain P) :
    (alphaChain i C).1 ⊆ C.1 := by
  by_cases h : (i : ℕ) ≤ C.1.card
  · intro x hx
    exact ((mem_alphaChain_of_le h x).1 hx).1
  · rw [alphaChain_of_gt (not_le.1 h)]

/-- Mapping a finite set `E : Finset ℕ+` contained in `S : Set ℕ+` along a map `φ : ℕ+ → P` that
is strictly increasing on `S` yields a finite chain in `P`. -/
def mapPosetChain {P : Type*} [PartialOrder P] {φ : ℕ+ → P} {S : Set ℕ+}
    (hφ : StrictMonoOn φ S) (E : Finset ℕ+) (hES : (E : Set ℕ+) ⊆ S) : PosetChain P :=
  ⟨E.attach.map ⟨fun x ↦ φ x.1, fun x y hxy ↦ Subtype.ext (hφ.injOn (hES x.2) (hES y.2) hxy)⟩,
    fun p hp q hq hpq ↦ by
      rcases Finset.mem_map.1 (Finset.mem_coe.1 hp) with ⟨x, -, rfl⟩
      rcases Finset.mem_map.1 (Finset.mem_coe.1 hq) with ⟨y, -, rfl⟩
      have hne : x.1 ≠ y.1 := fun h ↦ hpq (congrArg φ h)
      rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
      · exact Or.inl (le_of_lt (hφ (hES x.2) (hES y.2) hlt))
      · exact absurd heq hne
      · exact Or.inr (le_of_lt (hφ (hES y.2) (hES x.2) hgt))⟩

/-- Membership in `(mapPosetChain hφ E hES).1`. -/
@[simp, grind =] theorem mem_mapPosetChain_iff {P : Type*} [PartialOrder P] {φ : ℕ+ → P}
    {S : Set ℕ+} (hφ : StrictMonoOn φ S) (E : Finset ℕ+) (hES : (E : Set ℕ+) ⊆ S) (p : P) :
    p ∈ (mapPosetChain hφ E hES).1 ↔ ∃ x ∈ E, φ x = p := by
  simp [mapPosetChain]

/-- `mapPosetChain` preserves cardinality. -/
@[simp, grind =] theorem card_mapPosetChain {P : Type*} [PartialOrder P] {φ : ℕ+ → P}
    {S : Set ℕ+} (hφ : StrictMonoOn φ S) (E : Finset ℕ+) (hES : (E : Set ℕ+) ⊆ S) :
    (mapPosetChain hφ E hES).1.card = E.card := by
  simp [mapPosetChain]

/-- Order enumeration of `mapPosetChain hφ E hES` via `E.orderEmbOfFin`. -/
theorem chainOrderEmb_mapPosetChain {P : Type*} [PartialOrder P] {φ : ℕ+ → P} {S : Set ℕ+}
    (hφ : StrictMonoOn φ S) (E : Finset ℕ+) (hES : (E : Set ℕ+) ⊆ S)
    (j : Fin (mapPosetChain hφ E hES).1.card) :
    chainOrderEmb (mapPosetChain hφ E hES) j =
      φ (E.orderEmbOfFin rfl (Fin.cast (card_mapPosetChain hφ E hES) j)) := by
  have hcard : (mapPosetChain hφ E hES).1.card = E.card := card_mapPosetChain hφ E hES
  have hunique := chainOrderEmb_unique (mapPosetChain hφ E hES)
    (f := fun m ↦ φ (E.orderEmbOfFin rfl (Fin.cast hcard m)))
    (fun m ↦ (mem_mapPosetChain_iff hφ E hES _).2
      ⟨E.orderEmbOfFin rfl (Fin.cast hcard m), Finset.orderEmbOfFin_mem E rfl _, rfl⟩)
    (fun m₁ m₂ hm ↦ hφ
      (hES (Finset.orderEmbOfFin_mem E rfl _))
      (hES (Finset.orderEmbOfFin_mem E rfl _))
      ((E.orderEmbOfFin rfl).strictMono (by simpa using hm)))
  exact (congrFun hunique j).symm

/-- Any map `φ : ℕ+ → P` strictly increasing on `S ⊇ E` intertwines `alphaFinset i` with
`alphaChain i`. -/
theorem alphaChain_mapPosetChain {P : Type*} [PartialOrder P] {φ : ℕ+ → P} {S : Set ℕ+}
    (hφ : StrictMonoOn φ S) (i : ℕ+) (E : Finset ℕ+) (hES : (E : Set ℕ+) ⊆ S) :
    alphaChain i (mapPosetChain hφ E hES) =
      mapPosetChain hφ (alphaFinset i E)
        ((Finset.coe_subset.2 (alphaFinset_subset i E)).trans hES) := by
  have hcard : (mapPosetChain hφ E hES).1.card = E.card := card_mapPosetChain hφ E hES
  by_cases h : (i : ℕ) ≤ E.card
  · have h' : (i : ℕ) ≤ (mapPosetChain hφ E hES).1.card := hcard ▸ h
    apply Subtype.ext
    ext p
    rw [mem_alphaChain_of_le h', chainOrderEmb_mapPosetChain hφ E hES, mem_mapPosetChain_iff,
      mem_mapPosetChain_iff, alphaFinset_of_le h]
    have hcast : Fin.cast hcard
        (⟨(i : ℕ) - 1, Nat.sub_one_lt_of_le i.pos h'⟩ : Fin (mapPosetChain hφ E hES).1.card) =
          ⟨(i : ℕ) - 1, Nat.sub_one_lt_of_le i.pos h⟩ := rfl
    rw [hcast]
    let x₀ : ℕ+ := E.orderEmbOfFin rfl ⟨(i : ℕ) - 1, Nat.sub_one_lt_of_le i.pos h⟩
    have hx₀ : x₀ ∈ E := Finset.orderEmbOfFin_mem E rfl _
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hpne⟩
      exact ⟨x, Finset.mem_erase.2 ⟨fun hxx₀ ↦ hpne (congrArg φ hxx₀), hx⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rcases Finset.mem_erase.1 hx with ⟨hne, hxE⟩
      exact ⟨⟨x, hxE, rfl⟩, fun hφeq ↦ hne (hφ.injOn (hES hxE) (hES hx₀) hφeq)⟩
  · have hgt : E.card < (i : ℕ) := not_le.1 h
    have hgt' : (mapPosetChain hφ E hES).1.card < (i : ℕ) := hcard ▸ hgt
    rw [alphaChain_of_gt hgt']
    apply Subtype.ext
    ext p
    rw [mem_mapPosetChain_iff, mem_mapPosetChain_iff, alphaFinset_of_gt hgt]

/-- An order embedding `e : ℕ+ ↪o P` intertwines `alphaFinset i` with `alphaChain i` on all finite
subsets of `ℕ+`. -/
theorem alphaChain_mapOrderEmbedding {P : Type*} [PartialOrder P] (e : ℕ+ ↪o P) (i : ℕ+)
    (E : Finset ℕ+) :
    alphaChain i (mapPosetChain (e.strictMono.strictMonoOn Set.univ) E (Set.subset_univ _)) =
      mapPosetChain (e.strictMono.strictMonoOn Set.univ) (alphaFinset i E) (Set.subset_univ _) :=
  alphaChain_mapPosetChain _ i E _

private theorem l1_mapDomain_le {α β : Type*} (g : α → β) (d : α →₀ ℝ) :
    ∑ b ∈ (d.mapDomain g).support, |(d.mapDomain g) b| ≤ ∑ a ∈ d.support, |d a| := by
  classical
  have happly (b : β) : (d.mapDomain g) b = ∑ a ∈ d.support with g a = b, d a := by
    change (Finsupp.lapply b : (β →₀ ℝ) →ₗ[ℝ] ℝ) (d.mapDomain g) = _
    rw [Finsupp.mapDomain, Finsupp.sum, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change Finsupp.single (g a) (d a) b = if g a = b then d a else 0
    by_cases h : g a = b <;> simp [h]
  have hsupp : (d.mapDomain g).support ⊆ d.support.image g := fun b hb ↦ by
    by_contra hnot
    refine Finsupp.mem_support_iff.1 hb ?_
    rw [happly b]
    exact Finset.sum_eq_zero fun a ha ↦ absurd (Finset.mem_image.2
      ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2⟩) hnot
  calc ∑ b ∈ (d.mapDomain g).support, |(d.mapDomain g) b|
      ≤ ∑ b ∈ d.support.image g, |(d.mapDomain g) b| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsupp fun _ _ _ ↦ abs_nonneg _
    _ ≤ ∑ b ∈ d.support.image g, ∑ a ∈ d.support with g a = b, |d a| :=
        Finset.sum_le_sum fun b _ ↦ by rw [happly b]; exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a ∈ d.support, |d a| :=
        Finset.sum_fiberwise_of_maps_to (fun a ha ↦ Finset.mem_image_of_mem g ha) _

private theorem mapDomain_prob_props {α β : Type*} {μ₀ : α →₀ ℝ} (h0 : 0 ≤ μ₀)
    (h1 : μ₀.sum (fun _ w ↦ w) = 1) (Φ : α → β) :
    0 ≤ μ₀.mapDomain Φ ∧ (μ₀.mapDomain Φ).sum (fun _ w ↦ w) = 1 ∧
      ∀ b ∈ (μ₀.mapDomain Φ).support, ∃ a ∈ μ₀.support, Φ a = b := by
  classical
  refine ⟨fun b ↦ ?_, ?_, fun b hb ↦ ?_⟩
  · change 0 ≤ (Finsupp.lapply b : (β →₀ ℝ) →ₗ[ℝ] ℝ) (μ₀.mapDomain Φ)
    rw [Finsupp.mapDomain, Finsupp.sum, map_sum]
    refine Finset.sum_nonneg fun a _ ↦ ?_
    change 0 ≤ Finsupp.single (Φ a) (μ₀ a) b
    by_cases hab : Φ a = b
    · subst hab; simpa using h0 a
    · simp [hab]
  · rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    exact h1
  · by_contra hno
    push Not at hno
    refine Finsupp.mem_support_iff.1 hb ?_
    change (Finsupp.lapply b : (β →₀ ℝ) →ₗ[ℝ] ℝ) (μ₀.mapDomain Φ) = 0
    rw [Finsupp.mapDomain, Finsupp.sum, map_sum]
    exact Finset.sum_eq_zero fun a ha ↦ Finsupp.single_eq_of_ne fun h : b = Φ a ↦ hno a ha h.symm

private theorem mapDomain_tv_lt {α β : Type*} {μ₀ : α →₀ ℝ}
    (h1 : μ₀.sum (fun _ w ↦ w) = 1) (Φ : α → β) {stepA : α → α} {stepB : β → β}
    (hcomm : ∀ a ∈ μ₀.support, stepB (Φ a) = Φ (stepA a)) {ε : ℝ}
    (htv : (1 / 2 : ℝ) * ∑ F ∈ (μ₀.mapDomain stepA - μ₀).support,
      |(μ₀.mapDomain stepA - μ₀) F| < ε) :
    (1 / 2 : ℝ) * ∑ D ∈ ((μ₀.mapDomain Φ).mapDomain stepB - μ₀.mapDomain Φ).support,
        |((μ₀.mapDomain Φ).mapDomain stepB - μ₀.mapDomain Φ) D| < ε ∧
      ∀ (S : Set β) [DecidablePred (· ∈ S)],
        |(∑ D ∈ (μ₀.mapDomain Φ).support, if stepB D ∈ S then (μ₀.mapDomain Φ) D else 0) -
          (∑ D ∈ (μ₀.mapDomain Φ).support, if D ∈ S then (μ₀.mapDomain Φ) D else 0)| < ε := by
  let μ : β →₀ ℝ := μ₀.mapDomain Φ
  have hpush : μ.mapDomain stepB = (μ₀.mapDomain stepA).mapDomain Φ := by
    change (μ₀.mapDomain Φ).mapDomain stepB = (μ₀.mapDomain stepA).mapDomain Φ
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    exact Finsupp.mapDomain_congr hcomm
  have hsub : μ.mapDomain stepB - μ = (μ₀.mapDomain stepA - μ₀).mapDomain Φ := by
    rw [hpush, ← Finsupp.mapDomain_sub]
  have htv' : (1 / 2 : ℝ) * ∑ D ∈ (μ.mapDomain stepB - μ).support,
      |(μ.mapDomain stepB - μ) D| < ε := by
    rw [hsub]
    have hl1 := l1_mapDomain_le Φ (μ₀.mapDomain stepA - μ₀)
    linarith
  refine ⟨htv', fun S _ ↦ ?_⟩
  have hμsum : μ.sum (fun _ w ↦ w) = 1 := by
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    exact h1
  have hmapsum : (μ.mapDomain stepB).sum (fun _ w ↦ w) = 1 := by
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    exact hμsum
  let d : β →₀ ℝ := μ.mapDomain stepB - μ
  have hd0 : d.sum (fun _ w ↦ w) = 0 := by
    rw [Finsupp.sum_sub_index (fun _ _ _ ↦ rfl), hmapsum, hμsum, sub_self]
  have hev : (∑ D ∈ μ.support, if stepB D ∈ S then μ D else 0) -
      (∑ D ∈ μ.support, if D ∈ S then μ D else 0) =
        d.sum (fun D w ↦ if D ∈ S then w else 0) := by
    have hsum_push : (μ.mapDomain stepB).sum (fun D w ↦ if D ∈ S then w else 0) =
        ∑ D ∈ μ.support, if stepB D ∈ S then μ D else 0 := by
      rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> ring)]
      rfl
    rw [Finsupp.sum_sub_index (fun _ _ _ ↦ by split_ifs <;> ring), hsum_push]
    rfl
  rw [hev]
  exact (abs_finsupp_ite_le_half_l1 d hd0 S).trans_lt htv'

/-- Existence of deletion-tolerant random finite chains in any partially ordered set `P` containing
finite chains of arbitrary length: for every `k ≥ 2` and every `ε > 0`, there exists a finitely
supported probability distribution `μ : PosetChain P →₀ ℝ` supported on finite chains of
cardinality at least `k` such that for all `1 ≤ i ≤ k`, `μ.mapDomain (alphaChain i)` is within `ε`
of `μ` in total variation distance. -/
theorem exists_deletion_tolerant_chain_prob {P : Type*} [PartialOrder P]
    (hchains : ∀ n : ℕ, ∃ C : Finset P, IsChain (· ≤ ·) (C : Set P) ∧ n ≤ C.card)
    {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : PosetChain P →₀ ℝ,
      0 ≤ μ ∧ μ.sum (fun _ w ↦ w) = 1 ∧ (∀ C ∈ μ.support, k ≤ C.1.card) ∧
      ∀ i : ℕ+, (i : ℕ) ≤ k →
        (1 / 2 : ℝ) * ∑ D ∈ (μ.mapDomain (alphaChain i) - μ).support,
            |(μ.mapDomain (alphaChain i) - μ) D| < ε ∧
          ∀ (S : Set (PosetChain P)) [DecidablePred (· ∈ S)],
            |(∑ D ∈ μ.support, if alphaChain i D ∈ S then μ D else 0) -
              (∑ D ∈ μ.support, if D ∈ S then μ D else 0)| < ε := by
  classical
  obtain ⟨μ₀, hμ₀0, hμ₀1, hμ₀card, hμ₀tv⟩ := exists_deletion_tolerant_finset_prob hk hε
  let N : ℕ := μ₀.support.sup fun E ↦ E.sup PNat.val
  let S₀ : Set ℕ+ := {x : ℕ+ | (x : ℕ) ≤ N}
  obtain ⟨C₀, hC₀, hN⟩ := hchains (max N 1)
  have hNle : N ≤ C₀.card := (le_max_left N 1).trans hN
  have h1le : 1 ≤ C₀.card := (le_max_right N 1).trans hN
  let φ : ℕ+ → P := fun x ↦
    if hx : (x : ℕ) ≤ N then
      chainOrderEmb ⟨C₀, hC₀⟩ ⟨(x : ℕ) - 1, (Nat.sub_one_lt_of_le x.pos hx).trans_le hNle⟩
    else
      chainOrderEmb ⟨C₀, hC₀⟩ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one h1le⟩
  have hφ : StrictMonoOn φ S₀ := fun x hx y hy hxy ↦ by
    have hxN : (x : ℕ) ≤ N := hx
    have hyN : (y : ℕ) ≤ N := hy
    dsimp [φ]
    simp only [hxN, hyN, ↓reduceDIte]
    refine (chainOrderEmb ⟨C₀, hC₀⟩).strictMono ?_
    change (x : ℕ) - 1 < (y : ℕ) - 1
    have hlt : (x : ℕ) < (y : ℕ) := hxy
    have hxpos : 1 ≤ (x : ℕ) := x.pos
    omega
  let Φ : Finset ℕ+ → PosetChain P := fun E ↦
    if hES : (E : Set ℕ+) ⊆ S₀ then mapPosetChain hφ E hES
    else ⟨∅, Set.Subsingleton.isChain (by simp)⟩
  have hsupp_sub (E : Finset ℕ+) (hE : E ∈ μ₀.support) : (E : Set ℕ+) ⊆ S₀ := fun x hx ↦ by
    have hxE : x ∈ E := Finset.mem_coe.1 hx
    change PNat.val x ≤ N
    exact (Finset.le_sup (f := PNat.val) hxE).trans
      (Finset.le_sup (f := fun F : Finset ℕ+ ↦ F.sup PNat.val) hE)
  obtain ⟨h0, h1, hmem⟩ := mapDomain_prob_props hμ₀0 hμ₀1 Φ
  refine ⟨μ₀.mapDomain Φ, h0, h1, fun C hC ↦ ?_, fun i hik ↦ ?_⟩
  · obtain ⟨E, hE, rfl⟩ := hmem C hC
    have hES := hsupp_sub E hE
    dsimp [Φ]
    simp only [hES, ↓reduceDIte, card_mapPosetChain]
    exact hμ₀card E hE
  · refine mapDomain_tv_lt hμ₀1 Φ (fun E hE ↦ ?_) (hμ₀tv i hik).1
    have hES := hsupp_sub E hE
    have hES' : ((alphaFinset i E : Finset ℕ+) : Set ℕ+) ⊆ S₀ :=
      (Finset.coe_subset.2 (alphaFinset_subset i E)).trans hES
    dsimp [Φ]
    simp only [hES, hES', ↓reduceDIte]
    exact alphaChain_mapPosetChain hφ i E hES

/-- Deletion operation on `Finset L` in any linearly ordered set `L`, deleting the `i`-th smallest
element when `(i : ℕ) ≤ E.card` and leaving `E` unchanged otherwise. -/
noncomputable def alphaLinearFinset {L : Type*} [LinearOrder L] (i : ℕ+) (E : Finset L) :
    Finset L :=
  (alphaChain i ⟨E, fun _ _ _ _ _ ↦ le_total _ _⟩).1

/-- Unapplied definitional equation for `alphaLinearFinset` via `Finset.orderEmbOfFin`. -/
theorem alphaLinearFinset_def {L : Type*} [LinearOrder L] (i : ℕ+) :
    alphaLinearFinset i = fun E : Finset L ↦
      if h : (i : ℕ) ≤ E.card then
        E.erase (E.orderEmbOfFin rfl ⟨(i : ℕ) - 1, Nat.sub_one_lt_of_le i.pos h⟩)
      else E := by
  funext E
  let C : PosetChain L := ⟨E, fun _ _ _ _ _ ↦ le_total _ _⟩
  by_cases h : (i : ℕ) ≤ E.card
  · simp only [h, ↓reduceDIte]
    have hord : (E.orderEmbOfFin rfl : Fin E.card → L) = chainOrderEmb C :=
      chainOrderEmb_unique C (fun j ↦ Finset.orderEmbOfFin_mem E rfl j)
        (E.orderEmbOfFin rfl).strictMono
    change (alphaChain i C).1 = _
    rw [val_alphaChain_of_le h, ← congrFun hord ⟨(i : ℕ) - 1, Nat.sub_one_lt_of_le i.pos h⟩]
  · have hgt : E.card < (i : ℕ) := not_le.1 h
    simp only [h, ↓reduceDIte]
    exact congrArg Subtype.val (alphaChain_of_gt (C := C) hgt)

/-- Formula for `alphaLinearFinset i E` when `(i : ℕ) ≤ E.card`. -/
theorem alphaLinearFinset_of_le {L : Type*} [LinearOrder L] {i : ℕ+} {E : Finset L}
    (h : (i : ℕ) ≤ E.card) :
    alphaLinearFinset i E =
      E.erase (E.orderEmbOfFin rfl ⟨(i : ℕ) - 1, Nat.sub_one_lt_of_le i.pos h⟩) := by
  rw [alphaLinearFinset_def]
  simp only [h, ↓reduceDIte]

/-- Formula for `alphaLinearFinset i E` when `E.card < (i : ℕ)`. -/
theorem alphaLinearFinset_of_gt {L : Type*} [LinearOrder L] {i : ℕ+} {E : Finset L}
    (h : E.card < (i : ℕ)) : alphaLinearFinset i E = E := by
  rw [alphaLinearFinset_def]
  simp only [not_le.2 h, ↓reduceDIte]

/-- On `ℕ+`, `alphaLinearFinset` agrees with `alphaFinset`. -/
@[simp, grind =] theorem alphaLinearFinset_pnat (i : ℕ+) (E : Finset ℕ+) :
    alphaLinearFinset i E = alphaFinset i E := by
  by_cases h : (i : ℕ) ≤ E.card
  · rw [alphaLinearFinset_of_le h, alphaFinset_of_le h]
    ext x
    simp
  · rw [alphaLinearFinset_of_gt (not_le.1 h), alphaFinset_of_gt (not_le.1 h)]

/-- Existence of deletion-tolerant random finite sets in any infinite linearly ordered set `L`: for
every `k ≥ 2` and every `ε > 0`, there exists a finitely supported probability distribution
`μ : Finset L →₀ ℝ` supported on finite sets of cardinality at least `k` such that for all
`1 ≤ i ≤ k`, `μ.mapDomain (alphaLinearFinset i)` is within `ε` of `μ` in total variation
distance. -/
theorem exists_deletion_tolerant_linearOrder_prob {L : Type*} [LinearOrder L] [Infinite L]
    {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : Finset L →₀ ℝ,
      0 ≤ μ ∧ μ.sum (fun _ w ↦ w) = 1 ∧ (∀ E ∈ μ.support, k ≤ E.card) ∧
      ∀ i : ℕ+, (i : ℕ) ≤ k →
        (1 / 2 : ℝ) * ∑ F ∈ (μ.mapDomain (alphaLinearFinset i) - μ).support,
            |(μ.mapDomain (alphaLinearFinset i) - μ) F| < ε ∧
          ∀ (S : Set (Finset L)) [DecidablePred (· ∈ S)],
            |(∑ F ∈ μ.support, if alphaLinearFinset i F ∈ S then μ F else 0) -
              (∑ F ∈ μ.support, if F ∈ S then μ F else 0)| < ε := by
  have hchains : ∀ n : ℕ, ∃ C : Finset L, IsChain (· ≤ ·) (C : Set L) ∧ n ≤ C.card := fun n ↦ by
    obtain ⟨C, hC⟩ := Infinite.exists_subset_card_eq L n
    exact ⟨C, fun _ _ _ _ _ ↦ le_total _ _, hC.ge⟩
  obtain ⟨μ₀, hμ₀0, hμ₀1, hμ₀card, hμ₀tv⟩ := exists_deletion_tolerant_chain_prob hchains hk hε
  obtain ⟨h0, h1, hmem⟩ := mapDomain_prob_props hμ₀0 hμ₀1 (Subtype.val : PosetChain L → Finset L)
  refine ⟨μ₀.mapDomain Subtype.val, h0, h1, fun E hE ↦ ?_, fun i hik ↦ ?_⟩
  · obtain ⟨C, hC, rfl⟩ := hmem E hE
    exact hμ₀card C hC
  · refine mapDomain_tv_lt hμ₀1 Subtype.val (fun C _ ↦ ?_) (hμ₀tv i hik).1
    rfl

end Papers.arxiv_2505_21484
