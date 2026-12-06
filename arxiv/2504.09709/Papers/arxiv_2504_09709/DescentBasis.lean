module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, Ekaterina A. Vassilieva, "A
   permutation based approach to the $q$-deformation of the Dynkin Operator", arXiv:2504.09709,
   https://arxiv.org/abs/2504.09709v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DualEquivalence.Quasisymmetric
public import PaperLib.Combinatorics.Enumerative.DescentAlgebra
public import Mathlib.Combinatorics.Enumerative.Composition
public import PaperLib.Combinatorics.Derangements.Excedance
public import TauCeti.GroupTheory.Perm.Coxeter
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Fin.Embedding
public import Mathlib.LinearAlgebra.Span.Basic
import Papers.arxiv_2504_09709.Compositions

/-!
# Permutation Descent Sets, Block Decompositions, and Bases of the Descent Algebra

This module formalizes the permutation descent set `\mathrm{Des}(\pi)` and the two elementary
bases `(\mathbf{D}_I)` and `(\mathbf{B}_I)` of Solomon's descent algebra `\Sigma_n \subseteq k S_n`
from Grinberg and Vassilieva (`arXiv:2504.09709`, Section 1.2) directly on canonical shared
carriers (`Equiv.Perm.descentSet`, `TauCeti.permCoxeterSystem`, `Composition n`,
`DescentAlgebra.bElemSet`, and `DescentAlgebra.bElem`), proving all results under standard Lean
axioms.

## Main declarations

- **Permutation descent set**: `permDescentSet`, `permDescentSet_def`, `mem_permDescentSet_iff`,
  `mem_permDescentSet_iff_castSucc`, `mem_permDescentSet_iff_isRightDescent`,
  `permDescentSet_one`, `permDescentSet_eq_empty_iff`, `exists_perm_permDescentSet_eq`,
  `permDescentSet_map_castLE_eq_descentSet`.
- **Block decomposition**: `blockIdx`, `blockIdx_apply`, `blockIdx_monotone`, `blockIdx_eq_iff`,
  `blockIdx_lt_length`, `permDescentSet_subset_iff_strictMono_on_blocks`,
  `card_filter_blockIdx_eq`.
- **Canonical composition correspondence & bases**: `compSet_eq_map_compositionAsSetEquiv`,
  `toComp`, `compSet_toComp`, `toComp_blocks`, `toComp_length`, `toComp_blocksFun`, `basisD`,
  `basisB`, `basisD_def`, `basisB_def`, `basisB_eq_bElem`, `basisB_eq_bElemSet`,
  `range_basisB_eq_range_bElem`, `coeff_basisD`, `coeff_basisB`, `basisB_empty`,
  `basisB_eq_sum_basisD`, `basisD_eq_sum_basisB`, `linearIndependent_basisD`,
  `span_basisB_eq_span_basisD`, `linearIndependent_basisB`, `mem_span_basisD_iff_coeff_eq`.

## Source correspondence

Compiled source `20241107GrinbergVassilieva.tex`
(`arXiv:2504.09709`):
- Section 1.2 (lines 193–202, `equation.bidj`): `permDescentSet`, `toComp`, `basisD`, `basisB`,
  `basisB_eq_bElem`, `basisB_eq_bElemSet`, `range_basisB_eq_range_bElem`,
  `basisB_eq_sum_basisD`, `basisD_eq_sum_basisB`, `linearIndependent_basisD`,
  `span_basisB_eq_span_basisD`, `linearIndependent_basisB`, `mem_span_basisD_iff_coeff_eq`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2504_09709

open Finset

/-! ### 1. Permutation Descent Sets and Block Indices -/

section DescentSets

/-- The descent set of `σ : Equiv.Perm (Fin n)` viewed in `Fin (n - 1)`: `j ∈ permDescentSet σ`
iff `σ (j + 1) < σ j`. -/
@[nolint defsWithUnderscore]
def permDescentSet {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun j : Fin (n - 1) ↦ (⟨j.1, by omega⟩ : Fin n) ∈ σ.descentSet

/-- Definitional expansion of `permDescentSet`. -/
theorem permDescentSet_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permDescentSet σ =
      Finset.univ.filter fun j : Fin (n - 1) ↦ (⟨j.1, by omega⟩ : Fin n) ∈ σ.descentSet := by
  rw [permDescentSet]

@[simp]
theorem mem_permDescentSet_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {j : Fin (n - 1)} :
    j ∈ permDescentSet σ ↔ σ ⟨j.1 + 1, by omega⟩ < σ ⟨j.1, by omega⟩ := by
  simp only [permDescentSet_def, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by omega, h⟩⟩

/-- Embedding `permDescentSet w : Finset (Fin (n - 1))` into `Fin n` recovers `w.descentSet`. -/
theorem permDescentSet_map_castLE_eq_descentSet {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (permDescentSet w).map (Fin.castLEEmb (Nat.sub_le n 1)) = w.descentSet := by
  ext x
  simp only [Finset.mem_map, mem_permDescentSet_iff, Equiv.Perm.mem_descentSet_iff,
    Equiv.Perm.isDescentAt_iff, Fin.coe_castLEEmb]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨Nat.add_lt_of_lt_sub j.isLt, hj⟩
  · rintro ⟨hxn, hlt⟩
    exact ⟨⟨x.1, Nat.lt_sub_of_add_lt hxn⟩, hlt, Fin.ext rfl⟩

/-- On `Fin (n + 1)`, `j ∈ permDescentSet σ` holds iff `σ j.succ < σ j.castSucc`. -/
theorem mem_permDescentSet_iff_castSucc {n : ℕ} {σ : Equiv.Perm (Fin (n + 1))} {j : Fin n} :
    j ∈ permDescentSet σ ↔ σ j.succ < σ j.castSucc := by
  rw [mem_permDescentSet_iff]; rfl

/-- Bridge between `permDescentSet` and right descents in `TauCeti.permCoxeterSystem n`. -/
theorem mem_permDescentSet_iff_isRightDescent {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {j : Fin (n - 1)} :
    j ∈ permDescentSet σ ↔ (TauCeti.permCoxeterSystem n).IsRightDescent σ j := by
  rw [mem_permDescentSet_iff, TauCeti.isRightDescent_permCoxeterSystem_iff]
  have h1 : (⟨j.1 + 1, by omega⟩ : Fin n) = TauCeti.BraidGroup.strandSucc j :=
    Fin.ext (TauCeti.BraidGroup.val_strandSucc j).symm
  have h0 : (⟨j.1, by omega⟩ : Fin n) = TauCeti.BraidGroup.strand j :=
    Fin.ext (TauCeti.BraidGroup.val_strand j).symm
  rw [h1, h0]

@[simp]
theorem permDescentSet_one {n : ℕ} : permDescentSet (1 : Equiv.Perm (Fin n)) = ∅ := by
  ext j
  simp only [mem_permDescentSet_iff, Equiv.Perm.one_apply, Finset.notMem_empty, iff_false, not_lt]
  exact Fin.le_def.mpr (Nat.le_succ _)

private theorem lt_of_step_lt {n : ℕ} (f : Fin n → Fin n) (a b : ℕ) (hb : b < n) (hab : a < b)
    (hstep : ∀ i : ℕ, (hi : i + 1 < n) → a ≤ i → i < b →
      f ⟨i, by omega⟩ < f ⟨i + 1, hi⟩) :
    f ⟨a, by omega⟩ < f ⟨b, hb⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction d with
  | zero => exact hstep a hb le_rfl (Nat.lt_succ_self a)
  | succ d ih =>
      exact lt_trans (ih (by omega) (by omega) fun i hi hai hib ↦ hstep i hi hai (by omega))
        (hstep (a + d + 1) hb (by omega) (by omega))

private theorem le_apply_of_strictMono {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f)
    (x : Fin n) : x ≤ f x := by
  rcases x with ⟨k, hk⟩
  induction k with
  | zero => exact Fin.le_def.mpr (Nat.zero_le _)
  | succ k ih =>
      have hlt : f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩ := hf (Fin.lt_def.mpr (Nat.lt_succ_self k))
      have hle : (⟨k, by omega⟩ : Fin n) ≤ f ⟨k, by omega⟩ := ih (by omega)
      exact Fin.le_def.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt (Fin.le_def.mp hle)
        (Fin.lt_def.mp hlt)))

/-- A permutation on `Fin n` has empty descent set if and only if it is the identity. -/
theorem permDescentSet_eq_empty_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    permDescentSet σ = ∅ ↔ σ = 1 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact permDescentSet_one⟩
  have hstrict : StrictMono σ := by
    intro a b hab
    refine lt_of_step_lt σ a.1 b.1 b.isLt hab fun i hi _ _ ↦ ?_
    have hj : (⟨i, by omega⟩ : Fin (n - 1)) ∉ permDescentSet σ := by
      rw [h]; exact Finset.notMem_empty _
    rw [mem_permDescentSet_iff, not_lt] at hj
    exact lt_of_le_of_ne hj (σ.injective.ne (Fin.ne_of_lt (Fin.lt_def.mpr (Nat.lt_succ_self i))))
  have hstrictInv : StrictMono (σ⁻¹ : Equiv.Perm (Fin n)) := by
    intro a b hab
    by_contra hle
    have hge : σ (σ⁻¹ b) ≤ σ (σ⁻¹ a) := hstrict.monotone (not_lt.mp hle)
    simp only [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at hge
    exact (not_le.mpr hab) hge
  apply Equiv.Perm.ext
  intro x
  have h1 : x ≤ σ x := le_apply_of_strictMono hstrict x
  have h2 : σ x ≤ σ⁻¹ (σ x) := le_apply_of_strictMono hstrictInv (σ x)
  simp only [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at h2
  exact le_antisymm h2 h1

/-- The block index of `x : Fin n` relative to `I ⊆ [n - 1]`, counting cuts in `I` strictly below
`x`. -/
@[nolint defsWithUnderscore]
def blockIdx {n : ℕ} (I : Finset (Fin (n - 1))) (x : Fin n) : ℕ :=
  (I.filter fun j : Fin (n - 1) ↦ j.1 < x.1).card

@[simp]
theorem blockIdx_apply {n : ℕ} (I : Finset (Fin (n - 1))) (x : Fin n) :
    blockIdx I x = (I.filter fun j : Fin (n - 1) ↦ j.1 < x.1).card := by
  rw [blockIdx]

/-- `blockIdx I` is monotone in `x : Fin n`. -/
theorem blockIdx_monotone {n : ℕ} (I : Finset (Fin (n - 1))) : Monotone (blockIdx I) := by
  intro x y hxy
  rw [blockIdx_apply, blockIdx_apply]
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, lt_of_lt_of_le hj.2 (Fin.le_def.mp hxy)⟩

/-- For `x ≤ y`, `blockIdx I x = blockIdx I y` iff no cut `j ∈ I` lies in `[x, y)`. -/
theorem blockIdx_eq_iff {n : ℕ} (I : Finset (Fin (n - 1))) {x y : Fin n} (hxy : x ≤ y) :
    blockIdx I x = blockIdx I y ↔ ∀ j ∈ I, ¬ (x.1 ≤ j.1 ∧ j.1 < y.1) := by
  have hsub : I.filter (fun j : Fin (n - 1) ↦ j.1 < x.1) ⊆
      I.filter (fun j : Fin (n - 1) ↦ j.1 < y.1) := fun j hj ↦ by
    simp only [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, lt_of_lt_of_le hj.2 (Fin.le_def.mp hxy)⟩
  have hcard_eq : (I.filter fun j : Fin (n - 1) ↦ j.1 < x.1).card =
      (I.filter fun j : Fin (n - 1) ↦ j.1 < y.1).card ↔
      I.filter (fun j : Fin (n - 1) ↦ j.1 < x.1) =
        I.filter (fun j : Fin (n - 1) ↦ j.1 < y.1) :=
    ⟨fun h ↦ Finset.eq_of_subset_of_card_le hsub h.ge, congrArg Finset.card⟩
  rw [blockIdx_apply, blockIdx_apply, hcard_eq]
  constructor
  · intro heq j hjI ⟨hxj, hjy⟩
    have hmem : j ∈ I.filter (fun i : Fin (n - 1) ↦ i.1 < y.1) :=
      Finset.mem_filter.mpr ⟨hjI, hjy⟩
    rw [← heq, Finset.mem_filter] at hmem; omega
  · intro hno
    refine Finset.Subset.antisymm hsub fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨hj.1, ?_⟩
    by_contra hge
    exact hno j hj.1 ⟨not_lt.mp hge, hj.2⟩

private theorem blockIdx_succ_eq {n : ℕ} (I : Finset (Fin (n - 1))) (j : Fin (n - 1))
    {x y : Fin n} (hx : x.1 = j.1) (hy : y.1 = j.1 + 1) :
    blockIdx I y = blockIdx I x + if j ∈ I then 1 else 0 := by
  rw [blockIdx_apply, blockIdx_apply, hx, hy]
  split_ifs with hj
  · have hset : I.filter (fun i : Fin (n - 1) ↦ i.1 < j.1 + 1) =
        insert j (I.filter fun i : Fin (n - 1) ↦ i.1 < j.1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_insert]
      refine ⟨fun ⟨hiI, hi⟩ ↦ ?_, ?_⟩
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
        · exact Or.inr ⟨hiI, hlt⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hiI, hi⟩)
        · exact ⟨hj, Nat.lt_succ_self _⟩
        · exact ⟨hiI, Nat.lt_succ_of_lt hi⟩
    rw [hset, Finset.card_insert_of_notMem (by simp)]
  · rw [Nat.add_zero]; congr 1; ext i; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hiI, hi⟩ ↦ ⟨hiI, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) fun heq ↦
      hj (Fin.ext heq ▸ hiI)⟩, fun ⟨hiI, hi⟩ ↦ ⟨hiI, Nat.lt_succ_of_lt hi⟩⟩

private def blockOrderVal {n : ℕ} (f : Fin n → ℕ) (x : Fin n) : ℕ :=
  (Finset.univ.filter fun y : Fin n ↦ f x < f y).card +
    (Finset.univ.filter fun y : Fin n ↦ f y = f x ∧ y < x).card

private theorem blockOrderVal_lt {n : ℕ} (f : Fin n → ℕ) (x : Fin n) :
    blockOrderVal f x < n := by
  let A := Finset.univ.filter fun y : Fin n ↦ f x < f y
  let B := Finset.univ.filter fun y : Fin n ↦ f y = f x ∧ y < x
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun y hA hB ↦ by
    rw [Finset.mem_filter] at hA hB; omega
  have hsub : A ∪ B ⊆ Finset.univ.erase x := fun y hy ↦ by
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ y⟩
    rintro rfl
    rcases Finset.mem_union.mp hy with hA | hB <;>
      (rw [Finset.mem_filter] at *; simp_all)
  have hle : A.card + B.card ≤ (Finset.univ.erase x).card := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin] at hle
  exact lt_of_le_of_lt hle (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt) zero_lt_one)

private theorem blockOrderVal_lt_of_lt {n : ℕ} (f : Fin n → ℕ) {x y : Fin n} (hxy : f x < f y) :
    blockOrderVal f y < blockOrderVal f x := by
  let Ax := Finset.univ.filter fun z : Fin n ↦ f x < f z
  let Ay := Finset.univ.filter fun z : Fin n ↦ f y < f z
  let By := Finset.univ.filter fun z : Fin n ↦ f z = f y ∧ z < y
  have hyB : y ∉ By := by simp [By]
  have hdisj : Disjoint Ay (insert y By) := Finset.disjoint_left.mpr fun z hzA hzC ↦ by
    rw [Finset.mem_filter] at hzA
    rcases Finset.mem_insert.mp hzC with rfl | hzB
    · exact lt_irrefl _ hzA.2
    · rw [Finset.mem_filter] at hzB; omega
  have hsub : Ay ∪ insert y By ⊆ Ax := fun z hz ↦ by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ z, ?_⟩
    rcases Finset.mem_union.mp hz with hzA | hzC
    · rw [Finset.mem_filter] at hzA; exact lt_trans hxy hzA.2
    · rcases Finset.mem_insert.mp hzC with rfl | hzB
      · exact hxy
      · rw [Finset.mem_filter] at hzB; exact hzB.2.1 ▸ hxy
  have hcard : Ay.card + (By.card + 1) ≤ Ax.card := by
    rw [← Finset.card_insert_of_notMem hyB, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  have hle : Ax.card ≤ blockOrderVal f x := Nat.le_add_right _ _
  change Ay.card + By.card < blockOrderVal f x; omega

private theorem blockOrderVal_lt_of_eq {n : ℕ} (f : Fin n → ℕ) {x y : Fin n} (heq : f x = f y)
    (hxy : x < y) : blockOrderVal f x < blockOrderVal f y := by
  let Bx := Finset.univ.filter fun z : Fin n ↦ f z = f x ∧ z < x
  let By := Finset.univ.filter fun z : Fin n ↦ f z = f y ∧ z < y
  have hBss : Bx ⊂ By := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz ↦ ?_, fun hEq ↦ ?_⟩
    · rw [Finset.mem_filter] at hz ⊢
      exact ⟨Finset.mem_univ z, hz.2.1.trans heq, lt_trans hz.2.2 hxy⟩
    · have hx : x ∈ By := Finset.mem_filter.mpr ⟨Finset.mem_univ x, heq, hxy⟩
      rw [← hEq, Finset.mem_filter] at hx; exact lt_irrefl _ hx.2.2
  change (Finset.univ.filter fun z : Fin n ↦ f x < f z).card + Bx.card <
    (Finset.univ.filter fun z : Fin n ↦ f y < f z).card + By.card
  rw [heq]; exact Nat.add_lt_add_left (Finset.card_lt_card hBss) _

private noncomputable def blockPerm {n : ℕ} (f : Fin n → ℕ) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun x ↦ ⟨blockOrderVal f x, blockOrderVal_lt f x⟩) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y h ↦ ?_, rfl⟩
    by_contra hne
    have hval : blockOrderVal f x = blockOrderVal f y := congrArg Fin.val h
    rcases lt_trichotomy (f x) (f y) with hlt | heq | hgt
    · exact absurd hval (blockOrderVal_lt_of_lt f hlt).ne'
    · rcases lt_or_gt_of_ne hne with hxy | hyx
      · exact absurd hval (blockOrderVal_lt_of_eq f heq hxy).ne
      · exact absurd hval.symm (blockOrderVal_lt_of_eq f heq.symm hyx).ne
    · exact absurd hval.symm (blockOrderVal_lt_of_lt f hgt).ne'

/-- Every subset `I ⊆ [n - 1]` is realized as `permDescentSet σ` for some
`σ : Equiv.Perm (Fin n)`. -/
theorem exists_perm_permDescentSet_eq {n : ℕ} (I : Finset (Fin (n - 1))) :
    ∃ σ : Equiv.Perm (Fin n), permDescentSet σ = I := by
  refine ⟨blockPerm (blockIdx I), ?_⟩
  ext j
  rw [mem_permDescentSet_iff, Fin.lt_def]
  let x : Fin n := ⟨j.1, by omega⟩
  let y : Fin n := ⟨j.1 + 1, by omega⟩
  have hstep := blockIdx_succ_eq I j (x := x) (y := y) rfl rfl
  have hxy : x < y := Fin.lt_def.mpr (Nat.lt_succ_self _)
  change blockOrderVal (blockIdx I) y < blockOrderVal (blockIdx I) x ↔ j ∈ I
  split_ifs at hstep with hj
  · exact iff_of_true (blockOrderVal_lt_of_lt (blockIdx I) (by omega)) hj
  · rw [Nat.add_zero] at hstep
    exact iff_of_false (not_lt_of_gt (blockOrderVal_lt_of_eq (blockIdx I) hstep.symm hxy)) hj

end DescentSets

/-! ### 2. Block Decomposition Characterization -/

section BlockDecomposition

/-- The block index of every `x : Fin n` is strictly less than `(descentSetToComp n I).length`. -/
theorem blockIdx_lt_length {n : ℕ} (I : Finset (Fin (n - 1))) (x : Fin n) :
    blockIdx I x < (DualEquivalence.descentSetToComp n I).length := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
  rw [blockIdx_apply, length_descentSetToComp hn I]
  exact Nat.lt_succ_of_le (Finset.card_filter_le _ _)

/-- `permDescentSet σ ⊆ I` holds iff `σ` is strictly increasing on each block of `I`. -/
theorem permDescentSet_subset_iff_strictMono_on_blocks {n : ℕ} (I : Finset (Fin (n - 1)))
    (σ : Equiv.Perm (Fin n)) :
    permDescentSet σ ⊆ I ↔
      ∀ x y : Fin n, x < y → blockIdx I x = blockIdx I y → σ x < σ y := by
  constructor
  · intro hsub x y hxy hblk
    have hno := (blockIdx_eq_iff I hxy.le).mp hblk
    refine lt_of_step_lt σ x.1 y.1 y.isLt hxy fun i hi hai hib ↦ ?_
    let j : Fin (n - 1) := ⟨i, by omega⟩
    have hjnot : j ∉ permDescentSet σ := fun hj ↦ hno j (hsub hj) ⟨hai, hib⟩
    rw [mem_permDescentSet_iff, not_lt] at hjnot
    exact lt_of_le_of_ne hjnot
      (σ.injective.ne (Fin.ne_of_lt (Fin.lt_def.mpr (Nat.lt_succ_self i))))
  · intro hmono j hj
    by_contra hjI
    let x : Fin n := ⟨j.1, by omega⟩
    let y : Fin n := ⟨j.1 + 1, by omega⟩
    have hs := blockIdx_succ_eq I j (x := x) (y := y) rfl rfl
    rw [ite_eq_right hjI, Nat.add_zero] at hs
    have hlt := hmono x y (Fin.lt_def.mpr (Nat.lt_succ_self _)) hs.symm
    rw [mem_permDescentSet_iff] at hj
    exact not_lt_of_gt hlt hj

private theorem compWeight_take_le (α : List ℕ+) (k : ℕ) :
    NSym.compWeight (α.take k) ≤ NSym.compWeight α := by
  have h := congrArg NSym.compWeight (List.take_append_drop k α)
  rw [NSym.compWeight_append] at h; omega

private theorem list_take_succ_of_lt {α : Type*} :
    ∀ (l : List α) (r : ℕ) (hr : r < l.length), l.take (r + 1) = l.take r ++ [l[r]]
  | [], _, hr => by simp at hr
  | _ :: _, 0, _ => rfl
  | a :: t, r + 1, hr => by
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      exact congrArg (a :: ·) (list_take_succ_of_lt t r (Nat.lt_of_succ_lt_succ hr))

/-- The cardinality of the `r`-th block `{x : Fin n | blockIdx I x = r}` equals the `r`-th part of
`DualEquivalence.descentSetToComp n I`. -/
theorem card_filter_blockIdx_eq {n : ℕ} (I : Finset (Fin (n - 1))) (r : ℕ)
    (hr : r < (DualEquivalence.descentSetToComp n I).length) :
    (Finset.univ.filter fun x : Fin n ↦ blockIdx I x = r).card =
      (DualEquivalence.descentSetToComp n I)[r] := by
  set α := DualEquivalence.descentSetToComp n I
  have hw_succ : NSym.compWeight (α.take (r + 1)) = NSym.compWeight (α.take r) + α[r] := by
    rw [list_take_succ_of_lt α r hr, NSym.compWeight_append, NSym.compWeight_singleton]
  have hw_le : NSym.compWeight (α.take (r + 1)) ≤ n :=
    (compWeight_take_le α (r + 1)).trans_eq (DualEquivalence.compWeight_descentSetToComp n I)
  have hiff : ∀ x : Fin n, blockIdx I x = r ↔
      NSym.compWeight (α.take r) ≤ x.1 ∧ x.1 < NSym.compWeight (α.take (r + 1)) := by
    intro x
    have hlt_iff : ∀ k : ℕ, x.1 + 1 ≤ NSym.compWeight (α.take k) ↔ blockIdx I x < k := fun k ↦ by
      rw [DualEquivalence.le_compWeight_take_descentSetToComp_iff I k (x.1 + 1) x.isLt]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or, blockIdx_apply]
      have hfilt : (I.filter fun j : Fin (n - 1) ↦ j.1 + 1 < x.1 + 1) =
          I.filter fun j : Fin (n - 1) ↦ j.1 < x.1 := by ext j; simp
      rw [hfilt]
    have h1 := hlt_iff r; have h2 := hlt_iff (r + 1); omega
  refine (Finset.card_bij
    (t := Finset.Ico (NSym.compWeight (α.take r)) (NSym.compWeight (α.take (r + 1))))
    (fun x _ ↦ x.1)
    (fun x hx ↦ Finset.mem_Ico.mpr ((hiff x).mp (Finset.mem_filter.mp hx).2))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ?_)).trans ?_
  · rw [Finset.mem_Ico] at hm
    have hm_lt : m < n := lt_of_lt_of_le hm.2 hw_le
    exact ⟨⟨m, hm_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff ⟨m, hm_lt⟩).mpr hm⟩, rfl⟩
  · rw [Nat.card_Ico, hw_succ, Nat.add_sub_cancel_left]

end BlockDecomposition

/-! ### 3. Descent Basis `D_I`, Subset Basis `B_I`, and Equation (1) -/

section Bases

/-- The internal right-endpoint set `DescentAlgebra.compSet α` equals the embedded finset
`compositionAsSetEquiv n α.toCompositionAsSet`. -/
theorem compSet_eq_map_compositionAsSetEquiv {n : ℕ} (α : Composition n) :
    DescentAlgebra.compSet α =
      (compositionAsSetEquiv n α.toCompositionAsSet).map (Fin.castLEEmb (Nat.sub_le n 1)) := by
  ext x
  simp only [DescentAlgebra.mem_compSet_iff, mem_map, Fin.coe_castLEEmb]
  constructor
  · rintro ⟨hxn, hx⟩
    refine ⟨⟨x.1, Nat.lt_sub_of_add_lt hxn⟩, ?_, Fin.ext rfl⟩
    simp only [compositionAsSetEquiv, Equiv.coe_fn_mk, Set.toFinset_ofPred, mem_filter, mem_univ,
      true_and]
    rw [Composition.toCompositionAsSet_boundaries]
    simpa [Nat.add_comm 1 x.1] using hx
  · rintro ⟨j, hj, rfl⟩
    simp only [compositionAsSetEquiv, Equiv.coe_fn_mk, Set.toFinset_ofPred, mem_filter, mem_univ,
      true_and] at hj
    rw [Composition.toCompositionAsSet_boundaries] at hj
    refine ⟨Nat.add_lt_of_lt_sub j.isLt, ?_⟩
    simpa [Nat.add_comm 1 j.1] using hj

/-- Canonical equivalence between descent subsets `I ⊆ Fin (n - 1)` and `Composition n`. -/
@[nolint defsWithUnderscore]
noncomputable def toComp (n : ℕ) : Finset (Fin (n - 1)) ≃ Composition n :=
  (compositionAsSetEquiv n).symm.trans (compositionEquiv n).symm

/-- The cut-point set `DescentAlgebra.compSet (toComp n I)` equals the embedded subset `I`. -/
theorem compSet_toComp (n : ℕ) (I : Finset (Fin (n - 1))) :
    DescentAlgebra.compSet (toComp n I) = I.map (Fin.castLEEmb (Nat.sub_le n 1)) := by
  rw [compSet_eq_map_compositionAsSetEquiv, toComp, Equiv.trans_apply]
  have hcast : ((compositionEquiv n).symm ((compositionAsSetEquiv n).symm I)).toCompositionAsSet =
      (compositionAsSetEquiv n).symm I :=
    (compositionEquiv n).apply_symm_apply ((compositionAsSetEquiv n).symm I)
  rw [hcast, (compositionAsSetEquiv n).apply_symm_apply]

private theorem sum_map_val_eq_compWeight :
    ∀ l : List ℕ+, (l.map PNat.val).sum = NSym.compWeight l
  | [] => rfl
  | a :: t => by simp [NSym.compWeight_cons, sum_map_val_eq_compWeight t]

/-- `toComp n D` has block list `(DualEquivalence.descentSetToComp n D).map PNat.val`. -/
theorem toComp_blocks (n : ℕ) (D : Finset (Fin (n - 1))) :
    (toComp n D).blocks = (DualEquivalence.descentSetToComp n D).map PNat.val := by
  let α := DualEquivalence.descentSetToComp n D
  have hw : NSym.compWeight α = n := DualEquivalence.compWeight_descentSetToComp n D
  let cD : Composition n :=
    { blocks := α.map PNat.val
      blocks_pos := fun {i} hi ↦ by
        rcases List.mem_map.mp hi with ⟨b, _, rfl⟩
        exact b.pos
      blocks_sum := (sum_map_val_eq_compWeight α).trans hw }
  have hset : compositionAsSetEquiv n cD.toCompositionAsSet = D := by
    ext j
    simp only [compositionAsSetEquiv, Equiv.coe_fn_mk, Set.toFinset_ofPred, mem_filter, mem_univ,
      true_and]
    rw [CompositionAsSet.mem_boundaries_iff_exists_blocks_sum_take_eq,
      Composition.toCompositionAsSet_blocks, cD.toCompositionAsSet.card_boundaries_eq_succ_length,
      Composition.toCompositionAsSet_length]
    change (∃ i < cD.length + 1, ((α.map PNat.val).take i).sum = 1 + j.1) ↔ j ∈ D
    simp_rw [← List.map_take, sum_map_val_eq_compWeight]
    rw [mem_iff_exists_compWeight_take]
    constructor
    · rintro ⟨i, _, hi⟩
      change NSym.compWeight ((DualEquivalence.descentSetToComp n D).take i) = 1 + j.1 at hi
      exact ⟨i, by omega⟩
    · rintro ⟨k, hk⟩
      change NSym.compWeight (α.take k) = j.1 + 1 at hk
      have hklt : k < α.length := by
        by_contra hge
        rw [List.take_of_length_le (not_lt.mp hge), hw] at hk
        have := j.isLt
        omega
      have hlen : cD.length = α.length := by simp [cD, Composition.length]
      exact ⟨k, by omega, by omega⟩
  have hcD : toComp n D = cD := by
    rw [← hset, toComp, Equiv.trans_apply, (compositionAsSetEquiv n).symm_apply_apply]
    exact (compositionEquiv n).symm_apply_apply cD
  exact congrArg Composition.blocks hcD

/-- `toComp n D` has the same length as `DualEquivalence.descentSetToComp n D`. -/
theorem toComp_length (n : ℕ) (D : Finset (Fin (n - 1))) :
    (toComp n D).length = (DualEquivalence.descentSetToComp n D).length := by
  rw [← Composition.blocks_length, toComp_blocks, List.length_map]

/-- The `i`-th block size of `toComp n D` equals the `i`-th part of
`DualEquivalence.descentSetToComp n D`. -/
theorem toComp_blocksFun (n : ℕ) (D : Finset (Fin (n - 1))) (i : Fin (toComp n D).length) :
    (toComp n D).blocksFun i =
      ((DualEquivalence.descentSetToComp n D)[i.1]'(by
        rw [← toComp_length]; exact i.2) : ℕ) := by
  simp only [Composition.blocksFun, List.get_eq_getElem, toComp_blocks, List.getElem_map]

/-- The descent class basis element `\mathbf{D}_I = \sum_{\mathrm{Des}(\sigma) = I} \sigma` in
`MonoidAlgebra k (Equiv.Perm (Fin n))`. -/
@[nolint defsWithUnderscore]
noncomputable def basisD (k : Type*) [Semiring k] (n : ℕ) (I : Finset (Fin (n - 1))) :
    MonoidAlgebra k (Equiv.Perm (Fin n)) :=
  ∑ σ : Equiv.Perm (Fin n) with permDescentSet σ = I, MonoidAlgebra.single σ 1

/-- The descent subset basis element `\mathbf{B}_I = \sum_{\mathrm{Des}(\sigma) \subseteq I}
\sigma` defined directly via `DescentAlgebra.bElem k (toComp n I)`. -/
@[nolint defsWithUnderscore]
noncomputable def basisB (k : Type*) [Semiring k] (n : ℕ) (I : Finset (Fin (n - 1))) :
    MonoidAlgebra k (Equiv.Perm (Fin n)) :=
  DescentAlgebra.bElem k (toComp n I)

/-- `basisB k n I` equals `DescentAlgebra.bElem k (toComp n I)`. -/
theorem basisB_eq_bElem (k : Type*) [Semiring k] (n : ℕ) (I : Finset (Fin (n - 1))) :
    basisB k n I = DescentAlgebra.bElem k (toComp n I) := by
  rw [basisB]

/-- `basisB k n I` coincides with `DescentAlgebra.bElemSet` on the image of `I` in `Fin n`. -/
theorem basisB_eq_bElemSet (k : Type*) [Semiring k] (n : ℕ) (I : Finset (Fin (n - 1))) :
    basisB k n I =
      DescentAlgebra.bElemSet k (I.map (Fin.castLEEmb (Nat.sub_le n 1))) := by
  rw [basisB_eq_bElem, DescentAlgebra.bElem_def, compSet_toComp]

/-- The ranges of `basisB k n` and `DescentAlgebra.bElem k` coincide in `k S_n`. -/
theorem range_basisB_eq_range_bElem (k : Type*) [Semiring k] (n : ℕ) :
    Set.range (basisB k n) = Set.range (DescentAlgebra.bElem k (n := n)) := by
  rw [show basisB k n = fun I ↦ DescentAlgebra.bElem k (toComp n I) from
    funext (basisB_eq_bElem k n)]
  exact (toComp n).surjective.range_comp (DescentAlgebra.bElem k (n := n))

/-- Definitional expansion of `basisD`. -/
theorem basisD_def (k : Type*) [Semiring k] (n : ℕ) (I : Finset (Fin (n - 1))) :
    basisD k n I =
      ∑ σ : Equiv.Perm (Fin n) with permDescentSet σ = I, MonoidAlgebra.single σ 1 := by
  rw [basisD]

/-- Definitional expansion of `basisB`. -/
theorem basisB_def (k : Type*) [Semiring k] (n : ℕ) (I : Finset (Fin (n - 1))) :
    basisB k n I =
      ∑ σ : Equiv.Perm (Fin n) with permDescentSet σ ⊆ I, MonoidAlgebra.single σ 1 := by
  rw [basisB_eq_bElemSet, DescentAlgebra.bElemSet_def]
  congr 1
  ext σ
  simp only [mem_filter, mem_univ, true_and, ← permDescentSet_map_castLE_eq_descentSet σ]
  exact Finset.map_subset_map

private theorem coeff_sum_single_one {k G : Type*} [Semiring k] [DecidableEq G]
    (S : Finset G) (σ : G) :
    (∑ τ ∈ S, MonoidAlgebra.single τ (1 : k)).coeff σ = if σ ∈ S then 1 else 0 := by
  rw [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with hσ
  · exact (Finset.sum_eq_single σ (fun x _ hx ↦ ite_eq_right hx)
      (fun h ↦ absurd hσ h)).trans (by simp)
  · exact Finset.sum_eq_zero fun x hx ↦ ite_eq_right fun h ↦ absurd (h ▸ hx) hσ

@[simp]
theorem coeff_basisD (k : Type*) [Semiring k] (n : ℕ) (I : Finset (Fin (n - 1)))
    (σ : Equiv.Perm (Fin n)) :
    (basisD k n I).coeff σ = if permDescentSet σ = I then 1 else 0 := by
  rw [basisD_def, coeff_sum_single_one]; simp

@[simp]
theorem coeff_basisB (k : Type*) [Semiring k] (n : ℕ) (I : Finset (Fin (n - 1)))
    (σ : Equiv.Perm (Fin n)) :
    (basisB k n I).coeff σ = if permDescentSet σ ⊆ I then 1 else 0 := by
  rw [basisB_def, coeff_sum_single_one]; simp

@[simp]
theorem basisB_empty (k : Type*) [Semiring k] (n : ℕ) : basisB k n ∅ = 1 := by
  rw [basisB_eq_bElemSet, Finset.map_empty, DescentAlgebra.bElemSet_empty]

/-- Change of basis from `D` to `B`: `\mathbf{B}_I = \sum_{J \subseteq I} \mathbf{D}_J`. -/
theorem basisB_eq_sum_basisD (k : Type*) [Semiring k] (n : ℕ) (I : Finset (Fin (n - 1))) :
    basisB k n I = ∑ J ∈ I.powerset, basisD k n J := by
  ext σ
  rw [coeff_basisB, MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  simp only [coeff_basisD]
  split_ifs with hσ
  · symm
    exact (Finset.sum_eq_single (permDescentSet σ) (fun J _ hJ ↦ ite_eq_right hJ.symm)
      (fun h ↦ absurd (Finset.mem_powerset.mpr hσ) h)).trans (by simp)
  · symm
    refine Finset.sum_eq_zero fun J hJ ↦ ?_
    have hne : permDescentSet σ ≠ J := fun h ↦ hσ (h ▸ Finset.mem_powerset.mp hJ)
    rw [ite_eq_right hne]

private theorem sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] {k : Type*} [Ring k]
    (S : Finset α) :
    (∑ T ∈ S.powerset, (-1 : k) ^ T.card) = if S = ∅ then 1 else 0 := by
  have hZ : (∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card) = if S = ∅ then 1 else 0 := by
    have hprod := (Finset.prod_add (fun _ : α ↦ (-1 : ℤ)) (fun _ ↦ 1) S).symm
    simp only [Finset.prod_const, one_pow, mul_one, neg_add_cancel] at hprod
    split_ifs with hS
    · subst hS; simp
    · rw [zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS))] at hprod
      exact hprod
  have hcast := congrArg (Int.castRingHom k) hZ
  simpa using hcast

/-- Change of basis from `B` to `D` (inclusion-exclusion):
`\mathbf{D}_I = \sum_{J \subseteq I} (-1)^{|I \setminus J|} \mathbf{B}_J`. -/
theorem basisD_eq_sum_basisB (k : Type*) [Ring k] (n : ℕ) (I : Finset (Fin (n - 1))) :
    basisD k n I = ∑ J ∈ I.powerset, ((-1 : k) ^ (I.card - J.card)) • basisB k n J := by
  ext σ
  rw [coeff_basisD, MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  simp only [MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, coeff_basisB,
    mul_ite, mul_one, mul_zero]
  by_cases hσ : permDescentSet σ ⊆ I
  · have hsum_filt :
        ∑ J ∈ I.powerset, (if permDescentSet σ ⊆ J then (-1 : k) ^ (I.card - J.card) else 0) =
          ∑ J ∈ I.powerset.filter (permDescentSet σ ⊆ ·), (-1 : k) ^ (I.card - J.card) := by
      rw [Finset.sum_filter]
    have hbij : ∑ J ∈ I.powerset.filter (permDescentSet σ ⊆ ·), (-1 : k) ^ (I.card - J.card) =
        ∑ T ∈ (I \ permDescentSet σ).powerset, (-1 : k) ^ T.card := by
      refine Finset.sum_bij (fun J _ ↦ I \ J)
        (fun J hJ ↦ by
          rw [Finset.mem_filter, Finset.mem_powerset] at hJ
          exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff Subset.rfl hJ.2))
        (fun J₁ hJ₁ J₂ hJ₂ hEq ↦ by
          rw [Finset.mem_filter, Finset.mem_powerset] at hJ₁ hJ₂
          rw [← Finset.sdiff_sdiff_eq_self hJ₁.1, ← Finset.sdiff_sdiff_eq_self hJ₂.1, hEq])
        (fun T hT ↦ by
          rw [Finset.mem_powerset] at hT
          refine ⟨I \ T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,
            fun x hx ↦ Finset.mem_sdiff.mpr
              ⟨hσ hx, fun hxT ↦ (Finset.mem_sdiff.mp (hT hxT)).2 hx⟩⟩,
            Finset.sdiff_sdiff_eq_self (hT.trans Finset.sdiff_subset)⟩)
        (fun J hJ ↦ by
          rw [Finset.mem_filter, Finset.mem_powerset] at hJ
          rw [Finset.card_sdiff_of_subset hJ.1])
    rw [hsum_filt, hbij, sum_powerset_neg_one_pow]
    have hsdiff : I \ permDescentSet σ = ∅ ↔ permDescentSet σ = I := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun h ↦ Finset.Subset.antisymm hσ h, fun h ↦ h ▸ Subset.rfl⟩
    by_cases heq : permDescentSet σ = I
    · simp [heq]
    · simp [heq, mt hsdiff.mp heq]
  · have hne : permDescentSet σ ≠ I := fun h ↦ hσ (h ▸ Subset.rfl)
    rw [ite_eq_right hne]
    symm
    exact Finset.sum_eq_zero fun J hJ ↦ by
      rw [ite_eq_right fun h ↦ hσ (h.trans (Finset.mem_powerset.mp hJ))]

/-- The family `(\mathbf{D}_I)_{I \subseteq [n-1]}` is linearly independent over `k`. -/
theorem linearIndependent_basisD (k : Type*) [Semiring k] (n : ℕ) :
    LinearIndependent k (basisD k n) := by
  rw [Fintype.linearIndependent_iffₛ]
  intro f g hfg I
  obtain ⟨σ, hσ⟩ := exists_perm_permDescentSet_eq I
  have hcoeff := congrArg (fun x : MonoidAlgebra k (Equiv.Perm (Fin n)) ↦ x.coeff σ) hfg
  rw [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_apply] at hcoeff
  simp only [MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    coeff_basisD, hσ] at hcoeff
  have hsingle (h : Finset (Fin (n - 1)) → k) :
      ∑ J : Finset (Fin (n - 1)), h J * (if I = J then (1 : k) else 0) = h I :=
    (Finset.sum_eq_single I (fun J _ hJ ↦ by rw [ite_eq_right hJ.symm, mul_zero])
      (fun hmem ↦ absurd (Finset.mem_univ I) hmem)).trans (by simp)
  rwa [hsingle f, hsingle g] at hcoeff

/-- The `B`-basis and `D`-basis span the same `k`-submodule of `k S_n` (the descent algebra). -/
theorem span_basisB_eq_span_basisD (k : Type*) [Ring k] (n : ℕ) :
    Submodule.span k (Set.range (basisB k n)) = Submodule.span k (Set.range (basisD k n)) := by
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ ⟨I, rfl⟩; rw [basisB_eq_sum_basisD]
    exact Submodule.sum_mem _ fun J _ ↦ Submodule.subset_span ⟨J, rfl⟩
  · rintro _ ⟨I, rfl⟩; rw [basisD_eq_sum_basisB]
    exact Submodule.sum_mem _ fun J _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨J, rfl⟩)

/-- The family `(\mathbf{B}_I)_{I \subseteq [n-1]}` is linearly independent over `k`. -/
theorem linearIndependent_basisB (k : Type*) [Ring k] (n : ℕ) :
    LinearIndependent k (basisB k n) := by
  rw [Fintype.linearIndependent_iff]
  intro g hsum
  have hD : ∑ J : Finset (Fin (n - 1)),
      (∑ I ∈ Finset.univ.filter (J ⊆ ·), g I) • basisD k n J = 0 := by
    calc ∑ J, (∑ I ∈ Finset.univ.filter (J ⊆ ·), g I) • basisD k n J
        = ∑ J, ∑ I ∈ Finset.univ.filter (J ⊆ ·), g I • basisD k n J :=
            Finset.sum_congr rfl fun J _ ↦ Finset.sum_smul
      _ = ∑ J, ∑ I : Finset (Fin (n - 1)), if J ⊆ I then g I • basisD k n J else 0 :=
            Finset.sum_congr rfl fun J _ ↦ Finset.sum_filter _ _
      _ = ∑ I, ∑ J : Finset (Fin (n - 1)), if J ⊆ I then g I • basisD k n J else 0 :=
            Finset.sum_comm
      _ = ∑ I, g I • ∑ J ∈ I.powerset, basisD k n J :=
            Finset.sum_congr rfl fun I _ ↦ by
              rw [Finset.smul_sum, ← Finset.sum_filter]
              exact Finset.sum_congr (by ext J; simp) fun _ _ ↦ rfl
      _ = ∑ I, g I • basisB k n I := Finset.sum_congr rfl fun I _ ↦ by rw [← basisB_eq_sum_basisD]
      _ = 0 := hsum
  have hc := (Fintype.linearIndependent_iff.mp (linearIndependent_basisD k n)) _ hD
  have hzero : ∀ m : ℕ, ∀ J : Finset (Fin (n - 1)), Jᶜ.card = m → g J = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        intro J hcard
        have hcJ := hc J
        rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ J, Subset.rfl⟩)]
          at hcJ
        have hrest : ∑ I ∈ (Finset.univ.filter (J ⊆ ·)).erase J, g I = 0 :=
          Finset.sum_eq_zero fun I hI ↦ by
            rw [Finset.mem_erase, Finset.mem_filter] at hI
            have hcss : Iᶜ ⊂ Jᶜ :=
              Finset.compl_ssubset_compl.mpr
                (Finset.ssubset_iff_subset_ne.mpr ⟨hI.2.2, hI.1.symm⟩)
            exact ih Iᶜ.card (hcard ▸ Finset.card_lt_card hcss) I rfl
        rw [hrest, add_zero] at hcJ; exact hcJ
  exact fun J ↦ hzero Jᶜ.card J rfl

/-- An element `f ∈ k S_n` belongs to the descent algebra `span_k(D_I)` if and only if
permutations with the same descent set have the same coefficient in `f`. -/
theorem mem_span_basisD_iff_coeff_eq (k : Type*) [Semiring k] (n : ℕ)
    (f : MonoidAlgebra k (Equiv.Perm (Fin n))) :
    f ∈ Submodule.span k (Set.range (basisD k n)) ↔
      ∀ σ τ : Equiv.Perm (Fin n),
        permDescentSet σ = permDescentSet τ → f.coeff σ = f.coeff τ := by
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨I, rfl⟩; intro σ τ hst; simp only [coeff_basisD, hst]
    | zero => intro _ _ _; rfl
    | add x y _ _ ihx ihy =>
        intro σ τ hst
        simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, ihx σ τ hst,
          ihy σ τ hst]
    | smul c x _ ihx =>
        intro σ τ hst
        simp only [MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, ihx σ τ hst]
  · intro heq
    let σOf : Finset (Fin (n - 1)) → Equiv.Perm (Fin n) :=
      fun I ↦ Classical.choose (exists_perm_permDescentSet_eq I)
    have hσOf : ∀ I, permDescentSet (σOf I) = I :=
      fun I ↦ Classical.choose_spec (exists_perm_permDescentSet_eq I)
    have hf_eq : f = ∑ I : Finset (Fin (n - 1)), f.coeff (σOf I) • basisD k n I := by
      ext τ
      rw [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      simp only [MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        coeff_basisD, mul_ite, mul_one, mul_zero]
      symm
      refine (Finset.sum_eq_single (permDescentSet τ) (fun I _ hI ↦ ite_eq_right hI.symm)
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
      simp only [↓reduceIte]
      exact (heq τ (σOf (permDescentSet τ)) (hσOf (permDescentSet τ)).symm).symm
    rw [hf_eq]
    exact Submodule.sum_mem _ fun I _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, rfl⟩)

end Bases

end Papers.arxiv_2504_09709
