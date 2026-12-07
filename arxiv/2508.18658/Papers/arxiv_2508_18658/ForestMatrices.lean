module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loic Foissy, Xiao-Song Peng, Yunzhou Xie,
   Yi Zhang, "Moerdijk Hopf algebras of decorated rooted forests: an operated algebra approach",
   arXiv:2508.18658 (v1), https://arxiv.org/abs/2508.18658. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2508_18658.DecoratedForests

/-!
# Forest-Representable Matrices and Planar Vertex Orders

This module formalizes the matrix representation $M(F)$ of decorated planar rooted forests, the
relation entry alphabet `{0, =, h, r}`, the defining representability conditions of
$\mathcal{FM}(X, \Omega)$ with three-forbidden-pattern characterization and decidability,
depth-first pre-order vertex decorations, the partial orders $\le_h$ and $\le_r$ together with
their total depth-first pre-order union $\le_{h,r}$, and the recursive block construction of $M(F)$
in Lean with standard axioms.

## Main declarations

- `Papers.«arxiv-2508.18658».ForestRelSym`, `RawForestMatrix`, `IsForestRepresentable`,
  `ForestRepMatrixN`, `ForestRepMatrix`, `decorAt`, `relAt`, `submatrixForest`,
  `emptyForestMatrix`, `leafXMatrix`, `graftMatrix`, `concatMatrix`: forest-representability
  conditions, forbidden-pattern characterization, decidability, submatrix restriction, and
  recursive matrix constructors.
- `Papers.«arxiv-2508.18658».preOrderDecors`, `vertexDecor`, `IsAncestorVertex`,
  `IsRightOfVertex`, `isAncestorVertex_refl`, `isAncestorVertex_antisymm`,
  `isAncestorVertex_trans`, `isRightOfVertex_refl`, `isRightOfVertex_antisymm`,
  `isRightOfVertex_trans`, `eq_of_ancestor_and_rightOf`, `le_iff_ancestor_or_rightOf`,
  `toForestMatrixN`, `toForestMatrix`, `isAncestorVertex_iff_relAt`, `isRightOfVertex_iff_relAt`:
  depth-first pre-order vertex decorations, structural ancestor and left-to-right partial orders on
  `Fin F.weight`, total-order decomposition, and block construction of $M(F)$.

## Source correspondence

- `MHopfalgebra-26Aug26.tex` (`arXiv:2508.18658v1`):
  - Section 2.5 (lines 1209–1257): `preOrderDecors`, `vertexDecor`, `IsAncestorVertex`,
    `IsRightOfVertex`, `isAncestorVertex_refl`, `isAncestorVertex_antisymm`,
    `isAncestorVertex_trans`, `isRightOfVertex_refl`, `isRightOfVertex_antisymm`,
    `isRightOfVertex_trans`, `eq_of_ancestor_and_rightOf`, `le_iff_ancestor_or_rightOf`,
    `toForestMatrixN`, `toForestMatrix`, `toForestMatrixN_col_zero`, `toForestMatrixN_below_diag`,
    `toForestMatrixN_diag`, `toForestMatrixN_ancH_iff`, `toForestMatrixN_rightR_iff`.
  - Section 2.5, Definition 2.16 (lines 1259–1294): `ForestRelSym`, `RawForestMatrix`,
    `IsForestRepresentable`, `isForestRepresentable_iff_no_forbidden`,
    `isForestRepresentable_iff_trans`, `ForestRepMatrixN`, `ForestRepMatrix`, `decorAt`, `relAt`.
-/

public section

namespace Papers.arxiv_2508_18658

/-! ### 1. Matrix Entry Alphabet and Forest-Representable Matrices -/

/-- Relation symbol alphabet `{0, =, h, r}` carried in columns `1, ..., n` of an `n × (n + 1)`
forest matrix. -/
inductive ForestRelSym : Type where
  /-- Strict lower-triangular zero entry `0` (`j < i`). -/
  | zero : ForestRelSym
  /-- Diagonal equality symbol `=` (`i = j`). -/
  | eqSym : ForestRelSym
  /-- Strict ancestor relation symbol `h` (`i < j` and $v_i <_h v_j$). -/
  | ancH : ForestRelSym
  /-- Strict planar left-to-right relation symbol `r` (`i < j` and $v_i <_r v_j$). -/
  | rightR : ForestRelSym
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance on the four-element alphabet `ForestRelSym`. -/
instance instFintypeForestRelSym : Fintype ForestRelSym where
  elems := {.zero, .eqSym, .ancH, .rightR}
  complete x := by cases x <;> simp

/-- Raw `n × (n + 1)` augmented matrix whose column `0` carries vertex decorations in `X ⊕ Ω` and
whose columns `1, ..., n` (`Fin.succ j`) carry relation symbols in `ForestRelSym`. -/
abbrev RawForestMatrix (X Ω : Type*) (n : ℕ) : Type _ :=
  Matrix (Fin n) (Fin (n + 1)) ((X ⊕ Ω) ⊕ ForestRelSym)

/-- Forest-representability predicate on `A : RawForestMatrix X Ω n`: (a) column `0` carries
decorations in `X ⊕ Ω`; (b) `j < i` entries equal `0`; (c) diagonal entries equal `=`; (d) `i < j`
entries lie in `{h, r}`; (e) rows decorated by `X` carry only `r` for `i < j`; and (f) every `2 × 2`
submatrix on `i < j < k` belongs to the five planar-forest configurations. -/
@[expose] def IsForestRepresentable {X Ω : Type*} {n : ℕ} (A : RawForestMatrix X Ω n) : Prop :=
  (∀ i : Fin n, ∃ d : X ⊕ Ω, A i 0 = Sum.inl d) ∧
  (∀ i j : Fin n, j < i → A i j.succ = Sum.inr .zero) ∧
  (∀ i : Fin n, A i i.succ = Sum.inr .eqSym) ∧
  (∀ i j : Fin n, i < j → (A i j.succ = Sum.inr .ancH ∨ A i j.succ = Sum.inr .rightR)) ∧
  (∀ (i j : Fin n) (x : X), A i 0 = Sum.inl (Sum.inl x) → i < j →
    A i j.succ = Sum.inr .rightR) ∧
  (∀ i j k : Fin n, i < j → j < k →
    (A i j.succ, A i k.succ, A j j.succ, A j k.succ) ∈
      ({(Sum.inr .rightR, Sum.inr .rightR, Sum.inr .eqSym, Sum.inr .rightR),
        (Sum.inr .ancH, Sum.inr .ancH, Sum.inr .eqSym, Sum.inr .ancH),
        (Sum.inr .rightR, Sum.inr .rightR, Sum.inr .eqSym, Sum.inr .ancH),
        (Sum.inr .ancH, Sum.inr .ancH, Sum.inr .eqSym, Sum.inr .rightR),
        (Sum.inr .ancH, Sum.inr .rightR, Sum.inr .eqSym, Sum.inr .rightR)} : Set _))

/-- Definitional unfolding of `IsForestRepresentable`. -/
theorem isForestRepresentable_def {X Ω : Type*} {n : ℕ} (A : RawForestMatrix X Ω n) :
    IsForestRepresentable A ↔
      (∀ i : Fin n, ∃ d : X ⊕ Ω, A i 0 = Sum.inl d) ∧
      (∀ i j : Fin n, j < i → A i j.succ = Sum.inr .zero) ∧
      (∀ i : Fin n, A i i.succ = Sum.inr .eqSym) ∧
      (∀ i j : Fin n, i < j → (A i j.succ = Sum.inr .ancH ∨ A i j.succ = Sum.inr .rightR)) ∧
      (∀ (i j : Fin n) (x : X), A i 0 = Sum.inl (Sum.inl x) → i < j →
        A i j.succ = Sum.inr .rightR) ∧
      (∀ i j k : Fin n, i < j → j < k →
        (A i j.succ, A i k.succ, A j j.succ, A j k.succ) ∈
          ({(Sum.inr .rightR, Sum.inr .rightR, Sum.inr .eqSym, Sum.inr .rightR),
            (Sum.inr .ancH, Sum.inr .ancH, Sum.inr .eqSym, Sum.inr .ancH),
            (Sum.inr .rightR, Sum.inr .rightR, Sum.inr .eqSym, Sum.inr .ancH),
            (Sum.inr .ancH, Sum.inr .ancH, Sum.inr .eqSym, Sum.inr .rightR),
            (Sum.inr .ancH, Sum.inr .rightR, Sum.inr .eqSym, Sum.inr .rightR)} : Set _)) :=
  Iff.rfl

namespace IsForestRepresentable

variable {X Ω : Type*} {n : ℕ} {A : RawForestMatrix X Ω n}

/-- Column `0` of a forest-representable matrix carries decorations in `X ⊕ Ω`. -/
theorem col_zero (h : IsForestRepresentable A) (i : Fin n) :
    ∃ d : X ⊕ Ω, A i 0 = Sum.inl d := h.1 i

/-- Strict lower-triangular entries (`j < i`) equal `0`. -/
theorem below_diag (h : IsForestRepresentable A) {i j : Fin n} (hij : j < i) :
    A i j.succ = Sum.inr .zero := h.2.1 i j hij

/-- Diagonal entries (`j = i`) equal `=`. -/
theorem diag (h : IsForestRepresentable A) (i : Fin n) :
    A i i.succ = Sum.inr .eqSym := h.2.2.1 i

/-- Strict upper-triangular entries (`i < j`) lie in `{h, r}`. -/
theorem above_diag (h : IsForestRepresentable A) {i j : Fin n} (hij : i < j) :
    A i j.succ = Sum.inr .ancH ∨ A i j.succ = Sum.inr .rightR := h.2.2.2.1 i j hij

/-- Any row decorated by `x : X` has `r` in every strict upper-triangular entry. -/
theorem leafX_rightR (h : IsForestRepresentable A) {i j : Fin n} {x : X}
    (hx : A i 0 = Sum.inl (Sum.inl x)) (hij : i < j) :
    A i j.succ = Sum.inr .rightR := h.2.2.2.2.1 i j x hx hij

/-- Five-pattern condition on `2 × 2` submatrices indexed by `i < j < k`. -/
theorem submatrix_two (h : IsForestRepresentable A) {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    (A i j.succ, A i k.succ, A j j.succ, A j k.succ) ∈
      ({(Sum.inr .rightR, Sum.inr .rightR, Sum.inr .eqSym, Sum.inr .rightR),
        (Sum.inr .ancH, Sum.inr .ancH, Sum.inr .eqSym, Sum.inr .ancH),
        (Sum.inr .rightR, Sum.inr .rightR, Sum.inr .eqSym, Sum.inr .ancH),
        (Sum.inr .ancH, Sum.inr .ancH, Sum.inr .eqSym, Sum.inr .rightR),
        (Sum.inr .ancH, Sum.inr .rightR, Sum.inr .eqSym, Sum.inr .rightR)} : Set _) :=
  h.2.2.2.2.2 i j k hij hjk

/-- Transitivity of `h` across `i < j < k`. -/
theorem ancH_trans (h : IsForestRepresentable A) {i j k : Fin n} (hij : i < j) (hjk : j < k)
    (h₁ : A i j.succ = Sum.inr .ancH) (h₂ : A j k.succ = Sum.inr .ancH) :
    A i k.succ = Sum.inr .ancH := by
  have hm := h.submatrix_two hij hjk; rw [h₁, h₂, h.diag j] at hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, Sum.inr.injEq,
    reduceCtorEq, and_false, false_and, or_false, false_or, and_true, true_and] at hm
  exact hm

/-- Right-propagation of `r`: if `i < j < k` and `A i j.succ = r`, then `A i k.succ = r`. -/
theorem rightR_right (h : IsForestRepresentable A) {i j k : Fin n} (hij : i < j) (hjk : j < k)
    (h₁ : A i j.succ = Sum.inr .rightR) :
    A i k.succ = Sum.inr .rightR := by
  have hm := h.submatrix_two hij hjk; rw [h₁, h.diag j] at hm
  rcases h.above_diag hjk with h₂ | h₂ <;> rw [h₂] at hm
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, Sum.inr.injEq,
      reduceCtorEq, and_false, false_and, or_false, false_or, and_true, true_and] at hm
    exact hm
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, Sum.inr.injEq,
      reduceCtorEq, and_false, false_and, or_false, and_true, true_and] at hm
    exact hm

end IsForestRepresentable

/-- Characterization of `IsForestRepresentable` via exclusion of the three forbidden triples
`(h, h, r)`, `(r, r, h)`, and `(r, h, h)` on `i < j < k`. -/
theorem isForestRepresentable_iff_no_forbidden {X Ω : Type*} {n : ℕ}
    (A : RawForestMatrix X Ω n) :
    IsForestRepresentable A ↔
      (∀ i : Fin n, ∃ d : X ⊕ Ω, A i 0 = Sum.inl d) ∧
      (∀ i j : Fin n, j < i → A i j.succ = Sum.inr .zero) ∧
      (∀ i : Fin n, A i i.succ = Sum.inr .eqSym) ∧
      (∀ i j : Fin n, i < j → (A i j.succ = Sum.inr .ancH ∨ A i j.succ = Sum.inr .rightR)) ∧
      (∀ (i j : Fin n) (x : X), A i 0 = Sum.inl (Sum.inl x) → i < j →
        A i j.succ = Sum.inr .rightR) ∧
      (∀ i j k : Fin n, i < j → j < k →
        (A i j.succ, A j k.succ, A i k.succ) ≠
          (Sum.inr .ancH, Sum.inr .ancH, Sum.inr .rightR) ∧
        (A i j.succ, A j k.succ, A i k.succ) ≠
          (Sum.inr .rightR, Sum.inr .rightR, Sum.inr .ancH) ∧
        (A i j.succ, A j k.succ, A i k.succ) ≠
          (Sum.inr .rightR, Sum.inr .ancH, Sum.inr .ancH)) := by
  refine ⟨fun h ↦ ⟨h.col_zero, fun _ _ ↦ h.below_diag, h.diag, fun _ _ ↦ h.above_diag,
    fun _ _ _ ↦ h.leafX_rightR, fun i j k hij hjk ↦ ?_⟩, fun ⟨ha, hb, hc, hd, he, hf⟩ ↦
      ⟨ha, hb, hc, hd, he, fun i j k hij hjk ↦ ?_⟩⟩
  · refine ⟨?_, ?_, ?_⟩ <;> rintro hforb <;> rcases Prod.mk.inj hforb with ⟨h₁, hforb'⟩ <;>
      rcases Prod.mk.inj hforb' with ⟨h₂, h₃⟩
    · have := h.ancH_trans hij hjk h₁ h₂; rw [h₃] at this; cases this
    · have := h.rightR_right hij hjk h₁; rw [h₃] at this; cases this
    · have := h.rightR_right hij hjk h₁; rw [h₃] at this; cases this
  · have hforb := hf i j k hij hjk; rw [hc j]
    rcases hd i j hij with h₁ | h₁ <;> rcases hd j k hjk with h₂ | h₂ <;>
      rcases hd i k (hij.trans hjk) with h₃ | h₃ <;> rw [h₁, h₂, h₃] at hforb ⊢ <;> simp at hforb ⊢

/-- Concise implication form of `IsForestRepresentable`: under (a)–(e), condition (f) holds iff
`(A_{i,j} = h ∧ A_{j,k} = h → A_{i,k} = h)` and `(A_{i,j} = r → A_{i,k} = r)` for `i < j < k`. -/
theorem isForestRepresentable_iff_trans {X Ω : Type*} {n : ℕ} (A : RawForestMatrix X Ω n) :
    IsForestRepresentable A ↔
      (∀ i : Fin n, ∃ d : X ⊕ Ω, A i 0 = Sum.inl d) ∧
      (∀ i j : Fin n, j < i → A i j.succ = Sum.inr .zero) ∧
      (∀ i : Fin n, A i i.succ = Sum.inr .eqSym) ∧
      (∀ i j : Fin n, i < j → (A i j.succ = Sum.inr .ancH ∨ A i j.succ = Sum.inr .rightR)) ∧
      (∀ (i j : Fin n) (x : X), A i 0 = Sum.inl (Sum.inl x) → i < j →
        A i j.succ = Sum.inr .rightR) ∧
      (∀ i j k : Fin n, i < j → j < k →
        (A i j.succ = Sum.inr .ancH → A j k.succ = Sum.inr .ancH →
          A i k.succ = Sum.inr .ancH) ∧
        (A i j.succ = Sum.inr .rightR → A i k.succ = Sum.inr .rightR)) := by
  rw [isForestRepresentable_iff_no_forbidden]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun hd ↦ and_congr_right fun _ ↦
      forall₃_congr fun i j k ↦ imp_congr_right fun hij ↦ imp_congr_right fun hjk ↦ ?_
  rcases hd i j hij with h₁ | h₁ <;> rcases hd j k hjk with h₂ | h₂ <;>
    rcases hd i k (hij.trans hjk) with h₃ | h₃ <;> rw [h₁, h₂, h₃] <;> simp

/-- Boolean test checking whether a matrix cell carries a vertex decoration in `X ⊕ Ω`. -/
def isDecorCell {X Ω : Type*} : (X ⊕ Ω) ⊕ ForestRelSym → Bool
  | .inl _ => true
  | .inr _ => false

/-- Boolean test checking whether a matrix cell carries an `X`-leaf decoration. -/
def isXDecorCell {X Ω : Type*} : (X ⊕ Ω) ⊕ ForestRelSym → Bool
  | .inl (.inl _) => true
  | _ => false

/-- Boolean test checking whether a matrix cell equals `Sum.inr s`. -/
def isRelCell {X Ω : Type*} (s : ForestRelSym) : (X ⊕ Ω) ⊕ ForestRelSym → Bool
  | .inr t => decide (t = s)
  | .inl _ => false

/-- Unconditional decidability of `IsForestRepresentable` (requiring no `DecidableEq` on `X` or
`Ω`). -/
instance instDecidablePredIsForestRepresentable {X Ω : Type*} {n : ℕ} :
    DecidablePred (@IsForestRepresentable X Ω n) := fun A ↦
  decidable_of_iff
    ((∀ i : Fin n, isDecorCell (A i 0) = true) ∧
      (∀ i j : Fin n, j < i → isRelCell .zero (A i j.succ) = true) ∧
      (∀ i : Fin n, isRelCell .eqSym (A i i.succ) = true) ∧
      (∀ i j : Fin n, i < j →
        (isRelCell .ancH (A i j.succ) = true ∨ isRelCell .rightR (A i j.succ) = true)) ∧
      (∀ i j : Fin n, isXDecorCell (A i 0) = true → i < j →
        isRelCell .rightR (A i j.succ) = true) ∧
      (∀ i j k : Fin n, i < j → j < k →
        (isRelCell .ancH (A i j.succ) = true → isRelCell .ancH (A j k.succ) = true →
          isRelCell .ancH (A i k.succ) = true) ∧
        (isRelCell .rightR (A i j.succ) = true → isRelCell .rightR (A i k.succ) = true)))
    (by
      have hd : ∀ u : (X ⊕ Ω) ⊕ ForestRelSym, isDecorCell u = true ↔ ∃ d, u = Sum.inl d := by
        rintro (d | s) <;> simp [isDecorCell]
      have hx : ∀ u : (X ⊕ Ω) ⊕ ForestRelSym,
          isXDecorCell u = true ↔ ∃ x : X, u = Sum.inl (Sum.inl x) := by
        rintro ((x | ω) | s) <;> simp [isXDecorCell]
      have hr : ∀ (s : ForestRelSym) (u : (X ⊕ Ω) ⊕ ForestRelSym),
          isRelCell s u = true ↔ u = Sum.inr s := by
        rintro s (d | t) <;> simp [isRelCell]
      rw [isForestRepresentable_iff_trans]
      simp only [hd, hx, hr, forall_exists_index])

/-- Forest-representable matrices of fixed row count `n` ($\mathcal{FM}_n(X, \Omega)$). -/
abbrev ForestRepMatrixN (X Ω : Type*) (n : ℕ) : Type _ :=
  { A : RawForestMatrix X Ω n // IsForestRepresentable A }

/-- The full set/type $\mathcal{FM}(X, \Omega)$ of forest-representable matrices of arbitrary size
`n × (n + 1)`. -/
abbrev ForestRepMatrix (X Ω : Type*) : Type _ :=
  Σ n : ℕ, ForestRepMatrixN X Ω n

/-- Decoration in `X ⊕ Ω` carried at row `i`, column `0` of `A : ForestRepMatrixN X Ω n`. -/
@[expose] def decorAt {X Ω : Type*} {n : ℕ} (A : ForestRepMatrixN X Ω n) (i : Fin n) : X ⊕ Ω :=
  match h : A.1 i 0 with
  | Sum.inl d => d
  | Sum.inr _ => False.elim (by rcases A.2.col_zero i with ⟨d, hd⟩; rw [h] at hd; cases hd)

/-- Relation symbol in `ForestRelSym` carried at row `i`, column `j.succ` of `A`. -/
@[expose] def relAt {X Ω : Type*} {n : ℕ} (A : ForestRepMatrixN X Ω n)
    (i j : Fin n) : ForestRelSym :=
  match h : A.1 i j.succ with
  | Sum.inr s => s
  | Sum.inl _ => False.elim (by
      rcases lt_trichotomy i j with hij | rfl | hji
      · rcases A.2.above_diag hij with hr | hr <;> rw [h] at hr <;> cases hr
      · have hr := A.2.diag i; rw [h] at hr; cases hr
      · have hr := A.2.below_diag hji; rw [h] at hr; cases hr)

@[simp, grind =] theorem inl_decorAt {X Ω : Type*} {n : ℕ} (A : ForestRepMatrixN X Ω n)
    (i : Fin n) : Sum.inl (decorAt A i) = A.1 i 0 := by
  unfold decorAt; split
  · rename_i d h; exact h.symm
  · rename_i s h; rcases A.2.col_zero i with ⟨d, hd⟩; rw [h] at hd; cases hd

@[simp] theorem decorAt_eq_iff {X Ω : Type*} {n : ℕ} (A : ForestRepMatrixN X Ω n)
    (i : Fin n) (d : X ⊕ Ω) : decorAt A i = d ↔ A.1 i 0 = Sum.inl d := by
  rw [← inl_decorAt A i, Sum.inl.injEq]

@[simp, grind =] theorem inr_relAt {X Ω : Type*} {n : ℕ} (A : ForestRepMatrixN X Ω n)
    (i j : Fin n) : Sum.inr (relAt A i j) = A.1 i j.succ := by
  unfold relAt; split
  · rename_i s h; exact h.symm
  · rename_i d h
    rcases lt_trichotomy i j with hij | rfl | hji
    · rcases A.2.above_diag hij with hr | hr <;> rw [h] at hr <;> cases hr
    · have hr := A.2.diag i; rw [h] at hr; cases hr
    · have hr := A.2.below_diag hji; rw [h] at hr; cases hr

@[simp] theorem relAt_eq_iff {X Ω : Type*} {n : ℕ} (A : ForestRepMatrixN X Ω n)
    (i j : Fin n) (s : ForestRelSym) : relAt A i j = s ↔ A.1 i j.succ = Sum.inr s := by
  rw [← inr_relAt A i j, Sum.inr.injEq]

@[simp, grind =] theorem relAt_diag {X Ω : Type*} {n : ℕ} (A : ForestRepMatrixN X Ω n)
    (i : Fin n) : relAt A i i = .eqSym := (relAt_eq_iff A i i .eqSym).mpr (A.2.diag i)

theorem relAt_of_gt {X Ω : Type*} {n : ℕ} (A : ForestRepMatrixN X Ω n) {i j : Fin n}
    (hij : j < i) : relAt A i j = .zero := (relAt_eq_iff A i j .zero).mpr (A.2.below_diag hij)

theorem relAt_of_lt {X Ω : Type*} {n : ℕ} (A : ForestRepMatrixN X Ω n) {i j : Fin n}
    (hij : i < j) : relAt A i j = .ancH ∨ relAt A i j = .rightR := by
  simp only [relAt_eq_iff]; exact A.2.above_diag hij

/-- Two forest-representable matrices of size `n` are equal iff they agree on `decorAt` and
`relAt`. -/
theorem ForestRepMatrixN.ext_decorAt_relAt {X Ω : Type*} {n : ℕ} {A B : ForestRepMatrixN X Ω n}
    (hd : ∀ i : Fin n, decorAt A i = decorAt B i)
    (hr : ∀ i j : Fin n, relAt A i j = relAt B i j) : A = B := by
  refine Subtype.ext (Matrix.ext fun i c ↦ Fin.cases ?_ (fun j ↦ ?_) c)
  · rw [← inl_decorAt A i, ← inl_decorAt B i, hd i]
  · rw [← inr_relAt A i j, ← inr_relAt B i j, hr i j]

/-- Induced forest-representable submatrix along any strictly monotone map `ι : Fin m → Fin n`. -/
@[expose] def submatrixForest {X Ω : Type*} {m n : ℕ} (A : ForestRepMatrixN X Ω n)
    (ι : Fin m → Fin n) (hι : StrictMono ι) : ForestRepMatrixN X Ω m :=
  ⟨Matrix.of fun p c ↦ Fin.cases (A.1 (ι p) 0) (fun q ↦ A.1 (ι p) (ι q).succ) c,
    by
      refine ⟨fun p ↦ ?_, fun p q hpq ↦ ?_, fun p ↦ ?_, fun p q hpq ↦ ?_,
        fun p q x hx hpq ↦ ?_, fun p q r hpq hqr ↦ ?_⟩
      · simpa using A.2.col_zero (ι p)
      · simpa using A.2.below_diag (hι hpq)
      · simpa using A.2.diag (ι p)
      · simpa using A.2.above_diag (hι hpq)
      · simpa using A.2.leafX_rightR (by simpa using hx) (hι hpq)
      · simpa using A.2.submatrix_two (hι hpq) (hι hqr)⟩

@[simp, grind =] theorem submatrixForest_col_zero {X Ω : Type*} {m n : ℕ}
    (A : ForestRepMatrixN X Ω n) (ι : Fin m → Fin n) (hι : StrictMono ι) (p : Fin m) :
    (submatrixForest A ι hι).1 p 0 = A.1 (ι p) 0 := by simp [submatrixForest]

@[simp, grind =] theorem submatrixForest_col_succ {X Ω : Type*} {m n : ℕ}
    (A : ForestRepMatrixN X Ω n) (ι : Fin m → Fin n) (hι : StrictMono ι) (p q : Fin m) :
    (submatrixForest A ι hι).1 p q.succ = A.1 (ι p) (ι q).succ := by simp [submatrixForest]

@[simp, grind =] theorem decorAt_submatrixForest {X Ω : Type*} {m n : ℕ}
    (A : ForestRepMatrixN X Ω n) (ι : Fin m → Fin n) (hι : StrictMono ι) (p : Fin m) :
    decorAt (submatrixForest A ι hι) p = decorAt A (ι p) := by
  rw [decorAt_eq_iff, submatrixForest_col_zero, inl_decorAt]

@[simp, grind =] theorem relAt_submatrixForest {X Ω : Type*} {m n : ℕ}
    (A : ForestRepMatrixN X Ω n) (ι : Fin m → Fin n) (hι : StrictMono ι) (p q : Fin m) :
    relAt (submatrixForest A ι hι) p q = relAt A (ι p) (ι q) := by
  rw [relAt_eq_iff, submatrixForest_col_succ, inr_relAt]

/-- Reindexes `ForestRepMatrixN X Ω m` along a propositional equality `h : m = n`. -/
@[expose] def ForestRepMatrixN.castWeight {X Ω : Type*} {m n : ℕ} (h : m = n)
    (A : ForestRepMatrixN X Ω m) : ForestRepMatrixN X Ω n :=
  submatrixForest A (Fin.cast h.symm) (Fin.castOrderIso h.symm).strictMono

@[simp, grind =] theorem decorAt_castWeight {X Ω : Type*} {m n : ℕ} (h : m = n)
    (A : ForestRepMatrixN X Ω m) (i : Fin n) :
    decorAt (A.castWeight h) i = decorAt A (i.cast h.symm) := decorAt_submatrixForest A _ _ i

@[simp, grind =] theorem relAt_castWeight {X Ω : Type*} {m n : ℕ} (h : m = n)
    (A : ForestRepMatrixN X Ω m) (i j : Fin n) :
    relAt (A.castWeight h) i j = relAt A (i.cast h.symm) (j.cast h.symm) :=
  relAt_submatrixForest A _ _ i j

@[simp, grind =] theorem ForestRepMatrixN.castWeight_rfl {X Ω : Type*} {n : ℕ}
    (A : ForestRepMatrixN X Ω n) : A.castWeight rfl = A :=
  ForestRepMatrixN.ext_decorAt_relAt (fun _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =] theorem ForestRepMatrixN.castWeight_trans {X Ω : Type*} {k m n : ℕ}
    (h₁ : k = m) (h₂ : m = n) (A : ForestRepMatrixN X Ω k) :
    (A.castWeight h₁).castWeight h₂ = A.castWeight (h₁.trans h₂) :=
  ForestRepMatrixN.ext_decorAt_relAt (fun _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Equality in `ForestRepMatrix X Ω` characterized via `castWeight`. -/
theorem ForestRepMatrix.ext_iff {X Ω : Type*} {m n : ℕ}
    {A : ForestRepMatrixN X Ω m} {B : ForestRepMatrixN X Ω n} :
    (⟨m, A⟩ : ForestRepMatrix X Ω) = ⟨n, B⟩ ↔ ∃ h : m = n, A.castWeight h = B := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟩; exact ⟨rfl, A.castWeight_rfl⟩
  · rintro ⟨rfl, rfl⟩; rw [A.castWeight_rfl]

/-! ### 2. Block Matrix Construction `M(F)` and Planar Vertex Orders -/

/-- Unique `0 × 1` forest-representable matrix corresponding to the empty forest `1`. -/
@[expose] def emptyForestMatrix {X Ω : Type*} : ForestRepMatrixN X Ω 0 :=
  ⟨Matrix.of fun i ↦ Fin.elim0 i, ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
    fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩

/-- Uniqueness of the `0 × 1` forest-representable matrix. -/
theorem eq_emptyForestMatrix {X Ω : Type*} (A : ForestRepMatrixN X Ω 0) :
    A = emptyForestMatrix :=
  ForestRepMatrixN.ext_decorAt_relAt (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)

/-- The `1 × 2` forest-representable matrix `(x, =)` of a single `X`-leaf $\bullet_x$. -/
@[expose] def leafXMatrix {X Ω : Type*} (x : X) : ForestRepMatrixN X Ω 1 :=
  ⟨Matrix.of fun _ c ↦ Fin.cases (Sum.inl (Sum.inl x)) (fun _ ↦ Sum.inr .eqSym) c,
    ⟨fun _ ↦ ⟨Sum.inl x, by simp⟩, fun _ _ h ↦ absurd h (by omega),
     fun i ↦ by fin_cases i; rfl, fun _ _ h ↦ absurd h (by omega),
     fun _ _ _ _ h ↦ absurd h (by omega), fun _ _ _ h _ ↦ absurd h (by omega)⟩⟩

@[simp, grind =] theorem decorAt_leafXMatrix {X Ω : Type*} (x : X) (i : Fin 1) :
    decorAt (leafXMatrix (Ω := Ω) x) i = Sum.inl x := by
  fin_cases i; rw [decorAt_eq_iff]; rfl

/-- Grafting construction on forest-representable matrices: prepends a root row `0` decorated by
`ω : Ω` with `=` at `(0, 1)`, `h` across columns `2, ..., n + 1`, and `0` below `(0, 1)`. -/
@[expose] def graftMatrix {X Ω : Type*} (ω : Ω) {n : ℕ} (M : ForestRepMatrixN X Ω n) :
    ForestRepMatrixN X Ω (n + 1) :=
  ⟨Matrix.of fun r c ↦
      Fin.cases
        (Fin.cases (Sum.inl (Sum.inr ω))
          (fun s ↦ Fin.cases (Sum.inr .eqSym) (fun _ ↦ Sum.inr .ancH) s) c)
        (fun i ↦ Fin.cases (M.1 i 0)
          (fun s ↦ Fin.cases (Sum.inr .zero) (fun j ↦ M.1 i j.succ) s) c) r,
    by
      rw [isForestRepresentable_iff_trans]
      refine ⟨fun r ↦ ?_, fun r s hrs ↦ ?_, fun r ↦ ?_, fun r s hrs ↦ ?_,
        fun r s x hx hrs ↦ ?_, fun r s t hrs hst ↦ ?_⟩
      · refine Fin.cases ?_ (fun i ↦ ?_) r
        · exact ⟨Sum.inr ω, rfl⟩
        · simpa using M.2.col_zero i
      · refine Fin.cases (fun h ↦ absurd h (Nat.not_lt_zero _)) (fun i h ↦ ?_) r hrs
        refine Fin.cases (fun _ ↦ rfl) (fun j hij ↦ ?_) s h
        simpa using M.2.below_diag (Fin.succ_lt_succ_iff.mp hij)
      · refine Fin.cases rfl (fun i ↦ by simpa using M.2.diag i) r
      · refine Fin.cases ?_ (fun i h ↦ ?_) r hrs
        · refine Fin.cases (fun h ↦ absurd h (lt_irrefl 0)) (fun _ _ ↦ Or.inl rfl) s
        · refine Fin.cases (fun h' ↦ absurd h' (Nat.not_lt_zero _)) (fun j hij ↦ ?_) s h
          simpa using M.2.above_diag (Fin.succ_lt_succ_iff.mp hij)
      · refine Fin.cases (fun hx₀ _ ↦ by simp at hx₀) (fun i hxᵢ h ↦ ?_) r hx hrs
        refine Fin.cases (fun h' ↦ absurd h' (Nat.not_lt_zero _)) (fun j hij ↦ ?_) s h
        simpa using M.2.leafX_rightR (by simpa using hxᵢ) (Fin.succ_lt_succ_iff.mp hij)
      · refine Fin.cases ?_ (fun i hi ↦ ?_) r hrs
        · refine Fin.cases (fun h ↦ absurd h (lt_irrefl 0)) (fun _ _ ↦ ?_) s
          refine Fin.cases (fun h ↦ absurd h (Nat.not_lt_zero _)) (fun _ _ ↦ ?_) t hst
          simp
        · refine Fin.cases (fun h ↦ absurd h (Nat.not_lt_zero _)) (fun j hij hst' ↦ ?_) s hi hst
          refine Fin.cases (fun h ↦ absurd h (Nat.not_lt_zero _)) (fun k hjk ↦ ?_) t hst'
          simpa using ⟨M.2.ancH_trans (Fin.succ_lt_succ_iff.mp hij) (Fin.succ_lt_succ_iff.mp hjk),
            M.2.rightR_right (Fin.succ_lt_succ_iff.mp hij) (Fin.succ_lt_succ_iff.mp hjk)⟩⟩

@[simp, grind =] theorem decorAt_graftMatrix_zero {X Ω : Type*} (ω : Ω) {n : ℕ}
    (M : ForestRepMatrixN X Ω n) : decorAt (graftMatrix ω M) 0 = Sum.inr ω := by
  rw [decorAt_eq_iff]; rfl

@[simp, grind =] theorem decorAt_graftMatrix_succ {X Ω : Type*} (ω : Ω) {n : ℕ}
    (M : ForestRepMatrixN X Ω n) (i : Fin n) :
    decorAt (graftMatrix ω M) i.succ = decorAt M i := by
  rw [decorAt_eq_iff]; simp [graftMatrix]

@[simp, grind =] theorem relAt_graftMatrix_zero_succ {X Ω : Type*} (ω : Ω) {n : ℕ}
    (M : ForestRepMatrixN X Ω n) (j : Fin n) :
    relAt (graftMatrix ω M) 0 j.succ = .ancH := by rw [relAt_eq_iff]; rfl

@[simp, grind =] theorem relAt_graftMatrix_succ_zero {X Ω : Type*} (ω : Ω) {n : ℕ}
    (M : ForestRepMatrixN X Ω n) (i : Fin n) :
    relAt (graftMatrix ω M) i.succ 0 = .zero := by rw [relAt_eq_iff]; rfl

@[simp, grind =] theorem relAt_graftMatrix_succ_succ {X Ω : Type*} (ω : Ω) {n : ℕ}
    (M : ForestRepMatrixN X Ω n) (i j : Fin n) :
    relAt (graftMatrix ω M) i.succ j.succ = relAt M i j := by
  rw [relAt_eq_iff]; simp [graftMatrix]

/-- Block-concatenation of forest-representable matrices `M₁` (size `m`) and `M₂` (size `n`),
placing `r` in the upper-right cross-block and `0` in the lower-left cross-block. -/
@[expose] def concatMatrix {X Ω : Type*} {m n : ℕ} (M₁ : ForestRepMatrixN X Ω m)
    (M₂ : ForestRepMatrixN X Ω n) : ForestRepMatrixN X Ω (m + n) :=
  ⟨Matrix.of fun r c ↦
      Fin.cases
        (if hr : r.val < m then M₁.1 ⟨r.val, hr⟩ 0 else M₂.1 ⟨r.val - m, by omega⟩ 0)
        (fun s ↦
          if hr : r.val < m then
            if hs : s.val < m then M₁.1 ⟨r.val, hr⟩ (⟨s.val, hs⟩ : Fin m).succ
            else Sum.inr .rightR
          else
            if hs : s.val < m then Sum.inr .zero
            else M₂.1 ⟨r.val - m, by omega⟩ (⟨s.val - m, by omega⟩ : Fin n).succ) c,
    by
      rw [isForestRepresentable_iff_trans]
      refine ⟨fun r ↦ ?_, fun r s hrs ↦ ?_, fun r ↦ ?_, fun r s hrs ↦ ?_,
        fun r s x hx hrs ↦ ?_, fun r s t hrs hst ↦ ?_⟩
      · simp only [Matrix.of_apply, Fin.cases_zero]; split_ifs with hr
        · exact M₁.2.col_zero ⟨r.val, hr⟩
        · exact M₂.2.col_zero ⟨r.val - m, by omega⟩
      · rw [Fin.lt_def] at hrs; simp only [Matrix.of_apply, Fin.cases_succ]; split_ifs with hr hs hs
        · exact M₁.2.below_diag (Fin.mk_lt_mk.mpr hrs)
        · omega
        · rfl
        · exact M₂.2.below_diag (Fin.mk_lt_mk.mpr (by omega))
      · simp only [Matrix.of_apply, Fin.cases_succ]; split_ifs with hr
        · exact M₁.2.diag ⟨r.val, hr⟩
        · exact M₂.2.diag ⟨r.val - m, by omega⟩
      · rw [Fin.lt_def] at hrs; simp only [Matrix.of_apply, Fin.cases_succ]; split_ifs with hr hs hs
        · exact M₁.2.above_diag (Fin.mk_lt_mk.mpr hrs)
        · exact Or.inr rfl
        · omega
        · exact M₂.2.above_diag (Fin.mk_lt_mk.mpr (by omega))
      · rw [Fin.lt_def] at hrs
        simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ] at hx ⊢
        split_ifs at hx ⊢ with hr hs
        · exact M₁.2.leafX_rightR hx (Fin.mk_lt_mk.mpr hrs)
        · rfl
        · omega
        · exact M₂.2.leafX_rightR hx (Fin.mk_lt_mk.mpr (by omega))
      · rw [Fin.lt_def] at hrs hst
        simp only [Matrix.of_apply, Fin.cases_succ]; split_ifs with hr hs ht ht hs ht ht
        · exact ⟨M₁.2.ancH_trans (Fin.mk_lt_mk.mpr hrs) (Fin.mk_lt_mk.mpr hst),
            M₁.2.rightR_right (Fin.mk_lt_mk.mpr hrs) (Fin.mk_lt_mk.mpr hst)⟩
        · refine ⟨fun _ h₂ ↦ ?_, fun _ ↦ rfl⟩; cases h₂
        · omega
        · refine ⟨fun h₁ _ ↦ ?_, fun _ ↦ rfl⟩; cases h₁
        · omega
        · omega
        · omega
        · exact ⟨M₂.2.ancH_trans (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega)),
            M₂.2.rightR_right (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))⟩⟩

/-- Decoration at row `r` of `concatMatrix M₁ M₂` split by `r.val < m`. -/
theorem decorAt_concatMatrix_val {X Ω : Type*} {m n : ℕ} (M₁ : ForestRepMatrixN X Ω m)
    (M₂ : ForestRepMatrixN X Ω n) (r : Fin (m + n)) :
    decorAt (concatMatrix M₁ M₂) r =
      if hr : r.val < m then decorAt M₁ ⟨r.val, hr⟩ else decorAt M₂ ⟨r.val - m, by omega⟩ := by
  rw [decorAt_eq_iff]; simp only [concatMatrix, Matrix.of_apply, Fin.cases_zero]
  split_ifs <;> simp

/-- Relation symbol at `(r, s)` of `concatMatrix M₁ M₂` split by `r.val < m` and `s.val < m`. -/
theorem relAt_concatMatrix_val {X Ω : Type*} {m n : ℕ} (M₁ : ForestRepMatrixN X Ω m)
    (M₂ : ForestRepMatrixN X Ω n) (r s : Fin (m + n)) :
    relAt (concatMatrix M₁ M₂) r s =
      if hr : r.val < m then
        if hs : s.val < m then relAt M₁ ⟨r.val, hr⟩ ⟨s.val, hs⟩ else .rightR
      else
        if hs : s.val < m then .zero
        else relAt M₂ ⟨r.val - m, by omega⟩ ⟨s.val - m, by omega⟩ := by
  rw [relAt_eq_iff]; simp only [concatMatrix, Matrix.of_apply, Fin.cases_succ]
  split_ifs <;> simp

@[simp, grind =] theorem decorAt_concatMatrix_castAdd {X Ω : Type*} {m n : ℕ}
    (M₁ : ForestRepMatrixN X Ω m) (M₂ : ForestRepMatrixN X Ω n) (i : Fin m) :
    decorAt (concatMatrix M₁ M₂) (Fin.castAdd n i) = decorAt M₁ i := by
  rw [decorAt_concatMatrix_val]; simp [i.isLt]

@[simp, grind =] theorem decorAt_concatMatrix_natAdd {X Ω : Type*} {m n : ℕ}
    (M₁ : ForestRepMatrixN X Ω m) (M₂ : ForestRepMatrixN X Ω n) (i' : Fin n) :
    decorAt (concatMatrix M₁ M₂) (Fin.natAdd m i') = decorAt M₂ i' := by
  rw [decorAt_concatMatrix_val]; simp [show ¬ (m + i'.val < m) by omega]

@[simp, grind =] theorem relAt_concatMatrix_castAdd_castAdd {X Ω : Type*} {m n : ℕ}
    (M₁ : ForestRepMatrixN X Ω m) (M₂ : ForestRepMatrixN X Ω n) (i j : Fin m) :
    relAt (concatMatrix M₁ M₂) (Fin.castAdd n i) (Fin.castAdd n j) = relAt M₁ i j := by
  rw [relAt_concatMatrix_val]; simp [i.isLt, j.isLt]

@[simp, grind =] theorem relAt_concatMatrix_castAdd_natAdd {X Ω : Type*} {m n : ℕ}
    (M₁ : ForestRepMatrixN X Ω m) (M₂ : ForestRepMatrixN X Ω n) (i : Fin m) (j' : Fin n) :
    relAt (concatMatrix M₁ M₂) (Fin.castAdd n i) (Fin.natAdd m j') = .rightR := by
  rw [relAt_concatMatrix_val]; simp [i.isLt, show ¬ (m + j'.val < m) by omega]

@[simp, grind =] theorem relAt_concatMatrix_natAdd_castAdd {X Ω : Type*} {m n : ℕ}
    (M₁ : ForestRepMatrixN X Ω m) (M₂ : ForestRepMatrixN X Ω n) (i' : Fin n) (j : Fin m) :
    relAt (concatMatrix M₁ M₂) (Fin.natAdd m i') (Fin.castAdd n j) = .zero := by
  rw [relAt_concatMatrix_val]; simp [j.isLt, show ¬ (m + i'.val < m) by omega]

@[simp, grind =] theorem relAt_concatMatrix_natAdd_natAdd {X Ω : Type*} {m n : ℕ}
    (M₁ : ForestRepMatrixN X Ω m) (M₂ : ForestRepMatrixN X Ω n) (i' j' : Fin n) :
    relAt (concatMatrix M₁ M₂) (Fin.natAdd m i') (Fin.natAdd m j') = relAt M₂ i' j' := by
  rw [relAt_concatMatrix_val]
  simp [show ¬ (m + i'.val < m) by omega, show ¬ (m + j'.val < m) by omega]

private theorem concatMatrix_empty_left {X Ω : Type*} {n : ℕ} (M : ForestRepMatrixN X Ω n) :
    concatMatrix emptyForestMatrix M = M.castWeight (Nat.zero_add n).symm := by
  refine ForestRepMatrixN.ext_decorAt_relAt (fun i ↦ ?_) (fun i j ↦ ?_)
  · rw [decorAt_concatMatrix_val, decorAt_castWeight]; simp; congr 1
  · rw [relAt_concatMatrix_val, relAt_castWeight]; simp; congr 1

private theorem concatMatrix_empty_right {X Ω : Type*} {n : ℕ} (M : ForestRepMatrixN X Ω n) :
    concatMatrix M emptyForestMatrix = M.castWeight (Nat.add_zero n).symm := by
  refine ForestRepMatrixN.ext_decorAt_relAt (fun i ↦ ?_) (fun i j ↦ ?_)
  · rw [decorAt_concatMatrix_val, decorAt_castWeight]; simp [show i.val < n by omega]
  · rw [relAt_concatMatrix_val, relAt_castWeight]
    simp [show i.val < n by omega, show j.val < n by omega]

private theorem concatMatrix_assoc {X Ω : Type*} {k m n : ℕ}
    (M₁ : ForestRepMatrixN X Ω k) (M₂ : ForestRepMatrixN X Ω m) (M₃ : ForestRepMatrixN X Ω n) :
    concatMatrix (concatMatrix M₁ M₂) M₃ =
      (concatMatrix M₁ (concatMatrix M₂ M₃)).castWeight (Nat.add_assoc k m n).symm := by
  refine ForestRepMatrixN.ext_decorAt_relAt (fun r ↦ ?_) (fun r s ↦ ?_)
  · simp only [decorAt_concatMatrix_val, decorAt_castWeight, Fin.val_cast]
    split_ifs <;> first | rfl | omega | (congr 1; apply Fin.ext; simp; omega)
  · simp only [relAt_concatMatrix_val, relAt_castWeight, Fin.val_cast]
    split_ifs <;> first | rfl | omega | (congr 1 <;> (apply Fin.ext; simp; omega))

/-- Casting the left block weight commutes with horizontal matrix concatenation. -/
theorem concatMatrix_castWeight_left {X Ω : Type*} {m₁ m₂ n : ℕ} (hm : m₁ = m₂)
    (M₁ : ForestRepMatrixN X Ω m₁) (M₂ : ForestRepMatrixN X Ω n) :
    concatMatrix (M₁.castWeight hm) M₂ = (concatMatrix M₁ M₂).castWeight (by omega) := by
  subst hm; simp

/-- Casting the right block weight commutes with horizontal matrix concatenation. -/
theorem concatMatrix_castWeight_right {X Ω : Type*} {m n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (M₁ : ForestRepMatrixN X Ω m) (M₂ : ForestRepMatrixN X Ω n₁) :
    concatMatrix M₁ (M₂.castWeight hn) = (concatMatrix M₁ M₂).castWeight (by omega) := by
  subst hn; simp

/-- Casting the child block weight commutes with root grafting on matrices. -/
theorem graftMatrix_castWeight {X Ω : Type*} (ω : Ω) {m n : ℕ} (hm : m = n)
    (M : ForestRepMatrixN X Ω m) :
    graftMatrix ω (M.castWeight hm) = (graftMatrix ω M).castWeight (by omega) := by
  subst hm; simp

mutual
  /-- Forest-representable matrix associated to a single decorated planar rooted tree `T`. -/
  @[expose] def toTreeMatrixN {X Ω : Type*} :
      (T : DecoratedTree X Ω) → ForestRepMatrixN X Ω T.weight
    | .leafX x => (leafXMatrix x).castWeight (DecoratedTree.weight_leafX x).symm
    | .nodeΩ ω cs =>
      (graftMatrix ω (toListMatrixN cs)).castWeight (DecoratedTree.weight_nodeΩ ω cs).symm

  /-- Forest-representable matrix associated to an ordered list of decorated trees `ts`. -/
  @[expose] def toListMatrixN {X Ω : Type*} :
      (ts : List (DecoratedTree X Ω)) → ForestRepMatrixN X Ω (ts.map DecoratedTree.weight).sum
    | [] => emptyForestMatrix
    | T :: ts =>
      (concatMatrix (toTreeMatrixN T) (toListMatrixN ts)).castWeight
        (by simp only [List.map_cons, List.sum_cons])
end

private theorem toListMatrixN_append {X Ω : Type*} (l₁ l₂ : List (DecoratedTree X Ω)) :
    toListMatrixN (l₁ ++ l₂) =
      (concatMatrix (toListMatrixN l₁) (toListMatrixN l₂)).castWeight
        (by rw [List.map_append, List.sum_append]) := by
  induction l₁ with
  | nil =>
    refine ForestRepMatrixN.ext_decorAt_relAt (fun i ↦ ?_) (fun i j ↦ ?_)
    · rw [decorAt_castWeight, decorAt_concatMatrix_val]
      simp only [List.nil_append, List.map_nil, List.sum_nil, Nat.not_lt_zero, ↓reduceDIte,
        Nat.sub_zero]; rfl
    · rw [relAt_castWeight, relAt_concatMatrix_val]
      simp only [List.nil_append, List.map_nil, List.sum_nil, Nat.not_lt_zero, ↓reduceDIte,
        Nat.sub_zero]; rfl
  | cons T ts ih =>
    simp only [List.cons_append, toListMatrixN]
    rw [ih, concatMatrix_castWeight_right, ForestRepMatrixN.castWeight_trans]
    refine ForestRepMatrixN.ext_decorAt_relAt (fun r ↦ ?_) (fun r s ↦ ?_)
    · simp only [decorAt_castWeight, decorAt_concatMatrix_val, Fin.val_cast]
      by_cases hr₁ : r.val < T.weight
      · have hr₂ : r.val < T.weight + (List.map DecoratedTree.weight ts).sum := by omega
        simp [hr₁, hr₂]
      · simp only [hr₁, ↓reduceDIte]
        by_cases hr₂ : r.val < T.weight + (List.map DecoratedTree.weight ts).sum
        · have hr₃ : r.val - T.weight < (List.map DecoratedTree.weight ts).sum := by omega
          simp [hr₂, hr₃]
        · have hr₃ : ¬ (r.val - T.weight < (List.map DecoratedTree.weight ts).sum) := by omega
          simp [hr₂, hr₃, Nat.sub_sub]
    · simp only [relAt_castWeight, relAt_concatMatrix_val, Fin.val_cast]
      by_cases hr₁ : r.val < T.weight <;> by_cases hs₁ : s.val < T.weight <;>
        by_cases hr₂ : r.val < T.weight + (List.map DecoratedTree.weight ts).sum <;>
        by_cases hs₂ : s.val < T.weight + (List.map DecoratedTree.weight ts).sum
      · simp [hr₁, hs₁, hr₂, hs₂]
      · omega
      · omega
      · omega
      · simp [hr₁, hs₁, hr₂, hs₂]
      · simp [hr₁, hs₁, hr₂, hs₂]
      · omega
      · omega
      · simp [hr₁, hs₁, hr₂, hs₂]
      · omega
      · simp [hr₁, hs₁, hr₂, hs₂]
      · omega
      · have hr₃ : r.val - T.weight < (List.map DecoratedTree.weight ts).sum := by omega
        have hs₃ : s.val - T.weight < (List.map DecoratedTree.weight ts).sum := by omega
        simp [hr₁, hs₁, hr₂, hs₂, hr₃, hs₃]
      · have hr₃ : r.val - T.weight < (List.map DecoratedTree.weight ts).sum := by omega
        have hs₃ : ¬ (s.val - T.weight < (List.map DecoratedTree.weight ts).sum) := by omega
        simp [hr₁, hs₁, hr₂, hs₂, hr₃, hs₃]
      · have hr₃ : ¬ (r.val - T.weight < (List.map DecoratedTree.weight ts).sum) := by omega
        have hs₃ : s.val - T.weight < (List.map DecoratedTree.weight ts).sum := by omega
        simp [hr₁, hs₁, hr₂, hs₂, hr₃, hs₃]
      · have hr₃ : ¬ (r.val - T.weight < (List.map DecoratedTree.weight ts).sum) := by omega
        have hs₃ : ¬ (s.val - T.weight < (List.map DecoratedTree.weight ts).sum) := by omega
        simp [hr₁, hs₁, hr₂, hs₂, hr₃, hs₃, Nat.sub_sub]

/-- Forest-representable matrix $M(F) \in \mathcal{FM}_{|V(F)|}(X, \Omega)$ of a decorated planar
rooted forest `F`. -/
@[expose] def toForestMatrixN {X Ω : Type*} (F : DecoratedForest X Ω) :
    ForestRepMatrixN X Ω F.weight :=
  (toListMatrixN F.toList).castWeight (DecoratedForest.weight_def F).symm

/-- Definitional unfolding of `toForestMatrixN`. -/
theorem toForestMatrixN_def {X Ω : Type*} (F : DecoratedForest X Ω) :
    toForestMatrixN F = (toListMatrixN F.toList).castWeight (DecoratedForest.weight_def F).symm :=
  rfl

/-- Bundled forest-representable matrix $M(F) \in \mathcal{FM}(X, \Omega)$ of `F`. -/
@[expose] def toForestMatrix {X Ω : Type*} (F : DecoratedForest X Ω) : ForestRepMatrix X Ω :=
  ⟨F.weight, toForestMatrixN F⟩

/-- Definitional unfolding of `toForestMatrix`. -/
theorem toForestMatrix_def {X Ω : Type*} (F : DecoratedForest X Ω) :
    toForestMatrix F = ⟨F.weight, toForestMatrixN F⟩ := rfl

@[simp, grind =] theorem fst_toForestMatrix {X Ω : Type*} (F : DecoratedForest X Ω) :
    (toForestMatrix F).1 = F.weight := rfl

@[simp, grind =] theorem snd_toForestMatrix {X Ω : Type*} (F : DecoratedForest X Ω) :
    (toForestMatrix F).2 = toForestMatrixN F := rfl

@[simp] theorem toForestMatrixN_one {X Ω : Type*} :
    toForestMatrixN (1 : DecoratedForest X Ω) =
      emptyForestMatrix.castWeight DecoratedForest.weight_one.symm :=
  eq_emptyForestMatrix _ ▸ (emptyForestMatrix.castWeight_rfl).symm

@[simp, grind =] theorem toForestMatrix_one {X Ω : Type*} :
    toForestMatrix (1 : DecoratedForest X Ω) = ⟨0, emptyForestMatrix⟩ :=
  ForestRepMatrix.ext_iff.mpr ⟨DecoratedForest.weight_one, eq_emptyForestMatrix _⟩

private theorem toListMatrixN_singleton {X Ω : Type*} (T : DecoratedTree X Ω) :
    toListMatrixN [T] =
      (toTreeMatrixN T).castWeight (by simp) := by
  refine ForestRepMatrixN.ext_decorAt_relAt (fun i ↦ ?_) (fun i j ↦ ?_)
  · rw [toListMatrixN, decorAt_castWeight, decorAt_concatMatrix_val, decorAt_castWeight]
    have hi : i.val < T.weight := by
      have := i.isLt; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero] at this; exact this
    split_ifs with h
    · exact congrArg (decorAt (toTreeMatrixN T)) (Fin.ext rfl)
    · exfalso; simp only [Fin.val_cast] at h; exact h hi
  · rw [toListMatrixN, relAt_castWeight, relAt_concatMatrix_val, relAt_castWeight]
    have hi : i.val < T.weight := by
      have := i.isLt; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero] at this; exact this
    have hj : j.val < T.weight := by
      have := j.isLt; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero] at this; exact this
    split_ifs with h1 h2 h2
    · exact congrArg₂ (relAt (toTreeMatrixN T)) (Fin.ext rfl) (Fin.ext rfl)
    · exfalso; simp only [Fin.val_cast] at h2; exact h2 hj
    · exfalso; simp only [Fin.val_cast] at h1; exact h1 hi
    · exfalso; simp only [Fin.val_cast] at h1; exact h1 hi

private theorem toForestMatrixN_eq_cast_singleton {X Ω : Type*} (F : DecoratedForest X Ω)
    {T : DecoratedTree X Ω} (hfl : F.toList = [T]) :
    toForestMatrixN F = (toTreeMatrixN T).castWeight
      (by rw [DecoratedForest.weight_def, hfl]; simp) := by
  have hwF : F.weight = T.weight := by rw [DecoratedForest.weight_def, hfl]; simp
  have h1 : toListMatrixN F.toList = (toTreeMatrixN T).castWeight (by rw [hfl]; simp) := by
    revert hfl; generalize F.toList = ts; rintro rfl; exact toListMatrixN_singleton T
  refine ForestRepMatrixN.ext_decorAt_relAt (fun i ↦ ?_) (fun i j ↦ ?_)
  · rw [toForestMatrixN, decorAt_castWeight, h1, decorAt_castWeight, decorAt_castWeight]
    exact congrArg (decorAt (toTreeMatrixN T)) (Fin.ext rfl)
  · rw [toForestMatrixN, relAt_castWeight, h1, relAt_castWeight, relAt_castWeight]
    exact congrArg₂ (relAt (toTreeMatrixN T)) (Fin.ext rfl) (Fin.ext rfl)

theorem toForestMatrixN_leafXForest {X Ω : Type*} (x : X) :
    toForestMatrixN (leafXForest (Ω := Ω) x) =
      (leafXMatrix x).castWeight (DecoratedForest.weight_leafXForest x).symm := by
  rw [toForestMatrixN_eq_cast_singleton (leafXForest x) (by rfl), toTreeMatrixN,
    ForestRepMatrixN.castWeight_trans]

@[simp, grind =] theorem toForestMatrix_leafXForest {X Ω : Type*} (x : X) :
    toForestMatrix (leafXForest (Ω := Ω) x) = ⟨1, leafXMatrix x⟩ :=
  ForestRepMatrix.ext_iff.mpr ⟨DecoratedForest.weight_leafXForest x, by
    rw [toForestMatrixN_leafXForest, ForestRepMatrixN.castWeight_trans,
      ForestRepMatrixN.castWeight_rfl]⟩

theorem toForestMatrixN_graftForest {X Ω : Type*} (ω : Ω) (F : DecoratedForest X Ω) :
    toForestMatrixN (graftForest ω F) =
      (graftMatrix ω (toForestMatrixN F)).castWeight
        (DecoratedForest.weight_graftForest ω F).symm := by
  rw [toForestMatrixN_eq_cast_singleton (graftForest ω F) (by rfl), toTreeMatrixN,
    ForestRepMatrixN.castWeight_trans]
  refine ForestRepMatrixN.ext_decorAt_relAt (fun i ↦ ?_) (fun i j ↦ ?_)
  · rw [decorAt_castWeight, decorAt_castWeight]
    let k0 : Fin ((F.toList.map DecoratedTree.weight).sum + 1) :=
      i.cast (by rw [DecoratedForest.weight_graftForest, DecoratedForest.weight_def])
    rcases Fin.eq_zero_or_eq_succ k0 with hk0 | ⟨a, hk0⟩
    · have hz : i.cast (DecoratedForest.weight_graftForest ω F) = 0 :=
        Fin.ext (by simpa [k0] using congrArg Fin.val hk0)
      change decorAt (graftMatrix ω (toListMatrixN F.toList)) k0 = _
      rw [hk0, hz, decorAt_graftMatrix_zero, decorAt_graftMatrix_zero]
    · have hs : i.cast (DecoratedForest.weight_graftForest ω F) =
          Fin.succ (a.cast (DecoratedForest.weight_def F).symm) :=
        Fin.ext (by simpa [k0] using congrArg Fin.val hk0)
      change decorAt (graftMatrix ω (toListMatrixN F.toList)) k0 = _
      rw [hk0, hs, decorAt_graftMatrix_succ, decorAt_graftMatrix_succ, toForestMatrixN,
        decorAt_castWeight]
      exact congrArg (decorAt (toListMatrixN F.toList)) (Fin.ext rfl)
  · rw [relAt_castWeight, relAt_castWeight]
    let k0 : Fin ((F.toList.map DecoratedTree.weight).sum + 1) :=
      i.cast (by rw [DecoratedForest.weight_graftForest, DecoratedForest.weight_def])
    let l0 : Fin ((F.toList.map DecoratedTree.weight).sum + 1) :=
      j.cast (by rw [DecoratedForest.weight_graftForest, DecoratedForest.weight_def])
    change relAt (graftMatrix ω (toListMatrixN F.toList)) k0 l0 = _
    rcases Fin.eq_zero_or_eq_succ k0 with hk0 | ⟨a, hk0⟩ <;>
      rcases Fin.eq_zero_or_eq_succ l0 with hl0 | ⟨b, hl0⟩
    · have hiz : i.cast (DecoratedForest.weight_graftForest ω F) = 0 :=
        Fin.ext (by simpa [k0] using congrArg Fin.val hk0)
      have hjz : j.cast (DecoratedForest.weight_graftForest ω F) = 0 :=
        Fin.ext (by simpa [l0] using congrArg Fin.val hl0)
      rw [hk0, hl0, hiz, hjz, relAt_diag, relAt_diag]
    · have hiz : i.cast (DecoratedForest.weight_graftForest ω F) = 0 :=
        Fin.ext (by simpa [k0] using congrArg Fin.val hk0)
      have hjs : j.cast (DecoratedForest.weight_graftForest ω F) =
          Fin.succ (b.cast (DecoratedForest.weight_def F).symm) :=
        Fin.ext (by simpa [l0] using congrArg Fin.val hl0)
      rw [hk0, hl0, hiz, hjs, relAt_graftMatrix_zero_succ, relAt_graftMatrix_zero_succ]
    · have his : i.cast (DecoratedForest.weight_graftForest ω F) =
          Fin.succ (a.cast (DecoratedForest.weight_def F).symm) :=
        Fin.ext (by simpa [k0] using congrArg Fin.val hk0)
      have hjz : j.cast (DecoratedForest.weight_graftForest ω F) = 0 :=
        Fin.ext (by simpa [l0] using congrArg Fin.val hl0)
      rw [hk0, hl0, his, hjz, relAt_graftMatrix_succ_zero, relAt_graftMatrix_succ_zero]
    · have his : i.cast (DecoratedForest.weight_graftForest ω F) =
          Fin.succ (a.cast (DecoratedForest.weight_def F).symm) :=
        Fin.ext (by simpa [k0] using congrArg Fin.val hk0)
      have hjs : j.cast (DecoratedForest.weight_graftForest ω F) =
          Fin.succ (b.cast (DecoratedForest.weight_def F).symm) :=
        Fin.ext (by simpa [l0] using congrArg Fin.val hl0)
      rw [hk0, hl0, his, hjs, relAt_graftMatrix_succ_succ, relAt_graftMatrix_succ_succ,
        toForestMatrixN, relAt_castWeight]
      exact congrArg₂ (relAt (toListMatrixN F.toList)) (Fin.ext rfl) (Fin.ext rfl)

@[simp, grind =] theorem toForestMatrix_graftForest {X Ω : Type*} (ω : Ω)
    (F : DecoratedForest X Ω) :
    toForestMatrix (graftForest ω F) = ⟨F.weight + 1, graftMatrix ω (toForestMatrixN F)⟩ :=
  ForestRepMatrix.ext_iff.mpr ⟨DecoratedForest.weight_graftForest ω F, by
    rw [toForestMatrixN_graftForest, ForestRepMatrixN.castWeight_trans,
      ForestRepMatrixN.castWeight_rfl]⟩

@[simp, grind =] theorem toForestMatrix_leafΩForest {X Ω : Type*} (ω : Ω) :
    toForestMatrix (leafΩForest (X := X) ω) = ⟨1, graftMatrix ω emptyForestMatrix⟩ := by
  rw [← graftForest_one, toForestMatrix_graftForest]
  refine ForestRepMatrix.ext_iff.mpr ⟨DecoratedForest.weight_one ▸ rfl, ?_⟩
  rw [toForestMatrixN_one, graftMatrix_castWeight, ForestRepMatrixN.castWeight_trans,
    ForestRepMatrixN.castWeight_rfl]

theorem toForestMatrixN_mul {X Ω : Type*} (F₁ F₂ : DecoratedForest X Ω) :
    toForestMatrixN (F₁ * F₂) =
      (concatMatrix (toForestMatrixN F₁) (toForestMatrixN F₂)).castWeight
        (DecoratedForest.weight_mul F₁ F₂).symm := by
  have h1 : toListMatrixN (F₁.toList ++ F₂.toList) =
      (concatMatrix (toForestMatrixN F₁) (toForestMatrixN F₂)).castWeight
        (by rw [List.map_append, List.sum_append, ← DecoratedForest.weight_def,
          ← DecoratedForest.weight_def]) := by
    simp only [toForestMatrixN]
    rw [toListMatrixN_append, concatMatrix_castWeight_left, concatMatrix_castWeight_right,
      ForestRepMatrixN.castWeight_trans, ForestRepMatrixN.castWeight_trans]
  refine ForestRepMatrixN.ext_decorAt_relAt (fun i ↦ ?_) (fun i j ↦ ?_)
  · have := congrArg (fun M ↦ decorAt M (i.cast (DecoratedForest.weight_def _))) h1
    simpa [toForestMatrixN] using this
  · have := congrArg
      (fun M ↦ relAt M (i.cast (DecoratedForest.weight_def _))
        (j.cast (DecoratedForest.weight_def _))) h1
    simpa [toForestMatrixN] using this

@[simp, grind =] theorem toForestMatrix_mul {X Ω : Type*} (F₁ F₂ : DecoratedForest X Ω) :
    toForestMatrix (F₁ * F₂) =
      ⟨F₁.weight + F₂.weight, concatMatrix (toForestMatrixN F₁) (toForestMatrixN F₂)⟩ :=
  ForestRepMatrix.ext_iff.mpr ⟨DecoratedForest.weight_mul F₁ F₂, by
    rw [toForestMatrixN_mul, ForestRepMatrixN.castWeight_trans,
      ForestRepMatrixN.castWeight_rfl]⟩

/-- Depth-first pre-order list of vertex decorations in `X ⊕ Ω` across a decorated forest `F`,
defined via `OrderedTree.preOrderLabels` on each component tree. -/
@[expose] def preOrderDecors {X Ω : Type*} (F : DecoratedForest X Ω) : List (X ⊕ Ω) :=
  (F.toList.map fun T ↦ T.toOrderedTree.preOrderLabels).flatten

@[simp, grind =] theorem preOrderDecors_one {X Ω : Type*} :
    preOrderDecors (1 : DecoratedForest X Ω) = [] := rfl

@[simp, grind =] theorem preOrderDecors_mul {X Ω : Type*} (F₁ F₂ : DecoratedForest X Ω) :
    preOrderDecors (F₁ * F₂) = preOrderDecors F₁ ++ preOrderDecors F₂ := by
  simp [preOrderDecors, List.flatten_append]

@[simp, grind =] theorem preOrderDecors_leafXForest {X Ω : Type*} (x : X) :
    preOrderDecors (leafXForest (Ω := Ω) x) = [Sum.inl x] := rfl

@[simp, grind =] theorem preOrderDecors_graftForest {X Ω : Type*} (ω : Ω)
    (F : DecoratedForest X Ω) :
    preOrderDecors (graftForest ω F) = Sum.inr ω :: preOrderDecors F := by
  simp only [preOrderDecors, graftForest_def, DecoratedForest.toList_ofTree, List.map_cons,
    List.map_nil, DecoratedTree.toOrderedTree_nodeΩ, OrderedTree.preOrderLabels_node,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.map_map]
  rfl

/-- The length of `preOrderDecors F` equals `F.weight`. -/
@[simp, grind =] theorem length_preOrderDecors {X Ω : Type*} (F : DecoratedForest X Ω) :
    (preOrderDecors F).length = F.weight := by
  induction F using DecoratedForest.operated_induction with
  | one => simp
  | leafX _ => simp
  | graft _ _ ih => simp [ih]
  | mul _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Decoration in `X ⊕ Ω` of the `i`-th vertex of `F` in depth-first pre-order. -/
@[expose] def vertexDecor {X Ω : Type*} (F : DecoratedForest X Ω) (i : Fin F.weight) : X ⊕ Ω :=
  (preOrderDecors F)[i.val]'(by rw [length_preOrderDecors]; exact i.isLt)

/-- Definitional characterization of `vertexDecor`. -/
theorem vertexDecor_def {X Ω : Type*} (F : DecoratedForest X Ω) (i : Fin F.weight) :
    vertexDecor F i =
      (preOrderDecors F)[i.val]'(by rw [length_preOrderDecors]; exact i.isLt) := rfl

mutual
  /-- Structural ancestor relation on 0-indexed pre-order vertex indices of a single tree. -/
  def IsTreeAncestorIdx {X Ω : Type*} : DecoratedTree X Ω → ℕ → ℕ → Prop
    | .leafX _, i, j => i = 0 ∧ j = 0
    | .nodeΩ _ cs, 0, j => j < (cs.map DecoratedTree.weight).sum + 1
    | .nodeΩ _ _, _ + 1, 0 => False
    | .nodeΩ _ cs, i + 1, j + 1 => IsListAncestorIdx cs i j

  /-- Structural ancestor relation on 0-indexed pre-order vertex indices of a tree list. -/
  def IsListAncestorIdx {X Ω : Type*} : List (DecoratedTree X Ω) → ℕ → ℕ → Prop
    | [], _, _ => False
    | T :: ts, i, j =>
      if i < T.weight then if j < T.weight then IsTreeAncestorIdx T i j else False
      else if j < T.weight then False else IsListAncestorIdx ts (i - T.weight) (j - T.weight)
end

mutual
  /-- Structural planar left-to-right relation on 0-indexed vertex indices of a single tree. -/
  def IsTreeRightIdx {X Ω : Type*} : DecoratedTree X Ω → ℕ → ℕ → Prop
    | .leafX _, i, j => i = 0 ∧ j = 0
    | .nodeΩ _ _, 0, 0 => True
    | .nodeΩ _ _, 0, _ + 1 => False
    | .nodeΩ _ _, _ + 1, 0 => False
    | .nodeΩ _ cs, i + 1, j + 1 => IsListRightIdx cs i j

  /-- Structural planar left-to-right relation on 0-indexed vertex indices of a tree list. -/
  def IsListRightIdx {X Ω : Type*} : List (DecoratedTree X Ω) → ℕ → ℕ → Prop
    | [], _, _ => False
    | T :: ts, i, j =>
      if i < T.weight then
        if j < T.weight then IsTreeRightIdx T i j
        else j < T.weight + (ts.map DecoratedTree.weight).sum
      else if j < T.weight then False else IsListRightIdx ts (i - T.weight) (j - T.weight)
end

/-- Ancestor-descendant relation $v_i \le_h v_j$ on the depth-first pre-order vertices
`Fin F.weight` of a decorated planar rooted forest `F`. -/
def IsAncestorVertex {X Ω : Type*} (F : DecoratedForest X Ω) (i j : Fin F.weight) : Prop :=
  IsListAncestorIdx F.toList i.val j.val

/-- Planar left-to-right relation $v_i \le_r v_j$ on the depth-first pre-order vertices
`Fin F.weight` of `F`. -/
def IsRightOfVertex {X Ω : Type*} (F : DecoratedForest X Ω) (i j : Fin F.weight) : Prop :=
  IsListRightIdx F.toList i.val j.val

/-- Column `0` of `toForestMatrixN F` records the depth-first pre-order vertex decorations of
`F`. -/
@[simp, grind =] theorem decorAt_toForestMatrixN {X Ω : Type*} (F : DecoratedForest X Ω)
    (i : Fin F.weight) : decorAt (toForestMatrixN F) i = vertexDecor F i := by
  induction F using DecoratedForest.operated_induction with
  | one => exact Fin.elim0 (i.cast DecoratedForest.weight_one)
  | leafX x =>
    rw [toForestMatrixN_leafXForest, decorAt_castWeight, decorAt_leafXMatrix]
    have hw := DecoratedForest.weight_leafXForest (Ω := Ω) x
    have hi : i.val = 0 := by have := i.isLt; omega
    simp [vertexDecor, hi]
  | graft ω G ih =>
    rw [toForestMatrixN_graftForest, decorAt_castWeight]
    let i' : Fin (G.weight + 1) := i.cast (DecoratedForest.weight_graftForest ω G)
    have hpre : preOrderDecors (graftForest ω G) = Sum.inr ω :: preOrderDecors G :=
      preOrderDecors_graftForest ω G
    have hRHS : vertexDecor (graftForest ω G) i =
        (Sum.inr ω :: preOrderDecors G)[i'.val]'(by
          simp only [List.length_cons, length_preOrderDecors]; exact i'.isLt) := by
      simp only [vertexDecor_def]; congr 1
    change decorAt (graftMatrix ω (toForestMatrixN G)) i' = vertexDecor (graftForest ω G) i
    rw [hRHS]
    refine Fin.cases ?_ (fun j ↦ ?_) i'
    · rfl
    · rw [decorAt_graftMatrix_succ, ih j, vertexDecor_def]; rfl
  | mul F₁ F₂ ih₁ ih₂ =>
    have hw := DecoratedForest.weight_mul F₁ F₂
    have hi_lt := i.isLt
    rw [toForestMatrixN_mul, decorAt_castWeight, decorAt_concatMatrix_val]
    simp only [Fin.val_cast]; split_ifs with hi
    · rw [ih₁ ⟨i.val, hi⟩]; simp only [vertexDecor, preOrderDecors_mul]
      rw [List.getElem_append_left (by rw [length_preOrderDecors]; exact hi)]
    · rw [ih₂ ⟨i.val - F₁.weight, by omega⟩]; simp only [vertexDecor, preOrderDecors_mul]
      rw [List.getElem_append_right (by rw [length_preOrderDecors]; omega)]
      congr 1; rw [length_preOrderDecors]

@[simp, grind =] theorem toForestMatrixN_col_zero {X Ω : Type*} (F : DecoratedForest X Ω)
    (i : Fin F.weight) : (toForestMatrixN F).1 i 0 = Sum.inl (vertexDecor F i) := by
  rw [← inl_decorAt, decorAt_toForestMatrixN]

theorem toForestMatrixN_below_diag {X Ω : Type*} (F : DecoratedForest X Ω)
    {i j : Fin F.weight} (hij : j < i) :
    (toForestMatrixN F).1 i j.succ = Sum.inr .zero := (toForestMatrixN F).2.below_diag hij

@[simp, grind =] theorem toForestMatrixN_diag {X Ω : Type*} (F : DecoratedForest X Ω)
    (i : Fin F.weight) : (toForestMatrixN F).1 i i.succ = Sum.inr .eqSym :=
  (toForestMatrixN F).2.diag i

private theorem listAncestor_and_right_iff {X Ω : Type*} (ts : List (DecoratedTree X Ω)) :
    ∀ (i j : Fin (ts.map DecoratedTree.weight).sum),
      (IsListAncestorIdx ts i.val j.val ↔
        i = j ∨ (i < j ∧ relAt (toListMatrixN ts) i j = .ancH)) ∧
      (IsListRightIdx ts i.val j.val ↔
        i = j ∨ (i < j ∧ relAt (toListMatrixN ts) i j = .rightR)) := by
  have hStep : ∀ (c : DecoratedTree X Ω) (ds : List (DecoratedTree X Ω)),
      (∀ i j : Fin c.weight,
        (IsTreeAncestorIdx c i.val j.val ↔
          i = j ∨ (i < j ∧ relAt (toTreeMatrixN c) i j = .ancH)) ∧
        (IsTreeRightIdx c i.val j.val ↔
          i = j ∨ (i < j ∧ relAt (toTreeMatrixN c) i j = .rightR))) →
      (∀ i j : Fin (ds.map DecoratedTree.weight).sum,
        (IsListAncestorIdx ds i.val j.val ↔
          i = j ∨ (i < j ∧ relAt (toListMatrixN ds) i j = .ancH)) ∧
        (IsListRightIdx ds i.val j.val ↔
          i = j ∨ (i < j ∧ relAt (toListMatrixN ds) i j = .rightR))) →
      ∀ i j : Fin ((c :: ds).map DecoratedTree.weight).sum,
        (IsListAncestorIdx (c :: ds) i.val j.val ↔
          i = j ∨ (i < j ∧ relAt (toListMatrixN (c :: ds)) i j = .ancH)) ∧
        (IsListRightIdx (c :: ds) i.val j.val ↔
          i = j ∨ (i < j ∧ relAt (toListMatrixN (c :: ds)) i j = .rightR)) := by
    intro c ds ihc ihd i j
    have hi_lt := i.isLt; have hj_lt := j.isLt
    simp only [List.map_cons, List.sum_cons] at hi_lt hj_lt
    simp only [IsListAncestorIdx, IsListRightIdx, toListMatrixN, relAt_castWeight,
      relAt_concatMatrix_val, Fin.val_cast]
    split_ifs with hi hj hj
    · obtain ⟨ha, hr⟩ := ihc ⟨i.val, hi⟩ ⟨j.val, hj⟩
      rw [ha, hr]
      have heq : (⟨i.val, hi⟩ : Fin c.weight) = ⟨j.val, hj⟩ ↔ i = j := by simp [Fin.ext_iff]
      have hlt : ((⟨i.val, hi⟩ : Fin c.weight) < ⟨j.val, hj⟩) ↔ i < j := Iff.rfl
      rw [heq, hlt]; exact ⟨Iff.rfl, Iff.rfl⟩
    · have hne : i ≠ j := fun h ↦ by subst h; exact hj hi
      have hlt : i < j := Fin.mk_lt_mk.mpr (by omega)
      simp [hne, hlt, hj_lt]
    · have hne : i ≠ j := fun h ↦ by subst h; exact hi hj
      have hnlt : ¬ (i < j) := not_lt.mpr (Fin.mk_le_mk.mpr (by omega))
      simp [hne, hnlt]
    · obtain ⟨ha, hr⟩ := ihd ⟨i.val - c.weight, by omega⟩ ⟨j.val - c.weight, by omega⟩
      rw [ha, hr]
      have heq : (⟨i.val - c.weight, by omega⟩ : Fin (ds.map DecoratedTree.weight).sum) =
          ⟨j.val - c.weight, by omega⟩ ↔ i = j := by
        simp only [Fin.ext_iff]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      have hlt : ((⟨i.val - c.weight, by omega⟩ : Fin (ds.map DecoratedTree.weight).sum) <
          ⟨j.val - c.weight, by omega⟩) ↔ i < j := by
        simp only [Fin.lt_def]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      rw [heq, hlt]; exact ⟨Iff.rfl, Iff.rfl⟩
  have hTree : ∀ (T : DecoratedTree X Ω) (i j : Fin T.weight),
      (IsTreeAncestorIdx T i.val j.val ↔
        i = j ∨ (i < j ∧ relAt (toTreeMatrixN T) i j = .ancH)) ∧
      (IsTreeRightIdx T i.val j.val ↔
        i = j ∨ (i < j ∧ relAt (toTreeMatrixN T) i j = .rightR)) := by
    intro T; induction T with
    | leafX x =>
      intro i j
      have hw := DecoratedTree.weight_leafX (Ω := Ω) x
      have hi : i.val = 0 := by have := i.isLt; omega
      have hj : j.val = 0 := by have := j.isLt; omega
      obtain rfl : i = j := Fin.ext (hi.trans hj.symm)
      have ha : IsTreeAncestorIdx (DecoratedTree.leafX (Ω := Ω) x) i.val i.val := ⟨hi, hi⟩
      have hr : IsTreeRightIdx (DecoratedTree.leafX (Ω := Ω) x) i.val i.val := ⟨hi, hi⟩
      exact ⟨⟨fun _ ↦ Or.inl rfl, fun _ ↦ ha⟩, ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hr⟩⟩
    | nodeΩ ω cs ih =>
      have hcs : ∀ i j : Fin (cs.map DecoratedTree.weight).sum,
          (IsListAncestorIdx cs i.val j.val ↔
            i = j ∨ (i < j ∧ relAt (toListMatrixN cs) i j = .ancH)) ∧
          (IsListRightIdx cs i.val j.val ↔
            i = j ∨ (i < j ∧ relAt (toListMatrixN cs) i j = .rightR)) := by
        induction cs with
        | nil => intro i; exact Fin.elim0 i
        | cons c ds ihds =>
          exact hStep c ds (ih c List.mem_cons_self)
            (ihds fun d hd ↦ ih d (List.mem_cons_of_mem c hd))
      intro i j
      let i' : Fin ((cs.map DecoratedTree.weight).sum + 1) :=
        i.cast (DecoratedTree.weight_nodeΩ ω cs)
      let j' : Fin ((cs.map DecoratedTree.weight).sum + 1) :=
        j.cast (DecoratedTree.weight_nodeΩ ω cs)
      have heq : (i = j) ↔ (i' = j') := by simp [i', j', Fin.ext_iff]
      have hlt : (i < j) ↔ (i' < j') := Iff.rfl
      simp only [toTreeMatrixN, relAt_castWeight]
      change (IsTreeAncestorIdx _ i'.val j'.val ↔ i = j ∨ (i < j ∧ relAt _ i' j' = .ancH)) ∧
        (IsTreeRightIdx _ i'.val j'.val ↔ i = j ∨ (i < j ∧ relAt _ i' j' = .rightR))
      rw [heq, hlt]
      refine Fin.cases ?_ (fun a ↦ ?_) i' <;> refine Fin.cases ?_ (fun b ↦ ?_) j'
      · simp [IsTreeAncestorIdx, IsTreeRightIdx]
      · simp only [IsTreeAncestorIdx, IsTreeRightIdx, Fin.val_zero, Fin.val_succ]
        refine ⟨⟨fun _ ↦ Or.inr ⟨Fin.succ_pos b, by simp [relAt_graftMatrix_zero_succ]⟩,
            fun _ ↦ Nat.succ_lt_succ b.isLt⟩,
          ⟨fun h ↦ False.elim h,
            fun h ↦ h.elim (fun heq ↦ absurd heq.symm (Fin.succ_ne_zero b))
              (fun ⟨_, hr⟩ ↦ by simp [relAt_graftMatrix_zero_succ] at hr)⟩⟩
      · simp [IsTreeAncestorIdx, IsTreeRightIdx, Fin.succ_ne_zero]
      · simp only [Fin.val_succ, IsTreeAncestorIdx, IsTreeRightIdx, Fin.succ_inj,
          Fin.succ_lt_succ_iff, relAt_graftMatrix_succ_succ]
        exact hcs a b
  induction ts with
  | nil => intro i; exact Fin.elim0 i
  | cons c ds ihds => exact hStep c ds (hTree c) ihds

/-- `IsAncestorVertex F i j` holds iff `i = j` or `i < j` and `M(F)_{i, j} = h`. -/
theorem isAncestorVertex_iff_relAt {X Ω : Type*} (F : DecoratedForest X Ω)
    (i j : Fin F.weight) :
    IsAncestorVertex F i j ↔ i = j ∨ (i < j ∧ relAt (toForestMatrixN F) i j = .ancH) := by
  simpa [IsAncestorVertex, toForestMatrixN, Fin.ext_iff] using
    (listAncestor_and_right_iff F.toList
      (i.cast (DecoratedForest.weight_def F)) (j.cast (DecoratedForest.weight_def F))).1

/-- `IsRightOfVertex F i j` holds iff `i = j` or `i < j` and `M(F)_{i, j} = r`. -/
theorem isRightOfVertex_iff_relAt {X Ω : Type*} (F : DecoratedForest X Ω)
    (i j : Fin F.weight) :
    IsRightOfVertex F i j ↔ i = j ∨ (i < j ∧ relAt (toForestMatrixN F) i j = .rightR) := by
  simpa [IsRightOfVertex, toForestMatrixN, Fin.ext_iff] using
    (listAncestor_and_right_iff F.toList
      (i.cast (DecoratedForest.weight_def F)) (j.cast (DecoratedForest.weight_def F))).2

/-- For `i < j`, `M(F)_{i, j} = h` if and only if $v_i \le_h v_j$. -/
theorem toForestMatrixN_ancH_iff {X Ω : Type*} (F : DecoratedForest X Ω)
    {i j : Fin F.weight} (hij : i < j) :
    (toForestMatrixN F).1 i j.succ = Sum.inr .ancH ↔ IsAncestorVertex F i j := by
  rw [isAncestorVertex_iff_relAt, ← relAt_eq_iff]
  exact ⟨fun h ↦ Or.inr ⟨hij, h⟩,
    fun h ↦ h.elim (fun heq ↦ absurd (heq ▸ hij) (lt_irrefl _)) And.right⟩

/-- For `i < j`, `M(F)_{i, j} = r` if and only if $v_i \le_r v_j$. -/
theorem toForestMatrixN_rightR_iff {X Ω : Type*} (F : DecoratedForest X Ω)
    {i j : Fin F.weight} (hij : i < j) :
    (toForestMatrixN F).1 i j.succ = Sum.inr .rightR ↔ IsRightOfVertex F i j := by
  rw [isRightOfVertex_iff_relAt, ← relAt_eq_iff]
  exact ⟨fun h ↦ Or.inr ⟨hij, h⟩,
    fun h ↦ h.elim (fun heq ↦ absurd (heq ▸ hij) (lt_irrefl _)) And.right⟩

/-- Any two vertices comparable for both $\le_h$ and $\le_r$ are equal. -/
theorem eq_of_ancestor_and_rightOf {X Ω : Type*} (F : DecoratedForest X Ω) {i j : Fin F.weight}
    (hh : IsAncestorVertex F i j ∨ IsAncestorVertex F j i)
    (hr : IsRightOfVertex F i j ∨ IsRightOfVertex F j i) : i = j := by
  by_contra hne
  rw [isAncestorVertex_iff_relAt, isAncestorVertex_iff_relAt] at hh
  rw [isRightOfVertex_iff_relAt, isRightOfVertex_iff_relAt] at hr
  rcases hh with (rfl | ⟨hij, h₁⟩) | (rfl | ⟨hji, h₁⟩)
  · exact hne rfl
  · rcases hr with (rfl | ⟨_, h₂⟩) | (hh' | ⟨hji', _⟩)
    · exact hne rfl
    · rw [h₁] at h₂; cases h₂
    · exact hne hh'.symm
    · exact lt_irrefl _ (hij.trans hji')
  · exact hne rfl
  · rcases hr with (rfl | ⟨hij', _⟩) | (hh' | ⟨_, h₂⟩)
    · exact hne rfl
    · exact lt_irrefl _ (hji.trans hij')
    · exact hne hh'.symm
    · rw [h₁] at h₂; cases h₂

/-- The union $\le_{h,r} = {\le_h} \cup {\le_r}$ coincides with the canonical total order `≤` on
`Fin F.weight`. -/
theorem le_iff_ancestor_or_rightOf {X Ω : Type*} (F : DecoratedForest X Ω)
    (i j : Fin F.weight) : i ≤ j ↔ IsAncestorVertex F i j ∨ IsRightOfVertex F i j := by
  rw [isAncestorVertex_iff_relAt, isRightOfVertex_iff_relAt]
  rcases lt_trichotomy i j with hij | rfl | hji
  · refine ⟨fun _ ↦ ?_, fun _ ↦ hij.le⟩
    rcases relAt_of_lt (toForestMatrixN F) hij with h | h
    · exact Or.inl (Or.inr ⟨hij, h⟩)
    · exact Or.inr (Or.inr ⟨hij, h⟩)
  · simp
  · simp [show ¬ (i ≤ j) from not_le.mpr hji, show i ≠ j from ne_of_gt hji,
      show ¬ (i < j) from not_lt.mpr hji.le]

/-- Reflexivity of the ancestor partial order $\le_h$ on `Fin F.weight`. -/
theorem isAncestorVertex_refl {X Ω : Type*} (F : DecoratedForest X Ω) (i : Fin F.weight) :
    IsAncestorVertex F i i :=
  (isAncestorVertex_iff_relAt F i i).mpr (Or.inl rfl)

/-- Antisymmetry of the ancestor partial order $\le_h$ on `Fin F.weight`. -/
theorem isAncestorVertex_antisymm {X Ω : Type*} (F : DecoratedForest X Ω) {i j : Fin F.weight}
    (hij : IsAncestorVertex F i j) (hji : IsAncestorVertex F j i) : i = j := by
  rw [isAncestorVertex_iff_relAt] at hij hji
  rcases hij with rfl | ⟨hlt, _⟩
  · rfl
  · rcases hji with rfl | ⟨hgt, _⟩
    · rfl
    · exact False.elim (lt_asymm hlt hgt)

/-- Transitivity of the ancestor partial order $\le_h$ on `Fin F.weight`. -/
theorem isAncestorVertex_trans {X Ω : Type*} (F : DecoratedForest X Ω) {i j k : Fin F.weight}
    (hij : IsAncestorVertex F i j) (hjk : IsAncestorVertex F j k) :
    IsAncestorVertex F i k := by
  rw [isAncestorVertex_iff_relAt] at hij hjk ⊢
  rcases hij with rfl | ⟨hij_lt, hij_rel⟩
  · exact hjk
  · rcases hjk with rfl | ⟨hjk_lt, hjk_rel⟩
    · exact Or.inr ⟨hij_lt, hij_rel⟩
    · refine Or.inr ⟨hij_lt.trans hjk_lt, (relAt_eq_iff (toForestMatrixN F) i k .ancH).mpr ?_⟩
      exact (toForestMatrixN F).2.ancH_trans hij_lt hjk_lt
        ((relAt_eq_iff (toForestMatrixN F) i j .ancH).mp hij_rel)
        ((relAt_eq_iff (toForestMatrixN F) j k .ancH).mp hjk_rel)

/-- Reflexivity of the planar left-to-right partial order $\le_r$ on `Fin F.weight`. -/
theorem isRightOfVertex_refl {X Ω : Type*} (F : DecoratedForest X Ω) (i : Fin F.weight) :
    IsRightOfVertex F i i :=
  (isRightOfVertex_iff_relAt F i i).mpr (Or.inl rfl)

/-- Antisymmetry of the planar left-to-right partial order $\le_r$ on `Fin F.weight`. -/
theorem isRightOfVertex_antisymm {X Ω : Type*} (F : DecoratedForest X Ω) {i j : Fin F.weight}
    (hij : IsRightOfVertex F i j) (hji : IsRightOfVertex F j i) : i = j := by
  rw [isRightOfVertex_iff_relAt] at hij hji
  rcases hij with rfl | ⟨hlt, _⟩
  · rfl
  · rcases hji with rfl | ⟨hgt, _⟩
    · rfl
    · exact False.elim (lt_asymm hlt hgt)

/-- Transitivity of the planar left-to-right partial order $\le_r$ on `Fin F.weight`. -/
theorem isRightOfVertex_trans {X Ω : Type*} (F : DecoratedForest X Ω) {i j k : Fin F.weight}
    (hij : IsRightOfVertex F i j) (hjk : IsRightOfVertex F j k) :
    IsRightOfVertex F i k := by
  rw [isRightOfVertex_iff_relAt] at hij hjk ⊢
  rcases hij with rfl | ⟨hij_lt, hij_rel⟩
  · exact hjk
  · rcases hjk with rfl | ⟨hjk_lt, _⟩
    · exact Or.inr ⟨hij_lt, hij_rel⟩
    · refine Or.inr ⟨hij_lt.trans hjk_lt, (relAt_eq_iff (toForestMatrixN F) i k .rightR).mpr ?_⟩
      exact (toForestMatrixN F).2.rightR_right hij_lt hjk_lt
        ((relAt_eq_iff (toForestMatrixN F) i j .rightR).mp hij_rel)

end Papers.arxiv_2508_18658
