module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Garimella, Austin Ebel, Brandon
   Reagen, "EinHops: Einsum Notation for Expressive Homomorphic Operations on RNS-CKKS Tensors",
   arXiv:2507.07972v1, https://arxiv.org/abs/2507.07972. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linter.Style

/-!
# Einsum Notation, 3-Step Decomposition, Zero-Padding, and Tree Multiplication
(Sections 2.2, 3, and 4.2 of `arXiv:2507.07972v1`)

This module formalizes the conceptual einsum semantics and FHE-friendly decomposition introduced
in Sections 2.2, 3, and 4.2 (`main.tex`, lines 248–405, 452–454):

- `EinsumSpec α k`: an explicit `k`-operand einsum equation labeling each operand's dimensions
  (`opAxes`) and the output dimensions (`outAxes`), allowing general einsums including repeated
  intra-operand labels (such as trace `"ii->"` and diagonal `"ii->i"`) and repeated output labels
  (such as `"i->ii"`), together with the EinHops canonical broadcast axis ordering
  `broadcastAxes = contractAxes ++ outAxes.dedup` (`main.tex:462`), placing all contraction
  dimensions outer and deduplicated output dimensions inner.
- Positional multi-indexed tensors `Tensor dim axes R := PosVal dim axes → R` and direct einsum
  semantics `evalEinsum`.
- The 3-step conceptual decomposition (`broadcastTensor` → `hadamardProd` → `reduceTensor`, plus
  `diagPlace` when `outAxes` has duplicates) and its exact equivalence to `evalEinsum`
  (`einsum_eq_three_step_decomp`, `main.tex:357`), plus invariance under arbitrary permutation of
  the contraction axis ordering.
- Zero-padding to larger (in particular power-of-two) dimensions (`zeroPadTensor`) and exact
  preservation of einsum semantics (`evalEinsum_zeroPad`, `main.tex:418, 484`).
- Balanced binary tree-based SIMD multiplication (`treeMul`) of `k` operand vectors, proving
  exact equivalence to pointwise `k`-ary products and exact multiplicative depth
  `treeMulDepth k = Nat.clog 2 k` (`main.tex:452–454`).

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_07972

/-! ### Einsum Specifications and Canonical Axis Orderings (`main.tex:251–264, 462`) -/

/-- An explicit `k`-operand einsum specification with axis labels in `α` (`main.tex:255`).
Repeated axis labels within an operand (e.g., trace `"ii->"`) or output (e.g., `"i->ii"`)
are permitted. -/
@[ext]
public structure EinsumSpec (α : Type*) (k : ℕ) where
  /-- Ordered axis labels for each operand `r : Fin k`. -/
  opAxes : Fin k → List α
  /-- Ordered axis labels for the output tensor. -/
  outAxes : List α
  /-- Every output axis label appears in at least one input operand. -/
  outAxes_subset : ∀ a ∈ outAxes, ∃ r, a ∈ opAxes r

/-- Deduplicated list of all axis labels appearing across the input operands (`main.tex:364`). -/
public def allAxes {α : Type*} [DecidableEq α] {k : ℕ} (spec : EinsumSpec α k) : List α :=
  ((List.finRange k).flatMap spec.opAxes).dedup

/-- Computational formula for `allAxes`. -/
public theorem allAxes_eq {α : Type*} [DecidableEq α] {k : ℕ} (spec : EinsumSpec α k) :
    allAxes spec = ((List.finRange k).flatMap spec.opAxes).dedup := by rfl

/-- Contraction axes: input axes omitted from `outAxes` (`main.tex:263, 321, 462`). -/
public def contractAxes {α : Type*} [DecidableEq α] {k : ℕ} (spec : EinsumSpec α k) : List α :=
  (allAxes spec).filter (fun a ↦ decide (a ∉ spec.outAxes))

/-- Computational formula for `contractAxes`. -/
public theorem contractAxes_eq {α : Type*} [DecidableEq α] {k : ℕ} (spec : EinsumSpec α k) :
    contractAxes spec = (allAxes spec).filter (fun a ↦ decide (a ∉ spec.outAxes)) := by rfl

/-- EinHops canonical broadcast axis ordering `contractAxes ++ outAxes.dedup`: contraction
dimensions are placed as outer dimensions and deduplicated output dimensions as inner dimensions
(`main.tex:462`). When `spec.outAxes.Nodup`, this equals `contractAxes spec ++ spec.outAxes`. -/
@[expose]
public def broadcastAxes {α : Type*} [DecidableEq α] {k : ℕ} (spec : EinsumSpec α k) : List α :=
  contractAxes spec ++ spec.outAxes.dedup

/-- Computational formula for `broadcastAxes`. -/
public theorem broadcastAxes_eq {α : Type*} [DecidableEq α] {k : ℕ} (spec : EinsumSpec α k) :
    broadcastAxes spec = contractAxes spec ++ spec.outAxes.dedup := by rfl

/-- When `spec.outAxes.Nodup`, `broadcastAxes spec = contractAxes spec ++ spec.outAxes`. -/
public theorem broadcastAxes_eq_append {α : Type*} [DecidableEq α] {k : ℕ}
    (spec : EinsumSpec α k) (hnd : spec.outAxes.Nodup) :
    broadcastAxes spec = contractAxes spec ++ spec.outAxes := by
  rw [broadcastAxes_eq spec, hnd.dedup]

/-- Dimensions present in `broadcastAxes` that must be inserted and broadcast for operand `r`
(`main.tex:367, 450`). -/
public def missingAxes {α : Type*} [DecidableEq α] {k : ℕ}
    (spec : EinsumSpec α k) (r : Fin k) : List α :=
  (broadcastAxes spec).filter (fun a ↦ decide (a ∉ spec.opAxes r))

/-- Membership characterization of `allAxes`. -/
public theorem mem_allAxes_iff {α : Type*} [DecidableEq α] {k : ℕ}
    (spec : EinsumSpec α k) (a : α) :
    a ∈ allAxes spec ↔ ∃ r : Fin k, a ∈ spec.opAxes r := by
  rw [allAxes_eq spec]
  simp only [List.mem_dedup, List.mem_flatMap, List.mem_finRange, true_and]

/-- `allAxes` has no duplicate labels. -/
public theorem allAxes_nodup {α : Type*} [DecidableEq α] {k : ℕ} (spec : EinsumSpec α k) :
    (allAxes spec).Nodup := by
  rw [allAxes_eq spec]
  exact List.nodup_dedup _

/-- Membership characterization of `contractAxes`. -/
public theorem mem_contractAxes_iff {α : Type*} [DecidableEq α] {k : ℕ}
    (spec : EinsumSpec α k) (a : α) :
    a ∈ contractAxes spec ↔ (∃ r : Fin k, a ∈ spec.opAxes r) ∧ a ∉ spec.outAxes := by
  rw [contractAxes_eq spec]
  simp only [List.mem_filter, mem_allAxes_iff, decide_eq_true_eq]

/-- `contractAxes` has no duplicate labels. -/
public theorem contractAxes_nodup {α : Type*} [DecidableEq α] {k : ℕ} (spec : EinsumSpec α k) :
    (contractAxes spec).Nodup :=
  (allAxes_nodup spec).filter _

/-- `contractAxes` and `outAxes` are disjoint. -/
public theorem disjoint_contractAxes_outAxes {α : Type*} [DecidableEq α] {k : ℕ}
    (spec : EinsumSpec α k) :
    (contractAxes spec).Disjoint spec.outAxes := by
  intro a haC haO
  exact ((mem_contractAxes_iff spec a).mp haC).2 haO

/-- `broadcastAxes` has no duplicate labels. -/
public theorem broadcastAxes_nodup {α : Type*} [DecidableEq α] {k : ℕ} (spec : EinsumSpec α k) :
    (broadcastAxes spec).Nodup :=
  List.nodup_append.mpr
    ⟨contractAxes_nodup spec, List.nodup_dedup _,
      fun _ ha _ hb h ↦ disjoint_contractAxes_outAxes spec ha
        (List.mem_dedup.mp (h ▸ hb))⟩

/-- Membership characterization of `broadcastAxes`: it contains every input axis label. -/
public theorem mem_broadcastAxes_iff {α : Type*} [DecidableEq α] {k : ℕ}
    (spec : EinsumSpec α k) (a : α) :
    a ∈ broadcastAxes spec ↔ ∃ r : Fin k, a ∈ spec.opAxes r := by
  unfold broadcastAxes
  rw [List.mem_append, mem_contractAxes_iff, List.mem_dedup]
  constructor
  · rintro (⟨h, _⟩ | ho)
    · exact h
    · exact spec.outAxes_subset a ho
  · intro h
    by_cases ho : a ∈ spec.outAxes
    · exact Or.inr ho
    · exact Or.inl ⟨h, ho⟩

/-- Every operand's axis list is contained in `broadcastAxes`. -/
public theorem opAxes_subset_broadcast {α : Type*} [DecidableEq α] {k : ℕ}
    (spec : EinsumSpec α k) (r : Fin k) :
    ∀ a ∈ spec.opAxes r, a ∈ broadcastAxes spec :=
  fun a ha ↦ (mem_broadcastAxes_iff spec a).mpr ⟨r, ha⟩

/-- `missingAxes` has no duplicate labels. -/
public theorem missingAxes_nodup {α : Type*} [DecidableEq α] {k : ℕ}
    (spec : EinsumSpec α k) (r : Fin k) :
    (missingAxes spec r).Nodup :=
  (broadcastAxes_nodup spec).filter _

/-- Membership characterization of `missingAxes`. -/
public theorem mem_missingAxes_iff {α : Type*} [DecidableEq α] {k : ℕ}
    (spec : EinsumSpec α k) (r : Fin k) (a : α) :
    a ∈ missingAxes spec r ↔ a ∈ broadcastAxes spec ∧ a ∉ spec.opAxes r := by
  change a ∈ (broadcastAxes spec).filter (fun b ↦ decide (b ∉ spec.opAxes r)) ↔ _
  simp only [List.mem_filter, decide_eq_true_eq]

/-! ### Multi-Indexed Tensors and Einsum Semantics (`main.tex:251–322`) -/

/-- A positional multi-index assigning to each axis position `i : Fin axes.length` a coordinate
in `Fin (dim axes[i])`, supporting repeated axis labels such as trace `"ii->"` (`main.tex:251`). -/
public abbrev PosVal {α : Type*} (dim : α → ℕ) (axes : List α) : Type _ :=
  (i : Fin axes.length) → Fin (dim axes[i])

/-- A label-keyed multi-index assigning to each distinct axis `a ∈ axes.toFinset` a coordinate in
`Fin (dim a.1)`. -/
public abbrev AxisVal {α : Type*} [DecidableEq α] (dim : α → ℕ) (axes : List α) : Type _ :=
  (a : axes.toFinset) → Fin (dim a.1)

/-- An `R`-valued multi-dimensional tensor indexed by positional coordinates along `axes` with
axis sizes `dim`. -/
public abbrev Tensor {α : Type*} (dim : α → ℕ) (axes : List α) (R : Type*) : Type _ :=
  PosVal dim axes → R

/-- Convert a label-keyed multi-index `AxisVal dim axes` into a positional multi-index
`PosVal dim axes`. -/
public def AxisVal.toPosVal {α : Type*} [DecidableEq α] {dim : α → ℕ} {axes : List α}
    (x : AxisVal dim axes) : PosVal dim axes :=
  fun i ↦ x ⟨axes[i], List.mem_toFinset.mpr (List.getElem_mem i.isLt)⟩

/-- Restrict a multi-index on `axes₂` to a subset of axes `axes₁`. -/
public def restrictVal {α : Type*} [DecidableEq α] {dim : α → ℕ} {axes₁ axes₂ : List α}
    (h : ∀ a ∈ axes₁, a ∈ axes₂) (x : AxisVal dim axes₂) : AxisVal dim axes₁ :=
  fun a ↦ x ⟨a.1, List.mem_toFinset.mpr (h a.1 (List.mem_toFinset.mp a.2))⟩

/-- Evaluation formula for `restrictVal`. -/
public theorem restrictVal_apply {α : Type*} [DecidableEq α] {dim : α → ℕ} {axes₁ axes₂ : List α}
    (h : ∀ a ∈ axes₁, a ∈ axes₂) (x : AxisVal dim axes₂) (a : axes₁.toFinset) :
    restrictVal h x a = x ⟨a.1, List.mem_toFinset.mpr (h a.1 (List.mem_toFinset.mp a.2))⟩ := by
  rfl

/-- Join multi-indices on `l₁` and `l₂` into a multi-index on `l₁ ++ l₂` (preferring `l₁` on any
overlap, and giving a bijection when `l₁.Disjoint l₂`). -/
public def joinVal {α : Type*} [DecidableEq α] {dim : α → ℕ} {l₁ l₂ : List α}
    (x₁ : AxisVal dim l₁) (x₂ : AxisVal dim l₂) : AxisVal dim (l₁ ++ l₂) :=
  fun a ↦
    if h : a.1 ∈ l₁ then x₁ ⟨a.1, List.mem_toFinset.mpr h⟩
    else x₂ ⟨a.1, List.mem_toFinset.mpr
      ((List.mem_append.mp (List.mem_toFinset.mp a.2)).resolve_left h)⟩

/-- Evaluating `joinVal x₁ x₂` on an axis in `l₁` returns the coordinate from `x₁`. -/
public theorem joinVal_apply_left {α : Type*} [DecidableEq α] {dim : α → ℕ} {l₁ l₂ : List α}
    (x₁ : AxisVal dim l₁) (x₂ : AxisVal dim l₂) (a : (l₁ ++ l₂).toFinset) (ha : a.1 ∈ l₁) :
    joinVal x₁ x₂ a = x₁ ⟨a.1, List.mem_toFinset.mpr ha⟩ := by
  unfold joinVal
  simp only [ha, ↓reduceDIte]

/-- Evaluating `joinVal x₁ x₂` on an axis not in `l₁` returns the coordinate from `x₂`. -/
public theorem joinVal_apply_right {α : Type*} [DecidableEq α] {dim : α → ℕ} {l₁ l₂ : List α}
    (x₁ : AxisVal dim l₁) (x₂ : AxisVal dim l₂) (a : (l₁ ++ l₂).toFinset) (ha : a.1 ∉ l₁) :
    joinVal x₁ x₂ a = x₂ ⟨a.1, List.mem_toFinset.mpr
      ((List.mem_append.mp (List.mem_toFinset.mp a.2)).resolve_left ha)⟩ := by
  unfold joinVal
  simp only [ha, ↓reduceDIte]

/-- Restricting `joinVal x₁ x₂` to the left block `l₁` recovers `x₁`. -/
public theorem restrictVal_joinVal_left {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {l₁ l₂ : List α} (x₁ : AxisVal dim l₁) (x₂ : AxisVal dim l₂) :
    restrictVal (fun _ ha ↦ List.mem_append_left l₂ ha) (joinVal x₁ x₂) = x₁ := by
  ext a
  have ha : a.1 ∈ l₁ := List.mem_toFinset.mp a.2
  simp only [restrictVal, joinVal, ha, ↓reduceDIte]

/-- Restricting `joinVal x₁ x₂` to the right block `l₂` recovers `x₂` when `l₁` and `l₂` are
disjoint. -/
public theorem restrictVal_joinVal_right {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {l₁ l₂ : List α} (hd : l₁.Disjoint l₂) (x₁ : AxisVal dim l₁) (x₂ : AxisVal dim l₂) :
    restrictVal (fun _ ha ↦ List.mem_append_right l₁ ha) (joinVal x₁ x₂) = x₂ := by
  ext a
  have ha₂ : a.1 ∈ l₂ := List.mem_toFinset.mp a.2
  have hna₁ : a.1 ∉ l₁ := fun ha₁ ↦ hd ha₁ ha₂
  simp only [restrictVal, joinVal, hna₁, ↓reduceDIte]

/-- Rejoining the left and right restrictions of `x : AxisVal dim (l₁ ++ l₂)` recovers `x`. -/
public theorem joinVal_restrictVal {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {l₁ l₂ : List α} (x : AxisVal dim (l₁ ++ l₂)) :
    joinVal (restrictVal (fun _ ha ↦ List.mem_append_left l₂ ha) x)
      (restrictVal (fun _ ha ↦ List.mem_append_right l₁ ha) x) = x := by
  ext a
  simp only [joinVal, restrictVal]
  split_ifs <;> rfl

/-- Bijection `AxisVal dim l₁ × AxisVal dim l₂ ≃ AxisVal dim (l₁ ++ l₂)` for disjoint lists. -/
public def joinValEquiv {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {l₁ l₂ : List α} (hd : l₁.Disjoint l₂) :
    AxisVal dim l₁ × AxisVal dim l₂ ≃ AxisVal dim (l₁ ++ l₂) where
  toFun p := joinVal p.1 p.2
  invFun x :=
    (restrictVal (fun _ ha ↦ List.mem_append_left l₂ ha) x,
     restrictVal (fun _ ha ↦ List.mem_append_right l₁ ha) x)
  left_inv p := Prod.ext (restrictVal_joinVal_left p.1 p.2) (restrictVal_joinVal_right hd p.1 p.2)
  right_inv x := joinVal_restrictVal x

/-- Consistency predicate on a positional multi-index `x : PosVal dim axes`: any two positions
sharing the same axis label carry equal coordinates. Automatically holds when `axes.Nodup`. -/
@[reducible]
public def PosVal.Consistent {α : Type*} {dim : α → ℕ} {axes : List α}
    (x : PosVal dim axes) : Prop :=
  ∀ i j : Fin axes.length, axes[i] = axes[j] → (x i).val = (x j).val

/-- Decidability of `PosVal.Consistent` when axis labels have decidable equality. -/
public instance instDecidablePosValConsistent {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {axes : List α} (x : PosVal dim axes) : Decidable (PosVal.Consistent x) :=
  inferInstanceAs
    (Decidable (∀ i j : Fin axes.length, axes[i] = axes[j] → (x i).val = (x j).val))

/-- Every positional multi-index on a duplicate-free axis list is consistent. -/
public theorem PosVal.consistent_of_nodup {α : Type*} {dim : α → ℕ} {axes : List α}
    (hnd : axes.Nodup) (x : PosVal dim axes) : PosVal.Consistent x := by
  intro i j hij
  have heq : i = j := (List.nodup_iff_injective_getElem.mp hnd) hij
  subst heq
  rfl

/-- Characterization of `PosVal.Consistent`. -/
public theorem PosVal.consistent_iff {α : Type*} {dim : α → ℕ} {axes : List α}
    (x : PosVal dim axes) :
    PosVal.Consistent x ↔ ∀ i j : Fin axes.length, axes[i] = axes[j] → (x i).val = (x j).val :=
  Iff.rfl

/-- First position of `a` in `axes` given `a ∈ axes`. -/
public def findAxisPos {α : Type*} [DecidableEq α] :
    (axes : List α) → (a : α) → a ∈ axes → Fin axes.length
  | [], _, ha => absurd ha List.not_mem_nil
  | b :: rest, a, ha =>
      if h : b = a then ⟨0, Nat.zero_lt_succ _⟩
      else
        let j := findAxisPos rest a ((List.mem_cons.mp ha).resolve_left (Ne.symm h))
        ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

/-- The label at `findAxisPos axes a ha` equals `a`. -/
public theorem getElem_findAxisPos {α : Type*} [DecidableEq α] :
    ∀ (axes : List α) (a : α) (ha : a ∈ axes), axes[findAxisPos axes a ha] = a
  | [], _, ha => absurd ha List.not_mem_nil
  | b :: rest, a, ha => by
      simp only [findAxisPos]
      split_ifs with h
      · exact h
      · exact getElem_findAxisPos rest a ((List.mem_cons.mp ha).resolve_left (Ne.symm h))

/-- When `axes.Nodup`, `findAxisPos` recovers any index `j` from its label `axes[j]`. -/
public theorem findAxisPos_getElem {α : Type*} [DecidableEq α] {axes : List α}
    (hnd : axes.Nodup) (j : Fin axes.length) (ha : axes[j] ∈ axes) :
    findAxisPos axes axes[j] ha = j := by
  have heq : axes[findAxisPos axes axes[j] ha] = axes[j] :=
    getElem_findAxisPos axes axes[j] ha
  exact (List.nodup_iff_injective_getElem.mp hnd) heq

/-- Restrict a positional multi-index `x : PosVal dim axes₂` to `PosVal dim axes₁` along any
label inclusion `axes₁ ⊆ axes₂`. -/
public def restrictPos {α : Type*} [DecidableEq α] {dim : α → ℕ} {axes₁ axes₂ : List α}
    (h : ∀ a ∈ axes₁, a ∈ axes₂) (x : PosVal dim axes₂) : PosVal dim axes₁ :=
  fun i ↦
    let j := findAxisPos axes₂ axes₁[i] (h _ (List.getElem_mem i.isLt))
    Fin.cast (by rw [getElem_findAxisPos]) (x j)

/-- Evaluating `restrictPos h x` at position `i` agrees with `x` at any position `j` of
`axes₂` bearing the same label `axes₂[j] = axes₁[i]`, provided `x` is label-consistent (in
particular whenever `axes₂.Nodup`). -/
public theorem restrictPos_apply_of_consistent {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {axes₁ axes₂ : List α} (h : ∀ a ∈ axes₁, a ∈ axes₂) {x : PosVal dim axes₂}
    (hx : PosVal.Consistent x) (i : Fin axes₁.length) (j : Fin axes₂.length)
    (hlbl : axes₂[j] = axes₁[i]) :
    (restrictPos h x i).val = (x j).val := by
  unfold restrictPos
  dsimp only [Fin.val_cast]
  apply hx
  rw [getElem_findAxisPos, hlbl]

/-- On duplicate-free `axes₂`, evaluating `restrictPos h x` at `i` agrees with `x` at any position
`j` with `axes₂[j] = axes₁[i]`. -/
public theorem restrictPos_apply_of_nodup {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {axes₁ axes₂ : List α} (hnd₂ : axes₂.Nodup) (h : ∀ a ∈ axes₁, a ∈ axes₂)
    (x : PosVal dim axes₂) (i : Fin axes₁.length) (j : Fin axes₂.length)
    (hlbl : axes₂[j] = axes₁[i]) :
    (restrictPos h x i).val = (x j).val :=
  restrictPos_apply_of_consistent h (PosVal.consistent_of_nodup hnd₂ x) i j hlbl

/-- Composition law for `restrictPos` when the intermediate list `axes₂` is duplicate-free (or
more generally on consistent multi-indices). -/
public theorem restrictPos_restrictPos_of_consistent {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {axes₁ axes₂ axes₃ : List α} (h₁₂ : ∀ a ∈ axes₁, a ∈ axes₂) (h₂₃ : ∀ a ∈ axes₂, a ∈ axes₃)
    {x : PosVal dim axes₃} (hx : PosVal.Consistent x) :
    restrictPos h₁₂ (restrictPos h₂₃ x) = restrictPos (fun a ha ↦ h₂₃ a (h₁₂ a ha)) x := by
  ext i
  exact restrictPos_apply_of_consistent h₂₃ hx
    (findAxisPos axes₂ axes₁[i] (h₁₂ _ (List.getElem_mem i.isLt)))
    (findAxisPos axes₃ axes₁[i] (h₂₃ _ (h₁₂ _ (List.getElem_mem i.isLt))))
    (by rw [getElem_findAxisPos, getElem_findAxisPos])

/-- Join positional multi-indices on `l₁` and `l₂` into `PosVal dim (l₁ ++ l₂)`. -/
public def joinPos {α : Type*} {dim : α → ℕ} {l₁ l₂ : List α}
    (x₁ : PosVal dim l₁) (x₂ : PosVal dim l₂) : PosVal dim (l₁ ++ l₂) :=
  fun i ↦
    if h : i.val < l₁.length then
      Fin.cast (by simp [List.getElem_append_left h]) (x₁ ⟨i.val, h⟩)
    else
      Fin.cast (by
        have hge : l₁.length ≤ i.val := Nat.le_of_not_lt h
        simp [List.getElem_append_right hge])
        (x₂ ⟨i.val - l₁.length,
          Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (List.length_append ▸ i.isLt)⟩)

/-- Left coordinate of `joinPos x₁ x₂`. -/
public theorem joinPos_left {α : Type*} {dim : α → ℕ} {l₁ l₂ : List α}
    (x₁ : PosVal dim l₁) (x₂ : PosVal dim l₂) (i : Fin l₁.length) :
    (joinPos x₁ x₂ ⟨i.val, by rw [List.length_append]; omega⟩).val = (x₁ i).val := by
  simp only [joinPos, i.isLt, ↓reduceDIte, Fin.val_cast]

/-- Right coordinate of `joinPos x₁ x₂`. -/
public theorem joinPos_right {α : Type*} {dim : α → ℕ} {l₁ l₂ : List α}
    (x₁ : PosVal dim l₁) (x₂ : PosVal dim l₂) (j : Fin l₂.length) :
    (joinPos x₁ x₂ ⟨l₁.length + j.val, by rw [List.length_append]; omega⟩).val = (x₂ j).val := by
  simp only [joinPos]
  split_ifs with h
  · exfalso; omega
  · simp only [Fin.val_cast]
    exact congr_arg (fun t : Fin l₂.length ↦ (x₂ t).val)
      (Fin.ext (Nat.add_sub_cancel_left l₁.length j.val))

/-- Left slice of `x : PosVal dim (l₁ ++ l₂)`. -/
public def splitPosLeft {α : Type*} {dim : α → ℕ} {l₁ l₂ : List α}
    (x : PosVal dim (l₁ ++ l₂)) : PosVal dim l₁ :=
  fun i ↦ Fin.cast (by simp [List.getElem_append_left i.isLt])
    (x ⟨i.val, by rw [List.length_append]; omega⟩)

/-- Value of `splitPosLeft x` at index `i`. -/
public theorem splitPosLeft_apply {α : Type*} {dim : α → ℕ} {l₁ l₂ : List α}
    (x : PosVal dim (l₁ ++ l₂)) (i : Fin l₁.length) :
    (splitPosLeft x i).val = (x ⟨i.val, by rw [List.length_append]; omega⟩).val := by
  rfl

/-- Right slice of `x : PosVal dim (l₁ ++ l₂)`. -/
public def splitPosRight {α : Type*} {dim : α → ℕ} {l₁ l₂ : List α}
    (x : PosVal dim (l₁ ++ l₂)) : PosVal dim l₂ :=
  fun j ↦ Fin.cast (by
    have hge : l₁.length ≤ l₁.length + j.val := Nat.le_add_right _ _
    simp [List.getElem_append_right hge])
    (x ⟨l₁.length + j.val, by rw [List.length_append]; omega⟩)

@[simp]
public theorem splitPosLeft_joinPos {α : Type*} {dim : α → ℕ} {l₁ l₂ : List α}
    (x₁ : PosVal dim l₁) (x₂ : PosVal dim l₂) :
    splitPosLeft (joinPos x₁ x₂) = x₁ := by
  ext i
  exact joinPos_left x₁ x₂ i

@[simp]
public theorem splitPosRight_joinPos {α : Type*} {dim : α → ℕ} {l₁ l₂ : List α}
    (x₁ : PosVal dim l₁) (x₂ : PosVal dim l₂) :
    splitPosRight (joinPos x₁ x₂) = x₂ := by
  ext j
  exact joinPos_right x₁ x₂ j

@[simp]
public theorem joinPos_splitPos {α : Type*} {dim : α → ℕ} {l₁ l₂ : List α}
    (x : PosVal dim (l₁ ++ l₂)) :
    joinPos (splitPosLeft x) (splitPosRight x) = x := by
  ext i
  simp only [joinPos, splitPosLeft, splitPosRight]
  split_ifs with h
  · simp only [Fin.val_cast]
  · simp only [Fin.val_cast]
    exact congr_arg (fun j : Fin (l₁ ++ l₂).length ↦ (x j).val)
      (Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt h)))

/-- Positional equivalence `PosVal dim l₁ × PosVal dim l₂ ≃ PosVal dim (l₁ ++ l₂)` (no
disjointness or `Nodup` hypothesis needed). -/
public def joinPosEquiv {α : Type*} {dim : α → ℕ} (l₁ l₂ : List α) :
    PosVal dim l₁ × PosVal dim l₂ ≃ PosVal dim (l₁ ++ l₂) where
  toFun p := joinPos p.1 p.2
  invFun x := (splitPosLeft x, splitPosRight x)
  left_inv p := Prod.ext (splitPosLeft_joinPos p.1 p.2) (splitPosRight_joinPos p.1 p.2)
  right_inv x := joinPos_splitPos x

/-- Evaluating `restrictPos` on `joinPos c y` recovers `c` at contraction positions and `y` at
output positions whenever `C` and `O` are disjoint and duplicate-free. -/
public theorem restrictPos_joinPos_left {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {C O axes₁ : List α} (hnd : (C ++ O).Nodup) (hsub : ∀ a ∈ axes₁, a ∈ C ++ O)
    (c : PosVal dim C) (y : PosVal dim O) (i : Fin axes₁.length) (j : Fin C.length)
    (hlbl : C[j] = axes₁[i]) :
    (restrictPos hsub (joinPos c y) i).val = (c j).val := by
  have hj' : (C ++ O)[(⟨j.val, by rw [List.length_append]; omega⟩ :
      Fin (C ++ O).length)] = axes₁[i] := by
    change (C ++ O)[j.val] = axes₁[i]
    rw [List.getElem_append_left j.isLt]
    exact hlbl
  exact (restrictPos_apply_of_nodup hnd hsub (joinPos c y) i _ hj').trans (joinPos_left c y j)

/-- Right counterpart of `restrictPos_joinPos_left`. -/
public theorem restrictPos_joinPos_right {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {C O axes₁ : List α} (hnd : (C ++ O).Nodup) (hsub : ∀ a ∈ axes₁, a ∈ C ++ O)
    (c : PosVal dim C) (y : PosVal dim O) (i : Fin axes₁.length) (j : Fin O.length)
    (hlbl : O[j] = axes₁[i]) :
    (restrictPos hsub (joinPos c y) i).val = (y j).val := by
  have hge : C.length ≤ C.length + j.val := Nat.le_add_right _ _
  have hj' : (C ++ O)[(⟨C.length + j.val, by rw [List.length_append]; omega⟩ :
      Fin (C ++ O).length)] = axes₁[i] := by
    change (C ++ O)[C.length + j.val] = axes₁[i]
    rw [List.getElem_append_right hge]
    change O[C.length + j.val - C.length] = axes₁[i]
    simp only [Nat.add_sub_cancel_left]
    exact hlbl
  exact (restrictPos_apply_of_nodup hnd hsub (joinPos c y) i _ hj').trans (joinPos_right c y j)

/-- Equivalence `PosVal dim l₁ ≃ PosVal dim l₂` between two duplicate-free lists with the same
axis set. -/
public def posValEquivOfPerm {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {l₁ l₂ : List α} (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup) (hiff : ∀ a, a ∈ l₁ ↔ a ∈ l₂) :
    PosVal dim l₁ ≃ PosVal dim l₂ where
  toFun := restrictPos (fun a ha ↦ (hiff a).mpr ha)
  invFun := restrictPos (fun a ha ↦ (hiff a).mp ha)
  left_inv x := by
    ext i
    let k := findAxisPos l₂ l₁[i] ((hiff _).mp (List.getElem_mem i.isLt))
    have h1 := restrictPos_apply_of_nodup hnd₂ (fun a ha ↦ (hiff a).mp ha)
      (restrictPos (fun a ha ↦ (hiff a).mpr ha) x) i k (getElem_findAxisPos _ _ _)
    have h2 := restrictPos_apply_of_nodup hnd₁ (fun a ha ↦ (hiff a).mpr ha)
      x k i (getElem_findAxisPos _ _ _).symm
    exact h1.trans h2
  right_inv y := by
    ext j
    let k := findAxisPos l₁ l₂[j] ((hiff _).mpr (List.getElem_mem j.isLt))
    have h1 := restrictPos_apply_of_nodup hnd₁ (fun a ha ↦ (hiff a).mpr ha)
      (restrictPos (fun a ha ↦ (hiff a).mp ha) y) j k (getElem_findAxisPos _ _ _)
    have h2 := restrictPos_apply_of_nodup hnd₂ (fun a ha ↦ (hiff a).mp ha)
      y k j (getElem_findAxisPos _ _ _).symm
    exact h1.trans h2

/-- Direct mathematical semantics of an einsum contraction (`main.tex:251–322`):
at output positional multi-index `y`, if `y` is label-consistent (automatic whenever
`spec.outAxes.Nodup`), sum over all contraction-axis valuations `c` the product of all `k`
operands evaluated at the induced coordinates; otherwise (off-diagonal output positions for
repeated output labels like `"i->ii"`) return `0`. -/
public def evalEinsum {α R : Type*} [DecidableEq α] [CommSemiring R] {k : ℕ}
    (spec : EinsumSpec α k) (dim : α → ℕ)
    (ops : (r : Fin k) → Tensor dim (spec.opAxes r) R) :
    Tensor dim spec.outAxes R :=
  fun y ↦
    if PosVal.Consistent y then
      ∑ c : PosVal dim (contractAxes spec),
        ∏ r : Fin k, ops r (restrictPos (opAxes_subset_broadcast spec r)
          (joinPos c (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y)))
    else 0

/-- Evaluation formula for `evalEinsum`. -/
public theorem evalEinsum_apply {α R : Type*} [DecidableEq α] [CommSemiring R] {k : ℕ}
    (spec : EinsumSpec α k) (dim : α → ℕ)
    (ops : (r : Fin k) → Tensor dim (spec.opAxes r) R) (y : PosVal dim spec.outAxes) :
    evalEinsum spec dim ops y =
      if PosVal.Consistent y then
        ∑ c : PosVal dim (contractAxes spec),
          ∏ r : Fin k, ops r (restrictPos (opAxes_subset_broadcast spec r)
            (joinPos c (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y)))
      else 0 := by rfl

/-- Simplified evaluation formula for `evalEinsum` when `y` is label-consistent (in particular
always true when `spec.outAxes.Nodup`). -/
public theorem evalEinsum_apply_of_consistent {α R : Type*} [DecidableEq α] [CommSemiring R]
    {k : ℕ} (spec : EinsumSpec α k) (dim : α → ℕ)
    (ops : (r : Fin k) → Tensor dim (spec.opAxes r) R)
    {y : PosVal dim spec.outAxes} (hy : PosVal.Consistent y) :
    evalEinsum spec dim ops y =
      ∑ c : PosVal dim (contractAxes spec),
        ∏ r : Fin k, ops r (restrictPos (opAxes_subset_broadcast spec r)
          (joinPos c (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y))) := by
  rw [evalEinsum_apply spec dim ops y]
  exact ite_eq_left_of_eq_true _ _ (eq_true hy)

/-- Simplified evaluation formula for `evalEinsum` when `y` is not label-consistent (`0`). -/
public theorem evalEinsum_apply_of_not_consistent {α R : Type*} [DecidableEq α] [CommSemiring R]
    {k : ℕ} (spec : EinsumSpec α k) (dim : α → ℕ)
    (ops : (r : Fin k) → Tensor dim (spec.opAxes r) R)
    {y : PosVal dim spec.outAxes} (hy : ¬ PosVal.Consistent y) :
    evalEinsum spec dim ops y = 0 := by
  rw [evalEinsum_apply spec dim ops y]
  exact ite_eq_right_of_eq_false _ _ (eq_false hy)

/-! ### Section 3 Conceptual 3-Step Decomposition (`main.tex:353–405`) -/

/-- Step 1 (Matching dimensions = Expanding + Broadcasting, `main.tex:363–379`): inflate an
operand tensor `T` of shape `axes₁` to the unified broadcast shape `axes₂ ⊇ axes₁`. -/
public def broadcastTensor {α R : Type*} [DecidableEq α] {dim : α → ℕ} {axes₁ axes₂ : List α}
    (h : ∀ a ∈ axes₁, a ∈ axes₂) (T : Tensor dim axes₁ R) : Tensor dim axes₂ R :=
  fun x ↦ T (restrictPos h x)

/-- Evaluation formula for `broadcastTensor`. -/
public theorem broadcastTensor_apply {α R : Type*} [DecidableEq α] {dim : α → ℕ}
    {axes₁ axes₂ : List α} (h : ∀ a ∈ axes₁, a ∈ axes₂) (T : Tensor dim axes₁ R)
    (x : PosVal dim axes₂) :
    broadcastTensor h T x = T (restrictPos h x) := by
  rfl

/-- Step 2 (Element-wise / Hadamard multiplication, `main.tex:380–381`): multiply all `k`
shape-matched tensors pointwise. -/
public def hadamardProd {α R : Type*} [CommSemiring R] {dim : α → ℕ}
    {axes : List α} {k : ℕ} (Ts : Fin k → Tensor dim axes R) : Tensor dim axes R :=
  fun x ↦ ∏ r : Fin k, Ts r x

/-- Evaluation formula for `hadamardProd`. -/
public theorem hadamardProd_apply {α R : Type*} [CommSemiring R] {dim : α → ℕ}
    {axes : List α} {k : ℕ} (Ts : Fin k → Tensor dim axes R) (x : PosVal dim axes) :
    hadamardProd Ts x = ∏ r : Fin k, Ts r x := by
  rfl

/-- Step 3 (Reduction along contraction dimensions, `main.tex:403–405`): sum out the outer
contraction axes `C` from a tensor of shape `C ++ O`. -/
public def reduceTensor {α R : Type*} [AddCommMonoid R] {dim : α → ℕ}
    {C O : List α} (T : Tensor dim (C ++ O) R) : Tensor dim O R :=
  fun y ↦ ∑ c : PosVal dim C, T (joinPos c y)

/-- Evaluation formula for `reduceTensor`. -/
public theorem reduceTensor_apply {α R : Type*} [AddCommMonoid R] {dim : α → ℕ}
    {C O : List α} (T : Tensor dim (C ++ O) R) (y : PosVal dim O) :
    reduceTensor T y = ∑ c : PosVal dim C, T (joinPos c y) := by
  rfl

/-- Diagonal placement from `axes₁` into `axes₂` (identity when `axes₁ = axes₂` is `Nodup`,
and setting inconsistent positions to `0` when `axes₂` repeats output labels like `"i->ii"`). -/
public def diagPlace {α R : Type*} [DecidableEq α] [Zero R] {dim : α → ℕ}
    {axes₁ axes₂ : List α} (h : ∀ a ∈ axes₁, a ∈ axes₂) (T : Tensor dim axes₁ R) :
    Tensor dim axes₂ R :=
  fun y ↦ if PosVal.Consistent y then T (restrictPos h y) else 0

/-- Evaluation formula for `diagPlace`. -/
public theorem diagPlace_apply {α R : Type*} [DecidableEq α] [Zero R] {dim : α → ℕ}
    {axes₁ axes₂ : List α} (h : ∀ a ∈ axes₁, a ∈ axes₂) (T : Tensor dim axes₁ R)
    (y : PosVal dim axes₂) :
    diagPlace h T y = if PosVal.Consistent y then T (restrictPos h y) else 0 := by
  rfl

/-- Conceptual 3-step decomposition equivalence (Section 3, `main.tex:357, 363–405`):
broadcasting each operand to `broadcastAxes`, multiplying element-wise, reducing across
`contractAxes`, and placing onto `outAxes` computes `evalEinsum` identically for every `k`-ary
einsum expression (even with repeated input or output labels). -/
public theorem einsum_eq_three_step_decomp {α R : Type*} [DecidableEq α] [CommSemiring R] {k : ℕ}
    (spec : EinsumSpec α k) (dim : α → ℕ)
    (ops : (r : Fin k) → Tensor dim (spec.opAxes r) R) :
    diagPlace (fun _ h ↦ List.mem_dedup.mp h)
      (reduceTensor (C := contractAxes spec) (O := spec.outAxes.dedup)
        (hadamardProd (fun r ↦ broadcastTensor (opAxes_subset_broadcast spec r) (ops r)))) =
      evalEinsum spec dim ops := by
  rfl

/-- When `spec.outAxes.Nodup`, `broadcastAxes spec = contractAxes spec ++ spec.outAxes` and the
direct 3-step composition `reduceTensor ∘ hadamardProd ∘ broadcastTensor` equals `evalEinsum`
with no post-reduction step. -/
public theorem einsum_eq_three_step_decomp_of_nodup {α R : Type*} [DecidableEq α]
    [CommSemiring R] {k : ℕ} (spec : EinsumSpec α k) (hnd : spec.outAxes.Nodup) (dim : α → ℕ)
    (ops : (r : Fin k) → Tensor dim (spec.opAxes r) R) (y : PosVal dim spec.outAxes) :
    reduceTensor (C := contractAxes spec) (O := spec.outAxes.dedup)
        (hadamardProd (fun r ↦ broadcastTensor (opAxes_subset_broadcast spec r) (ops r)))
        (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y) =
      evalEinsum spec dim ops y := by
  rw [evalEinsum_apply_of_consistent spec dim ops (PosVal.consistent_of_nodup hnd y)]
  rfl

/-- Contraction-order invariance (`main.tex:364, 462, 484`): evaluating the 3-step einsum pipeline
using any other contraction ordering `C'` with `C'.Nodup` and the same axis set produces the
exact same output tensor as EinHops's canonical `contractAxes ++ outAxes.dedup` ordering. -/
public theorem evalEinsum_eq_of_broadcast_perm {α R : Type*} [DecidableEq α] [CommSemiring R]
    {k : ℕ} (spec : EinsumSpec α k) (dim : α → ℕ)
    (ops : (r : Fin k) → Tensor dim (spec.opAxes r) R)
    {C' : List α} (hndC' : C'.Nodup) (hC' : ∀ a, a ∈ C' ↔ a ∈ contractAxes spec) :
    (fun y : PosVal dim spec.outAxes ↦
      if PosVal.Consistent y then
        ∑ c : PosVal dim C',
          ∏ r : Fin k, ops r (restrictPos
            (fun a ha ↦ by
              have hb := opAxes_subset_broadcast spec r a ha
              rw [broadcastAxes, List.mem_append] at hb
              rcases hb with hc | ho
              · exact List.mem_append_left _ ((hC' a).mpr hc)
              · exact List.mem_append_right _ ho)
            (joinPos c (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y)))
      else 0) = evalEinsum spec dim ops := by
  ext y
  unfold evalEinsum
  by_cases hy : PosVal.Consistent y
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hy), ite_eq_left_of_eq_true _ _ (eq_true hy)]
    let eqv := posValEquivOfPerm (dim := dim) hndC' (contractAxes_nodup spec) (fun a ↦ hC' a)
    have hndB' : (C' ++ spec.outAxes.dedup).Nodup :=
      List.nodup_append.mpr ⟨hndC', List.nodup_dedup _,
        fun _ ha _ hb h ↦ disjoint_contractAxes_outAxes spec ((hC' _).mp ha)
          (List.mem_dedup.mp (h ▸ hb))⟩
    refine (Finset.sum_congr rfl fun c _ ↦ Finset.prod_congr rfl fun r _ ↦ ?_).trans
      (Equiv.sum_comp eqv (fun c ↦ ∏ r : Fin k,
        ops r (restrictPos (opAxes_subset_broadcast spec r)
          (joinPos c (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y)))))
    congr 1
    ext i
    have hiB : (spec.opAxes r)[i] ∈ broadcastAxes spec :=
      opAxes_subset_broadcast spec r _ (List.getElem_mem i.isLt)
    rw [broadcastAxes, List.mem_append] at hiB
    rcases hiB with hiC | hiO
    · have hiC' : (spec.opAxes r)[i] ∈ C' := (hC' _).mpr hiC
      let jC' := findAxisPos C' (spec.opAxes r)[i] hiC'
      let jC := findAxisPos (contractAxes spec) (spec.opAxes r)[i] hiC
      have hsub' : ∀ a ∈ spec.opAxes r, a ∈ C' ++ spec.outAxes.dedup := fun a ha ↦ by
        have hb := opAxes_subset_broadcast spec r a ha
        rw [broadcastAxes, List.mem_append] at hb
        rcases hb with hc | ho
        · exact List.mem_append_left _ ((hC' a).mpr hc)
        · exact List.mem_append_right _ ho
      have h1 := restrictPos_joinPos_left hndB' hsub' c
        (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y) i jC' (getElem_findAxisPos _ _ _)
      have h2 := restrictPos_joinPos_left (broadcastAxes_nodup spec)
        (opAxes_subset_broadcast spec r) (eqv c)
        (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y) i jC (getElem_findAxisPos _ _ _)
      have h3 : (eqv c jC).val = (c jC').val :=
        restrictPos_apply_of_nodup hndC' (fun a ha ↦ (hC' a).mpr ha) c jC jC'
          (by rw [getElem_findAxisPos, getElem_findAxisPos])
      exact h1.trans (h3.symm.trans h2.symm)
    · let jO := findAxisPos spec.outAxes.dedup (spec.opAxes r)[i] hiO
      have hsub' : ∀ a ∈ spec.opAxes r, a ∈ C' ++ spec.outAxes.dedup := fun a ha ↦ by
        have hb := opAxes_subset_broadcast spec r a ha
        rw [broadcastAxes, List.mem_append] at hb
        rcases hb with hc | ho
        · exact List.mem_append_left _ ((hC' a).mpr hc)
        · exact List.mem_append_right _ ho
      have h1 := restrictPos_joinPos_right hndB' hsub' c
        (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y) i jO (getElem_findAxisPos _ _ _)
      have h2 := restrictPos_joinPos_right (broadcastAxes_nodup spec)
        (opAxes_subset_broadcast spec r) (eqv c)
        (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y) i jO (getElem_findAxisPos _ _ _)
      exact h1.trans h2.symm
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hy), ite_eq_right_of_eq_false _ _ (eq_false hy)]

/-! ### Zero-Padding to Power-of-Two Dimensions (`main.tex:418, 450, 484`) -/

/-- Zero-pad a tensor of logical dimensions `dim` into a larger tensor of dimensions `padDim`
(e.g., power-of-two padded dimensions, `main.tex:418, 484`): logical indices retain their original
entries and padded indices are set to `0`. -/
public def zeroPadTensor {α R : Type*} [Zero R] {dim padDim : α → ℕ}
    {axes : List α} (T : Tensor dim axes R) : Tensor padDim axes R :=
  fun x ↦
    if h : ∀ i : Fin axes.length, (x i).val < dim axes[i] then
      T (fun i ↦ ⟨(x i).val, h i⟩)
    else 0

/-- Embed a logical positional multi-index into a padded multi-index when `dim ≤ padDim`. -/
public def embedPos {α : Type*} {dim padDim : α → ℕ} {axes : List α}
    (hle : ∀ a, dim a ≤ padDim a) (x : PosVal dim axes) : PosVal padDim axes :=
  fun i ↦ ⟨(x i).val, lt_of_lt_of_le (x i).isLt (hle axes[i])⟩

/-- Zero-padding preserves every logical entry exactly. -/
public theorem zeroPadTensor_embedPos {α R : Type*} [Zero R] {dim padDim : α → ℕ}
    {axes : List α} (hle : ∀ a, dim a ≤ padDim a) (T : Tensor dim axes R)
    (x : PosVal dim axes) :
    zeroPadTensor (padDim := padDim) T (embedPos hle x) = T x := by
  unfold zeroPadTensor embedPos
  have h : ∀ i : Fin axes.length, (x i).val < dim axes[i] := fun i ↦ (x i).isLt
  simp only [h, implies_true, ↓reduceDIte, Fin.eta]

/-- Restrict a logical label-keyed multi-index into a padded multi-index when `dim ≤ padDim`. -/
public def embedVal {α : Type*} [DecidableEq α] {dim padDim : α → ℕ} {axes : List α}
    (hle : ∀ a, dim a ≤ padDim a) (x : AxisVal dim axes) : AxisVal padDim axes :=
  fun a ↦ ⟨(x a).val, lt_of_lt_of_le (x a).isLt (hle a.1)⟩

/-- Zero-padding preserves every logical label-keyed entry exactly. -/
public theorem zeroPadTensor_embedVal {α R : Type*} [DecidableEq α] [Zero R] {dim padDim : α → ℕ}
    {axes : List α} (hle : ∀ a, dim a ≤ padDim a) (T : Tensor dim axes R) (x : AxisVal dim axes) :
    zeroPadTensor (padDim := padDim) T (embedVal hle x).toPosVal = T x.toPosVal := by
  have h : (embedVal hle x).toPosVal = embedPos hle x.toPosVal := rfl
  rw [h, zeroPadTensor_embedPos]

/-- Zero-padding vanishes whenever any coordinate lies in the padded region `≥ dim axes[i]`. -/
public theorem zeroPadTensor_eq_zero_of_ge {α R : Type*} [Zero R]
    {dim padDim : α → ℕ} {axes : List α} (T : Tensor dim axes R) (x : PosVal padDim axes)
    (i : Fin axes.length) (hge : dim axes[i] ≤ (x i).val) :
    zeroPadTensor T x = 0 := by
  unfold zeroPadTensor
  have hnot : ¬ ∀ j : Fin axes.length, (x j).val < dim axes[j] := fun hall ↦
    not_lt_of_ge hge (hall i)
  simp only [hnot, ↓reduceDIte]

/-- Zero-padding invariance of einsum (`main.tex:418, 484`): evaluating any `k`-ary einsum on
zero-padded operands yields the exact zero-padded logical einsum output (every logical index is
exact and every padded output index is automatically zero). -/
public theorem evalEinsum_zeroPad {α R : Type*} [DecidableEq α] [CommSemiring R] {k : ℕ}
    (spec : EinsumSpec α k) {dim padDim : α → ℕ} (hle : ∀ a, dim a ≤ padDim a)
    (ops : (r : Fin k) → Tensor dim (spec.opAxes r) R) :
    evalEinsum spec padDim (fun r ↦ zeroPadTensor (ops r)) =
      zeroPadTensor (evalEinsum spec dim ops) := by
  ext y
  unfold evalEinsum
  by_cases hy_cons : PosVal.Consistent y
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hy_cons)]
    by_cases hy : ∀ i : Fin spec.outAxes.length, (y i).val < dim spec.outAxes[i]
    · have hrhs : zeroPadTensor (padDim := padDim)
          (fun y₀ : PosVal dim spec.outAxes ↦
            if PosVal.Consistent y₀ then
              ∑ c : PosVal dim (contractAxes spec),
                ∏ r : Fin k, ops r (restrictPos (opAxes_subset_broadcast spec r)
                  (joinPos c (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y₀)))
            else 0) y =
          ∑ c : PosVal dim (contractAxes spec),
            ∏ r : Fin k, ops r (restrictPos (opAxes_subset_broadcast spec r)
              (joinPos c (restrictPos (fun _ h ↦ List.mem_dedup.mp h)
                (fun i ↦ ⟨(y i).val, hy i⟩)))) := by
        unfold zeroPadTensor
        have hy₀_cons :
            PosVal.Consistent (fun i ↦ (⟨(y i).val, hy i⟩ : Fin (dim spec.outAxes[i]))) :=
          fun i j hij ↦ hy_cons i j hij
        simp only [hy, implies_true, ↓reduceDIte]
        exact ite_eq_left_of_eq_true _ _ (eq_true hy₀_cons)
      rw [hrhs]
      let inBounds : PosVal padDim (contractAxes spec) → Prop :=
        fun c ↦ ∀ i : Fin (contractAxes spec).length, (c i).val < dim (contractAxes spec)[i]
      have hsplit :
          (∑ c : PosVal padDim (contractAxes spec),
            ∏ r : Fin k, zeroPadTensor (ops r)
              (restrictPos (opAxes_subset_broadcast spec r)
                (joinPos c (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y)))) =
          ∑ c ∈ Finset.univ.filter (fun c ↦ decide (inBounds c)),
            ∏ r : Fin k, zeroPadTensor (ops r)
              (restrictPos (opAxes_subset_broadcast spec r)
                (joinPos c (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y))) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hcnot ↦ ?_
        have hnot : ¬ inBounds c := by
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] using hcnot
        have hex : ∃ j : Fin (contractAxes spec).length,
            dim (contractAxes spec)[j] ≤ (c j).val := by
          by_contra hall
          push Not at hall
          exact hnot hall
        rcases hex with ⟨j, hge⟩
        have hjC : (contractAxes spec)[j] ∈ contractAxes spec := List.getElem_mem j.isLt
        obtain ⟨r, har⟩ := ((mem_contractAxes_iff spec _).mp hjC).1
        let i := findAxisPos (spec.opAxes r) (contractAxes spec)[j] har
        have hilbl : (contractAxes spec)[j] = (spec.opAxes r)[i] :=
          (getElem_findAxisPos _ _ _).symm
        refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
        apply zeroPadTensor_eq_zero_of_ge (ops r) _ i
        have hval : (restrictPos (opAxes_subset_broadcast spec r)
            (joinPos c (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y)) i).val = (c j).val :=
          restrictPos_joinPos_left (broadcastAxes_nodup spec)
            (opAxes_subset_broadcast spec r) c
            (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y) i j hilbl
        rw [hval, ← hilbl]
        exact hge
      rw [hsplit]
      symm
      refine Finset.sum_bij (fun c _ ↦ embedPos hle c) ?_ ?_ ?_ ?_
      · intro c _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true ?_⟩
        intro i
        exact (c i).isLt
      · intro c₁ _ c₂ _ heq
        ext i
        exact congr_arg (fun f ↦ (f i).val) heq
      · intro c hc
        have hcin : inBounds c := by
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] using hc
        refine ⟨fun i ↦ ⟨(c i).val, hcin i⟩, Finset.mem_univ _, ?_⟩
        ext i
        rfl
      · intro c _
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        have hsub : ∀ i : Fin (spec.opAxes r).length,
            (restrictPos (opAxes_subset_broadcast spec r)
              (joinPos (embedPos hle c) (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y)) i).val <
              dim (spec.opAxes r)[i] := by
          intro i
          have hiB := opAxes_subset_broadcast spec r _ (List.getElem_mem i.isLt)
          rw [broadcastAxes, List.mem_append] at hiB
          rcases hiB with hiC | hiO
          · let j := findAxisPos (contractAxes spec) (spec.opAxes r)[i] hiC
            have hval : (restrictPos (opAxes_subset_broadcast spec r)
                (joinPos (embedPos hle c) (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y)) i).val =
                (embedPos hle c j).val :=
              restrictPos_joinPos_left (broadcastAxes_nodup spec)
                (opAxes_subset_broadcast spec r) (embedPos hle c)
                (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y) i j (getElem_findAxisPos _ _ _)
            rw [hval, embedPos]
            dsimp only
            rw [← getElem_findAxisPos (contractAxes spec) (spec.opAxes r)[i] hiC]
            exact (c j).isLt
          · let j := findAxisPos spec.outAxes.dedup (spec.opAxes r)[i] hiO
            have hval : (restrictPos (opAxes_subset_broadcast spec r)
                (joinPos (embedPos hle c) (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y)) i).val =
                (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y j).val :=
              restrictPos_joinPos_right (broadcastAxes_nodup spec)
                (opAxes_subset_broadcast spec r) (embedPos hle c)
                (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y) i j (getElem_findAxisPos _ _ _)
            rw [hval]
            let j₀ := findAxisPos spec.outAxes (spec.opAxes r)[i] (List.mem_dedup.mp hiO)
            have hcons : (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y j).val = (y j₀).val :=
              restrictPos_apply_of_consistent _ hy_cons j j₀
                (by rw [getElem_findAxisPos, getElem_findAxisPos])
            rw [hcons, ← getElem_findAxisPos spec.outAxes (spec.opAxes r)[i]
              (List.mem_dedup.mp hiO)]
            exact hy j₀
        unfold zeroPadTensor
        simp only [hsub, implies_true, ↓reduceDIte]
        congr 1
        ext i
        have hiB := opAxes_subset_broadcast spec r _ (List.getElem_mem i.isLt)
        rw [broadcastAxes, List.mem_append] at hiB
        rcases hiB with hiC | hiO
        · let j := findAxisPos (contractAxes spec) (spec.opAxes r)[i] hiC
          have h1 : (restrictPos (opAxes_subset_broadcast spec r)
              (joinPos (embedPos hle c) (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y)) i).val =
              (embedPos hle c j).val :=
            restrictPos_joinPos_left (broadcastAxes_nodup spec)
              (opAxes_subset_broadcast spec r) (embedPos hle c)
              (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y) i j (getElem_findAxisPos _ _ _)
          have h2 : (restrictPos (opAxes_subset_broadcast spec r)
              (joinPos c (restrictPos (fun _ h ↦ List.mem_dedup.mp h)
                (fun k ↦ ⟨(y k).val, hy k⟩))) i).val = (c j).val :=
            restrictPos_joinPos_left (broadcastAxes_nodup spec)
              (opAxes_subset_broadcast spec r) c
              (restrictPos (fun _ h ↦ List.mem_dedup.mp h)
                (fun k ↦ ⟨(y k).val, hy k⟩)) i j (getElem_findAxisPos _ _ _)
          exact h2.trans h1.symm
        · let j := findAxisPos spec.outAxes.dedup (spec.opAxes r)[i] hiO
          have h1 : (restrictPos (opAxes_subset_broadcast spec r)
              (joinPos (embedPos hle c) (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y)) i).val =
              (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y j).val :=
            restrictPos_joinPos_right (broadcastAxes_nodup spec)
              (opAxes_subset_broadcast spec r) (embedPos hle c)
              (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y) i j (getElem_findAxisPos _ _ _)
          have h2 : (restrictPos (opAxes_subset_broadcast spec r)
              (joinPos c (restrictPos (fun _ h ↦ List.mem_dedup.mp h)
                (fun k ↦ ⟨(y k).val, hy k⟩))) i).val =
              (restrictPos (fun _ h ↦ List.mem_dedup.mp h)
                (fun k ↦ ⟨(y k).val, hy k⟩) j).val :=
            restrictPos_joinPos_right (broadcastAxes_nodup spec)
              (opAxes_subset_broadcast spec r) c
              (restrictPos (fun _ h ↦ List.mem_dedup.mp h)
                (fun k ↦ ⟨(y k).val, hy k⟩)) i j (getElem_findAxisPos _ _ _)
          let j₀ := findAxisPos spec.outAxes (spec.opAxes r)[i] (List.mem_dedup.mp hiO)
          have hcons1 : (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y j).val = (y j₀).val :=
            restrictPos_apply_of_consistent _ hy_cons j j₀
              (by rw [getElem_findAxisPos, getElem_findAxisPos])
          have hcons2 : (restrictPos (fun _ h ↦ List.mem_dedup.mp h)
              (fun k ↦ ⟨(y k).val, hy k⟩) j).val = (y j₀).val :=
            restrictPos_apply_of_consistent (fun _ h ↦ List.mem_dedup.mp h)
              (fun a b hab ↦ hy_cons a b hab) j j₀
              (by rw [getElem_findAxisPos, getElem_findAxisPos])
          exact h2.trans (hcons2.trans (hcons1.symm.trans h1.symm))
    · have hrhs : zeroPadTensor (padDim := padDim)
          (fun y₀ : PosVal dim spec.outAxes ↦
            if PosVal.Consistent y₀ then
              ∑ c : PosVal dim (contractAxes spec),
                ∏ r : Fin k, ops r (restrictPos (opAxes_subset_broadcast spec r)
                  (joinPos c (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y₀)))
            else 0) y = 0 := by
        unfold zeroPadTensor
        simp only [hy, ↓reduceDIte]
      rw [hrhs]
      have hex : ∃ j : Fin spec.outAxes.length, dim spec.outAxes[j] ≤ (y j).val := by
        by_contra hall
        push Not at hall
        exact hy hall
      rcases hex with ⟨j₀, hge⟩
      have hj₀O : spec.outAxes[j₀] ∈ spec.outAxes := List.getElem_mem j₀.isLt
      obtain ⟨r, har⟩ := spec.outAxes_subset _ hj₀O
      let i := findAxisPos (spec.opAxes r) spec.outAxes[j₀] har
      have hilbl : spec.outAxes[j₀] = (spec.opAxes r)[i] := (getElem_findAxisPos _ _ _).symm
      let j := findAxisPos spec.outAxes.dedup spec.outAxes[j₀] (List.mem_dedup.mpr hj₀O)
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
      apply zeroPadTensor_eq_zero_of_ge (ops r) _ i
      have h1 : (restrictPos (opAxes_subset_broadcast spec r)
          (joinPos c (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y)) i).val =
          (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y j).val :=
        restrictPos_joinPos_right (broadcastAxes_nodup spec)
          (opAxes_subset_broadcast spec r) c
          (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y) i j
          (by rw [getElem_findAxisPos, hilbl])
      have hcons : (restrictPos (fun _ h ↦ List.mem_dedup.mp h) y j).val = (y j₀).val :=
        restrictPos_apply_of_consistent _ hy_cons j j₀ (getElem_findAxisPos _ _ _).symm
      rw [h1, hcons, ← hilbl]
      exact hge
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hy_cons)]
    unfold zeroPadTensor
    split_ifs with hy
    · have hnc : ¬ PosVal.Consistent (fun i ↦ (⟨(y i).val, hy i⟩ : Fin (dim spec.outAxes[i]))) :=
        fun hc ↦ hy_cons (fun i j hij ↦ hc i j hij)
      exact (ite_eq_right_of_eq_false _ _ (eq_false hnc)).symm
    · rfl

/-! ### Tree-Based SIMD Multiplication and Logarithmic Depth (`main.tex:452–454`) -/

/-- Balanced binary tree multiplication of a list of slot vectors (`main.tex:453`). -/
public def treeMul {R : Type*} [CommSemiring R] {S : ℕ} : List (Fin S → R) → (Fin S → R)
  | [] => 1
  | [v] => v
  | v₁ :: v₂ :: rest =>
      let l := v₁ :: v₂ :: rest
      let half := l.length / 2
      have h1 : (l.take half).length < l.length := by
        rw [List.length_take]
        have : l.length ≥ 2 := by simp only [l, List.length_cons]; omega
        omega
      have h2 : (l.drop half).length < l.length := by
        rw [List.length_drop]
        have : l.length ≥ 2 := by simp only [l, List.length_cons]; omega
        omega
      treeMul (l.take half) * treeMul (l.drop half)
termination_by l => l.length

/-- Multiplicative depth of `treeMul` on `k` operands (`main.tex:453, 590`). -/
public def treeMulDepth : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 =>
      let k := n + 2
      have _h1 : k / 2 < k := by omega
      have _h2 : k - k / 2 < k := by omega
      1 + max (treeMulDepth (k / 2)) (treeMulDepth (k - k / 2))
termination_by n => n

/-- `treeMul` computes the exact list product (hence pointwise Hadamard product) of all input
vectors (`main.tex:453`). -/
public theorem treeMul_eq_list_prod {R : Type*} [CommSemiring R] {S : ℕ} :
    ∀ l : List (Fin S → R), treeMul l = l.prod := by
  intro l
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    match l with
    | [] =>
        simp only [treeMul, List.prod_nil]
    | [v] =>
        simp only [treeMul, List.prod_singleton]
    | v₁ :: v₂ :: rest =>
        set L := v₁ :: v₂ :: rest with hL
        have hlenL : L.length = n := hlen
        have hge2 : 2 ≤ n := by
          rw [← hlenL, hL]
          simp only [List.length_cons]
          omega
        unfold treeMul
        dsimp only
        have hlt1 : (L.take (L.length / 2)).length < n := by
          rw [List.length_take, hlenL]
          omega
        have hlt2 : (L.drop (L.length / 2)).length < n := by
          rw [List.length_drop, hlenL]
          omega
        rw [ih _ hlt1 _ rfl, ih _ hlt2 _ rfl, ← List.prod_append, List.take_append_drop]

/-- Evaluating `treeMul` on `k` slot vectors `vs : Fin k → (Fin S → R)` computes their exact
element-wise Hadamard product `∏ r : Fin k, vs r i` (`main.tex:453`). -/
public theorem treeMul_ofFn {R : Type*} [CommSemiring R] {S k : ℕ}
    (vs : Fin k → (Fin S → R)) (i : Fin S) :
    treeMul (List.ofFn vs) i = ∏ r : Fin k, vs r i := by
  rw [treeMul_eq_list_prod]
  have hfn : (List.ofFn vs).prod i = (List.ofFn (fun r : Fin k ↦ vs r i)).prod := by
    have h1 : ∀ l : List (Fin S → R), l.prod i = (l.map (fun f ↦ f i)).prod := by
      intro l
      induction l with
      | nil => rfl
      | cons hd tl ih => simp only [List.prod_cons, Pi.mul_apply, List.map_cons, ih]
    rw [h1, List.map_ofFn]
    rfl
  rw [hfn, List.prod_ofFn]

/-- Exact multiplicative depth of tree-based multiplication (`main.tex:453, 590`):
for every `k ≥ 1`, `treeMulDepth k = Nat.clog 2 k` (`O(log k)` multiplicative levels). -/
public theorem treeMulDepth_eq_clog : ∀ {k : ℕ}, 1 ≤ k → treeMulDepth k = Nat.clog 2 k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    match k with
    | 0 => omega
    | 1 =>
        simp only [treeMulDepth, Nat.clog_one_right]
    | n + 2 =>
        unfold treeMulDepth
        dsimp only
        have h1 : 1 ≤ (n + 2) / 2 := by omega
        have h2 : 1 ≤ n + 2 - (n + 2) / 2 := by omega
        have hlt1 : (n + 2) / 2 < n + 2 := by omega
        have hlt2 : n + 2 - (n + 2) / 2 < n + 2 := by omega
        rw [ih _ hlt1 h1, ih _ hlt2 h2]
        have hle : (n + 2) / 2 ≤ n + 2 - (n + 2) / 2 := by omega
        have hmono : Nat.clog 2 ((n + 2) / 2) ≤ Nat.clog 2 (n + 2 - (n + 2) / 2) :=
          Nat.clog_mono_right 2 hle
        rw [max_eq_right hmono]
        symm
        rw [Nat.clog_of_one_lt (by omega) (by omega)]
        have hceil : (n + 2 + 2 - 1) / 2 = n + 2 - (n + 2) / 2 := by omega
        rw [hceil, Nat.add_comm]

attribute [nolint defsWithUnderscore]
  EinsumSpec.opAxes EinsumSpec.outAxes allAxes contractAxes broadcastAxes missingAxes PosVal
  AxisVal Tensor AxisVal.toPosVal restrictVal joinVal joinValEquiv PosVal.Consistent
  instDecidablePosValConsistent findAxisPos restrictPos joinPos splitPosLeft splitPosRight
  joinPosEquiv posValEquivOfPerm evalEinsum broadcastTensor hadamardProd reduceTensor diagPlace
  zeroPadTensor embedPos embedVal treeMul treeMulDepth

end Papers.arxiv_2507_07972
