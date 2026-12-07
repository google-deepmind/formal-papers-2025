module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew W. Scroggs, Pablo D. Brubeck,
   Joseph P. Dean, Jørgen S. Dokken, India Marsden, "DefElement: an encyclopedia of finite
   element definitions", arXiv:2506.20188, https://arxiv.org/abs/2506.20188. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2506_20188.PolynomialSpaces

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Polynomial and Lagrange Subdegrees and Superdegrees Across All Reference Cells

This module formalizes the four DefElement notions of finite element degree on a reference cell
`c : CellType` and function space `V : Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)` under standard Lean
axioms by comparing the cell-restricted subspace `cellSpaceOn c.refSet V` against
`cellCompletePolySpace c k` and `cellNaturalPolySpace c k`. Restricting to `c.refSet` eliminates
ambient division-by-zero artifacts outside `refPyramid` so that all four ordering inequalities hold
unconditionally across all seven cell types (including `.pyramid`).

## Main declarations

* `Papers.arxiv_2506_20188.polySubdegree`, `Papers.arxiv_2506_20188.polySuperdegree`,
  `Papers.arxiv_2506_20188.lagrangeSubdegree`, `Papers.arxiv_2506_20188.lagrangeSuperdegree`:
  polynomial and Lagrange subdegrees and superdegrees on `c.refSet`, returning `none` when
  undefined, with `_eq_some_iff`, `_eq_some_iff_succ`, and `_eq_none_iff` characterizations.
* `Papers.arxiv_2506_20188.lagrangeSubdegree_eq_polySubdegree_of_isSimplex`,
  `Papers.arxiv_2506_20188.lagrangeSuperdegree_eq_polySuperdegree_of_isSimplex`: coincidence of
  Lagrange and polynomial degrees on simplex cells.
* `Papers.arxiv_2506_20188.polySubdegree_le_polySuperdegree`,
  `Papers.arxiv_2506_20188.lagrangeSubdegree_le_lagrangeSuperdegree`,
  `Papers.arxiv_2506_20188.lagrangeSubdegree_le_polySubdegree`,
  `Papers.arxiv_2506_20188.lagrangeSuperdegree_le_polySuperdegree`,
  `Papers.arxiv_2506_20188.exists_polySubdegree_ge_of_lagrangeSubdegree_eq_some`,
  `Papers.arxiv_2506_20188.exists_lagrangeSuperdegree_le_of_polySuperdegree_eq_some`:
  unconditional ordering inequalities across all seven `CellType` values (with zero `c ≠ .pyramid`
  restrictions).
* Exact degree evaluations on `completePolySpace c k`, `naturalPolySpace c k` (including
  `polySubdegree = some k` across all seven cells and `polySuperdegree = none` on `.pyramid` for
  `1 ≤ k`), `pyramidLagrangeSpace k`, `bubbleIntervalSpace`, and `expIntervalSpace`.

## Source correspondence

* `main.tex` (`arXiv:2506.20188`, Section 2.3):
  * : `polySubdegree`, `polySubdegree_eq_some_iff`,
    `polySubdegree_eq_some_iff_succ`, `polySubdegree_eq_none_iff`
  * : `polySuperdegree`, `polySuperdegree_eq_some_iff`,
    `polySuperdegree_eq_some_iff_succ`, `polySuperdegree_eq_none_iff`
  * : `lagrangeSubdegree`, `lagrangeSubdegree_eq_some_iff`,
    `lagrangeSubdegree_eq_some_iff_succ`, `lagrangeSubdegree_eq_none_iff`
  * : `lagrangeSuperdegree`, `lagrangeSuperdegree_eq_some_iff`,
    `lagrangeSuperdegree_eq_some_iff_succ`, `lagrangeSuperdegree_eq_none_iff`
  * Discussion following : simplex coincidence, ordering inequalities, exact
    degrees of `completePolySpace`, `naturalPolySpace`, `pyramidLagrangeSpace`,
    `bubbleIntervalSpace`, and `expIntervalSpace`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_20188

open FiniteElement Polynomial
open scoped Matrix Topology

attribute [local instance] PolytopeCell.entityFintype PolytopeCell.entityDecEq
attribute [local instance] EmbeddedPolytopeCell.entityFintype EmbeddedPolytopeCell.entityDecEq
/-! ### 1. Generic Monotone-Family Helpers -/

section Helpers

private noncomputable def subdegreeOf {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (F : ℕ → Submodule ℝ W) (U : Submodule ℝ W) : Option ℕ := by
  classical
  exact if h : F 0 ≤ U ∧ ∃ n, ¬ F n ≤ U then some (Nat.find h.2 - 1) else none

private noncomputable def superdegreeOf {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (F : ℕ → Submodule ℝ W) (U : Submodule ℝ W) : Option ℕ := by
  classical
  exact if h : ∃ k, U ≤ F k then some (Nat.find h) else none

private theorem subdegreeOf_eq_some_iff_succ {W : Type*} [AddCommMonoid W] [Module ℝ W]
    {F : ℕ → Submodule ℝ W} (hmono : ∀ {a b}, a ≤ b → F a ≤ F b)
    (U : Submodule ℝ W) (k : ℕ) :
    subdegreeOf F U = some k ↔ F k ≤ U ∧ ¬ F (k + 1) ≤ U := by
  classical
  unfold subdegreeOf
  constructor
  · intro h
    split_ifs at h with hex
    have hk : Nat.find hex.2 - 1 = k := Option.some.inj h
    have hne0 : Nat.find hex.2 ≠ 0 := fun h0 ↦ by
      have hspec := Nat.find_spec hex.2; rw [h0] at hspec; exact hspec hex.1
    have hfind : Nat.find hex.2 = k + 1 := by omega
    refine ⟨?_, by simpa [hfind] using Nat.find_spec hex.2⟩
    by_contra hc
    exact Nat.find_min hex.2 (show k < Nat.find hex.2 by omega) hc
  · rintro ⟨hk, hsucc⟩
    have hex : F 0 ≤ U ∧ ∃ n, ¬ F n ≤ U := ⟨(hmono (Nat.zero_le k)).trans hk, ⟨k + 1, hsucc⟩⟩
    split_ifs; congr 1
    have hle : Nat.find hex.2 ≤ k + 1 := Nat.find_min' hex.2 hsucc
    have hge : k + 1 ≤ Nat.find hex.2 := by
      by_contra hlt
      exact Nat.find_spec hex.2 ((hmono (by omega : Nat.find hex.2 ≤ k)).trans hk)
    omega

private theorem subdegreeOf_eq_some_iff {W : Type*} [AddCommMonoid W] [Module ℝ W]
    {F : ℕ → Submodule ℝ W} (hmono : ∀ {a b}, a ≤ b → F a ≤ F b)
    (U : Submodule ℝ W) (k : ℕ) :
    subdegreeOf F U = some k ↔ F k ≤ U ∧ ∀ m, F m ≤ U → m ≤ k := by
  rw [subdegreeOf_eq_some_iff_succ hmono]
  refine ⟨fun ⟨hk, hsucc⟩ ↦ ⟨hk, fun m hm ↦ ?_⟩,
    fun ⟨hk, hmax⟩ ↦ ⟨hk, fun hsucc ↦ by have := hmax (k + 1) hsucc; omega⟩⟩
  by_contra hgt
  exact hsucc ((hmono (by omega : k + 1 ≤ m)).trans hm)

private theorem subdegreeOf_eq_none_iff {W : Type*} [AddCommMonoid W] [Module ℝ W]
    {F : ℕ → Submodule ℝ W} (U : Submodule ℝ W) (hbound : ∃ n, ¬ F n ≤ U) :
    subdegreeOf F U = none ↔ ¬ F 0 ≤ U := by
  classical
  unfold subdegreeOf
  split_ifs with hex
  · simp [hex.1]
  · exact ⟨fun _ h0 ↦ hex ⟨h0, hbound⟩, fun _ ↦ rfl⟩

private theorem superdegreeOf_eq_some_iff {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (F : ℕ → Submodule ℝ W) (U : Submodule ℝ W) (k : ℕ) :
    superdegreeOf F U = some k ↔ U ≤ F k ∧ ∀ m < k, ¬ U ≤ F m := by
  classical
  unfold superdegreeOf
  constructor
  · intro h
    split_ifs at h with hex
    have hk : Nat.find hex = k := Option.some.inj h
    exact ⟨hk ▸ Nat.find_spec hex, fun m hm ↦ Nat.find_min hex (hk.symm ▸ hm)⟩
  · rintro ⟨hk, hmin⟩
    have hex : ∃ n, U ≤ F n := ⟨k, hk⟩
    split_ifs; congr 1
    exact le_antisymm (Nat.find_min' hex hk) (by
      by_contra hlt
      exact hmin (Nat.find hex) (Nat.lt_of_not_ge hlt) (Nat.find_spec hex))

private theorem superdegreeOf_eq_some_iff_succ {W : Type*} [AddCommMonoid W] [Module ℝ W]
    {F : ℕ → Submodule ℝ W} (hmono : ∀ {a b}, a ≤ b → F a ≤ F b)
    (U : Submodule ℝ W) (k : ℕ) :
    superdegreeOf F U = some (k + 1) ↔ U ≤ F (k + 1) ∧ ¬ U ≤ F k := by
  rw [superdegreeOf_eq_some_iff]
  refine ⟨fun ⟨hle, hlt⟩ ↦ ⟨hle, hlt k (Nat.lt_succ_self k)⟩,
    fun ⟨hle, hnot⟩ ↦ ⟨hle, fun m hm hmle ↦ hnot (hmle.trans (hmono (Nat.le_of_lt_succ hm)))⟩⟩

private theorem superdegreeOf_eq_none_iff {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (F : ℕ → Submodule ℝ W) (U : Submodule ℝ W) :
    superdegreeOf F U = none ↔ ∀ k, ¬ U ≤ F k := by
  classical
  unfold superdegreeOf
  split_ifs with hex
  · rcases hex with ⟨k, hk⟩; exact ⟨by simp, fun h ↦ absurd hk (h k)⟩
  · exact ⟨fun _ k hk ↦ hex ⟨k, hk⟩, fun _ ↦ rfl⟩

end Helpers

/-! ### 2. Polynomial and Lagrange Subdegrees and Superdegrees -/

section Degrees

/-- The **polynomial subdegree** of `V` on cell `c`: the largest `k : ℕ` such that
`cellCompletePolySpace c k ≤ cellSpaceOn c.refSet V`, or `none` if undefined. -/
@[expose] noncomputable def polySubdegree (c : CellType)
    (V : Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)) : Option ℕ := by
  classical
  exact if h : cellCompletePolySpace c 0 ≤ cellSpaceOn c.refSet V ∧
      ∃ n, ¬ cellCompletePolySpace c n ≤ cellSpaceOn c.refSet V then some (Nat.find h.2 - 1)
  else none

/-- The **polynomial superdegree** of `V` on cell `c`: the smallest `k : ℕ` such that
`cellSpaceOn c.refSet V ≤ cellCompletePolySpace c k`, or `none` if no such `k` exists. -/
@[expose] noncomputable def polySuperdegree (c : CellType)
    (V : Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)) : Option ℕ := by
  classical
  exact if h : ∃ k, cellSpaceOn c.refSet V ≤ cellCompletePolySpace c k then some (Nat.find h)
  else none

/-- The **Lagrange subdegree** of `V` on cell `c`: the largest `k : ℕ` such that
`cellNaturalPolySpace c k ≤ cellSpaceOn c.refSet V`, or `none` if undefined. -/
@[expose] noncomputable def lagrangeSubdegree (c : CellType)
    (V : Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)) : Option ℕ := by
  classical
  exact if h : cellNaturalPolySpace c 0 ≤ cellSpaceOn c.refSet V ∧
      ∃ n, ¬ cellNaturalPolySpace c n ≤ cellSpaceOn c.refSet V then some (Nat.find h.2 - 1)
  else none

/-- The **Lagrange superdegree** of `V` on cell `c`: the smallest `k : ℕ` such that
`cellSpaceOn c.refSet V ≤ cellNaturalPolySpace c k`, or `none` if no such `k` exists. -/
@[expose] noncomputable def lagrangeSuperdegree (c : CellType)
    (V : Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)) : Option ℕ := by
  classical
  exact if h : ∃ k, cellSpaceOn c.refSet V ≤ cellNaturalPolySpace c k then some (Nat.find h)
  else none

private theorem polySubdegree_eq_subdegreeOf (c : CellType)
    (V : Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)) :
    polySubdegree c V = subdegreeOf (cellCompletePolySpace c) (cellSpaceOn c.refSet V) := rfl
private theorem polySuperdegree_eq_superdegreeOf (c : CellType)
    (V : Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)) :
    polySuperdegree c V = superdegreeOf (cellCompletePolySpace c) (cellSpaceOn c.refSet V) := rfl
private theorem lagrangeSubdegree_eq_subdegreeOf (c : CellType)
    (V : Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)) :
    lagrangeSubdegree c V = subdegreeOf (cellNaturalPolySpace c) (cellSpaceOn c.refSet V) := rfl
private theorem lagrangeSuperdegree_eq_superdegreeOf (c : CellType)
    (V : Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)) :
    lagrangeSuperdegree c V = superdegreeOf (cellNaturalPolySpace c) (cellSpaceOn c.refSet V) := rfl

theorem polySubdegree_eq_some_iff (c : CellType)
    (V : Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)) (k : ℕ) :
    polySubdegree c V = some k ↔
      cellCompletePolySpace c k ≤ cellSpaceOn c.refSet V ∧
        ∀ m, cellCompletePolySpace c m ≤ cellSpaceOn c.refSet V → m ≤ k :=
  subdegreeOf_eq_some_iff (cellCompletePolySpace_mono c) (cellSpaceOn c.refSet V) k
theorem polySubdegree_eq_some_iff_succ (c : CellType)
    (V : Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)) (k : ℕ) :
    polySubdegree c V = some k ↔
      cellCompletePolySpace c k ≤ cellSpaceOn c.refSet V ∧
        ¬ cellCompletePolySpace c (k + 1) ≤ cellSpaceOn c.refSet V :=
  subdegreeOf_eq_some_iff_succ (cellCompletePolySpace_mono c) (cellSpaceOn c.refSet V) k
theorem polySubdegree_eq_none_iff (c : CellType)
    (V : Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)) [Module.Finite ℝ V] :
    polySubdegree c V = none ↔ ¬ cellCompletePolySpace c 0 ≤ cellSpaceOn c.refSet V :=
  subdegreeOf_eq_none_iff (cellSpaceOn c.refSet V)
    (exists_not_cellCompletePolySpace_le c (cellSpaceOn c.refSet V))

theorem polySuperdegree_eq_some_iff (c : CellType)
    (V : Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)) (k : ℕ) :
    polySuperdegree c V = some k ↔
      cellSpaceOn c.refSet V ≤ cellCompletePolySpace c k ∧
        ∀ m < k, ¬ cellSpaceOn c.refSet V ≤ cellCompletePolySpace c m :=
  superdegreeOf_eq_some_iff (cellCompletePolySpace c) (cellSpaceOn c.refSet V) k
theorem polySuperdegree_eq_some_iff_succ (c : CellType)
    (V : Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)) (k : ℕ) :
    polySuperdegree c V = some (k + 1) ↔
      cellSpaceOn c.refSet V ≤ cellCompletePolySpace c (k + 1) ∧
        ¬ cellSpaceOn c.refSet V ≤ cellCompletePolySpace c k :=
  superdegreeOf_eq_some_iff_succ (cellCompletePolySpace_mono c) (cellSpaceOn c.refSet V) k
theorem polySuperdegree_eq_none_iff (c : CellType)
    (V : Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)) :
    polySuperdegree c V = none ↔ ∀ k, ¬ cellSpaceOn c.refSet V ≤ cellCompletePolySpace c k :=
  superdegreeOf_eq_none_iff (cellCompletePolySpace c) (cellSpaceOn c.refSet V)

theorem lagrangeSubdegree_eq_some_iff (c : CellType)
    (V : Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)) (k : ℕ) :
    lagrangeSubdegree c V = some k ↔
      cellNaturalPolySpace c k ≤ cellSpaceOn c.refSet V ∧
        ∀ m, cellNaturalPolySpace c m ≤ cellSpaceOn c.refSet V → m ≤ k :=
  subdegreeOf_eq_some_iff (cellNaturalPolySpace_mono c) (cellSpaceOn c.refSet V) k
theorem lagrangeSubdegree_eq_some_iff_succ (c : CellType)
    (V : Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)) (k : ℕ) :
    lagrangeSubdegree c V = some k ↔
      cellNaturalPolySpace c k ≤ cellSpaceOn c.refSet V ∧
        ¬ cellNaturalPolySpace c (k + 1) ≤ cellSpaceOn c.refSet V :=
  subdegreeOf_eq_some_iff_succ (cellNaturalPolySpace_mono c) (cellSpaceOn c.refSet V) k
theorem lagrangeSubdegree_eq_none_iff (c : CellType)
    (V : Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)) [Module.Finite ℝ V] :
    lagrangeSubdegree c V = none ↔ ¬ cellNaturalPolySpace c 0 ≤ cellSpaceOn c.refSet V :=
  subdegreeOf_eq_none_iff (cellSpaceOn c.refSet V)
    (exists_not_cellNaturalPolySpace_le c (cellSpaceOn c.refSet V))

theorem lagrangeSuperdegree_eq_some_iff (c : CellType)
    (V : Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)) (k : ℕ) :
    lagrangeSuperdegree c V = some k ↔
      cellSpaceOn c.refSet V ≤ cellNaturalPolySpace c k ∧
        ∀ m < k, ¬ cellSpaceOn c.refSet V ≤ cellNaturalPolySpace c m :=
  superdegreeOf_eq_some_iff (cellNaturalPolySpace c) (cellSpaceOn c.refSet V) k
theorem lagrangeSuperdegree_eq_some_iff_succ (c : CellType)
    (V : Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)) (k : ℕ) :
    lagrangeSuperdegree c V = some (k + 1) ↔
      cellSpaceOn c.refSet V ≤ cellNaturalPolySpace c (k + 1) ∧
        ¬ cellSpaceOn c.refSet V ≤ cellNaturalPolySpace c k :=
  superdegreeOf_eq_some_iff_succ (cellNaturalPolySpace_mono c) (cellSpaceOn c.refSet V) k
theorem lagrangeSuperdegree_eq_none_iff (c : CellType)
    (V : Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)) :
    lagrangeSuperdegree c V = none ↔ ∀ k, ¬ cellSpaceOn c.refSet V ≤ cellNaturalPolySpace c k :=
  superdegreeOf_eq_none_iff (cellNaturalPolySpace c) (cellSpaceOn c.refSet V)

/-! ### 3. Simplex Coincidence and Unconditional Ordering Inequalities -/

/-- On any simplex cell, the Lagrange subdegree equals the polynomial subdegree. -/
theorem lagrangeSubdegree_eq_polySubdegree_of_isSimplex {c : CellType} (hc : c.isSimplex)
    (V : Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)) :
    lagrangeSubdegree c V = polySubdegree c V := by
  have heq : cellNaturalPolySpace c = cellCompletePolySpace c :=
    funext (cellNaturalPolySpace_eq_cellCompletePolySpace_of_isSimplex hc)
  rw [lagrangeSubdegree_eq_subdegreeOf, polySubdegree_eq_subdegreeOf, heq]

/-- On any simplex cell, the Lagrange superdegree equals the polynomial superdegree. -/
theorem lagrangeSuperdegree_eq_polySuperdegree_of_isSimplex {c : CellType} (hc : c.isSimplex)
    (V : Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)) :
    lagrangeSuperdegree c V = polySuperdegree c V := by
  have heq : cellNaturalPolySpace c = cellCompletePolySpace c :=
    funext (cellNaturalPolySpace_eq_cellCompletePolySpace_of_isSimplex hc)
  rw [lagrangeSuperdegree_eq_superdegreeOf, polySuperdegree_eq_superdegreeOf, heq]

/-- Whenever both are defined, the polynomial subdegree is at most the polynomial superdegree. -/
theorem polySubdegree_le_polySuperdegree {c : CellType}
    {V : Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)} {kSub kSup : ℕ}
    (hSub : polySubdegree c V = some kSub) (hSup : polySuperdegree c V = some kSup) :
    kSub ≤ kSup :=
  le_of_cellCompletePolySpace_le
    (((polySubdegree_eq_some_iff c V kSub).mp hSub).1.trans
      ((polySuperdegree_eq_some_iff c V kSup).mp hSup).1)

/-- Whenever both are defined, the Lagrange subdegree is at most the Lagrange superdegree. -/
theorem lagrangeSubdegree_le_lagrangeSuperdegree {c : CellType}
    {V : Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)} {kSub kSup : ℕ}
    (hSub : lagrangeSubdegree c V = some kSub) (hSup : lagrangeSuperdegree c V = some kSup) :
    kSub ≤ kSup :=
  le_of_cellNaturalPolySpace_le
    (((lagrangeSubdegree_eq_some_iff c V kSub).mp hSub).1.trans
      ((lagrangeSuperdegree_eq_some_iff c V kSup).mp hSup).1)

/-- On **every** cell `c : CellType` (including `.pyramid`), whenever both are defined, the
Lagrange subdegree is at most the polynomial subdegree. -/
theorem lagrangeSubdegree_le_polySubdegree {c : CellType}
    {V : Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)} {kL kP : ℕ}
    (hL : lagrangeSubdegree c V = some kL) (hP : polySubdegree c V = some kP) :
    kL ≤ kP := by
  rw [lagrangeSubdegree_eq_some_iff] at hL
  rw [polySubdegree_eq_some_iff] at hP
  exact hP.2 kL ((cellCompletePolySpace_le_cellNaturalPolySpace c kL).trans hL.1)

/-- On **every** cell `c : CellType` (including `.pyramid`), for finite-dimensional `V`, a defined
Lagrange subdegree implies a defined polynomial subdegree that is at least as large. -/
theorem exists_polySubdegree_ge_of_lagrangeSubdegree_eq_some {c : CellType}
    {V : Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)} [Module.Finite ℝ V] {kL : ℕ}
    (hL : lagrangeSubdegree c V = some kL) :
    ∃ kP, polySubdegree c V = some kP ∧ kL ≤ kP := by
  have h0 : cellCompletePolySpace c 0 ≤ cellSpaceOn c.refSet V := by
    rw [← cellNaturalPolySpace_zero_eq_cellCompletePolySpace_zero c]
    exact (cellNaturalPolySpace_mono c (Nat.zero_le kL)).trans
      ((lagrangeSubdegree_eq_some_iff c V kL).mp hL).1
  cases hP : polySubdegree c V with
  | none => exact absurd ((polySubdegree_eq_none_iff c V).mp hP) (not_not.mpr h0)
  | some kP => exact ⟨kP, rfl, lagrangeSubdegree_le_polySubdegree hL hP⟩

/-- On **every** cell `c : CellType` (including `.pyramid`), whenever both are defined, the
Lagrange superdegree is at most the polynomial superdegree. -/
theorem lagrangeSuperdegree_le_polySuperdegree {c : CellType}
    {V : Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)} {kL kP : ℕ}
    (hL : lagrangeSuperdegree c V = some kL) (hP : polySuperdegree c V = some kP) :
    kL ≤ kP := by
  rw [lagrangeSuperdegree_eq_some_iff] at hL
  rw [polySuperdegree_eq_some_iff] at hP
  by_contra hgt
  exact hL.2 kP (Nat.lt_of_not_ge hgt)
    (hP.1.trans (cellCompletePolySpace_le_cellNaturalPolySpace c kP))

/-- On **every** cell `c : CellType` (including `.pyramid`), a defined polynomial superdegree
implies a defined Lagrange superdegree that is at most as large. -/
theorem exists_lagrangeSuperdegree_le_of_polySuperdegree_eq_some {c : CellType}
    {V : Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)} {kP : ℕ}
    (hP : polySuperdegree c V = some kP) :
    ∃ kL, lagrangeSuperdegree c V = some kL ∧ kL ≤ kP := by
  have hle : cellSpaceOn c.refSet V ≤ cellNaturalPolySpace c kP :=
    ((polySuperdegree_eq_some_iff c V kP).mp hP).1.trans
      (cellCompletePolySpace_le_cellNaturalPolySpace c kP)
  cases hL : lagrangeSuperdegree c V with
  | none => exact absurd hle ((lagrangeSuperdegree_eq_none_iff c V).mp hL kP)
  | some kL => exact ⟨kL, rfl, lagrangeSuperdegree_le_polySuperdegree hL hP⟩

/-! ### 4. Exact Degrees on Canonical Spaces, Pyramid Lagrange, Bubble, and Exponential Spaces -/

/-- The polynomial subdegree of `completePolySpace c k` is `some k` on every cell `c`. -/
theorem polySubdegree_completePolySpace (c : CellType) (k : ℕ) :
    polySubdegree c (completePolySpace c k) = some k := by
  rw [polySubdegree_eq_some_iff]
  exact ⟨le_rfl, fun _ hm ↦ le_of_cellCompletePolySpace_le hm⟩

/-- The polynomial superdegree of `completePolySpace c k` is `some k` on every cell `c`. -/
theorem polySuperdegree_completePolySpace (c : CellType) (k : ℕ) :
    polySuperdegree c (completePolySpace c k) = some k := by
  rw [polySuperdegree_eq_some_iff]
  exact ⟨le_rfl, fun m hm hle ↦ by have := le_of_cellCompletePolySpace_le hle; omega⟩

/-- The Lagrange subdegree of `naturalPolySpace c k` is `some k` on every cell `c`. -/
theorem lagrangeSubdegree_naturalPolySpace (c : CellType) (k : ℕ) :
    lagrangeSubdegree c (naturalPolySpace c k) = some k := by
  rw [lagrangeSubdegree_eq_some_iff]
  exact ⟨le_rfl, fun _ hm ↦ le_of_cellNaturalPolySpace_le hm⟩

/-- The Lagrange superdegree of `naturalPolySpace c k` is `some k` on every cell `c`. -/
theorem lagrangeSuperdegree_naturalPolySpace (c : CellType) (k : ℕ) :
    lagrangeSuperdegree c (naturalPolySpace c k) = some k := by
  rw [lagrangeSuperdegree_eq_some_iff]
  exact ⟨le_rfl, fun m hm hle ↦ by have := le_of_cellNaturalPolySpace_le hle; omega⟩

/-- On **all seven cell types `c : CellType`** (including `.pyramid`), the polynomial subdegree of
`naturalPolySpace c k` is `some k`. -/
theorem polySubdegree_naturalPolySpace (c : CellType) (k : ℕ) :
    polySubdegree c (naturalPolySpace c k) = some k := by
  rw [polySubdegree_eq_some_iff]
  exact ⟨cellCompletePolySpace_le_cellNaturalPolySpace c k,
    fun _ hm ↦ le_of_cellCompletePolySpace_le_cellNaturalPolySpace hm⟩

/-- On a quadrilateral, `polySubdegree` of `naturalPolySpace .quadrilateral k` is `some k`. -/
theorem polySubdegree_naturalPolySpace_quadrilateral (k : ℕ) :
    polySubdegree .quadrilateral (naturalPolySpace .quadrilateral k) = some k :=
  polySubdegree_naturalPolySpace .quadrilateral k

/-- On a prism, `polySubdegree` of `naturalPolySpace .prism k` is `some k`. -/
theorem polySubdegree_naturalPolySpace_prism (k : ℕ) :
    polySubdegree .prism (naturalPolySpace .prism k) = some k :=
  polySubdegree_naturalPolySpace .prism k

/-- On a hexahedron, `polySubdegree` of `naturalPolySpace .hexahedron k` is `some k`. -/
theorem polySubdegree_naturalPolySpace_hexahedron (k : ℕ) :
    polySubdegree .hexahedron (naturalPolySpace .hexahedron k) = some k :=
  polySubdegree_naturalPolySpace .hexahedron k

/-- On a pyramid, `polySubdegree` of `naturalPolySpace .pyramid k` is `some k`. -/
theorem polySubdegree_naturalPolySpace_pyramid (k : ℕ) :
    polySubdegree .pyramid (naturalPolySpace .pyramid k) = some k :=
  polySubdegree_naturalPolySpace .pyramid k

/-- On a quadrilateral, the polynomial superdegree of `naturalPolySpace .quadrilateral k` is
`some (2 * k)`. -/
theorem polySuperdegree_naturalPolySpace_quadrilateral (k : ℕ) :
    polySuperdegree .quadrilateral (naturalPolySpace .quadrilateral k) = some (2 * k) := by
  rw [polySuperdegree_eq_some_iff]
  refine ⟨cellSpaceOn_mono _ (naturalPolySpace_le_completePolySpace_quadrilateral k),
    fun m hm hle ↦ ?_⟩
  obtain ⟨g, hg, heq⟩ := cellSpaceOn_le_iff.mp hle
    (fun x : Fin 2 → ℝ ↦ (x 0) ^ k * (x 1) ^ k) (monomial_mem_quadPolySpace le_rfl le_rfl)
  obtain ⟨p, hp, hpeq⟩ := exists_poly_eq_smul_of_mem_completePolySpace hg ![1, 1]
  have h2k : 2 * k ≤ m := le_of_pow_eq_poly_eval_on_Icc hp fun t ht ↦ by
    have hmem : t • ![(1 : ℝ), 1] ∈ refQuadrilateral := by
      simp [mem_refQuadrilateral_iff, ht.1, ht.2]
    have hpow : t ^ (2 * k) = t ^ k * t ^ k := by rw [two_mul, pow_add]
    rw [hpow, ← hpeq t, ← heq hmem]
    simp [Pi.smul_apply]
  omega

/-- On a prism, the polynomial superdegree of `naturalPolySpace .prism k` is `some (2 * k)`. -/
theorem polySuperdegree_naturalPolySpace_prism (k : ℕ) :
    polySuperdegree .prism (naturalPolySpace .prism k) = some (2 * k) := by
  rw [polySuperdegree_eq_some_iff]
  refine ⟨cellSpaceOn_mono _ (naturalPolySpace_le_completePolySpace_prism k),
    fun m hm hle ↦ ?_⟩
  obtain ⟨g, hg, heq⟩ := cellSpaceOn_le_iff.mp hle
    (fun x : Fin 3 → ℝ ↦ (x 0) ^ k * (x 1) ^ 0 * (x 2) ^ k)
    (monomial_mem_prismPolySpace (by omega) le_rfl)
  obtain ⟨p, hp, hpeq⟩ := exists_poly_eq_smul_of_mem_completePolySpace hg ![1, 0, 1]
  have h2k : 2 * k ≤ m := le_of_pow_eq_poly_eval_on_Icc hp fun t ht ↦ by
    have hmem : t • ![(1 : ℝ), 0, 1] ∈ refPrism := by simp [mem_refPrism_iff, ht.1, ht.2]
    have hpow : t ^ (2 * k) = t ^ k * t ^ k := by rw [two_mul, pow_add]
    rw [hpow, ← hpeq t, ← heq hmem]
    simp [Pi.smul_apply]
  omega

/-- On a hexahedron, the polynomial superdegree of `naturalPolySpace .hexahedron k` is
`some (3 * k)`. -/
theorem polySuperdegree_naturalPolySpace_hexahedron (k : ℕ) :
    polySuperdegree .hexahedron (naturalPolySpace .hexahedron k) = some (3 * k) := by
  rw [polySuperdegree_eq_some_iff]
  refine ⟨cellSpaceOn_mono _ (naturalPolySpace_le_completePolySpace_hexahedron k),
    fun m hm hle ↦ ?_⟩
  obtain ⟨g, hg, heq⟩ := cellSpaceOn_le_iff.mp hle
    (fun x : Fin 3 → ℝ ↦ (x 0) ^ k * (x 1) ^ k * (x 2) ^ k)
    (monomial_mem_hexahedronPolySpace le_rfl le_rfl le_rfl)
  obtain ⟨p, hp, hpeq⟩ := exists_poly_eq_smul_of_mem_completePolySpace hg ![1, 1, 1]
  have h3k : 3 * k ≤ m := le_of_pow_eq_poly_eval_on_Icc hp fun t ht ↦ by
    have hmem : t • ![(1 : ℝ), 1, 1] ∈ refHexahedron := by
      simp [mem_refHexahedron_iff, ht.1, ht.2]
    have hpow : t ^ (3 * k) = t ^ k * t ^ k * t ^ k := by
      rw [show 3 * k = k + k + k by omega, pow_add, pow_add]
    rw [hpow, ← hpeq t, ← heq hmem]
    simp [Pi.smul_apply]
  omega

/-- In degree `0`, `polySuperdegree .pyramid (naturalPolySpace .pyramid 0) = some 0`. -/
theorem polySuperdegree_naturalPolySpace_pyramid_zero :
    polySuperdegree .pyramid (naturalPolySpace .pyramid 0) = some 0 := by
  rw [polySuperdegree_eq_some_iff]
  exact ⟨(cellNaturalPolySpace_zero_eq_cellCompletePolySpace_zero .pyramid).le, by simp⟩

/-- For `1 ≤ k`, `naturalPolySpace .pyramid k` has undefined polynomial superdegree (`none`). -/
theorem polySuperdegree_naturalPolySpace_pyramid_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    polySuperdegree .pyramid (naturalPolySpace .pyramid k) = none :=
  (polySuperdegree_eq_none_iff .pyramid _).mpr
    (not_cellNaturalPolySpace_pyramid_le_cellCompletePolySpace hk)

/-- The polynomial subdegree of `pyramidLagrangeSpace k` on `.pyramid` is `some k`. -/
theorem polySubdegree_pyramidLagrangeSpace (k : ℕ) :
    polySubdegree .pyramid (pyramidLagrangeSpace k) = some k := by
  rw [polySubdegree_eq_some_iff]
  refine ⟨cellCompletePolySpace_pyramid_le_cellPyramidLagrangeSpace k, fun m hm ↦ ?_⟩
  exact le_of_cellCompletePolySpace_le_cellNaturalPolySpace
    (hm.trans (cellPyramidLagrangeSpace_le_cellNaturalPolySpace k))

/-- The Lagrange superdegree of `pyramidLagrangeSpace k` on `.pyramid` is `some k`. -/
theorem lagrangeSuperdegree_pyramidLagrangeSpace (k : ℕ) :
    lagrangeSuperdegree .pyramid (pyramidLagrangeSpace k) = some k := by
  rw [lagrangeSuperdegree_eq_some_iff]
  refine ⟨cellPyramidLagrangeSpace_le_cellNaturalPolySpace k, fun m hm hle ↦ ?_⟩
  have hkm := le_of_cellCompletePolySpace_le_cellNaturalPolySpace
    ((cellCompletePolySpace_pyramid_le_cellPyramidLagrangeSpace k).trans hle)
  omega

/-- In degree `0`, `polySuperdegree .pyramid (pyramidLagrangeSpace 0) = some 0`. -/
theorem polySuperdegree_pyramidLagrangeSpace_zero :
    polySuperdegree .pyramid (pyramidLagrangeSpace 0) = some 0 := by
  rw [polySuperdegree_eq_some_iff]
  exact ⟨cellPyramidLagrangeSpace_zero_eq_cellCompletePolySpace_zero.le, by simp⟩

/-- For `1 ≤ k`, `pyramidLagrangeSpace k` has undefined polynomial superdegree (`none`). -/
theorem polySuperdegree_pyramidLagrangeSpace_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    polySuperdegree .pyramid (pyramidLagrangeSpace k) = none :=
  (polySuperdegree_eq_none_iff .pyramid _).mpr
    (not_cellPyramidLagrangeSpace_le_cellCompletePolySpace hk)

/-- For every `k : ℕ`, `lagrangeSubdegree .pyramid (pyramidLagrangeSpace k) = some 0` because
`x 0 / (1 - x 2) ∈ pyramidRationomialSpace 1` remains rational on `{x 1 = 0}`, whereas every
generator of `pyramidLagrangeSpace k` restricts to a polynomial on `{x 1 = 0}`. -/
theorem lagrangeSubdegree_pyramidLagrangeSpace (k : ℕ) :
    lagrangeSubdegree .pyramid (pyramidLagrangeSpace k) = some 0 := by
  rw [lagrangeSubdegree_eq_some_iff_succ]
  refine ⟨?_, ?_⟩
  · rw [cellNaturalPolySpace_zero_eq_cellCompletePolySpace_zero .pyramid,
      ← cellPyramidLagrangeSpace_zero_eq_cellCompletePolySpace_zero]
    exact cellPyramidLagrangeSpace_mono (Nat.zero_le k)
  · intro hle
    let f : (Fin 3 → ℝ) → ℝ :=
      fun x ↦ ((x 0) ^ 1 * (x 1) ^ 0 * (x 2) ^ 0) / (1 - x 2) ^ (1 + 0)
    obtain ⟨g, hg, heq⟩ := cellSpaceOn_le_iff.mp hle f
      (generator_mem_pyramidRationomialSpace (p₀ := 1) (p₁ := 0) (p₂ := 0) le_rfl (by omega)
        (by omega))
    let γ : ℝ → Fin 3 → ℝ := fun t ↦ ![(1 : ℝ) / 4, 0, t]
    obtain ⟨p, hpeq⟩ : ∃ p : Polynomial ℝ, ∀ t : ℝ, g (γ t) = p.eval t := by
      refine Submodule.span_induction (fun h hh ↦ ?_) ⟨0, fun _ ↦ by simp⟩ ?_ ?_ hg
      · rcases hh with ⟨p₀, p₁, p₂, _, _, rfl⟩
        by_cases hp₁ : p₁ = 0
        · subst hp₁; exact ⟨C (((1 : ℝ) / 4) ^ p₀) * X ^ p₂, fun t ↦ by simp [γ]⟩
        · exact ⟨0, fun t ↦ by simp [γ, zero_pow hp₁]⟩
      · rintro f₁ f₂ _ _ ⟨p₁, h₁⟩ ⟨p₂, h₂⟩; exact ⟨p₁ + p₂, fun t ↦ by simp [h₁ t, h₂ t]⟩
      · rintro a f _ ⟨p, h⟩; exact ⟨C a * p, fun t ↦ by simp [h t]⟩
    refine not_div_one_sub_eq_poly_eval_on_Icc (a := (1 : ℝ) / 4) (by norm_num) p fun t ht ↦ ?_
    have hmem : γ t ∈ refPyramid := by
      simp only [γ, mem_refPyramid_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨by norm_num, by norm_num, ht.1, by linarith [ht.2], by linarith [ht.2],
        by linarith [ht.2]⟩
    rw [← hpeq t, ← heq hmem]
    simp only [f, γ, Matrix.cons_val_zero, Matrix.cons_val, pow_one, pow_zero]
    ring

/-- Specialization to `k = 1`: `lagrangeSubdegree .pyramid (pyramidLagrangeSpace 1) = some 0`. -/
theorem lagrangeSubdegree_pyramidLagrangeSpace_one :
    lagrangeSubdegree .pyramid (pyramidLagrangeSpace 1) = some 0 :=
  lagrangeSubdegree_pyramidLagrangeSpace 1

/-- The one-dimensional quadratic bubble space `span { x ↦ x 0 * (1 - x 0) }` on the interval. -/
@[expose] def bubbleIntervalSpace : Submodule ℝ ((Fin 1 → ℝ) → ℝ) :=
  Submodule.span ℝ {fun x : Fin 1 → ℝ ↦ x 0 * (1 - x 0)}

theorem bubbleIntervalSpace_def :
    bubbleIntervalSpace = Submodule.span ℝ {fun x : Fin 1 → ℝ ↦ x 0 * (1 - x 0)} := rfl

/-- `bubbleIntervalSpace` is finite-dimensional over `ℝ`. -/
instance instModuleFiniteBubbleIntervalSpace : Module.Finite ℝ bubbleIntervalSpace :=
  Module.Finite.span_of_finite ℝ (Set.finite_singleton _)

/-- The quadratic bubble space has undefined polynomial subdegree (`none`). -/
theorem polySubdegree_bubbleIntervalSpace :
    polySubdegree .interval bubbleIntervalSpace = none := by
  rw [polySubdegree_eq_none_iff]
  intro hle
  obtain ⟨g, hg, heq⟩ :=
    cellSpaceOn_le_iff.mp hle _ (one_mem_completePolySpace_zero .interval)
  have hzero : ∀ f ∈ bubbleIntervalSpace, f ![0] = 0 := fun f hf ↦ by
    refine Submodule.span_induction (fun _ h ↦ by subst h; simp) (by simp) ?_ ?_ hf
    · intro _ _ _ _ h₁ h₂; simp [h₁, h₂]
    · intro _ _ _ h; simp [h]
  have hmem : ![(0 : ℝ)] ∈ refInterval := by simp [mem_refInterval_iff]
  have h01 : (1 : ℝ) = 0 := (heq hmem).trans (hzero g hg)
  norm_num at h01

/-- The quadratic bubble space has undefined Lagrange subdegree (`none`). -/
theorem lagrangeSubdegree_bubbleIntervalSpace :
    lagrangeSubdegree .interval bubbleIntervalSpace = none := by
  rw [lagrangeSubdegree_eq_polySubdegree_of_isSimplex (c := .interval) trivial]
  exact polySubdegree_bubbleIntervalSpace

/-- The quadratic bubble space has polynomial superdegree `some 2`. -/
theorem polySuperdegree_bubbleIntervalSpace :
    polySuperdegree .interval bubbleIntervalSpace = some 2 := by
  rw [polySuperdegree_eq_some_iff_succ]
  constructor
  · refine cellSpaceOn_mono _ (Submodule.span_le.mpr ?_)
    rintro _ rfl
    have heq : (fun x : Fin 1 → ℝ ↦ x 0 * (1 - x 0)) =
        (fun x : Fin 1 → ℝ ↦ (x 0) ^ 1) - (fun x : Fin 1 → ℝ ↦ (x 0) ^ 2) := by
      ext x; simp only [Pi.sub_apply]; ring
    rw [heq]
    exact Submodule.sub_mem _ (pow_mem_intervalPolySpace (by omega))
      (pow_mem_intervalPolySpace le_rfl)
  · intro hle
    obtain ⟨g, hg, heq⟩ := cellSpaceOn_le_iff.mp hle
      (fun x : Fin 1 → ℝ ↦ x 0 * (1 - x 0)) (Submodule.subset_span rfl)
    obtain ⟨p, hp, hpeq⟩ := exists_poly_eq_smul_of_mem_completePolySpace hg ![1]
    have hpoly : p = X - X ^ 2 := eq_of_eval_eq_on_Icc zero_lt_one fun t ht ↦ by
      have hmem : t • ![(1 : ℝ)] ∈ refInterval := by simp [mem_refInterval_iff, ht.1, ht.2]
      rw [← hpeq t, ← heq hmem]
      simp [Pi.smul_apply]; ring
    have hc2 : p.coeff 2 ≠ 0 := by rw [hpoly, coeff_sub, coeff_X_pow_self, coeff_X]; norm_num
    have hdeg : 2 ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero hc2
    omega

/-- The quadratic bubble space has Lagrange superdegree `some 2`. -/
theorem lagrangeSuperdegree_bubbleIntervalSpace :
    lagrangeSuperdegree .interval bubbleIntervalSpace = some 2 := by
  rw [lagrangeSuperdegree_eq_polySuperdegree_of_isSimplex (c := .interval) trivial]
  exact polySuperdegree_bubbleIntervalSpace

/-- The one-dimensional exponential space `span { x ↦ Real.exp (x 0) }` on the interval. -/
@[expose] noncomputable def expIntervalSpace : Submodule ℝ ((Fin 1 → ℝ) → ℝ) :=
  Submodule.span ℝ {fun x : Fin 1 → ℝ ↦ Real.exp (x 0)}

theorem expIntervalSpace_def :
    expIntervalSpace = Submodule.span ℝ {fun x : Fin 1 → ℝ ↦ Real.exp (x 0)} := rfl

/-- `expIntervalSpace` is finite-dimensional over `ℝ`. -/
instance instModuleFiniteExpIntervalSpace : Module.Finite ℝ expIntervalSpace :=
  Module.Finite.span_of_finite ℝ (Set.finite_singleton _)

private theorem not_exp_eq_poly_on_Icc :
    ∀ (k : ℕ) {p : Polynomial ℝ} (_ : p.natDegree ≤ k) {a b : ℝ} (_ : a < b),
      ¬ ∀ t ∈ Set.Icc a b, Real.exp t = p.eval t
  | 0, p, hp, a, b, hab, heq => by
    have hpC := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
    have ha : Real.exp a = p.coeff 0 := by
      simpa [eval_C] using (heq a ⟨le_rfl, hab.le⟩).trans (congrArg (eval a) hpC)
    have hb : Real.exp b = p.coeff 0 := by
      simpa [eval_C] using (heq b ⟨hab.le, le_rfl⟩).trans (congrArg (eval b) hpC)
    exact hab.ne (Real.exp_injective (ha.trans hb.symm))
  | k + 1, p, hp, a, b, hab, heq => by
    by_cases hp0 : p.natDegree = 0
    · exact not_exp_eq_poly_on_Icc 0 hp0.le hab heq
    · let a' : ℝ := (2 * a + b) / 3
      let b' : ℝ := (a + 2 * b) / 3
      have hab' : a' < b' := by dsimp [a', b']; linarith
      have hdeg' : p.derivative.natDegree ≤ k := by
        have hlt := Polynomial.natDegree_derivative_lt hp0; omega
      refine not_exp_eq_poly_on_Icc k hdeg' hab' fun t ht ↦ ?_
      have ht_oo : t ∈ Set.Ioo a b :=
        ⟨by dsimp [a'] at ht; linarith [ht.1], by dsimp [b'] at ht; linarith [ht.2]⟩
      have hev : (fun s ↦ Real.exp s - p.eval s) =ᶠ[𝓝 t] (fun _ ↦ (0 : ℝ)) :=
        Filter.eventuallyEq_of_mem (Icc_mem_nhds ht_oo.1 ht_oo.2) fun s hs ↦
          sub_eq_zero.mpr (heq s hs)
      have hd0 : HasDerivAt (fun s ↦ Real.exp s - p.eval s) 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
      have hd1 : HasDerivAt (fun s ↦ Real.exp s - p.eval s)
          (Real.exp t - p.derivative.eval t) t :=
        (Real.hasDerivAt_exp t).sub (p.hasDerivAt t)
      exact sub_eq_zero.mp (hd1.unique hd0)

/-- The exponential space has undefined polynomial subdegree (`none`) on `[0, 1]`. -/
theorem polySubdegree_expIntervalSpace :
    polySubdegree .interval expIntervalSpace = none := by
  rw [polySubdegree_eq_none_iff]; intro hle
  obtain ⟨g, hg, heq⟩ := cellSpaceOn_le_iff.mp hle _ (one_mem_completePolySpace_zero .interval)
  rw [expIntervalSpace_def, Submodule.mem_span_singleton] at hg
  rcases hg with ⟨c, rfl⟩
  have h0 : (1 : ℝ) = c := by
    simpa using heq (show ![(0 : ℝ)] ∈ refInterval by simp [mem_refInterval_iff])
  have h1 : (1 : ℝ) = c * Real.exp 1 := by
    simpa using heq (show ![(1 : ℝ)] ∈ refInterval by simp [mem_refInterval_iff])
  rw [← h0, one_mul] at h1
  linarith [Real.add_one_le_exp (1 : ℝ)]

/-- The exponential space has undefined Lagrange subdegree (`none`) on `[0, 1]`. -/
theorem lagrangeSubdegree_expIntervalSpace :
    lagrangeSubdegree .interval expIntervalSpace = none := by
  rw [lagrangeSubdegree_eq_polySubdegree_of_isSimplex (c := .interval) trivial]
  exact polySubdegree_expIntervalSpace

/-- The exponential space is not equal on `[0, 1]` to any polynomial space, so its polynomial
superdegree is undefined (`none`). -/
theorem polySuperdegree_expIntervalSpace :
    polySuperdegree .interval expIntervalSpace = none := by
  rw [polySuperdegree_eq_none_iff]; intro k hle
  obtain ⟨g, hg, heq⟩ := cellSpaceOn_le_iff.mp hle
    (fun x : Fin 1 → ℝ ↦ Real.exp (x 0)) (Submodule.subset_span rfl)
  obtain ⟨p, hp, hpeq⟩ := exists_poly_eq_smul_of_mem_completePolySpace hg ![1]
  refine not_exp_eq_poly_on_Icc k hp zero_lt_one fun t ht ↦ ?_
  have hmem : t • ![(1 : ℝ)] ∈ refInterval := by simp [mem_refInterval_iff, ht.1, ht.2]
  rw [← hpeq t, ← heq hmem]; simp [Pi.smul_apply]

/-- The exponential space has undefined Lagrange superdegree (`none`) on `[0, 1]`. -/
theorem lagrangeSuperdegree_expIntervalSpace :
    lagrangeSuperdegree .interval expIntervalSpace = none := by
  rw [lagrangeSuperdegree_eq_polySuperdegree_of_isSimplex (c := .interval) trivial]
  exact polySuperdegree_expIntervalSpace

end Degrees

end Papers.arxiv_2506_20188
