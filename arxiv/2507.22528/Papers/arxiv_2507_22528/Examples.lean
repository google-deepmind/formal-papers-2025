module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Tuan Hiep, Khai-Hoan Nguyen-Dang,
   "Supersymmetric Schur polynomials have saturated Newton polytopes", arXiv:2507.22528v2,
   https://arxiv.org/abs/2507.22528. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22528.MainTheorem

import PaperLib.Combinatorics.Young.RowLens
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import TauCeti.Combinatorics.Young.Diagram

/-!
# Worked Examples, Hexagon Extreme Points, and Product-Polytope Non-Inclusion

This module formalizes all worked examples and geometric figures in
`SuperSchur.tex` (`arXiv:2507.22528v2`):

* **Concrete Young diagrams (`diagThreeThreeOne`, `diagFourThreeOne`, `diagTwoOneOne`,
  `diagTwoTwo`, `diagOneOne`, `diagTwo`, `diagOne`)**: explicit shapes and cell/length APIs.
* **Example 1.1 (`SS_Tableau_Exp1.png`, L187–198)**: `exampleTableauOne` of shape `(3, 3, 1)`
  over `(k, ℓ) = (3, 2)` with content `(1, 2, 1, 2, 1)`.
* **Example 1.2 (`SS_Tableau_Exp2.png`, L199–210)**: `exampleTableauTwo` of shape `(4, 3, 1)`
  over `(k, ℓ) = (2, 2)` with content `(2, 1, 3, 2)`.
* **Example 2.1 and Figure 1 (`\label{lat_pol}`, L628–696)**:
  `exampleTwoTwoOne_mem_support_iff`, `exampleTwoTwoOne_superSchurPoly_eq`,
  `exampleTwoTwoOne_vertices_mem_extremePoints`, `exampleTwoTwoOne_center_not_mem_extremePoints`,
  and `exampleTwoTwoOne_hasSaturatedNewtonPolytope` for `(2, 1, 1)` over `(k, ℓ) = (2, 1)`.
* **Schur-product non-inclusion (L126)**:
  `exists_incomparable_schur_skewSchur_newtonPolytope`.

## Main declarations

* `diagThreeThreeOne`, `exampleTableauOne`, `tCount_exampleTableauOne`, `uCount_exampleTableauOne`
* `diagFourThreeOne`, `exampleTableauTwo`, `tCount_exampleTableauTwo`, `uCount_exampleTableauTwo`
* `diagTwoOneOne`, `exampleTwoTwoOne_mem_support_iff`, `exampleTwoTwoOne_superSchurPoly_eq`,
  `exampleTwoTwoOne_vertices_mem_extremePoints`, `exampleTwoTwoOne_center_not_mem_extremePoints`,
  `exampleTwoTwoOne_hasSaturatedNewtonPolytope`
* `exists_incomparable_schur_skewSchur_newtonPolytope`
-/

public section

namespace Papers.arxiv_2507_22528

open Finset MvPolynomial Optimization TauCeti

/-! ### Helper Young diagrams and cell/row/column APIs -/

section ConcreteDiagrams

/-- The Young diagram `(3, 3, 1)`. -/
def diagThreeThreeOne : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![3, 3, 1] (by decide)

/-- `diagThreeThreeOne` is a `(3, 2)`-hook partition. -/
theorem isHookPartition_diagThreeThreeOne : diagThreeThreeOne.IsHookPartition 3 2 := by
  rw [YoungDiagram.isHookPartition_iff, diagThreeThreeOne,
    YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl]
  exact Nat.zero_le _

/-- Membership characterization for `diagThreeThreeOne`. -/
theorem mem_diagThreeThreeOne_iff {i j : ℕ} :
    (i, j) ∈ diagThreeThreeOne ↔
      (i = 0 ∧ j < 3) ∨ (i = 1 ∧ j < 3) ∨ (i = 2 ∧ j < 1) := by
  rw [diagThreeThreeOne, YoungDiagram.mem_ofRowLensFin_iff]
  constructor
  · rintro ⟨hi, hj⟩
    interval_cases i
    · exact Or.inl ⟨rfl, by simpa using hj⟩
    · exact Or.inr (Or.inl ⟨rfl, by simpa using hj⟩)
    · exact Or.inr (Or.inr ⟨rfl, by simpa using hj⟩)
  · rintro (⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩)
    · exact ⟨by decide, by simpa using hj⟩
    · exact ⟨by decide, by simpa using hj⟩
    · exact ⟨by decide, by simpa using hj⟩

/-- Explicit cell set of `diagThreeThreeOne`. -/
theorem cells_diagThreeThreeOne :
    diagThreeThreeOne.cells =
      {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0)} := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, mem_diagThreeThreeOne_iff]
  simp only [mem_insert, mem_singleton, Prod.mk.injEq]
  omega

/-- The Young diagram `(4, 3, 1)`. -/
def diagFourThreeOne : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![4, 3, 1] (by decide)

/-- `diagFourThreeOne` is a `(2, 2)`-hook partition. -/
theorem isHookPartition_diagFourThreeOne : diagFourThreeOne.IsHookPartition 2 2 := by
  rw [YoungDiagram.isHookPartition_iff, diagFourThreeOne]
  have h : (YoungDiagram.ofRowLensFin ![4, 3, 1] (by decide)).rowLen 2 = 1 := by
    simpa using YoungDiagram.rowLen_ofRowLensFin ![4, 3, 1] (by decide) ⟨2, by decide⟩
  omega

/-- Membership characterization for `diagFourThreeOne`. -/
theorem mem_diagFourThreeOne_iff {i j : ℕ} :
    (i, j) ∈ diagFourThreeOne ↔
      (i = 0 ∧ j < 4) ∨ (i = 1 ∧ j < 3) ∨ (i = 2 ∧ j < 1) := by
  rw [diagFourThreeOne, YoungDiagram.mem_ofRowLensFin_iff]
  constructor
  · rintro ⟨hi, hj⟩
    interval_cases i
    · exact Or.inl ⟨rfl, by simpa using hj⟩
    · exact Or.inr (Or.inl ⟨rfl, by simpa using hj⟩)
    · exact Or.inr (Or.inr ⟨rfl, by simpa using hj⟩)
  · rintro (⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩)
    · exact ⟨by decide, by simpa using hj⟩
    · exact ⟨by decide, by simpa using hj⟩
    · exact ⟨by decide, by simpa using hj⟩

/-- Explicit cell set of `diagFourThreeOne`. -/
theorem cells_diagFourThreeOne :
    diagFourThreeOne.cells =
      {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0)} := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, mem_diagFourThreeOne_iff]
  simp only [mem_insert, mem_singleton, Prod.mk.injEq]
  omega

/-- The Young diagram `(2, 1, 1)`. -/
def diagTwoOneOne : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![2, 1, 1] (by decide)

/-- `diagTwoOneOne` is a `(2, 1)`-hook partition. -/
theorem isHookPartition_diagTwoOneOne : diagTwoOneOne.IsHookPartition 2 1 := by
  rw [YoungDiagram.isHookPartition_iff, diagTwoOneOne]
  have h : (YoungDiagram.ofRowLensFin ![2, 1, 1] (by decide)).rowLen 2 = 1 := by
    simpa using YoungDiagram.rowLen_ofRowLensFin ![2, 1, 1] (by decide) ⟨2, by decide⟩
  exact h.le

/-- Membership characterization for `diagTwoOneOne`. -/
theorem mem_diagTwoOneOne_iff {i j : ℕ} :
    (i, j) ∈ diagTwoOneOne ↔
      (i = 0 ∧ j < 2) ∨ (i = 1 ∧ j < 1) ∨ (i = 2 ∧ j < 1) := by
  rw [diagTwoOneOne, YoungDiagram.mem_ofRowLensFin_iff]
  constructor
  · rintro ⟨hi, hj⟩
    interval_cases i
    · exact Or.inl ⟨rfl, by simpa using hj⟩
    · exact Or.inr (Or.inl ⟨rfl, by simpa using hj⟩)
    · exact Or.inr (Or.inr ⟨rfl, by simpa using hj⟩)
  · rintro (⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩)
    · exact ⟨by decide, by simpa using hj⟩
    · exact ⟨by decide, by simpa using hj⟩
    · exact ⟨by decide, by simpa using hj⟩

/-- Explicit cell set of `diagTwoOneOne`. -/
theorem cells_diagTwoOneOne :
    diagTwoOneOne.cells = {(0, 0), (0, 1), (1, 0), (2, 0)} := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, mem_diagTwoOneOne_iff]
  simp only [mem_insert, mem_singleton, Prod.mk.injEq]
  omega

/-- Row lengths, first column length, and cardinality of `diagTwoOneOne`. -/
theorem diagTwoOneOne_stats :
    diagTwoOneOne.rowLen 0 = 2 ∧ diagTwoOneOne.rowLen 1 = 1 ∧
      diagTwoOneOne.colLen 0 = 3 ∧ diagTwoOneOne.card = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [diagTwoOneOne] using
      YoungDiagram.rowLen_ofRowLensFin ![2, 1, 1] (by decide) ⟨0, by decide⟩
  · simpa [diagTwoOneOne] using
      YoungDiagram.rowLen_ofRowLensFin ![2, 1, 1] (by decide) ⟨1, by decide⟩
  · rw [diagTwoOneOne, YoungDiagram.colLen_ofRowLensFin]
    decide
  · rw [diagTwoOneOne, YoungDiagram.card_ofRowLensFin]
    decide

/-- The Young diagram `(2, 2)`. -/
def diagTwoTwo : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![2, 2] (by decide)

/-- `diagTwoTwo` is a `(2, 2)`-hook partition. -/
theorem isHookPartition_diagTwoTwo : diagTwoTwo.IsHookPartition 2 2 := by
  rw [YoungDiagram.isHookPartition_iff, diagTwoTwo,
    YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl]
  exact Nat.zero_le _

/-- Row lengths, column lengths, and cardinality of `diagTwoTwo`. -/
theorem diagTwoTwo_stats :
    diagTwoTwo.rowLen 0 = 2 ∧ diagTwoTwo.rowLen 1 = 2 ∧
      diagTwoTwo.colLen 0 = 2 ∧ diagTwoTwo.colLen 1 = 2 ∧ diagTwoTwo.card = 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [diagTwoTwo] using YoungDiagram.rowLen_ofRowLensFin ![2, 2] (by decide) ⟨0, by decide⟩
  · simpa [diagTwoTwo] using YoungDiagram.rowLen_ofRowLensFin ![2, 2] (by decide) ⟨1, by decide⟩
  · rw [diagTwoTwo, YoungDiagram.colLen_ofRowLensFin]; decide
  · rw [diagTwoTwo, YoungDiagram.colLen_ofRowLensFin]; decide
  · rw [diagTwoTwo, YoungDiagram.card_ofRowLensFin]; decide

/-- Explicit cell set of `diagTwoTwo`. -/
theorem cells_diagTwoTwo : diagTwoTwo.cells = {(0, 0), (0, 1), (1, 0), (1, 1)} := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, diagTwoTwo, YoungDiagram.mem_ofRowLensFin_iff]
  simp only [mem_insert, mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hi, hj⟩
    interval_cases i <;> simp at hj <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      exact ⟨by decide, by decide⟩

/-- The Young diagram `(1, 1)`. -/
def diagOneOne : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![1, 1] (by decide)

/-- Row lengths, first column length, cardinality, and cell membership of `diagOneOne`. -/
theorem diagOneOne_stats :
    diagOneOne.rowLen 0 = 1 ∧ diagOneOne.rowLen 1 = 1 ∧
      diagOneOne.colLen 0 = 2 ∧ diagOneOne.card = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [diagOneOne] using YoungDiagram.rowLen_ofRowLensFin ![1, 1] (by decide) ⟨0, by decide⟩
  · simpa [diagOneOne] using YoungDiagram.rowLen_ofRowLensFin ![1, 1] (by decide) ⟨1, by decide⟩
  · rw [diagOneOne, YoungDiagram.colLen_ofRowLensFin]; decide
  · rw [diagOneOne, YoungDiagram.card_ofRowLensFin]; decide

/-- Cell `(1, 0)` belongs to `diagOneOne`. -/
theorem one_zero_mem_diagOneOne : (1, 0) ∈ diagOneOne := by
  rw [diagOneOne, YoungDiagram.mem_ofRowLensFin_iff]
  exact ⟨by decide, by decide⟩

/-- The one-row Young diagram `(1)`. -/
def diagOne : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![1] (by decide)

/-- The one-row Young diagram `(2)`. -/
def diagTwo : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![2] (by decide)

/-- Membership characterization for `diagOne`. -/
theorem mem_diagOne_iff {i j : ℕ} : (i, j) ∈ diagOne ↔ i = 0 ∧ j < 1 := by
  rw [diagOne, YoungDiagram.mem_ofRowLensFin_iff]
  constructor
  · rintro ⟨hi, hj⟩
    interval_cases i
    exact ⟨rfl, by simpa using hj⟩
  · rintro ⟨rfl, hj⟩
    exact ⟨by decide, by simpa using hj⟩

/-- Membership characterization for `diagTwo`. -/
theorem mem_diagTwo_iff {i j : ℕ} : (i, j) ∈ diagTwo ↔ i = 0 ∧ j < 2 := by
  rw [diagTwo, YoungDiagram.mem_ofRowLensFin_iff]
  constructor
  · rintro ⟨hi, hj⟩
    interval_cases i
    exact ⟨rfl, by simpa using hj⟩
  · rintro ⟨rfl, hj⟩
    exact ⟨by decide, by simpa using hj⟩

/-- Cardinality and row-0 length of `diagOne` and `diagTwo`. -/
theorem diagOne_diagTwo_stats :
    diagOne.card = 1 ∧ diagTwo.card = 2 ∧ diagTwo.rowLen 0 = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [diagOne, YoungDiagram.card_ofRowLensFin]; decide
  · rw [diagTwo, YoungDiagram.card_ofRowLensFin]; decide
  · simpa [diagTwo] using YoungDiagram.rowLen_ofRowLensFin ![2] (by decide) ⟨0, by decide⟩

end ConcreteDiagrams

/-! ### Worked Examples 1.1 and 1.2 (`SS_Tableau_Exp1.png`, `SS_Tableau_Exp2.png`) -/

section ExamplesOne

/-- **Example 1.1 (`SS_Tableau_Exp1.png`, L187–198)**: the `(3, 2)`-semistandard tableau of shape
`(3, 3, 1)` with rows `[t₁, t₂, u₁]`, `[t₂, u₁, u₂]`, `[t₃]`. -/
def exampleTableauOne : SuperYoungTableau 3 2 diagThreeThreeOne where
  entry i j :=
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 0, 2 => 3
    | 1, 0 => 1
    | 1, 1 => 3
    | 1, 2 => 4
    | 2, 0 => 2
    | _, _ => 0
  entry_lt' {i j} hc := by
    rw [mem_diagThreeThreeOne_iff] at hc
    rcases hc with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;> interval_cases j <;> decide
  row_weak' {i j₁ j₂} hj hc := by
    rw [mem_diagThreeThreeOne_iff] at hc
    rcases hc with ⟨rfl, hj₂⟩ | ⟨rfl, hj₂⟩ | ⟨rfl, hj₂⟩ <;>
      interval_cases j₂ <;> interval_cases j₁ <;> decide
  col_weak' {i₁ i₂ j} hi hc := by
    rw [mem_diagThreeThreeOne_iff] at hc
    rcases hc with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;>
      interval_cases i₁ <;> interval_cases j <;> decide
  row_strict_odd' {i j₁ j₂} hj hc hodd := by
    rw [mem_diagThreeThreeOne_iff] at hc
    rcases hc with ⟨rfl, hj₂⟩ | ⟨rfl, hj₂⟩ | ⟨rfl, hj₂⟩ <;>
      interval_cases j₂ <;> interval_cases j₁ <;>
      simp_all
  col_strict_even' {i₁ i₂ j} hi hc heven := by
    rw [mem_diagThreeThreeOne_iff] at hc
    rcases hc with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;>
      interval_cases i₁ <;> interval_cases j <;>
      simp_all
  zeros' {i j} hc := by
    rw [mem_diagThreeThreeOne_iff] at hc
    rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;> simp_all

/-- Pointwise evaluation of `exampleTableauOne`. -/
@[simp]
theorem exampleTableauOne_apply (i j : ℕ) :
    exampleTableauOne i j =
      match i, j with
      | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 3
      | 1, 0 => 1 | 1, 1 => 3 | 1, 2 => 4
      | 2, 0 => 2 | _, _ => 0 := by
  cases i <;> rfl

/-- `exampleTableauOne` has `t`-content `(1, 2, 1)`. -/
theorem tCount_exampleTableauOne : tCount exampleTableauOne = ![1, 2, 1] := by
  ext i
  rw [tCount_def, cells_diagThreeThreeOne]
  fin_cases i <;> decide

/-- `exampleTableauOne` has `u`-content `(2, 1)`. -/
theorem uCount_exampleTableauOne : uCount exampleTableauOne = ![2, 1] := by
  ext j
  rw [uCount_def, cells_diagThreeThreeOne]
  fin_cases j <;> decide

/-- **Example 1.2 (`SS_Tableau_Exp2.png`, L199–210)**: the `(2, 2)`-semistandard tableau of shape
`(4, 3, 1)` with rows `[t₁, t₁, u₁, u₂]`, `[t₂, u₁, u₂]`, `[u₁]`. -/
def exampleTableauTwo : SuperYoungTableau 2 2 diagFourThreeOne where
  entry i j :=
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 0
    | 0, 2 => 2
    | 0, 3 => 3
    | 1, 0 => 1
    | 1, 1 => 2
    | 1, 2 => 3
    | 2, 0 => 2
    | _, _ => 0
  entry_lt' {i j} hc := by
    rw [mem_diagFourThreeOne_iff] at hc
    rcases hc with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;> interval_cases j <;> decide
  row_weak' {i j₁ j₂} hj hc := by
    rw [mem_diagFourThreeOne_iff] at hc
    rcases hc with ⟨rfl, hj₂⟩ | ⟨rfl, hj₂⟩ | ⟨rfl, hj₂⟩ <;>
      interval_cases j₂ <;> interval_cases j₁ <;> decide
  col_weak' {i₁ i₂ j} hi hc := by
    rw [mem_diagFourThreeOne_iff] at hc
    rcases hc with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;>
      interval_cases i₁ <;> interval_cases j <;> decide
  row_strict_odd' {i j₁ j₂} hj hc hodd := by
    rw [mem_diagFourThreeOne_iff] at hc
    rcases hc with ⟨rfl, hj₂⟩ | ⟨rfl, hj₂⟩ | ⟨rfl, hj₂⟩ <;>
      interval_cases j₂ <;> interval_cases j₁ <;>
      simp_all
  col_strict_even' {i₁ i₂ j} hi hc heven := by
    rw [mem_diagFourThreeOne_iff] at hc
    rcases hc with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;>
      interval_cases i₁ <;> interval_cases j <;>
      simp_all
  zeros' {i j} hc := by
    rw [mem_diagFourThreeOne_iff] at hc
    rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j <;> simp_all

/-- Pointwise evaluation of `exampleTableauTwo`. -/
@[simp]
theorem exampleTableauTwo_apply (i j : ℕ) :
    exampleTableauTwo i j =
      match i, j with
      | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 2 | 0, 3 => 3
      | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 3
      | 2, 0 => 2 | _, _ => 0 := by
  cases i <;> rfl

/-- `exampleTableauTwo` has `t`-content `(2, 1)`. -/
theorem tCount_exampleTableauTwo : tCount exampleTableauTwo = ![2, 1] := by
  ext i
  rw [tCount_def, cells_diagFourThreeOne]
  fin_cases i <;> decide

/-- `exampleTableauTwo` has `u`-content `(3, 2)`. -/
theorem uCount_exampleTableauTwo : uCount exampleTableauTwo = ![3, 2] := by
  ext j
  rw [uCount_def, cells_diagFourThreeOne]
  fin_cases j <;> decide

end ExamplesOne

/-! ### Example 2.1 (`\label{lat_pol}`, L628–696) and Schur-Product Non-Inclusion (L126) -/

section ExampleTwoAndNonInclusion

/-- Explicit `(r, s)`-hook capacity values for `diagTwoOneOne = (2, 1, 1)`. -/
theorem hookCap_diagTwoOneOne_values :
    hookCap diagTwoOneOne 0 0 = 0 ∧
    hookCap diagTwoOneOne 1 0 = 2 ∧
    hookCap diagTwoOneOne 2 0 = 3 ∧
    hookCap diagTwoOneOne 0 1 = 3 ∧
    hookCap diagTwoOneOne 1 1 = 4 ∧
    hookCap diagTwoOneOne 2 1 = 4 := by
  simp only [hookCap_def, cells_diagTwoOneOne]
  decide

private lemma satisfiesJointHook_diagTwoOneOne_iff {a : Fin 2 → ℕ} {b : Fin 1 → ℕ} :
    SatisfiesJointHookInequalities 2 1 diagTwoOneOne a b ↔
      a 0 ≤ 2 ∧ a 1 ≤ 2 ∧ b 0 ≤ 3 ∧ a 0 + a 1 ≤ 3 ∧ a 0 + a 1 + b 0 = 4 := by
  have hcard := diagTwoOneOne_stats.2.2.2
  obtain ⟨-, h10, h20, h01, h11, h21⟩ := hookCap_diagTwoOneOne_values
  rw [satisfiesJointHookInequalities_iff, hcard]
  have hsum_a : ∑ i : Fin 2, a i = a 0 + a 1 := Fin.sum_univ_two a
  have hsum_b : ∑ j : Fin 1, b j = b 0 := Fin.sum_univ_one b
  constructor
  · rintro ⟨hsub, htot⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h := hsub {0} ∅
      simpa [h10] using h
    · have h := hsub {1} ∅
      simpa [h10] using h
    · have h := hsub ∅ {0}
      simpa [h01] using h
    · have h := hsub {0, 1} ∅
      simpa [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), h20] using h
    · omega
  · rintro ⟨ha0, ha1, hb0, ha01, htot⟩
    refine ⟨fun I J ↦ ?_, by omega⟩
    have hI : I.card ≤ 2 := by simpa using I.card_le_univ
    have hJ : J.card ≤ 1 := by simpa using J.card_le_univ
    have hIsum : ∑ i ∈ I, a i ≤ a 0 + a 1 := by
      rw [← hsum_a]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hJsum : ∑ j ∈ J, b j ≤ b 0 := by
      rw [← hsum_b]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    interval_cases hJc : J.card
    · have hJ0 : J = ∅ := Finset.card_eq_zero.mp hJc
      subst hJ0
      simp only [Finset.sum_empty, add_zero]
      interval_cases hIc : I.card
      · have hI0 : I = ∅ := Finset.card_eq_zero.mp hIc
        subst hI0
        simp
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hIc
        fin_cases i <;> simp [h10, ha0, ha1]
      · rw [h20]
        exact hIsum.trans ha01
    · interval_cases hIc : I.card
      · have hI0 : I = ∅ := Finset.card_eq_zero.mp hIc
        subst hI0
        rw [Finset.sum_empty, zero_add, h01]
        exact hJsum.trans hb0
      · rw [h11]
        omega
      · rw [h21]
        omega

/-- **Example 2.1 (support, L631–632)**: an exponent vector `u : Fin 2 ⊕ Fin 1 →₀ ℕ` lies in the
support of `superSchurPoly 2 1 R diagTwoOneOne` (for `CharZero R`) if and only if
`(u (inl 0), u (inl 1), u (inr 0))` is one of the 7 lattice points
`(2,1,1), (1,2,1), (2,0,2), (1,1,2), (0,2,2), (1,0,3), (0,1,3)`. -/
theorem exampleTwoTwoOne_mem_support_iff (R : Type*) [CommSemiring R] [CharZero R]
    (u : Fin 2 ⊕ Fin 1 →₀ ℕ) :
    u ∈ (superSchurPoly 2 1 R diagTwoOneOne).support ↔
      (u (Sum.inl 0), u (Sum.inl 1), u (Sum.inr 0)) = (2, 1, 1) ∨
      (u (Sum.inl 0), u (Sum.inl 1), u (Sum.inr 0)) = (1, 2, 1) ∨
      (u (Sum.inl 0), u (Sum.inl 1), u (Sum.inr 0)) = (2, 0, 2) ∨
      (u (Sum.inl 0), u (Sum.inl 1), u (Sum.inr 0)) = (1, 1, 2) ∨
      (u (Sum.inl 0), u (Sum.inl 1), u (Sum.inr 0)) = (0, 2, 2) ∨
      (u (Sum.inl 0), u (Sum.inl 1), u (Sum.inr 0)) = (1, 0, 3) ∨
      (u (Sum.inl 0), u (Sum.inl 1), u (Sum.inr 0)) = (0, 1, 3) := by
  rw [mem_support_superSchurPoly_iff_satisfiesJointHookInequalities isHookPartition_diagTwoOneOne,
    satisfiesJointHook_diagTwoOneOne_iff]
  simp only [Prod.mk.injEq]
  omega

private def ex211Entry (a b c i j : ℕ) : ℕ :=
  if i = 0 ∧ j = 0 then a
  else if i = 0 ∧ j = 1 then b
  else if i = 1 ∧ j = 0 then c
  else if i = 2 ∧ j = 0 then 2
  else 0

private def mkEx211Tableau (a b c : ℕ) (ha : a < 2) (hb : b < 3) (hc : c < 3)
    (hab : a ≤ b) (hac : a < c ∨ (c = 2 ∧ a < 2)) :
    SuperYoungTableau 2 1 diagTwoOneOne where
  entry := ex211Entry a b c
  entry_lt' {i j} h := by
    rw [mem_diagTwoOneOne_iff] at h
    rcases h with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;> interval_cases j <;>
      simp [ex211Entry] <;> omega
  row_weak' {i j₁ j₂} hj h := by
    rw [mem_diagTwoOneOne_iff] at h
    (rcases h with ⟨rfl, hj₂⟩ | ⟨rfl, hj₂⟩ | ⟨rfl, hj₂⟩ <;>
      interval_cases j₂ <;> interval_cases j₁)
    simp [ex211Entry]
    omega
  col_weak' {i₁ i₂ j} hi h := by
    rw [mem_diagTwoOneOne_iff] at h
    rcases h with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;>
      interval_cases i₁ <;> interval_cases j <;> simp [ex211Entry] <;> omega
  row_strict_odd' {i j₁ j₂} hj h hodd := by
    rw [mem_diagTwoOneOne_iff] at h
    (rcases h with ⟨rfl, hj₂⟩ | ⟨rfl, hj₂⟩ | ⟨rfl, hj₂⟩ <;>
      interval_cases j₂ <;> interval_cases j₁)
    simp [ex211Entry] at hodd ⊢
    omega
  col_strict_even' {i₁ i₂ j} hi h heven := by
    rw [mem_diagTwoOneOne_iff] at h
    rcases h with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩
    · interval_cases i₁
    · interval_cases i₁; interval_cases j; simp [ex211Entry] at heven ⊢; omega
    · interval_cases i₁ <;> interval_cases j <;> simp [ex211Entry] at heven ⊢
  zeros' {i j} h := by
    rw [mem_diagTwoOneOne_iff] at h
    rcases i with _ | _ | _ | i <;> rcases j with _ | _ | j <;> simp_all [ex211Entry]

private lemma mkEx211Tableau_apply (a b c : ℕ) (ha : a < 2) (hb : b < 3) (hc : c < 3)
    (hab : a ≤ b) (hac : a < c ∨ (c = 2 ∧ a < 2)) (i j : ℕ) :
    (mkEx211Tableau a b c ha hb hc hab hac) i j = ex211Entry a b c i j :=
  rfl

private def ex211Tab (m : Fin 8) : SuperYoungTableau 2 1 diagTwoOneOne :=
  if m = 0 then mkEx211Tableau 0 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  else if m = 1 then
    mkEx211Tableau 0 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  else if m = 2 then
    mkEx211Tableau 0 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  else if m = 3 then
    mkEx211Tableau 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  else if m = 4 then
    mkEx211Tableau 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  else if m = 5 then
    mkEx211Tableau 1 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  else if m = 6 then
    mkEx211Tableau 0 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  else mkEx211Tableau 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma ex211_constraints (T : SuperYoungTableau 2 1 diagTwoOneOne) :
    T 2 0 = 2 ∧ T 0 0 < 2 ∧ T 0 1 < 3 ∧ T 1 0 < 3 ∧ T 0 0 ≤ T 0 1 ∧ T 0 0 < T 1 0 := by
  have h20_mem : (2, 0) ∈ diagTwoOneOne :=
    mem_diagTwoOneOne_iff.mpr (Or.inr (Or.inr ⟨rfl, by decide⟩))
  have h10_mem : (1, 0) ∈ diagTwoOneOne :=
    mem_diagTwoOneOne_iff.mpr (Or.inr (Or.inl ⟨rfl, by decide⟩))
  have h01_mem : (0, 1) ∈ diagTwoOneOne := mem_diagTwoOneOne_iff.mpr (Or.inl ⟨rfl, by decide⟩)
  have h20_lt : T 2 0 < 3 := T.entry_lt h20_mem
  have h10_lt : T 1 0 < 3 := T.entry_lt h10_mem
  have h01_lt : T 0 1 < 3 := T.entry_lt h01_mem
  have h01_w : T 0 0 ≤ T 0 1 := T.row_weak (by decide : 0 < 1) h01_mem
  have h20_eq : T 2 0 = 2 := by
    by_contra hne
    have hlt2 : T 2 0 < 2 := by omega
    have h12 : T 1 0 < T 2 0 := T.col_strict_even (by decide : 1 < 2) h20_mem hlt2
    have h01 : T 0 0 < T 1 0 := T.col_strict_even (by decide : 0 < 1) h10_mem (by omega)
    omega
  have h00_lt : T 0 0 < 2 := by
    by_contra hge
    have hodd := T.row_strict_odd (by decide : 0 < 1) h01_mem (by omega)
    omega
  have h00_lt_10 : T 0 0 < T 1 0 := by
    by_cases h10 : T 1 0 < 2
    · exact T.col_strict_even (by decide : 0 < 1) h10_mem h10
    · omega
  exact ⟨h20_eq, h00_lt, h01_lt, h10_lt, h01_w, h00_lt_10⟩

private def ex211ToFin (T : SuperYoungTableau 2 1 diagTwoOneOne) : Fin 8 :=
  if T 0 0 = 0 then
    if T 1 0 = 1 then
      if T 0 1 = 0 then 0 else if T 0 1 = 1 then 1 else 3
    else
      if T 0 1 = 0 then 2 else if T 0 1 = 1 then 4 else 6
  else
    if T 0 1 = 1 then 5 else 7

private def ex211Equiv : SuperYoungTableau 2 1 diagTwoOneOne ≃ Fin 8 where
  toFun := ex211ToFin
  invFun := ex211Tab
  left_inv T := by
    obtain ⟨h20, h00, h01, h10, h01_w, h00_10⟩ := ex211_constraints T
    refine SuperYoungTableau.ext fun i j ↦ ?_
    by_cases hc : (i, j) ∈ diagTwoOneOne
    · rw [mem_diagTwoOneOne_iff] at hc
      rcases hc with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;> interval_cases j <;>
        · dsimp [ex211ToFin]
          split_ifs <;> simp [ex211Tab, mkEx211Tableau_apply, ex211Entry] <;> omega
    · rw [T.zeros hc, (ex211Tab (ex211ToFin T)).zeros hc]
  right_inv m := by
    fin_cases m <;> simp [ex211ToFin, ex211Tab, mkEx211Tableau_apply, ex211Entry]

private lemma superWeight_mkEx211Tableau_eq (a b c a0 a1 b0 : ℕ) (ha : a < 2) (hb : b < 3)
    (hc : c < 3) (hab : a ≤ b) (hac : a < c ∨ (c = 2 ∧ a < 2))
    (ha0 : (if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) +
      (if c = 0 then 1 else 0) = a0)
    (ha1 : (if a = 1 then 1 else 0) + (if b = 1 then 1 else 0) +
      (if c = 1 then 1 else 0) = a1)
    (hb0 : (if a = 2 then 1 else 0) + (if b = 2 then 1 else 0) +
      (if c = 2 then 1 else 0) + 1 = b0) :
    superWeight (mkEx211Tableau a b c ha hb hc hab hac) =
      Finsupp.equivFunOnFinite.symm (Sum.elim ![a0, a1] ![b0]) := by
  ext (i | j)
  · rw [superWeight_inl, tCount_def, cells_diagTwoOneOne, Finset.card_filter,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    change (if a = i.1 then 1 else 0) + ((if b = i.1 then 1 else 0) +
      ((if c = i.1 then 1 else 0) + (if (2 : ℕ) = i.1 then 1 else 0))) = ![a0, a1] i
    fin_cases i <;> simp <;> omega
  · rw [superWeight_inr, uCount_def, cells_diagTwoOneOne, Finset.card_filter,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    fin_cases j
    change (if a = 2 then 1 else 0) + ((if b = 2 then 1 else 0) +
      ((if c = 2 then 1 else 0) + 1)) = b0
    omega

private lemma mon_exp_211 (u0 u1 v0 : ℕ) :
    X (Sum.inl 0) ^ u0 * X (Sum.inl 1) ^ u1 * X (Sum.inr 0) ^ v0 =
      (monomial (Finsupp.equivFunOnFinite.symm
        (Sum.elim ![u0, u1] ![v0])) (1 : ℕ) : MvPolynomial (Fin 2 ⊕ Fin 1) ℕ) := by
  simp only [X, monomial_pow, monomial_mul_monomial, one_pow, mul_one]
  refine congrArg (fun u ↦ (monomial u (1 : ℕ) : MvPolynomial (Fin 2 ⊕ Fin 1) ℕ)) ?_
  ext x
  rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  change (u0 * Finsupp.single (Sum.inl 0) 1 x + u1 * Finsupp.single (Sum.inl 1) 1 x +
    v0 * Finsupp.single (Sum.inr 0) 1 x) = Sum.elim ![u0, u1] ![v0] x
  rcases x with i | j
  · fin_cases i <;> simp
  · fin_cases j; simp

/-- **Example 2.1 (polynomial expansion, L630)**: exact formula for
`S_{(2,1,1)}(x₁, x₂, y₁)` over any commutative semiring `R`. -/
theorem exampleTwoTwoOne_superSchurPoly_eq (R : Type*) [CommSemiring R] :
    superSchurPoly 2 1 R diagTwoOneOne =
      X (Sum.inl 0) ^ 2 * X (Sum.inl 1) * X (Sum.inr 0) +
        X (Sum.inl 0) * X (Sum.inl 1) ^ 2 * X (Sum.inr 0) +
        X (Sum.inl 0) ^ 2 * X (Sum.inr 0) ^ 2 +
        2 * X (Sum.inl 0) * X (Sum.inl 1) * X (Sum.inr 0) ^ 2 +
        X (Sum.inl 1) ^ 2 * X (Sum.inr 0) ^ 2 +
        X (Sum.inl 0) * X (Sum.inr 0) ^ 3 +
        X (Sum.inl 1) * X (Sum.inr 0) ^ 3 := by
  have hnat :
      superSchurPoly 2 1 ℕ diagTwoOneOne =
        X (Sum.inl 0) ^ 2 * X (Sum.inl 1) * X (Sum.inr 0) +
          X (Sum.inl 0) * X (Sum.inl 1) ^ 2 * X (Sum.inr 0) +
          X (Sum.inl 0) ^ 2 * X (Sum.inr 0) ^ 2 +
          2 * X (Sum.inl 0) * X (Sum.inl 1) * X (Sum.inr 0) ^ 2 +
          X (Sum.inl 1) ^ 2 * X (Sum.inr 0) ^ 2 +
          X (Sum.inl 0) * X (Sum.inr 0) ^ 3 +
          X (Sum.inl 1) * X (Sum.inr 0) ^ 3 := by
    have hrhs :
        (X (Sum.inl 0) ^ 2 * X (Sum.inl 1) * X (Sum.inr 0) +
          X (Sum.inl 0) * X (Sum.inl 1) ^ 2 * X (Sum.inr 0) +
          X (Sum.inl 0) ^ 2 * X (Sum.inr 0) ^ 2 +
          2 * X (Sum.inl 0) * X (Sum.inl 1) * X (Sum.inr 0) ^ 2 +
          X (Sum.inl 1) ^ 2 * X (Sum.inr 0) ^ 2 +
          X (Sum.inl 0) * X (Sum.inr 0) ^ 3 +
          X (Sum.inl 1) * X (Sum.inr 0) ^ 3 : MvPolynomial (Fin 2 ⊕ Fin 1) ℕ) =
          X (Sum.inl 0) ^ 2 * X (Sum.inl 1) ^ 1 * X (Sum.inr 0) ^ 1 +
            X (Sum.inl 0) ^ 1 * X (Sum.inl 1) ^ 2 * X (Sum.inr 0) ^ 1 +
            X (Sum.inl 0) ^ 2 * X (Sum.inl 1) ^ 0 * X (Sum.inr 0) ^ 2 +
            (X (Sum.inl 0) ^ 1 * X (Sum.inl 1) ^ 1 * X (Sum.inr 0) ^ 2 +
              X (Sum.inl 0) ^ 1 * X (Sum.inl 1) ^ 1 * X (Sum.inr 0) ^ 2) +
            X (Sum.inl 0) ^ 0 * X (Sum.inl 1) ^ 2 * X (Sum.inr 0) ^ 2 +
            X (Sum.inl 0) ^ 1 * X (Sum.inl 1) ^ 0 * X (Sum.inr 0) ^ 3 +
            X (Sum.inl 0) ^ 0 * X (Sum.inl 1) ^ 1 * X (Sum.inr 0) ^ 3 := by
      ring
    rw [hrhs]
    simp only [mon_exp_211]
    rw [superSchurPoly_def, ← Equiv.sum_comp ex211Equiv.symm, Fin.sum_univ_eight]
    dsimp [ex211Equiv]
    have h0 : ex211Tab 0 =
        mkEx211Tableau 0 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) := rfl
    have h1 : ex211Tab 1 =
        mkEx211Tableau 0 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) := rfl
    have h2 : ex211Tab 2 =
        mkEx211Tableau 0 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) := rfl
    have h3 : ex211Tab 3 =
        mkEx211Tableau 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) := rfl
    have h4 : ex211Tab 4 =
        mkEx211Tableau 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) := rfl
    have h5 : ex211Tab 5 =
        mkEx211Tableau 1 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) := rfl
    have h6 : ex211Tab 6 =
        mkEx211Tableau 0 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) := rfl
    have h7 : ex211Tab 7 =
        mkEx211Tableau 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) := rfl
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    rw [superWeight_mkEx211Tableau_eq 0 0 1 2 1 1 _ _ _ _ _ rfl rfl rfl,
      superWeight_mkEx211Tableau_eq 0 1 1 1 2 1 _ _ _ _ _ rfl rfl rfl,
      superWeight_mkEx211Tableau_eq 0 0 2 2 0 2 _ _ _ _ _ rfl rfl rfl,
      superWeight_mkEx211Tableau_eq 0 2 1 1 1 2 _ _ _ _ _ rfl rfl rfl,
      superWeight_mkEx211Tableau_eq 0 1 2 1 1 2 _ _ _ _ _ rfl rfl rfl,
      superWeight_mkEx211Tableau_eq 1 1 2 0 2 2 _ _ _ _ _ rfl rfl rfl,
      superWeight_mkEx211Tableau_eq 0 2 2 1 0 3 _ _ _ _ _ rfl rfl rfl,
      superWeight_mkEx211Tableau_eq 1 2 2 0 1 3 _ _ _ _ _ rfl rfl rfl]
    abel
  have hmap := congrArg (MvPolynomial.map (Nat.castRingHom R)) hnat
  simpa [map_superSchurPoly, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.map_X] using hmap

private lemma vec_mem_basePolyhedron_diagTwoOneOne (a0 a1 b0 : ℕ)
    (h : SatisfiesJointHookInequalities 2 1 diagTwoOneOne ![a0, a1] ![b0]) :
    Sum.elim ![(a0 : ℝ), (a1 : ℝ)] ![(b0 : ℝ)] ∈
      basePolyhedron (fun S ↦ (jointHookCapacity 2 1 diagTwoOneOne S : ℝ)) := by
  let u : Fin 2 ⊕ Fin 1 →₀ ℕ := Finsupp.equivFunOnFinite.symm (Sum.elim ![a0, a1] ![b0])
  have hu : u ∈ (superSchurPoly 2 1 ℤ diagTwoOneOne).support := by
    rw [mem_support_superSchurPoly_iff_satisfiesJointHookInequalities isHookPartition_diagTwoOneOne]
    simpa [u] using h
  have hexp := MvPolynomial.exponentCast_mem_newtonPolytope hu
  rw [newtonPolytope_superSchurPoly_eq_basePolyhedron 2 1 ℤ isHookPartition_diagTwoOneOne] at hexp
  have heq : exponentCast u = Sum.elim ![(a0 : ℝ), (a1 : ℝ)] ![(b0 : ℝ)] := by
    ext (i | j)
    · fin_cases i <;> simp [u]
    · fin_cases j; simp [u]
  rwa [heq] at hexp

private lemma vec_mem_extremePoints_diagTwoOneOne (a0 a1 b0 : ℕ)
    (h : SatisfiesJointHookInequalities 2 1 diagTwoOneOne ![a0, a1] ![b0])
    (hker : ∀ w : Fin 2 ⊕ Fin 1 → ℝ,
      (∀ S : Finset (Fin 2 ⊕ Fin 1),
        IsTightSet (fun S ↦ (jointHookCapacity 2 1 diagTwoOneOne S : ℝ))
          (Sum.elim ![(a0 : ℝ), (a1 : ℝ)] ![(b0 : ℝ)]) S → ∑ e ∈ S, w e = 0) → w = 0) :
    Sum.elim ![(a0 : ℝ), (a1 : ℝ)] ![(b0 : ℝ)] ∈
      Set.extremePoints ℝ (superSchurPoly 2 1 ℤ diagTwoOneOne).newtonPolytope := by
  rw [newtonPolytope_superSchurPoly_eq_basePolyhedron 2 1 ℤ isHookPartition_diagTwoOneOne,
    mem_extremePoints_basePolyhedron_iff]
  exact ⟨vec_mem_basePolyhedron_diagTwoOneOne a0 a1 b0 h, hker⟩

private lemma finTwoOne_ext_zero {w : Fin 2 ⊕ Fin 1 → ℝ}
    (h0 : w (Sum.inl 0) = 0) (h1 : w (Sum.inl 1) = 0) (h2 : w (Sum.inr 0) = 0) : w = 0 := by
  ext (i | j)
  · fin_cases i <;> assumption
  · fin_cases j; exact h2

private lemma isTight_inl0 {x : Fin 2 ⊕ Fin 1 → ℝ} (hx : x (Sum.inl 0) = 2) :
    IsTightSet (fun S ↦ (jointHookCapacity 2 1 diagTwoOneOne S : ℝ)) x {Sum.inl 0} := by
  rw [isTightSet_iff, jointHookCapacity_def]
  have hL : (({Sum.inl 0} : Finset (Fin 2 ⊕ Fin 1)).filter
      fun e : Fin 2 ⊕ Fin 1 ↦ e.isLeft).card = 1 := by decide
  have hR : (({Sum.inl 0} : Finset (Fin 2 ⊕ Fin 1)).filter
      fun e : Fin 2 ⊕ Fin 1 ↦ e.isRight).card = 0 := by decide
  rw [hL, hR, hookCap_diagTwoOneOne_values.2.1, Finset.sum_singleton, hx]
  norm_num

private lemma isTight_inl1 {x : Fin 2 ⊕ Fin 1 → ℝ} (hx : x (Sum.inl 1) = 2) :
    IsTightSet (fun S ↦ (jointHookCapacity 2 1 diagTwoOneOne S : ℝ)) x {Sum.inl 1} := by
  rw [isTightSet_iff, jointHookCapacity_def]
  have hL : (({Sum.inl 1} : Finset (Fin 2 ⊕ Fin 1)).filter
      fun e : Fin 2 ⊕ Fin 1 ↦ e.isLeft).card = 1 := by decide
  have hR : (({Sum.inl 1} : Finset (Fin 2 ⊕ Fin 1)).filter
      fun e : Fin 2 ⊕ Fin 1 ↦ e.isRight).card = 0 := by decide
  rw [hL, hR, hookCap_diagTwoOneOne_values.2.1, Finset.sum_singleton, hx]
  norm_num

private lemma isTight_inr0 {x : Fin 2 ⊕ Fin 1 → ℝ} (hx : x (Sum.inr 0) = 3) :
    IsTightSet (fun S ↦ (jointHookCapacity 2 1 diagTwoOneOne S : ℝ)) x {Sum.inr 0} := by
  rw [isTightSet_iff, jointHookCapacity_def]
  have hL : (({Sum.inr 0} : Finset (Fin 2 ⊕ Fin 1)).filter
      fun e : Fin 2 ⊕ Fin 1 ↦ e.isLeft).card = 0 := by decide
  have hR : (({Sum.inr 0} : Finset (Fin 2 ⊕ Fin 1)).filter
      fun e : Fin 2 ⊕ Fin 1 ↦ e.isRight).card = 1 := by decide
  rw [hL, hR, hookCap_diagTwoOneOne_values.2.2.2.1, Finset.sum_singleton, hx]
  norm_num

private lemma isTight_inl0_inl1 {x : Fin 2 ⊕ Fin 1 → ℝ}
    (hx : x (Sum.inl 0) + x (Sum.inl 1) = 3) :
    IsTightSet (fun S ↦ (jointHookCapacity 2 1 diagTwoOneOne S : ℝ)) x
      {Sum.inl 0, Sum.inl 1} := by
  rw [isTightSet_iff, jointHookCapacity_def]
  have hL : (({Sum.inl 0, Sum.inl 1} : Finset (Fin 2 ⊕ Fin 1)).filter
      fun e : Fin 2 ⊕ Fin 1 ↦ e.isLeft).card = 2 := by decide
  have hR : (({Sum.inl 0, Sum.inl 1} : Finset (Fin 2 ⊕ Fin 1)).filter
      fun e : Fin 2 ⊕ Fin 1 ↦ e.isRight).card = 0 := by decide
  rw [hL, hR, hookCap_diagTwoOneOne_values.2.2.1,
    Finset.sum_pair (by decide : Sum.inl (0 : Fin 2) ≠ Sum.inl 1), hx]
  norm_num

private lemma isTight_inl0_inr0 {x : Fin 2 ⊕ Fin 1 → ℝ}
    (hx : x (Sum.inl 0) + x (Sum.inr 0) = 4) :
    IsTightSet (fun S ↦ (jointHookCapacity 2 1 diagTwoOneOne S : ℝ)) x
      {Sum.inl 0, Sum.inr 0} := by
  rw [isTightSet_iff, jointHookCapacity_def]
  have hL : (({Sum.inl 0, Sum.inr 0} : Finset (Fin 2 ⊕ Fin 1)).filter
      fun e : Fin 2 ⊕ Fin 1 ↦ e.isLeft).card = 1 := by decide
  have hR : (({Sum.inl 0, Sum.inr 0} : Finset (Fin 2 ⊕ Fin 1)).filter
      fun e : Fin 2 ⊕ Fin 1 ↦ e.isRight).card = 1 := by decide
  rw [hL, hR, hookCap_diagTwoOneOne_values.2.2.2.2.1,
    Finset.sum_pair (by decide : Sum.inl (0 : Fin 2) ≠ Sum.inr (0 : Fin 1)), hx]
  norm_num

private lemma isTight_inl1_inr0 {x : Fin 2 ⊕ Fin 1 → ℝ}
    (hx : x (Sum.inl 1) + x (Sum.inr 0) = 4) :
    IsTightSet (fun S ↦ (jointHookCapacity 2 1 diagTwoOneOne S : ℝ)) x
      {Sum.inl 1, Sum.inr 0} := by
  rw [isTightSet_iff, jointHookCapacity_def]
  have hL : (({Sum.inl 1, Sum.inr 0} : Finset (Fin 2 ⊕ Fin 1)).filter
      fun e : Fin 2 ⊕ Fin 1 ↦ e.isLeft).card = 1 := by decide
  have hR : (({Sum.inl 1, Sum.inr 0} : Finset (Fin 2 ⊕ Fin 1)).filter
      fun e : Fin 2 ⊕ Fin 1 ↦ e.isRight).card = 1 := by decide
  rw [hL, hR, hookCap_diagTwoOneOne_values.2.2.2.2.1,
    Finset.sum_pair (by decide : Sum.inl (1 : Fin 2) ≠ Sum.inr (0 : Fin 1)), hx]
  norm_num

private lemma isTight_univ_211 {x : Fin 2 ⊕ Fin 1 → ℝ}
    (hx : x (Sum.inl 0) + x (Sum.inl 1) + x (Sum.inr 0) = 4) :
    IsTightSet (fun S ↦ (jointHookCapacity 2 1 diagTwoOneOne S : ℝ)) x Finset.univ := by
  rw [isTightSet_iff, jointHookCapacity_univ, hookCap_diagTwoOneOne_values.2.2.2.2.2,
    Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one, hx]
  norm_num

/-- **Example 2.1 (six vertices, L633–634)**: each of the six hexagon vertices
`(2,1,1), (1,2,1), (2,0,2), (0,2,2), (1,0,3), (0,1,3)` is an extreme point of
`(superSchurPoly 2 1 ℤ diagTwoOneOne).newtonPolytope`. -/
theorem exampleTwoTwoOne_vertices_mem_extremePoints :
    Sum.elim ![(2 : ℝ), 1] ![(1 : ℝ)] ∈
      Set.extremePoints ℝ (superSchurPoly 2 1 ℤ diagTwoOneOne).newtonPolytope ∧
    Sum.elim ![(1 : ℝ), 2] ![(1 : ℝ)] ∈
      Set.extremePoints ℝ (superSchurPoly 2 1 ℤ diagTwoOneOne).newtonPolytope ∧
    Sum.elim ![(2 : ℝ), 0] ![(2 : ℝ)] ∈
      Set.extremePoints ℝ (superSchurPoly 2 1 ℤ diagTwoOneOne).newtonPolytope ∧
    Sum.elim ![(0 : ℝ), 2] ![(2 : ℝ)] ∈
      Set.extremePoints ℝ (superSchurPoly 2 1 ℤ diagTwoOneOne).newtonPolytope ∧
    Sum.elim ![(1 : ℝ), 0] ![(3 : ℝ)] ∈
      Set.extremePoints ℝ (superSchurPoly 2 1 ℤ diagTwoOneOne).newtonPolytope ∧
    Sum.elim ![(0 : ℝ), 1] ![(3 : ℝ)] ∈
      Set.extremePoints ℝ (superSchurPoly 2 1 ℤ diagTwoOneOne).newtonPolytope := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using vec_mem_extremePoints_diagTwoOneOne 2 1 1
      (satisfiesJointHook_diagTwoOneOne_iff.mpr (by decide)) fun w hw ↦ by
      have ha : w (Sum.inl 0) = 0 := by simpa using hw {Sum.inl 0} (isTight_inl0 (by simp))
      have hb : w (Sum.inl 0) + w (Sum.inl 1) = 0 := by
        simpa [Finset.sum_pair
            (by decide : (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 1) ≠ Sum.inl 1)] using
          hw {Sum.inl 0, Sum.inl 1} (isTight_inl0_inl1 (by simp; norm_num))
      have hc : w (Sum.inl 0) + w (Sum.inl 1) + w (Sum.inr 0) = 0 := by
        simpa [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one] using
          hw Finset.univ (isTight_univ_211 (by simp; norm_num))
      exact finTwoOne_ext_zero ha (by linarith) (by linarith)
  · simpa using vec_mem_extremePoints_diagTwoOneOne 1 2 1
      (satisfiesJointHook_diagTwoOneOne_iff.mpr (by decide)) fun w hw ↦ by
      have ha : w (Sum.inl 1) = 0 := by simpa using hw {Sum.inl 1} (isTight_inl1 (by simp))
      have hb : w (Sum.inl 0) + w (Sum.inl 1) = 0 := by
        simpa [Finset.sum_pair
            (by decide : (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 1) ≠ Sum.inl 1)] using
          hw {Sum.inl 0, Sum.inl 1} (isTight_inl0_inl1 (by simp; norm_num))
      have hc : w (Sum.inl 0) + w (Sum.inl 1) + w (Sum.inr 0) = 0 := by
        simpa [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one] using
          hw Finset.univ (isTight_univ_211 (by simp; norm_num))
      exact finTwoOne_ext_zero (by linarith) ha (by linarith)
  · simpa using vec_mem_extremePoints_diagTwoOneOne 2 0 2
      (satisfiesJointHook_diagTwoOneOne_iff.mpr (by decide)) fun w hw ↦ by
      have ha : w (Sum.inl 0) = 0 := by simpa using hw {Sum.inl 0} (isTight_inl0 (by simp))
      have hb : w (Sum.inl 0) + w (Sum.inr 0) = 0 := by
        simpa [Finset.sum_pair (by decide : Sum.inl (0 : Fin 2) ≠ Sum.inr (0 : Fin 1))] using
          hw {Sum.inl 0, Sum.inr 0} (isTight_inl0_inr0 (by simp; norm_num))
      have hc : w (Sum.inl 0) + w (Sum.inl 1) + w (Sum.inr 0) = 0 := by
        simpa [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one] using
          hw Finset.univ (isTight_univ_211 (by simp; norm_num))
      exact finTwoOne_ext_zero ha (by linarith) (by linarith)
  · simpa using vec_mem_extremePoints_diagTwoOneOne 0 2 2
      (satisfiesJointHook_diagTwoOneOne_iff.mpr (by decide)) fun w hw ↦ by
      have ha : w (Sum.inl 1) = 0 := by simpa using hw {Sum.inl 1} (isTight_inl1 (by simp))
      have hb : w (Sum.inl 1) + w (Sum.inr 0) = 0 := by
        simpa [Finset.sum_pair (by decide : Sum.inl (1 : Fin 2) ≠ Sum.inr (0 : Fin 1))] using
          hw {Sum.inl 1, Sum.inr 0} (isTight_inl1_inr0 (by simp; norm_num))
      have hc : w (Sum.inl 0) + w (Sum.inl 1) + w (Sum.inr 0) = 0 := by
        simpa [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one] using
          hw Finset.univ (isTight_univ_211 (by simp; norm_num))
      exact finTwoOne_ext_zero (by linarith) ha (by linarith)
  · simpa using vec_mem_extremePoints_diagTwoOneOne 1 0 3
      (satisfiesJointHook_diagTwoOneOne_iff.mpr (by decide)) fun w hw ↦ by
      have ha : w (Sum.inr 0) = 0 := by simpa using hw {Sum.inr 0} (isTight_inr0 (by simp))
      have hb : w (Sum.inl 0) + w (Sum.inr 0) = 0 := by
        simpa [Finset.sum_pair (by decide : Sum.inl (0 : Fin 2) ≠ Sum.inr (0 : Fin 1))] using
          hw {Sum.inl 0, Sum.inr 0} (isTight_inl0_inr0 (by simp; norm_num))
      have hc : w (Sum.inl 0) + w (Sum.inl 1) + w (Sum.inr 0) = 0 := by
        simpa [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one] using
          hw Finset.univ (isTight_univ_211 (by simp; norm_num))
      exact finTwoOne_ext_zero (by linarith) (by linarith) ha
  · simpa using vec_mem_extremePoints_diagTwoOneOne 0 1 3
      (satisfiesJointHook_diagTwoOneOne_iff.mpr (by decide)) fun w hw ↦ by
      have ha : w (Sum.inr 0) = 0 := by simpa using hw {Sum.inr 0} (isTight_inr0 (by simp))
      have hb : w (Sum.inl 1) + w (Sum.inr 0) = 0 := by
        simpa [Finset.sum_pair (by decide : Sum.inl (1 : Fin 2) ≠ Sum.inr (0 : Fin 1))] using
          hw {Sum.inl 1, Sum.inr 0} (isTight_inl1_inr0 (by simp; norm_num))
      have hc : w (Sum.inl 0) + w (Sum.inl 1) + w (Sum.inr 0) = 0 := by
        simpa [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one] using
          hw Finset.univ (isTight_univ_211 (by simp; norm_num))
      exact finTwoOne_ext_zero (by linarith) (by linarith) ha

/-- **Example 2.1 (center point, L635)**: `(1, 1, 2)` is the midpoint of `(2, 0, 2)` and
`(0, 2, 2)`, hence is not an extreme point of
`(superSchurPoly 2 1 ℤ diagTwoOneOne).newtonPolytope`. -/
theorem exampleTwoTwoOne_center_not_mem_extremePoints :
    Sum.elim ![(1 : ℝ), 1] ![(2 : ℝ)] ∉
      Set.extremePoints ℝ (superSchurPoly 2 1 ℤ diagTwoOneOne).newtonPolytope := by
  intro hx
  have h202 : Sum.elim ![(2 : ℝ), 0] ![(2 : ℝ)] ∈
      (superSchurPoly 2 1 ℤ diagTwoOneOne).newtonPolytope :=
    extremePoints_subset exampleTwoTwoOne_vertices_mem_extremePoints.2.2.1
  have h022 : Sum.elim ![(0 : ℝ), 2] ![(2 : ℝ)] ∈
      (superSchurPoly 2 1 ℤ diagTwoOneOne).newtonPolytope :=
    extremePoints_subset exampleTwoTwoOne_vertices_mem_extremePoints.2.2.2.1
  have hseg : Sum.elim ![(1 : ℝ), 1] ![(2 : ℝ)] ∈
      openSegment ℝ (Sum.elim ![(2 : ℝ), 0] ![(2 : ℝ)]) (Sum.elim ![(0 : ℝ), 2] ![(2 : ℝ)]) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext (i | j)
    · fin_cases i <;> simp
    · fin_cases j; simp; norm_num
  have hEq := hx.2 h202 h022 hseg
  have hval := congrFun hEq (Sum.inl 0)
  simp at hval

/-- **Example 2.1 (SNP, L635)**: `superSchurPoly 2 1 R diagTwoOneOne` has a saturated Newton
polytope. -/
theorem exampleTwoTwoOne_hasSaturatedNewtonPolytope (R : Type*) [CommSemiring R] [CharZero R] :
    HasSaturatedNewtonPolytope (superSchurPoly 2 1 R diagTwoOneOne) :=
  hasSaturatedNewtonPolytope_superSchurPoly 2 1 R isHookPartition_diagTwoOneOne

private lemma prod_support_mem_of_tableaux {k ℓ : ℕ} {μ lam : YoungDiagram}
    (Q₁ : BoundedSSYT k μ) (Q₂ : BoundedSkewSSYT ℓ μ.transpose lam.transpose) :
    Finsupp.mapDomain Sum.inl Q₁.weight + Finsupp.mapDomain Sum.inr Q₂.weight ∈
      (MvPolynomial.rename Sum.inl (diagramSchurPoly k ℤ μ) *
        MvPolynomial.rename Sum.inr (skewSchurPoly ℓ ℤ μ.transpose lam.transpose)).support := by
  let u := Finsupp.mapDomain Sum.inl Q₁.weight + Finsupp.mapDomain Sum.inr Q₂.weight
  rw [MvPolynomial.mem_support_iff, diagramSchurPoly_eq_sum, skewSchurPoly_eq_sum, map_sum,
    map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, rename_monomial, monomial_mul_monomial, one_mul, coeff_sum,
    coeff_monomial]
  have hpos :
      0 < ∑ A : BoundedSSYT k μ, ∑ B : BoundedSkewSSYT ℓ μ.transpose lam.transpose,
        if Finsupp.mapDomain Sum.inl A.weight + Finsupp.mapDomain Sum.inr B.weight = u then
          (1 : ℤ) else 0 := by
    refine lt_of_lt_of_le (by decide : (0 : ℤ) < 1) ?_
    have hsingle := Finset.single_le_sum
      (f := fun B : BoundedSkewSSYT ℓ μ.transpose lam.transpose ↦
        if Finsupp.mapDomain Sum.inl Q₁.weight + Finsupp.mapDomain Sum.inr B.weight = u then
          (1 : ℤ) else 0)
      (fun _ _ ↦ by split_ifs <;> decide) (Finset.mem_univ Q₂)
    rw [ite_eq_left (rfl : u = u)] at hsingle
    exact hsingle.trans (Finset.single_le_sum
      (f := fun A : BoundedSSYT k μ ↦
        ∑ B : BoundedSkewSSYT ℓ μ.transpose lam.transpose,
          if Finsupp.mapDomain Sum.inl A.weight + Finsupp.mapDomain Sum.inr B.weight = u then
            (1 : ℤ) else 0)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> decide) (Finset.mem_univ Q₁))
  exact ne_of_gt hpos

/-- **Non-inclusion of Schur-product Newton polytopes (L126)**: even when `μ₁ ≤ μ₂ ≤ lam`, the
Newton polytopes of `s_{μ₁}(x) s_{(lam / μ₁)'}(y)` and `s_{μ₂}(x) s_{(lam / μ₂)'}(y)` need
not be comparable by inclusion. -/
theorem exists_incomparable_schur_skewSchur_newtonPolytope :
    ∃ (k ℓ : ℕ) (μ₁ μ₂ lam : YoungDiagram),
      μ₁ ≤ μ₂ ∧ μ₂ ≤ lam ∧
        ¬ (MvPolynomial.rename Sum.inl (diagramSchurPoly k ℤ μ₁) *
            MvPolynomial.rename Sum.inr
              (skewSchurPoly ℓ ℤ μ₁.transpose lam.transpose)).newtonPolytope
          ⊆ (MvPolynomial.rename Sum.inl (diagramSchurPoly k ℤ μ₂) *
            MvPolynomial.rename Sum.inr
              (skewSchurPoly ℓ ℤ μ₂.transpose lam.transpose)).newtonPolytope
        ∧ ¬ (MvPolynomial.rename Sum.inl (diagramSchurPoly k ℤ μ₂) *
            MvPolynomial.rename Sum.inr
              (skewSchurPoly ℓ ℤ μ₂.transpose lam.transpose)).newtonPolytope
          ⊆ (MvPolynomial.rename Sum.inl (diagramSchurPoly k ℤ μ₁) *
            MvPolynomial.rename Sum.inr
              (skewSchurPoly ℓ ℤ μ₁.transpose lam.transpose)).newtonPolytope := by
  let k : ℕ := 1
  let ℓ : ℕ := 2
  let μ₁ : YoungDiagram := diagOne
  let μ₂ : YoungDiagram := diagTwo
  let lam : YoungDiagram := diagTwo
  have hμ₁₂ : μ₁ ≤ μ₂ := fun c hc ↦ by
    rw [mem_diagOne_iff] at hc
    exact mem_diagTwo_iff.mpr ⟨hc.1, hc.2.trans (by decide)⟩
  let P : YoungDiagram → MvPolynomial (Fin k ⊕ Fin ℓ) ℤ := fun μ ↦
    MvPolynomial.rename Sum.inl (diagramSchurPoly k ℤ μ) *
      MvPolynomial.rename Sum.inr (skewSchurPoly ℓ ℤ μ.transpose lam.transpose)
  have hdeg_inl : ∀ (μ : YoungDiagram) (x : Fin k ⊕ Fin ℓ → ℝ),
      x ∈ (P μ).newtonPolytope → x (Sum.inl 0) = (μ.card : ℝ) := by
    intro μ x hx
    have hconv : Convex ℝ {y : Fin k ⊕ Fin ℓ → ℝ | y (Sum.inl 0) = (μ.card : ℝ)} := by
      intro y₁ hy₁ y₂ hy₂ a b _ _ hab
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy₁ hy₂ ⊢
      rw [hy₁, hy₂, ← add_mul, hab, one_mul]
    have hsub : (P μ).exponentSupport ⊆
        {y : Fin k ⊕ Fin ℓ → ℝ | y (Sum.inl 0) = (μ.card : ℝ)} := by
      rintro y hy
      obtain ⟨u, hu, rfl⟩ := MvPolynomial.mem_exponentSupport_iff.mp hy
      rw [Set.mem_ofPred_eq, exponentCast_apply]
      rw [MvPolynomial.mem_support_iff] at hu
      dsimp only [P] at hu
      rw [diagramSchurPoly_eq_sum, skewSchurPoly_eq_sum, map_sum, map_sum, Finset.sum_mul] at hu
      simp_rw [Finset.mul_sum, rename_monomial, monomial_mul_monomial, one_mul, coeff_sum,
        coeff_monomial] at hu
      have hterm : ∃ (A : BoundedSSYT k μ) (B : BoundedSkewSSYT ℓ μ.transpose lam.transpose),
          Finsupp.mapDomain Sum.inl A.weight + Finsupp.mapDomain Sum.inr B.weight = u := by
        by_contra hnone
        push Not at hnone
        exact hu (Finset.sum_eq_zero fun A _ ↦ Finset.sum_eq_zero fun B _ ↦
          ite_eq_right (hnone A B))
      obtain ⟨A, B, rfl⟩ := hterm
      have hsumA := A.sum_weight
      rw [Fin.sum_univ_one] at hsumA
      have hinr : (Finsupp.mapDomain (Sum.inr : Fin ℓ → Fin k ⊕ Fin ℓ) B.weight)
          (Sum.inl 0) = 0 := by
        rw [Finsupp.mapDomain_of_notMem_range]
        rintro ⟨j, hj⟩
        exact Sum.inr_ne_inl hj
      have hval : (Finsupp.mapDomain (Sum.inl : Fin k → Fin k ⊕ Fin ℓ) A.weight +
          Finsupp.mapDomain (Sum.inr : Fin ℓ → Fin k ⊕ Fin ℓ) B.weight) (Sum.inl 0) = μ.card := by
        rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
          hinr, add_zero, hsumA]
      exact_mod_cast hval
    exact convexHull_min hsub hconv hx
  have hne1 : ∃ x₁ : Fin k ⊕ Fin ℓ → ℝ, x₁ ∈ (P μ₁).newtonPolytope := by
    let Q₁ : BoundedSSYT k μ₁ :=
      ⟨⟨fun _ _ ↦ 0, fun _ _ ↦ le_rfl,
        fun {i₁ i₂ j} hi hc ↦ by rw [mem_diagOne_iff] at hc; omega,
        fun _ ↦ rfl⟩,
       fun _ _ _ ↦ Nat.zero_lt_one⟩
    let Q₂ : BoundedSkewSSYT ℓ μ₁.transpose lam.transpose :=
      ⟨⟨fun _ _ ↦ 0, YoungDiagram.transpose_mono hμ₁₂, fun _ _ _ ↦ le_rfl,
        fun {j₁ j₂ i} hj h1 h2 ↦ by
          simp only [μ₁, lam, YoungDiagram.mem_transpose, Prod.swap_prod_mk,
            mem_diagOne_iff, mem_diagTwo_iff] at h1 h2
          omega,
        fun _ ↦ rfl, fun _ ↦ rfl⟩,
       fun _ _ _ ↦ Nat.zero_lt_two⟩
    exact ⟨exponentCast _, MvPolynomial.exponentCast_mem_newtonPolytope
      (prod_support_mem_of_tableaux Q₁ Q₂)⟩
  have hne2 : ∃ x₂ : Fin k ⊕ Fin ℓ → ℝ, x₂ ∈ (P μ₂).newtonPolytope := by
    let Q₁ : BoundedSSYT k μ₂ :=
      ⟨⟨fun _ _ ↦ 0, fun _ _ ↦ le_rfl,
        fun {i₁ i₂ j} hi hc ↦ by rw [mem_diagTwo_iff] at hc; omega,
        fun _ ↦ rfl⟩,
       fun _ _ _ ↦ Nat.zero_lt_one⟩
    let Q₂ : BoundedSkewSSYT ℓ μ₂.transpose lam.transpose :=
      ⟨⟨fun _ _ ↦ 0, le_rfl, fun _ _ _ ↦ le_rfl,
        fun {i₁ i₂ j} hi h1 h2 ↦ by
          dsimp only [μ₂, lam] at h1 h2
          exact absurd (diagTwo.transpose.up_left_mem hi.le le_rfl h2) h1,
        fun _ ↦ rfl, fun _ ↦ rfl⟩,
       fun _ _ _ ↦ Nat.zero_lt_two⟩
    exact ⟨exponentCast _, MvPolynomial.exponentCast_mem_newtonPolytope
      (prod_support_mem_of_tableaux Q₁ Q₂)⟩
  obtain ⟨x₁, hx₁⟩ := hne1
  obtain ⟨x₂, hx₂⟩ := hne2
  refine ⟨k, ℓ, μ₁, μ₂, lam, hμ₁₂, le_rfl, ?_, ?_⟩
  · intro hsub
    have h1 := hdeg_inl μ₁ x₁ hx₁
    have h2 := hdeg_inl μ₂ x₁ (hsub hx₁)
    dsimp only [μ₁, μ₂] at h1 h2
    rw [diagOne_diagTwo_stats.1] at h1
    rw [diagOne_diagTwo_stats.2.1] at h2
    norm_num at h1 h2
    linarith
  · intro hsub
    have h1 := hdeg_inl μ₂ x₂ hx₂
    have h2 := hdeg_inl μ₁ x₂ (hsub hx₂)
    dsimp only [μ₁, μ₂] at h1 h2
    rw [diagOne_diagTwo_stats.2.1] at h1
    rw [diagOne_diagTwo_stats.1] at h2
    norm_num at h1 h2
    linarith

end ExampleTwoAndNonInclusion

end Papers.arxiv_2507_22528
