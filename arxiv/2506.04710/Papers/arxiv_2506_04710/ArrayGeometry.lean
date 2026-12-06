module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Åkerstedt, Harald Hultin, B. L. G.
   Jonsson, "An Array Decomposition Method for Finite Arrays with Electrically Connected
   Elements for fast Toeplitz Solvers", arXiv:2506.04710 (v1), https://arxiv.org/abs/2506.04710,
   DOI: https://doi.org/10.1109/TAP.2025.3634975. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nine-Component Array Geometry and Indexing

This module formalizes the geometric array decomposition, part indexing, spatial offset matrix,
and shared-triangle side classification for finite $N_x \times N_y$ electrically connected
planar antenna arrays under standard Lean axioms.

## Main declarations

- `templateGridEquiv`: bijection `Fin 9 ≃ Fin 3 × Fin 3` mapping the nine array components to
  their $3 \times 3$ unit-cell and margin template coordinates `(col, row)`.
- `componentOrder`: permutation `Fin 9 ≃ Fin 9` encoding the component ordering
  `[5, 2, 8, 6, 4, 3, 9, 1, 7]` (0-based `![4, 1, 7, 5, 3, 2, 8, 0, 6]`).
- `totalParts` and `totalParts_eq_mul`: total part count $P_N = N_x N_y + 2 N_x + 2 N_y + 4$ and
  its factorization $(N_x + 2)(N_y + 2)$.
- `ArrayPartBlock` and `partIndexEquiv`: inductive nine-component part family and explicit
  bijection onto `Fin (totalParts Nx Ny)`.
- `partCol`, `partRow`, `partComp`, `partGridEquiv`, and `rowColCompMatrix`: grid coordinates,
  component assignment, bijection onto `Fin (Nx + 2) × Fin (Ny + 2)`, and the $3 \times P_N$
  integer matrix $M$ with column injectivity (`rowColCompMatrix_col_injective`).
- `partIndexEquiv_lt_iff`: exact characterization of the part indexing order in terms of
  `componentOrder`, row coordinate, and column coordinate.
- `partOffset`, `offsetMatrix`, and `partOffset_sub_eq_of_gridDiff_eq`: three-dimensional
  spatial offset vectors, the $3 \times P_N$ matrix $R_{\mathrm{offset}}$, and translation
  invariance of pairwise offset differences under equal grid displacements.
- `SharedSide`, `sharedSideActive`, `AdjacentScenario`, and
  `sharedSideActive_of_adjacentScenario`: the $9 \times 6$ shared-triangle side activity table
  $\mathcal{T}^{\mathrm{Shared}}$ and scenario selection for horizontal, vertical, and
  north-west diagonal adjacencies.
- `benchmark_4x6_parts`: verification of the $4 \times 6$ array part count (`48`) and all
  boundary/corner part indices (`1` through `48`).

## Source correspondence

- **Section II.B** (Array Partitioning): nine-component decomposition (Fig. 2 and Fig. 3),
  total part count $P_N$ and spatial offset matrix $R_{\mathrm{offset}}$ in eq. `(8)`,
  shared-triangle matrix $\mathcal{T}^{\mathrm{Shared}}$ in eq. `(9)` (Fig. 4 and Fig. 5),
  three adjacency scenarios `(a)`–`(c)` (Fig. 6), and row/column/component matrix $M$ in
  eq. `(10)`.
- **Section II.C** (Multilevel Toeplitz Impedance Matrix Representation): translation invariance
  of relative offsets on the $4 \times 6$ array and the part indexing order across components
  `5, 2, 8, 6, 4, 3, 9, 1, 7` and within each component (Fig. 7).
-/

public section

namespace Papers.arxiv_2506_04710

/-! ### Nine Array Components and $3 \times 3$ Template Layout -/

/-- Component 1 (0-based `0`): bottom-left margin corner `(col = 0, row = 0)`. -/
abbrev comp1 : Fin 9 := 0

/-- Component 2 (0-based `1`): left margin strip `(col = 0, row = 1)`. -/
abbrev comp2 : Fin 9 := 1

/-- Component 3 (0-based `2`): top-left margin corner `(col = 0, row = 2)`. -/
abbrev comp3 : Fin 9 := 2

/-- Component 4 (0-based `3`): bottom margin strip `(col = 1, row = 0)`. -/
abbrev comp4 : Fin 9 := 3

/-- Component 5 (0-based `4`): center array element `(col = 1, row = 1)`. -/
abbrev comp5 : Fin 9 := 4

/-- Component 6 (0-based `5`): top margin strip `(col = 1, row = 2)`. -/
abbrev comp6 : Fin 9 := 5

/-- Component 7 (0-based `6`): bottom-right margin corner `(col = 2, row = 0)`. -/
abbrev comp7 : Fin 9 := 6

/-- Component 8 (0-based `7`): right margin strip `(col = 2, row = 1)`. -/
abbrev comp8 : Fin 9 := 7

/-- Component 9 (0-based `8`): top-right margin corner `(col = 2, row = 2)`. -/
abbrev comp9 : Fin 9 := 8

/-- Bijection between the nine array components `Fin 9` and their `(col, row)` positions in the
$3 \times 3$ template grid `Fin 3 × Fin 3`. -/
@[expose]
def templateGridEquiv : Fin 9 ≃ Fin 3 × Fin 3 where
  toFun c := (⟨c.val / 3, by omega⟩, ⟨c.val % 3, by omega⟩)
  invFun p := ⟨3 * p.1.val + p.2.val, by omega⟩
  left_inv c := by
    ext
    dsimp
    omega
  right_inv p := by
    rcases p with ⟨col, row⟩
    ext <;> dsimp <;> omega

theorem templateGridEquiv_def :
    templateGridEquiv =
      { toFun := fun c => (⟨c.val / 3, by omega⟩, ⟨c.val % 3, by omega⟩)
        invFun := fun p => ⟨3 * p.1.val + p.2.val, by omega⟩
        left_inv := fun c => by ext; dsimp; omega
        right_inv := fun p => by rcases p with ⟨col, row⟩; ext <;> dsimp <;> omega } :=
  rfl

theorem templateGridEquiv_apply (c : Fin 9) :
    templateGridEquiv c = (⟨c.val / 3, by omega⟩, ⟨c.val % 3, by omega⟩) :=
  rfl

theorem templateGridEquiv_symm_apply (p : Fin 3 × Fin 3) :
    templateGridEquiv.symm p = ⟨3 * p.1.val + p.2.val, by omega⟩ :=
  rfl

@[simp]
theorem templateGridEquiv_comp1 : templateGridEquiv comp1 = (0, 0) := rfl

@[simp]
theorem templateGridEquiv_comp2 : templateGridEquiv comp2 = (0, 1) := rfl

@[simp]
theorem templateGridEquiv_comp3 : templateGridEquiv comp3 = (0, 2) := rfl

@[simp]
theorem templateGridEquiv_comp4 : templateGridEquiv comp4 = (1, 0) := rfl

@[simp]
theorem templateGridEquiv_comp5 : templateGridEquiv comp5 = (1, 1) := rfl

@[simp]
theorem templateGridEquiv_comp6 : templateGridEquiv comp6 = (1, 2) := rfl

@[simp]
theorem templateGridEquiv_comp7 : templateGridEquiv comp7 = (2, 0) := rfl

@[simp]
theorem templateGridEquiv_comp8 : templateGridEquiv comp8 = (2, 1) := rfl

@[simp]
theorem templateGridEquiv_comp9 : templateGridEquiv comp9 = (2, 2) := rfl

/-- Permutation `Fin 9 ≃ Fin 9` encoding the array component indexing sequence
`[5, 2, 8, 6, 4, 3, 9, 1, 7]` in 0-based indices `![4, 1, 7, 5, 3, 2, 8, 0, 6]`. -/
@[expose]
def componentOrder : Fin 9 ≃ Fin 9 where
  toFun := ![4, 1, 7, 5, 3, 2, 8, 0, 6]
  invFun := ![7, 1, 5, 4, 0, 3, 8, 2, 6]
  left_inv i := by fin_cases i <;> rfl
  right_inv c := by fin_cases c <;> rfl

theorem componentOrder_def :
    componentOrder =
      { toFun := ![4, 1, 7, 5, 3, 2, 8, 0, 6]
        invFun := ![7, 1, 5, 4, 0, 3, 8, 2, 6]
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun c => by fin_cases c <;> rfl } :=
  rfl

theorem componentOrder_apply (i : Fin 9) :
    componentOrder i = ![4, 1, 7, 5, 3, 2, 8, 0, 6] i :=
  rfl

theorem componentOrder_symm_apply (c : Fin 9) :
    componentOrder.symm c = ![7, 1, 5, 4, 0, 3, 8, 2, 6] c :=
  rfl

@[simp]
theorem componentOrder_zero : componentOrder 0 = comp5 := rfl

@[simp]
theorem componentOrder_one : componentOrder 1 = comp2 := rfl

@[simp]
theorem componentOrder_two : componentOrder 2 = comp8 := rfl

@[simp]
theorem componentOrder_three : componentOrder 3 = comp6 := rfl

@[simp]
theorem componentOrder_four : componentOrder 4 = comp4 := rfl

@[simp]
theorem componentOrder_five : componentOrder 5 = comp3 := rfl

@[simp]
theorem componentOrder_six : componentOrder 6 = comp9 := rfl

@[simp]
theorem componentOrder_seven : componentOrder 7 = comp1 := rfl

@[simp]
theorem componentOrder_eight : componentOrder 8 = comp7 := rfl

@[simp]
theorem componentOrder_symm_comp5 : componentOrder.symm comp5 = 0 := rfl

@[simp]
theorem componentOrder_symm_comp2 : componentOrder.symm comp2 = 1 := rfl

@[simp]
theorem componentOrder_symm_comp8 : componentOrder.symm comp8 = 2 := rfl

@[simp]
theorem componentOrder_symm_comp6 : componentOrder.symm comp6 = 3 := rfl

@[simp]
theorem componentOrder_symm_comp4 : componentOrder.symm comp4 = 4 := rfl

@[simp]
theorem componentOrder_symm_comp3 : componentOrder.symm comp3 = 5 := rfl

@[simp]
theorem componentOrder_symm_comp9 : componentOrder.symm comp9 = 6 := rfl

@[simp]
theorem componentOrder_symm_comp1 : componentOrder.symm comp1 = 7 := rfl

@[simp]
theorem componentOrder_symm_comp7 : componentOrder.symm comp7 = 8 := rfl

/-! ### Total Part Count and Structured Part Indexing -/

/-- Total number of parts $P_N = N_x N_y + 2 N_x + 2 N_y + 4$ in an $N_x \times N_y$
nine-component array. -/
@[expose]
def totalParts (Nx Ny : ℕ) : ℕ :=
  Nx * Ny + 2 * Nx + 2 * Ny + 4

theorem totalParts_def (Nx Ny : ℕ) :
    totalParts Nx Ny = Nx * Ny + 2 * Nx + 2 * Ny + 4 :=
  rfl

/-- Factorization of the total part count as $(N_x + 2)(N_y + 2)$. -/
theorem totalParts_eq_mul (Nx Ny : ℕ) :
    totalParts Nx Ny = (Nx + 2) * (Ny + 2) := by
  rw [totalParts_def]
  ring

/-- Structured nine-component part identifier for an $N_x \times N_y$ array. -/
inductive ArrayPartBlock (Nx Ny : ℕ) : Type
  | elem (r : Fin Ny) (c : Fin Nx)
  | left (r : Fin Ny)
  | right (r : Fin Ny)
  | top (c : Fin Nx)
  | bottom (c : Fin Nx)
  | topLeft
  | topRight
  | bottomLeft
  | bottomRight
  deriving DecidableEq, Repr

private lemma elem_index_lt_mul {Nx Ny : ℕ} (r : Fin Ny) (c : Fin Nx) :
    r.val * Nx + c.val < Nx * Ny := by
  have hmul : (r.val + 1) * Nx ≤ Ny * Nx :=
    Nat.mul_le_mul_right Nx (Nat.succ_le_of_lt r.isLt)
  rw [Nat.succ_mul, Nat.mul_comm Ny Nx] at hmul
  omega

/-- Explicit bijection between `ArrayPartBlock Nx Ny` and linear part indices
`Fin (totalParts Nx Ny)`. -/
@[expose]
def partIndexEquiv (Nx Ny : ℕ) : ArrayPartBlock Nx Ny ≃ Fin (totalParts Nx Ny) where
  toFun
    | .elem r c => ⟨r.val * Nx + c.val, by
        have hmul : (r.val + 1) * Nx ≤ Ny * Nx :=
          Nat.mul_le_mul_right Nx (Nat.succ_le_of_lt r.isLt)
        rw [Nat.succ_mul, Nat.mul_comm Ny Nx] at hmul
        have hc := c.isLt
        rw [totalParts_def]
        omega⟩
    | .left r => ⟨Nx * Ny + r.val, by have := r.isLt; rw [totalParts_def]; omega⟩
    | .right r => ⟨Nx * Ny + Ny + r.val, by have := r.isLt; rw [totalParts_def]; omega⟩
    | .top c => ⟨Nx * Ny + 2 * Ny + c.val, by have := c.isLt; rw [totalParts_def]; omega⟩
    | .bottom c => ⟨Nx * Ny + 2 * Ny + Nx + c.val, by have := c.isLt; rw [totalParts_def]; omega⟩
    | .topLeft => ⟨Nx * Ny + 2 * Ny + 2 * Nx, by rw [totalParts_def]; omega⟩
    | .topRight => ⟨Nx * Ny + 2 * Ny + 2 * Nx + 1, by rw [totalParts_def]; omega⟩
    | .bottomLeft => ⟨Nx * Ny + 2 * Ny + 2 * Nx + 2, by rw [totalParts_def]; omega⟩
    | .bottomRight => ⟨Nx * Ny + 2 * Ny + 2 * Nx + 3, by rw [totalParts_def]; omega⟩
  invFun k :=
    let n := k.val
    if h1 : n < Nx * Ny then
      have hNx : 0 < Nx := Nat.zero_lt_of_ne_zero (by rintro rfl; simp at h1)
      have hr : n / Nx < Ny := Nat.div_lt_of_lt_mul (Nat.mul_comm Nx Ny ▸ h1)
      .elem ⟨n / Nx, hr⟩ ⟨n % Nx, Nat.mod_lt n hNx⟩
    else if h2 : n < Nx * Ny + Ny then
      .left ⟨n - Nx * Ny, by omega⟩
    else if h3 : n < Nx * Ny + 2 * Ny then
      .right ⟨n - (Nx * Ny + Ny), by omega⟩
    else if h4 : n < Nx * Ny + 2 * Ny + Nx then
      .top ⟨n - (Nx * Ny + 2 * Ny), by omega⟩
    else if h5 : n < Nx * Ny + 2 * Ny + 2 * Nx then
      .bottom ⟨n - (Nx * Ny + 2 * Ny + Nx), by omega⟩
    else if h6 : n = Nx * Ny + 2 * Ny + 2 * Nx then
      .topLeft
    else if h7 : n = Nx * Ny + 2 * Ny + 2 * Nx + 1 then
      .topRight
    else if h8 : n = Nx * Ny + 2 * Ny + 2 * Nx + 2 then
      .bottomLeft
    else
      .bottomRight
  left_inv p := by
    cases p with
    | elem r c =>
        have hlt : r.val * Nx + c.val < Nx * Ny := elem_index_lt_mul r c
        have hNx : 0 < Nx := Nat.zero_lt_of_lt c.isLt
        dsimp
        rw [dite_eq_left_of_eq_true (eq_true hlt)]
        congr 1 <;> ext <;> dsimp
        · rw [Nat.mul_comm r.val Nx, Nat.add_comm, Nat.add_mul_div_left _ _ hNx,
            Nat.div_eq_of_lt c.isLt, zero_add]
        · rw [Nat.mul_comm r.val Nx, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
    | left r =>
        have hr := r.isLt
        dsimp
        rw [dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_left_of_eq_true (eq_true (by omega))]
        exact congrArg ArrayPartBlock.left (Fin.ext (by dsimp; omega))
    | right r =>
        have hr := r.isLt
        dsimp
        rw [dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_left_of_eq_true (eq_true (by omega))]
        exact congrArg ArrayPartBlock.right (Fin.ext (by dsimp; omega))
    | top c =>
        have hc := c.isLt
        dsimp
        rw [dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_left_of_eq_true (eq_true (by omega))]
        exact congrArg ArrayPartBlock.top (Fin.ext (by dsimp; omega))
    | bottom c =>
        have hc := c.isLt
        dsimp
        rw [dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_left_of_eq_true (eq_true (by omega))]
        exact congrArg ArrayPartBlock.bottom (Fin.ext (by dsimp; omega))
    | topLeft =>
        dsimp
        rw [dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_right_of_eq_false (eq_false (by omega))]
        split_ifs <;> first | rfl | omega
    | topRight =>
        dsimp
        rw [dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_right_of_eq_false (eq_false (by omega))]
        split_ifs <;> first | rfl | omega
    | bottomLeft =>
        dsimp
        rw [dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_right_of_eq_false (eq_false (by omega))]
        split_ifs <;> first | rfl | omega
    | bottomRight =>
        dsimp
        rw [dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_right_of_eq_false (eq_false (by omega))]
        split_ifs <;> first | rfl | omega
  right_inv k := by
    have hk : k.val < Nx * Ny + 2 * Nx + 2 * Ny + 4 := by
      rw [← totalParts_def]
      exact k.isLt
    ext
    dsimp
    by_cases h1 : k.val < Nx * Ny
    · rw [dite_eq_left_of_eq_true (eq_true h1)]
      exact Nat.div_add_mod' k.val Nx
    rw [dite_eq_right_of_eq_false (eq_false h1)]
    by_cases h2 : k.val < Nx * Ny + Ny
    · rw [dite_eq_left_of_eq_true (eq_true h2)]; dsimp; omega
    rw [dite_eq_right_of_eq_false (eq_false h2)]
    by_cases h3 : k.val < Nx * Ny + 2 * Ny
    · rw [dite_eq_left_of_eq_true (eq_true h3)]; dsimp; omega
    rw [dite_eq_right_of_eq_false (eq_false h3)]
    by_cases h4 : k.val < Nx * Ny + 2 * Ny + Nx
    · rw [dite_eq_left_of_eq_true (eq_true h4)]; dsimp; omega
    rw [dite_eq_right_of_eq_false (eq_false h4)]
    by_cases h5 : k.val < Nx * Ny + 2 * Ny + 2 * Nx
    · rw [dite_eq_left_of_eq_true (eq_true h5)]; dsimp; omega
    rw [dite_eq_right_of_eq_false (eq_false h5)]
    split_ifs <;> dsimp <;> omega

@[simp]
theorem partIndexEquiv_elem {Nx Ny : ℕ} (r : Fin Ny) (c : Fin Nx) :
    (partIndexEquiv Nx Ny (.elem r c)).val = r.val * Nx + c.val :=
  rfl

@[simp]
theorem partIndexEquiv_left {Nx Ny : ℕ} (r : Fin Ny) :
    (partIndexEquiv Nx Ny (ArrayPartBlock.left (Nx := Nx) r)).val = Nx * Ny + r.val :=
  rfl

@[simp]
theorem partIndexEquiv_right {Nx Ny : ℕ} (r : Fin Ny) :
    (partIndexEquiv Nx Ny (ArrayPartBlock.right (Nx := Nx) r)).val = Nx * Ny + Ny + r.val :=
  rfl

@[simp]
theorem partIndexEquiv_top {Nx Ny : ℕ} (c : Fin Nx) :
    (partIndexEquiv Nx Ny (ArrayPartBlock.top (Ny := Ny) c)).val = Nx * Ny + 2 * Ny + c.val :=
  rfl

@[simp]
theorem partIndexEquiv_bottom {Nx Ny : ℕ} (c : Fin Nx) :
    (partIndexEquiv Nx Ny (ArrayPartBlock.bottom (Ny := Ny) c)).val =
      Nx * Ny + 2 * Ny + Nx + c.val :=
  rfl

@[simp]
theorem partIndexEquiv_topLeft {Nx Ny : ℕ} :
    (partIndexEquiv Nx Ny (ArrayPartBlock.topLeft (Nx := Nx) (Ny := Ny))).val =
      Nx * Ny + 2 * Ny + 2 * Nx :=
  rfl

@[simp]
theorem partIndexEquiv_topRight {Nx Ny : ℕ} :
    (partIndexEquiv Nx Ny (ArrayPartBlock.topRight (Nx := Nx) (Ny := Ny))).val =
      Nx * Ny + 2 * Ny + 2 * Nx + 1 :=
  rfl

@[simp]
theorem partIndexEquiv_bottomLeft {Nx Ny : ℕ} :
    (partIndexEquiv Nx Ny (ArrayPartBlock.bottomLeft (Nx := Nx) (Ny := Ny))).val =
      Nx * Ny + 2 * Ny + 2 * Nx + 2 :=
  rfl

@[simp]
theorem partIndexEquiv_bottomRight {Nx Ny : ℕ} :
    (partIndexEquiv Nx Ny (ArrayPartBlock.bottomRight (Nx := Nx) (Ny := Ny))).val =
      Nx * Ny + 2 * Ny + 2 * Nx + 3 :=
  rfl

/-! ### Grid Coordinates, Component Assignment, and Row/Column/Component Matrix -/

/-- Column coordinate in `Fin (Nx + 2)` of a structured array part. -/
@[expose]
def partCol {Nx Ny : ℕ} : ArrayPartBlock Nx Ny → Fin (Nx + 2)
  | .elem _ c => ⟨c.val + 1, by omega⟩
  | .left _ => 0
  | .right _ => ⟨Nx + 1, by omega⟩
  | .top c => ⟨c.val + 1, by omega⟩
  | .bottom c => ⟨c.val + 1, by omega⟩
  | .topLeft => 0
  | .topRight => ⟨Nx + 1, by omega⟩
  | .bottomLeft => 0
  | .bottomRight => ⟨Nx + 1, by omega⟩

/-- Row coordinate in `Fin (Ny + 2)` of a structured array part. -/
@[expose]
def partRow {Nx Ny : ℕ} : ArrayPartBlock Nx Ny → Fin (Ny + 2)
  | .elem r _ => ⟨r.val + 1, by omega⟩
  | .left r => ⟨r.val + 1, by omega⟩
  | .right r => ⟨r.val + 1, by omega⟩
  | .top _ => ⟨Ny + 1, by omega⟩
  | .bottom _ => 0
  | .topLeft => ⟨Ny + 1, by omega⟩
  | .topRight => ⟨Ny + 1, by omega⟩
  | .bottomLeft => 0
  | .bottomRight => 0

/-- Array component index in `Fin 9` of a structured array part. -/
@[expose]
def partComp {Nx Ny : ℕ} : ArrayPartBlock Nx Ny → Fin 9
  | .elem _ _ => comp5
  | .left _ => comp2
  | .right _ => comp8
  | .top _ => comp6
  | .bottom _ => comp4
  | .topLeft => comp3
  | .topRight => comp9
  | .bottomLeft => comp1
  | .bottomRight => comp7

@[simp]
theorem partCol_elem {Nx Ny : ℕ} (r : Fin Ny) (c : Fin Nx) :
    partCol (.elem r c) = ⟨c.val + 1, by omega⟩ :=
  rfl

@[simp]
theorem partCol_left {Nx Ny : ℕ} (r : Fin Ny) :
    partCol (ArrayPartBlock.left (Nx := Nx) r) = 0 :=
  rfl

@[simp]
theorem partCol_right {Nx Ny : ℕ} (r : Fin Ny) :
    partCol (ArrayPartBlock.right (Nx := Nx) r) = ⟨Nx + 1, by omega⟩ :=
  rfl

@[simp]
theorem partCol_top {Nx Ny : ℕ} (c : Fin Nx) :
    partCol (ArrayPartBlock.top (Ny := Ny) c) = ⟨c.val + 1, by omega⟩ :=
  rfl

@[simp]
theorem partCol_bottom {Nx Ny : ℕ} (c : Fin Nx) :
    partCol (ArrayPartBlock.bottom (Ny := Ny) c) = ⟨c.val + 1, by omega⟩ :=
  rfl

@[simp]
theorem partCol_topLeft {Nx Ny : ℕ} : partCol (Nx := Nx) (Ny := Ny) .topLeft = 0 := rfl

@[simp]
theorem partCol_topRight {Nx Ny : ℕ} :
    partCol (Nx := Nx) (Ny := Ny) .topRight = ⟨Nx + 1, by omega⟩ :=
  rfl

@[simp]
theorem partCol_bottomLeft {Nx Ny : ℕ} : partCol (Nx := Nx) (Ny := Ny) .bottomLeft = 0 := rfl

@[simp]
theorem partCol_bottomRight {Nx Ny : ℕ} :
    partCol (Nx := Nx) (Ny := Ny) .bottomRight = ⟨Nx + 1, by omega⟩ :=
  rfl

@[simp]
theorem partRow_elem {Nx Ny : ℕ} (r : Fin Ny) (c : Fin Nx) :
    partRow (.elem r c) = ⟨r.val + 1, by omega⟩ :=
  rfl

@[simp]
theorem partRow_left {Nx Ny : ℕ} (r : Fin Ny) :
    partRow (ArrayPartBlock.left (Nx := Nx) r) = ⟨r.val + 1, by omega⟩ :=
  rfl

@[simp]
theorem partRow_right {Nx Ny : ℕ} (r : Fin Ny) :
    partRow (ArrayPartBlock.right (Nx := Nx) r) = ⟨r.val + 1, by omega⟩ :=
  rfl

@[simp]
theorem partRow_top {Nx Ny : ℕ} (c : Fin Nx) :
    partRow (ArrayPartBlock.top (Ny := Ny) c) = ⟨Ny + 1, by omega⟩ :=
  rfl

@[simp]
theorem partRow_bottom {Nx Ny : ℕ} (c : Fin Nx) :
    partRow (ArrayPartBlock.bottom (Ny := Ny) c) = 0 :=
  rfl

@[simp]
theorem partRow_topLeft {Nx Ny : ℕ} :
    partRow (Nx := Nx) (Ny := Ny) .topLeft = ⟨Ny + 1, by omega⟩ :=
  rfl

@[simp]
theorem partRow_topRight {Nx Ny : ℕ} :
    partRow (Nx := Nx) (Ny := Ny) .topRight = ⟨Ny + 1, by omega⟩ :=
  rfl

@[simp]
theorem partRow_bottomLeft {Nx Ny : ℕ} : partRow (Nx := Nx) (Ny := Ny) .bottomLeft = 0 := rfl

@[simp]
theorem partRow_bottomRight {Nx Ny : ℕ} :
    partRow (Nx := Nx) (Ny := Ny) .bottomRight = 0 :=
  rfl

@[simp]
theorem partComp_elem {Nx Ny : ℕ} (r : Fin Ny) (c : Fin Nx) :
    partComp (.elem r c) = comp5 :=
  rfl

@[simp]
theorem partComp_left {Nx Ny : ℕ} (r : Fin Ny) :
    partComp (ArrayPartBlock.left (Nx := Nx) r) = comp2 :=
  rfl

@[simp]
theorem partComp_right {Nx Ny : ℕ} (r : Fin Ny) :
    partComp (ArrayPartBlock.right (Nx := Nx) r) = comp8 :=
  rfl

@[simp]
theorem partComp_top {Nx Ny : ℕ} (c : Fin Nx) :
    partComp (ArrayPartBlock.top (Ny := Ny) c) = comp6 :=
  rfl

@[simp]
theorem partComp_bottom {Nx Ny : ℕ} (c : Fin Nx) :
    partComp (ArrayPartBlock.bottom (Ny := Ny) c) = comp4 :=
  rfl

@[simp]
theorem partComp_topLeft {Nx Ny : ℕ} : partComp (Nx := Nx) (Ny := Ny) .topLeft = comp3 := rfl

@[simp]
theorem partComp_topRight {Nx Ny : ℕ} : partComp (Nx := Nx) (Ny := Ny) .topRight = comp9 := rfl

@[simp]
theorem partComp_bottomLeft {Nx Ny : ℕ} :
    partComp (Nx := Nx) (Ny := Ny) .bottomLeft = comp1 :=
  rfl

@[simp]
theorem partComp_bottomRight {Nx Ny : ℕ} :
    partComp (Nx := Nx) (Ny := Ny) .bottomRight = comp7 :=
  rfl

theorem partCol_def {Nx Ny : ℕ} :
    (partCol : ArrayPartBlock Nx Ny → Fin (Nx + 2)) = fun
      | .elem _ c => ⟨c.val + 1, by omega⟩
      | .left _ => 0
      | .right _ => ⟨Nx + 1, by omega⟩
      | .top c => ⟨c.val + 1, by omega⟩
      | .bottom c => ⟨c.val + 1, by omega⟩
      | .topLeft => 0
      | .topRight => ⟨Nx + 1, by omega⟩
      | .bottomLeft => 0
      | .bottomRight => ⟨Nx + 1, by omega⟩ :=
  rfl

theorem partRow_def {Nx Ny : ℕ} :
    (partRow : ArrayPartBlock Nx Ny → Fin (Ny + 2)) = fun
      | .elem r _ => ⟨r.val + 1, by omega⟩
      | .left r => ⟨r.val + 1, by omega⟩
      | .right r => ⟨r.val + 1, by omega⟩
      | .top _ => ⟨Ny + 1, by omega⟩
      | .bottom _ => 0
      | .topLeft => ⟨Ny + 1, by omega⟩
      | .topRight => ⟨Ny + 1, by omega⟩
      | .bottomLeft => 0
      | .bottomRight => 0 :=
  rfl

theorem partComp_def {Nx Ny : ℕ} :
    (partComp : ArrayPartBlock Nx Ny → Fin 9) = fun
      | .elem _ _ => comp5
      | .left _ => comp2
      | .right _ => comp8
      | .top _ => comp6
      | .bottom _ => comp4
      | .topLeft => comp3
      | .topRight => comp9
      | .bottomLeft => comp1
      | .bottomRight => comp7 :=
  rfl

/-- Bijection between `ArrayPartBlock Nx Ny` and `(col, row)` coordinates in
`Fin (Nx + 2) × Fin (Ny + 2)`. -/
@[expose]
def partGridEquiv (Nx Ny : ℕ) : ArrayPartBlock Nx Ny ≃ Fin (Nx + 2) × Fin (Ny + 2) where
  toFun p := (partCol p, partRow p)
  invFun rc :=
    if hcol0 : rc.1.val = 0 then
      if hrow0 : rc.2.val = 0 then .bottomLeft
      else if hrowTop : rc.2.val = Ny + 1 then .topLeft
      else .left ⟨rc.2.val - 1, by omega⟩
    else if hcolRight : rc.1.val = Nx + 1 then
      if hrow0 : rc.2.val = 0 then .bottomRight
      else if hrowTop : rc.2.val = Ny + 1 then .topRight
      else .right ⟨rc.2.val - 1, by omega⟩
    else
      if hrow0 : rc.2.val = 0 then .bottom ⟨rc.1.val - 1, by omega⟩
      else if hrowTop : rc.2.val = Ny + 1 then .top ⟨rc.1.val - 1, by omega⟩
      else .elem ⟨rc.2.val - 1, by omega⟩ ⟨rc.1.val - 1, by omega⟩
  left_inv p := by
    cases p <;> dsimp <;> split_ifs <;> simp at * <;> omega
  right_inv rc := by
    rcases rc with ⟨col, row⟩
    ext <;> dsimp <;> split_ifs <;> simp <;> omega

@[simp]
theorem partGridEquiv_apply {Nx Ny : ℕ} (p : ArrayPartBlock Nx Ny) :
    partGridEquiv Nx Ny p = (partCol p, partRow p) :=
  rfl

/-- Compatibility of `partComp` with the $3 \times 3$ template grid coordinates. -/
theorem partComp_templateGrid {Nx Ny : ℕ} (p : ArrayPartBlock Nx Ny) :
    (templateGridEquiv (partComp p)).1 =
      (if (partCol p).val = 0 then 0 else if (partCol p).val = Nx + 1 then 2 else 1) ∧
    (templateGridEquiv (partComp p)).2 =
      (if (partRow p).val = 0 then 0 else if (partRow p).val = Ny + 1 then 2 else 1) := by
  cases p with
  | elem r c => simp [Nat.ne_of_lt c.isLt, Nat.ne_of_lt r.isLt]
  | left r => simp [Nat.ne_of_lt r.isLt]
  | right r => simp [Nat.ne_of_lt r.isLt]
  | top c => simp [Nat.ne_of_lt c.isLt]
  | bottom c => simp [Nat.ne_of_lt c.isLt]
  | topLeft => simp
  | topRight => simp
  | bottomLeft => simp
  | bottomRight => simp

/-- The $3 \times P_N$ integer matrix $M$ storing 1-based row, column, and component indices for
each part `j : Fin (totalParts Nx Ny)`: row `0` holds $\mathrm{row}_j$, row `1` holds
$\mathrm{col}_j$, and row `2` holds $\mathrm{comp}_j$. -/
@[expose]
def rowColCompMatrix (Nx Ny : ℕ) : Matrix (Fin 3) (Fin (totalParts Nx Ny)) ℤ :=
  Matrix.of fun i j =>
    let p := (partIndexEquiv Nx Ny).symm j
    match i with
    | ⟨0, _⟩ => ((partRow p : ℕ) : ℤ) + 1
    | ⟨1, _⟩ => ((partCol p : ℕ) : ℤ) + 1
    | ⟨2, _⟩ => ((partComp p : ℕ) : ℤ) + 1

theorem rowColCompMatrix_def (Nx Ny : ℕ) :
    rowColCompMatrix Nx Ny =
      Matrix.of fun i j =>
        let p := (partIndexEquiv Nx Ny).symm j
        match i with
        | ⟨0, _⟩ => ((partRow p : ℕ) : ℤ) + 1
        | ⟨1, _⟩ => ((partCol p : ℕ) : ℤ) + 1
        | ⟨2, _⟩ => ((partComp p : ℕ) : ℤ) + 1 :=
  rfl

@[simp]
theorem rowColCompMatrix_row (Nx Ny : ℕ) (j : Fin (totalParts Nx Ny)) :
    rowColCompMatrix Nx Ny 0 j = ((partRow ((partIndexEquiv Nx Ny).symm j) : ℕ) : ℤ) + 1 :=
  rfl

@[simp]
theorem rowColCompMatrix_col (Nx Ny : ℕ) (j : Fin (totalParts Nx Ny)) :
    rowColCompMatrix Nx Ny 1 j = ((partCol ((partIndexEquiv Nx Ny).symm j) : ℕ) : ℤ) + 1 :=
  rfl

@[simp]
theorem rowColCompMatrix_comp (Nx Ny : ℕ) (j : Fin (totalParts Nx Ny)) :
    rowColCompMatrix Nx Ny 2 j = ((partComp ((partIndexEquiv Nx Ny).symm j) : ℕ) : ℤ) + 1 :=
  rfl

/-- Distinct parts have distinct columns in the row/column/component matrix $M$. -/
theorem rowColCompMatrix_col_injective (Nx Ny : ℕ) :
    Function.Injective (fun j i => rowColCompMatrix Nx Ny i j) := by
  intro j₁ j₂ hcol
  have h0 : rowColCompMatrix Nx Ny 0 j₁ = rowColCompMatrix Nx Ny 0 j₂ := congrFun hcol 0
  have h1 : rowColCompMatrix Nx Ny 1 j₁ = rowColCompMatrix Nx Ny 1 j₂ := congrFun hcol 1
  simp only [rowColCompMatrix_row, rowColCompMatrix_col] at h0 h1
  have hrow : partRow ((partIndexEquiv Nx Ny).symm j₁) =
      partRow ((partIndexEquiv Nx Ny).symm j₂) := by
    ext
    omega
  have hcol' : partCol ((partIndexEquiv Nx Ny).symm j₁) =
      partCol ((partIndexEquiv Nx Ny).symm j₂) := by
    ext
    omega
  have hgrid : partGridEquiv Nx Ny ((partIndexEquiv Nx Ny).symm j₁) =
      partGridEquiv Nx Ny ((partIndexEquiv Nx Ny).symm j₂) :=
    Prod.ext hcol' hrow
  exact (partIndexEquiv Nx Ny).symm.injective ((partGridEquiv Nx Ny).injective hgrid)

/-! ### Part Indexing Order Theorem -/

private def compBlockStart (Nx Ny : ℕ) : Fin 9 → ℕ
  | ⟨0, _⟩ => Nx * Ny + 2 * Ny + 2 * Nx + 2
  | ⟨1, _⟩ => Nx * Ny
  | ⟨2, _⟩ => Nx * Ny + 2 * Ny + 2 * Nx
  | ⟨3, _⟩ => Nx * Ny + 2 * Ny + Nx
  | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => Nx * Ny + 2 * Ny
  | ⟨6, _⟩ => Nx * Ny + 2 * Ny + 2 * Nx + 3
  | ⟨7, _⟩ => Nx * Ny + Ny
  | ⟨8, _⟩ => Nx * Ny + 2 * Ny + 2 * Nx + 1

private def compBlockSize (Nx Ny : ℕ) : Fin 9 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => Ny
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => Nx
  | ⟨4, _⟩ => Nx * Ny
  | ⟨5, _⟩ => Nx
  | ⟨6, _⟩ => 1
  | ⟨7, _⟩ => Ny
  | ⟨8, _⟩ => 1

private def partLocalOffset {Nx Ny : ℕ} : ArrayPartBlock Nx Ny → ℕ
  | .elem r c => r.val * Nx + c.val
  | .left r => r.val
  | .right r => r.val
  | .top c => c.val
  | .bottom c => c.val
  | .topLeft => 0
  | .topRight => 0
  | .bottomLeft => 0
  | .bottomRight => 0

private lemma partIndex_eq_blockStart_add {Nx Ny : ℕ} (p : ArrayPartBlock Nx Ny) :
    (partIndexEquiv Nx Ny p).val = compBlockStart Nx Ny (partComp p) + partLocalOffset p := by
  cases p <;> simp [compBlockStart, partLocalOffset]

private lemma partLocalOffset_lt_blockSize {Nx Ny : ℕ} (p : ArrayPartBlock Nx Ny) :
    partLocalOffset p < compBlockSize Nx Ny (partComp p) := by
  cases p with
  | elem r c => exact elem_index_lt_mul r c
  | left r => exact r.isLt
  | right r => exact r.isLt
  | top c => exact c.isLt
  | bottom c => exact c.isLt
  | topLeft => exact Nat.zero_lt_one
  | topRight => exact Nat.zero_lt_one
  | bottomLeft => exact Nat.zero_lt_one
  | bottomRight => exact Nat.zero_lt_one

private lemma compBlockStart_add_size_le (Nx Ny : ℕ) {c₁ c₂ : Fin 9}
    (h : componentOrder.symm c₁ < componentOrder.symm c₂) :
    compBlockStart Nx Ny c₁ + compBlockSize Nx Ny c₁ ≤ compBlockStart Nx Ny c₂ := by
  fin_cases c₁ <;> fin_cases c₂ <;> simp_all [compBlockStart, compBlockSize] <;> omega

private lemma elem_val_lt_iff {Nx Ny : ℕ} (r₁ r₂ : Fin Ny) (c₁ c₂ : Fin Nx) :
    r₁.val * Nx + c₁.val < r₂.val * Nx + c₂.val ↔
      r₁.val < r₂.val ∨ (r₁.val = r₂.val ∧ c₁.val < c₂.val) := by
  rcases lt_trichotomy r₁.val r₂.val with hr | hr | hr
  · have hmul : (r₁.val + 1) * Nx ≤ r₂.val * Nx :=
      Nat.mul_le_mul_right Nx (Nat.succ_le_of_lt hr)
    rw [Nat.succ_mul] at hmul
    have hc₁ : c₁.val < Nx := c₁.isLt
    constructor <;> intro _ <;> omega
  · rw [hr]
    omega
  · have hmul : (r₂.val + 1) * Nx ≤ r₁.val * Nx :=
      Nat.mul_le_mul_right Nx (Nat.succ_le_of_lt hr)
    rw [Nat.succ_mul] at hmul
    have hc₂ : c₂.val < Nx := c₂.isLt
    constructor <;> intro h <;> omega

private lemma partIndex_lt_iff_of_partComp_eq {Nx Ny : ℕ} {p q : ArrayPartBlock Nx Ny}
    (hcomp : partComp p = partComp q) :
    partIndexEquiv Nx Ny p < partIndexEquiv Nx Ny q ↔
      partRow p < partRow q ∨ (partRow p = partRow q ∧ partCol p < partCol q) := by
  cases p <;> cases q <;> simp only [partComp] at hcomp
  all_goals first
    | exact absurd hcomp (by decide)
    | (simp only [Fin.lt_def, Fin.ext_iff, partIndexEquiv_elem, partIndexEquiv_left,
          partIndexEquiv_right, partIndexEquiv_top, partIndexEquiv_bottom, partRow, partCol,
          Nat.add_lt_add_iff_left, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff,
          lt_self_iff_false, true_and, and_false, false_or, or_false]
       first | done | exact elem_val_lt_iff _ _ _ _)

/-- Characterization of the part indexing order: part `p` precedes part `q` if and only if
either `p`'s component precedes `q`'s component in `componentOrder`, or both parts belong to
the same component and `p` precedes `q` in bottom-to-top, left-to-right grid order. -/
theorem partIndexEquiv_lt_iff {Nx Ny : ℕ} (p q : ArrayPartBlock Nx Ny) :
    partIndexEquiv Nx Ny p < partIndexEquiv Nx Ny q ↔
      componentOrder.symm (partComp p) < componentOrder.symm (partComp q) ∨
        (partComp p = partComp q ∧
          (partRow p < partRow q ∨ (partRow p = partRow q ∧ partCol p < partCol q))) := by
  rcases lt_trichotomy (componentOrder.symm (partComp p)) (componentOrder.symm (partComp q)) with
    hlt | heq | hgt
  · have hbound : compBlockStart Nx Ny (partComp p) + compBlockSize Nx Ny (partComp p) ≤
        compBlockStart Nx Ny (partComp q) :=
      compBlockStart_add_size_le Nx Ny hlt
    have hp : (partIndexEquiv Nx Ny p).val <
        compBlockStart Nx Ny (partComp p) + compBlockSize Nx Ny (partComp p) := by
      rw [partIndex_eq_blockStart_add]
      exact Nat.add_lt_add_left (partLocalOffset_lt_blockSize p) _
    have hq : compBlockStart Nx Ny (partComp q) ≤ (partIndexEquiv Nx Ny q).val := by
      rw [partIndex_eq_blockStart_add]
      exact Nat.le_add_right _ _
    have hidx : partIndexEquiv Nx Ny p < partIndexEquiv Nx Ny q := by
      rw [Fin.lt_def]
      omega
    simp [hidx, hlt]
  · have hcomp : partComp p = partComp q := componentOrder.symm.injective heq
    simp [hcomp, partIndex_lt_iff_of_partComp_eq hcomp]
  · have hbound : compBlockStart Nx Ny (partComp q) + compBlockSize Nx Ny (partComp q) ≤
        compBlockStart Nx Ny (partComp p) :=
      compBlockStart_add_size_le Nx Ny hgt
    have hq : (partIndexEquiv Nx Ny q).val <
        compBlockStart Nx Ny (partComp q) + compBlockSize Nx Ny (partComp q) := by
      rw [partIndex_eq_blockStart_add]
      exact Nat.add_lt_add_left (partLocalOffset_lt_blockSize q) _
    have hp : compBlockStart Nx Ny (partComp p) ≤ (partIndexEquiv Nx Ny p).val := by
      rw [partIndex_eq_blockStart_add]
      exact Nat.le_add_right _ _
    have hnot : ¬ (partIndexEquiv Nx Ny p < partIndexEquiv Nx Ny q) := by
      rw [Fin.lt_def]
      omega
    have hcomp_ne : partComp p ≠ partComp q := fun h => by simp [h] at hgt
    have hnot_lt : ¬ (componentOrder.symm (partComp p) < componentOrder.symm (partComp q)) :=
      lt_asymm hgt
    simp [hnot, hcomp_ne, hnot_lt]

/-! ### Spatial Offset Matrix $R_{\mathrm{offset}}$ and Translation Invariance -/

/-- Three-dimensional spatial offset vector `((partCol p : ℝ) * dx, (partRow p : ℝ) * dy, 0)`
of a structured array part. -/
@[expose]
noncomputable def partOffset (dx dy : ℝ) {Nx Ny : ℕ} (p : ArrayPartBlock Nx Ny) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[((partCol p : ℕ) : ℝ) * dx, ((partRow p : ℕ) : ℝ) * dy, 0]

theorem partOffset_def (dx dy : ℝ) {Nx Ny : ℕ} (p : ArrayPartBlock Nx Ny) :
    partOffset dx dy p = !₂[((partCol p : ℕ) : ℝ) * dx, ((partRow p : ℕ) : ℝ) * dy, 0] :=
  rfl

@[simp]
theorem partOffset_zero (dx dy : ℝ) {Nx Ny : ℕ} (p : ArrayPartBlock Nx Ny) :
    partOffset dx dy p 0 = ((partCol p : ℕ) : ℝ) * dx :=
  rfl

@[simp]
theorem partOffset_one (dx dy : ℝ) {Nx Ny : ℕ} (p : ArrayPartBlock Nx Ny) :
    partOffset dx dy p 1 = ((partRow p : ℕ) : ℝ) * dy :=
  rfl

@[simp]
theorem partOffset_two (dx dy : ℝ) {Nx Ny : ℕ} (p : ArrayPartBlock Nx Ny) :
    partOffset dx dy p 2 = 0 :=
  rfl

/-- The $3 \times P_N$ real spatial offset matrix $R_{\mathrm{offset}}$ whose `j`-th column is
`partOffset dx dy ((partIndexEquiv Nx Ny).symm j)`. -/
@[expose]
noncomputable def offsetMatrix (dx dy : ℝ) (Nx Ny : ℕ) :
    Matrix (Fin 3) (Fin (totalParts Nx Ny)) ℝ :=
  Matrix.of fun i j => partOffset dx dy ((partIndexEquiv Nx Ny).symm j) i

theorem offsetMatrix_def (dx dy : ℝ) (Nx Ny : ℕ) :
    offsetMatrix dx dy Nx Ny =
      Matrix.of fun i j => partOffset dx dy ((partIndexEquiv Nx Ny).symm j) i :=
  rfl

@[simp]
theorem offsetMatrix_apply (dx dy : ℝ) (Nx Ny : ℕ) (i : Fin 3) (j : Fin (totalParts Nx Ny)) :
    offsetMatrix dx dy Nx Ny i j = partOffset dx dy ((partIndexEquiv Nx Ny).symm j) i :=
  rfl

/-- Translation invariance of pairwise spatial offset vectors: two pairs of parts with the same
integer column and row displacements have identical relative offset vectors in
`EuclideanSpace ℝ (Fin 3)`. -/
theorem partOffset_sub_eq_of_gridDiff_eq (dx dy : ℝ) {Nx Ny : ℕ}
    {p₁ q₁ p₂ q₂ : ArrayPartBlock Nx Ny}
    (hcol : ((partCol p₁ : ℕ) : ℤ) - ((partCol q₁ : ℕ) : ℤ) =
      ((partCol p₂ : ℕ) : ℤ) - ((partCol q₂ : ℕ) : ℤ))
    (hrow : ((partRow p₁ : ℕ) : ℤ) - ((partRow q₁ : ℕ) : ℤ) =
      ((partRow p₂ : ℕ) : ℤ) - ((partRow q₂ : ℕ) : ℤ)) :
    partOffset dx dy p₁ - partOffset dx dy q₁ =
      partOffset dx dy p₂ - partOffset dx dy q₂ := by
  have hcolR : ((partCol p₁ : ℕ) : ℝ) - ((partCol q₁ : ℕ) : ℝ) =
      ((partCol p₂ : ℕ) : ℝ) - ((partCol q₂ : ℕ) : ℝ) := by
    have hcast := congrArg (Int.cast (R := ℝ)) hcol
    push_cast at hcast
    exact hcast
  have hrowR : ((partRow p₁ : ℕ) : ℝ) - ((partRow q₁ : ℕ) : ℝ) =
      ((partRow p₂ : ℕ) : ℝ) - ((partRow q₂ : ℕ) : ℝ) := by
    have hcast := congrArg (Int.cast (R := ℝ)) hrow
    push_cast at hcast
    exact hcast
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.sub_apply, partOffset_zero]
    calc
      ((partCol p₁ : ℕ) : ℝ) * dx - ((partCol q₁ : ℕ) : ℝ) * dx
        = (((partCol p₁ : ℕ) : ℝ) - ((partCol q₁ : ℕ) : ℝ)) * dx := by ring
      _ = (((partCol p₂ : ℕ) : ℝ) - ((partCol q₂ : ℕ) : ℝ)) * dx := by rw [hcolR]
      _ = ((partCol p₂ : ℕ) : ℝ) * dx - ((partCol q₂ : ℕ) : ℝ) * dx := by ring
  · simp only [Fin.mk_one, Fin.isValue, PiLp.sub_apply, partOffset_one]
    calc
      ((partRow p₁ : ℕ) : ℝ) * dy - ((partRow q₁ : ℕ) : ℝ) * dy
        = (((partRow p₁ : ℕ) : ℝ) - ((partRow q₁ : ℕ) : ℝ)) * dy := by ring
      _ = (((partRow p₂ : ℕ) : ℝ) - ((partRow q₂ : ℕ) : ℝ)) * dy := by rw [hrowR]
      _ = ((partRow p₂ : ℕ) : ℝ) * dy - ((partRow q₂ : ℕ) : ℝ) * dy := by ring
  · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.sub_apply, partOffset_two, sub_self]

/-- Column difference invariance in $R_{\mathrm{offset}}$ under equal row and column shifts in
$M$. -/
theorem offsetMatrix_col_sub_eq (dx dy : ℝ) (Nx Ny : ℕ)
    {j₁ k₁ j₂ k₂ : Fin (totalParts Nx Ny)}
    (hrow : rowColCompMatrix Nx Ny 0 j₁ - rowColCompMatrix Nx Ny 0 k₁ =
      rowColCompMatrix Nx Ny 0 j₂ - rowColCompMatrix Nx Ny 0 k₂)
    (hcol : rowColCompMatrix Nx Ny 1 j₁ - rowColCompMatrix Nx Ny 1 k₁ =
      rowColCompMatrix Nx Ny 1 j₂ - rowColCompMatrix Nx Ny 1 k₂)
    (i : Fin 3) :
    offsetMatrix dx dy Nx Ny i j₁ - offsetMatrix dx dy Nx Ny i k₁ =
      offsetMatrix dx dy Nx Ny i j₂ - offsetMatrix dx dy Nx Ny i k₂ := by
  simp only [rowColCompMatrix_row, rowColCompMatrix_col] at hrow hcol
  have hsub := partOffset_sub_eq_of_gridDiff_eq dx dy
    (p₁ := (partIndexEquiv Nx Ny).symm j₁) (q₁ := (partIndexEquiv Nx Ny).symm k₁)
    (p₂ := (partIndexEquiv Nx Ny).symm j₂) (q₂ := (partIndexEquiv Nx Ny).symm k₂)
    (by omega) (by omega)
  exact congrFun (congrArg WithLp.ofLp hsub) i

/-! ### Shared-Triangle Side Activity Table $\mathcal{T}^{\mathrm{Shared}}$ -/

/-- The six boundary or corner shared-triangle side positions for an array component:
left (`0`), right (`1`), top (`2`), bottom (`3`), south-east corner (`4`), and north-west
corner (`5`). -/
abbrev SharedSide : Type := Fin 6

namespace SharedSide

/-- Left shared-triangle side (column `0`). -/
abbrev left : SharedSide := 0

/-- Right shared-triangle side (column `1`). -/
abbrev right : SharedSide := 1

/-- Top shared-triangle side (column `2`). -/
abbrev top : SharedSide := 2

/-- Bottom shared-triangle side (column `3`). -/
abbrev bottom : SharedSide := 3

/-- South-east corner shared-triangle site (column `4`). -/
abbrev southCorner : SharedSide := 4

/-- North-west corner shared-triangle site (column `5`). -/
abbrev northCorner : SharedSide := 5

end SharedSide

/-- The $9 \times 6$ Boolean activity table of $\mathcal{T}^{\mathrm{Shared}}$, recording which
boundary/corner shared-triangle subsets are present on each of the nine array components. -/
@[expose]
def sharedSideActive : Fin 9 → SharedSide → Bool :=
  ![ ![false, true, true, false, false, false],
     ![false, true, true, true, true, false],
     ![false, true, false, true, true, false],
     ![true, true, true, false, false, true],
     ![true, true, true, true, true, true],
     ![true, true, false, true, true, false],
     ![true, false, true, false, false, true],
     ![true, false, true, true, false, true],
     ![true, false, false, true, false, false] ]

theorem sharedSideActive_def :
    sharedSideActive =
      ![ ![false, true, true, false, false, false],
         ![false, true, true, true, true, false],
         ![false, true, false, true, true, false],
         ![true, true, true, false, false, true],
         ![true, true, true, true, true, true],
         ![true, true, false, true, true, false],
         ![true, false, true, false, false, true],
         ![true, false, true, true, false, true],
         ![true, false, false, true, false, false] ] :=
  rfl

@[simp]
theorem sharedSideActive_left_iff (c : Fin 9) :
    sharedSideActive c SharedSide.left = true ↔ (templateGridEquiv c).1.val ≠ 0 := by
  fin_cases c <;> decide

@[simp]
theorem sharedSideActive_right_iff (c : Fin 9) :
    sharedSideActive c SharedSide.right = true ↔ (templateGridEquiv c).1.val ≠ 2 := by
  fin_cases c <;> decide

@[simp]
theorem sharedSideActive_top_iff (c : Fin 9) :
    sharedSideActive c SharedSide.top = true ↔ (templateGridEquiv c).2.val ≠ 2 := by
  fin_cases c <;> decide

@[simp]
theorem sharedSideActive_bottom_iff (c : Fin 9) :
    sharedSideActive c SharedSide.bottom = true ↔ (templateGridEquiv c).2.val ≠ 0 := by
  fin_cases c <;> decide

theorem sharedSideActive_southCorner_iff (c : Fin 9) :
    sharedSideActive c SharedSide.southCorner = true ↔
      (templateGridEquiv c).1.val ≠ 2 ∧ (templateGridEquiv c).2.val ≠ 0 := by
  fin_cases c <;> decide

theorem sharedSideActive_northCorner_iff (c : Fin 9) :
    sharedSideActive c SharedSide.northCorner = true ↔
      (templateGridEquiv c).1.val ≠ 0 ∧ (templateGridEquiv c).2.val ≠ 2 := by
  fin_cases c <;> decide

theorem partComp_sharedSideActive_left {Nx Ny : ℕ} (p : ArrayPartBlock Nx Ny) :
    sharedSideActive (partComp p) SharedSide.left = true ↔ (partCol p).val ≠ 0 := by
  cases p <;> simp

theorem partComp_sharedSideActive_right {Nx Ny : ℕ} (p : ArrayPartBlock Nx Ny) :
    sharedSideActive (partComp p) SharedSide.right = true ↔ (partCol p).val ≠ Nx + 1 := by
  cases p <;> simp <;> omega

theorem partComp_sharedSideActive_top {Nx Ny : ℕ} (p : ArrayPartBlock Nx Ny) :
    sharedSideActive (partComp p) SharedSide.top = true ↔ (partRow p).val ≠ Ny + 1 := by
  cases p <;> simp <;> omega

theorem partComp_sharedSideActive_bottom {Nx Ny : ℕ} (p : ArrayPartBlock Nx Ny) :
    sharedSideActive (partComp p) SharedSide.bottom = true ↔ (partRow p).val ≠ 0 := by
  cases p <;> simp

theorem partComp_sharedSideActive_southCorner {Nx Ny : ℕ} (p : ArrayPartBlock Nx Ny) :
    sharedSideActive (partComp p) SharedSide.southCorner = true ↔
      (partCol p).val ≠ Nx + 1 ∧ (partRow p).val ≠ 0 := by
  cases p <;> simp [sharedSideActive_southCorner_iff] <;> omega

theorem partComp_sharedSideActive_northCorner {Nx Ny : ℕ} (p : ArrayPartBlock Nx Ny) :
    sharedSideActive (partComp p) SharedSide.northCorner = true ↔
      (partCol p).val ≠ 0 ∧ (partRow p).val ≠ Ny + 1 := by
  cases p <;> simp [sharedSideActive_northCorner_iff] <;> omega

/-- The three relative grid adjacency scenarios between two parts `p` and `q` that can share
triangles: horizontal (`(Δcol, Δrow) = (1, 0)`), vertical (`(0, -1)`), and north-west diagonal
(`(1, -1)`). -/
inductive AdjacentScenario : Type
  | horizontal
  | vertical
  | nwDiagonal
  deriving DecidableEq, Repr

namespace AdjacentScenario

/-- Integer `(Δcol, Δrow)` displacement from part `p` to part `q` for each scenario. -/
@[expose]
def gridOffset : AdjacentScenario → ℤ × ℤ
  | .horizontal => (1, 0)
  | .vertical => (0, -1)
  | .nwDiagonal => (1, -1)

theorem gridOffset_def :
    gridOffset = fun
      | .horizontal => (1, 0)
      | .vertical => (0, -1)
      | .nwDiagonal => (1, -1) :=
  rfl

/-- Pair `(sideP, sideQ)` of shared-triangle side selectors in $\mathcal{T}^{\mathrm{Shared}}$
for parts `p` and `q` in each scenario. -/
@[expose]
def sharedSides : AdjacentScenario → SharedSide × SharedSide
  | .horizontal => (SharedSide.right, SharedSide.left)
  | .vertical => (SharedSide.bottom, SharedSide.top)
  | .nwDiagonal => (SharedSide.southCorner, SharedSide.northCorner)

theorem sharedSides_def :
    sharedSides = fun
      | .horizontal => (SharedSide.right, SharedSide.left)
      | .vertical => (SharedSide.bottom, SharedSide.top)
      | .nwDiagonal => (SharedSide.southCorner, SharedSide.northCorner) :=
  rfl

/-- Predicate asserting that parts `p` and `q` realize adjacency scenario `s`. -/
@[expose]
def Matches {Nx Ny : ℕ} (s : AdjacentScenario) (p q : ArrayPartBlock Nx Ny) : Prop :=
  ((partCol q : ℕ) : ℤ) - ((partCol p : ℕ) : ℤ) = s.gridOffset.1 ∧
    ((partRow q : ℕ) : ℤ) - ((partRow p : ℕ) : ℤ) = s.gridOffset.2

theorem matches_def {Nx Ny : ℕ} (s : AdjacentScenario) (p q : ArrayPartBlock Nx Ny) :
    s.Matches p q ↔
      ((partCol q : ℕ) : ℤ) - ((partCol p : ℕ) : ℤ) = s.gridOffset.1 ∧
        ((partRow q : ℕ) : ℤ) - ((partRow p : ℕ) : ℤ) = s.gridOffset.2 :=
  Iff.rfl

theorem matches_horizontal_iff {Nx Ny : ℕ} (p q : ArrayPartBlock Nx Ny) :
    AdjacentScenario.horizontal.Matches p q ↔
      ((partCol q : ℕ) : ℤ) = ((partCol p : ℕ) : ℤ) + 1 ∧ partRow q = partRow p := by
  simp only [Matches, gridOffset, Fin.ext_iff]
  omega

theorem matches_vertical_iff {Nx Ny : ℕ} (p q : ArrayPartBlock Nx Ny) :
    AdjacentScenario.vertical.Matches p q ↔
      partCol q = partCol p ∧ ((partRow q : ℕ) : ℤ) + 1 = ((partRow p : ℕ) : ℤ) := by
  simp only [Matches, gridOffset, Fin.ext_iff]
  omega

theorem matches_nwDiagonal_iff {Nx Ny : ℕ} (p q : ArrayPartBlock Nx Ny) :
    AdjacentScenario.nwDiagonal.Matches p q ↔
      ((partCol q : ℕ) : ℤ) = ((partCol p : ℕ) : ℤ) + 1 ∧
        ((partRow q : ℕ) : ℤ) + 1 = ((partRow p : ℕ) : ℤ) := by
  simp only [Matches, gridOffset]
  omega

end AdjacentScenario

/-- Shared-triangle scenario selection for horizontal adjacency: if `q` lies immediately to the
right of `p`, then `p`'s right side and `q`'s left side are active in
$\mathcal{T}^{\mathrm{Shared}}$. -/
theorem sharedSideActive_horizontal {Nx Ny : ℕ} {p q : ArrayPartBlock Nx Ny}
    (hcol : ((partCol q : ℕ) : ℤ) = ((partCol p : ℕ) : ℤ) + 1)
    (_hrow : partRow q = partRow p) :
    sharedSideActive (partComp p) SharedSide.right = true ∧
      sharedSideActive (partComp q) SharedSide.left = true := by
  have hp : (partCol p).val < Nx + 2 := (partCol p).isLt
  have hq : (partCol q).val < Nx + 2 := (partCol q).isLt
  rw [partComp_sharedSideActive_right, partComp_sharedSideActive_left]
  omega

/-- Shared-triangle scenario selection for vertical adjacency: if `q` lies immediately below
`p`, then `p`'s bottom side and `q`'s top side are active in
$\mathcal{T}^{\mathrm{Shared}}$. -/
theorem sharedSideActive_vertical {Nx Ny : ℕ} {p q : ArrayPartBlock Nx Ny}
    (_hcol : partCol q = partCol p)
    (hrow : ((partRow q : ℕ) : ℤ) + 1 = ((partRow p : ℕ) : ℤ)) :
    sharedSideActive (partComp p) SharedSide.bottom = true ∧
      sharedSideActive (partComp q) SharedSide.top = true := by
  have hp : (partRow p).val < Ny + 2 := (partRow p).isLt
  have hq : (partRow q).val < Ny + 2 := (partRow q).isLt
  rw [partComp_sharedSideActive_bottom, partComp_sharedSideActive_top]
  omega

/-- Shared-triangle scenario selection for north-west diagonal adjacency: if `q` lies
immediately to the south-east of `p`, then `p`'s south-east corner and `q`'s north-west corner
are active in $\mathcal{T}^{\mathrm{Shared}}$. -/
theorem sharedSideActive_nwDiagonal {Nx Ny : ℕ} {p q : ArrayPartBlock Nx Ny}
    (hcol : ((partCol q : ℕ) : ℤ) = ((partCol p : ℕ) : ℤ) + 1)
    (hrow : ((partRow q : ℕ) : ℤ) + 1 = ((partRow p : ℕ) : ℤ)) :
    sharedSideActive (partComp p) SharedSide.southCorner = true ∧
      sharedSideActive (partComp q) SharedSide.northCorner = true := by
  have hcp : (partCol p).val < Nx + 2 := (partCol p).isLt
  have hcq : (partCol q).val < Nx + 2 := (partCol q).isLt
  have hrp : (partRow p).val < Ny + 2 := (partRow p).isLt
  have hrq : (partRow q).val < Ny + 2 := (partRow q).isLt
  rw [partComp_sharedSideActive_southCorner, partComp_sharedSideActive_northCorner]
  omega

/-- Unified shared-triangle scenario selection theorem: whenever two parts `p` and `q` match
any of the three adjacency scenarios `s`, both selected entries of $\mathcal{T}^{\mathrm{Shared}}$
are active. -/
theorem sharedSideActive_of_adjacentScenario {Nx Ny : ℕ} (s : AdjacentScenario)
    {p q : ArrayPartBlock Nx Ny} (h : s.Matches p q) :
    sharedSideActive (partComp p) s.sharedSides.1 = true ∧
      sharedSideActive (partComp q) s.sharedSides.2 = true := by
  cases s with
  | horizontal =>
      rw [AdjacentScenario.matches_horizontal_iff] at h
      exact sharedSideActive_horizontal h.1 h.2
  | vertical =>
      rw [AdjacentScenario.matches_vertical_iff] at h
      exact sharedSideActive_vertical h.1 h.2
  | nwDiagonal =>
      rw [AdjacentScenario.matches_nwDiagonal_iff] at h
      exact sharedSideActive_nwDiagonal h.1 h.2

/-- Periodic internal-border interface matching across horizontally adjacent parts: if `q` lies
immediately to the right of `p` (`col(q) = col(p) + 1`, `row(q) = row(p)`), then any boundary
point `rRight` on `p`'s right border (`x = dx`) matches `rLeft = rRight - !₂[dx, 0, 0]` on `q`'s
left border (`x = 0`, preserving `y` and `z` coordinates) in global array space. -/
theorem periodicBorder_match_horizontal (dx dy : ℝ) {Nx Ny : ℕ}
    {p q : ArrayPartBlock Nx Ny}
    (hcol : ((partCol q : ℕ) : ℤ) = ((partCol p : ℕ) : ℤ) + 1)
    (hrow : partRow q = partRow p)
    (rRight rLeft : EuclideanSpace ℝ (Fin 3))
    (hxR : rRight 0 = dx) (hxL : rLeft 0 = 0)
    (hy : rLeft 1 = rRight 1) (hz : rLeft 2 = rRight 2) :
    partOffset dx dy p + rRight = partOffset dx dy q + rLeft := by
  have hcolR : ((partCol q : ℕ) : ℝ) = ((partCol p : ℕ) : ℝ) + 1 := by
    have h := congrArg (Int.cast (R := ℝ)) hcol
    push_cast at h
    exact h
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, partOffset_zero, hxR, hxL, hcolR]
    ring
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, partOffset_one, hrow, hy]
  · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.add_apply, partOffset_two, hz]

/-- Periodic internal-border interface matching across vertically adjacent parts: if `q` lies
immediately below `p` (`col(q) = col(p)`, `row(q) + 1 = row(p)`), then any boundary point
`rBottom` on `p`'s bottom border (`y = 0`) matches `rTop = rBottom + !₂[0, dy, 0]` on `q`'s top
border (`y = dy`, preserving `x` and `z` coordinates) in global array space. -/
theorem periodicBorder_match_vertical (dx dy : ℝ) {Nx Ny : ℕ}
    {p q : ArrayPartBlock Nx Ny}
    (hcol : partCol q = partCol p)
    (hrow : ((partRow q : ℕ) : ℤ) + 1 = ((partRow p : ℕ) : ℤ))
    (rBottom rTop : EuclideanSpace ℝ (Fin 3))
    (hyB : rBottom 1 = 0) (hyT : rTop 1 = dy)
    (hx : rTop 0 = rBottom 0) (hz : rTop 2 = rBottom 2) :
    partOffset dx dy p + rBottom = partOffset dx dy q + rTop := by
  have hrowR : ((partRow q : ℕ) : ℝ) + 1 = ((partRow p : ℕ) : ℝ) := by
    have h := congrArg (Int.cast (R := ℝ)) hrow
    push_cast at h
    exact h
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, partOffset_zero, hcol, hx]
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, partOffset_one, hyB, hyT, ← hrowR]
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.add_apply, partOffset_two, hz]

/-! ### Benchmark Verification on a $4 \times 6$ Array -/

/-- One-based part index in `{1, ..., P_N}` of a structured array part. -/
@[expose]
def partIndex1 {Nx Ny : ℕ} (p : ArrayPartBlock Nx Ny) : ℕ :=
  (partIndexEquiv Nx Ny p).val + 1

theorem partIndex1_def {Nx Ny : ℕ} (p : ArrayPartBlock Nx Ny) :
    partIndex1 p = (partIndexEquiv Nx Ny p).val + 1 :=
  rfl

/-- Exact part count and 1-based part indexing benchmark for a $4 \times 6$ array (`P_N = 48`). -/
theorem benchmark_4x6_parts :
    totalParts 4 6 = 48 ∧
      partIndex1 (ArrayPartBlock.elem (Nx := 4) (Ny := 6) 0 0) = 1 ∧
      partIndex1 (ArrayPartBlock.elem (Nx := 4) (Ny := 6) 5 3) = 24 ∧
      partIndex1 (ArrayPartBlock.left (Nx := 4) (Ny := 6) 0) = 25 ∧
      partIndex1 (ArrayPartBlock.left (Nx := 4) (Ny := 6) 5) = 30 ∧
      partIndex1 (ArrayPartBlock.right (Nx := 4) (Ny := 6) 0) = 31 ∧
      partIndex1 (ArrayPartBlock.right (Nx := 4) (Ny := 6) 5) = 36 ∧
      partIndex1 (ArrayPartBlock.top (Nx := 4) (Ny := 6) 0) = 37 ∧
      partIndex1 (ArrayPartBlock.top (Nx := 4) (Ny := 6) 3) = 40 ∧
      partIndex1 (ArrayPartBlock.bottom (Nx := 4) (Ny := 6) 0) = 41 ∧
      partIndex1 (ArrayPartBlock.bottom (Nx := 4) (Ny := 6) 3) = 44 ∧
      partIndex1 (ArrayPartBlock.topLeft (Nx := 4) (Ny := 6)) = 45 ∧
      partIndex1 (ArrayPartBlock.topRight (Nx := 4) (Ny := 6)) = 46 ∧
      partIndex1 (ArrayPartBlock.bottomLeft (Nx := 4) (Ny := 6)) = 47 ∧
      partIndex1 (ArrayPartBlock.bottomRight (Nx := 4) (Ny := 6)) = 48 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Translation invariance verification on the $4 \times 6$ array for part pairs `(1, 6)` vs
`(2, 7)` and `(25, 5)` vs `(27, 13)`. -/
theorem benchmark_4x6_translation_pairs (dx dy : ℝ) :
    partOffset dx dy (ArrayPartBlock.elem (Nx := 4) (Ny := 6) 1 1) -
        partOffset dx dy (ArrayPartBlock.elem (Nx := 4) (Ny := 6) 0 0) =
      partOffset dx dy (ArrayPartBlock.elem (Nx := 4) (Ny := 6) 1 2) -
        partOffset dx dy (ArrayPartBlock.elem (Nx := 4) (Ny := 6) 0 1) ∧
    partOffset dx dy (ArrayPartBlock.elem (Nx := 4) (Ny := 6) 1 0) -
        partOffset dx dy (ArrayPartBlock.left (Nx := 4) (Ny := 6) 0) =
      partOffset dx dy (ArrayPartBlock.elem (Nx := 4) (Ny := 6) 3 0) -
        partOffset dx dy (ArrayPartBlock.left (Nx := 4) (Ny := 6) 2) := by
  constructor <;> apply partOffset_sub_eq_of_gridDiff_eq <;> decide

end Papers.arxiv_2506_04710
