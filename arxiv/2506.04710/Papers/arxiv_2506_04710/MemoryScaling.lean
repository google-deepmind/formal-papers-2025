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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Papers.arxiv_2506_04710.ArrayGeometry

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Memory Allocation and Complexity Scaling for Nine-Component Arrays

This module formalizes the submatrix block counts, exact scalar entry memory formulas,
symmetric margin/corner specializations, full vs. semi-sparse vs. sparse storage comparisons, and
asymptotic $\mathcal{O}(N_x N_y)$ memory scaling for finite $N_x \times N_y$ electrically
connected arrays under standard Lean axioms.

## Main declarations

- `submatrixCountA`, `memA`, `memB`, `memC`, and `memTotal`: exact unique submatrix count for
  block $A$ and scalar entry memory counts for blocks $A$, $B$, $C$, and total sparse storage,
  together with block-sum decompositions (`submatrixCountA_eq_sum`, `submatrixCountA_eq_prod_add`,
  `memB_eq_sum_blocks`, `memC_eq_sum_blocks`) and exact integer identities.
- `symmEdgeCounts` and `memTotal_symmEdgeCounts`: specialization to uniform element (`eE`),
  margin (`em`), and corner (`ec`) edge counts.
- `instFintypeArrayPartBlock`, `totalArrayEdges`, `memFull`, and `memSemiSparse`: total edge
  count across all $P_N$ array parts (`totalArrayEdges_eq_sum`), full and semi-sparse storage
  counts, ordering inequalities `memTotal_le_memSemiSparse`, `memSemiSparse_le_memFull`, and
  `memTotal_le_memFull`, and strict savings `memTotal_lt_memFull`.
- `memTotal_symmEdgeCounts_le`, `memTotal_linear_bound`, and `memTotal_isBigO`: explicit
  $\mathcal{O}(N_x N_y e_E^2)$ polynomial upper bound, general linear bound in $N_x N_y$, and
  `Asymptotics.IsBigO` scaling along `Filter.atTop` on `ℕ × ℕ`.
- `benchmark_4x6_memory`: exact memory formulas evaluated on the $4 \times 6$ array benchmark.

## Source correspondence

- **Section II.C** (Multilevel Toeplitz Impedance Matrix Representation): submatrix count
  $N_x N_y + (N_x - 1)(N_y - 1)$ for $A$, symmetric margin/corner specialization
  $MEM(N_x, N_y)$, and $\mathcal{O}(N_x N_y e_E^2)$ scaling.
- **Section III.D** (Scaling of the Algorithm): comparison of Full, Semi-sparse, and Sparse
  impedance matrix representations and $\mathcal{O}(N_x N_y)$ scaling.
- **Appendix A** (Memory Allocation for the Nine Components Representation): exact formulas
  $MEM_A(N_x, N_y)$, $MEM_B(N_x, N_y)$, $MEM_C(N_x, N_y)$, and $MEM(N_x, N_y)$.
-/

public section

namespace Papers.arxiv_2506_04710

private lemma nat_le_mul_left (Nx Ny : ℕ) (hNy : 1 ≤ Ny) : Nx ≤ Nx * Ny := by
  simpa using Nat.mul_le_mul_left Nx hNy

private lemma nat_le_mul_right (Nx Ny : ℕ) (hNx : 1 ≤ Nx) : Ny ≤ Nx * Ny := by
  simpa using Nat.mul_le_mul_right Ny hNx

private lemma nat_sub_guards {Nx Ny : ℕ} (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) :
    Nx ≤ 2 * Nx * Ny ∧ Ny ≤ 2 * Nx * Ny ∧ Nx + Ny ≤ 2 * Nx * Ny ∧
      1 ≤ 2 * Nx ∧ 1 ≤ 2 * Ny := by
  have h1 : Nx ≤ Nx * Ny := nat_le_mul_left Nx Ny hNy
  have h2 : Ny ≤ Nx * Ny := nat_le_mul_right Nx Ny hNx
  have hmul : 2 * Nx * Ny = 2 * (Nx * Ny) := Nat.mul_assoc 2 Nx Ny
  omega

/-! ### Exact Submatrix Counts and Entry Memory for Blocks $A$, $B$, and $C$ -/

/-- Number of unique submatrices stored in the two-level symmetric block-Toeplitz matrix $A$ for
an $N_x \times N_y$ array: $2 N_x N_y - N_x - N_y + 1$. -/
@[expose]
def submatrixCountA (Nx Ny : ℕ) : ℕ :=
  2 * Nx * Ny - Nx - Ny + 1

theorem submatrixCountA_def (Nx Ny : ℕ) :
    submatrixCountA Nx Ny = 2 * Nx * Ny - Nx - Ny + 1 :=
  rfl

/-- Exact integer identity for `submatrixCountA` when `1 ≤ Nx` and `1 ≤ Ny`. -/
theorem submatrixCountA_int (Nx Ny : ℕ) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) :
    (submatrixCountA Nx Ny : ℤ) = 2 * (Nx : ℤ) * Ny - Nx - Ny + 1 := by
  obtain ⟨h1, _, h12, _, _⟩ := nat_sub_guards hNx hNy
  have h2 : Ny ≤ 2 * Nx * Ny - Nx := by omega
  rw [submatrixCountA_def]
  zify [h1, h2]

/-- Decomposition of `submatrixCountA` into the first column of $A_0^{[1]}$ ($N_x$ blocks) plus
the first column and first row of $A_1^{[1]}, \dots, A_{N_y - 1}^{[1]}$ ($2 N_x - 1$ blocks
each). -/
theorem submatrixCountA_eq_sum (Nx Ny : ℕ) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) :
    submatrixCountA Nx Ny = Nx + (Ny - 1) * (2 * Nx - 1) := by
  apply Nat.cast_injective (R := ℤ)
  rw [submatrixCountA_int Nx Ny hNx hNy]
  have hNx2 : 1 ≤ 2 * Nx := by omega
  zify [hNx, hNy, hNx2]
  ring

/-- Alternative factorization `N_x * N_y + (N_x - 1) * (N_y - 1)` of `submatrixCountA`. -/
theorem submatrixCountA_eq_prod_add (Nx Ny : ℕ) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) :
    submatrixCountA Nx Ny = Nx * Ny + (Nx - 1) * (Ny - 1) := by
  apply Nat.cast_injective (R := ℤ)
  rw [submatrixCountA_int Nx Ny hNx hNy]
  zify [hNx, hNy]
  ring

/-- Number of scalar matrix entries stored for block $A$ when component 5 has `e5` edge
elements: `(2 * Nx * Ny - Nx - Ny + 1) * e5 ^ 2`. -/
@[expose]
def memA (Nx Ny e5 : ℕ) : ℕ :=
  submatrixCountA Nx Ny * e5 ^ 2

theorem memA_def (Nx Ny e5 : ℕ) :
    memA Nx Ny e5 = submatrixCountA Nx Ny * e5 ^ 2 :=
  rfl

/-- Exact integer identity for `memA` when `1 ≤ Nx` and `1 ≤ Ny`. -/
theorem memA_int (Nx Ny e5 : ℕ) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) :
    (memA Nx Ny e5 : ℤ) = (2 * (Nx : ℤ) * Ny - Nx - Ny + 1) * (e5 : ℤ) ^ 2 := by
  rw [memA_def, Nat.cast_mul, Nat.cast_pow, submatrixCountA_int Nx Ny hNx hNy]

/-- Block-column/row decomposition of `memA` for `1 ≤ Nx` and `1 ≤ Ny`. -/
theorem memA_eq_sum (Nx Ny e5 : ℕ) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) :
    memA Nx Ny e5 = Nx * e5 ^ 2 + (Ny - 1) * (2 * Nx - 1) * e5 ^ 2 := by
  rw [memA_def, submatrixCountA_eq_sum Nx Ny hNx hNy, Nat.add_mul]

/-- Product-plus-remainder form of `memA` for `1 ≤ Nx` and `1 ≤ Ny`. -/
theorem memA_eq_prod_add (Nx Ny e5 : ℕ) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) :
    memA Nx Ny e5 = (Nx * Ny + (Nx - 1) * (Ny - 1)) * e5 ^ 2 := by
  rw [memA_def, submatrixCountA_eq_prod_add Nx Ny hNx hNy]

/-- Stored scalar entries in block $B_1$ (left margin component 2 vs. center component 5). -/
@[expose]
def memB1 (Nx Ny : ℕ) (e : Fin 9 → ℕ) : ℕ :=
  (2 * Ny - 1) * Nx * e comp5 * e comp2

theorem memB1_def (Nx Ny : ℕ) (e : Fin 9 → ℕ) :
    memB1 Nx Ny e = (2 * Ny - 1) * Nx * e comp5 * e comp2 :=
  rfl

/-- Stored scalar entries in block $B_2$ (right margin component 8 vs. center component 5). -/
@[expose]
def memB2 (Nx Ny : ℕ) (e : Fin 9 → ℕ) : ℕ :=
  (2 * Ny - 1) * Nx * e comp5 * e comp8

theorem memB2_def (Nx Ny : ℕ) (e : Fin 9 → ℕ) :
    memB2 Nx Ny e = (2 * Ny - 1) * Nx * e comp5 * e comp8 :=
  rfl

/-- Stored scalar entries in block $B_3$ (top margin component 6 vs. center component 5). -/
@[expose]
def memB3 (Nx Ny : ℕ) (e : Fin 9 → ℕ) : ℕ :=
  Ny * (2 * Nx - 1) * e comp5 * e comp6

theorem memB3_def (Nx Ny : ℕ) (e : Fin 9 → ℕ) :
    memB3 Nx Ny e = Ny * (2 * Nx - 1) * e comp5 * e comp6 :=
  rfl

/-- Stored scalar entries in block $B_4$ (bottom margin component 4 vs. center component 5). -/
@[expose]
def memB4 (Nx Ny : ℕ) (e : Fin 9 → ℕ) : ℕ :=
  Ny * (2 * Nx - 1) * e comp5 * e comp4

theorem memB4_def (Nx Ny : ℕ) (e : Fin 9 → ℕ) :
    memB4 Nx Ny e = Ny * (2 * Nx - 1) * e comp5 * e comp4 :=
  rfl

/-- Stored scalar entries in block $B_5$ (top-left corner component 3 vs. center component 5). -/
@[expose]
def memB5 (Nx Ny : ℕ) (e : Fin 9 → ℕ) : ℕ :=
  Nx * Ny * e comp5 * e comp3

theorem memB5_def (Nx Ny : ℕ) (e : Fin 9 → ℕ) :
    memB5 Nx Ny e = Nx * Ny * e comp5 * e comp3 :=
  rfl

/-- Stored scalar entries in block $B_6$ (top-right corner component 9 vs. center component 5). -/
@[expose]
def memB6 (Nx Ny : ℕ) (e : Fin 9 → ℕ) : ℕ :=
  Nx * Ny * e comp5 * e comp9

theorem memB6_def (Nx Ny : ℕ) (e : Fin 9 → ℕ) :
    memB6 Nx Ny e = Nx * Ny * e comp5 * e comp9 :=
  rfl

/-- Stored scalar entries in block $B_7$ (bottom-left corner component 1 vs. center component 5). -/
@[expose]
def memB7 (Nx Ny : ℕ) (e : Fin 9 → ℕ) : ℕ :=
  Nx * Ny * e comp5 * e comp1

theorem memB7_def (Nx Ny : ℕ) (e : Fin 9 → ℕ) :
    memB7 Nx Ny e = Nx * Ny * e comp5 * e comp1 :=
  rfl

/-- Stored scalar entries in block $B_8$ (bottom-right corner component 7 vs. center
component 5). -/
@[expose]
def memB8 (Nx Ny : ℕ) (e : Fin 9 → ℕ) : ℕ :=
  Nx * Ny * e comp5 * e comp7

theorem memB8_def (Nx Ny : ℕ) (e : Fin 9 → ℕ) :
    memB8 Nx Ny e = Nx * Ny * e comp5 * e comp7 :=
  rfl

/-- Number of scalar matrix entries stored for the margin-to-element interaction block $B$
given component edge counts `e : Fin 9 → ℕ`. -/
@[expose]
def memB (Nx Ny : ℕ) (e : Fin 9 → ℕ) : ℕ :=
  (2 * Nx * Ny - Nx) * e comp5 * (e comp2 + e comp8) +
    (2 * Nx * Ny - Ny) * e comp5 * (e comp6 + e comp4) +
    Nx * Ny * e comp5 * (e comp3 + e comp9 + e comp1 + e comp7)

theorem memB_def (Nx Ny : ℕ) (e : Fin 9 → ℕ) :
    memB Nx Ny e =
      (2 * Nx * Ny - Nx) * e comp5 * (e comp2 + e comp8) +
        (2 * Nx * Ny - Ny) * e comp5 * (e comp6 + e comp4) +
        Nx * Ny * e comp5 * (e comp3 + e comp9 + e comp1 + e comp7) :=
  rfl

/-- Exact integer identity for `memB` when `1 ≤ Nx` and `1 ≤ Ny`. -/
theorem memB_int (Nx Ny : ℕ) (e : Fin 9 → ℕ) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) :
    (memB Nx Ny e : ℤ) =
      (2 * (Nx : ℤ) * Ny - Nx) * e comp5 * (e comp2 + e comp8) +
        (2 * (Nx : ℤ) * Ny - Ny) * e comp5 * (e comp6 + e comp4) +
        Nx * Ny * e comp5 * (e comp3 + e comp9 + e comp1 + e comp7) := by
  obtain ⟨h1, h2, _, _, _⟩ := nat_sub_guards hNx hNy
  rw [memB_def]
  zify [h1, h2]

/-- Factored block-Toeplitz form of `memB` separating $B_1 \cup B_2$, $B_3 \cup B_4$, and
$B_5 \cup \dots \cup B_8$. -/
theorem memB_eq_blocks (Nx Ny : ℕ) (e : Fin 9 → ℕ) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) :
    memB Nx Ny e =
      (2 * Ny - 1) * Nx * e comp5 * (e comp2 + e comp8) +
        Ny * (2 * Nx - 1) * e comp5 * (e comp6 + e comp4) +
        Nx * Ny * e comp5 * (e comp3 + e comp9 + e comp1 + e comp7) := by
  apply Nat.cast_injective (R := ℤ)
  rw [memB_int Nx Ny e hNx hNy]
  obtain ⟨_, _, _, hNx2, hNy2⟩ := nat_sub_guards hNx hNy
  zify [hNx2, hNy2]
  ring

/-- Equality between `memB` and the sum of stored scalar entries across blocks $B_1, \dots, B_8$. -/
theorem memB_eq_sum_blocks (Nx Ny : ℕ) (e : Fin 9 → ℕ) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) :
    memB Nx Ny e =
      memB1 Nx Ny e + memB2 Nx Ny e + memB3 Nx Ny e + memB4 Nx Ny e +
        memB5 Nx Ny e + memB6 Nx Ny e + memB7 Nx Ny e + memB8 Nx Ny e := by
  rw [memB_eq_blocks Nx Ny e hNx hNy, memB1_def, memB2_def, memB3_def, memB4_def,
    memB5_def, memB6_def, memB7_def, memB8_def]
  ring

/-- Stored scalar entries in symmetric Toeplitz block $C_{11}$ (left margin self-interaction). -/
@[expose]
def memC11 (Ny : ℕ) (e : Fin 9 → ℕ) : ℕ :=
  Ny * e comp2 ^ 2

theorem memC11_def (Ny : ℕ) (e : Fin 9 → ℕ) : memC11 Ny e = Ny * e comp2 ^ 2 := rfl

/-- Stored scalar entries in Toeplitz block $C_{21}$ (right margin vs. left margin). -/
@[expose]
def memC21 (Ny : ℕ) (e : Fin 9 → ℕ) : ℕ :=
  (2 * Ny - 1) * e comp8 * e comp2

theorem memC21_def (Ny : ℕ) (e : Fin 9 → ℕ) :
    memC21 Ny e = (2 * Ny - 1) * e comp8 * e comp2 :=
  rfl

/-- Stored scalar entries in symmetric Toeplitz block $C_{22}$ (right margin self-interaction). -/
@[expose]
def memC22 (Ny : ℕ) (e : Fin 9 → ℕ) : ℕ :=
  Ny * e comp8 ^ 2

theorem memC22_def (Ny : ℕ) (e : Fin 9 → ℕ) : memC22 Ny e = Ny * e comp8 ^ 2 := rfl

/-- Stored scalar entries in full block $C_{31}$ (top margin vs. left margin). -/
@[expose]
def memC31 (Nx Ny : ℕ) (e : Fin 9 → ℕ) : ℕ :=
  Nx * Ny * e comp6 * e comp2

theorem memC31_def (Nx Ny : ℕ) (e : Fin 9 → ℕ) :
    memC31 Nx Ny e = Nx * Ny * e comp6 * e comp2 :=
  rfl

/-- Stored scalar entries in full block $C_{32}$ (top margin vs. right margin). -/
@[expose]
def memC32 (Nx Ny : ℕ) (e : Fin 9 → ℕ) : ℕ :=
  Nx * Ny * e comp6 * e comp8

theorem memC32_def (Nx Ny : ℕ) (e : Fin 9 → ℕ) :
    memC32 Nx Ny e = Nx * Ny * e comp6 * e comp8 :=
  rfl

/-- Stored scalar entries in full block $C_{41}$ (bottom margin vs. left margin). -/
@[expose]
def memC41 (Nx Ny : ℕ) (e : Fin 9 → ℕ) : ℕ :=
  Nx * Ny * e comp4 * e comp2

theorem memC41_def (Nx Ny : ℕ) (e : Fin 9 → ℕ) :
    memC41 Nx Ny e = Nx * Ny * e comp4 * e comp2 :=
  rfl

/-- Stored scalar entries in full block $C_{42}$ (bottom margin vs. right margin). -/
@[expose]
def memC42 (Nx Ny : ℕ) (e : Fin 9 → ℕ) : ℕ :=
  Nx * Ny * e comp4 * e comp8

theorem memC42_def (Nx Ny : ℕ) (e : Fin 9 → ℕ) :
    memC42 Nx Ny e = Nx * Ny * e comp4 * e comp8 :=
  rfl

/-- Stored scalar entries in symmetric Toeplitz block $C_{33}$ (top margin self-interaction). -/
@[expose]
def memC33 (Nx : ℕ) (e : Fin 9 → ℕ) : ℕ :=
  Nx * e comp6 ^ 2

theorem memC33_def (Nx : ℕ) (e : Fin 9 → ℕ) : memC33 Nx e = Nx * e comp6 ^ 2 := rfl

/-- Stored scalar entries in Toeplitz block $C_{43}$ (bottom margin vs. top margin). -/
@[expose]
def memC43 (Nx : ℕ) (e : Fin 9 → ℕ) : ℕ :=
  (2 * Nx - 1) * e comp4 * e comp6

theorem memC43_def (Nx : ℕ) (e : Fin 9 → ℕ) :
    memC43 Nx e = (2 * Nx - 1) * e comp4 * e comp6 :=
  rfl

/-- Stored scalar entries in symmetric Toeplitz block $C_{44}$ (bottom margin self-interaction). -/
@[expose]
def memC44 (Nx : ℕ) (e : Fin 9 → ℕ) : ℕ :=
  Nx * e comp4 ^ 2

theorem memC44_def (Nx : ℕ) (e : Fin 9 → ℕ) : memC44 Nx e = Nx * e comp4 ^ 2 := rfl

/-- Stored scalar entries in full block $C_{51}$ (four corners vs. left margin). -/
@[expose]
def memC51 (Ny : ℕ) (e : Fin 9 → ℕ) : ℕ :=
  Ny * (e comp3 + e comp9 + e comp1 + e comp7) * e comp2

theorem memC51_def (Ny : ℕ) (e : Fin 9 → ℕ) :
    memC51 Ny e = Ny * (e comp3 + e comp9 + e comp1 + e comp7) * e comp2 :=
  rfl

/-- Stored scalar entries in full block $C_{52}$ (four corners vs. right margin). -/
@[expose]
def memC52 (Ny : ℕ) (e : Fin 9 → ℕ) : ℕ :=
  Ny * (e comp3 + e comp9 + e comp1 + e comp7) * e comp8

theorem memC52_def (Ny : ℕ) (e : Fin 9 → ℕ) :
    memC52 Ny e = Ny * (e comp3 + e comp9 + e comp1 + e comp7) * e comp8 :=
  rfl

/-- Stored scalar entries in full block $C_{53}$ (four corners vs. top margin). -/
@[expose]
def memC53 (Nx : ℕ) (e : Fin 9 → ℕ) : ℕ :=
  Nx * (e comp3 + e comp9 + e comp1 + e comp7) * e comp6

theorem memC53_def (Nx : ℕ) (e : Fin 9 → ℕ) :
    memC53 Nx e = Nx * (e comp3 + e comp9 + e comp1 + e comp7) * e comp6 :=
  rfl

/-- Stored scalar entries in full block $C_{54}$ (four corners vs. bottom margin). -/
@[expose]
def memC54 (Nx : ℕ) (e : Fin 9 → ℕ) : ℕ :=
  Nx * (e comp3 + e comp9 + e comp1 + e comp7) * e comp4

theorem memC54_def (Nx : ℕ) (e : Fin 9 → ℕ) :
    memC54 Nx e = Nx * (e comp3 + e comp9 + e comp1 + e comp7) * e comp4 :=
  rfl

/-- Stored scalar entries in the lower-triangular block part of $C_{55}$ (corner-to-corner
interactions across components `3, 9, 1, 7`). -/
@[expose]
def memC55Lower (e : Fin 9 → ℕ) : ℕ :=
  e comp7 ^ 2 + e comp3 * (e comp3 + e comp9 + e comp1 + e comp7) +
    e comp9 * (e comp9 + e comp1 + e comp7) + e comp1 * (e comp1 + e comp7)

theorem memC55Lower_def (e : Fin 9 → ℕ) :
    memC55Lower e =
      e comp7 ^ 2 + e comp3 * (e comp3 + e comp9 + e comp1 + e comp7) +
        e comp9 * (e comp9 + e comp1 + e comp7) + e comp1 * (e comp1 + e comp7) :=
  rfl

/-- Expansion of `memC55Lower` into all 10 lower-triangular corner-pair blocks. -/
theorem memC55Lower_eq_sum (e : Fin 9 → ℕ) :
    memC55Lower e =
      e comp3 ^ 2 + e comp9 * e comp3 + e comp1 * e comp3 + e comp7 * e comp3 +
        e comp9 ^ 2 + e comp1 * e comp9 + e comp7 * e comp9 +
        e comp1 ^ 2 + e comp7 * e comp1 + e comp7 ^ 2 := by
  rw [memC55Lower_def]
  ring

/-- Number of scalar matrix entries stored for the margin-to-margin interaction block $C$
given component edge counts `e : Fin 9 → ℕ`. -/
@[expose]
def memC (Nx Ny : ℕ) (e : Fin 9 → ℕ) : ℕ :=
  Nx * Ny * (e comp2 + e comp8) * (e comp4 + e comp6) +
    Ny * (e comp2 ^ 2 + e comp8 ^ 2) +
    Nx * (e comp6 ^ 2 + e comp4 ^ 2) +
    (2 * Ny - 1) * e comp2 * e comp8 +
    (2 * Nx - 1) * e comp6 * e comp4 +
    (Nx * (e comp6 + e comp4) + Ny * (e comp2 + e comp8)) *
      (e comp3 + e comp9 + e comp1 + e comp7) +
    e comp7 ^ 2 +
    e comp3 * (e comp3 + e comp9 + e comp1 + e comp7) +
    e comp9 * (e comp9 + e comp1 + e comp7) +
    e comp1 * (e comp1 + e comp7)

theorem memC_def (Nx Ny : ℕ) (e : Fin 9 → ℕ) :
    memC Nx Ny e =
      Nx * Ny * (e comp2 + e comp8) * (e comp4 + e comp6) +
        Ny * (e comp2 ^ 2 + e comp8 ^ 2) +
        Nx * (e comp6 ^ 2 + e comp4 ^ 2) +
        (2 * Ny - 1) * e comp2 * e comp8 +
        (2 * Nx - 1) * e comp6 * e comp4 +
        (Nx * (e comp6 + e comp4) + Ny * (e comp2 + e comp8)) *
          (e comp3 + e comp9 + e comp1 + e comp7) +
        e comp7 ^ 2 +
        e comp3 * (e comp3 + e comp9 + e comp1 + e comp7) +
        e comp9 * (e comp9 + e comp1 + e comp7) +
        e comp1 * (e comp1 + e comp7) :=
  rfl

/-- Exact integer identity for `memC` when `1 ≤ Nx` and `1 ≤ Ny`. -/
theorem memC_int (Nx Ny : ℕ) (e : Fin 9 → ℕ) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) :
    (memC Nx Ny e : ℤ) =
      (Nx : ℤ) * Ny * (e comp2 + e comp8) * (e comp4 + e comp6) +
        Ny * (e comp2 ^ 2 + e comp8 ^ 2) +
        Nx * (e comp6 ^ 2 + e comp4 ^ 2) +
        (2 * Ny - 1) * e comp2 * e comp8 +
        (2 * Nx - 1) * e comp6 * e comp4 +
        (Nx * (e comp6 + e comp4) + Ny * (e comp2 + e comp8)) *
          (e comp3 + e comp9 + e comp1 + e comp7) +
        e comp7 ^ 2 +
        e comp3 * (e comp3 + e comp9 + e comp1 + e comp7) +
        e comp9 * (e comp9 + e comp1 + e comp7) +
        e comp1 * (e comp1 + e comp7) := by
  obtain ⟨_, _, _, hNx2, hNy2⟩ := nat_sub_guards hNx hNy
  rw [memC_def]
  zify [hNx2, hNy2]

/-- Equality between `memC` and the sum of stored scalar entries across all lower-triangular
blocks $C_{11}, \dots, C_{55}$ of $C$. -/
theorem memC_eq_sum_blocks (Nx Ny : ℕ) (e : Fin 9 → ℕ) :
    memC Nx Ny e =
      memC11 Ny e + memC21 Ny e + memC22 Ny e +
        memC31 Nx Ny e + memC32 Nx Ny e + memC41 Nx Ny e + memC42 Nx Ny e +
        memC33 Nx e + memC43 Nx e + memC44 Nx e +
        memC51 Ny e + memC52 Ny e + memC53 Nx e + memC54 Nx e +
        memC55Lower e := by
  rw [memC_def, memC11_def, memC21_def, memC22_def, memC31_def, memC32_def, memC41_def,
    memC42_def, memC33_def, memC43_def, memC44_def, memC51_def, memC52_def, memC53_def,
    memC54_def, memC55Lower_def]
  ring

/-- Total number of scalar entries allocated in the sparse nine-component impedance matrix
representation: `memTotal Nx Ny e = memA Nx Ny (e comp5) + memB Nx Ny e + memC Nx Ny e`. -/
@[expose]
def memTotal (Nx Ny : ℕ) (e : Fin 9 → ℕ) : ℕ :=
  memA Nx Ny (e comp5) + memB Nx Ny e + memC Nx Ny e

theorem memTotal_def (Nx Ny : ℕ) (e : Fin 9 → ℕ) :
    memTotal Nx Ny e = memA Nx Ny (e comp5) + memB Nx Ny e + memC Nx Ny e :=
  rfl

/-- Exact integer identity for `memTotal` when `1 ≤ Nx` and `1 ≤ Ny`. -/
theorem memTotal_int (Nx Ny : ℕ) (e : Fin 9 → ℕ) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) :
    (memTotal Nx Ny e : ℤ) =
      (2 * (Nx : ℤ) * Ny - Nx - Ny + 1) * (e comp5 : ℤ) ^ 2 +
        ((2 * (Nx : ℤ) * Ny - Nx) * e comp5 * (e comp2 + e comp8) +
          (2 * (Nx : ℤ) * Ny - Ny) * e comp5 * (e comp6 + e comp4) +
          Nx * Ny * e comp5 * (e comp3 + e comp9 + e comp1 + e comp7)) +
        ((Nx : ℤ) * Ny * (e comp2 + e comp8) * (e comp4 + e comp6) +
          Ny * (e comp2 ^ 2 + e comp8 ^ 2) +
          Nx * (e comp6 ^ 2 + e comp4 ^ 2) +
          (2 * Ny - 1) * e comp2 * e comp8 +
          (2 * Nx - 1) * e comp6 * e comp4 +
          (Nx * (e comp6 + e comp4) + Ny * (e comp2 + e comp8)) *
            (e comp3 + e comp9 + e comp1 + e comp7) +
          e comp7 ^ 2 +
          e comp3 * (e comp3 + e comp9 + e comp1 + e comp7) +
          e comp9 * (e comp9 + e comp1 + e comp7) +
          e comp1 * (e comp1 + e comp7)) := by
  rw [memTotal_def, Nat.cast_add, Nat.cast_add, memA_int Nx Ny (e comp5) hNx hNy,
    memB_int Nx Ny e hNx hNy, memC_int Nx Ny e hNx hNy]

/-! ### Symmetric Margin and Corner Edge Specialization -/

/-- Symmetric edge count assignment mapping the center element (`comp5`) to `eE`, the four margin
strips (`comp2, comp8, comp6, comp4`) to `em`, and the four margin corners
(`comp3, comp9, comp1, comp7`) to `ec`. -/
@[expose]
def symmEdgeCounts (eE em ec : ℕ) : Fin 9 → ℕ :=
  ![ec, em, ec, em, eE, em, ec, em, ec]

theorem symmEdgeCounts_def (eE em ec : ℕ) :
    symmEdgeCounts eE em ec = ![ec, em, ec, em, eE, em, ec, em, ec] :=
  rfl

@[simp, grind =]
theorem symmEdgeCounts_comp1 (eE em ec : ℕ) : symmEdgeCounts eE em ec comp1 = ec := rfl

@[simp, grind =]
theorem symmEdgeCounts_comp2 (eE em ec : ℕ) : symmEdgeCounts eE em ec comp2 = em := rfl

@[simp, grind =]
theorem symmEdgeCounts_comp3 (eE em ec : ℕ) : symmEdgeCounts eE em ec comp3 = ec := rfl

@[simp, grind =]
theorem symmEdgeCounts_comp4 (eE em ec : ℕ) : symmEdgeCounts eE em ec comp4 = em := rfl

@[simp, grind =]
theorem symmEdgeCounts_comp5 (eE em ec : ℕ) : symmEdgeCounts eE em ec comp5 = eE := rfl

@[simp, grind =]
theorem symmEdgeCounts_comp6 (eE em ec : ℕ) : symmEdgeCounts eE em ec comp6 = em := rfl

@[simp, grind =]
theorem symmEdgeCounts_comp7 (eE em ec : ℕ) : symmEdgeCounts eE em ec comp7 = ec := rfl

@[simp, grind =]
theorem symmEdgeCounts_comp8 (eE em ec : ℕ) : symmEdgeCounts eE em ec comp8 = em := rfl

@[simp, grind =]
theorem symmEdgeCounts_comp9 (eE em ec : ℕ) : symmEdgeCounts eE em ec comp9 = ec := rfl

/-- Exact integer polynomial identity for `memTotal` under symmetric edge counts
`(eE, em, ec)` when `1 ≤ Nx` and `1 ≤ Ny`. -/
theorem memTotal_symmEdgeCounts_int (Nx Ny eE em ec : ℕ) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) :
    (memTotal Nx Ny (symmEdgeCounts eE em ec) : ℤ) =
      (2 * (Nx : ℤ) * Ny - Nx - Ny + 1) * (eE : ℤ) ^ 2 +
        (8 * (Nx : ℤ) * Ny - 2 * Nx - 2 * Ny) * eE * em +
        4 * (Nx : ℤ) * Ny * eE * ec +
        (4 * (Nx : ℤ) * Ny + 4 * Nx + 4 * Ny - 2) * (em : ℤ) ^ 2 +
        8 * ((Nx : ℤ) + Ny) * em * ec +
        10 * (ec : ℤ) ^ 2 := by
  rw [memTotal_int Nx Ny (symmEdgeCounts eE em ec) hNx hNy]
  simp only [symmEdgeCounts_comp1, symmEdgeCounts_comp2, symmEdgeCounts_comp3,
    symmEdgeCounts_comp4, symmEdgeCounts_comp5, symmEdgeCounts_comp6, symmEdgeCounts_comp7,
    symmEdgeCounts_comp8, symmEdgeCounts_comp9]
  ring

/-- Exact real polynomial identity for `memTotal` under symmetric edge counts `(eE, em, ec)`
when `1 ≤ Nx` and `1 ≤ Ny`. -/
theorem memTotal_symmEdgeCounts_real (Nx Ny eE em ec : ℕ) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) :
    (memTotal Nx Ny (symmEdgeCounts eE em ec) : ℝ) =
      (2 * (Nx : ℝ) * Ny - Nx - Ny + 1) * (eE : ℝ) ^ 2 +
        (8 * (Nx : ℝ) * Ny - 2 * Nx - 2 * Ny) * eE * em +
        4 * (Nx : ℝ) * Ny * eE * ec +
        (4 * (Nx : ℝ) * Ny + 4 * Nx + 4 * Ny - 2) * (em : ℝ) ^ 2 +
        8 * ((Nx : ℝ) + Ny) * em * ec +
        10 * (ec : ℝ) ^ 2 := by
  have h := congrArg (Int.cast (R := ℝ)) (memTotal_symmEdgeCounts_int Nx Ny eE em ec hNx hNy)
  push_cast at h
  exact h

/-- Exact natural-number formula for `memTotal` under symmetric edge counts `(eE, em, ec)`
when `1 ≤ Nx` and `1 ≤ Ny`. -/
theorem memTotal_symmEdgeCounts (Nx Ny eE em ec : ℕ) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) :
    memTotal Nx Ny (symmEdgeCounts eE em ec) =
      (2 * Nx * Ny - Nx - Ny + 1) * eE ^ 2 +
        (8 * Nx * Ny - 2 * Nx - 2 * Ny) * eE * em +
        4 * Nx * Ny * eE * ec +
        (4 * Nx * Ny + 4 * Nx + 4 * Ny - 2) * em ^ 2 +
        8 * (Nx + Ny) * em * ec +
        10 * ec ^ 2 := by
  have h1 : Nx ≤ Nx * Ny := nat_le_mul_left Nx Ny hNy
  have h2 : Ny ≤ Nx * Ny := nat_le_mul_right Nx Ny hNx
  have hsubA1 : Nx ≤ 2 * Nx * Ny := by
    calc
      Nx ≤ Nx * Ny := h1
      _ ≤ 2 * (Nx * Ny) := Nat.le_mul_of_pos_left _ (by omega)
      _ = 2 * Nx * Ny := by ring
  have hsubA2 : Ny ≤ 2 * Nx * Ny - Nx := by
    have h12 : Nx + Ny ≤ 2 * Nx * Ny := by
      calc
        Nx + Ny ≤ Nx * Ny + Nx * Ny := Nat.add_le_add h1 h2
        _ = 2 * Nx * Ny := by ring
    omega
  have hsubB1 : 2 * Nx ≤ 8 * Nx * Ny := by
    calc
      2 * Nx ≤ 2 * (Nx * Ny) := by gcongr
      _ ≤ 8 * (Nx * Ny) := by gcongr; norm_num
      _ = 8 * Nx * Ny := by ring
  have hsubB2 : 2 * Ny ≤ 8 * Nx * Ny - 2 * Nx := by
    have h24 : 2 * Nx + 2 * Ny ≤ 8 * Nx * Ny := by
      calc
        2 * Nx + 2 * Ny ≤ 2 * (Nx * Ny) + 2 * (Nx * Ny) := by gcongr
        _ = 4 * (Nx * Ny) := by ring
        _ ≤ 8 * (Nx * Ny) := by gcongr; norm_num
        _ = 8 * Nx * Ny := by ring
    omega
  have hsubC : 2 ≤ 4 * Nx * Ny + 4 * Nx + 4 * Ny := by omega
  apply Nat.cast_injective (R := ℤ)
  rw [memTotal_symmEdgeCounts_int Nx Ny eE em ec hNx hNy]
  zify [hsubA1, hsubA2, hsubB1, hsubB2, hsubC]

/-! ### Full, Semi-Sparse, and Sparse Matrix Representations -/

private def arrayPartBlockSumEquiv (Nx Ny : ℕ) :
    ArrayPartBlock Nx Ny ≃
      (Fin Ny × Fin Nx) ⊕ (Fin Ny ⊕ Fin Ny) ⊕ (Fin Nx ⊕ Fin Nx) ⊕ Fin 4 where
  toFun
    | .elem r c => Sum.inl (r, c)
    | .left r => Sum.inr (Sum.inl (Sum.inl r))
    | .right r => Sum.inr (Sum.inl (Sum.inr r))
    | .top c => Sum.inr (Sum.inr (Sum.inl (Sum.inl c)))
    | .bottom c => Sum.inr (Sum.inr (Sum.inl (Sum.inr c)))
    | .topLeft => Sum.inr (Sum.inr (Sum.inr 0))
    | .topRight => Sum.inr (Sum.inr (Sum.inr 1))
    | .bottomLeft => Sum.inr (Sum.inr (Sum.inr 2))
    | .bottomRight => Sum.inr (Sum.inr (Sum.inr 3))
  invFun
    | Sum.inl (r, c) => .elem r c
    | Sum.inr (Sum.inl (Sum.inl r)) => .left r
    | Sum.inr (Sum.inl (Sum.inr r)) => .right r
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl c))) => .top c
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr c))) => .bottom c
    | Sum.inr (Sum.inr (Sum.inr ⟨0, _⟩)) => .topLeft
    | Sum.inr (Sum.inr (Sum.inr ⟨1, _⟩)) => .topRight
    | Sum.inr (Sum.inr (Sum.inr ⟨2, _⟩)) => .bottomLeft
    | Sum.inr (Sum.inr (Sum.inr ⟨3, _⟩)) => .bottomRight
  left_inv p := by cases p <;> rfl
  right_inv x := by
    rcases x with ⟨r, c⟩ | (r | r) | (c | c) | k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · fin_cases k <;> rfl

/-- Finite type instance on `ArrayPartBlock Nx Ny` induced by the nine-block partition. -/
@[no_expose]
instance instFintypeArrayPartBlock (Nx Ny : ℕ) : Fintype (ArrayPartBlock Nx Ny) :=
  Fintype.ofEquiv _ (arrayPartBlockSumEquiv Nx Ny).symm

/-- Total number of edge elements across the eight margin components of an $N_x \times N_y$
array. -/
@[expose]
def marginEdges (Nx Ny : ℕ) (e : Fin 9 → ℕ) : ℕ :=
  Ny * (e comp2 + e comp8) + Nx * (e comp6 + e comp4) +
    (e comp3 + e comp9 + e comp1 + e comp7)

theorem marginEdges_def (Nx Ny : ℕ) (e : Fin 9 → ℕ) :
    marginEdges Nx Ny e =
      Ny * (e comp2 + e comp8) + Nx * (e comp6 + e comp4) +
        (e comp3 + e comp9 + e comp1 + e comp7) :=
  rfl

/-- Total number of edge elements across all $P_N$ parts of an $N_x \times N_y$ array. -/
@[expose]
def totalArrayEdges (Nx Ny : ℕ) (e : Fin 9 → ℕ) : ℕ :=
  Nx * Ny * e comp5 + Ny * (e comp2 + e comp8) + Nx * (e comp6 + e comp4) +
    (e comp3 + e comp9 + e comp1 + e comp7)

theorem totalArrayEdges_def (Nx Ny : ℕ) (e : Fin 9 → ℕ) :
    totalArrayEdges Nx Ny e =
      Nx * Ny * e comp5 + Ny * (e comp2 + e comp8) + Nx * (e comp6 + e comp4) +
        (e comp3 + e comp9 + e comp1 + e comp7) :=
  rfl

/-- Decomposition of `totalArrayEdges` into interior array element edges plus margin edges. -/
theorem totalArrayEdges_eq_add_marginEdges (Nx Ny : ℕ) (e : Fin 9 → ℕ) :
    totalArrayEdges Nx Ny e = Nx * Ny * e comp5 + marginEdges Nx Ny e := by
  rw [totalArrayEdges_def, marginEdges_def]
  ring

/-- Equality between `totalArrayEdges` and the sum of component edge counts over all structured
array parts in `ArrayPartBlock Nx Ny`. -/
theorem totalArrayEdges_eq_sum (Nx Ny : ℕ) (e : Fin 9 → ℕ) :
    totalArrayEdges Nx Ny e = ∑ p : ArrayPartBlock Nx Ny, e (partComp p) := by
  calc
    totalArrayEdges Nx Ny e
      = (∑ _r : Fin Ny, ∑ _c : Fin Nx, e comp5) +
          ((∑ _r : Fin Ny, e comp2) + (∑ _r : Fin Ny, e comp8)) +
          (((∑ _c : Fin Nx, e comp6) + (∑ _c : Fin Nx, e comp4)) +
            (e comp3 + e comp9 + e comp1 + e comp7)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [totalArrayEdges_def]
        ring
    _ = ∑ x, e (partComp ((arrayPartBlockSumEquiv Nx Ny).symm x)) := by
        simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_four,
          arrayPartBlockSumEquiv, Equiv.coe_fn_symm_mk, partComp_elem, partComp_left,
          partComp_right, partComp_top, partComp_bottom, partComp_topLeft, partComp_topRight,
          partComp_bottomLeft, partComp_bottomRight]
        ring
    _ = ∑ p : ArrayPartBlock Nx Ny, e (partComp p) := by
        refine (Fintype.sum_equiv (arrayPartBlockSumEquiv Nx Ny) _
          (fun x => e (partComp ((arrayPartBlockSumEquiv Nx Ny).symm x))) fun p => ?_).symm
        rw [Equiv.symm_apply_apply]

/-- Scalar entry count for the complete (Full) $Z^{\mathrm{part}}$ matrix representation. -/
@[expose]
def memFull (Nx Ny : ℕ) (e : Fin 9 → ℕ) : ℕ :=
  totalArrayEdges Nx Ny e ^ 2

theorem memFull_def (Nx Ny : ℕ) (e : Fin 9 → ℕ) :
    memFull Nx Ny e = totalArrayEdges Nx Ny e ^ 2 :=
  rfl

/-- Equality between `memFull` and the sum of scalar entry counts `e (partComp p) * e (partComp q)`
over all pairs of structured array parts `(p, q)`. -/
theorem memFull_eq_sum_pairs (Nx Ny : ℕ) (e : Fin 9 → ℕ) :
    memFull Nx Ny e =
      ∑ p : ArrayPartBlock Nx Ny, ∑ q : ArrayPartBlock Nx Ny, e (partComp p) * e (partComp q) := by
  rw [memFull_def, totalArrayEdges_eq_sum, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]

/-- Scalar entry count for the Semi-sparse matrix representation: first-level block-Toeplitz
storage of $A$ together with complete matrices $B$ and $C$. -/
@[expose]
def memSemiSparse (Nx Ny : ℕ) (e : Fin 9 → ℕ) : ℕ :=
  Ny * (Nx * e comp5) ^ 2 +
    Nx * Ny * e comp5 *
      (Ny * (e comp2 + e comp8) + Nx * (e comp6 + e comp4) +
        (e comp3 + e comp9 + e comp1 + e comp7)) +
    (Ny * (e comp2 + e comp8) + Nx * (e comp6 + e comp4) +
      (e comp3 + e comp9 + e comp1 + e comp7)) ^ 2

theorem memSemiSparse_def (Nx Ny : ℕ) (e : Fin 9 → ℕ) :
    memSemiSparse Nx Ny e =
      Ny * (Nx * e comp5) ^ 2 +
        Nx * Ny * e comp5 *
          (Ny * (e comp2 + e comp8) + Nx * (e comp6 + e comp4) +
            (e comp3 + e comp9 + e comp1 + e comp7)) +
        (Ny * (e comp2 + e comp8) + Nx * (e comp6 + e comp4) +
          (e comp3 + e comp9 + e comp1 + e comp7)) ^ 2 :=
  rfl

/-- Compact form of `memSemiSparse` in terms of `marginEdges`. -/
theorem memSemiSparse_eq (Nx Ny : ℕ) (e : Fin 9 → ℕ) :
    memSemiSparse Nx Ny e =
      Ny * (Nx * e comp5) ^ 2 + Nx * Ny * e comp5 * marginEdges Nx Ny e +
        marginEdges Nx Ny e ^ 2 := by
  rw [memSemiSparse_def, marginEdges_def]

/-- Sparse storage uses at most as many entries as Semi-sparse storage for all `1 ≤ Nx, 1 ≤ Ny`. -/
theorem memTotal_le_memSemiSparse (Nx Ny : ℕ) (e : Fin 9 → ℕ) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) :
    memTotal Nx Ny e ≤ memSemiSparse Nx Ny e := by
  apply Int.ofNat_le.mp
  rw [memTotal_int Nx Ny e hNx hNy, memSemiSparse_def]
  push_cast
  set nx : ℤ := (Nx : ℤ)
  set ny : ℤ := (Ny : ℤ)
  set ax : ℤ := nx - 1
  set by_ : ℤ := ny - 1
  have hnx : 0 ≤ nx := Nat.cast_nonneg Nx
  have hny : 0 ≤ ny := Nat.cast_nonneg Ny
  have hax : 0 ≤ ax := by omega
  have hby : 0 ≤ by_ := by omega
  have hdiff :
      (ny * (nx * (e comp5 : ℤ)) ^ 2 +
        nx * ny * (e comp5 : ℤ) *
          (ny * ((e comp2 : ℤ) + e comp8) + nx * ((e comp6 : ℤ) + e comp4) +
            ((e comp3 : ℤ) + e comp9 + e comp1 + e comp7)) +
        (ny * ((e comp2 : ℤ) + e comp8) + nx * ((e comp6 : ℤ) + e comp4) +
          ((e comp3 : ℤ) + e comp9 + e comp1 + e comp7)) ^ 2) -
      ((2 * nx * ny - nx - ny + 1) * (e comp5 : ℤ) ^ 2 +
        ((2 * nx * ny - nx) * (e comp5 : ℤ) * ((e comp2 : ℤ) + e comp8) +
          (2 * nx * ny - ny) * (e comp5 : ℤ) * ((e comp6 : ℤ) + e comp4) +
          nx * ny * (e comp5 : ℤ) * ((e comp3 : ℤ) + e comp9 + e comp1 + e comp7)) +
        (nx * ny * ((e comp2 : ℤ) + e comp8) * ((e comp4 : ℤ) + e comp6) +
          ny * ((e comp2 : ℤ) ^ 2 + (e comp8 : ℤ) ^ 2) +
          nx * ((e comp6 : ℤ) ^ 2 + (e comp4 : ℤ) ^ 2) +
          (2 * ny - 1) * (e comp2 : ℤ) * e comp8 +
          (2 * nx - 1) * (e comp6 : ℤ) * e comp4 +
          (nx * ((e comp6 : ℤ) + e comp4) + ny * ((e comp2 : ℤ) + e comp8)) *
            ((e comp3 : ℤ) + e comp9 + e comp1 + e comp7) +
          (e comp7 : ℤ) ^ 2 +
          (e comp3 : ℤ) * ((e comp3 : ℤ) + e comp9 + e comp1 + e comp7) +
          (e comp9 : ℤ) * ((e comp9 : ℤ) + e comp1 + e comp7) +
          (e comp1 : ℤ) * ((e comp1 : ℤ) + e comp7))) =
      (ax ^ 2 * by_ + ax ^ 2 + ax) * (e comp5 : ℤ) ^ 2 +
        nx * by_ ^ 2 * (e comp5 : ℤ) * ((e comp2 : ℤ) + e comp8) +
        ny * ax ^ 2 * (e comp5 : ℤ) * ((e comp6 : ℤ) + e comp4) +
        ny * by_ * ((e comp2 : ℤ) ^ 2 + (e comp8 : ℤ) ^ 2) +
        (2 * ny * by_ + 1) * (e comp2 : ℤ) * e comp8 +
        nx * ax * ((e comp6 : ℤ) ^ 2 + (e comp4 : ℤ) ^ 2) +
        (2 * nx * ax + 1) * (e comp6 : ℤ) * e comp4 +
        nx * ny * ((e comp2 : ℤ) + e comp8) * ((e comp6 : ℤ) + e comp4) +
        (ny * ((e comp2 : ℤ) + e comp8) + nx * ((e comp6 : ℤ) + e comp4)) *
          ((e comp3 : ℤ) + e comp9 + e comp1 + e comp7) +
        ((e comp3 : ℤ) * e comp9 + (e comp3 : ℤ) * e comp1 + (e comp3 : ℤ) * e comp7 +
          (e comp9 : ℤ) * e comp1 + (e comp9 : ℤ) * e comp7 + (e comp1 : ℤ) * e comp7) := by
    simp only [ax, by_]
    ring
  have hnonneg :
      0 ≤ (ax ^ 2 * by_ + ax ^ 2 + ax) * (e comp5 : ℤ) ^ 2 +
        nx * by_ ^ 2 * (e comp5 : ℤ) * ((e comp2 : ℤ) + e comp8) +
        ny * ax ^ 2 * (e comp5 : ℤ) * ((e comp6 : ℤ) + e comp4) +
        ny * by_ * ((e comp2 : ℤ) ^ 2 + (e comp8 : ℤ) ^ 2) +
        (2 * ny * by_ + 1) * (e comp2 : ℤ) * e comp8 +
        nx * ax * ((e comp6 : ℤ) ^ 2 + (e comp4 : ℤ) ^ 2) +
        (2 * nx * ax + 1) * (e comp6 : ℤ) * e comp4 +
        nx * ny * ((e comp2 : ℤ) + e comp8) * ((e comp6 : ℤ) + e comp4) +
        (ny * ((e comp2 : ℤ) + e comp8) + nx * ((e comp6 : ℤ) + e comp4)) *
          ((e comp3 : ℤ) + e comp9 + e comp1 + e comp7) +
        ((e comp3 : ℤ) * e comp9 + (e comp3 : ℤ) * e comp1 + (e comp3 : ℤ) * e comp7 +
          (e comp9 : ℤ) * e comp1 + (e comp9 : ℤ) * e comp7 + (e comp1 : ℤ) * e comp7) := by
    positivity
  linarith

/-- Semi-sparse storage uses at most as many entries as Full storage for all `1 ≤ Nx, 1 ≤ Ny`. -/
theorem memSemiSparse_le_memFull (Nx Ny : ℕ) (e : Fin 9 → ℕ) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) :
    memSemiSparse Nx Ny e ≤ memFull Nx Ny e := by
  apply Int.ofNat_le.mp
  rw [memSemiSparse_eq, memFull_def, totalArrayEdges_eq_add_marginEdges]
  push_cast
  set nx : ℤ := (Nx : ℤ)
  set ny : ℤ := (Ny : ℤ)
  set by_ : ℤ := ny - 1
  have hnx : 0 ≤ nx := Nat.cast_nonneg Nx
  have hny : 0 ≤ ny := Nat.cast_nonneg Ny
  have hby : 0 ≤ by_ := by omega
  have hdiff :
      (nx * ny * (e comp5 : ℤ) + (marginEdges Nx Ny e : ℤ)) ^ 2 -
      (ny * (nx * (e comp5 : ℤ)) ^ 2 + nx * ny * (e comp5 : ℤ) * (marginEdges Nx Ny e : ℤ) +
        (marginEdges Nx Ny e : ℤ) ^ 2) =
      nx ^ 2 * ny * by_ * (e comp5 : ℤ) ^ 2 +
        nx * ny * (e comp5 : ℤ) * (marginEdges Nx Ny e : ℤ) := by
    simp only [by_]
    ring
  have hnonneg :
      0 ≤ nx ^ 2 * ny * by_ * (e comp5 : ℤ) ^ 2 +
        nx * ny * (e comp5 : ℤ) * (marginEdges Nx Ny e : ℤ) := by
    positivity
  linarith

/-- Sparse storage uses at most as many entries as Full storage for all `1 ≤ Nx, 1 ≤ Ny`. -/
theorem memTotal_le_memFull (Nx Ny : ℕ) (e : Fin 9 → ℕ) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) :
    memTotal Nx Ny e ≤ memFull Nx Ny e :=
  (memTotal_le_memSemiSparse Nx Ny e hNx hNy).trans (memSemiSparse_le_memFull Nx Ny e hNx hNy)

/-- Strict memory reduction (`memTotal < memFull`) whenever `1 ≤ Nx`, `1 ≤ Ny`, at least one
array dimension is `≥ 2`, and the interior element has at least one edge (`1 ≤ e comp5`). -/
theorem memTotal_lt_memFull (Nx Ny : ℕ) (e : Fin 9 → ℕ) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny)
    (hdim : 2 ≤ Nx ∨ 2 ≤ Ny) (he5 : 1 ≤ e comp5) :
    memTotal Nx Ny e < memFull Nx Ny e := by
  apply Int.ofNat_lt.mp
  rw [memTotal_int Nx Ny e hNx hNy, memFull_def, totalArrayEdges_def]
  push_cast
  set nx : ℤ := (Nx : ℤ)
  set ny : ℤ := (Ny : ℤ)
  set ax : ℤ := nx - 1
  set by_ : ℤ := ny - 1
  have hnx : 0 ≤ nx := Nat.cast_nonneg Nx
  have hny : 0 ≤ ny := Nat.cast_nonneg Ny
  have hax : 0 ≤ ax := by omega
  have hby : 0 ≤ by_ := by omega
  have haxby : 1 ≤ ax + by_ := by omega
  have he5Z : (1 : ℤ) ≤ e comp5 := Int.ofNat_le.mpr he5
  have he5Sq : (1 : ℤ) ≤ (e comp5 : ℤ) ^ 2 := by nlinarith
  have hdiff :
      (nx * ny * (e comp5 : ℤ) + ny * ((e comp2 : ℤ) + e comp8) +
        nx * ((e comp6 : ℤ) + e comp4) + ((e comp3 : ℤ) + e comp9 + e comp1 + e comp7)) ^ 2 -
      ((2 * nx * ny - nx - ny + 1) * (e comp5 : ℤ) ^ 2 +
        ((2 * nx * ny - nx) * (e comp5 : ℤ) * ((e comp2 : ℤ) + e comp8) +
          (2 * nx * ny - ny) * (e comp5 : ℤ) * ((e comp6 : ℤ) + e comp4) +
          nx * ny * (e comp5 : ℤ) * ((e comp3 : ℤ) + e comp9 + e comp1 + e comp7)) +
        (nx * ny * ((e comp2 : ℤ) + e comp8) * ((e comp4 : ℤ) + e comp6) +
          ny * ((e comp2 : ℤ) ^ 2 + (e comp8 : ℤ) ^ 2) +
          nx * ((e comp6 : ℤ) ^ 2 + (e comp4 : ℤ) ^ 2) +
          (2 * ny - 1) * (e comp2 : ℤ) * e comp8 +
          (2 * nx - 1) * (e comp6 : ℤ) * e comp4 +
          (nx * ((e comp6 : ℤ) + e comp4) + ny * ((e comp2 : ℤ) + e comp8)) *
            ((e comp3 : ℤ) + e comp9 + e comp1 + e comp7) +
          (e comp7 : ℤ) ^ 2 +
          (e comp3 : ℤ) * ((e comp3 : ℤ) + e comp9 + e comp1 + e comp7) +
          (e comp9 : ℤ) * ((e comp9 : ℤ) + e comp1 + e comp7) +
          (e comp1 : ℤ) * ((e comp1 : ℤ) + e comp7))) =
      ((nx * ny - 1) ^ 2 + (ax + by_)) * (e comp5 : ℤ) ^ 2 +
        (nx * ny ^ 2 + nx * by_ ^ 2) * (e comp5 : ℤ) * ((e comp2 : ℤ) + e comp8) +
        (nx ^ 2 * ny + ny * ax ^ 2) * (e comp5 : ℤ) * ((e comp6 : ℤ) + e comp4) +
        nx * ny * (e comp5 : ℤ) * ((e comp3 : ℤ) + e comp9 + e comp1 + e comp7) +
        ny * by_ * ((e comp2 : ℤ) ^ 2 + (e comp8 : ℤ) ^ 2) +
        (2 * ny * by_ + 1) * (e comp2 : ℤ) * e comp8 +
        nx * ax * ((e comp6 : ℤ) ^ 2 + (e comp4 : ℤ) ^ 2) +
        (2 * nx * ax + 1) * (e comp6 : ℤ) * e comp4 +
        nx * ny * ((e comp2 : ℤ) + e comp8) * ((e comp6 : ℤ) + e comp4) +
        (ny * ((e comp2 : ℤ) + e comp8) + nx * ((e comp6 : ℤ) + e comp4)) *
          ((e comp3 : ℤ) + e comp9 + e comp1 + e comp7) +
        ((e comp3 : ℤ) * e comp9 + (e comp3 : ℤ) * e comp1 + (e comp3 : ℤ) * e comp7 +
          (e comp9 : ℤ) * e comp1 + (e comp9 : ℤ) * e comp7 + (e comp1 : ℤ) * e comp7) := by
    simp only [ax, by_]
    ring
  have hlead : 1 ≤ ((nx * ny - 1) ^ 2 + (ax + by_)) * (e comp5 : ℤ) ^ 2 := by
    have h1 : 1 ≤ (nx * ny - 1) ^ 2 + (ax + by_) := by nlinarith [sq_nonneg (nx * ny - 1)]
    nlinarith
  have hrest :
      0 ≤ (nx * ny ^ 2 + nx * by_ ^ 2) * (e comp5 : ℤ) * ((e comp2 : ℤ) + e comp8) +
        (nx ^ 2 * ny + ny * ax ^ 2) * (e comp5 : ℤ) * ((e comp6 : ℤ) + e comp4) +
        nx * ny * (e comp5 : ℤ) * ((e comp3 : ℤ) + e comp9 + e comp1 + e comp7) +
        ny * by_ * ((e comp2 : ℤ) ^ 2 + (e comp8 : ℤ) ^ 2) +
        (2 * ny * by_ + 1) * (e comp2 : ℤ) * e comp8 +
        nx * ax * ((e comp6 : ℤ) ^ 2 + (e comp4 : ℤ) ^ 2) +
        (2 * nx * ax + 1) * (e comp6 : ℤ) * e comp4 +
        nx * ny * ((e comp2 : ℤ) + e comp8) * ((e comp6 : ℤ) + e comp4) +
        (ny * ((e comp2 : ℤ) + e comp8) + nx * ((e comp6 : ℤ) + e comp4)) *
          ((e comp3 : ℤ) + e comp9 + e comp1 + e comp7) +
        ((e comp3 : ℤ) * e comp9 + (e comp3 : ℤ) * e comp1 + (e comp3 : ℤ) * e comp7 +
          (e comp9 : ℤ) * e comp1 + (e comp9 : ℤ) * e comp7 + (e comp1 : ℤ) * e comp7) := by
    positivity
  linarith

/-! ### Complexity Bounds and Asymptotic $\mathcal{O}(N_x N_y)$ Scaling -/

/-- Monotonicity of `memTotal` with respect to componentwise edge counts. -/
theorem memTotal_mono (Nx Ny : ℕ) {e₁ e₂ : Fin 9 → ℕ} (h : ∀ i, e₁ i ≤ e₂ i) :
    memTotal Nx Ny e₁ ≤ memTotal Nx Ny e₂ := by
  rw [memTotal_def, memTotal_def, memA_def, memA_def, memB_def, memB_def, memC_def, memC_def]
  have h1 := h comp1
  have h2 := h comp2
  have h3 := h comp3
  have h4 := h comp4
  have h5 := h comp5
  have h6 := h comp6
  have h7 := h comp7
  have h8 := h comp8
  have h9 := h comp9
  gcongr

/-- Closed-form evaluation of `memTotal` when all nine components have equal edge count `E` and
`1 ≤ Nx, 1 ≤ Ny`. -/
theorem memTotal_symmEdgeCounts_uniform (Nx Ny E : ℕ) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) :
    memTotal Nx Ny (symmEdgeCounts E E E) = 9 * (2 * Nx * Ny + Nx + Ny + 1) * E ^ 2 := by
  apply Nat.cast_injective (R := ℤ)
  rw [memTotal_symmEdgeCounts_int Nx Ny E E E hNx hNy]
  push_cast
  ring

/-- Sharp explicit $\mathcal{O}(N_x N_y e_E^2)$ polynomial upper bound: when `1 ≤ Nx`, `1 ≤ Ny`,
`em ≤ eE`, and `ec ≤ eE`, total sparse memory satisfies `memTotal ≤ 45 * (Nx * Ny) * eE ^ 2`. -/
theorem memTotal_symmEdgeCounts_le (Nx Ny eE em ec : ℕ) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny)
    (hm : em ≤ eE) (hc : ec ≤ eE) :
    memTotal Nx Ny (symmEdgeCounts eE em ec) ≤ 45 * (Nx * Ny) * eE ^ 2 := by
  have hcomp : ∀ i : Fin 9, symmEdgeCounts eE em ec i ≤ symmEdgeCounts eE eE eE i := by
    intro i
    fin_cases i <;> simp [hm, hc]
  have hmono : memTotal Nx Ny (symmEdgeCounts eE em ec) ≤
      memTotal Nx Ny (symmEdgeCounts eE eE eE) :=
    memTotal_mono Nx Ny hcomp
  rw [memTotal_symmEdgeCounts_uniform Nx Ny eE hNx hNy] at hmono
  have h1 : Nx ≤ Nx * Ny := nat_le_mul_left Nx Ny hNy
  have h2 : Ny ≤ Nx * Ny := nat_le_mul_right Nx Ny hNx
  have h3 : 1 ≤ Nx * Ny := Nat.mul_pos hNx hNy
  have hgrid : 9 * (2 * Nx * Ny + Nx + Ny + 1) ≤ 45 * (Nx * Ny) := by
    calc
      9 * (2 * Nx * Ny + Nx + Ny + 1)
        = 9 * (2 * (Nx * Ny) + Nx + Ny + 1) := by ring
      _ ≤ 9 * (2 * (Nx * Ny) + Nx * Ny + Nx * Ny + Nx * Ny) := by gcongr
      _ = 45 * (Nx * Ny) := by ring
  exact hmono.trans (Nat.mul_le_mul_right (eE ^ 2) hgrid)

/-- Explicit polynomial upper bound `memTotal ≤ 52 * (Nx * Ny) * eE ^ 2` for `1 ≤ Nx`, `1 ≤ Ny`,
`em ≤ eE`, and `ec ≤ eE`. -/
theorem memTotal_symmEdgeCounts_le_52 (Nx Ny eE em ec : ℕ) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny)
    (hm : em ≤ eE) (hc : ec ≤ eE) :
    memTotal Nx Ny (symmEdgeCounts eE em ec) ≤ 52 * (Nx * Ny) * eE ^ 2 := by
  have h45 := memTotal_symmEdgeCounts_le Nx Ny eE em ec hNx hNy hm hc
  have hmul : 45 * (Nx * Ny) * eE ^ 2 ≤ 52 * (Nx * Ny) * eE ^ 2 := by gcongr; norm_num
  exact h45.trans hmul

private def maxEdgeBound (e : Fin 9 → ℕ) : ℕ :=
  ∑ i : Fin 9, e i

private lemma le_maxEdgeBound (e : Fin 9 → ℕ) (i : Fin 9) : e i ≤ maxEdgeBound e :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- Unconditional bound on `memTotal Nx Ny e` for all `Nx Ny : ℕ` (including `Nx = 0` or
`Ny = 0`) in terms of `Nx * Ny + Nx + Ny + 1`. -/
theorem memTotal_bound_all (e : Fin 9 → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ Nx Ny : ℕ, (memTotal Nx Ny e : ℝ) ≤ C * ((Nx * Ny + Nx + Ny + 1 : ℕ) : ℝ) := by
  set E := maxEdgeBound e
  refine ⟨18 * (E : ℝ) ^ 2, by positivity, fun Nx Ny => ?_⟩
  have hcomp : ∀ i : Fin 9, e i ≤ symmEdgeCounts E E E i := by
    intro i
    fin_cases i <;> simp [E, le_maxEdgeBound]
  have hmono : memTotal Nx Ny e ≤ memTotal Nx Ny (symmEdgeCounts E E E) :=
    memTotal_mono Nx Ny hcomp
  have hA : memA Nx Ny E ≤ (2 * Nx * Ny + 1) * E ^ 2 := by
    rw [memA_def, submatrixCountA_def]
    gcongr
    omega
  have hB : memB Nx Ny (symmEdgeCounts E E E) ≤ (12 * Nx * Ny) * E ^ 2 := by
    rw [memB_def]
    simp only [symmEdgeCounts_comp1, symmEdgeCounts_comp2, symmEdgeCounts_comp3,
      symmEdgeCounts_comp4, symmEdgeCounts_comp5, symmEdgeCounts_comp6, symmEdgeCounts_comp7,
      symmEdgeCounts_comp8, symmEdgeCounts_comp9]
    have hb1 : 2 * Nx * Ny - Nx ≤ 2 * Nx * Ny := Nat.sub_le _ _
    have hb2 : 2 * Nx * Ny - Ny ≤ 2 * Nx * Ny := Nat.sub_le _ _
    calc
      (2 * Nx * Ny - Nx) * E * (E + E) + (2 * Nx * Ny - Ny) * E * (E + E) +
          Nx * Ny * E * (E + E + E + E)
        ≤ (2 * Nx * Ny) * E * (E + E) + (2 * Nx * Ny) * E * (E + E) +
            Nx * Ny * E * (E + E + E + E) := by gcongr
      _ = (12 * Nx * Ny) * E ^ 2 := by ring
  have hC : memC Nx Ny (symmEdgeCounts E E E) ≤
      (4 * Nx * Ny + 12 * Nx + 12 * Ny + 10) * E ^ 2 := by
    rw [memC_def]
    simp only [symmEdgeCounts_comp1, symmEdgeCounts_comp2, symmEdgeCounts_comp3,
      symmEdgeCounts_comp4, symmEdgeCounts_comp6, symmEdgeCounts_comp7, symmEdgeCounts_comp8,
      symmEdgeCounts_comp9]
    have hc1 : 2 * Ny - 1 ≤ 2 * Ny := Nat.sub_le _ _
    have hc2 : 2 * Nx - 1 ≤ 2 * Nx := Nat.sub_le _ _
    calc
      Nx * Ny * (E + E) * (E + E) + Ny * (E ^ 2 + E ^ 2) + Nx * (E ^ 2 + E ^ 2) +
          (2 * Ny - 1) * E * E + (2 * Nx - 1) * E * E +
          (Nx * (E + E) + Ny * (E + E)) * (E + E + E + E) +
          E ^ 2 + E * (E + E + E + E) + E * (E + E + E) + E * (E + E)
        ≤ Nx * Ny * (E + E) * (E + E) + Ny * (E ^ 2 + E ^ 2) + Nx * (E ^ 2 + E ^ 2) +
            (2 * Ny) * E * E + (2 * Nx) * E * E +
            (Nx * (E + E) + Ny * (E + E)) * (E + E + E + E) +
            E ^ 2 + E * (E + E + E + E) + E * (E + E + E) + E * (E + E) := by gcongr
      _ = (4 * Nx * Ny + 12 * Nx + 12 * Ny + 10) * E ^ 2 := by ring
  have htot : memTotal Nx Ny e ≤ 18 * (Nx * Ny + Nx + Ny + 1) * E ^ 2 := by
    calc
      memTotal Nx Ny e
        ≤ memTotal Nx Ny (symmEdgeCounts E E E) := hmono
      _ = memA Nx Ny E + memB Nx Ny (symmEdgeCounts E E E) +
            memC Nx Ny (symmEdgeCounts E E E) := by
          rw [memTotal_def, symmEdgeCounts_comp5]
      _ ≤ (2 * Nx * Ny + 1) * E ^ 2 + (12 * Nx * Ny) * E ^ 2 +
            (4 * Nx * Ny + 12 * Nx + 12 * Ny + 10) * E ^ 2 :=
          Nat.add_le_add (Nat.add_le_add hA hB) hC
      _ = (18 * (Nx * Ny) + 12 * Nx + 12 * Ny + 11) * E ^ 2 := by ring
      _ ≤ (18 * (Nx * Ny) + 18 * Nx + 18 * Ny + 18) * E ^ 2 := by
          gcongr <;> omega
      _ = 18 * (Nx * Ny + Nx + Ny + 1) * E ^ 2 := by ring
  have hcast : (memTotal Nx Ny e : ℝ) ≤ ((18 * (Nx * Ny + Nx + Ny + 1) * E ^ 2 : ℕ) : ℝ) :=
    Nat.cast_le.mpr htot
  push_cast at hcast ⊢
  linarith

/-- Linear bound in $N^2$ for square $N \times N$ arrays across all `N : ℕ`. -/
theorem memTotal_square_bound (e : Fin 9 → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, (memTotal N N e : ℝ) ≤ C * ((N * N : ℕ) : ℝ) + C := by
  obtain ⟨C, hC0, hC⟩ := memTotal_bound_all e
  refine ⟨3 * C, by positivity, fun N => ?_⟩
  have hN : N + N ≤ 2 * (N * N) := by
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simp
    · have hmul : N ≤ N * N := nat_le_mul_left N N hpos
      omega
  have hle : N * N + N + N + 1 ≤ 3 * (N * N) + 1 := by omega
  have hleR : ((N * N + N + N + 1 : ℕ) : ℝ) ≤ ((3 * (N * N) + 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hle
  have h1 : (memTotal N N e : ℝ) ≤ C * ((3 * (N * N) + 1 : ℕ) : ℝ) :=
    (hC N N).trans (mul_le_mul_of_nonneg_left hleR hC0)
  push_cast at h1 ⊢
  have h2C : C ≤ 3 * C := by linarith
  linarith

/-- Linear memory bound in `N = Nx * Ny` for any fixed edge-count vector `e : Fin 9 → ℕ` and
nonempty array dimensions `1 ≤ Nx, 1 ≤ Ny`. -/
theorem memTotal_linear_bound (e : Fin 9 → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ Nx Ny : ℕ, 1 ≤ Nx → 1 ≤ Ny → (memTotal Nx Ny e : ℝ) ≤ C * ((Nx * Ny : ℕ) : ℝ) := by
  set E := maxEdgeBound e
  refine ⟨45 * (E : ℝ) ^ 2, by positivity, fun Nx Ny hNx hNy => ?_⟩
  have hcomp : ∀ i : Fin 9, e i ≤ symmEdgeCounts E E E i := by
    intro i
    fin_cases i <;> simp [E, le_maxEdgeBound]
  have hmono : memTotal Nx Ny e ≤ memTotal Nx Ny (symmEdgeCounts E E E) :=
    memTotal_mono Nx Ny hcomp
  have h45 : memTotal Nx Ny (symmEdgeCounts E E E) ≤ 45 * (Nx * Ny) * E ^ 2 :=
    memTotal_symmEdgeCounts_le Nx Ny E E E hNx hNy le_rfl le_rfl
  have hcast : (memTotal Nx Ny e : ℝ) ≤ ((45 * (Nx * Ny) * E ^ 2 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (hmono.trans h45)
  push_cast at hcast ⊢
  linarith

/-- Asymptotic $\mathcal{O}(N_x N_y)$ scaling of `memTotal` along `Filter.atTop` on `ℕ × ℕ` for
any fixed edge-count assignment `e : Fin 9 → ℕ`. -/
theorem memTotal_isBigO (e : Fin 9 → ℕ) :
    (fun p : ℕ × ℕ => (memTotal p.1 p.2 e : ℝ)) =O[Filter.atTop]
      (fun p : ℕ × ℕ => ((p.1 * p.2 : ℕ) : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := memTotal_linear_bound e
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop ((1 : ℕ), (1 : ℕ))] with p hp
  rcases hp with ⟨hp1, hp2⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hC p.1 p.2 hp1 hp2

/-! ### Benchmark Verification on a $4 \times 6$ Array -/

/-- Exact submatrix count and total sparse vs. full memory formulas evaluated on the $4 \times 6$
array benchmark. -/
theorem benchmark_4x6_memory (eE em ec : ℕ) :
    submatrixCountA 4 6 = 39 ∧
      memTotal 4 6 (symmEdgeCounts eE em ec) =
        39 * eE ^ 2 + 172 * eE * em + 96 * eE * ec +
          134 * em ^ 2 + 80 * em * ec + 10 * ec ^ 2 ∧
      memFull 4 6 (symmEdgeCounts eE em ec) = (24 * eE + 20 * em + 4 * ec) ^ 2 := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [memTotal_symmEdgeCounts 4 6 eE em ec (by omega) (by omega)]
  · rw [memFull_def, totalArrayEdges_def]
    simp only [symmEdgeCounts_comp1, symmEdgeCounts_comp2, symmEdgeCounts_comp3,
      symmEdgeCounts_comp4, symmEdgeCounts_comp5, symmEdgeCounts_comp6, symmEdgeCounts_comp7,
      symmEdgeCounts_comp8, symmEdgeCounts_comp9]
    ring

end Papers.arxiv_2506_04710
