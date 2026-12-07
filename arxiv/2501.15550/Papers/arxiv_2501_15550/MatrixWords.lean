module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fisac, "Markov's conjecture on
   integral necklaces", arXiv:2501.15550, https://arxiv.org/abs/2501.15550v3, DOI:
   https://doi.org/10.1112/blms.70178. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Data.List.Cycle
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.NumberTheory.Modular.Relations

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matrix Words, Necklace Traces, and Fricke Identities in `SL(2, ℤ)`

This module establishes the `SL(2, ℤ)` matrix generators, cyclic word traces, positivity and
growth bounds, zero-one expansion invariance, modulo-3 divisibility via the quaternion group in
`SL(2, ZMod 3)`, Fricke trace identities, and the hyperbolic displacement length `theta` used in
the formalization of David Fisac, "Markov's conjecture on integral necklaces" (`arXiv:2501.15550`).

All results in this module are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2501_15550

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

public section

/-! ### Generators and relations in `SL(2, ℤ)` -/

/-- The upper unitriangular generator `L = [[1, 1], [0, 1]]` in `SL(2, ℤ)`. -/
def matL : SL(2, ℤ) := ModularGroup.T

/-- Defining equation for `matL`. -/
theorem matL_def : matL = ModularGroup.T := by rfl

/-- The lower unitriangular generator `R = [[1, 0], [1, 1]]` in `SL(2, ℤ)`. -/
def matR : SL(2, ℤ) := TauCeti.ModularGroup.tPrime

/-- Defining equation for `matR`. -/
theorem matR_def : matR = TauCeti.ModularGroup.tPrime := by rfl

/-- The product `L * R = [[2, 1], [1, 1]]` of trace `3` in `SL(2, ℤ)`. -/
def matLR : SL(2, ℤ) := matL * matR

/-- Defining equation for `matLR`. -/
theorem matLR_def : matLR = matL * matR := by rfl

/-- The product `R * L = [[1, 1], [1, 2]]` of trace `3` in `SL(2, ℤ)`. -/
def matRL : SL(2, ℤ) := matR * matL

/-- Defining equation for `matRL`. -/
theorem matRL_def : matRL = matR * matL := by rfl

/-- The first punctured-torus generator `A = R * L` in `SL(2, ℤ)`. -/
def genA : SL(2, ℤ) := matRL

/-- Defining equation for `genA`. -/
theorem genA_def : genA = matRL := by rfl

/-- The second punctured-torus generator `B = (L * R)⁻¹` in `SL(2, ℤ)`. -/
def genB : SL(2, ℤ) := matLR⁻¹

/-- Defining equation for `genB`. -/
theorem genB_def : genB = matLR⁻¹ := by rfl

/-- The conjugating element `X = [[0, 1], [-1, 1]]` in `SL(2, ℤ)`. -/
def matX : SL(2, ℤ) :=
  ⟨Matrix.of ![![0, 1], ![-1, 1]], by simp [Matrix.det_fin_two]⟩

/-- Defining equation for `matX`. -/
theorem matX_def :
    matX = ⟨Matrix.of ![![0, 1], ![-1, 1]], by simp [Matrix.det_fin_two]⟩ := by rfl

/-- The involution matrix `J = [[0, 1], [1, 0]]` swapping the two coordinates. -/
def swapJ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![1, 0]]

/-- Defining equation for `swapJ`. -/
theorem swapJ_def : swapJ = Matrix.of ![![0, 1], ![1, 0]] := by rfl

/-- Underlying `2 × 2` integer matrix of `matL`. -/
theorem coe_matL :
    (matL : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, 1], ![0, 1]] := by
  rw [matL_def, ModularGroup.coe_T]

/-- Underlying `2 × 2` integer matrix of `matR`. -/
theorem coe_matR :
    (matR : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, 0], ![1, 1]] := by
  rw [matR_def, TauCeti.ModularGroup.coe_tPrime]

/-- Underlying `2 × 2` integer matrix of `matLR`. -/
theorem coe_matLR :
    (matLR : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![2, 1], ![1, 1]] := by
  rw [matLR_def, SpecialLinearGroup.coe_mul, coe_matL, coe_matR]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Underlying `2 × 2` integer matrix of `matRL`. -/
theorem coe_matRL :
    (matRL : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, 1], ![1, 2]] := by
  rw [matRL_def, SpecialLinearGroup.coe_mul, coe_matR, coe_matL]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Underlying `2 × 2` integer matrix of `genA`. -/
theorem coe_genA :
    (genA : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, 1], ![1, 2]] := by
  rw [genA_def, coe_matRL]

/-- Underlying `2 × 2` integer matrix of `genA⁻¹`. -/
theorem coe_genA_inv :
    ((genA⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![2, -1], ![-1, 1]] := by
  rw [SpecialLinearGroup.coe_inv, coe_genA, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Underlying `2 × 2` integer matrix of `genB`. -/
theorem coe_genB :
    (genB : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, -1], ![-1, 2]] := by
  rw [genB_def, SpecialLinearGroup.coe_inv, coe_matLR, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Underlying `2 × 2` integer matrix of `genB⁻¹`. -/
theorem coe_genB_inv :
    ((genB⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![2, 1], ![1, 1]] := by
  rw [genB_def, inv_inv, coe_matLR]

/-- Underlying `2 × 2` integer matrix of `matX`. -/
theorem coe_matX :
    (matX : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![0, 1], ![-1, 1]] := by rfl

/-- Underlying `2 × 2` integer matrix of `matX⁻¹`. -/
theorem coe_matX_inv :
    ((matX⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, -1], ![1, 0]] := by
  rw [SpecialLinearGroup.coe_inv, coe_matX, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Underlying `2 × 2` integer matrix of `genA * genB`. -/
theorem coe_genA_mul_genB :
    ((genA * genB : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![0, 1], ![-1, 3]] := by
  rw [SpecialLinearGroup.coe_mul, coe_genA, coe_genB]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Underlying `2 × 2` integer matrix of `genA * genB⁻¹`. -/
theorem coe_genA_mul_genB_inv :
    ((genA * genB⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![3, 2], ![4, 3]] := by
  rw [SpecialLinearGroup.coe_mul, coe_genA, coe_genB_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Transposing `matL` yields `matR`. -/
theorem matL_transpose :
    (matL : Matrix (Fin 2) (Fin 2) ℤ)ᵀ = (matR : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [coe_matL, coe_matR]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Transposing `matR` yields `matL`. -/
theorem matR_transpose :
    (matR : Matrix (Fin 2) (Fin 2) ℤ)ᵀ = (matL : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [coe_matR, coe_matL]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The matrix `matLR` is symmetric. -/
theorem matLR_transpose :
    (matLR : Matrix (Fin 2) (Fin 2) ℤ)ᵀ = (matLR : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [coe_matLR]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The matrix `matRL` is symmetric. -/
theorem matRL_transpose :
    (matRL : Matrix (Fin 2) (Fin 2) ℤ)ᵀ = (matRL : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [coe_matRL]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- `swapJ` is an involution. -/
theorem swapJ_mul_swapJ : swapJ * swapJ = 1 := by
  rw [swapJ_def]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Conjugating `matL` by `swapJ` gives `matR`. -/
theorem swapJ_mul_matL_mul_swapJ :
    swapJ * (matL : Matrix (Fin 2) (Fin 2) ℤ) * swapJ = (matR : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [swapJ_def, coe_matL, coe_matR]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Conjugating `matR` by `swapJ` gives `matL`. -/
theorem swapJ_mul_matR_mul_swapJ :
    swapJ * (matR : Matrix (Fin 2) (Fin 2) ℤ) * swapJ = (matL : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [swapJ_def, coe_matR, coe_matL]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Conjugating `matLR` by `swapJ` gives `matRL`. -/
theorem swapJ_mul_matLR_mul_swapJ :
    swapJ * (matLR : Matrix (Fin 2) (Fin 2) ℤ) * swapJ = (matRL : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [swapJ_def, coe_matLR, coe_matRL]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Conjugating `matRL` by `swapJ` gives `matLR`. -/
theorem swapJ_mul_matRL_mul_swapJ :
    swapJ * (matRL : Matrix (Fin 2) (Fin 2) ℤ) * swapJ = (matLR : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [swapJ_def, coe_matRL, coe_matLR]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit matrix of the commutator `genA⁻¹ * genB⁻¹ * genA * genB`. -/
theorem genA_inv_mul_genB_inv_mul_genA_mul_genB :
    ((genA⁻¹ * genB⁻¹ * genA * genB : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![-1, 6], ![0, -1]] := by
  simp only [SpecialLinearGroup.coe_mul, coe_genA_inv, coe_genB_inv, coe_genA, coe_genB]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The commutator `[genA, genB]` has trace `-2`. -/
theorem trace_comm_genA_genB :
    ((genA * genB * genA⁻¹ * genB⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace = -2 := by
  simp only [SpecialLinearGroup.coe_mul, coe_genA, coe_genB, coe_genA_inv, coe_genB_inv,
    Matrix.trace_fin_two]
  decide

/-- The commutator `[genA, genB⁻¹]` has trace `-2`. -/
theorem trace_comm_genA_genB_inv :
    ((genA * genB⁻¹ * genA⁻¹ * genB : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace = -2 := by
  simp only [SpecialLinearGroup.coe_mul, coe_genA, coe_genB_inv, coe_genA_inv, coe_genB,
    Matrix.trace_fin_two]
  decide

/-- Conjugating `genB` by `matX` produces `matRL`. -/
theorem matX_mul_genB_mul_matX_inv : matX * genB * matX⁻¹ = matRL := by
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul, coe_matX, coe_genB, coe_matX_inv, coe_matRL]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Conjugating `genA * genB` by `matX` produces `matLR`. -/
theorem matX_mul_genA_mul_genB_mul_matX_inv : matX * (genA * genB) * matX⁻¹ = matLR := by
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul, coe_matX, coe_genA, coe_genB, coe_matX_inv, coe_matLR]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Conjugating `genA * genB ^ n` (for `n ≥ 1`) by `matX` yields
`matL * (matR * matRL ^ (n - 1))`. -/
theorem matX_mul_genA_mul_genB_pow_mul_matX_inv {n : ℕ} (hn : 1 ≤ n) :
    matX * (genA * genB ^ n) * matX⁻¹ = matL * (matR * matRL ^ (n - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hconj : matX * genB ^ k * matX⁻¹ = matRL ^ k := by
    rw [← conj_pow, matX_mul_genB_mul_matX_inv]
  calc
    matX * (genA * genB ^ (k + 1)) * matX⁻¹
      = (matX * (genA * genB) * matX⁻¹) * (matX * genB ^ k * matX⁻¹) := by
          rw [pow_succ']
          group
    _ = matLR * matRL ^ k := by
          rw [matX_mul_genA_mul_genB_mul_matX_inv, hconj]
    _ = matL * (matR * matRL ^ (k + 1 - 1)) := by
          rw [matLR_def, Nat.add_sub_cancel, mul_assoc]

/-! ### Block matrices, necklace words, and traces -/

/-- The `LR`-block matrix `L * (L * R)^n * R` in `SL(2, ℤ)`. -/
def blockLR (n : ℕ) : SL(2, ℤ) := matL * matLR ^ n * matR

/-- Defining equation for `blockLR`. -/
theorem blockLR_def (n : ℕ) : blockLR n = matL * matLR ^ n * matR := by rfl

/-- The `RL`-block matrix `R * (R * L)^n * L` in `SL(2, ℤ)`. -/
def blockRL (n : ℕ) : SL(2, ℤ) := matR * matRL ^ n * matL

/-- Defining equation for `blockRL`. -/
theorem blockRL_def (n : ℕ) : blockRL n = matR * matRL ^ n * matL := by rfl

/-- Conjugating `genA * genB⁻¹ ^ n` by `matR⁻¹` gives `blockLR n`. -/
theorem matR_mul_genA_mul_genB_inv_pow_mul_matR_inv (n : ℕ) :
    matR⁻¹ * (genA * genB⁻¹ ^ n) * matR = blockLR n := by
  rw [blockLR_def, genA_def, matRL_def, genB_def, inv_inv]
  group

/-- The `SL(2, ℤ)` word matrix associated to a list of block exponents via `blockLR`. -/
def wordMatrixLR (ns : List ℕ) : SL(2, ℤ) := (ns.map blockLR).prod

/-- Defining equation for `wordMatrixLR`. -/
theorem wordMatrixLR_def (ns : List ℕ) : wordMatrixLR ns = (ns.map blockLR).prod := by rfl

/-- The `SL(2, ℤ)` word matrix associated to a list of block exponents via `blockRL`. -/
def wordMatrixRL (ns : List ℕ) : SL(2, ℤ) := (ns.map blockRL).prod

/-- Defining equation for `wordMatrixRL`. -/
theorem wordMatrixRL_def (ns : List ℕ) : wordMatrixRL ns = (ns.map blockRL).prod := by rfl

/-- The trace of `wordMatrixLR ns`. -/
def wordTraceLR (ns : List ℕ) : ℤ :=
  ((wordMatrixLR ns : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace

/-- Defining equation for `wordTraceLR`. -/
theorem wordTraceLR_def (ns : List ℕ) :
    wordTraceLR ns = ((wordMatrixLR ns : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace := by rfl

/-- The trace of `wordMatrixRL ns`. -/
def wordTraceRL (ns : List ℕ) : ℤ :=
  ((wordMatrixRL ns : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace

/-- Defining equation for `wordTraceRL`. -/
theorem wordTraceRL_def (ns : List ℕ) :
    wordTraceRL ns = ((wordMatrixRL ns : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace := by rfl

/-- Evaluation of `wordMatrixLR` on the empty list. -/
@[simp]
theorem wordMatrixLR_nil : wordMatrixLR [] = 1 := by
  rw [wordMatrixLR_def, List.map_nil, List.prod_nil]

/-- Evaluation of `wordMatrixLR` on a cons list. -/
@[simp]
theorem wordMatrixLR_cons (n : ℕ) (ns : List ℕ) :
    wordMatrixLR (n :: ns) = blockLR n * wordMatrixLR ns := by
  rw [wordMatrixLR_def, wordMatrixLR_def, List.map_cons, List.prod_cons]

/-- Multiplicativity of `wordMatrixLR` under list concatenation. -/
@[simp]
theorem wordMatrixLR_append (xs ys : List ℕ) :
    wordMatrixLR (xs ++ ys) = wordMatrixLR xs * wordMatrixLR ys := by
  rw [wordMatrixLR_def, wordMatrixLR_def, wordMatrixLR_def, List.map_append, List.prod_append]

/-- Evaluation of `wordMatrixRL` on the empty list. -/
@[simp]
theorem wordMatrixRL_nil : wordMatrixRL [] = 1 := by
  rw [wordMatrixRL_def, List.map_nil, List.prod_nil]

/-- Evaluation of `wordMatrixRL` on a cons list. -/
@[simp]
theorem wordMatrixRL_cons (n : ℕ) (ns : List ℕ) :
    wordMatrixRL (n :: ns) = blockRL n * wordMatrixRL ns := by
  rw [wordMatrixRL_def, wordMatrixRL_def, List.map_cons, List.prod_cons]

/-- Multiplicativity of `wordMatrixRL` under list concatenation. -/
@[simp]
theorem wordMatrixRL_append (xs ys : List ℕ) :
    wordMatrixRL (xs ++ ys) = wordMatrixRL xs * wordMatrixRL ys := by
  rw [wordMatrixRL_def, wordMatrixRL_def, wordMatrixRL_def, List.map_append, List.prod_append]

private theorem wordTraceLR_append_comm (xs ys : List ℕ) :
    wordTraceLR (xs ++ ys) = wordTraceLR (ys ++ xs) := by
  simp only [wordTraceLR_def, wordMatrixLR_append, SpecialLinearGroup.coe_mul]
  exact Matrix.trace_mul_comm _ _

/-- `wordTraceLR` is invariant under cyclic rotations of the exponent list. -/
theorem wordTraceLR_rotate (ns : List ℕ) (k : ℕ) :
    wordTraceLR (ns.rotate k) = wordTraceLR ns := by
  rw [List.rotate_eq_drop_append_take_mod, wordTraceLR_append_comm, List.take_append_drop]

/-- `wordTraceLR` is invariant under the list rotation relation. -/
theorem wordTraceLR_eq_of_isRotated {xs ys : List ℕ} (h : xs ~r ys) :
    wordTraceLR xs = wordTraceLR ys := by
  obtain ⟨k, rfl⟩ := h
  exact (wordTraceLR_rotate xs k).symm

private theorem swapJ_mul_matLR_pow_mul_swapJ (n : ℕ) :
    swapJ * ((matLR ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * swapJ =
      ((matRL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
  induction n with
  | zero =>
    simp [swapJ_mul_swapJ]
  | succ k ih =>
    rw [pow_succ, pow_succ, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
    calc
      swapJ * (((matLR ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
          (matLR : Matrix (Fin 2) (Fin 2) ℤ)) * swapJ
        = (swapJ * ((matLR ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * swapJ) *
            (swapJ * (matLR : Matrix (Fin 2) (Fin 2) ℤ) * swapJ) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc swapJ swapJ, swapJ_mul_swapJ, Matrix.one_mul]
      _ = ((matRL ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
            (matRL : Matrix (Fin 2) (Fin 2) ℤ) := by
            rw [ih, swapJ_mul_matLR_mul_swapJ]

private theorem swapJ_mul_blockLR_mul_swapJ (n : ℕ) :
    swapJ * (blockLR n : Matrix (Fin 2) (Fin 2) ℤ) * swapJ =
      (blockRL n : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [blockLR_def, blockRL_def]
  simp only [SpecialLinearGroup.coe_mul]
  calc
    swapJ * ((matL : Matrix (Fin 2) (Fin 2) ℤ) *
        ((matLR ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
        (matR : Matrix (Fin 2) (Fin 2) ℤ)) * swapJ
      = (swapJ * (matL : Matrix (Fin 2) (Fin 2) ℤ) * swapJ) *
          (swapJ * ((matLR ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * swapJ) *
          (swapJ * (matR : Matrix (Fin 2) (Fin 2) ℤ) * swapJ) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc swapJ swapJ, swapJ_mul_swapJ, Matrix.one_mul]
          rw [← Matrix.mul_assoc swapJ swapJ, swapJ_mul_swapJ, Matrix.one_mul]
    _ = (matR : Matrix (Fin 2) (Fin 2) ℤ) *
          ((matRL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
          (matL : Matrix (Fin 2) (Fin 2) ℤ) := by
          rw [swapJ_mul_matL_mul_swapJ, swapJ_mul_matLR_pow_mul_swapJ, swapJ_mul_matR_mul_swapJ]

private theorem swapJ_mul_wordMatrixLR_mul_swapJ (ns : List ℕ) :
    swapJ * (wordMatrixLR ns : Matrix (Fin 2) (Fin 2) ℤ) * swapJ =
      (wordMatrixRL ns : Matrix (Fin 2) (Fin 2) ℤ) := by
  induction ns with
  | nil =>
    simp [swapJ_mul_swapJ]
  | cons n ns ih =>
    simp only [wordMatrixLR_cons, wordMatrixRL_cons, SpecialLinearGroup.coe_mul]
    calc
      swapJ * ((blockLR n : Matrix (Fin 2) (Fin 2) ℤ) *
          (wordMatrixLR ns : Matrix (Fin 2) (Fin 2) ℤ)) * swapJ
        = (swapJ * (blockLR n : Matrix (Fin 2) (Fin 2) ℤ) * swapJ) *
            (swapJ * (wordMatrixLR ns : Matrix (Fin 2) (Fin 2) ℤ) * swapJ) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc swapJ swapJ, swapJ_mul_swapJ, Matrix.one_mul]
      _ = (blockRL n : Matrix (Fin 2) (Fin 2) ℤ) *
            (wordMatrixRL ns : Matrix (Fin 2) (Fin 2) ℤ) := by
            rw [swapJ_mul_blockLR_mul_swapJ, ih]

/-- The `RL`-word trace equals the `LR`-word trace for every exponent list. -/
theorem wordTraceRL_eq_wordTraceLR (ns : List ℕ) : wordTraceRL ns = wordTraceLR ns := by
  rw [wordTraceRL_def, wordTraceLR_def, ← swapJ_mul_wordMatrixLR_mul_swapJ,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, swapJ_mul_swapJ, Matrix.one_mul]

private theorem matLR_pow_transpose (n : ℕ) :
    ((matLR ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)ᵀ =
      ((matLR ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, SpecialLinearGroup.coe_mul, Matrix.transpose_mul, ih, matLR_transpose]
    rw [← SpecialLinearGroup.coe_mul, ← pow_succ', pow_succ, SpecialLinearGroup.coe_mul]

private theorem blockLR_transpose (n : ℕ) :
    (blockLR n : Matrix (Fin 2) (Fin 2) ℤ)ᵀ = (blockLR n : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [blockLR_def]
  simp only [SpecialLinearGroup.coe_mul, Matrix.transpose_mul, matR_transpose, matL_transpose,
    matLR_pow_transpose, Matrix.mul_assoc]

private theorem wordMatrixLR_transpose (ns : List ℕ) :
    (wordMatrixLR ns : Matrix (Fin 2) (Fin 2) ℤ)ᵀ =
      (wordMatrixLR ns.reverse : Matrix (Fin 2) (Fin 2) ℤ) := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    rw [List.reverse_cons, wordMatrixLR_cons, wordMatrixLR_append, wordMatrixLR_cons,
      wordMatrixLR_nil, mul_one]
    simp only [SpecialLinearGroup.coe_mul, Matrix.transpose_mul, ih, blockLR_transpose]

/-- Reversing the exponent list preserves `wordTraceLR`. -/
theorem wordTraceLR_reverse (ns : List ℕ) : wordTraceLR ns.reverse = wordTraceLR ns := by
  rw [wordTraceLR_def, wordTraceLR_def, ← wordMatrixLR_transpose, Matrix.trace_transpose]

/-- Evaluation of `wordTraceLR` on the empty list. -/
@[simp]
theorem wordTraceLR_nil : wordTraceLR [] = 2 := by
  rw [wordTraceLR_def, wordMatrixLR_nil, SpecialLinearGroup.coe_one, Matrix.trace_fin_two]
  decide

/-- The `LR`-word trace descended to cyclic necklaces (`Cycle ℕ`). -/
def cycleTraceLR (c : Cycle ℕ) : ℤ :=
  Quotient.liftOn' c wordTraceLR (fun _ _ h ↦ wordTraceLR_eq_of_isRotated h)

/-- Defining equation for `cycleTraceLR`. -/
theorem cycleTraceLR_def (c : Cycle ℕ) :
    cycleTraceLR c =
      Quotient.liftOn' c wordTraceLR (fun _ _ h ↦ wordTraceLR_eq_of_isRotated h) := by rfl

/-- Evaluation of `cycleTraceLR` on a list coerced to `Cycle ℕ`. -/
@[simp]
theorem cycleTraceLR_ofList (ns : List ℕ) : cycleTraceLR (ns : Cycle ℕ) = wordTraceLR ns := by rfl

/-- Evaluation of `cycleTraceLR` on the empty cycle. -/
@[simp]
theorem cycleTraceLR_nil : cycleTraceLR Cycle.nil = 2 := by
  rw [← Cycle.coe_nil, cycleTraceLR_ofList, wordTraceLR_nil]

/-- The zeroth block equals `matLR`. -/
theorem blockLR_zero : blockLR 0 = matLR := by
  rw [blockLR_def, pow_zero, mul_one, matLR_def]

/-- The first block equals `matL ^ 2 * matR ^ 2`. -/
theorem blockLR_one : blockLR 1 = matL ^ 2 * matR ^ 2 := by
  rw [blockLR_def, pow_one, matLR_def, sq, sq]
  group

/-- The trace of the singleton word `[0]` is `3`. -/
theorem wordTraceLR_singleton_zero : wordTraceLR [0] = 3 := by
  rw [wordTraceLR_def, wordMatrixLR_cons, wordMatrixLR_nil, mul_one, blockLR_zero, coe_matLR,
    Matrix.trace_fin_two]
  decide

/-- The trace of the singleton word `[1]` is `6`. -/
theorem wordTraceLR_singleton_one : wordTraceLR [1] = 6 := by
  rw [wordTraceLR_def, wordMatrixLR_cons, wordMatrixLR_nil, mul_one, blockLR_def, pow_one]
  simp only [SpecialLinearGroup.coe_mul, coe_matL, coe_matLR, coe_matR, Matrix.trace_fin_two]
  decide

/-- The trace of the singleton word `[2]` is `15`. -/
theorem wordTraceLR_singleton_two : wordTraceLR [2] = 15 := by
  rw [wordTraceLR_def, wordMatrixLR_cons, wordMatrixLR_nil, mul_one, blockLR_def, sq]
  simp only [SpecialLinearGroup.coe_mul, coe_matL, coe_matLR, coe_matR, Matrix.trace_fin_two]
  decide

/-- The trace of the two-block word `[1, 2]` is `87`. -/
theorem wordTraceLR_pair_one_two : wordTraceLR [1, 2] = 87 := by
  rw [wordTraceLR_def, wordMatrixLR_cons, wordMatrixLR_cons, wordMatrixLR_nil, mul_one,
    blockLR_def, blockLR_def, pow_one, sq]
  simp only [SpecialLinearGroup.coe_mul, coe_matL, coe_matLR, coe_matR, Matrix.trace_fin_two]
  decide

/-! ### Positivity, growth bounds, zero-one expansion, and modulo-3 divisibility -/

private theorem matLR_pow_bounds (n : ℕ) :
    let M : Matrix (Fin 2) (Fin 2) ℤ := ((matLR ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
    (n : ℤ) + 1 ≤ M 0 0 ∧ 0 ≤ M 0 1 ∧ 0 ≤ M 1 0 ∧ 1 ≤ M 1 1 := by
  induction n with
  | zero =>
    simp
  | succ k ih =>
    rcases ih with ⟨h00, h01, h10, h11⟩
    simp only [pow_succ', SpecialLinearGroup.coe_mul, coe_matLR, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Nat.cast_add, Nat.cast_one]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem blockLR_entry_eq (n : ℕ) :
    let M : Matrix (Fin 2) (Fin 2) ℤ := ((matLR ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
    (blockLR n : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = M 0 0 + M 0 1 + M 1 0 + M 1 1 ∧
    (blockLR n : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = M 0 1 + M 1 1 ∧
    (blockLR n : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = M 1 0 + M 1 1 ∧
    (blockLR n : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = M 1 1 := by
  rw [blockLR_def]
  simp only [SpecialLinearGroup.coe_mul, coe_matL, coe_matR, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Every entry of `blockLR n` is strictly positive. -/
theorem blockLR_entry_pos (n : ℕ) (i j : Fin 2) :
    0 < (blockLR n : Matrix (Fin 2) (Fin 2) ℤ) i j := by
  obtain ⟨h00, h01, h10, h11⟩ := matLR_pow_bounds n
  obtain ⟨e00, e01, e10, e11⟩ := blockLR_entry_eq n
  fin_cases i <;> fin_cases j <;> dsimp <;> linarith

private theorem mul_entry_pos_of_entry_pos {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : ∀ i j, 0 < A i j) (hB : ∀ i j, 0 < B i j) (i j : Fin 2) :
    0 < (A * B) i j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : 0 < A i 0 * B 0 j := mul_pos (hA i 0) (hB 0 j)
  have h2 : 0 < A i 1 * B 1 j := mul_pos (hA i 1) (hB 1 j)
  linarith

/-- Every entry of `wordMatrixLR ns` is strictly positive for nonempty `ns`. -/
theorem wordMatrixLR_entry_pos {ns : List ℕ} (hne : ns ≠ []) (i j : Fin 2) :
    0 < (wordMatrixLR ns : Matrix (Fin 2) (Fin 2) ℤ) i j := by
  induction ns generalizing i j with
  | nil => exact absurd rfl hne
  | cons n ns ih =>
    cases ns with
    | nil =>
      rw [wordMatrixLR_cons, wordMatrixLR_nil, mul_one]
      exact blockLR_entry_pos n i j
    | cons m ms =>
      rw [wordMatrixLR_cons, SpecialLinearGroup.coe_mul]
      exact mul_entry_pos_of_entry_pos (blockLR_entry_pos n)
        (fun a b ↦ ih (List.cons_ne_nil m ms) a b) i j

private theorem trace_blockLR_ge (n : ℕ) :
    (n : ℤ) + 3 ≤ (blockLR n : Matrix (Fin 2) (Fin 2) ℤ).trace := by
  obtain ⟨h00, h01, h10, h11⟩ := matLR_pow_bounds n
  obtain ⟨e00, _, _, e11⟩ := blockLR_entry_eq n
  rw [Matrix.trace_fin_two]
  linarith

private theorem trace_mul_ge_add_of_pos {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : ∀ i j, 0 < A i j) (hB : ∀ i j, 0 < B i j) :
    A.trace + B.trace ≤ (A * B).trace := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two,
    Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  have hA00 : 1 ≤ A 0 0 := hA 0 0
  have hA01 : 1 ≤ A 0 1 := hA 0 1
  have hA10 : 1 ≤ A 1 0 := hA 1 0
  have hA11 : 1 ≤ A 1 1 := hA 1 1
  have hB00 : 1 ≤ B 0 0 := hB 0 0
  have hB01 : 1 ≤ B 0 1 := hB 0 1
  have hB10 : 1 ≤ B 1 0 := hB 1 0
  have hB11 : 1 ≤ B 1 1 := hB 1 1
  nlinarith

private theorem sum_add_three_mul_length_le_wordTraceLR {ns : List ℕ} (hne : ns ≠ []) :
    (ns.sum : ℤ) + 3 * (ns.length : ℤ) ≤ wordTraceLR ns := by
  induction ns with
  | nil => exact absurd rfl hne
  | cons n ns ih =>
    cases ns with
    | nil =>
      simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil,
        mul_one, wordTraceLR_def, wordMatrixLR_cons, wordMatrixLR_nil]
      exact trace_blockLR_ge n
    | cons m ms =>
      have hne' : m :: ms ≠ [] := List.cons_ne_nil m ms
      have ih' := ih hne'
      have hstep := trace_mul_ge_add_of_pos (blockLR_entry_pos n) (wordMatrixLR_entry_pos hne')
      have hb := trace_blockLR_ge n
      rw [wordTraceLR_def, wordMatrixLR_cons, SpecialLinearGroup.coe_mul]
      rw [wordTraceLR_def] at ih'
      have hsum : ((n :: m :: ms).sum : ℤ) = (n : ℤ) + ((m :: ms).sum : ℤ) := by
        simp [List.sum_cons]
      have hlen : ((n :: m :: ms).length : ℤ) = ((m :: ms).length : ℤ) + 1 := by
        simp [List.length_cons]
      rw [hsum, hlen]
      linarith

/-- Every nonempty `LR`-word has trace at least `3`. -/
theorem three_le_wordTraceLR {ns : List ℕ} (hne : ns ≠ []) : 3 ≤ wordTraceLR ns := by
  have h := sum_add_three_mul_length_le_wordTraceLR hne
  have hlen : (1 : ℤ) ≤ (ns.length : ℤ) := by
    exact_mod_cast List.length_pos_iff.mpr hne
  have hsum : (0 : ℤ) ≤ (ns.sum : ℤ) := Nat.cast_nonneg _
  linarith

/-- The length of a nonempty exponent list is bounded above by `wordTraceLR ns`. -/
theorem length_le_wordTraceLR {ns : List ℕ} (hne : ns ≠ []) :
    (ns.length : ℤ) ≤ wordTraceLR ns := by
  have h := sum_add_three_mul_length_le_wordTraceLR hne
  have hlen : (0 : ℤ) ≤ (ns.length : ℤ) := Nat.cast_nonneg _
  have hsum : (0 : ℤ) ≤ (ns.sum : ℤ) := Nat.cast_nonneg _
  linarith

/-- The sum of a nonempty exponent list is bounded above by `wordTraceLR ns`. -/
theorem sum_le_wordTraceLR {ns : List ℕ} (hne : ns ≠ []) :
    (ns.sum : ℤ) ≤ wordTraceLR ns := by
  have h := sum_add_three_mul_length_le_wordTraceLR hne
  have hlen : (0 : ℤ) ≤ (ns.length : ℤ) := Nat.cast_nonneg _
  linarith

private theorem blockLR_entry00_ge_five {n : ℕ} (hn : 1 ≤ n) :
    5 ≤ (blockLR n : Matrix (Fin 2) (Fin 2) ℤ) 0 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨h00, h01, h10, h11⟩ := matLR_pow_bounds k
  obtain ⟨e00, _, _, _⟩ := blockLR_entry_eq (k + 1)
  rw [e00]
  simp only [pow_succ', SpecialLinearGroup.coe_mul, coe_matLR, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

private theorem trace_blockLR_ge_six {n : ℕ} (hn : 1 ≤ n) :
    6 ≤ (blockLR n : Matrix (Fin 2) (Fin 2) ℤ).trace := by
  have h00 := blockLR_entry00_ge_five hn
  have h11 : 1 ≤ (blockLR n : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := blockLR_entry_pos n 1 1
  rw [Matrix.trace_fin_two]
  linarith

private theorem trace_blockLR_ge_fifteen {n : ℕ} (hn : 2 ≤ n) :
    15 ≤ (blockLR n : Matrix (Fin 2) (Fin 2) ℤ).trace := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨h00, h01, h10, h11⟩ := matLR_pow_bounds k
  obtain ⟨e00, _, _, e11⟩ := blockLR_entry_eq (k + 2)
  have hsq : ((matLR ^ 2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![5, 3], ![3, 2]] := by
    rw [sq, SpecialLinearGroup.coe_mul, coe_matLR]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hsplit : matLR ^ (k + 2) = matLR ^ 2 * matLR ^ k := by
    rw [add_comm, pow_add]
  rw [Matrix.trace_fin_two, e00, e11, hsplit]
  simp only [SpecialLinearGroup.coe_mul, hsq, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

private theorem wordMatrixLR_entry00_ge_five {ns : List ℕ} (hne : ns ≠ [])
    (hpos : ∀ n ∈ ns, 1 ≤ n) :
    5 ≤ (wordMatrixLR ns : Matrix (Fin 2) (Fin 2) ℤ) 0 0 := by
  induction ns with
  | nil => exact absurd rfl hne
  | cons n ns ih =>
    cases ns with
    | nil =>
      rw [wordMatrixLR_cons, wordMatrixLR_nil, mul_one]
      exact blockLR_entry00_ge_five (hpos n List.mem_cons_self)
    | cons m ms =>
      have hne' : m :: ms ≠ [] := List.cons_ne_nil m ms
      have hA : 5 ≤ (blockLR n : Matrix (Fin 2) (Fin 2) ℤ) 0 0 :=
        blockLR_entry00_ge_five (hpos n List.mem_cons_self)
      have hB : 5 ≤ (wordMatrixLR (m :: ms) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 :=
        ih hne' (fun x hx ↦ hpos x (List.mem_cons_of_mem n hx))
      have hA01 : 1 ≤ (blockLR n : Matrix (Fin 2) (Fin 2) ℤ) 0 1 := blockLR_entry_pos n 0 1
      have hB10 : 1 ≤ (wordMatrixLR (m :: ms) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 :=
        wordMatrixLR_entry_pos hne' 1 0
      rw [wordMatrixLR_cons, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      nlinarith

/-- Every nonempty `LR`-word with positive exponents has trace at least `6`. -/
theorem six_le_wordTraceLR_of_pos {ns : List ℕ} (hne : ns ≠ [])
    (hpos : ∀ n ∈ ns, 1 ≤ n) : 6 ≤ wordTraceLR ns := by
  have h00 := wordMatrixLR_entry00_ge_five hne hpos
  have h11 : 1 ≤ (wordMatrixLR ns : Matrix (Fin 2) (Fin 2) ℤ) 1 1 :=
    wordMatrixLR_entry_pos hne 1 1
  rw [wordTraceLR_def, Matrix.trace_fin_two]
  linarith

/-- Every nonempty positive `LR`-word other than `[1]` has trace at least `15`. -/
theorem fifteen_le_wordTraceLR_of_pos_ne_singleton_one {ns : List ℕ} (hne : ns ≠ [])
    (hpos : ∀ n ∈ ns, 1 ≤ n) (hne1 : ns ≠ [1]) : 15 ≤ wordTraceLR ns := by
  cases ns with
  | nil => exact absurd rfl hne
  | cons n ns =>
    cases ns with
    | nil =>
      have hn1 : 1 ≤ n := hpos n List.mem_cons_self
      have hn_ne : n ≠ 1 := fun h ↦ hne1 (by rw [h])
      have hn2 : 2 ≤ n := by omega
      rw [wordTraceLR_def, wordMatrixLR_cons, wordMatrixLR_nil, mul_one]
      exact trace_blockLR_ge_fifteen hn2
    | cons m ms =>
      have hne' : m :: ms ≠ [] := List.cons_ne_nil m ms
      have hA00 : 5 ≤ (blockLR n : Matrix (Fin 2) (Fin 2) ℤ) 0 0 :=
        blockLR_entry00_ge_five (hpos n List.mem_cons_self)
      have hB00 : 5 ≤ (wordMatrixLR (m :: ms) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 :=
        wordMatrixLR_entry00_ge_five hne' (fun x hx ↦ hpos x (List.mem_cons_of_mem n hx))
      have hA01 : 1 ≤ (blockLR n : Matrix (Fin 2) (Fin 2) ℤ) 0 1 := blockLR_entry_pos n 0 1
      have hB10 : 1 ≤ (wordMatrixLR (m :: ms) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 :=
        wordMatrixLR_entry_pos hne' 1 0
      have h11 : 1 ≤ (wordMatrixLR (n :: m :: ms) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 :=
        wordMatrixLR_entry_pos hne 1 1
      rw [wordTraceLR_def, Matrix.trace_fin_two]
      have hmul00 : (wordMatrixLR (n :: m :: ms) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 =
          (blockLR n : Matrix (Fin 2) (Fin 2) ℤ) 0 0 *
            (wordMatrixLR (m :: ms) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 +
          (blockLR n : Matrix (Fin 2) (Fin 2) ℤ) 0 1 *
            (wordMatrixLR (m :: ms) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 := by
        rw [wordMatrixLR_cons, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      nlinarith

/-- Expands each positive exponent `n` into `n - 1` zeros followed by a single `1`. -/
def expandZeroOne (ns : List ℕ) : List ℕ :=
  ns.flatMap fun n ↦ List.replicate (n - 1) 0 ++ [1]

/-- Defining equation for `expandZeroOne`. -/
theorem expandZeroOne_def (ns : List ℕ) :
    expandZeroOne ns = ns.flatMap fun n ↦ List.replicate (n - 1) 0 ++ [1] := by rfl

/-- Evaluation of `expandZeroOne` on the empty list. -/
@[simp]
theorem expandZeroOne_nil : expandZeroOne [] = [] := by rfl

/-- Evaluation of `expandZeroOne` on a cons list. -/
@[simp]
theorem expandZeroOne_cons (n : ℕ) (ns : List ℕ) :
    expandZeroOne (n :: ns) = List.replicate (n - 1) 0 ++ 1 :: expandZeroOne ns := by
  rw [expandZeroOne_def, List.flatMap_cons, ← expandZeroOne_def, List.append_assoc,
    List.singleton_append]

/-- Evaluation of `expandZeroOne` on an appended list. -/
@[simp]
theorem expandZeroOne_append (xs ys : List ℕ) :
    expandZeroOne (xs ++ ys) = expandZeroOne xs ++ expandZeroOne ys := by
  rw [expandZeroOne_def, expandZeroOne_def, expandZeroOne_def, List.flatMap_append]

private theorem matR_mul_matLR_pow_mul_matL (k : ℕ) :
    matR * matLR ^ k * matL = matRL ^ (k + 1) := by
  induction k with
  | zero =>
    rw [pow_zero, mul_one, pow_one, matRL_def]
  | succ k ih =>
    calc
      matR * matLR ^ (k + 1) * matL
        = (matR * matLR ^ k * matL) * (matR * matL) := by
            rw [pow_succ, matLR_def]
            group
      _ = matRL ^ (k + 1 + 1) := by
            rw [ih, ← matRL_def, ← pow_succ]

private theorem wordMatrixLR_replicate_zero (k : ℕ) :
    wordMatrixLR (List.replicate k 0) = matLR ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, wordMatrixLR_cons, ih, blockLR_zero, pow_succ']

private theorem conj_expandZeroOne_single {n : ℕ} (hn : 1 ≤ n) :
    matR ^ 2 * wordMatrixLR (List.replicate (n - 1) 0 ++ [1]) * (matR ^ 2)⁻¹ = blockRL n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, wordMatrixLR_append, wordMatrixLR_replicate_zero,
    wordMatrixLR_cons, wordMatrixLR_nil, mul_one, blockLR_one, blockRL_def]
  calc
    matR ^ 2 * (matLR ^ k * (matL ^ 2 * matR ^ 2)) * (matR ^ 2)⁻¹
      = matR * (matR * matLR ^ k * matL) * matL := by
          rw [sq, sq]
          group
    _ = matR * matRL ^ (k + 1) * matL := by rw [matR_mul_matLR_pow_mul_matL]

private theorem conj_expandZeroOne {ns : List ℕ} (hpos : ∀ n ∈ ns, 1 ≤ n) :
    matR ^ 2 * wordMatrixLR (expandZeroOne ns) * (matR ^ 2)⁻¹ = wordMatrixRL ns := by
  induction ns with
  | nil =>
    rw [expandZeroOne_def, List.flatMap_nil, wordMatrixLR_nil, wordMatrixRL_nil]
    group
  | cons n ns ih =>
    rw [expandZeroOne_def, List.flatMap_cons, ← expandZeroOne_def, wordMatrixLR_append,
      wordMatrixRL_cons]
    calc
      matR ^ 2 * (wordMatrixLR (List.replicate (n - 1) 0 ++ [1]) *
          wordMatrixLR (expandZeroOne ns)) * (matR ^ 2)⁻¹
        = (matR ^ 2 * wordMatrixLR (List.replicate (n - 1) 0 ++ [1]) * (matR ^ 2)⁻¹) *
            (matR ^ 2 * wordMatrixLR (expandZeroOne ns) * (matR ^ 2)⁻¹) := by group
      _ = blockRL n * wordMatrixRL ns := by
            rw [conj_expandZeroOne_single (hpos n List.mem_cons_self),
              ih (fun x hx ↦ hpos x (List.mem_cons_of_mem n hx))]

/-- Expanding each positive exponent `n` into `n - 1` zeros and one `1` preserves the trace. -/
theorem wordTraceLR_expandZeroOne {ns : List ℕ} (hpos : ∀ n ∈ ns, 1 ≤ n) :
    wordTraceLR (expandZeroOne ns) = wordTraceLR ns := by
  symm
  rw [← wordTraceRL_eq_wordTraceLR, wordTraceRL_def, ← conj_expandZeroOne hpos]
  simp only [SpecialLinearGroup.coe_mul, wordTraceLR_def]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
    SpecialLinearGroup.coe_one, Matrix.one_mul]

private def mod3Hom : SL(2, ℤ) →* SL(2, ZMod 3) :=
  SpecialLinearGroup.map (Int.castRingHom (ZMod 3))

private def qMat : Bool → Bool → Matrix (Fin 2) (Fin 2) (ZMod 3)
  | false, false => 1
  | true, false => Matrix.of ![![2, 1], ![1, 1]]
  | false, true => Matrix.of ![![2, 2], ![2, 1]]
  | true, true => Matrix.of ![![0, 2], ![1, 0]]

private theorem mod3Hom_coe (A : SL(2, ℤ)) :
    (mod3Hom A : Matrix (Fin 2) (Fin 2) (ZMod 3)) =
      (A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod 3)) := rfl

private theorem mod3Hom_matLR :
    (mod3Hom matLR : Matrix (Fin 2) (Fin 2) (ZMod 3)) = qMat true false := by
  rw [mod3Hom_coe, coe_matLR]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private theorem mod3Hom_blockLR_one :
    (mod3Hom (blockLR 1) : Matrix (Fin 2) (Fin 2) (ZMod 3)) = qMat false true := by
  rw [mod3Hom_coe, blockLR_def, pow_one]
  simp only [SpecialLinearGroup.coe_mul, coe_matL, coe_matLR, coe_matR]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private theorem mod3Hom_matLR_sq : mod3Hom (matLR ^ 2) = -1 := by
  apply Subtype.ext
  rw [map_pow, SpecialLinearGroup.coe_pow, mod3Hom_matLR, SpecialLinearGroup.coe_neg,
    SpecialLinearGroup.coe_one, sq]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private theorem neg_one_pow_coe_zmod3 (m : ℕ) :
    (((-1 : SL(2, ZMod 3)) ^ m : SL(2, ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3)) =
      ((-1 : ZMod 3) ^ m) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, SpecialLinearGroup.coe_mul, ih, SpecialLinearGroup.coe_neg,
      SpecialLinearGroup.coe_one]
    simp [mul_comm]

private theorem mod3Hom_blockLR (n : ℕ) :
    ∃ s : ZMod 3, (s = 1 ∨ s = -1) ∧
      (mod3Hom (blockLR n) : Matrix (Fin 2) (Fin 2) (ZMod 3)) =
        s • qMat (decide (n % 2 = 0)) (decide (n % 2 = 1)) := by
  set q := n / 2 with hq
  set r := n % 2 with hr
  have hdiv : n = 2 * q + r := (Nat.div_add_mod n 2).symm
  have hpow : mod3Hom (matLR ^ (2 * q)) = (-1 : SL(2, ZMod 3)) ^ q := by
    rw [pow_mul, map_pow, mod3Hom_matLR_sq]
  have hs : (-1 : ZMod 3) ^ q = 1 ∨ (-1 : ZMod 3) ^ q = -1 := by
    rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
    · left; rw [hk, ← two_mul, pow_mul]; norm_num
    · right; rw [hk, pow_succ, pow_mul]; norm_num
  refine ⟨(-1 : ZMod 3) ^ q, hs, ?_⟩
  have hblk_mod :
      (mod3Hom (blockLR n) : Matrix (Fin 2) (Fin 2) (ZMod 3)) =
        ((-1 : ZMod 3) ^ q) •
          (mod3Hom (blockLR r) : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
    rw [blockLR_def, blockLR_def, hdiv, pow_add]
    simp only [map_mul, hpow, SpecialLinearGroup.coe_mul, neg_one_pow_coe_zmod3]
    simp
  rw [hblk_mod]
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · have hr0 : r = 0 := hr.trans h0
    simp only [hr0, decide_true, decide_false, zero_ne_one]
    rw [blockLR_zero, mod3Hom_matLR]
  · have hr1 : r = 1 := hr.trans h1
    simp only [hr1, decide_true, decide_false, one_ne_zero]
    rw [mod3Hom_blockLR_one]

private theorem qMat_mul_left (b : Bool) (e o : Bool) :
    ∃ t : ZMod 3, (t = 1 ∨ t = -1) ∧
      qMat b (!b) * qMat e o = t • qMat (xor b e) (xor (!b) o) := by
  cases b <;> cases e <;> cases o
  · exact ⟨1, Or.inl rfl, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨-1, Or.inr rfl, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨-1, Or.inr rfl, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨1, Or.inl rfl, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨1, Or.inl rfl, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨1, Or.inl rfl, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨-1, Or.inr rfl, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨-1, Or.inr rfl, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩

private theorem qMat_trace_zero {e o : Bool} (h : ¬ (e = false ∧ o = false)) :
    (qMat e o).trace = 0 := by
  cases e <;> cases o
  · exact absurd ⟨rfl, rfl⟩ h
  · rw [Matrix.trace_fin_two]; decide
  · rw [Matrix.trace_fin_two]; decide
  · rw [Matrix.trace_fin_two]; decide

private theorem mod3Hom_wordMatrixLR (ns : List ℕ) :
    ∃ s : ZMod 3, (s = 1 ∨ s = -1) ∧
      (mod3Hom (wordMatrixLR ns) : Matrix (Fin 2) (Fin 2) (ZMod 3)) =
        s • qMat (decide ((ns.countP (fun n ↦ n % 2 = 0)) % 2 = 1))
                 (decide ((ns.countP (fun n ↦ n % 2 = 1)) % 2 = 1)) := by
  induction ns with
  | nil =>
    exact ⟨1, Or.inl rfl, by simp [qMat]⟩
  | cons n ns ih =>
    obtain ⟨s1, hs1, h1⟩ := mod3Hom_blockLR n
    obtain ⟨s2, hs2, h2⟩ := ih
    have hb : decide (n % 2 = 1) = !decide (n % 2 = 0) := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    obtain ⟨t, ht, hmul⟩ := qMat_mul_left (decide (n % 2 = 0))
      (decide ((ns.countP (fun n ↦ n % 2 = 0)) % 2 = 1))
      (decide ((ns.countP (fun n ↦ n % 2 = 1)) % 2 = 1))
    refine ⟨s1 * s2 * t, ?_, ?_⟩
    · rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> rcases ht with rfl | rfl <;>
        simp
    · rw [wordMatrixLR_cons, map_mul, SpecialLinearGroup.coe_mul, h1, h2, hb]
      rw [Matrix.smul_mul, Matrix.mul_smul, hmul, smul_smul, smul_smul]
      congr 1
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn
      · have h0 : decide (n % 2 = 0) = true := by simp [hn]
        have h1' : decide (n % 2 = 1) = false := by simp [hn]
        simp only [List.countP_cons, h0, h1', Bool.true_xor, Bool.not_true, Bool.false_xor,
          ite_true]
        congr 1
        rcases Nat.mod_two_eq_zero_or_one (ns.countP fun n ↦ decide (n % 2 = 0)) with hm | hm <;>
          simp [Nat.add_mod, hm]
      · have h0 : decide (n % 2 = 0) = false := by simp [hn]
        have h1' : decide (n % 2 = 1) = true := by simp [hn]
        simp only [List.countP_cons, h0, h1', Bool.false_xor, Bool.not_false, Bool.true_xor,
          ite_true]
        congr 1
        rcases Nat.mod_two_eq_zero_or_one (ns.countP fun n ↦ decide (n % 2 = 1)) with hm | hm <;>
          simp [Nat.add_mod, hm]

/-- If the counts of even and odd exponents in `ns` are not both even, then `3 ∣ wordTraceLR ns`. -/
theorem three_dvd_wordTraceLR_of_not_both_even {ns : List ℕ}
    (h : ¬ (Even (ns.countP fun n ↦ n % 2 = 0) ∧ Even (ns.countP fun n ↦ n % 2 = 1))) :
    (3 : ℤ) ∣ wordTraceLR ns := by
  change ((3 : ℕ) : ℤ) ∣ wordTraceLR ns
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcast : (wordTraceLR ns : ZMod 3) =
      (mod3Hom (wordMatrixLR ns) : Matrix (Fin 2) (Fin 2) (ZMod 3)).trace := by
    rw [wordTraceLR_def, mod3Hom_coe]
    simp [Matrix.trace_fin_two]
  rw [hcast]
  obtain ⟨s, _, hs⟩ := mod3Hom_wordMatrixLR ns
  rw [hs, Matrix.trace_smul, smul_eq_mul, qMat_trace_zero, mul_zero]
  rintro ⟨he, ho⟩
  apply h
  refine ⟨?_, ?_⟩
  · rw [Nat.even_iff]
    have : (ns.countP fun n ↦ decide (n % 2 = 0)) % 2 ≠ 1 := by simpa using he
    omega
  · rw [Nat.even_iff]
    have : (ns.countP fun n ↦ decide (n % 2 = 1)) % 2 ≠ 1 := by simpa using ho
    omega

/-! ### Fricke trace identities and hyperbolic length `theta` -/

private theorem sl2_trace_inv (U : SL(2, ℤ)) :
    ((U⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace =
      (U : Matrix (Fin 2) (Fin 2) ℤ).trace := by
  rw [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two,
    Matrix.trace_fin_two]
  simp [add_comm]

private theorem sl2_trace_conj (U V : SL(2, ℤ)) :
    ((U * V * U⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace =
      (V : Matrix (Fin 2) (Fin 2) ℤ).trace := by
  simp only [SpecialLinearGroup.coe_mul]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
    SpecialLinearGroup.coe_one, Matrix.one_mul]

/-- The fundamental `SL(2, ℤ)` trace identity `tr(U V) + tr(U V⁻¹) = tr(U) tr(V)`. -/
theorem sl2_trace_mul_add_mul_inv (U V : SL(2, ℤ)) :
    ((U * V : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace +
      ((U * V⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace =
      ((U : Matrix (Fin 2) (Fin 2) ℤ).trace) * ((V : Matrix (Fin 2) (Fin 2) ℤ).trace) := by
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The Fricke trace identity for `U, V ∈ SL(2, ℤ)`. -/
theorem sl2_fricke_trace_identity (U V : SL(2, ℤ)) :
    ((U : Matrix (Fin 2) (Fin 2) ℤ).trace) ^ 2 +
      ((V : Matrix (Fin 2) (Fin 2) ℤ).trace) ^ 2 +
      ((U * V : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 -
      ((U : Matrix (Fin 2) (Fin 2) ℤ).trace) * ((V : Matrix (Fin 2) (Fin 2) ℤ).trace) *
        ((U * V : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace =
      ((U * V * U⁻¹ * V⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace + 2 := by
  have h1 := sl2_trace_mul_add_mul_inv (U * V * U⁻¹) V
  have h2 := sl2_trace_mul_add_mul_inv (U * V) (U⁻¹ * V)
  have h3 := sl2_trace_mul_add_mul_inv U U
  have h4 := sl2_trace_mul_add_mul_inv U V
  have hconj : ((U * V * U⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace =
      (V : Matrix (Fin 2) (Fin 2) ℤ).trace := sl2_trace_conj U V
  have hcancel1 : (U * V) * (U⁻¹ * V) = U * V * U⁻¹ * V := by group
  have hcancel2 : (U * V) * (U⁻¹ * V)⁻¹ = U * U := by group
  have hcancel3 : U * U⁻¹ = (1 : SL(2, ℤ)) := mul_inv_cancel U
  have hone : ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace = 2 := by
    rw [SpecialLinearGroup.coe_one, Matrix.trace_fin_two]
    decide
  have hinv_uv : ((U⁻¹ * V : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace =
      ((U * V⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace := by
    rw [← sl2_trace_inv (U⁻¹ * V)]
    have : (U⁻¹ * V)⁻¹ = V⁻¹ * U := by group
    rw [this, SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm, ← SpecialLinearGroup.coe_mul]
  rw [hconj] at h1
  rw [hcancel1, hcancel2, hinv_uv] at h2
  rw [hcancel3, hone] at h3
  have hprod :
      ((U * V : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace *
        ((U * V⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace =
      ((U : Matrix (Fin 2) (Fin 2) ℤ).trace) * ((V : Matrix (Fin 2) (Fin 2) ℤ).trace) *
        ((U * V : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace -
      ((U * V : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 := by
    have h4' : ((U * V⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace =
        ((U : Matrix (Fin 2) (Fin 2) ℤ).trace) * ((V : Matrix (Fin 2) (Fin 2) ℤ).trace) -
        ((U * V : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace := by linarith
    rw [h4']
    ring
  rw [hprod, ← sq] at h2
  rw [← sq] at h1 h3
  linarith

/-- Replacing `V` by `U * V` preserves the trace of the commutator `[U, V]`. -/
theorem sl2_trace_comm_mul_right (U V : SL(2, ℤ)) :
    ((U * (U * V) * U⁻¹ * (U * V)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace =
      ((U * V * U⁻¹ * V⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace := by
  have h : U * (U * V) * U⁻¹ * (U * V)⁻¹ = U * (U * V * U⁻¹ * V⁻¹) * U⁻¹ := by group
  rw [h, sl2_trace_conj]

/-- Replacing `U` by `U * V` preserves the trace of the commutator `[U, V]`. -/
theorem sl2_trace_comm_mul_left (U V : SL(2, ℤ)) :
    (((U * V) * V * (U * V)⁻¹ * V⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace =
      ((U * V * U⁻¹ * V⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace := by
  have h : (U * V) * V * (U * V)⁻¹ * V⁻¹ = U * V * U⁻¹ * V⁻¹ := by group
  rw [h]

/-- The hyperbolic translation length `θ(A) = 2 arcosh(tr(A) / 2)` for `A ∈ SL(2, ℤ)`. -/
noncomputable def theta (A : SL(2, ℤ)) : ℝ :=
  2 * Real.arcosh (((A : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ) / 2)

/-- Defining equation for `theta`. -/
theorem theta_def (A : SL(2, ℤ)) :
    theta A = 2 * Real.arcosh (((A : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ) / 2) := by rfl

/-- Recovery of the trace of `A` from `theta A` via `2 cosh(θ(A) / 2) = tr(A)` when `tr(A) ≥ 2`. -/
theorem two_mul_cosh_half_theta {A : SL(2, ℤ)}
    (h : (2 : ℤ) ≤ (A : Matrix (Fin 2) (Fin 2) ℤ).trace) :
    2 * Real.cosh (theta A / 2) = ((A : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ) := by
  rw [theta_def, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have h1 : (1 : ℝ) ≤ ((A : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ) / 2 := by
    have hR : (2 : ℝ) ≤ ((A : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ) := by exact_mod_cast h
    linarith
  rw [Real.cosh_arcosh h1]
  ring

/-- Equality of hyperbolic translation lengths `theta` is equivalent to equality of traces for
matrices of trace at least `2`. -/
theorem theta_eq_iff {A B : SL(2, ℤ)}
    (hA : (2 : ℤ) ≤ (A : Matrix (Fin 2) (Fin 2) ℤ).trace)
    (hB : (2 : ℤ) ≤ (B : Matrix (Fin 2) (Fin 2) ℤ).trace) :
    theta A = theta B ↔
      (A : Matrix (Fin 2) (Fin 2) ℤ).trace = (B : Matrix (Fin 2) (Fin 2) ℤ).trace := by
  constructor
  · intro h
    have hR : ((A : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ) =
        ((B : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ) := by
      rw [← two_mul_cosh_half_theta hA, ← two_mul_cosh_half_theta hB, h]
    exact_mod_cast hR
  · intro h
    rw [theta_def, theta_def, h]

end

end Papers.arxiv_2501_15550
