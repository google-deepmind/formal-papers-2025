module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Stapleton, "A 60-Addition, Rank-23
   Scheme for Exact 3x3 Matrix Multiplication", arXiv:2508.03857 (v2),
   https://arxiv.org/abs/2508.03857v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BilinearScheme
public import Papers.arxiv_2508_03857.Scheme60

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Ternary Rank-23 Trilinear Tensor Decomposition and Addition Reduction

This module extracts the explicit ternary weight matrices `(W_A, W_B, W_C)` with entries in
`{-1, 0, 1}` corresponding to Algorithm 1 Phase 3 and Section 5 of `arXiv:2508.03857v2`,
packaging them as a canonical
`Matrix.BilinearMulScheme (Fin 3) (Fin 3) (Fin 3) 23` (`stapleton60Scheme`).

We prove:
1. Every entry of `W_A`, `W_B`, and `W_C` lies in the ternary alphabet `{-1, 0, 1}`
   (`stapleton60Scheme_isTernary`).
2. Bilinear evaluation of `stapleton60Scheme` agrees identically with `fast3x3Rank23` over every
   associative ring `R` (`stapleton60Scheme_eval_eq_fast3x3Rank23`).
3. `stapleton60Scheme` satisfies all `3^6 = 729` Brent trilinear tensor equations
   (`stapleton60Scheme_satisfiesBrent`) and is universally exact over every associative ring `R`
   without a change of basis (`stapleton60Scheme_isExact`).
4. Without common-subexpression sharing, evaluating the `23` left forms, `23` right forms, and `9`
   output forms requires `97` binary additions/subtractions (`stapleton60Scheme_naiveAddCost`),
   whereas the `t_0..t_5`, `u_0..u_5`, and `v_0..v_8` intermediate variables of
   `stapleton60Program` reduce this cost by `37` additions down to `60`
   (`stapleton60_strictly_improves_naiveAddCost`).

## Main declarations

* `Papers.arxiv_2508_03857.stapleton60Scheme`: the rank-23 ternary `Matrix.BilinearMulScheme`
  realizing `fast3x3Rank23`.
* `Papers.arxiv_2508_03857.stapleton60Scheme_isTernary`: proof that all weights lie in
  `{-1, 0, 1}`.
* `Papers.arxiv_2508_03857.stapleton60Scheme_eval_eq_fast3x3Rank23`: exact equality between
  bilinear tensor evaluation and straight-line evaluation over any `[Ring R]`.
* `Papers.arxiv_2508_03857.stapleton60Scheme_satisfiesBrent`,
  `Papers.arxiv_2508_03857.stapleton60Scheme_isExact`: Brent trilinear identity and universal
  noncommutative exactness.
* `Papers.arxiv_2508_03857.stapleton60Scheme_naiveAddCost`,
  `Papers.arxiv_2508_03857.stapleton60_strictly_improves_naiveAddCost`: naive unshared addition
  cost (`97`) and strict reduction to `60` additions via shared intermediate linear forms.

## Source correspondence

* `main.tex` (`arXiv:2508.03857v2`):
  - Section 2 (Neural Discovery Pipeline Overview): ternary alphabet `{-1, 0, 1}` and weight
    matrices `W_A, W_B, W_C`.
  - Section 3 (Greedy-Potential Reduction Overview) & Section 4 (`\label{alg:pipeline}`, Phases
    3–4): signed incidence matrices in `{-1, 0, 1}` and addition-count reduction to `60`.
  - Section 5: explicit rank-23 scheme.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_03857

/-- Construct a `3 × 3` integer matrix from its nine entries in row-major order. -/
def mat3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
    | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12
    | 2, 0 => a20 | 2, 1 => a21 | 2, 2 => a22

/-- Left-factor ternary weight matrices `W_A` (`23` forms over `3 × 3` entries). -/
def stapletonWeightA : Fin 23 → Matrix (Fin 3) (Fin 3) ℤ
  | 0  => mat3 0 (-1) (-1) 0 0 0 0 0 0
  | 1  => mat3 0 0 0 (-1) 1 0 0 (-1) 0
  | 2  => mat3 0 1 0 (-1) 0 0 0 0 0
  | 3  => mat3 (-1) 0 0 1 0 0 0 0 0
  | 4  => mat3 0 0 0 0 0 (-1) 0 0 0
  | 5  => mat3 0 0 0 0 (-1) (-1) 0 1 1
  | 6  => mat3 0 0 0 0 0 0 0 0 (-1)
  | 7  => mat3 0 0 0 0 (-1) (-1) 0 1 0
  | 8  => mat3 0 0 0 0 0 0 0 (-1) 0
  | 9  => mat3 0 1 0 0 0 1 0 0 0
  | 10 => mat3 (-1) 0 0 1 0 0 (-1) 0 (-1)
  | 11 => mat3 0 0 0 0 0 0 (-1) 0 0
  | 12 => mat3 1 0 1 (-1) 0 (-1) 1 0 1
  | 13 => mat3 (-1) 1 0 0 0 0 0 0 0
  | 14 => mat3 0 0 0 (-1) 0 0 0 0 0
  | 15 => mat3 1 0 0 (-1) 0 0 1 0 0
  | 16 => mat3 0 0 0 0 0 0 0 1 0
  | 17 => mat3 0 1 1 0 0 0 0 0 0
  | 18 => mat3 0 0 0 0 0 0 (-1) 0 (-1)
  | 19 => mat3 0 (-1) 0 0 0 0 0 0 0
  | 20 => mat3 0 (-1) 0 0 1 0 0 0 0
  | 21 => mat3 0 0 0 0 (-1) (-1) 0 0 0
  | 22 => mat3 0 0 0 1 0 0 0 0 0
  | _  => 0

/-- Right-factor ternary weight matrices `W_B` (`23` forms over `3 × 3` entries). -/
def stapletonWeightB : Fin 23 → Matrix (Fin 3) (Fin 3) ℤ
  | 0  => mat3 0 0 0 0 0 0 0 (-1) 0
  | 1  => mat3 0 0 0 0 (-1) 0 0 1 0
  | 2  => mat3 1 1 (-1) 0 1 0 0 (-1) 0
  | 3  => mat3 (-1) 0 1 0 0 0 0 0 0
  | 4  => mat3 0 0 0 0 0 1 0 0 (-1)
  | 5  => mat3 0 0 0 0 0 0 0 1 0
  | 6  => mat3 0 0 (-1) 0 0 0 0 1 1
  | 7  => mat3 0 0 0 0 0 1 0 1 0
  | 8  => mat3 0 0 0 (-1) 0 0 0 0 0
  | 9  => mat3 0 0 0 0 0 (-1) (-1) 0 1
  | 10 => mat3 0 0 1 0 0 0 (-1) 0 0
  | 11 => mat3 0 1 0 0 0 0 0 0 0
  | 12 => mat3 0 0 0 0 0 0 (-1) 0 0
  | 13 => mat3 1 1 (-1) 0 0 0 0 0 0
  | 14 => mat3 0 0 1 0 0 0 0 0 0
  | 15 => mat3 1 0 0 0 0 0 (-1) 0 0
  | 16 => mat3 0 0 0 0 1 1 0 0 0
  | 17 => mat3 0 0 0 0 0 0 (-1) 0 1
  | 18 => mat3 0 0 1 0 0 0 0 0 0
  | 19 => mat3 (-1) (-1) 1 (-1) (-1) 1 1 1 (-1)
  | 20 => mat3 0 0 0 1 0 0 0 0 0
  | 21 => mat3 0 0 0 0 0 (-1) 0 0 0
  | 22 => mat3 0 1 0 0 1 0 0 (-1) 0
  | _  => 0

/-- Output recombination ternary weight matrices `W_C` (`23` forms over `3 × 3` entries). -/
def stapletonWeightC : Fin 23 → Matrix (Fin 3) (Fin 3) ℤ
  | 0  => mat3 0 1 0 0 0 0 0 0 0
  | 1  => mat3 0 0 0 0 (-1) 0 0 0 0
  | 2  => mat3 (-1) 1 0 (-1) 0 0 0 0 0
  | 3  => mat3 1 (-1) 0 0 0 0 (-1) 0 0
  | 4  => mat3 1 0 1 1 0 1 0 0 0
  | 5  => mat3 0 0 0 0 0 0 0 1 (-1)
  | 6  => mat3 0 0 0 0 0 0 0 0 (-1)
  | 7  => mat3 0 0 0 0 (-1) 0 0 (-1) 1
  | 8  => mat3 0 0 0 0 0 0 1 0 0
  | 9  => mat3 (-1) 0 (-1) (-1) 0 0 0 0 0
  | 10 => mat3 (-1) 0 (-1) 0 0 0 1 0 0
  | 11 => mat3 0 0 0 0 0 0 0 (-1) 0
  | 12 => mat3 (-1) 0 (-1) 0 0 0 0 0 0
  | 13 => mat3 0 (-1) 0 0 0 0 0 0 0
  | 14 => mat3 (-1) 0 (-1) (-1) 0 (-1) 0 0 0
  | 15 => mat3 0 0 0 0 0 0 1 0 0
  | 16 => mat3 0 0 0 0 1 0 0 1 0
  | 17 => mat3 0 0 1 0 0 0 0 0 0
  | 18 => mat3 1 0 1 0 0 0 (-1) 0 (-1)
  | 19 => mat3 1 0 0 1 0 0 0 0 0
  | 20 => mat3 0 0 0 1 0 0 0 0 0
  | 21 => mat3 0 0 0 0 (-1) 1 0 (-1) 1
  | 22 => mat3 (-1) 1 0 (-1) 1 0 0 0 0
  | _  => 0

/-- The rank-23 ternary bilinear matrix multiplication scheme `(W_A, W_B, W_C)` extracted from
`fast3x3Rank23` (Algorithm 1 Phase 3 and Section 5 of `arXiv:2508.03857v2`). -/
def stapleton60Scheme : Matrix.BilinearMulScheme (Fin 3) (Fin 3) (Fin 3) 23 where
  leftWeight := stapletonWeightA
  rightWeight := stapletonWeightB
  outWeight := stapletonWeightC

/-- Every weight in `W_A`, `W_B`, and `W_C` belongs to the ternary alphabet `{-1, 0, 1}`. -/
theorem stapleton60Scheme_isTernary : stapleton60Scheme.IsTernary := by
  refine ⟨?_, ?_, ?_⟩ <;> intro l x y <;> fin_cases l <;> fin_cases x <;> fin_cases y <;> decide

private def stapletonLeftExpr {R : Type*} [Ring R] (A : Matrix (Fin 3) (Fin 3) R) : Fin 23 → R
  | 0  => -A 0 1 - A 0 2
  | 1  => -A 1 0 + A 1 1 - A 2 1
  | 2  => A 0 1 - A 1 0
  | 3  => -A 0 0 + A 1 0
  | 4  => -A 1 2
  | 5  => -A 1 1 - A 1 2 + A 2 1 + A 2 2
  | 6  => -A 2 2
  | 7  => -A 1 1 - A 1 2 + A 2 1
  | 8  => -A 2 1
  | 9  => A 0 1 + A 1 2
  | 10 => -A 0 0 + A 1 0 - A 2 0 - A 2 2
  | 11 => -A 2 0
  | 12 => A 0 0 + A 0 2 - A 1 0 - A 1 2 + A 2 0 + A 2 2
  | 13 => -A 0 0 + A 0 1
  | 14 => -A 1 0
  | 15 => A 0 0 - A 1 0 + A 2 0
  | 16 => A 2 1
  | 17 => A 0 1 + A 0 2
  | 18 => -A 2 0 - A 2 2
  | 19 => -A 0 1
  | 20 => -A 0 1 + A 1 1
  | 21 => -A 1 1 - A 1 2
  | 22 => A 1 0
  | _  => 0

private def stapletonRightExpr {R : Type*} [Ring R] (B : Matrix (Fin 3) (Fin 3) R) : Fin 23 → R
  | 0  => -B 2 1
  | 1  => -B 1 1 + B 2 1
  | 2  => B 0 0 + B 0 1 - B 0 2 + B 1 1 - B 2 1
  | 3  => -B 0 0 + B 0 2
  | 4  => B 1 2 - B 2 2
  | 5  => B 2 1
  | 6  => -B 0 2 + B 2 1 + B 2 2
  | 7  => B 1 2 + B 2 1
  | 8  => -B 1 0
  | 9  => -B 1 2 - B 2 0 + B 2 2
  | 10 => B 0 2 - B 2 0
  | 11 => B 0 1
  | 12 => -B 2 0
  | 13 => B 0 0 + B 0 1 - B 0 2
  | 14 => B 0 2
  | 15 => B 0 0 - B 2 0
  | 16 => B 1 1 + B 1 2
  | 17 => -B 2 0 + B 2 2
  | 18 => B 0 2
  | 19 => -B 0 0 - B 0 1 + B 0 2 - B 1 0 - B 1 1 + B 1 2 + B 2 0 + B 2 1 - B 2 2
  | 20 => B 1 0
  | 21 => -B 1 2
  | 22 => B 0 1 + B 1 1 - B 2 1
  | _  => 0

private lemma neg_one_zsmul' {R : Type*} [Ring R] (x : R) : (-1 : ℤ) • x = -x := by
  simp

private def evalMat3Left {R : Type*} [Ring R] (M : Matrix (Fin 3) (Fin 3) ℤ)
    (A : Matrix (Fin 3) (Fin 3) R) : R :=
  M 0 0 • A 0 0 + M 0 1 • A 0 1 + M 0 2 • A 0 2 +
  M 1 0 • A 1 0 + M 1 1 • A 1 1 + M 1 2 • A 1 2 +
  M 2 0 • A 2 0 + M 2 1 • A 2 1 + M 2 2 • A 2 2

private lemma evalLeft_eq_evalMat3Left {R : Type*} [Ring R]
    (A : Matrix (Fin 3) (Fin 3) R) (l : Fin 23) :
    stapleton60Scheme.evalLeft A l = evalMat3Left (stapletonWeightA l) A := by
  simp only [Matrix.BilinearMulScheme.evalLeft_def, evalMat3Left, Fin.sum_univ_three,
    stapleton60Scheme, add_assoc]

private lemma evalMat3Left_mat3 {R : Type*} [Ring R] (A : Matrix (Fin 3) (Fin 3) R)
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℤ) (rhs : R)
    (h : a00 • A 0 0 + a01 • A 0 1 + a02 • A 0 2 +
         a10 • A 1 0 + a11 • A 1 1 + a12 • A 1 2 +
         a20 • A 2 0 + a21 • A 2 1 + a22 • A 2 2 = rhs) :
    evalMat3Left (mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22) A = rhs := h

private lemma stapleton60Scheme_evalLeft {R : Type*} [Ring R]
    (A : Matrix (Fin 3) (Fin 3) R) : ∀ l : Fin 23,
    stapleton60Scheme.evalLeft A l = stapletonLeftExpr A l
  | 0  => (evalLeft_eq_evalMat3Left A 0).trans <| evalMat3Left_mat3 A 0 (-1) (-1) 0 0 0 0 0 0 _ <|
      by simp [stapletonLeftExpr, sub_eq_add_neg]
  | 1  => (evalLeft_eq_evalMat3Left A 1).trans <| evalMat3Left_mat3 A 0 0 0 (-1) 1 0 0 (-1) 0 _ <|
      by simp [stapletonLeftExpr, sub_eq_add_neg]
  | 2  => (evalLeft_eq_evalMat3Left A 2).trans <| evalMat3Left_mat3 A 0 1 0 (-1) 0 0 0 0 0 _ <|
      by simp [stapletonLeftExpr, sub_eq_add_neg]
  | 3  => (evalLeft_eq_evalMat3Left A 3).trans <| evalMat3Left_mat3 A (-1) 0 0 1 0 0 0 0 0 _ <|
      by simp [stapletonLeftExpr]
  | 4  => (evalLeft_eq_evalMat3Left A 4).trans <| evalMat3Left_mat3 A 0 0 0 0 0 (-1) 0 0 0 _ <|
      by simp [stapletonLeftExpr]
  | 5  => (evalLeft_eq_evalMat3Left A 5).trans <| evalMat3Left_mat3 A 0 0 0 0 (-1) (-1) 0 1 1 _ <|
      by simp [stapletonLeftExpr, sub_eq_add_neg]
  | 6  => (evalLeft_eq_evalMat3Left A 6).trans <| evalMat3Left_mat3 A 0 0 0 0 0 0 0 0 (-1) _ <|
      by simp [stapletonLeftExpr]
  | 7  => (evalLeft_eq_evalMat3Left A 7).trans <| evalMat3Left_mat3 A 0 0 0 0 (-1) (-1) 0 1 0 _ <|
      by simp [stapletonLeftExpr, sub_eq_add_neg]
  | 8  => (evalLeft_eq_evalMat3Left A 8).trans <| evalMat3Left_mat3 A 0 0 0 0 0 0 0 (-1) 0 _ <|
      by simp [stapletonLeftExpr]
  | 9  => (evalLeft_eq_evalMat3Left A 9).trans <| evalMat3Left_mat3 A 0 1 0 0 0 1 0 0 0 _ <|
      by simp [stapletonLeftExpr]
  | 10 => (evalLeft_eq_evalMat3Left A 10).trans <|
      evalMat3Left_mat3 A (-1) 0 0 1 0 0 (-1) 0 (-1) _ <|
      by simp [stapletonLeftExpr, sub_eq_add_neg]
  | 11 => (evalLeft_eq_evalMat3Left A 11).trans <| evalMat3Left_mat3 A 0 0 0 0 0 0 (-1) 0 0 _ <|
      by simp [stapletonLeftExpr]
  | 12 => (evalLeft_eq_evalMat3Left A 12).trans <|
      evalMat3Left_mat3 A 1 0 1 (-1) 0 (-1) 1 0 1 _ <|
      by simp [stapletonLeftExpr, sub_eq_add_neg]
  | 13 => (evalLeft_eq_evalMat3Left A 13).trans <| evalMat3Left_mat3 A (-1) 1 0 0 0 0 0 0 0 _ <|
      by simp [stapletonLeftExpr]
  | 14 => (evalLeft_eq_evalMat3Left A 14).trans <| evalMat3Left_mat3 A 0 0 0 (-1) 0 0 0 0 0 _ <|
      by simp [stapletonLeftExpr]
  | 15 => (evalLeft_eq_evalMat3Left A 15).trans <| evalMat3Left_mat3 A 1 0 0 (-1) 0 0 1 0 0 _ <|
      by simp [stapletonLeftExpr, sub_eq_add_neg]
  | 16 => (evalLeft_eq_evalMat3Left A 16).trans <| evalMat3Left_mat3 A 0 0 0 0 0 0 0 1 0 _ <|
      by simp [stapletonLeftExpr]
  | 17 => (evalLeft_eq_evalMat3Left A 17).trans <| evalMat3Left_mat3 A 0 1 1 0 0 0 0 0 0 _ <|
      by simp [stapletonLeftExpr]
  | 18 => (evalLeft_eq_evalMat3Left A 18).trans <| evalMat3Left_mat3 A 0 0 0 0 0 0 (-1) 0 (-1) _ <|
      by simp [stapletonLeftExpr, sub_eq_add_neg]
  | 19 => (evalLeft_eq_evalMat3Left A 19).trans <| evalMat3Left_mat3 A 0 (-1) 0 0 0 0 0 0 0 _ <|
      by simp [stapletonLeftExpr]
  | 20 => (evalLeft_eq_evalMat3Left A 20).trans <| evalMat3Left_mat3 A 0 (-1) 0 0 1 0 0 0 0 _ <|
      by simp [stapletonLeftExpr]
  | 21 => (evalLeft_eq_evalMat3Left A 21).trans <| evalMat3Left_mat3 A 0 0 0 0 (-1) (-1) 0 0 0 _ <|
      by simp [stapletonLeftExpr, sub_eq_add_neg]
  | 22 => (evalLeft_eq_evalMat3Left A 22).trans <| evalMat3Left_mat3 A 0 0 0 1 0 0 0 0 0 _ <|
      by simp [stapletonLeftExpr]
  | ⟨k + 23, hk⟩ => absurd hk (by omega)

private def evalMat3Right {R : Type*} [Ring R] (M : Matrix (Fin 3) (Fin 3) ℤ)
    (B : Matrix (Fin 3) (Fin 3) R) : R :=
  M 0 0 • B 0 0 + M 0 1 • B 0 1 + M 0 2 • B 0 2 +
  M 1 0 • B 1 0 + M 1 1 • B 1 1 + M 1 2 • B 1 2 +
  M 2 0 • B 2 0 + M 2 1 • B 2 1 + M 2 2 • B 2 2

private lemma evalRight_eq_evalMat3Right {R : Type*} [Ring R]
    (B : Matrix (Fin 3) (Fin 3) R) (l : Fin 23) :
    stapleton60Scheme.evalRight B l = evalMat3Right (stapletonWeightB l) B := by
  simp only [Matrix.BilinearMulScheme.evalRight_def, evalMat3Right, Fin.sum_univ_three,
    stapleton60Scheme, add_assoc]

private lemma evalMat3Right_mat3 {R : Type*} [Ring R] (B : Matrix (Fin 3) (Fin 3) R)
    (b00 b01 b02 b10 b11 b12 b20 b21 b22 : ℤ) (rhs : R)
    (h : b00 • B 0 0 + b01 • B 0 1 + b02 • B 0 2 +
         b10 • B 1 0 + b11 • B 1 1 + b12 • B 1 2 +
         b20 • B 2 0 + b21 • B 2 1 + b22 • B 2 2 = rhs) :
    evalMat3Right (mat3 b00 b01 b02 b10 b11 b12 b20 b21 b22) B = rhs := h

private lemma stapleton60Scheme_evalRight {R : Type*} [Ring R]
    (B : Matrix (Fin 3) (Fin 3) R) : ∀ l : Fin 23,
    stapleton60Scheme.evalRight B l = stapletonRightExpr B l
  | 0  => (evalRight_eq_evalMat3Right B 0).trans <| evalMat3Right_mat3 B 0 0 0 0 0 0 0 (-1) 0 _ <|
      by simp [stapletonRightExpr]
  | 1  => (evalRight_eq_evalMat3Right B 1).trans <| evalMat3Right_mat3 B 0 0 0 0 (-1) 0 0 1 0 _ <|
      by simp [stapletonRightExpr]
  | 2  => (evalRight_eq_evalMat3Right B 2).trans <|
      evalMat3Right_mat3 B 1 1 (-1) 0 1 0 0 (-1) 0 _ <|
      by simp [stapletonRightExpr, sub_eq_add_neg]
  | 3  => (evalRight_eq_evalMat3Right B 3).trans <| evalMat3Right_mat3 B (-1) 0 1 0 0 0 0 0 0 _ <|
      by simp [stapletonRightExpr]
  | 4  => (evalRight_eq_evalMat3Right B 4).trans <| evalMat3Right_mat3 B 0 0 0 0 0 1 0 0 (-1) _ <|
      by simp [stapletonRightExpr, sub_eq_add_neg]
  | 5  => (evalRight_eq_evalMat3Right B 5).trans <| evalMat3Right_mat3 B 0 0 0 0 0 0 0 1 0 _ <|
      by simp [stapletonRightExpr]
  | 6  => (evalRight_eq_evalMat3Right B 6).trans <| evalMat3Right_mat3 B 0 0 (-1) 0 0 0 0 1 1 _ <|
      by simp [stapletonRightExpr]
  | 7  => (evalRight_eq_evalMat3Right B 7).trans <| evalMat3Right_mat3 B 0 0 0 0 0 1 0 1 0 _ <|
      by simp [stapletonRightExpr]
  | 8  => (evalRight_eq_evalMat3Right B 8).trans <| evalMat3Right_mat3 B 0 0 0 (-1) 0 0 0 0 0 _ <|
      by simp [stapletonRightExpr]
  | 9  => (evalRight_eq_evalMat3Right B 9).trans <|
      evalMat3Right_mat3 B 0 0 0 0 0 (-1) (-1) 0 1 _ <|
      by simp [stapletonRightExpr, sub_eq_add_neg]
  | 10 => (evalRight_eq_evalMat3Right B 10).trans <| evalMat3Right_mat3 B 0 0 1 0 0 0 (-1) 0 0 _ <|
      by simp [stapletonRightExpr, sub_eq_add_neg]
  | 11 => (evalRight_eq_evalMat3Right B 11).trans <| evalMat3Right_mat3 B 0 1 0 0 0 0 0 0 0 _ <|
      by simp [stapletonRightExpr]
  | 12 => (evalRight_eq_evalMat3Right B 12).trans <| evalMat3Right_mat3 B 0 0 0 0 0 0 (-1) 0 0 _ <|
      by simp [stapletonRightExpr]
  | 13 => (evalRight_eq_evalMat3Right B 13).trans <| evalMat3Right_mat3 B 1 1 (-1) 0 0 0 0 0 0 _ <|
      by simp [stapletonRightExpr, sub_eq_add_neg]
  | 14 => (evalRight_eq_evalMat3Right B 14).trans <| evalMat3Right_mat3 B 0 0 1 0 0 0 0 0 0 _ <|
      by simp [stapletonRightExpr]
  | 15 => (evalRight_eq_evalMat3Right B 15).trans <| evalMat3Right_mat3 B 1 0 0 0 0 0 (-1) 0 0 _ <|
      by simp [stapletonRightExpr, sub_eq_add_neg]
  | 16 => (evalRight_eq_evalMat3Right B 16).trans <| evalMat3Right_mat3 B 0 0 0 0 1 1 0 0 0 _ <|
      by simp [stapletonRightExpr]
  | 17 => (evalRight_eq_evalMat3Right B 17).trans <| evalMat3Right_mat3 B 0 0 0 0 0 0 (-1) 0 1 _ <|
      by simp [stapletonRightExpr]
  | 18 => (evalRight_eq_evalMat3Right B 18).trans <| evalMat3Right_mat3 B 0 0 1 0 0 0 0 0 0 _ <|
      by simp [stapletonRightExpr]
  | 19 => (evalRight_eq_evalMat3Right B 19).trans <|
      evalMat3Right_mat3 B (-1) (-1) 1 (-1) (-1) 1 1 1 (-1) _ <|
      by simp [stapletonRightExpr, sub_eq_add_neg]
  | 20 => (evalRight_eq_evalMat3Right B 20).trans <| evalMat3Right_mat3 B 0 0 0 1 0 0 0 0 0 _ <|
      by simp [stapletonRightExpr]
  | 21 => (evalRight_eq_evalMat3Right B 21).trans <| evalMat3Right_mat3 B 0 0 0 0 0 (-1) 0 0 0 _ <|
      by simp [stapletonRightExpr]
  | 22 => (evalRight_eq_evalMat3Right B 22).trans <| evalMat3Right_mat3 B 0 1 0 0 1 0 0 (-1) 0 _ <|
      by simp [stapletonRightExpr, sub_eq_add_neg]
  | ⟨k + 23, hk⟩ => absurd hk (by omega)

private def stapletonOutSum {R : Type*} [Ring R] (P : Fin 23 → R) : Fin 3 → Fin 3 → R
  | 0, 0 =>
      -P 2 + P 3 + P 4 - P 9 - P 10 - P 12 - P 14 + P 18 + P 19 - P 22
  | 0, 1 =>
      P 0 + P 2 - P 3 - P 13 + P 22
  | 0, 2 =>
      P 4 - P 9 - P 10 - P 12 - P 14 + P 17 + P 18
  | 1, 0 =>
      -P 2 + P 4 - P 9 - P 14 + P 19 + P 20 - P 22
  | 1, 1 =>
      -P 1 - P 7 + P 16 - P 21 + P 22
  | 1, 2 =>
      P 4 - P 14 + P 21
  | 2, 0 =>
      -P 3 + P 8 + P 10 + P 15 - P 18
  | 2, 1 =>
      P 5 - P 7 - P 11 + P 16 - P 21
  | 2, 2 =>
      -P 5 - P 6 + P 7 - P 18 + P 21

private lemma sum_fin23 {M : Type*} [AddCommMonoid M] (f : Fin 23 → M) :
    ∑ l : Fin 23, f l =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 +
      f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

private lemma weightC_smul {R : Type*} [Ring R] (l : Fin 23) (i j : Fin 3) (x : R) :
    stapleton60Scheme.outWeight l i j • x = stapletonWeightC l i j • x := rfl

private lemma stapleton60Scheme_eval_eq_outSum {R : Type*} [Ring R]
    (A B : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) :
    stapleton60Scheme.eval A B i j =
      stapletonOutSum (fun l ↦ stapletonLeftExpr A l * stapletonRightExpr B l) i j := by
  rw [Matrix.BilinearMulScheme.eval_apply]
  simp only [stapleton60Scheme_evalLeft, stapleton60Scheme_evalRight, weightC_smul, sum_fin23]
  fin_cases i <;> fin_cases j <;>
    simp only [stapletonWeightC, mat3, Matrix.of_apply, stapletonOutSum, one_zsmul,
      neg_one_zsmul', zero_zsmul, add_zero, zero_add, sub_eq_add_neg, add_assoc]

/-- Evaluating the rank-23 bilinear scheme `stapleton60Scheme` reproduces `fast3x3Rank23` entrywise
over every associative ring `R`. -/
theorem stapleton60Scheme_eval_eq_fast3x3Rank23 {R : Type*} [Ring R]
    (A B : Matrix (Fin 3) (Fin 3) R) :
    stapleton60Scheme.eval A B = fast3x3Rank23 A B := by
  ext i j
  rw [stapleton60Scheme_eval_eq_outSum]
  fin_cases i <;> fin_cases j <;>
    simp only [stapletonOutSum, fast3x3Rank23_apply, vVars_def, mProducts_def, tVars_def,
      uVars_def, stapletonLeftExpr, stapletonRightExpr, sub_eq_add_neg, neg_add_rev, neg_neg,
      mul_add, add_mul, mul_neg, neg_mul] <;>
    abel

/-- `stapleton60Scheme` satisfies all `729` Brent trilinear tensor equations. -/
theorem stapleton60Scheme_satisfiesBrent : stapleton60Scheme.SatisfiesBrent := by
  rw [Matrix.BilinearMulScheme.satisfiesBrent_iff_isExact.{0, 0, 0, 0}]
  intro R _ A B
  rw [stapleton60Scheme_eval_eq_fast3x3Rank23, fast3x3Rank23_eq_mul]

/-- `stapleton60Scheme` is universally exact across all associative rings without a change of
basis. -/
theorem stapleton60Scheme_isExact : stapleton60Scheme.IsExact :=
  Matrix.BilinearMulScheme.isExact_of_satisfiesBrent stapleton60Scheme_satisfiesBrent

/-- Without common-subexpression sharing across `t_0..t_5`, `u_0..u_5`, and `v_0..v_8`, evaluating
`stapleton60Scheme` requires `97` binary additions/subtractions. -/
theorem stapleton60Scheme_naiveAddCost : stapleton60Scheme.naiveAddCost = 97 := by
  decide

/-- The `t_0..t_5`, `u_0..u_5`, and `v_0..v_8` intermediate linear forms in `stapleton60Program`
strictly reduce the binary addition/subtraction count from `97` down to `60`. -/
theorem stapleton60_strictly_improves_naiveAddCost :
    stapleton60Program.addCount < stapleton60Scheme.naiveAddCost := by
  rw [stapleton60Program_addCount, stapleton60Scheme_naiveAddCost]
  decide

end Papers.arxiv_2508_03857
