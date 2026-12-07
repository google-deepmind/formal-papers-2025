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

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.Rat
public import Papers.arxiv_2508_03857.TensorDecomposition

import Mathlib.Algebra.BigOperators.Fin

/-!
# Constructive Arithmetic Upper Bounds and Concrete Ring Verification

This module establishes the headline constructive complexity theorems of `arXiv:2508.03857v2`
and concrete verification witnesses over `ℤ`, `ℚ`, and the noncommutative matrix ring
`Matrix (Fin 2) (Fin 2) ℤ` (corresponding to the abstract, Sections 1–2 and 6–7, and Appendix A
Listing 1).

## Main declarations

* `Papers.arxiv_2508_03857.exists_exact_noncomm_3x3_scheme_rank23_add60`: existence of a
  well-formed straight-line program (`23` multiplications, `60` binary additions/subtractions,
  `83` total operations) and a ternary rank-23 bilinear scheme without change of basis computing
  exact `3 × 3` matrix multiplication over every associative ring `R` in any universe `u`.
* `Papers.arxiv_2508_03857.additive_cost_improves_prior_records`: comparison of the `60`-addition
  (`83`-operation) upper bound against the prior records of `61` additions (`84` operations) and
  `62` additions (`85` operations).
* `Papers.arxiv_2508_03857.sampleIntA`, `Papers.arxiv_2508_03857.sampleIntB`,
  `Papers.arxiv_2508_03857.fast3x3Rank23_sampleInt_eq_mul`: dense integer verification check.
* `Papers.arxiv_2508_03857.sampleRatA`, `Papers.arxiv_2508_03857.sampleRatB`,
  `Papers.arxiv_2508_03857.fast3x3Rank23_sampleRat_eq_mul`: rational verification check.
* `Papers.arxiv_2508_03857.sampleNoncommA`, `Papers.arxiv_2508_03857.sampleNoncommB`,
  `Papers.arxiv_2508_03857.fast3x3Rank23_sampleNoncomm_eq_mul`,
  `Papers.arxiv_2508_03857.sampleNoncomm_mul_ne_comm`: concrete verification over the
  noncommutative ring `Matrix (Fin 2) (Fin 2) ℤ` where `A * B ≠ B * A`.

## Source correspondence

* `main.tex` (`arXiv:2508.03857v2`):
  - Abstract & Section 1 (Introduction): constructive upper bound of `23` multiplications and `60`
    additions (`83` scalar operations) for general noncommutative `3 × 3` matrix multiplication
    without change of basis, improving `61` and `62`.
  - Section 2 (Neural Discovery Pipeline Overview) & Section 7 (Conclusion): ternary rank-23
    realization.
  - Appendix A: concrete numerical verification.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_03857

universe u

/-- Headline constructive upper bound: in every universe `u`, there exist a well-formed
straight-line arithmetic program `P` of multiplicative complexity `23`, additive complexity `60`,
and total arithmetic complexity `83`, together with a ternary rank-23 bilinear scheme `S` in the
standard entry basis, such that both `P` and `S` compute exact `3 × 3` matrix multiplication
`A * B` over every associative ring `R : Type u`. -/
theorem exists_exact_noncomm_3x3_scheme_rank23_add60 :
    ∃ (P : StraightLineProgram 18 9)
      (S : Matrix.BilinearMulScheme (Fin 3) (Fin 3) (Fin 3) 23),
      P.IsWellFormed ∧
      P.mulCount = 23 ∧
      P.addCount = 60 ∧
      P.arithCount = 83 ∧
      S.IsTernary ∧
      S.SatisfiesBrent ∧
      ∀ (R : Type u) [Ring R] (A B : Matrix (Fin 3) (Fin 3) R),
        P.evalMatrix3x3 A B = A * B ∧ S.eval A B = A * B := by
  refine ⟨stapleton60Program, stapleton60Scheme,
    stapleton60Program_isWellFormed,
    stapleton60Program_mulCount,
    stapleton60Program_addCount,
    stapleton60Program_arithCount,
    stapleton60Scheme_isTernary,
    stapleton60Scheme_satisfiesBrent, ?_⟩
  intro R _ A B
  exact ⟨stapleton60Program_evalMatrix3x3_eq_mul A B,
    stapleton60Scheme_isExact R A B⟩

/-- The `60`-addition, `23`-multiplication scheme strictly improves the previous additive
complexity records of `61` (with change of basis) and `62` (without change of basis), as well
as the corresponding total arithmetic operation counts `84` and `85`. -/
theorem additive_cost_improves_prior_records :
    stapleton60Program.addCount = 60 ∧
      stapleton60Program.addCount < 61 ∧
      stapleton60Program.addCount < 62 ∧
      stapleton60Program.arithCount = 83 ∧
      stapleton60Program.arithCount < 84 ∧
      stapleton60Program.arithCount < 85 := by
  rw [stapleton60Program_addCount, stapleton60Program_arithCount]
  decide

section ConcreteVerification

/-- Dense `3 × 3` integer test matrix `A` with entries in `[-9, 9]` (Listing 1 style). -/
def sampleIntA : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2  | 0, 1 => -3 | 0, 2 => 5
    | 1, 0 => -1 | 1, 1 => 4  | 1, 2 => -2
    | 2, 0 => 7  | 2, 1 => -6 | 2, 2 => 1

/-- Dense `3 × 3` integer test matrix `B` with entries in `[-9, 9]` (Listing 1 style). -/
def sampleIntB : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -4 | 0, 1 => 1  | 0, 2 => 3
    | 1, 0 => 2  | 1, 1 => -5 | 1, 2 => 6
    | 2, 0 => -1 | 2, 1 => 8  | 2, 2 => -7

/-- Exact verification of `fast3x3Rank23`, `stapleton60Program`, and `stapleton60Scheme` on
`sampleIntA` and `sampleIntB` over `ℤ`. -/
theorem fast3x3Rank23_sampleInt_eq_mul :
    fast3x3Rank23 sampleIntA sampleIntB = sampleIntA * sampleIntB ∧
      stapleton60Program.evalMatrix3x3 sampleIntA sampleIntB = sampleIntA * sampleIntB ∧
      stapleton60Scheme.eval sampleIntA sampleIntB = sampleIntA * sampleIntB :=
  ⟨fast3x3Rank23_eq_mul sampleIntA sampleIntB,
   stapleton60Program_evalMatrix3x3_eq_mul sampleIntA sampleIntB,
   stapleton60Scheme_isExact ℤ sampleIntA sampleIntB⟩

/-- Dense `3 × 3` rational test matrix `A`. -/
def sampleRatA : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 / 2  | 0, 1 => -3 / 4 | 0, 2 => 5 / 3
    | 1, 0 => -2 / 5 | 1, 1 => 7 / 2  | 1, 2 => -1 / 6
    | 2, 0 => 4 / 3  | 2, 1 => -5 / 2 | 2, 2 => 3 / 5

/-- Dense `3 × 3` rational test matrix `B`. -/
def sampleRatB : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -3 / 2 | 0, 1 => 1 / 3  | 0, 2 => 2 / 7
    | 1, 0 => 5 / 4  | 1, 1 => -1 / 2 | 1, 2 => 3 / 8
    | 2, 0 => -2 / 3 | 2, 1 => 4 / 5  | 2, 2 => -7 / 4

/-- Exact verification of `fast3x3Rank23` on `sampleRatA` and `sampleRatB` over `ℚ`. -/
theorem fast3x3Rank23_sampleRat_eq_mul :
    fast3x3Rank23 sampleRatA sampleRatB = sampleRatA * sampleRatB :=
  fast3x3Rank23_eq_mul sampleRatA sampleRatB

/-- Construct a `2 × 2` integer block matrix from its four entries. -/
def blockMat (a b c d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a | 0, 1 => b
    | 1, 0 => c | 1, 1 => d

/-- `3 × 3` block matrix `A` with entries in the noncommutative ring `Matrix (Fin 2) (Fin 2) ℤ`. -/
def sampleNoncommA : Matrix (Fin 3) (Fin 3) (Matrix (Fin 2) (Fin 2) ℤ) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => blockMat 1 2 0 1   | 0, 1 => blockMat 0 1 (-1) 0 | 0, 2 => blockMat 2 (-1) 1 3
    | 1, 0 => blockMat 1 0 3 (-1) | 1, 1 => blockMat 2 1 1 0   | 1, 2 => blockMat 0 (-2) 1 1
    | 2, 0 => blockMat (-1) 1 2 0 | 2, 1 => blockMat 1 3 0 (-2) | 2, 2 => blockMat 3 0 (-1) 2

/-- `3 × 3` block matrix `B` with entries in the noncommutative ring `Matrix (Fin 2) (Fin 2) ℤ`. -/
def sampleNoncommB : Matrix (Fin 3) (Fin 3) (Matrix (Fin 2) (Fin 2) ℤ) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => blockMat 0 1 1 0   | 0, 1 => blockMat 2 0 1 (-1) | 0, 2 => blockMat 1 (-1) 0 2
    | 1, 0 => blockMat 1 2 (-1) 1 | 1, 1 => blockMat 0 (-1) 2 1 | 1, 2 => blockMat 3 1 0 (-1)
    | 2, 0 => blockMat 2 0 0 (-1) | 2, 1 => blockMat (-1) 1 1 2 | 2, 2 => blockMat 0 2 (-1) 1

/-- Exact verification of `fast3x3Rank23`, `stapleton60Program`, and `stapleton60Scheme` on
noncommutative `2 × 2` integer block matrices `sampleNoncommA` and `sampleNoncommB`. -/
theorem fast3x3Rank23_sampleNoncomm_eq_mul :
    fast3x3Rank23 sampleNoncommA sampleNoncommB = sampleNoncommA * sampleNoncommB ∧
      stapleton60Program.evalMatrix3x3 sampleNoncommA sampleNoncommB =
        sampleNoncommA * sampleNoncommB ∧
      stapleton60Scheme.eval sampleNoncommA sampleNoncommB =
        sampleNoncommA * sampleNoncommB :=
  ⟨fast3x3Rank23_eq_mul sampleNoncommA sampleNoncommB,
   stapleton60Program_evalMatrix3x3_eq_mul sampleNoncommA sampleNoncommB,
   stapleton60Scheme_isExact (Matrix (Fin 2) (Fin 2) ℤ) sampleNoncommA sampleNoncommB⟩

/-- Non-vacuity witness confirming `sampleNoncommA` and `sampleNoncommB` do not commute. -/
theorem sampleNoncomm_mul_ne_comm :
    sampleNoncommA * sampleNoncommB ≠ sampleNoncommB * sampleNoncommA := by
  intro h
  have h00 : (sampleNoncommA * sampleNoncommB) 0 0 0 0 =
      (sampleNoncommB * sampleNoncommA) 0 0 0 0 :=
    congrFun (congrFun (congrFun (congrFun h 0) 0) 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, sampleNoncommA,
    sampleNoncommB, blockMat, Matrix.of_apply, Matrix.add_apply] at h00
  omega

end ConcreteVerification

end Papers.arxiv_2508_03857
