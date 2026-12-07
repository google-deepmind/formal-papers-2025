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

public import Papers.arxiv_2508_03857.StraightLineProgram

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# The 60-Addition, Rank-23 Scheme for Exact 3×3 Matrix Multiplication

This module formalizes the exact 83-operation straight-line program (`stapleton60Program`) and
direct symbolic evaluation (`fast3x3Rank23`) from Section 5 and
Appendix A of `arXiv:2508.03857v2`, proving:

1. `stapleton60Program` is well-formed (`stapleton60Program_isWellFormed`), performs exactly `23`
   scalar multiplications (`stapleton60Program_mulCount`), `60` binary scalar additions/subtractions
   (`stapleton60Program_addCount`), and `83` total binary scalar arithmetic operations
   (`stapleton60Program_arithCount`).
2. Executing `stapleton60Program` over any associative (possibly noncommutative) ring `R` yields
   `fast3x3Rank23 A B` (`stapleton60Program_evalMatrix3x3`).
3. `fast3x3Rank23 A B = A * B` holds identically for all `3 × 3` matrices `A, B` over every
   associative ring `R` without a change of basis (`fast3x3Rank23_eq_mul`).

## Main declarations

* `Papers.arxiv_2508_03857.fast3x3Rank23`: direct evaluation of the 60-addition, rank-23
  straight-line scheme from Section 5 and Listing 1 over any `[Ring R]`.
* `Papers.arxiv_2508_03857.stapleton60Program`: the explicit 111-instruction (`23` `mul`, `60`
  `add`/`sub`, `28` `neg`) `StraightLineProgram 18 9`.
* `Papers.arxiv_2508_03857.stapleton60Program_isWellFormed`,
  `Papers.arxiv_2508_03857.stapleton60Program_mulCount`,
  `Papers.arxiv_2508_03857.stapleton60Program_addCount`,
  `Papers.arxiv_2508_03857.stapleton60Program_arithCount`: exact operation counts.
* `Papers.arxiv_2508_03857.stapleton60Program_evalMatrix3x3`,
  `Papers.arxiv_2508_03857.fast3x3Rank23_eq_mul`,
  `Papers.arxiv_2508_03857.stapleton60Program_evalMatrix3x3_eq_mul`: algebraic exactness over
  arbitrary noncommutative rings `R`.

## Source correspondence

* `main.tex` (`arXiv:2508.03857v2`):
  - Section 5 (`\label{sec:latex-algo}`, lines 145–237): equations for `t_0..t_5`, `u_0..u_5`,
    `M_0..M_{22}`, `v_0..v_8`, and `C`.
  - Appendix A (`\label{sec:python-verify}`, lines 263–362):
    `fast_3x3_rank23`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_03857

section DirectEval

variable {R : Type*} [Ring R]

/-- Left pre-additions `t_0, ..., t_5` on the flattened entries `A_0, ..., A_8` of `A`. -/
def tVars (A : Matrix (Fin 3) (Fin 3) R) : Fin 6 → R
  | 0 => A 0 0 - A 1 0
  | 1 => A 1 1 + A 1 2
  | 2 => A 2 0 + A 2 2
  | 3 => A 0 1 + A 0 2
  | 4 => A 2 1 - (A 1 1 + A 1 2)
  | 5 => (A 0 0 - A 1 0) + (A 2 0 + A 2 2)

/-- Right pre-additions `u_0, ..., u_5` on the flattened entries `B_0, ..., B_8` of `B`. -/
def uVars (B : Matrix (Fin 3) (Fin 3) R) : Fin 6 → R
  | 0 => B 0 0 - B 0 2
  | 1 => B 1 1 - B 2 1
  | 2 => B 0 1 + (B 0 0 - B 0 2)
  | 3 => B 1 2 - B 2 2
  | 4 => B 2 0 + (B 1 2 - B 2 2)
  | 5 => (B 1 1 - B 2 1) + (B 0 1 + (B 0 0 - B 0 2))

/-- The `23` bilinear scalar products `M_0, ..., M_{22}` of the scheme (Section 5 / Listing 1). -/
def mProducts (A B : Matrix (Fin 3) (Fin 3) R) : Fin 23 → R
  | 0  => (-tVars A 3) * (-B 2 1)
  | 1  => (-A 1 0 + A 1 1 - A 2 1) * (-uVars B 1)
  | 2  => (A 0 1 - A 1 0) * uVars B 5
  | 3  => (-tVars A 0) * (-uVars B 0)
  | 4  => (-A 1 2) * uVars B 3
  | 5  => (A 2 2 + tVars A 4) * B 2 1
  | 6  => (-A 2 2) * (-B 0 2 + B 2 1 + B 2 2)
  | 7  => tVars A 4 * (B 1 2 + B 2 1)
  | 8  => (-A 2 1) * (-B 1 0)
  | 9  => (A 0 1 + A 1 2) * (-uVars B 4)
  | 10 => (-tVars A 5) * (B 0 2 - B 2 0)
  | 11 => (-A 2 0) * B 0 1
  | 12 => (A 0 2 - A 1 2 + tVars A 5) * (-B 2 0)
  | 13 => (-A 0 0 + A 0 1) * uVars B 2
  | 14 => (-A 1 0) * B 0 2
  | 15 => (A 2 0 + tVars A 0) * (B 0 0 - B 2 0)
  | 16 => A 2 1 * (B 1 1 + B 1 2)
  | 17 => tVars A 3 * (-B 2 0 + B 2 2)
  | 18 => (-tVars A 2) * B 0 2
  | 19 => (-A 0 1) * (-B 1 0 + uVars B 4 - uVars B 5)
  | 20 => (-A 0 1 + A 1 1) * B 1 0
  | 21 => (-tVars A 1) * (-B 1 2)
  | 22 => A 1 0 * (B 0 1 + uVars B 1)
  | _  => 0

/-- Output intermediate aggregates `v_0, ..., v_8` built from `M_0, ..., M_{22}`. -/
def vVars (A B : Matrix (Fin 3) (Fin 3) R) : Fin 9 → R
  | 0 => mProducts A B 4 - mProducts A B 14
  | 1 => mProducts A B 2 + mProducts A B 22
  | 2 => mProducts A B 7 + mProducts A B 21
  | 3 => mProducts A B 9 - (mProducts A B 4 - mProducts A B 14)
  | 4 => mProducts A B 10 - mProducts A B 18
  | 5 => mProducts A B 3 - (mProducts A B 2 + mProducts A B 22)
  | 6 => mProducts A B 5 - (mProducts A B 7 + mProducts A B 21)
  | 7 => mProducts A B 12 + (mProducts A B 9 - (mProducts A B 4 - mProducts A B 14))
  | 8 => (mProducts A B 10 - mProducts A B 18) +
      (mProducts A B 12 + (mProducts A B 9 - (mProducts A B 4 - mProducts A B 14)))

/-- Direct evaluation of the 60-addition, rank-23 `3 × 3` matrix multiplication scheme
(`fast_3x3_rank23` in Appendix A Listing 1 and Section 5) over any associative ring `R`. -/
def fast3x3Rank23 (A B : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => mProducts A B 19 + vVars A B 5 - vVars A B 8
    | 0, 1 => mProducts A B 0 - mProducts A B 13 - vVars A B 5
    | 0, 2 => mProducts A B 17 - vVars A B 8
    | 1, 0 => mProducts A B 19 + mProducts A B 20 - vVars A B 1 - vVars A B 3
    | 1, 1 => -mProducts A B 1 + mProducts A B 16 + mProducts A B 22 - vVars A B 2
    | 1, 2 => mProducts A B 21 + vVars A B 0
    | 2, 0 => -mProducts A B 3 + mProducts A B 8 + mProducts A B 15 + vVars A B 4
    | 2, 1 => -mProducts A B 11 + mProducts A B 16 + vVars A B 6
    | 2, 2 => -mProducts A B 6 - mProducts A B 18 - vVars A B 6

theorem tVars_def (A : Matrix (Fin 3) (Fin 3) R) :
    tVars A = fun
      | 0 => A 0 0 - A 1 0
      | 1 => A 1 1 + A 1 2
      | 2 => A 2 0 + A 2 2
      | 3 => A 0 1 + A 0 2
      | 4 => A 2 1 - (A 1 1 + A 1 2)
      | 5 => (A 0 0 - A 1 0) + (A 2 0 + A 2 2) :=
  rfl

theorem uVars_def (B : Matrix (Fin 3) (Fin 3) R) :
    uVars B = fun
      | 0 => B 0 0 - B 0 2
      | 1 => B 1 1 - B 2 1
      | 2 => B 0 1 + (B 0 0 - B 0 2)
      | 3 => B 1 2 - B 2 2
      | 4 => B 2 0 + (B 1 2 - B 2 2)
      | 5 => (B 1 1 - B 2 1) + (B 0 1 + (B 0 0 - B 0 2)) :=
  rfl

theorem mProducts_def (A B : Matrix (Fin 3) (Fin 3) R) :
    mProducts A B = fun
      | 0  => (-tVars A 3) * (-B 2 1)
      | 1  => (-A 1 0 + A 1 1 - A 2 1) * (-uVars B 1)
      | 2  => (A 0 1 - A 1 0) * uVars B 5
      | 3  => (-tVars A 0) * (-uVars B 0)
      | 4  => (-A 1 2) * uVars B 3
      | 5  => (A 2 2 + tVars A 4) * B 2 1
      | 6  => (-A 2 2) * (-B 0 2 + B 2 1 + B 2 2)
      | 7  => tVars A 4 * (B 1 2 + B 2 1)
      | 8  => (-A 2 1) * (-B 1 0)
      | 9  => (A 0 1 + A 1 2) * (-uVars B 4)
      | 10 => (-tVars A 5) * (B 0 2 - B 2 0)
      | 11 => (-A 2 0) * B 0 1
      | 12 => (A 0 2 - A 1 2 + tVars A 5) * (-B 2 0)
      | 13 => (-A 0 0 + A 0 1) * uVars B 2
      | 14 => (-A 1 0) * B 0 2
      | 15 => (A 2 0 + tVars A 0) * (B 0 0 - B 2 0)
      | 16 => A 2 1 * (B 1 1 + B 1 2)
      | 17 => tVars A 3 * (-B 2 0 + B 2 2)
      | 18 => (-tVars A 2) * B 0 2
      | 19 => (-A 0 1) * (-B 1 0 + uVars B 4 - uVars B 5)
      | 20 => (-A 0 1 + A 1 1) * B 1 0
      | 21 => (-tVars A 1) * (-B 1 2)
      | 22 => A 1 0 * (B 0 1 + uVars B 1)
      | _  => 0 :=
  rfl

theorem vVars_def (A B : Matrix (Fin 3) (Fin 3) R) :
    vVars A B = fun
      | 0 => mProducts A B 4 - mProducts A B 14
      | 1 => mProducts A B 2 + mProducts A B 22
      | 2 => mProducts A B 7 + mProducts A B 21
      | 3 => mProducts A B 9 - (mProducts A B 4 - mProducts A B 14)
      | 4 => mProducts A B 10 - mProducts A B 18
      | 5 => mProducts A B 3 - (mProducts A B 2 + mProducts A B 22)
      | 6 => mProducts A B 5 - (mProducts A B 7 + mProducts A B 21)
      | 7 => mProducts A B 12 + (mProducts A B 9 - (mProducts A B 4 - mProducts A B 14))
      | 8 => (mProducts A B 10 - mProducts A B 18) +
          (mProducts A B 12 + (mProducts A B 9 - (mProducts A B 4 - mProducts A B 14))) :=
  rfl

@[simp, grind =]
theorem fast3x3Rank23_apply (A B : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) :
    fast3x3Rank23 A B i j = match i, j with
      | 0, 0 => mProducts A B 19 + vVars A B 5 - vVars A B 8
      | 0, 1 => mProducts A B 0 - mProducts A B 13 - vVars A B 5
      | 0, 2 => mProducts A B 17 - vVars A B 8
      | 1, 0 => mProducts A B 19 + mProducts A B 20 - vVars A B 1 - vVars A B 3
      | 1, 1 => -mProducts A B 1 + mProducts A B 16 + mProducts A B 22 - vVars A B 2
      | 1, 2 => mProducts A B 21 + vVars A B 0
      | 2, 0 => -mProducts A B 3 + mProducts A B 8 + mProducts A B 15 + vVars A B 4
      | 2, 1 => -mProducts A B 11 + mProducts A B 16 + vVars A B 6
      | 2, 2 => -mProducts A B 6 - mProducts A B 18 - vVars A B 6 :=
  rfl

/-- Main algebraic correctness theorem: `fast3x3Rank23 A B = A * B` holds identically over every
associative ring `R` (without requiring commutativity of multiplication). -/
theorem fast3x3Rank23_eq_mul (A B : Matrix (Fin 3) (Fin 3) R) :
    fast3x3Rank23 A B = A * B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [fast3x3Rank23, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_three] <;>
    dsimp [vVars, mProducts, tVars, uVars] <;>
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg, mul_add, add_mul, mul_neg, neg_mul] <;>
    abel

end DirectEval

section Circuit

/-- The explicit 111-instruction sequence (`23` `mul`, `60` `add`/`sub`, `28` `neg`) realizing
Stapleton's 60-addition, rank-23 `3 × 3` matrix multiplication scheme. -/
def stapleton60Instructions : List ArithOp :=
  [ -- Registers 18..23: t0..t5 (6 binary ops)
    .sub 0 3, .add 4 5, .add 6 8, .add 1 2, .sub 7 19, .add 18 20,
    -- Registers 24..29: u0..u5 (6 binary ops)
    .sub 9 11, .sub 13 16, .add 10 24, .sub 14 17, .add 15 27, .add 25 26,
    -- M0 (reg 32)
    .neg 21, .neg 16, .mul 30 31,
    -- M1 (reg 37)
    .neg 3, .add 33 4, .sub 34 7, .neg 25, .mul 35 36,
    -- M2 (reg 39)
    .sub 1 3, .mul 38 29,
    -- M3 (reg 42)
    .neg 18, .neg 24, .mul 40 41,
    -- M4 (reg 44)
    .neg 5, .mul 43 27,
    -- M5 (reg 46)
    .add 8 22, .mul 45 16,
    -- M6 (reg 51)
    .neg 8, .neg 11, .add 48 16, .add 49 17, .mul 47 50,
    -- M7 (reg 53)
    .add 14 16, .mul 22 52,
    -- M8 (reg 56)
    .neg 7, .neg 12, .mul 54 55,
    -- M9 (reg 59)
    .add 1 5, .neg 28, .mul 57 58,
    -- M10 (reg 62)
    .neg 23, .sub 11 15, .mul 60 61,
    -- M11 (reg 64)
    .neg 6, .mul 63 10,
    -- M12 (reg 68)
    .sub 2 5, .add 65 23, .neg 15, .mul 66 67,
    -- M13 (reg 71)
    .neg 0, .add 69 1, .mul 70 26,
    -- M14 (reg 73)
    .neg 3, .mul 72 11,
    -- M15 (reg 76)
    .add 6 18, .sub 9 15, .mul 74 75,
    -- M16 (reg 78)
    .add 13 14, .mul 7 77,
    -- M17 (reg 81)
    .neg 15, .add 79 17, .mul 21 80,
    -- M18 (reg 83)
    .neg 20, .mul 82 11,
    -- M19 (reg 88)
    .neg 1, .neg 12, .add 85 28, .sub 86 29, .mul 84 87,
    -- M20 (reg 91)
    .neg 1, .add 89 4, .mul 90 12,
    -- M21 (reg 94)
    .neg 19, .neg 14, .mul 92 93,
    -- M22 (reg 96)
    .add 10 25, .mul 3 95,
    -- Registers 97..105: v0..v8 (9 binary ops)
    .sub 44 73, .add 39 96, .add 53 94, .sub 59 97, .sub 62 83,
    .sub 42 98, .sub 46 99, .add 68 100, .add 101 104,
    -- C0 (reg 107)
    .add 88 102, .sub 106 105,
    -- C1 (reg 109)
    .sub 32 71, .sub 108 102,
    -- C2 (reg 110)
    .sub 81 105,
    -- C3 (reg 113)
    .add 88 91, .sub 111 98, .sub 112 100,
    -- C4 (reg 117)
    .neg 37, .add 114 78, .add 115 96, .sub 116 99,
    -- C5 (reg 118)
    .add 94 97,
    -- C6 (reg 122)
    .neg 42, .add 119 56, .add 120 76, .add 121 101,
    -- C7 (reg 125)
    .neg 64, .add 123 78, .add 124 103,
    -- C8 (reg 128)
    .neg 51, .sub 126 83, .sub 127 103 ]

/-- The explicit straight-line arithmetic program realizing the 60-addition, rank-23 scheme. -/
def stapleton60Program : StraightLineProgram 18 9 where
  instructions := stapleton60Instructions
  outRegs := ![107, 109, 110, 113, 117, 118, 122, 125, 128]

/-- Every instruction and output register index in `stapleton60Program` is causally valid. -/
theorem stapleton60Program_isWellFormed : stapleton60Program.IsWellFormed := by
  decide

/-- `stapleton60Program` performs exactly `23` scalar multiplications. -/
theorem stapleton60Program_mulCount : stapleton60Program.mulCount = 23 := by
  decide

/-- `stapleton60Program` performs exactly `60` binary scalar additions and subtractions. -/
theorem stapleton60Program_addCount : stapleton60Program.addCount = 60 := by
  decide

/-- `stapleton60Program` performs `23 + 60 = 83` total binary scalar arithmetic operations. -/
theorem stapleton60Program_arithCount : stapleton60Program.arithCount = 83 := by
  decide

private lemma evalLoop_eq_of_trace {R : Type*} [Ring R] (f : ℕ → R) :
    ∀ (idx : ℕ) (regs : ℕ → R) (ops : List ArithOp),
      (∀ r < idx, regs r = f r) →
      StraightLineProgram.checkInstructions idx ops = true →
      (∀ k : Fin ops.length, (ops[k]).eval f = f (idx + k.1)) →
      ∀ out < idx + ops.length, StraightLineProgram.evalLoop idx regs ops out = f out
  | idx, regs, [], hregs, _, _, out, hout => hregs out hout
  | idx, regs, op :: ops, hregs, hchk, htrace, out, hout => by
    simp only [StraightLineProgram.checkInstructions, Bool.and_eq_true] at hchk
    have hop_eq : op.eval regs = f idx := by
      have h0 := htrace ⟨0, Nat.zero_lt_succ _⟩
      simp only [Nat.add_zero] at h0
      rw [← h0]
      cases op with
      | neg src =>
        simp only [ArithOp.inBounds_neg, decide_eq_true_eq] at hchk
        simp [hregs src hchk.1]
      | add lhs rhs =>
        simp only [ArithOp.inBounds_add, decide_eq_true_eq] at hchk
        simp [hregs lhs hchk.1.1, hregs rhs hchk.1.2]
      | sub lhs rhs =>
        simp only [ArithOp.inBounds_sub, decide_eq_true_eq] at hchk
        simp [hregs lhs hchk.1.1, hregs rhs hchk.1.2]
      | mul lhs rhs =>
        simp only [ArithOp.inBounds_mul, decide_eq_true_eq] at hchk
        simp [hregs lhs hchk.1.1, hregs rhs hchk.1.2]
    refine evalLoop_eq_of_trace f (idx + 1)
      (fun r ↦ if r = idx then op.eval regs else regs r) ops ?_ hchk.2 ?_ out
      (by simpa [List.length_cons, Nat.add_right_comm, Nat.add_assoc] using hout)
    · intro r hr
      by_cases hri : r = idx
      · subst hri; simp [hop_eq]
      · simp [hri, hregs r (by omega)]
    · intro k
      have hk := htrace ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩
      simpa [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1] using hk

private def stapletonTrace {R : Type*} [Ring R] (A B : Matrix (Fin 3) (Fin 3) R) : ℕ → R
  | 0 => A 0 0 | 1 => A 0 1 | 2 => A 0 2
  | 3 => A 1 0 | 4 => A 1 1 | 5 => A 1 2
  | 6 => A 2 0 | 7 => A 2 1 | 8 => A 2 2
  | 9 => B 0 0 | 10 => B 0 1 | 11 => B 0 2
  | 12 => B 1 0 | 13 => B 1 1 | 14 => B 1 2
  | 15 => B 2 0 | 16 => B 2 1 | 17 => B 2 2
  | 18 => tVars A 0 | 19 => tVars A 1 | 20 => tVars A 2
  | 21 => tVars A 3 | 22 => tVars A 4 | 23 => tVars A 5
  | 24 => uVars B 0 | 25 => uVars B 1 | 26 => uVars B 2
  | 27 => uVars B 3 | 28 => uVars B 4 | 29 => uVars B 5
  | 30 => -tVars A 3 | 31 => -B 2 1 | 32 => mProducts A B 0
  | 33 => -A 1 0 | 34 => -A 1 0 + A 1 1 | 35 => -A 1 0 + A 1 1 - A 2 1
  | 36 => -uVars B 1 | 37 => mProducts A B 1
  | 38 => A 0 1 - A 1 0 | 39 => mProducts A B 2
  | 40 => -tVars A 0 | 41 => -uVars B 0 | 42 => mProducts A B 3
  | 43 => -A 1 2 | 44 => mProducts A B 4
  | 45 => A 2 2 + tVars A 4 | 46 => mProducts A B 5
  | 47 => -A 2 2 | 48 => -B 0 2 | 49 => -B 0 2 + B 2 1
  | 50 => -B 0 2 + B 2 1 + B 2 2 | 51 => mProducts A B 6
  | 52 => B 1 2 + B 2 1 | 53 => mProducts A B 7
  | 54 => -A 2 1 | 55 => -B 1 0 | 56 => mProducts A B 8
  | 57 => A 0 1 + A 1 2 | 58 => -uVars B 4 | 59 => mProducts A B 9
  | 60 => -tVars A 5 | 61 => B 0 2 - B 2 0 | 62 => mProducts A B 10
  | 63 => -A 2 0 | 64 => mProducts A B 11
  | 65 => A 0 2 - A 1 2 | 66 => A 0 2 - A 1 2 + tVars A 5 | 67 => -B 2 0
  | 68 => mProducts A B 12
  | 69 => -A 0 0 | 70 => -A 0 0 + A 0 1 | 71 => mProducts A B 13
  | 72 => -A 1 0 | 73 => mProducts A B 14
  | 74 => A 2 0 + tVars A 0 | 75 => B 0 0 - B 2 0 | 76 => mProducts A B 15
  | 77 => B 1 1 + B 1 2 | 78 => mProducts A B 16
  | 79 => -B 2 0 | 80 => -B 2 0 + B 2 2 | 81 => mProducts A B 17
  | 82 => -tVars A 2 | 83 => mProducts A B 18
  | 84 => -A 0 1 | 85 => -B 1 0 | 86 => -B 1 0 + uVars B 4
  | 87 => -B 1 0 + uVars B 4 - uVars B 5 | 88 => mProducts A B 19
  | 89 => -A 0 1 | 90 => -A 0 1 + A 1 1 | 91 => mProducts A B 20
  | 92 => -tVars A 1 | 93 => -B 1 2 | 94 => mProducts A B 21
  | 95 => B 0 1 + uVars B 1 | 96 => mProducts A B 22
  | 97 => vVars A B 0 | 98 => vVars A B 1 | 99 => vVars A B 2
  | 100 => vVars A B 3 | 101 => vVars A B 4 | 102 => vVars A B 5
  | 103 => vVars A B 6 | 104 => vVars A B 7 | 105 => vVars A B 8
  | 106 => mProducts A B 19 + vVars A B 5
  | 107 => fast3x3Rank23 A B 0 0
  | 108 => mProducts A B 0 - mProducts A B 13
  | 109 => fast3x3Rank23 A B 0 1
  | 110 => fast3x3Rank23 A B 0 2
  | 111 => mProducts A B 19 + mProducts A B 20
  | 112 => mProducts A B 19 + mProducts A B 20 - vVars A B 1
  | 113 => fast3x3Rank23 A B 1 0
  | 114 => -mProducts A B 1
  | 115 => -mProducts A B 1 + mProducts A B 16
  | 116 => -mProducts A B 1 + mProducts A B 16 + mProducts A B 22
  | 117 => fast3x3Rank23 A B 1 1
  | 118 => fast3x3Rank23 A B 1 2
  | 119 => -mProducts A B 3
  | 120 => -mProducts A B 3 + mProducts A B 8
  | 121 => -mProducts A B 3 + mProducts A B 8 + mProducts A B 15
  | 122 => fast3x3Rank23 A B 2 0
  | 123 => -mProducts A B 11
  | 124 => -mProducts A B 11 + mProducts A B 16
  | 125 => fast3x3Rank23 A B 2 1
  | 126 => -mProducts A B 6
  | 127 => -mProducts A B 6 - mProducts A B 18
  | 128 => fast3x3Rank23 A B 2 2
  | _ => 0

/-- Executing `stapleton60Program` on `(A, B)` over any associative ring `R` produces
`fast3x3Rank23 A B`. -/
theorem stapleton60Program_evalMatrix3x3 {R : Type*} [Ring R]
    (A B : Matrix (Fin 3) (Fin 3) R) :
    stapleton60Program.evalMatrix3x3 A B = fast3x3Rank23 A B := by
  have hwf := stapleton60Program_isWellFormed
  have heq : ∀ out < 18 + stapleton60Program.instructions.length,
      stapleton60Program.evalRegs (StraightLineProgram.packInputs3x3 A B) out =
        stapletonTrace A B out := by
    refine evalLoop_eq_of_trace (stapletonTrace A B) 18 _ stapleton60Program.instructions ?_
      hwf.1 ?_
    · intro r hr
      interval_cases r <;> rfl
    · intro k
      fin_cases k <;> rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [StraightLineProgram.evalMatrix3x3_apply, StraightLineProgram.evalOutputs_def] <;>
    rw [heq _ (hwf.2 _)] <;>
    rfl

/-- Executing `stapleton60Program` on `(A, B)` computes `A * B` identically over every
associative ring `R`. -/
theorem stapleton60Program_evalMatrix3x3_eq_mul {R : Type*} [Ring R]
    (A B : Matrix (Fin 3) (Fin 3) R) :
    stapleton60Program.evalMatrix3x3 A B = A * B := by
  rw [stapleton60Program_evalMatrix3x3, fast3x3Rank23_eq_mul]

end Circuit

end Papers.arxiv_2508_03857
