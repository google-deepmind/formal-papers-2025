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

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Matrix.Basic

/-!
# Straight-Line Arithmetic Circuits for Exact Matrix Multiplication

This module defines straight-line arithmetic programs over arbitrary (possibly noncommutative)
associative rings `R`, together with exact binary addition/subtraction and multiplication
counters (`addCount`, `mulCount`, `arithCount`) and `3 × 3` row-major matrix evaluation.

## Main declarations

* `Papers.arxiv_2508_03857.ArithOp`: elementary register operations (`neg`, `add`, `sub`, `mul`).
* `Papers.arxiv_2508_03857.StraightLineProgram`: straight-line program with `numInputs` input
  registers, a sequential list of arithmetic instructions, and `numOutputs` output register indices.
* `Papers.arxiv_2508_03857.StraightLineProgram.IsWellFormed`: register-causality and output-bounds
  well-formedness predicate.
* `Papers.arxiv_2508_03857.StraightLineProgram.evalRegs`,
  `Papers.arxiv_2508_03857.StraightLineProgram.evalOutputs`,
  `Papers.arxiv_2508_03857.StraightLineProgram.evalMatrix3x3`: sequential register evaluation and
  row-major `3 × 3` matrix multiplication evaluation over any `[Ring R]`.
* `Papers.arxiv_2508_03857.StraightLineProgram.addCount`,
  `Papers.arxiv_2508_03857.StraightLineProgram.mulCount`,
  `Papers.arxiv_2508_03857.StraightLineProgram.arithCount`: exact binary addition/subtraction,
  multiplication, and total arithmetic operation counts.

## Source correspondence

* `main.tex` (`arXiv:2508.03857v2`):
  - Section 1 (Introduction, arithmetic operation accounting: multiplicative rank, additive
    complexity, and total scalar operations)
  - Section 5 and Appendix A: straight-line evaluation of `3 × 3` matrix products.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_03857

/-- Elementary arithmetic instruction in a straight-line program. Unary negation has zero binary
additive or multiplicative cost; binary `add` and `sub` each contribute `1` to `addCount`; binary
`mul` contributes `1` to `mulCount`. -/
inductive ArithOp where
  /-- Unary negation `-reg[src]`. -/
  | neg (src : ℕ)
  /-- Binary addition `reg[lhs] + reg[rhs]`. -/
  | add (lhs rhs : ℕ)
  /-- Binary subtraction `reg[lhs] - reg[rhs]`. -/
  | sub (lhs rhs : ℕ)
  /-- Binary multiplication `reg[lhs] * reg[rhs]`. -/
  | mul (lhs rhs : ℕ)
  deriving DecidableEq, Repr

namespace ArithOp

/-- Whether the instruction is a binary addition or subtraction. -/
def isAddSub : ArithOp → Bool
  | neg _ => false
  | add _ _ => true
  | sub _ _ => true
  | mul _ _ => false

/-- Whether the instruction is a binary multiplication. -/
def isMul : ArithOp → Bool
  | neg _ => false
  | add _ _ => false
  | sub _ _ => false
  | mul _ _ => true

/-- Whether all source register indices referenced by the instruction are strictly less than
`bound`. -/
def inBounds (bound : ℕ) : ArithOp → Bool
  | neg src => decide (src < bound)
  | add lhs rhs => decide (lhs < bound ∧ rhs < bound)
  | sub lhs rhs => decide (lhs < bound ∧ rhs < bound)
  | mul lhs rhs => decide (lhs < bound ∧ rhs < bound)

/-- Evaluate one instruction against a register assignment `regs : ℕ → R` over a ring `R`. -/
def eval {R : Type*} [Ring R] (regs : ℕ → R) : ArithOp → R
  | neg src => -regs src
  | add lhs rhs => regs lhs + regs rhs
  | sub lhs rhs => regs lhs - regs rhs
  | mul lhs rhs => regs lhs * regs rhs

@[simp, grind =]
theorem isAddSub_neg (src : ℕ) : (neg src).isAddSub = false := rfl

@[simp, grind =]
theorem isAddSub_add (lhs rhs : ℕ) : (add lhs rhs).isAddSub = true := rfl

@[simp, grind =]
theorem isAddSub_sub (lhs rhs : ℕ) : (sub lhs rhs).isAddSub = true := rfl

@[simp, grind =]
theorem isAddSub_mul (lhs rhs : ℕ) : (mul lhs rhs).isAddSub = false := rfl

@[simp, grind =]
theorem isMul_neg (src : ℕ) : (neg src).isMul = false := rfl

@[simp, grind =]
theorem isMul_add (lhs rhs : ℕ) : (add lhs rhs).isMul = false := rfl

@[simp, grind =]
theorem isMul_sub (lhs rhs : ℕ) : (sub lhs rhs).isMul = false := rfl

@[simp, grind =]
theorem isMul_mul (lhs rhs : ℕ) : (mul lhs rhs).isMul = true := rfl

@[simp, grind =]
theorem inBounds_neg (bound src : ℕ) :
    (neg src).inBounds bound = decide (src < bound) := rfl

@[simp, grind =]
theorem inBounds_add (bound lhs rhs : ℕ) :
    (add lhs rhs).inBounds bound = decide (lhs < bound ∧ rhs < bound) := rfl

@[simp, grind =]
theorem inBounds_sub (bound lhs rhs : ℕ) :
    (sub lhs rhs).inBounds bound = decide (lhs < bound ∧ rhs < bound) := rfl

@[simp, grind =]
theorem inBounds_mul (bound lhs rhs : ℕ) :
    (mul lhs rhs).inBounds bound = decide (lhs < bound ∧ rhs < bound) := rfl

@[simp, grind =]
theorem eval_neg {R : Type*} [Ring R] (regs : ℕ → R) (src : ℕ) :
    (neg src).eval regs = -regs src := rfl

@[simp, grind =]
theorem eval_add {R : Type*} [Ring R] (regs : ℕ → R) (lhs rhs : ℕ) :
    (add lhs rhs).eval regs = regs lhs + regs rhs := rfl

@[simp, grind =]
theorem eval_sub {R : Type*} [Ring R] (regs : ℕ → R) (lhs rhs : ℕ) :
    (sub lhs rhs).eval regs = regs lhs - regs rhs := rfl

@[simp, grind =]
theorem eval_mul {R : Type*} [Ring R] (regs : ℕ → R) (lhs rhs : ℕ) :
    (mul lhs rhs).eval regs = regs lhs * regs rhs := rfl

end ArithOp

/-- A straight-line arithmetic program taking `numInputs` input registers, executing a sequence of
elementary instructions (writing each result into the next register index), and reading
`numOutputs` designated output registers. -/
@[ext]
structure StraightLineProgram (numInputs numOutputs : ℕ) where
  /-- Sequential list of arithmetic instructions. -/
  instructions : List ArithOp
  /-- Indices of the `numOutputs` output registers. -/
  outRegs : Fin numOutputs → ℕ

namespace StraightLineProgram

/-- Auxiliary recursion verifying causal register bounds across an instruction list. -/
def checkInstructions (bound : ℕ) : List ArithOp → Bool
  | [] => true
  | op :: ops => op.inBounds bound && checkInstructions (bound + 1) ops

/-- Causality and output-index bounds predicate ensuring every instruction reads only previously
defined registers and every output index lies within the final register file. -/
def IsWellFormed {numInputs numOutputs : ℕ} (P : StraightLineProgram numInputs numOutputs) : Prop :=
  checkInstructions numInputs P.instructions = true ∧
    ∀ j : Fin numOutputs, P.outRegs j < numInputs + P.instructions.length

instance {numInputs numOutputs : ℕ} (P : StraightLineProgram numInputs numOutputs) :
    Decidable P.IsWellFormed :=
  inferInstanceAs (Decidable (checkInstructions numInputs P.instructions = true ∧
    ∀ j : Fin numOutputs, P.outRegs j < numInputs + P.instructions.length))

/-- Auxiliary sequential execution updating register `idx`, `idx + 1`, ... along `ops`. -/
def evalLoop {R : Type*} [Ring R] (idx : ℕ) (regs : ℕ → R) : List ArithOp → (ℕ → R)
  | [] => regs
  | op :: ops => evalLoop (idx + 1) (fun r ↦ if r = idx then op.eval regs else regs r) ops

/-- Execute `P.instructions` sequentially starting from input register state `init`. -/
def evalRegs {numInputs numOutputs : ℕ} (P : StraightLineProgram numInputs numOutputs)
    {R : Type*} [Ring R] (init : Fin numInputs → R) : ℕ → R :=
  evalLoop numInputs (fun r ↦ if h : r < numInputs then init ⟨r, h⟩ else 0) P.instructions

theorem evalRegs_def {numInputs numOutputs : ℕ} (P : StraightLineProgram numInputs numOutputs)
    {R : Type*} [Ring R] (init : Fin numInputs → R) :
    P.evalRegs init =
      evalLoop numInputs (fun r ↦ if h : r < numInputs then init ⟨r, h⟩ else 0) P.instructions :=
  rfl

/-- Evaluate the `numOutputs` output registers of `P` on inputs `init` over a ring `R`. -/
def evalOutputs {numInputs numOutputs : ℕ} (P : StraightLineProgram numInputs numOutputs)
    {R : Type*} [Ring R] (init : Fin numInputs → R) (j : Fin numOutputs) : R :=
  P.evalRegs init (P.outRegs j)

theorem evalOutputs_def {numInputs numOutputs : ℕ} (P : StraightLineProgram numInputs numOutputs)
    {R : Type*} [Ring R] (init : Fin numInputs → R) (j : Fin numOutputs) :
    P.evalOutputs init j = P.evalRegs init (P.outRegs j) :=
  rfl

/-- Number of binary additions and subtractions executed by `P`. -/
def addCount {numInputs numOutputs : ℕ} (P : StraightLineProgram numInputs numOutputs) : ℕ :=
  (P.instructions.filter ArithOp.isAddSub).length

theorem addCount_def {numInputs numOutputs : ℕ} (P : StraightLineProgram numInputs numOutputs) :
    P.addCount = (P.instructions.filter ArithOp.isAddSub).length :=
  rfl

/-- Number of binary multiplications executed by `P`. -/
def mulCount {numInputs numOutputs : ℕ} (P : StraightLineProgram numInputs numOutputs) : ℕ :=
  (P.instructions.filter ArithOp.isMul).length

theorem mulCount_def {numInputs numOutputs : ℕ} (P : StraightLineProgram numInputs numOutputs) :
    P.mulCount = (P.instructions.filter ArithOp.isMul).length :=
  rfl

/-- Total binary arithmetic operation count (`mulCount + addCount`) of `P`. -/
def arithCount {numInputs numOutputs : ℕ} (P : StraightLineProgram numInputs numOutputs) : ℕ :=
  P.mulCount + P.addCount

theorem arithCount_def {numInputs numOutputs : ℕ} (P : StraightLineProgram numInputs numOutputs) :
    P.arithCount = P.mulCount + P.addCount :=
  rfl

/-- Row-major flattening of a `3 × 3` matrix into `9` entries `(0,0), ..., (2,2)`. -/
def flatten3x3 {R : Type*} (M : Matrix (Fin 3) (Fin 3) R) (idx : Fin 9) : R :=
  M ⟨idx.1 / 3, by omega⟩ ⟨idx.1 % 3, by omega⟩

/-- Unflatten `9` row-major entries `(0,0), ..., (2,2)` into a `3 × 3` matrix. -/
def unflatten3x3 {R : Type*} (v : Fin 9 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ v ⟨3 * i.1 + j.1, by omega⟩

@[simp, grind =]
theorem unflatten3x3_apply {R : Type*} (v : Fin 9 → R) (i j : Fin 3) :
    unflatten3x3 v i j = v ⟨3 * i.1 + j.1, by omega⟩ :=
  rfl

/-- Pack two `3 × 3` matrices `A, B` into `18` row-major input registers (`0..8` for `A`, `9..17`
for `B`). -/
def packInputs3x3 {R : Type*} (A B : Matrix (Fin 3) (Fin 3) R) (idx : Fin 18) : R :=
  if h : idx.1 < 9 then
    flatten3x3 A ⟨idx.1, h⟩
  else
    flatten3x3 B ⟨idx.1 - 9, by omega⟩

/-- Evaluate a `StraightLineProgram 18 9` as a bilinear-candidate `3 × 3` matrix multiplication
algorithm over an arbitrary associative ring `R` without change of basis. -/
def evalMatrix3x3 (P : StraightLineProgram 18 9) {R : Type*} [Ring R]
    (A B : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 3) (Fin 3) R :=
  unflatten3x3 (P.evalOutputs (packInputs3x3 A B))

theorem evalMatrix3x3_def (P : StraightLineProgram 18 9) {R : Type*} [Ring R]
    (A B : Matrix (Fin 3) (Fin 3) R) :
    P.evalMatrix3x3 A B = unflatten3x3 (P.evalOutputs (packInputs3x3 A B)) :=
  rfl

@[simp, grind =]
theorem evalMatrix3x3_apply (P : StraightLineProgram 18 9) {R : Type*} [Ring R]
    (A B : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) :
    P.evalMatrix3x3 A B i j = P.evalOutputs (packInputs3x3 A B) ⟨3 * i.1 + j.1, by omega⟩ :=
  rfl

end StraightLineProgram

end Papers.arxiv_2508_03857
