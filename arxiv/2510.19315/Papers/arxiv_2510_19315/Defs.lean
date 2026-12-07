module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Bergsträßer, Ryan Cotterell, Anthony
   W. Lin, "Transformers are Inherently Succinct", arXiv:2510.19315 (v3),
   https://arxiv.org/abs/2510.19315. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19315.DefsCore

/-!
# B-RASP, RNN, Succinctness, Tiling, and Decision Problem Definitions (`arXiv:2510.19315v3`)

This module re-exports `DefsCore` (attention primitives, LTL, and UHATs) and formalizes the
remaining recognizer models, succinctness notions, `2^n`-tiling problem, and decision problems from
Section 2 and Section 3 of Pascal Bergsträßer, Ryan Cotterell, and Anthony W. Lin, *Transformers
are Inherently Succinct* (`arXiv:2510.19315v3`).

## Main definitions

* `BoolExpr`, `PairBoolExpr`, `BRASPOp`, `BRASPProgram`, `encBRASP`, `braspSize`: Boolean RASP
  programs and their binary encoding.
* `RealRNN`, `RealRNN.HasFixedPrecision`, `FixedPrecisionRNN`: recurrent neural networks over
  `ℝ^d` with fixed `k`-bit precision.
* `IsSubExpTwo`, `IsSubDoubleExpTwo`, `ExpMoreSuccinct`, `DoubleExpMoreSuccinct`: asymptotic
  exponential and doubly exponential succinctness relations from Section 2.5.
* `ExpTilingInstance`, `HasExpTiling`, `ExpTilingProblem`, `encExpTilingInstance`: the
  `2^n`-tiling problem built on `Cslib.WangTile` and `Cslib.WangTile.Rectangle`.
* `UHATNonEmpty`, `BRASPNonEmpty`, `UHATEquiv`, `LTLNonEmpty`, `PastLTLNonEmpty`,
  `FutureLTLNonEmpty`, and the masked-UHAT restricted non-emptiness problems.
-/

public section

namespace Papers.arxiv_2510_19315

open Turing.MultiTapeTM

/-! ### Boolean RASP (Section 2.3) -/

/-- Unary Boolean formula over previous B-RASP vectors `P_0(i), ..., P_{t-1}(i)`. -/
inductive BoolExpr where
  /-- Constant `true`. -/
  | top
  /-- Constant `false`. -/
  | bot
  /-- Value `P_idx(i)`. -/
  | var (idx : ℕ)
  /-- Negation. -/
  | neg (e : BoolExpr)
  /-- Conjunction. -/
  | and (e₁ e₂ : BoolExpr)
  /-- Disjunction. -/
  | or (e₁ e₂ : BoolExpr)
  deriving DecidableEq, Repr, Inhabited

/-- Evaluate a `BoolExpr` given an assignment `val : ℕ → Bool`. -/
@[expose] def BoolExpr.eval (val : ℕ → Bool) : BoolExpr → Bool
  | .top => true
  | .bot => false
  | .var k => val k
  | .neg e => !e.eval val
  | .and e₁ e₂ => e₁.eval val && e₂.eval val
  | .or e₁ e₂ => e₁.eval val || e₂.eval val

/-- Evaluation of `BoolExpr.top`. -/
@[simp] theorem BoolExpr.eval_top (val : ℕ → Bool) : BoolExpr.top.eval val = true := rfl

/-- Evaluation of `BoolExpr.bot`. -/
@[simp] theorem BoolExpr.eval_bot (val : ℕ → Bool) : BoolExpr.bot.eval val = false := rfl

/-- Evaluation of `BoolExpr.var`. -/
@[simp] theorem BoolExpr.eval_var (val : ℕ → Bool) (k : ℕ) :
    (BoolExpr.var k).eval val = val k := rfl

/-- Evaluation of `BoolExpr.neg`. -/
@[simp] theorem BoolExpr.eval_neg (val : ℕ → Bool) (e : BoolExpr) :
    (BoolExpr.neg e).eval val = !e.eval val := rfl

/-- Evaluation of `BoolExpr.and`. -/
@[simp] theorem BoolExpr.eval_and (val : ℕ → Bool) (e₁ e₂ : BoolExpr) :
    (BoolExpr.and e₁ e₂).eval val = (e₁.eval val && e₂.eval val) := rfl

/-- Evaluation of `BoolExpr.or`. -/
@[simp] theorem BoolExpr.eval_or (val : ℕ → Bool) (e₁ e₂ : BoolExpr) :
    (BoolExpr.or e₁ e₂).eval val = (e₁.eval val || e₂.eval val) := rfl

/-- All variable indices referenced in `e` are strictly below `bound`. -/
@[expose] def BoolExpr.BoundedBy (bound : ℕ) : BoolExpr → Prop
  | .top => True
  | .bot => True
  | .var k => k < bound
  | .neg e => e.BoundedBy bound
  | .and e₁ e₂ => e₁.BoundedBy bound ∧ e₂.BoundedBy bound
  | .or e₁ e₂ => e₁.BoundedBy bound ∧ e₂.BoundedBy bound

/-- `BoolExpr.top` is bounded by every `bound`. -/
@[simp] theorem BoolExpr.boundedBy_top (bound : ℕ) : BoolExpr.top.BoundedBy bound := trivial

/-- `BoolExpr.bot` is bounded by every `bound`. -/
@[simp] theorem BoolExpr.boundedBy_bot (bound : ℕ) : BoolExpr.bot.BoundedBy bound := trivial

/-- Variable boundedness for `BoolExpr.var`. -/
@[simp] theorem BoolExpr.boundedBy_var (bound k : ℕ) :
    (BoolExpr.var k).BoundedBy bound ↔ k < bound := Iff.rfl

/-- Negation preserves variable boundedness for `BoolExpr`. -/
@[simp] theorem BoolExpr.boundedBy_neg (bound : ℕ) (e : BoolExpr) :
    (BoolExpr.neg e).BoundedBy bound ↔ e.BoundedBy bound := Iff.rfl

/-- Conjunction boundedness characterization for `BoolExpr`. -/
theorem BoolExpr.boundedBy_and (bound : ℕ) (e₁ e₂ : BoolExpr) :
    (BoolExpr.and e₁ e₂).BoundedBy bound ↔ e₁.BoundedBy bound ∧ e₂.BoundedBy bound := Iff.rfl

/-- Disjunction boundedness characterization for `BoolExpr`. -/
theorem BoolExpr.boundedBy_or (bound : ℕ) (e₁ e₂ : BoolExpr) :
    (BoolExpr.or e₁ e₂).BoundedBy bound ↔ e₁.BoundedBy bound ∧ e₂.BoundedBy bound := Iff.rfl

/-- Two-position Boolean formula over `{P_k(i), P_k(j)}` for B-RASP score/value predicates. -/
inductive PairBoolExpr where
  /-- Constant `true`. -/
  | top
  /-- Constant `false`. -/
  | bot
  /-- Value `P_idx(i)` at query position `i`. -/
  | varI (idx : ℕ)
  /-- Value `P_idx(j)` at key position `j`. -/
  | varJ (idx : ℕ)
  /-- Negation. -/
  | neg (e : PairBoolExpr)
  /-- Conjunction. -/
  | and (e₁ e₂ : PairBoolExpr)
  /-- Disjunction. -/
  | or (e₁ e₂ : PairBoolExpr)
  deriving DecidableEq, Repr, Inhabited

/-- Evaluate a `PairBoolExpr` given position-`i` and position-`j` assignments. -/
@[expose] def PairBoolExpr.eval (valI valJ : ℕ → Bool) : PairBoolExpr → Bool
  | .top => true
  | .bot => false
  | .varI k => valI k
  | .varJ k => valJ k
  | .neg e => !e.eval valI valJ
  | .and e₁ e₂ => e₁.eval valI valJ && e₂.eval valI valJ
  | .or e₁ e₂ => e₁.eval valI valJ || e₂.eval valI valJ

/-- Evaluation of `PairBoolExpr.top`. -/
@[simp] theorem PairBoolExpr.eval_top (valI valJ : ℕ → Bool) :
    PairBoolExpr.top.eval valI valJ = true := rfl

/-- Evaluation of `PairBoolExpr.bot`. -/
@[simp] theorem PairBoolExpr.eval_bot (valI valJ : ℕ → Bool) :
    PairBoolExpr.bot.eval valI valJ = false := rfl

/-- Evaluation of `PairBoolExpr.varI`. -/
@[simp] theorem PairBoolExpr.eval_varI (valI valJ : ℕ → Bool) (k : ℕ) :
    (PairBoolExpr.varI k).eval valI valJ = valI k := rfl

/-- Evaluation of `PairBoolExpr.varJ`. -/
@[simp] theorem PairBoolExpr.eval_varJ (valI valJ : ℕ → Bool) (k : ℕ) :
    (PairBoolExpr.varJ k).eval valI valJ = valJ k := rfl

/-- Evaluation of `PairBoolExpr.neg`. -/
@[simp] theorem PairBoolExpr.eval_neg (valI valJ : ℕ → Bool) (e : PairBoolExpr) :
    (PairBoolExpr.neg e).eval valI valJ = !e.eval valI valJ := rfl

/-- Evaluation of `PairBoolExpr.and`. -/
@[simp] theorem PairBoolExpr.eval_and (valI valJ : ℕ → Bool) (e₁ e₂ : PairBoolExpr) :
    (PairBoolExpr.and e₁ e₂).eval valI valJ =
      (e₁.eval valI valJ && e₂.eval valI valJ) := rfl

/-- Evaluation of `PairBoolExpr.or`. -/
@[simp] theorem PairBoolExpr.eval_or (valI valJ : ℕ → Bool) (e₁ e₂ : PairBoolExpr) :
    (PairBoolExpr.or e₁ e₂).eval valI valJ =
      (e₁.eval valI valJ || e₂.eval valI valJ) := rfl

/-- All variable indices referenced in `e` are strictly below `bound`. -/
@[expose] def PairBoolExpr.BoundedBy (bound : ℕ) : PairBoolExpr → Prop
  | .top => True
  | .bot => True
  | .varI k => k < bound
  | .varJ k => k < bound
  | .neg e => e.BoundedBy bound
  | .and e₁ e₂ => e₁.BoundedBy bound ∧ e₂.BoundedBy bound
  | .or e₁ e₂ => e₁.BoundedBy bound ∧ e₂.BoundedBy bound

/-- `PairBoolExpr.top` is bounded by every `bound`. -/
@[simp] theorem PairBoolExpr.boundedBy_top (bound : ℕ) : PairBoolExpr.top.BoundedBy bound := trivial

/-- `PairBoolExpr.bot` is bounded by every `bound`. -/
@[simp] theorem PairBoolExpr.boundedBy_bot (bound : ℕ) : PairBoolExpr.bot.BoundedBy bound := trivial

/-- Variable boundedness for `PairBoolExpr.varI`. -/
@[simp] theorem PairBoolExpr.boundedBy_varI (bound k : ℕ) :
    (PairBoolExpr.varI k).BoundedBy bound ↔ k < bound := Iff.rfl

/-- Variable boundedness for `PairBoolExpr.varJ`. -/
@[simp] theorem PairBoolExpr.boundedBy_varJ (bound k : ℕ) :
    (PairBoolExpr.varJ k).BoundedBy bound ↔ k < bound := Iff.rfl

/-- Negation preserves variable boundedness for `PairBoolExpr`. -/
@[simp] theorem PairBoolExpr.boundedBy_neg (bound : ℕ) (e : PairBoolExpr) :
    (PairBoolExpr.neg e).BoundedBy bound ↔ e.BoundedBy bound := Iff.rfl

/-- Conjunction boundedness characterization for `PairBoolExpr`. -/
theorem PairBoolExpr.boundedBy_and (bound : ℕ) (e₁ e₂ : PairBoolExpr) :
    (PairBoolExpr.and e₁ e₂).BoundedBy bound ↔ e₁.BoundedBy bound ∧ e₂.BoundedBy bound := Iff.rfl

/-- Disjunction boundedness characterization for `PairBoolExpr`. -/
theorem PairBoolExpr.boundedBy_or (bound : ℕ) (e₁ e₂ : PairBoolExpr) :
    (PairBoolExpr.or e₁ e₂).BoundedBy bound ↔ e₁.BoundedBy bound ∧ e₂.BoundedBy bound := Iff.rfl

/-- Prefix tokens for `BoolExpr` (tag `0..5` and index payload). -/
@[expose] def BoolExpr.tokens : BoolExpr → List (ℕ × ℕ)
  | .top => [(0, 0)]
  | .bot => [(1, 0)]
  | .var k => [(2, k)]
  | .neg e => (3, 0) :: e.tokens
  | .and e₁ e₂ => (4, 0) :: (e₁.tokens ++ e₂.tokens)
  | .or e₁ e₂ => (5, 0) :: (e₁.tokens ++ e₂.tokens)

/-- Token stream of `BoolExpr.top`. -/
@[simp] theorem BoolExpr.tokens_top : BoolExpr.top.tokens = [(0, 0)] := rfl

/-- Token stream of `BoolExpr.bot`. -/
@[simp] theorem BoolExpr.tokens_bot : BoolExpr.bot.tokens = [(1, 0)] := rfl

/-- Token stream of `BoolExpr.var`. -/
@[simp] theorem BoolExpr.tokens_var (k : ℕ) : (BoolExpr.var k).tokens = [(2, k)] := rfl

/-- Token stream of `BoolExpr.neg`. -/
@[simp] theorem BoolExpr.tokens_neg (e : BoolExpr) :
    (BoolExpr.neg e).tokens = (3, 0) :: e.tokens := rfl

/-- Token stream of `BoolExpr.and`. -/
@[simp] theorem BoolExpr.tokens_and (e₁ e₂ : BoolExpr) :
    (BoolExpr.and e₁ e₂).tokens = (4, 0) :: (e₁.tokens ++ e₂.tokens) := rfl

/-- Token stream of `BoolExpr.or`. -/
@[simp] theorem BoolExpr.tokens_or (e₁ e₂ : BoolExpr) :
    (BoolExpr.or e₁ e₂).tokens = (5, 0) :: (e₁.tokens ++ e₂.tokens) := rfl

/-- Parser step for `BoolExpr.tokens`. -/
@[expose] def BoolExpr.readToken : ℕ × ℕ → Option (Cslib.PrefixParser.Step BoolExpr)
  | (0, 0) => some (.atom .top)
  | (1, 0) => some (.atom .bot)
  | (2, k) => some (.atom (.var k))
  | (3, 0) => some (.unary .neg)
  | (4, 0) => some (.binary .and)
  | (5, 0) => some (.binary .or)
  | _ => none

theorem BoolExpr.parseFuel_tokens (e : BoolExpr) (rest : List (ℕ × ℕ)) (fuel : ℕ)
    (hf : e.tokens.length ≤ fuel) :
    Cslib.PrefixParser.parseFuel readToken fuel (e.tokens ++ rest) = some (e, rest) := by
  induction e generalizing fuel rest with
  | top => exact LTLFormula.parseFuel_step_atom readToken rfl rest hf
  | bot => exact LTLFormula.parseFuel_step_atom readToken rfl rest hf
  | var k => exact LTLFormula.parseFuel_step_atom readToken rfl rest hf
  | neg e ih =>
    simpa using LTLFormula.parseFuel_step_unary readToken .neg rfl
      (by simpa using hf) (fun r f' h ↦ ih r f' h)
  | and e₁ e₂ ih₁ ih₂ =>
    simpa [List.append_assoc] using LTLFormula.parseFuel_step_binary readToken .and rfl
      (by simpa [List.length_append] using hf)
      (fun r f' h ↦ ih₁ r f' h) (fun r f' h ↦ ih₂ r f' h)
  | or e₁ e₂ ih₁ ih₂ =>
    simpa [List.append_assoc] using LTLFormula.parseFuel_step_binary readToken .or rfl
      (by simpa [List.length_append] using hf)
      (fun r f' h ↦ ih₁ r f' h) (fun r f' h ↦ ih₂ r f' h)

theorem BoolExpr.tokens_injective : Function.Injective BoolExpr.tokens := fun _ _ h ↦
  (Cslib.PrefixParser.append_injective BoolExpr.parseFuel_tokens (rest := []) (rest' := [])
    (by simpa using h)).1

/-- Prefix tokens for `PairBoolExpr` (tag `0..6` and index payload). -/
@[expose] def PairBoolExpr.tokens : PairBoolExpr → List (ℕ × ℕ)
  | .top => [(0, 0)]
  | .bot => [(1, 0)]
  | .varI k => [(2, k)]
  | .varJ k => [(3, k)]
  | .neg e => (4, 0) :: e.tokens
  | .and e₁ e₂ => (5, 0) :: (e₁.tokens ++ e₂.tokens)
  | .or e₁ e₂ => (6, 0) :: (e₁.tokens ++ e₂.tokens)

/-- Token stream of `PairBoolExpr.top`. -/
@[simp] theorem PairBoolExpr.tokens_top : PairBoolExpr.top.tokens = [(0, 0)] := rfl

/-- Token stream of `PairBoolExpr.bot`. -/
@[simp] theorem PairBoolExpr.tokens_bot : PairBoolExpr.bot.tokens = [(1, 0)] := rfl

/-- Token stream of `PairBoolExpr.varI`. -/
@[simp] theorem PairBoolExpr.tokens_varI (k : ℕ) : (PairBoolExpr.varI k).tokens = [(2, k)] := rfl

/-- Token stream of `PairBoolExpr.varJ`. -/
@[simp] theorem PairBoolExpr.tokens_varJ (k : ℕ) : (PairBoolExpr.varJ k).tokens = [(3, k)] := rfl

/-- Token stream of `PairBoolExpr.neg`. -/
@[simp] theorem PairBoolExpr.tokens_neg (e : PairBoolExpr) :
    (PairBoolExpr.neg e).tokens = (4, 0) :: e.tokens := rfl

/-- Token stream of `PairBoolExpr.and`. -/
@[simp] theorem PairBoolExpr.tokens_and (e₁ e₂ : PairBoolExpr) :
    (PairBoolExpr.and e₁ e₂).tokens = (5, 0) :: (e₁.tokens ++ e₂.tokens) := rfl

/-- Token stream of `PairBoolExpr.or`. -/
@[simp] theorem PairBoolExpr.tokens_or (e₁ e₂ : PairBoolExpr) :
    (PairBoolExpr.or e₁ e₂).tokens = (6, 0) :: (e₁.tokens ++ e₂.tokens) := rfl

/-- Parser step for `PairBoolExpr.tokens`. -/
@[expose] def PairBoolExpr.readToken : ℕ × ℕ → Option (Cslib.PrefixParser.Step PairBoolExpr)
  | (0, 0) => some (.atom .top)
  | (1, 0) => some (.atom .bot)
  | (2, k) => some (.atom (.varI k))
  | (3, k) => some (.atom (.varJ k))
  | (4, 0) => some (.unary .neg)
  | (5, 0) => some (.binary .and)
  | (6, 0) => some (.binary .or)
  | _ => none

theorem PairBoolExpr.parseFuel_tokens (e : PairBoolExpr) (rest : List (ℕ × ℕ)) (fuel : ℕ)
    (hf : e.tokens.length ≤ fuel) :
    Cslib.PrefixParser.parseFuel readToken fuel (e.tokens ++ rest) = some (e, rest) := by
  induction e generalizing fuel rest with
  | top => exact LTLFormula.parseFuel_step_atom readToken rfl rest hf
  | bot => exact LTLFormula.parseFuel_step_atom readToken rfl rest hf
  | varI k => exact LTLFormula.parseFuel_step_atom readToken rfl rest hf
  | varJ k => exact LTLFormula.parseFuel_step_atom readToken rfl rest hf
  | neg e ih =>
    simpa using LTLFormula.parseFuel_step_unary readToken .neg rfl
      (by simpa using hf) (fun r f' h ↦ ih r f' h)
  | and e₁ e₂ ih₁ ih₂ =>
    simpa [List.append_assoc] using LTLFormula.parseFuel_step_binary readToken .and rfl
      (by simpa [List.length_append] using hf)
      (fun r f' h ↦ ih₁ r f' h) (fun r f' h ↦ ih₂ r f' h)
  | or e₁ e₂ ih₁ ih₂ =>
    simpa [List.append_assoc] using LTLFormula.parseFuel_step_binary readToken .or rfl
      (by simpa [List.length_append] using hf)
      (fun r f' h ↦ ih₁ r f' h) (fun r f' h ↦ ih₂ r f' h)

theorem PairBoolExpr.tokens_injective : Function.Injective PairBoolExpr.tokens := fun _ _ h ↦
  (Cslib.PrefixParser.append_injective PairBoolExpr.parseFuel_tokens (rest := []) (rest' := [])
    (by simpa using h)).1

/-- A B-RASP operation: either position-wise or masked hard attention (Section 2.3). -/
inductive BRASPOp where
  /-- Position-wise Boolean combination `P_{t+1}(i) := R(i)`. -/
  | poswise (expr : BoolExpr)
  /-- Attention operation `P_{t+1}(i) := ◀/▶_j [M(i, j), S(i, j)] V(i, j) : D(i)`. -/
  | attn (mask : Mask) (tieBreak : TieBreak)
      (score : PairBoolExpr) (value : PairBoolExpr) (default : BoolExpr)
  deriving DecidableEq, Repr, Inhabited

/-- Well-formedness of a single `BRASPOp` given `bound` previously defined vectors. -/
@[expose] def BRASPOp.BoundedBy (bound : ℕ) : BRASPOp → Prop
  | .poswise e => e.BoundedBy bound
  | .attn _ _ s v d => s.BoundedBy bound ∧ v.BoundedBy bound ∧ d.BoundedBy bound

/-- Boundedness of a position-wise `BRASPOp`. -/
@[simp] theorem BRASPOp.boundedBy_poswise (bound : ℕ) (e : BoolExpr) :
    (BRASPOp.poswise e).BoundedBy bound ↔ e.BoundedBy bound := Iff.rfl

/-- Boundedness characterization of an attention `BRASPOp`. -/
theorem BRASPOp.boundedBy_attn (bound : ℕ) (m : Mask) (τ : TieBreak)
    (s v : PairBoolExpr) (d : BoolExpr) :
    (BRASPOp.attn m τ s v d).BoundedBy bound ↔
      s.BoundedBy bound ∧ v.BoundedBy bound ∧ d.BoundedBy bound := Iff.rfl

/-- A B-RASP program language recognizer (Section 2.3 of `arXiv:2510.19315v3`). -/
@[ext] structure BRASPProgram where
  /-- Size of the finite alphabet `Σ = Fin alphSize`. -/
  alphSize : ℕ
  /-- Sequence of B-RASP operations defining vectors `P_{|Σ|}, ..., P_{|Σ| + ops.length - 1}`. -/
  ops : List BRASPOp
  /-- Index of the designated output vector `Y`. -/
  outputVec : ℕ
  /-- Output position (`first` or `last`). -/
  outputPos : OutputPos
  deriving DecidableEq, Repr, Inhabited

/-- Well-formedness of a `BRASPProgram`. -/
@[expose] def BRASPProgram.WellFormed (P : BRASPProgram) : Prop :=
  0 < P.alphSize ∧
    (∀ (k : ℕ) (hk : k < P.ops.length), P.ops[k].BoundedBy (P.alphSize + k)) ∧
    P.outputVec < P.alphSize + P.ops.length

/-- Structural characterization of `BRASPProgram.WellFormed`. -/
theorem BRASPProgram.wellFormed_iff (P : BRASPProgram) :
    P.WellFormed ↔
      0 < P.alphSize ∧
        (∀ (k : ℕ) (hk : k < P.ops.length), P.ops[k].BoundedBy (P.alphSize + k)) ∧
        P.outputVec < P.alphSize + P.ops.length := by rfl

/-- Evaluate a single `BRASPOp` on a word of length `n` given previously computed Boolean
vectors `vecs` (indexed `vecs[t][i]`). -/
@[expose] def BRASPOp.eval (n : ℕ) (vecs : List (List Bool)) : BRASPOp → List Bool
  | .poswise e =>
    (List.range n).map fun i ↦ e.eval (fun k ↦ (vecs.getD k []).getD i false)
  | .attn mask tieBreak score value default =>
    (List.range n).map fun i ↦
      let valI := fun k ↦ (vecs.getD k []).getD i false
      let matches_ := (List.range n).filter fun j ↦
        mask.holds i j && score.eval valI (fun k ↦ (vecs.getD k []).getD j false)
      let picked : Option ℕ := match tieBreak with
        | .leftmost => matches_.head?
        | .rightmost => matches_.getLast?
      match picked with
      | none => default.eval valI
      | some j => value.eval valI (fun k ↦ (vecs.getD k []).getD j false)

/-- Evaluation of a position-wise `BRASPOp`. -/
@[simp] theorem BRASPOp.eval_poswise (n : ℕ) (vecs : List (List Bool)) (e : BoolExpr) :
    (BRASPOp.poswise e).eval n vecs =
      (List.range n).map fun i ↦ e.eval (fun k ↦ (vecs.getD k []).getD i false) := rfl

/-- Evaluation of an attention `BRASPOp`. -/
theorem BRASPOp.eval_attn (n : ℕ) (vecs : List (List Bool)) (mask : Mask) (tieBreak : TieBreak)
    (score value : PairBoolExpr) (default : BoolExpr) :
    (BRASPOp.attn mask tieBreak score value default).eval n vecs =
      (List.range n).map fun i ↦
        let valI := fun k ↦ (vecs.getD k []).getD i false
        let matches_ := (List.range n).filter fun j ↦
          mask.holds i j && score.eval valI (fun k ↦ (vecs.getD k []).getD j false)
        let picked : Option ℕ := match tieBreak with
          | .leftmost => matches_.head?
          | .rightmost => matches_.getLast?
        match picked with
        | none => default.eval valI
        | some j => value.eval valI (fun k ↦ (vecs.getD k []).getD j false) := rfl

/-- Evaluate all Boolean vectors of a `BRASPProgram` on an input word `w`. -/
@[expose] def BRASPProgram.evalVecs (P : BRASPProgram) (w : List (Fin P.alphSize)) :
    List (List Bool) :=
  let init := (List.range P.alphSize).map fun a ↦ w.map (fun c ↦ decide (c.val = a))
  P.ops.foldl (fun vecs op ↦ vecs ++ [op.eval w.length vecs]) init

/-- Fold characterization of `BRASPProgram.evalVecs`. -/
theorem BRASPProgram.evalVecs_eq_foldl (P : BRASPProgram) (w : List (Fin P.alphSize)) :
    P.evalVecs w =
      P.ops.foldl (fun vecs op ↦ vecs ++ [op.eval w.length vecs])
        ((List.range P.alphSize).map fun a ↦ w.map (fun c ↦ decide (c.val = a))) := rfl

/-- Language recognized by a `BRASPProgram` over non-empty words `Σ^+`. -/
@[expose] def BRASPProgram.language (P : BRASPProgram) : Language (Fin P.alphSize) :=
  { w | ∃ h : 0 < w.length,
      ((P.evalVecs w).getD P.outputVec []).getD (P.outputPos.index w.length h).val false = true }

/-- Binary encoding of `BoolExpr`. -/
@[expose] def encBoolExpr : BoolExpr ↪ List Bool :=
  ⟨fun e ↦ encList (encPair encUnary encNat) e.tokens,
    fun _ _ h ↦ BoolExpr.tokens_injective ((encList (encPair encUnary encNat)).injective h)⟩

/-- Binary encoding of `PairBoolExpr`. -/
@[expose] def encPairBoolExpr : PairBoolExpr ↪ List Bool :=
  ⟨fun e ↦ encList (encPair encUnary encNat) e.tokens,
    fun _ _ h ↦ PairBoolExpr.tokens_injective ((encList (encPair encUnary encNat)).injective h)⟩

/-- Binary encoding of `BRASPOp`. -/
@[expose] def encBRASPOp : BRASPOp ↪ List Bool :=
  encOfEquiv
    { toFun := fun op ↦ match op with
        | .poswise e => Sum.inl e
        | .attn m τ s v d => Sum.inr ((m, τ), (s, (v, d)))
      invFun := fun s ↦ match s with
        | .inl e => .poswise e
        | .inr ((m, τ), (s, (v, d))) => .attn m τ s v d
      left_inv := fun op ↦ by cases op <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }
    (encSum encBoolExpr
      (encPair (encPair encMask encTieBreak)
        (encPair encPairBoolExpr (encPair encPairBoolExpr encBoolExpr))))

/-- Evaluation of `encBRASPOp` on a position-wise operation. -/
@[simp] theorem encBRASPOp_poswise (e : BoolExpr) :
    encBRASPOp (.poswise e) =
      encSum encBoolExpr
        (encPair (encPair encMask encTieBreak)
          (encPair encPairBoolExpr (encPair encPairBoolExpr encBoolExpr)))
        (Sum.inl e) := rfl

/-- Evaluation of `encBRASPOp` on an attention operation. -/
@[simp] theorem encBRASPOp_attn (m : Mask) (τ : TieBreak) (s v : PairBoolExpr) (d : BoolExpr) :
    encBRASPOp (.attn m τ s v d) =
      encSum encBoolExpr
        (encPair (encPair encMask encTieBreak)
          (encPair encPairBoolExpr (encPair encPairBoolExpr encBoolExpr)))
        (Sum.inr ((m, τ), (s, (v, d)))) := rfl

/-- Binary encoding of a `BRASPProgram`. -/
@[expose] def encBRASP : BRASPProgram ↪ List Bool :=
  encOfEquiv
    { toFun := fun P ↦ (P.alphSize, (P.ops, (P.outputVec, P.outputPos)))
      invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
    (encPair encUnary (encPair (encList encBRASPOp) (encPair encNat encOutputPos)))

/-- Evaluation of `encBRASP` on a `BRASPProgram`. -/
theorem encBRASP_apply (P : BRASPProgram) :
    encBRASP P =
      encPair encUnary (encPair (encList encBRASPOp) (encPair encNat encOutputPos))
        (P.alphSize, (P.ops, (P.outputVec, P.outputPos))) := rfl

/-- Binary encoding size `|P|` of a `BRASPProgram`. -/
@[expose] def braspSize (P : BRASPProgram) : ℕ := (encBRASP P).length

/-- Encoding-length characterization of `braspSize`. -/
theorem braspSize_eq_length (P : BRASPProgram) : braspSize P = (encBRASP P).length := rfl

/-! ### Recurrent Neural Networks (Section 2.4) -/

/-- A Recurrent Neural Network (RNN) language acceptor `g : (ℝ^d × α) → ℝ^d` from Section 2.4
of `arXiv:2510.19315v3`. -/
@[ext] structure RealRNN (α : Type*) (d : ℕ) where
  /-- Initial state vector `x₀ ∈ ℝ^d`. -/
  init : Fin d → ℝ
  /-- Recurrent transition function `g : (ℝ^d × α) → ℝ^d`. -/
  step : (Fin d → ℝ) → α → (Fin d → ℝ)
  /-- Final acceptance function `f : ℝ^d → {Acc, Rej}`. -/
  accept : (Fin d → ℝ) → Bool

/-- Language recognized by a `RealRNN`. -/
@[expose] def RealRNN.language {α : Type*} {d : ℕ} (M : RealRNN α d) : Language α :=
  { w | M.accept (w.foldl M.step M.init) = true }

/-- Predicate expressing that `M` computes over real numbers representable with a fixed
`k`-bit representation (Section 2.4 of `arXiv:2510.19315v3`). -/
@[expose] def RealRNN.HasFixedPrecision {α : Type*} {d : ℕ} (M : RealRNN α d) (k : ℕ) : Prop :=
  ∃ repr : (Fin k → Bool) → ℝ,
    (∀ c : Fin d, M.init c ∈ Set.range repr) ∧
    ∀ (x : Fin d → ℝ) (a : α),
      (∀ c : Fin d, x c ∈ Set.range repr) →
      ∀ c : Fin d, M.step x a c ∈ Set.range repr

/-- Bit-level fixed-precision RNN over `({0, 1}^k)^d`. -/
@[ext] structure FixedPrecisionRNN (α : Type*) (d k : ℕ) where
  /-- Initial `d`-vector of `k`-bit strings. -/
  init : Fin d → Fin k → Bool
  /-- Transition function on `d`-vectors of `k`-bit strings. -/
  step : (Fin d → Fin k → Bool) → α → (Fin d → Fin k → Bool)
  /-- Acceptance predicate on `d`-vectors of `k`-bit strings. -/
  accept : (Fin d → Fin k → Bool) → Bool

/-- Language recognized by a `FixedPrecisionRNN`. -/
@[expose] def FixedPrecisionRNN.language {α : Type*} {d k : ℕ} (M : FixedPrecisionRNN α d k) :
    Language α :=
  { w | M.accept (w.foldl M.step M.init) = true }

/-! ### Succinctness Measures (Section 2.5) -/

/-- `f ∈ 2^{o(n)}`: for every `ε > 0`, eventually `f(n) ≤ 2^{ε n}`. -/
@[expose] def IsSubExpTwo (f : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, (f n : ℝ) ≤ (2 : ℝ) ^ (ε * (n : ℝ))

/-- `f ∈ 2^{2^{o(n)}}`: for every `ε > 0`, eventually `f(n) ≤ 2^{2^{ε n}}`. -/
@[expose] def IsSubDoubleExpTwo (f : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, (f n : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ (ε * (n : ℝ)))

/-- Class `C₁` can be exponentially more succinct than class `C₂` (Section 2.5 of
`arXiv:2510.19315v3`): for every `f ∈ 2^{o(n)}`, there is `r₁ ∈ C₁` such that every `r₂ ∈ C₂`
recognizing the same language has `size₂ r₂ > f (size₁ r₁)`. -/
@[expose] def ExpMoreSuccinct {C₁ C₂ : Type*}
    (valid₁ : C₁ → Prop) (valid₂ : C₂ → Prop)
    (size₁ : C₁ → ℕ) (size₂ : C₂ → ℕ)
    (alph₁ : C₁ → ℕ) (alph₂ : C₂ → ℕ)
    (lang₁ : ∀ r : C₁, Language (Fin (alph₁ r)))
    (lang₂ : ∀ r : C₂, Language (Fin (alph₂ r))) : Prop :=
  ∀ f : ℕ → ℕ, IsSubExpTwo f →
    ∃ r₁ : C₁, valid₁ r₁ ∧
      ∀ (r₂ : C₂) (hα : alph₂ r₂ = alph₁ r₁), valid₂ r₂ →
        (∀ w : List (Fin (alph₁ r₁)), w ∈ lang₁ r₁ ↔ w.map (Fin.cast hα.symm) ∈ lang₂ r₂) →
        f (size₁ r₁) < size₂ r₂

/-- Class `C₁` can be doubly exponentially more succinct than class `C₂` (Section 2.5). -/
@[expose] def DoubleExpMoreSuccinct {C₁ C₂ : Type*}
    (valid₁ : C₁ → Prop) (valid₂ : C₂ → Prop)
    (size₁ : C₁ → ℕ) (size₂ : C₂ → ℕ)
    (alph₁ : C₁ → ℕ) (alph₂ : C₂ → ℕ)
    (lang₁ : ∀ r : C₁, Language (Fin (alph₁ r)))
    (lang₂ : ∀ r : C₂, Language (Fin (alph₂ r))) : Prop :=
  ∀ f : ℕ → ℕ, IsSubDoubleExpTwo f →
    ∃ r₁ : C₁, valid₁ r₁ ∧
      ∀ (r₂ : C₂) (hα : alph₂ r₂ = alph₁ r₁), valid₂ r₂ →
        (∀ w : List (Fin (alph₁ r₁)), w ∈ lang₁ r₁ ↔ w.map (Fin.cast hα.symm) ∈ lang₂ r₂) →
        f (size₁ r₁) < size₂ r₂

/-! ### The `2^n`-Tiling Problem (Section 3) -/

/-- Binary encoding of a `Cslib.WangTile` (4 natural-number edge colors). -/
@[expose] def encWangTile : Cslib.WangTile ↪ List Bool :=
  encOfEquiv Cslib.WangTile.equivProd
    (encPair encNat (encPair encNat (encPair encNat encNat)))

/-- Evaluation of `encWangTile` on a `Cslib.WangTile`. -/
theorem encWangTile_apply (t : Cslib.WangTile) :
    encWangTile t =
      encPair encNat (encPair encNat (encPair encNat encNat)) (Cslib.WangTile.equivProd t) := rfl

/-- An instance `(n, T, t_fin)` of the `2^n`-tiling problem from Section 3 of
`arXiv:2510.19315v3`, reusing `Cslib.WangTile`. -/
@[ext] structure ExpTilingInstance where
  /-- Width exponent `n > 0` (encoded in unary). -/
  n : ℕ
  /-- Finite list of Wang tiles `T`. -/
  tiles : List Cslib.WangTile
  /-- Target top-right corner tile `t_fin ∈ T`. -/
  finalTile : Cslib.WangTile
  deriving DecidableEq

instance : Inhabited ExpTilingInstance := ⟨⟨1, [⟨0, 0, 0, 0⟩], ⟨0, 0, 0, 0⟩⟩⟩

/-- Solution predicate for the `2^n`-tiling problem (conditions 1–5 in Section 3), built
directly on `Cslib.WangTile.Rectangle`. -/
@[expose] def HasExpTiling (inst : ExpTilingInstance) : Prop :=
  0 < inst.n ∧ inst.finalTile ∈ inst.tiles ∧
    ∃ (m : ℕ) (hm : 0 < m) (R : Cslib.WangTile.Rectangle inst.tiles (2 ^ inst.n) m),
      R.tile ⟨2 ^ inst.n - 1, Nat.sub_lt (Nat.two_pow_pos inst.n) Nat.one_pos⟩
        ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = inst.finalTile ∧
      (∀ i : Fin (2 ^ inst.n),
        (R.tile i ⟨0, hm⟩).bottom = 0 ∧
        (R.tile i ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).top = 0) ∧
      (∀ j : Fin m,
        (R.tile ⟨0, Nat.two_pow_pos inst.n⟩ j).left = 0 ∧
        (R.tile ⟨2 ^ inst.n - 1, Nat.sub_lt (Nat.two_pow_pos inst.n) Nat.one_pos⟩ j).right = 0)

/-- Binary encoding of an `ExpTilingInstance` with `n` encoded in unary as in Section 3. -/
@[expose] def encExpTilingInstance : ExpTilingInstance ↪ List Bool :=
  encOfEquiv
    { toFun := fun I ↦ (I.n, (I.tiles, I.finalTile))
      invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    (encPair encUnary (encPair (encList encWangTile) encWangTile))

/-- Evaluation of `encExpTilingInstance` on an `ExpTilingInstance`. -/
theorem encExpTilingInstance_apply (I : ExpTilingInstance) :
    encExpTilingInstance I =
      encPair encUnary (encPair (encList encWangTile) encWangTile)
        (I.n, (I.tiles, I.finalTile)) := rfl

/-- The `2^n`-tiling decision problem (`ExpTilingProblem`). -/
@[expose] def ExpTilingProblem : Set ExpTilingInstance := { inst | HasExpTiling inst }

/-! ### Decision Problems -/

/-- Non-emptiness problem for well-formed UHATs. -/
@[expose] def UHATNonEmpty : Set UHAT :=
  { T | T.WellFormed ∧ T.language.Nonempty }

/-- Non-emptiness problem for well-formed B-RASP programs. -/
@[expose] def BRASPNonEmpty : Set BRASPProgram :=
  { P | P.WellFormed ∧ P.language.Nonempty }

/-- Equivalence problem for pairs of well-formed UHATs over the same alphabet. -/
@[expose] def UHATEquiv : Set (UHAT × UHAT) :=
  { p | p.1.WellFormed ∧ p.2.WellFormed ∧
      ∃ h : p.1.alphSize = p.2.alphSize,
        ∀ w : List (Fin p.1.alphSize), w ∈ p.1.language ↔ w.map (Fin.cast h) ∈ p.2.language }

/-- Non-emptiness problem for UHATs restricted to strict future masking and rightmost
tie-breaking. -/
@[expose] def StrictFutureRightmostUHATNonEmpty : Set UHAT :=
  { T | T.WellFormed ∧ T.UsesOnlyMaskTie .strictFuture .rightmost ∧ T.language.Nonempty }

/-- Non-emptiness problem for UHATs restricted to strict past masking and leftmost
tie-breaking. -/
@[expose] def StrictPastLeftmostUHATNonEmpty : Set UHAT :=
  { T | T.WellFormed ∧ T.UsesOnlyMaskTie .strictPast .leftmost ∧ T.language.Nonempty }

/-- Non-emptiness problem for UHATs restricted to strict future masking and leftmost
tie-breaking. -/
@[expose] def StrictFutureLeftmostUHATNonEmpty : Set UHAT :=
  { T | T.WellFormed ∧ T.UsesOnlyMaskTie .strictFuture .leftmost ∧ T.language.Nonempty }

/-- Non-emptiness problem for UHATs restricted to strict past masking and rightmost
tie-breaking. -/
@[expose] def StrictPastRightmostUHATNonEmpty : Set UHAT :=
  { T | T.WellFormed ∧ T.UsesOnlyMaskTie .strictPast .rightmost ∧ T.language.Nonempty }

/-- Non-emptiness problem for LTL recognizers over non-empty alphabets. -/
@[expose] def LTLNonEmpty : Set LTLRecognizer :=
  { R | 0 < R.alphSize ∧ R.language.Nonempty }

/-- Non-emptiness problem for `P`-only LTL recognizers. -/
@[expose] def PastLTLNonEmpty : Set LTLRecognizer :=
  { R | 0 < R.alphSize ∧ R.formula.IsPastOnly ∧ R.language.Nonempty }

/-- Non-emptiness problem for `F`-only LTL recognizers. -/
@[expose] def FutureLTLNonEmpty : Set LTLRecognizer :=
  { R | 0 < R.alphSize ∧ R.formula.IsFutureOnly ∧ R.language.Nonempty }

end Papers.arxiv_2510_19315
