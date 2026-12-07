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

public import Papers.arxiv_2510_19315.UHATToLTLPoly
import Mathlib.Tactic.Linarith

/-!
# Exponential-Time B-RASP-to-LTL Translation

This module constructs an explicit singly exponential-time translation `braspToLTL : BRASPProgram →
LTLRecognizer` preserving exact language recognition (`language_braspToLTL`) for every well-formed
B-RASP program across all six `(Mask, TieBreak)` combinations, and proves:

* `exists_computableInO_braspToLTL`: `braspToLTL` is computable in exponential time and space
  `O(2 ^ ((braspSize P + 1) ^ k))`, used together with `LTLNonEmpty ∈ PSPACE` to establish the
  `EXPSPACE` upper bound for `BRASPNonEmpty` in Theorem 5 (`thm:UHAT-emptiness`).
-/

public section

namespace Papers.arxiv_2510_19315

open Turing Turing.MultiTapeTM

/-! ### Decidable Well-Formedness and Formula Translation -/

/-- Decidable boundedness check for `BoolExpr` via its Polish token stream. -/
@[expose] def BoolExpr.isBoundedBy (b : ℕ) (e : BoolExpr) : Bool :=
  e.tokens.all fun t ↦ !decide (t.1 = 2) || decide (t.2 < b)

/-- Clamped-index formulation of `BoolExpr.isBoundedBy` for polynomial-time evaluation. -/
theorem BoolExpr.isBoundedBy_eq_all_min (b : ℕ) (e : BoolExpr) :
    e.isBoundedBy b = e.tokens.all fun t ↦ !decide (t.1 = 2) || decide (min (b + 1) t.2 < b) := by
  unfold BoolExpr.isBoundedBy
  congr 1; funext t; congr 1
  exact decide_eq_decide.mpr (by omega)

theorem BoolExpr.isBoundedBy_eq_true (b : ℕ) (e : BoolExpr) :
    e.isBoundedBy b = true ↔ e.BoundedBy b := by
  induction e with
  | top | bot => simp [isBoundedBy]
  | var k => simp [isBoundedBy]
  | neg e ih => simpa [isBoundedBy] using ih
  | and e₁ e₂ ih₁ ih₂ =>
    simp [isBoundedBy, BoolExpr.boundedBy_and, List.all_append, ← ih₁, ← ih₂]
  | or e₁ e₂ ih₁ ih₂ =>
    simp [isBoundedBy, BoolExpr.boundedBy_or, List.all_append, ← ih₁, ← ih₂]

/-- Decidable boundedness check for `PairBoolExpr` via its Polish token stream. -/
@[expose] def PairBoolExpr.isBoundedBy (b : ℕ) (e : PairBoolExpr) : Bool :=
  e.tokens.all fun t ↦ !(decide (t.1 = 2) || decide (t.1 = 3)) || decide (t.2 < b)

/-- Clamped-index formulation of `PairBoolExpr.isBoundedBy` for polynomial-time evaluation. -/
theorem PairBoolExpr.isBoundedBy_eq_all_min (b : ℕ) (e : PairBoolExpr) :
    e.isBoundedBy b =
      e.tokens.all fun t ↦
        !(decide (t.1 = 2) || decide (t.1 = 3)) || decide (min (b + 1) t.2 < b) := by
  unfold PairBoolExpr.isBoundedBy
  congr 1; funext t; congr 1
  exact decide_eq_decide.mpr (by omega)

theorem PairBoolExpr.isBoundedBy_eq_true (b : ℕ) (e : PairBoolExpr) :
    e.isBoundedBy b = true ↔ e.BoundedBy b := by
  induction e with
  | top | bot => simp [isBoundedBy]
  | varI k | varJ k => simp [isBoundedBy]
  | neg e ih => simpa [isBoundedBy] using ih
  | and e₁ e₂ ih₁ ih₂ =>
    simp [isBoundedBy, PairBoolExpr.boundedBy_and, List.all_append, ← ih₁, ← ih₂]
  | or e₁ e₂ ih₁ ih₂ =>
    simp [isBoundedBy, PairBoolExpr.boundedBy_or, List.all_append, ← ih₁, ← ih₂]

/-- Decidable boundedness check for a `BRASPOp`. -/
@[expose] def BRASPOp.isBoundedBy (b : ℕ) : BRASPOp → Bool
  | .poswise e => e.isBoundedBy b
  | .attn _ _ s v d => s.isBoundedBy b && v.isBoundedBy b && d.isBoundedBy b

theorem BRASPOp.isBoundedBy_eq_true (b : ℕ) (op : BRASPOp) :
    op.isBoundedBy b = true ↔ op.BoundedBy b := by
  cases op with
  | poswise e => exact e.isBoundedBy_eq_true b
  | attn m τ s v d =>
    simp [isBoundedBy, BRASPOp.boundedBy_attn, PairBoolExpr.isBoundedBy_eq_true,
      BoolExpr.isBoundedBy_eq_true, and_assoc]

/-- Decidable check for `BRASPProgram.WellFormed`. -/
@[expose] def BRASPProgram.isWellFormed (P : BRASPProgram) : Bool :=
  decide (0 < P.alphSize) &&
    (P.ops.zipIdx.all fun p ↦ p.1.isBoundedBy (P.alphSize + p.2)) &&
    decide (P.outputVec < P.alphSize + P.ops.length)

/-- Clamped-output formulation of `BRASPProgram.isWellFormed` for polynomial-time evaluation. -/
theorem BRASPProgram.isWellFormed_eq_min (P : BRASPProgram) :
    P.isWellFormed =
      (decide (0 < P.alphSize) &&
        (P.ops.zipIdx.all fun p ↦ p.1.isBoundedBy (P.alphSize + p.2)) &&
        decide (min (P.alphSize + P.ops.length + 1) P.outputVec <
          P.alphSize + P.ops.length)) := by
  cases P
  unfold BRASPProgram.isWellFormed
  congr 1; exact decide_eq_decide.mpr (by omega)

theorem BRASPProgram.isWellFormed_eq_true (P : BRASPProgram) :
    P.isWellFormed = true ↔ P.WellFormed := by
  simp only [isWellFormed, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    and_assoc]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  constructor
  · intro h k hk
    have hmem : (P.ops[k]'hk, k) ∈ P.ops.zipIdx := by
      rw [List.mem_iff_getElem]
      exact ⟨k, by simpa using hk, by simp⟩
    exact (BRASPOp.isBoundedBy_eq_true _ _).mp (h _ hmem)
  · intro h p hp
    rw [List.mem_iff_getElem] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    have hk' : k < P.ops.length := by simpa using hk
    simpa [List.getElem_zipIdx] using (BRASPOp.isBoundedBy_eq_true _ _).mpr (h k hk')

/-- Substitute previously built LTL formulas `ψ` into a `BoolExpr`. -/
@[expose] def boolExprToLTL (ψ : List (LTLFormula ℕ)) : BoolExpr → LTLFormula ℕ
  | .top => .top
  | .bot => .bot
  | .var k => ψ.getD k .bot
  | .neg e => (boolExprToLTL ψ e).neg
  | .and e₁ e₂ => (boolExprToLTL ψ e₁).and (boolExprToLTL ψ e₂)
  | .or e₁ e₂ => (boolExprToLTL ψ e₁).or (boolExprToLTL ψ e₂)

/-- `boolExprToLTL` on `⊤`. -/
@[simp] theorem boolExprToLTL_top (ψ : List (LTLFormula ℕ)) :
    boolExprToLTL ψ .top = .top := rfl

/-- `boolExprToLTL` on `⊥`. -/
@[simp] theorem boolExprToLTL_bot (ψ : List (LTLFormula ℕ)) :
    boolExprToLTL ψ .bot = .bot := rfl

/-- `boolExprToLTL` on a variable reference. -/
@[simp] theorem boolExprToLTL_var (ψ : List (LTLFormula ℕ)) (k : ℕ) :
    boolExprToLTL ψ (.var k) = ψ.getD k .bot := rfl

/-- `boolExprToLTL` on a negation. -/
@[simp] theorem boolExprToLTL_neg (ψ : List (LTLFormula ℕ)) (e : BoolExpr) :
    boolExprToLTL ψ (.neg e) = (boolExprToLTL ψ e).neg := rfl

/-- `boolExprToLTL` on a conjunction. -/
@[simp] theorem boolExprToLTL_and (ψ : List (LTLFormula ℕ)) (e₁ e₂ : BoolExpr) :
    boolExprToLTL ψ (.and e₁ e₂) = (boolExprToLTL ψ e₁).and (boolExprToLTL ψ e₂) := rfl

/-- `boolExprToLTL` on a disjunction. -/
@[simp] theorem boolExprToLTL_or (ψ : List (LTLFormula ℕ)) (e₁ e₂ : BoolExpr) :
    boolExprToLTL ψ (.or e₁ e₂) = (boolExprToLTL ψ e₁).or (boolExprToLTL ψ e₂) := rfl

/-- Specialize query variables `varI` to a Boolean vector `bI` and substitute `ψ` into key
variables `varJ`. -/
@[expose] def pairBoolExprToLTL (bI : List Bool) (ψ : List (LTLFormula ℕ)) :
    PairBoolExpr → LTLFormula ℕ
  | .top => .top
  | .bot => .bot
  | .varI k => if bI.getD k false then .top else .bot
  | .varJ k => ψ.getD k .bot
  | .neg e => (pairBoolExprToLTL bI ψ e).neg
  | .and e₁ e₂ => (pairBoolExprToLTL bI ψ e₁).and (pairBoolExprToLTL bI ψ e₂)
  | .or e₁ e₂ => (pairBoolExprToLTL bI ψ e₁).or (pairBoolExprToLTL bI ψ e₂)

/-- `pairBoolExprToLTL` on `⊤`. -/
@[simp] theorem pairBoolExprToLTL_top (bI : List Bool) (ψ : List (LTLFormula ℕ)) :
    pairBoolExprToLTL bI ψ .top = .top := rfl

/-- `pairBoolExprToLTL` on `⊥`. -/
@[simp] theorem pairBoolExprToLTL_bot (bI : List Bool) (ψ : List (LTLFormula ℕ)) :
    pairBoolExprToLTL bI ψ .bot = .bot := rfl

/-- `pairBoolExprToLTL` on a query-side variable. -/
@[simp] theorem pairBoolExprToLTL_varI (bI : List Bool) (ψ : List (LTLFormula ℕ)) (k : ℕ) :
    pairBoolExprToLTL bI ψ (.varI k) = (if bI.getD k false then .top else .bot) := rfl

/-- `pairBoolExprToLTL` on a key-side variable. -/
@[simp] theorem pairBoolExprToLTL_varJ (bI : List Bool) (ψ : List (LTLFormula ℕ)) (k : ℕ) :
    pairBoolExprToLTL bI ψ (.varJ k) = ψ.getD k .bot := rfl

/-- `pairBoolExprToLTL` on a negation. -/
@[simp] theorem pairBoolExprToLTL_neg (bI : List Bool) (ψ : List (LTLFormula ℕ))
    (e : PairBoolExpr) :
    pairBoolExprToLTL bI ψ (.neg e) = (pairBoolExprToLTL bI ψ e).neg := rfl

/-- `pairBoolExprToLTL` on a conjunction. -/
@[simp] theorem pairBoolExprToLTL_and (bI : List Bool) (ψ : List (LTLFormula ℕ))
    (e₁ e₂ : PairBoolExpr) :
    pairBoolExprToLTL bI ψ (.and e₁ e₂) =
      (pairBoolExprToLTL bI ψ e₁).and (pairBoolExprToLTL bI ψ e₂) := rfl

/-- `pairBoolExprToLTL` on a disjunction. -/
@[simp] theorem pairBoolExprToLTL_or (bI : List Bool) (ψ : List (LTLFormula ℕ))
    (e₁ e₂ : PairBoolExpr) :
    pairBoolExprToLTL bI ψ (.or e₁ e₂) =
      (pairBoolExprToLTL bI ψ e₁).or (pairBoolExprToLTL bI ψ e₂) := rfl

/-- All Boolean vectors of length `m`. -/
@[expose] def boolGrid : ℕ → List (List Bool)
  | 0 => [[]]
  | m + 1 => (boolGrid m).map (false :: ·) ++ (boolGrid m).map (true :: ·)

theorem length_boolGrid (m : ℕ) : (boolGrid m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [boolGrid, ih, Nat.pow_succ]; omega

theorem mem_boolGrid_iff (m : ℕ) (b : List Bool) : b ∈ boolGrid m ↔ b.length = m := by
  induction m generalizing b with
  | zero =>
    simp only [boolGrid, List.mem_singleton, List.length_eq_zero_iff]
  | succ m ih =>
    simp only [boolGrid, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨bs, hbs, rfl⟩ | ⟨bs, hbs, rfl⟩) <;> simp [(ih bs).mp hbs]
    · intro hlen
      cases b with
      | nil => simp at hlen
      | cons hd tl =>
        have htl : tl ∈ boolGrid m := (ih tl).mpr (by simpa using hlen)
        cases hd
        · exact Or.inl ⟨tl, htl, rfl⟩
        · exact Or.inr ⟨tl, htl, rfl⟩

/-- Single attention branch formula for a fixed query-position Boolean profile `bI`. -/
@[expose] def braspAttnBranch (mask : Mask) (tieBreak : TieBreak)
    (score value : PairBoolExpr) (default : BoolExpr)
    (ψ : List (LTLFormula ℕ)) (bI : List Bool) : LTLFormula ℕ :=
  let matchI := LTLFormula.bigAnd ((ψ.zip bI).map fun p ↦ if p.2 then p.1 else p.1.neg)
  let S := pairBoolExprToLTL bI ψ score
  let V := pairBoolExprToLTL bI ψ value
  let D := boolExprToLTL ψ default
  let body := match mask, tieBreak with
    | .strictFuture, .rightmost =>
      (S.neg.since (S.and V)).or (S.past.neg.and D)
    | .strictFuture, .leftmost =>
      (((S.and V).and S.past.neg).past).or (S.past.neg.and D)
    | .strictPast, .leftmost =>
      (S.neg.untilOp (S.and V)).or (S.future.neg.and D)
    | .strictPast, .rightmost =>
      (((S.and V).and S.future.neg).future).or (S.future.neg.and D)
    | .none, .rightmost =>
      ((((S.and V).and S.future.neg).future).or ((S.and V).and S.future.neg)).or
        ((S.neg.and (S.future.neg.and (S.neg.since (S.and V)))).or
          (S.past.neg.and (S.neg.and (S.future.neg.and D))))
    | .none, .leftmost =>
      ((((S.and V).and S.past.neg).past).or ((S.and V).and S.past.neg)).or
        ((S.neg.and (S.past.neg.and (S.neg.untilOp (S.and V)))).or
          (S.past.neg.and (S.neg.and (S.future.neg.and D))))
  matchI.and body

/-- `braspAttnBranch` case equation for `strictFuture` masking and `rightmost` tie-breaking. -/
@[simp] theorem braspAttnBranch_strictFuture_rightmost (score value : PairBoolExpr)
    (default : BoolExpr) (ψ : List (LTLFormula ℕ)) (bI : List Bool) :
    braspAttnBranch .strictFuture .rightmost score value default ψ bI =
      let S := pairBoolExprToLTL bI ψ score
      let V := pairBoolExprToLTL bI ψ value
      let D := boolExprToLTL ψ default
      (LTLFormula.bigAnd ((ψ.zip bI).map fun p ↦ if p.2 then p.1 else p.1.neg)).and
        ((S.neg.since (S.and V)).or (S.past.neg.and D)) := rfl

/-- `braspAttnBranch` case equation for `strictFuture` masking and `leftmost` tie-breaking. -/
@[simp] theorem braspAttnBranch_strictFuture_leftmost (score value : PairBoolExpr)
    (default : BoolExpr) (ψ : List (LTLFormula ℕ)) (bI : List Bool) :
    braspAttnBranch .strictFuture .leftmost score value default ψ bI =
      let S := pairBoolExprToLTL bI ψ score
      let V := pairBoolExprToLTL bI ψ value
      let D := boolExprToLTL ψ default
      (LTLFormula.bigAnd ((ψ.zip bI).map fun p ↦ if p.2 then p.1 else p.1.neg)).and
        ((((S.and V).and S.past.neg).past).or (S.past.neg.and D)) := rfl

/-- `braspAttnBranch` case equation for `strictPast` masking and `leftmost` tie-breaking. -/
@[simp] theorem braspAttnBranch_strictPast_leftmost (score value : PairBoolExpr)
    (default : BoolExpr) (ψ : List (LTLFormula ℕ)) (bI : List Bool) :
    braspAttnBranch .strictPast .leftmost score value default ψ bI =
      let S := pairBoolExprToLTL bI ψ score
      let V := pairBoolExprToLTL bI ψ value
      let D := boolExprToLTL ψ default
      (LTLFormula.bigAnd ((ψ.zip bI).map fun p ↦ if p.2 then p.1 else p.1.neg)).and
        ((S.neg.untilOp (S.and V)).or (S.future.neg.and D)) := rfl

/-- `braspAttnBranch` case equation for `strictPast` masking and `rightmost` tie-breaking. -/
@[simp] theorem braspAttnBranch_strictPast_rightmost (score value : PairBoolExpr)
    (default : BoolExpr) (ψ : List (LTLFormula ℕ)) (bI : List Bool) :
    braspAttnBranch .strictPast .rightmost score value default ψ bI =
      let S := pairBoolExprToLTL bI ψ score
      let V := pairBoolExprToLTL bI ψ value
      let D := boolExprToLTL ψ default
      (LTLFormula.bigAnd ((ψ.zip bI).map fun p ↦ if p.2 then p.1 else p.1.neg)).and
        ((((S.and V).and S.future.neg).future).or (S.future.neg.and D)) := rfl

/-- `braspAttnBranch` case equation for `none` masking and `rightmost` tie-breaking. -/
@[simp] theorem braspAttnBranch_none_rightmost (score value : PairBoolExpr)
    (default : BoolExpr) (ψ : List (LTLFormula ℕ)) (bI : List Bool) :
    braspAttnBranch .none .rightmost score value default ψ bI =
      let S := pairBoolExprToLTL bI ψ score
      let V := pairBoolExprToLTL bI ψ value
      let D := boolExprToLTL ψ default
      (LTLFormula.bigAnd ((ψ.zip bI).map fun p ↦ if p.2 then p.1 else p.1.neg)).and
        (((((S.and V).and S.future.neg).future).or ((S.and V).and S.future.neg)).or
          ((S.neg.and (S.future.neg.and (S.neg.since (S.and V)))).or
            (S.past.neg.and (S.neg.and (S.future.neg.and D))))) := rfl

/-- `braspAttnBranch` case equation for `none` masking and `leftmost` tie-breaking. -/
@[simp] theorem braspAttnBranch_none_leftmost (score value : PairBoolExpr)
    (default : BoolExpr) (ψ : List (LTLFormula ℕ)) (bI : List Bool) :
    braspAttnBranch .none .leftmost score value default ψ bI =
      let S := pairBoolExprToLTL bI ψ score
      let V := pairBoolExprToLTL bI ψ value
      let D := boolExprToLTL ψ default
      (LTLFormula.bigAnd ((ψ.zip bI).map fun p ↦ if p.2 then p.1 else p.1.neg)).and
        (((((S.and V).and S.past.neg).past).or ((S.and V).and S.past.neg)).or
          ((S.neg.and (S.past.neg.and (S.neg.untilOp (S.and V)))).or
            (S.past.neg.and (S.neg.and (S.future.neg.and D))))) := rfl

/-- Single B-RASP operation step updating the list `ψ` of per-vector LTL formulas. -/
@[expose] def braspStep (ψ : List (LTLFormula ℕ)) (op : BRASPOp) : List (LTLFormula ℕ) :=
  let next := match op with
    | .poswise e => boolExprToLTL ψ e
    | .attn m τ s v d =>
      LTLFormula.bigOr ((boolGrid ψ.length).map fun bI ↦ braspAttnBranch m τ s v d ψ bI)
  ψ ++ [next]

/-- `braspStep` on a positionwise operation appends `boolExprToLTL ψ e`. -/
@[simp] theorem braspStep_poswise (ψ : List (LTLFormula ℕ)) (e : BoolExpr) :
    braspStep ψ (.poswise e) = ψ ++ [boolExprToLTL ψ e] := rfl

/-- `braspStep` on an attention operation appends the branch disjunction over `boolGrid`. -/
@[simp] theorem braspStep_attn (ψ : List (LTLFormula ℕ)) (m : Mask) (τ : TieBreak)
    (s v : PairBoolExpr) (d : BoolExpr) :
    braspStep ψ (.attn m τ s v d) =
      ψ ++ [LTLFormula.bigOr ((boolGrid ψ.length).map fun bI ↦
        braspAttnBranch m τ s v d ψ bI)] := rfl

/-- Every `braspStep` increases the length of the formula table by `1`. -/
theorem length_braspStep (ψ : List (LTLFormula ℕ)) (op : BRASPOp) :
    (braspStep ψ op).length = ψ.length + 1 := by
  simp [braspStep]

/-- Explicit translation from a `BRASPProgram` to an equivalent `LTLRecognizer`. -/
@[expose] def braspToLTL (P : BRASPProgram) : LTLRecognizer :=
  if P.isWellFormed then
    let init := (List.range P.alphSize).map LTLFormula.atom
    let ψ := P.ops.foldl braspStep init
    { alphSize := P.alphSize, formula := ψ.getD P.outputVec .bot, outputPos := P.outputPos }
  else
    { alphSize := P.alphSize, formula := .bot, outputPos := P.outputPos }

/-- Translation of a well-formed B-RASP program unfolds to folding `braspStep`. -/
theorem braspToLTL_of_isWellFormed {P : BRASPProgram} (h : P.isWellFormed = true) :
    braspToLTL P =
      let init := (List.range P.alphSize).map LTLFormula.atom
      let ψ := P.ops.foldl braspStep init
      { alphSize := P.alphSize, formula := ψ.getD P.outputVec .bot, outputPos := P.outputPos } := by
  simp [braspToLTL, h]

/-- Translation of a malformed B-RASP program yields the constant `⊥` recognizer. -/
theorem braspToLTL_of_isWellFormed_false {P : BRASPProgram} (h : P.isWellFormed = false) :
    braspToLTL P = { alphSize := P.alphSize, formula := .bot, outputPos := P.outputPos } := by
  simp [braspToLTL, h]

theorem braspToLTL_alphSize (P : BRASPProgram) : (braspToLTL P).alphSize = P.alphSize := by
  cases P; unfold braspToLTL; split_ifs <;> rfl

theorem braspToLTL_outputPos (P : BRASPProgram) : (braspToLTL P).outputPos = P.outputPos := by
  cases P; unfold braspToLTL; split_ifs <;> rfl

/-! ### Semantic Equivalence Proof -/

private theorem eval_boolExprToLTL {w : List ℕ} {i : Fin w.length}
    {vecs : List (List Bool)} {ψ : List (LTLFormula ℕ)}
    (hmatch : ∀ k < ψ.length, (ψ.getD k .bot).eval w i = (vecs.getD k []).getD i.val false)
    {e : BoolExpr} (hb : e.BoundedBy ψ.length) :
    (boolExprToLTL ψ e).eval w i = e.eval (fun k ↦ (vecs.getD k []).getD i.val false) := by
  induction e with
  | top | bot => rfl
  | var k => exact hmatch k hb
  | neg e ih => simp [boolExprToLTL, ih hb]
  | and e₁ e₂ ih₁ ih₂ => simp [boolExprToLTL, ih₁ hb.1, ih₂ hb.2]
  | or e₁ e₂ ih₁ ih₂ => simp [boolExprToLTL, ih₁ hb.1, ih₂ hb.2]

private theorem eval_pairBoolExprToLTL {w : List ℕ} {j : Fin w.length}
    {vecs : List (List Bool)} {ψ : List (LTLFormula ℕ)} {bI : List Bool}
    (hmatch : ∀ k < ψ.length, (ψ.getD k .bot).eval w j = (vecs.getD k []).getD j.val false)
    {e : PairBoolExpr} (hb : e.BoundedBy ψ.length) :
    (pairBoolExprToLTL bI ψ e).eval w j =
      e.eval (fun k ↦ bI.getD k false) (fun k ↦ (vecs.getD k []).getD j.val false) := by
  induction e with
  | top | bot => rfl
  | varI k => simp only [pairBoolExprToLTL, PairBoolExpr.eval_varI]; cases bI.getD k false <;> rfl
  | varJ k => exact hmatch k hb
  | neg e ih => simp [pairBoolExprToLTL, ih hb]
  | and e₁ e₂ ih₁ ih₂ => simp [pairBoolExprToLTL, ih₁ hb.1, ih₂ hb.2]
  | or e₁ e₂ ih₁ ih₂ => simp [pairBoolExprToLTL, ih₁ hb.1, ih₂ hb.2]

private theorem eval_matchI_iff {w : List ℕ} {i : Fin w.length}
    {vecs : List (List Bool)} {ψ : List (LTLFormula ℕ)} {bI : List Bool}
    (hbLen : bI.length = ψ.length)
    (hmatch : ∀ k < ψ.length, (ψ.getD k .bot).eval w i = (vecs.getD k []).getD i.val false) :
    (LTLFormula.bigAnd ((ψ.zip bI).map fun p ↦ if p.2 then p.1 else p.1.neg)).eval w i = true ↔
      ∀ k < ψ.length, bI.getD k false = (vecs.getD k []).getD i.val false := by
  rw [LTLFormula.eval_bigAnd_eq_true]
  constructor
  · intro h k hk
    have hzk : k < (ψ.zip bI).length := by simp [hbLen, hk]
    have hmem : (if bI[k]'(hbLen ▸ hk) then ψ[k]'hk else (ψ[k]'hk).neg) ∈
        (ψ.zip bI).map fun p ↦ if p.2 then p.1 else p.1.neg := by
      rw [List.mem_map]
      refine ⟨(ψ[k]'hk, bI[k]'(hbLen ▸ hk)), ?_, rfl⟩
      rw [List.mem_iff_getElem]
      exact ⟨k, hzk, by simp⟩
    have hev := h _ hmem
    have hmk := hmatch k hk
    rw [getD_eq_getElem _ _ hk] at hmk
    rw [getD_eq_getElem _ _ (hbLen ▸ hk)]
    cases hb : bI[k]'(hbLen ▸ hk) with
    | true => simp [hb, hmk] at hev; exact hev.symm
    | false => simp [hb, hmk] at hev; exact hev.symm
  · intro h φ hφ
    rw [List.mem_map] at hφ
    obtain ⟨p, hp, rfl⟩ := hφ
    rw [List.mem_iff_getElem] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    have hkψ : k < ψ.length := by simpa [hbLen] using hk
    have hkb : k < bI.length := hbLen ▸ hkψ
    have heq := h k hkψ
    rw [getD_eq_getElem _ _ hkb] at heq
    have hmk := hmatch k hkψ
    rw [getD_eq_getElem _ _ hkψ] at hmk
    simp only [List.getElem_zip]
    cases hb : bI[k]'hkb with
    | true => simp only [↓reduceIte]; rw [hmk, ← heq, hb]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, LTLFormula.eval_neg]
      rw [hmk, ← heq, hb]; rfl

private theorem pairBoolExpr_eval_congr {e : PairBoolExpr} {m : ℕ} (hb : e.BoundedBy m)
    {u₁ u₂ v : ℕ → Bool} (hu : ∀ k < m, u₁ k = u₂ k) :
    e.eval u₁ v = e.eval u₂ v := by
  induction e with
  | top | bot | varJ _ => rfl
  | varI k => exact hu k hb
  | neg e ih => simp [ih hb]
  | and e₁ e₂ ih₁ ih₂ => simp [ih₁ hb.1, ih₂ hb.2]
  | or e₁ e₂ ih₁ ih₂ => simp [ih₁ hb.1, ih₂ hb.2]

private theorem head?_filter_range_eq_some_iff (n : ℕ) (p : ℕ → Bool) (j : ℕ) :
    ((List.range n).filter p).head? = some j ↔ j < n ∧ p j = true ∧ ∀ k < j, p k = false := by
  cases h : ((List.range n).filter p) with
  | nil =>
    simp only [List.head?_nil, reduceCtorEq, false_iff, not_and]
    intro hj hpj _
    have : j ∈ (List.range n).filter p := List.mem_filter.mpr ⟨List.mem_range.mpr hj, hpj⟩
    rw [h] at this; simp at this
  | cons hd tl =>
    simp only [List.head?_cons, Option.some.injEq]
    have hmem : hd ∈ (List.range n).filter p := by rw [h]; exact List.mem_cons_self
    obtain ⟨hhr, hhp⟩ := List.mem_filter.mp hmem
    have hhd : hd < n := List.mem_range.mp hhr
    have hsorted : ((List.range n).filter p).Pairwise (· < ·) :=
      List.Pairwise.filter p List.pairwise_lt_range
    rw [h, List.pairwise_cons] at hsorted
    have hmin : ∀ k < hd, p k = false := by
      intro k hk
      by_contra hne
      have hkt : p k = true := Bool.eq_true_of_not_eq_false hne
      have hkmem : k ∈ (List.range n).filter p :=
        List.mem_filter.mpr ⟨List.mem_range.mpr (hk.trans hhd), hkt⟩
      rw [h, List.mem_cons] at hkmem
      rcases hkmem with rfl | hktl
      · omega
      · exact absurd (hsorted.1 k hktl) (by omega)
    constructor
    · rintro rfl; exact ⟨hhd, hhp, hmin⟩
    · rintro ⟨hj, hpj, hlt⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have := hlt hd h1; simp [hhp] at this
      · have := hmin j h2; simp [hpj] at this

private theorem getLast?_filter_range_eq_some_iff' (n : ℕ) (p : ℕ → Bool) (j : ℕ) :
    ((List.range n).filter p).getLast? = some j ↔
      j < n ∧ p j = true ∧ ∀ k, j < k → k < n → p k = false := by
  cases h : ((List.range n).filter p) using List.reverseRecOn with
  | nil =>
    simp only [List.getLast?_nil, reduceCtorEq, false_iff, not_and]
    intro hj hpj _
    have : j ∈ (List.range n).filter p := List.mem_filter.mpr ⟨List.mem_range.mpr hj, hpj⟩
    rw [h] at this; simp at this
  | append_singleton init last =>
    simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
      Option.some.injEq]
    have hmem : last ∈ (List.range n).filter p := by rw [h]; simp
    obtain ⟨hlr, hlp⟩ := List.mem_filter.mp hmem
    have hlast : last < n := List.mem_range.mp hlr
    have hsorted : ((List.range n).filter p).Pairwise (· < ·) :=
      List.Pairwise.filter p List.pairwise_lt_range
    rw [h, List.pairwise_append] at hsorted
    have hmax : ∀ k, last < k → k < n → p k = false := by
      intro k hk hkn
      by_contra hne
      have hkt : p k = true := Bool.eq_true_of_not_eq_false hne
      have hkmem : k ∈ (List.range n).filter p :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hkn, hkt⟩
      rw [h, List.mem_append, List.mem_singleton] at hkmem
      rcases hkmem with hki | rfl
      · exact absurd (hsorted.2.2 k hki last List.mem_cons_self) (by omega)
      · omega
    constructor
    · rintro rfl; exact ⟨hlast, hlp, hmax⟩
    · rintro ⟨hj, hpj, hgt⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have := hmax j h1 hj; simp [hpj] at this
      · have := hgt last h2 hlast; simp [hlp] at this

private theorem filter_range_eq_nil_iff (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p) = [] ↔ ∀ j < n, p j = false := by
  rw [List.filter_eq_nil_iff]
  simp only [List.mem_range, Bool.not_eq_true]

private theorem eval_braspStep {w : List ℕ} {vecs : List (List Bool)} {ψ : List (LTLFormula ℕ)}
    (hlen : vecs.length = ψ.length)
    (hmatch : ∀ k < ψ.length, ∀ i : Fin w.length,
      (ψ.getD k .bot).eval w i = (vecs.getD k []).getD i.val false)
    {op : BRASPOp} (hop : op.BoundedBy ψ.length) :
    ∀ k < (braspStep ψ op).length, ∀ i : Fin w.length,
      ((braspStep ψ op).getD k .bot).eval w i =
        ((vecs ++ [op.eval w.length vecs]).getD k []).getD i.val false := by
  intro k hk i
  unfold braspStep at hk ⊢
  dsimp only at hk ⊢
  simp only [List.length_append, List.length_singleton] at hk
  set next := match op with
    | .poswise e => boolExprToLTL ψ e
    | .attn m τ s v d =>
      LTLFormula.bigOr ((boolGrid ψ.length).map fun bI ↦ braspAttnBranch m τ s v d ψ bI)
  by_cases hlt : k < ψ.length
  · rw [getD_eq_getElem (ψ ++ [next]) .bot (by simp; omega), List.getElem_append_left hlt,
      getD_eq_getElem (vecs ++ [op.eval w.length vecs]) [] (by simp [hlen]; omega),
      List.getElem_append_left (hlen ▸ hlt)]
    have hm := hmatch k hlt i
    rw [getD_eq_getElem ψ .bot hlt, getD_eq_getElem vecs [] (hlen ▸ hlt)] at hm
    exact hm
  · have hkeq : k = ψ.length := by omega
    subst hkeq
    rw [getD_eq_getElem (ψ ++ [next]) .bot (by simp),
      List.getElem_append_right le_rfl,
      getD_eq_getElem (vecs ++ [op.eval w.length vecs]) [] (by simp [hlen]),
      List.getElem_append_right (by omega)]
    simp only [Nat.sub_self, hlen, List.getElem_singleton, next]
    cases op with
    | poswise e =>
      rw [BRASPOp.eval_poswise, getD_eq_getElem _ false (by simp [i.isLt])]
      simp only [List.getElem_map, List.getElem_range]
      exact eval_boolExprToLTL (fun r hr ↦ hmatch r hr i) hop
    | attn mask tieBreak score value default =>
      obtain ⟨hScB, hValB, hDefB⟩ := hop
      have hEvEq : ((BRASPOp.attn mask tieBreak score value default).eval w.length vecs).getD
            i.val false = true ↔
          (LTLFormula.bigOr ((boolGrid ψ.length).map fun bI ↦
            braspAttnBranch mask tieBreak score value default ψ bI)).eval w i = true := by
        set valI := fun r ↦ (vecs.getD r []).getD i.val false
        set valJ := fun j r ↦ (vecs.getD r []).getD j false
        set bI₀ : List Bool := (List.range ψ.length).map valI
        have hbI₀Len : bI₀.length = ψ.length := by simp [bI₀]
        have hbI₀Get : ∀ r < ψ.length, bI₀.getD r false = valI r := fun r hr ↦ by
          rw [getD_eq_getElem _ _ (by simp [bI₀, hr])]; simp [bI₀]
        have hLHS : ((BRASPOp.attn mask tieBreak score value default).eval w.length vecs).getD
            i.val false =
            let ms := (List.range w.length).filter fun j ↦
              mask.holds i.val j && score.eval valI (valJ j)
            match (match tieBreak with | .leftmost => ms.head? | .rightmost => ms.getLast?) with
            | none => default.eval valI
            | some j => value.eval valI (valJ j) := by
          rw [BRASPOp.eval_attn, getD_eq_getElem _ false (by simp [i.isLt])]
          simp only [List.getElem_map, List.getElem_range, valI, valJ]
          rfl
        rw [hLHS, LTLFormula.eval_bigOr_eq_true]
        have hBranch : ∀ (bI : List Bool), bI.length = ψ.length →
            (∀ r < ψ.length, bI.getD r false = valI r) →
            ((let S := pairBoolExprToLTL bI ψ score
              let V := pairBoolExprToLTL bI ψ value
              let D := boolExprToLTL ψ default
              match mask, tieBreak with
              | .strictFuture, .rightmost =>
                (S.neg.since (S.and V)).or (S.past.neg.and D)
              | .strictFuture, .leftmost =>
                (((S.and V).and S.past.neg).past).or (S.past.neg.and D)
              | .strictPast, .leftmost =>
                (S.neg.untilOp (S.and V)).or (S.future.neg.and D)
              | .strictPast, .rightmost =>
                (((S.and V).and S.future.neg).future).or (S.future.neg.and D)
              | .none, .rightmost =>
                ((((S.and V).and S.future.neg).future).or ((S.and V).and S.future.neg)).or
                  ((S.neg.and (S.future.neg.and (S.neg.since (S.and V)))).or
                    (S.past.neg.and (S.neg.and (S.future.neg.and D))))
              | .none, .leftmost =>
                ((((S.and V).and S.past.neg).past).or ((S.and V).and S.past.neg)).or
                  ((S.neg.and (S.past.neg.and (S.neg.untilOp (S.and V)))).or
                    (S.past.neg.and (S.neg.and (S.future.neg.and D))))).eval w i = true ↔
              (let ms := (List.range w.length).filter fun j ↦
                mask.holds i.val j && score.eval valI (valJ j)
              match (match tieBreak with | .leftmost => ms.head? | .rightmost => ms.getLast?) with
              | none => default.eval valI
              | some j => value.eval valI (valJ j)) = true) := by
          intro bI _ hbI
          have hS : ∀ j : Fin w.length,
              (pairBoolExprToLTL bI ψ score).eval w j = score.eval valI (valJ j.val) := fun j ↦ by
            rw [eval_pairBoolExprToLTL (fun r hr ↦ hmatch r hr j) hScB]
            exact pairBoolExpr_eval_congr hScB hbI
          have hV : ∀ j : Fin w.length,
              (pairBoolExprToLTL bI ψ value).eval w j = value.eval valI (valJ j.val) := fun j ↦ by
            rw [eval_pairBoolExprToLTL (fun r hr ↦ hmatch r hr j) hValB]
            exact pairBoolExpr_eval_congr hValB hbI
          have hD : (boolExprToLTL ψ default).eval w i = default.eval valI :=
            eval_boolExprToLTL (fun r hr ↦ hmatch r hr i) hDefB
          set ms := (List.range w.length).filter fun j ↦
            mask.holds i.val j && score.eval valI (valJ j)
          cases mask <;> cases tieBreak
          · -- `none, leftmost`
            simp only [LTLFormula.eval_or, LTLFormula.eval_and, LTLFormula.eval_neg,
              LTLFormula.eval_past_eq_true, LTLFormula.eval_untilOp_eq_true,
              Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', hS, hV, hD]
            cases hhd : ms.head? with
            | none =>
              have hnil : ms = [] := List.head?_eq_none_iff.mp hhd
              have hall : ∀ j < w.length, score.eval valI (valJ j) = false := by
                simpa [ms] using (filter_range_eq_nil_iff _ _).mp hnil
              constructor
              · rintro ((⟨j, _, ⟨hsj, _⟩, _⟩ | ⟨⟨hsi, _⟩, _⟩) |
                  (⟨_, _, j, _, ⟨hsj, _⟩, _⟩ | ⟨_, _, _, hd⟩))
                · simp [hall j.val j.isLt] at hsj
                · simp [hall i.val i.isLt] at hsi
                · simp [hall j.val j.isLt] at hsj
                · exact hd
              · intro hd
                refine Or.inr (Or.inr ⟨?_, hall i.val i.isLt, ?_, hd⟩)
                · rw [Bool.eq_false_iff, ne_eq, LTLFormula.eval_past_eq_true]
                  rintro ⟨j, _, hsj⟩; rw [hS] at hsj; simp [hall j.val j.isLt] at hsj
                · rw [Bool.eq_false_iff, ne_eq, LTLFormula.eval_future_eq_true]
                  rintro ⟨j, _, hsj⟩; rw [hS] at hsj; simp [hall j.val j.isLt] at hsj
            | some j =>
              obtain ⟨hj, hsj, hmin⟩ := (head?_filter_range_eq_some_iff _ _ j).mp hhd
              simp only [Mask.holds_none, Bool.true_and] at hsj hmin
              constructor
              · rintro ((⟨k, hki, ⟨hsk, hvk⟩, hno⟩ | ⟨⟨hsi, hvi⟩, hno⟩) |
                  (⟨hsi, hno, k, hik, ⟨hsk, hvk⟩, hmid⟩ | ⟨hnoP, hnoI, hnoF, _⟩))
                · have hkj : k.val = j := by
                    by_contra hne
                    rcases lt_or_gt_of_ne hne with h1 | h2
                    · have := hmin k.val h1; simp [hsk] at this
                    · have : (pairBoolExprToLTL bI ψ score).past.eval w k = true := by
                        rw [LTLFormula.eval_past_eq_true]
                        exact ⟨⟨j, hj⟩, h2, by rw [hS]; exact hsj⟩
                      simp [this] at hno
                  rwa [← hkj]
                · have hij : i.val = j := by
                    by_contra hne
                    rcases lt_or_gt_of_ne hne with h1 | h2
                    · have := hmin i.val h1; simp [hsi] at this
                    · have : (pairBoolExprToLTL bI ψ score).past.eval w i = true := by
                        rw [LTLFormula.eval_past_eq_true]
                        exact ⟨⟨j, hj⟩, h2, by rw [hS]; exact hsj⟩
                      simp [this] at hno
                  rwa [← hij]
                · have hkj : k.val = j := by
                    by_contra hne
                    rcases lt_or_gt_of_ne hne with h1 | h2
                    · have := hmin k.val h1; simp [hsk] at this
                    · rcases lt_trichotomy j i.val with hji | rfl | hij'
                      · have : (pairBoolExprToLTL bI ψ score).past.eval w i = true := by
                          rw [LTLFormula.eval_past_eq_true]
                          exact ⟨⟨j, hj⟩, hji, by rw [hS]; exact hsj⟩
                        simp [this] at hno
                      · simp [hsj] at hsi
                      · have := hmid ⟨j, hj⟩ hij' h2; simp [hsj] at this
                  rwa [← hkj]
                · rcases lt_trichotomy j i.val with h1 | rfl | h2
                  · have : (pairBoolExprToLTL bI ψ score).past.eval w i = true := by
                      rw [LTLFormula.eval_past_eq_true]
                      exact ⟨⟨j, hj⟩, h1, by rw [hS]; exact hsj⟩
                    simp [this] at hnoP
                  · simp [hsj] at hnoI
                  · have : (pairBoolExprToLTL bI ψ score).future.eval w i = true := by
                      rw [LTLFormula.eval_future_eq_true]
                      exact ⟨⟨j, hj⟩, h2, by rw [hS]; exact hsj⟩
                    simp [this] at hnoF
              · intro hvj
                have hnoLT : ∀ k : Fin w.length, k.val < j →
                    (pairBoolExprToLTL bI ψ score).eval w k = false := fun k hk ↦ by
                  rw [hS]; exact hmin k.val hk
                rcases lt_trichotomy j i.val with h1 | rfl | h2
                · refine Or.inl (Or.inl ⟨⟨j, hj⟩, h1, ⟨hsj, hvj⟩, ?_⟩)
                  rw [Bool.eq_false_iff, ne_eq, LTLFormula.eval_past_eq_true]
                  rintro ⟨k, hkj, hsk⟩; simp [hnoLT k hkj] at hsk
                · refine Or.inl (Or.inr ⟨⟨hsj, hvj⟩, ?_⟩)
                  rw [Bool.eq_false_iff, ne_eq, LTLFormula.eval_past_eq_true]
                  rintro ⟨k, hki, hsk⟩; simp [hnoLT k hki] at hsk
                · refine Or.inr (Or.inl ⟨hmin i.val h2, ?_, ⟨j, hj⟩, h2, ⟨hsj, hvj⟩,
                    fun k _ hkj ↦ hmin k.val hkj⟩)
                  rw [Bool.eq_false_iff, ne_eq, LTLFormula.eval_past_eq_true]
                  rintro ⟨k, hki, hsk⟩; simp [hnoLT k (hki.trans h2)] at hsk
          · -- `none, rightmost`
            simp only [LTLFormula.eval_or, LTLFormula.eval_and, LTLFormula.eval_neg,
              LTLFormula.eval_future_eq_true, LTLFormula.eval_since_eq_true,
              Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', hS, hV, hD]
            cases hgl : ms.getLast? with
            | none =>
              have hnil : ms = [] := List.getLast?_eq_none_iff.mp hgl
              have hall : ∀ j < w.length, score.eval valI (valJ j) = false := by
                simpa [ms] using (filter_range_eq_nil_iff _ _).mp hnil
              constructor
              · rintro ((⟨j, _, ⟨hsj, _⟩, _⟩ | ⟨⟨hsi, _⟩, _⟩) |
                  (⟨_, _, j, _, ⟨hsj, _⟩, _⟩ | ⟨_, _, _, hd⟩))
                · simp [hall j.val j.isLt] at hsj
                · simp [hall i.val i.isLt] at hsi
                · simp [hall j.val j.isLt] at hsj
                · exact hd
              · intro hd
                refine Or.inr (Or.inr ⟨?_, hall i.val i.isLt, ?_, hd⟩)
                · rw [Bool.eq_false_iff, ne_eq, LTLFormula.eval_past_eq_true]
                  rintro ⟨j, _, hsj⟩; rw [hS] at hsj; simp [hall j.val j.isLt] at hsj
                · rw [Bool.eq_false_iff, ne_eq, LTLFormula.eval_future_eq_true]
                  rintro ⟨j, _, hsj⟩; rw [hS] at hsj; simp [hall j.val j.isLt] at hsj
            | some j =>
              obtain ⟨hj, hsj, hmax⟩ := (getLast?_filter_range_eq_some_iff' _ _ j).mp hgl
              simp only [Mask.holds_none, Bool.true_and] at hsj hmax
              constructor
              · rintro ((⟨k, hik, ⟨hsk, hvk⟩, hno⟩ | ⟨⟨hsi, hvi⟩, hno⟩) |
                  (⟨hsi, hno, k, hki, ⟨hsk, hvk⟩, hmid⟩ | ⟨hnoP, hnoI, hnoF, _⟩))
                · have hkj : k.val = j := by
                    by_contra hne
                    rcases lt_or_gt_of_ne hne with h1 | h2
                    · have : (pairBoolExprToLTL bI ψ score).future.eval w k = true := by
                        rw [LTLFormula.eval_future_eq_true]
                        exact ⟨⟨j, hj⟩, h1, by rw [hS]; exact hsj⟩
                      simp [this] at hno
                    · have := hmax k.val h2 k.isLt; simp [hsk] at this
                  rwa [← hkj]
                · have hij : i.val = j := by
                    by_contra hne
                    rcases lt_or_gt_of_ne hne with h1 | h2
                    · have : (pairBoolExprToLTL bI ψ score).future.eval w i = true := by
                        rw [LTLFormula.eval_future_eq_true]
                        exact ⟨⟨j, hj⟩, h1, by rw [hS]; exact hsj⟩
                      simp [this] at hno
                    · have := hmax i.val h2 i.isLt; simp [hsi] at this
                  rwa [← hij]
                · have hkj : k.val = j := by
                    by_contra hne
                    rcases lt_or_gt_of_ne hne with h1 | h2
                    · rcases lt_trichotomy j i.val with hji | rfl | hij'
                      · have := hmid ⟨j, hj⟩ h1 hji; simp [hsj] at this
                      · simp [hsj] at hsi
                      · have : (pairBoolExprToLTL bI ψ score).future.eval w i = true := by
                          rw [LTLFormula.eval_future_eq_true]
                          exact ⟨⟨j, hj⟩, hij', by rw [hS]; exact hsj⟩
                        simp [this] at hno
                    · have := hmax k.val h2 k.isLt; simp [hsk] at this
                  rwa [← hkj]
                · rcases lt_trichotomy j i.val with h1 | rfl | h2
                  · have : (pairBoolExprToLTL bI ψ score).past.eval w i = true := by
                      rw [LTLFormula.eval_past_eq_true]
                      exact ⟨⟨j, hj⟩, h1, by rw [hS]; exact hsj⟩
                    simp [this] at hnoP
                  · simp [hsj] at hnoI
                  · have : (pairBoolExprToLTL bI ψ score).future.eval w i = true := by
                      rw [LTLFormula.eval_future_eq_true]
                      exact ⟨⟨j, hj⟩, h2, by rw [hS]; exact hsj⟩
                    simp [this] at hnoF
              · intro hvj
                have hnoGT : ∀ k : Fin w.length, j < k.val →
                    (pairBoolExprToLTL bI ψ score).eval w k = false := fun k hk ↦ by
                  rw [hS]; exact hmax k.val hk k.isLt
                rcases lt_trichotomy j i.val with h1 | rfl | h2
                · refine Or.inr (Or.inl ⟨hmax i.val h1 i.isLt, ?_, ⟨j, hj⟩, h1, ⟨hsj, hvj⟩,
                    fun k hjk _ ↦ hmax k.val hjk k.isLt⟩)
                  rw [Bool.eq_false_iff, ne_eq, LTLFormula.eval_future_eq_true]
                  rintro ⟨k, hik, hsk⟩; simp [hnoGT k (h1.trans hik)] at hsk
                · refine Or.inl (Or.inr ⟨⟨hsj, hvj⟩, ?_⟩)
                  rw [Bool.eq_false_iff, ne_eq, LTLFormula.eval_future_eq_true]
                  rintro ⟨k, hik, hsk⟩; simp [hnoGT k hik] at hsk
                · refine Or.inl (Or.inl ⟨⟨j, hj⟩, h2, ⟨hsj, hvj⟩, ?_⟩)
                  rw [Bool.eq_false_iff, ne_eq, LTLFormula.eval_future_eq_true]
                  rintro ⟨k, hjk, hsk⟩; simp [hnoGT k hjk] at hsk
          · -- `strictFuture, leftmost`
            simp only [LTLFormula.eval_or, LTLFormula.eval_and, LTLFormula.eval_neg,
              LTLFormula.eval_past_eq_true, Bool.or_eq_true, Bool.and_eq_true,
              Bool.not_eq_true', hS, hV, hD]
            cases hhd : ms.head? with
            | none =>
              have hnil : ms = [] := List.head?_eq_none_iff.mp hhd
              have hall : ∀ j < w.length, j < i.val → score.eval valI (valJ j) = false := by
                intro j hj hji
                have h0 := (filter_range_eq_nil_iff _ _).mp hnil j hj
                simpa [hji] using h0
              constructor
              · rintro (⟨j, hji, ⟨hsj, _⟩, _⟩ | ⟨_, hd⟩)
                · simp [hall j.val j.isLt hji] at hsj
                · exact hd
              · intro hd
                refine Or.inr ⟨?_, hd⟩
                rw [Bool.eq_false_iff, ne_eq, LTLFormula.eval_past_eq_true]
                rintro ⟨j, hji, hsj⟩; rw [hS] at hsj; simp [hall j.val j.isLt hji] at hsj
            | some j =>
              obtain ⟨hj, hmj, hmin⟩ := (head?_filter_range_eq_some_iff _ _ j).mp hhd
              simp only [Bool.and_eq_true, Mask.holds_strictFuture, decide_eq_true_eq] at hmj
              obtain ⟨hji, hsj⟩ := hmj
              constructor
              · rintro (⟨k, hki, ⟨hsk, hvk⟩, hno⟩ | ⟨hno, _⟩)
                · have hkj : k.val = j := by
                    by_contra hne
                    rcases lt_or_gt_of_ne hne with h1 | h2
                    · have := hmin k.val h1; simp [hki, hsk] at this
                    · have : (pairBoolExprToLTL bI ψ score).past.eval w k = true := by
                        rw [LTLFormula.eval_past_eq_true]
                        exact ⟨⟨j, hj⟩, h2, by rw [hS]; exact hsj⟩
                      simp [this] at hno
                  rwa [← hkj]
                · have : (pairBoolExprToLTL bI ψ score).past.eval w i = true := by
                    rw [LTLFormula.eval_past_eq_true]
                    exact ⟨⟨j, hj⟩, hji, by rw [hS]; exact hsj⟩
                  simp [this] at hno
              · intro hvj
                refine Or.inl ⟨⟨j, hj⟩, hji, ⟨hsj, hvj⟩, ?_⟩
                rw [Bool.eq_false_iff, ne_eq, LTLFormula.eval_past_eq_true]
                rintro ⟨k, hkj, hsk⟩
                have := hmin k.val hkj
                rw [hS] at hsk
                simp [hkj.trans hji, hsk] at this
          · -- `strictFuture, rightmost`
            simp only [LTLFormula.eval_or, LTLFormula.eval_and, LTLFormula.eval_neg,
              LTLFormula.eval_since_eq_true, Bool.or_eq_true,
              Bool.and_eq_true, Bool.not_eq_true', hS, hV, hD]
            cases hgl : ms.getLast? with
            | none =>
              have hnil : ms = [] := List.getLast?_eq_none_iff.mp hgl
              have hall : ∀ j < w.length, j < i.val → score.eval valI (valJ j) = false := by
                intro j hj hji
                have h0 := (filter_range_eq_nil_iff _ _).mp hnil j hj
                simpa [hji] using h0
              constructor
              · rintro (⟨j, hji, ⟨hsj, _⟩, _⟩ | ⟨_, hd⟩)
                · simp [hall j.val j.isLt hji] at hsj
                · exact hd
              · intro hd
                refine Or.inr ⟨?_, hd⟩
                rw [Bool.eq_false_iff, ne_eq, LTLFormula.eval_past_eq_true]
                rintro ⟨j, hji, hsj⟩; rw [hS] at hsj; simp [hall j.val j.isLt hji] at hsj
            | some j =>
              obtain ⟨hj, hmj, hmax⟩ := (getLast?_filter_range_eq_some_iff' _ _ j).mp hgl
              simp only [Bool.and_eq_true, Mask.holds_strictFuture, decide_eq_true_eq] at hmj
              obtain ⟨hji, hsj⟩ := hmj
              constructor
              · rintro (⟨k, hki, ⟨hsk, hvk⟩, hmid⟩ | ⟨hno, _⟩)
                · have hkj : k.val = j := by
                    by_contra hne
                    rcases lt_or_gt_of_ne hne with h1 | h2
                    · have := hmid ⟨j, hj⟩ h1 hji; simp [hsj] at this
                    · have := hmax k.val h2 k.isLt; simp [hki, hsk] at this
                  rwa [← hkj]
                · have : (pairBoolExprToLTL bI ψ score).past.eval w i = true := by
                    rw [LTLFormula.eval_past_eq_true]
                    exact ⟨⟨j, hj⟩, hji, by rw [hS]; exact hsj⟩
                  simp [this] at hno
              · intro hvj
                refine Or.inl ⟨⟨j, hj⟩, hji, ⟨hsj, hvj⟩, fun k hjk hki ↦ ?_⟩
                have := hmax k.val hjk k.isLt
                simp only [Mask.holds_strictFuture, decide_eq_true hki, Bool.true_and] at this
                exact this
          · -- `strictPast, leftmost`
            simp only [LTLFormula.eval_or, LTLFormula.eval_and, LTLFormula.eval_neg,
              LTLFormula.eval_untilOp_eq_true, Bool.or_eq_true,
              Bool.and_eq_true, Bool.not_eq_true', hS, hV, hD]
            cases hhd : ms.head? with
            | none =>
              have hnil : ms = [] := List.head?_eq_none_iff.mp hhd
              have hall : ∀ j < w.length, i.val < j → score.eval valI (valJ j) = false := by
                intro j hj hij
                have h0 := (filter_range_eq_nil_iff _ _).mp hnil j hj
                simpa [hij] using h0
              constructor
              · rintro (⟨j, hij, ⟨hsj, _⟩, _⟩ | ⟨_, hd⟩)
                · simp [hall j.val j.isLt hij] at hsj
                · exact hd
              · intro hd
                refine Or.inr ⟨?_, hd⟩
                rw [Bool.eq_false_iff, ne_eq, LTLFormula.eval_future_eq_true]
                rintro ⟨j, hij, hsj⟩; rw [hS] at hsj; simp [hall j.val j.isLt hij] at hsj
            | some j =>
              obtain ⟨hj, hmj, hmin⟩ := (head?_filter_range_eq_some_iff _ _ j).mp hhd
              simp only [Bool.and_eq_true, Mask.holds_strictPast, decide_eq_true_eq] at hmj
              obtain ⟨hij, hsj⟩ := hmj
              constructor
              · rintro (⟨k, hik, ⟨hsk, hvk⟩, hmid⟩ | ⟨hno, _⟩)
                · have hkj : k.val = j := by
                    by_contra hne
                    rcases lt_or_gt_of_ne hne with h1 | h2
                    · have := hmin k.val h1; simp [hik, hsk] at this
                    · have := hmid ⟨j, hj⟩ hij h2; simp [hsj] at this
                  rwa [← hkj]
                · have : (pairBoolExprToLTL bI ψ score).future.eval w i = true := by
                    rw [LTLFormula.eval_future_eq_true]
                    exact ⟨⟨j, hj⟩, hij, by rw [hS]; exact hsj⟩
                  simp [this] at hno
              · intro hvj
                refine Or.inl ⟨⟨j, hj⟩, hij, ⟨hsj, hvj⟩, fun k hik hkj ↦ ?_⟩
                have := hmin k.val hkj
                simp only [Mask.holds_strictPast, decide_eq_true hik, Bool.true_and] at this
                exact this
          · -- `strictPast, rightmost`
            simp only [LTLFormula.eval_or, LTLFormula.eval_and, LTLFormula.eval_neg,
              LTLFormula.eval_future_eq_true, Bool.or_eq_true, Bool.and_eq_true,
              Bool.not_eq_true', hS, hV, hD]
            cases hgl : ms.getLast? with
            | none =>
              have hnil : ms = [] := List.getLast?_eq_none_iff.mp hgl
              have hall : ∀ j < w.length, i.val < j → score.eval valI (valJ j) = false := by
                intro j hj hij
                have h0 := (filter_range_eq_nil_iff _ _).mp hnil j hj
                simpa [hij] using h0
              constructor
              · rintro (⟨j, hij, ⟨hsj, _⟩, _⟩ | ⟨_, hd⟩)
                · simp [hall j.val j.isLt hij] at hsj
                · exact hd
              · intro hd
                refine Or.inr ⟨?_, hd⟩
                rw [Bool.eq_false_iff, ne_eq, LTLFormula.eval_future_eq_true]
                rintro ⟨j, hij, hsj⟩; rw [hS] at hsj; simp [hall j.val j.isLt hij] at hsj
            | some j =>
              obtain ⟨hj, hmj, hmax⟩ := (getLast?_filter_range_eq_some_iff' _ _ j).mp hgl
              simp only [Bool.and_eq_true, Mask.holds_strictPast, decide_eq_true_eq] at hmj
              obtain ⟨hij, hsj⟩ := hmj
              constructor
              · rintro (⟨k, hik, ⟨hsk, hvk⟩, hno⟩ | ⟨hno, _⟩)
                · have hkj : k.val = j := by
                    by_contra hne
                    rcases lt_or_gt_of_ne hne with h1 | h2
                    · have : (pairBoolExprToLTL bI ψ score).future.eval w k = true := by
                        rw [LTLFormula.eval_future_eq_true]
                        exact ⟨⟨j, hj⟩, h1, by rw [hS]; exact hsj⟩
                      simp [this] at hno
                    · have := hmax k.val h2 k.isLt; simp [hik, hsk] at this
                  rwa [← hkj]
                · have : (pairBoolExprToLTL bI ψ score).future.eval w i = true := by
                    rw [LTLFormula.eval_future_eq_true]
                    exact ⟨⟨j, hj⟩, hij, by rw [hS]; exact hsj⟩
                  simp [this] at hno
              · intro hvj
                refine Or.inl ⟨⟨j, hj⟩, hij, ⟨hsj, hvj⟩, ?_⟩
                rw [Bool.eq_false_iff, ne_eq, LTLFormula.eval_future_eq_true]
                rintro ⟨k, hjk, hsk⟩
                have := hmax k.val hjk k.isLt
                rw [hS] at hsk
                simp [hij.trans hjk, hsk] at this
        constructor
        · intro hT
          refine ⟨braspAttnBranch mask tieBreak score value default ψ bI₀,
            List.mem_map.mpr ⟨bI₀, (mem_boolGrid_iff _ _).mpr hbI₀Len, rfl⟩, ?_⟩
          simp only [braspAttnBranch, LTLFormula.eval_and, Bool.and_eq_true]
          exact ⟨(eval_matchI_iff hbI₀Len (fun r hr ↦ hmatch r hr i)).mpr hbI₀Get,
            (hBranch bI₀ hbI₀Len hbI₀Get).mpr hT⟩
        · rintro ⟨_, hmem, hev⟩
          obtain ⟨bI, hbImem, rfl⟩ := List.mem_map.mp hmem
          have hbILen : bI.length = ψ.length := (mem_boolGrid_iff _ _).mp hbImem
          simp only [braspAttnBranch, LTLFormula.eval_and, Bool.and_eq_true] at hev
          have hbIGet := (eval_matchI_iff hbILen (fun r hr ↦ hmatch r hr i)).mp hev.1
          exact (hBranch bI hbILen hbIGet).mp hev.2
      exact Bool.eq_iff_iff.mpr hEvEq.symm

private theorem brasp_ltl_eval_congr {φ : LTLFormula ℕ} {u v : List ℕ} (huv : u = v)
    {i : Fin u.length} {j : Fin v.length} (hij : i.val = j.val) :
    φ.eval u i = φ.eval v j := by
  subst huv
  have : i = j := Fin.ext hij
  rw [this]

/-- **Language equivalence for `braspToLTL`**: every well-formed `BRASPProgram` recognizes the exact
same language as `braspToLTL P`. -/
theorem language_braspToLTL (P : BRASPProgram) (hP : P.WellFormed) :
    ∀ w : List (Fin P.alphSize),
      w ∈ P.language ↔ w.map (Fin.cast (braspToLTL_alphSize P).symm) ∈ (braspToLTL P).language := by
  intro w
  have hwf : P.isWellFormed = true := (P.isWellFormed_eq_true).mpr hP
  have hInv : ∀ (t : ℕ), t ≤ P.ops.length →
      let vecs := (P.ops.take t).foldl (fun acc op ↦ acc ++ [op.eval w.length acc])
        ((List.range P.alphSize).map fun a ↦ w.map fun c ↦ decide (c.val = a))
      let ψ := (P.ops.take t).foldl braspStep ((List.range P.alphSize).map LTLFormula.atom)
      vecs.length = ψ.length ∧ ψ.length = P.alphSize + t ∧
      (∀ v ∈ vecs, v.length = w.length) ∧
      (∀ k < ψ.length, ∀ i : Fin w.length,
        (ψ.getD k .bot).eval (w.map Fin.val) (i.cast (List.length_map _).symm) =
          (vecs.getD k []).getD i.val false) := by
    intro t ht
    induction t with
    | zero =>
      simp only [List.take_zero, List.foldl_nil, List.length_map, List.length_range, Nat.add_zero]
      refine ⟨trivial, trivial, fun v hv ↦ ?_, fun k hk i ↦ ?_⟩
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv; simp
      · rw [getD_eq_getElem ((List.range P.alphSize).map LTLFormula.atom) .bot (by simp [hk]),
          getD_eq_getElem ((List.range P.alphSize).map fun a ↦ w.map fun c ↦ decide (c.val = a))
            [] (by simp [hk])]
        simp only [List.getElem_map, List.getElem_range, LTLFormula.eval_atom]
        rw [getD_eq_getElem (w.map fun c ↦ decide (c.val = k)) false (by simp)]
        simp
    | succ t ih =>
      have hlt : t < P.ops.length := by omega
      obtain ⟨hLen, hψLen, hVLen, hM⟩ := ih (by omega)
      simp only [List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      set vecs := (P.ops.take t).foldl (fun acc op ↦ acc ++ [op.eval w.length acc])
        ((List.range P.alphSize).map fun a ↦ w.map fun c ↦ decide (c.val = a))
      set ψ := (P.ops.take t).foldl braspStep ((List.range P.alphSize).map LTLFormula.atom)
      have hopB : (P.ops[t]'hlt).BoundedBy ψ.length := hψLen ▸ hP.2.1 t hlt
      have hEvLen : ((P.ops[t]'hlt).eval w.length vecs).length = w.length := by
        cases P.ops[t]'hlt with
        | poswise _ => simp
        | attn _ _ _ _ _ => simp [BRASPOp.eval_attn]
      refine ⟨by simp [braspStep, hLen], by simp [braspStep, hψLen]; omega, fun v hv ↦ ?_,
        fun k hk i ↦ ?_⟩
      · rcases List.mem_append.mp hv with hv | hv
        · exact hVLen v hv
        · rw [List.mem_singleton.mp hv]; exact hEvLen
      · have hstep := eval_braspStep (w := w.map Fin.val) (vecs := vecs) (ψ := ψ)
          hLen
          (fun r hr j ↦ by
            simpa using hM r hr (j.cast (List.length_map _)))
          hopB k hk (i.cast (List.length_map _).symm)
        simpa [List.length_map] using hstep
  have hFull := hInv P.ops.length le_rfl
  rw [List.take_length] at hFull
  obtain ⟨_, hψLen, _, hM⟩ := hFull
  set ψ := P.ops.foldl braspStep ((List.range P.alphSize).map LTLFormula.atom)
  have hMapEq : (w.map (Fin.cast (braspToLTL_alphSize P).symm)).map Fin.val = w.map Fin.val := by
    simp [List.map_map, Function.comp_def]
  have hFormEq : (braspToLTL P).formula = ψ.getD P.outputVec .bot := by
    simp [braspToLTL, hwf, ψ]
  have hout : P.outputVec < ψ.length := hψLen ▸ hP.2.2
  change (∃ h : 0 < w.length,
      ((P.evalVecs w).getD P.outputVec []).getD (P.outputPos.index w.length h).val false = true) ↔
    (∃ h : 0 < (w.map (Fin.cast (braspToLTL_alphSize P).symm)).length,
      (braspToLTL P).formula.eval ((w.map (Fin.cast (braspToLTL_alphSize P).symm)).map Fin.val)
        (((braspToLTL P).outputPos.index _ h).cast (List.length_map _).symm) = true)
  constructor
  · rintro ⟨h, hacc⟩
    refine ⟨by simpa using h, ?_⟩
    have hidx : ((braspToLTL P).outputPos.index
          (w.map (Fin.cast (braspToLTL_alphSize P).symm)).length (by simpa using h)).val =
        (P.outputPos.index w.length h).val := by
      cases hp : P.outputPos <;> simp [braspToLTL_outputPos, hp]
    rw [hFormEq,
      brasp_ltl_eval_congr hMapEq
        (j := (P.outputPos.index w.length h).cast (List.length_map _).symm)
        (by simp [Fin.val_cast, hidx]),
      hM P.outputVec hout (P.outputPos.index w.length h)]
    exact hacc
  · rintro ⟨h, hev⟩
    have hw : 0 < w.length := by simpa using h
    refine ⟨hw, ?_⟩
    have hidx : ((braspToLTL P).outputPos.index
          (w.map (Fin.cast (braspToLTL_alphSize P).symm)).length h).val =
        (P.outputPos.index w.length hw).val := by
      cases hp : P.outputPos <;> simp [braspToLTL_outputPos, hp]
    rw [hFormEq,
      brasp_ltl_eval_congr hMapEq
        (j := (P.outputPos.index w.length hw).cast (List.length_map _).symm)
        (by simp [Fin.val_cast, hidx]),
      hM P.outputVec hout (P.outputPos.index w.length hw)] at hev
    exact hev

end Papers.arxiv_2510_19315
