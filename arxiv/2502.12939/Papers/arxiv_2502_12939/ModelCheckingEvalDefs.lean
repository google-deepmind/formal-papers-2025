module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Nicolas Fröhlich, Teemu
   Hankala, Miika Hannula, Minna Hirvonen, Vivian Holzapfel, Juha Kontinen, Arne Meier, Laura
   Strieker, "Logic and Computation through the Lens of Semirings", arXiv:2502.12939v1,
   https://arxiv.org/abs/2502.12939v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12939.ModelCheckingEq
public import Papers.arxiv_2502_12939.ModelCheckingIdx
public import Papers.arxiv_2502_12939.ModelCheckingVal
public import Papers.arxiv_2502_12939.ModelCheckingHdrFull
public import Papers.arxiv_2502_12939.ModelCheckingSplice
import Mathlib.Tactic.Linarith

/-!
# Algorithm 1 DFS Evaluator Definitions and Tape Invariant (`ModelCheckingEvalDefs`)

This module defines the Section-3 explicit-stack DFS evaluator (`evalStep`, `evalLoop`) for
Algorithm 1 (`procEval`, `main.tex:1192-1212`) together with the shared tape-invariant structures
(`EvalCtx`, `ValidHdrOverlay`, `EvalTapeAt`, `setCurAt`) and scan/hygiene lemmas used by
`ModelCheckingEvalStep` and `ModelCheckingAlgo`.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

/-! ### Part 1: Program Predicates and Algorithm 1 DFS Programs -/

/-- Test whether a tape cell carries the AST cursor mark (`.tok _ true` or `.sym .hdrEndCur`). -/
@[expose] def isCurCell : MCAlpha ⊕ Unit → Bool
  | .inl g => isCur g
  | .inr () => false

/-- Test whether an `MCAlpha` symbol is an active AST ancestor marker. -/
@[expose] def isActiveAnc : MCAlpha → Bool
  | .mBin _ _ => true
  | .sym .mQuantEx => true
  | .sym .mQuantAll => true
  | _ => false

@[simp] theorem isActiveAnc_mBin (b : Bool) (op : BinOp) : isActiveAnc (.mBin b op) = true := rfl
@[simp] theorem isActiveAnc_mQuantEx : isActiveAnc (.sym .mQuantEx) = true := rfl
@[simp] theorem isActiveAnc_mQuantAll : isActiveAnc (.sym .mQuantAll) = true := rfl
@[simp] theorem isActiveAnc_tok (t : HdrTok) (b : Bool) : isActiveAnc (.tok t b) = false := rfl

theorem isActiveAnc_eq (g : MCAlpha) :
    isActiveAnc g =
      match g with
      | .mBin _ _ => true
      | .sym .mQuantEx => true
      | .sym .mQuantAll => true
      | _ => false := rfl

/-- Test whether a tape cell is either an active AST ancestor marker or `.tok .formStart false`. -/
@[expose] def isActiveAncOrForm : MCAlpha ⊕ Unit → Bool
  | .inl g => isActiveAnc g || symEq (.tok .formStart false) g
  | .inr () => false

@[simp] theorem isActiveAncOrForm_inl (g : MCAlpha) :
    isActiveAncOrForm (.inl g) = (isActiveAnc g || symEq (.tok .formStart false) g) := rfl

@[simp] theorem isActiveAncOrForm_inr : isActiveAncOrForm (.inr ()) = false := rfl

/-- Test whether a tape cell is an active quantifier marker (`.mQuantEx` or `.mQuantAll`). -/
@[expose] def isQuantMarkCell : MCAlpha ⊕ Unit → Bool
  | .inl g => isQuantMark g
  | .inr () => false

section EvalPrograms

variable {K : Type u} [Semiring K] {bo : BranchOrder K}

/-- Descend on an equality (`isNeq = false`) or disequality (`isNeq = true`) atom: evaluates
via `evalEqVarSym`, pushes `1`/`0` onto the `K`-stack, restores the atom token, and marks `pEnd`
with `setCur`. -/
@[expose] def descendEqVar (isNeq : Bool) : MCProg K bo :=
  (mcWriteSym (.sym .mAtomPos) .left).seq <|
  ((evalEqVarSym isNeq).toMCProg).seq <|
  (mcIteCell (isSym (.sym .flagOk))
    ((mcWriteSym MCAlpha.blank .right).seq <|
     (mcScanL (isSym (.sym .kSep))).seq <|
     (pushKConst 1).seq <|
     mcScanR (isSym (.sym .mAtomPos)))
    ((mcWriteSym MCAlpha.blank .right).seq <|
     (mcScanL (isSym (.sym .kSep))).seq <|
     (pushKConst 0).seq <|
     mcScanR (isSym (.sym .mAtomPos)))).seq <|
  (mcWriteSym (.tok (if isNeq then .tNeqVar else .tEqVar) false) .left).seq <|
  (mcScanR (isSym (.tok .tEnd false))).seq <|
  (mcMove .left).seq <|
  setCur.toMCProg

/-- Descend on a positive (`neg = false`) or negated (`neg = true`) relational atom: computes
`literalIndex` via `computeRelIdxSym`, pushes `π[idx]` (or `0` if unbound) onto the `K`-stack,
erases scratch, restores the atom token, and marks `pEnd` with `setCur`. -/
@[expose] def descendRelAtom (neg : Bool) : MCProg K bo :=
  let mark : MCSym := if neg then .mAtomNeg else .mAtomPos
  let orig : HdrTok := if neg then .tRelNeg else .tRelPos
  (mcWriteSym (.sym mark) .stay).seq <|
  ((computeRelIdxSym neg).toMCProg).seq <|
  (mcIteCell (isSym (.sym .flagErr))
    ((mcWriteSym MCAlpha.blank .right).seq <|
     (mcScanL (isSym (.sym .kSep))).seq <|
     (pushKConst 0).seq <|
     mcScanR (isSym (.sym mark)))
    (readPiFromIdx.seq <|
     (mcScanR (isSym (.sym .idxEnd))).seq <|
     ((symEraseL (symEq (.sym .envEnd))).toMCProg).seq <|
     mcScanL (isSym (.sym mark)))).seq <|
  (mcWriteSym (.tok orig false) .left).seq <|
  (mcScanR (isSym (.tok .tEnd false))).seq <|
  (mcMove .left).seq <|
  setCur.toMCProg

/-- Descend on a quantifier (`isForall = false` for `∃`, `true` for `∀`): pushes the initial
accumulator `0`/`1` onto the `K`-stack, marks the quantifier, appends frame `(x, 0)`, and enters
the quantified subformula. -/
@[expose] def descendQuant (isForall : Bool) : MCProg K bo :=
  (mcWriteSym (.sym .varMark) .right).seq <|
  (mcScanL (isSym (.sym .kSep))).seq <|
  (pushKConst (if isForall then 1 else 0)).seq <|
  (mcScanR (isSym (.sym .varMark))).seq <|
  (mcWriteSym (.sym (if isForall then .mQuantAll else .mQuantEx)) .stay).seq <|
  pushQuantFrame.toMCProg

/-- One DFS descent step dispatching on the unmarked root token of the current subformula. -/
@[expose] def descendStep : MCProg K bo :=
  FlowProg.switchΓ .rZero id fun g =>
    match g with
    | .tok .tEqVar false => descendEqVar false
    | .tok .tNeqVar false => descendEqVar true
    | .tok .tRelPos false => descendRelAtom false
    | .tok .tRelNeg false => descendRelAtom true
    | .tok .tAnd false => mcWriteSym (.mBin false .and) .left
    | .tok .tOr false => mcWriteSym (.mBin false .or) .left
    | .tok .tCmpEq false => mcWriteSym (.mBin false .cmpEq) .left
    | .tok .tCmpNeq false => mcWriteSym (.mBin false .cmpNeq) .left
    | .tok .tCmpLe false => mcWriteSym (.mBin false .cmpLe) .left
    | .tok .tCmpNle false => mcWriteSym (.mBin false .cmpNle) .left
    | .tok .tExists false => descendQuant false
    | .tok .tForall false => descendQuant true
    | _ => FlowProg.nop

/-- Combine top two values `(v₂ :: v₁ :: stk)` on the `K`-stack according to binary operator `op`,
starting and ending at `.kSep` (`0`). -/
@[expose] def combineBinK (allowLe : Bool) (hLe : allowLe = true → bo.AllowsOp .le) :
    BinOp → MCProg K bo
  | .and => popKBinArith .mul
  | .or => popKBinArith .add
  | .cmpEq => popKBinCmp .eq bo.allowsOp_eq 1 0
  | .cmpNeq => popKBinCmp .eq bo.allowsOp_eq 0 1
  | .cmpLe => if h : allowLe = true then popKBinCmp .le (hLe h) 1 0 else FlowProg.nop
  | .cmpNle => if h : allowLe = true then popKBinCmp .le (hLe h) 0 1 else FlowProg.nop

@[simp] theorem combineBinK_and (allowLe : Bool) (hLe : allowLe = true → bo.AllowsOp .le) :
    combineBinK (K := K) (bo := bo) allowLe hLe .and = popKBinArith .mul := rfl
@[simp] theorem combineBinK_or (allowLe : Bool) (hLe : allowLe = true → bo.AllowsOp .le) :
    combineBinK (K := K) (bo := bo) allowLe hLe .or = popKBinArith .add := rfl
@[simp] theorem combineBinK_cmpEq (allowLe : Bool) (hLe : allowLe = true → bo.AllowsOp .le) :
    combineBinK (K := K) (bo := bo) allowLe hLe .cmpEq = popKBinCmp .eq bo.allowsOp_eq 1 0 := rfl
@[simp] theorem combineBinK_cmpNeq (allowLe : Bool) (hLe : allowLe = true → bo.AllowsOp .le) :
    combineBinK (K := K) (bo := bo) allowLe hLe .cmpNeq = popKBinCmp .eq bo.allowsOp_eq 0 1 := rfl
theorem combineBinK_cmpLe (allowLe : Bool) (hLe : allowLe = true → bo.AllowsOp .le)
    (h : allowLe = true) :
    combineBinK (K := K) (bo := bo) allowLe hLe .cmpLe = popKBinCmp .le (hLe h) 1 0 := by
  simp [combineBinK, h]
theorem combineBinK_cmpNle (allowLe : Bool) (hLe : allowLe = true → bo.AllowsOp .le)
    (h : allowLe = true) :
    combineBinK (K := K) (bo := bo) allowLe hLe .cmpNle = popKBinCmp .le (hLe h) 0 1 := by
  simp [combineBinK, h]

/-- Ascend into an active quantifier marker (`isForall = false` for `∃`, `true` for `∀`):
accumulates the top `K`-stack value into the quantifier accumulator, advances the quantifier frame
for the next domain element if `a + 1 < m`, or pops the frame and restores the quantifier token
if `a + 1 = m`. -/
@[expose] def ascendQuant (isForall : Bool) : MCProg K bo :=
  (mcScanL (isSym (.sym .kSep))).seq <|
  (popKBinArith (if isForall then .mul else .add)).seq <|
  (mcScanR isCurCell).seq <|
  (mcScanR (isSym (.sym .envEnd))).seq <|
  (stepQuantFrame.toMCProg).seq <|
  mcIteCell (isSym (.sym .qRem))
    ((mcScanL isCurCell).seq <|
     (clearCur.toMCProg).seq <|
     (mcScanL isQuantMarkCell).seq <|
     (mcScanR (isSym (.tok .tBody false))).seq <|
     mcMove .left)
    ((popQuantFrame.toMCProg).seq <|
     (mcScanL isQuantMarkCell).seq <|
     (mcWriteSym (.tok (if isForall then .tForall else .tExists) false) .left).seq <|
     mcScanR isCurCell)

/-- One DFS ascent step starting at `pEnd` (marked with `isCurCell`). -/
@[expose] def ascendStep (allowLe : Bool) (hLe : allowLe = true → bo.AllowsOp .le) : MCProg K bo :=
  (mcMove .right).seq <|
  (mcScanL isActiveAncOrForm).seq <|
  FlowProg.switchΓ .rZero id fun g =>
    match g with
    | .tok .formStart false =>
      (mcScanR isCurCell).seq <|
      (clearCur.toMCProg).seq <|
      mcScanL (isSym (.tok .formStart false))
    | .mBin false op =>
      (mcWriteSym (.mBin true op) .left).seq <|
      (mcScanR isCurCell).seq <|
      clearCur.toMCProg
    | .mBin true op =>
      (mcWriteSym (.tok op.toHdrTok false) .right).seq <|
      (mcScanL (isSym (.sym .kSep))).seq <|
      (combineBinK allowLe hLe op).seq <|
      mcScanR isCurCell
    | .sym .mQuantEx => ascendQuant false
    | .sym .mQuantAll => ascendQuant true
    | _ => FlowProg.nop

/-- Single iteration of the Algorithm 1 explicit-stack DFS loop. -/
@[expose] def evalStep (allowLe : Bool) (hLe : allowLe = true → bo.AllowsOp .le) : MCProg K bo :=
  mcIteCell isCurCell (ascendStep allowLe hLe) descendStep

/-- Main explicit-stack DFS evaluation loop (halts upon returning to `.tok .formStart false`). -/
@[expose] def evalLoop (allowLe : Bool) (hLe : allowLe = true → bo.AllowsOp .le) : MCProg K bo :=
  mcWhile (fun x => !isSym (.tok .formStart false) x) (evalStep allowLe hLe)

theorem evalLoop_eq (allowLe : Bool) (hLe : allowLe = true → bo.AllowsOp .le) :
    evalLoop (K := K) (bo := bo) allowLe hLe =
      FlowProg.whileCell .rZero (fun x => !isSym (.tok .formStart false) x)
        (evalStep allowLe hLe) := rfl

theorem descendEqVar_eq (isNeq : Bool) :
    descendEqVar (K := K) (bo := bo) isNeq =
      ((mcWriteSym (.sym .mAtomPos) .left).seq <|
      ((evalEqVarSym isNeq).toMCProg).seq <|
      (mcIteCell (isSym (.sym .flagOk))
        ((mcWriteSym MCAlpha.blank .right).seq <|
         (mcScanL (isSym (.sym .kSep))).seq <|
         (pushKConst 1).seq <|
         mcScanR (isSym (.sym .mAtomPos)))
        ((mcWriteSym MCAlpha.blank .right).seq <|
         (mcScanL (isSym (.sym .kSep))).seq <|
         (pushKConst 0).seq <|
         mcScanR (isSym (.sym .mAtomPos)))).seq <|
      (mcWriteSym (.tok (if isNeq then .tNeqVar else .tEqVar) false) .left).seq <|
      (mcScanR (isSym (.tok .tEnd false))).seq <|
      (mcMove .left).seq <|
      setCur.toMCProg) := rfl

theorem descendRelAtom_eq (neg : Bool) :
    descendRelAtom (K := K) (bo := bo) neg =
      let mark : MCSym := if neg then .mAtomNeg else .mAtomPos
      let orig : HdrTok := if neg then .tRelNeg else .tRelPos
      ((mcWriteSym (.sym mark) .stay).seq <|
      ((computeRelIdxSym neg).toMCProg).seq <|
      (mcIteCell (isSym (.sym .flagErr))
        ((mcWriteSym MCAlpha.blank .right).seq <|
         (mcScanL (isSym (.sym .kSep))).seq <|
         (pushKConst 0).seq <|
         mcScanR (isSym (.sym mark)))
        (readPiFromIdx.seq <|
         (mcScanR (isSym (.sym .idxEnd))).seq <|
         ((symEraseL (symEq (.sym .envEnd))).toMCProg).seq <|
         mcScanL (isSym (.sym mark)))).seq <|
      (mcWriteSym (.tok orig false) .left).seq <|
      (mcScanR (isSym (.tok .tEnd false))).seq <|
      (mcMove .left).seq <|
      setCur.toMCProg) := rfl

theorem descendQuant_eq (isForall : Bool) :
    descendQuant (K := K) (bo := bo) isForall =
      ((mcWriteSym (.sym .varMark) .right).seq <|
      (mcScanL (isSym (.sym .kSep))).seq <|
      (pushKConst (if isForall then 1 else 0)).seq <|
      (mcScanR (isSym (.sym .varMark))).seq <|
      (mcWriteSym (.sym (if isForall then .mQuantAll else .mQuantEx)) .stay).seq <|
      pushQuantFrame.toMCProg) := rfl

end EvalPrograms

/-! ### Part 2: DFS Context, Header Overlay, and Tape Invariant -/

/-- Fixed validated post-Phase-0 background context for Algorithm 1. -/
structure EvalCtx {K : Type u} [Semiring K] (τ : RelVocab) (m : ℕ) (O : Set RelOp)
    (φ₀ : FOFormula τ O) (s₀ : List (ℕ × Fin m)) (π : KInterp τ (Fin m) K) where
  /-- Position of `.piStart` on the work tape. -/
  piStartPos : ℤ
  /-- Validated post-Phase-0 base tape. -/
  TBase : ℤ → MCAlpha ⊕ K
  /-- Nonempty domain witness `1 ≤ m`. -/
  hm : 1 ≤ m
  /-- Post-Phase-0 tape invariant. -/
  hP : PostPhase0 TBase (encodeHdrBody τ m φ₀ s₀) (encodeInterpFin τ π) piStartPos

namespace EvalCtx

variable {K : Type u} [Semiring K] {τ : RelVocab} {m : ℕ} {O : Set RelOp}
  {φ₀ : FOFormula τ O} {s₀ : List (ℕ × Fin m)} {π : KInterp τ (Fin m) K}

/-- Length of `encodeInterpFin τ π` (= `encLength τ m`). -/
@[expose] def P (_ : EvalCtx τ m O φ₀ s₀ π) : ℕ := encLength τ m

theorem P_eq (ctx : EvalCtx τ m O φ₀ s₀ π) : ctx.P = encLength τ m := rfl

/-- Compact header token list `encodeHdrBody τ m φ₀ s₀`. -/
@[expose] def toks (_ : EvalCtx τ m O φ₀ s₀ π) : List HdrTok := encodeHdrBody τ m φ₀ s₀

theorem toks_eq (ctx : EvalCtx τ m O φ₀ s₀ π) : ctx.toks = encodeHdrBody τ m φ₀ s₀ := rfl

/-- Position of `.wSep` on the tape. -/
@[expose] def wSepPos (ctx : EvalCtx τ m O φ₀ s₀ π) : ℤ :=
  ctx.piStartPos + (ctx.P : ℤ) + 1

theorem wSepPos_eq (ctx : EvalCtx τ m O φ₀ s₀ π) :
    ctx.wSepPos = ctx.piStartPos + (ctx.P : ℤ) + 1 := rfl

/-- Position of `.hdrEnd` on the tape. -/
@[expose] def hdrEndPos (ctx : EvalCtx τ m O φ₀ s₀ π) : ℤ :=
  ctx.wSepPos + (ctx.toks.length : ℤ) + 1

theorem hdrEndPos_eq (ctx : EvalCtx τ m O φ₀ s₀ π) :
    ctx.hdrEndPos = ctx.wSepPos + (ctx.toks.length : ℤ) + 1 := rfl

/-- Offset of `.vocabStart` within `toks`. -/
@[expose] def posV (_ : EvalCtx τ m O φ₀ s₀ π) : ℕ := 1 + m

theorem posV_eq (ctx : EvalCtx τ m O φ₀ s₀ π) : ctx.posV = 1 + m := rfl

/-- Offset of `.envStart` within `toks`. -/
@[expose] def posE (_ : EvalCtx τ m O φ₀ s₀ π) : ℕ := 1 + m + 1 + (encodeVocab τ).length

theorem posE_eq (ctx : EvalCtx τ m O φ₀ s₀ π) :
    ctx.posE = 1 + m + 1 + (encodeVocab τ).length := rfl

/-- Offset of `.formStart` within `toks`. -/
@[expose] def posF (ctx : EvalCtx τ m O φ₀ s₀ π) : ℕ :=
  ctx.posE + 1 + (encodeEnv s₀).length

theorem posF_eq (ctx : EvalCtx τ m O φ₀ s₀ π) :
    ctx.posF = ctx.posE + 1 + (encodeEnv s₀).length := rfl

/-- Tape coordinate of `.formStart`. -/
@[expose] def formStartPos (ctx : EvalCtx τ m O φ₀ s₀ π) : ℤ :=
  ctx.wSepPos + 1 + (ctx.posF : ℤ)

theorem formStartPos_eq (ctx : EvalCtx τ m O φ₀ s₀ π) :
    ctx.formStartPos = ctx.wSepPos + 1 + (ctx.posF : ℤ) := rfl

/-- Pure symbolic view of `TBase` (valid on `i ≥ ctx.wSepPos`). -/
@[expose] def hdrBase (ctx : EvalCtx τ m O φ₀ s₀ π) : ℤ → MCAlpha :=
  symView ctx.TBase

theorem pi_length (ctx : EvalCtx τ m O φ₀ s₀ π) :
    (encodeInterpFin τ π).length = ctx.P := by
  let _ := ctx
  exact encodeInterpFin_length τ π

theorem piStartPos_ge_one (ctx : EvalCtx τ m O φ₀ s₀ π) : 1 ≤ ctx.piStartPos :=
  ctx.hP.hpiStart_ge_one

theorem toks_length_eq (ctx : EvalCtx τ m O φ₀ s₀ π) :
    ctx.toks.length = ctx.posF + 1 + (encodeFormula φ₀).length := by
  let _ := ctx
  simp only [toks, encodeHdrBody_eq, posF, posE, List.length_append, List.length_cons,
    encodeUnary_length]
  omega

theorem formStartPos_lt_hdrEndPos (ctx : EvalCtx τ m O φ₀ s₀ π) :
    ctx.formStartPos < ctx.hdrEndPos := by
  have h1 := ctx.toks_length_eq
  dsimp only [formStartPos, hdrEndPos]; omega

theorem hdrBase_wSep (ctx : EvalCtx τ m O φ₀ s₀ π) :
    ctx.hdrBase ctx.wSepPos = .sym .wSep := by
  have h := ctx.hP.hwSep
  rw [ctx.pi_length] at h
  simp [hdrBase, symView_apply, wSepPos, h]

theorem hdrBase_tok (ctx : EvalCtx τ m O φ₀ s₀ π) {k : ℕ} (hk : k < ctx.toks.length) :
    ctx.hdrBase (ctx.wSepPos + 1 + (k : ℤ)) = .tok (ctx.toks[k]'hk) false := by
  have h := ctx.hP.htoks k hk
  rw [ctx.pi_length] at h
  simp [hdrBase, symView_apply, wSepPos, toks, h]
  rfl

theorem hdrBase_hdrEnd (ctx : EvalCtx τ m O φ₀ s₀ π) :
    ctx.hdrBase ctx.hdrEndPos = .sym .hdrEnd := by
  have h := ctx.hP.hhdrEnd
  rw [ctx.pi_length] at h
  simp [hdrBase, symView_apply, hdrEndPos, wSepPos, toks, h]

theorem hdrBase_blank (ctx : EvalCtx τ m O φ₀ s₀ π) {i : ℤ} (hi : ctx.hdrEndPos < i) :
    ctx.hdrBase i = MCAlpha.blank := by
  have h := ctx.hP.hbl i (by dsimp only [hdrEndPos, wSepPos, toks] at hi; rw [ctx.pi_length]; omega)
  simp [hdrBase, symView_apply, h]

theorem hdrBase_domStart (ctx : EvalCtx τ m O φ₀ s₀ π) :
    ctx.hdrBase (ctx.wSepPos + 1) = .tok .domStart false := by
  have h0 : 0 < ctx.toks.length := by have := ctx.toks_length_eq; omega
  have ht0 : ctx.toks[0]'h0 = .domStart := by
    simp only [toks, encodeHdrBody_eq, List.cons_append, List.getElem_cons_zero]
  simpa [ht0] using ctx.hdrBase_tok h0

theorem hdrBase_domOne (ctx : EvalCtx τ m O φ₀ s₀ π) {k : ℕ} (hk : k < m) :
    ctx.hdrBase (ctx.wSepPos + 2 + (k : ℤ)) = .tok .uOne false := by
  have hlt : 1 + k < ctx.toks.length := by
    have := ctx.toks_length_eq; dsimp only [posF, posE] at *; omega
  have htk : ctx.toks[1 + k]'hlt = .uOne := by
    simp only [toks, encodeHdrBody_eq, List.cons_append, Nat.add_comm 1 k, List.getElem_cons_succ,
      List.append_assoc]
    rw [List.getElem_append_left (by simp [encodeUnary_eq_replicate, hk])]
    simp [encodeUnary_eq_replicate]
  rw [show ctx.wSepPos + 2 + (k : ℤ) = ctx.wSepPos + 1 + ((1 + k : ℕ) : ℤ) by omega,
    ctx.hdrBase_tok hlt, htk]

theorem hdrBase_vocabStart (ctx : EvalCtx τ m O φ₀ s₀ π) :
    ctx.hdrBase (ctx.wSepPos + 1 + (ctx.posV : ℤ)) = .tok .vocabStart false := by
  have hlt : ctx.posV < ctx.toks.length := by
    have := ctx.toks_length_eq; dsimp only [posV, posF, posE] at *; omega
  have htk : ctx.toks[ctx.posV]'hlt = .vocabStart := by
    simp only [toks, encodeHdrBody_eq, posV, List.cons_append, Nat.add_comm 1 m,
      List.getElem_cons_succ, List.append_assoc]
    rw [List.getElem_append_right (by simp [encodeUnary_eq_replicate])]
    simp [encodeUnary_eq_replicate]
  rw [ctx.hdrBase_tok hlt, htk]

theorem hdrBase_vocab (ctx : EvalCtx τ m O φ₀ s₀ π) {k : ℕ} (hk : k < (encodeVocab τ).length) :
    ctx.hdrBase (ctx.wSepPos + 1 + ((ctx.posV + 1 + k : ℕ) : ℤ)) =
      .tok ((encodeVocab τ)[k]'hk) false := by
  have hlt : ctx.posV + 1 + k < ctx.toks.length := by
    have := ctx.toks_length_eq; dsimp only [posV, posF, posE] at *; omega
  have hlen1 : ((HdrTok.domStart :: encodeUnary m) ++ [HdrTok.vocabStart]).length = ctx.posV + 1 :=
    by simp [encodeUnary_eq_replicate, posV]; omega
  have hsub : ctx.toks = ((HdrTok.domStart :: encodeUnary m) ++ [HdrTok.vocabStart]) ++
      (encodeVocab τ ++ (.envStart :: encodeEnv s₀) ++ (.formStart :: encodeFormula φ₀)) := by
    simp [toks, encodeHdrBody_eq, List.append_assoc]
  have htk : ctx.toks[ctx.posV + 1 + k]'hlt = (encodeVocab τ)[k]'hk := by
    simp only [hsub]
    rw [List.getElem_append_right (by rw [hlen1]; omega)]
    simp only [hlen1, show ctx.posV + 1 + k - (ctx.posV + 1) = k by omega, List.append_assoc]
    exact List.getElem_append_left hk
  rw [ctx.hdrBase_tok hlt, htk]

theorem hdrBase_envStart (ctx : EvalCtx τ m O φ₀ s₀ π) :
    ctx.hdrBase (ctx.wSepPos + 1 + (ctx.posE : ℤ)) = .tok .envStart false := by
  have hlt : ctx.posE < ctx.toks.length := by
    have := ctx.toks_length_eq; dsimp only [posF, posE] at *; omega
  have hlen1 : ((HdrTok.domStart :: encodeUnary m) ++ (HdrTok.vocabStart :: encodeVocab τ)).length =
      ctx.posE := by simp [encodeUnary_eq_replicate, posE]; omega
  have hsub : ctx.toks = ((HdrTok.domStart :: encodeUnary m) ++
      (HdrTok.vocabStart :: encodeVocab τ)) ++
      (HdrTok.envStart :: (encodeEnv s₀ ++ (HdrTok.formStart :: encodeFormula φ₀))) := by
    simp [toks, encodeHdrBody_eq, List.append_assoc]
  have htk : ctx.toks[ctx.posE]'hlt = .envStart := by
    simp only [hsub]
    rw [List.getElem_append_right (by rw [hlen1])]
    simp only [hlen1, Nat.sub_self, List.getElem_cons_zero]
  rw [ctx.hdrBase_tok hlt, htk]

theorem hdrBase_formStart (ctx : EvalCtx τ m O φ₀ s₀ π) :
    ctx.hdrBase ctx.formStartPos = .tok .formStart false := by
  have hlt : ctx.posF < ctx.toks.length := by have := ctx.toks_length_eq; omega
  have hlen1 : ((HdrTok.domStart :: encodeUnary m) ++ (HdrTok.vocabStart :: encodeVocab τ) ++
      (HdrTok.envStart :: encodeEnv s₀)).length = ctx.posF := by
    simp [encodeUnary_eq_replicate, posF, posE]; omega
  have hsub : ctx.toks = ((HdrTok.domStart :: encodeUnary m) ++
      (HdrTok.vocabStart :: encodeVocab τ) ++ (HdrTok.envStart :: encodeEnv s₀)) ++
      (HdrTok.formStart :: encodeFormula φ₀) := by
    simp [toks, encodeHdrBody_eq, List.append_assoc]
  have htk : ctx.toks[ctx.posF]'hlt = .formStart := by
    simp only [hsub]
    rw [List.getElem_append_right (by rw [hlen1])]
    simp only [hlen1, Nat.sub_self, List.getElem_cons_zero]
  dsimp only [formStartPos]; rw [ctx.hdrBase_tok hlt, htk]

theorem hdrBase_formula (ctx : EvalCtx τ m O φ₀ s₀ π) {k : ℕ}
    (hk : k < (encodeFormula φ₀).length) :
    ctx.hdrBase (ctx.formStartPos + 1 + (k : ℤ)) = .tok ((encodeFormula φ₀)[k]'hk) false := by
  have hlt : ctx.posF + 1 + k < ctx.toks.length := by have := ctx.toks_length_eq; omega
  have hlen1 : ((HdrTok.domStart :: encodeUnary m) ++ (HdrTok.vocabStart :: encodeVocab τ) ++
      (HdrTok.envStart :: encodeEnv s₀) ++ [HdrTok.formStart]).length = ctx.posF + 1 := by
    simp [encodeUnary_eq_replicate, posF, posE]; omega
  have hsub : ctx.toks = ((HdrTok.domStart :: encodeUnary m) ++
      (HdrTok.vocabStart :: encodeVocab τ) ++ (HdrTok.envStart :: encodeEnv s₀) ++
      [HdrTok.formStart]) ++ encodeFormula φ₀ := by
    simp [toks, encodeHdrBody_eq, List.append_assoc]
  have htk : ctx.toks[ctx.posF + 1 + k]'hlt = (encodeFormula φ₀)[k]'hk := by
    simp only [hsub]
    rw [List.getElem_append_right (by rw [hlen1]; omega)]
    simp only [hlen1, show ctx.posF + 1 + k - (ctx.posF + 1) = k by omega]
  rw [show ctx.formStartPos + 1 + (k : ℤ) = ctx.wSepPos + 1 + ((ctx.posF + 1 + k : ℕ) : ℤ) by
    dsimp only [formStartPos]; omega, ctx.hdrBase_tok hlt, htk]

theorem encodeFormula_no_dom_vocab_form {ψ : FOFormula τ O} {t : HdrTok}
    (ht : t ∈ encodeFormula ψ) :
    t ≠ .domStart ∧ t ≠ .vocabStart ∧ t ≠ .formStart := by
  induction ψ with
  | eqVar _ _ | neqVar _ _ =>
    simp only [encodeFormula_eqVar, encodeFormula_neqVar, encodeUnary_eq_replicate,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate] at ht
    rcases ht with ((rfl | ⟨_, rfl⟩) | (rfl | ⟨_, rfl⟩)) | rfl <;> decide
  | relAtom _ _ | negRelAtom _ _ =>
    simp only [encodeFormula_relAtom, encodeFormula_negRelAtom, encodeUnary_eq_replicate,
      encodeVarTuple_eq, List.mem_append, List.mem_cons, List.mem_flatten, List.mem_map,
      List.mem_finRange, true_and, List.not_mem_nil, or_false, List.mem_replicate] at ht
    rcases ht with (rfl | ⟨_, rfl⟩) | (⟨_, ⟨_, rfl⟩, hl⟩ | rfl)
    · decide
    · decide
    · simp only [List.mem_cons, List.mem_replicate] at hl
      rcases hl with rfl | ⟨_, rfl⟩ <;> decide
    · decide
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp only [encodeFormula_and, encodeFormula_or, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | h1 | h2
    · decide
    · exact ih1 h1
    · exact ih2 h2
  | exists_ _ _ ih | forall_ _ _ ih =>
    simp only [encodeFormula_exists, encodeFormula_forall, encodeUnary_eq_replicate,
      List.mem_append, List.mem_cons, List.mem_replicate] at ht
    rcases ht with (rfl | ⟨_, rfl⟩) | (rfl | h1)
    · decide
    · decide
    · decide
    · exact ih h1
  | cmp op _ _ _ ih1 ih2 =>
    simp only [encodeFormula_cmp, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | h1 | h2
    · cases op <;> decide
    · exact ih1 h1
    · exact ih2 h2

theorem toks_no_domStart_pos (ctx : EvalCtx τ m O φ₀ s₀ π) {k : ℕ} (hk0 : 0 < k)
    (hk : k < ctx.toks.length) : ctx.toks[k]'hk ≠ .domStart := by
  let _ := ctx
  exact encodeHdrBody_no_domStart_pos τ m φ₀ s₀ hk0 hk

theorem toks_no_vocabStart_ne (ctx : EvalCtx τ m O φ₀ s₀ π) {k : ℕ} (hk : k < ctx.toks.length)
    (hne : k ≠ ctx.posV) : ctx.toks[k]'hk ≠ .vocabStart := by
  by_cases h1 : k = 0
  · subst h1
    have ht0 : ctx.toks[0]'hk = .domStart := by
      simp only [toks, encodeHdrBody_eq, List.cons_append, List.getElem_cons_zero]
    rw [ht0]; decide
  · by_cases h2 : k < ctx.posV
    · have htk : ctx.toks[k]'hk = .uOne := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        simp only [toks, encodeHdrBody_eq, List.cons_append, List.getElem_cons_succ,
          List.append_assoc]
        rw [List.getElem_append_left (by simp [encodeUnary_eq_replicate, posV] at h2 ⊢; omega)]
        simp [encodeUnary_eq_replicate]
      rw [htk]; decide
    · by_cases h3 : k < ctx.posE
      · have hlen1 : ((HdrTok.domStart :: encodeUnary m) ++ [HdrTok.vocabStart]).length =
            ctx.posV + 1 := by simp [encodeUnary_eq_replicate, posV]; omega
        have hsub : ctx.toks = ((HdrTok.domStart :: encodeUnary m) ++ [HdrTok.vocabStart]) ++
            (encodeVocab τ ++ (.envStart :: encodeEnv s₀) ++ (.formStart :: encodeFormula φ₀)) := by
          simp [toks, encodeHdrBody_eq, List.append_assoc]
        have hmem : ctx.toks[k]'hk ∈ encodeVocab τ := by
          have hget : ctx.toks[k]'hk = (encodeVocab τ)[k - (ctx.posV + 1)]'(by
              dsimp only [posV, posE] at hne h2 h3 ⊢; omega) := by
            simp only [hsub]
            rw [List.getElem_append_right (by rw [hlen1]; omega)]
            simp only [hlen1, List.append_assoc]
            exact List.getElem_append_left (by dsimp only [posV, posE] at hne h2 h3 ⊢; omega)
          rw [hget]; exact List.getElem_mem _
        rcases encodeVocab_mem_tokens hmem with h | h <;> (rw [h]; decide)
      · by_cases h4 : k = ctx.posE
        · subst h4
          have hE := ctx.hdrBase_envStart
          rw [ctx.hdrBase_tok hk] at hE
          have := (MCAlpha.tok.inj hE).1; rw [this]; decide
        · by_cases h5 : k < ctx.posF
          · have hlen1 : ((HdrTok.domStart :: encodeUnary m) ++ (.vocabStart :: encodeVocab τ) ++
                [HdrTok.envStart]).length = ctx.posE + 1 := by
                  simp [encodeUnary_eq_replicate, posE]; omega
            have hsub : ctx.toks = ((HdrTok.domStart :: encodeUnary m) ++
                (.vocabStart :: encodeVocab τ) ++ [HdrTok.envStart]) ++
                (encodeEnv s₀ ++ (.formStart :: encodeFormula φ₀)) := by
              simp [toks, encodeHdrBody_eq, List.append_assoc]
            have hmem : ctx.toks[k]'hk ∈ encodeEnv s₀ := by
              have hget : ctx.toks[k]'hk = (encodeEnv s₀)[k - (ctx.posE + 1)]'(by
                  simp [posF, posE] at h3 h4 h5 ⊢; omega) := by
                simp only [hsub]
                rw [List.getElem_append_right (by rw [hlen1]; omega)]
                simp only [hlen1]
                exact List.getElem_append_left (by simp [posF, posE] at h3 h4 h5 ⊢; omega)
              rw [hget]; exact List.getElem_mem _
            rcases encodeEnv_mem_tokens hmem with h | h | h <;> (rw [h]; decide)
          · by_cases h6 : k = ctx.posF
            · subst h6
              have hF := ctx.hdrBase_formStart
              dsimp only [formStartPos] at hF; rw [ctx.hdrBase_tok hk] at hF
              have := (MCAlpha.tok.inj hF).1; rw [this]; decide
            · have hlen1 : ((HdrTok.domStart :: encodeUnary m) ++
                  (HdrTok.vocabStart :: encodeVocab τ) ++
                  (HdrTok.envStart :: encodeEnv s₀) ++ [HdrTok.formStart]).length = ctx.posF + 1 :=
                by simp [encodeUnary_eq_replicate, posF, posE]; omega
              have hsub : ctx.toks = ((HdrTok.domStart :: encodeUnary m) ++
                  (HdrTok.vocabStart :: encodeVocab τ) ++ (HdrTok.envStart :: encodeEnv s₀) ++
                  [HdrTok.formStart]) ++ encodeFormula φ₀ := by
                simp [toks, encodeHdrBody_eq, List.append_assoc]
              have hmem : ctx.toks[k]'hk ∈ encodeFormula φ₀ := by
                have hget : ctx.toks[k]'hk = (encodeFormula φ₀)[k - (ctx.posF + 1)]'(by
                    have := ctx.toks_length_eq; omega) := by
                  simp only [hsub]
                  rw [List.getElem_append_right (by rw [hlen1]; omega)]
                  simp only [hlen1]
                rw [hget]; exact List.getElem_mem _
              exact (encodeFormula_no_dom_vocab_form hmem).2.1

theorem toks_no_formStart_gt (ctx : EvalCtx τ m O φ₀ s₀ π) {k : ℕ} (hk1 : ctx.posF < k)
    (hk2 : k < ctx.toks.length) : ctx.toks[k]'hk2 ≠ .formStart := by
  have hlen1 : ((HdrTok.domStart :: encodeUnary m) ++ (HdrTok.vocabStart :: encodeVocab τ) ++
      (HdrTok.envStart :: encodeEnv s₀) ++ [HdrTok.formStart]).length = ctx.posF + 1 := by
    simp [encodeUnary_eq_replicate, posF, posE]; omega
  have hsub : ctx.toks = ((HdrTok.domStart :: encodeUnary m) ++
      (HdrTok.vocabStart :: encodeVocab τ) ++ (HdrTok.envStart :: encodeEnv s₀) ++
      [HdrTok.formStart]) ++ encodeFormula φ₀ := by
    simp [toks, encodeHdrBody_eq, List.append_assoc]
  have hmem : ctx.toks[k]'hk2 ∈ encodeFormula φ₀ := by
    have hget : ctx.toks[k]'hk2 = (encodeFormula φ₀)[k - (ctx.posF + 1)]'(by
        have := ctx.toks_length_eq; omega) := by
      simp only [hsub]
      rw [List.getElem_append_right (by rw [hlen1]; omega)]
      simp only [hlen1]
    rw [hget]; exact List.getElem_mem _
  exact (encodeFormula_no_dom_vocab_form hmem).2.2

end EvalCtx

/-- A symbolic header overlay `A` valid during Algorithm 1's DFS over `ctx`: agrees with
`ctx.hdrBase` outside `(formStartPos, hdrEndPos]`, and inside `(formStartPos, hdrEndPos]` only
replaces unmarked tokens with active ancestor marks (`isActiveAnc`) or cursor marks (`cur = true`),
and `.hdrEnd` with `.hdrEndCur`. -/
structure ValidHdrOverlay {K : Type u} [Semiring K] {τ : RelVocab} {m : ℕ} {O : Set RelOp}
    {φ₀ : FOFormula τ O} {s₀ : List (ℕ × Fin m)} {π : KInterp τ (Fin m) K}
    (ctx : EvalCtx τ m O φ₀ s₀ π) (A : ℤ → MCAlpha) : Prop where
  hle : ∀ i : ℤ, i ≤ ctx.formStartPos → A i = ctx.hdrBase i
  hgt : ∀ i : ℤ, ctx.hdrEndPos < i → A i = MCAlpha.blank
  hmid : ∀ i : ℤ, ctx.formStartPos < i → i < ctx.hdrEndPos →
    A i = ctx.hdrBase i ∨ isActiveAnc (A i) = true ∨
    (∃ t : HdrTok, A i = .tok t true ∧ ctx.hdrBase i = .tok t false)
  hend : A ctx.hdrEndPos = .sym .hdrEnd ∨ A ctx.hdrEndPos = .sym .hdrEndCur

namespace ValidHdrOverlay

variable {K : Type u} [Semiring K] {τ : RelVocab} {m : ℕ} {O : Set RelOp}
  {φ₀ : FOFormula τ O} {s₀ : List (ℕ × Fin m)} {π : KInterp τ (Fin m) K}
  {ctx : EvalCtx τ m O φ₀ s₀ π} {A : ℤ → MCAlpha}

theorem of_hdrBase (ctx : EvalCtx τ m O φ₀ s₀ π) : ValidHdrOverlay ctx ctx.hdrBase where
  hle _ _ := rfl
  hgt _ hi := ctx.hdrBase_blank hi
  hmid _ _ _ := Or.inl rfl
  hend := Or.inl ctx.hdrBase_hdrEnd

theorem update_anc (hV : ValidHdrOverlay ctx A) {p : ℤ}
    (hp1 : ctx.formStartPos < p) (hp2 : p < ctx.hdrEndPos) {g : MCAlpha}
    (hg : isActiveAnc g = true) : ValidHdrOverlay ctx (Function.update A p g) where
  hle i hi := by rw [Function.update_of_ne (by omega)]; exact hV.hle i hi
  hgt i hi := by rw [Function.update_of_ne (by omega)]; exact hV.hgt i hi
  hmid i hi1 hi2 := by
    by_cases h1 : i = p
    · subst h1; rw [Function.update_self]; exact Or.inr (Or.inl hg)
    · rw [Function.update_of_ne h1]; exact hV.hmid i hi1 hi2
  hend := by rw [Function.update_of_ne (by omega)]; exact hV.hend

theorem update_restore (hV : ValidHdrOverlay ctx A) {p : ℤ}
    (hp1 : ctx.formStartPos < p) (hp2 : p ≤ ctx.hdrEndPos) :
    ValidHdrOverlay ctx (Function.update A p (ctx.hdrBase p)) where
  hle i hi := by rw [Function.update_of_ne (by omega)]; exact hV.hle i hi
  hgt i hi := by rw [Function.update_of_ne (by omega)]; exact hV.hgt i hi
  hmid i hi1 hi2 := by
    by_cases h1 : i = p
    · subst h1; rw [Function.update_self]; exact Or.inl rfl
    · rw [Function.update_of_ne h1]; exact hV.hmid i hi1 hi2
  hend := by
    by_cases h1 : ctx.hdrEndPos = p
    · rw [h1, Function.update_self, ← h1]; exact Or.inl ctx.hdrBase_hdrEnd
    · rw [Function.update_of_ne h1]; exact hV.hend

theorem no_scratch (hV : ValidHdrOverlay ctx A) {i : ℤ} (hi1 : ctx.wSepPos < i)
    (hi2 : i ≤ ctx.hdrEndPos) :
    A i ≠ .sym .kSep ∧ A i ≠ .sym .piStart ∧ A i ≠ .sym .piMark ∧ A i ≠ .sym .wSep ∧
    A i ≠ .sym .envWorkStart ∧ A i ≠ .sym .envEnd ∧ A i ≠ .sym .qRem ∧ A i ≠ .sym .uMark ∧
    A i ≠ .sym .qStart ∧ A i ≠ .sym .qEnd ∧ A i ≠ .sym .valHit ∧ A i ≠ .sym .idxStart ∧
    A i ≠ .sym .idxSep ∧ A i ≠ .sym .idxEnd ∧ A i ≠ .sym .vMark ∧ A i ≠ .sym .argMark ∧
    A i ≠ .sym .flagOk ∧ A i ≠ .sym .flagErr ∧ A i ≠ .sym .copyMark ∧ A i ≠ .sym .varMark ∧
    A i ≠ .sym .mAtomPos ∧ A i ≠ .sym .mAtomNeg := by
  by_cases h1 : i ≤ ctx.formStartPos
  · rw [hV.hle i h1]
    set k := (i - (ctx.wSepPos + 1)).toNat
    have hk : k < ctx.toks.length := by
      have := ctx.toks_length_eq; dsimp only [EvalCtx.formStartPos] at h1; omega
    have hik : i = ctx.wSepPos + 1 + (k : ℤ) := by omega
    rw [hik, ctx.hdrBase_tok hk]; simp
  · by_cases h2 : i = ctx.hdrEndPos
    · rw [h2]; rcases hV.hend with h | h <;> (rw [h]; simp)
    · rcases hV.hmid i (by omega) (by omega) with hEq | hAnc | ⟨t, hCur, _⟩
      · rw [hEq]
        set k := (i - (ctx.wSepPos + 1)).toNat
        have hk : k < ctx.toks.length := by
          dsimp only [EvalCtx.hdrEndPos] at h2 hi2; omega
        have hik : i = ctx.wSepPos + 1 + (k : ℤ) := by omega
        rw [hik, ctx.hdrBase_tok hk]; simp
      · cases hAi : A i with
        | sym s => rw [hAi] at hAnc; cases s <;> simp [isActiveAnc] at hAnc ⊢
        | tok _ _ => rw [hAi] at hAnc; simp [isActiveAnc] at hAnc
        | mBin _ _ => simp
      · rw [hCur]; simp

theorem no_domStart_gt (hV : ValidHdrOverlay ctx A) {i : ℤ}
    (hi1 : ctx.wSepPos + 1 < i) (hi2 : i ≤ ctx.hdrEndPos) :
    A i ≠ .tok .domStart false := by
  by_cases h1 : i ≤ ctx.formStartPos
  · rw [hV.hle i h1]
    set k := (i - (ctx.wSepPos + 1)).toNat
    have hk : k < ctx.toks.length := by
      have := ctx.toks_length_eq; dsimp only [EvalCtx.formStartPos] at h1; omega
    rw [show i = ctx.wSepPos + 1 + (k : ℤ) by omega, ctx.hdrBase_tok hk]
    intro hc; exact ctx.toks_no_domStart_pos (by omega) hk (MCAlpha.tok.inj hc).1
  · by_cases h2 : i = ctx.hdrEndPos
    · rw [h2]; rcases hV.hend with h | h <;> (rw [h]; simp)
    · rcases hV.hmid i (by omega) (by omega) with hEq | hAnc | ⟨t, hCur, _⟩
      · rw [hEq]
        set k := (i - (ctx.wSepPos + 1)).toNat
        have hk : k < ctx.toks.length := by dsimp only [EvalCtx.hdrEndPos] at h2 hi2; omega
        rw [show i = ctx.wSepPos + 1 + (k : ℤ) by omega, ctx.hdrBase_tok hk]
        intro hc; exact ctx.toks_no_domStart_pos (by omega) hk (MCAlpha.tok.inj hc).1
      · cases hAi : A i with
        | sym _ => simp
        | tok _ _ => rw [hAi] at hAnc; simp [isActiveAnc] at hAnc
        | mBin _ _ => simp
      · rw [hCur]; simp

theorem no_vocabStart_ne (hV : ValidHdrOverlay ctx A) {i : ℤ}
    (hi1 : ctx.wSepPos + 1 < i) (hi2 : i ≤ ctx.hdrEndPos)
    (hne : i ≠ ctx.wSepPos + 1 + (ctx.posV : ℤ)) :
    A i ≠ .tok .vocabStart false := by
  by_cases h1 : i ≤ ctx.formStartPos
  · rw [hV.hle i h1]
    set k := (i - (ctx.wSepPos + 1)).toNat
    have hk : k < ctx.toks.length := by
      have := ctx.toks_length_eq; dsimp only [EvalCtx.formStartPos] at h1; omega
    rw [show i = ctx.wSepPos + 1 + (k : ℤ) by omega, ctx.hdrBase_tok hk]
    intro hc; exact ctx.toks_no_vocabStart_ne hk (by omega) (MCAlpha.tok.inj hc).1
  · by_cases h2 : i = ctx.hdrEndPos
    · rw [h2]; rcases hV.hend with h | h <;> (rw [h]; simp)
    · rcases hV.hmid i (by omega) (by omega) with hEq | hAnc | ⟨t, hCur, _⟩
      · rw [hEq]
        set k := (i - (ctx.wSepPos + 1)).toNat
        have hk : k < ctx.toks.length := by dsimp only [EvalCtx.hdrEndPos] at h2 hi2; omega
        rw [show i = ctx.wSepPos + 1 + (k : ℤ) by omega, ctx.hdrBase_tok hk]
        intro hc; exact ctx.toks_no_vocabStart_ne hk (by omega) (MCAlpha.tok.inj hc).1
      · cases hAi : A i with
        | sym _ => simp
        | tok _ _ => rw [hAi] at hAnc; simp [isActiveAnc] at hAnc
        | mBin _ _ => simp
      · rw [hCur]; simp

theorem no_formStart_gt (hV : ValidHdrOverlay ctx A) {i : ℤ}
    (hi1 : ctx.formStartPos < i) (hi2 : i ≤ ctx.hdrEndPos) :
    A i ≠ .tok .formStart false := by
  by_cases h2 : i = ctx.hdrEndPos
  · rw [h2]; rcases hV.hend with h | h <;> (rw [h]; simp)
  · rcases hV.hmid i hi1 (by omega) with hEq | hAnc | ⟨t, hCur, _⟩
    · rw [hEq]
      set k := (i - (ctx.wSepPos + 1)).toNat
      have hk : k < ctx.toks.length := by
        dsimp only [EvalCtx.hdrEndPos, EvalCtx.formStartPos] at hi1 h2 hi2; omega
      have hkf : ctx.posF < k := by dsimp only [EvalCtx.formStartPos] at hi1; omega
      rw [show i = ctx.wSepPos + 1 + (k : ℤ) by omega, ctx.hdrBase_tok hk]
      intro hc; exact ctx.toks_no_formStart_gt hkf hk (MCAlpha.tok.inj hc).1
    · cases hAi : A i with
      | sym _ => simp
      | tok _ _ => rw [hAi] at hAnc; simp [isActiveAnc] at hAnc
      | mBin _ _ => simp
    · rw [hCur]; simp

theorem no_cur_le_formStart (hV : ValidHdrOverlay ctx A) {i : ℤ}
    (hi1 : ctx.wSepPos ≤ i) (hi2 : i ≤ ctx.formStartPos) : isCur (A i) = false := by
  rw [hV.hle i hi2]
  by_cases hw : i = ctx.wSepPos
  · rw [hw, ctx.hdrBase_wSep]; rfl
  · set k := (i - (ctx.wSepPos + 1)).toNat
    have hk : k < ctx.toks.length := by
      have := ctx.toks_length_eq; dsimp only [EvalCtx.formStartPos] at hi2; omega
    rw [show i = ctx.wSepPos + 1 + (k : ℤ) by omega, ctx.hdrBase_tok hk]; rfl

theorem no_anc_le_formStart (hV : ValidHdrOverlay ctx A) {i : ℤ}
    (hi1 : ctx.wSepPos ≤ i) (hi2 : i ≤ ctx.formStartPos) : isActiveAnc (A i) = false := by
  rw [hV.hle i hi2]
  by_cases hw : i = ctx.wSepPos
  · rw [hw, ctx.hdrBase_wSep]; rfl
  · set k := (i - (ctx.wSepPos + 1)).toNat
    have hk : k < ctx.toks.length := by
      have := ctx.toks_length_eq; dsimp only [EvalCtx.formStartPos] at hi2; omega
    rw [show i = ctx.wSepPos + 1 + (k : ℤ) by omega, ctx.hdrBase_tok hk]; rfl

end ValidHdrOverlay

/-- Apply the cursor mark (`setCur`) to cell `p` of symbolic header `A` (given `A p` is unmarked
header token or `.hdrEnd`). -/
@[expose] def setCurAt (A : ℤ → MCAlpha) (p : ℤ) : ℤ → MCAlpha :=
  Function.update A p
    (match A p with
     | .tok t false => .tok t true
     | .sym .hdrEnd => .sym .hdrEndCur
     | g => g)

theorem setCurAt_eq (A : ℤ → MCAlpha) (p : ℤ) :
    setCurAt A p =
      Function.update A p
        (match A p with
         | .tok t false => .tok t true
         | .sym .hdrEnd => .sym .hdrEndCur
         | g => g) := rfl

theorem setCurAt_of_ne (A : ℤ → MCAlpha) {p i : ℤ} (h : i ≠ p) :
    setCurAt A p i = A i := by
  dsimp only [setCurAt]; exact Function.update_of_ne h _ _

theorem validHdrOverlay_setCurAt {K : Type u} [Semiring K] {τ : RelVocab} {m : ℕ} {O : Set RelOp}
    {φ₀ : FOFormula τ O} {s₀ : List (ℕ × Fin m)} {π : KInterp τ (Fin m) K}
    {ctx : EvalCtx τ m O φ₀ s₀ π} {A : ℤ → MCAlpha} (hV : ValidHdrOverlay ctx A)
    {p : ℤ} (hp1 : ctx.formStartPos < p) (hp2 : p ≤ ctx.hdrEndPos)
    (hAp : A p = ctx.hdrBase p) : ValidHdrOverlay ctx (setCurAt A p) where
  hle i hi := by dsimp only [setCurAt]; rw [Function.update_of_ne (by omega)]; exact hV.hle i hi
  hgt i hi := by dsimp only [setCurAt]; rw [Function.update_of_ne (by omega)]; exact hV.hgt i hi
  hmid i hi1 hi2 := by
    dsimp only [setCurAt]
    by_cases h1 : i = p
    · subst h1; rw [Function.update_self, hAp]
      set k := (i - (ctx.wSepPos + 1)).toNat
      have hk : k < ctx.toks.length := by
        dsimp only [EvalCtx.hdrEndPos, EvalCtx.formStartPos] at hi1 hi2; omega
      have hik : i = ctx.wSepPos + 1 + (k : ℤ) := by
        dsimp only [EvalCtx.formStartPos] at hi1; omega
      have htk : ctx.hdrBase i = .tok (ctx.toks[k]'hk) false := by rw [hik, ctx.hdrBase_tok hk]
      exact Or.inr (Or.inr ⟨ctx.toks[k]'hk, by rw [htk], htk⟩)
    · rw [Function.update_of_ne h1]; exact hV.hmid i hi1 hi2
  hend := by
    dsimp only [setCurAt]
    by_cases h1 : ctx.hdrEndPos = p
    · rw [h1, Function.update_self, hAp, ← h1, ctx.hdrBase_hdrEnd]; exact Or.inr rfl
    · rw [Function.update_of_ne h1]; exact hV.hend

theorem setCurAt_self_isCur {K : Type u} [Semiring K] {τ : RelVocab} {m : ℕ} {O : Set RelOp}
    {φ₀ : FOFormula τ O} {s₀ : List (ℕ × Fin m)} {π : KInterp τ (Fin m) K}
    {ctx : EvalCtx τ m O φ₀ s₀ π} {A : ℤ → MCAlpha}
    {p : ℤ} (hp1 : ctx.formStartPos < p) (hp2 : p ≤ ctx.hdrEndPos)
    (hAp : A p = ctx.hdrBase p) : isCur (setCurAt A p p) = true := by
  dsimp only [setCurAt]; rw [Function.update_self, hAp]
  by_cases hE : p = ctx.hdrEndPos
  · rw [hE, ctx.hdrBase_hdrEnd]; rfl
  · set k := (p - (ctx.wSepPos + 1)).toNat
    have hk : k < ctx.toks.length := by
      dsimp only [EvalCtx.hdrEndPos, EvalCtx.formStartPos] at hp1 hE hp2; omega
    have hpk : p = ctx.wSepPos + 1 + (k : ℤ) := by
      dsimp only [EvalCtx.formStartPos] at hp1; omega
    rw [hpk, ctx.hdrBase_tok hk]; rfl

theorem setCurAt_clear {K : Type u} [Semiring K] {τ : RelVocab} {m : ℕ} {O : Set RelOp}
    {φ₀ : FOFormula τ O} {s₀ : List (ℕ × Fin m)} {π : KInterp τ (Fin m) K}
    {ctx : EvalCtx τ m O φ₀ s₀ π} {A : ℤ → MCAlpha}
    {p : ℤ} (hp1 : ctx.formStartPos < p) (hp2 : p ≤ ctx.hdrEndPos)
    (hAp : A p = ctx.hdrBase p) :
    clearCur.Runs (setCurAt A p) p A p p p 2 := by
  by_cases hE : p = ctx.hdrEndPos
  · subst hE
    have hc : setCurAt A ctx.hdrEndPos ctx.hdrEndPos = .sym .hdrEndCur := by
      dsimp only [setCurAt]; rw [Function.update_self, hAp, ctx.hdrBase_hdrEnd]
    have hr := runs_clearCur_hdrEnd (setCurAt A ctx.hdrEndPos) ctx.hdrEndPos hc
    have hEq : Function.update (setCurAt A ctx.hdrEndPos) ctx.hdrEndPos (.sym .hdrEnd) = A := by
      funext i; dsimp only [setCurAt]
      by_cases h1 : i = ctx.hdrEndPos
      · subst h1; rw [Function.update_self, hAp, ctx.hdrBase_hdrEnd]
      · rw [Function.update_of_ne h1, Function.update_of_ne h1]
    rwa [hEq] at hr
  · set k := (p - (ctx.wSepPos + 1)).toNat
    have hk : k < ctx.toks.length := by
      dsimp only [EvalCtx.hdrEndPos, EvalCtx.formStartPos] at hp1 hE hp2; omega
    have hpk : p = ctx.wSepPos + 1 + (k : ℤ) := by
      dsimp only [EvalCtx.formStartPos] at hp1; omega
    have htok : A p = .tok (ctx.toks[k]'hk) false := by rw [hAp, hpk, ctx.hdrBase_tok hk]
    have hc : setCurAt A p p = .tok (ctx.toks[k]'hk) true := by
      dsimp only [setCurAt]; rw [Function.update_self, htok]
    have hr := runs_clearCur_tok (setCurAt A p) p (ctx.toks[k]'hk) hc
    have hEq : Function.update (setCurAt A p) p (.tok (ctx.toks[k]'hk) false) = A := by
      funext i; dsimp only [setCurAt]
      by_cases h1 : i = p
      · subst h1; rw [Function.update_self, htok]
      · rw [Function.update_of_ne h1, Function.update_of_ne h1]
    rwa [hEq] at hr

theorem setCur_runs {K : Type u} [Semiring K] {τ : RelVocab} {m : ℕ} {O : Set RelOp}
    {φ₀ : FOFormula τ O} {s₀ : List (ℕ × Fin m)} {π : KInterp τ (Fin m) K}
    {ctx : EvalCtx τ m O φ₀ s₀ π} {A : ℤ → MCAlpha}
    {p : ℤ} (hp1 : ctx.formStartPos < p) (hp2 : p ≤ ctx.hdrEndPos)
    (hAp : A p = ctx.hdrBase p) :
    setCur.Runs A p (setCurAt A p) p p p 2 := by
  by_cases hE : p = ctx.hdrEndPos
  · subst hE
    have h1 : A ctx.hdrEndPos = .sym .hdrEnd := by rw [hAp, ctx.hdrBase_hdrEnd]
    have hr := runs_setCur_hdrEnd A ctx.hdrEndPos h1
    have hEq : Function.update A ctx.hdrEndPos (.sym .hdrEndCur) = setCurAt A ctx.hdrEndPos := by
      dsimp only [setCurAt]; rw [h1]
    rwa [hEq] at hr
  · set k := (p - (ctx.wSepPos + 1)).toNat
    have hk : k < ctx.toks.length := by
      dsimp only [EvalCtx.hdrEndPos, EvalCtx.formStartPos] at hp1 hE hp2; omega
    have hpk : p = ctx.wSepPos + 1 + (k : ℤ) := by
      dsimp only [EvalCtx.formStartPos] at hp1; omega
    have h1 : A p = .tok (ctx.toks[k]'hk) false := by rw [hAp, hpk, ctx.hdrBase_tok hk]
    have hr := runs_setCur_tok A p (ctx.toks[k]'hk) h1
    have hEq : Function.update A p (.tok (ctx.toks[k]'hk) true) = setCurAt A p := by
      dsimp only [setCurAt]; rw [h1]
    rwa [hEq] at hr

/-- Full tape invariant at any DFS step: `K`-stack `stk` on `i ≤ 0`, `ctx.TBase` on
`1 ≤ i < ctx.wSepPos`, and `rtEnvTape A ctx.hdrEndPos s₀ qs` on `i ≥ ctx.wSepPos`. -/
structure EvalTapeAt {K : Type u} [Semiring K] {τ : RelVocab} {m : ℕ} {O : Set RelOp}
    {φ₀ : FOFormula τ O} {s₀ : List (ℕ × Fin m)} {π : KInterp τ (Fin m) K}
    (ctx : EvalCtx τ m O φ₀ s₀ π) (A : ℤ → MCAlpha) (stk : List K)
    (qs : List (ℕ × Fin m)) (T : ℤ → MCAlpha ⊕ K) : Prop where
  hstk : KStackAt T stk
  hleft : ∀ i : ℤ, 1 ≤ i → i < ctx.wSepPos → T i = ctx.TBase i
  hright : ∀ i : ℤ, ctx.wSepPos ≤ i → T i = .inl (rtEnvTape A ctx.hdrEndPos s₀ qs i)

namespace EvalTapeAt

variable {K : Type u} [Semiring K] {τ : RelVocab} {m : ℕ} {O : Set RelOp}
  {φ₀ : FOFormula τ O} {s₀ : List (ℕ × Fin m)} {π : KInterp τ (Fin m) K}
  {ctx : EvalCtx τ m O φ₀ s₀ π} {A : ℤ → MCAlpha} {stk : List K}
  {qs : List (ℕ × Fin m)} {T : ℤ → MCAlpha ⊕ K}

theorem envEnd_eq (hT : EvalTapeAt ctx A stk qs T) :
    T (ctx.hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)) = .inl (.sym .envEnd) := by
  rw [hT.hright _ (by dsimp only [EvalCtx.hdrEndPos]; omega), rtEnvTape_end]

theorem hdr_eq (hT : EvalTapeAt ctx A stk qs T) {i : ℤ}
    (hi1 : ctx.wSepPos ≤ i) (hi2 : i ≤ ctx.hdrEndPos) : T i = .inl (A i) := by
  rw [hT.hright i hi1, rtEnvTape_lt _ _ _ _ hi2]

theorem update_hdr (hT : EvalTapeAt ctx A stk qs T) {p : ℤ}
    (hp1 : ctx.wSepPos ≤ p) (hp2 : p ≤ ctx.hdrEndPos) (g : MCAlpha) :
    EvalTapeAt ctx (Function.update A p g) stk qs (Function.update T p (.inl g)) where
  hstk := hT.hstk.update_pos
    (by have := ctx.piStartPos_ge_one; dsimp only [EvalCtx.wSepPos] at hp1; omega) _
  hleft i hi1 hi2 := by rw [Function.update_of_ne (by omega)]; exact hT.hleft i hi1 hi2
  hright i hi := by
    by_cases h1 : i = p
    · subst h1; rw [Function.update_self, rtEnvTape_lt _ _ _ _ hp2, Function.update_self]
    · rw [Function.update_of_ne h1, hT.hright i hi]; congr 1
      by_cases hle : i ≤ ctx.hdrEndPos
      · rw [rtEnvTape_lt _ _ _ _ hle, rtEnvTape_lt _ _ _ _ hle, Function.update_of_ne h1]
      · by_cases hS : i = ctx.hdrEndPos + 1
        · subst hS; rw [rtEnvTape_start, rtEnvTape_start]
        · by_cases hB : i < ctx.hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
          · set u := (i - (ctx.hdrEndPos + 2)).toNat
            have hu : u < (rtEnvBody s₀ qs).length := by omega
            rw [show i = ctx.hdrEndPos + 2 + (u : ℤ) by omega,
              rtEnvTape_body _ _ _ _ hu, rtEnvTape_body _ _ _ _ hu]
          · by_cases hE : i = ctx.hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
            · subst hE; rw [rtEnvTape_end, rtEnvTape_end]
            · rw [rtEnvTape_gt _ _ _ _ (by omega), rtEnvTape_gt _ _ _ _ (by omega),
                Function.update_of_ne h1]

theorem push_k (hT : EvalTapeAt ctx A stk qs T) (v : K) :
    EvalTapeAt ctx A (v :: stk) qs (Function.update T (-(stk.length + 1 : ℤ)) (.inr v)) where
  hstk := hT.hstk.push v
  hleft i hi1 hi2 := by rw [Function.update_of_ne (by omega)]; exact hT.hleft i hi1 hi2
  hright i hi := by
    have := ctx.piStartPos_ge_one; dsimp only [EvalCtx.wSepPos] at hi
    rw [Function.update_of_ne (by omega)]; exact hT.hright i hi

theorem replace_pop2_k {v₁ v₂ : K} (hT : EvalTapeAt ctx A (v₂ :: v₁ :: stk) qs T) (v' : K) :
    EvalTapeAt ctx A (v' :: stk) qs
      (Function.update (Function.update T (-(stk.length + 2 : ℤ)) (.inl MCAlpha.blank))
        (-(stk.length + 1 : ℤ)) (.inr v')) where
  hstk := by
    have h1 := hT.hstk.pop
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h1
    exact h1.replaceTop v'
  hleft i hi1 hi2 := by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hT.hleft i hi1 hi2
  hright i hi := by
    have := ctx.piStartPos_ge_one; dsimp only [EvalCtx.wSepPos] at hi
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hT.hright i hi

theorem of_sym_patch (hT : EvalTapeAt ctx A stk qs T) {A' : ℤ → MCAlpha}
    {qs' : List (ℕ × Fin m)} {lo hi : ℤ} (hlo : ctx.wSepPos ≤ lo)
    (hagree_lt : ∀ i : ℤ, ctx.wSepPos ≤ i → i < lo →
      rtEnvTape A' ctx.hdrEndPos s₀ qs' i = rtEnvTape A ctx.hdrEndPos s₀ qs i)
    (hagree_gt : ∀ i : ℤ, hi < i →
      rtEnvTape A' ctx.hdrEndPos s₀ qs' i = rtEnvTape A ctx.hdrEndPos s₀ qs i) :
    EvalTapeAt ctx A' stk qs'
      (fun i => if lo ≤ i ∧ i ≤ hi then .inl (rtEnvTape A' ctx.hdrEndPos s₀ qs' i) else T i) where
  hstk := hT.hstk.congr_nonpos fun i hi' => by
    have := ctx.piStartPos_ge_one; dsimp only [EvalCtx.wSepPos] at hlo
    rw [ite_eq_right_iff.mpr (fun h => by omega)]
  hleft i hi1 hi2 := by
    rw [ite_eq_right_iff.mpr (fun h => by omega)]; exact hT.hleft i hi1 hi2
  hright i hi' := by
    by_cases hband : lo ≤ i ∧ i ≤ hi
    · rw [ite_eq_left_iff.mpr (fun h => absurd hband h)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hband), hT.hright i hi']
      rcases lt_or_ge i lo with hlt | hge
      · exact congrArg Sum.inl (hagree_lt i hi' hlt).symm
      · exact congrArg Sum.inl (hagree_gt i (by omega)).symm

theorem no_kSep_pos (hT : EvalTapeAt ctx A stk qs T) (hV : ValidHdrOverlay ctx A) {i : ℤ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ ctx.hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)) :
    T i ≠ .inl (.sym .kSep) := by
  by_cases hlt : i < ctx.wSepPos
  · rw [hT.hleft i hi1 hlt]
    by_cases h1 : i < ctx.piStartPos
    · rw [ctx.hP.hpad i hi1 h1]; simp
    · by_cases h2 : i = ctx.piStartPos
      · rw [h2, ctx.hP.hpiStart]; simp
      · set k := (i - (ctx.piStartPos + 1)).toNat
        have hk : k < (encodeInterpFin τ π).length := by
          rw [ctx.pi_length]; dsimp only [EvalCtx.wSepPos] at hlt; omega
        rw [show i = ctx.piStartPos + 1 + (k : ℤ) by omega, ctx.hP.hpi k hk]; simp
  · rw [hT.hright i (by omega)]
    by_cases hW : i = ctx.wSepPos
    · rw [hW, rtEnvTape_lt _ _ _ _ (by dsimp only [EvalCtx.hdrEndPos]; omega),
        hV.hle _ (by dsimp only [EvalCtx.formStartPos]; omega), ctx.hdrBase_wSep]; simp
    · by_cases hH : i ≤ ctx.hdrEndPos
      · rw [rtEnvTape_lt _ _ _ _ hH]
        intro hc; exact (hV.no_scratch (by omega) hH).1 (Sum.inl.inj hc)
      · by_cases hS : i = ctx.hdrEndPos + 1
        · rw [hS, rtEnvTape_start]; simp
        · by_cases hE : i = ctx.hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
          · rw [hE, rtEnvTape_end]; simp
          · set u := (i - (ctx.hdrEndPos + 2)).toNat
            have hu : u < (rtEnvBody s₀ qs).length := by omega
            rw [show i = ctx.hdrEndPos + 2 + (u : ℤ) by omega, rtEnvTape_body _ _ _ _ hu]
            rcases rtEnvBody_mem (List.getElem_mem hu) with h | h | h | h <;> (rw [h]; simp)

theorem cell_ne_sym_of_lt_wSep (hT : EvalTapeAt ctx A stk qs T) {g : MCAlpha}
    (hg1 : g ≠ .sym .kSep) (hg2 : g ≠ .sym .pad) (hg3 : g ≠ .sym .piStart) {i : ℤ}
    (hi0 : 0 ≤ i) (hiW : i < ctx.wSepPos) : T i ≠ .inl g := by
  by_cases h0 : i = 0
  · subst h0; rw [hT.hstk.sep]; intro hc; exact hg1 (Sum.inl.inj hc).symm
  · rw [hT.hleft i (by omega) hiW]
    by_cases h1 : i < ctx.piStartPos
    · rw [ctx.hP.hpad i (by omega) h1]; intro hc; exact hg2 (Sum.inl.inj hc).symm
    · by_cases h2 : i = ctx.piStartPos
      · rw [h2, ctx.hP.hpiStart]; intro hc; exact hg3 (Sum.inl.inj hc).symm
      · set k := (i - (ctx.piStartPos + 1)).toNat
        have hk : k < (encodeInterpFin τ π).length := by
          rw [ctx.pi_length]; dsimp only [EvalCtx.wSepPos] at hiW; omega
        rw [show i = ctx.piStartPos + 1 + (k : ℤ) by omega, ctx.hP.hpi k hk]; simp

theorem isCurCell_false_lt_wSep (hT : EvalTapeAt ctx A stk qs T) {i : ℤ}
    (hi0 : 0 ≤ i) (hiW : i < ctx.wSepPos) :
    (match T i with | .inl g => isCurCell (.inl g) | .inr _ => isCurCell (.inr ())) = false := by
  by_cases h0 : i = 0
  · subst h0; rw [hT.hstk.sep]; rfl
  · rw [hT.hleft i (by omega) hiW]
    by_cases h1 : i < ctx.piStartPos
    · rw [ctx.hP.hpad i (by omega) h1]; rfl
    · by_cases h2 : i = ctx.piStartPos
      · rw [h2, ctx.hP.hpiStart]; rfl
      · set k := (i - (ctx.piStartPos + 1)).toNat
        have hk : k < (encodeInterpFin τ π).length := by
          rw [ctx.pi_length]; dsimp only [EvalCtx.wSepPos] at hiW; omega
        rw [show i = ctx.piStartPos + 1 + (k : ℤ) by omega, ctx.hP.hpi k hk]; rfl

theorem runs_scanL_kSep {bo : BranchOrder K} (hT : EvalTapeAt ctx A stk qs T)
    (hV : ValidHdrOverlay ctx A) (regs : MCReg → K) {h : ℤ}
    (hh1 : 0 ≤ h) (hh2 : h ≤ ctx.hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)) :
    (mcScanL (K := K) (bo := bo) (isSym (.sym .kSep))).Runs regs T h regs T 0 0 h
      (h.toNat + 1) := by
  have hsc := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
    .rZero (isSym (.sym .kSep)) regs T h h.toNat
    (fun k hk => by
      have hne := hT.no_kSep_pos hV (i := h - (k : ℤ)) (by omega) (by omega)
      rcases hc : T (h - (k : ℤ)) with g | v
      · simp only [isSym_inl_decide, decide_eq_false_iff_not]; intro he; exact hne (by rw [hc, he])
      · rfl)
    (by rw [show h - (h.toNat : ℤ) = 0 by omega, hT.hstk.sep]; simp)
  rwa [show h - (h.toNat : ℤ) = 0 by omega] at hsc

theorem runs_scanR_cur_from_zero {bo : BranchOrder K} (hT : EvalTapeAt ctx A stk qs T)
    (hV : ValidHdrOverlay ctx A) (regs : MCReg → K) {pCur : ℤ}
    (hp1 : ctx.formStartPos < pCur) (hp2 : pCur ≤ ctx.hdrEndPos)
    (hcur : isCur (A pCur) = true)
    (hno : ∀ i : ℤ, ctx.formStartPos < i → i < pCur → isCur (A i) = false) :
    (mcScanR (K := K) (bo := bo) isCurCell).Runs regs T 0 regs T pCur 0 pCur
      (pCur.toNat + 1) := by
  have hpPos : 0 ≤ pCur := by
    have := ctx.piStartPos_ge_one; dsimp only [EvalCtx.formStartPos, EvalCtx.wSepPos] at hp1; omega
  have hsc := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
    .rZero isCurCell regs T 0 pCur.toNat
    (fun k hk => by
      rw [zero_add]
      by_cases hlt : (k : ℤ) < ctx.wSepPos
      · have h := hT.isCurCell_false_lt_wSep (i := (k : ℤ)) (by omega) hlt
        rcases hTk : T (k : ℤ) with g | a <;> (rw [hTk] at h; exact h)
      · rw [hT.hdr_eq (by omega) (by omega)]
        by_cases hf : (k : ℤ) ≤ ctx.formStartPos
        · exact hV.no_cur_le_formStart (by omega) hf
        · exact hno (k : ℤ) (by omega) (by omega))
    (by rw [zero_add, show (pCur.toNat : ℤ) = pCur by omega,
          hT.hdr_eq (by dsimp only [EvalCtx.formStartPos] at hp1; omega) hp2]; exact hcur)
  rwa [zero_add, show (pCur.toNat : ℤ) = pCur by omega] at hsc

theorem runs_scanR_cur_from_hdr {bo : BranchOrder K} (hT : EvalTapeAt ctx A stk qs T)
    (regs : MCReg → K) {pStart pCur : ℤ}
    (hp0 : ctx.wSepPos ≤ pStart) (hle : pStart ≤ pCur) (hp2 : pCur ≤ ctx.hdrEndPos)
    (hcur : isCur (A pCur) = true)
    (hno : ∀ i : ℤ, pStart ≤ i → i < pCur → isCur (A i) = false) :
    (mcScanR (K := K) (bo := bo) isCurCell).Runs regs T pStart regs T pCur pStart pCur
      ((pCur - pStart).toNat + 1) := by
  have hsc := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
    .rZero isCurCell regs T pStart (pCur - pStart).toNat
    (fun k hk => by
      rw [hT.hdr_eq (by omega) (by omega)]
      exact hno (pStart + (k : ℤ)) (by omega) (by omega))
    (by rw [show pStart + ((pCur - pStart).toNat : ℤ) = pCur by omega,
          hT.hdr_eq (by omega) hp2]; exact hcur)
  rwa [show pStart + ((pCur - pStart).toNat : ℤ) = pCur by omega] at hsc

theorem runs_scanR_envEnd_from_hdr {bo : BranchOrder K} (hT : EvalTapeAt ctx A stk qs T)
    (hV : ValidHdrOverlay ctx A) (regs : MCReg → K) {p : ℤ}
    (hp1 : ctx.wSepPos < p) (hp2 : p ≤ ctx.hdrEndPos) :
    let envEnd := ctx.hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
    (mcScanR (K := K) (bo := bo) (isSym (.sym .envEnd))).Runs regs T p regs T envEnd p envEnd
      ((envEnd - p).toNat + 1) := by
  dsimp only
  set envEnd := ctx.hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
  have hsc := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
    .rZero (isSym (.sym .envEnd)) regs T p (envEnd - p).toNat
    (fun k hk => by
      set i := p + (k : ℤ)
      rw [hT.hright i (by omega)]
      by_cases hH : i ≤ ctx.hdrEndPos
      · rw [rtEnvTape_lt _ _ _ _ hH]
        simp only [isSym_inl_decide,
          decide_eq_false_iff_not]; exact (hV.no_scratch (by omega) hH).2.2.2.2.2.1
      · by_cases hS : i = ctx.hdrEndPos + 1
        · rw [hS, rtEnvTape_start]; simp
        · set u := (i - (ctx.hdrEndPos + 2)).toNat
          have hu : u < (rtEnvBody s₀ qs).length := by omega
          rw [show i = ctx.hdrEndPos + 2 + (u : ℤ) by omega, rtEnvTape_body _ _ _ _ hu]
          rcases rtEnvBody_mem (List.getElem_mem hu) with h | h | h | h <;> (rw [h]; simp))
    (by rw [show p + ((envEnd - p).toNat : ℤ) = envEnd by omega, hT.envEnd_eq]; simp)
  rwa [show p + ((envEnd - p).toNat : ℤ) = envEnd by omega] at hsc

theorem runs_scanL_cur_from_env {bo : BranchOrder K} (hT : EvalTapeAt ctx A stk qs T)
    (regs : MCReg → K) {pCur hStart : ℤ}
    (hp1 : ctx.wSepPos ≤ pCur) (hp2 : pCur ≤ ctx.hdrEndPos)
    (hh1 : pCur ≤ hStart) (hh2 : hStart ≤ ctx.hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ))
    (hcur : isCur (A pCur) = true)
    (hno : ∀ i : ℤ, pCur < i → i ≤ ctx.hdrEndPos → isCur (A i) = false) :
    (mcScanL (K := K) (bo := bo) isCurCell).Runs regs T hStart regs T pCur pCur hStart
      ((hStart - pCur).toNat + 1) := by
  have hsc := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
    .rZero isCurCell regs T hStart (hStart - pCur).toNat
    (fun k hk => by
      set i := hStart - (k : ℤ)
      rw [hT.hright i (by omega)]
      by_cases hH : i ≤ ctx.hdrEndPos
      · rw [rtEnvTape_lt _ _ _ _ hH]; exact hno i (by omega) hH
      · by_cases hS : i = ctx.hdrEndPos + 1
        · rw [hS, rtEnvTape_start]; rfl
        · by_cases hE : i = ctx.hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
          · rw [hE, rtEnvTape_end]; rfl
          · set u := (i - (ctx.hdrEndPos + 2)).toNat
            have hu : u < (rtEnvBody s₀ qs).length := by omega
            rw [show i = ctx.hdrEndPos + 2 + (u : ℤ) by omega, rtEnvTape_body _ _ _ _ hu]
            rcases rtEnvBody_mem (List.getElem_mem hu) with h | h | h | h <;> (rw [h]; rfl))
    (by rw [show hStart - ((hStart - pCur).toNat : ℤ) = pCur by omega, hT.hdr_eq hp1 hp2]
        exact hcur)
  rwa [show hStart - ((hStart - pCur).toNat : ℤ) = pCur by omega] at hsc

theorem runs_scanL_quant_from_env {bo : BranchOrder K} (hT : EvalTapeAt ctx A stk qs T)
    (regs : MCReg → K) {pQ hStart : ℤ}
    (hp1 : ctx.wSepPos ≤ pQ) (hp2 : pQ ≤ ctx.hdrEndPos)
    (hh1 : pQ ≤ hStart) (hh2 : hStart ≤ ctx.hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ))
    (hqm : isQuantMark (A pQ) = true)
    (hno : ∀ i : ℤ, pQ < i → i ≤ ctx.hdrEndPos → isQuantMark (A i) = false) :
    (mcScanL (K := K) (bo := bo) isQuantMarkCell).Runs regs T hStart regs T pQ pQ hStart
      ((hStart - pQ).toNat + 1) := by
  have hsc := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
    .rZero isQuantMarkCell regs T hStart (hStart - pQ).toNat
    (fun k hk => by
      set i := hStart - (k : ℤ)
      rw [hT.hright i (by omega)]
      by_cases hH : i ≤ ctx.hdrEndPos
      · rw [rtEnvTape_lt _ _ _ _ hH]; exact hno i (by omega) hH
      · by_cases hS : i = ctx.hdrEndPos + 1
        · rw [hS, rtEnvTape_start]; simp [isQuantMarkCell]
        · by_cases hE : i = ctx.hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
          · rw [hE, rtEnvTape_end]; simp [isQuantMarkCell]
          · set u := (i - (ctx.hdrEndPos + 2)).toNat
            have hu : u < (rtEnvBody s₀ qs).length := by omega
            rw [show i = ctx.hdrEndPos + 2 + (u : ℤ) by omega, rtEnvTape_body _ _ _ _ hu]
            rcases rtEnvBody_mem (List.getElem_mem hu) with h | h | h | h <;>
              (rw [h]; simp [isQuantMarkCell]))
    (by rw [show hStart - ((hStart - pQ).toNat : ℤ) = pQ by omega, hT.hdr_eq hp1 hp2]; exact hqm)
  rwa [show hStart - ((hStart - pQ).toNat : ℤ) = pQ by omega] at hsc

end EvalTapeAt

end Papers.arxiv_2502_12939
