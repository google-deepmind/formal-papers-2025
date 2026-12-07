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

public import Papers.arxiv_2510_19315.BRASPToLTL
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential-Time Bound for B-RASP-to-LTL Translation

This module constructs the budget-guarded padded realization `braspToLTLPad` and proves
`exists_computableInO_braspToLTL`: `braspToLTL` is computable in exponential time and space
`O(2 ^ ((braspSize P + 1) ^ k))`.
-/

public section

namespace Papers.arxiv_2510_19315

open Turing Turing.MultiTapeTM

/-! ### Padded Polynomial-Time Realization and Exponential-Time Bound -/

/-- Guarded single step of `boolGrid` within encoding budget `N`. -/
@[expose] def boolGridStepCap (N : ℕ) (acc : List (List Bool)) : List (List Bool) :=
  let next := acc.map (false :: ·) ++ acc.map (true :: ·)
  if (encList encBits next).length ≤ N then next else []

/-- Guarded enumeration of `{false, true}^m` within encoding budget `N`. -/
@[expose] def boolGridCap (m N : ℕ) : List (List Bool) :=
  (boolGridStepCap N)^[m] [[]]

/-- Guarded single B-RASP step within encoding budget `N`. -/
@[expose] def braspStepCap (N : ℕ) (ψ : List (LTLFormula ℕ)) (op : BRASPOp) :
    List (LTLFormula ℕ) :=
  let next := match op with
    | .poswise e => boolExprToLTL ψ e
    | .attn m τ s v d =>
      LTLFormula.bigOr ((boolGridCap ψ.length N).map fun bI ↦ braspAttnBranch m τ s v d ψ bI)
  let out := ψ ++ [next]
  if (encList encLTLFormula out).length ≤ N then out else []

/-- Padded version of `braspToLTL` taking a unary budget `N`. -/
@[expose] def braspToLTLPad (p : BRASPProgram × ℕ) : LTLRecognizer :=
  let P := p.1
  let N := p.2
  if P.isWellFormed then
    let init := (List.range P.alphSize).map LTLFormula.atom
    let initCap := if (encList encLTLFormula init).length ≤ N then init else []
    let ψ := P.ops.foldl (braspStepCap N) initCap
    { alphSize := P.alphSize, formula := ψ.getD P.outputVec .bot, outputPos := P.outputPos }
  else
    { alphSize := P.alphSize, formula := .bot, outputPos := P.outputPos }

/-- Polynomial exponent `ν(P) = 16 * (braspSize P + 1) ^ 2` for the padded B-RASP translation. -/
@[expose] def braspLTLPadExp (P : BRASPProgram) : ℕ :=
  16 * (braspSize P + 1) ^ 2

private theorem getD_min_length {α : Type*} (xs : List α) (k : ℕ) (d : α) :
    xs.getD (min xs.length k) d = xs.getD k d := by
  by_cases hk : k < xs.length
  · rw [Nat.min_eq_right hk.le]
  · rw [Nat.min_eq_left (Nat.le_of_not_lt hk)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk)]

private theorem lt_iff_min_succ_lt (b k : ℕ) : k < b ↔ min (b + 1) k < b := by omega

private theorem boolExprToLTL_tokens (ψ : List (LTLFormula ℕ)) (e : BoolExpr) :
    (boolExprToLTL ψ e).tokens =
      e.tokens.flatMap fun t ↦
        if t.1 = 0 then [(.top, 0)]
        else if t.1 = 1 then [(.bot, 0)]
        else if t.1 = 2 then (ψ.getD (min ψ.length t.2) .bot).tokens
        else if t.1 = 3 then [(.neg, 0)]
        else if t.1 = 4 then [(.and, 0)]
        else [(.or, 0)] := by
  induction e with
  | top => simp
  | bot => simp
  | var k =>
    simp only [boolExprToLTL_var, BoolExpr.tokens_var, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, getD_min_length]
    rfl
  | neg e ih => simp [ih]
  | and e₁ e₂ ih₁ ih₂ =>
    simp [ih₁, ih₂, List.flatMap_append]
  | or e₁ e₂ ih₁ ih₂ =>
    simp [ih₁, ih₂, List.flatMap_append]

private theorem pairBoolExprToLTL_tokens (bI : List Bool) (ψ : List (LTLFormula ℕ))
    (e : PairBoolExpr) :
    (pairBoolExprToLTL bI ψ e).tokens =
      e.tokens.flatMap fun t ↦
        if t.1 = 0 then [(.top, 0)]
        else if t.1 = 1 then [(.bot, 0)]
        else if t.1 = 2 then [if bI.getD (min bI.length t.2) false then (.top, 0) else (.bot, 0)]
        else if t.1 = 3 then (ψ.getD (min ψ.length t.2) .bot).tokens
        else if t.1 = 4 then [(.neg, 0)]
        else if t.1 = 5 then [(.and, 0)]
        else [(.or, 0)] := by
  induction e with
  | top => simp
  | bot => simp
  | varI k =>
    simp only [pairBoolExprToLTL_varI, PairBoolExpr.tokens_varI, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, getD_min_length]
    cases bI.getD k false <;> simp
  | varJ k =>
    simp only [pairBoolExprToLTL_varJ, PairBoolExpr.tokens_varJ, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, getD_min_length]
    rfl
  | neg e ih => simp [ih]
  | and e₁ e₂ ih₁ ih₂ =>
    simp [ih₁, ih₂, List.flatMap_append]
  | or e₁ e₂ ih₁ ih₂ =>
    simp [ih₁, ih₂, List.flatMap_append]

private theorem polyTime_boolExpr_isBoundedBy :
    ComputableInPolyTime (fun p : ℕ × BoolExpr ↦ p.2.isBoundedBy p.1)
      (encPair encUnary encBoolExpr) encBool := by
  have hid := ComputableInPolyTime.id' (encIn := encPair encUnary encBoolExpr)
  have htoks : ComputableInPolyTime (fun p : ℕ × BoolExpr ↦ p.2.tokens)
      (encPair encUnary encBoolExpr) (encList (encPair encUnary encNat)) :=
    hid.snd'.of_enc_eq fun _ ↦ rfl
  have hid2 := ComputableInPolyTime.id'
    (encIn := encPair (encPair encUnary encBoolExpr) (encPair encUnary encNat))
  have hb := hid2.fst'.fst'
  have hb1 := pt_comp ComputableInPolyTime.unary_add
    (hb.prod (ComputableInPolyTime.const 1)) fun _ ↦ rfl
  have hlt := pt_lt (ComputableInPolyTime.binary_min_unary' hb1 hid2.snd'.snd') hb
  have htag2 := pt_eq hid2.snd'.fst' (ComputableInPolyTime.const 2)
  have htest := pt_comp
    (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
      fun p : Bool × Bool ↦ !p.1 || p.2)
    (htag2.prod hlt) fun _ ↦ rfl
  have hall := ComputableInPolyTime.allWithInput
    (test := fun (p : ℕ × BoolExpr) (t : ℕ × ℕ) ↦
      !decide (t.1 = 2) || decide (min (p.1 + 1) t.2 < p.1))
    htoks htest
  exact hall.of_enc_eq fun p ↦ by
    congr 1; exact p.2.isBoundedBy_eq_all_min p.1

private theorem polyTime_pairBoolExpr_isBoundedBy :
    ComputableInPolyTime (fun p : ℕ × PairBoolExpr ↦ p.2.isBoundedBy p.1)
      (encPair encUnary encPairBoolExpr) encBool := by
  have hid := ComputableInPolyTime.id' (encIn := encPair encUnary encPairBoolExpr)
  have htoks : ComputableInPolyTime (fun p : ℕ × PairBoolExpr ↦ p.2.tokens)
      (encPair encUnary encPairBoolExpr) (encList (encPair encUnary encNat)) :=
    hid.snd'.of_enc_eq fun _ ↦ rfl
  have hid2 := ComputableInPolyTime.id'
    (encIn := encPair (encPair encUnary encPairBoolExpr) (encPair encUnary encNat))
  have hb := hid2.fst'.fst'
  have hb1 := pt_comp ComputableInPolyTime.unary_add
    (hb.prod (ComputableInPolyTime.const 1)) fun _ ↦ rfl
  have hlt := pt_lt (ComputableInPolyTime.binary_min_unary' hb1 hid2.snd'.snd') hb
  have htag2 := pt_eq hid2.snd'.fst' (ComputableInPolyTime.const 2)
  have htag3 := pt_eq hid2.snd'.fst' (ComputableInPolyTime.const 3)
  have htest := pt_comp
    (ComputableInPolyTime.of_finite
      (encIn := encPair (encPair encBool encBool) encBool) (encOut := encBool)
      fun p : (Bool × Bool) × Bool ↦ !(p.1.1 || p.1.2) || p.2)
    ((htag2.prod htag3).prod hlt) fun _ ↦ rfl
  have hall := ComputableInPolyTime.allWithInput
    (test := fun (p : ℕ × PairBoolExpr) (t : ℕ × ℕ) ↦
      !(decide (t.1 = 2) || decide (t.1 = 3)) || decide (min (p.1 + 1) t.2 < p.1))
    htoks htest
  exact hall.of_enc_eq fun p ↦ by
    congr 1; exact p.2.isBoundedBy_eq_all_min p.1

private abbrev AttnTuple := (Mask × TieBreak) × (PairBoolExpr × (PairBoolExpr × BoolExpr))
private abbrev encAttnTuple : AttnTuple ↪ List Bool :=
  encPair (encPair encMask encTieBreak)
    (encPair encPairBoolExpr (encPair encPairBoolExpr encBoolExpr))

private theorem polyTime_braspOp_unpack :
    ComputableInPolyTime
      (fun op : BRASPOp ↦ match op with
        | .poswise e => Sum.inl e
        | .attn m τ s v d => Sum.inr ((m, τ), (s, (v, d))))
      encBRASPOp (encSum encBoolExpr encAttnTuple) :=
  ComputableInPolyTime.id'.of_enc_eq fun op ↦ by cases op <;> simp

private theorem polyTime_braspOp_isBoundedBy :
    ComputableInPolyTime (fun p : ℕ × BRASPOp ↦ p.2.isBoundedBy p.1)
      (encPair encUnary encBRASPOp) encBool := by
  have hid := ComputableInPolyTime.id' (encIn := encPair encUnary encBRASPOp)
  have hsum := pt_comp polyTime_braspOp_unpack hid.snd' fun _ ↦ rfl
  have hl := ComputableInPolyTime.id' (encIn := encPair (encPair encUnary encBRASPOp) encBoolExpr)
  have hleft := pt_comp polyTime_boolExpr_isBoundedBy (hl.fst'.fst'.prod hl.snd') fun _ ↦ rfl
  have hr := ComputableInPolyTime.id' (encIn := encPair (encPair encUnary encBRASPOp) encAttnTuple)
  have hsb := pt_comp polyTime_pairBoolExpr_isBoundedBy
    (hr.fst'.fst'.prod hr.snd'.snd'.fst') fun _ ↦ rfl
  have hvb := pt_comp polyTime_pairBoolExpr_isBoundedBy
    (hr.fst'.fst'.prod hr.snd'.snd'.snd'.fst') fun _ ↦ rfl
  have hdb := pt_comp polyTime_boolExpr_isBoundedBy
    (hr.fst'.fst'.prod hr.snd'.snd'.snd'.snd') fun _ ↦ rfl
  have hright := pt_and (pt_and hsb hvb) hdb
  exact (ComputableInPolyTime.sumElimWithInput
    (left := fun (p : ℕ × BRASPOp) (e : BoolExpr) ↦ e.isBoundedBy p.1)
    (right := fun (p : ℕ × BRASPOp) (a : AttnTuple) ↦
      a.2.1.isBoundedBy p.1 && a.2.2.1.isBoundedBy p.1 && a.2.2.2.isBoundedBy p.1)
    hsum hleft hright).of_enc_eq fun p ↦ by cases p.2 <;> rfl

private theorem polyTime_brasp_unpack :
    ComputableInPolyTime (fun P : BRASPProgram ↦ (P.alphSize, (P.ops, (P.outputVec, P.outputPos))))
      encBRASP (encPair encUnary (encPair (encList encBRASPOp) (encPair encNat encOutputPos))) :=
  ComputableInPolyTime.id'.of_enc_eq fun _ ↦ by simp [encBRASP_apply]

private theorem polyTime_brasp_isWellFormed :
    ComputableInPolyTime BRASPProgram.isWellFormed encBRASP encBool := by
  have halph := polyTime_brasp_unpack.fst'
  have hops := polyTime_brasp_unpack.snd'.fst'
  have hout := polyTime_brasp_unpack.snd'.snd'.fst'
  have h1 := pt_lt (ComputableInPolyTime.const 0) halph
  have hzi := pt_comp (ComputableInPolyTime.zipIdx encBRASPOp) hops fun _ ↦ rfl
  have hid2 := ComputableInPolyTime.id'
    (encIn := encPair encBRASP (encPair encBRASPOp encUnary))
  have hb := pt_comp ComputableInPolyTime.unary_add
    ((pt_comp halph hid2.fst' fun _ ↦ rfl).prod hid2.snd'.snd') fun _ ↦ rfl
  have htest := pt_comp polyTime_braspOp_isBoundedBy (hb.prod hid2.snd'.fst') fun _ ↦ rfl
  have h2 := ComputableInPolyTime.allWithInput
    (test := fun (P : BRASPProgram) (q : BRASPOp × ℕ) ↦ q.1.isBoundedBy (P.alphSize + q.2))
    hzi htest
  have htot := pt_comp ComputableInPolyTime.unary_add
    (halph.prod (pt_comp (ComputableInPolyTime.length_list encBRASPOp) hops fun _ ↦ rfl))
    fun _ ↦ rfl
  have htot1 := pt_comp ComputableInPolyTime.unary_add
    (htot.prod (ComputableInPolyTime.const 1)) fun _ ↦ rfl
  have h3 := pt_lt (ComputableInPolyTime.binary_min_unary' htot1 hout) htot
  exact (pt_and (pt_and h1 h2) h3).of_enc_eq fun P ↦ by
    congr 1; exact P.isWellFormed_eq_min

private theorem polyTime_boolExprToLTL :
    ComputableInPolyTime (fun p : List (LTLFormula ℕ) × BoolExpr ↦ boolExprToLTL p.1 p.2)
      (encPair (encList encLTLFormula) encBoolExpr) encLTLFormula := by
  have hid := ComputableInPolyTime.id' (encIn := encPair (encList encLTLFormula) encBoolExpr)
  have htoks : ComputableInPolyTime (fun p : List (LTLFormula ℕ) × BoolExpr ↦ p.2.tokens)
      (encPair (encList encLTLFormula) encBoolExpr) (encList (encPair encUnary encNat)) :=
    hid.snd'.of_enc_eq fun _ ↦ rfl
  have hid2 := ComputableInPolyTime.id'
    (encIn := encPair (encPair (encList encLTLFormula) encBoolExpr) (encPair encUnary encNat))
  have hlen := pt_comp (ComputableInPolyTime.length_list encLTLFormula) hid2.fst'.fst' fun _ ↦ rfl
  have hidx := ComputableInPolyTime.binary_min_unary' hlen hid2.snd'.snd'
  have hvar := ComputableInPolyTime.listGetDWithInput
    hid2.fst'.fst' hidx (LTLFormula.bot : LTLFormula ℕ)
  have hvart : ComputableInPolyTime
      (fun q : (List (LTLFormula ℕ) × BoolExpr) × (ℕ × ℕ) ↦
        (q.1.1.getD (min q.1.1.length q.2.2) .bot).tokens)
      (encPair (encPair (encList encLTLFormula) encBoolExpr) (encPair encUnary encNat))
      (encList encLTLToken) := hvar.of_enc_eq fun _ ↦ rfl
  have htag := hid2.snd'.fst'
  have hstep :=
    ComputableInPolyTime.ite' (pt_eq htag (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const [(LTLFormula.Kind.top, 0)])
    (ComputableInPolyTime.ite' (pt_eq htag (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.const [(LTLFormula.Kind.bot, 0)])
    (ComputableInPolyTime.ite' (pt_eq htag (ComputableInPolyTime.const 2)) hvart
    (ComputableInPolyTime.ite' (pt_eq htag (ComputableInPolyTime.const 3))
      (ComputableInPolyTime.const [(LTLFormula.Kind.neg, 0)])
    (ComputableInPolyTime.ite' (pt_eq htag (ComputableInPolyTime.const 4))
      (ComputableInPolyTime.const [(LTLFormula.Kind.and, 0)])
      (ComputableInPolyTime.const [(LTLFormula.Kind.or, 0)])))))
  have hflat := ComputableInPolyTime.flatMapWithInput
    (f := fun (p : List (LTLFormula ℕ) × BoolExpr) (t : ℕ × ℕ) ↦
      if decide (t.1 = 0) = true then [(.top, 0)]
      else if decide (t.1 = 1) = true then [(.bot, 0)]
      else if decide (t.1 = 2) = true then (p.1.getD (min p.1.length t.2) .bot).tokens
      else if decide (t.1 = 3) = true then [(.neg, 0)]
      else if decide (t.1 = 4) = true then [(.and, 0)]
      else [(.or, 0)])
    htoks hstep
  exact hflat.of_enc_eq fun p ↦ by
    change encList encLTLToken (boolExprToLTL p.1 p.2).tokens = _
    congr 1; rw [boolExprToLTL_tokens]; simp

private theorem polyTime_pairBoolExprToLTL :
    ComputableInPolyTime
      (fun p : (List Bool × List (LTLFormula ℕ)) × PairBoolExpr ↦
        pairBoolExprToLTL p.1.1 p.1.2 p.2)
      (encPair (encPair encBits (encList encLTLFormula)) encPairBoolExpr) encLTLFormula := by
  have hid := ComputableInPolyTime.id'
    (encIn := encPair (encPair encBits (encList encLTLFormula)) encPairBoolExpr)
  have htoks : ComputableInPolyTime
      (fun p : (List Bool × List (LTLFormula ℕ)) × PairBoolExpr ↦ p.2.tokens)
      (encPair (encPair encBits (encList encLTLFormula)) encPairBoolExpr)
      (encList (encPair encUnary encNat)) := hid.snd'.of_enc_eq fun _ ↦ rfl
  have hid2 := ComputableInPolyTime.id'
    (encIn := encPair (encPair (encPair encBits (encList encLTLFormula)) encPairBoolExpr)
      (encPair encUnary encNat))
  have hbI := hid2.fst'.fst'.fst'
  have hψ := hid2.fst'.fst'.snd'
  have hbLen := ComputableInPolyTime.length_bits_comp hbI
  have hbIdx := ComputableInPolyTime.binary_min_unary' hbLen hid2.snd'.snd'
  have hbit := ComputableInPolyTime.bitsGetDWithInput hbI hbIdx false
  have hvarI := ComputableInPolyTime.ite' hbit
    (ComputableInPolyTime.const (encOut := encList encLTLToken) [(LTLFormula.Kind.top, 0)])
    (ComputableInPolyTime.const (encOut := encList encLTLToken) [(LTLFormula.Kind.bot, 0)])
  have hψLen := pt_comp (ComputableInPolyTime.length_list encLTLFormula) hψ fun _ ↦ rfl
  have hψIdx := ComputableInPolyTime.binary_min_unary' hψLen hid2.snd'.snd'
  have hvarJ : ComputableInPolyTime
      (fun q : ((List Bool × List (LTLFormula ℕ)) × PairBoolExpr) × (ℕ × ℕ) ↦
        (q.1.1.2.getD (min q.1.1.2.length q.2.2) .bot).tokens)
      (encPair (encPair (encPair encBits (encList encLTLFormula)) encPairBoolExpr)
        (encPair encUnary encNat))
      (encList encLTLToken) :=
    (ComputableInPolyTime.listGetDWithInput hψ hψIdx (LTLFormula.bot : LTLFormula ℕ)).of_enc_eq
      fun _ ↦ rfl
  have htag := hid2.snd'.fst'
  have hstep :=
    ComputableInPolyTime.ite' (pt_eq htag (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const [(LTLFormula.Kind.top, 0)])
    (ComputableInPolyTime.ite' (pt_eq htag (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.const [(LTLFormula.Kind.bot, 0)])
    (ComputableInPolyTime.ite' (pt_eq htag (ComputableInPolyTime.const 2)) hvarI
    (ComputableInPolyTime.ite' (pt_eq htag (ComputableInPolyTime.const 3)) hvarJ
    (ComputableInPolyTime.ite' (pt_eq htag (ComputableInPolyTime.const 4))
      (ComputableInPolyTime.const [(LTLFormula.Kind.neg, 0)])
    (ComputableInPolyTime.ite' (pt_eq htag (ComputableInPolyTime.const 5))
      (ComputableInPolyTime.const [(LTLFormula.Kind.and, 0)])
      (ComputableInPolyTime.const [(LTLFormula.Kind.or, 0)]))))))
  have hflat := ComputableInPolyTime.flatMapWithInput
    (f := fun (p : (List Bool × List (LTLFormula ℕ)) × PairBoolExpr) (t : ℕ × ℕ) ↦
      if decide (t.1 = 0) = true then [(.top, 0)]
      else if decide (t.1 = 1) = true then [(.bot, 0)]
      else if decide (t.1 = 2) = true then
        if p.1.1.getD (min p.1.1.length t.2) false = true then [(.top, 0)] else [(.bot, 0)]
      else if decide (t.1 = 3) = true then (p.1.2.getD (min p.1.2.length t.2) .bot).tokens
      else if decide (t.1 = 4) = true then [(.neg, 0)]
      else if decide (t.1 = 5) = true then [(.and, 0)]
      else [(.or, 0)])
    htoks hstep
  exact hflat.of_enc_eq fun p ↦ by
    change encList encLTLToken (pairBoolExprToLTL p.1.1 p.1.2 p.2).tokens = _
    congr 1; rw [pairBoolExprToLTL_tokens]
    apply List.flatMap_congr; intro t _
    simp only [decide_eq_true_eq]
    split_ifs <;> rfl

private theorem polyTime_boolGridStepCap :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ boolGridStepCap p.1 p.2)
      (encPair encUnary (encList encBits)) (encList encBits) := by
  have hid := ComputableInPolyTime.id' (encIn := encPair encUnary (encList encBits))
  have hid2 := ComputableInPolyTime.id'
    (encIn := encPair (encPair encUnary (encList encBits)) encBits)
  have hconsF := (ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.const (encOut := encBits) [false]) hid2.snd').of_enc_eq fun _ ↦ rfl
  have hconsT := (ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.const (encOut := encBits) [true]) hid2.snd').of_enc_eq fun _ ↦ rfl
  have hmapF := ComputableInPolyTime.mapWithInput
    (f := fun (_ : ℕ × List (List Bool)) (bs : List Bool) ↦ false :: bs) hid.snd' hconsF
  have hmapT := ComputableInPolyTime.mapWithInput
    (f := fun (_ : ℕ × List (List Bool)) (bs : List Bool) ↦ true :: bs) hid.snd' hconsT
  have hnext := pt_comp (ComputableInPolyTime.listAppend encBits) (hmapF.prod hmapT) fun _ ↦ rfl
  have hlen := pt_comp (polyTime_enc_length (encList encBits)) hnext fun _ ↦ rfl
  exact (ComputableInPolyTime.ite' (pt_le hlen hid.fst') hnext
    (ComputableInPolyTime.const ([] : List (List Bool)))).of_enc_eq fun p ↦ by
      congr 1; exact ite_eq_ite_decide _ _ _

private theorem polyTime_boolGridCap :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ boolGridCap p.1 p.2)
      (encPair encUnary encUnary) (encList encBits) := by
  have hid := ComputableInPolyTime.id' (encIn := encPair encUnary encUnary)
  refine ComputableInPolyTime.iterateWith
    (par := fun p : ℕ × ℕ ↦ p.2) (count := fun p : ℕ × ℕ ↦ p.1)
    (init := fun _ ↦ ([[]] : List (List Bool))) (step := boolGridStepCap)
    hid.snd' hid.fst' (ComputableInPolyTime.const ([[]] : List (List Bool)))
    polyTime_boolGridStepCap
    (bound := fun p : ℕ × ℕ ↦ p.2 + 1)
    (PolyBounded.of_forall_le 2 1 fun p ↦ by
      simp only [pow_one, length_encPair, encUnary_apply, List.length_replicate]; omega)
    fun p i _ ↦ ?_
  cases i with
  | zero => simp [encList_cons]
  | succ i =>
    rw [Function.iterate_succ_apply']; dsimp only [boolGridStepCap]
    split_ifs with h
    · omega
    · simp [encList_nil]

private theorem polyTime_braspAttnBranch :
    ComputableInPolyTime
      (fun q : (List (LTLFormula ℕ) × AttnTuple) × List Bool ↦
        braspAttnBranch q.1.2.1.1 q.1.2.1.2 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 q.1.1 q.2)
      (encPair (encPair (encList encLTLFormula) encAttnTuple) encBits) encLTLFormula := by
  have hid := ComputableInPolyTime.id'
    (encIn := encPair (encPair (encList encLTLFormula) encAttnTuple) encBits)
  have hψ := hid.fst'.fst'
  have hbI := hid.snd'
  have hbIList := pt_comp ComputableInPolyTime.bitsToList hbI fun _ ↦ rfl
  have hzip := pt_comp (ComputableInPolyTime.zip encLTLFormula encBool)
    (hψ.prod hbIList) fun _ ↦ rfl
  have hidz := ComputableInPolyTime.id'
    (encIn := encPair (encPair (encPair (encList encLTLFormula) encAttnTuple) encBits)
      (encPair encLTLFormula encBool))
  have hlit := ComputableInPolyTime.ite' hidz.snd'.snd' hidz.snd'.fst'
    (pt_comp polyTime_ltl_neg hidz.snd'.fst' fun _ ↦ rfl)
  have hmatchI := pt_comp polyTime_ltl_bigAnd
    (ComputableInPolyTime.mapWithInput
      (f := fun (_ : (List (LTLFormula ℕ) × AttnTuple) × List Bool) (p : LTLFormula ℕ × Bool) ↦
        if p.2 = true then p.1 else p.1.neg) hzip hlit) fun _ ↦ rfl
  have hS := pt_comp polyTime_pairBoolExprToLTL ((hbI.prod hψ).prod hid.fst'.snd'.snd'.fst')
    fun _ ↦ rfl
  have hV := pt_comp polyTime_pairBoolExprToLTL ((hbI.prod hψ).prod hid.fst'.snd'.snd'.snd'.fst')
    fun _ ↦ rfl
  have hD := pt_comp polyTime_boolExprToLTL (hψ.prod hid.fst'.snd'.snd'.snd'.snd') fun _ ↦ rfl
  have hSV := pt_ltl_and hS hV
  have hSn := pt_ltl_neg hS
  have hSpn := pt_ltl_neg (pt_ltl_past hS)
  have hSfn := pt_ltl_neg (pt_ltl_future hS)
  have hSF_R := pt_ltl_or (pt_ltl_since hSn hSV) (pt_ltl_and hSpn hD)
  have hSF_L := pt_ltl_or (pt_ltl_past (pt_ltl_and hSV hSpn)) (pt_ltl_and hSpn hD)
  have hSP_L := pt_ltl_or (pt_ltl_untilOp hSn hSV) (pt_ltl_and hSfn hD)
  have hSP_R := pt_ltl_or (pt_ltl_future (pt_ltl_and hSV hSfn)) (pt_ltl_and hSfn hD)
  have hNoAll := pt_ltl_and hSpn (pt_ltl_and hSn (pt_ltl_and hSfn hD))
  have hN_R := pt_ltl_or (pt_ltl_or (pt_ltl_future (pt_ltl_and hSV hSfn)) (pt_ltl_and hSV hSfn))
    (pt_ltl_or (pt_ltl_and hSn (pt_ltl_and hSfn (pt_ltl_since hSn hSV))) hNoAll)
  have hN_L := pt_ltl_or (pt_ltl_or (pt_ltl_past (pt_ltl_and hSV hSpn)) (pt_ltl_and hSV hSpn))
    (pt_ltl_or (pt_ltl_and hSn (pt_ltl_and hSpn (pt_ltl_untilOp hSn hSV))) hNoAll)
  have hm := hid.fst'.snd'.fst'.fst'
  have ht := hid.fst'.snd'.fst'.snd'
  have hSF := ComputableInPolyTime.ite' (pt_eq ht (ComputableInPolyTime.const TieBreak.rightmost))
    hSF_R hSF_L
  have hSP := ComputableInPolyTime.ite' (pt_eq ht (ComputableInPolyTime.const TieBreak.leftmost))
    hSP_L hSP_R
  have hN := ComputableInPolyTime.ite' (pt_eq ht (ComputableInPolyTime.const TieBreak.rightmost))
    hN_R hN_L
  have hbody := ComputableInPolyTime.ite'
    (pt_eq hm (ComputableInPolyTime.const Mask.strictFuture)) hSF
    (ComputableInPolyTime.ite' (pt_eq hm (ComputableInPolyTime.const Mask.strictPast)) hSP hN)
  exact (pt_ltl_and hmatchI hbody).of_enc_eq fun q ↦ by
    congr 1
    cases q.1.2.1.1 <;> cases q.1.2.1.2 <;> simp

private theorem polyTime_braspStepCap :
    ComputableInPolyTime
      (fun q : (ℕ × List (LTLFormula ℕ)) × BRASPOp ↦ braspStepCap q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary (encList encLTLFormula)) encBRASPOp) (encList encLTLFormula) := by
  have hid := ComputableInPolyTime.id'
    (encIn := encPair (encPair encUnary (encList encLTLFormula)) encBRASPOp)
  have hsum := pt_comp polyTime_braspOp_unpack hid.snd' fun _ ↦ rfl
  have hl := ComputableInPolyTime.id'
    (encIn := encPair (encPair (encPair encUnary (encList encLTLFormula)) encBRASPOp) encBoolExpr)
  have hleft := pt_comp polyTime_boolExprToLTL (hl.fst'.fst'.snd'.prod hl.snd') fun _ ↦ rfl
  have hr := ComputableInPolyTime.id'
    (encIn := encPair (encPair (encPair encUnary (encList encLTLFormula)) encBRASPOp) encAttnTuple)
  have hψLen := pt_comp (ComputableInPolyTime.length_list encLTLFormula) hr.fst'.fst'.snd'
    fun _ ↦ rfl
  have hgrid := pt_comp polyTime_boolGridCap (hψLen.prod hr.fst'.fst'.fst') fun _ ↦ rfl
  have hrb := ComputableInPolyTime.id'
    (encIn := encPair (encPair (encPair (encPair encUnary (encList encLTLFormula)) encBRASPOp)
      encAttnTuple) encBits)
  have hbr := pt_comp polyTime_braspAttnBranch
    ((hrb.fst'.fst'.fst'.snd'.prod hrb.fst'.snd').prod hrb.snd') fun _ ↦ rfl
  have hright := pt_comp polyTime_ltl_bigOr
    (ComputableInPolyTime.mapWithInput
      (f := fun (s : ((ℕ × List (LTLFormula ℕ)) × BRASPOp) × AttnTuple) (bI : List Bool) ↦
        braspAttnBranch s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2.1 s.2.2.2.2 s.1.1.2 bI)
      hgrid hbr) fun _ ↦ rfl
  have hnext := ComputableInPolyTime.sumElimWithInput
    (left := fun (q : (ℕ × List (LTLFormula ℕ)) × BRASPOp) (e : BoolExpr) ↦ boolExprToLTL q.1.2 e)
    (right := fun (q : (ℕ × List (LTLFormula ℕ)) × BRASPOp) (a : AttnTuple) ↦
      LTLFormula.bigOr ((boolGridCap q.1.2.length q.1.1).map fun bI ↦
        braspAttnBranch a.1.1 a.1.2 a.2.1 a.2.2.1 a.2.2.2 q.1.2 bI))
    hsum hleft hright
  have hout := pt_comp (ComputableInPolyTime.listAppend encLTLFormula)
    (hid.fst'.snd'.prod (pt_comp (ComputableInPolyTime.cons encLTLFormula)
      (hnext.prod (ComputableInPolyTime.const ([] : List (LTLFormula ℕ)))) fun _ ↦ rfl))
    fun _ ↦ rfl
  have hlen := pt_comp (polyTime_enc_length (encList encLTLFormula)) hout fun _ ↦ rfl
  exact (ComputableInPolyTime.ite' (pt_le hlen hid.fst'.fst') hout
    (ComputableInPolyTime.const ([] : List (LTLFormula ℕ)))).of_enc_eq fun q ↦ by
      congr 1; cases q.2 <;> exact ite_eq_ite_decide _ _ _

private theorem polyTime_braspToLTLPad :
    ComputableInPolyTime braspToLTLPad (encPair encBRASP encUnary) encLTL := by
  have hid := ComputableInPolyTime.id' (encIn := encPair encBRASP encUnary)
  have halph := pt_comp polyTime_brasp_unpack.fst' hid.fst' fun _ ↦ rfl
  have hops := pt_comp polyTime_brasp_unpack.snd'.fst' hid.fst' fun _ ↦ rfl
  have hout := pt_comp polyTime_brasp_unpack.snd'.snd'.fst' hid.fst' fun _ ↦ rfl
  have hpos := pt_comp polyTime_brasp_unpack.snd'.snd'.snd' hid.fst' fun _ ↦ rfl
  have hrng := pt_comp ComputableInPolyTime.range halph fun _ ↦ rfl
  have hatom : ComputableInPolyTime (fun q : (BRASPProgram × ℕ) × ℕ ↦ LTLFormula.atom q.2)
      (encPair (encPair encBRASP encUnary) encUnary) encLTLFormula :=
    pt_comp polyTime_ltl_atom
      (pt_comp ComputableInPolyTime.unary_to_binary (ComputableInPolyTime.snd _ _) fun _ ↦ rfl)
      fun _ ↦ rfl
  have hinit := ComputableInPolyTime.mapWithInput
    (f := fun (_ : BRASPProgram × ℕ) (a : ℕ) ↦ LTLFormula.atom a) hrng hatom
  have hinitLen := pt_comp (polyTime_enc_length (encList encLTLFormula)) hinit fun _ ↦ rfl
  have hinitCap := ComputableInPolyTime.ite' (pt_le hinitLen hid.snd') hinit
    (ComputableInPolyTime.const ([] : List (LTLFormula ℕ)))
  have hψ : ComputableInPolyTime
      (fun p : BRASPProgram × ℕ ↦
        p.1.ops.foldl (braspStepCap p.2)
          (if (encList encLTLFormula ((List.range p.1.alphSize).map LTLFormula.atom)).length ≤ p.2
            then (List.range p.1.alphSize).map LTLFormula.atom else []))
      (encPair encBRASP encUnary) (encList encLTLFormula) := by
    refine ComputableInPolyTime.foldlWith
      (par := fun p : BRASPProgram × ℕ ↦ p.2) (list := fun p : BRASPProgram × ℕ ↦ p.1.ops)
      (init := fun p : BRASPProgram × ℕ ↦
        if (encList encLTLFormula ((List.range p.1.alphSize).map LTLFormula.atom)).length ≤ p.2
          then (List.range p.1.alphSize).map LTLFormula.atom else [])
      (step := braspStepCap)
      hid.snd' hops
      (hinitCap.of_enc_eq fun p ↦ by congr 1; exact ite_eq_ite_decide _ _ _)
      polyTime_braspStepCap
      (B := fun p : BRASPProgram × ℕ ↦ p.2)
      (PolyBounded.of_forall_le 1 1 fun p ↦ by
        simp only [pow_one, one_mul, length_encPair, encUnary_apply, List.length_replicate]; omega)
      fun p i _ ↦ ?_
    cases i with
    | zero =>
      simp only [List.take_zero, List.foldl_nil]
      split_ifs with h
      · exact h
      · simp [encList_nil]
    | succ i =>
      by_cases hi : i < p.1.ops.length
      · rw [List.take_succ_eq_append_getElem hi, List.foldl_append, List.foldl_cons, List.foldl_nil]
        generalize List.foldl (braspStepCap p.2) _ (p.1.ops.take i) = acc
        unfold braspStepCap
        dsimp only
        split_ifs with h
        · exact h
        · simp [encList_nil]
      · rw [List.take_of_length_le (by omega)]
        cases hls : p.1.ops using List.reverseRecOn with
        | nil =>
          simp only [List.foldl_nil]
          split_ifs with h
          · exact h
          · simp [encList_nil]
        | append_singleton ls op =>
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          generalize List.foldl (braspStepCap p.2) _ ls = acc
          unfold braspStepCap
          dsimp only
          split_ifs with h
          · exact h
          · simp [encList_nil]
  have hψLen := pt_comp (ComputableInPolyTime.length_list encLTLFormula) hψ fun _ ↦ rfl
  have hform := (ComputableInPolyTime.listGetDWithInput hψ
    (ComputableInPolyTime.binary_min_unary' hψLen hout)
    (LTLFormula.bot : LTLFormula ℕ)).of_enc_eq fun p ↦ by rw [getD_min_length]
  have hgood := pt_comp polyTime_mkLTLRecognizer (halph.prod (hpos.prod hform)) fun _ ↦ rfl
  have hbad := pt_comp polyTime_mkLTLRecognizer
    (halph.prod (hpos.prod (ComputableInPolyTime.const (LTLFormula.bot : LTLFormula ℕ))))
    fun _ ↦ rfl
  have hwf := pt_comp polyTime_brasp_isWellFormed hid.fst' fun _ ↦ rfl
  exact (ComputableInPolyTime.ite' hwf hgood hbad).of_enc_eq fun p ↦ by
    by_cases h : p.1.isWellFormed = true <;> simp [braspToLTLPad, h]

private theorem polyTime_braspLTLPadExp :
    ComputableInPolyTime braspLTLPadExp encBRASP encUnary := by
  have hS1 := pt_comp ComputableInPolyTime.unary_add
    ((polyTime_enc_length encBRASP).prod (ComputableInPolyTime.const 1)) fun _ ↦ rfl
  have hS2 := pt_comp ComputableInPolyTime.unary_mul (hS1.prod hS1) fun _ ↦ rfl
  exact (pt_comp ComputableInPolyTime.unary_mul
    ((ComputableInPolyTime.const 16).prod hS2) fun _ ↦ rfl).of_enc_eq fun P ↦ by
      congr 1; unfold braspLTLPadExp; rw [braspSize_eq_length]; ring

/-! ### Encoding-Length Bounds Showing Caps Never Trigger at `N = 2 ^ braspLTLPadExp P` -/

private theorem braspSize_pos (P : BRASPProgram) : 0 < braspSize P := by
  change 0 < (encPair encUnary (encPair (encList encBRASPOp) (encPair encNat encOutputPos))
    (P.alphSize, (P.ops, (P.outputVec, P.outputPos)))).length
  simp only [length_encPair]; omega

private theorem braspOp_tokens_le_enc (op : BRASPOp) :
    match op with
    | .poswise e => e.tokens.length ≤ (encBRASPOp op).length
    | .attn _ _ s v d =>
      s.tokens.length ≤ (encBRASPOp op).length ∧
      v.tokens.length ≤ (encBRASPOp op).length ∧
      d.tokens.length ≤ (encBRASPOp op).length := by
  cases op with
  | poswise e =>
    change e.tokens.length ≤ (encSum encBoolExpr encAttnTuple (Sum.inl e)).length
    have h1 :
        (encSum encBoolExpr encAttnTuple (Sum.inl e)).length = (encBoolExpr e).length + 1 := by
      simp [encSum]
    rw [h1]
    have h2 : e.tokens.length ≤ (encList (encPair encUnary encNat) e.tokens).length :=
      length_le_length_encList _ _
    change e.tokens.length ≤ (encList (encPair encUnary encNat) e.tokens).length + 1
    omega
  | attn m τ s v d =>
    change s.tokens.length ≤ (encSum encBoolExpr encAttnTuple (Sum.inr _)).length ∧
      v.tokens.length ≤ (encSum encBoolExpr encAttnTuple (Sum.inr _)).length ∧
      d.tokens.length ≤ (encSum encBoolExpr encAttnTuple (Sum.inr _)).length
    have h1 : (encSum encBoolExpr encAttnTuple
        (Sum.inr ((m, τ), (s, (v, d))))).length =
        (encAttnTuple ((m, τ), (s, (v, d)))).length + 1 := by simp [encSum]
    rw [h1]
    simp only [encAttnTuple, length_encPair]
    have hs : s.tokens.length ≤ (encPairBoolExpr s).length := length_le_length_encList _ _
    have hv : v.tokens.length ≤ (encPairBoolExpr v).length := length_le_length_encList _ _
    have hd : d.tokens.length ≤ (encBoolExpr d).length := length_le_length_encList _ _
    omega

private theorem brasp_dims_le_size (P : BRASPProgram) :
    P.alphSize + P.ops.length ≤ braspSize P ∧
    ∀ op ∈ P.ops, match op with
      | .poswise e => e.tokens.length ≤ braspSize P
      | .attn _ _ s v d =>
        s.tokens.length ≤ braspSize P ∧ v.tokens.length ≤ braspSize P ∧
        d.tokens.length ≤ braspSize P := by
  have hS : braspSize P =
      (encPair encUnary (encPair (encList encBRASPOp) (encPair encNat encOutputPos))
        (P.alphSize, (P.ops, (P.outputVec, P.outputPos)))).length := rfl
  rw [hS]
  simp only [length_encPair, encUnary_apply, List.length_replicate]
  refine ⟨by have := length_le_length_encList encBRASPOp P.ops; omega, fun op hop ↦ ?_⟩
  have hmem := length_le_encList_of_mem encBRASPOp hop
  have htok := braspOp_tokens_le_enc op
  cases op with
  | poswise e => omega
  | attn m τ s v d => exact ⟨by omega, by omega, by omega⟩

private theorem boolGridCap_eq_boolGrid {m N : ℕ} (hN : 2 ^ (m + 1) * (2 * m + 1) ≤ N) :
    boolGridCap m N = boolGrid m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hprev : 2 ^ (m + 1) * (2 * m + 1) ≤ N :=
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) (by omega)).trans hN
    unfold boolGridCap at ih ⊢
    rw [Function.iterate_succ_apply', ih hprev]
    dsimp only [boolGridStepCap]
    have hlen : (encList encBits (boolGrid (m + 1))).length ≤ N := by
      have h1 := length_encList_le encBits (boolGrid (m + 1)) (b := m + 1) fun bs hbs ↦ by
        simp [(mem_boolGrid_iff _ _).mp hbs]
      rw [length_boolGrid] at h1
      have h2 : 2 ^ (m + 1) * (2 * (m + 1) + 1) ≤ 2 ^ (m + 2) * (2 * (m + 1) + 1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact h1.trans (h2.trans hN)
    change (if (encList encBits (boolGrid (m + 1))).length ≤ N then boolGrid (m + 1) else []) =
      boolGrid (m + 1)
    exact ite_eq_left_iff.mpr fun h ↦ absurd hlen h

private theorem nodeCount_boolExprToLTL_le {ψ : List (LTLFormula ℕ)} {M B : ℕ} (hM : 1 ≤ M)
    (hN : ∀ φ ∈ ψ, φ.nodeCount ≤ M) (hT : ∀ φ ∈ ψ, ∀ t ∈ φ.tokens, t.2 ≤ B) (e : BoolExpr) :
    (boolExprToLTL ψ e).nodeCount ≤ e.tokens.length * M ∧
    ∀ t ∈ (boolExprToLTL ψ e).tokens, t.2 ≤ B := by
  induction e with
  | top | bot => exact ⟨by simp; omega, by simp⟩
  | var k =>
    by_cases hk : k < ψ.length
    · rw [boolExprToLTL_var, getD_eq_getElem _ _ hk]
      exact ⟨by simpa using hN _ (List.getElem_mem hk),
        hT _ (List.getElem_mem hk)⟩
    · simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (Nat.le_of_not_lt hk), hM]
  | neg e ih =>
    refine ⟨by simp only [boolExprToLTL_neg, BoolExpr.tokens_neg, LTLFormula.nodeCount_neg,
                 List.length_cons]
               nlinarith [ih.1],
      fun t ht ↦ by
        rcases List.mem_cons.mp ht with rfl | h
        · exact Nat.zero_le _
        · exact ih.2 t h⟩
  | and e₁ e₂ ih₁ ih₂ | or e₁ e₂ ih₁ ih₂ =>
    refine ⟨by simp only [boolExprToLTL_and, boolExprToLTL_or, BoolExpr.tokens_and,
                 BoolExpr.tokens_or, LTLFormula.nodeCount_and, LTLFormula.nodeCount_or,
                 List.length_cons, List.length_append]
               nlinarith [ih₁.1, ih₂.1],
      fun t ht ↦ by
        simp only [boolExprToLTL_and, boolExprToLTL_or, LTLFormula.tokens_and,
          LTLFormula.tokens_or, List.mem_cons, List.mem_append] at ht
        rcases ht with rfl | h1 | h2
        · exact Nat.zero_le _
        · exact ih₁.2 t h1
        · exact ih₂.2 t h2⟩

private theorem nodeCount_pairBoolExprToLTL_le {bI : List Bool} {ψ : List (LTLFormula ℕ)}
    {M B : ℕ} (hM : 1 ≤ M)
    (hN : ∀ φ ∈ ψ, φ.nodeCount ≤ M) (hT : ∀ φ ∈ ψ, ∀ t ∈ φ.tokens, t.2 ≤ B) (e : PairBoolExpr) :
    (pairBoolExprToLTL bI ψ e).nodeCount ≤ e.tokens.length * M ∧
    ∀ t ∈ (pairBoolExprToLTL bI ψ e).tokens, t.2 ≤ B := by
  induction e with
  | top | bot =>
    exact ⟨by simp; omega, by simp⟩
  | varI k =>
    cases hb : bI.getD k false with
    | true =>
      exact ⟨by rw [pairBoolExprToLTL_varI, hb]; simp; omega,
        fun t ht ↦ by
          rw [pairBoolExprToLTL_varI, hb] at ht
          simp only [↓reduceIte, LTLFormula.tokens_top, List.mem_singleton] at ht
          rw [ht]; exact Nat.zero_le _⟩
    | false =>
      exact ⟨by rw [pairBoolExprToLTL_varI, hb]; simp; omega,
        fun t ht ↦ by
          rw [pairBoolExprToLTL_varI, hb] at ht
          simp only [Bool.false_eq_true, ↓reduceIte, LTLFormula.tokens_bot,
            List.mem_singleton] at ht
          rw [ht]; exact Nat.zero_le _⟩
  | varJ k =>
    by_cases hk : k < ψ.length
    · rw [pairBoolExprToLTL_varJ, getD_eq_getElem _ _ hk]
      exact ⟨by simpa using hN _ (List.getElem_mem hk),
        hT _ (List.getElem_mem hk)⟩
    · simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (Nat.le_of_not_lt hk), hM]
  | neg e ih =>
    refine ⟨by simp only [pairBoolExprToLTL_neg, PairBoolExpr.tokens_neg, LTLFormula.nodeCount_neg,
                 List.length_cons]; nlinarith [ih.1],
      fun t ht ↦ by
        rcases List.mem_cons.mp ht with rfl | h
        · exact Nat.zero_le _
        · exact ih.2 t h⟩
  | and e₁ e₂ ih₁ ih₂ | or e₁ e₂ ih₁ ih₂ =>
    refine ⟨by simp only [pairBoolExprToLTL_and, pairBoolExprToLTL_or, PairBoolExpr.tokens_and,
                 PairBoolExpr.tokens_or, LTLFormula.nodeCount_and, LTLFormula.nodeCount_or,
                 List.length_cons, List.length_append]
               nlinarith [ih₁.1, ih₂.1],
      fun t ht ↦ by
        simp only [pairBoolExprToLTL_and, pairBoolExprToLTL_or, LTLFormula.tokens_and,
          LTLFormula.tokens_or, List.mem_cons, List.mem_append] at ht
        rcases ht with rfl | h1 | h2
        · exact Nat.zero_le _
        · exact ih₁.2 t h1
        · exact ih₂.2 t h2⟩

private theorem length_encLTLFormula_bound {φ : LTLFormula ℕ} {B : ℕ}
    (hB : ∀ t ∈ φ.tokens, t.2 ≤ B) :
    (encLTLFormula φ).length ≤ φ.nodeCount * (2 * B + 33) := by
  change (encList encLTLToken φ.tokens).length ≤ _
  have htok : ∀ t ∈ φ.tokens, (encLTLToken t).length ≤ B + 16 := fun t ht ↦ by
    have hk : t.1.toNat ≤ 7 := by cases t.1 <;> decide
    have hn : (encNat t.2).length ≤ t.2 + 1 := by
      have hlt : t.2 < 2 ^ (t.2 + 1) :=
        t.2.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
      simpa [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le.mpr hlt
    have htB := hB t ht
    change (encPair encLTLKind encNat t).length ≤ B + 16
    simp only [length_encPair, encLTLKind_apply, encUnary_apply, List.length_replicate]
    omega
  have h1 := length_encList_le encLTLToken φ.tokens (b := B + 16) htok
  rw [LTLFormula.length_tokens] at h1
  exact h1.trans (by nlinarith)

private theorem braspAttnBranch_bounds {ψ : List (LTLFormula ℕ)} {M S : ℕ}
    (hM : 1 ≤ M) (hψS : ψ.length ≤ S)
    (hφ : ∀ φ ∈ ψ, φ.nodeCount ≤ M ∧ ∀ tok ∈ φ.tokens, tok.2 ≤ S)
    (m : Mask) (τ : TieBreak) (s v : PairBoolExpr) (d : BoolExpr)
    (hs : s.tokens.length ≤ S) (hv : v.tokens.length ≤ S) (hd : d.tokens.length ≤ S)
    (bI : List Bool) :
    (braspAttnBranch m τ s v d ψ bI).nodeCount ≤ 50 * (S + 1) * M ∧
    ∀ tok ∈ (braspAttnBranch m τ s v d ψ bI).tokens, tok.2 ≤ S := by
  have hS' := nodeCount_pairBoolExprToLTL_le (bI := bI) hM
    (fun f hf ↦ (hφ f hf).1) (fun f hf ↦ (hφ f hf).2) s
  have hV' := nodeCount_pairBoolExprToLTL_le (bI := bI) hM
    (fun f hf ↦ (hφ f hf).1) (fun f hf ↦ (hφ f hf).2) v
  have hD' := nodeCount_boolExprToLTL_le hM
    (fun f hf ↦ (hφ f hf).1) (fun f hf ↦ (hφ f hf).2) d
  have hSn : (pairBoolExprToLTL bI ψ s).nodeCount ≤ S * M :=
    hS'.1.trans (Nat.mul_le_mul_right _ hs)
  have hVn : (pairBoolExprToLTL bI ψ v).nodeCount ≤ S * M :=
    hV'.1.trans (Nat.mul_le_mul_right _ hv)
  have hDn : (boolExprToLTL ψ d).nodeCount ≤ S * M :=
    hD'.1.trans (Nat.mul_le_mul_right _ hd)
  have hMatchN : (LTLFormula.bigAnd ((ψ.zip bI).map fun p ↦
      if p.2 then p.1 else p.1.neg)).nodeCount ≤ 3 * (S + 1) * M := by
    rw [LTLFormula.nodeCount_bigAnd, List.length_map]
    have hzlen : (ψ.zip bI).length ≤ S := by simp [List.length_zip]; omega
    have hsum : (((ψ.zip bI).map fun p ↦ if p.2 then p.1 else p.1.neg).map
        LTLFormula.nodeCount).sum ≤ (ψ.zip bI).length * (M + 1) := by
      have := List.sum_le_length_nsmul
        (((ψ.zip bI).map fun p ↦ if p.2 then p.1 else p.1.neg).map LTLFormula.nodeCount)
        (M + 1) fun x hx ↦ by
          simp only [List.mem_map] at hx
          obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hx
          have hp1 := (hφ p.1 (List.of_mem_zip hp).1).1
          cases p.2 <;> simp <;> omega
      simpa using this
    have hmul : (ψ.zip bI).length * (M + 1) ≤ S * (M + 1) :=
      Nat.mul_le_mul_right _ hzlen
    nlinarith
  have hMatchT : ∀ tok ∈ (LTLFormula.bigAnd ((ψ.zip bI).map fun p ↦
      if p.2 then p.1 else p.1.neg)).tokens, tok.2 ≤ S := by
    intro tok htok
    rw [LTLFormula.tokens_bigAnd] at htok
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton,
      List.mem_flatMap, List.mem_map] at htok
    rcases htok with ((⟨_, rfl⟩ | rfl) | ⟨_, ⟨p, hp, rfl⟩, ht⟩)
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · have hp1 := (hφ p.1 (List.of_mem_zip hp).1).2
      cases hb : p.2 with
      | true => simp only [hb, ↓reduceIte] at ht; exact hp1 tok ht
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte, LTLFormula.tokens_neg] at ht
        rcases List.mem_cons.mp ht with rfl | h
        · exact Nat.zero_le _
        · exact hp1 tok h
  have hTokBin : ∀ {a b : LTLFormula ℕ},
      (∀ tok ∈ a.tokens, tok.2 ≤ S) → (∀ tok ∈ b.tokens, tok.2 ≤ S) →
      (∀ tok ∈ (a.and b).tokens, tok.2 ≤ S) ∧ (∀ tok ∈ (a.or b).tokens, tok.2 ≤ S) ∧
      (∀ tok ∈ (a.since b).tokens, tok.2 ≤ S) ∧
      (∀ tok ∈ (a.untilOp b).tokens, tok.2 ≤ S) := by
    intro a b ha hb
    have hgo : ∀ (k : LTLFormula.Kind) (tok : LTLFormula.Kind × ℕ),
        tok ∈ (k, 0) :: (a.tokens ++ b.tokens) → tok.2 ≤ S := fun k tok ht ↦ by
      simp only [List.mem_cons, List.mem_append] at ht
      rcases ht with rfl | h1 | h2
      · exact Nat.zero_le _
      · exact ha tok h1
      · exact hb tok h2
    exact ⟨hgo .and, hgo .or, hgo .since, hgo .untilOp⟩
  have hTokUn : ∀ {a : LTLFormula ℕ}, (∀ tok ∈ a.tokens, tok.2 ≤ S) →
      (∀ tok ∈ a.neg.tokens, tok.2 ≤ S) ∧ (∀ tok ∈ a.past.tokens, tok.2 ≤ S) ∧
      (∀ tok ∈ a.future.tokens, tok.2 ≤ S) := by
    intro a ha
    refine ⟨fun tok ht ↦ ?_, fun tok ht ↦ ?_, fun tok ht ↦ ?_⟩
    · rcases List.mem_cons.mp ht with rfl | h
      · exact Nat.zero_le _
      · exact ha tok h
    · simp only [LTLFormula.tokens_past, List.mem_cons] at ht
      rcases ht with rfl | rfl | h
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact ha tok h
    · simp only [LTLFormula.tokens_future, List.mem_cons] at ht
      rcases ht with rfl | rfl | h
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact ha tok h
  cases m <;> cases τ <;> refine ⟨?_, ?_⟩
  · simp [braspAttnBranch_none_leftmost]
    nlinarith [hSn, hVn, hDn, hMatchN, hM]
  · exact (hTokBin hMatchT (hTokBin (hTokBin (hTokUn (hTokBin (hTokBin hS'.2 hV'.2).1
      (hTokUn (hTokUn hS'.2).2.1).1).1).2.1 (hTokBin (hTokBin hS'.2 hV'.2).1
      (hTokUn (hTokUn hS'.2).2.1).1).1).2.1 (hTokBin (hTokBin (hTokUn hS'.2).1
      (hTokBin (hTokUn (hTokUn hS'.2).2.1).1 (hTokBin (hTokUn hS'.2).1
      (hTokBin hS'.2 hV'.2).1).2.2.2).1).1 (hTokBin (hTokUn (hTokUn hS'.2).2.1).1
      (hTokBin (hTokUn hS'.2).1 (hTokBin (hTokUn (hTokUn hS'.2).2.2).1
      hD'.2).1).1).1).2.1).2.1).1
  · simp [braspAttnBranch_none_rightmost]
    nlinarith [hSn, hVn, hDn, hMatchN, hM]
  · exact (hTokBin hMatchT (hTokBin (hTokBin (hTokUn (hTokBin (hTokBin hS'.2 hV'.2).1
      (hTokUn (hTokUn hS'.2).2.2).1).1).2.2 (hTokBin (hTokBin hS'.2 hV'.2).1
      (hTokUn (hTokUn hS'.2).2.2).1).1).2.1 (hTokBin (hTokBin (hTokUn hS'.2).1
      (hTokBin (hTokUn (hTokUn hS'.2).2.2).1 (hTokBin (hTokUn hS'.2).1
      (hTokBin hS'.2 hV'.2).1).2.2.1).1).1 (hTokBin (hTokUn (hTokUn hS'.2).2.1).1
      (hTokBin (hTokUn hS'.2).1 (hTokBin (hTokUn (hTokUn hS'.2).2.2).1
      hD'.2).1).1).1).2.1).2.1).1
  · simp [braspAttnBranch_strictFuture_leftmost]
    nlinarith [hSn, hVn, hDn, hMatchN, hM]
  · exact (hTokBin hMatchT (hTokBin (hTokUn (hTokBin (hTokBin hS'.2 hV'.2).1
      (hTokUn (hTokUn hS'.2).2.1).1).1).2.1
      (hTokBin (hTokUn (hTokUn hS'.2).2.1).1 hD'.2).1).2.1).1
  · simp [braspAttnBranch_strictFuture_rightmost]
    nlinarith [hSn, hVn, hDn, hMatchN, hM]
  · exact (hTokBin hMatchT (hTokBin (hTokBin (hTokUn hS'.2).1
      (hTokBin hS'.2 hV'.2).1).2.2.1
      (hTokBin (hTokUn (hTokUn hS'.2).2.1).1 hD'.2).1).2.1).1
  · simp [braspAttnBranch_strictPast_leftmost]
    nlinarith [hSn, hVn, hDn, hMatchN, hM]
  · exact (hTokBin hMatchT (hTokBin (hTokBin (hTokUn hS'.2).1
      (hTokBin hS'.2 hV'.2).1).2.2.2
      (hTokBin (hTokUn (hTokUn hS'.2).2.2).1 hD'.2).1).2.1).1
  · simp [braspAttnBranch_strictPast_rightmost]
    nlinarith [hSn, hVn, hDn, hMatchN, hM]
  · exact (hTokBin hMatchT (hTokBin (hTokUn (hTokBin (hTokBin hS'.2 hV'.2).1
      (hTokUn (hTokUn hS'.2).2.2).1).1).2.2
      (hTokBin (hTokUn (hTokUn hS'.2).2.2).1 hD'.2).1).2.1).1

private theorem braspStepCap_eq_braspStep {N : ℕ} {ψ : List (LTLFormula ℕ)} {op : BRASPOp}
    (hg : boolGridCap ψ.length N = boolGrid ψ.length)
    (he : (encList encLTLFormula (braspStep ψ op)).length ≤ N) :
    braspStepCap N ψ op = braspStep ψ op := by
  cases op with
  | poswise e =>
    rw [braspStep_poswise] at he ⊢
    unfold braspStepCap; dsimp only
    exact ite_eq_left_iff.mpr fun h ↦ absurd he h
  | attn m τ s v d =>
    rw [braspStep_attn] at he ⊢
    unfold braspStepCap; dsimp only; rw [hg]
    exact ite_eq_left_iff.mpr fun h ↦ absurd he h

private theorem braspFold_cap_and_bounds (P : BRASPProgram) (t : ℕ) (ht : t ≤ P.ops.length) :
    let N := 2 ^ braspLTLPadExp P
    let init := (List.range P.alphSize).map LTLFormula.atom
    let initCap := if (encList encLTLFormula init).length ≤ N then init else []
    let ψ := (P.ops.take t).foldl braspStep init
    let K := 2 ^ (6 * (braspSize P + 1))
    (P.ops.take t).foldl (braspStepCap N) initCap = ψ ∧
    ψ.length = P.alphSize + t ∧
    (∀ φ ∈ ψ, φ.nodeCount ≤ K ^ (t + 1) ∧ ∀ tok ∈ φ.tokens, tok.2 ≤ braspSize P) := by
  obtain ⟨S, hS⟩ : ∃ S, S = braspSize P := ⟨_, rfl⟩
  have hSpos : 1 ≤ S := hS ▸ braspSize_pos P
  have hDims := brasp_dims_le_size P
  rw [← hS] at hDims
  set N := 2 ^ braspLTLPadExp P
  set K := 2 ^ (6 * (S + 1))
  have hNval : N = 2 ^ (16 * (S + 1) ^ 2) := by simp [N, braspLTLPadExp, hS]
  have hListEncLe : ∀ (ψ : List (LTLFormula ℕ)) (j : ℕ), j ≤ S → ψ.length ≤ S →
      (∀ φ ∈ ψ, φ.nodeCount ≤ K ^ (j + 1) ∧ ∀ tok ∈ φ.tokens, tok.2 ≤ S) →
      (encList encLTLFormula ψ).length ≤ N := by
    intro ψ j hj hlen hφ
    have hKp : K ^ (j + 1) ≤ 2 ^ (6 * (S + 1) ^ 2) := by
      have : K ^ (j + 1) = 2 ^ (6 * (S + 1) * (j + 1)) := by simp only [K, ← Nat.pow_mul]
      rw [this]
      exact Nat.pow_le_pow_right (by norm_num)
        (by nlinarith [Nat.mul_le_mul_left (6 * (S + 1)) (Nat.succ_le_succ hj)])
    have hElem : ∀ φ ∈ ψ, (encLTLFormula φ).length ≤ 2 ^ (10 * (S + 1) ^ 2) := fun φ hφm ↦ by
      have h1 := length_encLTLFormula_bound (hφ φ hφm).2
      have h2 : (2 * S + 33) ≤ 2 ^ (S + 6) := by
        have h35 : 35 ≤ 2 ^ 6 := by norm_num
        have h2s : S + 1 ≤ 2 ^ S := by have := Nat.lt_two_pow_self (n := S); omega
        calc 2 * S + 33 ≤ 35 * (S + 1) := by omega
          _ ≤ 2 ^ 6 * 2 ^ S := Nat.mul_le_mul h35 h2s
          _ = 2 ^ (S + 6) := by rw [← Nat.pow_add]; ring_nf
      calc (encLTLFormula φ).length ≤ φ.nodeCount * (2 * S + 33) := h1
        _ ≤ 2 ^ (6 * (S + 1) ^ 2) * 2 ^ (S + 6) := Nat.mul_le_mul ((hφ φ hφm).1.trans hKp) h2
        _ = 2 ^ (6 * (S + 1) ^ 2 + (S + 6)) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2 ^ (10 * (S + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have hL := length_encList_le encLTLFormula ψ hElem
    rw [hNval]
    have hS2 : S ≤ 2 ^ S := Nat.le_of_lt S.lt_two_pow_self
    have h3 : 2 * 2 ^ (10 * (S + 1) ^ 2) + 1 ≤ 2 ^ (10 * (S + 1) ^ 2 + 2) := by
      have : 1 ≤ 2 ^ (10 * (S + 1) ^ 2) := Nat.one_le_two_pow
      rw [Nat.pow_add]; omega
    calc (encList encLTLFormula ψ).length
        ≤ ψ.length * (2 * 2 ^ (10 * (S + 1) ^ 2) + 1) := hL
      _ ≤ 2 ^ S * 2 ^ (10 * (S + 1) ^ 2 + 2) := Nat.mul_le_mul (hlen.trans hS2) h3
      _ = 2 ^ (S + (10 * (S + 1) ^ 2 + 2)) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (16 * (S + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  dsimp only
  rw [← hS]
  induction t with
  | zero =>
    simp only [List.take_zero, List.foldl_nil, Nat.add_zero]
    have hlen : ((List.range P.alphSize).map LTLFormula.atom).length = P.alphSize := by simp
    have hφ : ∀ φ ∈ (List.range P.alphSize).map LTLFormula.atom,
        φ.nodeCount ≤ K ^ 1 ∧ ∀ tok ∈ φ.tokens, tok.2 ≤ S := by
      intro φ hφ
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hφ
      refine ⟨by simp only [LTLFormula.nodeCount_atom, pow_one]; exact Nat.one_le_two_pow,
        fun tok htok ↦ ?_⟩
      simp only [LTLFormula.tokens_atom, List.mem_singleton] at htok
      rw [htok]; exact Nat.le_of_lt ((List.mem_range.mp ha).trans_le (by omega))
    have hcap : (if (encList encLTLFormula ((List.range P.alphSize).map LTLFormula.atom)).length ≤ N
        then (List.range P.alphSize).map LTLFormula.atom else []) =
        (List.range P.alphSize).map LTLFormula.atom :=
      ite_eq_left_iff.mpr fun h ↦ absurd (hListEncLe _ 0 (Nat.zero_le S) (by omega) hφ) h
    exact ⟨hcap, hlen, hφ⟩
  | succ t ih =>
    have hlt : t < P.ops.length := by omega
    obtain ⟨hcapPrev, hlenPrev, hφPrev⟩ := ih (by omega)
    rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil, hcapPrev]
    set ψ := (P.ops.take t).foldl braspStep ((List.range P.alphSize).map LTLFormula.atom)
    set op := P.ops[t]'hlt
    have hopMem : op ∈ P.ops := List.getElem_mem hlt
    have hMpos : 1 ≤ K ^ (t + 1) := Nat.one_le_pow _ _ Nat.one_le_two_pow
    have hψS : ψ.length ≤ S := by omega
    have hGridCap : boolGridCap ψ.length N = boolGrid ψ.length := by
      apply boolGridCap_eq_boolGrid
      rw [hNval]
      have h2m : 2 * ψ.length + 1 ≤ 2 ^ (2 * S + 2) := by
        have : 2 * S + 1 < 2 ^ (2 * S + 2) :=
          (Nat.lt_two_pow_self (n := 2 * S + 1)).trans
            (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
        omega
      calc 2 ^ (ψ.length + 1) * (2 * ψ.length + 1)
          ≤ 2 ^ (S + 1) * 2 ^ (2 * S + 2) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) h2m
        _ = 2 ^ ((S + 1) + (2 * S + 2)) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2 ^ (16 * (S + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have hNewB : ∀ φ ∈ braspStep ψ op,
        φ.nodeCount ≤ K ^ (t + 2) ∧ ∀ tok ∈ φ.tokens, tok.2 ≤ S := by
      intro φ hφ
      cases hOp : op with
      | poswise e =>
        rw [hOp, braspStep_poswise] at hφ
        rcases List.mem_append.mp hφ with hφ | hφ
        · refine ⟨(hφPrev φ hφ).1.trans ?_, (hφPrev φ hφ).2⟩
          exact Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega)
        · rw [List.mem_singleton.mp hφ]
          have hTokOp := hDims.2 op hopMem
          rw [hOp] at hTokOp
          have heb := nodeCount_boolExprToLTL_le hMpos (fun f hf ↦ (hφPrev f hf).1)
            (fun f hf ↦ (hφPrev f hf).2) e
          refine ⟨?_, heb.2⟩
          have hSK : S ≤ K :=
            (show S ≤ 6 * (S + 1) by omega).trans (Nat.le_of_lt (Nat.lt_two_pow_self))
          calc (boolExprToLTL ψ e).nodeCount ≤ e.tokens.length * K ^ (t + 1) := heb.1
            _ ≤ S * K ^ (t + 1) := Nat.mul_le_mul_right _ hTokOp
            _ ≤ K * K ^ (t + 1) := Nat.mul_le_mul_right _ hSK
            _ = K ^ (t + 2) := (pow_succ' K (t + 1)).symm
      | attn m τ s v d =>
        rw [hOp, braspStep_attn] at hφ
        rcases List.mem_append.mp hφ with hφ | hφ
        · refine ⟨(hφPrev φ hφ).1.trans ?_, (hφPrev φ hφ).2⟩
          exact Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega)
        · rw [List.mem_singleton.mp hφ]
          have hTokOp := hDims.2 op hopMem
          rw [hOp] at hTokOp
          have hBranchB := fun bI ↦ braspAttnBranch_bounds hMpos hψS hφPrev m τ s v d
            hTokOp.1 hTokOp.2.1 hTokOp.2.2 bI
          refine ⟨?_, ?_⟩
          · rw [LTLFormula.nodeCount_bigOr, List.length_map, length_boolGrid]
            have hsum : (((boolGrid ψ.length).map fun bI ↦
                braspAttnBranch m τ s v d ψ bI).map LTLFormula.nodeCount).sum ≤
                2 ^ ψ.length * (50 * (S + 1) * K ^ (t + 1)) := by
              have := List.sum_le_length_nsmul
                (((boolGrid ψ.length).map fun bI ↦
                  braspAttnBranch m τ s v d ψ bI).map LTLFormula.nodeCount)
                (50 * (S + 1) * K ^ (t + 1)) fun x hx ↦ by
                  simp only [List.mem_map] at hx
                  obtain ⟨_, ⟨bI, _, rfl⟩, rfl⟩ := hx
                  exact (hBranchB bI).1
              simpa [length_boolGrid] using this
            have h102 : 2 ^ ψ.length * (50 * (S + 1)) + 2 ^ ψ.length + 1 ≤ K := by
              have h2ψ : 2 ^ ψ.length ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) hψS
              have hS2 : S + 1 ≤ 2 ^ (S + 1) := Nat.le_of_lt (Nat.lt_two_pow_self)
              have h64 : 52 ≤ 2 ^ 6 := by norm_num
              have h1 : 2 ^ ψ.length * (50 * (S + 1)) + 2 ^ ψ.length + 1 ≤
                  2 ^ ψ.length * (52 * (S + 1)) := by
                have hpos : 1 ≤ 2 ^ ψ.length := Nat.one_le_two_pow
                clear * - hpos; nlinarith
              have hexp : S + (6 + (S + 1)) ≤ 6 * (S + 1) := by clear * - hSpos; omega
              calc _ ≤ 2 ^ ψ.length * (52 * (S + 1)) := h1
                _ ≤ 2 ^ S * (2 ^ 6 * 2 ^ (S + 1)) :=
                    Nat.mul_le_mul h2ψ (Nat.mul_le_mul h64 hS2)
                _ = 2 ^ S * 2 ^ (6 + (S + 1)) := by rw [← Nat.pow_add]
                _ = 2 ^ (S + (6 + (S + 1))) := (Nat.pow_add 2 _ _).symm
                _ ≤ 2 ^ (6 * (S + 1)) := Nat.pow_le_pow_right (by norm_num) hexp
            have hfinal : 2 ^ ψ.length + 1 + 2 ^ ψ.length * (50 * (S + 1) * K ^ (t + 1)) ≤
                (2 ^ ψ.length * (50 * (S + 1)) + 2 ^ ψ.length + 1) * K ^ (t + 1) := by
              clear * - hMpos
              generalize K ^ (t + 1) = M at hMpos ⊢
              generalize 2 ^ ψ.length = P2
              nlinarith
            calc _ ≤ 2 ^ ψ.length + 1 + 2 ^ ψ.length * (50 * (S + 1) * K ^ (t + 1)) :=
                  Nat.add_le_add_left hsum _
              _ ≤ (2 ^ ψ.length * (50 * (S + 1)) + 2 ^ ψ.length + 1) * K ^ (t + 1) := hfinal
              _ ≤ K * K ^ (t + 1) := Nat.mul_le_mul_right _ h102
              _ = K ^ (t + 2) := (pow_succ' K (t + 1)).symm
          · intro tok htok
            rw [LTLFormula.tokens_bigOr] at htok
            simp only [List.mem_append, List.mem_replicate, List.mem_singleton,
              List.mem_flatMap, List.mem_map] at htok
            rcases htok with ((⟨_, rfl⟩ | rfl) | ⟨_, ⟨bI, _, rfl⟩, ht⟩)
            · exact Nat.zero_le _
            · exact Nat.zero_le _
            · exact (hBranchB bI).2 tok ht
    have hNextLen : (braspStep ψ op).length = P.alphSize + (t + 1) := by
      rw [length_braspStep, hlenPrev]; omega
    have hStepCap : braspStepCap N ψ op = braspStep ψ op :=
      braspStepCap_eq_braspStep hGridCap
        (hListEncLe (braspStep ψ op) (t + 1) (by omega) (by omega) hNewB)
    exact ⟨hStepCap, hNextLen, hNewB⟩

/-- At the exponential budget `2 ^ braspLTLPadExp P`, `braspToLTLPad` agrees identically with
`braspToLTL P`. -/
theorem braspToLTLPad_eq_braspToLTL (P : BRASPProgram) :
    braspToLTLPad (P, 2 ^ braspLTLPadExp P) = braspToLTL P := by
  unfold braspToLTLPad
  dsimp only
  cases hwf : P.isWellFormed with
  | true =>
    rw [braspToLTL_of_isWellFormed hwf]
    simp only [↓reduceIte]
    have h := (braspFold_cap_and_bounds P P.ops.length le_rfl).1
    rw [List.take_length] at h
    rw [h]
  | false =>
    rw [braspToLTL_of_isWellFormed_false hwf]
    simp only [Bool.false_eq_true, ↓reduceIte]

/-- `braspToLTL` is computable in exponential time and space `O(2 ^ ((braspSize P + 1) ^ k))`. -/
theorem exists_computableInO_braspToLTL :
    ∃ k : ℕ, ComputableInO braspToLTL encBRASP encLTL
      (fun P ↦ 2 ^ (braspSize P + 1) ^ k) (fun P ↦ 2 ^ (braspSize P + 1) ^ k) := by
  obtain ⟨C, D, hpad⟩ :=
    ComputableInPolyTime.exists_computableInO_pad polyTime_braspToLTLPad polyTime_braspLTLPadExp
  have heq : ComputableInO braspToLTL encBRASP encLTL
      (fun P ↦ C * 2 ^ (D * braspLTLPadExp P) * (braspSize P + 1) ^ D)
      (fun P ↦ C * 2 ^ (D * braspLTLPadExp P) * (braspSize P + 1) ^ D) :=
    hpad.of_enc_eq fun P ↦ congrArg encLTL (braspToLTLPad_eq_braspToLTL P).symm
  refine ⟨C + 16 * D + D + 5, heq.mono_le (fun P ↦ ?_) (fun P ↦ ?_)⟩ <;> {
    obtain ⟨S, hS⟩ : ∃ S, S = braspSize P := ⟨_, rfl⟩
    have hSpos : 1 ≤ S := hS ▸ braspSize_pos P
    unfold braspLTLPadExp
    rw [← hS]
    have hC : C ≤ 2 ^ C := Nat.le_of_lt C.lt_two_pow_self
    have hPowD : (S + 1) ^ D ≤ 2 ^ (D * (S + 1)) := by
      calc (S + 1) ^ D ≤ (2 ^ (S + 1)) ^ D :=
            Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self)) D
        _ = 2 ^ ((S + 1) * D) := (Nat.pow_mul 2 _ D).symm
        _ = 2 ^ (D * (S + 1)) := by rw [mul_comm]
    have hExp : C + D * (16 * (S + 1) ^ 2) + D * (S + 1) ≤ (S + 1) ^ (C + 16 * D + D + 5) := by
      have h2le : 2 ≤ S + 1 := by omega
      have hbase : C + 16 * D + D + 1 ≤ (S + 1) ^ (C + 16 * D + D + 3) := by
        calc C + 16 * D + D + 1 ≤ 2 ^ (C + 16 * D + D + 3) :=
              (by omega : C + 16 * D + D + 1 ≤ C + 16 * D + D + 3).trans
                (Nat.le_of_lt (Nat.lt_two_pow_self))
          _ ≤ (S + 1) ^ (C + 16 * D + D + 3) := Nat.pow_le_pow_left h2le _
      have hmul : (C + 16 * D + D + 1) * (S + 1) ^ 2 ≤ (S + 1) ^ (C + 16 * D + D + 5) := by
        calc (C + 16 * D + D + 1) * (S + 1) ^ 2
            ≤ (S + 1) ^ (C + 16 * D + D + 3) * (S + 1) ^ 2 := Nat.mul_le_mul_right _ hbase
          _ = (S + 1) ^ (C + 16 * D + D + 5) := by rw [← Nat.pow_add]
      have h1 : 1 ≤ (S + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos S)
      have h2 : S + 1 ≤ (S + 1) ^ 2 := Nat.le_self_pow (by norm_num) (S + 1)
      calc C + D * (16 * (S + 1) ^ 2) + D * (S + 1)
          ≤ C * (S + 1) ^ 2 + 16 * D * (S + 1) ^ 2 + D * (S + 1) ^ 2 := by
            have hC1 : C ≤ C * (S + 1) ^ 2 := Nat.le_mul_of_pos_right C h1
            have hD1 : D * (S + 1) ≤ D * (S + 1) ^ 2 := Nat.mul_le_mul_left D h2
            have h16 : D * (16 * (S + 1) ^ 2) = 16 * D * (S + 1) ^ 2 := by ring
            omega
        _ = (C + 16 * D + D) * (S + 1) ^ 2 := by ring
        _ ≤ (C + 16 * D + D + 1) * (S + 1) ^ 2 := Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ ≤ (S + 1) ^ (C + 16 * D + D + 5) := hmul
    calc C * 2 ^ (D * (16 * (S + 1) ^ 2)) * (S + 1) ^ D
        ≤ 2 ^ C * 2 ^ (D * (16 * (S + 1) ^ 2)) * 2 ^ (D * (S + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hC) hPowD
      _ = 2 ^ (C + D * (16 * (S + 1) ^ 2) + D * (S + 1)) := by simp only [← Nat.pow_add]
      _ ≤ 2 ^ (S + 1) ^ (C + 16 * D + D + 5) := Nat.pow_le_pow_right (by norm_num) hExp
  }

end Papers.arxiv_2510_19315
