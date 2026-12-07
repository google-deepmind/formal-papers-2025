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

public import CslibFrontier.Computability.Complexity.Classes.EXPSPACE
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.WangTile.Basic
public import CslibFrontier.Foundations.Syntax.PrefixParser
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Computability.DFA
public import Mathlib.Computability.NFA
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith

/-!
# Core Primitives, LTL, and UHAT Definitions (`arXiv:2510.19315v3`)

This module defines the shared attention/output primitives, finite-word Linear Temporal Logic
(Section 2.1), and Masked Unique Hard-Attention Transformers (Section 2.2) of
Pascal Bergsträßer, Ryan Cotterell, and Anthony W. Lin, *Transformers are Inherently Succinct*
(`arXiv:2510.19315v3`), together with their semantic API and binary encoding lemmas.

## Main definitions

* `Mask`, `TieBreak`, `OutputPos`: attention masking modes, tie-breaking rules, and output
  positions shared across LTL, UHATs, and B-RASP.
* `LTLFormula`, `LTLRecognizer`, `encLTL`, `ltlSize`: finite-word Linear Temporal Logic with
  strict `Since` and `Until`, its `Past`-only and `Future`-only fragments, and prefix-token
  binary encoding.
* `AffineMap`, `UHALayer`, `UHATLayer`, `UHAT`, `encUHAT`, `uhatSize`: masked unique
  hard-attention transformers over `ℚ`, their semantics, and binary encoding.
* `getD_eq_getElem`: shared `List.getD` to `getElem` bridge used across the reduction modules.
-/

public section

namespace Papers.arxiv_2510_19315

open Turing.MultiTapeTM

/-! ### List Access Utility -/

/-- Helper lemma: `List.getD` agrees with `getElem` at valid indices. -/
theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-! ### Shared Attention and Output Primitives -/

/-- Attention masking mode `M(i, j)` from Section 2.2 of `arXiv:2510.19315v3`. -/
inductive Mask where
  /-- No masking: `M(i, j) = true`. -/
  | none
  /-- Strict future masking: `M(i, j) ↔ j < i` (attends strictly to the past). -/
  | strictFuture
  /-- Strict past masking: `M(i, j) ↔ j > i` (attends strictly to the future). -/
  | strictPast
  deriving DecidableEq, Repr, Inhabited

/-- Tie-breaking rule `τ` from Section 2.2 of `arXiv:2510.19315v3`. -/
inductive TieBreak where
  /-- Leftmost tie-breaking (`min`). -/
  | leftmost
  /-- Rightmost tie-breaking (`max`). -/
  | rightmost
  deriving DecidableEq, Repr, Inhabited

/-- Output position of a sequence recognizer (first position `1` or last position `n`). -/
inductive OutputPos where
  /-- First position (`0` in 0-based indexing, `1` in 1-based indexing). -/
  | first
  /-- Last position (`n - 1` in 0-based indexing, `n` in 1-based indexing). -/
  | last
  deriving DecidableEq, Repr, Inhabited

/-- Boolean evaluation of a mask predicate `M(i, j)`. -/
@[expose] def Mask.holds : Mask → ℕ → ℕ → Bool
  | .none, _, _ => true
  | .strictFuture, i, j => decide (j < i)
  | .strictPast, i, j => decide (j > i)

/-- Unmasked attention holds for every pair `(i, j)`. -/
@[simp] theorem Mask.holds_none (i j : ℕ) : Mask.none.holds i j = true := rfl

/-- Strict future masking holds iff `j < i`. -/
@[simp] theorem Mask.holds_strictFuture (i j : ℕ) :
    Mask.strictFuture.holds i j = decide (j < i) := rfl

/-- Strict past masking holds iff `j > i`. -/
@[simp] theorem Mask.holds_strictPast (i j : ℕ) :
    Mask.strictPast.holds i j = decide (j > i) := rfl

/-- Dual mask obtained under word reversal. -/
@[expose] def Mask.flip : Mask → Mask
  | .none => .none
  | .strictFuture => .strictPast
  | .strictPast => .strictFuture

/-- Reversal fixes `Mask.none`. -/
@[simp] theorem Mask.flip_none : Mask.none.flip = .none := rfl

/-- Reversal maps `Mask.strictFuture` to `Mask.strictPast`. -/
@[simp] theorem Mask.flip_strictFuture : Mask.strictFuture.flip = .strictPast := rfl

/-- Reversal maps `Mask.strictPast` to `Mask.strictFuture`. -/
@[simp] theorem Mask.flip_strictPast : Mask.strictPast.flip = .strictFuture := rfl

/-- Dual tie-breaking rule obtained under word reversal. -/
@[expose] def TieBreak.flip : TieBreak → TieBreak
  | .leftmost => .rightmost
  | .rightmost => .leftmost

/-- Reversal maps `TieBreak.leftmost` to `TieBreak.rightmost`. -/
@[simp] theorem TieBreak.flip_leftmost : TieBreak.leftmost.flip = .rightmost := rfl

/-- Reversal maps `TieBreak.rightmost` to `TieBreak.leftmost`. -/
@[simp] theorem TieBreak.flip_rightmost : TieBreak.rightmost.flip = .leftmost := rfl

/-- Dual output position obtained under word reversal. -/
@[expose] def OutputPos.flip : OutputPos → OutputPos
  | .first => .last
  | .last => .first

/-- Reversal maps `OutputPos.first` to `OutputPos.last`. -/
@[simp] theorem OutputPos.flip_first : OutputPos.first.flip = .last := rfl

/-- Reversal maps `OutputPos.last` to `OutputPos.first`. -/
@[simp] theorem OutputPos.flip_last : OutputPos.last.flip = .first := rfl

/-- The 0-based output position index for a non-empty word of length `n`. -/
@[expose] def OutputPos.index (pos : OutputPos) (n : ℕ) (hn : 0 < n) : Fin n :=
  match pos with
  | .first => ⟨0, hn⟩
  | .last => ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩

/-- Output position `first` evaluates to index `0`. -/
@[simp] theorem OutputPos.index_first (n : ℕ) (hn : 0 < n) :
    OutputPos.first.index n hn = ⟨0, hn⟩ := rfl

/-- Output position `last` evaluates to index `n - 1`. -/
@[simp] theorem OutputPos.index_last (n : ℕ) (hn : 0 < n) :
    OutputPos.last.index n hn = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := rfl

/-- Unary index of a `Mask` value for binary encoding. -/
@[expose] def Mask.toNat : Mask → ℕ
  | .none => 0
  | .strictFuture => 1
  | .strictPast => 2

theorem Mask.toNat_injective : Function.Injective Mask.toNat := by
  intro a b h
  cases a <;> cases b <;> simp_all [Mask.toNat]

/-- Binary encoding of `Mask` via its unary index. -/
@[expose] def encMask : Mask ↪ List Bool :=
  ⟨fun m ↦ encUnary m.toNat, encUnary.injective.comp Mask.toNat_injective⟩

/-- Unary index of a `TieBreak` value for binary encoding. -/
@[expose] def TieBreak.toNat : TieBreak → ℕ
  | .leftmost => 0
  | .rightmost => 1

theorem TieBreak.toNat_injective : Function.Injective TieBreak.toNat := by
  intro a b h
  cases a <;> cases b <;> simp_all [TieBreak.toNat]

/-- Binary encoding of `TieBreak` via its unary index. -/
@[expose] def encTieBreak : TieBreak ↪ List Bool :=
  ⟨fun t ↦ encUnary t.toNat, encUnary.injective.comp TieBreak.toNat_injective⟩

/-- Unary index of an `OutputPos` value for binary encoding. -/
@[expose] def OutputPos.toNat : OutputPos → ℕ
  | .first => 0
  | .last => 1

theorem OutputPos.toNat_injective : Function.Injective OutputPos.toNat := by
  intro a b h
  cases a <;> cases b <;> simp_all [OutputPos.toNat]

/-- Binary encoding of `OutputPos` via its unary index. -/
@[expose] def encOutputPos : OutputPos ↪ List Bool :=
  ⟨fun p ↦ encUnary p.toNat, encUnary.injective.comp OutputPos.toNat_injective⟩

@[simp] theorem Mask.flip_flip (m : Mask) : m.flip.flip = m := by
  cases m <;> rfl

@[simp] theorem TieBreak.flip_flip (τ : TieBreak) : τ.flip.flip = τ := by
  cases τ <;> rfl

@[simp] theorem OutputPos.flip_flip (p : OutputPos) : p.flip.flip = p := by
  cases p <;> rfl

theorem Mask.holds_flip_rev (m : Mask) {n i j : ℕ} (hi : i < n) (hj : j < n) :
    m.flip.holds (n - 1 - i) (n - 1 - j) = m.holds i j := by
  cases m <;> simp only [Mask.flip, Mask.holds, decide_eq_decide] <;> omega

/-! ### Linear Temporal Logic (Section 2.1) -/

/-- Finite-word Linear Temporal Logic (LTL) formulas with strict `Since` and `Until`
from Section 2.1 of `arXiv:2510.19315v3`. -/
inductive LTLFormula (α : Type*) where
  /-- Truth constant `⊤`. -/
  | top
  /-- Falsity constant `⊥`. -/
  | bot
  /-- Atomic symbol predicate `Q_a`. -/
  | atom (a : α)
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : LTLFormula α)
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : LTLFormula α)
  /-- Negation `¬φ`. -/
  | neg (φ : LTLFormula α)
  /-- Strict since `φ S ψ`. -/
  | since (φ ψ : LTLFormula α)
  /-- Strict until `φ U ψ`. -/
  | untilOp (φ ψ : LTLFormula α)
  deriving DecidableEq, Repr, Inhabited

namespace LTLFormula

/-- Strict past shortcut `P φ := ⊤ S φ`. -/
@[expose] def past {α : Type*} (φ : LTLFormula α) : LTLFormula α := .since .top φ

/-- Strict future shortcut `F φ := ⊤ U φ`. -/
@[expose] def future {α : Type*} (φ : LTLFormula α) : LTLFormula α := .untilOp .top φ

/-- Strict next shortcut `X φ := ⊥ U φ`. -/
@[expose] def next {α : Type*} (φ : LTLFormula α) : LTLFormula α := .untilOp .bot φ

/-- Future-inclusive globally shortcut `G φ := φ ∧ ¬F ¬φ`. -/
@[expose] def globally {α : Type*} (φ : LTLFormula α) : LTLFormula α :=
  .and φ (.neg (.future (.neg φ)))

/-- Implication shortcut `φ → ψ := ¬φ ∨ ψ`. -/
@[expose] def imp {α : Type*} (φ ψ : LTLFormula α) : LTLFormula α := .or (.neg φ) ψ

/-- Number of AST nodes in an LTL formula. -/
@[expose] def nodeCount {α : Type*} : LTLFormula α → ℕ
  | .top => 1
  | .bot => 1
  | .atom _ => 1
  | .neg φ => φ.nodeCount + 1
  | .and φ ψ => φ.nodeCount + ψ.nodeCount + 1
  | .or φ ψ => φ.nodeCount + ψ.nodeCount + 1
  | .since φ ψ => φ.nodeCount + ψ.nodeCount + 1
  | .untilOp φ ψ => φ.nodeCount + ψ.nodeCount + 1

/-- Node count of `⊤`. -/
@[simp] theorem nodeCount_top {α : Type*} : (LTLFormula.top : LTLFormula α).nodeCount = 1 := rfl

/-- Node count of `⊥`. -/
@[simp] theorem nodeCount_bot {α : Type*} : (LTLFormula.bot : LTLFormula α).nodeCount = 1 := rfl

/-- Node count of an atom. -/
@[simp] theorem nodeCount_atom {α : Type*} (a : α) : (LTLFormula.atom a).nodeCount = 1 := rfl

/-- Node count of a negation. -/
@[simp] theorem nodeCount_neg {α : Type*} (φ : LTLFormula α) :
    φ.neg.nodeCount = φ.nodeCount + 1 := rfl

/-- Node count of a conjunction. -/
@[simp] theorem nodeCount_and {α : Type*} (φ ψ : LTLFormula α) :
    (φ.and ψ).nodeCount = φ.nodeCount + ψ.nodeCount + 1 := rfl

/-- Node count of a disjunction. -/
@[simp] theorem nodeCount_or {α : Type*} (φ ψ : LTLFormula α) :
    (φ.or ψ).nodeCount = φ.nodeCount + ψ.nodeCount + 1 := rfl

/-- Node count of a strict `Since` formula. -/
@[simp] theorem nodeCount_since {α : Type*} (φ ψ : LTLFormula α) :
    (φ.since ψ).nodeCount = φ.nodeCount + ψ.nodeCount + 1 := rfl

/-- Node count of a strict `Until` formula. -/
@[simp] theorem nodeCount_untilOp {α : Type*} (φ ψ : LTLFormula α) :
    (φ.untilOp ψ).nodeCount = φ.nodeCount + ψ.nodeCount + 1 := rfl

/-- Node count of the strict-past shortcut `P φ = ⊤ S φ`. -/
@[simp] theorem nodeCount_past {α : Type*} (φ : LTLFormula α) :
    φ.past.nodeCount = φ.nodeCount + 2 := by
  simp only [past, nodeCount_since, nodeCount_top]; omega

/-- Node count of the strict-future shortcut `F φ = ⊤ U φ`. -/
@[simp] theorem nodeCount_future {α : Type*} (φ : LTLFormula α) :
    φ.future.nodeCount = φ.nodeCount + 2 := by
  simp only [future, nodeCount_untilOp, nodeCount_top]; omega

theorem nodeCount_pos {α : Type*} (φ : LTLFormula α) : 0 < φ.nodeCount := by
  cases φ <;> simp

/-- Decidable satisfaction `w, i ⊨ φ` on a word `w` at 0-based position `i : Fin w.length`. -/
@[expose] def eval {α : Type*} [DecidableEq α] :
    LTLFormula α → (w : List α) → Fin w.length → Bool
  | .top, _, _ => true
  | .bot, _, _ => false
  | .atom a, w, i => decide (w[i] = a)
  | .and φ ψ, w, i => φ.eval w i && ψ.eval w i
  | .or φ ψ, w, i => φ.eval w i || ψ.eval w i
  | .neg φ, w, i => !φ.eval w i
  | .since φ ψ, w, i =>
    (List.finRange w.length).any fun j ↦
      decide (j.val < i.val) && ψ.eval w j &&
        (List.finRange w.length).all fun k ↦
          !decide (j.val < k.val ∧ k.val < i.val) || φ.eval w k
  | .untilOp φ ψ, w, i =>
    (List.finRange w.length).any fun j ↦
      decide (i.val < j.val) && ψ.eval w j &&
        (List.finRange w.length).all fun k ↦
          !decide (i.val < k.val ∧ k.val < j.val) || φ.eval w k

@[simp] theorem eval_top {α : Type*} [DecidableEq α] (w : List α) (i : Fin w.length) :
    (LTLFormula.top : LTLFormula α).eval w i = true := rfl

@[simp] theorem eval_bot {α : Type*} [DecidableEq α] (w : List α) (i : Fin w.length) :
    (LTLFormula.bot : LTLFormula α).eval w i = false := rfl

@[simp] theorem eval_atom {α : Type*} [DecidableEq α] (a : α) (w : List α) (i : Fin w.length) :
    (LTLFormula.atom a).eval w i = decide (w[i] = a) := rfl

@[simp] theorem eval_and {α : Type*} [DecidableEq α] (φ ψ : LTLFormula α)
    (w : List α) (i : Fin w.length) :
    (φ.and ψ).eval w i = (φ.eval w i && ψ.eval w i) := rfl

@[simp] theorem eval_or {α : Type*} [DecidableEq α] (φ ψ : LTLFormula α)
    (w : List α) (i : Fin w.length) :
    (φ.or ψ).eval w i = (φ.eval w i || ψ.eval w i) := rfl

@[simp] theorem eval_neg {α : Type*} [DecidableEq α] (φ : LTLFormula α)
    (w : List α) (i : Fin w.length) :
    φ.neg.eval w i = !φ.eval w i := rfl

theorem eval_since_eq_true {α : Type*} [DecidableEq α] (φ ψ : LTLFormula α)
    (w : List α) (i : Fin w.length) :
    (φ.since ψ).eval w i = true ↔
      ∃ j : Fin w.length, j.val < i.val ∧ ψ.eval w j = true ∧
        ∀ k : Fin w.length, j.val < k.val → k.val < i.val → φ.eval w k = true := by
  simp only [eval, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, true_imp_iff, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_and]
  constructor
  · rintro ⟨j, ⟨hj, hψ⟩, hφ⟩
    exact ⟨j, hj, hψ, fun k hjk hki ↦ (hφ k).resolve_left (fun h ↦ h hjk hki)⟩
  · rintro ⟨j, hj, hψ, hφ⟩
    refine ⟨j, ⟨hj, hψ⟩, fun k ↦ ?_⟩
    by_cases h : j.val < k.val ∧ k.val < i.val
    · exact Or.inr (hφ k h.1 h.2)
    · exact Or.inl (fun h1 h2 ↦ h ⟨h1, h2⟩)

theorem eval_untilOp_eq_true {α : Type*} [DecidableEq α] (φ ψ : LTLFormula α)
    (w : List α) (i : Fin w.length) :
    (φ.untilOp ψ).eval w i = true ↔
      ∃ j : Fin w.length, i.val < j.val ∧ ψ.eval w j = true ∧
        ∀ k : Fin w.length, i.val < k.val → k.val < j.val → φ.eval w k = true := by
  simp only [eval, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, true_imp_iff, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_and]
  constructor
  · rintro ⟨j, ⟨hj, hψ⟩, hφ⟩
    exact ⟨j, hj, hψ, fun k hik hkj ↦ (hφ k).resolve_left (fun h ↦ h hik hkj)⟩
  · rintro ⟨j, hj, hψ, hφ⟩
    refine ⟨j, ⟨hj, hψ⟩, fun k ↦ ?_⟩
    by_cases h : i.val < k.val ∧ k.val < j.val
    · exact Or.inr (hφ k h.1 h.2)
    · exact Or.inl (fun h1 h2 ↦ h ⟨h1, h2⟩)

theorem eval_past_eq_true {α : Type*} [DecidableEq α] (φ : LTLFormula α)
    (w : List α) (i : Fin w.length) :
    φ.past.eval w i = true ↔ ∃ j : Fin w.length, j.val < i.val ∧ φ.eval w j = true := by
  rw [past, eval_since_eq_true]
  simp

theorem eval_future_eq_true {α : Type*} [DecidableEq α] (φ : LTLFormula α)
    (w : List α) (i : Fin w.length) :
    φ.future.eval w i = true ↔ ∃ j : Fin w.length, i.val < j.val ∧ φ.eval w j = true := by
  rw [future, eval_untilOp_eq_true]
  simp

/-- Predicate characterizing the `P`-only (strict past only) fragment of LTL. -/
@[expose] def IsPastOnly {α : Type*} : LTLFormula α → Prop
  | .top => True
  | .bot => True
  | .atom _ => True
  | .and φ ψ => φ.IsPastOnly ∧ ψ.IsPastOnly
  | .or φ ψ => φ.IsPastOnly ∧ ψ.IsPastOnly
  | .neg φ => φ.IsPastOnly
  | .since φ ψ => φ = .top ∧ ψ.IsPastOnly
  | .untilOp _ _ => False

/-- `⊤` belongs to the `P`-only fragment. -/
@[simp] theorem isPastOnly_top {α : Type*} : (LTLFormula.top : LTLFormula α).IsPastOnly := trivial

/-- `⊥` belongs to the `P`-only fragment. -/
@[simp] theorem isPastOnly_bot {α : Type*} : (LTLFormula.bot : LTLFormula α).IsPastOnly := trivial

/-- Atomic formulas belong to the `P`-only fragment. -/
@[simp] theorem isPastOnly_atom {α : Type*} (a : α) : (LTLFormula.atom a).IsPastOnly := trivial

/-- Negation preserves the `P`-only fragment. -/
@[simp] theorem isPastOnly_neg {α : Type*} (φ : LTLFormula α) :
    φ.neg.IsPastOnly ↔ φ.IsPastOnly := Iff.rfl

/-- Conjunction characterization for the `P`-only fragment. -/
theorem isPastOnly_and {α : Type*} (φ ψ : LTLFormula α) :
    (φ.and ψ).IsPastOnly ↔ φ.IsPastOnly ∧ ψ.IsPastOnly := Iff.rfl

/-- Disjunction characterization for the `P`-only fragment. -/
theorem isPastOnly_or {α : Type*} (φ ψ : LTLFormula α) :
    (φ.or ψ).IsPastOnly ↔ φ.IsPastOnly ∧ ψ.IsPastOnly := Iff.rfl

/-- `Since` characterization for the `P`-only fragment. -/
theorem isPastOnly_since {α : Type*} (φ ψ : LTLFormula α) :
    (φ.since ψ).IsPastOnly ↔ φ = .top ∧ ψ.IsPastOnly := Iff.rfl

/-- Strict `Until` formulas do not belong to the `P`-only fragment. -/
@[simp] theorem not_isPastOnly_untilOp {α : Type*} (φ ψ : LTLFormula α) :
    ¬(φ.untilOp ψ).IsPastOnly := id

/-- Predicate characterizing the `F`-only (strict future only) fragment of LTL. -/
@[expose] def IsFutureOnly {α : Type*} : LTLFormula α → Prop
  | .top => True
  | .bot => True
  | .atom _ => True
  | .and φ ψ => φ.IsFutureOnly ∧ ψ.IsFutureOnly
  | .or φ ψ => φ.IsFutureOnly ∧ ψ.IsFutureOnly
  | .neg φ => φ.IsFutureOnly
  | .since _ _ => False
  | .untilOp φ ψ => φ = .top ∧ ψ.IsFutureOnly

/-- `⊤` belongs to the `F`-only fragment. -/
@[simp] theorem isFutureOnly_top {α : Type*} : (LTLFormula.top : LTLFormula α).IsFutureOnly :=
  trivial

/-- `⊥` belongs to the `F`-only fragment. -/
@[simp] theorem isFutureOnly_bot {α : Type*} : (LTLFormula.bot : LTLFormula α).IsFutureOnly :=
  trivial

/-- Atomic formulas belong to the `F`-only fragment. -/
@[simp] theorem isFutureOnly_atom {α : Type*} (a : α) : (LTLFormula.atom a).IsFutureOnly := trivial

/-- Negation preserves the `F`-only fragment. -/
@[simp] theorem isFutureOnly_neg {α : Type*} (φ : LTLFormula α) :
    φ.neg.IsFutureOnly ↔ φ.IsFutureOnly := Iff.rfl

/-- Conjunction characterization for the `F`-only fragment. -/
theorem isFutureOnly_and {α : Type*} (φ ψ : LTLFormula α) :
    (φ.and ψ).IsFutureOnly ↔ φ.IsFutureOnly ∧ ψ.IsFutureOnly := Iff.rfl

/-- Disjunction characterization for the `F`-only fragment. -/
theorem isFutureOnly_or {α : Type*} (φ ψ : LTLFormula α) :
    (φ.or ψ).IsFutureOnly ↔ φ.IsFutureOnly ∧ ψ.IsFutureOnly := Iff.rfl

/-- Strict `Since` formulas do not belong to the `F`-only fragment. -/
@[simp] theorem not_isFutureOnly_since {α : Type*} (φ ψ : LTLFormula α) :
    ¬(φ.since ψ).IsFutureOnly := id

/-- `Until` characterization for the `F`-only fragment. -/
theorem isFutureOnly_untilOp {α : Type*} (φ ψ : LTLFormula α) :
    (φ.untilOp ψ).IsFutureOnly ↔ φ = .top ∧ ψ.IsFutureOnly := Iff.rfl

/-- Node kinds for prefix-order serialization of LTL formulas. -/
inductive Kind where
  /-- `⊤` -/
  | top
  /-- `⊥` -/
  | bot
  /-- `Q_a` -/
  | atom
  /-- `∧` -/
  | and
  /-- `∨` -/
  | or
  /-- `¬` -/
  | neg
  /-- `S` -/
  | since
  /-- `U` -/
  | untilOp
  deriving DecidableEq, Repr, Inhabited

/-- Unary index of an LTL token kind. -/
@[expose] def Kind.toNat : Kind → ℕ
  | .top => 0
  | .bot => 1
  | .atom => 2
  | .and => 3
  | .or => 4
  | .neg => 5
  | .since => 6
  | .untilOp => 7

/-- Tag code of `Kind.top`. -/
@[simp] theorem Kind.toNat_top : Kind.top.toNat = 0 := rfl

/-- Tag code of `Kind.bot`. -/
@[simp] theorem Kind.toNat_bot : Kind.bot.toNat = 1 := rfl

/-- Tag code of `Kind.atom`. -/
@[simp] theorem Kind.toNat_atom : Kind.atom.toNat = 2 := rfl

/-- Tag code of `Kind.and`. -/
@[simp] theorem Kind.toNat_and : Kind.and.toNat = 3 := rfl

/-- Tag code of `Kind.or`. -/
@[simp] theorem Kind.toNat_or : Kind.or.toNat = 4 := rfl

/-- Tag code of `Kind.neg`. -/
@[simp] theorem Kind.toNat_neg : Kind.neg.toNat = 5 := rfl

/-- Tag code of `Kind.since`. -/
@[simp] theorem Kind.toNat_since : Kind.since.toNat = 6 := rfl

/-- Tag code of `Kind.untilOp`. -/
@[simp] theorem Kind.toNat_untilOp : Kind.untilOp.toNat = 7 := rfl

theorem Kind.toNat_injective : Function.Injective Kind.toNat := by
  intro a b h
  cases a <;> cases b <;> simp_all

/-- Prefix (Polish) token serialization of an LTL formula over `ℕ`. -/
@[expose] def tokens : LTLFormula ℕ → List (Kind × ℕ)
  | .top => [(.top, 0)]
  | .bot => [(.bot, 0)]
  | .atom a => [(.atom, a)]
  | .neg φ => (.neg, 0) :: φ.tokens
  | .and φ ψ => (.and, 0) :: (φ.tokens ++ ψ.tokens)
  | .or φ ψ => (.or, 0) :: (φ.tokens ++ ψ.tokens)
  | .since φ ψ => (.since, 0) :: (φ.tokens ++ ψ.tokens)
  | .untilOp φ ψ => (.untilOp, 0) :: (φ.tokens ++ ψ.tokens)

/-- Token stream of `⊤`. -/
@[simp] theorem tokens_top : (LTLFormula.top : LTLFormula ℕ).tokens = [(.top, 0)] := rfl

/-- Token stream of `⊥`. -/
@[simp] theorem tokens_bot : (LTLFormula.bot : LTLFormula ℕ).tokens = [(.bot, 0)] := rfl

/-- Token stream of an atom. -/
@[simp] theorem tokens_atom (a : ℕ) : (LTLFormula.atom a).tokens = [(.atom, a)] := rfl

/-- Token stream of a negation. -/
@[simp] theorem tokens_neg (φ : LTLFormula ℕ) : φ.neg.tokens = (.neg, 0) :: φ.tokens := rfl

/-- Token stream of a conjunction. -/
@[simp] theorem tokens_and (φ ψ : LTLFormula ℕ) :
    (φ.and ψ).tokens = (.and, 0) :: (φ.tokens ++ ψ.tokens) := rfl

/-- Token stream of a disjunction. -/
@[simp] theorem tokens_or (φ ψ : LTLFormula ℕ) :
    (φ.or ψ).tokens = (.or, 0) :: (φ.tokens ++ ψ.tokens) := rfl

/-- Token stream of a strict `Since` formula. -/
@[simp] theorem tokens_since (φ ψ : LTLFormula ℕ) :
    (φ.since ψ).tokens = (.since, 0) :: (φ.tokens ++ ψ.tokens) := rfl

/-- Token stream of a strict `Until` formula. -/
@[simp] theorem tokens_untilOp (φ ψ : LTLFormula ℕ) :
    (φ.untilOp ψ).tokens = (.untilOp, 0) :: (φ.tokens ++ ψ.tokens) := rfl

/-- Token stream of the strict-past shortcut `P φ`. -/
@[simp] theorem tokens_past (φ : LTLFormula ℕ) :
    φ.past.tokens = (.since, 0) :: (.top, 0) :: φ.tokens := rfl

/-- Token stream of the strict-future shortcut `F φ`. -/
@[simp] theorem tokens_future (φ : LTLFormula ℕ) :
    φ.future.tokens = (.untilOp, 0) :: (.top, 0) :: φ.tokens := rfl

/-- Parser step for recovering an LTL formula from its prefix tokens. -/
@[expose] def readToken : Kind × ℕ → Option (Cslib.PrefixParser.Step (LTLFormula ℕ))
  | (.top, 0) => some (.atom .top)
  | (.bot, 0) => some (.atom .bot)
  | (.atom, a) => some (.atom (.atom a))
  | (.neg, 0) => some (.unary .neg)
  | (.and, 0) => some (.binary .and)
  | (.or, 0) => some (.binary .or)
  | (.since, 0) => some (.binary .since)
  | (.untilOp, 0) => some (.binary .untilOp)
  | _ => none

/-- Generic atomic step for `Cslib.PrefixParser.parseFuel`. -/
theorem parseFuel_step_atom {α β : Type*} (read : β → Option (Cslib.PrefixParser.Step α))
    {t : β} {a : α} (ht : read t = some (.atom a)) (rest : List β) {fuel : ℕ} (hf : 1 ≤ fuel) :
    Cslib.PrefixParser.parseFuel read fuel (t :: rest) = some (a, rest) := by
  cases fuel with
  | zero => omega
  | succ fuel => simp [Cslib.PrefixParser.parseFuel, ht]

/-- Generic unary step for `Cslib.PrefixParser.parseFuel`. -/
theorem parseFuel_step_unary {α β : Type*} (read : β → Option (Cslib.PrefixParser.Step α))
    {t : β} (f : α → α) (ht : read t = some (.unary f)) {ts rest : List β} {a : α} {fuel : ℕ}
    (hf : ts.length + 1 ≤ fuel)
    (ih : ∀ r f', ts.length ≤ f' → Cslib.PrefixParser.parseFuel read f' (ts ++ r) = some (a, r)) :
    Cslib.PrefixParser.parseFuel read fuel (t :: (ts ++ rest)) = some (f a, rest) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [Cslib.PrefixParser.parseFuel, ht]
    rw [ih rest fuel (Nat.le_of_succ_le_succ hf)]
    rfl

/-- Generic binary step for `Cslib.PrefixParser.parseFuel`. -/
theorem parseFuel_step_binary {α β : Type*} (read : β → Option (Cslib.PrefixParser.Step α))
    {t : β} (f : α → α → α) (ht : read t = some (.binary f)) {ts₁ ts₂ rest : List β}
    {a₁ a₂ : α} {fuel : ℕ} (hf : ts₁.length + ts₂.length + 1 ≤ fuel)
    (ih₁ : ∀ r f', ts₁.length ≤ f' →
      Cslib.PrefixParser.parseFuel read f' (ts₁ ++ r) = some (a₁, r))
    (ih₂ : ∀ r f', ts₂.length ≤ f' →
      Cslib.PrefixParser.parseFuel read f' (ts₂ ++ r) = some (a₂, r)) :
    Cslib.PrefixParser.parseFuel read fuel (t :: (ts₁ ++ ts₂ ++ rest)) = some (f a₁ a₂, rest) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [Cslib.PrefixParser.parseFuel, ht, List.append_assoc]
    rw [ih₁ (ts₂ ++ rest) fuel (by omega)]
    dsimp only [Bind.bind, Option.bind]
    rw [ih₂ rest fuel (by omega)]
    rfl

theorem parseFuel_tokens (φ : LTLFormula ℕ) (rest : List (Kind × ℕ)) (fuel : ℕ)
    (hf : φ.tokens.length ≤ fuel) :
    Cslib.PrefixParser.parseFuel readToken fuel (φ.tokens ++ rest) = some (φ, rest) := by
  induction φ generalizing fuel rest with
  | top => exact parseFuel_step_atom readToken rfl rest hf
  | bot => exact parseFuel_step_atom readToken rfl rest hf
  | atom a => exact parseFuel_step_atom readToken rfl rest hf
  | neg φ ih =>
    simpa using parseFuel_step_unary readToken .neg rfl
      (by simpa using hf) (fun r f' h ↦ ih r f' h)
  | and φ ψ ihφ ihψ =>
    simpa [List.append_assoc] using parseFuel_step_binary readToken .and rfl
      (by simpa [List.length_append] using hf)
      (fun r f' h ↦ ihφ r f' h) (fun r f' h ↦ ihψ r f' h)
  | or φ ψ ihφ ihψ =>
    simpa [List.append_assoc] using parseFuel_step_binary readToken .or rfl
      (by simpa [List.length_append] using hf)
      (fun r f' h ↦ ihφ r f' h) (fun r f' h ↦ ihψ r f' h)
  | since φ ψ ihφ ihψ =>
    simpa [List.append_assoc] using parseFuel_step_binary readToken .since rfl
      (by simpa [List.length_append] using hf)
      (fun r f' h ↦ ihφ r f' h) (fun r f' h ↦ ihψ r f' h)
  | untilOp φ ψ ihφ ihψ =>
    simpa [List.append_assoc] using parseFuel_step_binary readToken .untilOp rfl
      (by simpa [List.length_append] using hf)
      (fun r f' h ↦ ihφ r f' h) (fun r f' h ↦ ihψ r f' h)

theorem tokens_injective : Function.Injective tokens := fun _ _ h ↦
  (Cslib.PrefixParser.append_injective parseFuel_tokens (rest := []) (rest' := [])
    (by simpa using h)).1

theorem length_tokens (φ : LTLFormula ℕ) : φ.tokens.length = φ.nodeCount := by
  induction φ <;> simp [*]

end LTLFormula

/-- Binary encoding of an LTL token kind. -/
@[expose] def encLTLKind : LTLFormula.Kind ↪ List Bool :=
  ⟨fun k ↦ encUnary k.toNat, encUnary.injective.comp LTLFormula.Kind.toNat_injective⟩

/-- Evaluation of `encLTLKind` on a token kind. -/
theorem encLTLKind_apply (k : LTLFormula.Kind) : encLTLKind k = encUnary k.toNat := rfl

/-- Binary encoding of a single LTL token. -/
abbrev encLTLToken : LTLFormula.Kind × ℕ ↪ List Bool := encPair encLTLKind encNat

/-- Binary encoding of an LTL formula over `ℕ`. -/
@[expose] def encLTLFormula : LTLFormula ℕ ↪ List Bool :=
  ⟨fun φ ↦ encList encLTLToken φ.tokens,
    fun _ _ h ↦ LTLFormula.tokens_injective ((encList encLTLToken).injective h)⟩

theorem nodeCount_le_length_encLTLFormula (φ : LTLFormula ℕ) :
    φ.nodeCount ≤ (encLTLFormula φ).length := by
  rw [← LTLFormula.length_tokens]
  change φ.tokens.length ≤ (encList encLTLToken φ.tokens).length
  induction φ.tokens with
  | nil => simp
  | cons _ _ ih => enc_len

/-- An LTL language recognizer over `Fin alphSize` with designated output position. -/
@[ext] structure LTLRecognizer where
  /-- Size of the finite alphabet `Σ = Fin alphSize`. -/
  alphSize : ℕ
  /-- LTL formula over symbol indices `ℕ`. -/
  formula : LTLFormula ℕ
  /-- Output position (`first` or `last`). -/
  outputPos : OutputPos
  deriving DecidableEq, Repr, Inhabited

/-- Language recognized by an `LTLRecognizer` over non-empty words `Σ^+`. -/
@[expose] def LTLRecognizer.language (R : LTLRecognizer) : Language (Fin R.alphSize) :=
  { w | ∃ h : 0 < w.length,
      R.formula.eval (w.map Fin.val)
        ((R.outputPos.index w.length h).cast (List.length_map _).symm) = true }

/-- Binary encoding of an `LTLRecognizer` (alphabet size in unary, output position, formula). -/
@[expose] def encLTL : LTLRecognizer ↪ List Bool :=
  encOfEquiv
    { toFun := fun R ↦ (R.alphSize, (R.outputPos, R.formula))
      invFun := fun p ↦ ⟨p.1, p.2.2, p.2.1⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    (encPair encUnary (encPair encOutputPos encLTLFormula))

/-- Evaluation of `encLTL` on an `LTLRecognizer`. -/
theorem encLTL_apply (R : LTLRecognizer) :
    encLTL R = encPair encUnary (encPair encOutputPos encLTLFormula)
      (R.alphSize, (R.outputPos, R.formula)) := rfl

/-- Binary encoding size of an `LTLRecognizer`. -/
@[expose] def ltlSize (R : LTLRecognizer) : ℕ := (encLTL R).length

theorem nodeCount_le_ltlSize (R : LTLRecognizer) : R.formula.nodeCount ≤ ltlSize R := by
  have h1 := nodeCount_le_length_encLTLFormula R.formula
  have h2 : (encLTLFormula R.formula).length ≤ ltlSize R := by
    change (encLTLFormula R.formula).length ≤
      (encPair encUnary (encPair encOutputPos encLTLFormula)
        (R.alphSize, (R.outputPos, R.formula))).length
    simp only [length_encPair]
    omega
  omega

/-! ### Masked Unique Hard-Attention Transformers (Section 2.2) -/

/-- Dot product of two rational vectors represented as lists (extra tail entries ignored). -/
@[expose] def dotProd (u v : List ℚ) : ℚ :=
  (List.zipWith (· * ·) u v).sum

/-- Dot product with an empty left vector is `0`. -/
@[simp] theorem dotProd_nil_left (v : List ℚ) : dotProd [] v = 0 := rfl

/-- Dot product with an empty right vector is `0`. -/
@[simp] theorem dotProd_nil_right (u : List ℚ) : dotProd u [] = 0 := by
  simp [dotProd]

/-- Dot product of two cons lists splits off the head product. -/
@[simp] theorem dotProd_cons (a : ℚ) (u : List ℚ) (b : ℚ) (v : List ℚ) :
    dotProd (a :: u) (b :: v) = a * b + dotProd u v := rfl

/-- Zip-with sum characterization of `dotProd`. -/
theorem dotProd_eq_sum_zipWith (u v : List ℚ) :
    dotProd u v = (List.zipWith (· * ·) u v).sum := rfl

/-- Rational affine transformation `x ↦ Q x + b` from `ℚ^inDim` to `ℚ^outDim`. -/
@[ext] structure AffineMap where
  /-- Input vector dimension `r`. -/
  inDim : ℕ
  /-- Output vector dimension `s`. -/
  outDim : ℕ
  /-- Rows of the rational matrix `Q` (`outDim` rows, each of length `inDim`). -/
  matrix : List (List ℚ)
  /-- Rational bias vector `b` of length `outDim`. -/
  bias : List ℚ
  deriving DecidableEq, Repr, Inhabited

/-- Well-formedness of an `AffineMap`: positive dimensions matching matrix and bias shapes. -/
@[expose] def AffineMap.WellFormed (f : AffineMap) : Prop :=
  0 < f.inDim ∧ 0 < f.outDim ∧
    f.matrix.length = f.outDim ∧
    (∀ row ∈ f.matrix, row.length = f.inDim) ∧
    f.bias.length = f.outDim

/-- Decidable check for `AffineMap.WellFormed`. -/
@[expose] def AffineMap.isWellFormed (f : AffineMap) : Bool :=
  decide (0 < f.inDim) && decide (0 < f.outDim) &&
    decide (f.matrix.length = f.outDim) &&
    f.matrix.all (fun row ↦ decide (row.length = f.inDim)) &&
    decide (f.bias.length = f.outDim)

theorem AffineMap.isWellFormed_eq_true (f : AffineMap) :
    f.isWellFormed = true ↔ f.WellFormed := by
  cases f; simp [isWellFormed, WellFormed, and_assoc]

/-- Evaluation `f(x) = Q x + b` of an `AffineMap` on a vector `x : List ℚ`. -/
@[expose] def AffineMap.eval (f : AffineMap) (x : List ℚ) : List ℚ :=
  List.zipWith (fun row b ↦ dotProd row x + b) f.matrix f.bias

/-- Zip-with row characterization of `AffineMap.eval`. -/
theorem AffineMap.eval_eq_zipWith (f : AffineMap) (x : List ℚ) :
    f.eval x = List.zipWith (fun row b ↦ dotProd row x + b) f.matrix f.bias := rfl

/-- Length of `f.eval x` equals `min f.matrix.length f.bias.length`. -/
theorem AffineMap.length_eval_eq_min (f : AffineMap) (x : List ℚ) :
    (f.eval x).length = min f.matrix.length f.bias.length := by
  rw [AffineMap.eval_eq_zipWith f x]; simp

theorem AffineMap.length_eval (f : AffineMap) (hf : f.WellFormed) (x : List ℚ) :
    (f.eval x).length = f.outDim := by
  rcases hf with ⟨_, _, hmat, _, hbias⟩
  simp [AffineMap.eval, hmat, hbias]

/-- Coordinate access for `AffineMap.eval`. -/
theorem AffineMap.eval_getElem (f : AffineMap) (x : List ℚ) {i : ℕ}
    (hm : i < f.matrix.length) (hb : i < f.bias.length) :
    (f.eval x)[i]'(by rw [AffineMap.length_eval_eq_min]; omega) =
      dotProd (f.matrix[i]'hm) x + f.bias[i]'hb := by
  cases f; simp [AffineMap.eval]

/-- `getD` coordinate access for `AffineMap.eval`. -/
theorem AffineMap.eval_getD (f : AffineMap) (x : List ℚ) {i : ℕ}
    (hm : i < f.matrix.length) (hb : i < f.bias.length) :
    (f.eval x).getD i 0 = dotProd (f.matrix[i]'hm) x + f.bias[i]'hb := by
  rw [getD_eq_getElem _ _ (by rw [AffineMap.length_eval_eq_min]; omega), AffineMap.eval_getElem f x]

/-- A masked unique hard-attention (UHA) layer from Section 2.2 of `arXiv:2510.19315v3`. -/
@[ext] structure UHALayer where
  /-- Input width `r > 0`. -/
  inDim : ℕ
  /-- Output width `s > 0`. -/
  outDim : ℕ
  /-- Query affine map `A : ℚ^r → ℚ^r`. -/
  query : AffineMap
  /-- Key affine map `B : ℚ^r → ℚ^r`. -/
  key : AffineMap
  /-- Output affine map `C : ℚ^(2r) → ℚ^s`. -/
  outMap : AffineMap
  /-- Mask predicate `M`. -/
  mask : Mask
  /-- Tie-breaking rule `τ`. -/
  tieBreak : TieBreak
  deriving DecidableEq, Repr, Inhabited

/-- Well-formedness of a `UHALayer`: matching widths on `A`, `B`, `C`. -/
@[expose] def UHALayer.WellFormed (L : UHALayer) : Prop :=
  0 < L.inDim ∧ 0 < L.outDim ∧
    L.query.WellFormed ∧ L.query.inDim = L.inDim ∧ L.query.outDim = L.inDim ∧
    L.key.WellFormed ∧ L.key.inDim = L.inDim ∧ L.key.outDim = L.inDim ∧
    L.outMap.WellFormed ∧ L.outMap.inDim = 2 * L.inDim ∧ L.outMap.outDim = L.outDim

/-- Decidable check for `UHALayer.WellFormed`. -/
@[expose] def UHALayer.isWellFormed (L : UHALayer) : Bool :=
  decide (0 < L.inDim) && decide (0 < L.outDim) &&
    L.query.isWellFormed && decide (L.query.inDim = L.inDim) &&
    decide (L.query.outDim = L.inDim) &&
    L.key.isWellFormed && decide (L.key.inDim = L.inDim) &&
    decide (L.key.outDim = L.inDim) &&
    L.outMap.isWellFormed && decide (L.outMap.inDim = 2 * L.inDim) &&
    decide (L.outMap.outDim = L.outDim)

theorem UHALayer.isWellFormed_eq_true (L : UHALayer) :
    L.isWellFormed = true ↔ L.WellFormed := by
  cases L; simp [isWellFormed, WellFormed, AffineMap.isWellFormed_eq_true, and_assoc]

/-- Attention score `S(u, v) = ⟨A(u), B(v)⟩` of a `UHALayer`. -/
@[expose] def UHALayer.score (L : UHALayer) (u v : List ℚ) : ℚ :=
  dotProd (L.query.eval u) (L.key.eval v)

/-- Dot-product characterization of `UHALayer.score`. -/
theorem UHALayer.score_eq_dotProd (L : UHALayer) (u v : List ℚ) :
    L.score u v = dotProd (L.query.eval u) (L.key.eval v) := rfl

/-- Left-to-right scan selecting the unique argmax index in a non-empty list of unmasked
positions according to tie-breaking rule `τ`. -/
@[expose] def pickBestAux (τ : TieBreak) (sc : ℕ → ℚ) : ℕ → ℚ → List ℕ → ℕ
  | bestIdx, _, [] => bestIdx
  | bestIdx, bestVal, j :: js =>
    let v := sc j
    let better := match τ with
      | .leftmost => decide (bestVal < v)
      | .rightmost => decide (bestVal ≤ v)
    if better then pickBestAux τ sc j v js else pickBestAux τ sc bestIdx bestVal js

/-- Base case of `pickBestAux` on an empty remaining list. -/
@[simp] theorem pickBestAux_nil (τ : TieBreak) (sc : ℕ → ℚ) (b : ℕ) (v : ℚ) :
    pickBestAux τ sc b v [] = b := rfl

/-- Step equation of `pickBestAux` under leftmost tie-breaking. -/
theorem pickBestAux_cons_leftmost (sc : ℕ → ℚ) (b : ℕ) (v : ℚ) (j : ℕ) (js : List ℕ) :
    pickBestAux .leftmost sc b v (j :: js) =
      if decide (v < sc j) then pickBestAux .leftmost sc j (sc j) js
      else pickBestAux .leftmost sc b v js := rfl

/-- Step equation of `pickBestAux` under rightmost tie-breaking. -/
theorem pickBestAux_cons_rightmost (sc : ℕ → ℚ) (b : ℕ) (v : ℚ) (j : ℕ) (js : List ℕ) :
    pickBestAux .rightmost sc b v (j :: js) =
      if decide (v ≤ sc j) then pickBestAux .rightmost sc j (sc j) js
      else pickBestAux .rightmost sc b v js := rfl

/-- Selected attention index `τ(B_i)` (or `none` if `U_i = ∅`) for position `i` among `n`
positions. -/
@[expose] def UHALayer.selectIndex (L : UHALayer) (vs : List (List ℚ)) (i : ℕ) : Option ℕ :=
  let u := vs.getD i (List.replicate L.inDim 0)
  let sc := fun j ↦ L.score u (vs.getD j (List.replicate L.inDim 0))
  let unmasked := (List.range vs.length).filter (fun j ↦ L.mask.holds i j)
  match unmasked with
  | [] => none
  | j₀ :: js => some (pickBestAux L.tieBreak sc j₀ (sc j₀) js)

/-- `selectIndex` returns `none` when no position satisfies the mask predicate. -/
theorem UHALayer.selectIndex_of_filter_nil (L : UHALayer) (vs : List (List ℚ)) (i : ℕ)
    (h : (List.range vs.length).filter (fun j ↦ L.mask.holds i j) = []) :
    L.selectIndex vs i = none := by
  cases L; simp [UHALayer.selectIndex, h]

/-- `selectIndex` runs `pickBestAux` on the non-empty filtered list of unmasked positions. -/
theorem UHALayer.selectIndex_of_filter_cons (L : UHALayer) (vs : List (List ℚ)) (i j₀ : ℕ)
    (js : List ℕ) (h : (List.range vs.length).filter (fun j ↦ L.mask.holds i j) = j₀ :: js) :
    L.selectIndex vs i =
      some (pickBestAux L.tieBreak
        (fun j ↦ L.score (vs.getD i (List.replicate L.inDim 0))
          (vs.getD j (List.replicate L.inDim 0)))
        j₀ (L.score (vs.getD i (List.replicate L.inDim 0))
          (vs.getD j₀ (List.replicate L.inDim 0))) js) := by
  cases L; simp [UHALayer.selectIndex, h]

/-- Attention vector `a_i` of a `UHALayer` at position `i`. -/
@[expose] def UHALayer.attnVec (L : UHALayer) (vs : List (List ℚ)) (i : ℕ) : List ℚ :=
  match L.selectIndex vs i with
  | none => List.replicate L.inDim 0
  | some j => vs.getD j (List.replicate L.inDim 0)

/-- When `selectIndex` returns `none`, `attnVec` is the zero vector of length `L.inDim`. -/
theorem UHALayer.attnVec_of_selectIndex_none {L : UHALayer} {vs : List (List ℚ)} {i : ℕ}
    (h : L.selectIndex vs i = none) :
    L.attnVec vs i = List.replicate L.inDim 0 := by
  simp [UHALayer.attnVec, h]

/-- When `selectIndex` returns `some j`, `attnVec` reads position `j` of `vs`. -/
theorem UHALayer.attnVec_of_selectIndex_some {L : UHALayer} {vs : List (List ℚ)} {i j : ℕ}
    (h : L.selectIndex vs i = some j) :
    L.attnVec vs i = vs.getD j (List.replicate L.inDim 0) := by
  simp [UHALayer.attnVec, h]

/-- Evaluation of a `UHALayer` on a sequence of vectors `v_1, ..., v_n`. -/
@[expose] def UHALayer.eval (L : UHALayer) (vs : List (List ℚ)) : List (List ℚ) :=
  (List.range vs.length).map fun i ↦
    L.outMap.eval (vs.getD i (List.replicate L.inDim 0) ++ L.attnVec vs i)

theorem UHALayer.length_eval (L : UHALayer) (vs : List (List ℚ)) :
    (L.eval vs).length = vs.length := by
  cases L; simp [UHALayer.eval]

/-- Index access for `UHALayer.eval`. -/
theorem UHALayer.eval_getElem (L : UHALayer) (vs : List (List ℚ)) {i : ℕ} (hi : i < vs.length) :
    (L.eval vs)[i]'(by rw [L.length_eval]; exact hi) =
      L.outMap.eval (vs.getD i (List.replicate L.inDim 0) ++ L.attnVec vs i) := by
  cases L; simp [UHALayer.eval, hi]

/-- `getD` access for `UHALayer.eval`. -/
theorem UHALayer.eval_getD (L : UHALayer) (vs : List (List ℚ)) {i : ℕ} (hi : i < vs.length)
    (d : List ℚ) :
    (L.eval vs).getD i d =
      L.outMap.eval (vs.getD i (List.replicate L.inDim 0) ++ L.attnVec vs i) := by
  rw [getD_eq_getElem _ _ (by rw [L.length_eval]; exact hi), L.eval_getElem vs hi]

/-- Membership characterization for `UHALayer.eval`. -/
theorem UHALayer.mem_eval_iff (L : UHALayer) (vs : List (List ℚ)) (v : List ℚ) :
    v ∈ L.eval vs ↔
      ∃ i < vs.length,
        L.outMap.eval (vs.getD i (List.replicate L.inDim 0) ++ L.attnVec vs i) = v := by
  cases L; simp [UHALayer.eval]

/-- A layer in a UHAT: either a masked unique hard-attention layer or a coordinate-wise ReLU
layer (Section 2.2 of `arXiv:2510.19315v3`). -/
inductive UHATLayer where
  /-- Masked unique hard-attention layer. -/
  | attn (layer : UHALayer)
  /-- ReLU layer of width `dim` acting on 0-based coordinate `coord < dim`. -/
  | relu (dim : ℕ) (coord : ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Input width of a `UHATLayer`. -/
@[expose] def UHATLayer.inDim : UHATLayer → ℕ
  | .attn L => L.inDim
  | .relu d _ => d

/-- Input width of an attention layer. -/
@[simp] theorem UHATLayer.inDim_attn (L : UHALayer) : (UHATLayer.attn L).inDim = L.inDim := rfl

/-- Input width of a ReLU layer. -/
@[simp] theorem UHATLayer.inDim_relu (d k : ℕ) : (UHATLayer.relu d k).inDim = d := rfl

/-- Output width of a `UHATLayer`. -/
@[expose] def UHATLayer.outDim : UHATLayer → ℕ
  | .attn L => L.outDim
  | .relu d _ => d

/-- Output width of an attention layer. -/
@[simp] theorem UHATLayer.outDim_attn (L : UHALayer) : (UHATLayer.attn L).outDim = L.outDim := rfl

/-- Output width of a ReLU layer. -/
@[simp] theorem UHATLayer.outDim_relu (d k : ℕ) : (UHATLayer.relu d k).outDim = d := rfl

/-- Well-formedness of a `UHATLayer`. -/
@[expose] def UHATLayer.WellFormed : UHATLayer → Prop
  | .attn L => L.WellFormed
  | .relu d k => 0 < d ∧ k < d

/-- Decidable check for `UHATLayer.WellFormed`. -/
@[expose] def UHATLayer.isWellFormed : UHATLayer → Bool
  | .attn L => L.isWellFormed
  | .relu d k => decide (0 < d) && decide (k < d)

theorem UHATLayer.isWellFormed_eq_true (L : UHATLayer) :
    L.isWellFormed = true ↔ L.WellFormed := by
  cases L with
  | attn A => exact A.isWellFormed_eq_true
  | relu d k => simp [isWellFormed, WellFormed]

/-- Apply ReLU `max 0 ·` to the `k`-th coordinate of a vector `v : List ℚ`. -/
@[expose] def applyReLUAt (k : ℕ) (v : List ℚ) : List ℚ :=
  v.set k (max 0 (v.getD k 0))

/-- `applyReLUAt` preserves vector length. -/
@[simp] theorem applyReLUAt_length (k : ℕ) (v : List ℚ) :
    (applyReLUAt k v).length = v.length := by
  simp [applyReLUAt]

/-- List-update characterization of `applyReLUAt`. -/
theorem applyReLUAt_eq_set (k : ℕ) (v : List ℚ) :
    applyReLUAt k v = v.set k (max 0 (v.getD k 0)) := rfl

/-- `applyReLUAt` applies `max 0 ·` at coordinate `k`. -/
theorem applyReLUAt_getElem_self (k : ℕ) (v : List ℚ) (hk : k < v.length) :
    (applyReLUAt k v)[k]'(by simp [hk]) = max 0 (v.getD k 0) := by
  simp [applyReLUAt]

/-- `applyReLUAt` leaves coordinates `j ≠ k` unchanged. -/
theorem applyReLUAt_getElem_ne {k j : ℕ} (v : List ℚ) (hj : j < v.length) (hne : k ≠ j) :
    (applyReLUAt k v)[j]'(by simp [hj]) = v[j]'hj := by
  simp [applyReLUAt, hne]

/-- `getD` at the ReLU coordinate `k` (when in bounds). -/
theorem applyReLUAt_getD_self (k : ℕ) (v : List ℚ) (hk : k < v.length) :
    (applyReLUAt k v).getD k 0 = max 0 (v.getD k 0) := by
  rw [getD_eq_getElem _ _ (by simp [hk]), applyReLUAt_getElem_self k v hk]

/-- `getD` at any coordinate `j ≠ k` is unchanged by `applyReLUAt k`. -/
theorem applyReLUAt_getD_ne {k j : ℕ} (v : List ℚ) (hne : k ≠ j) :
    (applyReLUAt k v).getD j 0 = v.getD j 0 := by
  by_cases hj : j < v.length
  · rw [getD_eq_getElem _ _ (by simp [hj]), applyReLUAt_getElem_ne v hj hne, getD_eq_getElem _ _ hj]
  · simp [applyReLUAt, List.getD_eq_getElem?_getD, show v.length ≤ j by omega]

/-- Evaluation of a `UHATLayer` on a sequence of vectors. -/
@[expose] def UHATLayer.eval : UHATLayer → List (List ℚ) → List (List ℚ)
  | .attn L, vs => L.eval vs
  | .relu _ k, vs => vs.map (applyReLUAt k)

/-- Evaluation of an attention `UHATLayer`. -/
@[simp] theorem UHATLayer.eval_attn (L : UHALayer) (vs : List (List ℚ)) :
    (UHATLayer.attn L).eval vs = L.eval vs := rfl

/-- Evaluation of a ReLU `UHATLayer`. -/
@[simp] theorem UHATLayer.eval_relu (d k : ℕ) (vs : List (List ℚ)) :
    (UHATLayer.relu d k).eval vs = vs.map (applyReLUAt k) := rfl

theorem UHATLayer.length_eval (L : UHATLayer) (vs : List (List ℚ)) :
    (L.eval vs).length = vs.length := by
  cases L <;> simp [UHALayer.length_eval]

/-- A masked unique hard-attention transformer (UHAT) language recognizer from Section 2.2 of
`arXiv:2510.19315v3`. -/
@[ext] structure UHAT where
  /-- Size of the finite token alphabet `Σ = Fin alphSize`. -/
  alphSize : ℕ
  /-- Embedding dimension `d > 0`. -/
  embDim : ℕ
  /-- Token embedding table `emb : Fin alphSize → ℚ^embDim`. -/
  emb : List (List ℚ)
  /-- Sequence of attention and ReLU layers. -/
  layers : List UHATLayer
  /-- Acceptance vector `t ∈ ℚ^s`. -/
  accept : List ℚ
  /-- Output position (`first` or `last`). -/
  outputPos : OutputPos
  deriving DecidableEq, Repr, Inhabited

/-- Output dimension after applying a chain of layers starting from dimension `d`. -/
@[expose] def layersOutDim (d : ℕ) : List UHATLayer → ℕ
  | [] => d
  | L :: ls => layersOutDim L.outDim ls

/-- Output dimension of an empty layer list is the starting dimension `d`. -/
@[simp] theorem layersOutDim_nil (d : ℕ) : layersOutDim d [] = d := rfl

/-- Output dimension of a cons layer list steps to `L.outDim`. -/
@[simp] theorem layersOutDim_cons (d : ℕ) (L : UHATLayer) (ls : List UHATLayer) :
    layersOutDim d (L :: ls) = layersOutDim L.outDim ls := rfl

/-- Width-matching and well-formedness predicate for a chain of layers starting at width `d`. -/
@[expose] def LayersWellFormed (d : ℕ) : List UHATLayer → Prop
  | [] => True
  | L :: ls => L.WellFormed ∧ L.inDim = d ∧ LayersWellFormed L.outDim ls

/-- An empty layer chain is trivially well-formed. -/
@[simp] theorem layersWellFormed_nil (d : ℕ) : LayersWellFormed d [] := trivial

/-- Cons characterization of `LayersWellFormed`. -/
theorem layersWellFormed_cons (d : ℕ) (L : UHATLayer) (ls : List UHATLayer) :
    LayersWellFormed d (L :: ls) ↔ L.WellFormed ∧ L.inDim = d ∧ LayersWellFormed L.outDim ls :=
  Iff.rfl

/-- Decidable check for `LayersWellFormed`. -/
@[expose] def layersAreWellFormed (d : ℕ) : List UHATLayer → Bool
  | [] => true
  | L :: ls => L.isWellFormed && decide (L.inDim = d) && layersAreWellFormed L.outDim ls

/-- `layersAreWellFormed` on an empty list is `true`. -/
@[simp] theorem layersAreWellFormed_nil (d : ℕ) : layersAreWellFormed d [] = true := rfl

/-- `layersAreWellFormed` on a cons list. -/
@[simp] theorem layersAreWellFormed_cons (d : ℕ) (L : UHATLayer) (ls : List UHATLayer) :
    layersAreWellFormed d (L :: ls) =
      (L.isWellFormed && decide (L.inDim = d) && layersAreWellFormed L.outDim ls) := rfl

theorem layersAreWellFormed_eq_true (d : ℕ) (ls : List UHATLayer) :
    layersAreWellFormed d ls = true ↔ LayersWellFormed d ls := by
  induction ls generalizing d with
  | nil => simp
  | cons L ls ih =>
    simp [layersWellFormed_cons, UHATLayer.isWellFormed_eq_true, ih, and_assoc]

/-- Output width of a `UHAT`. -/
@[expose] def UHAT.outDim (T : UHAT) : ℕ := layersOutDim T.embDim T.layers

/-- `UHAT.outDim` equals `layersOutDim T.embDim T.layers`. -/
theorem UHAT.outDim_eq_layersOutDim (T : UHAT) : T.outDim = layersOutDim T.embDim T.layers := rfl

/-- Well-formedness of a `UHAT`. -/
@[expose] def UHAT.WellFormed (T : UHAT) : Prop :=
  0 < T.alphSize ∧ 0 < T.embDim ∧
    T.emb.length = T.alphSize ∧
    (∀ v ∈ T.emb, v.length = T.embDim) ∧
    LayersWellFormed T.embDim T.layers ∧
    T.accept.length = T.outDim

/-- Decidable check for `UHAT.WellFormed`. -/
@[expose] def UHAT.isWellFormed (T : UHAT) : Bool :=
  decide (0 < T.alphSize) && decide (0 < T.embDim) &&
    decide (T.emb.length = T.alphSize) &&
    T.emb.all (fun v ↦ decide (v.length = T.embDim)) &&
    layersAreWellFormed T.embDim T.layers &&
    decide (T.accept.length = T.outDim)

theorem UHAT.isWellFormed_eq_true (T : UHAT) : T.isWellFormed = true ↔ T.WellFormed := by
  simp [isWellFormed, WellFormed, layersAreWellFormed_eq_true, and_assoc]

/-- Sequence output of a `UHAT` on an input word `w`. -/
@[expose] def UHAT.eval (T : UHAT) (w : List (Fin T.alphSize)) : List (List ℚ) :=
  let vs₀ := w.map (fun a ↦ T.emb.getD a.val (List.replicate T.embDim 0))
  T.layers.foldl (fun vs L ↦ L.eval vs) vs₀

/-- Fold characterization of `UHAT.eval`. -/
theorem UHAT.eval_eq_foldl (T : UHAT) (w : List (Fin T.alphSize)) :
    T.eval w = T.layers.foldl (fun vs L ↦ L.eval vs)
      (w.map fun a ↦ T.emb.getD a.val (List.replicate T.embDim 0)) := rfl

/-- Evaluation of a layer-free UHAT returns the token embeddings directly. -/
theorem UHAT.eval_of_layers_nil {T : UHAT} (h : T.layers = []) (w : List (Fin T.alphSize)) :
    T.eval w = w.map fun a ↦ T.emb.getD a.val (List.replicate T.embDim 0) := by
  simp [UHAT.eval, h]

theorem UHAT.length_eval (T : UHAT) (w : List (Fin T.alphSize)) :
    (T.eval w).length = w.length := by
  unfold UHAT.eval
  suffices h : ∀ (ls : List UHATLayer) (vs : List (List ℚ)),
      (ls.foldl (fun acc L ↦ L.eval acc) vs).length = vs.length by
    rw [h, List.length_map]
  intro ls
  induction ls with
  | nil => intro vs; rfl
  | cons L ls ih =>
    intro vs
    simp only [List.foldl_cons, ih, UHATLayer.length_eval]

/-- Language recognized by a `UHAT` over non-empty words `Σ^+` (Section 2.2). -/
@[expose] def UHAT.language (T : UHAT) : Language (Fin T.alphSize) :=
  { w | ∃ h : 0 < w.length,
      0 < dotProd T.accept ((T.eval w).getD (T.outputPos.index w.length h).val []) }

/-- Predicate: every attention layer in `T` uses mask `m` and tie-breaking `τ`. -/
@[expose] def UHAT.UsesOnlyMaskTie (T : UHAT) (m : Mask) (τ : TieBreak) : Prop :=
  ∀ L ∈ T.layers, ∀ A : UHALayer, L = .attn A → A.mask = m ∧ A.tieBreak = τ

/-- Universal characterization of `UHAT.UsesOnlyMaskTie`. -/
theorem UHAT.usesOnlyMaskTie_iff (T : UHAT) (m : Mask) (τ : TieBreak) :
    T.UsesOnlyMaskTie m τ ↔
      ∀ L ∈ T.layers, ∀ A : UHALayer, L = .attn A → A.mask = m ∧ A.tieBreak = τ := by rfl

/-- Binary encoding of an `AffineMap`. -/
@[expose] def encAffineMap : AffineMap ↪ List Bool :=
  encOfEquiv
    { toFun := fun f ↦ ((f.inDim, f.outDim), (f.matrix, f.bias))
      invFun := fun p ↦ ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
    (encPair (encPair encUnary encUnary)
      (encPair (encList (encList encRat)) (encList encRat)))

/-- Evaluation of `encAffineMap` on an `AffineMap`. -/
theorem encAffineMap_apply (f : AffineMap) :
    encAffineMap f = encPair (encPair encUnary encUnary)
      (encPair (encList (encList encRat)) (encList encRat))
      ((f.inDim, f.outDim), (f.matrix, f.bias)) := rfl

/-- Binary encoding of a `UHALayer`. -/
@[expose] def encUHALayer : UHALayer ↪ List Bool :=
  encOfEquiv
    { toFun := fun L ↦ ((L.inDim, L.outDim), ((L.query, L.key), (L.outMap, (L.mask, L.tieBreak))))
      invFun := fun p ↦ ⟨p.1.1, p.1.2, p.2.1.1, p.2.1.2, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
      left_inv := fun ⟨_, _, _, _, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩⟩ ↦ rfl }
    (encPair (encPair encUnary encUnary)
      (encPair (encPair encAffineMap encAffineMap)
        (encPair encAffineMap (encPair encMask encTieBreak))))

/-- Evaluation of `encUHALayer` on a `UHALayer`. -/
theorem encUHALayer_apply (L : UHALayer) :
    encUHALayer L = encPair (encPair encUnary encUnary)
      (encPair (encPair encAffineMap encAffineMap)
        (encPair encAffineMap (encPair encMask encTieBreak)))
      ((L.inDim, L.outDim), ((L.query, L.key), (L.outMap, (L.mask, L.tieBreak)))) := rfl

/-- Binary encoding of a `UHATLayer`. -/
@[expose] def encUHATLayer : UHATLayer ↪ List Bool :=
  encOfEquiv
    { toFun := fun L ↦ match L with
        | .attn A => Sum.inl A
        | .relu d k => Sum.inr (d, k)
      invFun := fun s ↦ match s with
        | .inl A => .attn A
        | .inr (d, k) => .relu d k
      left_inv := fun L ↦ by cases L <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }
    (encSum encUHALayer (encPair encUnary encUnary))

/-- Evaluation of `encUHATLayer` on an attention layer. -/
@[simp] theorem encUHATLayer_attn (A : UHALayer) :
    encUHATLayer (.attn A) = encSum encUHALayer (encPair encUnary encUnary) (Sum.inl A) := rfl

/-- Evaluation of `encUHATLayer` on a ReLU layer. -/
@[simp] theorem encUHATLayer_relu (d k : ℕ) :
    encUHATLayer (.relu d k) =
      encSum encUHALayer (encPair encUnary encUnary) (Sum.inr (d, k)) := rfl

/-- Binary encoding of a `UHAT`. -/
@[expose] def encUHAT : UHAT ↪ List Bool :=
  encOfEquiv
    { toFun := fun T ↦ ((T.alphSize, T.embDim), (T.emb, (T.layers, (T.accept, T.outputPos))))
      invFun := fun p ↦ ⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
      left_inv := fun ⟨_, _, _, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩ ↦ rfl }
    (encPair (encPair encUnary encUnary)
      (encPair (encList (encList encRat))
        (encPair (encList encUHATLayer) (encPair (encList encRat) encOutputPos))))

/-- Evaluation of `encUHAT` on a `UHAT`. -/
theorem encUHAT_apply (T : UHAT) :
    encUHAT T = encPair (encPair encUnary encUnary)
      (encPair (encList (encList encRat))
        (encPair (encList encUHATLayer) (encPair (encList encRat) encOutputPos)))
      ((T.alphSize, T.embDim), (T.emb, (T.layers, (T.accept, T.outputPos)))) := rfl

/-- Binary encoding size `|T|` of a `UHAT`. -/
@[expose] def uhatSize (T : UHAT) : ℕ := (encUHAT T).length

/-- Encoding-length characterization of `uhatSize`. -/
theorem uhatSize_eq_length (T : UHAT) : uhatSize T = (encUHAT T).length := rfl

end Papers.arxiv_2510_19315
