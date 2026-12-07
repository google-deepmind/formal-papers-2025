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

public import Papers.arxiv_2510_19315.Defs
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Wang-Tile Gadgets for Multi-Tape Turing Machine Simulation

Internal gadget library supporting `ExpTilingHardness.lean` (Proposition 7 of `arXiv:2510.19315v3`):
disjoint mod-4 color codes, the `O(N)`-tile `2^N`-width horizontal binary counter, folded
two-sided multi-tape TM cell/signal encodings, and tile-classification lemmas.
-/

public section

namespace Papers.arxiv_2510_19315.ExpTilingTM

open Cslib Turing Turing.MultiTapeTM

/-! ### Part 1: Finite Auxiliary Types and Disjoint Color Encodings -/

/-- Internal tiling gadget declaration `ColKind`. -/
inductive ColKind where
  | L | M | R
  deriving DecidableEq

/-- Internal tiling gadget declaration `colKindCode`. -/
@[expose] def colKindCode : ColKind → ℕ
  | .L => 0 | .M => 1 | .R => 2

private def colKindEquivFin : ColKind ≃ Fin 3 where
  toFun ck := ⟨colKindCode ck, by cases ck <;> decide⟩
  invFun i := match i.val with | 0 => .L | 1 => .M | _ => .R
  left_inv ck := by cases ck <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance instFintypeColKind : Fintype ColKind :=
  Fintype.ofEquiv (Fin 3) colKindEquivFin.symm

/-- Internal tiling gadget declaration `OutClass`. -/
inductive OutClass where
  | empty | acc | bad
  deriving DecidableEq

/-- Internal tiling gadget declaration `outClassOfList`. -/
@[expose] def outClassOfList : List Bool → OutClass
  | [] => .empty | [true] => .acc | _ => .bad

/-- Internal tiling gadget declaration `updateOut`. -/
@[expose] def updateOut : OutClass → Option Bool → OutClass
  | .empty, none => .empty
  | .empty, some true => .acc
  | .empty, some false => .bad
  | .acc, none => .acc
  | .acc, some _ => .bad
  | .bad, _ => .bad

/-- Internal tiling gadget declaration `outClassOfList_append_opt`. -/
theorem outClassOfList_append_opt (l : List Bool) (o : Option Bool) :
    outClassOfList (l ++ o.toList) = updateOut (outClassOfList l) o := by
  cases l with
  | nil => cases o with | none => rfl | some b => cases b <;> rfl
  | cons a t =>
    cases t with
    | nil => cases a <;> cases o <;> rfl
    | cons _ _ => cases o <;> simp [outClassOfList, updateOut]

/-- Internal tiling gadget declaration `outClassOfList_eq_acc_iff`. -/
theorem outClassOfList_eq_acc_iff (l : List Bool) :
    outClassOfList l = .acc ↔ l = [true] := by
  cases l with
  | nil => simp [outClassOfList]
  | cons a t =>
    cases t with
    | nil => cases a <;> simp [outClassOfList]
    | cons _ _ => simp [outClassOfList]

private def outClassEquivFin : OutClass ≃ Fin 3 where
  toFun | .empty => 0 | .acc => 1 | .bad => 2
  invFun i := match i.val with | 0 => .empty | 1 => .acc | _ => .bad
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance instFintypeOutClass : Fintype OutClass :=
  Fintype.ofEquiv (Fin 3) outClassEquivFin.symm

/-- Internal tiling gadget declaration `InTag`. -/
inductive InTag where
  | leftBlank | inner | rightBlank | pad
  deriving DecidableEq

private def inTagEquivFin : InTag ≃ Fin 4 where
  toFun | .leftBlank => 0 | .inner => 1 | .rightBlank => 2 | .pad => 3
  invFun i := match i.val with | 0 => .leftBlank | 1 => .inner | 2 => .rightBlank | _ => .pad
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance instFintypeInTag : Fintype InTag :=
  Fintype.ofEquiv (Fin 4) inTagEquivFin.symm

/-- Internal tiling gadget declaration `WorkHead`. -/
inductive WorkHead where
  | absent | pos | neg
  deriving DecidableEq

private def workHeadEquivFin : WorkHead ≃ Fin 3 where
  toFun | .absent => 0 | .pos => 1 | .neg => 2
  invFun i := match i.val with | 0 => .absent | 1 => .pos | _ => .neg
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance instFintypeWorkHead : Fintype WorkHead :=
  Fintype.ofEquiv (Fin 3) workHeadEquivFin.symm

/-- Internal tiling gadget declaration `CrossMove`. -/
inductive CrossMove where
  | none | moveRight | moveLeft
  deriving DecidableEq

private def crossMoveEquivFin : CrossMove ≃ Fin 3 where
  toFun | .none => 0 | .moveRight => 1 | .moveLeft => 2
  invFun i := match i.val with | 0 => .none | 1 => .moveRight | _ => .moveLeft
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance instFintypeCrossMove : Fintype CrossMove :=
  Fintype.ofEquiv (Fin 3) crossMoveEquivFin.symm

/-- Internal tiling gadget declaration `WorkCross`. -/
inductive WorkCross where
  | none | rightPos | leftPos | rightNeg | leftNeg
  deriving DecidableEq

private def workCrossEquivFin : WorkCross ≃ Fin 5 where
  toFun | .none => 0 | .rightPos => 1 | .leftPos => 2 | .rightNeg => 3 | .leftNeg => 4
  invFun i := match i.val with
    | 0 => .none | 1 => .rightPos | 2 => .leftPos | 3 => .rightNeg | _ => .leftNeg
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance instFintypeWorkCross : Fintype WorkCross :=
  Fintype.ofEquiv (Fin 5) workCrossEquivFin.symm

/-- Vertical cell color encoding a single tape column in a Turing machine tableau row. -/
@[ext]
structure VCell (k Q : ℕ) where
  /-- Column position kind (left border, interior, or right border). -/
  colKind : ColKind
  /-- Active control state if a head is present, or `none` if halted. -/
  state : Option (Fin Q)
  /-- Halted acceptance/rejection status class. -/
  out : OutClass
  /-- Tag tracking the position relative to the input-tape length. -/
  inTag : InTag
  /-- Symbol stored on the input tape at this cell. -/
  inSym : Option Bool
  /-- Whether the input-tape head is located at this cell. -/
  inHead : Bool
  /-- Left and right half-tape symbols for each of the `k` work tapes. -/
  workSym : Fin k → Option Bool × Option Bool
  /-- Work-tape head placement for each of the `k` work tapes. -/
  workHead : Fin k → WorkHead
  deriving DecidableEq

private def vCellEquiv (k Q : ℕ) :
    VCell k Q ≃ ColKind × Option (Fin Q) × OutClass × InTag × Option Bool × Bool ×
      (Fin k → Option Bool × Option Bool) × (Fin k → WorkHead) where
  toFun v := (v.colKind, v.state, v.out, v.inTag, v.inSym, v.inHead, v.workSym, v.workHead)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1,
    t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFintypeVCell (k Q : ℕ) : Fintype (VCell k Q) :=
  Fintype.ofEquiv _ (vCellEquiv k Q).symm

/-- Horizontal wire color propagating transition and head-crossing data across a tableau row. -/
@[ext]
structure HStep (k Q : ℕ) where
  /-- Control state of the current transition step. -/
  q : Fin Q
  /-- Halted output status propagated across the row. -/
  out : OutClass
  /-- Symbol read by the input-tape head during this step. -/
  rIn : Option Bool
  /-- Symbols read by each of the `k` work-tape heads during this step. -/
  rWork : Fin k → Option Bool
  /-- Whether the input-tape head has already been seen to the left of this edge. -/
  inSeen : Bool
  /-- Direction of any input-tape head movement crossing this vertical edge. -/
  inCross : CrossMove
  /-- For each work tape, whether its head has been seen to the left of this edge. -/
  wSeen : Fin k → Bool
  /-- For each work tape, any head movement crossing this vertical edge. -/
  wCross : Fin k → WorkCross
  deriving DecidableEq

private def hStepEquiv (k Q : ℕ) :
    HStep k Q ≃ Fin Q × OutClass × Option Bool × (Fin k → Option Bool) ×
      Bool × CrossMove × (Fin k → Bool) × (Fin k → WorkCross) where
  toFun h := (h.q, h.out, h.rIn, h.rWork, h.inSeen, h.inCross, h.wSeen, h.wCross)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1,
    t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFintypeHStep (k Q : ℕ) : Fintype (HStep k Q) :=
  Fintype.ofEquiv _ (hStepEquiv k Q).symm

/-! #### Disjoint Mod-4 Color Codes -/

/-- Internal tiling gadget declaration `vStart`. -/
@[expose] def vStart (ck : ColKind) : ℕ := 4 * colKindCode ck + 1
/-- Internal tiling gadget declaration `vDone`. -/
@[expose] def vDone (ck : ColKind) : ℕ := 4 * (3 + colKindCode ck) + 1
/-- Internal tiling gadget declaration `vCount`. -/
@[expose] def vCount (r : ℕ) (ck : ColKind) (carry : Bool) : ℕ :=
  4 * (6 + 6 * r + 2 * colKindCode ck + carry.toNat) + 1
/-- Internal tiling gadget declaration `vCellColor`. -/
noncomputable def vCellColor {k Q : ℕ} (v : VCell k Q) : ℕ :=
  4 * (Fintype.equivFin (VCell k Q) v).val + 2

/-- Internal tiling gadget declaration `hCount`. -/
@[expose] def hCount (r : ℕ) (bit : Bool) : ℕ := 4 * (2 * r + bit.toNat) + 1
/-- Internal tiling gadget declaration `hInit`. -/
@[expose] def hInit (idx : ℕ) : ℕ := 4 * idx + 2
/-- Internal tiling gadget declaration `hStepColor`. -/
noncomputable def hStepColor {k Q : ℕ} (h : HStep k Q) : ℕ :=
  4 * (Fintype.equivFin (HStep k Q) h).val + 3
/-- Internal tiling gadget declaration `hAccept`. -/
@[expose] def hAccept : ℕ := 4
/-- Internal tiling gadget declaration `hDone`. -/
@[expose] def hDone : ℕ := 8

/-- Internal tiling gadget declaration `vStart_inj`. -/
theorem vStart_inj {a b : ColKind} (h : vStart a = vStart b) : a = b := by
  cases a <;> cases b <;> simp [vStart, colKindCode] at h ⊢

/-- Internal tiling gadget declaration `vDone_inj`. -/
theorem vDone_inj {a b : ColKind} (h : vDone a = vDone b) : a = b := by
  cases a <;> cases b <;> simp [vDone, colKindCode] at h ⊢

/-- Internal tiling gadget declaration `vCount_inj`. -/
theorem vCount_inj {r₁ r₂ : ℕ} {ck₁ ck₂ : ColKind} {c₁ c₂ : Bool}
    (h : vCount r₁ ck₁ c₁ = vCount r₂ ck₂ c₂) : r₁ = r₂ ∧ ck₁ = ck₂ ∧ c₁ = c₂ := by
  unfold vCount at h
  have hck1 : colKindCode ck₁ < 3 := by cases ck₁ <;> decide
  have hck2 : colKindCode ck₂ < 3 := by cases ck₂ <;> decide
  have hc1 : c₁.toNat < 2 := by cases c₁ <;> decide
  have hc2 : c₂.toNat < 2 := by cases c₂ <;> decide
  have hr : r₁ = r₂ := by omega
  have hck : colKindCode ck₁ = colKindCode ck₂ := by omega
  have hc : c₁.toNat = c₂.toNat := by omega
  refine ⟨hr, ?_, ?_⟩
  · cases ck₁ <;> cases ck₂ <;> simp [colKindCode] at hck ⊢
  · cases c₁ <;> cases c₂ <;> simp at hc ⊢

/-- Internal tiling gadget declaration `vCellColor_inj`. -/
theorem vCellColor_inj {k Q : ℕ} {a b : VCell k Q}
    (h : vCellColor a = vCellColor b) : a = b := by
  unfold vCellColor at h
  exact (Fintype.equivFin (VCell k Q)).injective (Fin.ext (by omega))

/-- Internal tiling gadget declaration `vCellColor_ne_zero`. -/
theorem vCellColor_ne_zero {k Q : ℕ} (v : VCell k Q) : vCellColor v ≠ 0 := by
  cases v; unfold vCellColor; omega

/-- Internal tiling gadget declaration `hCount_inj`. -/
theorem hCount_inj {r₁ r₂ : ℕ} {b₁ b₂ : Bool} (h : hCount r₁ b₁ = hCount r₂ b₂) :
    r₁ = r₂ ∧ b₁ = b₂ := by
  unfold hCount at h
  have hb1 : b₁.toNat < 2 := by cases b₁ <;> decide
  have hb2 : b₂.toNat < 2 := by cases b₂ <;> decide
  have hr : r₁ = r₂ := by omega
  have hb : b₁.toNat = b₂.toNat := by omega
  exact ⟨hr, by cases b₁ <;> cases b₂ <;> simp at hb ⊢⟩

/-- Internal tiling gadget declaration `hInit_inj`. -/
theorem hInit_inj {a b : ℕ} (h : hInit a = hInit b) : a = b := by
  unfold hInit at h; omega

/-- Internal tiling gadget declaration `hStepColor_inj`. -/
theorem hStepColor_inj {k Q : ℕ} {a b : HStep k Q}
    (h : hStepColor a = hStepColor b) : a = b := by
  unfold hStepColor at h
  exact (Fintype.equivFin (HStep k Q)).injective (Fin.ext (by omega))

/-- Internal tiling gadget declaration `vStart_ne_vCount`. -/
theorem vStart_ne_vCount (ck₁ ck₂ : ColKind) (r : ℕ) (c : Bool) :
    vStart ck₁ ≠ vCount r ck₂ c := by
  unfold vStart vCount; have : colKindCode ck₁ < 3 := by cases ck₁ <;> decide
  omega

/-- Internal tiling gadget declaration `vDone_ne_vCount`. -/
theorem vDone_ne_vCount (ck₁ ck₂ : ColKind) (r : ℕ) (c : Bool) :
    vDone ck₁ ≠ vCount r ck₂ c := by
  unfold vDone vCount; have : colKindCode ck₁ < 3 := by cases ck₁ <;> decide
  omega

/-- Internal tiling gadget declaration `vStart_ne_vDone`. -/
theorem vStart_ne_vDone (ck₁ ck₂ : ColKind) : vStart ck₁ ≠ vDone ck₂ := by
  unfold vStart vDone; have : colKindCode ck₁ < 3 := by cases ck₁ <;> decide
  omega

/-! ### Part 2: `2^N`-Width Horizontal Binary Counter Gadget -/

/-- Internal tiling gadget declaration `mkCounterTile`. -/
@[expose] def mkCounterTile (N r : ℕ) (ck : ColKind) (carry bit : Bool) : WangTile :=
  let nextCarry := carry && bit
  { top := if r + 1 = N then vStart ck else vCount r ck nextCarry
    bottom := if r = 0 then 0 else vCount (r - 1) ck carry
    left := if ck = .L then 0 else hCount r bit
    right := if ck = .R then 0 else hCount r (xor bit carry) }

/-- Internal tiling gadget declaration `counterRowTiles`. -/
@[expose] def counterRowTiles (N r : ℕ) : List WangTile :=
  let isLast := decide (r + 1 = N)
  let carries : List Bool := if r = 0 then [true] else [false, true]
  let entries : List (ColKind × Bool) :=
    [(.L, false), (.M, false), (.M, true), (.R, false), (.R, true)]
  carries.flatMap fun carry ↦
    entries.flatMap fun p ↦
      let nextCarry := carry && p.2
      if isLast && (nextCarry != decide (p.1 = .R)) then []
      else [mkCounterTile N r p.1 carry p.2]

/-- Internal tiling gadget declaration `counterTiles`. -/
@[expose] def counterTiles (N : ℕ) : List WangTile :=
  (List.range N).flatMap (counterRowTiles N)

/-- Internal tiling gadget declaration `mem_counterTiles_iff`. -/
theorem mem_counterTiles_iff {N : ℕ} {t : WangTile} :
    t ∈ counterTiles N ↔
      ∃ r < N, ∃ (ck : ColKind) (carry bit : Bool),
        (r = 0 → carry = true) ∧
        (ck = .L → bit = false) ∧
        (r + 1 = N → (carry && bit) = decide (ck = .R)) ∧
        t = mkCounterTile N r ck carry bit := by
  unfold counterTiles counterRowTiles
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨r, hr, carry, hcarry, ⟨ck, bit⟩, hent, hmem⟩
    have hc0 : r = 0 → carry = true := by
      intro hr0; simp only [hr0, ↓reduceIte, List.mem_singleton] at hcarry; exact hcarry
    have hckL : ck = .L → bit = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hent
      intro hL
      rcases hent with ⟨_, rfl⟩ | ⟨hM, _⟩ | ⟨hM, _⟩ | ⟨hR, _⟩ | ⟨hR, _⟩
      · rfl
      · exact absurd (hL.symm.trans hM) (by decide)
      · exact absurd (hL.symm.trans hM) (by decide)
      · exact absurd (hL.symm.trans hR) (by decide)
      · exact absurd (hL.symm.trans hR) (by decide)
    split_ifs at hmem with hskip
    · simp at hmem
    · simp only [List.mem_singleton] at hmem
      have hlast : r + 1 = N → (carry && bit) = decide (ck = .R) := by
        intro heq
        by_contra hne
        exact hskip (by simp [heq, hne])
      exact ⟨r, hr, ck, carry, bit, hc0, hckL, hlast, hmem⟩
  · rintro ⟨r, hr, ck, carry, bit, hc0, hckL, hlast, rfl⟩
    refine ⟨r, hr, carry, ?_, (ck, bit), ?_, ?_⟩
    · by_cases hr0 : r = 0
      · simp [hr0, hc0 hr0]
      · simp [hr0]
    · cases ck with
      | L => simp [hckL rfl]
      | M => cases bit <;> simp
      | R => cases bit <;> simp
    · by_cases heq : r + 1 = N
      · simp [heq, hlast heq]
      · simp [heq]

/-- Internal tiling gadget declaration `colKindOfCol`. -/
@[expose] def colKindOfCol (W c : ℕ) : ColKind :=
  if c = 0 then .L else if c + 1 = W then .R else .M

/-- Internal tiling gadget declaration `carryBit`. -/
@[expose] def carryBit (c r : ℕ) : Bool :=
  decide (c % 2 ^ r = 2 ^ r - 1)

/-- Internal tiling gadget declaration `carryBit_zero`. -/
theorem carryBit_zero (c : ℕ) : carryBit c 0 = true := by
  simp [carryBit, Nat.mod_one]

/-- Internal tiling gadget declaration `carryBit_succ`. -/
theorem carryBit_succ (c r : ℕ) :
    carryBit c (r + 1) = (carryBit c r && c.testBit r) := by
  rw [Bool.eq_iff_iff]
  simp only [carryBit, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
  have hp : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
  have ha : c % 2 ^ r < 2 ^ r := Nat.mod_lt _ hpos
  have hb : (c / 2 ^ r) % 2 = 0 ∨ (c / 2 ^ r) % 2 = 1 := by omega
  have hmod : c % 2 ^ (r + 1) = c % 2 ^ r + 2 ^ r * ((c / 2 ^ r) % 2) := by
    have h1 := Nat.div_add_mod c (2 ^ r)
    have h2 := Nat.div_add_mod (c / 2 ^ r) 2
    have h3 : c = 2 ^ (r + 1) * (c / 2 ^ r / 2) + (c % 2 ^ r + 2 ^ r * ((c / 2 ^ r) % 2)) := by
      calc c = 2 ^ r * (c / 2 ^ r) + c % 2 ^ r := h1.symm
        _ = 2 ^ r * (2 * (c / 2 ^ r / 2) + (c / 2 ^ r) % 2) + c % 2 ^ r := by rw [h2]
        _ = (2 * 2 ^ r) * (c / 2 ^ r / 2) + (c % 2 ^ r + 2 ^ r * ((c / 2 ^ r) % 2)) := by ring
        _ = 2 ^ (r + 1) * (c / 2 ^ r / 2) + (c % 2 ^ r + 2 ^ r * ((c / 2 ^ r) % 2)) := by rw [hp]
    have hlt : c % 2 ^ r + 2 ^ r * ((c / 2 ^ r) % 2) < 2 ^ (r + 1) := by
      rcases hb with h0 | h1
      · rw [h0]; omega
      · rw [h1]; omega
    conv_lhs => rw [h3]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [hmod]
  rcases hb with h0 | h1
  · rw [h0]; constructor <;> intro h <;> omega
  · rw [h1]; constructor <;> intro h <;> omega

/-- Internal tiling gadget declaration `testBit_succ_eq_xor`. -/
theorem testBit_succ_eq_xor (c r : ℕ) :
    (c + 1).testBit r = xor (c.testBit r) (carryBit c r) := by
  have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
  have hdm := Nat.div_add_mod c (2 ^ r)
  have hlt : c % 2 ^ r < 2 ^ r := Nat.mod_lt _ hpos
  have h1 : (c + 1) / 2 ^ r = c / 2 ^ r + if c % 2 ^ r = 2 ^ r - 1 then 1 else 0 := by
    by_cases hm : c % 2 ^ r = 2 ^ r - 1
    · simp only [hm, ↓reduceIte]
      have heq : c + 1 = 2 ^ r * (c / 2 ^ r + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [heq, Nat.mul_div_right _ hpos]
    · simp only [hm, ↓reduceIte, add_zero]
      have heq : c + 1 = 2 ^ r * (c / 2 ^ r) + (c % 2 ^ r + 1) := by omega
      have hrem : (c % 2 ^ r + 1) / 2 ^ r = 0 := Nat.div_eq_of_lt (by omega)
      rw [heq, Nat.mul_add_div hpos, hrem, add_zero]
  simp only [Nat.testBit_eq_decide_div_mod_eq, carryBit, h1]
  by_cases hm : c % 2 ^ r = 2 ^ r - 1
  · simp only [hm, decide_true, ↓reduceIte, Bool.xor_true]
    have hpar : (c / 2 ^ r) % 2 = 0 ∨ (c / 2 ^ r) % 2 = 1 := by omega
    rcases hpar with h0 | h1'
    · simp [Nat.add_mod, h0]
    · simp [Nat.add_mod, h1']
  · simp [hm]

/-! ### Part 3: Multi-Tape TM Folding, Step Rules, and Tile Set -/

/-- Internal tiling gadget declaration `foldPos`. -/
@[expose] def foldPos (z : ℤ) : ℕ × Bool :=
  if 0 ≤ z then (z.toNat, false) else ((-z - 1).toNat, true)

/-- Internal tiling gadget declaration `encodeCfgCol`. -/
@[expose, simps] def encodeCfgCol {k Q : ℕ} {x : List Bool} (W : ℕ)
    (cfg : Cfg k Bool (Fin Q) x) (c : ℕ) : VCell k Q where
  colKind := colKindOfCol W c
  state := cfg.state
  out := outClassOfList cfg.output
  inTag :=
    if c = 0 then .leftBlank
    else if c ≤ x.length then .inner
    else if c = x.length + 1 then .rightBlank
    else .pad
  inSym :=
    if h : 1 ≤ c ∧ c ≤ x.length then some (x[c - 1]'(by omega)) else none
  inHead := decide (cfg.inputPos.val = c)
  workSym i := (cfg.workTapes i (c : ℤ), cfg.workTapes i (-(c : ℤ) - 1))
  workHead i :=
    if cfg.workTapePos i = (c : ℤ) then .pos
    else if cfg.workTapePos i = -(c : ℤ) - 1 then .neg
    else .absent

/-- Reference horizontal signal extracted from `(hL, hR)`. -/
@[expose] def stepRef {k Q : ℕ} (q₀ : Fin Q) (hL hR : Option (HStep k Q)) : HStep k Q :=
  match hL, hR with
  | some s, _ => s
  | none, some s => s
  | none, none => ⟨q₀, .empty, none, fun _ ↦ none, false, .none, fun _ ↦ false, fun _ ↦ .none⟩

/-- Wall-presence check matching `ColKind` with `(hL, hR)`. -/
@[expose] def stepWallOk {k Q : ℕ} (ck : ColKind) (hL hR : Option (HStep k Q)) : Bool :=
  match ck with
  | .L => hL.isNone && hR.isSome
  | .M => hL.isSome && hR.isSome
  | .R => hL.isSome && hR.isNone

/-- Broadcast-agreement check between `bot`, `hL`, `hR`, and `sRef`. -/
@[expose] def stepBcastOk {k Q : ℕ} (bot : VCell k Q) (hL hR : Option (HStep k Q))
    (sRef : HStep k Q) : Bool :=
  decide (bot.state = some sRef.q) &&
  decide (bot.out = sRef.out) &&
  match hL, hR with
  | some a, some b =>
      decide (a.q = b.q) && decide (a.out = b.out) &&
      decide (a.rIn = b.rIn) && decide (a.rWork = b.rWork)
  | _, _ => true

/-- Input-head seen-bit and boundary-crossing checks for a single TM step tile. -/
@[expose] def stepInOk {k Q : ℕ} (bot : VCell k Q) (hL hR : Option (HStep k Q))
    (sRef : HStep k Q) (dirIn : SignType) : Bool :=
  let inSeenL : Bool := hL.elim false (·.inSeen)
  let inSeenR : Bool := hR.elim true (·.inSeen)
  let inCrossL : CrossMove := hL.elim .none (·.inCross)
  let inCrossR : CrossMove := hR.elim .none (·.inCross)
  let inSeenOk : Bool :=
    if bot.inHead then (!inSeenL) && inSeenR && decide (bot.inSym = sRef.rIn)
    else decide (inSeenR = inSeenL)
  let inMoveLeft : Bool :=
    bot.inHead && decide (dirIn = .neg) && decide (bot.inTag ≠ .leftBlank)
  let inMoveRight : Bool :=
    bot.inHead && decide (dirIn = .pos) && decide (bot.inTag ≠ .rightBlank)
  let inCrossOk : Bool :=
    (if inMoveLeft then decide (bot.colKind ≠ .L) && decide (inCrossL = .moveLeft)
      else decide (inCrossL ≠ .moveLeft)) &&
    (if inMoveRight then decide (bot.colKind ≠ .R) && decide (inCrossR = .moveRight)
      else decide (inCrossR ≠ .moveRight))
  inSeenOk && inCrossOk

/-- Work-tape `i` seen-bit and boundary-crossing checks for a single TM step tile. -/
@[expose] def stepWorkTapeOk {k Q : ℕ} (bot : VCell k Q) (hL hR : Option (HStep k Q))
    (sRef : HStep k Q) (dir : SignType) (i : Fin k) : Bool :=
  let wSeenL : Bool := hL.elim false (fun a ↦ a.wSeen i)
  let wSeenR : Bool := hR.elim true (fun b ↦ b.wSeen i)
  let wCrossL : WorkCross := hL.elim .none (fun a ↦ a.wCross i)
  let wCrossR : WorkCross := hR.elim .none (fun b ↦ b.wCross i)
  let seenOk : Bool := match bot.workHead i with
    | .absent => decide (wSeenR = wSeenL)
    | .pos => (!wSeenL) && wSeenR && decide ((bot.workSym i).1 = sRef.rWork i)
    | .neg => (!wSeenL) && wSeenR && decide ((bot.workSym i).2 = sRef.rWork i)
  let emitLeftPos := decide (bot.workHead i = .pos) && decide (dir = .neg) &&
    decide (bot.colKind ≠ .L)
  let emitLeftNeg := decide (bot.workHead i = .neg) && decide (dir = .pos) &&
    decide (bot.colKind ≠ .L)
  let emitRightPos := decide (bot.workHead i = .pos) && decide (dir = .pos)
  let emitRightNeg := decide (bot.workHead i = .neg) && decide (dir = .neg)
  let leftOk : Bool :=
    if emitLeftPos then decide (wCrossL = .leftPos)
    else if emitLeftNeg then decide (wCrossL = .leftNeg)
    else decide (wCrossL ≠ .leftPos) && decide (wCrossL ≠ .leftNeg)
  let rightOk : Bool :=
    if emitRightPos then decide (bot.colKind ≠ .R) && decide (wCrossR = .rightPos)
    else if emitRightNeg then decide (bot.colKind ≠ .R) && decide (wCrossR = .rightNeg)
    else decide (wCrossR ≠ .rightPos) && decide (wCrossR ≠ .rightNeg)
  seenOk && leftOk && rightOk

/-- Successor `VCell` computed by a legal TM step tile. -/
@[expose, simps] def stepNextCell {k Q : ℕ} (bot : VCell k Q) (hL hR : Option (HStep k Q))
    (sRef : HStep k Q) (act : Action k Bool (Fin Q)) : VCell k Q :=
  let inCrossL : CrossMove := hL.elim .none (·.inCross)
  let inCrossR : CrossMove := hR.elim .none (·.inCross)
  let inMoveLeft := bot.inHead && decide (act.inputTape = .neg) && decide (bot.inTag ≠ .leftBlank)
  let inMoveRight := bot.inHead && decide (act.inputTape = .pos) && decide (bot.inTag ≠ .rightBlank)
  let inStay := bot.inHead && (!inMoveLeft) && (!inMoveRight)
  { colKind := bot.colKind
    state := act.state
    out := updateOut sRef.out act.output
    inTag := bot.inTag
    inSym := bot.inSym
    inHead := inStay || decide (inCrossL = .moveRight) || decide (inCrossR = .moveLeft)
    workSym := fun i ↦
      match bot.workHead i, (act.workTapes i).1 with
      | .pos, some s => (s, (bot.workSym i).2)
      | .neg, some s => ((bot.workSym i).1, s)
      | _, _ => bot.workSym i
    workHead := fun i ↦
      let wCrossL : WorkCross := hL.elim .none (fun a ↦ a.wCross i)
      let wCrossR : WorkCross := hR.elim .none (fun b ↦ b.wCross i)
      let dir := (act.workTapes i).2
      let stayPos :=
        (decide (bot.workHead i = .pos) && decide (dir = .zero)) ||
        (decide (bot.workHead i = .neg) && decide (dir = .pos) && decide (bot.colKind = .L))
      let stayNeg :=
        (decide (bot.workHead i = .neg) && decide (dir = .zero)) ||
        (decide (bot.workHead i = .pos) && decide (dir = .neg) && decide (bot.colKind = .L))
      if stayPos || decide (wCrossL = .rightPos) || decide (wCrossR = .leftPos) then .pos
      else if stayNeg || decide (wCrossL = .rightNeg) || decide (wCrossR = .leftNeg) then .neg
      else .absent }

/-- Local legality check and successor vertical cell for one TM step tile `(bot, hL, hR)`. -/
@[expose] def stepTileOutQ {k Q : ℕ} (q₀ : Fin Q)
    (tr : Fin Q → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin Q))
    (bot : VCell k Q) (hL hR : Option (HStep k Q)) : Option (VCell k Q) :=
  let sRef := stepRef q₀ hL hR
  let act := tr sRef.q sRef.rIn sRef.rWork
  if stepWallOk bot.colKind hL hR &&
      stepBcastOk bot hL hR sRef &&
      stepInOk bot hL hR sRef act.inputTape &&
      (List.finRange k).all (fun i ↦ stepWorkTapeOk bot hL hR sRef (act.workTapes i).2 i) then
    some (stepNextCell bot hL hR sRef act)
  else none

/-- Internal tiling gadget declaration `initCellL`. -/
@[expose] def initCellL {k Q : ℕ} (q₀ : Fin Q) : VCell k Q :=
  ⟨.L, some q₀, .empty, .leftBlank, none, false, fun _ ↦ (none, none), fun _ ↦ .pos⟩

/-- Internal tiling gadget declaration `initCellInner`. -/
@[expose] def initCellInner {k Q : ℕ} (q₀ : Fin Q) (b isFirst : Bool) : VCell k Q :=
  ⟨.M, some q₀, .empty, .inner, some b, isFirst, fun _ ↦ (none, none), fun _ ↦ .absent⟩

/-- Internal tiling gadget declaration `initCellRightBlank`. -/
@[expose] def initCellRightBlank {k Q : ℕ} (q₀ : Fin Q) (isEmpty : Bool) : VCell k Q :=
  ⟨.M, some q₀, .empty, .rightBlank, none, isEmpty, fun _ ↦ (none, none), fun _ ↦ .absent⟩

/-- Internal tiling gadget declaration `initCellPad`. -/
@[expose] def initCellPad {k Q : ℕ} (q₀ : Fin Q) (ck : ColKind) : VCell k Q :=
  ⟨ck, some q₀, .empty, .pad, none, false, fun _ ↦ (none, none), fun _ ↦ .absent⟩

/-- Internal tiling gadget declaration `initRowTilesRaw`. -/
@[expose] def initRowTilesRaw (cL cInT1 cInF1 cInT0 cInF0 cRBT cRBF cPadM cPadR : ℕ)
    (x : List Bool) : List WangTile :=
  let tL : WangTile := ⟨cL, vStart .L, 0, hInit 1⟩
  let tInner : List WangTile := (List.range x.length).map fun i ↦
    let bit := x.getD i false
    let cTop := if i = 0 then (if bit then cInT1 else cInF1)
      else (if bit then cInT0 else cInF0)
    ⟨cTop, vStart .M, hInit (i + 1), hInit (i + 2)⟩
  let tRB : WangTile :=
    ⟨if x.length = 0 then cRBT else cRBF, vStart .M, hInit (x.length + 1), hInit (x.length + 2)⟩
  let tPadM : WangTile := ⟨cPadM, vStart .M, hInit (x.length + 2), hInit (x.length + 2)⟩
  let tPadR : WangTile := ⟨cPadR, vStart .R, hInit (x.length + 2), 0⟩
  [tL] ++ tInner ++ [tRB, tPadM, tPadR]

/-- Internal tiling gadget declaration `initRowTiles`. -/
@[expose] noncomputable def initRowTiles {k Q : ℕ} (q₀ : Fin Q) (x : List Bool) : List WangTile :=
  initRowTilesRaw
    (vCellColor (initCellL (k := k) q₀))
    (vCellColor (initCellInner (k := k) q₀ true true))
    (vCellColor (initCellInner (k := k) q₀ false true))
    (vCellColor (initCellInner (k := k) q₀ true false))
    (vCellColor (initCellInner (k := k) q₀ false false))
    (vCellColor (initCellRightBlank (k := k) q₀ true))
    (vCellColor (initCellRightBlank (k := k) q₀ false))
    (vCellColor (initCellPad (k := k) q₀ .M))
    (vCellColor (initCellPad (k := k) q₀ .R))
    x

/-- Internal tiling gadget declaration `stepTiles`. -/
noncomputable def stepTiles {k Q : ℕ} (q₀ : Fin Q)
    (tr : Fin Q → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin Q)) : List WangTile :=
  let allTriples := List.ofFn (fun idx : Fin (Fintype.card
      (VCell k Q × Option (HStep k Q) × Option (HStep k Q))) ↦
    (Fintype.equivFin _).symm idx)
  allTriples.filterMap fun ⟨bot, hL, hR⟩ ↦
    match stepTileOutQ q₀ tr bot hL hR with
    | none => none
    | some topV =>
      some
        { top := vCellColor topV
          bottom := vCellColor bot
          left := match hL with | none => 0 | some s => hStepColor s
          right := match hR with | none => 0 | some s => hStepColor s }

/-- Internal tiling gadget declaration `acceptTiles`. -/
noncomputable def acceptTiles (k Q : ℕ) : List WangTile :=
  let allCells := List.ofFn (fun idx : Fin (Fintype.card (VCell k Q)) ↦
    (Fintype.equivFin _).symm idx)
  allCells.filterMap fun v ↦
    if v.state = none ∧ v.out = .acc then
      some
        { top := vDone v.colKind
          bottom := vCellColor v
          left := if v.colKind = .L then 0 else hAccept
          right := if v.colKind = .R then 0 else hAccept }
    else none

/-- Internal tiling gadget declaration `finalRowTiles`. -/
@[expose] def finalRowTiles : List WangTile :=
  [ ⟨0, vDone .L, 0, hDone⟩,
    ⟨0, vDone .M, hDone, hDone⟩,
    ⟨0, vDone .R, hDone, 0⟩ ]

/-- Internal tiling gadget declaration `tmFinalTile`. -/
@[expose] def tmFinalTile : WangTile := ⟨0, vDone .R, hDone, 0⟩

/-- Internal tiling gadget declaration `constTMTiles`. -/
@[expose] noncomputable def constTMTiles {k Q : ℕ} (q₀ : Fin Q)
    (tr : Fin Q → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin Q)) : List WangTile :=
  stepTiles q₀ tr ++ acceptTiles k Q ++ finalRowTiles

/-- Internal tiling gadget declaration `tmToExpTiling`. -/
@[expose] noncomputable def tmToExpTiling {k Q : ℕ} (q₀ : Fin Q)
    (tr : Fin Q → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin Q))
    (e C₀ : ℕ) (x : List Bool) : ExpTilingInstance :=
  let N := x.length ^ e + x.length + C₀
  { n := N
    tiles := counterTiles N ++ initRowTiles (k := k) q₀ x ++ constTMTiles q₀ tr
    finalTile := tmFinalTile }

/-! ### Part 4: Discrete IVT Space Bound for Multi-Tape Turing Machines -/

/-- Internal tiling gadget declaration `natAbs_workTapePos_lt_space`. -/
theorem natAbs_workTapePos_lt_space {k : ℕ} {State : Type*}
    (tm : MultiTapeTM k Bool State) (x : List Bool)
    (p : tm.RunPath x) (hhead : p.head = tm.initCfg x)
    (r : Fin (p.length + 1)) (i : Fin k) :
    ((p r).workTapePos i).natAbs < p.spaceUsedByTape i := by
  have hivt : ∀ (m : ℕ) (hm : m ≤ p.length) (z : ℤ),
      (0 ≤ z ∧ z ≤ (p ⟨m, Nat.lt_succ_of_le hm⟩).workTapePos i) ∨
      ((p ⟨m, Nat.lt_succ_of_le hm⟩).workTapePos i ≤ z ∧ z ≤ 0) →
      z ∈ p.visitedByTapeHead i := by
    intro m
    induction m with
    | zero =>
      intro hm z hz
      have h0 : (p ⟨0, Nat.lt_succ_of_le hm⟩).workTapePos i = 0 := by
        have : p ⟨0, Nat.lt_succ_of_le hm⟩ = p.head := rfl
        rw [this, hhead]; rfl
      have hz0 : z = 0 := by omega
      rw [hz0, MultiTapeNTM.RunPath.mem_visitedByTapeHead]
      exact ⟨p ⟨0, Nat.lt_succ_of_le hm⟩, ⟨⟨0, Nat.lt_succ_of_le hm⟩, rfl⟩, h0⟩
    | succ m ih =>
      intro hm z hz
      have hstep := p.step ⟨m, by omega⟩
      have hdiff : |(p ⟨m + 1, Nat.lt_succ_of_le hm⟩).workTapePos i -
          (p ⟨m, by omega⟩).workTapePos i| ≤ 1 := by
        have hstep' : tm.Step (p ⟨m, by omega⟩) (p ⟨m + 1, Nat.lt_succ_of_le hm⟩) := hstep
        unfold MultiTapeNTM.Step at hstep'
        cases hst : (p ⟨m, by omega⟩).state with
        | none =>
          rw [hst] at hstep'
          rw [hstep', sub_self, abs_zero]
          norm_num
        | some q =>
          rw [hst] at hstep'
          rcases hstep' with ⟨act, -, heq⟩
          rw [heq]
          exact workTapePos_apply_le act (p ⟨m, by omega⟩) i
      by_cases hzeq : z = (p ⟨m + 1, Nat.lt_succ_of_le hm⟩).workTapePos i
      · rw [hzeq, MultiTapeNTM.RunPath.mem_visitedByTapeHead]
        exact ⟨p ⟨m + 1, Nat.lt_succ_of_le hm⟩, ⟨⟨m + 1, Nat.lt_succ_of_le hm⟩, rfl⟩, rfl⟩
      · refine ih (by omega) z ?_
        have habs := abs_le.mp hdiff
        omega
  set w := (p r).workTapePos i
  by_cases hw : 0 ≤ w
  · have hsub : Finset.Icc (0 : ℤ) w ⊆ p.visitedByTapeHead i := fun z hz ↦
      hivt r.val (Nat.lt_succ_iff.mp r.isLt) z (Or.inl (Finset.mem_Icc.mp hz))
    have hcard := Finset.card_le_card hsub
    rw [Int.card_Icc] at hcard
    have hto : (w + 1 - 0).toNat = w.natAbs + 1 := by omega
    rw [hto] at hcard
    unfold MultiTapeNTM.RunPath.spaceUsedByTape; omega
  · have hsub : Finset.Icc w (0 : ℤ) ⊆ p.visitedByTapeHead i := fun z hz ↦
      hivt r.val (Nat.lt_succ_iff.mp r.isLt) z (Or.inr (Finset.mem_Icc.mp hz))
    have hcard := Finset.card_le_card hsub
    rw [Int.card_Icc] at hcard
    have hto : (0 + 1 - w).toNat = w.natAbs + 1 := by omega
    rw [hto] at hcard
    unfold MultiTapeNTM.RunPath.spaceUsedByTape; omega

/-! ### Part 5: Tile Membership and Row-by-Row Simulation Lemmas -/

/-- Internal tiling gadget declaration `mem_stepTiles_iff`. -/
theorem mem_stepTiles_iff {k Q : ℕ} (q₀ : Fin Q)
    (tr : Fin Q → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin Q))
    {t : WangTile} :
    t ∈ stepTiles q₀ tr ↔
      ∃ (bot : VCell k Q) (hL hR : Option (HStep k Q)) (topV : VCell k Q),
        stepTileOutQ q₀ tr bot hL hR = some topV ∧
        t = ⟨vCellColor topV, vCellColor bot,
          match hL with | none => 0 | some s => hStepColor s,
          match hR with | none => 0 | some s => hStepColor s⟩ := by
  unfold stepTiles
  simp only [List.mem_filterMap, List.mem_ofFn]
  constructor
  · rintro ⟨⟨bot, hL, hR⟩, -, ht⟩
    cases hst : stepTileOutQ q₀ tr bot hL hR with
    | none => simp [hst] at ht
    | some topV =>
      simp only [hst, Option.some.injEq] at ht
      exact ⟨bot, hL, hR, topV, hst, ht.symm⟩
  · rintro ⟨bot, hL, hR, topV, hst, rfl⟩
    refine ⟨(bot, hL, hR), ⟨Fintype.equivFin _ (bot, hL, hR), by simp⟩, ?_⟩
    simp only [hst]
    rfl

/-- Internal tiling gadget declaration `mem_acceptTiles_iff`. -/
theorem mem_acceptTiles_iff {k Q : ℕ} {t : WangTile} :
    t ∈ acceptTiles k Q ↔
      ∃ v : VCell k Q, v.state = none ∧ v.out = .acc ∧
        t = ⟨vDone v.colKind, vCellColor v,
          if v.colKind = .L then 0 else hAccept,
          if v.colKind = .R then 0 else hAccept⟩ := by
  unfold acceptTiles
  simp only [List.mem_filterMap, List.mem_ofFn]
  constructor
  · rintro ⟨v, -, ht⟩
    by_cases hv : v.state = none ∧ v.out = .acc
    · simp only [hv, and_self, ↓reduceIte, Option.some.injEq] at ht
      exact ⟨v, hv.1, hv.2, ht.symm⟩
    · simp [hv] at ht
  · rintro ⟨v, hs, ho, rfl⟩
    refine ⟨v, ⟨Fintype.equivFin _ v, by simp⟩, ?_⟩
    simp [hs, ho]

/-- Internal tiling gadget declaration `mem_initRowTiles_iff`. -/
theorem mem_initRowTiles_iff {k Q : ℕ} (q₀ : Fin Q) (x : List Bool) {t : WangTile} :
    t ∈ initRowTiles (k := k) q₀ x ↔
      t = ⟨vCellColor (initCellL (k := k) q₀), vStart .L, 0, hInit 1⟩ ∨
      (∃ i < x.length,
        t = ⟨vCellColor (initCellInner (k := k) q₀ (x.getD i false) (decide (i = 0))),
          vStart .M, hInit (i + 1), hInit (i + 2)⟩) ∨
      t = ⟨vCellColor (initCellRightBlank (k := k) q₀ (decide (x.length = 0))),
          vStart .M, hInit (x.length + 1), hInit (x.length + 2)⟩ ∨
      t = ⟨vCellColor (initCellPad (k := k) q₀ .M),
          vStart .M, hInit (x.length + 2), hInit (x.length + 2)⟩ ∨
      t = ⟨vCellColor (initCellPad (k := k) q₀ .R),
          vStart .R, hInit (x.length + 2), 0⟩ := by
  unfold initRowTiles initRowTilesRaw
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range]
  constructor
  · intro h
    rcases h with ((rfl | ⟨i, hi, rfl⟩) | (rfl | rfl | rfl))
    · exact Or.inl rfl
    · right; left; refine ⟨i, hi, ?_⟩
      by_cases hi0 : i = 0 <;> cases hb : x.getD i false <;> simp [hi0]
    · right; right; left
      by_cases hx : x.length = 0 <;> simp [hx]
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · intro h
    rcases h with rfl | ⟨i, hi, rfl⟩ | rfl | rfl | rfl
    · left; left; rfl
    · left; right; refine ⟨i, hi, ?_⟩
      by_cases hi0 : i = 0 <;> cases hb : x.getD i false <;> simp [hi0]
    · right; left
      by_cases hx : x.length = 0 <;> simp [hx]
    · right; right; left; rfl
    · right; right; right; rfl

/-- Internal tiling gadget declaration `tile_of_bottom_zero`. -/
theorem tile_of_bottom_zero {k Q : ℕ} (q₀ : Fin Q)
    (tr : Fin Q → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin Q))
    (N : ℕ) (x : List Bool) {t : WangTile}
    (ht : t ∈ counterTiles N ++ initRowTiles (k := k) q₀ x ++ constTMTiles q₀ tr)
    (hbot : t.bottom = 0) :
    ∃ (ck : ColKind) (bit : Bool),
      0 < N ∧ (ck = .L → bit = false) ∧ (1 = N → bit = decide (ck = .R)) ∧
      t = mkCounterTile N 0 ck true bit := by
  simp only [constTMTiles, List.mem_append] at ht
  rcases ht with (hc | hi) | ((hs | ha) | hf)
  · obtain ⟨r, hr, ck, carry, bit, hc0, hckL, hlast, rfl⟩ := mem_counterTiles_iff.mp hc
    have hr0 : r = 0 := by by_contra hne; simp [mkCounterTile, hne, vCount] at hbot
    subst hr0; have hct := hc0 rfl; subst hct
    exact ⟨ck, bit, hr, hckL, by simpa using hlast, rfl⟩
  · rcases (mem_initRowTiles_iff q₀ x).mp hi with rfl | ⟨_, _, rfl⟩ | rfl | rfl | rfl <;>
      simp [vStart, colKindCode] at hbot
  · obtain ⟨_, _, _, _, _, rfl⟩ := (mem_stepTiles_iff q₀ tr).mp hs
    simp [vCellColor] at hbot
  · obtain ⟨_, _, _, rfl⟩ := mem_acceptTiles_iff.mp ha
    simp [vCellColor] at hbot
  · simp only [finalRowTiles, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> simp [vDone, colKindCode] at hbot

/-- Internal tiling gadget declaration `tile_of_bottom_vCount`. -/
theorem tile_of_bottom_vCount {k Q : ℕ} (q₀ : Fin Q)
    (tr : Fin Q → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin Q))
    (N : ℕ) (x : List Bool) {t : WangTile} {r : ℕ} {ck : ColKind} {carry : Bool}
    (ht : t ∈ counterTiles N ++ initRowTiles (k := k) q₀ x ++ constTMTiles q₀ tr)
    (hbot : t.bottom = vCount r ck carry) :
    r + 1 < N ∧ ∃ bit : Bool,
      (ck = .L → bit = false) ∧
      (r + 2 = N → (carry && bit) = decide (ck = .R)) ∧
      t = mkCounterTile N (r + 1) ck carry bit := by
  simp only [constTMTiles, List.mem_append] at ht
  rcases ht with (hc | hi) | ((hs | ha) | hf)
  · obtain ⟨r', hr', ck', carry', bit, -, hckL, hlast, rfl⟩ := mem_counterTiles_iff.mp hc
    have hrne : r' ≠ 0 := by intro h0; simp [mkCounterTile, h0, vCount] at hbot
    simp only [mkCounterTile, hrne, ↓reduceIte] at hbot
    obtain ⟨hrEq, rfl, rfl⟩ := vCount_inj hbot
    have hr'eq : r' = r + 1 := by omega
    subst hr'eq
    exact ⟨hr', bit, hckL, hlast, rfl⟩
  · rcases (mem_initRowTiles_iff q₀ x).mp hi with rfl | ⟨_, _, rfl⟩ | rfl | rfl | rfl <;>
      exact absurd hbot (vStart_ne_vCount _ _ _ _)
  · obtain ⟨_, _, _, _, _, rfl⟩ := (mem_stepTiles_iff q₀ tr).mp hs
    simp only [vCellColor, vCount] at hbot; omega
  · obtain ⟨_, _, _, rfl⟩ := mem_acceptTiles_iff.mp ha
    simp only [vCellColor, vCount] at hbot; omega
  · simp only [finalRowTiles, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact absurd hbot (vDone_ne_vCount _ _ _ _)

/-- Internal tiling gadget declaration `tile_of_bottom_vStart`. -/
theorem tile_of_bottom_vStart {k Q : ℕ} (q₀ : Fin Q)
    (tr : Fin Q → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin Q))
    (N : ℕ) (x : List Bool) {t : WangTile} {ck : ColKind}
    (ht : t ∈ counterTiles N ++ initRowTiles (k := k) q₀ x ++ constTMTiles q₀ tr)
    (hbot : t.bottom = vStart ck) :
    t ∈ initRowTiles (k := k) q₀ x := by
  simp only [constTMTiles, List.mem_append] at ht
  rcases ht with (hc | hi) | ((hs | ha) | hf)
  · obtain ⟨r', -, ck', carry', bit, -, -, -, rfl⟩ := mem_counterTiles_iff.mp hc
    by_cases hr0 : r' = 0
    · simp [mkCounterTile, hr0, vStart] at hbot
    · simp only [mkCounterTile, hr0, ↓reduceIte] at hbot
      exact absurd hbot.symm (vStart_ne_vCount _ _ _ _)
  · exact hi
  · obtain ⟨_, _, _, _, _, rfl⟩ := (mem_stepTiles_iff q₀ tr).mp hs
    simp only [vCellColor, vStart] at hbot; omega
  · obtain ⟨_, _, _, rfl⟩ := mem_acceptTiles_iff.mp ha
    simp only [vCellColor, vStart] at hbot; omega
  · simp only [finalRowTiles, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact absurd hbot.symm (vStart_ne_vDone _ _)

/-- Internal tiling gadget declaration `tile_of_bottom_vCell`. -/
theorem tile_of_bottom_vCell {k Q : ℕ} (q₀ : Fin Q)
    (tr : Fin Q → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin Q))
    (N : ℕ) (x : List Bool) {t : WangTile} {v : VCell k Q}
    (ht : t ∈ counterTiles N ++ initRowTiles (k := k) q₀ x ++ constTMTiles q₀ tr)
    (hbot : t.bottom = vCellColor v) :
    (∃ (hL hR : Option (HStep k Q)) (topV : VCell k Q),
      stepTileOutQ q₀ tr v hL hR = some topV ∧
      t = ⟨vCellColor topV, vCellColor v,
        match hL with | none => 0 | some s => hStepColor s,
        match hR with | none => 0 | some s => hStepColor s⟩) ∨
    (v.state = none ∧ v.out = .acc ∧
      t = ⟨vDone v.colKind, vCellColor v,
        if v.colKind = .L then 0 else hAccept,
        if v.colKind = .R then 0 else hAccept⟩) := by
  simp only [constTMTiles, List.mem_append] at ht
  rcases ht with (hc | hi) | ((hs | ha) | hf)
  · obtain ⟨r', -, ck', carry', bit, -, -, -, rfl⟩ := mem_counterTiles_iff.mp hc
    by_cases hr0 : r' = 0
    · simp [mkCounterTile, hr0, vCellColor] at hbot
    · simp only [mkCounterTile, hr0, ↓reduceIte, vCount, vCellColor] at hbot; omega
  · rcases (mem_initRowTiles_iff q₀ x).mp hi with rfl | ⟨_, _, rfl⟩ | rfl | rfl | rfl <;>
      (simp only [vStart, vCellColor] at hbot; omega)
  · obtain ⟨bot, hL, hR, topV, hst, rfl⟩ := (mem_stepTiles_iff q₀ tr).mp hs
    have rfl' : bot = v := vCellColor_inj hbot
    subst rfl'
    exact Or.inl ⟨hL, hR, topV, hst, rfl⟩
  · obtain ⟨v', hs', ho', rfl⟩ := mem_acceptTiles_iff.mp ha
    have rfl' : v' = v := vCellColor_inj hbot
    subst rfl'
    exact Or.inr ⟨hs', ho', rfl⟩
  · simp only [finalRowTiles, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> (simp only [vDone, vCellColor] at hbot; omega)

/-- Expected horizontal signal between column `c` and `c + 1` for a non-halted configuration. -/
@[expose, simps] def expectedHStep {k Q : ℕ} {x : List Bool}
    (tr : Fin Q → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin Q))
    (cfg : Cfg k Bool (Fin Q) x) (q : Fin Q) (c : ℕ) : HStep k Q :=
  let act := tr q cfg.inputSymbol cfg.workTapeSymbols
  { q := q
    out := outClassOfList cfg.output
    rIn := cfg.inputSymbol
    rWork := cfg.workTapeSymbols
    inSeen := decide (cfg.inputPos.val ≤ c)
    inCross :=
      if cfg.inputPos.val = c ∧ act.inputTape = .pos ∧ c ≠ x.length + 1 then .moveRight
      else if cfg.inputPos.val = c + 1 ∧ act.inputTape = .neg then .moveLeft
      else .none
    wSeen := fun i ↦ decide ((foldPos (cfg.workTapePos i)).1 ≤ c)
    wCross := fun i ↦
      let fp := foldPos (cfg.workTapePos i)
      let dir := (act.workTapes i).2
      if fp.1 = c ∧ fp.2 = false ∧ dir = .pos then .rightPos
      else if fp.1 = c ∧ fp.2 = true ∧ dir = .neg then .rightNeg
      else if fp.1 = c + 1 ∧ fp.2 = false ∧ dir = .neg then .leftPos
      else if fp.1 = c + 1 ∧ fp.2 = true ∧ dir = .pos then .leftNeg
      else .none }

/-- Internal tiling gadget declaration `inputSymbol_eq_encodeCfgCol`. -/
theorem inputSymbol_eq_encodeCfgCol {k Q : ℕ} {x : List Bool} {W : ℕ}
    (cfg : Cfg k Bool (Fin Q) x) {c : ℕ} (heq : cfg.inputPos.val = c) :
    (encodeCfgCol W cfg c).inSym = cfg.inputSymbol := by
  have hlt := cfg.inputPos.isLt
  unfold encodeCfgCol Cfg.inputSymbol
  simp only
  by_cases hc0 : c = 0
  · have hpos0 : cfg.inputPos = 0 := Fin.ext (heq.trans hc0)
    simp [hc0, hpos0]
  · by_cases hcle : c ≤ x.length
    · have hne0 : cfg.inputPos ≠ 0 := fun h ↦ hc0 (by rw [← heq, h]; rfl)
      simp [show 1 ≤ c ∧ c ≤ x.length by omega, hne0, heq, show c ≠ x.length + 1 by omega]
    · have hcR : c = x.length + 1 := by omega
      have hne0 : cfg.inputPos ≠ 0 := fun h ↦ hc0 (by rw [← heq, h]; rfl)
      have heqR : cfg.inputPos.val = x.length + 1 := heq.trans hcR
      simp [show ¬(1 ≤ c ∧ c ≤ x.length) by omega, hne0, heqR]

/-! ### Public API Lemmas for Folding, Column Kinds, and Step Legality Predicates -/

/-- Column `0` has kind `.L`. -/
theorem colKindOfCol_zero (W : ℕ) : colKindOfCol W 0 = .L := rfl

/-- Rightmost non-zero column `c + 1 = W` has kind `.R`. -/
theorem colKindOfCol_right {W c : ℕ} (h0 : c ≠ 0) (hR : c + 1 = W) :
    colKindOfCol W c = .R := by
  simp [colKindOfCol, h0, hR]

/-- Strictly interior columns have kind `.M`. -/
theorem colKindOfCol_mid {W c : ℕ} (h0 : c ≠ 0) (hR : c + 1 ≠ W) :
    colKindOfCol W c = .M := by
  simp [colKindOfCol, h0, hR]

/-- Characterization of left-wall columns via `colKindOfCol`. -/
theorem colKindOfCol_eq_L_iff {W c : ℕ} : colKindOfCol W c = .L ↔ c = 0 := by
  unfold colKindOfCol; split_ifs <;> simp_all

/-- Characterization of right-wall columns via `colKindOfCol` when `W ≥ 2`. -/
theorem colKindOfCol_eq_R_iff {W c : ℕ} (hW : 2 ≤ W) :
    colKindOfCol W c = .R ↔ c + 1 = W := by
  unfold colKindOfCol; split_ifs <;> simp_all; omega

/-- Folding a non-negative work-tape coordinate `z ≥ 0`. -/
theorem foldPos_of_nonneg {z : ℤ} (h : 0 ≤ z) : foldPos z = (z.toNat, false) := by
  simp [foldPos, h]

/-- Folding a negative work-tape coordinate `z < 0`. -/
theorem foldPos_of_neg {z : ℤ} (h : z < 0) : foldPos z = ((-z - 1).toNat, true) := by
  simp [foldPos, not_le.mpr h]

/-- Characterization of positive-side folded tape coordinates. -/
theorem foldPos_eq_pos_iff (z : ℤ) (c : ℕ) : z = (c : ℤ) ↔ foldPos z = (c, false) := by
  unfold foldPos; split_ifs with h
  · constructor
    · intro heq; simp [heq]
    · intro heq; simp only [Prod.mk.injEq, and_true] at heq; omega
  · simp only [Prod.mk.injEq, Bool.true_eq_false, and_false, iff_false]; omega

/-- Characterization of negative-side folded tape coordinates. -/
theorem foldPos_eq_neg_iff (z : ℤ) (c : ℕ) : z = -(c : ℤ) - 1 ↔ foldPos z = (c, true) := by
  unfold foldPos; split_ifs with h
  · simp only [Prod.mk.injEq, Bool.false_eq_true, and_false, iff_false]; omega
  · constructor
    · intro heq; simp only [Prod.mk.injEq, and_true]; omega
    · intro heq; simp only [Prod.mk.injEq, and_true] at heq; omega

/-- Folded column index stays strictly below `W` whenever `-W ≤ z < W`. -/
theorem foldPos_fst_lt {z : ℤ} {W : ℕ} (h : -(W : ℤ) ≤ z ∧ z < (W : ℤ)) :
    (foldPos z).1 < W := by
  unfold foldPos; split_ifs <;> omega

/-- `stepRef` prefers the left horizontal signal when present. -/
@[simp] theorem stepRef_some {k Q : ℕ} (q₀ : Fin Q) (s : HStep k Q) (hR : Option (HStep k Q)) :
    stepRef q₀ (some s) hR = s := rfl

/-- `stepRef` falls back to the right horizontal signal when the left is absent. -/
@[simp] theorem stepRef_none_some {k Q : ℕ} (q₀ : Fin Q) (s : HStep k Q) :
    stepRef q₀ none (some s) = s := rfl

/-- Wall check on a left-border column `.L`. -/
@[simp] theorem stepWallOk_L {k Q : ℕ} (hL hR : Option (HStep k Q)) :
    stepWallOk .L hL hR = (hL.isNone && hR.isSome) := rfl

/-- Wall check on an interior column `.M`. -/
@[simp] theorem stepWallOk_M {k Q : ℕ} (hL hR : Option (HStep k Q)) :
    stepWallOk .M hL hR = (hL.isSome && hR.isSome) := rfl

/-- Wall check on a right-border column `.R`. -/
@[simp] theorem stepWallOk_R {k Q : ℕ} (hL hR : Option (HStep k Q)) :
    stepWallOk .R hL hR = (hL.isSome && hR.isNone) := rfl

/-- Semantic characterization of `stepBcastOk`. -/
theorem stepBcastOk_eq_true_iff {k Q : ℕ} (bot : VCell k Q) (hL hR : Option (HStep k Q))
    (sRef : HStep k Q) :
    stepBcastOk bot hL hR sRef = true ↔
      bot.state = some sRef.q ∧
      bot.out = sRef.out ∧
      (∀ a b, hL = some a → hR = some b →
        a.q = b.q ∧ a.out = b.out ∧ a.rIn = b.rIn ∧ a.rWork = b.rWork) := by
  cases bot
  unfold stepBcastOk
  cases hL <;> cases hR <;>
    simp [Bool.and_eq_true, and_assoc]

/-- Semantic characterization of `stepInOk` into seen-bit and left/right crossing checks. -/
theorem stepInOk_eq_true_iff {k Q : ℕ} (bot : VCell k Q) (hL hR : Option (HStep k Q))
    (sRef : HStep k Q) (dirIn : SignType) :
    stepInOk bot hL hR sRef dirIn = true ↔
      (let inSeenL := hL.elim false (·.inSeen)
       let inSeenR := hR.elim true (·.inSeen)
       (if bot.inHead then (!inSeenL) && inSeenR && decide (bot.inSym = sRef.rIn)
         else decide (inSeenR = inSeenL)) = true) ∧
      (let inCrossL := hL.elim CrossMove.none (·.inCross)
       let inMoveLeft := bot.inHead && decide (dirIn = .neg) && decide (bot.inTag ≠ .leftBlank)
       (if inMoveLeft then decide (bot.colKind ≠ .L) && decide (inCrossL = .moveLeft)
         else decide (inCrossL ≠ .moveLeft)) = true) ∧
      (let inCrossR := hR.elim CrossMove.none (·.inCross)
       let inMoveRight := bot.inHead && decide (dirIn = .pos) && decide (bot.inTag ≠ .rightBlank)
       (if inMoveRight then decide (bot.colKind ≠ .R) && decide (inCrossR = .moveRight)
         else decide (inCrossR ≠ .moveRight)) = true) := by
  unfold stepInOk
  simp only [Bool.and_eq_true, and_assoc]

/-- Semantic characterization of `stepWorkTapeOk` into seen-bit and left/right crossing checks. -/
theorem stepWorkTapeOk_eq_true_iff {k Q : ℕ} (bot : VCell k Q) (hL hR : Option (HStep k Q))
    (sRef : HStep k Q) (dir : SignType) (i : Fin k) :
    stepWorkTapeOk bot hL hR sRef dir i = true ↔
      (let wSeenL := hL.elim false (fun a ↦ a.wSeen i)
       let wSeenR := hR.elim true (fun b ↦ b.wSeen i)
       (match bot.workHead i with
        | .absent => decide (wSeenR = wSeenL)
        | .pos => (!wSeenL) && wSeenR && decide ((bot.workSym i).1 = sRef.rWork i)
        | .neg => (!wSeenL) && wSeenR && decide ((bot.workSym i).2 = sRef.rWork i)) = true) ∧
      (let wCrossL := hL.elim WorkCross.none (fun a ↦ a.wCross i)
       let emitLeftPos := decide (bot.workHead i = .pos) && decide (dir = .neg) &&
         decide (bot.colKind ≠ .L)
       let emitLeftNeg := decide (bot.workHead i = .neg) && decide (dir = .pos) &&
         decide (bot.colKind ≠ .L)
       (if emitLeftPos then decide (wCrossL = .leftPos)
        else if emitLeftNeg then decide (wCrossL = .leftNeg)
        else decide (wCrossL ≠ .leftPos) && decide (wCrossL ≠ .leftNeg)) = true) ∧
      (let wCrossR := hR.elim WorkCross.none (fun b ↦ b.wCross i)
       let emitRightPos := decide (bot.workHead i = .pos) && decide (dir = .pos)
       let emitRightNeg := decide (bot.workHead i = .neg) && decide (dir = .neg)
       (if emitRightPos then decide (bot.colKind ≠ .R) && decide (wCrossR = .rightPos)
        else if emitRightNeg then decide (bot.colKind ≠ .R) && decide (wCrossR = .rightNeg)
        else decide (wCrossR ≠ .rightPos) && decide (wCrossR ≠ .rightNeg)) = true) := by
  unfold stepWorkTapeOk
  simp only [Bool.and_eq_true, and_assoc]

/-- Characterization of when `stepTileOutQ` accepts a tile triple and yields `some topV`. -/
theorem stepTileOutQ_eq_some_iff {k Q : ℕ} (q₀ : Fin Q)
    (tr : Fin Q → Option Bool → (Fin k → Option Bool) → Action k Bool (Fin Q))
    (bot : VCell k Q) (hL hR : Option (HStep k Q)) (topV : VCell k Q) :
    stepTileOutQ q₀ tr bot hL hR = some topV ↔
      let sRef := stepRef q₀ hL hR
      let act := tr sRef.q sRef.rIn sRef.rWork
      stepWallOk bot.colKind hL hR = true ∧
      stepBcastOk bot hL hR sRef = true ∧
      stepInOk bot hL hR sRef act.inputTape = true ∧
      (∀ i : Fin k, stepWorkTapeOk bot hL hR sRef (act.workTapes i).2 i = true) ∧
      stepNextCell bot hL hR sRef act = topV := by
  unfold stepTileOutQ
  dsimp only
  split_ifs with hg
  · simp only [Bool.and_eq_true, List.all_eq_true, Option.some.injEq] at hg ⊢
    exact ⟨fun h ↦ ⟨hg.1.1.1, hg.1.1.2, hg.1.2, fun i ↦ hg.2 i (List.mem_finRange i), h⟩,
      fun h ↦ h.2.2.2.2⟩
  · simp only [false_iff]
    intro ⟨h1, h2, h3, h4, _⟩
    exact hg (by
      simp only [Bool.and_eq_true, List.all_eq_true]
      exact ⟨⟨⟨h1, h2⟩, h3⟩, fun i _ ↦ h4 i⟩)

end Papers.arxiv_2510_19315.ExpTilingTM
