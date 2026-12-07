module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Leib, Till Heller, Raphael Kühn,
   "Computing an optimal single machine schedule with sequence dependent setup times using
   shortest path computations", arXiv:2507.20611 (v2), https://arxiv.org/abs/2507.20611v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20611.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Foundations.Data.Rat.Basic
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Computable Rational Scheduling Solver and Polynomial-Time Primitives

This module defines the computable rational-temperature two-color scheduling solver
`solveTwoColorRat` (`ℚ × Bool` inputs, no `noncomputable`, no `Classical.choose`) via layered
dynamic programming (`dpBestExitWB`) and proves polynomial-time Turing machine computability
for its rational arithmetic, sorting, border-orientation, and selection primitives.

## Main declarations

- `toRealJob`, `ratAbs`, `totalTempChangeRat`, `totalColorChangeRat`, `sortByTempAscRat`
- `orientFirstBlockRat`, `orientLastBlockRat`, `pickCheaperOpt`
- `initBlackRow`, `initBlackTable`, `initWhiteTable`
- `stepBlackRow`, `stepBlackTable`, `stepWhiteRow`, `stepWhiteTable`
- `collectLayerExit`, `DPState`, `dpLayerStep`, `dpBestExitWB`
- `oneChangeCandidatesRat`, `solveTwoColorRat`

## Source correspondence

- `algorithm.tex` (lines 44–46, Corollary 4.1): `solveTwoColorRat` and its DP building blocks.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2507_20611

open List Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Computable Rational Solver Definitions -/

/-- Lift a rational-temperature job `ℚ × Bool` to `Job Bool := ℝ × Bool`. -/
def toRealJob (q : ℚ × Bool) : Job Bool := ((q.1 : ℝ), q.2)

/-- Rational absolute value. -/
def ratAbs (q : ℚ) : ℚ := if decide (q < 0) then -q else q

/-- Computable rational total process temperature change along a schedule. -/
def totalTempChangeRat (S : List (ℚ × Bool)) : ℚ :=
  ((S.zip S.tail).map fun p ↦ ratAbs (p.2.1 - p.1.1)).foldl (· + ·) 0

/-- Computable rational total color change count along a schedule. -/
def totalColorChangeRat (S : List (ℚ × Bool)) : ℕ :=
  (S.zip S.tail).countP fun p ↦ p.1.2 != p.2.2

/-- Stable merge-sort of rational jobs by nondecreasing process temperature. -/
def sortByTempAscRat (xs : List (ℚ × Bool)) : List (ℚ × Bool) :=
  xs.mergeSort fun a b ↦ decide (a.1 ≤ b.1)

/-- Computable optimal border orientation of an increasingly sorted first block `B₁` relative to
entering job `next`. -/
def orientFirstBlockRat (B₁ : List (ℚ × Bool)) (next : ℚ × Bool) : List (ℚ × Bool) :=
  let tmax := (B₁.reverse.headD next).1
  let tmin := (B₁.headD next).1
  if decide (ratAbs (next.1 - tmax) ≤ ratAbs (next.1 - tmin)) then B₁ else B₁.reverse

/-- Computable optimal border orientation of an increasingly sorted final block `B_last` relative
to departing job `prev`. -/
def orientLastBlockRat (B_last : List (ℚ × Bool)) (prev : ℚ × Bool) : List (ℚ × Bool) :=
  let tmin := (B_last.headD prev).1
  let tmax := (B_last.reverse.headD prev).1
  if decide (ratAbs (tmin - prev.1) ≤ ratAbs (tmax - prev.1)) then B_last else B_last.reverse

/-- Choose the non-empty option with smaller `totalTempChangeRat`. -/
def pickCheaperOpt (a b : Option (List (ℚ × Bool))) : Option (List (ℚ × Bool)) :=
  a.elim b fun sa ↦ b.elim (some sa) fun sb ↦
    if decide (totalTempChangeRat sa ≤ totalTempChangeRat sb) then some sa else some sb

/-- Initial layer-0 black-card row `i` for `initBlackTable`. -/
def initBlackRow (W B : List (ℚ × Bool)) (i : ℕ) : List (Option (List (ℚ × Bool))) :=
  if B.isEmpty then []
  else
    let b0 := B.headD (0, true)
    let initCand := orientFirstBlockRat (W.take (i + 1)) b0 ++ [b0]
    (B.tail.foldl (fun (acc : List (ℚ × Bool) × List (Option (List (ℚ × Bool)))) b ↦
      let nxt := acc.1 ++ [b]
      (nxt, some nxt :: acc.2)) (initCand, [some initCand])).2.reverse

/-- Initial layer-0 black-card DP table indexed by `(i, j)`. -/
def initBlackTable (W B : List (ℚ × Bool)) : List (List (Option (List (ℚ × Bool)))) :=
  (List.range W.length).map (initBlackRow W B)

/-- Initial layer-0 white-card DP table indexed by `(i, j)`. -/
def initWhiteTable (W B : List (ℚ × Bool)) : List (List (Option (List (ℚ × Bool)))) :=
  if W.isEmpty then []
  else
    let w0 := W.headD (0, false)
    let row0 : List (Option (List (ℚ × Bool))) :=
      (List.range B.length).map fun j ↦
        some (orientFirstBlockRat (B.take (j + 1)) w0 ++ [w0])
    (W.tail.foldl (fun (acc : List (Option (List (ℚ × Bool))) ×
        List (List (Option (List (ℚ × Bool))))) w ↦
      let newRow := acc.1.map fun o ↦ o.map fun s ↦ s ++ [w]
      (newRow, newRow :: acc.2)) (row0, [row0])).2.reverse

/-- Advance one row from `prevW` to the next black-card layer. -/
def stepBlackRow (B : List (ℚ × Bool)) (prevRow : List (Option (List (ℚ × Bool)))) :
    List (Option (List (ℚ × Bool))) :=
  if B.isEmpty then []
  else
    ((B.tail.zip prevRow).foldl (fun (acc : Option (List (ℚ × Bool)) ×
        List (Option (List (ℚ × Bool)))) p ↦
      let candW := p.2.map fun s ↦ s ++ [p.1]
      let candB := acc.1.map fun s ↦ s ++ [p.1]
      let nxt := pickCheaperOpt candW candB
      (nxt, nxt :: acc.2)) (none, [none])).2.reverse

/-- Advance the black-card DP table from `prevW` to the next layer. -/
def stepBlackTable (B : List (ℚ × Bool))
    (prevW : List (List (Option (List (ℚ × Bool))))) :
    List (List (Option (List (ℚ × Bool)))) :=
  prevW.map (stepBlackRow B)

/-- Advance one row from `prevB` and `curWRow` in `stepWhiteTable`. -/
def stepWhiteRow (w : ℚ × Bool)
    (prevBRow curWRow : List (Option (List (ℚ × Bool)))) :
    List (Option (List (ℚ × Bool))) :=
  (prevBRow.zip curWRow).map fun p ↦
    pickCheaperOpt (p.1.map fun s ↦ s ++ [w]) (p.2.map fun s ↦ s ++ [w])

/-- Advance the white-card DP table from `prevB` to the next layer. -/
def stepWhiteTable (W B : List (ℚ × Bool))
    (prevB : List (List (Option (List (ℚ × Bool))))) :
    List (List (Option (List (ℚ × Bool)))) :=
  if W.isEmpty then []
  else
    let row0 : List (Option (List (ℚ × Bool))) := List.replicate B.length none
    ((W.tail.zip prevB).foldl (fun (acc : List (Option (List (ℚ × Bool))) ×
        List (List (Option (List (ℚ × Bool))))) p ↦
      let newRow := stepWhiteRow p.1 p.2 acc.1
      (newRow, newRow :: acc.2)) (row0, [row0])).2.reverse

/-- Collect the cheapest complete exit schedule from a layer's `(curW, curB)` tables. -/
def collectLayerExit (W B : List (ℚ × Bool))
    (curW curB : List (List (Option (List (ℚ × Bool))))) :
    Option (List (ℚ × Bool)) :=
  if W.isEmpty || B.isEmpty then none
  else
    let wLast := W.reverse.headD (0, false)
    let bLast := B.reverse.headD (0, true)
    let fromW : List (Option (List (ℚ × Bool))) :=
      (curW.reverse.headD []).zipIdx.map fun p ↦
        if decide (p.2 + 1 < B.length) then
          p.1.map fun s ↦ s ++ orientLastBlockRat (B.drop (p.2 + 1)) wLast
        else none
    let fromB : List (Option (List (ℚ × Bool))) :=
      curB.zipIdx.map fun p ↦
        if decide (p.2 + 1 < W.length) then
          (p.1.reverse.headD none).map fun s ↦
            s ++ orientLastBlockRat (W.drop (p.2 + 1)) bLast
        else none
    (fromW ++ fromB).foldl pickCheaperOpt none

/-- State type for the layered DP: `(curW, curB, bestExit)`. -/
abbrev DPState :=
  List (List (Option (List (ℚ × Bool)))) ×
  List (List (Option (List (ℚ × Bool)))) ×
  Option (List (ℚ × Bool))

/-- One layer transition of the DP state `(curW, curB, bestExit)`. -/
def dpLayerStep (par : List (ℚ × Bool) × List (ℚ × Bool)) (st : DPState) : DPState :=
  let W := par.1
  let B := par.2
  let best' := pickCheaperOpt st.2.2 (collectLayerExit W B st.1 st.2.1)
  (stepWhiteTable W B st.2.1, stepBlackTable B st.1, best')

/-- Run `kEff - 1` layer transitions of the DP on sorted white and black chains `W, B`. -/
def dpBestExitWB (W B : List (ℚ × Bool)) (kEff : ℕ) : Option (List (ℚ × Bool)) :=
  let initSt : DPState := (initWhiteTable W B, initBlackTable W B, none)
  ((dpLayerStep (W, B))^[kEff - 1] initSt).2.2

/-- The `8` one-color-change (including `0`-change `W ++ B`) candidate schedules for sorted
chains `W, B`. -/
def oneChangeCandidatesRat (W B : List (ℚ × Bool)) : List (List (ℚ × Bool)) :=
  [ W ++ B, W ++ B.reverse, W.reverse ++ B, W.reverse ++ B.reverse,
    B ++ W, B ++ W.reverse, B.reverse ++ W, B.reverse ++ W.reverse ]

/-- **Computable polynomial-time two-color scheduling algorithm** on rational jobs `ℚ × Bool`
and changeover budget `kHat : ℕ`, with clamped effective budget `kEff = min kHat jobs.length`. -/
def solveTwoColorRat (jobs : List (ℚ × Bool)) (kHat : ℕ) : List (ℚ × Bool) :=
  let kEff := min kHat jobs.length
  let W := sortByTempAscRat (jobs.filter fun p ↦ !p.2)
  let B := sortByTempAscRat (jobs.filter fun p ↦ p.2)
  let cands := oneChangeCandidatesRat W B ++
    (dpBestExitWB W B kEff).elim [] (fun s ↦ [s])
  let opt := cands.foldl (fun acc S ↦
    if decide (totalColorChangeRat S ≤ kEff) then pickCheaperOpt acc (some S) else acc) none
  opt.getD (W ++ B)

lemma toRealJob_def (q : ℚ × Bool) : toRealJob q = ((q.1 : ℝ), q.2) := by rfl

lemma ratAbs_def (q : ℚ) : ratAbs q = if decide (q < 0) then -q else q := by rfl

lemma totalTempChangeRat_def (S : List (ℚ × Bool)) :
    totalTempChangeRat S = ((S.zip S.tail).map fun p ↦ ratAbs (p.2.1 - p.1.1)).foldl (· + ·) 0 := by
  rfl

lemma totalColorChangeRat_def (S : List (ℚ × Bool)) :
    totalColorChangeRat S = (S.zip S.tail).countP fun p ↦ p.1.2 != p.2.2 := by rfl

lemma sortByTempAscRat_def (xs : List (ℚ × Bool)) :
    sortByTempAscRat xs = xs.mergeSort fun a b ↦ decide (a.1 ≤ b.1) := by rfl

lemma orientFirstBlockRat_def (B₁ : List (ℚ × Bool)) (next : ℚ × Bool) :
    orientFirstBlockRat B₁ next =
      let tmax := (B₁.reverse.headD next).1
      let tmin := (B₁.headD next).1
      if decide (ratAbs (next.1 - tmax) ≤ ratAbs (next.1 - tmin)) then B₁ else B₁.reverse := by
  rfl

lemma orientLastBlockRat_def (B_last : List (ℚ × Bool)) (prev : ℚ × Bool) :
    orientLastBlockRat B_last prev =
      let tmin := (B_last.headD prev).1
      let tmax := (B_last.reverse.headD prev).1
      if decide (ratAbs (tmin - prev.1) ≤ ratAbs (tmax - prev.1)) then B_last
      else B_last.reverse := by
  rfl

lemma pickCheaperOpt_def (a b : Option (List (ℚ × Bool))) :
    pickCheaperOpt a b =
      a.elim b fun sa ↦ b.elim (some sa) fun sb ↦
        if decide (totalTempChangeRat sa ≤ totalTempChangeRat sb) then some sa else some sb := by
  rfl

lemma pickCheaperOpt_eq_left_or_right (a b : Option (List (ℚ × Bool))) :
    pickCheaperOpt a b = a ∨ pickCheaperOpt a b = b := by
  cases a <;> cases b <;>
    simp only [pickCheaperOpt_def, Option.elim_none, Option.elim_some]
  · trivial
  · simp
  · simp
  · split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

lemma initBlackRow_def (W B : List (ℚ × Bool)) (i : ℕ) :
    initBlackRow W B i =
      if B.isEmpty then []
      else
        let b0 := B.headD (0, true)
        let initCand := orientFirstBlockRat (W.take (i + 1)) b0 ++ [b0]
        (B.tail.foldl (fun (acc : List (ℚ × Bool) × List (Option (List (ℚ × Bool)))) b ↦
          let nxt := acc.1 ++ [b]
          (nxt, some nxt :: acc.2)) (initCand, [some initCand])).2.reverse := by
  rfl

lemma initBlackTable_def (W B : List (ℚ × Bool)) :
    initBlackTable W B = (List.range W.length).map (initBlackRow W B) := by rfl

lemma initWhiteTable_def (W B : List (ℚ × Bool)) :
    initWhiteTable W B =
      if W.isEmpty then []
      else
        let w0 := W.headD (0, false)
        let row0 : List (Option (List (ℚ × Bool))) :=
          (List.range B.length).map fun j ↦
            some (orientFirstBlockRat (B.take (j + 1)) w0 ++ [w0])
        (W.tail.foldl (fun (acc : List (Option (List (ℚ × Bool))) ×
            List (List (Option (List (ℚ × Bool))))) w ↦
          let newRow := acc.1.map fun o ↦ o.map fun s ↦ s ++ [w]
          (newRow, newRow :: acc.2)) (row0, [row0])).2.reverse := by
  rfl

lemma stepBlackRow_def (B : List (ℚ × Bool)) (prevRow : List (Option (List (ℚ × Bool)))) :
    stepBlackRow B prevRow =
      if B.isEmpty then []
      else
        ((B.tail.zip prevRow).foldl (fun (acc : Option (List (ℚ × Bool)) ×
            List (Option (List (ℚ × Bool)))) p ↦
          let candW := p.2.map fun s ↦ s ++ [p.1]
          let candB := acc.1.map fun s ↦ s ++ [p.1]
          let nxt := pickCheaperOpt candW candB
          (nxt, nxt :: acc.2)) (none, [none])).2.reverse := by
  rfl

lemma stepBlackTable_def (B : List (ℚ × Bool))
    (prevW : List (List (Option (List (ℚ × Bool))))) :
    stepBlackTable B prevW = prevW.map (stepBlackRow B) := by rfl

lemma stepWhiteRow_def (w : ℚ × Bool)
    (prevBRow curWRow : List (Option (List (ℚ × Bool)))) :
    stepWhiteRow w prevBRow curWRow =
      (prevBRow.zip curWRow).map fun p ↦
        pickCheaperOpt (p.1.map fun s ↦ s ++ [w]) (p.2.map fun s ↦ s ++ [w]) := by
  rfl

lemma stepWhiteTable_def (W B : List (ℚ × Bool))
    (prevB : List (List (Option (List (ℚ × Bool))))) :
    stepWhiteTable W B prevB =
      if W.isEmpty then []
      else
        let row0 : List (Option (List (ℚ × Bool))) := List.replicate B.length none
        ((W.tail.zip prevB).foldl (fun (acc : List (Option (List (ℚ × Bool))) ×
            List (List (Option (List (ℚ × Bool))))) p ↦
          let newRow := stepWhiteRow p.1 p.2 acc.1
          (newRow, newRow :: acc.2)) (row0, [row0])).2.reverse := by
  rfl

lemma collectLayerExit_def (W B : List (ℚ × Bool))
    (curW curB : List (List (Option (List (ℚ × Bool))))) :
    collectLayerExit W B curW curB =
      if W.isEmpty || B.isEmpty then none
      else
        let wLast := W.reverse.headD (0, false)
        let bLast := B.reverse.headD (0, true)
        let fromW : List (Option (List (ℚ × Bool))) :=
          (curW.reverse.headD []).zipIdx.map fun p ↦
            if decide (p.2 + 1 < B.length) then
              p.1.map fun s ↦ s ++ orientLastBlockRat (B.drop (p.2 + 1)) wLast
            else none
        let fromB : List (Option (List (ℚ × Bool))) :=
          curB.zipIdx.map fun p ↦
            if decide (p.2 + 1 < W.length) then
              (p.1.reverse.headD none).map fun s ↦
                s ++ orientLastBlockRat (W.drop (p.2 + 1)) bLast
            else none
        (fromW ++ fromB).foldl pickCheaperOpt none := by
  rfl

lemma dpLayerStep_def (par : List (ℚ × Bool) × List (ℚ × Bool)) (st : DPState) :
    dpLayerStep par st =
      let W := par.1
      let B := par.2
      let best' := pickCheaperOpt st.2.2 (collectLayerExit W B st.1 st.2.1)
      (stepWhiteTable W B st.2.1, stepBlackTable B st.1, best') := by
  rfl

lemma dpBestExitWB_def (W B : List (ℚ × Bool)) (kEff : ℕ) :
    dpBestExitWB W B kEff =
      let initSt : DPState := (initWhiteTable W B, initBlackTable W B, none)
      ((dpLayerStep (W, B))^[kEff - 1] initSt).2.2 := by
  rfl

lemma oneChangeCandidatesRat_def (W B : List (ℚ × Bool)) :
    oneChangeCandidatesRat W B =
      [ W ++ B, W ++ B.reverse, W.reverse ++ B, W.reverse ++ B.reverse,
        B ++ W, B ++ W.reverse, B.reverse ++ W, B.reverse ++ W.reverse ] := by
  rfl

lemma solveTwoColorRat_def (jobs : List (ℚ × Bool)) (kHat : ℕ) :
    solveTwoColorRat jobs kHat =
      let kEff := min kHat jobs.length
      let W := sortByTempAscRat (jobs.filter fun p ↦ !p.2)
      let B := sortByTempAscRat (jobs.filter fun p ↦ p.2)
      let cands := oneChangeCandidatesRat W B ++
        (dpBestExitWB W B kEff).elim [] (fun s ↦ [s])
      let opt := cands.foldl (fun acc S ↦
        if decide (totalColorChangeRat S ≤ kEff) then pickCheaperOpt acc (some S) else acc) none
      opt.getD (W ++ B) := by
  rfl

/-! ### Encoding Size Bounds and Primitive Polynomial-Time Certificates -/

private abbrev encJobRat : (ℚ × Bool) ↪ List Bool := encPair encRat encBool
private abbrev encCandRat : List (ℚ × Bool) ↪ List Bool := encList encJobRat
private abbrev encOptCand : Option (List (ℚ × Bool)) ↪ List Bool := encOption encCandRat
private abbrev encRow : List (Option (List (ℚ × Bool))) ↪ List Bool := encList encOptCand
private abbrev encTable : List (List (Option (List (ℚ × Bool)))) ↪ List Bool := encList encRow

private lemma rat_den_add_dvd (a b : ℚ) : (a + b).den ∣ a.den * b.den := by
  rw [Rat.add_def']
  exact_mod_cast Rat.den_dvd (a.num * ↑b.den + b.num * ↑a.den) (↑a.den * ↑b.den)

private lemma nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [Nat.pow_succ]; omega

private lemma nat_size_le_of_le_two_pow {n k : ℕ} (h : n ≤ 2 ^ k) : n.size ≤ k + 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [Nat.size_le]
    exact lt_of_le_of_lt h (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self k))

private lemma length_encList_sublist_sum_le {α : Type*} (enc : α ↪ List Bool) :
    ∀ l : List α, (l.map fun a ↦ (enc a).length).sum ≤ (encList enc l).length
  | [] => by simp
  | a :: rest => by
    have ih := length_encList_sublist_sum_le enc rest
    simp only [encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons]
    omega

private lemma prod_den_le_two_pow_encList (l : List ℚ) :
    (l.map Rat.den).prod ≤ 2 ^ (encList encRat l).length := by
  have h1 : ∀ xs : List ℚ, (xs.map Rat.den).prod ≤ 2 ^ (xs.map fun q ↦ (encRat q).length).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.pow_add]
      exact Nat.mul_le_mul (den_lt_two_pow_length_encRat a).le ih
  exact (h1 l).trans (Nat.pow_le_pow_right Nat.zero_lt_two (length_encList_sublist_sum_le encRat l))

private lemma sum_natAbs_num_le_two_pow_encList (l : List ℚ) :
    (l.map fun q ↦ q.num.natAbs).sum ≤ 2 ^ (2 * (encList encRat l).length) := by
  set L := (encList encRat l).length
  have heach : ∀ q ∈ l, q.num.natAbs ≤ 2 ^ L := by
    intro q hq
    exact (natAbs_num_lt_two_pow_length_encRat q).le.trans
      (Nat.pow_le_pow_right Nat.zero_lt_two (length_le_encList_of_mem encRat hq))
  have hsum : ∀ xs : List ℚ, (∀ q ∈ xs, q.num.natAbs ≤ 2 ^ L) →
      (xs.map fun q ↦ q.num.natAbs).sum ≤ xs.length * 2 ^ L := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have ha : a.num.natAbs ≤ 2 ^ L := hxs a mem_cons_self
      have hrest := ih (fun q hq ↦ hxs q (mem_cons_of_mem a hq))
      omega
  have hsum_l : (l.map fun q ↦ q.num.natAbs).sum ≤ l.length * 2 ^ L := hsum l heach
  have hlen : l.length ≤ 2 ^ L :=
    (length_le_length_encList encRat l).trans (nat_le_two_pow L)
  calc
    (l.map fun q ↦ q.num.natAbs).sum
      ≤ l.length * 2 ^ L := hsum_l
    _ ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul_right _ hlen
    _ = 2 ^ (2 * L) := by rw [← Nat.pow_add, two_mul]

private lemma rat_abs_eq_natAbs_div_den (q : ℚ) :
    |q| = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
  have hnum : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
  calc
    |q| = |(q.num : ℚ) / (q.den : ℚ)| := by rw [hnum]
    _ = |(q.num : ℚ)| / |(q.den : ℚ)| := abs_div _ _
    _ = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
      rw [show |(q.den : ℚ)| = (q.den : ℚ) from abs_of_nonneg (Nat.cast_nonneg q.den)]
      congr 1
      calc
        |(q.num : ℚ)| = ((|q.num| : ℤ) : ℚ) := by norm_cast
        _ = (q.num.natAbs : ℚ) := by rw [Int.abs_eq_natAbs, Int.cast_natCast]

private lemma rat_abs_le_natAbs_num (q : ℚ) : |q| ≤ (q.num.natAbs : ℚ) := by
  rw [rat_abs_eq_natAbs_div_den]
  have hden : (1 : ℚ) ≤ q.den := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero q.den_nz)
  exact div_le_self (Nat.cast_nonneg _) hden

private lemma map_natAbs_sum_cast (l : List ℚ) :
    (((l.map fun q ↦ q.num.natAbs).sum : ℕ) : ℚ) =
      (l.map fun q ↦ (q.num.natAbs : ℚ)).sum := by
  simp only [Nat.cast_list_sum, List.map_map, Function.comp_def]

private lemma list_rat_sum_polyTime :
    ComputableInPolyTime (fun l : List ℚ ↦ l.foldl (· + ·) 0) (encList encRat) encRat := by
  let inv : List ℚ → List ℚ → ℚ → Prop := fun l consumed state ↦
    state.den ∣ (consumed.map Rat.den).prod ∧
    |state| ≤ (consumed.map fun q ↦ (q.num.natAbs : ℚ)).sum
  have hres := ComputableInPolyTime.foldl_spec
    (list := fun l : List ℚ ↦ l) (init := fun _ : List ℚ ↦ (0 : ℚ)) (step := (· + ·))
    (encIn := encList encRat) (encA := encRat) (encB := encRat) (encL := encList encRat)
    id' (const 0) rat_add inv
    (fun _ ↦ by simp [inv])
    (fun _ consumed state v _ ⟨hden, habs⟩ ↦ by
      refine ⟨?_, ?_⟩
      · simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
          List.prod_cons, List.prod_nil, mul_one]
        exact dvd_trans (rat_den_add_dvd state v) (Nat.mul_dvd_mul_right hden v.den)
      · calc
          |state + v| ≤ |state| + |v| := abs_add_le state v
          _ ≤ (consumed.map fun q ↦ (q.num.natAbs : ℚ)).sum + (v.num.natAbs : ℚ) :=
              add_le_add habs (rat_abs_le_natAbs_num v)
          _ = ((consumed ++ [v]).map fun q ↦ (q.num.natAbs : ℚ)).sum := by
              simp [List.map_append, List.sum_append])
    (size := fun l ↦ 7 * (encList encRat l).length + 6)
    (by
      refine PolyBounded.mono (v := fun l ↦ 7 * (encList encRat l).length + 6)
        ((PolyBounded.const 7 |>.mul PolyBounded.self).add (PolyBounded.const 6)) (fun _ ↦ le_rfl))
    (fun l consumed state hpref ⟨hden, habs⟩ ↦ by
      obtain ⟨rest, hsplit⟩ := hpref
      have hden_dvd : (consumed.map Rat.den).prod ∣ (l.map Rat.den).prod := by
        rw [← hsplit, List.map_append, List.prod_append]
        exact dvd_mul_right _ _
      have hl_den_pos : 0 < (l.map Rat.den).prod :=
        List.prod_pos (fun d hd ↦ by
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp hd
          exact Nat.pos_of_ne_zero q.den_nz)
      have hden_le_l : state.den ≤ (l.map Rat.den).prod :=
        Nat.le_of_dvd hl_den_pos (dvd_trans hden hden_dvd)
      have hsum_le_l : (consumed.map fun q ↦ q.num.natAbs).sum ≤
          (l.map fun q ↦ q.num.natAbs).sum := by
        rw [← hsplit, List.map_append, List.sum_append]
        exact Nat.le_add_right _ _
      have hnum_le_q : (state.num.natAbs : ℚ) ≤
          (((l.map fun q ↦ q.num.natAbs).sum : ℕ) : ℚ) * (((l.map Rat.den).prod : ℕ) : ℚ) := by
        have hmul : (state.num.natAbs : ℚ) = |state| * (state.den : ℚ) := by
          have hden0 : (state.den : ℚ) ≠ 0 := by exact_mod_cast state.den_nz
          rw [rat_abs_eq_natAbs_div_den, div_mul_cancel₀ _ hden0]
        rw [hmul]
        have hsum_cast : (consumed.map fun q ↦ (q.num.natAbs : ℚ)).sum ≤
            (((l.map fun q ↦ q.num.natAbs).sum : ℕ) : ℚ) := by
          rw [← map_natAbs_sum_cast consumed]
          exact (Nat.cast_le (α := ℚ)).mpr hsum_le_l
        have hden_cast : (state.den : ℚ) ≤ (((l.map Rat.den).prod : ℕ) : ℚ) :=
          (Nat.cast_le (α := ℚ)).mpr hden_le_l
        exact mul_le_mul (habs.trans hsum_cast) hden_cast
          (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hnum_le : state.num.natAbs ≤
          (l.map fun q ↦ q.num.natAbs).sum * (l.map Rat.den).prod := by
        rw [← Nat.cast_mul] at hnum_le_q
        exact (Nat.cast_le (α := ℚ)).mp hnum_le_q
      have hden_pow : state.den ≤ 2 ^ (encList encRat l).length :=
        hden_le_l.trans (prod_den_le_two_pow_encList l)
      have hnum_pow : state.num.natAbs ≤ 2 ^ (3 * (encList encRat l).length) := by
        calc
          state.num.natAbs
            ≤ (l.map fun q ↦ q.num.natAbs).sum * (l.map Rat.den).prod := hnum_le
          _ ≤ 2 ^ (2 * (encList encRat l).length) * 2 ^ (encList encRat l).length :=
              Nat.mul_le_mul (sum_natAbs_num_le_two_pow_encList l)
                (prod_den_le_two_pow_encList l)
          _ = 2 ^ (3 * (encList encRat l).length) := by
              rw [← Nat.pow_add]; congr 1; omega
      have hsize_den : state.den.size ≤ (encList encRat l).length + 1 :=
        nat_size_le_of_le_two_pow hden_pow
      have hsize_num : state.num.natAbs.size ≤ 3 * (encList encRat l).length + 1 :=
        nat_size_le_of_le_two_pow hnum_pow
      rw [length_encRat]
      omega)
  exact hres.1

@[fun_prop]
lemma ratAbs_polyTime : ComputableInPolyTime ratAbs encRat encRat := by
  unfold ratAbs
  fun_prop

@[fun_prop]
lemma totalTempChangeRat_polyTime :
    ComputableInPolyTime totalTempChangeRat
      (encList (encPair encRat encBool)) encRat := by
  unfold totalTempChangeRat
  have hpairs : ComputableInPolyTime (fun S : List (ℚ × Bool) ↦ S.zip S.tail)
      encCandRat (encList (encPair encJobRat encJobRat)) :=
    (ComputableInPolyTime.zip encJobRat encJobRat).comp (id'.prod (listTail encJobRat))
  have hmap : ComputableInPolyTime
      (fun S : List (ℚ × Bool) ↦ (S.zip S.tail).map fun p ↦ ratAbs (p.2.1 - p.1.1))
      encCandRat (encList encRat) := by
    refine mapWithInput hpairs ?_
    have hsub : ComputableInPolyTime
        (fun p : List (ℚ × Bool) × ((ℚ × Bool) × (ℚ × Bool)) ↦ p.2.2.1 - p.2.1.1)
        (encPair encCandRat (encPair encJobRat encJobRat)) encRat := by
      fun_prop
    exact ratAbs_polyTime.comp hsub
  exact list_rat_sum_polyTime.comp hmap

@[fun_prop]
lemma totalColorChangeRat_polyTime :
    ComputableInPolyTime totalColorChangeRat
      (encList (encPair encRat encBool)) encUnary := by
  unfold totalColorChangeRat
  have hpairs : ComputableInPolyTime (fun S : List (ℚ × Bool) ↦ S.zip S.tail)
      encCandRat (encList (encPair encJobRat encJobRat)) :=
    (ComputableInPolyTime.zip encJobRat encJobRat).comp (id'.prod (listTail encJobRat))
  refine countPWithInput hpairs ?_
  fun_prop

@[fun_prop]
lemma sortByTempAscRat_polyTime :
    ComputableInPolyTime sortByTempAscRat
      (encList (encPair encRat encBool)) (encList (encPair encRat encBool)) := by
  unfold sortByTempAscRat
  refine mergeSortWithInput (r := fun (_ : List (ℚ × Bool)) (a b : ℚ × Bool) ↦ a.1 ≤ b.1) id' ?_
    (fun _ _ _ _ hab hbc ↦ le_trans hab hbc)
    (fun _ a b ↦ le_total a.1 b.1)
  fun_prop

@[fun_prop]
lemma orientFirstBlockRat_polyTime :
    ComputableInPolyTime (fun p : List (ℚ × Bool) × (ℚ × Bool) ↦ orientFirstBlockRat p.1 p.2)
      (encPair (encList (encPair encRat encBool)) (encPair encRat encBool))
      (encList (encPair encRat encBool)) := by
  unfold orientFirstBlockRat
  fun_prop

@[fun_prop]
lemma orientLastBlockRat_polyTime :
    ComputableInPolyTime (fun p : List (ℚ × Bool) × (ℚ × Bool) ↦ orientLastBlockRat p.1 p.2)
      (encPair (encList (encPair encRat encBool)) (encPair encRat encBool))
      (encList (encPair encRat encBool)) := by
  unfold orientLastBlockRat
  fun_prop

@[fun_prop]
lemma pickCheaperOpt_polyTime :
    ComputableInPolyTime (fun p : Option (List (ℚ × Bool)) × Option (List (ℚ × Bool)) ↦
      pickCheaperOpt p.1 p.2)
      (encPair (encOption (encList (encPair encRat encBool)))
        (encOption (encList (encPair encRat encBool))))
      (encOption (encList (encPair encRat encBool))) := by
  unfold pickCheaperOpt
  refine optionElimWithInput (fst encOptCand encOptCand) (snd encOptCand encOptCand) ?_
  refine optionElimWithInput
    ((snd encOptCand encOptCand).comp (fst (encPair encOptCand encOptCand) encCandRat))
    (optionSome encCandRat |>.comp (snd (encPair encOptCand encOptCand) encCandRat)) ?_
  fun_prop

lemma foldl_pickCheaperOpt_mem_or_eq :
    ∀ (xs : List (Option (List (ℚ × Bool)))) (init : Option (List (ℚ × Bool))),
      xs.foldl pickCheaperOpt init = init ∨
      ∃ o ∈ xs, xs.foldl pickCheaperOpt init = o
  | [], init => Or.inl rfl
  | a :: rest, init => by
    simp only [List.foldl_cons]
    rcases foldl_pickCheaperOpt_mem_or_eq rest (pickCheaperOpt init a) with h | ⟨o, ho, h⟩
    · have hp : pickCheaperOpt init a = init ∨ pickCheaperOpt init a = a := by
        cases init <;> cases a <;>
          simp only [pickCheaperOpt, Option.elim_none, Option.elim_some]
        · trivial
        · simp
        · simp
        · split_ifs
          · exact Or.inl rfl
          · exact Or.inr rfl
      rcases hp with heq | heq
      · exact Or.inl (h.trans heq)
      · exact Or.inr ⟨a, mem_cons_self, h.trans heq⟩
    · exact Or.inr ⟨o, mem_cons_of_mem a ho, h⟩

@[fun_prop]
lemma foldl_pickCheaperOpt_polyTime :
    ComputableInPolyTime
      (fun l : List (Option (List (ℚ × Bool))) ↦ l.foldl pickCheaperOpt none)
      (encList (encOption (encList (encPair encRat encBool))))
      (encOption (encList (encPair encRat encBool))) := by
  let inv : List (Option (List (ℚ × Bool))) → List (Option (List (ℚ × Bool))) →
      Option (List (ℚ × Bool)) → Prop := fun l _ state ↦
    state = none ∨ state ∈ l
  have hfold := ComputableInPolyTime.foldl_spec
    (encIn := encRow) (encA := encOptCand) (encB := encOptCand) (encL := encRow)
    (list := fun l ↦ l) (init := fun _ ↦ none) (step := pickCheaperOpt)
    id' (const none) pickCheaperOpt_polyTime inv
    (fun _ ↦ Or.inl rfl)
    (fun l _ state v hpref hinv ↦ by
      have hv_mem : v ∈ l := hpref.mem (by simp)
      cases state with
      | none =>
        cases v with
        | none => left; simp [pickCheaperOpt]
        | some s => right; simpa [pickCheaperOpt] using hv_mem
      | some sa =>
        cases v with
        | none => simpa [pickCheaperOpt] using hinv
        | some sb =>
          simp only [pickCheaperOpt, Option.elim_some]
          split_ifs
          · exact hinv
          · right; exact hv_mem)
    (size := fun l ↦ 1 + (encRow l).length)
    (PolyBounded.const 1 |>.add PolyBounded.self)
    (fun l _ state _ hinv ↦ by
      rcases hinv with rfl | hmem
      · simp
      · exact (length_le_encList_of_mem encOptCand hmem).trans (Nat.le_add_left _ _))
  exact hfold.1

lemma length_encCand_sublist_le {s l : List (ℚ × Bool)} (h : s.Sublist l) :
    (encList (encPair encRat encBool) s).length ≤
      (encList (encPair encRat encBool) l).length :=
  length_encList_sublist encJobRat h

lemma length_encCand_perm_eq {s₁ s₂ : List (ℚ × Bool)} (h : s₁.Perm s₂) :
    (encList (encPair encRat encBool) s₁).length =
      (encList (encPair encRat encBool) s₂).length := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [encList_cons, ih]
  | swap x y l => simp [encList_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma length_encCand_orientFirst (B₁ : List (ℚ × Bool)) (next : ℚ × Bool) :
    (encList (encPair encRat encBool) (orientFirstBlockRat B₁ next)).length =
      (encList (encPair encRat encBool) B₁).length := by
  dsimp only [orientFirstBlockRat]
  split_ifs
  · rfl
  · exact length_encCand_perm_eq (List.reverse_perm B₁)

lemma length_encCand_orientLast (B_last : List (ℚ × Bool)) (prev : ℚ × Bool) :
    (encList (encPair encRat encBool) (orientLastBlockRat B_last prev)).length =
      (encList (encPair encRat encBool) B_last).length := by
  dsimp only [orientLastBlockRat]
  split_ifs
  · rfl
  · exact length_encCand_perm_eq (List.reverse_perm B_last)

lemma length_encOptCand_mem_row {o : Option (List (ℚ × Bool))}
    {row : List (Option (List (ℚ × Bool)))} (ho : o ∈ row) :
    (encOption (encList (encPair encRat encBool)) o).length ≤
      (encList (encOption (encList (encPair encRat encBool))) row).length :=
  length_le_encList_of_mem encOptCand ho

lemma length_encRow_mem_table {row : List (Option (List (ℚ × Bool)))}
    {T : List (List (Option (List (ℚ × Bool))))} (hr : row ∈ T) :
    (encList (encOption (encList (encPair encRat encBool))) row).length ≤
      (encList (encList (encOption (encList (encPair encRat encBool)))) T).length :=
  length_le_encList_of_mem encRow hr

lemma encCand_head_cons_sublist_length {x : ℚ × Bool} {xs ys : List (ℚ × Bool)}
    (hpref : xs <+: ys) :
    (encList (encPair encRat encBool) (x :: xs)).length ≤
      (encList (encPair encRat encBool) (x :: ys)).length := by
  obtain ⟨rest, rfl⟩ := hpref
  simp [encList_cons, encList_append]

attribute [nolint defsWithUnderscore]
  toRealJob
  ratAbs
  totalTempChangeRat
  totalColorChangeRat
  sortByTempAscRat
  orientFirstBlockRat
  orientLastBlockRat
  pickCheaperOpt
  initBlackRow
  initBlackTable
  initWhiteTable
  stepBlackRow
  stepBlackTable
  stepWhiteRow
  stepWhiteTable
  collectLayerExit
  DPState
  dpLayerStep
  dpBestExitWB
  oneChangeCandidatesRat
  solveTwoColorRat

end Papers.arxiv_2507_20611
