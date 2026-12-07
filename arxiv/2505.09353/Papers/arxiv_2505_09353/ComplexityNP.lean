module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Keerthan, B Srivathsan, R Venkatesh,
   Sagar Verma, "Deterministic Suffix-reading Automata", arXiv:2505.09353,
   https://arxiv.org/abs/2505.09353. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09353.TrackingDFA
public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# DSA Minimization Decision Problem and NP Membership (Section 7)

This module defines the DSA Minimization decision problem from Section 7 (Theorem `thm:np-complete`)
of Keerthan, Srivathsan, Venkatesh, and Verma, *"Deterministic Suffix-reading Automata"*
(`arXiv:2505.09353`), and proves that it belongs to `Cslib.Complexity.NP`:

- `DSAMinInstance`: concrete complete DFA `(M, k)` with alphabet `Fin numAlpha`, states
  `Fin numStates` (`numStates = max 1 table.length`), start state, acceptance table, transition
  table, and binary target size bound `k`.
- `encDSAMinInstance`: canonical binary/framed encoding `DSAMinInstance ↪ List Bool` (with binary
  target `k`, so large targets do not inflate the input length).
- `DSAMinInstance.toDFA`: the complete Mathlib `DFA (Fin inst.numAlpha) (Fin inst.numStates)`.
- `DSAMinimization`: the decision problem `{ inst | ∃ (Q : Type) [Fintype Q] (A : DSA _ Q),
  A.language = inst.toDFA.accepts ∧ A.totalSize ≤ inst.k }`.
- `DSAMinimization_mem_NP`: `DSAMinimization ∈ Cslib.Complexity.NP encDSAMinInstance`, proved via
  `Cslib.Complexity.mem_NP_of_check` using the large-`k` shortcut (`k ≥ completeDFATotalSize M`),
  explicit tracking-DFA construction, and product-automaton reachability.
-/

public section

namespace Papers.arxiv_2505_09353

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-! ### Concrete Instance Type, Encoding, and Decision Problem -/

/-- A concrete instance `(M, k)` of the **DSA Minimization** decision problem (Section 7,
Theorem `thm:np-complete`). The complete DFA `M` has `numStates := max 1 table.length` states
(`Fin numStates`), alphabet `Fin numAlpha`, start state `start` (clamped to `0` if out of range),
acceptance bitvector `accept`, and explicit transition table `table` (`table[q][a]` clamped to `0`
if out of range). Target size bound `k` is encoded in binary. -/
@[ext]
public structure DSAMinInstance where
  /-- Alphabet size `|Σ|`. -/
  numAlpha : ℕ
  /-- Initial state index. -/
  start : ℕ
  /-- Acceptance indicator list (`accept.getD q false`). -/
  accept : List Bool
  /-- Explicit transition table (`(table.getD q []).getD a 0`). -/
  table : List (List ℕ)
  /-- Target total DSA size bound `k` (encoded in binary). -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Number of states of the DFA in `inst`, always at least `1`. -/
public def DSAMinInstance.numStates (inst : DSAMinInstance) : ℕ :=
  max 1 inst.table.length

public theorem DSAMinInstance.numStates_eq (inst : DSAMinInstance) :
    inst.numStates = max 1 inst.table.length := by rfl

public theorem DSAMinInstance.numStates_pos (inst : DSAMinInstance) : 0 < inst.numStates :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 inst.table.length)

/-- Clamped initial state index in `{0, …, numStates - 1}`. -/
public def DSAMinInstance.startClamped (inst : DSAMinInstance) : ℕ :=
  if inst.start < inst.numStates then inst.start else 0

public theorem DSAMinInstance.startClamped_eq (inst : DSAMinInstance) :
    inst.startClamped = if inst.start < inst.numStates then inst.start else 0 := by rfl

/-- Clamped transition target in `{0, …, numStates - 1}`. -/
public def DSAMinInstance.stepClamped (inst : DSAMinInstance) (q a : ℕ) : ℕ :=
  let r := (inst.table.getD q []).getD a 0
  if r < inst.numStates then r else 0

public theorem DSAMinInstance.stepClamped_eq (inst : DSAMinInstance) (q a : ℕ) :
    inst.stepClamped q a =
      let r := (inst.table.getD q []).getD a 0
      if r < inst.numStates then r else 0 := by rfl

public theorem DSAMinInstance.startClamped_lt (inst : DSAMinInstance) :
    inst.startClamped < inst.numStates := by
  dsimp only [startClamped]
  split_ifs with h
  · exact h
  · exact inst.numStates_pos

public theorem DSAMinInstance.stepClamped_lt (inst : DSAMinInstance) (q a : ℕ) :
    inst.stepClamped q a < inst.numStates := by
  dsimp only [stepClamped]
  split_ifs with h
  · exact h
  · exact inst.numStates_pos

/-- The complete Mathlib `DFA` represented by `inst`. -/
public def DSAMinInstance.toDFA (inst : DSAMinInstance) :
    DFA (Fin inst.numAlpha) (Fin inst.numStates) where
  start := ⟨inst.startClamped, inst.startClamped_lt⟩
  accept := { q | inst.accept.getD q.val false = true }
  step q a := ⟨inst.stepClamped q.val a.val, inst.stepClamped_lt q.val a.val⟩

public theorem DSAMinInstance.toDFA_start (inst : DSAMinInstance) :
    inst.toDFA.start = ⟨inst.startClamped, inst.startClamped_lt⟩ := by
  rfl

public theorem DSAMinInstance.toDFA_step (inst : DSAMinInstance) (q : Fin inst.numStates)
    (a : Fin inst.numAlpha) :
    inst.toDFA.step q a = ⟨inst.stepClamped q.val a.val, inst.stepClamped_lt q.val a.val⟩ := by
  rfl

public theorem DSAMinInstance.mem_toDFA_accept (inst : DSAMinInstance) {q : Fin inst.numStates} :
    q ∈ inst.toDFA.accept ↔ inst.accept.getD q.val false = true :=
  Iff.rfl

private abbrev DSAMinTuple := ((ℕ × ℕ) × (List Bool × List (List ℕ))) × ℕ

private def toDSAMinTuple (x : DSAMinInstance) : DSAMinTuple :=
  (((x.numAlpha, x.start), (x.accept, x.table)), x.k)

private def encDSAMinTuple : DSAMinTuple ↪ List Bool :=
  encPair (encPair (encPair encUnary encUnary)
    (encPair encBits (encList (encList encUnary)))) encNat

/-- Canonical polynomial-size encoding of `DSAMinInstance`: unary alphabet/state dimensions and
transition table entries, raw acceptance bits, and binary target bound `k`. -/
public def encDSAMinInstance : DSAMinInstance ↪ List Bool where
  toFun x := encDSAMinTuple (toDSAMinTuple x)
  inj' x y h := by
    have h1 := encDSAMinTuple.injective h
    dsimp only [toDSAMinTuple] at h1
    cases x; cases y
    simp only [Prod.mk.injEq] at h1
    rcases h1 with ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, rfl⟩
    rfl

/-- **DSA Minimization decision problem** (Section 7, Theorem `thm:np-complete`): given a complete
DFA `M` and integer `k`, decide whether there exists a finite DSA `A` language equivalent to `M`
with `A.totalSize ≤ k`. -/
public def DSAMinimization : Set DSAMinInstance :=
  { inst | ∃ (Q : Type) (_ : Fintype Q) (A : DSA (Fin inst.numAlpha) Q),
      A.language = inst.toDFA.accepts ∧ A.totalSize ≤ inst.k }

public theorem mem_DSAMinimization_iff {inst : DSAMinInstance} :
    inst ∈ DSAMinimization ↔
      ∃ (Q : Type) (_ : Fintype Q) (A : DSA (Fin inst.numAlpha) Q),
        A.language = inst.toDFA.accepts ∧ A.totalSize ≤ inst.k :=
  Iff.rfl

/-! ### Polynomial-Time Accessors and Constructors for `DSAMinInstance` -/

private theorem computableInPolyTime_toDSAMinTuple :
    ComputableInPolyTime toDSAMinTuple encDSAMinInstance encDSAMinTuple :=
  ComputableInPolyTime.of_eq fun _ => rfl

public theorem computableInPolyTime_DSAMinInstance_mk {γ : Type} {encIn : γ ↪ List Bool}
    {numAlpha start : γ → ℕ} {accept : γ → List Bool} {table : γ → List (List ℕ)} {k : γ → ℕ}
    (ha : ComputableInPolyTime numAlpha encIn encUnary)
    (hs : ComputableInPolyTime start encIn encUnary)
    (hacc : ComputableInPolyTime accept encIn encBits)
    (htab : ComputableInPolyTime table encIn (encList (encList encUnary)))
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime
      (fun x => DSAMinInstance.mk (numAlpha x) (start x) (accept x) (table x) (k x))
      encIn encDSAMinInstance := by
  have h : ComputableInPolyTime
      (fun x => (((numAlpha x, start x), (accept x, table x)), k x)) encIn encDSAMinTuple :=
    (((ha.prod hs).prod (hacc.prod htab)).prod hk)
  exact h.of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computableInPolyTime_numAlpha :
    ComputableInPolyTime DSAMinInstance.numAlpha encDSAMinInstance encUnary :=
  ((fst _ _).comp ((fst _ _).comp (fst _ _))).comp computableInPolyTime_toDSAMinTuple

@[local fun_prop]
private theorem computableInPolyTime_start :
    ComputableInPolyTime DSAMinInstance.start encDSAMinInstance encUnary :=
  ((snd _ _).comp ((fst _ _).comp (fst _ _))).comp computableInPolyTime_toDSAMinTuple

@[local fun_prop]
private theorem computableInPolyTime_accept :
    ComputableInPolyTime DSAMinInstance.accept encDSAMinInstance encBits :=
  ((fst _ _).comp ((snd _ _).comp (fst _ _))).comp computableInPolyTime_toDSAMinTuple

@[local fun_prop]
private theorem computableInPolyTime_table :
    ComputableInPolyTime DSAMinInstance.table encDSAMinInstance (encList (encList encUnary)) :=
  ((snd _ _).comp ((snd _ _).comp (fst _ _))).comp computableInPolyTime_toDSAMinTuple

@[local fun_prop]
private theorem computableInPolyTime_k :
    ComputableInPolyTime DSAMinInstance.k encDSAMinInstance encNat :=
  (snd _ _).comp computableInPolyTime_toDSAMinTuple

@[local fun_prop]
private theorem computableInPolyTime_numStates :
    ComputableInPolyTime DSAMinInstance.numStates encDSAMinInstance encUnary := by
  unfold DSAMinInstance.numStates
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_startClamped :
    ComputableInPolyTime DSAMinInstance.startClamped encDSAMinInstance encUnary := by
  have h : DSAMinInstance.startClamped = fun inst =>
      if decide (inst.start < inst.numStates) then inst.start else 0 := by
    funext inst; simp [DSAMinInstance.startClamped]
  rw [h]; fun_prop

@[local fun_prop]
private theorem computableInPolyTime_stepClamped :
    ComputableInPolyTime
      (fun p : (DSAMinInstance × ℕ) × ℕ => p.1.1.stepClamped p.1.2 p.2)
      (encPair (encPair encDSAMinInstance encUnary) encUnary) encUnary := by
  have h : (fun p : (DSAMinInstance × ℕ) × ℕ => p.1.1.stepClamped p.1.2 p.2) =
      fun p =>
        if decide ((p.1.1.table.getD p.1.2 []).getD p.2 0 < p.1.1.numStates) then
          (p.1.1.table.getD p.1.2 []).getD p.2 0
        else 0 := by
    funext p; simp [DSAMinInstance.stepClamped]
  rw [h]; fun_prop

/-! ### Executable Witness Type, Tracking DFA, and Equivalence Checker -/

/-- Concrete raw DSA witness: `((nA, initA), (accA, transA))` where transitions are
`((src, label), dst)` with all natural numbers encoded in unary. -/
private abbrev RawTrans := (ℕ × List ℕ) × ℕ
private abbrev RawDSAWitness := (ℕ × ℕ) × (List Bool × List RawTrans)
private abbrev RawTrackState := Bool × (ℕ × List ℕ)
private abbrev RawProdState := ℕ × RawTrackState

private def encRawTrans : RawTrans ↪ List Bool :=
  encPair (encPair encUnary (encList encUnary)) encUnary

private def encRawDSAWitness : RawDSAWitness ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair encBits (encList encRawTrans))

private def encRawTrackState : RawTrackState ↪ List Bool :=
  encPair encBool (encPair encUnary (encList encUnary))

private def encRawProdState : RawProdState ↪ List Bool :=
  encPair encUnary encRawTrackState

private def decoderRawDSAWitness : Decoder encRawDSAWitness :=
  Decoder.pair (Decoder.pair Decoder.unary Decoder.unary)
    (Decoder.pair Decoder.bits
      (Decoder.list (Decoder.pair (Decoder.pair Decoder.unary (Decoder.list Decoder.unary))
        Decoder.unary)))

/-- Executable suffix test on `List ℕ`. -/
private def isSuffixBool (u v : List ℕ) : Bool :=
  decide (u.length ≤ v.length) && decide (v.drop (v.length - u.length) = u)

private theorem isSuffixBool_eq_true_iff (u v : List ℕ) :
    isSuffixBool u v = true ↔ u <:+ v := by
  simp only [isSuffixBool, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hle, hdrop⟩
    refine ⟨v.take (v.length - u.length), ?_⟩
    calc v.take (v.length - u.length) ++ u
        = v.take (v.length - u.length) ++ v.drop (v.length - u.length) := by rw [hdrop]
      _ = v := List.take_append_drop _ _
  · rintro ⟨p, rfl⟩
    have hlen : (p ++ u).length - u.length = p.length := by rw [List.length_append]; omega
    refine ⟨by rw [List.length_append]; omega, ?_⟩
    rw [hlen, List.drop_left]

@[local fun_prop]
private theorem computableInPolyTime_isSuffixBool :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => isSuffixBool p.1 p.2)
      (encPair (encList encUnary) (encList encUnary)) encBool := by
  unfold isSuffixBool
  fun_prop

/-- All proper prefixes of outgoing transition labels from state `q`, including `[]`. -/
private def rawProperPrefixes (transA : List RawTrans) (q : ℕ) : List (List ℕ) :=
  [] :: (transA.filter fun t => decide (t.1.1 = q)).flatMap fun t =>
    (List.range (t.1.2.length - 1)).map fun i => t.1.2.take (i + 1)

@[local fun_prop]
private theorem computableInPolyTime_rawProperPrefixes :
    ComputableInPolyTime (fun p : List RawTrans × ℕ => rawProperPrefixes p.1 p.2)
      (encPair (encList encRawTrans) encUnary) (encList (encList encUnary)) := by
  unfold rawProperPrefixes encRawTrans
  fun_prop

/-- Raw list of all tracking-DFA states before deduplication. -/
private def rawTrackStates (nA : ℕ) (transA : List RawTrans) : List RawTrackState :=
  (List.range nA).flatMap fun q =>
    (true, (q, [])) :: (rawProperPrefixes transA q).map fun β => (false, (q, β))

/-- Deduplicated list of all tracking-DFA states. -/
private def trackStates (nA : ℕ) (transA : List RawTrans) : List RawTrackState :=
  let raw := rawTrackStates nA transA
  selectDistinct raw (List.replicate raw.length true)

@[local fun_prop]
private theorem computableInPolyTime_rawTrackStates :
    ComputableInPolyTime (fun p : ℕ × List RawTrans => rawTrackStates p.1 p.2)
      (encPair encUnary (encList encRawTrans)) (encList encRawTrackState) := by
  unfold rawTrackStates encRawTrackState
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_trackStates :
    ComputableInPolyTime (fun p : ℕ × List RawTrans => trackStates p.1 p.2)
      (encPair encUnary (encList encRawTrans)) (encList encRawTrackState) := by
  unfold trackStates
  fun_prop

/-- One step of the executable tracking DFA. -/
private def rawTrackStep (transA : List RawTrans) (s : RawTrackState) (a : ℕ) : RawTrackState :=
  let q := s.2.1
  let w := s.2.2 ++ [a]
  let outMatches := transA.filter fun t => decide (t.1.1 = q) && isSuffixBool t.1.2 w
  let bestOut := outMatches.find? fun t =>
    outMatches.all fun t' => decide (t'.1.2.length ≤ t.1.2.length)
  if bestOut.isSome then
    (true, ((bestOut.getD ((0, []), 0)).2, []))
  else
    let prefMatches := (rawProperPrefixes transA q).filter fun β => isSuffixBool β w
    let bestPref := (prefMatches.find? fun β =>
      prefMatches.all fun β' => decide (β'.length ≤ β.length)).getD []
    (false, (q, bestPref))

@[local fun_prop]
private theorem computableInPolyTime_rawTrackStep :
    ComputableInPolyTime (fun p : (List RawTrans × RawTrackState) × ℕ =>
      rawTrackStep p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encRawTrans) encRawTrackState) encUnary) encRawTrackState := by
  unfold rawTrackStep encRawTrans encRawTrackState
  have h1 : ComputableInPolyTime
      (fun p : (List RawTrans × RawTrackState) × ℕ =>
        p.1.1.filter fun t =>
          decide (t.1.1 = p.1.2.2.1) && isSuffixBool t.1.2 (p.1.2.2.2 ++ [p.2]))
      (encPair (encPair (encList encRawTrans) encRawTrackState) encUnary)
      (encList encRawTrans) := by
    unfold encRawTrans encRawTrackState
    fun_prop
  have hbestOut : ComputableInPolyTime
      (fun p : (List RawTrans × RawTrackState) × ℕ =>
        let outM := p.1.1.filter fun t =>
          decide (t.1.1 = p.1.2.2.1) && isSuffixBool t.1.2 (p.1.2.2.2 ++ [p.2])
        outM.find? fun t => outM.all fun t' => decide (t'.1.2.length ≤ t.1.2.length))
      (encPair (encPair (encList encRawTrans) encRawTrackState) encUnary)
      (encOption encRawTrans) := by
    have haux : ComputableInPolyTime
        (fun outM : List RawTrans =>
          outM.find? fun t => outM.all fun t' => decide (t'.1.2.length ≤ t.1.2.length))
        (encList encRawTrans) (encOption encRawTrans) := by
      unfold encRawTrans
      fun_prop
    exact haux.comp h1
  have hprefM : ComputableInPolyTime
      (fun p : (List RawTrans × RawTrackState) × ℕ =>
        (rawProperPrefixes p.1.1 p.1.2.2.1).filter fun β =>
          isSuffixBool β (p.1.2.2.2 ++ [p.2]))
      (encPair (encPair (encList encRawTrans) encRawTrackState) encUnary)
      (encList (encList encUnary)) := by
    unfold encRawTrackState
    fun_prop
  have hbestPref : ComputableInPolyTime
      (fun p : (List RawTrans × RawTrackState) × ℕ =>
        let pm := (rawProperPrefixes p.1.1 p.1.2.2.1).filter fun β =>
          isSuffixBool β (p.1.2.2.2 ++ [p.2])
        (pm.find? fun β => pm.all fun β' => decide (β'.length ≤ β.length)).getD [])
      (encPair (encPair (encList encRawTrans) encRawTrackState) encUnary) (encList encUnary) := by
    have haux : ComputableInPolyTime
        (fun pm : List (List ℕ) =>
          (pm.find? fun β => pm.all fun β' => decide (β'.length ≤ β.length)).getD [])
        (encList (encList encUnary)) (encList encUnary) := by
      fun_prop
    exact haux.comp hprefM
  have hthen : ComputableInPolyTime
      (fun p : (List RawTrans × RawTrackState) × ℕ =>
        let outM := p.1.1.filter fun t =>
          decide (t.1.1 = p.1.2.2.1) && isSuffixBool t.1.2 (p.1.2.2.2 ++ [p.2])
        let bo := outM.find? fun t => outM.all fun t' => decide (t'.1.2.length ≤ t.1.2.length)
        (true, ((bo.getD ((0, []), 0)).2, ([] : List ℕ))))
      (encPair (encPair (encList encRawTrans) encRawTrackState) encUnary) encRawTrackState := by
    unfold encRawTrackState
    have hdst : ComputableInPolyTime
        (fun p : (List RawTrans × RawTrackState) × ℕ =>
          let outM := p.1.1.filter fun t =>
            decide (t.1.1 = p.1.2.2.1) && isSuffixBool t.1.2 (p.1.2.2.2 ++ [p.2])
          let bo := outM.find? fun t => outM.all fun t' => decide (t'.1.2.length ≤ t.1.2.length)
          (bo.getD ((0, []), 0)).2)
        (encPair (encPair (encList encRawTrans) encRawTrackState) encUnary) encUnary := by
      have hsnd : ComputableInPolyTime (fun t : RawTrans => t.2) encRawTrans encUnary :=
        snd _ _
      exact hsnd.comp (optionGetDWithInput hbestOut (const ((0, []), 0)))
    exact (const true).prod (hdst.prod (const []))
  have helse : ComputableInPolyTime
      (fun p : (List RawTrans × RawTrackState) × ℕ =>
        let pm := (rawProperPrefixes p.1.1 p.1.2.2.1).filter fun β =>
          isSuffixBool β (p.1.2.2.2 ++ [p.2])
        let bp := (pm.find? fun β => pm.all fun β' => decide (β'.length ≤ β.length)).getD []
        (false, (p.1.2.2.1, bp)))
      (encPair (encPair (encList encRawTrans) encRawTrackState) encUnary) encRawTrackState := by
    unfold encRawTrackState
    have hq : ComputableInPolyTime
        (fun p : (List RawTrans × RawTrackState) × ℕ => p.1.2.2.1)
        (encPair (encPair (encList encRawTrans) encRawTrackState) encUnary) encUnary := by
      unfold encRawTrackState; fun_prop
    exact (const false).prod (hq.prod hbestPref)
  exact (optionIsSome hbestOut).ite hthen helse

/-- Upper bound `|Q_M| + 2 * |Q_M| * |Σ|` matching `DSA.ofCompleteDFA inst.toDFA`. -/
private def dfaCompleteSizeBound (inst : DSAMinInstance) : ℕ :=
  inst.numStates + 2 * inst.numStates * inst.numAlpha

/-- Whether a raw witness `w` encodes a valid DSA over `Fin inst.numAlpha` of total size
`≤ cap`. -/
private def validRawWitness (inst : DSAMinInstance) (cap : ℕ) (w : RawDSAWitness) : Bool :=
  let nA := w.1.1
  let initA := w.1.2
  let accA := w.2.1
  let transA := w.2.2
  let z := transA.zipIdx
  decide (1 ≤ nA) &&
  decide (initA < nA) &&
  decide (accA.length = nA) &&
  transA.all (fun t =>
    decide (t.1.1 < nA) && decide (t.2 < nA) && decide (1 ≤ t.1.2.length) &&
      t.1.2.all (fun a => decide (a < inst.numAlpha))) &&
  z.all (fun p₁ => z.all fun p₂ => decide (p₁.2 = p₂.2) || decide (p₁.1.1 ≠ p₂.1.1)) &&
  decide (nA + transA.length + (transA.map fun t => t.1.2).flatten.length ≤ cap)

@[local fun_prop]
private theorem computableInPolyTime_validRawWitness :
    ComputableInPolyTime
      (fun p : (DSAMinInstance × ℕ) × RawDSAWitness => validRawWitness p.1.1 p.1.2 p.2)
      (encPair (encPair encDSAMinInstance encUnary) encRawDSAWitness) encBool := by
  unfold validRawWitness encRawDSAWitness encRawTrans
  fun_prop

/-- All product states `(qM, sT)` for `(inst, w)`. -/
private def allProdStates (inst : DSAMinInstance) (w : RawDSAWitness) : List RawProdState :=
  let statesT := trackStates w.1.1 w.2.2
  (List.range inst.numStates).flatMap fun qM => statesT.map fun sT => (qM, sT)

@[local fun_prop]
private theorem computableInPolyTime_allProdStates :
    ComputableInPolyTime (fun p : DSAMinInstance × RawDSAWitness => allProdStates p.1 p.2)
      (encPair encDSAMinInstance encRawDSAWitness) (encList encRawProdState) := by
  unfold allProdStates encRawDSAWitness encRawProdState
  fun_prop

/-- One step of product-automaton reachability closure, always returning a sublist of `allProd`. -/
private def expandProdReach
    (par : (DSAMinInstance × List RawTrans) × List RawProdState)
    (reach : List RawProdState) : List RawProdState :=
  par.2.filter fun p =>
    reach.any (fun r => decide (r = p)) ||
    reach.any fun r =>
      (List.range par.1.1.numAlpha).any fun a =>
        decide ((par.1.1.stepClamped r.1 a, rawTrackStep par.1.2 r.2 a) = p)

private abbrev ExpandPar :=
  ((DSAMinInstance × List RawTrans) × List RawProdState) × List RawProdState

private theorem computableInPolyTime_expandProdReach :
    ComputableInPolyTime (fun p : ExpandPar => expandProdReach p.1 p.2)
      (encPair (encPair (encPair encDSAMinInstance (encList encRawTrans)) (encList encRawProdState))
        (encList encRawProdState))
      (encList encRawProdState) := by
  let encPar : ExpandPar ↪ List Bool :=
    encPair (encPair (encPair encDSAMinInstance (encList encRawTrans)) (encList encRawProdState))
      (encList encRawProdState)
  let encQ1 := encPair encPar encRawProdState
  let encQ2 := encPair encQ1 encRawProdState
  let encS := encPair encQ2 encUnary
  have hIT_Q2 : ComputableInPolyTime (fun q : (ExpandPar × RawProdState) × RawProdState =>
      q.1.1.1.1) encQ2 (encPair encDSAMinInstance (encList encRawTrans)) :=
    (fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hinner : ComputableInPolyTime (fun q : (ExpandPar × RawProdState) × RawProdState =>
      (List.range q.1.1.1.1.1.numAlpha).any fun a =>
        decide ((q.1.1.1.1.1.stepClamped q.2.1 a, rawTrackStep q.1.1.1.1.2 q.2.2 a) = q.1.2))
      encQ2 encBool := by
    have hrange : ComputableInPolyTime (fun q : (ExpandPar × RawProdState) × RawProdState =>
        List.range q.1.1.1.1.1.numAlpha) encQ2 (encList encUnary) :=
      range.comp (computableInPolyTime_numAlpha.comp ((fst _ _).comp hIT_Q2))
    refine anyWithInput (encA := encUnary) hrange ?_
    have hIT_S : ComputableInPolyTime (fun s : ((ExpandPar × RawProdState) × RawProdState) × ℕ =>
        s.1.1.1.1.1) encS (encPair encDSAMinInstance (encList encRawTrans)) :=
      hIT_Q2.comp (fst encQ2 encUnary)
    have hR_S : ComputableInPolyTime (fun s : ((ExpandPar × RawProdState) × RawProdState) × ℕ =>
        s.1.2) encS encRawProdState :=
      (snd encQ1 encRawProdState).comp (fst encQ2 encUnary)
    have h1 := computableInPolyTime_stepClamped.comp
      ((((fst _ _).comp hIT_S).prod ((fst encUnary encRawTrackState).comp hR_S)).prod
        (snd encQ2 encUnary))
    have h2 := computableInPolyTime_rawTrackStep.comp
      ((((snd _ _).comp hIT_S).prod ((snd encUnary encRawTrackState).comp hR_S)).prod
        (snd encQ2 encUnary))
    have hrhs : ComputableInPolyTime (fun s : ((ExpandPar × RawProdState) × RawProdState) × ℕ =>
        s.1.1.2) encS encRawProdState :=
      (snd encPar encRawProdState).comp ((fst encQ1 encRawProdState).comp (fst encQ2 encUnary))
    exact decide_eq' (h1.prod h2) hrhs
  have hreach_Q1 : ComputableInPolyTime (fun q : ExpandPar × RawProdState => q.1.2)
      encQ1 (encList encRawProdState) := (snd _ _).comp (fst encPar encRawProdState)
  have hmem := anyWithInput (encA := encRawProdState) (test := fun q r => decide (r = q.2))
    hreach_Q1 (decide_eq' (snd encQ1 encRawProdState)
      ((snd encPar encRawProdState).comp (fst encQ1 encRawProdState)))
  have hreachStep := anyWithInput (encA := encRawProdState)
    (test := fun q r => (List.range q.1.1.1.1.numAlpha).any fun a =>
      decide ((q.1.1.1.1.stepClamped r.1 a, rawTrackStep q.1.1.1.2 r.2 a) = q.2))
    hreach_Q1 hinner
  exact filterWithInput (encA := encRawProdState)
    (test := fun (p : ExpandPar) (x : RawProdState) =>
      p.2.any (fun r => decide (r = x)) ||
      p.2.any fun r => (List.range p.1.1.1.numAlpha).any fun a =>
        decide ((p.1.1.1.stepClamped r.1 a, rawTrackStep p.1.1.2 r.2 a) = x))
    ((snd _ _).comp (fst _ _)) (bool_or' hmem hreachStep)

/-- Reachable product states computed by `allProd.length` closure iterations. -/
private def computeProdReach (inst : DSAMinInstance) (w : RawDSAWitness) : List RawProdState :=
  let allProd := allProdStates inst w
  let initProd := allProd.filter fun p => decide (p = (inst.startClamped, (true, (w.1.2, []))))
  (expandProdReach ((inst, w.2.2), allProd))^[allProd.length] initProd

private theorem computeProdReach_sublist_allProd (inst : DSAMinInstance) (w : RawDSAWitness)
    (i : ℕ) :
    let allProd := allProdStates inst w
    let initProd := allProd.filter fun p => decide (p = (inst.startClamped, (true, (w.1.2, []))))
    ((expandProdReach ((inst, w.2.2), allProd))^[i] initProd).Sublist allProd := by
  dsimp only
  cases i with
  | zero => exact List.filter_sublist
  | succ j =>
    rw [Function.iterate_succ_apply']
    exact List.filter_sublist

@[local fun_prop]
private theorem computableInPolyTime_computeProdReach :
    ComputableInPolyTime (fun p : DSAMinInstance × RawDSAWitness => computeProdReach p.1 p.2)
      (encPair encDSAMinInstance encRawDSAWitness) (encList encRawProdState) := by
  unfold computeProdReach
  let par : DSAMinInstance × RawDSAWitness →
      (DSAMinInstance × List RawTrans) × List RawProdState :=
    fun p => ((p.1, p.2.2.2), allProdStates p.1 p.2)
  have hpar : ComputableInPolyTime par (encPair encDSAMinInstance encRawDSAWitness)
      (encPair (encPair encDSAMinInstance (encList encRawTrans)) (encList encRawProdState)) := by
    dsimp only [par]; unfold encRawDSAWitness; fun_prop
  have hcount : ComputableInPolyTime
      (fun p : DSAMinInstance × RawDSAWitness => (allProdStates p.1 p.2).length)
      (encPair encDSAMinInstance encRawDSAWitness) encUnary := by
    fun_prop
  have hinit : ComputableInPolyTime
      (fun p : DSAMinInstance × RawDSAWitness =>
        (allProdStates p.1 p.2).filter fun q =>
          decide (q = (p.1.startClamped, (true, (p.2.1.2, [])))))
      (encPair encDSAMinInstance encRawDSAWitness) (encList encRawProdState) := by
    unfold encRawDSAWitness encRawProdState encRawTrackState
    fun_prop
  exact iterateWith (encPar := encPair (encPair encDSAMinInstance (encList encRawTrans))
      (encList encRawProdState))
    (encState := encList encRawProdState)
    hpar hcount hinit computableInPolyTime_expandProdReach
    (bound := fun p => (encList encRawProdState (allProdStates p.1 p.2)).length)
    computableInPolyTime_allProdStates.polyBounded_length
    (fun p i _ => length_encList_sublist encRawProdState
      (computeProdReach_sublist_allProd p.1 p.2 i))

/-- Polynomial-time check for `DSAMinimization`: accepts immediately when `k ≥ |Q_M| + 2|Q_M||Σ|`;
otherwise validates witness `w` of size `≤ k` and checks language equivalence with `inst.toDFA` via
product-automaton reachability against the tracking DFA of `w`. -/
private def checkDSAMin (p : DSAMinInstance × RawDSAWitness) : Bool :=
  let inst := p.1
  let w := p.2
  let bound := dfaCompleteSizeBound inst
  let kCap := Cslib.BitString.boundedBinaryValue bound (encNat inst.k).reverse
  if decide (bound ≤ kCap) then
    true
  else
    validRawWitness inst kCap w &&
      (computeProdReach inst w).all fun r =>
        decide (inst.accept.getD r.1 false = (r.2.1 && w.2.1.getD r.2.2.1 false))

private theorem computableInPolyTime_checkDSAMin :
    ComputableInPolyTime checkDSAMin (encPair encDSAMinInstance encRawDSAWitness) encBool := by
  have hbound : ComputableInPolyTime
      (fun p : DSAMinInstance × RawDSAWitness => dfaCompleteSizeBound p.1)
      (encPair encDSAMinInstance encRawDSAWitness) encUnary := by
    unfold dfaCompleteSizeBound; fun_prop
  have hkcap : ComputableInPolyTime
      (fun p : DSAMinInstance × RawDSAWitness =>
        Cslib.BitString.boundedBinaryValue (dfaCompleteSizeBound p.1) (encNat p.1.k).reverse)
      (encPair encDSAMinInstance encRawDSAWitness) encUnary :=
    bitsBoundedBinaryValueWithInput hbound (bitsReverse.comp (encoding_comp (by fun_prop)))
  have hcond : ComputableInPolyTime
      (fun p : DSAMinInstance × RawDSAWitness =>
        decide (dfaCompleteSizeBound p.1 ≤
          Cslib.BitString.boundedBinaryValue (dfaCompleteSizeBound p.1) (encNat p.1.k).reverse))
      (encPair encDSAMinInstance encRawDSAWitness) encBool :=
    unary_le.comp (hbound.prod hkcap)
  have hval : ComputableInPolyTime
      (fun p : DSAMinInstance × RawDSAWitness =>
        validRawWitness p.1
          (Cslib.BitString.boundedBinaryValue (dfaCompleteSizeBound p.1) (encNat p.1.k).reverse)
          p.2)
      (encPair encDSAMinInstance encRawDSAWitness) encBool :=
    computableInPolyTime_validRawWitness.comp
      ((((fst encDSAMinInstance encRawDSAWitness).prod hkcap)).prod
        (snd encDSAMinInstance encRawDSAWitness))
  have hacc : ComputableInPolyTime
      (fun p : DSAMinInstance × RawDSAWitness =>
        (computeProdReach p.1 p.2).all fun r =>
          decide (p.1.accept.getD r.1 false = (r.2.1 && p.2.2.1.getD r.2.2.1 false)))
      (encPair encDSAMinInstance encRawDSAWitness) encBool := by
    have hcomp : ComputableInPolyTime
        (fun p : DSAMinInstance × RawDSAWitness => computeProdReach p.1 p.2)
        (encPair encDSAMinInstance encRawDSAWitness)
        (encList (encPair encUnary (encPair encBool (encPair encUnary (encList encUnary))))) :=
      computableInPolyTime_computeProdReach
    unfold encRawDSAWitness at hcomp ⊢
    fun_prop
  exact hcond.ite (const true) (bool_and' hval hacc)

/-! ### Correctness of `checkDSAMin`: Soundness and Completeness -/

/-- Convert a valid `RawDSAWitness` into a genuine `DSA (Fin inst.numAlpha) (Fin w.1.1)`. -/
private def rawWitnessToDSA (inst : DSAMinInstance) {cap : ℕ} {w : RawDSAWitness}
    (hv : validRawWitness inst cap w = true) : DSA (Fin inst.numAlpha) (Fin w.1.1) := by
  have hparts : 1 ≤ w.1.1 ∧ w.1.2 < w.1.1 ∧ w.2.1.length = w.1.1 ∧
      (∀ t ∈ w.2.2, t.1.1 < w.1.1 ∧ t.2 < w.1.1 ∧ 1 ≤ t.1.2.length ∧
        ∀ a ∈ t.1.2, a < inst.numAlpha) ∧
      (∀ p₁ ∈ w.2.2.zipIdx, ∀ p₂ ∈ w.2.2.zipIdx, p₁.2 = p₂.2 ∨ p₁.1.1 ≠ p₂.1.1) ∧
      w.1.1 + w.2.2.length + (w.2.2.map fun t => t.1.2).flatten.length ≤ cap := by
    simpa only [validRawWitness, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.all_eq_true, and_assoc] using hv
  let transList : List (Transition (Fin inst.numAlpha) (Fin w.1.1)) :=
    w.2.2.attach.map fun ⟨t, ht⟩ =>
      let h := hparts.2.2.2.1 t ht
      ⟨⟨t.1.1, h.1⟩, t.1.2.attach.map fun ⟨a, ha⟩ => ⟨a, h.2.2.2 a ha⟩, ⟨t.2, h.2.1⟩⟩
  refine
    { init := ⟨w.1.2, hparts.2.1⟩
      accept := { q | w.2.1.getD q.val false = true }
      transitions := transList.toFinset
      nonempty_label := ?_
      deterministic := ?_ }
  · intro t ht
    rw [List.mem_toFinset] at ht
    obtain ⟨⟨r, hr⟩, _, rfl⟩ := List.mem_map.1 ht
    have hpos := (hparts.2.2.2.1 r hr).2.2.1
    intro hnil
    have := congrArg List.length hnil
    simp only [List.length_map, List.length_attach, List.length_nil] at this
    omega
  · intro t₁ ht₁ t₂ ht₂ hsrc hlbl
    rw [List.mem_toFinset] at ht₁ ht₂
    obtain ⟨⟨r₁, hr₁⟩, _, rfl⟩ := List.mem_map.1 ht₁
    obtain ⟨⟨r₂, hr₂⟩, _, rfl⟩ := List.mem_map.1 ht₂
    have hsrc' : r₁.1.1 = r₂.1.1 := congrArg Fin.val hsrc
    have hlbl' : r₁.1.2 = r₂.1.2 := by
      apply List.ext_getElem
      · have := congrArg List.length hlbl
        simpa only [List.length_map, List.length_attach] using this
      · intro i hi₁ hi₂
        have hm := congrArg (fun l => l[i]?.map Fin.val) hlbl
        simpa [hi₁, hi₂] using hm
    obtain ⟨i₁, hi₁, hget₁⟩ := List.getElem_of_mem hr₁
    obtain ⟨i₂, hi₂, hget₂⟩ := List.getElem_of_mem hr₂
    have hm₁ : (r₁, i₁) ∈ w.2.2.zipIdx :=
      List.mem_iff_getElem.2 ⟨i₁, by simp [hi₁], by simp [List.getElem_zipIdx, hget₁]⟩
    have hm₂ : (r₂, i₂) ∈ w.2.2.zipIdx :=
      List.mem_iff_getElem.2 ⟨i₂, by simp [hi₂], by simp [List.getElem_zipIdx, hget₂]⟩
    have hpair : r₁.1 = r₂.1 := Prod.ext hsrc' hlbl'
    have hi_eq : i₁ = i₂ := (hparts.2.2.2.2.1 _ hm₁ _ hm₂).resolve_right (not_not.2 hpair)
    have hr_eq : r₁ = r₂ := by subst hi_eq; rw [← hget₁, ← hget₂]
    exact Fin.ext (congrArg Prod.snd hr_eq)

/-- Every nonempty list has an element maximizing a `ℕ`-valued key. -/
private theorem list_exists_max_of_ne_nil {α : Type*} {l : List α} (f : α → ℕ) (hne : l ≠ []) :
    ∃ x ∈ l, ∀ y ∈ l, f y ≤ f x := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
    cases tl with
    | nil => exact ⟨a, by simp, fun y hy => by
        simp only [List.mem_singleton] at hy; subst hy; exact le_refl _⟩
    | cons b tl' =>
      obtain ⟨m, hm, hmax⟩ := ih (List.cons_ne_nil b tl')
      by_cases h : f m ≤ f a
      · refine ⟨a, by simp, fun y hy => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hyt
        · exact le_refl _
        · exact le_trans (hmax y hyt) h
      · refine ⟨m, List.mem_cons_of_mem a hm, fun y hy => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hyt
        · omega
        · exact hmax y hyt

/-- Helper: map a `TrackingState (rawWitnessToDSA inst hv)` to its raw triple. -/
private def encodeTrackState {inst : DSAMinInstance} {cap : ℕ} {w : RawDSAWitness}
    (hv : validRawWitness inst cap w = true)
    (s : DSA.TrackingState (rawWitnessToDSA inst hv)) : RawTrackState :=
  (s.isDSA, (s.state.val, s.word.map Fin.val))

/-- Exact correspondence between `rawWitnessToDSA`, `rawTrackStep`, `trackStates`, and
`DSA.trackingDFA`. -/
private theorem rawWitnessToDSA_spec (inst : DSAMinInstance) {cap : ℕ} {w : RawDSAWitness}
    (hv : validRawWitness inst cap w = true) :
    let A := rawWitnessToDSA inst hv
    A.totalSize ≤ cap ∧
    (∀ s : DSA.TrackingState A, encodeTrackState hv s ∈ trackStates w.1.1 w.2.2) ∧
    (∀ (s : DSA.TrackingState A) (a : Fin inst.numAlpha),
      rawTrackStep w.2.2 (encodeTrackState hv s) a.val =
        encodeTrackState hv (A.trackingDFA.step s a)) ∧
    (∀ s : DSA.TrackingState A,
      (s ∈ A.trackingDFA.accept) ↔
        ((encodeTrackState hv s).1 && w.2.1.getD (encodeTrackState hv s).2.1 false) = true) := by
  have hparts : 1 ≤ w.1.1 ∧ w.1.2 < w.1.1 ∧ w.2.1.length = w.1.1 ∧
      (∀ t ∈ w.2.2, t.1.1 < w.1.1 ∧ t.2 < w.1.1 ∧ 1 ≤ t.1.2.length ∧
        ∀ a ∈ t.1.2, a < inst.numAlpha) ∧
      (∀ p₁ ∈ w.2.2.zipIdx, ∀ p₂ ∈ w.2.2.zipIdx, p₁.2 = p₂.2 ∨ p₁.1.1 ≠ p₂.1.1) ∧
      w.1.1 + w.2.2.length + (w.2.2.map fun t => t.1.2).flatten.length ≤ cap := by
    simpa only [validRawWitness, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.all_eq_true, and_assoc] using hv
  let A := rawWitnessToDSA inst hv
  have hmem_tr : ∀ t : Transition (Fin inst.numAlpha) (Fin w.1.1),
      t ∈ A.transitions ↔ ((t.src.val, t.label.map Fin.val), t.dst.val) ∈ w.2.2 := by
    intro t
    dsimp only [A, rawWitnessToDSA]
    rw [List.mem_toFinset]
    constructor
    · rintro h
      obtain ⟨⟨r, hr⟩, _, hEq⟩ := List.mem_map.1 h
      rw [← hEq]
      have hmap : (r.1.2.attach.map fun ⟨a, ha⟩ => (⟨a, (hparts.2.2.2.1 r hr).2.2.2 a ha⟩ :
          Fin inst.numAlpha)).map Fin.val = r.1.2 := by
        apply List.ext_getElem (by simp)
        intro i hi₁ hi₂; simp
      simpa only [hmap] using hr
    · intro hmem
      refine List.mem_map.2 ⟨⟨((t.src.val, t.label.map Fin.val), t.dst.val), hmem⟩,
        List.mem_attach _ _, ?_⟩
      refine Transition.ext (Fin.ext rfl) ?_ (Fin.ext rfl)
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        apply Fin.ext
        simp
  have hout_iff : ∀ (q : Fin w.1.1) (u : List (Fin inst.numAlpha)),
      u ∈ A.out q ↔ ∃ d, ((q.val, u.map Fin.val), d) ∈ w.2.2 := by
    intro q u
    rw [DSA.mem_out]
    constructor
    · rintro ⟨d, hd⟩; exact ⟨d.val, (hmem_tr _).1 hd⟩
    · rintro ⟨d, hd⟩
      have hdlt : d < w.1.1 := (hparts.2.2.2.1 _ hd).2.1
      exact ⟨⟨d, hdlt⟩, (hmem_tr _).2 hd⟩
  -- 1. Total size bound.
  have htotal : A.totalSize ≤ cap := by
    rw [DSA.totalSize_eq, Fintype.card_fin]
    let f : { r : RawTrans // r ∈ w.2.2 } → Transition (Fin inst.numAlpha) (Fin w.1.1) :=
      fun ⟨r, hr⟩ =>
        let h := hparts.2.2.2.1 r hr
        ⟨⟨r.1.1, h.1⟩, r.1.2.attach.map fun ⟨a, ha⟩ => ⟨a, h.2.2.2 a ha⟩, ⟨r.2, h.2.1⟩⟩
    have hcard : A.transitions.card ≤ w.2.2.length := by
      dsimp only [A, rawWitnessToDSA]
      calc (w.2.2.attach.map f).toFinset.card
          ≤ (w.2.2.attach.map f).length := List.toFinset_card_le _
        _ = w.2.2.length := by simp
    have hsum : ∑ t ∈ A.transitions, t.label.length ≤
        (w.2.2.map fun t => t.1.2).flatten.length := by
      dsimp only [A, rawWitnessToDSA]
      have h1 : ∑ t ∈ (w.2.2.attach.map f).toFinset, t.label.length ≤
          ((w.2.2.attach.map f).map fun t => t.label.length).sum := by
        induction (w.2.2.attach.map f) with
        | nil => simp
        | cons x xs ih =>
          rw [List.toFinset_cons, List.map_cons, List.sum_cons]
          by_cases hx : x ∈ xs.toFinset
          · rw [Finset.insert_eq_of_mem hx]; omega
          · rw [Finset.sum_insert hx]; omega
      have h2 : ((w.2.2.attach.map f).map fun t => t.label.length).sum =
          (w.2.2.map fun t => t.1.2).flatten.length := by
        rw [List.length_flatten, List.map_map, List.map_map]
        have heq : (w.2.2.attach.map ((fun t : Transition (Fin inst.numAlpha) (Fin w.1.1) =>
            t.label.length) ∘ f)) = w.2.2.map (List.length ∘ fun t : RawTrans => t.1.2) := by
          apply List.ext_getElem (by simp)
          intro i hi₁ hi₂
          simp [f]
        rw [heq]
      exact h2 ▸ h1
    omega
  -- Helper: `rawProperPrefixes` agrees with `A.outProperPrefixes`.
  have hpp_iff : ∀ (q : Fin w.1.1) (β : List ℕ),
      β ∈ rawProperPrefixes w.2.2 q.val ↔
        ∃ β' : List (Fin inst.numAlpha), β' ∈ A.outProperPrefixes q ∧ β'.map Fin.val = β := by
    intro q β
    simp only [rawProperPrefixes, List.mem_cons, List.mem_flatMap, List.mem_filter,
      decide_eq_true_eq, List.mem_map, List.mem_range]
    constructor
    · rintro (rfl | ⟨r, ⟨hr, hrq⟩, i, hi, rfl⟩)
      · exact ⟨[], A.nil_mem_outProperPrefixes q, rfl⟩
      · have hrb := hparts.2.2.2.1 r hr
        let u : List (Fin inst.numAlpha) :=
          r.1.2.attach.map fun ⟨a, ha⟩ => ⟨a, hrb.2.2.2 a ha⟩
        have hu_map : u.map Fin.val = r.1.2 := by
          apply List.ext_getElem (by simp [u])
          intro j hj₁ hj₂; simp [u]
        have hu_out : u ∈ A.out q :=
          (hout_iff q u).2 ⟨r.2, by simpa only [hu_map, ← hrq] using hr⟩
        refine ⟨u.take (i + 1), DSA.mem_outProperPrefixes_iff.2 (Or.inr ⟨u, hu_out,
          List.take_prefix _ u, fun heq => by
            have := congrArg List.length heq
            have hulen : u.length = r.1.2.length := by simp [u]
            rw [List.length_take_of_le (by omega), hulen] at this; omega⟩), ?_⟩
        rw [List.map_take, hu_map]
    · rintro ⟨β', hβ', rfl⟩
      rcases DSA.mem_outProperPrefixes_iff.1 hβ' with rfl | ⟨u, hu_out, hpref, hne⟩
      · exact Or.inl rfl
      · by_cases hnil : β' = []
        · subst hnil; exact Or.inl rfl
        · right
          obtain ⟨d, hd⟩ := (hout_iff q u).1 hu_out
          have hpos : 0 < β'.length := List.length_pos_iff.2 hnil
          have hlt : β'.length < u.length :=
            Nat.lt_of_le_of_ne hpref.length_le
              (fun h => hne (eq_of_isPrefix_of_length_eq hpref (List.prefix_refl u) h))
          refine ⟨((q.val, u.map Fin.val), d), ⟨hd, rfl⟩, β'.length - 1,
            by rw [List.length_map]; omega, ?_⟩
          rw [show β'.length - 1 + 1 = β'.length from by omega, ← List.map_take]
          congr 1
          obtain ⟨s, rfl⟩ := hpref; simp
  -- 2. Every tracking state of `A` lies in `trackStates w.1.1 w.2.2`.
  have hstates : ∀ s : DSA.TrackingState A, encodeTrackState hv s ∈ trackStates w.1.1 w.2.2 := by
    intro s
    rw [trackStates, mem_selectDistinct_replicate]
    simp only [rawTrackStates, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map]
    refine ⟨s.state.val, s.state.isLt, ?_⟩
    cases s with
    | dsa q =>
      left
      simp [encodeTrackState, DSA.TrackingState.isDSA_dsa, DSA.TrackingState.state_dsa,
        DSA.TrackingState.word_dsa]
    | copy q =>
      right
      refine ⟨[], by simp [rawProperPrefixes], ?_⟩
      simp [encodeTrackState, DSA.TrackingState.isDSA_copy, DSA.TrackingState.state_copy,
        DSA.TrackingState.word_copy]
    | pref q β hβ hβne =>
      right
      rw [DSA.TrackingState.state_pref]
      refine ⟨β.map Fin.val, (hpp_iff q (β.map Fin.val)).2 ⟨β, hβ, rfl⟩, ?_⟩
      simp [encodeTrackState, DSA.TrackingState.isDSA_pref, DSA.TrackingState.state_pref,
        DSA.TrackingState.word_pref]
  -- 3. `rawTrackStep` matches `A.trackingDFA.step`.
  have hstep : ∀ (s : DSA.TrackingState A) (a : Fin inst.numAlpha),
      rawTrackStep w.2.2 (encodeTrackState hv s) a.val =
        encodeTrackState hv (A.trackingDFA.step s a) := by
    intro s a
    dsimp only [rawTrackStep, encodeTrackState]
    set q := s.state
    set wFin : List (Fin inst.numAlpha) := s.word ++ [a]
    have hw_map : s.word.map Fin.val ++ [a.val] = wFin.map Fin.val := by simp [wFin]
    rw [hw_map]
    set outM := w.2.2.filter fun t =>
      decide (t.1.1 = q.val) && isSuffixBool t.1.2 (wFin.map Fin.val)
    set bestOut := outM.find? fun t => outM.all fun t' => decide (t'.1.2.length ≤ t.1.2.length)
    cases hbo : bestOut with
    | some t =>
      have ht_in : t ∈ outM := List.mem_of_find?_eq_some hbo
      have ht_max : ∀ t' ∈ outM, t'.1.2.length ≤ t.1.2.length := by
        have hpred := List.find?_some hbo
        simpa only [List.all_eq_true, decide_eq_true_eq] using hpred
      simp only [outM, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
        isSuffixBool_eq_true_iff] at ht_in
      obtain ⟨ht_mem, ht_src, ht_suf⟩ := ht_in
      have htb := hparts.2.2.2.1 t ht_mem
      let uFin : List (Fin inst.numAlpha) := t.1.2.attach.map fun ⟨x, hx⟩ => ⟨x, htb.2.2.2 x hx⟩
      have hu_map : uFin.map Fin.val = t.1.2 := by
        apply List.ext_getElem (by simp [uFin])
        intro j hj₁ hj₂; simp [uFin]
      have hu_suf : uFin <:+ wFin := by
        obtain ⟨pre, hpre⟩ := ht_suf
        have hlen : pre.length + uFin.length = wFin.length := by
          have := congrArg List.length hpre
          simp only [List.length_append, List.length_map] at this
          rw [← hu_map, List.length_map] at this
          omega
        refine ⟨wFin.take pre.length, ?_⟩
        apply List.ext_getElem
          (by rw [List.length_append, List.length_take_of_le (by omega)]; omega)
        intro i hi₁ hi₂
        apply Fin.ext
        have htake : (wFin.take pre.length).length = pre.length :=
          List.length_take_of_le (by omega)
        by_cases hip : i < pre.length
        · have h1 : (wFin.take pre.length ++ uFin)[i] = wFin[i] := by
            rw [List.getElem_append_left (by rw [htake]; exact hip), List.getElem_take]
          rw [h1]
        · push Not at hip
          have h1 : (wFin.take pre.length ++ uFin)[i] = uFin[i - pre.length]'(by omega) := by
            rw [List.getElem_append_right (by rw [htake]; exact hip)]
            simp only [htake]
          rw [h1]
          have h2 : (wFin.map Fin.val)[i]'(by simpa using hi₂) =
              (pre ++ t.1.2)[i]'(by rw [hpre]; simpa using hi₂) := by simp [hpre]
          rw [List.getElem_map] at h2
          have h3 : (pre ++ t.1.2)[i]'(by rw [hpre]; simpa using hi₂) =
              t.1.2[i - pre.length]'(by rw [← hu_map, List.length_map]; omega) :=
            List.getElem_append_right hip
          have h4 : (uFin.map Fin.val)[i - pre.length]'(by simp; omega) =
              t.1.2[i - pre.length]'(by rw [← hu_map, List.length_map]; omega) := by simp [hu_map]
          rw [List.getElem_map] at h4
          exact h4.trans (h3.symm.trans h2.symm)
      have htA : (⟨q, uFin, ⟨t.2, htb.2.1⟩⟩ : Transition (Fin inst.numAlpha) (Fin w.1.1)) ∈
          A.transitions := (hmem_tr _).2 (by simpa only [hu_map, ← ht_src] using ht_mem)
      have hlong : IsLongestSuffixIn (A.out q) uFin wFin := by
        refine ⟨DSA.mem_out.2 ⟨⟨t.2, htb.2.1⟩, htA⟩, hu_suf, fun l hl hlw => ?_⟩
        obtain ⟨d, hd⟩ := (hout_iff q l).1 hl
        have hmem_outM : ((q.val, l.map Fin.val), d) ∈ outM := by
          simp only [outM, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
            isSuffixBool_eq_true_iff]
          exact ⟨hd, trivial, hlw.map Fin.val⟩
        have := ht_max _ hmem_outM
        simpa only [List.length_map, ← hu_map] using this
      have hstepA := DSA.trackingDFA_step_of_mem_out (s := s) (a := a) hlong htA
      rw [hstepA]
      simp [DSA.TrackingState.isDSA_dsa, DSA.TrackingState.state_dsa, DSA.TrackingState.word_dsa]
    | none =>
      have houtM_nil : outM = [] := by
        by_contra hne
        obtain ⟨t₀, ht₀, ht₀max⟩ :=
          list_exists_max_of_ne_nil (f := fun t : RawTrans => t.1.2.length) hne
        have hsome : bestOut.isSome = true :=
          List.find?_isSome.2 ⟨t₀, ht₀, List.all_eq_true.2 fun t' ht' =>
            decide_eq_true (ht₀max t' ht')⟩
        rw [hbo] at hsome; cases hsome
      have hno_out : ∀ u ∈ A.out q, ¬ (u <:+ wFin) := by
        intro u hu huw
        obtain ⟨d, hd⟩ := (hout_iff q u).1 hu
        have hmem_outM : ((q.val, u.map Fin.val), d) ∈ outM := by
          simp only [outM, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
            isSuffixBool_eq_true_iff]
          exact ⟨hd, trivial, huw.map Fin.val⟩
        rw [houtM_nil] at hmem_outM; cases hmem_outM
      set pm := (rawProperPrefixes w.2.2 q.val).filter fun β => isSuffixBool β (wFin.map Fin.val)
      have hpm_ne : pm ≠ [] := by
        intro hnil
        have hmem : ([] : List ℕ) ∈ pm := by
          simp only [pm, List.mem_filter, rawProperPrefixes, List.mem_cons, true_or,
            isSuffixBool_eq_true_iff, List.nil_suffix, and_self]
        rw [hnil] at hmem; cases hmem
      obtain ⟨β₀, hβ₀, hβ₀max⟩ := list_exists_max_of_ne_nil (f := List.length) hpm_ne
      have hfind_some : ∃ β, (pm.find? fun β => pm.all fun β' =>
          decide (β'.length ≤ β.length)) = some β := by
        have hs : (pm.find? fun β => pm.all fun β' =>
            decide (β'.length ≤ β.length)).isSome = true :=
          List.find?_isSome.2 ⟨β₀, hβ₀, List.all_eq_true.2 fun β' hβ' =>
            decide_eq_true (hβ₀max β' hβ')⟩
        exact Option.isSome_iff_exists.1 hs
      obtain ⟨β, hβ_find⟩ := hfind_some
      have hβ_mem := List.mem_of_find?_eq_some hβ_find
      have hβ_max : ∀ β' ∈ pm, β'.length ≤ β.length := by
        simpa only [List.all_eq_true, decide_eq_true_eq] using List.find?_some hβ_find
      simp only [pm, List.mem_filter, isSuffixBool_eq_true_iff] at hβ_mem
      obtain ⟨hβ_pp, hβ_suf⟩ := hβ_mem
      obtain ⟨βFin, hβFin_pp, hβFin_map⟩ := (hpp_iff q β).1 hβ_pp
      have hβFin_suf : βFin <:+ wFin := by
        obtain ⟨pre, hpre⟩ := hβ_suf
        have hlen : pre.length + βFin.length = wFin.length := by
          have := congrArg List.length hpre
          simp only [List.length_append, List.length_map, ← hβFin_map] at this; omega
        refine ⟨wFin.take pre.length, ?_⟩
        apply List.ext_getElem
          (by rw [List.length_append, List.length_take_of_le (by omega)]; omega)
        intro i hi₁ hi₂
        apply Fin.ext
        have htake : (wFin.take pre.length).length = pre.length :=
          List.length_take_of_le (by omega)
        by_cases hip : i < pre.length
        · rw [List.getElem_append_left (by rw [htake]; exact hip), List.getElem_take]
        · push Not at hip
          rw [List.getElem_append_right (by rw [htake]; exact hip)]
          simp only [htake]
          have h2 : (wFin.map Fin.val)[i]'(by simpa using hi₂) =
              (pre ++ β)[i]'(by rw [hpre]; simpa using hi₂) := by simp [hpre]
          rw [List.getElem_map] at h2
          have h3 : (pre ++ β)[i]'(by rw [hpre]; simpa using hi₂) =
              β[i - pre.length]'(by rw [← hβFin_map, List.length_map]; omega) :=
            List.getElem_append_right hip
          have h4 : (βFin.map Fin.val)[i - pre.length]'(by simp; omega) =
              β[i - pre.length]'(by rw [← hβFin_map, List.length_map]; omega) := by simp [hβFin_map]
          rw [List.getElem_map] at h4
          exact h4.trans (h3.symm.trans h2.symm)
      have hlong_pp : IsLongestSuffixIn (A.outProperPrefixes q) βFin wFin := by
        refine ⟨hβFin_pp, hβFin_suf, fun γ hγ hγw => ?_⟩
        have hγ_pm : γ.map Fin.val ∈ pm := by
          simp only [pm, List.mem_filter, isSuffixBool_eq_true_iff]
          exact ⟨(hpp_iff q _).2 ⟨γ, hγ, rfl⟩, hγw.map Fin.val⟩
        have := hβ_max _ hγ_pm
        simpa only [List.length_map, ← hβFin_map] using this
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hβ_find, Option.getD_some]
      by_cases hβnil : βFin = []
      · subst hβnil
        have hstepA := DSA.trackingDFA_step_of_no_out_nil (s := s) (a := a) hno_out hlong_pp
        rw [hstepA, ← hβFin_map]
        simp [q, DSA.TrackingState.isDSA_copy, DSA.TrackingState.state_copy,
          DSA.TrackingState.word_copy]
      · have hstepA := DSA.trackingDFA_step_of_no_out_ne_nil (s := s) (a := a) hno_out
          hlong_pp hβnil
        rw [hstepA, ← hβFin_map]
        simp [q, DSA.TrackingState.isDSA_pref, DSA.TrackingState.state_pref,
          DSA.TrackingState.word_pref]
  -- 4. Acceptance predicate matches `A.trackingDFA.accept`.
  have hacc : ∀ s : DSA.TrackingState A,
      (s ∈ A.trackingDFA.accept) ↔
        ((encodeTrackState hv s).1 && w.2.1.getD (encodeTrackState hv s).2.1 false) = true := by
    intro s
    rw [DSA.mem_trackingDFA_accept]
    cases s with
    | dsa q =>
      simp only [encodeTrackState, DSA.TrackingState.isDSA_dsa, DSA.TrackingState.state_dsa,
        Bool.true_and, DSA.TrackingState.dsa.injEq, exists_eq_right']
      rfl
    | copy q =>
      simp [encodeTrackState, DSA.TrackingState.isDSA_copy]
    | pref q β hβ hβne =>
      simp [encodeTrackState, DSA.TrackingState.isDSA_pref]
  exact ⟨htotal, hstates, hstep, hacc⟩

/-- Exact characterization of `computeProdReach inst w` for any valid witness `w`. -/
private theorem mem_computeProdReach_iff (inst : DSAMinInstance) {cap : ℕ} {w : RawDSAWitness}
    (hv : validRawWitness inst cap w = true) (r : RawProdState) :
    r ∈ computeProdReach inst w ↔
      ∃ word : List (Fin inst.numAlpha),
        r = ((inst.toDFA.eval word).val,
          encodeTrackState hv ((rawWitnessToDSA inst hv).trackingDFA.eval word)) := by
  let A := rawWitnessToDSA inst hv
  obtain ⟨_, hstates, hstep, _⟩ := rawWitnessToDSA_spec inst hv
  let allProd := allProdStates inst w
  let initProd := allProd.filter fun p => decide (p = (inst.startClamped, (true, (w.1.2, []))))
  let stepFn := expandProdReach ((inst, w.2.2), allProd)
  have hall_nodup : allProd.Nodup := by
    dsimp only [allProd, allProdStates]
    rw [List.nodup_flatMap]
    refine ⟨fun qM _ => (nodup_selectDistinct _ _).map fun s₁ s₂ h => (Prod.mk.inj h).2, ?_⟩
    exact List.nodup_range.imp fun {q₁ q₂} hne => by
      intro x hx₁ hx₂
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx₁
      obtain ⟨_, _, h2⟩ := List.mem_map.1 hx₂
      exact hne (Prod.mk.inj h2).1.symm
  have hmem_all : ∀ (q : Fin inst.numStates) (s : DSA.TrackingState A),
      (q.val, encodeTrackState hv s) ∈ allProd := by
    intro q s
    simp only [allProd, allProdStates, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨q.val, q.isLt, encodeTrackState hv s, hstates s, rfl⟩
  have hinit_eq : ∀ p, p ∈ initProd ↔
      p = ((inst.toDFA.eval []).val, encodeTrackState hv (A.trackingDFA.eval [])) := by
    intro p
    have h0 : ((inst.toDFA.eval []).val, encodeTrackState hv (A.trackingDFA.eval [])) =
        (inst.startClamped, (true, (w.1.2, []))) := by
      simp [DFA.eval_nil, DSAMinInstance.toDFA_start, DSA.trackingDFA_start,
        encodeTrackState, DSA.TrackingState.isDSA_dsa, DSA.TrackingState.state_dsa,
        DSA.TrackingState.word_dsa, A, rawWitnessToDSA]
    rw [h0]
    simp only [initProd, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ (h0 ▸ hmem_all _ _), h⟩⟩
  -- Monotonicity of `stepFn^[i] initProd` and exact length-`≤ i` reachability!
  have hreach_iter : ∀ i p, p ∈ stepFn^[i] initProd ↔
      ∃ word : List (Fin inst.numAlpha), word.length ≤ i ∧
        p = ((inst.toDFA.eval word).val, encodeTrackState hv (A.trackingDFA.eval word)) := by
    intro i
    induction i with
    | zero =>
      intro p
      rw [Function.iterate_zero_apply, hinit_eq]
      constructor
      · intro hp; exact ⟨[], le_refl 0, hp⟩
      · rintro ⟨word, hlen, hp⟩
        have hnil : word = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hlen)
        subst hnil; exact hp
    | succ i ih =>
      intro p
      rw [Function.iterate_succ_apply']
      dsimp only [stepFn, expandProdReach]
      simp only [List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.mem_range, exists_eq_right]
      constructor
      · rintro ⟨_, hp | ⟨r, hr, a, ha, hstepEq⟩⟩
        · obtain ⟨word, hlen, rfl⟩ := (ih p).1 hp
          exact ⟨word, Nat.le_succ_of_le hlen, rfl⟩
        · obtain ⟨word, hlen, rfl⟩ := (ih r).1 hr
          refine ⟨word ++ [⟨a, ha⟩], by simp; omega, ?_⟩
          rw [← hstepEq, DFA.eval_append_singleton, DFA.eval_append_singleton]
          exact Prod.ext rfl (hstep _ ⟨a, ha⟩)
      · rintro ⟨word, hlen, rfl⟩
        refine ⟨hmem_all _ _, ?_⟩
        cases word using List.reverseRecOn with
        | nil => exact Or.inl ((ih _).2 ⟨[], Nat.zero_le i, rfl⟩)
        | append_singleton w' a =>
          right
          have hlen' : w'.length ≤ i := by simp at hlen; omega
          refine ⟨((inst.toDFA.eval w').val, encodeTrackState hv (A.trackingDFA.eval w')),
            (ih _).2 ⟨w', hlen', rfl⟩, a.val, a.isLt, ?_⟩
          rw [DFA.eval_append_singleton, DFA.eval_append_singleton]
          exact Prod.ext rfl (hstep _ a)
  -- Closure stabilizes by step `allProd.length` (pigeonhole on `allProd`).
  have hsub_step : ∀ i, ∀ p ∈ stepFn^[i] initProd, p ∈ stepFn^[i + 1] initProd := by
    intro i p hp
    obtain ⟨word, hlen, rfl⟩ := (hreach_iter i p).1 hp
    exact (hreach_iter (i + 1) _).2 ⟨word, Nat.le_succ_of_le hlen, rfl⟩
  have hfix_of_eq : ∀ i, (∀ p, p ∈ stepFn^[i + 1] initProd ↔ p ∈ stepFn^[i] initProd) →
      ∀ j, i ≤ j → ∀ p, p ∈ stepFn^[j] initProd ↔ p ∈ stepFn^[i] initProd := by
    intro i heq j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact Iff.rfl
    | succ k hik ih =>
      intro p
      constructor
      · intro hp
        rw [Function.iterate_succ_apply'] at hp
        dsimp only [stepFn, expandProdReach] at hp
        simp only [List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
          List.mem_range, exists_eq_right] at hp
        rcases hp with ⟨hpall, hp' | ⟨r, hr, a, ha, hst⟩⟩
        · exact (ih p).1 hp'
        · apply (heq p).1
          rw [Function.iterate_succ_apply']
          dsimp only [stepFn, expandProdReach]
          simp only [List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
            List.mem_range, exists_eq_right]
          exact ⟨hpall, Or.inr ⟨r, (ih r).1 hr, a, ha, hst⟩⟩
      · intro hp; exact hsub_step k p ((ih p).2 hp)
  have hex_stab : ∃ i ≤ allProd.length,
      ∀ p, p ∈ stepFn^[i + 1] initProd ↔ p ∈ stepFn^[i] initProd := by
    by_contra hno
    push Not at hno
    have hstrict : ∀ i ≤ allProd.length,
        (stepFn^[i] initProd).toFinset.card < (stepFn^[i + 1] initProd).toFinset.card := by
      intro i hi
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun p hp =>
        List.mem_toFinset.2 (hsub_step i p (List.mem_toFinset.1 hp)), fun heq => ?_⟩)
      obtain ⟨p, hp⟩ := hno i hi
      have hpiff : p ∈ stepFn^[i + 1] initProd ↔ p ∈ stepFn^[i] initProd := by
        rw [← List.mem_toFinset, ← List.mem_toFinset, heq]
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (hpiff.1 h1)
      · exact h1 (hpiff.2 h2)
    have hgrow : ∀ i ≤ allProd.length + 1, i ≤ (stepFn^[i] initProd).toFinset.card := by
      intro i
      induction i with
      | zero => intro _; exact Nat.zero_le _
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 := hstrict j (by omega)
        omega
    have hge : allProd.length + 1 ≤ (stepFn^[allProd.length + 1] initProd).toFinset.card :=
      hgrow (allProd.length + 1) (le_refl _)
    have hle : (stepFn^[allProd.length + 1] initProd).toFinset.card ≤ allProd.length := by
      have hsub := computeProdReach_sublist_allProd inst w (allProd.length + 1)
      calc (stepFn^[allProd.length + 1] initProd).toFinset.card
          ≤ (stepFn^[allProd.length + 1] initProd).length := List.toFinset_card_le _
        _ ≤ allProd.length := hsub.length_le
    omega
  obtain ⟨i₀, hi₀le, hi₀stab⟩ := hex_stab
  constructor
  · intro hr
    obtain ⟨word, _, hEq⟩ := (hreach_iter allProd.length r).1 hr
    exact ⟨word, hEq⟩
  · rintro ⟨word, rfl⟩
    have hm := (hreach_iter (max i₀ word.length) _).2 ⟨word, le_max_right _ _, rfl⟩
    have hm₀ := (hfix_of_eq i₀ hi₀stab (max i₀ word.length) (le_max_left _ _) _).1 hm
    exact (hfix_of_eq i₀ hi₀stab allProd.length hi₀le _).2 hm₀

/-- Soundness of `checkDSAMin`: every accepted pair `(inst, w)` certifies
`inst ∈ DSAMinimization`. -/
private theorem checkDSAMin_sound (inst : DSAMinInstance) (w : RawDSAWitness)
    (h : checkDSAMin (inst, w) = true) : inst ∈ DSAMinimization := by
  dsimp only [checkDSAMin] at h
  have hkcap_eq : Cslib.BitString.boundedBinaryValue (dfaCompleteSizeBound inst)
      (encNat inst.k).reverse = min (dfaCompleteSizeBound inst) inst.k := by
    rw [Cslib.BitString.boundedBinaryValue_eq, encNat_apply,
      Cslib.BitString.binaryValue_reverse_bits]
  rw [hkcap_eq] at h
  by_cases hbig : dfaCompleteSizeBound inst ≤ min (dfaCompleteSizeBound inst) inst.k
  · have hkge : dfaCompleteSizeBound inst ≤ inst.k := le_trans hbig (min_le_right _ _)
    refine ⟨Fin inst.numStates, inferInstance, DSA.ofCompleteDFA inst.toDFA,
      DSA.ofCompleteDFA_language inst.toDFA, ?_⟩
    have hsz : (DSA.ofCompleteDFA inst.toDFA).totalSize = dfaCompleteSizeBound inst := by
      rw [DSA.totalSize_eq, Fintype.card_fin]
      have hcard : (DSA.ofCompleteDFA inst.toDFA).transitions.card =
          inst.numStates * inst.numAlpha := by
        let f : Fin inst.numStates × Fin inst.numAlpha →
            Transition (Fin inst.numAlpha) (Fin inst.numStates) :=
          fun qa => ⟨qa.1, [qa.2], inst.toDFA.step qa.1 qa.2⟩
        have hinj : Function.Injective f := fun ⟨q₁, a₁⟩ ⟨q₂, a₂⟩ heq => by
          have h1 := congrArg Transition.src heq
          have h2 := congrArg Transition.label heq
          dsimp only [f] at h1 h2; injection h2 with h2'; exact Prod.ext h1 h2'
        have htr : (DSA.ofCompleteDFA inst.toDFA).transitions = Finset.univ.image f := by
          ext t; rw [DSA.mem_transitions_ofCompleteDFA, Finset.mem_image]
          constructor
          · rintro ⟨a, hlbl, hdst⟩
            refine ⟨(t.src, a), Finset.mem_univ _, ?_⟩
            exact Transition.ext rfl hlbl.symm hdst
          · rintro ⟨⟨q, a⟩, _, rfl⟩; exact ⟨a, rfl, rfl⟩
        rw [htr, Finset.card_image_of_injective _ hinj, Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have hsum : ∑ t ∈ (DSA.ofCompleteDFA inst.toDFA).transitions, t.label.length =
          inst.numStates * inst.numAlpha := by
        have hlen1 : ∀ t ∈ (DSA.ofCompleteDFA inst.toDFA).transitions, t.label.length = 1 := by
          intro t ht
          rcases t with ⟨q, u, q'⟩
          obtain ⟨a, hlbl, _⟩ := (DSA.mem_transitions_ofCompleteDFA inst.toDFA q u q').1 ht
          rw [hlbl]; rfl
        rw [Finset.sum_congr rfl hlen1, Finset.sum_const, smul_eq_mul, mul_one, hcard]
      rw [hcard, hsum]; dsimp only [dfaCompleteSizeBound]; ring
    omega
  · simp only [hbig, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨hv, haccAll⟩ := h
    let A := rawWitnessToDSA inst hv
    obtain ⟨htotal, _, _, haccT⟩ := rawWitnessToDSA_spec inst hv
    have hlang : A.language = inst.toDFA.accepts := by
      rw [← DSA.trackingDFA_accepts A]
      ext word
      have hmem : ((inst.toDFA.eval word).val, encodeTrackState hv (A.trackingDFA.eval word)) ∈
          computeProdReach inst w := (mem_computeProdReach_iff inst hv _).2 ⟨word, rfl⟩
      have heq := haccAll _ hmem
      rw [DFA.mem_accepts, DFA.mem_accepts, DSAMinInstance.mem_toDFA_accept, haccT]
      exact ⟨fun h1 => heq.trans h1, fun h2 => heq.symm.trans h2⟩
    exact ⟨Fin w.1.1, inferInstance, A, hlang, le_trans htotal (min_le_right _ _)⟩

/-- Completeness of `checkDSAMin` with a polynomially short witness. -/
private theorem checkDSAMin_complete :
    ∃ p : Polynomial ℕ, ∀ inst ∈ DSAMinimization,
      ∃ w : RawDSAWitness, checkDSAMin (inst, w) = true ∧
        (encRawDSAWitness w).length ≤ p.eval (encDSAMinInstance inst).length := by
  classical
  -- Choose a generous polynomial bound `p(N) = 300 * (N + 2)^6`.
  refine ⟨Polynomial.C 300 * (Polynomial.X + Polynomial.C 2) ^ 6, fun inst hmem => ?_⟩
  have hkcap_eq : Cslib.BitString.boundedBinaryValue (dfaCompleteSizeBound inst)
      (encNat inst.k).reverse = min (dfaCompleteSizeBound inst) inst.k := by
    rw [Cslib.BitString.boundedBinaryValue_eq, encNat_apply,
      Cslib.BitString.binaryValue_reverse_bits]
  by_cases hbig : dfaCompleteSizeBound inst ≤ min (dfaCompleteSizeBound inst) inst.k
  · -- Large `k`: trivial empty witness passes immediately!
    refine ⟨((0, 0), ([], [])), ?_, ?_⟩
    · dsimp only [checkDSAMin]; rw [hkcap_eq]; simp [hbig]
    · simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X]
      have h0 : (encRawDSAWitness ((0, 0), ([], []))).length ≤ 100 := by decide
      have hpow : 1 ≤ ((encDSAMinInstance inst).length + 2) ^ 6 := Nat.one_le_pow _ _ (by omega)
      omega
  · -- Small `k < dfaCompleteSizeBound inst`: extract witness from `A`!
    have hklt : inst.k < dfaCompleteSizeBound inst := by
      by_contra hge; push Not at hge; exact hbig (le_min (le_refl _) hge)
    have hmin_eq : min (dfaCompleteSizeBound inst) inst.k = inst.k := min_eq_right hklt.le
    obtain ⟨Q, _, A, hlang, hsz⟩ := hmem
    let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
    let B : DSA (Fin inst.numAlpha) (Fin (Fintype.card Q)) := A.reindex e
    have hBlang : B.language = inst.toDFA.accepts := by rw [A.reindex_language e, hlang]
    have hBsz : B.totalSize ≤ inst.k := by rw [A.reindex_totalSize e]; exact hsz
    let nA := Fintype.card Q
    let initA := B.init.val
    let accA : List Bool := (List.range nA).map fun i =>
      if h : i < nA then decide (⟨i, h⟩ ∈ B.accept) else false
    let trList := B.transitions.toList
    let transA : List RawTrans := trList.map fun t => ((t.src.val, t.label.map Fin.val), t.dst.val)
    let w : RawDSAWitness := ((nA, initA), (accA, transA))
    have hnA_pos : 1 ≤ nA := Fintype.card_pos_iff.2 ⟨A.init⟩
    have htr_nodup : trList.Nodup := Finset.nodup_toList B.transitions
    have hsum_flat : (transA.map fun t => t.1.2).flatten.length =
        ∑ t ∈ B.transitions, t.label.length := by
      simp only [List.length_flatten, transA, List.map_map, Function.comp_def, List.length_map]
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    have hv : validRawWitness inst inst.k w = true := by
      simp only [validRawWitness, w, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.all_eq_true]
      refine ⟨⟨⟨⟨⟨hnA_pos, B.init.isLt⟩, by simp [accA]⟩, ?_⟩, ?_⟩, ?_⟩
      · intro r hr
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
        have htB : t ∈ B.transitions := Finset.mem_toList.1 ht
        exact ⟨⟨⟨t.src.isLt, t.dst.isLt⟩, by
            rw [List.length_map]; exact List.length_pos_iff.2 (B.nonempty_label t htB)⟩,
          fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha; exact x.isLt⟩
      · intro p₁ hp₁ p₂ hp₂
        by_cases hidx : p₁.2 = p₂.2
        · exact Or.inl hidx
        · right
          intro hpair
          have h1 := List.mem_iff_getElem.1 hp₁
          have h2 := List.mem_iff_getElem.1 hp₂
          obtain ⟨i₁, hi₁, hg₁⟩ := h1
          obtain ⟨i₂, hi₂, hg₂⟩ := h2
          simp only [List.length_zipIdx] at hi₁ hi₂
          have hp1_eq : p₁ = (transA[i₁]'hi₁, i₁) := by
            rw [← hg₁, List.getElem_zipIdx]; simp
          have hp2_eq : p₂ = (transA[i₂]'hi₂, i₂) := by
            rw [← hg₂, List.getElem_zipIdx]; simp
          have hi12 : i₁ ≠ i₂ := by
            intro heq; apply hidx; rw [hp1_eq, hp2_eq]; exact heq
          have hti₁ : i₁ < trList.length := by simpa [transA] using hi₁
          have hti₂ : i₂ < trList.length := by simpa [transA] using hi₂
          let t₁ := trList[i₁]'hti₁
          let t₂ := trList[i₂]'hti₂
          have ht1_mem : t₁ ∈ B.transitions := Finset.mem_toList.1 (List.getElem_mem hti₁)
          have ht2_mem : t₂ ∈ B.transitions := Finset.mem_toList.1 (List.getElem_mem hti₂)
          have hsrc_eq : t₁.src = t₂.src := by
            have := congrArg Prod.fst hpair
            rw [hp1_eq, hp2_eq] at this
            simp only [transA, List.getElem_map] at this
            exact Fin.ext this
          have hlbl_eq : t₁.label = t₂.label := by
            have := congrArg Prod.snd hpair
            rw [hp1_eq, hp2_eq] at this
            simp only [transA, List.getElem_map] at this
            exact List.map_injective_iff.2 Fin.val_injective this
          have hdst_eq : t₁.dst = t₂.dst := B.deterministic t₁ ht1_mem t₂ ht2_mem hsrc_eq hlbl_eq
          have ht12 : t₁ = t₂ := Transition.ext hsrc_eq hlbl_eq hdst_eq
          have hfin : (⟨i₁, hti₁⟩ : Fin trList.length) = ⟨i₂, hti₂⟩ :=
            (List.nodup_iff_injective_getElem.1 htr_nodup) ht12
          exact hi12 (congrArg Fin.val hfin)
      · rw [hsum_flat, show transA.length = B.transitions.card by simp [transA, trList]]
        rwa [DSA.totalSize_eq, Fintype.card_fin] at hBsz
    -- Show `rawWitnessToDSA inst hv = B` (same init, accept, transitions)!
    let A' := rawWitnessToDSA inst hv
    have hA'_eq : A' = B := by
      have hinit : A'.init = B.init := Fin.ext rfl
      have hacc : A'.accept = B.accept := by
        ext q
        have hq : q.val < nA := q.isLt
        change accA.getD q.val false = true ↔ q ∈ B.accept
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [accA, hq])]
        simp [accA, hq]
      have htr : A'.transitions = B.transitions := by
        ext t
        dsimp only [A', rawWitnessToDSA]
        rw [List.mem_toFinset]
        constructor
        · intro h
          obtain ⟨⟨r, hr⟩, _, hEq⟩ := List.mem_map.1 h
          obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 hr
          have ht₀_eq : t = t₀ := by
            rw [← hEq]
            refine Transition.ext (Fin.ext rfl) ?_ (Fin.ext rfl)
            apply List.ext_getElem (by simp)
            intro i hi₁ hi₂; apply Fin.ext; simp
          rw [ht₀_eq]; exact Finset.mem_toList.1 ht₀
        · intro htB
          refine List.mem_map.2 ⟨⟨((t.src.val, t.label.map Fin.val), t.dst.val),
            List.mem_map.2 ⟨t, Finset.mem_toList.2 htB, rfl⟩⟩, List.mem_attach _ _, ?_⟩
          refine Transition.ext (Fin.ext rfl) ?_ (Fin.ext rfl)
          apply List.ext_getElem (by simp)
          intro i hi₁ hi₂; apply Fin.ext; simp
      have hdsa_ext : ∀ {X Y : DSA (Fin inst.numAlpha) (Fin (Fintype.card Q))},
          X.init = Y.init → X.accept = Y.accept → X.transitions = Y.transitions → X = Y := by
        rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ rfl rfl rfl; rfl
      exact hdsa_ext hinit hacc htr
    have hcheck : checkDSAMin (inst, w) = true := by
      dsimp only [checkDSAMin]
      rw [hkcap_eq, hmin_eq]
      have hnot : ¬ dfaCompleteSizeBound inst ≤ inst.k := by omega
      simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, hv, Bool.true_and,
        List.all_eq_true, decide_eq_true_eq]
      intro r hr
      obtain ⟨word, rfl⟩ := (mem_computeProdReach_iff inst hv r).1 hr
      obtain ⟨_, _, _, haccT⟩ := rawWitnessToDSA_spec inst hv
      have hiff : inst.accept.getD (inst.toDFA.eval word).val false = true ↔
          ((encodeTrackState hv (A'.trackingDFA.eval word)).1 &&
            w.2.1.getD (encodeTrackState hv (A'.trackingDFA.eval word)).2.1 false) = true := by
        rw [← DSAMinInstance.mem_toDFA_accept, ← DFA.mem_accepts, ← hBlang, ← hA'_eq,
          ← DSA.trackingDFA_accepts A', DFA.mem_accepts, haccT]
      cases h1 : inst.accept.getD (inst.toDFA.eval word).val false <;>
        cases h2 : ((encodeTrackState hv (A'.trackingDFA.eval word)).1 &&
          w.2.1.getD (encodeTrackState hv (A'.trackingDFA.eval word)).2.1 false) <;>
        simp_all
    -- Polynomial length bound on `encRawDSAWitness w` in `(encDSAMinInstance inst).length`.
    refine ⟨w, hcheck, ?_⟩
    have hnumA_le : inst.numAlpha ≤ (encDSAMinInstance inst).length := by
      have h1 : (encUnary inst.numAlpha).length ≤ (encDSAMinInstance inst).length := by
        simp only [encDSAMinInstance, Function.Embedding.coeFn_mk, encDSAMinTuple, toDSAMinTuple,
          length_encPair]
        omega
      simpa only [encUnary_apply, List.length_replicate] using h1
    have htab_le : inst.table.length ≤ (encDSAMinInstance inst).length := by
      have h1 : (encList (encList encUnary) inst.table).length ≤
          (encDSAMinInstance inst).length := by
        simp only [encDSAMinInstance, Function.Embedding.coeFn_mk, encDSAMinTuple, toDSAMinTuple,
          length_encPair]
        omega
      exact (SizedListEncoding.length_le (encA := encList encUnary) inst.table).trans h1
    generalize (encDSAMinInstance inst).length = N at hnumA_le htab_le ⊢
    have hnumS_le : inst.numStates ≤ N + 1 := by
      dsimp only [DSAMinInstance.numStates]; omega
    have hbound_le : dfaCompleteSizeBound inst ≤ (N + 1) + 2 * ((N + 1) * N) := by
      dsimp only [dfaCompleteSizeBound]
      have h1 := Nat.mul_le_mul hnumS_le hnumA_le
      have h2 : 2 * inst.numStates * inst.numAlpha = 2 * (inst.numStates * inst.numAlpha) := by ring
      omega
    have hk_le : inst.k ≤ 3 * (N + 2) ^ 2 := by
      have h1 : 3 * (N + 2) ^ 2 = (N + 1) + 2 * ((N + 1) * N) + (N ^ 2 + 9 * N + 11) := by ring
      omega
    have hnA_le : nA ≤ inst.k := by rw [DSA.totalSize_eq, Fintype.card_fin] at hBsz; omega
    have htr_len_le : transA.length ≤ inst.k := by
      rw [show transA.length = B.transitions.card by simp [transA, trList]]
      rw [DSA.totalSize_eq, Fintype.card_fin] at hBsz; omega
    have htr_elem : ∀ r ∈ transA,
        (encRawTrans r).length ≤ 6 * inst.k + 2 * (inst.k * (2 * N + 1)) + 5 := by
      intro r hr
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
      have htB : t ∈ B.transitions := Finset.mem_toList.1 ht
      have hlen_t : t.label.length ≤ inst.k := by
        have h1 : t.label.length ≤ ∑ s ∈ B.transitions, s.label.length :=
          Finset.single_le_sum (f := fun s : Transition _ _ => s.label.length)
            (fun _ _ => Nat.zero_le _) htB
        rw [DSA.totalSize_eq, Fintype.card_fin] at hBsz; omega
      have hlbl_enc : (encList encUnary (t.label.map Fin.val)).length ≤
          t.label.length * (2 * N + 1) := by
        have h := length_encList_le encUnary (t.label.map Fin.val) (b := N) (fun a ha => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
          simp only [encUnary_apply, List.length_replicate]; exact le_trans x.isLt.le hnumA_le)
        simpa only [List.length_map] using h
      have hlbl_enc' : (encList encUnary (t.label.map Fin.val)).length ≤ inst.k * (2 * N + 1) :=
        hlbl_enc.trans (Nat.mul_le_mul_right _ hlen_t)
      have hsrc_le : t.src.val ≤ inst.k := le_trans t.src.isLt.le hnA_le
      have hdst_le : t.dst.val ≤ inst.k := le_trans t.dst.isLt.le hnA_le
      simp only [encRawTrans, length_encPair, encUnary_apply, List.length_replicate]
      omega
    have htransA_enc : (encList encRawTrans transA).length ≤
        inst.k * (2 * (6 * inst.k + 2 * (inst.k * (2 * N + 1)) + 5) + 1) :=
      (length_encList_le encRawTrans transA htr_elem).trans (Nat.mul_le_mul_right _ htr_len_le)
    have hw_enc : (encRawDSAWitness w).length ≤
        8 * inst.k + 6 +
          inst.k * (2 * (6 * inst.k + 2 * (inst.k * (2 * N + 1)) + 5) + 1) := by
      simp only [encRawDSAWitness, w, length_encPair, encUnary_apply, List.length_replicate,
        encBits_apply]
      have hacc_len : accA.length = nA := by simp [accA]
      have hinit_le : initA ≤ nA := B.init.isLt.le
      omega
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X]
    set M := N + 2
    have hM1 : 1 ≤ M := by omega
    have hM2_le : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hM1 (by omega)
    have hM2_le6 : M ^ 2 ≤ M ^ 6 := Nat.pow_le_pow_right hM1 (by omega)
    have hM3_le : 1 ≤ M ^ 3 := Nat.one_le_pow _ _ hM1
    have hM5_le6 : M ^ 5 ≤ M ^ 6 := Nat.pow_le_pow_right hM1 (by omega)
    have hM6_pos : 1 ≤ M ^ 6 := Nat.one_le_pow _ _ hM1
    have h2N : 2 * N + 1 ≤ 2 * M := by omega
    have hmul1 : inst.k * (2 * N + 1) ≤ 6 * M ^ 3 := by
      calc inst.k * (2 * N + 1) ≤ (3 * M ^ 2) * (2 * M) := Nat.mul_le_mul hk_le h2N
        _ = 6 * M ^ 3 := by ring
    have hinner : 2 * (6 * inst.k + 2 * (inst.k * (2 * N + 1)) + 5) + 1 ≤ 71 * M ^ 3 := by
      omega
    have hprod : inst.k * (2 * (6 * inst.k + 2 * (inst.k * (2 * N + 1)) + 5) + 1) ≤
        213 * M ^ 5 := by
      calc inst.k * (2 * (6 * inst.k + 2 * (inst.k * (2 * N + 1)) + 5) + 1)
          ≤ (3 * M ^ 2) * (71 * M ^ 3) := Nat.mul_le_mul hk_le hinner
        _ = 213 * M ^ 5 := by ring
    omega

/-- **Theorem `thm:np-complete` (Upper Bound)**: DSA Minimization is in `NP`. -/
public theorem DSAMinimization_mem_NP :
    DSAMinimization ∈ Cslib.Complexity.NP encDSAMinInstance := by
  obtain ⟨p, hcomp⟩ := checkDSAMin_complete
  exact mem_NP_of_check (p := p) decoderRawDSAWitness computableInPolyTime_checkDSAMin
    checkDSAMin_sound hcomp

end Papers.arxiv_2505_09353
