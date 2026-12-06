module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Ivanashev, "Low Sets and Closure
   Properties of Counting Function Classes", arXiv:2507.04110, https://arxiv.org/abs/2507.04110.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04110.FuncOracle
public import CslibFrontier.Computability.Complexity.Classes.PP.Oracle
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
import CslibFrontier.Computability.Complexity.Classes.Oracle.Substitution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition

/-!
# Prefix Graphs and Relativized / Bounded-Query Complexity Classes

This module constructs the prefix-graph (`pregraph`) equivalence for polynomially length-bounded
function oracles, defines `FP`, `FP_+`, `GapP_+`, and relativized / bounded-query variants of
`P`, `NP`, `#P`, `GapP`, `GapP_+`, and `PP`, and proves constant-query `PP` / `GapP` equivalence
and oracle-substitution transfer lemmas.

## Main definitions

* `Papers.arxiv_2507_04110.pregraph`: `{(x, y) | y <+: outF (f x)}`.
* `Papers.arxiv_2507_04110.FP`, `Papers.arxiv_2507_04110.FPPos`,
  `Papers.arxiv_2507_04110.GapPPos`, and function-oracle / bounded-query classes.

## Main results

* `Papers.arxiv_2507_04110.pregraph_mem_PWithFuncOracle`,
  `Papers.arxiv_2507_04110.computableInPolyTimeWithOracle_of_pregraph`: equivalence between a
  polynomially length-bounded function oracle and its `pregraph` language oracle.
* `Papers.arxiv_2507_04110.mem_PPWithOracleQueries_iff_exists_GapPWithOracleQueries`,
  `Papers.arxiv_2507_04110.mem_PPWithFuncOracleQueries_iff_exists_GapPWithFuncOracleQueries`:
  constant-query `PP` equals positivity of constant-query `GapP`.
-/

public section

namespace Papers.arxiv_2507_04110

open Cslib Cslib.Complexity Cslib.Probability Turing Turing.MultiTapeTM

variable {α β γ : Type}

/-! ### Prefix graph (`pregraph`) of a function -/

/-- The prefix graph `pregraph(f) = {(x, y) | y is a prefix of outF (f x)}` encoded as framed pairs
of bit strings. -/
@[expose] def pregraph (outF : β ↪ List Bool) (f : List Bool → β) : Set (List Bool) :=
  { p | ∃ x y : List Bool, p = encPair encBits encBits (x, y) ∧ y <+: outF (f x) }

theorem mem_pregraph_pair {outF : β ↪ List Bool} {f : List Bool → β} (x y : List Bool) :
    encPair encBits encBits (x, y) ∈ pregraph outF f ↔ y <+: outF (f x) := by
  constructor
  · rintro ⟨x', y', hpair, hpref⟩
    have hxy := (encPair encBits encBits).injective hpair
    cases hxy
    exact hpref
  · intro hpref
    exact ⟨x, y, rfl, hpref⟩

/-- `pregraph(f)` is decided in polynomial time with one query to `f` whenever `f` has polynomially
bounded output length. -/
theorem pregraph_decider_mem_FPWithFuncOracle {outF : β ↪ List Bool} {f : List Bool → β}
    (hbd : PolyBoundedLength outF f) :
    ComputableInPolyTimeWithFuncOracle outF f
      (fun w => @decide (w ∈ pregraph outF f) (Classical.propDecidable _)) encBits encBool := by
  classical
  let D := Decoder.pair Decoder.bits Decoder.bits
  have hdec : ComputableInPolyTime D.decode encBits (encPair encBits encBits) :=
    D.computableInPolyTime
  have hq : ComputableInPolyTimeWithFuncOracle outF f
      (fun w => outF (f (D.decode w).1)) encBits encBits :=
    (computableInPolyTimeWithFuncOracleQueries_query_encoded hbd
      ((ComputableInPolyTime.fst encBits encBits).comp hdec)).computableInPolyTimeWithFuncOracle
  have h1 : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        decide (encPair encBits encBits (D.decode p.1) = p.1))
      (encPair encBits encBits) encBool := by
    have hre : ComputableInPolyTime
        (fun p : List Bool × List Bool => encPair encBits encBits (D.decode p.1))
        (encPair encBits encBits) encBits :=
      (ComputableInPolyTime.of_eq (encIn := encPair encBits encBits) (encOut := encBits)
        fun _ => rfl).comp (hdec.comp (ComputableInPolyTime.fst encBits encBits))
    exact ComputableInPolyTime.decide_eq' hre (ComputableInPolyTime.fst encBits encBits)
  have hl1 : ComputableInPolyTime
      (fun p : List Bool × List Bool => (D.decode p.1).2.length)
      (encPair encBits encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp
      ((ComputableInPolyTime.snd encBits encBits).comp
        (hdec.comp (ComputableInPolyTime.fst encBits encBits)))
  have hl2 : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.length)
      (encPair encBits encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encBits encBits)
  have h2 : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        decide ((D.decode p.1).2.length ≤ p.2.length))
      (encPair encBits encBits) encBool :=
    ComputableInPolyTime.unary_le' hl1 hl2
  have h3 : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        decide (p.2.take (D.decode p.1).2.length = (D.decode p.1).2))
      (encPair encBits encBits) encBool :=
    ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.bitsTake.comp
        ((ComputableInPolyTime.snd encBits encBits).prod hl1))
      ((ComputableInPolyTime.snd encBits encBits).comp
        (hdec.comp (ComputableInPolyTime.fst encBits encBits)))
  have hcheck : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        decide (encPair encBits encBits (D.decode p.1) = p.1) &&
          decide ((D.decode p.1).2.length ≤ p.2.length) &&
          decide (p.2.take (D.decode p.1).2.length = (D.decode p.1).2))
      (encPair encBits encBits) encBool :=
    ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3
  have hres := hq.map_with
    (h := fun w out =>
      decide (encPair encBits encBits (D.decode w) = w) &&
        decide ((D.decode w).2.length ≤ out.length) &&
        decide (out.take (D.decode w).2.length = (D.decode w).2))
    hcheck
  convert hres using 1
  funext w
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨x, y, rfl, hpref⟩
    rw [D.decode_enc]
    obtain ⟨t, ht⟩ := hpref
    refine ⟨⟨rfl, ?_⟩, ?_⟩
    · simp [← ht]
    · simp [← ht]
  · rintro ⟨⟨hw, _⟩, htake⟩
    refine ⟨(D.decode w).1, (D.decode w).2, hw.symm, ?_⟩
    exact ⟨(outF (f (D.decode w).1)).drop (D.decode w).2.length, by
      conv_rhs => rw [← List.take_append_drop (D.decode w).2.length (outF (f (D.decode w).1))]
      rw [htake]⟩

/-- One step of prefix reconstruction against `pregraph(f)`. -/
private def pregraphStep (x acc : List Bool) : WordQueryComp Unit (List Bool) := do
  let b0 ← queryBit (encPair encBits encBits (x, acc ++ [false]))
  if b0 then
    pure (acc ++ [false])
  else
    let b1 ← queryBit (encPair encBits encBits (x, acc ++ [true]))
    if b1 then
      pure (acc ++ [true])
    else
      pure acc

private theorem isOraclePPTOn_pregraphStep :
    IsOraclePPTOn (encPair encBits encBits) encBits
      (fun p : List Bool × List Bool =>
        OracleComp.interpret ProbOracleComp.query (pregraphStep p.1 p.2)) := by
  let E0 := encPair encBits encBits
  let E1 := encPair E0 encBool
  let E2 := encPair E1 encBool
  have hacc0 : ComputableInPolyTime (fun p : List Bool × List Bool => p.2 ++ [false]) E0 encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.snd encBits encBits) (.const [false])
  have hreq0 : ComputableInPolyTime
      (fun p : List Bool × List Bool => encPair encBits encBits (p.1, p.2 ++ [false]))
      E0 encBits :=
    ComputableInPolyTime.encoding_comp ((ComputableInPolyTime.fst encBits encBits).prod hacc0)
  have hx1 : ComputableInPolyTime (fun q : (List Bool × List Bool) × Bool => q.1.1) E1 encBits :=
    (ComputableInPolyTime.fst encBits encBits).comp (ComputableInPolyTime.fst E0 encBool)
  have hacc1 : ComputableInPolyTime (fun q : (List Bool × List Bool) × Bool => q.1.2) E1 encBits :=
    (ComputableInPolyTime.snd encBits encBits).comp (ComputableInPolyTime.fst E0 encBool)
  have hreq1 : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × Bool =>
        encPair encBits encBits (q.1.1, q.1.2 ++ [true])) E1 encBits :=
    ComputableInPolyTime.encoding_comp
      (hx1.prod (ComputableInPolyTime.bitsAppend hacc1 (.const [true])))
  have hacc2 : ComputableInPolyTime
      (fun r : ((List Bool × List Bool) × Bool) × Bool => r.1.1.2) E2 encBits :=
    hacc1.comp (ComputableInPolyTime.fst E1 encBool)
  have hbranch2 : IsOraclePPTOn (Operation := Unit) E2 encBits
      (fun r : ((List Bool × List Bool) × Bool) × Bool =>
        if r.2 then pure (r.1.1.2 ++ [true]) else pure r.1.1.2) :=
    IsOraclePPTOn.cond (ComputableInPolyTime.snd E1 encBool)
      (ComputableInPolyTime.bitsAppend hacc2 (.const [true])).isOraclePPTOn
      hacc2.isOraclePPTOn
  have hbranch1 : IsOraclePPTOn (Operation := Unit) E1 encBits
      (fun q : (List Bool × List Bool) × Bool =>
        if q.2 then pure (q.1.2 ++ [false])
        else OracleComp.interpret ProbOracleComp.query
          (queryBit (encPair encBits encBits (q.1.1, q.1.2 ++ [true])) >>=
            fun b1 => if b1 then pure (q.1.2 ++ [true]) else pure q.1.2)) := by
    refine IsOraclePPTOn.cond (ComputableInPolyTime.snd E0 encBool)
      (ComputableInPolyTime.bitsAppend hacc1 (.const [false])).isOraclePPTOn ?_
    have hq1 := (isOraclePPTOn_queryBit hreq1).bind_with
      (second := fun (q : (List Bool × List Bool) × Bool) (b1 : Bool) =>
        if b1 then pure (q.1.2 ++ [true]) else pure q.1.2) hbranch2
    convert hq1 using 2 with q
    simp only [OracleComp.interpret_bind]
    congr 1 with b1
    cases b1 <;> rfl
  have hbind := (isOraclePPTOn_queryBit hreq0).bind_with
    (second := fun (p : List Bool × List Bool) (b0 : Bool) =>
      if b0 then pure (p.2 ++ [false])
      else OracleComp.interpret ProbOracleComp.query
        (queryBit (encPair encBits encBits (p.1, p.2 ++ [true])) >>=
          fun b1 => if b1 then pure (p.2 ++ [true]) else pure p.2)) hbranch1
  convert hbind using 2 with p
  unfold pregraphStep
  simp only [OracleComp.interpret_bind]
  congr 1 with b0
  cases b0 <;> rfl

/-- Every polynomially length-bounded function `f` is computable in polynomial time relative to
its `pregraph` language oracle. -/
theorem computableInPolyTimeWithOracle_of_pregraph {outF : β ↪ List Bool}
    {f : List Bool → β} (D : Decoder outF) (hbd : PolyBoundedLength outF f) :
    ComputableInPolyTimeWithOracle (pregraph outF f) f encBits outF := by
  classical
  obtain ⟨p, hp⟩ := hbd
  have hcount : ComputableInPolyTime (fun x : List Bool => p.eval x.length) encBits encUnary := by
    fun_prop
  have hit := IsOraclePPTOn.iterateWith_spec (input := encBits) (stateEncoding := encBits)
    (count := fun x : List Bool => p.eval x.length) (initial := fun _ => [])
    (step := fun x s => OracleComp.interpret ProbOracleComp.query (pregraphStep x s))
    hcount (by fun_prop) isOraclePPTOn_pregraphStep
    (fun _ i s => s.length ≤ i) (fun _ => le_rfl)
    (fun x i s _ hs next hnext => by
      simp only [pregraphStep, OracleComp.interpret_bind] at hnext
      obtain ⟨b0, -, hnext⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
      cases b0 with
      | true =>
        simp only [↓reduceIte, OracleComp.interpret_pure] at hnext
        rw [OracleComp.eq_of_mem_supportWith_pure hnext]
        simp; omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_bind] at hnext
        obtain ⟨b1, -, hnext⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        cases b1 with
        | true =>
          simp only [↓reduceIte, OracleComp.interpret_pure] at hnext
          rw [OracleComp.eq_of_mem_supportWith_pure hnext]
          simp; omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_pure] at hnext
          rw [OracleComp.eq_of_mem_supportWith_pure hnext]
          omega)
    hcount.polyBounded (fun _ _ _ hi hs => by simpa [encBits_apply] using hs.trans hi)
  have hrec : ComputableInPolyTimeWithOracle (pregraph outF f) (fun x => outF (f x))
      encBits encBits := by
    refine ⟨fun x => OracleComp.iterate (p.eval x.length) (pregraphStep x) [],
      by simpa only [OracleComp.interpret_iterate] using hit.1, fun x => ?_⟩
    rw [OracleComp.interpret_id_iterate]
    have htake : ∀ n,
        ((fun s => OracleComp.interpret (m := Id) (languageOracle (pregraph outF f))
          (pregraphStep x s))^[n] []) = (outF (f x)).take n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih]
        unfold pregraphStep
        simp only [OracleComp.interpret_bind, interpret_queryBit, mem_pregraph_pair]
        change OracleComp.interpret (m := Id) (languageOracle (pregraph outF f))
          (if decide ((outF (f x)).take n ++ [false] <+: outF (f x)) = true then
            pure ((outF (f x)).take n ++ [false])
          else do
            let b1 ← queryBit (encPair encBits encBits (x, (outF (f x)).take n ++ [true]))
            if b1 = true then pure ((outF (f x)).take n ++ [true])
            else pure ((outF (f x)).take n)) = (outF (f x)).take (n + 1)
        by_cases hlt : n < (outF (f x)).length
        · have hstep : (outF (f x)).take (n + 1) =
              (outF (f x)).take n ++ [(outF (f x))[n]] :=
            List.take_succ_eq_append_getElem hlt
          have hpref_true : (outF (f x)).take n ++ [(outF (f x))[n]] <+: outF (f x) := by
            rw [← hstep]; exact List.take_prefix _ _
          have hpref_ne : ∀ b : Bool, b ≠ (outF (f x))[n] →
              ¬((outF (f x)).take n ++ [b] <+: outF (f x)) := by
            rintro b hne ⟨t, ht⟩
            have hget := congrArg (fun l => l[n]?) ht
            have hlen : ((outF (f x)).take n).length = n := List.length_take_of_le hlt.le
            have hlen1 : ((outF (f x)).take n ++ [b]).length = n + 1 := by simp [hlen]
            rw [List.getElem?_append_left (by omega : n < ((outF (f x)).take n ++ [b]).length),
              List.getElem?_append_right (by omega : ((outF (f x)).take n).length ≤ n),
              hlen, Nat.sub_self, List.getElem?_cons_zero, List.getElem?_eq_getElem hlt] at hget
            exact hne (Option.some.inj hget)
          cases hb : (outF (f x))[n] with
          | false =>
            have h0 : (outF (f x)).take n ++ [false] <+: outF (f x) := hb ▸ hpref_true
            rw [decide_eq_true h0]
            change (outF (f x)).take n ++ [false] = (outF (f x)).take (n + 1)
            rw [hstep, hb]
          | true =>
            have h0 : ¬((outF (f x)).take n ++ [false] <+: outF (f x)) :=
              hpref_ne false (by simp [hb])
            have h1 : (outF (f x)).take n ++ [true] <+: outF (f x) := hb ▸ hpref_true
            rw [decide_eq_false h0]
            simp only [Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_bind,
              interpret_queryBit, mem_pregraph_pair]
            change OracleComp.interpret (m := Id) (languageOracle (pregraph outF f))
              (if decide ((outF (f x)).take n ++ [true] <+: outF (f x)) = true then
                pure ((outF (f x)).take n ++ [true])
              else pure ((outF (f x)).take n)) = (outF (f x)).take (n + 1)
            rw [decide_eq_true h1]
            change (outF (f x)).take n ++ [true] = (outF (f x)).take (n + 1)
            rw [hstep, hb]
        · have hge : (outF (f x)).length ≤ n := Nat.le_of_not_lt hlt
          have hlen_eq : ((outF (f x)).take n).length = (outF (f x)).length := by
            rw [List.length_take, Nat.min_eq_right hge]
          have hno : ∀ b : Bool, ¬((outF (f x)).take n ++ [b] <+: outF (f x)) := by
            intro b hpref
            have hle := hpref.length_le
            simp [hlen_eq] at hle
          rw [decide_eq_false (hno false)]
          simp only [Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_bind, interpret_queryBit,
            mem_pregraph_pair]
          change OracleComp.interpret (m := Id) (languageOracle (pregraph outF f))
            (if decide ((outF (f x)).take n ++ [true] <+: outF (f x)) = true then
              pure ((outF (f x)).take n ++ [true])
            else pure ((outF (f x)).take n)) = (outF (f x)).take (n + 1)
          rw [decide_eq_false (hno true)]
          change (outF (f x)).take n = (outF (f x)).take (n + 1)
          rw [List.take_of_length_le hge, List.take_of_length_le (by omega)]
    rw [htake, List.take_of_length_le (hp x)]
  have hdec := hrec.map D.computableInPolyTime
  convert hdec using 1
  funext x
  exact (D.decode_enc (f x)).symm

/-! ### Function classes and relativized/bounded-query complexity classes -/

/-- `FP`: integer-valued polynomial-time computable functions (`Σ* → ℤ`). -/
@[expose] def FP (enc : α ↪ List Bool) : Set (α → ℤ) :=
  { f | ComputableInPolyTime f enc encIntBin }

/-- `FP_+`: non-negative integer-valued polynomial-time computable functions (`Σ* → ℕ`). -/
@[expose] def FPPos (enc : α ↪ List Bool) : Set (α → ℕ) :=
  { f | ComputableInPolyTime f enc encNat }

/-- `FP^A`: integer-valued functions computable in polynomial time relative to `A`. -/
@[expose] def FPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (α → ℤ) :=
  { f | ComputableInPolyTimeWithOracle A f enc encIntBin }

/-- `FP_+^A`: non-negative functions computable in polynomial time relative to `A`. -/
@[expose] def FPPosWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (α → ℕ) :=
  { f | ComputableInPolyTimeWithOracle A f enc encNat }

/-- `FP^f`: integer-valued functions computable in polynomial time relative to function `f`. -/
@[expose] def FPWithFuncOracle (outF : β ↪ List Bool) (f : List Bool → β)
    (enc : α ↪ List Bool) : Set (α → ℤ) :=
  { g | ComputableInPolyTimeWithFuncOracle outF f g enc encIntBin }

/-- `FP_+^f`: non-negative functions computable in polynomial time relative to function `f`. -/
@[expose] def FPPosWithFuncOracle (outF : β ↪ List Bool) (f : List Bool → β)
    (enc : α ↪ List Bool) : Set (α → ℕ) :=
  { g | ComputableInPolyTimeWithFuncOracle outF f g enc encNat }

/-- `FP^{f[r]}`: integer-valued functions computable in polynomial time with at most `r(|x|)`
queries to `f`. -/
@[expose] def FPWithFuncOracleQueries (outF : β ↪ List Bool) (f : List Bool → β) (r : ℕ → ℕ)
    (enc : α ↪ List Bool) : Set (α → ℤ) :=
  { g | ComputableInPolyTimeWithFuncOracleQueries outF f r g enc encIntBin }

/-- `FP_+^{f[r]}`: non-negative functions computable in polynomial time with at most `r(|x|)`
queries to `f`. -/
@[expose] def FPPosWithFuncOracleQueries (outF : β ↪ List Bool) (f : List Bool → β) (r : ℕ → ℕ)
    (enc : α ↪ List Bool) : Set (α → ℕ) :=
  { g | ComputableInPolyTimeWithFuncOracleQueries outF f r g enc encNat }

/-- `GapP_+`: non-negative `GapP` functions represented on `ℕ`. -/
@[expose] def GapPPos (enc : α ↪ List Bool) : Set (α → ℕ) :=
  { f | (fun a => (f a : ℤ)) ∈ GapP enc }

/-- `GapP_+^A`: non-negative `GapP^A` functions represented on `ℕ`. -/
@[expose] def GapPPosWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (α → ℕ) :=
  { f | (fun a => (f a : ℤ)) ∈ GapPWithOracle A enc }

/-- `P^f`: languages decided in polynomial time relative to a function oracle `f`. -/
@[expose] def PWithFuncOracle (outF : β ↪ List Bool) (f : List Bool → β)
    (enc : α ↪ List Bool) : Set (Set α) :=
  { L | ∃ g : α → Bool, ComputableInPolyTimeWithFuncOracle outF f g enc encBool ∧
      ∀ a, a ∈ L ↔ g a = true }

/-- `NP^f`: nondeterministic polynomial time relative to a function oracle `f`. -/
@[expose] def NPWithFuncOracle (outF : β ↪ List Bool) (f : List Bool → β)
    (enc : α ↪ List Bool) : Set (Set α) :=
  { L | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
      ComputableInPolyTimeWithFuncOracle outF f V (encPair enc encBits) encBool ∧
      ∀ a, a ∈ L ↔ ∃ w : List Bool, w.length = p.eval (enc a).length ∧ V (a, w) = true }

/-- `NP^{A[r]}`: `NP` relative to language `A` with at most `r` queries per witness path. -/
@[expose] def NPWithOracleQueries (A : Set (List Bool)) (r : ℕ → ℕ) (enc : α ↪ List Bool) :
    Set (Set α) :=
  { L | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
      ComputableInPolyTimeWithOracleQueries A r V (encPair enc encBits) encBool ∧
      ∀ a, a ∈ L ↔ ∃ w : List Bool, w.length = p.eval (enc a).length ∧ V (a, w) = true }

/-- `NP^{f[r]}`: `NP` relative to function `f` with at most `r` queries per witness path. -/
@[expose] def NPWithFuncOracleQueries (outF : β ↪ List Bool) (f : List Bool → β) (r : ℕ → ℕ)
    (enc : α ↪ List Bool) : Set (Set α) :=
  { L | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
      ComputableInPolyTimeWithFuncOracleQueries outF f r V (encPair enc encBits) encBool ∧
      ∀ a, a ∈ L ↔ ∃ w : List Bool, w.length = p.eval (enc a).length ∧ V (a, w) = true }

/-- `#P^f`: counting accepting witnesses of a verifier relative to a function oracle `f`. -/
@[expose] def SharpPWithFuncOracle (outF : β ↪ List Bool) (f : List Bool → β)
    (enc : α ↪ List Bool) : Set (α → ℕ) :=
  { g | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
      ComputableInPolyTimeWithFuncOracle outF f V (encPair enc encBits) encBool ∧
      ∀ a, g a = acceptCount V a (p.eval (enc a).length) }

/-- `#P^{A[r]}`: counting accepting witnesses with at most `r` queries to `A` per witness path. -/
@[expose] def SharpPWithOracleQueries (A : Set (List Bool)) (r : ℕ → ℕ) (enc : α ↪ List Bool) :
    Set (α → ℕ) :=
  { g | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
      ComputableInPolyTimeWithOracleQueries A r V (encPair enc encBits) encBool ∧
      ∀ a, g a = acceptCount V a (p.eval (enc a).length) }

/-- `#P^{f[r]}`: counting accepting witnesses with at most `r` queries to `f` per witness path. -/
@[expose] def SharpPWithFuncOracleQueries (outF : β ↪ List Bool) (f : List Bool → β) (r : ℕ → ℕ)
    (enc : α ↪ List Bool) : Set (α → ℕ) :=
  { g | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
      ComputableInPolyTimeWithFuncOracleQueries outF f r V (encPair enc encBits) encBool ∧
      ∀ a, g a = acceptCount V a (p.eval (enc a).length) }

/-- `GapP^f`: differences of two `#P^f` functions. -/
@[expose] def GapPWithFuncOracle (outF : β ↪ List Bool) (f : List Bool → β)
    (enc : α ↪ List Bool) : Set (α → ℤ) :=
  { g | ∃ f₁ ∈ SharpPWithFuncOracle outF f enc, ∃ f₂ ∈ SharpPWithFuncOracle outF f enc,
      ∀ a, g a = (f₁ a : ℤ) - f₂ a }

/-- `GapP_+^f`: non-negative `GapP^f` functions represented on `ℕ`. -/
@[expose] def GapPPosWithFuncOracle (outF : β ↪ List Bool) (f : List Bool → β)
    (enc : α ↪ List Bool) : Set (α → ℕ) :=
  { g | (fun a => (g a : ℤ)) ∈ GapPWithFuncOracle outF f enc }

/-- `GapP^{A[r]}`: differences of two `#P^{A[r]}` functions. -/
@[expose] def GapPWithOracleQueries (A : Set (List Bool)) (r : ℕ → ℕ) (enc : α ↪ List Bool) :
    Set (α → ℤ) :=
  { g | ∃ f₁ ∈ SharpPWithOracleQueries A r enc, ∃ f₂ ∈ SharpPWithOracleQueries A r enc,
      ∀ a, g a = (f₁ a : ℤ) - f₂ a }

/-- `GapP^{f[r]}`: differences of two `#P^{f[r]}` functions. -/
@[expose] def GapPWithFuncOracleQueries (outF : β ↪ List Bool) (f : List Bool → β) (r : ℕ → ℕ)
    (enc : α ↪ List Bool) : Set (α → ℤ) :=
  { g | ∃ f₁ ∈ SharpPWithFuncOracleQueries outF f r enc,
      ∃ f₂ ∈ SharpPWithFuncOracleQueries outF f r enc,
      ∀ a, g a = (f₁ a : ℤ) - f₂ a }

/-- `PP^f`: strict majority relative to a function oracle `f`. -/
@[expose] def PPWithFuncOracle (outF : β ↪ List Bool) (f : List Bool → β)
    (enc : α ↪ List Bool) : Set (Set α) :=
  { L | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
      ComputableInPolyTimeWithFuncOracle outF f V (encPair enc encBits) encBool ∧
      DecidesByMajority enc p V L }

/-- `PP^{A[r]}`: strict majority relative to `A` with at most `r` queries per witness path. -/
@[expose] def PPWithOracleQueries (A : Set (List Bool)) (r : ℕ → ℕ) (enc : α ↪ List Bool) :
    Set (Set α) :=
  { L | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
      ComputableInPolyTimeWithOracleQueries A r V (encPair enc encBits) encBool ∧
      DecidesByMajority enc p V L }

/-- `PP^{f[r]}`: strict majority relative to `f` with at most `r` queries per witness path. -/
@[expose] def PPWithFuncOracleQueries (outF : β ↪ List Bool) (f : List Bool → β) (r : ℕ → ℕ)
    (enc : α ↪ List Bool) : Set (Set α) :=
  { L | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
      ComputableInPolyTimeWithFuncOracleQueries outF f r V (encPair enc encBits) encBool ∧
      DecidesByMajority enc p V L }

/-! ### Membership and equivalence lemmas for query-bounded and positive classes -/

theorem mem_FPWithFuncOracleQueries_iff {outF : β ↪ List Bool} {f : List Bool → β} {r : ℕ → ℕ}
    {enc : α ↪ List Bool} {g : α → ℤ} :
    g ∈ FPWithFuncOracleQueries outF f r enc ↔
      ComputableInPolyTimeWithFuncOracleQueries outF f r g enc encIntBin := Iff.rfl

theorem mem_FPPosWithFuncOracleQueries_iff {outF : β ↪ List Bool} {f : List Bool → β} {r : ℕ → ℕ}
    {enc : α ↪ List Bool} {g : α → ℕ} :
    g ∈ FPPosWithFuncOracleQueries outF f r enc ↔
      ComputableInPolyTimeWithFuncOracleQueries outF f r g enc encNat := Iff.rfl

theorem mem_GapPPos_iff {enc : α ↪ List Bool} {f : α → ℕ} :
    f ∈ GapPPos enc ↔ (fun a => (f a : ℤ)) ∈ GapP enc := Iff.rfl

theorem mem_GapPPosWithOracle_iff {A : Set (List Bool)} {enc : α ↪ List Bool} {f : α → ℕ} :
    f ∈ GapPPosWithOracle A enc ↔ (fun a => (f a : ℤ)) ∈ GapPWithOracle A enc := Iff.rfl

theorem NPWithOracleQueries_eq_funcOracleQueries (A : Set (List Bool)) (r : ℕ → ℕ)
    (enc : α ↪ List Bool) :
    NPWithOracleQueries A r enc =
      NPWithFuncOracleQueries encBool
        (fun w => @decide (w ∈ A) (Classical.propDecidable _)) r enc := by
  ext L
  simp only [NPWithOracleQueries, NPWithFuncOracleQueries, Set.mem_ofPred_eq,
    computableInPolyTimeWithOracleQueries_iff_funcOracleQueries]

theorem SharpPWithOracleQueries_eq_funcOracleQueries (A : Set (List Bool)) (r : ℕ → ℕ)
    (enc : α ↪ List Bool) :
    SharpPWithOracleQueries A r enc =
      SharpPWithFuncOracleQueries encBool
        (fun w => @decide (w ∈ A) (Classical.propDecidable _)) r enc := by
  ext g
  simp only [SharpPWithOracleQueries, SharpPWithFuncOracleQueries, Set.mem_ofPred_eq,
    computableInPolyTimeWithOracleQueries_iff_funcOracleQueries]

/-! ### Constant-query `selectVerifier` and `PP` / `GapP` equivalence -/

/-- Padding a constant-query function-oracle verifier keeps the same constant query bound by
checking the all-false tail before invoking the oracle verifier. -/
theorem computableInPolyTimeWithFuncOracleQueries_padVerifier {outF : β ↪ List Bool}
    {f : List Bool → β} {enc : α ↪ List Bool} {q : ℕ}
    {len : α → ℕ} {V : α × List Bool → Bool}
    (hlen : ComputableInPolyTime len enc encUnary)
    (hV : ComputableInPolyTimeWithFuncOracleQueries outF f (fun _ => q) V
      (encPair enc encBits) encBool) :
    ComputableInPolyTimeWithFuncOracleQueries outF f (fun _ => q) (padVerifier len V)
      (encPair enc encBits) encBool := by
  let hcond : ComputableInPolyTime
      (fun x : α × List Bool => allFalseVerifier (x.1, x.2.drop (len x.1)))
      (encPair enc encBits) encBool :=
    computableInPolyTime_allFalseVerifier.comp (by fun_prop)
  have h1 : ComputableInPolyTimeWithFuncOracleQueries outF f (fun _ => q)
      (fun x : α × List Bool => V (x.1, x.2.take (len x.1)))
      (encPair enc encBits) encBool :=
    hV.preprocess_const (by fun_prop)
  have h2 : ComputableInPolyTimeWithFuncOracleQueries outF f (fun _ => q)
      (fun _ : α × List Bool => false) (encPair enc encBits) encBool :=
    ComputableInPolyTimeWithFuncOracleQueries.of_polyTime (.const false)
  have h := ComputableInPolyTimeWithFuncOracleQueries.cond hcond h1 h2
  convert h using 1
  funext x
  unfold padVerifier andVerifier
  cases allFalseVerifier (x.1, x.2.drop (len x.1)) <;> simp

/-- Selecting between two constant-query function-oracle verifiers on the first witness bit
executes only the chosen branch, preserving the constant query bound `q`. -/
theorem computableInPolyTimeWithFuncOracleQueries_selectVerifier {outF : β ↪ List Bool}
    {f : List Bool → β} {enc : α ↪ List Bool} {q : ℕ}
    {V₀ V₁ : α × List Bool → Bool}
    (h₀ : ComputableInPolyTimeWithFuncOracleQueries outF f (fun _ => q) V₀
      (encPair enc encBits) encBool)
    (h₁ : ComputableInPolyTimeWithFuncOracleQueries outF f (fun _ => q) V₁
      (encPair enc encBits) encBool) :
    ComputableInPolyTimeWithFuncOracleQueries outF f (fun _ => q) (selectVerifier V₀ V₁)
      (encPair enc encBits) encBool := by
  have hcond : ComputableInPolyTime (fun x : α × List Bool => x.2.headD false)
      (encPair enc encBits) encBool := by fun_prop
  have h := ComputableInPolyTimeWithFuncOracleQueries.cond hcond
    (h₁.preprocess_const (h := fun x : α × List Bool => (x.1, x.2.tail)) (by fun_prop))
    (h₀.preprocess_const (h := fun x : α × List Bool => (x.1, x.2.tail)) (by fun_prop))
  convert h using 1
  funext x
  rfl

/-- Constant-query `PP^{f[q]}` equals positivity of a constant-query `GapP^{f[q]}` function. -/
theorem mem_PPWithFuncOracleQueries_iff_exists_GapPWithFuncOracleQueries
    {outF : β ↪ List Bool} {f : List Bool → β} {enc : α ↪ List Bool} {q : ℕ} {L : Set α} :
    L ∈ PPWithFuncOracleQueries outF f (fun _ => q) enc ↔
      ∃ g ∈ GapPWithFuncOracleQueries outF f (fun _ => q) enc, ∀ a, a ∈ L ↔ 0 < g a := by
  constructor
  · rintro ⟨p, V, hV, hL⟩
    let f₁ a := acceptCount V a (p.eval (enc a).length)
    let f₂ a := acceptCount (fun x => !V x) a (p.eval (enc a).length)
    refine ⟨fun a => (f₁ a : ℤ) - f₂ a,
      ⟨f₁, ⟨p, V, hV, fun _ => rfl⟩,
        f₂, ⟨p, _, hV.map ComputableInPolyTime.bool_not, fun _ => rfl⟩,
        fun _ => rfl⟩, fun a => ?_⟩
    have htotal := acceptCount_add_acceptCount_not V a (p.eval (enc a).length)
    rw [hL a]
    dsimp only [f₁, f₂]
    lia
  · rintro ⟨g, ⟨f₁, ⟨p, V₁, h₁, hf₁⟩, f₂, ⟨p₂, V₂, h₂, hf₂⟩, hg⟩, hL⟩
    let W₁ := padVerifier (fun a => p.eval (enc a).length) V₁
    let W₂ := padVerifier (fun a => p₂.eval (enc a).length) V₂
    refine ⟨p + p₂ + 1, selectVerifier W₁ (fun x => !W₂ x),
      computableInPolyTimeWithFuncOracleQueries_selectVerifier
        (computableInPolyTimeWithFuncOracleQueries_padVerifier (by fun_prop) h₁)
        ((computableInPolyTimeWithFuncOracleQueries_padVerifier (by fun_prop) h₂).map
          ComputableInPolyTime.bool_not), fun a => ?_⟩
    have htotal := acceptCount_add_acceptCount_not W₂ a ((p + p₂).eval (enc a).length)
    rw [Polynomial.eval_add, acceptCount_padVerifier_of_le _ _ (Nat.le_add_left _ _), ← hf₂]
      at htotal
    rw [hL a, hg a, Polynomial.eval_add, Polynomial.eval_one, acceptCount_selectVerifier,
      Polynomial.eval_add, acceptCount_padVerifier_of_le _ _ (Nat.le_add_right _ _), ← hf₁,
      pow_succ]
    lia

/-- Constant-query `PP^{A[q]}` equals positivity of a constant-query `GapP^{A[q]}` function. -/
theorem mem_PPWithOracleQueries_iff_exists_GapPWithOracleQueries
    {A : Set (List Bool)} {enc : α ↪ List Bool} {q : ℕ} {L : Set α} :
    L ∈ PPWithOracleQueries A (fun _ => q) enc ↔
      ∃ g ∈ GapPWithOracleQueries A (fun _ => q) enc, ∀ a, a ∈ L ↔ 0 < g a := by
  classical
  have hPP : PPWithOracleQueries A (fun _ => q) enc =
      PPWithFuncOracleQueries encBool (fun w => decide (w ∈ A)) (fun _ => q) enc := by
    ext M
    simp only [PPWithOracleQueries, PPWithFuncOracleQueries, Set.mem_ofPred_eq,
      computableInPolyTimeWithOracleQueries_iff_funcOracleQueries]
  have hGap : GapPWithOracleQueries A (fun _ => q) enc =
      GapPWithFuncOracleQueries encBool (fun w => decide (w ∈ A)) (fun _ => q) enc := by
    ext g
    simp only [GapPWithOracleQueries, GapPWithFuncOracleQueries, SharpPWithOracleQueries,
      SharpPWithFuncOracleQueries, Set.mem_ofPred_eq,
      computableInPolyTimeWithOracleQueries_iff_funcOracleQueries]
  rw [hPP, hGap]
  exact mem_PPWithFuncOracleQueries_iff_exists_GapPWithFuncOracleQueries

/-- `PP^f` equals positivity of a `GapP^f` function. -/
theorem mem_PPWithFuncOracle_iff_exists_GapPWithFuncOracle
    {outF : β ↪ List Bool} {f : List Bool → β} {enc : α ↪ List Bool} {L : Set α} :
    L ∈ PPWithFuncOracle outF f enc ↔
      ∃ g ∈ GapPWithFuncOracle outF f enc, ∀ a, a ∈ L ↔ 0 < g a := by
  constructor
  · rintro ⟨p, V, hV, hL⟩
    let f₁ a := acceptCount V a (p.eval (enc a).length)
    let f₂ a := acceptCount (fun x => !V x) a (p.eval (enc a).length)
    refine ⟨fun a => (f₁ a : ℤ) - f₂ a,
      ⟨f₁, ⟨p, V, hV, fun _ => rfl⟩,
        f₂, ⟨p, _, hV.map ComputableInPolyTime.bool_not, fun _ => rfl⟩,
        fun _ => rfl⟩, fun a => ?_⟩
    have htotal := acceptCount_add_acceptCount_not V a (p.eval (enc a).length)
    rw [hL a]
    dsimp only [f₁, f₂]
    lia
  · rintro ⟨g, ⟨f₁, ⟨p, V₁, h₁, hf₁⟩, f₂, ⟨p₂, V₂, h₂, hf₂⟩, hg⟩, hL⟩
    let W₁ := padVerifier (fun a => p.eval (enc a).length) V₁
    let W₂ := padVerifier (fun a => p₂.eval (enc a).length) V₂
    have hpad : ∀ {len : α → ℕ} {V : α × List Bool → Bool},
        ComputableInPolyTime len enc encUnary →
        ComputableInPolyTimeWithFuncOracle outF f V (encPair enc encBits) encBool →
        ComputableInPolyTimeWithFuncOracle outF f (padVerifier len V)
          (encPair enc encBits) encBool := by
      intro len V hlen hV
      have hcond : ComputableInPolyTime
          (fun x : α × List Bool => allFalseVerifier (x.1, x.2.drop (len x.1)))
          (encPair enc encBits) encBool :=
        computableInPolyTime_allFalseVerifier.comp (by fun_prop)
      have h := ComputableInPolyTimeWithFuncOracle.cond hcond
        (hV.preprocess (h := fun x : α × List Bool => (x.1, x.2.take (len x.1))) (by fun_prop))
        (.of_polyTime (.const false))
      convert h using 1
      funext x
      unfold padVerifier andVerifier
      cases allFalseVerifier (x.1, x.2.drop (len x.1)) <;> simp
    have hcondSel : ComputableInPolyTime (fun x : α × List Bool => x.2.headD false)
        (encPair enc encBits) encBool := by fun_prop
    have hp1 : ComputableInPolyTime (fun a : α => p.eval (enc a).length) enc encUnary := by
      fun_prop
    have hp2 : ComputableInPolyTime (fun a : α => p₂.eval (enc a).length) enc encUnary := by
      fun_prop
    have hsel : ComputableInPolyTimeWithFuncOracle outF f (selectVerifier W₁ (fun x => !W₂ x))
        (encPair enc encBits) encBool := by
      have h := ComputableInPolyTimeWithFuncOracle.cond hcondSel
        (((hpad hp2 h₂).map ComputableInPolyTime.bool_not).preprocess
          (h := fun x : α × List Bool => (x.1, x.2.tail)) (by fun_prop))
        ((hpad hp1 h₁).preprocess
          (h := fun x : α × List Bool => (x.1, x.2.tail)) (by fun_prop))
      convert h using 1
      funext x; rfl
    refine ⟨p + p₂ + 1, selectVerifier W₁ (fun x => !W₂ x), hsel, fun a => ?_⟩
    have htotal := acceptCount_add_acceptCount_not W₂ a ((p + p₂).eval (enc a).length)
    rw [Polynomial.eval_add, acceptCount_padVerifier_of_le _ _ (Nat.le_add_left _ _), ← hf₂]
      at htotal
    rw [hL a, hg a, Polynomial.eval_add, Polynomial.eval_one, acceptCount_selectVerifier,
      Polynomial.eval_add, acceptCount_padVerifier_of_le _ _ (Nat.le_add_right _ _), ← hf₁,
      pow_succ]
    lia

/-! ### Oracle inclusion & substitution transfer lemmas -/

theorem SharpP_subset_SharpPWithFuncOracle (outF : β ↪ List Bool) (f : List Bool → β)
    (enc : α ↪ List Bool) : SharpP enc ⊆ SharpPWithFuncOracle outF f enc :=
  fun _ ⟨p, V, hV, hf⟩ => ⟨p, V, .of_polyTime hV, hf⟩

theorem GapP_subset_GapPWithFuncOracle (outF : β ↪ List Bool) (f : List Bool → β)
    (enc : α ↪ List Bool) : GapP enc ⊆ GapPWithFuncOracle outF f enc :=
  fun _ ⟨f₁, h₁, f₂, h₂, hg⟩ =>
    ⟨f₁, SharpP_subset_SharpPWithFuncOracle outF f enc h₁,
      f₂, SharpP_subset_SharpPWithFuncOracle outF f enc h₂, hg⟩

theorem GapPPos_subset_GapPPosWithFuncOracle (outF : β ↪ List Bool) (f : List Bool → β)
    (enc : α ↪ List Bool) : GapPPos enc ⊆ GapPPosWithFuncOracle outF f enc :=
  fun _ hf => GapP_subset_GapPWithFuncOracle outF f enc hf

theorem SharpPWithFuncOracle_subset_SharpPWithOracle {A : Set (List Bool)}
    {outG : β ↪ List Bool} {g : List Bool → β}
    (hg : ComputableInPolyTimeWithOracle A g encBits outG) (enc : α ↪ List Bool) :
    SharpPWithFuncOracle outG g enc ⊆ SharpPWithOracle A enc :=
  fun _ ⟨p, V, hV, hf⟩ => ⟨p, V, hV.subst_oracle hg, hf⟩

theorem GapPWithFuncOracle_subset_GapPWithOracle {A : Set (List Bool)}
    {outG : β ↪ List Bool} {g : List Bool → β}
    (hg : ComputableInPolyTimeWithOracle A g encBits outG) (enc : α ↪ List Bool) :
    GapPWithFuncOracle outG g enc ⊆ GapPWithOracle A enc :=
  fun _ ⟨f₁, h₁, f₂, h₂, h⟩ =>
    ⟨f₁, SharpPWithFuncOracle_subset_SharpPWithOracle hg enc h₁,
      f₂, SharpPWithFuncOracle_subset_SharpPWithOracle hg enc h₂, h⟩

theorem GapPPosWithFuncOracle_subset_GapPPosWithOracle {A : Set (List Bool)}
    {outG : β ↪ List Bool} {g : List Bool → β}
    (hg : ComputableInPolyTimeWithOracle A g encBits outG) (enc : α ↪ List Bool) :
    GapPPosWithFuncOracle outG g enc ⊆ GapPPosWithOracle A enc :=
  fun _ hf => GapPWithFuncOracle_subset_GapPWithOracle hg enc hf

theorem NPWithFuncOracle_subset_NPWithOracle {A : Set (List Bool)}
    {outG : β ↪ List Bool} {g : List Bool → β}
    (hg : ComputableInPolyTimeWithOracle A g encBits outG) (enc : α ↪ List Bool) :
    NPWithFuncOracle outG g enc ⊆ NPWithOracle A enc :=
  fun _ ⟨p, V, hV, hL⟩ => ⟨p, V, hV.subst_oracle hg, hL⟩

theorem PPWithFuncOracle_subset_PPWithOracle {A : Set (List Bool)}
    {outG : β ↪ List Bool} {g : List Bool → β}
    (hg : ComputableInPolyTimeWithOracle A g encBits outG) (enc : α ↪ List Bool) :
    PPWithFuncOracle outG g enc ⊆ PPWithOracle A enc :=
  fun _ ⟨p, V, hV, hL⟩ => ⟨p, V, hV.subst_oracle hg, hL⟩

theorem SharpPWithOracle_subset_SharpPWithFuncOracle_of_pregraph {outG : β ↪ List Bool}
    {g : List Bool → β} (hbd : PolyBoundedLength outG g) (enc : α ↪ List Bool) :
    SharpPWithOracle (pregraph outG g) enc ⊆ SharpPWithFuncOracle outG g enc :=
  fun _ ⟨p, V, hV, hf⟩ =>
    ⟨p, V,
      computableInPolyTimeWithOracle_subst_funcOracle
        (pregraph_decider_mem_FPWithFuncOracle hbd) hV,
      hf⟩

theorem GapPWithOracle_subset_GapPWithFuncOracle_of_pregraph {outG : β ↪ List Bool}
    {g : List Bool → β} (hbd : PolyBoundedLength outG g) (enc : α ↪ List Bool) :
    GapPWithOracle (pregraph outG g) enc ⊆ GapPWithFuncOracle outG g enc :=
  fun _ ⟨f₁, h₁, f₂, h₂, h⟩ =>
    ⟨f₁, SharpPWithOracle_subset_SharpPWithFuncOracle_of_pregraph hbd enc h₁,
      f₂, SharpPWithOracle_subset_SharpPWithFuncOracle_of_pregraph hbd enc h₂, h⟩

theorem GapPPosWithOracle_subset_GapPPosWithFuncOracle_of_pregraph {outG : β ↪ List Bool}
    {g : List Bool → β} (hbd : PolyBoundedLength outG g) (enc : α ↪ List Bool) :
    GapPPosWithOracle (pregraph outG g) enc ⊆ GapPPosWithFuncOracle outG g enc :=
  fun _ hf => GapPWithOracle_subset_GapPWithFuncOracle_of_pregraph hbd enc hf

theorem NPWithOracle_subset_NPWithFuncOracle_of_pregraph {outG : β ↪ List Bool}
    {g : List Bool → β} (hbd : PolyBoundedLength outG g) (enc : α ↪ List Bool) :
    NPWithOracle (pregraph outG g) enc ⊆ NPWithFuncOracle outG g enc :=
  fun _ ⟨p, V, hV, hL⟩ =>
    ⟨p, V,
      computableInPolyTimeWithOracle_subst_funcOracle
        (pregraph_decider_mem_FPWithFuncOracle hbd) hV,
      hL⟩

theorem pregraph_mem_PWithFuncOracle {outG : β ↪ List Bool} {g : List Bool → β}
    (hbd : PolyBoundedLength outG g) :
    pregraph outG g ∈ PWithFuncOracle outG g encBits := by
  classical
  exact ⟨_, pregraph_decider_mem_FPWithFuncOracle hbd, fun w => decide_eq_true_iff.symm⟩

theorem SharpPWithOracle_subset_SharpPWithOracle_of_mem_PWithOracle {O₁ O₂ : Set (List Bool)}
    (hO₁ : O₁ ∈ PWithOracle O₂ encBits) (enc : α ↪ List Bool) :
    SharpPWithOracle O₁ enc ⊆ SharpPWithOracle O₂ enc :=
  fun _ ⟨p, V, hV, hf⟩ =>
    ⟨p, V, computableInPolyTimeWithOracle_subst_PWithOracle hO₁ hV, hf⟩

theorem GapPWithOracle_subset_GapPWithOracle_of_mem_PWithOracle {O₁ O₂ : Set (List Bool)}
    (hO₁ : O₁ ∈ PWithOracle O₂ encBits) (enc : α ↪ List Bool) :
    GapPWithOracle O₁ enc ⊆ GapPWithOracle O₂ enc :=
  fun _ ⟨f₁, h₁, f₂, h₂, h⟩ =>
    ⟨f₁, SharpPWithOracle_subset_SharpPWithOracle_of_mem_PWithOracle hO₁ enc h₁,
      f₂, SharpPWithOracle_subset_SharpPWithOracle_of_mem_PWithOracle hO₁ enc h₂, h⟩

theorem PPWithOracle_subset_PPWithOracle_of_mem_PWithOracle {O₁ O₂ : Set (List Bool)}
    (hO₁ : O₁ ∈ PWithOracle O₂ encBits) (enc : α ↪ List Bool) :
    PPWithOracle O₁ enc ⊆ PPWithOracle O₂ enc :=
  fun _ ⟨p, V, hV, hL⟩ =>
    ⟨p, V, computableInPolyTimeWithOracle_subst_PWithOracle hO₁ hV, hL⟩

theorem SharpPWithFuncOracle_subset_SharpPWithFuncOracle
    {outF : β ↪ List Bool} {outG : γ ↪ List Bool} {f : List Bool → β} {g : List Bool → γ}
    (hg : ComputableInPolyTimeWithFuncOracle outF f g encBits outG) (enc : α ↪ List Bool) :
    SharpPWithFuncOracle outG g enc ⊆ SharpPWithFuncOracle outF f enc :=
  fun _ ⟨p, V, hV, hf⟩ => ⟨p, V, hV.subst_funcOracle hg, hf⟩

theorem GapPWithFuncOracle_subset_GapPWithFuncOracle
    {outF : β ↪ List Bool} {outG : γ ↪ List Bool} {f : List Bool → β} {g : List Bool → γ}
    (hg : ComputableInPolyTimeWithFuncOracle outF f g encBits outG) (enc : α ↪ List Bool) :
    GapPWithFuncOracle outG g enc ⊆ GapPWithFuncOracle outF f enc :=
  fun _ ⟨f₁, h₁, f₂, h₂, h⟩ =>
    ⟨f₁, SharpPWithFuncOracle_subset_SharpPWithFuncOracle hg enc h₁,
      f₂, SharpPWithFuncOracle_subset_SharpPWithFuncOracle hg enc h₂, h⟩

theorem NPWithFuncOracle_subset_NPWithFuncOracle
    {outF : β ↪ List Bool} {outG : γ ↪ List Bool} {f : List Bool → β} {g : List Bool → γ}
    (hg : ComputableInPolyTimeWithFuncOracle outF f g encBits outG) (enc : α ↪ List Bool) :
    NPWithFuncOracle outG g enc ⊆ NPWithFuncOracle outF f enc :=
  fun _ ⟨p, V, hV, hL⟩ => ⟨p, V, hV.subst_funcOracle hg, hL⟩

theorem PPWithFuncOracle_subset_PPWithFuncOracle
    {outF : β ↪ List Bool} {outG : γ ↪ List Bool} {f : List Bool → β} {g : List Bool → γ}
    (hg : ComputableInPolyTimeWithFuncOracle outF f g encBits outG) (enc : α ↪ List Bool) :
    PPWithFuncOracle outG g enc ⊆ PPWithFuncOracle outF f enc :=
  fun _ ⟨p, V, hV, hL⟩ => ⟨p, V, hV.subst_funcOracle hg, hL⟩

end Papers.arxiv_2507_04110
