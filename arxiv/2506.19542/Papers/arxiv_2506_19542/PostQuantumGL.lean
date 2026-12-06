module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoyuki Morimae, Yuki Shirakawa, Takashi
   Yamakawa, "From Worst-Case Hardness of $\mathsf{NP}$ to Quantum Cryptography via Quantum
   Indistinguishability Obfuscation", arXiv:2506.19542, https://arxiv.org/abs/2506.19542, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.143. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19542.PostQuantumGLBase
import CslibFrontier.Crypto.Computational.GoldreichLevin.WordDecoder
import CslibFrontier.Crypto.Computational.Pseudoentropy.HashPair
import CslibFrontier.Crypto.Computational.Pseudoentropy.OneWay
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Foundations.Data.Fin.Prod
import CslibFrontier.Probability.BitString.LinearHash
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Post-Quantum Pseudoentropy Pairs from Quantum One-Way Functions

This module implements the uniform `ClassicalQPT` fresh-query Goldreich–Levin matrix inverter
via `ClassicalQPT.evalLoop` and proves `QuantumOWF.exists_pqPseudoentropyPair`, constructing a
`SamplablePair` with inverse-linear post-quantum prediction gap `1 / (2 * (n + 7))` from any
`QuantumOWF`.

## Main results

* `Papers.arxiv_2506_19542.QuantumOWF.exists_pqPseudoentropyPair`: every `QuantumOWF` yields a
  `SamplablePair` with `PQHasGap pair (fun n => 1 / (2 * ((n : ℝ) + 7)))`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Probability.PMF Cslib.Crypto ProbComp
open Cslib.Crypto.GoldreichLevin Cslib.Crypto.Pseudoentropy BitString Turing.MultiTapeTM Filter
open scoped NNReal BigOperators

/-! ### Table-Based Word Decoder and `ClassicalQPT` Fresh-Query Inverter -/

/-- Decode one candidate from pre-queried answer rows, selector list, and parity guess. -/
private def wordCandidateFromTable (selectors : List (List Bool))
    (answerRows : List (List Bool)) (guess : List Bool) : List Bool :=
  answerRows.map fun row =>
    BitString.listStrictMajority
      ((selectors.map fun sel => BitString.listDot guess sel).zipWith Bool.xor row)

/-- `wordCandidateFromTable` is polynomial time. -/
private theorem polyTime_wordCandidateFromTable {α : Type} {input : α ↪ List Bool}
    {selectors answerRows : α → List (List Bool)} {guess : α → List Bool}
    (hselectors : ComputableInPolyTime selectors input (encList encBits))
    (hanswerRows : ComputableInPolyTime answerRows input (encList encBits))
    (hguess : ComputableInPolyTime guess input encBits) :
    ComputableInPolyTime
      (fun a => wordCandidateFromTable (selectors a) (answerRows a) (guess a))
      input encBits := by
  unfold wordCandidateFromTable
  apply ComputableInPolyTime.mapToBitsWithInput hanswerRows
  have hmap : ComputableInPolyTime (fun p : α × List Bool =>
      (selectors p.1).map fun sel => BitString.listDot (guess p.1) sel)
      (encPair input encBits) encBits := by
    apply ComputableInPolyTime.mapToBitsWithInput (hselectors.comp (.fst _ _))
    exact ComputableInPolyTime.bitsListDot
      (hguess.comp ((ComputableInPolyTime.fst input encBits).comp
        (.fst (encPair input encBits) encBits))) (.snd _ _)
  have hzip := (ComputableInPolyTime.bitsZipWith Bool.xor).comp (hmap.prod (.snd _ _))
  exact Eq.mp (congrArg (fun fn => ComputableInPolyTime fn (encPair input encBits) encBits)
    (funext fun _ => rfl)) (ComputableInPolyTime.bitsStrictMajority.comp hzip)

/-- Agreement between `wordCandidateFromTable` and finite `randCandidate`. -/
private theorem wordCandidateFromTable_eq_ofFn {n k : ℕ}
    (ans : Fin n → Fin (2 ^ k - 1) → Bool) (guess : BitString k) :
    wordCandidateFromTable (nonzeroSelectors k)
        (List.ofFn fun i : Fin n => List.ofFn (ans i)) (List.ofFn guess) =
      List.ofFn (randCandidate ans guess) := by
  simp only [wordCandidateFromTable, List.map_ofFn, Function.comp_def]
  congr 1; funext i
  have hsel :
      (nonzeroSelectors k).map (fun sel => BitString.listDot (List.ofFn guess) sel) =
      List.ofFn (fun j : Fin (2 ^ k - 1) => ∑ l ∈ selSubset k j, guess l) := by
    rw [nonzeroSelectors_eq_map_nonemptySubsetList, List.map_map]
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
    simp only [List.getElem_map, Function.comp_apply, List.getElem_ofFn, listDot_ofFn,
      dotProduct, selSubset_eq]
    have hj' : j < (nonemptySubsetList k).length := by
      rw [length_nonemptySubsetList]; simpa using hj₂
    have hterm (l : Fin k) :
        guess l * decide (l ∈ (nonemptySubsetList k)[j]'hj') =
          if l ∈ (nonemptySubsetList k)[j]'hj' then guess l else 0 := by
      by_cases hl : l ∈ (nonemptySubsetList k)[j]'hj' <;>
        simp [hl, Bool.mul_eq_and, Bool.zero_eq_false]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsel]
  have hzip :
      (List.ofFn (fun j : Fin (2 ^ k - 1) => ∑ l ∈ selSubset k j, guess l)).zipWith Bool.xor
        (List.ofFn (ans i)) =
      List.ofFn (randVote (ans i) guess) := by
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
    simp only [List.getElem_zipWith, List.getElem_ofFn, randVote_eq, Bool.xor_comm]
  rw [hzip]
  have hof : List.ofFn (randVote (ans i) guess) =
      (List.finRange (2 ^ k - 1)).map (randVote (ans i) guess) := by
    rw [List.ofFn_eq_map]
  rw [hof, BitString.listStrictMajority_map _ (List.nodup_finRange _)]
  have hfin : (List.finRange (2 ^ k - 1)).toFinset = Finset.univ := by
    ext j; simp
  rw [hfin]; rfl

private def pqDecIn : Decoder (encPair encUnary encBits) :=
  Decoder.pair Decoder.unary Decoder.bits

private def pqETuple :
    (ℕ × List Bool × ℕ × List Bool × List Bool × List Bool) ↪ List Bool :=
  encPair encUnary (encPair encBits (encPair encUnary
    (encPair encBits (encPair encBits encBits))))

private def pqDecTuple : Decoder pqETuple :=
  Decoder.pair Decoder.unary (Decoder.pair Decoder.bits (Decoder.pair Decoder.unary
    (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits))))

private def pqKOf (n : ℕ) : ℕ := maskCount n (precision 3 n)

private theorem polyTime_pqKOf : ComputableInPolyTime pqKOf encUnary encUnary := by
  unfold pqKOf; fun_prop

private def pqGuessesOf (n : ℕ) : List (List Bool) := enumList (pqKOf n)

private theorem polyTime_pqGuessesOf :
    ComputableInPolyTime pqGuessesOf encUnary (encList encBits) :=
  polyTime_enumList_maskCount (ComputableInPolyTime.id' (encIn := encUnary)) 3

private def pqSelsOf (n : ℕ) : List (List Bool) := (pqGuessesOf n).filter fun w => w.any id

private theorem polyTime_pqSelsOf :
    ComputableInPolyTime pqSelsOf encUnary (encList encBits) := by
  unfold pqSelsOf
  exact ComputableInPolyTime.filterWithInput polyTime_pqGuessesOf
    (ComputableInPolyTime.bitsAnyWithInput (.snd _ _) (.snd _ _))

private def pqMOf (n : ℕ) : ℕ := (pqSelsOf n).length

private theorem polyTime_pqMOf : ComputableInPolyTime pqMOf encUnary encUnary :=
  (ComputableInPolyTime.length encBits).comp polyTime_pqSelsOf

private noncomputable def pqPreSample (raw : List Bool) : ProbComp (List Bool) := do
  let (n, img) := pqDecIn.decode raw
  let idx ← sampleDyadicIndex (n + 6)
  let mat ← sampleList (HashPair.hashCount n * n)
  let dig ← sampleList (idx + 1)
  let masks ← sampleList (pqKOf n * n)
  return pqETuple (n, (img, (idx, (mat, (dig, masks)))))

private theorem isPPTOn_pqPreSample : IsPPTOn encBits encBits pqPreSample := by
  let e0 := encBits
  let e1 := encPair e0 encUnary
  let e2 := encPair e1 encBits
  let e3 := encPair e2 encBits
  let e4 := encPair e3 encBits
  have hn0 : ComputableInPolyTime (fun raw => (pqDecIn.decode raw).1) e0 encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp pqDecIn.computableInPolyTime
  have himg0 : ComputableInPolyTime (fun raw => (pqDecIn.decode raw).2) e0 encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp pqDecIn.computableInPolyTime
  have hidx : IsPPTOn e0 encUnary (fun raw => sampleDyadicIndex ((pqDecIn.decode raw).1 + 6)) :=
    isPPTOn_sampleDyadicIndex (hn0.unary_add' (.const 6))
  have hn1 : ComputableInPolyTime (fun p : List Bool × ℕ => (pqDecIn.decode p.1).1) e1 encUnary :=
    hn0.comp (.fst _ _)
  have hmat : IsPPTOn e1 encBits
      (fun p => sampleList (HashPair.hashCount (pqDecIn.decode p.1).1 *
        (pqDecIn.decode p.1).1)) :=
    isPPTOn_sampleList.preprocess ((HashPair.computableInPolyTime_hashCount hn1).unary_mul' hn1)
  have hdig : IsPPTOn e2 encBits
      (fun p : (List Bool × ℕ) × List Bool => sampleList (p.1.2 + 1)) :=
    isPPTOn_sampleList.preprocess (((ComputableInPolyTime.snd _ _).comp (.fst _ _)).unary_add'
      (.const 1))
  have hn3 : ComputableInPolyTime (fun p : ((List Bool × ℕ) × List Bool) × List Bool =>
      (pqDecIn.decode p.1.1.1).1) e3 encUnary :=
    hn0.comp ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
  have hmasks : IsPPTOn e3 encBits
      (fun p : ((List Bool × ℕ) × List Bool) × List Bool =>
        sampleList (pqKOf (pqDecIn.decode p.1.1.1).1 * (pqDecIn.decode p.1.1.1).1)) :=
    isPPTOn_sampleList.preprocess ((polyTime_pqKOf.comp hn3).unary_mul' hn3)
  have hret : ComputableInPolyTime
      (fun p : (((List Bool × ℕ) × List Bool) × List Bool) × List Bool =>
        pqETuple ((pqDecIn.decode p.1.1.1.1).1, ((pqDecIn.decode p.1.1.1.1).2,
          (p.1.1.1.2, (p.1.1.2, (p.1.2, p.2)))))) e4 encBits := by
    have hp0 : ComputableInPolyTime
        (fun p : (((List Bool × ℕ) × List Bool) × List Bool) × List Bool => p.1.1.1.1) e4 e0 :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
    have hp1 : ComputableInPolyTime
        (fun p : (((List Bool × ℕ) × List Bool) × List Bool) × List Bool => p.1.1.1.2)
        e4 encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
    have hp2 : ComputableInPolyTime
        (fun p : (((List Bool × ℕ) × List Bool) × List Bool) × List Bool => p.1.1.2) e4 encBits :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
    have hp3 : ComputableInPolyTime
        (fun p : (((List Bool × ℕ) × List Bool) × List Bool) × List Bool => p.1.2) e4 encBits :=
      (ComputableInPolyTime.snd _ _).comp (.fst _ _)
    have hp4 : ComputableInPolyTime
        (fun p : (((List Bool × ℕ) × List Bool) × List Bool) × List Bool => p.2) e4 encBits :=
      ComputableInPolyTime.snd _ _
    exact (ComputableInPolyTime.of_eq (f := pqETuple) (encOut := encBits) fun _ => rfl).comp
      ((hn0.comp hp0).prod ((himg0.comp hp0).prod (hp1.prod (hp2.prod (hp3.prod hp4)))))
  exact hidx.bind_with (hmat.bind_with (hdig.bind_with (hmasks.bind_with hret.isPPTOn)))

private def pqQueryAt (x : List Bool) (t : ℕ) : List Bool :=
  let (n, (img, (idx, (mat, (dig, masks))))) := pqDecTuple.decode x
  let m := pqMOf n
  let i := t / m
  let j := t % m
  let coord := ((BitString.listSingles n)[i]?).getD []
  let sel := ((pqSelsOf n)[j]?).getD []
  let rows := BitString.listRows (pqKOf n) n masks
  let q := coord.zipWith Bool.xor (BitString.listXorSelected n sel rows)
  encPair encUnary encBits (n, HashPair.wordObservation img idx mat dig q)

private theorem polyTime_pqQueryAt :
    ComputableInPolyTime (fun p : List Bool × (ℕ × List Bool) => pqQueryAt p.1 p.2.1)
      (encPair encBits (encPair encUnary encBits)) encBits := by
  let stateEnc := encPair encUnary encBits
  have hx : ComputableInPolyTime (fun p : List Bool × (ℕ × List Bool) => p.1)
      (encPair encBits stateEnc) encBits := ComputableInPolyTime.fst _ _
  have ht : ComputableInPolyTime (fun p : List Bool × (ℕ × List Bool) => p.2.1)
      (encPair encBits stateEnc) encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hdec := pqDecTuple.computableInPolyTime.comp hx
  have hn := (ComputableInPolyTime.fst _ _).comp hdec
  have hr1 := (ComputableInPolyTime.snd _ _).comp hdec
  have himg := (ComputableInPolyTime.fst _ _).comp hr1
  have hr2 := (ComputableInPolyTime.snd _ _).comp hr1
  have hidx := (ComputableInPolyTime.fst _ _).comp hr2
  have hr3 := (ComputableInPolyTime.snd _ _).comp hr2
  have hmat := (ComputableInPolyTime.fst _ _).comp hr3
  have hr4 := (ComputableInPolyTime.snd _ _).comp hr3
  have hdig := (ComputableInPolyTime.fst _ _).comp hr4
  have hmasks := (ComputableInPolyTime.snd _ _).comp hr4
  have hm := polyTime_pqMOf.comp hn
  have hi : ComputableInPolyTime
      (fun p : List Bool × (ℕ × List Bool) => p.2.1 / pqMOf (pqDecTuple.decode p.1).1)
      (encPair encBits stateEnc) encUnary :=
    Eq.mp (congrArg (fun fn => ComputableInPolyTime fn (encPair encBits stateEnc) encUnary)
      (funext fun _ => by dsimp only [Function.comp_apply])) (ht.unary_div' hm)
  have hj : ComputableInPolyTime
      (fun p : List Bool × (ℕ × List Bool) => p.2.1 % pqMOf (pqDecTuple.decode p.1).1)
      (encPair encBits stateEnc) encUnary :=
    Eq.mp (congrArg (fun fn => ComputableInPolyTime fn (encPair encBits stateEnc) encUnary)
      (funext fun _ => by dsimp only [Function.comp_apply])) (ht.unary_mod' hm)
  have hcoord : ComputableInPolyTime (fun p : List Bool × (ℕ × List Bool) =>
      ((BitString.listSingles (pqDecTuple.decode p.1).1)[
        p.2.1 / pqMOf (pqDecTuple.decode p.1).1]?).getD [])
      (encPair encBits stateEnc) encBits := by
    have hsing : ComputableInPolyTime
        (fun p : List Bool × (ℕ × List Bool) => BitString.listSingles (pqDecTuple.decode p.1).1)
        (encPair encBits stateEnc) (encList encBits) := ComputableInPolyTime.bitsSingles.comp hn
    simpa only [List.getD_eq_getElem?_getD] using
      ComputableInPolyTime.listGetDWithInput hsing hi []
  have hsel : ComputableInPolyTime (fun p : List Bool × (ℕ × List Bool) =>
      ((pqSelsOf (pqDecTuple.decode p.1).1)[p.2.1 % pqMOf (pqDecTuple.decode p.1).1]?).getD [])
      (encPair encBits stateEnc) encBits := by
    have hsels' : ComputableInPolyTime
        (fun p : List Bool × (ℕ × List Bool) => pqSelsOf (pqDecTuple.decode p.1).1)
        (encPair encBits stateEnc) (encList encBits) := polyTime_pqSelsOf.comp hn
    simpa only [List.getD_eq_getElem?_getD] using
      ComputableInPolyTime.listGetDWithInput hsels' hj []
  have hrows := ComputableInPolyTime.bitsRowsWithInput (polyTime_pqKOf.comp hn) hn hmasks
  have hxor := ComputableInPolyTime.bitsXorSelected.comp (hn.prod (hsel.prod hrows))
  have hq := (ComputableInPolyTime.bitsZipWith Bool.xor).comp (hcoord.prod hxor)
  have hobs := HashPair.computableInPolyTime_wordObservation himg hidx hmat hdig hq
  exact Eq.mp (congrArg (fun fn => ComputableInPolyTime fn (encPair encBits stateEnc) encBits)
    (funext fun _ => by dsimp only [pqQueryAt, Function.comp_apply]))
    ((ComputableInPolyTime.of_eq (f := encPair encUnary encBits) (encOut := encBits)
      fun _ => rfl).comp (hn.prod hobs))

private def pqUpdQ (p : (List Bool × (ℕ × List Bool)) × List Bool) :
    ProbComp (ℕ × List Bool) :=
  pure (p.1.2.1 + 1, p.1.2.2 ++ [p.2.headD false])

private theorem isPPTOn_pqUpdQ :
    IsPPTOn (encPair (encPair encBits (encPair encUnary encBits)) encBits)
      (encPair encUnary encBits) pqUpdQ := by
  let stateEnc := encPair encUnary encBits
  have hst := (ComputableInPolyTime.snd encBits stateEnc).comp
    (ComputableInPolyTime.fst (encPair encBits stateEnc) encBits)
  have ht := ((ComputableInPolyTime.fst encUnary encBits).comp hst).unary_add' (.const 1)
  have hacc := (ComputableInPolyTime.snd encUnary encBits).comp hst
  have hans := ComputableInPolyTime.snd (encPair encBits stateEnc) encBits
  have hbit : ComputableInPolyTime (fun p : (List Bool × (ℕ × List Bool)) × List Bool =>
      p.2.headD false) (encPair (encPair encBits stateEnc) encBits) encBool :=
    (ComputableInPolyTime.headD false).comp hans
  have hsing : ComputableInPolyTime (fun p : (List Bool × (ℕ × List Bool)) × List Bool =>
      [p.2.headD false]) (encPair (encPair encBits stateEnc) encBits) encBits :=
    (ComputableInPolyTime.of_eq (f := fun b : Bool => [b]) (encIn := encBool) (encOut := encBits)
      fun _ => rfl).comp hbit
  exact (ht.prod (ComputableInPolyTime.bitsAppend hacc hsing)).isPPTOn

private def pqDecodeTuple (g : List Bool → List Bool)
    (n : ℕ) (img acc : List Bool) : List Bool :=
  let sels := pqSelsOf n
  let rows := BitString.listRows n sels.length acc
  let cands := (pqGuessesOf n).map (wordCandidateFromTable sels rows)
  wordCheckCandidates g n img cands

private theorem polyTime_mapWordCandidateFromTable {α : Type} {encIn : α ↪ List Bool}
    {sels rows guesses : α → List (List Bool)}
    (hsels : ComputableInPolyTime sels encIn (encList encBits))
    (hrows : ComputableInPolyTime rows encIn (encList encBits))
    (hguesses : ComputableInPolyTime guesses encIn (encList encBits)) :
    ComputableInPolyTime
      (fun a => (guesses a).map (wordCandidateFromTable (sels a) (rows a)))
      encIn (encList encBits) :=
  ComputableInPolyTime.mapWithInput hguesses
    (polyTime_wordCandidateFromTable (hsels.comp (.fst encIn encBits))
      (hrows.comp (.fst encIn encBits)) (.snd encIn encBits))

private theorem polyTime_pqDecodeTuple (g : List Bool → List Bool)
    (hg : ComputableInPolyTime g encBits encBits) :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => pqDecodeTuple g p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBits := by
  let eIn := encPair encUnary (encPair encBits encBits)
  have hn : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.1) eIn encUnary :=
    ComputableInPolyTime.fst _ _
  have himg : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.1) eIn encBits :=
    (ComputableInPolyTime.fst encBits encBits).comp (ComputableInPolyTime.snd _ _)
  have hacc : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2) eIn encBits :=
    (ComputableInPolyTime.snd encBits encBits).comp (ComputableInPolyTime.snd _ _)
  have hsels : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => pqSelsOf p.1)
      eIn (encList encBits) := polyTime_pqSelsOf.comp hn
  have hlen : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => pqMOf p.1)
      eIn encUnary := polyTime_pqMOf.comp hn
  have hrows : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => BitString.listRows p.1 (pqMOf p.1) p.2.2)
      eIn (encList encBits) :=
    ComputableInPolyTime.bitsRowsWithInput hn hlen hacc
  have hcands : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        (pqGuessesOf p.1).map
          (wordCandidateFromTable (pqSelsOf p.1) (BitString.listRows p.1 (pqMOf p.1) p.2.2)))
      eIn (encList encBits) :=
    polyTime_mapWordCandidateFromTable hsels hrows (polyTime_pqGuessesOf.comp hn)
  have hchk := polyTime_wordCheckCandidates hg hn himg hcands
  exact Eq.mp (congrArg (fun fn => ComputableInPolyTime fn eIn encBits)
    (funext fun _ => by dsimp only [pqDecodeTuple, pqMOf, Function.comp_apply])) hchk

private def pqFinQ (g : List Bool → List Bool) (p : List Bool × (ℕ × List Bool)) : List Bool :=
  let (n, (img, _)) := pqDecTuple.decode p.1
  pqDecodeTuple g n img p.2.2

private theorem polyTime_pqFinQ (g : List Bool → List Bool)
    (hg : ComputableInPolyTime g encBits encBits) :
    ComputableInPolyTime (pqFinQ g) (encPair encBits (encPair encUnary encBits)) encBits := by
  let stateEnc := encPair encUnary encBits
  have hdec := pqDecTuple.computableInPolyTime.comp (ComputableInPolyTime.fst encBits stateEnc)
  have hn := (ComputableInPolyTime.fst _ _).comp hdec
  have himg := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec)
  have hacc := (ComputableInPolyTime.snd encUnary encBits).comp
    (ComputableInPolyTime.snd encBits stateEnc)
  exact Eq.mp (congrArg (fun fn => ComputableInPolyTime fn (encPair encBits stateEnc) encBits)
    (funext fun _ => by dsimp only [pqFinQ, Function.comp_apply]))
    ((polyTime_pqDecodeTuple g hg).comp (hn.prod (himg.prod hacc)))

/-- Inner query-and-decode loop of the fresh-query matrix inverter. -/
private noncomputable def pqLoopQ (g : List Bool → List Bool)
    (hg : ComputableInPolyTime g encBits encBits) (A : ClassicalQPT) : ClassicalQPT :=
  let stateEnc := encPair encUnary encBits
  let countFn (x : List Bool) : ℕ :=
    let n := (pqDecTuple.decode x).1
    n * pqMOf n
  have hcountFn : ComputableInPolyTime countFn encBits encUnary := by
    have hn : ComputableInPolyTime (fun x => (pqDecTuple.decode x).1) encBits encUnary :=
      (ComputableInPolyTime.fst _ _).comp pqDecTuple.computableInPolyTime
    exact Eq.mp (congrArg (fun fn => ComputableInPolyTime fn encBits encUnary)
      (funext fun _ => by dsimp only [countFn, Function.comp_apply]))
      (hn.unary_mul' (polyTime_pqMOf.comp hn))
  let initFn (_ : List Bool) : ℕ × List Bool := (0, [])
  have hinitFn : ComputableInPolyTime initFn encBits stateEnc :=
    (ComputableInPolyTime.const 0).prod (ComputableInPolyTime.const [])
  let prepQ (p : List Bool × (ℕ × List Bool)) : ProbComp (List Bool × (ℕ × List Bool)) :=
    pure (pqQueryAt p.1 p.2.1, p.2)
  have hprepQ : IsPPTOn (encPair encBits stateEnc) (encPair encBits stateEnc) prepQ :=
    (polyTime_pqQueryAt.prod (ComputableInPolyTime.snd _ _)).isPPTOn
  have hcount_poly : ∃ C D : ℕ, ∀ x : List Bool, countFn x ≤ C * (x.length + 1) ^ D := by
    obtain ⟨C, D, hCD⟩ := hcountFn.polyBounded_length.exists_le
    refine ⟨C, D, fun x => ?_⟩
    have h := hCD x
    simpa [encUnary_apply, List.length_replicate] using h
  let C := Classical.choose hcount_poly
  let D := Classical.choose (Classical.choose_spec hcount_poly)
  let invQ (x : List Bool) (i : ℕ) (st : ℕ × List Bool) : Prop :=
    st.1 = i ∧ st.2.length = i
  have hinv_init (x : List Bool) : invQ x 0 (initFn x) := ⟨rfl, rfl⟩
  have hinv_step (x : List Bool) (i : ℕ) (st : ℕ × List Bool) (_ : i < countFn x)
      (hinv : invQ x i st) (q : List Bool) (aux : ℕ × List Bool)
      (hqa : (q, aux) ∈ (ProbComp.eval (prepQ (x, st))).support)
      (ans : List Bool) (st' : ℕ × List Bool)
      (hst' : st' ∈ (ProbComp.eval (pqUpdQ ((x, aux), ans))).support) : invQ x (i + 1) st' := by
    simp only [prepQ, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hqa
    simp only [pqUpdQ, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hst'
    subst hst'; rw [hqa.2]
    exact ⟨by simp [hinv.1], by simp [hinv.2]⟩
  have hinv_bd (x : List Bool) (i : ℕ) (st : ℕ × List Bool) (hi : i ≤ countFn x)
      (hinv : invQ x i st) :
      (stateEnc st).length ≤ (3 * C + 1) * (x.length + 1) ^ D := by
    have hC : countFn x ≤ C * (x.length + 1) ^ D :=
      Classical.choose_spec (Classical.choose_spec hcount_poly) x
    simp only [stateEnc, length_encPair, encUnary_apply, List.length_replicate, encBits_apply,
      hinv.1, hinv.2]
    have hpow : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hle : 3 * i + 1 ≤ 3 * (C * (x.length + 1) ^ D) + 1 := by omega
    calc 2 * i + 1 + i = 3 * i + 1 := by ring
      _ ≤ 3 * (C * (x.length + 1) ^ D) + 1 := hle
      _ ≤ 3 * (C * (x.length + 1) ^ D) + (x.length + 1) ^ D := by omega
      _ = (3 * C + 1) * (x.length + 1) ^ D := by ring
  ClassicalQPT.evalLoop A countFn hcountFn initFn hinitFn prepQ hprepQ pqUpdQ isPPTOn_pqUpdQ
    (pqFinQ g) (polyTime_pqFinQ g hg) invQ hinv_init hinv_step (3 * C + 1) D hinv_bd

/-- Build the `ClassicalQPT` fresh-query matrix inverter for fixed-output-length `g` and
predictor `A : ClassicalQPT` (at precision degree `3`). -/
private noncomputable def buildPQMatrixInverter (g : List Bool → List Bool)
    (hg : ComputableInPolyTime g encBits encBits) (A : ClassicalQPT) : ClassicalQPT :=
  (pqLoopQ g hg A).bindProb pqPreSample isPPTOn_pqPreSample

/-- Helper identifying one concrete GL query word with `Pi.single i 1 + ∑ l ∈ selSubset k j,
masks l`, keeping `k` abstract so elaboration never unfolds `maskCount`. -/
private theorem pqQueryWord_eq {n k : ℕ} (masks : Fin k → BitString n)
    (i : Fin n) (j : Fin (2 ^ k - 1)) :
    (((BitString.listSingles n)[i.val]?).getD []).zipWith Bool.xor
      (BitString.listXorSelected n (((nonzeroSelectors k)[j.val]?).getD [])
        (BitString.listRows k n (List.ofFn ((blocksEquiv (m := k) (k := n)).symm masks)))) =
    List.ofFn (Pi.single i 1 + ∑ l ∈ selSubset k j, masks l) := by
  have hcoord : ((BitString.listSingles n)[i.val]?).getD [] =
      List.ofFn (Pi.single i (1 : Bool)) := by
    rw [BitString.listSingles_eq_ofFn, List.getElem?_eq_getElem (by simp),
      List.getElem_ofFn, Option.getD_some]
    rfl
  have hsel_get : ((nonzeroSelectors k)[j.val]?).getD [] =
      List.ofFn (fun l : Fin k => decide (l ∈ selSubset k j)) := by
    rw [nonzeroSelectors_eq_map_nonemptySubsetList,
      List.getElem?_eq_getElem (by rw [List.length_map, length_nonemptySubsetList]; exact j.isLt),
      List.getElem_map, Option.getD_some]
    rfl
  have hrows_eq :
      BitString.listRows k n (List.ofFn ((blocksEquiv (m := k) (k := n)).symm masks)) =
      List.ofFn (fun l : Fin k => List.ofFn (masks l)) := by
    rw [BitString.listRows_eq_ofFn, BitString.ofList_ofFn]
    congr 1; funext l
    have h1 := congrFun ((blocksEquiv (m := k) (k := n)).apply_symm_apply masks) l
    simpa [blocksEquiv] using congrArg List.ofFn h1
  rw [hcoord, hsel_get, hrows_eq, BitString.listXorSelected_eq_ofFn_sum_subset,
    ← BitString.ofFn_add]

/-- Helper identifying table-based word decoding with `checkCandidates`, keeping `k` abstract so
elaboration never unfolds `maskCount`. -/
private theorem pqFinDecode_eq {n k : ℕ} {Image : Type*} [DecidableEq Image]
    (g : List Bool → List Bool) (finiteFn : BitString n → Image) (encodeImg : Image ↪ List Bool)
    (hfg : ∀ x, g (List.ofFn x) = encodeImg (finiteFn x)) (image : Image)
    (ans : Fin n → Fin (2 ^ k - 1) → Bool) :
    wordCheckCandidates g n (encodeImg image)
      ((enumList k).map (wordCandidateFromTable (nonzeroSelectors k)
        (BitString.listRows n (2 ^ k - 1) (List.ofFn fun t : Fin (n * (2 ^ k - 1)) =>
          ans (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)))) =
    List.ofFn (checkCandidates finiteFn image (randCandidateList ans)) := by
  have hrows_ans :
      BitString.listRows n (2 ^ k - 1) (List.ofFn fun t : Fin (n * (2 ^ k - 1)) =>
        ans (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) =
      List.ofFn (fun i : Fin n => List.ofFn (ans i)) := by
    rw [BitString.listRows_eq_ofFn, BitString.ofList_ofFn]
    congr 1; funext i; congr 1; funext j
    change ans (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = ans i j
    rw [Equiv.symm_apply_apply]
  rw [hrows_ans]
  have hcands :
      (enumList k).map (wordCandidateFromTable (nonzeroSelectors k)
        (List.ofFn fun i : Fin n => List.ofFn (ans i))) =
      (randCandidateList ans).map List.ofFn := by
    simp only [enumList, randCandidateList_eq, List.map_map, Function.comp_def,
      wordCandidateFromTable_eq_ofFn]
  rw [hcands, wordCheckCandidates_eq_ofFn]
  have hfg' : (fun bits : BitString n => g (List.ofFn bits)) = encodeImg ∘ finiteFn :=
    funext hfg
  rw [hfg']
  congr 1
  have heq (a b : Image) : (encodeImg a == encodeImg b) = (a == b) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, encodeImg.injective.eq_iff]
  simp only [checkCandidates, Function.comp_apply, heq]

/-- Reindex a flat `Fin (n * M)` product `finPi` into a nested `Fin n → Fin M` product `finPi`,
keeping `M` abstract so elaboration never unfolds exponential sizes. -/
private theorem finPi_mul_eq_nested {n M : ℕ} (qBit : ℕ → PMF Bool)
    (O' : Fin n → Fin M → PMF Bool)
    (hq : ∀ (i : Fin n) (j : Fin M), qBit (finProdFinEquiv (i, j)).val = O' i j) :
    (finPi fun t : Fin (n * M) => qBit t.val) =
    (finPi fun i : Fin n => finPi fun j : Fin M => O' i j).map
      fun ans t => ans (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 := by
  ext f
  rw [finPi_apply, PMF.map_apply]
  let gTable : Fin n → Fin M → Bool := fun i j => f (finProdFinEquiv (i, j))
  rw [tsum_eq_single gTable]
  · have hback : (fun t => gTable (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) = f := by
      funext t; dsimp only [gTable]; rw [Equiv.apply_symm_apply]
    rw [ite_eq_left hback.symm, finPi_apply]
    simp_rw [finPi_apply]
    rw [← Fintype.prod_prod_type', ← Equiv.prod_comp finProdFinEquiv]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [hq p.1 p.2]
  · intro ans hans
    have hne : f ≠ fun t => ans (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 := by
      intro heq; apply hans; funext i j
      have := congrFun heq (finProdFinEquiv (i, j))
      simpa [gTable] using this.symm
    rw [ite_eq_right hne]

/-- Raw `evalLoop` unfolding for `pqLoopQ` so downstream proofs never unfold `pqLoopQ`. -/
private theorem eval_pqLoopQ_raw (g : List Bool → List Bool)
    (hg : ComputableInPolyTime g encBits encBits) (A : ClassicalQPT) (x : List Bool) :
    (pqLoopQ g hg A).eval x =
      (bindIterate ((pqDecTuple.decode x).1 * pqMOf (pqDecTuple.decode x).1)
        (fun st : ℕ × List Bool =>
          (ProbComp.eval (pure (pqQueryAt x st.1, st))).bind fun qa =>
            (A.eval qa.1).bind fun ans =>
              ProbComp.eval (pqUpdQ ((x, qa.2), ans)))
        (0, [])).map (fun st => pqFinQ g (x, st)) := by
  dsimp only [pqLoopQ]
  exact ClassicalQPT.eval_evalLoop ..

/-- Randomized matrix-predictor oracle wrapping a `ClassicalQPT` distinguisher `A`. -/
private noncomputable def pqMatrixOracle {n : ℕ} {Image : Type*}
    (encodeImg : Image ↪ List Bool) (A : ClassicalQPT) :
    RandMatrixPredictor n (HashPair.hashCount n) Image :=
  fun img idx rows dig q =>
    A.evalBit (encPair encUnary encBits (n,
      HashPair.wordObservation (encodeImg img) idx.val
        (List.ofFn ((blocksEquiv (m := HashPair.hashCount n) (k := n)).symm rows))
        (List.ofFn dig) (List.ofFn q)))

/-- Evaluation law of `pqLoopQ` given an abstract encoded tuple `x` with known decoding. -/
private theorem eval_pqLoopQ_of_decode {n k : ℕ} (hk_eq : pqKOf n = k)
    {Image : Type*} [DecidableEq Image]
    (g : List Bool → List Bool) (hg : ComputableInPolyTime g encBits encBits)
    (finiteFn : BitString n → Image) (encodeImg : Image ↪ List Bool)
    (hfg : ∀ x, g (List.ofFn x) = encodeImg (finiteFn x))
    (A : ClassicalQPT) (image : Image)
    (idx : Fin (HashPair.hashCount n))
    (rows : Fin (HashPair.hashCount n) → BitString n)
    (dig : BitString (idx.val + 1))
    (masks : Fin k → BitString n)
    (x : List Bool)
    (hdecX : pqDecTuple.decode x =
      (n, (encodeImg image, (idx.val,
        (List.ofFn ((blocksEquiv (m := HashPair.hashCount n) (k := n)).symm rows),
        (List.ofFn dig, List.ofFn ((blocksEquiv (m := k) (k := n)).symm masks))))))) :
    let O : RandMatrixPredictor n (HashPair.hashCount n) Image := pqMatrixOracle encodeImg A
    (pqLoopQ g hg A).eval x =
      ((finPi fun i : Fin n => finPi fun j : Fin (2 ^ k - 1) =>
        O image idx rows dig (Pi.single i 1 + ∑ l ∈ selSubset k j, masks l)).map
        fun ans => checkCandidates finiteFn image (randCandidateList ans)).map List.ofFn := by
  intro O
  let M := 2 ^ k - 1
  have hsels_eq : pqSelsOf n = nonzeroSelectors k := by
    simp only [pqSelsOf, pqGuessesOf, hk_eq, nonzeroSelectors]
  have hm_eq : pqMOf n = M := by
    dsimp only [pqMOf]; rw [hsels_eq, length_nonzeroSelectors]
  let qBit (t : ℕ) : PMF Bool :=
    let i := t / M
    let j := t % M
    let coord := ((BitString.listSingles n)[i]?).getD []
    let sel := ((nonzeroSelectors k)[j]?).getD []
    let maskRows := BitString.listRows k n (List.ofFn ((blocksEquiv (m := k) (k := n)).symm masks))
    let q := coord.zipWith Bool.xor (BitString.listXorSelected n sel maskRows)
    A.evalBit (encPair encUnary encBits (n,
      HashPair.wordObservation (encodeImg image) idx.val
        (List.ofFn ((blocksEquiv (m := HashPair.hashCount n) (k := n)).symm rows))
        (List.ofFn dig) q))
  have hstep_eq :
      (fun st : ℕ × List Bool =>
        (ProbComp.eval (pure (pqQueryAt x st.1, st))).bind fun qa =>
          (A.eval qa.1).bind fun ans =>
            ProbComp.eval (pqUpdQ ((x, qa.2), ans))) =
      (fun st : ℕ × List Bool => (qBit st.1).map fun b => (st.1 + 1, st.2 ++ [b])) := by
    funext st
    dsimp only [pqQueryAt, pqUpdQ]
    rw [ProbComp.eval_pure, PMF.pure_bind]
    simp only [ProbComp.eval_pure, hdecX, hsels_eq, hm_eq, hk_eq]
    dsimp only [qBit]
    rw [ClassicalQPT.evalBit_eq, PMF.map_comp]
    rfl
  have hcount_eq : (pqDecTuple.decode x).1 * pqMOf (pqDecTuple.decode x).1 = n * M := by
    rw [hdecX]; exact congrArg (n * ·) hm_eq
  have hqBit_eq (i : Fin n) (j : Fin M) :
      qBit (finProdFinEquiv (i, j)).val =
        O image idx rows dig (Pi.single i 1 + ∑ l ∈ selSubset k j, masks l) := by
    dsimp only [qBit, O, pqMatrixOracle]
    rw [finProdFinEquiv_val_div (i, j), finProdFinEquiv_val_mod (i, j), pqQueryWord_eq masks i j]
  have hpi_flat :
      (finPi fun t : Fin (n * M) => qBit t.val) =
      (finPi fun i : Fin n => finPi fun j : Fin M =>
        O image idx rows dig (Pi.single i 1 + ∑ l ∈ selSubset k j, masks l)).map
        fun ans t => ans (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 :=
    finPi_mul_eq_nested qBit
      (fun i j => O image idx rows dig (Pi.single i 1 + ∑ l ∈ selSubset k j, masks l)) hqBit_eq
  have hcomp :
      (fun st : ℕ × List Bool => pqFinQ g (x, st)) =
      (fun acc : List Bool =>
        wordCheckCandidates g n (encodeImg image)
          ((enumList k).map (wordCandidateFromTable (nonzeroSelectors k)
            (BitString.listRows n M acc)))) ∘ Prod.snd := by
    funext st
    dsimp only [Function.comp_apply, pqFinQ, pqDecodeTuple, pqGuessesOf]
    simp only [hdecX, hsels_eq, length_nonzeroSelectors, hk_eq]
    rfl
  let P : PMF (Fin n → Fin M → Bool) :=
    finPi fun i : Fin n => finPi fun j : Fin M =>
      O image idx rows dig (Pi.single i 1 + ∑ l ∈ selSubset k j, masks l)
  let F : List Bool → List Bool := fun acc =>
    wordCheckCandidates g n (encodeImg image)
      ((enumList k).map (wordCandidateFromTable (nonzeroSelectors k)
        (BitString.listRows n M acc)))
  let G : (Fin n → Fin M → Bool) → (Fin (n * M) → Bool) :=
    fun ans t => ans (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  calc (pqLoopQ g hg A).eval x
      = (bindIterate (n * M)
          (fun st : ℕ × List Bool => (qBit st.1).map fun b => (st.1 + 1, st.2 ++ [b]))
          (0, [])).map (F ∘ Prod.snd) := by
        rw [eval_pqLoopQ_raw, hcount_eq, hcomp,
          congrArg (fun f => bindIterate (n * M) f (0, [])) hstep_eq]
    _ = ((bindIterate (n * M)
          (fun st : ℕ × List Bool => (qBit st.1).map fun b => (st.1 + 1, st.2 ++ [b]))
          (0, [])).map Prod.snd).map F := (PMF.map_comp _ _ _).symm
    _ = ((finPi fun t : Fin (n * M) => qBit t.val).map List.ofFn).map F := by
        rw [bindIterate_collect_eq_finPi qBit (n * M)]
    _ = ((P.map G).map List.ofFn).map F := by rw [hpi_flat]
    _ = P.map (F ∘ List.ofFn ∘ G) := by rw [PMF.map_comp, PMF.map_comp]; rfl
    _ = P.map (List.ofFn ∘ fun ans => checkCandidates finiteFn image (randCandidateList ans)) :=
        congrArg (fun fn => P.map fn) (funext fun ans =>
          pqFinDecode_eq g finiteFn encodeImg hfg image ans)
    _ = (P.map fun ans => checkCandidates finiteFn image (randCandidateList ans)).map List.ofFn :=
        (PMF.map_comp _ _ _).symm

/-- Evaluation law of `pqLoopQ` on fixed pre-sampled parameters, keeping `k` abstract. -/
private theorem eval_pqLoopQ {n k : ℕ} (_hk_pos : 0 < k) (hk_eq : pqKOf n = k)
    {Image : Type*} [DecidableEq Image]
    (g : List Bool → List Bool) (hg : ComputableInPolyTime g encBits encBits)
    (finiteFn : BitString n → Image) (encodeImg : Image ↪ List Bool)
    (hfg : ∀ x, g (List.ofFn x) = encodeImg (finiteFn x))
    (A : ClassicalQPT) (image : Image)
    (idx : Fin (HashPair.hashCount n))
    (rows : Fin (HashPair.hashCount n) → BitString n)
    (dig : BitString (idx.val + 1))
    (masks : Fin k → BitString n) :
    let O : RandMatrixPredictor n (HashPair.hashCount n) Image := pqMatrixOracle encodeImg A
    (pqLoopQ g hg A).eval (pqETuple (n, (encodeImg image, (idx.val,
      (List.ofFn ((blocksEquiv (m := HashPair.hashCount n) (k := n)).symm rows),
      (List.ofFn dig, List.ofFn ((blocksEquiv (m := k) (k := n)).symm masks))))))) =
      ((finPi fun i : Fin n => finPi fun j : Fin (2 ^ k - 1) =>
        O image idx rows dig (Pi.single i 1 + ∑ l ∈ selSubset k j, masks l)).map
        fun ans => checkCandidates finiteFn image (randCandidateList ans)).map List.ofFn :=
  eval_pqLoopQ_of_decode hk_eq g hg finiteFn encodeImg hfg A image idx rows dig masks _
    (pqDecTuple.decode_enc _)

/-- Exact evaluation law of `buildPQMatrixInverter` matching `randMatrixInverter`. -/
private theorem eval_buildPQMatrixInverter {n : ℕ} {Image : Type*} [DecidableEq Image]
    (g : List Bool → List Bool) (hg : ComputableInPolyTime g encBits encBits)
    (finiteFn : BitString n → Image) (encodeImg : Image ↪ List Bool)
    (hfg : ∀ x, g (List.ofFn x) = encodeImg (finiteFn x))
    (A : ClassicalQPT) (image : Image) :
    let O : RandMatrixPredictor n (HashPair.hashCount n) Image := pqMatrixOracle encodeImg A
    (buildPQMatrixInverter g hg A).eval (encPair encUnary encBits (n, encodeImg image)) =
      (randMatrixInverter finiteFn O (precision 3 n) image).map List.ofFn := by
  intro O
  dsimp only [buildPQMatrixInverter]
  rw [ClassicalQPT.eval_bindProb]
  dsimp only [pqPreSample]
  have hdecIn : pqDecIn.decode (encPair encUnary encBits (n, encodeImg image)) =
      (n, encodeImg image) := pqDecIn.decode_enc _
  let k := maskCount n (precision 3 n)
  have hmatDist : uniformList (HashPair.hashCount n * n) =
      (PMF.uniformOfFintype (Fin (HashPair.hashCount n) → BitString n)).map
        (fun rows => List.ofFn ((blocksEquiv (m := HashPair.hashCount n) (k := n)).symm rows)) := by
    rw [uniformList,
      ← PMF.uniformOfFintype_map_equiv (blocksEquiv (m := HashPair.hashCount n) (k := n)).symm,
      PMF.map_comp]; rfl
  have hmasksDist : uniformList (k * n) =
      (PMF.uniformOfFintype (Fin k → BitString n)).map
        (fun masks => List.ofFn ((blocksEquiv (m := k) (k := n)).symm masks)) := by
    rw [uniformList,
      ← PMF.uniformOfFintype_map_equiv (blocksEquiv (m := k) (k := n)).symm,
      PMF.map_comp]; rfl
  have hk_eq : pqKOf n = k := rfl
  simp only [hdecIn, hk_eq]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, eval_sampleDyadicIndex,
    eval_sampleList, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, Function.comp_apply]
  simp only [hmatDist, hmasksDist, PMF.bind_map]
  simp only [uniformList, PMF.bind_map]
  dsimp only [randMatrixInverter_eq, randGuessInverter_eq, randInvertFixed_eq]
  rw [PMF.map_bind]
  congr 1; funext idx
  rw [PMF.map_bind]
  congr 1; funext rows
  dsimp only [Function.comp_apply]
  rw [PMF.map_bind]
  congr 1; funext dig
  dsimp only [Function.comp_apply]
  rw [PMF.map_bind]
  congr 1; funext masks
  dsimp only [Function.comp_apply]
  exact eval_pqLoopQ (maskCount_pos n _) rfl g hg finiteFn encodeImg hfg A image idx rows dig masks

/-! ### Main Theorem: Post-Quantum Pseudoentropy Pair from Any `QuantumOWF` -/

/-- Every quantumly secure one-way function yields a `SamplablePair` with inverse-linear
post-quantum pseudoentropy gap `1 / (2 * (n + 7))` against all uniform `ClassicalQPT`
predictors. -/
theorem QuantumOWF.exists_pqPseudoentropyPair (W : QuantumOWF) :
    ∃ pair : SamplablePair, PQHasGap pair (fun n => 1 / (2 * ((n : ℝ) + 7))) := by
  obtain ⟨W', outLen, houtLen, _⟩ := W.exists_fixedOutputLength
  let finiteFn (n : ℕ) (x : BitString n) : BitString (outLen n) :=
    BitString.ofList (outLen n) (W'.f (List.ofFn x))
  let encodeImg (n : ℕ) : BitString (outLen n) ↪ List Bool :=
    ⟨List.ofFn, fun _ _ h => List.ofFn_inj.mp h⟩
  have hencode (n : ℕ) (x : BitString n) :
      W'.f (List.ofFn x) = encodeImg n (finiteFn n x) :=
    (BitString.ofFn_ofList (by simp [houtLen])).symm
  let pair : SamplablePair :=
    HashPair.pair W'.f W'.polyTime_f finiteFn encodeImg hencode
  refine ⟨pair, ?_⟩
  have hgap_hc : PQHasGap pair (fun n => 1 / (HashPair.hashCount n : ℝ)) := by
    intro A
    let Inv := buildPQMatrixInverter W'.f W'.polyTime_f A
    have hloss : Negligible (fun n =>
        (128 * dyadicSize (16 * HashPair.hashCount n) ^ 2 : ℝ≥0) *
          (((BitString.uniformList n).bind fun x =>
            (Inv.eval (encPair encUnary encBits (n, W'.f x))).map fun x' =>
              decide (W'.f x' = W'.f x)) true).toNNReal) := by
      have hpoly : PolynomiallyBounded
          (fun n => 128 * dyadicSize (16 * HashPair.hashCount n) ^ 2) := by
        have := HashPair.hashCount_polynomiallyBounded
        fun_prop
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
        (W'.oneWay Inv).polynomiallyBounded_mul hpoly
    filter_upwards [hloss.eventually_le_inv_polynomial HashPair.hashCount_polynomiallyBounded
      (fun n => Nat.pos_of_ne_zero (NeZero.ne (HashPair.hashCount n))), eventually_ge_atTop 8]
      with n hsmall hn
    let O : RandMatrixPredictor n (HashPair.hashCount n) (BitString (outLen n)) :=
      fun img idx rows dig q =>
        A.evalBit (encPair encUnary encBits (n,
          HashPair.wordObservation (encodeImg n img) idx.val
            (List.ofFn ((blocksEquiv (m := HashPair.hashCount n) (k := n)).symm rows))
            (List.ofFn dig) (List.ofFn q)))
    have hpred_eq :
        ((ProbComp.eval (pair.sample n)).bind fun xb =>
          (A.evalBit (encPair encUnary encBits (n, xb.1))).map fun b => decide (b = xb.2)) =
        randMatrixPrediction (finiteFn n) O := by
      change (ProbComp.eval (HashPair.sample W'.f n)).bind _ = _
      rw [HashPair.eval_sample W'.f (finiteFn n) (encodeImg n) (hencode n)]
      dsimp only [HashPair.joint, HashPair.Seed, randMatrixPrediction_eq]
      rw [PMF.bind_map, PMF.bind_bind]
      have hbody (i : Fin (HashPair.hashCount n)) :
          ((PMF.uniformOfFintype (BitString (HashPair.hashCount n * n) × BitString n)).bind
            fun mq =>
              ((PMF.uniformOfFintype (BitString n)).map fun x =>
                (({ image := finiteFn n x, index := i, matrix := mq.1,
                    digest := HashPair.prefixHash i mq x, query := mq.2 } :
                    HashPair.Observation n (HashPair.hashCount n) (BitString (outLen n))),
                  x ⬝ᵥ mq.2)).bind fun xb =>
                (A.evalBit (encPair encUnary encBits (n,
                  HashPair.encodeObservation (encodeImg n) xb.1))).map fun b =>
                    decide (b = xb.2)) =
          (PMF.uniformOfFintype (BitString n)).bind fun x =>
            (PMF.uniformOfFintype (Fin (HashPair.hashCount n) → BitString n)).bind fun rows =>
              (PMF.uniformOfFintype (BitString n)).bind fun query =>
                (O (finiteFn n x) i rows
                  (LinearHash.hash (rows ∘ Fin.castLE (Nat.succ_le_of_lt i.isLt)) x) query).map
                  fun b => decide (b = x ⬝ᵥ query) := by
        rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
        rw [← PMF.uniformOfFintype_map_equiv (blocksEquiv (m := HashPair.hashCount n) (k :=
          n)).symm]
        rw [PMF.bind_map]
        have hstep1 :
            (PMF.uniformOfFintype (Fin (HashPair.hashCount n) → BitString n)).bind (fun rows =>
              (PMF.uniformOfFintype (BitString n)).bind (fun query =>
                (PMF.uniformOfFintype (BitString n)).bind (fun x =>
                  (O (finiteFn n x) i rows
                    (LinearHash.hash (rows ∘ Fin.castLE (Nat.succ_le_of_lt i.isLt)) x) query).map
                    fun b => decide (b = x ⬝ᵥ query)))) =
            (PMF.uniformOfFintype (BitString n)).bind fun x =>
              (PMF.uniformOfFintype (Fin (HashPair.hashCount n) → BitString n)).bind fun rows =>
                (PMF.uniformOfFintype (BitString n)).bind fun query =>
                  (O (finiteFn n x) i rows
                    (LinearHash.hash (rows ∘ Fin.castLE (Nat.succ_le_of_lt i.isLt)) x) query).map
                    fun b => decide (b = x ⬝ᵥ query) := by
          calc _ = (PMF.uniformOfFintype (Fin (HashPair.hashCount n) → BitString n)).bind
                    fun rows => (PMF.uniformOfFintype (BitString n)).bind fun x =>
                      (PMF.uniformOfFintype (BitString n)).bind fun query => _ := by
                  congr 1; funext rows; exact PMF.bind_comm _ _ _
            _ = _ := PMF.bind_comm _ _ _
        rw [← hstep1]
        congr 1; funext rows
        dsimp only [Function.comp_apply]
        rw [PMF.bind_map]
        congr 1; funext query
        dsimp only [Function.comp_apply]
        rw [PMF.bind_map]
        congr 1; funext x
        dsimp only [Function.comp_apply, HashPair.encodeObservation, HashPair.prefixHash, O]
        rw [Equiv.apply_symm_apply]
      have hmain :
          (PMF.uniformOfFintype (Fin (HashPair.hashCount n))).bind (fun i =>
            ((PMF.uniformOfFintype (BitString (HashPair.hashCount n * n) × BitString n)).bind
              fun mq =>
                ((PMF.uniformOfFintype (BitString n)).map fun x =>
                  (({ image := finiteFn n x, index := i, matrix := mq.1,
                      digest := HashPair.prefixHash i mq x, query := mq.2 } :
                      HashPair.Observation n (HashPair.hashCount n) (BitString (outLen n))),
                    x ⬝ᵥ mq.2))).bind fun xb =>
              (A.evalBit (encPair encUnary encBits (n,
                HashPair.encodeObservation (encodeImg n) xb.1))).map fun b =>
                  decide (b = xb.2)) =
          (PMF.uniformOfFintype (Fin (HashPair.hashCount n))).bind fun i =>
            (PMF.uniformOfFintype (BitString n)).bind fun x =>
              (PMF.uniformOfFintype (Fin (HashPair.hashCount n) → BitString n)).bind fun rows =>
                (PMF.uniformOfFintype (BitString n)).bind fun query =>
                  (O (finiteFn n x) i rows
                    (LinearHash.hash (rows ∘ Fin.castLE (Nat.succ_le_of_lt i.isLt)) x) query).map
                    fun b => decide (b = x ⬝ᵥ query) := by
        congr 1; funext i
        rw [PMF.bind_bind]
        exact hbody i
      simp only [Function.comp_def]
      rw [hmain]
      exact PMF.bind_comm _ _ _
    have hinv_eq :
        (((BitString.uniformList n).bind fun x =>
          (Inv.eval (encPair encUnary encBits (n, W'.f x))).map fun x' =>
            decide (W'.f x' = W'.f x)) true).toReal =
        (inversionExperiment (PMF.uniformOfFintype _) (finiteFn n)
          (randMatrixInverter (finiteFn n) O (precision 3 n)) true).toReal := by
      congr 2
      dsimp only [BitString.uniformList, inversionExperiment, Inv]
      rw [PMF.bind_map]
      simp only [PMF.monad_bind_eq_bind]
      refine congrArg (PMF.bind (PMF.uniformOfFintype (BitString n))) (funext fun x => ?_)
      dsimp only [Function.comp_apply]
      rw [hencode n x,
        eval_buildPQMatrixInverter W'.f W'.polyTime_f
          (finiteFn n) (encodeImg n) (hencode n) A (finiteFn n x),
        PMF.map_comp, ← PMF.bind_pure_comp]
      congr 1; funext z
      dsimp only [Function.comp_apply]
      rw [hencode n z]
      simp only [(encodeImg n).injective.eq_iff, beq_eq_decide]
      rfl
    have hbound := randMatrixPrediction_entropy_le (finiteFn n) (HashPair.hashCount_ge n) O
      (precision 3 n) (HashPair.precision_three_ge hn)
    have hsmallR :
        128 * (dyadicSize (16 * HashPair.hashCount n) : ℝ) ^ 2 *
          (inversionExperiment (PMF.uniformOfFintype _) (finiteFn n)
            (randMatrixInverter (finiteFn n) O (precision 3 n)) true).toReal ≤
        1 / (HashPair.hashCount n : ℝ) := by
      have h1 : ((128 * (dyadicSize (16 * HashPair.hashCount n) : ℝ≥0) ^ 2 *
          (((BitString.uniformList n).bind fun x =>
            (Inv.eval (encPair encUnary encBits (n, W'.f x))).map fun x' =>
              decide (W'.f x' = W'.f x)) true).toNNReal : ℝ≥0) : ℝ) ≤
          (1 / (HashPair.hashCount n : ℝ≥0) : ℝ) := by exact_mod_cast hsmall
      simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_natCast] at h1
      change 128 * (dyadicSize (16 * HashPair.hashCount n) : ℝ) ^ 2 *
          (((BitString.uniformList n).bind fun x =>
            (Inv.eval (encPair encUnary encBits (n, W'.f x))).map fun x' =>
              decide (W'.f x' = W'.f x)) true).toReal ≤
          1 / (HashPair.hashCount n : ℝ) at h1
      rwa [hinv_eq] at h1
    rw [hpred_eq]
    change 2 * (randMatrixPrediction (finiteFn n) O true).toReal - 1 ≤
      1 - PMF.conditionalEntropy (HashPair.joint (count := HashPair.hashCount n) (finiteFn n)) -
        1 / (HashPair.hashCount n : ℝ)
    have h2div : 2 / (HashPair.hashCount n : ℝ) =
        1 / (HashPair.hashCount n : ℝ) + 1 / (HashPair.hashCount n : ℝ) := by ring
    linarith
  exact hgap_hc.mono fun n => by
    apply one_div_le_one_div_of_le
    · exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (HashPair.hashCount n))
    · exact_mod_cast HashPair.hashCount_le n

end Papers.arxiv_2506_19542
