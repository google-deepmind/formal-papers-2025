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

public import Papers.arxiv_2506_19542.EFIDAmplify
import Papers.arxiv_2506_19542.EFIDToOWFHelpers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Probability.BitString.LinearHash
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.UniformNat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Post-Quantum One-Way Functions from EFID Pairs (Impagliazzo–Luby)

This module completes the reverse direction of `lem:EFID_OWF` (Goldreich 1990; Impagliazzo–Luby
1989): every post-quantum distributional one-way function family (`DistQuantumOWF`) yields a
post-quantum weak one-way function via two-universal linear hashing (`BitString.LinearHash`), and
hence a post-quantum strong one-way function (`QuantumOWF`) via Yao amplification
(`WeakQuantumOWF.exists_quantumOWF`). Combining with `EFIDPair.exists_distQuantumOWF` gives
`EFIDPair.exists_quantumOWF` under standard Lean axioms.

## Main results

* `Papers.arxiv_2506_19542.DistQuantumOWF.exists_quantumOWF`: every `DistQuantumOWF` yields a
  `QuantumOWF`.
* `Papers.arxiv_2506_19542.EFIDPair.exists_quantumOWF`: every `EFIDPair` yields a `QuantumOWF`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Turing.MultiTapeTM Filter
open scoped NNReal BigOperators

private theorem pmf_bind_apply_le_of_support {α β : Type*} (p : PMF α) (f g : α → PMF β) (b : β)
    (h : ∀ a ∈ p.support, f a b ≤ g a b) : (p.bind f) b ≤ (p.bind g) b := by
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ p.support
  · exact mul_le_mul_of_nonneg_left (h a ha) zero_le
  · rw [(PMF.apply_eq_zero_iff p a).mpr ha, zero_mul, zero_mul]

private theorem pmf_map_true_le {α : Type*} (p : PMF α) (P Q : α → Bool)
    (h : ∀ a, P a = true → Q a = true) : (p.map P) true ≤ (p.map Q) true := by
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_le_tsum fun a => ?_
  by_cases hP : P a = true
  · simp [hP, h a hP]
  · simp [hP]

/-! ### Impagliazzo–Luby Hash-Augmented Core and QPT Sampler Construction -/

private abbrev ilEncOut : (List Bool × List Bool × ℕ × List Bool) ↪ List Bool :=
  encPair encBits (encPair encBits (encPair encUnary encBits))

private def ilMh (D : DistQuantumOWF) (lam : ℕ) : ℕ := D.inLen lam + 8

private def ilBj (D : DistQuantumOWF) (lam : ℕ) : ℕ := Nat.log 2 (ilMh D lam) + 1

private def ilM (D : DistQuantumOWF) (lam : ℕ) : ℕ :=
  D.inLen lam + ilMh D lam * D.inLen lam + ilBj D lam

private def ilCore (D : DistQuantumOWF) (lam : ℕ) (input : List Bool) : List Bool :=
  let n := D.inLen lam
  let mh := ilMh D lam
  let bj := ilBj D lam
  let x := BitString.listRow n 0 input
  let seed := BitString.listRow (mh * n) 0 (input.drop n)
  let j_bits := BitString.listRow bj 0 (input.drop (n + mh * n))
  let k := min (BitString.boundedBinaryValue (dyadicSize mh) j_bits) mh
  ilEncOut (D.f lam x, (seed, (k, BitString.LinearHash.wordHash k seed x)))

private theorem ilMh_polyTime (D : DistQuantumOWF) :
    ComputableInPolyTime (ilMh D) encUnary encUnary :=
  D.polyTime_inLen.unary_add' (.const 8)

private theorem ilBj_polyTime (D : DistQuantumOWF) :
    ComputableInPolyTime (ilBj D) encUnary encUnary :=
  (ComputableInPolyTime.unary_log_two.comp (ilMh_polyTime D)).unary_add' (.const 1)

private theorem ilM_polyTime (D : DistQuantumOWF) :
    ComputableInPolyTime (ilM D) encUnary encUnary :=
  (D.polyTime_inLen.unary_add' ((ilMh_polyTime D).unary_mul' D.polyTime_inLen)).unary_add'
    (ilBj_polyTime D)

private theorem ilCore_polyTime (D : DistQuantumOWF) :
    ComputableInPolyTime (fun p : ℕ × List Bool => ilCore D p.1 p.2)
      (encPair encUnary encBits) encBits := by
  have hlam := ComputableInPolyTime.fst encUnary encBits
  have hin := ComputableInPolyTime.snd encUnary encBits
  have hn := D.polyTime_inLen.comp hlam
  have hmh := (ilMh_polyTime D).comp hlam
  have hbj := (ilBj_polyTime D).comp hlam
  have hmn := hmh.unary_mul' hn
  have hx := ComputableInPolyTime.bitsRowWithInput hn (.const 0) hin
  have hseed := ComputableInPolyTime.bitsRowWithInput hmn (.const 0)
    (ComputableInPolyTime.bitsDropWithInput hin hn)
  have hj_bits := ComputableInPolyTime.bitsRowWithInput hbj (.const 0)
    (ComputableInPolyTime.bitsDropWithInput hin (hn.unary_add' hmn))
  have hcap := ComputableInPolyTime.unary_dyadicSize.comp hmh
  have hj_val := ComputableInPolyTime.bitsBoundedBinaryValue.comp (hcap.prod hj_bits)
  have hk := hj_val.unary_min' hmh
  have hy := D.polyTime_f.comp (hlam.prod hx)
  have hhash := BitString.LinearHash.computableInPolyTime_wordHash hk hseed hx
  have hraw := ComputableInPolyTime.encoding_comp (hy.prod (hseed.prod (hk.prod hhash)))
  exact Eq.mp (congrArg (fun fn => ComputableInPolyTime fn (encPair encUnary encBits) encBits)
    (funext fun _ => by dsimp only [ilCore, Function.comp_apply])) hraw

/-- Build the `ClassicalQPT` descending-level distributional inverter from a weak inverter `A` for
`ilCore D`. -/
private theorem exists_ilInverter (D : DistQuantumOWF) (A : ClassicalQPT) :
    ∃ Inv : ClassicalQPT, ∀ (lam : ℕ) (y : List Bool),
      let n := D.inLen lam
      let mh := ilMh D lam
      let R : ℕ := 8192
      let algY (k : ℕ) (seed h : List Bool) : PMF (BitString n) :=
        (A.eval (encPair encUnary encBits (lam, ilEncOut (y, (seed, (k, h)))))).map fun ans =>
          BitString.ofList n (BitString.listRow n 0 ans)
      let hashOf (k : ℕ) (seed : List Bool) (x : BitString n) : List Bool :=
        BitString.LinearHash.wordHash k seed (List.ofFn x)
      let fiber : Finset (BitString n) := Finset.univ.filter fun x => D.f lam (List.ofFn x) = y
      let kAt (s : ℕ) : ℕ := mh - s / R
      let trial (s : ℕ) : PMF (Option (BitString n)) :=
        (BitString.uniformList (mh * n)).bind fun seed =>
          (BitString.uniformList (kAt s)).bind fun h =>
            (algY (kAt s) seed h).map fun x' =>
              if x' ∈ fiber ∧ hashOf (kAt s) seed x' = h then some x' else none
      let step (st : (ℕ × Bool) × List Bool) : PMF ((ℕ × Bool) × List Bool) :=
        (trial st.1.1).map fun o =>
          match o with
          | some a => if st.1.2 then ((st.1.1 + 1, true), st.2) else ((st.1.1 +
            1, true), List.ofFn a)
          | none => ((st.1.1 + 1, st.1.2), st.2)
      Inv.eval (encPair encUnary encBits (lam, y)) =
        (bindIterate (R * (mh + 1)) step ((0, false), [])).map fun st => st.2 := by
  classical
  let R : ℕ := 8192
  let dec := Decoder.unary.pair Decoder.bits
  have hdec1 : ComputableInPolyTime (fun z => (dec.decode z).1) encBits encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp dec.computableInPolyTime
  have hdec2 : ComputableInPolyTime (fun z => (dec.decode z).2) encBits encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp dec.computableInPolyTime
  let stEnc := encPair (encPair encUnary encBool) encBits
  let auxEnc := encPair stEnc (encPair encBits encBits)
  let count (z : List Bool) : ℕ := R * (ilMh D (dec.decode z).1 + 1)
  have hcount : ComputableInPolyTime count encBits encUnary :=
    (ComputableInPolyTime.const R).unary_mul'
      (((ilMh_polyTime D).comp hdec1).unary_add' (.const 1))
  let init (_ : List Bool) : (ℕ × Bool) × List Bool := ((0, false), [])
  have hinit : ComputableInPolyTime init encBits stEnc :=
    ((ComputableInPolyTime.const 0).prod (.const false)).prod (.const [])
  let prepQuery (p : List Bool × ((ℕ × Bool) × List Bool)) :
      ProbComp (List Bool × (((ℕ × Bool) × List Bool) × (List Bool × List Bool))) := do
    let lam := (dec.decode p.1).1
    let y := (dec.decode p.1).2
    let k := ilMh D lam - p.2.1.1 / R
    let seed ← BitString.sampleList (ilMh D lam * D.inLen lam)
    let h ← BitString.sampleList k
    pure (encPair encUnary encBits (lam, ilEncOut (y, (seed, (k, h)))), (p.2, (seed, h)))
  have hprep : IsPPTOn (encPair encBits stEnc) (encPair encBits auxEnc) prepQuery := by
    let E1 := encPair encBits stEnc
    have hz1 := ComputableInPolyTime.fst encBits stEnc
    have hst1 := ComputableInPolyTime.snd encBits stEnc
    have hlam1 := hdec1.comp hz1
    have hsSeed :=
      (((ilMh_polyTime D).comp hlam1).unary_mul' (D.polyTime_inLen.comp hlam1)).sampleList
    let E2 := encPair E1 encBits
    have hf2 := ComputableInPolyTime.fst E1 encBits
    have hseed2 := ComputableInPolyTime.snd E1 encBits
    have hz2 := hz1.comp hf2
    have hst2 := hst1.comp hf2
    have hlam2 := hdec1.comp hz2
    have hstep2 := (ComputableInPolyTime.fst encUnary encBool).comp
      ((ComputableInPolyTime.fst (encPair encUnary encBool) encBits).comp hst2)
    have hk2 : ComputableInPolyTime
        (fun p : (List Bool × ((ℕ × Bool) × List Bool)) × List Bool =>
          ilMh D (dec.decode p.1.1).1 - p.1.2.1.1 / R) E2 encUnary :=
      ((ilMh_polyTime D).comp hlam2).unary_sub' (hstep2.unary_div' (.const R))
    have hsH := hk2.sampleList
    let E3 := encPair E2 encBits
    have hf3 := ComputableInPolyTime.fst E2 encBits
    have hh3 := ComputableInPolyTime.snd E2 encBits
    have hseed3 := hseed2.comp hf3
    have hz3 := hz2.comp hf3
    have hst3 := hst2.comp hf3
    have hlam3 := hdec1.comp hz3
    have hy3 := hdec2.comp hz3
    have hk3 := hk2.comp hf3
    have hout3 : ComputableInPolyTime
        (fun p : ((List Bool × ((ℕ × Bool) × List Bool)) × List Bool) × List Bool =>
          encPair encUnary encBits ((dec.decode p.1.1.1).1,
            ilEncOut ((dec.decode p.1.1.1).2, (p.1.2,
              (ilMh D (dec.decode p.1.1.1).1 - p.1.1.2.1.1 / R, p.2))))) E3 encBits :=
      (ComputableInPolyTime.of_eq (f := encPair encUnary encBits) (encOut := encBits)
        fun _ => rfl).comp
        (hlam3.prod ((ComputableInPolyTime.of_eq (f := ilEncOut) (encOut := encBits)
          fun _ => rfl).comp (hy3.prod (hseed3.prod (hk3.prod hh3)))))
    have haux3 := hst3.prod (hseed3.prod hh3)
    exact hsSeed.bind_with (hsH.bind_with (hout3.prod haux3).isPPTOn)
  let update (p : (List Bool × (((ℕ × Bool) × List Bool) × (List Bool × List Bool))) × List Bool) :
      ProbComp ((ℕ × Bool) × List Bool) :=
    let lam := (dec.decode p.1.1).1
    let y := (dec.decode p.1.1).2
    let st := p.1.2.1
    let seed := p.1.2.2.1
    let h := p.1.2.2.2
    let k := ilMh D lam - st.1.1 / R
    let x' := BitString.listRow (D.inLen lam) 0 p.2
    let ok := (D.f lam x' == y) && (BitString.LinearHash.wordHash k seed x' == h)
    pure (if st.1.2 then ((st.1.1 + 1, true), st.2)
          else if ok then ((st.1.1 + 1, true), x') else ((st.1.1 + 1, false), st.2))
  have hupd : IsPPTOn (encPair (encPair encBits auxEnc) encBits) stEnc update := by
    let E1 := encPair encBits auxEnc
    have hf := ComputableInPolyTime.fst E1 encBits
    have hans := ComputableInPolyTime.snd E1 encBits
    have hz := (ComputableInPolyTime.fst encBits auxEnc).comp hf
    have haux := (ComputableInPolyTime.snd encBits auxEnc).comp hf
    have hst := (ComputableInPolyTime.fst stEnc (encPair encBits encBits)).comp haux
    have hsh := (ComputableInPolyTime.snd stEnc (encPair encBits encBits)).comp haux
    have hseed := (ComputableInPolyTime.fst encBits encBits).comp hsh
    have hh := (ComputableInPolyTime.snd encBits encBits).comp hsh
    have hlam := hdec1.comp hz
    have hy := hdec2.comp hz
    have hst1 := (ComputableInPolyTime.fst (encPair encUnary encBool) encBits).comp hst
    have hstep := (ComputableInPolyTime.fst encUnary encBool).comp hst1
    have hfound := (ComputableInPolyTime.snd encUnary encBool).comp hst1
    have hbest := (ComputableInPolyTime.snd (encPair encUnary encBool) encBits).comp hst
    have hk := ((ilMh_polyTime D).comp hlam).unary_sub' (hstep.unary_div' (.const R))
    have hx' := ComputableInPolyTime.bitsRowWithInput (D.polyTime_inLen.comp hlam) (.const 0) hans
    have hfx' := D.polyTime_f.comp (hlam.prod hx')
    have hwh := BitString.LinearHash.computableInPolyTime_wordHash hk hseed hx'
    have hok := ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.beq hfx' hy).prod (ComputableInPolyTime.beq hwh hh))
    have hstep1 := hstep.unary_add' (.const 1)
    have hbrT := (hstep1.prod (ComputableInPolyTime.const (encOut := encBool) true)).prod hbest
    have hbrOk := (hstep1.prod (ComputableInPolyTime.const (encOut := encBool) true)).prod hx'
    have hbrNo := (hstep1.prod (ComputableInPolyTime.const (encOut := encBool) false)).prod hbest
    exact (hfound.ite hbrT (hok.ite hbrOk hbrNo)).isPPTOn
  let finish (p : List Bool × ((ℕ × Bool) × List Bool)) : List Bool := p.2.2
  have hfin : ComputableInPolyTime finish (encPair encBits stEnc) encBits :=
    (ComputableInPolyTime.snd (encPair encUnary encBool) encBits).comp
      (ComputableInPolyTime.snd encBits stEnc)
  let inv (z : List Bool) (i : ℕ) (st : (ℕ × Bool) × List Bool) : Prop :=
    st.1.1 = i ∧ st.2.length ≤ D.inLen (dec.decode z).1
  have hinv_init (z : List Bool) : inv z 0 (init z) := ⟨rfl, Nat.zero_le _⟩
  have hinv_step (z : List Bool) (i : ℕ) (st : (ℕ × Bool) × List Bool) (_hi : i < count z)
      (hst : inv z i st) (q0 : List Bool)
      (aux : ((ℕ × Bool) × List Bool) × (List Bool × List Bool))
      (hqa : (q0, aux) ∈ (ProbComp.eval (prepQuery (z, st))).support)
      (ans : List Bool) (st' : (ℕ × Bool) × List Bool)
      (hnext : st' ∈ (ProbComp.eval (update ((z, aux), ans))).support) :
      inv z (i + 1) st' := by
    dsimp only [prepQuery] at hqa
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hqa
    obtain ⟨seed, -, h1⟩ := hqa
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at h1
    obtain ⟨h, -, h2⟩ := h1
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h2
    obtain ⟨-, rfl⟩ := h2
    dsimp only [update] at hnext
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hnext
    subst hnext
    split_ifs
    · exact ⟨by simp [hst.1], hst.2⟩
    · exact ⟨by simp [hst.1], (BitString.length_listRow _ _ _).le⟩
    · exact ⟨by simp [hst.1], hst.2⟩
  have hbound_st : ComputableInPolyTime
      (fun z : List Bool => 2 * (2 * count z + 1 + 1) + 1 + D.inLen (dec.decode z).1)
      encBits encUnary :=
    (((ComputableInPolyTime.const 2).unary_mul'
      ((((ComputableInPolyTime.const 2).unary_mul' hcount).unary_add' (.const 1)).unary_add'
        (.const 1))).unary_add' (.const 1)).unary_add' (D.polyTime_inLen.comp hdec1)
  obtain ⟨cS, dS, hpbS⟩ := exists_poly_bound hbound_st
  have hinv_bound (z : List Bool) (i : ℕ) (st : (ℕ × Bool) × List Bool) (hi : i ≤ count z)
      (hst : inv z i st) : (stEnc st).length ≤ cS * (z.length + 1) ^ dS := by
    have h1 := hpbS z
    rw [encBits_apply] at h1
    dsimp only [stEnc]
    rw [length_encPair, length_encPair, encUnary_apply, List.length_replicate, encBool_apply,
      List.length_singleton, encBits_apply]
    have h2 : 2 * (2 * st.1.1 + 1 + 1) + 1 + st.2.length ≤
        2 * (2 * count z + 1 + 1) + 1 + D.inLen (dec.decode z).1 := by
      have := hst.1; have := hst.2; omega
    exact h2.trans h1
  refine ⟨A.evalLoop count hcount init hinit prepQuery hprep update hupd finish hfin
    inv hinv_init hinv_step cS dS hinv_bound, fun lam y => ?_⟩
  intro n mh R' algY hashOf fiber kAt trial step
  let z := encPair encUnary encBits (lam, y)
  have hdec_z : dec.decode z = (lam, y) := dec.decode_enc (lam, y)
  have h1 := ClassicalQPT.eval_evalLoop A count hcount init hinit prepQuery hprep update hupd
    finish hfin inv hinv_init hinv_step cS dS hinv_bound z
  have hcnt : count z = R' * (mh + 1) := by dsimp only [count, mh, R, R']; rw [hdec_z]
  rw [h1, hcnt]
  refine congrArg (fun s => (bindIterate (R' * (mh + 1)) s ((0, false), [])).map fun st => st.2) ?_
  funext st
  dsimp only [prepQuery, update, step, trial, algY, kAt, n, mh, R, R']
  simp only [hdec_z, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
  congr 1; funext seed; congr 1; funext h
  rw [PMF.map_comp, PMF.map_comp, ← PMF.bind_pure_comp]
  congr 1; funext ans; dsimp only [Function.comp_apply]
  set x' := BitString.listRow (D.inLen lam) 0 ans
  have hof : List.ofFn (BitString.ofList (D.inLen lam) x') = x' :=
    BitString.ofFn_ofList (BitString.length_listRow _ _ _)
  have hok_iff :
      ((D.f lam x' == y) && (BitString.LinearHash.wordHash (ilMh D lam -
        st.1.1 / 8192) seed x' == h))
        = true ↔
      (BitString.ofList (D.inLen lam) x' ∈ fiber ∧
        hashOf (ilMh D lam - st.1.1 / 8192) seed (BitString.ofList (D.inLen lam) x') = h) := by
    simp [fiber, hashOf, hof]
  by_cases hok : BitString.ofList (D.inLen lam) x' ∈ fiber ∧
      hashOf (ilMh D lam - st.1.1 / 8192) seed (BitString.ofList (D.inLen lam) x') = h
  · have hokb := hok_iff.mpr hok
    cases st.1.2 <;> simp [hok, hokb, hof]
  · have hokb : ((D.f lam x' == y) &&
        (BitString.LinearHash.wordHash (ilMh D lam - st.1.1 / 8192) seed x' == h)) = false :=
      Bool.eq_false_iff.mpr (mt hok_iff.mp hok)
    cases st.1.2 <;> simp [hok, hokb]

/-! ### Step A: Relating Average Per-Level Hash Error to Weak Inversion Failure -/

private noncomputable def ilImgDist (D : DistQuantumOWF) (lam : ℕ) : PMF (List Bool) :=
  (PMF.uniformOfFintype (BitString (D.inLen lam))).map fun x => D.f lam (List.ofFn x)

private def ilImgSet (D : DistQuantumOWF) (lam : ℕ) : Finset (List Bool) :=
  Finset.univ.image fun x : BitString (D.inLen lam) => D.f lam (List.ofFn x)

private def ilFiber (D : DistQuantumOWF) (lam : ℕ) (y : List Bool) :
    Finset (BitString (D.inLen lam)) :=
  Finset.univ.filter fun x => D.f lam (List.ofFn x) = y

private noncomputable def ilAlgY (D : DistQuantumOWF) (A : ClassicalQPT) (lam : ℕ)
    (y : List Bool) (k : ℕ) (seed h : List Bool) : PMF (BitString (D.inLen lam)) :=
  (A.eval (encPair encUnary encBits (lam, ilEncOut (y, (seed, (k, h)))))).map fun ans =>
    BitString.ofList (D.inLen lam) (BitString.listRow (D.inLen lam) 0 ans)

private def ilHashOf (n : ℕ) (k : ℕ) (seed : List Bool) (x : BitString n) : List Bool :=
  BitString.LinearHash.wordHash k seed (List.ofFn x)

private noncomputable def ilEpsK (D : DistQuantumOWF) (A : ClassicalQPT) (lam : ℕ)
    (y : List Bool) (k : ℕ) : ℝ :=
  if hne : (ilFiber D lam y).Nonempty then
    (((@PMF.uniformOfFintype _ _ hne.to_subtype).bind fun x =>
      (BitString.uniformList (ilMh D lam * D.inLen lam)).bind fun seed =>
        (ilAlgY D A lam y k seed (ilHashOf (D.inLen lam) k seed x.1)).map fun x' =>
          decide (¬ (x' ∈ ilFiber D lam y ∧
            ilHashOf (D.inLen lam) k seed x' = ilHashOf (D.inLen lam) k seed x.1))) true).toReal
  else 0

private theorem il_fiber_group (D : DistQuantumOWF) (A : ClassicalQPT) (lam : ℕ) :
    (∑ y ∈ ilImgSet D lam, (ilImgDist D lam y).toReal *
        ∑ k ∈ Finset.range (ilMh D lam + 1), ilEpsK D A lam y k) =
      ∑ x : BitString (D.inLen lam),
        (PMF.uniformOfFintype (BitString (D.inLen lam)) x).toReal *
          ∑ k ∈ Finset.range (ilMh D lam + 1),
            (((BitString.uniformList (ilMh D lam * D.inLen lam)).bind fun seed =>
              (ilAlgY D A lam (D.f lam (List.ofFn x)) k seed
                (ilHashOf (D.inLen lam) k seed x)).map fun x' =>
                decide (¬ (x' ∈ ilFiber D lam (D.f lam (List.ofFn x)) ∧
                  ilHashOf (D.inLen lam) k seed x' =
                    ilHashOf (D.inLen lam) k seed x))) true).toReal := by
  let n := D.inLen lam
  let mh := ilMh D lam
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := ilImgSet D lam)
      (g := fun x : BitString n => D.f lam (List.ofFn x))
      (fun x _ => Finset.mem_image_of_mem (fun x : BitString n => D.f lam (List.ofFn x))
        (Finset.mem_univ x))]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨x0, -, rfl⟩ := Finset.mem_image.mp hy
  set y := D.f lam (List.ofFn x0)
  have hne : (ilFiber D lam y).Nonempty := ⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have himg_y : (ilImgDist D lam y).toReal = ((ilFiber D lam y).card : ℝ) / (2 : ℝ) ^ n := by
    dsimp only [ilImgDist]
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => by split_ifs <;> [exact PMF.apply_ne_top _ _; simp])]
    trans (∑ _x ∈ ilFiber D lam y, (1 / (2 : ℝ) ^ n))
    · rw [ilFiber, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : D.f lam (List.ofFn x) = y
      · rw [ite_eq_left h.symm, ite_eq_left h, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
          ENNReal.toReal_natCast]
        simp [one_div, n]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, ENNReal.toReal_zero]
    · rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [himg_y, Finset.mul_sum]
  have hrhs_eq :
      (∑ x ∈ ilFiber D lam y, (PMF.uniformOfFintype (BitString n) x).toReal *
        ∑ k ∈ Finset.range (mh + 1),
          (((BitString.uniformList (mh * n)).bind fun seed =>
            (ilAlgY D A lam (D.f lam (List.ofFn x)) k seed (ilHashOf n k seed x)).map fun x' =>
              decide (¬ (x' ∈ ilFiber D lam (D.f lam (List.ofFn x)) ∧
                ilHashOf n k seed x' = ilHashOf n k seed x))) true).toReal) =
      ∑ k ∈ Finset.range (mh + 1),
        ∑ x ∈ ilFiber D lam y, (1 / (2 : ℝ) ^ n) *
          (((BitString.uniformList (mh * n)).bind fun seed =>
            (ilAlgY D A lam y k seed (ilHashOf n k seed x)).map fun x' =>
              decide (¬ (x' ∈ ilFiber D lam y ∧
                ilHashOf n k seed x' = ilHashOf n k seed x))) true).toReal := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x hx => ?_
    have hfx : D.f lam (List.ofFn x) = y := (Finset.mem_filter.mp hx).2
    rw [hfx, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp [BitString, one_div]
  change _ = ∑ x ∈ ilFiber D lam y, _
  rw [hrhs_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [ilEpsK]; rw [dite_eq_left hne, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _))]
  simp_rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, Fintype.card_coe,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.mul_sum]
  dsimp only [n, mh]
  rw [Finset.sum_coe_sort (ilFiber D lam y) fun x =>
    (((BitString.uniformList (ilMh D lam * D.inLen lam)).bind fun seed =>
      (ilAlgY D A lam y k seed (ilHashOf (D.inLen lam) k seed x)).map fun x' =>
        decide (¬ (x' ∈ ilFiber D lam y ∧
          ilHashOf (D.inLen lam) k seed x' = ilHashOf (D.inLen lam) k seed x))) true).toReal]
  have hcard_ne : ((ilFiber D lam y).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
  field_simp

private theorem il_sum_eps_lt (D : DistQuantumOWF) (A : ClassicalQPT) (lam : ℕ)
    (hfail_lt :
      (((BitString.uniformList (ilM D lam)).bind fun input =>
        (A.eval (encPair encUnary encBits (lam, ilCore D lam input))).map fun cand =>
          decide (ilCore D lam (cand.take (ilM D lam)) ≠ ilCore D lam input)) true).toReal <
      1 / (4096 * ((D.inLen lam + 9 : ℕ) : ℝ))) :
    (∑ y ∈ ilImgSet D lam, (ilImgDist D lam y).toReal *
      ∑ k ∈ Finset.range (ilMh D lam + 1), ilEpsK D A lam y k) < 1 / 2048 := by
  let n := D.inLen lam
  let mh := ilMh D lam
  let bj := ilBj D lam
  have hsplitM :
      BitString.uniformList (ilM D lam) =
        (BitString.uniformList n).bind fun x =>
          (BitString.uniformList (mh * n)).bind fun seed =>
            (BitString.uniformList bj).map fun j_bits => (x ++ seed) ++ j_bits := by
    dsimp only [ilM, n, mh, bj]
    rw [BitString.uniformList_add (D.inLen lam + ilMh D lam * D.inLen lam) (ilBj D lam),
      BitString.uniformList_add (D.inLen lam) (ilMh D lam * D.inLen lam), PMF.bind_bind]
    congr 1; funext x; rw [PMF.bind_map]; rfl
  have hrow_extract (x seed j_bits : List Bool) (hx : x.length = n)
      (hseed : seed.length = mh * n) (hj : j_bits.length = bj) :
      BitString.listRow n 0 ((x ++ seed) ++ j_bits) = x ∧
      BitString.listRow (mh * n) 0 (((x ++ seed) ++ j_bits).drop n) = seed ∧
      BitString.listRow bj 0 (((x ++ seed) ++ j_bits).drop (n + mh * n)) = j_bits := by
    have hrow0 (w : List Bool) (L : ℕ) (hL : L ≤ w.length) :
        BitString.listRow L 0 w = w.take L := by
      apply List.ext_getElem
      · simp [BitString.length_listRow, hL]
      · intro i hi _
        rw [BitString.length_listRow] at hi
        rw [BitString.getElem_listRow hi, List.getElem_take, List.getD_eq_getElem?_getD,
          zero_mul, zero_add, List.getElem?_eq_getElem (lt_of_lt_of_le hi hL), Option.getD_some]
    refine ⟨?_, ?_, ?_⟩
    · rw [hrow0 _ _ (by simp [hx]), List.append_assoc, List.take_left' hx]
    · rw [List.append_assoc, List.drop_left' hx, hrow0 _ _ (by simp [hseed]),
        List.take_left' hseed]
    · rw [List.drop_left' (by simp [hx, hseed]), hrow0 _ _ (by simp [hj]),
        List.take_of_length_le hj.le]
  let gOf (x : BitString n) (j : ℕ) : ℝ :=
    (((BitString.uniformList (mh * n)).bind fun seed =>
      (A.eval (encPair encUnary encBits (lam,
        ilEncOut (D.f lam (List.ofFn x), (seed, (min j mh,
          ilHashOf n (min j mh) seed x)))))).map fun cand =>
        decide (ilCore D lam (cand.take (ilM D lam)) ≠
          ilEncOut (D.f lam (List.ofFn x), (seed, (min j mh,
            ilHashOf n (min j mh) seed x))))) true).toReal
  have hfail_ge :
      (1 / (dyadicSize mh : ℝ)) *
        (∑ y ∈ ilImgSet D lam, (ilImgDist D lam y).toReal *
          ∑ k ∈ Finset.range (mh + 1), ilEpsK D A lam y k) ≤
      (((BitString.uniformList (ilM D lam)).bind fun input =>
        (A.eval (encPair encUnary encBits (lam, ilCore D lam input))).map fun cand =>
          decide (ilCore D lam (cand.take (ilM D lam)) ≠ ilCore D lam input)) true).toReal := by
    rw [hsplitM, PMF.bind_bind]
    have hstep1 :
        (((BitString.uniformList n).bind fun x =>
          (BitString.uniformList (mh * n)).bind fun seed =>
            (BitString.uniformList bj).bind fun j_bits =>
              (A.eval (encPair encUnary encBits (lam, ilCore D lam ((x ++ seed) ++ j_bits)))).map
                fun cand => decide (ilCore D lam (cand.take (ilM D lam)) ≠
                  ilCore D lam ((x ++ seed) ++ j_bits))) true).toReal =
        ∑ x : BitString n, (PMF.uniformOfFintype (BitString n) x).toReal *
          ∑ j : Fin (dyadicSize mh), (1 / (dyadicSize mh : ℝ)) * gOf x j.val := by
      have houter : BitString.uniformList n =
          (PMF.uniformOfFintype (BitString n)).map List.ofFn := rfl
      rw [houter, PMF.bind_map, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ENNReal.toReal_mul]; congr 1
      dsimp only [Function.comp_apply]
      have hcore_val :
          ((BitString.uniformList (mh * n)).bind fun seed =>
            (BitString.uniformList bj).bind fun j_bits =>
              (A.eval (encPair encUnary encBits (lam,
                ilCore D lam ((List.ofFn x ++ seed) ++ j_bits)))).map fun cand =>
                decide (ilCore D lam (cand.take (ilM D lam)) ≠
                  ilCore D lam ((List.ofFn x ++ seed) ++ j_bits))) =
          (PMF.uniformOfFintype (Fin (dyadicSize mh))).bind fun j =>
            (BitString.uniformList (mh * n)).bind fun seed =>
              (A.eval (encPair encUnary encBits (lam,
                ilEncOut (D.f lam (List.ofFn x), (seed, (min j.val mh,
                  ilHashOf n (min j.val mh) seed x)))))).map fun cand =>
                decide (ilCore D lam (cand.take (ilM D lam)) ≠
                  ilEncOut (D.f lam (List.ofFn x), (seed, (min j.val mh,
                    ilHashOf n (min j.val mh) seed x)))) := by
        rw [PMF.bind_comm]
        have hj_law :
            (BitString.uniformList bj).map (BitString.boundedBinaryValue (dyadicSize mh)) =
            (PMF.uniformOfFintype (Fin (dyadicSize mh))).map Fin.val := by
          have h := ProbComp.eval_sampleDyadicIndex mh
          simpa [ProbComp.sampleDyadicIndex, ProbComp.eval_map, BitString.eval_sampleList, bj,
            ilBj, mh] using h
        have hcongr_j :
            ((BitString.uniformList bj).bind fun j_bits =>
              (BitString.uniformList (mh * n)).bind fun seed =>
                (A.eval (encPair encUnary encBits (lam,
                  ilCore D lam ((List.ofFn x ++ seed) ++ j_bits)))).map fun cand =>
                  decide (ilCore D lam (cand.take (ilM D lam)) ≠
                    ilCore D lam ((List.ofFn x ++ seed) ++ j_bits))) =
            ((BitString.uniformList bj).map
              (BitString.boundedBinaryValue (dyadicSize mh))).bind fun jv =>
              (BitString.uniformList (mh * n)).bind fun seed =>
                (A.eval (encPair encUnary encBits (lam,
                  ilEncOut (D.f lam (List.ofFn x), (seed, (min jv mh,
                    ilHashOf n (min jv mh) seed x)))))).map fun cand =>
                  decide (ilCore D lam (cand.take (ilM D lam)) ≠
                    ilEncOut (D.f lam (List.ofFn x), (seed, (min jv mh,
                      ilHashOf n (min jv mh) seed x)))) := by
          rw [PMF.bind_map]
          refine pmf_bind_congr_support _ _ _ fun j_bits hj_supp => ?_
          have hj_len : j_bits.length = bj :=
            BitString.length_of_mem_support_uniformList hj_supp
          refine pmf_bind_congr_support _ _ _ fun seed hs_supp => ?_
          have hs_len : seed.length = mh * n :=
            BitString.length_of_mem_support_uniformList hs_supp
          obtain ⟨hr1, hr2, hr3⟩ := hrow_extract (List.ofFn x) seed j_bits List.length_ofFn
            hs_len hj_len
          have hcore_eq :
              ilCore D lam ((List.ofFn x ++ seed) ++ j_bits) =
              ilEncOut (D.f lam (List.ofFn x), (seed,
                (min (BitString.boundedBinaryValue (dyadicSize mh) j_bits) mh,
                  ilHashOf n (min (BitString.boundedBinaryValue (dyadicSize mh) j_bits) mh)
                    seed x))) := by
            dsimp only [ilCore, ilHashOf, n, mh, bj] at hr1 hr2 hr3 ⊢
            rw [hr1, hr2, hr3]
          simp only [hcore_eq]
        rw [hcongr_j, hj_law, PMF.bind_map]; rfl
      rw [hcore_val, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, one_div]
    have hdrop_lt : mh + 1 ≤ dyadicSize mh := lt_dyadicSize mh
    have hmap_bind :
        (((BitString.uniformList n).bind fun x =>
          ((BitString.uniformList (mh * n)).bind fun seed =>
            (BitString.uniformList bj).map fun j_bits => (x ++ seed) ++ j_bits).bind fun input =>
              (A.eval (encPair encUnary encBits (lam, ilCore D lam input))).map fun cand =>
                decide (ilCore D lam (cand.take (ilM D lam)) ≠ ilCore D lam input)) true).toReal =
        (((BitString.uniformList n).bind fun x =>
          (BitString.uniformList (mh * n)).bind fun seed =>
            (BitString.uniformList bj).bind fun j_bits =>
              (A.eval (encPair encUnary encBits (lam, ilCore D lam ((x ++ seed) ++ j_bits)))).map
                fun cand => decide (ilCore D lam (cand.take (ilM D lam)) ≠
                  ilCore D lam ((x ++ seed) ++ j_bits))) true).toReal := by
      congr 2; congr 1; funext x; rw [PMF.bind_bind]
      congr 1; funext seed; rw [PMF.bind_map]; rfl
    rw [il_fiber_group D A lam, hmap_bind, hstep1, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [Finset.mul_sum]
    have hterm (k : Fin (mh + 1)) :
        (((BitString.uniformList (mh * n)).bind fun seed =>
          (ilAlgY D A lam (D.f lam (List.ofFn x)) k.val seed (ilHashOf n k.val seed x)).map
            fun x' => decide (¬ (x' ∈ ilFiber D lam (D.f lam (List.ofFn x)) ∧
              ilHashOf n k.val seed x' = ilHashOf n k.val seed x))) true).toReal ≤ gOf x k.val := by
      dsimp only [gOf]
      have hmin : min k.val mh = k.val := Nat.min_eq_left (by omega)
      rw [hmin]
      refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
      refine pmf_bind_apply_le_of_support _ _ _ true fun seed _ => ?_
      dsimp only [ilAlgY]; rw [PMF.map_comp]
      refine pmf_map_true_le _ _ _ fun cand hfail => ?_
      dsimp only [Function.comp_apply] at hfail ⊢
      rw [decide_eq_true_eq] at hfail ⊢
      intro heq; apply hfail
      dsimp only [ilCore] at heq
      have hparts := ilEncOut.injective heq
      simp only [Prod.mk.injEq] at hparts
      obtain ⟨hf_eq, hseed_eq, hk_eq, hhash_eq⟩ := hparts
      have hx'_eq :
          List.ofFn (BitString.ofList n (BitString.listRow n 0 cand)) =
            BitString.listRow n 0 (cand.take (ilM D lam)) := by
        rw [BitString.ofFn_ofList (BitString.length_listRow _ _ _)]
        apply List.ext_getElem (by simp [BitString.length_listRow])
        intro i hi _
        rw [BitString.length_listRow] at hi
        rw [BitString.getElem_listRow hi, BitString.getElem_listRow hi, zero_mul, zero_add]
        have hltM : i < ilM D lam := lt_of_lt_of_le hi (by dsimp [ilM, n]; omega)
        simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hltM]
      rw [hseed_eq, hk_eq] at hhash_eq
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hx'_eq]; exact hf_eq
      · dsimp only [ilHashOf]; rw [hx'_eq]; exact hhash_eq
    have hfilter :
        (∑ j ∈ Finset.univ.filter (fun j : Fin (dyadicSize mh) => j.val < mh + 1),
          (1 / (dyadicSize mh : ℝ)) * gOf x j.val) ≤
        ∑ j : Fin (dyadicSize mh), (1 / (dyadicSize mh : ℝ)) * gOf x j.val :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => mul_nonneg (by positivity) ENNReal.toReal_nonneg
    refine le_trans ?_ hfilter
    rw [← Fin.sum_univ_eq_sum_range _ (mh + 1)]
    have hbij :
        (∑ j ∈ Finset.univ.filter (fun j : Fin (dyadicSize mh) => j.val < mh + 1),
          (1 / (dyadicSize mh : ℝ)) * gOf x j.val) =
        ∑ k : Fin (mh + 1), (1 / (dyadicSize mh : ℝ)) * gOf x k.val := by
      symm
      refine Finset.sum_bij (fun k _ => (⟨k.val, lt_of_lt_of_le k.isLt hdrop_lt⟩ :
        Fin (dyadicSize mh))) (fun k _ => by simp [Nat.lt_succ_iff.mp k.isLt])
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => ⟨⟨j.val, by simpa using hj⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    rw [hbij]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hterm k) (by positivity)
  have hD_le : (dyadicSize mh : ℝ) ≤ 2 * ((n + 9 : ℕ) : ℝ) := by
    have h1 : dyadicSize mh ≤ 2 * (mh + 1) := by
      have h2 : dyadicSize mh = 2 ^ (Nat.log 2 mh + 1) := rfl
      rw [h2, pow_succ]
      by_cases hm0 : mh = 0
      · simp [hm0]
      · have := Nat.pow_log_le_self 2 hm0; omega
    have h2 : mh + 1 = n + 9 := rfl
    rw [h2] at h1; exact_mod_cast h1
  have hD_pos : (0 : ℝ) < dyadicSize mh := Nat.cast_pos.mpr (dyadicSize_pos _)
  have h1 := hfail_ge.trans_lt hfail_lt
  have h2 : (∑ y ∈ ilImgSet D lam, (ilImgDist D lam y).toReal *
      ∑ k ∈ Finset.range (mh + 1), ilEpsK D A lam y k) <
      (dyadicSize mh : ℝ) * (1 / (4096 * ((n + 9 : ℕ) : ℝ))) := by
    have := mul_lt_mul_of_pos_left h1 hD_pos
    rwa [← mul_assoc, mul_one_div_cancel hD_pos.ne', one_mul] at this
  have h3 : (dyadicSize mh : ℝ) * (1 / (4096 * ((n + 9 : ℕ) : ℝ))) ≤ 1 / 2048 := by
    calc _ ≤ (2 * ((n + 9 : ℕ) : ℝ)) * (1 / (4096 * ((n + 9 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hD_le (by positivity)
      _ = 1 / 2048 := by
          have hpos : ((n + 9 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp; ring
  exact h2.trans_le h3

/-! ### Step B: Fiberwise Statistical Distance Decomposition and Markov Averaging -/

private theorem il_fiberwise_statDist_lt {n : ℕ} (f : List Bool → List Bool)
    (invAt : List Bool → PMF (List Bool)) (err : List Bool → ℝ)
    (herr_nn : ∀ y, 0 ≤ err y)
    (havg_err :
      let imgDist : PMF (List Bool) :=
        (PMF.uniformOfFintype (BitString n)).map fun x => f (List.ofFn x)
      let imgSet := Finset.univ.image fun x : BitString n => f (List.ofFn x)
      (∑ y ∈ imgSet, (imgDist y).toReal * err y) < 1 / 2048)
    (hgood_y : ∀ (y : List Bool) (hne : (Finset.univ.filter fun x : BitString n =>
        f (List.ofFn x) = y).Nonempty), err y ≤ 1 / 64 →
      statDist ((@PMF.uniformOfFintype _ _ hne.to_subtype).map
          fun x => List.ofFn x.1) (invAt y) < 1 / 8) :
    statDist
      ((BitString.uniformList n).map fun x => (x, f x))
      ((BitString.uniformList n).bind fun x => (invAt (f x)).map fun x' => (x', f x)) <
    1 / 4 := by
  let imgDist : PMF (List Bool) :=
    (PMF.uniformOfFintype (BitString n)).map fun x => f (List.ofFn x)
  let fiber (y : List Bool) : Finset (BitString n) :=
    Finset.univ.filter fun x => f (List.ofFn x) = y
  let imgSet := Finset.univ.image fun x : BitString n => f (List.ofFn x)
  let fiberSD (y : List Bool) : ℝ :=
    if hne : (fiber y).Nonempty then
      statDist ((@PMF.uniformOfFintype _ _ hne.to_subtype).map fun x => List.ofFn x.1) (invAt y)
    else 0
  let P_real := (BitString.uniformList n).map fun x => (x, f x)
  let P_sim := (BitString.uniformList n).bind fun x => (invAt (f x)).map fun x' => (x', f x)
  have havg : statDist P_real P_sim = ∑ y ∈ imgSet, (imgDist y).toReal * fiberSD y := by
    have hPr (x y : List Bool) :
        (P_real (x, y)).toReal =
          if hne : (fiber y).Nonempty then
            (imgDist y).toReal *
              (((@PMF.uniformOfFintype _ _ hne.to_subtype).map
                fun x' => List.ofFn x'.1) x).toReal
          else 0 := by
      dsimp only [P_real, BitString.uniformList]
      rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
      simp only [Function.comp_apply]
      by_cases hne : (fiber y).Nonempty
      · rw [dite_eq_left hne]
        have himg_y : (imgDist y).toReal = ((fiber y).card : ℝ) / (2 : ℝ) ^ n := by
          dsimp only [imgDist]; rw [PMF.map_apply, tsum_fintype,
            ENNReal.toReal_sum (fun _ _ => by split_ifs <;> [exact PMF.apply_ne_top _ _; simp])]
          trans (∑ _x' ∈ fiber y, (1 / (2 : ℝ) ^ n))
          · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x' _ => ?_
            by_cases h : f (List.ofFn x') = y
            · rw [ite_eq_left h.symm, ite_eq_left h, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
                ENNReal.toReal_natCast]
              simp [one_div]
            · rw [ite_eq_right (Ne.symm h), ite_eq_right h, ENNReal.toReal_zero]
          · rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        rw [himg_y]
        by_cases hx : ∃ b : BitString n, List.ofFn b = x ∧ f (List.ofFn b) = y
        · obtain ⟨b, rfl, hfb⟩ := hx
          have hb_mem : b ∈ fiber y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfb⟩
          rw [Finset.sum_eq_single b]
          · simp only [hfb, ↓reduceIte, PMF.uniformOfFintype_apply,
              ENNReal.toReal_inv, BitString, Fintype.card_fun,
              Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
              ENNReal.toReal_pow, ENNReal.toReal_ofNat]
            rw [PMF.map_apply, tsum_eq_single ⟨b, hb_mem⟩]
            · simp only [↓reduceIte, PMF.uniformOfFintype_apply, Fintype.card_coe,
                ENNReal.toReal_inv, ENNReal.toReal_natCast]
              have hcard_ne : ((fiber y).card : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
              field_simp
            · intro z hz; rw [ite_eq_right]; intro heq
              exact hz (Subtype.ext (List.ofFn_inj.mp heq.symm))
          · intro b' _ hb'; rw [ite_eq_right]; intro heq
            exact hb' (List.ofFn_inj.mp (Prod.mk.inj heq).1.symm)
          · intro h; exact absurd (Finset.mem_univ b) h
        · push Not at hx
          have hR0 : ((@PMF.uniformOfFintype _ _ hne.to_subtype).map
              fun x' => List.ofFn x'.1) x = 0 := by
            rw [PMF.map_apply, tsum_eq_zero_iff]; intro z
            rw [ite_eq_right]; intro heq
            exact hx z.1 heq.symm (Finset.mem_filter.mp z.2).2
          rw [Finset.sum_eq_zero (fun b _ => by
            rw [ite_eq_right]; intro heq
            exact hx b (Prod.mk.inj heq).1.symm (Prod.mk.inj heq).2.symm),
            hR0, ENNReal.toReal_zero, mul_zero]
      · rw [dite_eq_right hne]
        rw [Finset.sum_eq_zero (fun b _ => by
          rw [ite_eq_right]; intro heq
          exact hne ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.mk.inj heq).2.symm⟩⟩),
          ENNReal.toReal_zero]
    have hPs (x y : List Bool) :
        (P_sim (x, y)).toReal =
          if y ∈ imgSet then (imgDist y).toReal * (invAt y x).toReal else 0 := by
      have hPsim_eq : P_sim = imgDist.bind fun y' => (invAt y').map fun x' => (x', y') := by
        dsimp only [P_sim, imgDist, BitString.uniformList]
        rw [PMF.bind_map, PMF.bind_map]; rfl
      rw [hPsim_eq, PMF.bind_apply]
      have hinner (y' : List Bool) :
          ((invAt y').map fun x' => (x', y')) (x, y) = if y = y' then invAt y' x else 0 := by
        rw [PMF.map_apply]
        by_cases hy : y = y'
        · subst hy; rw [ite_eq_left rfl, tsum_eq_single x]
          · simp
          · intro x' hx'; simp [Ne.symm hx']
        · rw [ite_eq_right hy, tsum_eq_zero_iff]; intro x'; simp [hy]
      simp_rw [hinner]
      rw [tsum_eq_single y (fun y' hy' => by simp [Ne.symm hy']), ite_eq_left rfl,
        ENNReal.toReal_mul]
      by_cases hy : y ∈ imgSet
      · rw [ite_eq_left hy]
      · rw [ite_eq_right hy]
        have h0 : imgDist y = 0 := by
          dsimp only [imgDist]; rw [PMF.map_apply, tsum_eq_zero_iff]; intro b
          rw [ite_eq_right]; intro heq
          exact hy (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, heq.symm⟩)
        rw [h0, ENNReal.toReal_zero, zero_mul]
    rw [statDist_eq_half_tsum]
    have hs := summable_abs_sub_pmf P_real P_sim
    have hswap :
        (∑' p0 : List Bool × List Bool, |(P_real p0).toReal - (P_sim p0).toReal|) =
        ∑' y : List Bool, ∑' x : List Bool, |(P_real (x, y)).toReal - (P_sim (x, y)).toReal| := by
      let e : List Bool × List Bool ≃ List Bool × List Bool := Equiv.prodComm _ _
      rw [← Equiv.tsum_eq e]
      have hs' : Summable fun p0 : List Bool × List Bool =>
          |(P_real (p0.2, p0.1)).toReal - (P_sim (p0.2, p0.1)).toReal| :=
        hs.comp_injective e.injective
      exact Summable.tsum_prod' hs' fun y =>
        hs'.comp_injective fun _ _ h => (Prod.mk.inj h).2
    rw [hswap]
    have hzero_y (y : List Bool) (hy : y ∉ imgSet) :
        ∑' x : List Bool, |(P_real (x, y)).toReal - (P_sim (x, y)).toReal| = 0 := by
      have hne : ¬ (fiber y).Nonempty := fun ⟨b, hb⟩ =>
        hy (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
      simp [hPr, hPs, hy, hne]
    rw [tsum_eq_sum (s := imgSet) hzero_y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨x0, -, rfl⟩ := Finset.mem_image.mp hy
    set y := f (List.ofFn x0)
    have hne : (fiber y).Nonempty := ⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hterm (x : List Bool) :
        |(P_real (x, y)).toReal - (P_sim (x, y)).toReal| =
          (imgDist y).toReal *
            |(((@PMF.uniformOfFintype _ _ hne.to_subtype).map
                fun x' => List.ofFn x'.1) x).toReal - (invAt y x).toReal| := by
      rw [hPr x y, hPs x y, dite_eq_left hne, ite_eq_left hy, ← mul_sub, abs_mul,
        abs_of_nonneg ENNReal.toReal_nonneg]
    simp_rw [hterm, tsum_mul_left]
    dsimp only [fiberSD]; rw [dite_eq_left hne]; rw [statDist_eq_half_tsum]; ring
  classical
  let Bad := imgSet.filter fun y => (1 / 64 : ℝ) < err y
  have hBad_lt : ∑ y ∈ Bad, (imgDist y).toReal < 1 / 32 := by
    have h1 : (1 / 64 : ℝ) * (∑ y ∈ Bad, (imgDist y).toReal) ≤
        ∑ y ∈ imgSet, (imgDist y).toReal * err y := by
      rw [Finset.mul_sum]
      calc ∑ y ∈ Bad, (1 / 64 : ℝ) * (imgDist y).toReal
          ≤ ∑ y ∈ Bad, (imgDist y).toReal * err y := by
            refine Finset.sum_le_sum fun y hy => ?_
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hy).2.le ENNReal.toReal_nonneg
        _ ≤ ∑ y ∈ imgSet, (imgDist y).toReal * err y :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ =>
              mul_nonneg ENNReal.toReal_nonneg (herr_nn y)
    linarith
  have himg_sum1 : ∑ y ∈ imgSet, (imgDist y).toReal = 1 := by
    have h1 := imgDist.tsum_coe
    have hsupp : ∀ y : List Bool, y ∉ imgSet → imgDist y = 0 := fun y hy => by
      dsimp only [imgDist]; rw [PMF.map_apply, tsum_eq_zero_iff]; intro b
      rw [ite_eq_right]; intro heq
      exact hy (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, heq.symm⟩)
    rw [tsum_eq_sum (s := imgSet) hsupp] at h1
    rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), h1, ENNReal.toReal_one]
  have hBad_sub : Bad ⊆ imgSet := Finset.filter_subset _ _
  rw [havg, ← Finset.sum_sdiff hBad_sub]
  have hpart1 : ∑ y ∈ imgSet \ Bad, (imgDist y).toReal * fiberSD y ≤ 1 / 8 := by
    calc _ ≤ ∑ y ∈ imgSet \ Bad, (imgDist y).toReal * (1 / 8 : ℝ) := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hy_mem : y ∈ imgSet := (Finset.mem_sdiff.mp hy).1
          have hy_not_bad : y ∉ Bad := (Finset.mem_sdiff.mp hy).2
          have hgood : err y ≤ 1 / 64 := by
            by_contra hgt; push Not at hgt
            exact hy_not_bad (Finset.mem_filter.mpr ⟨hy_mem, hgt⟩)
          obtain ⟨x0, -, rfl⟩ := Finset.mem_image.mp hy_mem
          have hne : (fiber (f (List.ofFn x0))).Nonempty :=
            ⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          have hsd : fiberSD (f (List.ofFn x0)) < 1 / 8 := by
            dsimp only [fiberSD]; rw [dite_eq_left hne]; exact hgood_y _ hne hgood
          exact mul_le_mul_of_nonneg_left hsd.le ENNReal.toReal_nonneg
      _ ≤ ∑ y ∈ imgSet, (imgDist y).toReal * (1 / 8 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ =>
            mul_nonneg ENNReal.toReal_nonneg (by norm_num)
      _ = 1 / 8 := by rw [← Finset.sum_mul, himg_sum1, one_mul]
  have hpart2 : ∑ y ∈ Bad, (imgDist y).toReal * fiberSD y < 1 / 32 := by
    calc _ ≤ ∑ y ∈ Bad, (imgDist y).toReal * 1 :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by
            dsimp only [fiberSD]; split_ifs
            · exact statDist_le_one _ _
            · norm_num) ENNReal.toReal_nonneg
      _ = ∑ y ∈ Bad, (imgDist y).toReal := by simp
      _ < 1 / 32 := hBad_lt
  linarith

/-! ### Impagliazzo–Luby Reduction: `DistQuantumOWF → QuantumOWF` -/

/-- **Impagliazzo–Luby Reduction**: every post-quantum distributional one-way function family
(`DistQuantumOWF`) yields a post-quantum strong one-way function (`QuantumOWF`). -/
theorem DistQuantumOWF.exists_quantumOWF (D : DistQuantumOWF) : Nonempty QuantumOWF := by
  have hM_ge (lam : ℕ) : lam + 1 ≤ ilM D lam :=
    le_trans (D.inLen_ge lam) (by dsimp [ilM]; omega)
  obtain ⟨cn, dn, hcn⟩ := polynomiallyBounded_iff_le.mp D.polyTime_inLen.polynomiallyBounded
  let q_poly : Polynomial ℕ := Polynomial.C (4096 * (cn + 10)) * (Polynomial.X + 1) ^ dn
  have hq_pos (lam : ℕ) : 0 < q_poly.eval lam := by
    dsimp only [q_poly]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    positivity
  have hq_ge (lam : ℕ) : 4096 * (D.inLen lam + 9) ≤ q_poly.eval lam := by
    dsimp only [q_poly]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    have h1 : D.inLen lam ≤ cn * (lam + 1) ^ dn := hcn lam
    have h2 : 1 ≤ (lam + 1) ^ dn := Nat.one_le_pow _ _ (Nat.succ_pos lam)
    nlinarith
  suffices hweak : Nonempty WeakQuantumOWF by
    exact hweak.some.exists_quantumOWF
  refine reindex_weakQuantumOWF (ilM_polyTime D) hM_ge (ilCore_polyTime D) q_poly hq_pos fun A => ?_
  obtain ⟨Inv, hInv_eval⟩ := exists_ilInverter D A
  filter_upwards [D.distOneWay Inv] with lam hdist
  by_contra hlt
  push Not at hlt
  have hfail_lt :
      (((BitString.uniformList (ilM D lam)).bind fun input =>
        (A.eval (encPair encUnary encBits (lam, ilCore D lam input))).map fun cand =>
          decide (ilCore D lam (cand.take (ilM D lam)) ≠ ilCore D lam input)) true).toReal <
      1 / (4096 * ((D.inLen lam + 9 : ℕ) : ℝ)) := by
    have hcomp :
        (((BitString.uniformList (ilM D lam)).bind fun input =>
          (A.eval (encPair encUnary encBits (lam, ilCore D lam input))).map fun cand =>
            decide (ilCore D lam (cand.take (ilM D lam)) = ilCore D lam input)) true).toReal +
        (((BitString.uniformList (ilM D lam)).bind fun input =>
          (A.eval (encPair encUnary encBits (lam, ilCore D lam input))).map fun cand =>
            decide (ilCore D lam (cand.take (ilM D lam)) ≠ ilCore D lam input)) true).toReal =
              1 := by
      let ν := (BitString.uniformList (ilM D lam)).bind fun input =>
        (A.eval (encPair encUnary encBits (lam, ilCore D lam input))).map fun cand =>
          decide (ilCore D lam (cand.take (ilM D lam)) = ilCore D lam input)
      have hnot :
          ((BitString.uniformList (ilM D lam)).bind fun input =>
            (A.eval (encPair encUnary encBits (lam, ilCore D lam input))).map fun cand =>
              decide (ilCore D lam (cand.take (ilM D lam)) ≠ ilCore D lam input)) true =
                ν false := by
        dsimp only [ν]
        rw [PMF.bind_apply, PMF.bind_apply]
        refine tsum_congr fun input => congrArg _ ?_
        rw [PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun cand => ?_
        by_cases h : ilCore D lam (cand.take (ilM D lam)) = ilCore D lam input <;> simp [h]
      rw [hnot, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
      have h1 := ν.tsum_coe; rw [tsum_fintype, Fintype.sum_bool] at h1
      rw [h1, ENNReal.toReal_one]
    have hdiv : 1 / ((q_poly.eval lam : ℕ) : ℝ) ≤ 1 / (4096 * ((D.inLen lam + 9 : ℕ) : ℝ)) := by
      have hle : (4096 * ((D.inLen lam + 9 : ℕ) : ℝ)) ≤ (q_poly.eval lam : ℕ) := by
        exact_mod_cast hq_ge lam
      exact one_div_le_one_div_of_le (by positivity) hle
    linarith
  have hsd_lt := il_fiberwise_statDist_lt (n := D.inLen lam) (D.f lam)
    (fun y => Inv.eval (encPair encUnary encBits (lam, y)))
    (fun y => ∑ k ∈ Finset.range (ilMh D lam + 1), ilEpsK D A lam y k)
    (fun y => Finset.sum_nonneg fun k _ => by
      dsimp only [ilEpsK]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
    (il_sum_eps_lt D A lam hfail_lt)
    (fun y hne hgood => by
      rw [hInv_eval lam y]
      have hmh_ge : D.inLen lam + 8 ≤ ilMh D lam := le_rfl
      have hne' : (ilFiber D lam y).Nonempty := hne
      refine impagliazzo_luby_good_fiber_statDist_lt hmh_ge
        (ilFiber D lam y) hne' (ilAlgY D A lam y) ?_
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) hgood
      dsimp only [ilEpsK]; rw [dite_eq_left hne']; rfl)
  linarith

/-- **Reverse Direction of `lem:EFID_OWF`** (`Gol90`, `ImpLub89`): every `EFIDPair` yields a
post-quantum one-way function (`QuantumOWF`). -/
theorem EFIDPair.exists_quantumOWF (E : EFIDPair) : Nonempty QuantumOWF :=
  E.exists_distQuantumOWF.some.exists_quantumOWF

end Papers.arxiv_2506_19542
