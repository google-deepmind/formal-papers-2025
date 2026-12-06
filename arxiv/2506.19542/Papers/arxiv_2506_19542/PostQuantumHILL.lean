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

public import Papers.arxiv_2506_19542.PostQuantumHILLBase
public import Papers.arxiv_2506_19542.PostQuantumGL
public import Papers.arxiv_2506_19542.EFIDToOWF
public import Papers.arxiv_2506_19542.PrimitiveReductions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.GeneratorPadding
import CslibFrontier.Crypto.Computational.GeneratorReindex
import CslibFrontier.Crypto.Computational.GeneratorXor
import CslibFrontier.Crypto.Computational.Pseudoentropy.ThreeSource.Amplification
import CslibFrontier.Crypto.Computational.Pseudoentropy.ThreeSource.Candidates
import CslibFrontier.Crypto.Computational.Pseudoentropy.ThreeSource.Combined
import CslibFrontier.Crypto.Computational.Pseudoentropy.ThreeSource.Padding
import CslibFrontier.Crypto.Computational.Pseudoentropy.ThreeSource.Seeded
import CslibFrontier.Crypto.Computational.Stretch
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.UniformNat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Post-Quantum HILL Pseudorandom Generators and `lem:EFID_OWF`

This module completes the post-quantum Håstad–Impagliazzo–Levin–Luby / Holenstein construction
of quantumly-secure pseudorandom generators from any `QuantumOWF`, and establishes Lemma
`lem:EFID_OWF` (`Nonempty QuantumOWF ↔ Nonempty EFIDPair`) of `arXiv:2506.19542` under standard
Lean axioms.

## Main results

* `Papers.arxiv_2506_19542.PQHasGap.exists_quantumPRG_succ`: every `SamplablePair` with an
  efficiently resolved post-quantum gap yields a `QuantumPRG (fun n => n + 1)`.
* `Papers.arxiv_2506_19542.QuantumOWF.exists_quantumPRG_succ`: every `QuantumOWF` yields a
  one-bit-stretching `QuantumPRG (fun n => n + 1)`.
* `Papers.arxiv_2506_19542.QuantumPRG.stretch_double`: stretches any `QuantumPRG (fun n => n + 1)`
  into a `QuantumPRG (fun n => 2 * n + 1)`.
* `Papers.arxiv_2506_19542.QuantumOWF.exists_quantumPRG_double`: every `QuantumOWF` yields a
  `QuantumPRG (fun n => 2 * n + 1)`.
* `Papers.arxiv_2506_19542.lem_EFID_OWF`: `Nonempty QuantumOWF ↔ Nonempty EFIDPair`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Probability.PMF Cslib.Crypto ProbComp
open Cslib.Crypto.Pseudoentropy BitString Turing.MultiTapeTM Filter
open scoped NNReal BigOperators

/-! ### Post-Quantum Multi-Step PRG Stretching -/

/-- Post-quantum multi-step PRG stretching for an indexed 1-bit expanding generator family. -/
private theorem pq_stretch_indexed {generator : ℕ → ℕ → List Bool → List Bool}
    {seedBits count choose : ℕ → ℕ}
    (hgen : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => generator p.1.1 p.1.2 p.2)
      (encPair encNI encBits) encBits)
    (hseed : ComputableInPolyTime seedBits encUnary encUnary)
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hsecure : PQIndistinguishableIndexed choose
      (fun n => (uniformList (seedBits n)).map (generator n (choose n)))
      (fun n => uniformList (seedBits n + 1))) :
    PQIndistinguishableIndexed choose
      (fun n => (uniformList (seedBits n)).map
        (PRGStretch.iterate (generator n (choose n)) (seedBits n) (count n)))
      (fun n => uniformList (seedBits n + count n)) := by
  intro A
  let decIn : Decoder (encPair encNI encBits) := Decoder.pair decNI Decoder.bits
  let eHop := encPair encBool (encPair encNI encBits)
  let decHop : Decoder eHop := Decoder.pair Decoder.bool (Decoder.pair decNI Decoder.bits)
  let prepHop (raw : List Bool) : ProbComp (List Bool) := do
    let j ← sampleBoundedIndex (count (decIn.decode raw).1.1)
    if j < count (decIn.decode raw).1.1 then
      let suf ← BitString.sampleList j
      pure (eHop (true, ((decIn.decode raw).1,
        PRGStretch.iterate (generator (decIn.decode raw).1.1 (decIn.decode raw).1.2)
          (seedBits (decIn.decode raw).1.1) (count (decIn.decode raw).1.1 - (j + 1))
          ((decIn.decode raw).2 ++ suf))))
    else
      pure (eHop (false, ((decIn.decode raw).1, [])))
  have hprepHop : IsPPTOn encBits encBits prepHop := by
    have hd := decIn.computableInPolyTime
    have hni := (ComputableInPolyTime.fst _ _).comp hd
    have hn := (ComputableInPolyTime.fst encUnary encUnary).comp hni
    have hch := (ComputableInPolyTime.snd _ _).comp hd
    have hj : IsPPTOn encBits encUnary
        (fun raw => sampleBoundedIndex (count (decIn.decode raw).1.1)) :=
      isPPTOn_sampleBoundedIndex (hcount.comp hn)
    let e1 := encPair encBits encUnary
    have hcond : ComputableInPolyTime
        (fun p : List Bool × ℕ => decide (p.2 < count (decIn.decode p.1).1.1)) e1 encBool :=
      ComputableInPolyTime.unary_lt' (.snd _ _) (hcount.comp (hn.comp (.fst _ _)))
    have hyes : IsPPTOn e1 encBits (fun p : List Bool × ℕ => do
        let suf ← BitString.sampleList p.2
        pure (eHop (true, ((decIn.decode p.1).1,
          PRGStretch.iterate (generator (decIn.decode p.1).1.1 (decIn.decode p.1).1.2)
            (seedBits (decIn.decode p.1).1.1) (count (decIn.decode p.1).1.1 - (p.2 + 1))
            ((decIn.decode p.1).2 ++ suf))))) := by
      let e2 := encPair e1 encBits
      have hp1 := ComputableInPolyTime.fst e1 encBits
      have hraw := (ComputableInPolyTime.fst encBits encUnary).comp hp1
      have hj2 := (ComputableInPolyTime.snd encBits encUnary).comp hp1
      have hni2 := hni.comp hraw
      have hn2 := hn.comp hraw
      have hch2 := hch.comp hraw
      have hgen2 : ComputableInPolyTime
          (fun q : ((List Bool × ℕ) × List Bool) × List Bool =>
            generator (decIn.decode q.1.1.1).1.1 (decIn.decode q.1.1.1).1.2 q.2)
          (encPair e2 encBits) encBits :=
        hgen.comp ((hni2.comp (ComputableInPolyTime.fst e2 encBits)).prod
          (ComputableInPolyTime.snd e2 encBits))
      have hrem2 : ComputableInPolyTime
          (fun p : (List Bool × ℕ) × List Bool =>
            count (decIn.decode p.1.1).1.1 - (p.1.2 + 1)) e2 encUnary :=
        (hcount.comp hn2).unary_sub' (hj2.unary_add' (.const 1))
      have hout2 := PRGStretch.polyTime_iterate
        (generator := fun p : (List Bool × ℕ) × List Bool =>
          generator (decIn.decode p.1.1).1.1 (decIn.decode p.1.1).1.2)
        hgen2 (hseed.comp hn2) hrem2 (ComputableInPolyTime.bitsAppend hch2 (.snd _ _))
      have hret2 : ComputableInPolyTime
          (fun p : (List Bool × ℕ) × List Bool =>
            eHop (true, ((decIn.decode p.1.1).1,
              PRGStretch.iterate (generator (decIn.decode p.1.1).1.1 (decIn.decode p.1.1).1.2)
                (seedBits (decIn.decode p.1.1).1.1) (count (decIn.decode p.1.1).1.1 - (p.1.2 + 1))
                ((decIn.decode p.1.1).2 ++ p.2)))) e2 encBits :=
        (ComputableInPolyTime.of_eq (f := eHop) (encOut := encBits) fun _ => rfl).comp
          ((ComputableInPolyTime.const true).prod (hni2.prod hout2))
      exact (isPPTOn_sampleList.preprocess (.snd _ _)).bind_with hret2.isPPTOn
    have hno : IsPPTOn e1 encBits (fun p : List Bool × ℕ =>
        pure (eHop (false, ((decIn.decode p.1).1, [])))) :=
      ((ComputableInPolyTime.of_eq (f := eHop) (encOut := encBits) fun _ => rfl).comp
        ((ComputableInPolyTime.const false).prod
          ((hni.comp (.fst _ _)).prod (.const [])))).isPPTOn
    exact hj.bind_with (IsPPTOn.ite hcond hyes hno)
  let Qfalse : ClassicalQPT :=
    { width := fun _ => 0
      program := fun _ => pure [false]
      polyTime_width := ComputableInPolyTime.const 0
      oraclePPT := (ComputableInPolyTime.const [false]).isOraclePPTOn }
  let Qrun : ClassicalQPT := A.bindProb
    (fun raw => pure (encPair encNI encBits (decHop.decode raw).2))
    (((ComputableInPolyTime.of_eq (f := encPair encNI encBits) (encOut := encBits)
      fun _ => rfl).comp ((ComputableInPolyTime.snd _ _).comp
        decHop.computableInPolyTime)).isPPTOn)
  let Qbranch : ClassicalQPT := ClassicalQPT.condQPT
    (fun raw => (decHop.decode raw).1)
    ((ComputableInPolyTime.fst _ _).comp decHop.computableInPolyTime)
    Qrun Qfalse
  let B : ClassicalQPT := Qbranch.bindProb prepHop hprepHop
  have hB_eval (n : ℕ) (ch : List Bool) :
      B.evalBit (encPair encNI encBits ((n, choose n), ch)) =
      (PMF.uniformOfFintype (Fin (2 ^ (Nat.log 2 (count n) + 1)))).bind fun j =>
        if j.val < count n then
          (uniformList j.val).bind fun suf =>
            A.evalBit (encPair encNI encBits ((n, choose n),
              PRGStretch.iterate (generator n (choose n)) (seedBits n) (count n - (j.val + 1))
                (ch ++ suf)))
        else PMF.pure false := by
    rw [ClassicalQPT.evalBit_eq]
    have hdecIn : decIn.1 (encPair encNI encBits ((n, choose n), ch)) =
        ((n, choose n), ch) := decIn.decode_enc _
    dsimp only [B]
    rw [ClassicalQPT.eval_bindProb]
    dsimp only [prepHop]
    rw [hdecIn, ProbComp.eval_bind, eval_sampleBoundedIndex, PMF.bind_bind, PMF.bind_map,
      PMF.map_bind]
    congr 1; funext j
    dsimp only [Function.comp_def]
    by_cases hj : j.val < count n
    · have hmin : min (count n) j.val = j.val := Nat.min_eq_right hj.le
      simp only [hmin, hj, ↓reduceIte, ProbComp.eval_bind, BitString.eval_sampleList,
        ProbComp.eval_pure, PMF.bind_bind, PMF.map_bind, PMF.pure_bind]
      congr 1; funext suf
      have hdecH : decHop.1 (eHop (true, ((n, choose n),
          PRGStretch.iterate (generator n (choose n)) (seedBits n) (count n - (j.val + 1))
            (ch ++ suf)))) =
          (true, ((n, choose n), PRGStretch.iterate (generator n (choose n)) (seedBits n)
            (count n - (j.val + 1)) (ch ++ suf))) := decHop.decode_enc _
      dsimp only [Qbranch]
      rw [ClassicalQPT.eval_condQPT, hdecH]
      simp only [↓reduceIte]
      dsimp only [Qrun]
      rw [ClassicalQPT.eval_bindProb, hdecH, ProbComp.eval_pure, PMF.pure_bind,
        ClassicalQPT.evalBit_eq]
    · have hmin : min (count n) j.val = count n := Nat.min_eq_left (Nat.le_of_not_lt hj)
      simp only [hmin, lt_irrefl, hj, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
      have hdecH : decHop.1 (eHop (false, ((n, choose n), []))) =
          (false, ((n, choose n), [])) := decHop.decode_enc _
      dsimp only [Qbranch]
      rw [ClassicalQPT.eval_condQPT, hdecH]
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [Qfalse]
      rw [ClassicalQPT.eval_eq, ProbOracleComp.runWith_pure]
      simp only [PMF.map, PMF.pure_bind, Function.comp_def, List.headD_cons]
  have hadv_eq (n : ℕ) :
      Game.advantage
        (((uniformList (seedBits n)).map
          (PRGStretch.iterate (generator n (choose n)) (seedBits n) (count n))).bind fun w =>
            A.evalBit (encPair encNI encBits ((n, choose n), w)))
        ((uniformList (seedBits n + count n)).bind fun w =>
          A.evalBit (encPair encNI encBits ((n, choose n), w))) =
      (2 ^ (Nat.log 2 (count n) + 1) : ℕ) *
        Game.advantage
          (((uniformList (seedBits n)).map (generator n (choose n))).bind fun w =>
            B.evalBit (encPair encNI encBits ((n, choose n), w)))
          ((uniformList (seedBits n + 1)).bind fun w =>
            B.evalBit (encPair encNI encBits ((n, choose n), w))) := by
    let hyb (j : ℕ) : PMF Bool :=
      (PRGStretch.hybrid (generator n (choose n)) (seedBits n) (count n) j).bind fun w =>
        A.evalBit (encPair encNI encBits ((n, choose n), w))
    have hreal :
        (((uniformList (seedBits n)).map (generator n (choose n))).bind fun w =>
          B.evalBit (encPair encNI encBits ((n, choose n), w))) =
        (PMF.uniformOfFintype (Fin (2 ^ (Nat.log 2 (count n) + 1)))).bind fun j =>
          if j.val < count n then hyb j.val else PMF.pure false := by
      simp_rw [hB_eval]
      rw [PMF.bind_comm]
      congr 1; funext j
      by_cases hj : j.val < count n
      · simp only [hj, ↓reduceIte, hyb]
        rw [← PRGStretch.real_hop (generator n (choose n)) (seedBits n) (count n) j.val hj]
        simp only [generatorEnsemble, PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.bind_map,
          Function.comp_def]
      · simp only [hj, ↓reduceIte, PMF.bind_const]
    have hideal :
        ((uniformList (seedBits n + 1)).bind fun w =>
          B.evalBit (encPair encNI encBits ((n, choose n), w))) =
        (PMF.uniformOfFintype (Fin (2 ^ (Nat.log 2 (count n) + 1)))).bind fun j =>
          if j.val < count n then hyb (j.val + 1) else PMF.pure false := by
      simp_rw [hB_eval]
      rw [PMF.bind_comm]
      congr 1; funext j
      by_cases hj : j.val < count n
      · simp only [hj, ↓reduceIte, hyb]
        rw [← PRGStretch.ideal_hop (generator n (choose n)) (seedBits n) (count n) j.val]
        simp only [PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def]
      · simp only [hj, ↓reduceIte, PMF.bind_const]
    have havg := Game.advantage_hybrid_average hyb (count n) (2 ^ (Nat.log 2 (count n) + 1))
      (Nat.le_of_lt (Nat.lt_pow_succ_log_self Nat.one_lt_two (count n)))
    rw [← hreal, ← hideal] at havg
    have h0 : hyb 0 = ((uniformList (seedBits n)).map
        (PRGStretch.iterate (generator n (choose n)) (seedBits n) (count n))).bind fun w =>
          A.evalBit (encPair encNI encBits ((n, choose n), w)) := by
      simp only [hyb, PRGStretch.hybrid, Nat.add_zero, Nat.sub_zero]
    have hlast : hyb (count n) = (uniformList (seedBits n + count n)).bind fun w =>
        A.evalBit (encPair encNI encBits ((n, choose n), w)) := by
      simp only [hyb, PRGStretch.hybrid_last]
    rw [h0, hlast] at havg
    exact havg
  refine ((hsecure B).polynomiallyBounded_mul (PRGStretch.loss_polynomial hcount)).congr fun n => ?_
  rw [hadv_eq n]

/-! ### Post-Quantum Entropy-Grid Padding, Amplification, XOR, and Reindexing -/

private theorem pq_entropyGrid_padded {pair : SamplablePair} {gap : ℕ → ℝ}
    (hpair : PQHasGap pair gap) (saved : pair.SeedRealization)
    {observationBound densityBound common : ℕ → ℕ}
    (bounds : EntropyGrid.PaddingBounds saved observationBound densityBound common)
    (hgap : ∀ᶠ n in atTop, 4 / (dyadicSize (densityBound n) : ℝ) ≤ gap n) :
    ∃ choose : ℕ → ℕ,
      (∀ᶠ n in atTop, choose n < EntropyGrid.size (saved.length n) (densityBound n)) ∧
      PQIndistinguishableIndexed choose
        (fun n => (uniformList (common n)).map (EntropyGrid.paddedGenerate n (saved.length n)
          (observationBound n) (densityBound n) (common n) (choose n) (saved.evaluate n)))
        (fun n => uniformList (common n + 1)) := by
  classical
  obtain ⟨hobs, hdens, hcomm, hfits, hseedFits⟩ := bounds
  have hexists : ∀ᶠ n in atTop, ∃ index,
      EntropyGrid.Valid n (saved.length n) (densityBound n) index
        (entropy ((pair.joint n).map Prod.fst)) (conditionalEntropy (pair.joint n)) (gap n) := by
    filter_upwards [hgap, hpair.eventually_entropy_add_gap_le_one] with n hgap hone
    apply EntropyGrid.exists_valid n (saved.length n) (densityBound n)
      (entropy_nonneg _) (conditionalEntropy_nonneg _) _ hgap hone
    linarith [saved.entropy_chain_rule n, conditionalEntropy_nonneg (saved.jointWithSeed n)]
  let choose (n : ℕ) : ℕ := Classical.epsilon fun index =>
    EntropyGrid.Valid n (saved.length n) (densityBound n) index
      (entropy ((pair.joint n).map Prod.fst)) (conditionalEntropy (pair.joint n)) (gap n)
  have hvalid : ∀ᶠ n in atTop,
      EntropyGrid.Valid n (saved.length n) (densityBound n) (choose n)
        (entropy ((pair.joint n).map Prod.fst)) (conditionalEntropy (pair.joint n)) (gap n) :=
    hexists.mono fun _ h => Classical.epsilon_spec h
  have hchoose : ∀ᶠ n in atTop, choose n < EntropyGrid.size (saved.length n) (densityBound n) :=
    hvalid.mono fun _ h => h.index_lt
  have hraw : PQIndistinguishableIndexed choose
      (fun n => (uniformList (EntropyGrid.seedLength n (saved.length n) (observationBound n)
        (densityBound n) (choose n))).map (EntropyGrid.generate n (saved.length n)
          (observationBound n) (densityBound n) (choose n) (saved.evaluate n)))
      (fun n => uniformList (EntropyGrid.outputLength n (saved.length n) (observationBound n)
        (densityBound n) (choose n))) := by
    intro A
    have hn := ComputableInPolyTime.fst encUnary encUnary
    have hi := ComputableInPolyTime.snd encUnary encUnary
    have h := hpair.extract_indexed_three saved choose
      (inverseSlack := fun n => dyadicSize (densityBound n) - 1)
      (observationBits := fun n i =>
        EntropyGrid.observationBits n (saved.length n) (densityBound n) i)
      (labelBits := fun n i => EntropyGrid.labelBits n (saved.length n) (densityBound n) i)
      (remainingBits := fun n i => EntropyGrid.remainingBits n (saved.length n) (densityBound n) i)
      (numerator := fun n i => EntropyGrid.numerator (densityBound n) i)
      ⟨EntropyGrid.isPolyTime_size saved.length_isPolyTime hdens, hobs,
        EntropyGrid.isPolyTime_observationBits hn (saved.length_isPolyTime.comp hn)
          (hdens.comp hn) hi,
        EntropyGrid.isPolyTime_labelBits hn (saved.length_isPolyTime.comp hn) (hdens.comp hn) hi,
        EntropyGrid.isPolyTime_remainingBits hn (saved.length_isPolyTime.comp hn)
          (hdens.comp hn) hi,
        (ComputableInPolyTime.unary_dyadicSize.comp hdens).unary_sub' (.const 1),
        EntropyGrid.isPolyTime_numerator (hdens.comp hn) hi, hdens⟩
      hfits hchoose
      (hvalid.mono fun _ h => ⟨EntropyGrid.numerator_pos _ _, h.numerator_le, h.density_le⟩)
      (hvalid.mono fun _ h => by
        simpa only [EntropyGrid.scale, Nat.cast_mul, Nat.cast_ofNat] using h.observation_budget)
      (Eventually.of_forall fun _ => by
        simpa only [EntropyGrid.scale, Nat.cast_mul, Nat.cast_ofNat] using
          (EntropyGrid.label_budget ..).le)
      (hvalid.mono fun _ h => by
        simpa only [EntropyGrid.scale, Nat.cast_mul, Nat.cast_ofNat] using h.remaining_budget)
      A
    unfold EntropyGrid.seedLength EntropyGrid.outputLength EntropyGrid.generate
    simp_rw [ThreeSource.eval_generate_of_realization saved _ _ _ _ _ _ (hfits _)]
    exact h
  refine ⟨choose, hchoose, fun A => ?_⟩
  let decIn : Decoder (encPair encNI encBits) := Decoder.pair decNI Decoder.bits
  let prepPad (raw : List Bool) : ProbComp (List Bool) := do
    let pad ← BitString.sampleList (common (decIn.decode raw).1.1 -
      EntropyGrid.seedLength (decIn.decode raw).1.1 (saved.length (decIn.decode raw).1.1)
        (observationBound (decIn.decode raw).1.1) (densityBound (decIn.decode raw).1.1)
        (decIn.decode raw).1.2)
    pure (encPair encNI encBits ((decIn.decode raw).1,
      ((decIn.decode raw).2 ++ pad).take (common (decIn.decode raw).1.1 + 1)))
  have hprepPad : IsPPTOn encBits encBits prepPad := by
    have hd := decIn.computableInPolyTime
    have hni := (ComputableInPolyTime.fst _ _).comp hd
    have hn := (ComputableInPolyTime.fst encUnary encUnary).comp hni
    have hi := (ComputableInPolyTime.snd encUnary encUnary).comp hni
    have hw := (ComputableInPolyTime.snd _ _).comp hd
    have hsl := EntropyGrid.isPolyTime_seedLength hn (saved.length_isPolyTime.comp hn)
      (hobs.comp hn) (hdens.comp hn) hi
    have hpad := ((hcomm.comp hn).unary_sub' hsl).sampleList
    have hp1 := ComputableInPolyTime.fst encBits encBits
    have hjoin := ComputableInPolyTime.bitsAppend (hw.comp hp1) (.snd _ _)
    have htake := ComputableInPolyTime.bitsTakeWithInput hjoin
      ((hcomm.comp (hn.comp hp1)).unary_add' (.const 1))
    have hret := (ComputableInPolyTime.of_eq (f := encPair encNI encBits) (encOut := encBits)
      fun _ => rfl).comp ((hni.comp hp1).prod htake)
    exact hpad.bind_with hret.isPPTOn
  let Apad : ClassicalQPT := A.bindProb prepPad hprepPad
  refine (hraw Apad).congr' (hchoose.mono fun n hn => ?_)
  have hApad (w : List Bool) :
      Apad.evalBit (encPair encNI encBits ((n, choose n), w)) =
      (uniformList (common n - EntropyGrid.seedLength n (saved.length n) (observationBound n)
        (densityBound n) (choose n))).bind fun pad =>
        A.evalBit (encPair encNI encBits ((n, choose n), (w ++ pad).take (common n + 1))) := by
    rw [ClassicalQPT.evalBit_eq]
    have hdecIn : decIn.1 (encPair encNI encBits ((n, choose n), w)) =
        ((n, choose n), w) := decIn.decode_enc _
    dsimp only [Apad]
    rw [ClassicalQPT.eval_bindProb]
    dsimp only [prepPad]
    rw [hdecIn, ProbComp.eval_bind, BitString.eval_sampleList, PMF.bind_bind, PMF.map_bind]
    congr 1; funext pad
    rw [ProbComp.eval_pure, PMF.pure_bind, ClassicalQPT.evalBit_eq]
  have hreal_pad :
      ((uniformList (common n)).map (EntropyGrid.paddedGenerate n (saved.length n)
        (observationBound n) (densityBound n) (common n) (choose n) (saved.evaluate n))).bind
        (fun w => A.evalBit (encPair encNI encBits ((n, choose n), w))) =
      ((uniformList (EntropyGrid.seedLength n (saved.length n) (observationBound n)
        (densityBound n) (choose n))).map (EntropyGrid.generate n (saved.length n)
          (observationBound n) (densityBound n) (choose n) (saved.evaluate n))).bind
        fun w => Apad.evalBit (encPair encNI encBits ((n, choose n), w)) := by
    change ((uniformList (common n)).map (GeneratorPadding.generate _ _ _)).bind _ = _
    rw [GeneratorPadding.generate_distribution _ (hseedFits n (choose n) hn)]
    simp only [PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.bind_map, hApad, Function.comp_def]
  have hideal_pad :
      (uniformList (common n + 1)).bind
        (fun w => A.evalBit (encPair encNI encBits ((n, choose n), w))) =
      (uniformList (EntropyGrid.outputLength n (saved.length n) (observationBound n)
        (densityBound n) (choose n))).bind
        fun w => Apad.evalBit (encPair encNI encBits ((n, choose n), w)) := by
    rw [← GeneratorPadding.ideal_distribution
      (EntropyGrid.seedLength_lt_outputLength n (saved.length n) (observationBound n)
        (densityBound n) (choose n))]
    simp only [PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.bind_map, hApad, Function.comp_def]
  dsimp only
  rw [hreal_pad, hideal_pad]

private theorem pq_entropyGrid_amplified {pair : SamplablePair} {gap : ℕ → ℝ}
    (hpair : PQHasGap pair gap) (saved : pair.SeedRealization)
    {observationBound densityBound common : ℕ → ℕ}
    (bounds : EntropyGrid.PaddingBounds saved observationBound densityBound common)
    (hgap : ∀ᶠ n in atTop, 4 / (dyadicSize (densityBound n) : ℝ) ≤ gap n) :
    ∃ choose : ℕ → ℕ,
      (∀ᶠ n in atTop, choose n < EntropyGrid.size (saved.length n) (densityBound n)) ∧
      PQIndistinguishableIndexed choose
        (fun n => (uniformList (common n)).map (EntropyGrid.amplifiedGenerate n (saved.length n)
          (observationBound n) (densityBound n) (common n) (choose n) (saved.evaluate n)))
        (fun n => uniformList
          (EntropyGrid.size (saved.length n) (densityBound n) * common n + 1)) := by
  obtain ⟨choose, hchoose, hpadded⟩ := pq_entropyGrid_padded hpair saved bounds hgap
  obtain ⟨hobs, hdens, hcomm, -, -⟩ := bounds
  have hsize := EntropyGrid.isPolyTime_size saved.length_isPolyTime hdens
  have hampCount : ComputableInPolyTime
      (fun n => EntropyGrid.size (saved.length n) (densityBound n) * common n + 1 - common n)
      encUnary encUnary :=
    ((hsize.unary_mul' hcomm).unary_add' (.const 1)).unary_sub' hcomm
  have hamp_raw := pq_stretch_indexed
    (generator := fun n idx => EntropyGrid.paddedGenerate n (saved.length n)
      (observationBound n) (densityBound n) (common n) idx (saved.evaluate n))
    (seedBits := common)
    (count := fun n =>
      EntropyGrid.size (saved.length n) (densityBound n) * common n + 1 - common n)
    (choose := choose)
    (EntropyGrid.isPolyTime_paddedGenerate saved hobs hdens hcomm) hcomm hampCount hpadded
  have hlen_add (n : ℕ) :
      common n + (EntropyGrid.size (saved.length n) (densityBound n) * common n + 1 - common n) =
        EntropyGrid.size (saved.length n) (densityBound n) * common n + 1 := by
    have := Nat.le_mul_of_pos_left (common n)
      (EntropyGrid.size_pos (saved.length n) (densityBound n))
    omega
  refine ⟨choose, hchoose, fun A => ?_⟩
  refine (hamp_raw A).congr fun n => ?_
  dsimp only
  rw [hlen_add n]
  rfl

/-- Generic XOR-combiner security for `ClassicalQPT` distinguishers. -/
private theorem pq_generatorXor_indistinguishable
    {generator : ℕ → ℕ → List Bool → List Bool} {count seedBits outputBits choose : ℕ → ℕ}
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hseedBits : ComputableInPolyTime seedBits encUnary encUnary)
    (houtputBits : ComputableInPolyTime outputBits encUnary encUnary)
    (hgen : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => generator p.1.1 p.1.2 p.2)
      (encPair encNI encBits) encBits)
    (hchoose : ∀ᶠ n in atTop, choose n < count n)
    (hsecure : PQIndistinguishableIndexed choose
      (fun n => (uniformList (seedBits n)).map (generator n (choose n)))
      (fun n => uniformList (outputBits n))) :
    PQIndistinguishable
      (fun n => (uniformList (count n * seedBits n)).map
        (GeneratorXor.generate (count n) (seedBits n) (outputBits n) (generator n)))
      (fun n => uniformList (outputBits n)) := by
  intro A
  let decIn : Decoder (encPair encNI encBits) := Decoder.pair decNI Decoder.bits
  let prepXor (raw : List Bool) : ProbComp (List Bool) := do
    let seed ← BitString.sampleList (count (decIn.decode raw).1.1 * seedBits (decIn.decode raw).1.1)
    pure (encPair encUnary encBits ((decIn.decode raw).1.1,
      GeneratorXor.generate (count (decIn.decode raw).1.1) (seedBits (decIn.decode raw).1.1)
        (outputBits (decIn.decode raw).1.1)
        (fun j coins => if j = (decIn.decode raw).1.2 then (decIn.decode raw).2
          else generator (decIn.decode raw).1.1 j coins) seed))
  have hprepXor : IsPPTOn encBits encBits prepXor := by
    have hd := decIn.computableInPolyTime
    have hni := (ComputableInPolyTime.fst _ _).comp hd
    have hn := (ComputableInPolyTime.fst encUnary encUnary).comp hni
    have hi := (ComputableInPolyTime.snd encUnary encUnary).comp hni
    have hch := (ComputableInPolyTime.snd _ _).comp hd
    have hseedS := ((hcount.comp hn).unary_mul' (hseedBits.comp hn)).sampleList
    let e1 := encPair encBits encBits
    have hp1 := ComputableInPolyTime.fst encBits encBits
    have hn1 := hn.comp hp1
    have hi1 := hi.comp hp1
    have hch1 := hch.comp hp1
    have hgen1 : ComputableInPolyTime
        (fun q : ((List Bool × List Bool) × ℕ) × List Bool =>
          if q.1.2 = (decIn.decode q.1.1.1).1.2 then (decIn.decode q.1.1.1).2
          else generator (decIn.decode q.1.1.1).1.1 q.1.2 q.2)
        (encPair (encPair e1 encUnary) encBits) encBits := by
      have hq1 := ComputableInPolyTime.fst (encPair e1 encUnary) encBits
      have he1 := ComputableInPolyTime.fst e1 encUnary
      have hj := (ComputableInPolyTime.snd e1 encUnary).comp hq1
      have ha := he1.comp hq1
      exact ComputableInPolyTime.ite_decide (hj.decide_eq' (hi1.comp ha))
        (hch1.comp ha) (hgen.comp (((hn1.comp ha).prod hj).prod (.snd _ _)))
    have hxor := GeneratorXor.isPolyTime_generate
      (generator := fun p j coins =>
        if j = (decIn.decode p.1).1.2 then (decIn.decode p.1).2
        else generator (decIn.decode p.1).1.1 j coins)
      (hcount.comp hn1) (hseedBits.comp hn1) (houtputBits.comp hn1) hgen1 (.snd _ _)
    have hret := (ComputableInPolyTime.of_eq (f := encPair encUnary encBits) (encOut := encBits)
      fun _ => rfl).comp (hn1.prod hxor)
    exact hseedS.bind_with hret.isPPTOn
  let Axor : ClassicalQPT := A.bindProb prepXor hprepXor
  refine (hsecure Axor).congr' (hchoose.mono fun n hn => ?_)
  have hAxor (ch : List Bool) :
      Axor.evalBit (encPair encNI encBits ((n, choose n), ch)) =
      (uniformList (count n * seedBits n)).bind fun seed =>
        A.evalBit (encPair encUnary encBits (n,
          GeneratorXor.generate (count n) (seedBits n) (outputBits n)
            (fun j coins => if j = choose n then ch else generator n j coins) seed)) := by
    rw [ClassicalQPT.evalBit_eq]
    have hdecIn : decIn.1 (encPair encNI encBits ((n, choose n), ch)) =
        ((n, choose n), ch) := decIn.decode_enc _
    dsimp only [Axor]
    rw [ClassicalQPT.eval_bindProb]
    dsimp only [prepXor]
    rw [hdecIn, ProbComp.eval_bind, BitString.eval_sampleList, PMF.bind_bind, PMF.map_bind]
    congr 1; funext seed
    rw [ProbComp.eval_pure, PMF.pure_bind, ClassicalQPT.evalBit_eq]
  let idxFin : Fin (count n) := ⟨choose n, hn⟩
  have hreal_x :
      ((uniformList (count n * seedBits n)).map
        (GeneratorXor.generate (count n) (seedBits n) (outputBits n) (generator n))).bind
        (fun w => A.evalBit (encPair encUnary encBits (n, w))) =
      ((uniformList (seedBits n)).map (generator n (choose n))).bind
        fun ch => Axor.evalBit (encPair encNI encBits ((n, choose n), ch)) := by
    rw [← GeneratorXor.real_distribution (count n) (seedBits n) (outputBits n) (generator n) idxFin]
    simp only [idxFin, PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.bind_map, hAxor,
      Function.comp_def]
  have hideal_x :
      (uniformList (outputBits n)).bind
        (fun w => A.evalBit (encPair encUnary encBits (n, w))) =
      (uniformList (outputBits n)).bind
        fun ch => Axor.evalBit (encPair encNI encBits ((n, choose n), ch)) := by
    conv_lhs =>
      rw [← GeneratorXor.ideal_distribution (count n) (seedBits n) (outputBits n)
        (generator n) idxFin]
    simp only [idxFin, PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.bind_map, hAxor,
      Function.comp_def]
  dsimp only
  rw [hreal_x, hideal_x]

private theorem pq_combinedGenerate_indistinguishable {pair : SamplablePair} {gap : ℕ → ℝ}
    (hpair : PQHasGap pair gap) (saved : pair.SeedRealization)
    {observationBound densityBound common : ℕ → ℕ}
    (bounds : EntropyGrid.PaddingBounds saved observationBound densityBound common)
    (hgap : ∀ᶠ n in atTop, 4 / (dyadicSize (densityBound n) : ℝ) ≤ gap n) :
    PQIndistinguishable
      (fun n => (uniformList (EntropyGrid.size (saved.length n) (densityBound n) * common n)).map
        (EntropyGrid.combinedGenerate n (saved.length n) (observationBound n) (densityBound n)
          (common n) (saved.evaluate n)))
      (fun n => uniformList
        (EntropyGrid.size (saved.length n) (densityBound n) * common n + 1)) := by
  obtain ⟨choose, hchoose, hamp⟩ := pq_entropyGrid_amplified hpair saved bounds hgap
  obtain ⟨hobs, hdens, hcomm, -, -⟩ := bounds
  have hsize := EntropyGrid.isPolyTime_size saved.length_isPolyTime hdens
  exact pq_generatorXor_indistinguishable
    (generator := fun n idx => EntropyGrid.amplifiedGenerate n (saved.length n)
      (observationBound n) (densityBound n) (common n) idx (saved.evaluate n))
    (count := fun n => EntropyGrid.size (saved.length n) (densityBound n))
    (seedBits := common)
    (outputBits := fun n => EntropyGrid.size (saved.length n) (densityBound n) * common n + 1)
    hsize hcomm ((hsize.unary_mul' hcomm).unary_add' (.const 1))
    (EntropyGrid.isPolyTime_amplifiedGenerate saved hobs hdens hcomm) hchoose hamp

private theorem pq_reindex_indistinguishable {length : ℕ → ℕ}
    {generator : ℕ → List Bool → List Bool}
    (hlength : ComputableInPolyTime length encUnary encUnary)
    (hge : ∀ n, n + 1 ≤ length n)
    (hgenerator : ComputableInPolyTime (fun a => generator a.1 a.2)
      (encPair encUnary encBits) encBits)
    (hsecure : PQIndistinguishable
      (fun n => (uniformList (length n)).map (generator n))
      (fun n => uniformList (length n + 1))) :
    PQIndistinguishable
      (fun size => (uniformList size).map (GeneratorReindex.generate length generator))
      (fun size => uniformList (size + 1)) := by
  intro A
  let real (n : ℕ) : ProbComp (List Bool) := generator n <$> BitString.sampleList (length n)
  let ideal (n : ℕ) : ProbComp (List Bool) := BitString.sampleList (length n + 1)
  have hfam : PQIndistinguishable (fun n => ProbComp.eval (real n))
      (fun n => ProbComp.eval (ideal n)) := by
    simpa only [real, ideal, ProbComp.eval_map, BitString.eval_sampleList] using hsecure
  let decIn : Decoder (encPair encNI encBits) := Decoder.pair decNI Decoder.bits
  let prepPad (raw : List Bool) : ProbComp (List Bool) := do
    let pad ← BitString.sampleList ((decIn.decode raw).1.2 - length (decIn.decode raw).1.1)
    pure (encPair encUnary encBits ((decIn.decode raw).1.2,
      ((decIn.decode raw).2 ++ pad).take ((decIn.decode raw).1.2 + 1)))
  have hprepPad : IsPPTOn encBits encBits prepPad := by
    have hd := decIn.computableInPolyTime
    have hni := (ComputableInPolyTime.fst _ _).comp hd
    have hn := (ComputableInPolyTime.fst encUnary encUnary).comp hni
    have hsize := (ComputableInPolyTime.snd encUnary encUnary).comp hni
    have hw := (ComputableInPolyTime.snd _ _).comp hd
    have hpad := (hsize.unary_sub' (hlength.comp hn)).sampleList
    have hp1 := ComputableInPolyTime.fst encBits encBits
    have hjoin := ComputableInPolyTime.bitsAppend (hw.comp hp1) (.snd _ _)
    have htake := ComputableInPolyTime.bitsTakeWithInput hjoin
      ((hsize.comp hp1).unary_add' (.const 1))
    have hret := (ComputableInPolyTime.of_eq (f := encPair encUnary encBits) (encOut := encBits)
      fun _ => rfl).comp ((hsize.comp hp1).prod htake)
    exact hpad.bind_with hret.isPPTOn
  let Apad : ClassicalQPT := A.bindProb prepPad hprepPad
  obtain ⟨ε, hε, hbound⟩ := hfam.uniform_bound
    (hlength.sampleList.map_with hgenerator) ((hlength.unary_add' (.const 1)).sampleList)
    (bound := fun n => length (n + 1)) (hlength.comp .unary_succ) Apad
  refine negligible_of_eventually_le
    (hε.comp_of_polynomial_bound (GeneratorReindex.parameter_tendsto length)
      (hlength.polynomiallyBounded.comp (PolynomiallyBounded.id.add (.const 1)))
      (Eventually.of_forall fun size => (GeneratorReindex.lt_length_succ_parameter hge size).le)) ?_
  filter_upwards [eventually_ge_atTop (length 0)] with size hsize
  let n := GeneratorReindex.parameter length size
  have hApad (w : List Bool) :
      Apad.evalBit (encPair encNI encBits ((n, size), w)) =
      (uniformList (size - length n)).bind fun pad =>
        A.evalBit (encPair encUnary encBits (size, (w ++ pad).take (size + 1))) := by
    rw [ClassicalQPT.evalBit_eq]
    have hdecIn : decIn.1 (encPair encNI encBits ((n, size), w)) = ((n, size), w) :=
      decIn.decode_enc _
    dsimp only [Apad]
    rw [ClassicalQPT.eval_bindProb]
    dsimp only [prepPad]
    rw [hdecIn, ProbComp.eval_bind, BitString.eval_sampleList, PMF.bind_bind, PMF.map_bind]
    congr 1; funext pad
    rw [ProbComp.eval_pure, PMF.pure_bind, ClassicalQPT.evalBit_eq]
  have hreal_eq :
      ((uniformList size).map (GeneratorReindex.generate length generator)).bind
        (fun w => A.evalBit (encPair encUnary encBits (size, w))) =
      (ProbComp.eval (real n)).bind fun w => Apad.evalBit (encPair encNI encBits ((n, size),
        w)) := by
    have hgd := GeneratorReindex.generate_distribution length generator hsize
    dsimp only [generatorEnsemble] at hgd
    rw [hgd, GeneratorPadding.generate_distribution _ (GeneratorReindex.parameter_fits hsize)]
    simp only [real, ProbComp.eval_map, BitString.eval_sampleList, PMF.monad_bind_eq_bind,
      PMF.bind_bind, PMF.bind_map, hApad, n, Function.comp_def]
  have hideal_eq :
      (uniformList (size + 1)).bind
        (fun w => A.evalBit (encPair encUnary encBits (size, w))) =
      (ProbComp.eval (ideal n)).bind fun w => Apad.evalBit (encPair encNI encBits ((n, size),
        w)) := by
    rw [← GeneratorPadding.ideal_distribution (seedBits := length n) (outputBits := length n + 1)
      (commonBits := size) (Nat.lt_succ_self _)]
    simp only [ideal, BitString.eval_sampleList, PMF.monad_bind_eq_bind, PMF.bind_bind,
      PMF.bind_map, hApad, n, Function.comp_def]
  rw [hreal_eq, hideal_eq]
  exact hbound n size (GeneratorReindex.lt_length_succ_parameter hge size).le

/-! ### Main HILL Theorems and Lemma `lem:EFID_OWF` -/

/-- Every `SamplablePair` with an efficiently resolved post-quantum pseudoentropy gap yields a
one-bit-stretching `QuantumPRG (fun n => n + 1)`. -/
theorem PQHasGap.exists_quantumPRG_succ {pair : SamplablePair} {gap : ℕ → ℝ}
    (hpair : PQHasGap pair gap) {densityBound : ℕ → ℕ}
    (hdensity : ComputableInPolyTime densityBound encUnary encUnary)
    (hgap : ∀ᶠ n in atTop, 4 / (dyadicSize (densityBound n) : ℝ) ≤ gap n) :
    Nonempty (QuantumPRG (fun n => n + 1)) := by
  obtain ⟨saved⟩ := pair.exists_seedRealization
  obtain ⟨bound, hbound, hfits⟩ := pair.exists_observationBound
  obtain ⟨common, hcommon, _, hge, hsize⟩ := EntropyGrid.exists_common_seedLength
    (sourceBits := saved.length) (observationBound := bound) (densityBound := densityBound)
    saved.length_isPolyTime hbound hdensity
  let length (n : ℕ) : ℕ := EntropyGrid.size (saved.length n) (densityBound n) * common n
  let generator (n : ℕ) : List Bool → List Bool :=
    EntropyGrid.combinedGenerate n (saved.length n) (bound n) (densityBound n) (common n)
      (saved.evaluate n)
  have hlength : ComputableInPolyTime length encUnary encUnary :=
    (EntropyGrid.isPolyTime_size saved.length_isPolyTime hdensity).unary_mul' hcommon
  have hge' (n : ℕ) : n + 1 ≤ length n :=
    (hge n).trans (Nat.le_mul_of_pos_left _ (EntropyGrid.size_pos ..))
  have hgen : ComputableInPolyTime (fun a => generator a.1 a.2)
      (encPair encUnary encBits) encBits :=
    EntropyGrid.isPolyTime_combinedGenerate saved hbound hdensity hcommon
  have hout (n : ℕ) (seed : List Bool) (_ : seed.length = length n) :
      (generator n seed).length = length n + 1 :=
    EntropyGrid.length_combinedGenerate ..
  have hsec := pq_reindex_indistinguishable hlength hge' hgen
    (pq_combinedGenerate_indistinguishable hpair saved
      ⟨hbound, hdensity, hcommon, hfits, hsize⟩ hgap)
  refine ⟨{
    G := GeneratorReindex.generate length generator
    polyTime_G := GeneratorReindex.isPolyTime_generate hlength hgen
    length_G := GeneratorReindex.length_generate hout
    stretch := fun n => Nat.lt_succ_self n
    indistinguishable := fun A => by
      refine (hsec A).congr fun lam => ?_
      rw [game_advantage_eq_toNNReal, PMF.bind_map]
      rfl
  }⟩

/-- Every `QuantumOWF` yields a one-bit-stretching `QuantumPRG (fun n => n + 1)`. -/
theorem QuantumOWF.exists_quantumPRG_succ (W : QuantumOWF) :
    Nonempty (QuantumPRG (fun n => n + 1)) := by
  obtain ⟨pair, hgap⟩ := W.exists_pqPseudoentropyPair
  exact hgap.exists_quantumPRG_succ (densityBound := fun n => 16 * (n + 7))
    ((ComputableInPolyTime.const 16).unary_mul'
      ((ComputableInPolyTime.id' (encIn := encUnary)).unary_add' (.const 7)))
    (Eventually.of_forall EntropyGrid.four_steps_le_owf_gap)

/-- Stretch any one-bit-expanding `QuantumPRG (fun n => n + 1)` into a length-doubling
`QuantumPRG (fun n => 2 * n + 1)`. -/
theorem QuantumPRG.stretch_double (G : QuantumPRG (fun n => n + 1)) :
    Nonempty (QuantumPRG (fun n => 2 * n + 1)) := by
  let count (n : ℕ) : ℕ := n + 1
  have hcount : ComputableInPolyTime count encUnary encUnary :=
    (ComputableInPolyTime.id' (encIn := encUnary)).unary_add' (.const 1)
  let G2 : List Bool → List Bool := PRGStretch.stretch G.G count
  have hG2_pt : ComputableInPolyTime G2 encBits encBits :=
    PRGStretch.polyTime_iterate (G.polyTime_G.comp (.snd encBits encBits))
      ComputableInPolyTime.length_bits (hcount.comp ComputableInPolyTime.length_bits)
      (ComputableInPolyTime.id' (encIn := encBits))
  have hG2_len (s : List Bool) : (G2 s).length = 2 * s.length + 1 := by
    have h := PRGStretch.length_iterate_of_le (generator := G.G) (seedBits := s.length)
      (fun w hw => by rw [G.length_G, hw]) (count s.length) s le_rfl
    change (G2 s).length = s.length + (s.length + 1) at h
    omega
  have hbase : PQIndistinguishableIndexed (fun _ => 0)
      (fun n => (uniformList n).map G.G) (fun n => uniformList (n + 1)) := by
    intro A
    let decIn : Decoder (encPair encUnary encBits) := Decoder.pair Decoder.unary Decoder.bits
    let A' : ClassicalQPT := A.bindProb
      (fun raw => pure (encPair encNI encBits (((decIn.decode raw).1, 0), (decIn.decode raw).2)))
      (((ComputableInPolyTime.of_eq (f := encPair encNI encBits) (encOut := encBits)
        fun _ => rfl).comp
        ((((ComputableInPolyTime.fst _ _).comp decIn.computableInPolyTime).prod
          (.const 0)).prod
          ((ComputableInPolyTime.snd _ _).comp decIn.computableInPolyTime))).isPPTOn)
    refine (G.indistinguishable A').congr fun lam => ?_
    have hA' (w : List Bool) :
        A'.evalBit (encPair encUnary encBits (lam, w)) =
        A.evalBit (encPair encNI encBits ((lam, 0), w)) := by
      rw [ClassicalQPT.evalBit_eq]
      have hdecIn : decIn.1 (encPair encUnary encBits (lam, w)) = (lam, w) := decIn.decode_enc _
      dsimp only [A']
      rw [ClassicalQPT.eval_bindProb, hdecIn, ProbComp.eval_pure, PMF.pure_bind,
        ClassicalQPT.evalBit_eq]
    rw [game_advantage_eq_toNNReal, PMF.bind_map]
    simp_rw [hA']
    rfl
  have hst := pq_stretch_indexed (generator := fun _ _ s => G.G s) (seedBits := id)
    (count := count) (choose := fun _ => 0)
    (G.polyTime_G.comp (.snd encNI encBits))
    (ComputableInPolyTime.id' (encIn := encUnary)) hcount hbase
  refine ⟨{
    G := G2
    polyTime_G := hG2_pt
    length_G := hG2_len
    stretch := fun lam => by omega
    indistinguishable := fun A => by
      let decIn : Decoder (encPair encNI encBits) := Decoder.pair decNI Decoder.bits
      let A' : ClassicalQPT := A.bindProb
        (fun raw => pure (encPair encUnary encBits ((decIn.decode raw).1.1, (decIn.decode raw).2)))
        (((ComputableInPolyTime.of_eq (f := encPair encUnary encBits) (encOut := encBits)
          fun _ => rfl).comp
          (((ComputableInPolyTime.fst encUnary encUnary).comp
            ((ComputableInPolyTime.fst _ _).comp decIn.computableInPolyTime)).prod
            ((ComputableInPolyTime.snd _ _).comp decIn.computableInPolyTime))).isPPTOn)
      refine (hst A').congr fun lam => ?_
      have hA' (w : List Bool) :
          A'.evalBit (encPair encNI encBits ((lam, 0), w)) =
          A.evalBit (encPair encUnary encBits (lam, w)) := by
        rw [ClassicalQPT.evalBit_eq]
        have hdecIn : decIn.1 (encPair encNI encBits ((lam, 0), w)) = ((lam, 0), w) :=
          decIn.decode_enc _
        dsimp only [A']
        rw [ClassicalQPT.eval_bindProb, hdecIn, ProbComp.eval_pure, PMF.pure_bind,
          ClassicalQPT.evalBit_eq]
      rw [game_advantage_eq_toNNReal]
      have hmap : (uniformList lam).map (PRGStretch.iterate G.G lam (count lam)) =
          (uniformList lam).map G2 :=
        PMF.map_congr_on_support _ _ _ fun s hs => by
          simp only [G2, PRGStretch.stretch, length_of_mem_support_uniformList hs]
      have h2lam : lam + count lam = 2 * lam + 1 := by dsimp only [count]; omega
      dsimp only [id_eq]
      rw [hmap, h2lam, PMF.bind_map]
      simp_rw [hA']
      rfl
  }⟩

/-- Every `QuantumOWF` yields a length-doubling `QuantumPRG (fun n => 2 * n + 1)`. -/
theorem QuantumOWF.exists_quantumPRG_double (W : QuantumOWF) :
    Nonempty (QuantumPRG (fun n => 2 * n + 1)) := by
  obtain ⟨G1⟩ := W.exists_quantumPRG_succ
  exact G1.stretch_double

/-- **Lemma `lem:EFID_OWF`** (`Gol90`): quantumly-secure one-way functions exist if and only if
classical-PPT EFID pairs exist. -/
theorem lem_EFID_OWF : Nonempty QuantumOWF ↔ Nonempty EFIDPair := by
  constructor
  · rintro ⟨W⟩
    obtain ⟨G⟩ := W.exists_quantumPRG_succ
    exact ⟨G.toEFIDPair⟩
  · rintro ⟨E⟩
    exact E.exists_quantumOWF

end Papers.arxiv_2506_19542
