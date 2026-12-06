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

public import Papers.arxiv_2506_19542.PostQuantumBoostingProg
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform `ClassicalQPT` Boosting Training and Final Predictor

This module constructs Stages 5–7 of the uniform `ClassicalQPT` boosting predictor on top of
`PostQuantumBoostingProg.lean`: weighted validation and weak-learner candidate selection
(`weightedTrialQPT`, `learnQPT`), single-round updates and clocked training (`roundQPT`,
`trainQPT`), and final clipped-slope selection and prediction (`finishQPT`, `predictQPT`).

## Main definitions

* `Papers.arxiv_2506_19542.BoostSpec.weightedTrialQPT`, `learnQPT`, `roundQPT`, `trainQPT`,
  `finishQPT`, `predictQPT`: Stages 5–7 of the uniform `ClassicalQPT` boosting pipeline.

## Main results

* `Papers.arxiv_2506_19542.BoostSpec.evalBit_weightedTrialQPT`, `eval_learnQPT`,
  `eval_roundQPT`, `eval_trainQPT`, `eval_finishQPT`, `evalBit_predictQPT`: exact `PMF` semantics
  for Stages 5–7 of the uniform `ClassicalQPT` boosting predictor.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Probability.PMF Cslib.Crypto ProbComp
open Cslib.Crypto.Pseudoentropy Cslib.Crypto.Pseudoentropy.Boosting BitString Turing.MultiTapeTM

namespace BoostSpec

variable (S : BoostSpec)

/-! ### Stage 5: Weighted Validation & Weak Learner (`learnQPT`) -/

/-- Exact `PMF` semantics of a single weighted validation trial on `(st, code)`. -/
@[expose] noncomputable def weightedTrialPMF (n i : ℕ) (st : BoostState) (code : BoostCode)
  : PMF Bool :=
  pmfWeightedTrial (ProbComp.eval (S.pair.sample n))
    (fun xb => S.approxMaskPMF n i st xb)
    (fun xb => (S.evalCodePMF n i code xb.1).map (· == xb.2))

/-- Distribution expansion of `weightedTrialPMF`. -/
theorem weightedTrialPMF_eq (n i : ℕ) (st : BoostState) (code : BoostCode) :
    S.weightedTrialPMF n i st code =
      pmfWeightedTrial (ProbComp.eval (S.pair.sample n))
        (fun xb => S.approxMaskPMF n i st xb)
        (fun xb => (S.evalCodePMF n i code xb.1).map (· == xb.2)) := rfl

/-- Uniform `ClassicalQPT` performing one weighted validation trial on `((n, i), (st, code))`. -/
noncomputable def weightedTrialQPT : ClassicalQPT :=
  let decIn := decNI.pair (decBoostState.pair decBoostCode)
  have hni := (ComputableInPolyTime.fst encNI (encPair encBoostState encBoostCode)).comp
    decIn.computableInPolyTime
  have hn := (ComputableInPolyTime.fst encUnary encUnary).comp hni
  have hsc := (ComputableInPolyTime.snd encNI (encPair encBoostState encBoostCode)).comp
    decIn.computableInPolyTime
  have hst := (ComputableInPolyTime.fst encBoostState encBoostCode).comp hsc
  have hcode := (ComputableInPolyTime.snd encBoostState encBoostCode).comp hsc
  -- Step 1: sample `xb ← pair.sample n`, package `(n, i, st, code, xb)`.
  let ePack := encPair encNI (encPair encBoostState (encPair encBoostCode encSample))
  let decPack := decNI.pair (decBoostState.pair (decBoostCode.pair decSample))
  let prepSample (w : List Bool) : ProbComp (List Bool) := do
    let ((n, i), (st, code)) := decIn.decode w
    let xb ← S.pair.sample n
    pure (ePack ((n, i), (st, (code, xb))))
  have hprepSample : IsPPTOn encBits encBits prepSample := by
    have hsamp := S.pair.efficient.preprocess hn
    have hp1 := ComputableInPolyTime.fst encBits encSample
    have hp2 := ComputableInPolyTime.snd encBits encSample
    have hret := (ComputableInPolyTime.of_eq (f := ePack) (encOut := encBits)
      fun _ => encBits_apply _).comp
      ((hni.comp hp1).prod ((hst.comp hp1).prod ((hcode.comp hp1).prod hp2)))
    exact hsamp.bind_with hret.isPPTOn
  -- Step 2: run `approxMaskQPT` on `(n, i, st, xb)` to get `keep`.
  let maskQ : ClassicalQPT := S.approxMaskQPT.bindProb
    (fun z =>
      let ((n, i), (st, (_, xb))) := decPack.decode z
      pure (encPair encNI (encPair encBoostState encSample) ((n, i), (st, xb))))
    (by
      have hpni := (ComputableInPolyTime.fst encNI _).comp decPack.computableInPolyTime
      have hpr1 := (ComputableInPolyTime.snd encNI _).comp decPack.computableInPolyTime
      have hpst := (ComputableInPolyTime.fst encBoostState _).comp hpr1
      have hpxb := (ComputableInPolyTime.snd encBoostCode encSample).comp
        ((ComputableInPolyTime.snd encBoostState _).comp hpr1)
      exact ((ComputableInPolyTime.of_eq
        (f := encPair encNI (encPair encBoostState encSample)) (encOut := encBits)
        fun _ => encBits_apply _).comp (hpni.prod (hpst.prod hpxb))).isPPTOn)
  -- Step 3: branch on `keep` (stored in `p.2.headD false` after `bindQPT`).
  let decPairBB := Decoder.bits.pair Decoder.bits
  let keepTrueQ : ClassicalQPT :=
    (S.evalCodeQPT.bindProb
      (fun u =>
        let z := (decPairBB.decode u).1
        let ((n, i), (_, (code, (obs, _)))) := decPack.decode z
        pure (encPair encNI (encPair encBoostCode encBits) ((n, i), (code, obs))))
      (by
        have hz := (ComputableInPolyTime.fst encBits encBits).comp decPairBB.computableInPolyTime
        have hpk := decPack.computableInPolyTime.comp hz
        have hpni := (ComputableInPolyTime.fst encNI _).comp hpk
        have hpcx := (ComputableInPolyTime.snd encBoostState _).comp
          ((ComputableInPolyTime.snd encNI _).comp hpk)
        have hpc := (ComputableInPolyTime.fst encBoostCode encSample).comp hpcx
        have hpobs := (ComputableInPolyTime.fst encBits encBool).comp
          ((ComputableInPolyTime.snd encBoostCode encSample).comp hpcx)
        exact ((ComputableInPolyTime.of_eq
          (f := encPair encNI (encPair encBoostCode encBits)) (encOut := encBits)
          fun _ => encBits_apply _).comp (hpni.prod (hpc.prod hpobs))).isPPTOn)).postProb
      (fun p =>
        let z := (decPairBB.decode p.1).1
        let (_, (_, (_, (_, truth)))) := decPack.decode z
        pure [p.2.headD false == truth])
      (by
        have hz := (ComputableInPolyTime.fst encBits encBits).comp
          (decPairBB.computableInPolyTime.comp (ComputableInPolyTime.fst encBits encBits))
        have htr := (ComputableInPolyTime.snd encBits encBool).comp
          ((ComputableInPolyTime.snd encBoostCode encSample).comp
            ((ComputableInPolyTime.snd encBoostState _).comp
              ((ComputableInPolyTime.snd encNI _).comp (decPack.computableInPolyTime.comp hz))))
        have hans : ComputableInPolyTime
            (fun p : List Bool × List Bool => p.2.headD false)
            (encPair encBits encBits) encBool :=
          (ComputableInPolyTime.headD false).comp (ComputableInPolyTime.snd encBits encBits)
        have hcmp := ComputableInPolyTime.beq hans htr
        exact ((ComputableInPolyTime.of_eq (f := fun b : Bool => [b]) (encIn := encBool)
          (encOut := encBits) fun b => by rw [encBits_apply, encBool_apply]).comp hcmp).isPPTOn)
  let keepFalseQ : ClassicalQPT := ClassicalQPT.ofProbComp
    (fun _ => (fun b : Bool => [b]) <$> ProbComp.uniform Bool)
    ((isPPTOn_uniform_bool encBits).map
      (ComputableInPolyTime.of_eq (f := fun b : Bool => [b]) (encIn := encBool)
        (encOut := encBits) fun b => by rw [encBits_apply, encBool_apply]))
  let branchQ : ClassicalQPT := ClassicalQPT.condQPT
    (fun u => (decPairBB.decode u).2.headD false)
    (by
      have h2 : ComputableInPolyTime (fun u : List Bool => (decPairBB.decode u).2.headD false)
          encBits encBool :=
        (ComputableInPolyTime.headD false).comp
          ((ComputableInPolyTime.snd encBits encBits).comp decPairBB.computableInPolyTime)
      exact h2)
    keepTrueQ keepFalseQ
  (maskQ.bindQPT branchQ).bindProb prepSample hprepSample

/-- Exact bit output distribution of `weightedTrialQPT`. -/
theorem evalBit_weightedTrialQPT (n i : ℕ) (st : BoostState) (code : BoostCode) :
    S.weightedTrialQPT.evalBit
      (encPair encNI (encPair encBoostState encBoostCode) ((n, i), (st, code))) =
      S.weightedTrialPMF n i st code := by
  dsimp only [weightedTrialQPT, weightedTrialPMF, pmfWeightedTrial_eq]
  have hdec := (decNI.pair (decBoostState.pair decBoostCode)).decode_enc ((n, i), (st, code))
  rw [ClassicalQPT.evalBit_eq, ClassicalQPT.eval_bindProb, PMF.map_bind]
  simp only [hdec, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  congr 1; funext xb
  rw [ClassicalQPT.eval_bindQPT, ClassicalQPT.eval_bindProb, ProbComp.eval_pure, PMF.pure_bind]
  have hdp := (decNI.pair (decBoostState.pair (decBoostCode.pair decSample))).decode_enc
    ((n, i), (st, (code, xb)))
  simp only [hdp, PMF.map_bind]
  rw [← S.evalBit_approxMaskQPT n i st xb, ClassicalQPT.evalBit_eq, PMF.bind_map]
  congr 1; funext rawKeep
  dsimp only [Function.comp_apply]
  rw [ClassicalQPT.eval_condQPT]
  have hdb := (Decoder.bits.pair Decoder.bits).decode_enc
    (encPair encNI (encPair encBoostState (encPair encBoostCode encSample))
      ((n, i), (st, (code, xb))), rawKeep)
  simp only [hdb]
  cases rawKeep.headD false
  · simp only [Bool.false_eq_true, ↓reduceIte, ClassicalQPT.eval_ofProbComp, ProbComp.eval_map,
      ProbComp.eval_uniform, PMF.map_comp]
    have : ((fun w : List Bool => w.headD false) ∘ fun b : Bool => [b]) = id := rfl
    rw [this, PMF.map_id]
  · simp only [↓reduceIte, ClassicalQPT.eval_postProb, ClassicalQPT.eval_bindProb, hdb, hdp,
      ProbComp.eval_pure, PMF.pure_bind, PMF.map_bind]
    rw [← S.evalBit_evalCodeQPT n i code xb.1, ClassicalQPT.evalBit_eq, PMF.map_comp]
    simp only [PMF.map]
    congr 1; funext ans
    rw [PMF.pure_bind]
    rfl

/-- Exact `PMF` semantics of weak-learner selection `learnPMF`. -/
@[expose] noncomputable def learnPMF (n i : ℕ) (st : BoostState) : PMF BoostCode :=
  pmfSampleBest (S.poolSize n) (S.candTrials n)
    (S.signedCandPMF n i st) (S.weightedTrialPMF n i st) fallbackBoostCode

/-- Uniform `ClassicalQPT` weak learner outputting an encoded `BoostCode` from `learnPMF n i st`. -/
noncomputable def learnQPT : ClassicalQPT :=
  let decIn := decNI.pair decBoostState
  have hni := (ComputableInPolyTime.fst encNI encBoostState).comp decIn.computableInPolyTime
  have hn := (ComputableInPolyTime.fst encUnary encUnary).comp hni
  have hst := (ComputableInPolyTime.snd encNI encBoostState).comp decIn.computableInPolyTime
  -- Step 1: collect a pool of `poolSize n` candidate codes via `evalLoop`.
  have hbd : ∃ C D : ℕ, ∀ x : List Bool,
      S.poolSize (decIn.decode x).1.1 * (2 * S.codeLenBound (decIn.decode x).1.1 + 1) ≤
        C * (x.length + 1) ^ D := by
    have hpt := (S.polyTime_poolSize.comp hn).unary_mul'
      (((ComputableInPolyTime.const 2).unary_mul' (S.polyTime_codeLenBound.comp hn)).unary_add'
        (.const 1))
    obtain ⟨C, D, hCD⟩ := hpt.polyBounded_length.exists_le
    exact ⟨C, D, fun x => by simpa [encUnary_apply, List.length_replicate] using hCD x⟩
  let C := Classical.choose hbd
  let D := Classical.choose (Classical.choose_spec hbd)
  let poolQ : ClassicalQPT := S.sampleCandQPT.evalLoop
    (fun x => S.poolSize (decIn.decode x).1.1) (S.polyTime_poolSize.comp hn)
    (fun _ => ([] : List BoostCode)) (.const [])
    (fun p : List Bool × List BoostCode => pure (p.1, p.2))
    ((ComputableInPolyTime.fst encBits (encList encBoostCode)).prod
      (.snd encBits (encList encBoostCode))).isPPTOn
    (fun p : (List Bool × List BoostCode) × List Bool =>
      let c := decBoostCode.decode p.2
      let bound := S.codeLenBound (decIn.decode p.1.1).1.1
      let safe := if (encBoostCode c).length ≤ bound then c else fallbackBoostCode
      pure (p.1.2 ++ [safe]))
    (by
      have hp1 := ComputableInPolyTime.fst (encPair encBits (encList encBoostCode)) encBits
      have hpool := (ComputableInPolyTime.snd encBits (encList encBoostCode)).comp hp1
      have hc := decBoostCode.computableInPolyTime.comp
        (ComputableInPolyTime.snd (encPair encBits (encList encBoostCode)) encBits)
      have hcLen := ComputableInPolyTime.length_bits.comp
        ((ComputableInPolyTime.of_eq (f := encBoostCode) (encOut := encBits)
          fun _ => encBits_apply _).comp hc)
      have hbdn := (S.polyTime_codeLenBound.comp hn).comp
        ((ComputableInPolyTime.fst encBits (encList encBoostCode)).comp hp1)
      have hsafe := (hcLen.unary_le' hbdn).ite hc (.const fallbackBoostCode)
      have hsing := (ComputableInPolyTime.cons encBoostCode).comp (hsafe.prod (.const []))
      have happ := (ComputableInPolyTime.listAppend encBoostCode).comp (hpool.prod hsing)
      exact (Eq.mp (congrArg (fun fn => ComputableInPolyTime fn
        (encPair (encPair encBits (encList encBoostCode)) encBits) (encList encBoostCode))
        (funext fun _ => by simp only [Function.comp_apply, decide_eq_true_eq])) happ).isPPTOn)
    (fun p : List Bool × List BoostCode => encList encBoostCode p.2)
    ((ComputableInPolyTime.of_eq (f := encList encBoostCode) (encOut := encBits)
      fun _ => encBits_apply _).comp (ComputableInPolyTime.snd encBits (encList encBoostCode)))
    (fun x r pool => pool.length = r ∧ ∀ c ∈ pool,
      (encBoostCode c).length ≤ S.codeLenBound (decIn.decode x).1.1)
    (fun _ => ⟨rfl, fun _ h => by simp at h⟩)
    (fun x r pool _ hinv _ _ hqa ans st' hst' => by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hqa hst'
      subst hst'; rw [hqa.2]
      refine ⟨by simp [hinv.1], fun c hc => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact hinv.2 c hc
      · split_ifs with hle
        · exact hle
        · exact S.length_encBoostCode_fallback_le _)
    C D (fun x r pool hr hinv => by
      have hC := Classical.choose_spec (Classical.choose_spec hbd) x
      have hlen := length_encList_le_of_forall encBoostCode hinv.2
      rw [hinv.1] at hlen
      have hmul : r * (2 * S.codeLenBound (decIn.decode x).1.1 + 1) ≤
          S.poolSize (decIn.decode x).1.1 * (2 * S.codeLenBound (decIn.decode x).1.1 + 1) :=
        Nat.mul_le_mul_right _ hr
      dsimp only [C, D]
      omega)
  -- Step 2: run `selectBestQPT` on `(origIn, encList pool)` using `weightedTrialQPT`.
  let decPairBB := Decoder.bits.pair Decoder.bits
  let decTest := decPairBB.pair Decoder.unary
  let evalIdxQ : ClassicalQPT := S.weightedTrialQPT.bindProb
    (fun u =>
      let ((orig, poolRaw), idx) := decTest.decode u
      let ((n, i), st) := decIn.decode orig
      let pool := (Decoder.list decBoostCode).decode poolRaw
      let c := pool.getD idx fallbackBoostCode
      pure (encPair encNI (encPair encBoostState encBoostCode) ((n, i), (st, c))))
    (by
      have h1 := (ComputableInPolyTime.fst (encPair encBits encBits) encUnary).comp
        decTest.computableInPolyTime
      have hidx := (ComputableInPolyTime.snd (encPair encBits encBits) encUnary).comp
        decTest.computableInPolyTime
      have horig := (ComputableInPolyTime.fst encBits encBits).comp h1
      have hpoolRaw := (ComputableInPolyTime.snd encBits encBits).comp h1
      have hpool := (Decoder.list decBoostCode).computableInPolyTime.comp hpoolRaw
      have hc := ComputableInPolyTime.listGetDWithInput hpool hidx fallbackBoostCode
      exact ((ComputableInPolyTime.of_eq
        (f := encPair encNI (encPair encBoostState encBoostCode)) (encOut := encBits)
        fun _ => encBits_apply _).comp
        ((hni.comp horig).prod ((hst.comp horig).prod hc))).isPPTOn)
  let selQ : ClassicalQPT := evalIdxQ.selectBestQPT
    (fun z => S.poolSize (decIn.decode (decPairBB.decode z).1).1.1)
    (fun z => S.candTrials (decIn.decode (decPairBB.decode z).1).1.1)
    (S.polyTime_poolSize.comp (hn.comp ((ComputableInPolyTime.fst encBits encBits).comp
      decPairBB.computableInPolyTime)))
    (S.polyTime_candTrials.comp (hn.comp ((ComputableInPolyTime.fst encBits encBits).comp
      decPairBB.computableInPolyTime)))
  let pickQ : ClassicalQPT := selQ.postProb
    (fun p =>
      let pool := (Decoder.list decBoostCode).decode (decPairBB.decode p.1).2
      let idx := Decoder.unary.decode p.2
      pure (encBoostCode (pool.getD idx fallbackBoostCode)))
    (by
      have hpool := (Decoder.list decBoostCode).computableInPolyTime.comp
        ((ComputableInPolyTime.snd encBits encBits).comp
          (decPairBB.computableInPolyTime.comp (ComputableInPolyTime.fst encBits encBits)))
      have hidx := Decoder.unary.computableInPolyTime.comp
        (ComputableInPolyTime.snd encBits encBits)
      have hc := ComputableInPolyTime.listGetDWithInput hpool hidx fallbackBoostCode
      exact ((ComputableInPolyTime.of_eq (f := encBoostCode) (encOut := encBits)
        fun _ => encBits_apply _).comp hc).isPPTOn)
  poolQ.bindQPT pickQ

private theorem encPair_left_comp {α β : Type*} (e1 : α ↪ List Bool) (e2 : β ↪ List Bool)
    (a : α) (b : β) : encPair encBits e2 (e1 a, b) = encPair e1 e2 (a, b) := rfl

/-- Exact output distribution of `learnQPT`. -/
theorem eval_learnQPT (n i : ℕ) (st : BoostState) :
    S.learnQPT.eval (encPair encNI encBoostState ((n, i), st)) =
      (S.learnPMF n i st).map encBoostCode := by
  dsimp only [learnQPT, learnPMF, pmfSampleBest_eq]
  have hdec := (decNI.pair decBoostState).decode_enc ((n, i), st)
  rw [ClassicalQPT.eval_bindQPT, ClassicalQPT.eval_evalLoop]
  dsimp only
  simp only [hdec]
  have hstep :
      (fun pool : List BoostCode =>
        (ProbComp.eval (pure (encPair encNI encBoostState ((n, i), st), pool))).bind fun qa =>
          (S.sampleCandQPT.eval qa.1).bind fun ans =>
            ProbComp.eval (pure (qa.2 ++ [if (encBoostCode (decBoostCode.decode ans)).length ≤
              S.codeLenBound n
              then decBoostCode.decode ans else fallbackBoostCode]))) =
      (fun pool : List BoostCode => (S.signedCandPMF n i st).map fun c => pool ++ [c]) := by
    funext pool
    simp only [ProbComp.eval_pure, PMF.pure_bind]
    rw [S.eval_sampleCandQPT, PMF.bind_map]
    simp only [PMF.map]
    refine pmf_bind_congr_support _ _ _ fun c hc => ?_
    dsimp only [Function.comp_apply]
    rw [decBoostCode.decode_enc]
    have hlen : (encBoostCode c).length ≤ S.codeLenBound n := by
      have hw : encBoostCode c ∈
          (S.sampleCandQPT.eval (encPair encNI encBoostState ((n, i), st))).support := by
        rw [S.eval_sampleCandQPT, PMF.mem_support_map_iff]; exact ⟨c, hc, rfl⟩
      simpa only [decBoostCode.decode_enc] using
        S.length_decBoostCode_of_mem_support_sampleCandQPT n i st hw
    simp only [hlen, ↓reduceIte]
  rw [hstep, bindIterate_append_eq_pmfReplicate, pmfReplicate_eq_finPi, PMF.map_comp, PMF.bind_map,
    PMF.map_bind]
  congr 1; funext vals
  dsimp only [Function.comp_apply]
  rw [ClassicalQPT.eval_postProb, ClassicalQPT.eval_selectBestQPT, PMF.bind_map, PMF.map_comp]
  have hdb := (Decoder.bits.pair Decoder.bits).decode_enc
    (encPair encNI encBoostState ((n, i), st), encList encBoostCode (List.ofFn vals))
  simp only [hdb, hdec]
  have hdl := (Decoder.list decBoostCode).decode_enc (List.ofFn vals)
  trans (pmfSelectBest (S.poolSize n) (S.candTrials n) fun idx =>
      S.weightedTrialPMF n i st ((List.ofFn vals)[idx]?.getD fallbackBoostCode)).map
      (fun idx => encBoostCode ((List.ofFn vals)[idx]?.getD fallbackBoostCode))
  · congr 1
    · congr 1; funext idx
      rw [ClassicalQPT.evalBit_eq, ClassicalQPT.eval_bindProb,
        encPair_left_comp (encPair encBits encBits) encUnary]
      have hdt := ((Decoder.bits.pair Decoder.bits).pair Decoder.unary).decode_enc
        ((encPair encNI encBoostState ((n, i), st), encList encBoostCode (List.ofFn vals)), idx)
      simp only [hdt, hdec, hdl, ProbComp.eval_pure, PMF.pure_bind, List.getD_eq_getElem?_getD]
      rw [← ClassicalQPT.evalBit_eq, S.evalBit_weightedTrialQPT]
    · funext idx
      simp only [Function.comp_apply, hdl, Decoder.unary.decode_enc, ProbComp.eval_pure,
        List.getD_eq_getElem?_getD]
  · rfl

/-- Every supported output of `learnQPT` decodes to a code of length `≤ codeLenBound n`. -/
theorem length_decBoostCode_of_mem_support_learnQPT (n i : ℕ) (st : BoostState) {w : List Bool}
    (hw : w ∈ (S.learnQPT.eval (encPair encNI encBoostState ((n, i), st))).support) :
    (encBoostCode (decBoostCode.decode w)).length ≤ S.codeLenBound n := by
  rw [S.eval_learnQPT, PMF.mem_support_map_iff] at hw
  obtain ⟨c, hc, rfl⟩ := hw
  rw [decBoostCode.decode_enc]
  rw [learnPMF, pmfSampleBest_eq, PMF.mem_support_bind_iff] at hc
  obtain ⟨vals, hvals, hc⟩ := hc
  rw [PMF.mem_support_map_iff] at hc
  obtain ⟨idx, -, rfl⟩ := hc
  by_cases hlt : idx < S.poolSize n
  · simp only [List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some]
    have hmem : vals ⟨idx, hlt⟩ ∈ (S.signedCandPMF n i st).support := by
      rw [PMF.mem_support_iff, finPi_apply] at hvals
      rw [PMF.mem_support_iff]
      intro h0; exact hvals (Finset.prod_eq_zero (Finset.mem_univ ⟨idx, hlt⟩) h0)
    have hw' : encBoostCode (vals ⟨idx, hlt⟩) ∈
        (S.sampleCandQPT.eval (encPair encNI encBoostState ((n, i), st))).support := by
      rw [S.eval_sampleCandQPT, PMF.mem_support_map_iff]; exact ⟨vals ⟨idx, hlt⟩, hmem, rfl⟩
    simpa only [decBoostCode.decode_enc] using
      S.length_decBoostCode_of_mem_support_sampleCandQPT n i st hw'
  · simp only [List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_none]
    exact S.length_encBoostCode_fallback_le n

/-! ### Stage 6: One Boosting Round (`roundQPT`) and Clocked Training (`trainQPT`) -/

/-- Exact `PMF` semantics of the empirical density-shift test on `st`. -/
@[expose] noncomputable def shiftTestPMF (n i : ℕ) (st : BoostState) : PMF Bool :=
  pmfTestProbLT (S.shiftTrials n)
    (S.numerator n i * (32 * S.invRate n + 1)) (32 * S.invRate n * S.D n)
    ((ProbComp.eval (S.pair.sample n)).bind fun xb => S.approxMaskPMF n i st xb)

/-- Exact `PMF` semantics of the empirical majority-error stopping test on `st`. -/
@[expose] noncomputable def stopTestPMF (n i : ℕ) (st : BoostState) : PMF Bool :=
  pmfTestProbLT (S.stopTrials n) (13 * S.numerator n i) (32 * S.D n)
    ((ProbComp.eval (S.pair.sample n)).bind fun xb =>
      (S.evalVotesPMF n i st.1 xb.1).map fun votes =>
        decide (listStrictMajority votes ≠ xb.2))

/-- Exact `PMF` semantics of one boosting round `roundPMF`. -/
@[expose] noncomputable def roundPMF (n i : ℕ) (st : BoostState) : PMF BoostState :=
  if st.2.2 then PMF.pure st
  else
    (S.shiftTestPMF n i st).bind fun shift =>
      (if shift then S.stopTestPMF n i st else PMF.pure false).bind fun stop =>
        if stop then PMF.pure (st.1, (st.2.1, true))
        else
          let s' := st.2.1 + if shift then 1 else 0
          (S.learnPMF n i (st.1, (s', false))).map fun code => (st.1 ++ [code], (s', false))

/-- Distribution expansion of `roundPMF`. -/
theorem roundPMF_eq (n i : ℕ) (st : BoostState) :
    S.roundPMF n i st =
      if st.2.2 then PMF.pure st
      else
        (S.shiftTestPMF n i st).bind fun shift =>
          (if shift then S.stopTestPMF n i st else PMF.pure false).bind fun stop =>
            if stop then PMF.pure (st.1, (st.2.1, true))
            else
              let s' := st.2.1 + if shift then 1 else 0
              (S.learnPMF n i (st.1, (s', false))).map fun code =>
                (st.1 ++ [code], (s', false)) := rfl

/-- Uniform `ClassicalQPT` executing one boosting round on `((n, i), st)`. -/
noncomputable def roundQPT : ClassicalQPT :=
  let decIn := decNI.pair decBoostState
  have hni := (ComputableInPolyTime.fst encNI encBoostState).comp decIn.computableInPolyTime
  have hn := (ComputableInPolyTime.fst encUnary encUnary).comp hni
  have hst := (ComputableInPolyTime.snd encNI encBoostState).comp decIn.computableInPolyTime
  have hcodes := (ComputableInPolyTime.fst (encList encBoostCode) _).comp hst
  have hts := (ComputableInPolyTime.snd (encList encBoostCode) _).comp hst
  have hthresh := (ComputableInPolyTime.fst encUnary encBool).comp hts
  have hstopped := (ComputableInPolyTime.snd encUnary encBool).comp hts
  let decPairBB := Decoder.bits.pair Decoder.bits
  -- Sub-component A: shift test returning `[shift]`.
  let shiftTrialQ : ClassicalQPT := S.approxMaskQPT.bindProb
    (fun w => do
      let ((n, i), st) := decIn.decode w
      let xb ← S.pair.sample n
      pure (encPair encNI (encPair encBoostState encSample) ((n, i), (st, xb))))
    ((S.pair.efficient.preprocess hn).bind_with
      ((ComputableInPolyTime.of_eq
        (f := encPair encNI (encPair encBoostState encSample)) (encOut := encBits)
        fun _ => encBits_apply _).comp
        ((hni.comp (.fst encBits encSample)).prod
          ((hst.comp (.fst encBits encSample)).prod (.snd encBits encSample)))).isPPTOn)
  let shiftQ : ClassicalQPT :=
    (shiftTrialQ.countTrueQPT (fun w => S.shiftTrials (decIn.decode w).1.1)
      (S.polyTime_shiftTrials.comp hn)).postProb
      (fun p =>
        let (n, i) := (decIn.decode p.1).1
        let c := Decoder.unary.decode p.2
        let b := decide (c * (32 * S.invRate n * S.D n) <
          S.shiftTrials n * (S.numerator n i * (32 * S.invRate n + 1)))
        pure [b])
      (by
        have hp1 := ComputableInPolyTime.fst encBits encBits
        have hp2 := ComputableInPolyTime.snd encBits encBits
        have hn' := hn.comp hp1
        have hni' := hni.comp hp1
        have hc := Decoder.unary.computableInPolyTime.comp hp2
        have hR := S.polyTime_invRate.comp hn'
        have hD := S.polyTime_D.comp hn'
        have hden := ((ComputableInPolyTime.const 32).unary_mul' hR).unary_mul' hD
        have hnum := (S.hnumerator.comp hni').unary_mul'
          (((ComputableInPolyTime.const 32).unary_mul' hR).unary_add' (.const 1))
        have hcmp := (hc.unary_mul' hden).unary_lt'
          ((S.polyTime_shiftTrials.comp hn').unary_mul' hnum)
        exact ((ComputableInPolyTime.of_eq (f := fun b : Bool => [b]) (encIn := encBool)
          (encOut := encBits) fun b => by rw [encBits_apply, encBool_apply]).comp hcmp).isPPTOn)
  -- Sub-component B: stop test on `encPair encBits encBits (w, shiftRaw)`, returning `[stop]`.
  let decStopIn := decNI.pair (decBoostState.pair decSample)
  let stopTrialQ : ClassicalQPT :=
    ((S.evalVotesQPT.bindProb
      (fun z =>
        let ((n, i), ((codes, _, _), (obs, _))) := decStopIn.decode z
        pure (encPair encNI (encPair (encList encBoostCode) encBits) ((n, i), (codes, obs))))
      (by
        have hpk := decStopIn.computableInPolyTime
        have hpni := (ComputableInPolyTime.fst encNI _).comp hpk
        have hpr := (ComputableInPolyTime.snd encNI _).comp hpk
        have hpc := (ComputableInPolyTime.fst (encList encBoostCode) _).comp
          ((ComputableInPolyTime.fst encBoostState encSample).comp hpr)
        have hpo := (ComputableInPolyTime.fst encBits encBool).comp
          ((ComputableInPolyTime.snd encBoostState encSample).comp hpr)
        exact ((ComputableInPolyTime.of_eq
          (f := encPair encNI (encPair (encList encBoostCode) encBits)) (encOut := encBits)
          fun _ => encBits_apply _).comp (hpni.prod (hpc.prod hpo))).isPPTOn)).postProb
      (fun p =>
        let (_, (_, (_, truth))) := decStopIn.decode p.1
        pure [decide (listStrictMajority p.2 ≠ truth)])
      (by
        have htr := (ComputableInPolyTime.snd encBits encBool).comp
          ((ComputableInPolyTime.snd encBoostState encSample).comp
            ((ComputableInPolyTime.snd encNI _).comp
              (decStopIn.computableInPolyTime.comp (ComputableInPolyTime.fst encBits encBits))))
        have hmaj := ComputableInPolyTime.bitsStrictMajority.comp
          (ComputableInPolyTime.snd encBits encBits)
        have hneq := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.beq hmaj htr)
        have hfin : ComputableInPolyTime
            (fun p : List Bool × List Bool => [decide (listStrictMajority p.2 ≠
              (decStopIn.decode p.1).2.2.2)])
            (encPair encBits encBits) encBits :=
          Eq.mp (congrArg (fun fn => ComputableInPolyTime fn (encPair encBits encBits) encBits)
            (funext fun p => by
              dsimp only [Function.comp_apply]
              cases listStrictMajority p.2 <;> cases (decStopIn.decode p.1).2.2.2 <;> rfl))
            ((ComputableInPolyTime.of_eq (f := fun b : Bool => [b]) (encIn := encBool)
              (encOut := encBits) fun b => by rw [encBits_apply, encBool_apply]).comp hneq)
        exact hfin.isPPTOn)).bindProb
      (fun u => do
        let w := (decPairBB.decode u).1
        let ((n, i), st) := decIn.decode w
        let xb ← S.pair.sample n
        pure (encPair encNI (encPair encBoostState encSample) ((n, i), (st, xb))))
      (by
        have hw := (ComputableInPolyTime.fst encBits encBits).comp decPairBB.computableInPolyTime
        have hsamp := S.pair.efficient.preprocess (hn.comp hw)
        have hp1 := ComputableInPolyTime.fst encBits encSample
        have hp2 := ComputableInPolyTime.snd encBits encSample
        exact hsamp.bind_with ((ComputableInPolyTime.of_eq
          (f := encPair encNI (encPair encBoostState encSample)) (encOut := encBits)
          fun _ => encBits_apply _).comp
          (((hni.comp hw).comp hp1).prod (((hst.comp hw).comp hp1).prod hp2))).isPPTOn)
  let stopTrueQ : ClassicalQPT :=
    (stopTrialQ.countTrueQPT
      (fun u => S.stopTrials (decIn.decode (decPairBB.decode u).1).1.1)
      (S.polyTime_stopTrials.comp (hn.comp ((ComputableInPolyTime.fst encBits encBits).comp
        decPairBB.computableInPolyTime)))).postProb
      (fun p =>
        let (n, i) := (decIn.decode (decPairBB.decode p.1).1).1
        let c := Decoder.unary.decode p.2
        let b := decide (c * (32 * S.D n) < S.stopTrials n * (13 * S.numerator n i))
        pure [b])
      (by
        have hp1 := ComputableInPolyTime.fst encBits encBits
        have hp2 := ComputableInPolyTime.snd encBits encBits
        have hw := ((ComputableInPolyTime.fst encBits encBits).comp
          decPairBB.computableInPolyTime).comp hp1
        have hn' := hn.comp hw
        have hni' := hni.comp hw
        have hc := Decoder.unary.computableInPolyTime.comp hp2
        have hden := (ComputableInPolyTime.const 32).unary_mul' (S.polyTime_D.comp hn')
        have hnum := (ComputableInPolyTime.const 13).unary_mul' (S.hnumerator.comp hni')
        have hcmp := (hc.unary_mul' hden).unary_lt'
          ((S.polyTime_stopTrials.comp hn').unary_mul' hnum)
        exact ((ComputableInPolyTime.of_eq (f := fun b : Bool => [b]) (encIn := encBool)
          (encOut := encBits) fun b => by rw [encBits_apply, encBool_apply]).comp hcmp).isPPTOn)
  let stopFalseQ : ClassicalQPT := ClassicalQPT.ofProbComp (fun _ => pure [false])
    (ComputableInPolyTime.const [false]).isPPTOn
  let stopQ : ClassicalQPT := ClassicalQPT.condQPT
    (fun u => (decPairBB.decode u).2.headD false)
    ((ComputableInPolyTime.headD false).comp
      ((ComputableInPolyTime.snd encBits encBits).comp decPairBB.computableInPolyTime))
    stopTrueQ stopFalseQ
  -- Sub-component C: finalize round given `encPair encBits encBits (encPair encBits encBits (w,
  -- shiftRaw), stopRaw)`.
  let stopBranchQ : ClassicalQPT := ClassicalQPT.ofProbComp
    (fun v =>
      let w := (decPairBB.decode (decPairBB.decode v).1).1
      let (_, (codes, (thresh, _))) := decIn.decode w
      pure (encBoostState (codes, (thresh, true))))
    (by
      have hw := (ComputableInPolyTime.fst encBits encBits).comp
        (decPairBB.computableInPolyTime.comp
          ((ComputableInPolyTime.fst encBits encBits).comp decPairBB.computableInPolyTime))
      exact ((ComputableInPolyTime.of_eq (f := encBoostState) (encOut := encBits)
        fun _ => encBits_apply _).comp
        ((hcodes.comp hw).prod ((hthresh.comp hw).prod (.const true)))).isPPTOn)
  let learnBranchQ : ClassicalQPT :=
    (S.learnQPT.bindProb
      (fun v =>
        let ws := decPairBB.decode (decPairBB.decode v).1
        let ((n, i), (codes, (thresh, _))) := decIn.decode ws.1
        let s' := thresh + if ws.2.headD false then 1 else 0
        pure (encPair encNI encBoostState ((n, i), (codes, (s', false)))))
      (by
        have hws := decPairBB.computableInPolyTime.comp
          ((ComputableInPolyTime.fst encBits encBits).comp decPairBB.computableInPolyTime)
        have hw := (ComputableInPolyTime.fst encBits encBits).comp hws
        have hsh : ComputableInPolyTime
            (fun v : List Bool => (decPairBB.decode (decPairBB.decode v).1).2.headD false)
            encBits encBool :=
          (ComputableInPolyTime.headD false).comp
            ((ComputableInPolyTime.snd encBits encBits).comp hws)
        have hs' := (hthresh.comp hw).unary_add' (hsh.ite (.const 1) (.const 0))
        exact ((ComputableInPolyTime.of_eq (f := encPair encNI encBoostState)
          (encOut := encBits) fun _ => encBits_apply _).comp
          ((hni.comp hw).prod ((hcodes.comp hw).prod (hs'.prod (.const false))))).isPPTOn)).postProb
      (fun p =>
        let ws := decPairBB.decode (decPairBB.decode p.1).1
        let (_, (codes, (thresh, _))) := decIn.decode ws.1
        let s' := thresh + if ws.2.headD false then 1 else 0
        let code := decBoostCode.decode p.2
        pure (encBoostState (codes ++ [code], (s', false))))
      (by
        have hp1 := ComputableInPolyTime.fst encBits encBits
        have hp2 := ComputableInPolyTime.snd encBits encBits
        have hws := decPairBB.computableInPolyTime.comp
          (((ComputableInPolyTime.fst encBits encBits).comp
            decPairBB.computableInPolyTime).comp hp1)
        have hw := (ComputableInPolyTime.fst encBits encBits).comp hws
        have hsh : ComputableInPolyTime
            (fun p : List Bool × List Bool =>
              (decPairBB.decode (decPairBB.decode p.1).1).2.headD false)
            (encPair encBits encBits) encBool :=
          (ComputableInPolyTime.headD false).comp
            ((ComputableInPolyTime.snd encBits encBits).comp hws)
        have hs' := (hthresh.comp hw).unary_add' (hsh.ite (.const 1) (.const 0))
        have hc := decBoostCode.computableInPolyTime.comp hp2
        have hsing := (ComputableInPolyTime.cons encBoostCode).comp (hc.prod (.const []))
        have hcodes' := (ComputableInPolyTime.listAppend encBoostCode).comp
          ((hcodes.comp hw).prod hsing)
        exact ((ComputableInPolyTime.of_eq (f := encBoostState) (encOut := encBits)
          fun _ => encBits_apply _).comp (hcodes'.prod (hs'.prod (.const false)))).isPPTOn)
  let updateQ : ClassicalQPT := ClassicalQPT.condQPT
    (fun v => (decPairBB.decode v).2.headD false)
    ((ComputableInPolyTime.headD false).comp
      ((ComputableInPolyTime.snd encBits encBits).comp decPairBB.computableInPolyTime))
    stopBranchQ learnBranchQ
  let activeRoundQ : ClassicalQPT := shiftQ.bindQPT (stopQ.bindQPT updateQ)
  let stoppedRoundQ : ClassicalQPT := ClassicalQPT.ofProbComp
    (fun w => pure (encBoostState (decIn.decode w).2))
    ((ComputableInPolyTime.of_eq (f := encBoostState) (encOut := encBits)
      fun _ => encBits_apply _).comp hst).isPPTOn
  ClassicalQPT.condQPT (fun w => (decIn.decode w).2.2.2) hstopped stoppedRoundQ activeRoundQ

/-- Exact output distribution of `roundQPT`. -/
theorem eval_roundQPT (n i : ℕ) (st : BoostState) :
    S.roundQPT.eval (encPair encNI encBoostState ((n, i), st)) =
      (S.roundPMF n i st).map encBoostState := by
  dsimp only [roundQPT, roundPMF]
  have hdec := (decNI.pair decBoostState).decode_enc ((n, i), st)
  rw [ClassicalQPT.eval_condQPT]
  simp only [hdec]
  cases hstop : st.2.2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ClassicalQPT.eval_bindQPT]
    trans ((S.shiftTestPMF n i st).map fun b => [b]).bind fun shiftRaw =>
        ((if shiftRaw.headD false then S.stopTestPMF n i st else PMF.pure false).map
          fun b => [b]).bind fun stopRaw =>
          (if stopRaw.headD false then PMF.pure (st.1, (st.2.1, true))
           else
             let s' := st.2.1 + if shiftRaw.headD false then 1 else 0
             (S.learnPMF n i (st.1, (s', false))).map fun code => (st.1 ++ [code], (s', false))).map
            encBoostState
    · congr 1
      · rw [ClassicalQPT.eval_postProb, ClassicalQPT.eval_countTrueQPT]
        simp only [hdec, PMF.bind_map]
        trans (pmfCountTrue (S.shiftTrials n)
            ((ProbComp.eval (S.pair.sample n)).bind fun xb => S.approxMaskPMF n i st xb)).bind
            fun c => PMF.pure [decide (c * (32 * S.invRate n * S.D n) <
              S.shiftTrials n * (S.numerator n i * (32 * S.invRate n + 1)))]
        · congr 1
          · congr 1
            rw [ClassicalQPT.evalBit_eq, ClassicalQPT.eval_bindProb, PMF.map_bind]
            simp only [hdec, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
            congr 1; funext xb
            rw [← ClassicalQPT.evalBit_eq, S.evalBit_approxMaskQPT]
          · funext c
            simp only [Function.comp_apply, Decoder.unary.decode_enc, ProbComp.eval_pure]
        · rw [shiftTestPMF, pmfTestProbLT_eq, PMF.map_comp]; rfl
      · funext shiftRaw
        rw [ClassicalQPT.eval_bindQPT]
        have hdb1 := (Decoder.bits.pair Decoder.bits).decode_enc
          (encPair encNI encBoostState ((n, i), st), shiftRaw)
        congr 1
        · rw [ClassicalQPT.eval_condQPT]
          simp only [hdb1]
          cases hsr : shiftRaw.headD false
          · simp only [Bool.false_eq_true, ↓reduceIte, ClassicalQPT.eval_ofProbComp,
              ProbComp.eval_pure, PMF.pure_map]
          · simp only [↓reduceIte, ClassicalQPT.eval_postProb, ClassicalQPT.eval_countTrueQPT, hdb1,
              hdec, PMF.bind_map]
            trans (pmfCountTrue (S.stopTrials n)
                ((ProbComp.eval (S.pair.sample n)).bind fun xb =>
                  (S.evalVotesPMF n i st.1 xb.1).map fun votes =>
                    decide (listStrictMajority votes ≠ xb.2))).bind
                fun c => PMF.pure [decide (c * (32 * S.D n) <
                  S.stopTrials n * (13 * S.numerator n i))]
            · congr 1
              · congr 1
                rw [ClassicalQPT.evalBit_eq, ClassicalQPT.eval_bindProb, PMF.map_bind]
                simp only [hdb1, hdec, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
                  PMF.pure_bind]
                congr 1; funext xb
                rw [ClassicalQPT.eval_postProb, ClassicalQPT.eval_bindProb, ProbComp.eval_pure,
                  PMF.pure_bind]
                have hds := (decNI.pair (decBoostState.pair decSample)).decode_enc
                  ((n, i), (st, xb))
                simp only [hds, S.eval_evalVotesQPT, PMF.map_bind, ProbComp.eval_pure, PMF.pure_map]
                rfl
              · funext c
                simp only [Function.comp_apply, Decoder.unary.decode_enc, ProbComp.eval_pure]
            · rw [stopTestPMF, pmfTestProbLT_eq, PMF.map_comp]; rfl
        · funext stopRaw
          have hdb2 := (Decoder.bits.pair Decoder.bits).decode_enc
            (encPair encBits encBits (encPair encNI encBoostState ((n, i), st), shiftRaw), stopRaw)
          rw [ClassicalQPT.eval_condQPT]
          simp only [hdb2]
          cases stopRaw.headD false
          · simp only [Bool.false_eq_true, ↓reduceIte, ClassicalQPT.eval_postProb,
              ClassicalQPT.eval_bindProb, hdb2, hdb1, hdec, ProbComp.eval_pure, PMF.pure_bind]
            rw [S.eval_learnQPT, PMF.bind_map, PMF.map_comp]
            simp only [PMF.map]
            congr 1; funext code
            simp only [Function.comp_apply, decBoostCode.decode_enc]
          · simp only [↓reduceIte, ClassicalQPT.eval_ofProbComp, hdb2, hdb1, hdec,
              ProbComp.eval_pure, PMF.pure_map]
    · simp only [PMF.bind_map, PMF.map_bind]
      rfl
  · simp only [↓reduceIte, ClassicalQPT.eval_ofProbComp, hdec, ProbComp.eval_pure, PMF.pure_map]

/-- Exact `PMF` semantics of `clock n` rounds of boosting. -/
@[expose] noncomputable def trainPMF (n i : ℕ) : PMF BoostState :=
  bindIterate (S.clock n) (S.roundPMF n i) ([], (0, false))

/-- Uniform `ClassicalQPT` running `clock n` boosting rounds on `(n, i)`. -/
noncomputable def trainQPT : ClassicalQPT :=
  have hn := (ComputableInPolyTime.fst encUnary encUnary).comp decNI.computableInPolyTime
  have hbd : ∃ C D : ℕ, ∀ x : List Bool,
      2 * (S.clock (decNI.decode x).1 * (2 * S.codeLenBound (decNI.decode x).1 + 1)) + 1 +
        (2 * S.clock (decNI.decode x).1 + 2) ≤ C * (x.length + 1) ^ D := by
    have hcl := S.polyTime_clock.comp hn
    have hcb := S.polyTime_codeLenBound.comp hn
    have hpt1 := (ComputableInPolyTime.const 2).unary_mul'
      (hcl.unary_mul' (((ComputableInPolyTime.const 2).unary_mul' hcb).unary_add' (.const 1)))
    have hpt2 := ((ComputableInPolyTime.const 2).unary_mul' hcl).unary_add' (.const 2)
    have hpt := (hpt1.unary_add' (.const 1)).unary_add' hpt2
    obtain ⟨C, D, hCD⟩ := hpt.polyBounded_length.exists_le
    exact ⟨C, D, fun x => by simpa [encUnary_apply, List.length_replicate] using hCD x⟩
  let C := Classical.choose hbd
  let D := Classical.choose (Classical.choose_spec hbd)
  S.roundQPT.evalLoop
    (fun x => S.clock (decNI.decode x).1) (S.polyTime_clock.comp hn)
    (fun _ => (([] : List BoostCode), (0, false)))
    ((ComputableInPolyTime.const ([] : List BoostCode)).prod
      ((ComputableInPolyTime.const 0).prod (.const false)))
    (fun p : List Bool × BoostState =>
      pure (encPair encNI encBoostState (decNI.decode p.1, p.2), p.2))
    (((ComputableInPolyTime.of_eq (f := encPair encNI encBoostState) (encOut := encBits)
      fun _ => encBits_apply _).comp
        ((decNI.computableInPolyTime.comp (.fst encBits encBoostState)).prod
          (.snd encBits encBoostState))).prod (.snd encBits encBoostState)).isPPTOn
    (fun p : (List Bool × BoostState) × List Bool =>
      let st' := decBoostState.decode p.2
      let n := (decNI.decode p.1.1).1
      let okLen := decide (st'.1.length ≤ p.1.2.1.length + 1) &&
        decide (st'.2.1 ≤ p.1.2.2.1 + 1) &&
        decide ((encList encBoostCode st'.1).length ≤
          (p.1.2.1.length + 1) * (2 * S.codeLenBound n + 1))
      pure (if okLen then st' else p.1.2))
    (by
      have hp1 := ComputableInPolyTime.fst (encPair encBits encBoostState) encBits
      have hx := (ComputableInPolyTime.fst encBits encBoostState).comp hp1
      have hst := (ComputableInPolyTime.snd encBits encBoostState).comp hp1
      have hst' := decBoostState.computableInPolyTime.comp
        (ComputableInPolyTime.snd (encPair encBits encBoostState) encBits)
      have hc0 := (ComputableInPolyTime.length encBoostCode).comp
        ((ComputableInPolyTime.fst (encList encBoostCode) _).comp hst)
      have hc1 := (ComputableInPolyTime.length encBoostCode).comp
        ((ComputableInPolyTime.fst (encList encBoostCode) _).comp hst')
      have ht0 := (ComputableInPolyTime.fst encUnary encBool).comp
        ((ComputableInPolyTime.snd (encList encBoostCode) _).comp hst)
      have ht1 := (ComputableInPolyTime.fst encUnary encBool).comp
        ((ComputableInPolyTime.snd (encList encBoostCode) _).comp hst')
      have hlistLen := ComputableInPolyTime.length_bits.comp
        ((ComputableInPolyTime.of_eq (f := encList encBoostCode) (encOut := encBits)
          fun _ => encBits_apply _).comp
          ((ComputableInPolyTime.fst (encList encBoostCode) _).comp hst'))
      have hcap := (hc0.unary_add' (.const 1)).unary_mul'
        (((ComputableInPolyTime.const 2).unary_mul'
          ((S.polyTime_codeLenBound.comp hn).comp hx)).unary_add' (.const 1))
      have hb1 := hc1.unary_le' (hc0.unary_add' (.const 1))
      have hb2 := ht1.unary_le' (ht0.unary_add' (.const 1))
      have hb3 := hlistLen.unary_le' hcap
      have hok := ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp (hb1.prod hb2)).prod hb3)
      have hfin := hok.ite hst' hst
      exact (Eq.mp (congrArg (fun fn => ComputableInPolyTime fn
        (encPair (encPair encBits encBoostState) encBits) encBoostState)
        (funext fun _ => rfl)) hfin).isPPTOn)
    (fun p : List Bool × BoostState => encBoostState p.2)
    ((ComputableInPolyTime.of_eq (f := encBoostState) (encOut := encBits)
      fun _ => encBits_apply _).comp (ComputableInPolyTime.snd encBits encBoostState))
    (fun x r st => st.1.length ≤ r ∧ st.2.1 ≤ r ∧
      (encList encBoostCode st.1).length ≤ r * (2 * S.codeLenBound (decNI.decode x).1 + 1))
    (fun _ => ⟨le_rfl, le_rfl, by simp⟩)
    (fun x r st _ hinv _ _ hqa ans st' hst' => by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hqa hst'
      subst hst'; rw [hqa.2]
      split_ifs with hok
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        refine ⟨by omega, by omega, hok.2.trans (Nat.mul_le_mul_right _ (by omega))⟩
      · refine ⟨by omega, by omega, hinv.2.2.trans (Nat.mul_le_mul_right _ (by omega))⟩)
    C D (fun x r st hr hinv => by
      have hC := Classical.choose_spec (Classical.choose_spec hbd) x
      simp only [length_encPair, encUnary_apply, List.length_replicate,
        encBool_apply, List.length_singleton]
      have h1 : (encList encBoostCode st.1).length ≤
          S.clock (decNI.decode x).1 * (2 * S.codeLenBound (decNI.decode x).1 + 1) :=
        hinv.2.2.trans (Nat.mul_le_mul_right _ hr)
      dsimp only [C, D] at hC ⊢
      omega)

/-- Every state reachable in `r` steps of `roundPMF` has length `≤ r`, threshold `≤ r`, and every
stored code of encoded length `≤ codeLenBound n`. -/
theorem roundPMF_support_bounds (n i : ℕ) {st st' : BoostState}
    (hst' : st' ∈ (S.roundPMF n i st).support)
    (hcodes : ∀ c ∈ st.1, (encBoostCode c).length ≤ S.codeLenBound n) :
    st'.1.length ≤ st.1.length + 1 ∧ st'.2.1 ≤ st.2.1 + 1 ∧
      ∀ c ∈ st'.1, (encBoostCode c).length ≤ S.codeLenBound n := by
  rw [roundPMF] at hst'
  cases hs : st.2.2
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_bind_iff] at hst'
    obtain ⟨shift, -, stop, -, hst'⟩ := hst'
    cases hsp : stop
    · simp only [hsp, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hst'
      obtain ⟨code, hcode, rfl⟩ := hst'
      have hcl : (encBoostCode code).length ≤ S.codeLenBound n := by
        have hw : encBoostCode code ∈
            (S.learnQPT.eval (encPair encNI encBoostState
              ((n, i), (st.1, (st.2.1 + if shift then 1 else 0, false))))).support := by
          rw [S.eval_learnQPT, PMF.mem_support_map_iff]; exact ⟨code, hcode, rfl⟩
        simpa only [decBoostCode.decode_enc] using
          S.length_decBoostCode_of_mem_support_learnQPT n i _ hw
      refine ⟨by simp, by dsimp only; split_ifs <;> omega, fun c hc => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact hcodes c hc
      · exact hcl
    · simp only [hsp, ↓reduceIte, PMF.mem_support_pure_iff] at hst'
      subst hst'; dsimp only; exact ⟨by omega, by omega, hcodes⟩
  · simp only [hs, ↓reduceIte, PMF.mem_support_pure_iff] at hst'
    subst hst'; exact ⟨by omega, by omega, hcodes⟩

/-- Exact output distribution of `trainQPT`. -/
theorem eval_trainQPT (n i : ℕ) :
    S.trainQPT.eval (encNI (n, i)) = (S.trainPMF n i).map encBoostState := by
  dsimp only [trainQPT, trainPMF]
  rw [ClassicalQPT.eval_evalLoop]
  have hdec : decNI.decode (encNI (n, i)) = (n, i) := decNI.decode_enc _
  dsimp only
  simp only [hdec]
  let good (st : BoostState) : Prop := ∀ c ∈ st.1, (encBoostCode c).length ≤ S.codeLenBound n
  have hstep_good (st : BoostState) (hgood : good st) :
      ((ProbComp.eval (pure (encPair encNI encBoostState ((n, i), st), st))).bind
        fun qa => (S.roundQPT.eval qa.1).bind fun ans =>
          ProbComp.eval (pure (if (decide ((decBoostState.decode ans).1.length ≤
            qa.2.1.length + 1) &&
            decide ((decBoostState.decode ans).2.1 ≤ qa.2.2.1 + 1) &&
            decide ((encList encBoostCode (decBoostState.decode ans).1).length ≤
              (qa.2.1.length + 1) * (2 * S.codeLenBound n + 1)))
            then decBoostState.decode ans else qa.2))) =
      S.roundPMF n i st := by
    simp only [ProbComp.eval_pure, PMF.pure_bind, S.eval_roundQPT, PMF.bind_map]
    conv_rhs => rw [← PMF.bind_pure (S.roundPMF n i st)]
    refine pmf_bind_congr_support _ _ _ fun st' hst' => ?_
    dsimp only [Function.comp_apply]
    rw [decBoostState.decode_enc]
    obtain ⟨hl1, hl2, hgc⟩ := S.roundPMF_support_bounds n i hst' hgood
    have hlist : (encList encBoostCode st'.1).length ≤
        (st.1.length + 1) * (2 * S.codeLenBound n + 1) :=
      (length_encList_le_of_forall encBoostCode hgc).trans (Nat.mul_le_mul_right _ hl1)
    simp only [hl1, hl2, hlist, decide_true, Bool.and_self, ↓reduceIte]
  have hiter : ∀ k : ℕ,
      bindIterate k
        (fun st : BoostState =>
          (ProbComp.eval (pure (encPair encNI encBoostState ((n, i), st), st))).bind
            fun qa => (S.roundQPT.eval qa.1).bind fun ans =>
              ProbComp.eval (pure (if (decide ((decBoostState.decode ans).1.length ≤
                qa.2.1.length + 1) &&
                decide ((decBoostState.decode ans).2.1 ≤ qa.2.2.1 + 1) &&
                decide ((encList encBoostCode (decBoostState.decode ans).1).length ≤
                  (qa.2.1.length + 1) * (2 * S.codeLenBound n + 1)))
                then decBoostState.decode ans else qa.2)))
        ([], (0, false)) =
      bindIterate k (S.roundPMF n i) ([], (0, false)) ∧
      ∀ st ∈ (bindIterate k (S.roundPMF n i) ([], (0, false))).support, good st := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [bindIterate_zero], fun st hst => ?_⟩
      rw [bindIterate_zero, PMF.mem_support_pure_iff] at hst; subst hst
      intro c hc; simp at hc
    | succ k ih =>
      obtain ⟨heq, hsupp⟩ := ih
      constructor
      · rw [bindIterate_succ, bindIterate_succ, heq]
        exact pmf_bind_congr_support _ _ _ fun st hst => hstep_good st (hsupp st hst)
      · intro st' hst'
        rw [bindIterate_succ, PMF.mem_support_bind_iff] at hst'
        obtain ⟨st, hst, hstep'⟩ := hst'
        exact (S.roundPMF_support_bounds n i hstep' (hsupp st hst)).2.2
  rw [(hiter (S.clock n)).1]

/-! ### Stage 7: Final Slope Selection (`finishQPT`) and Complete Predictor (`predictQPT`) -/

/-- Exact `PMF` semantics of evaluating a trained `(st, slope)` model on observation `obs`. -/
@[expose] noncomputable def modelPredictPMF (n i : ℕ) (model : BoostState × ℕ) (obs : List Bool) :
    PMF Bool :=
  (S.evalVotesPMF n i model.1.1 obs).bind fun votes =>
    if model.1.2.2 then PMF.pure (listStrictMajority votes)
    else ProbComp.eval (clippedPredict (S.K n * S.invPrec n) (2 * model.2) votes)

/-- Exact `PMF` semantics of final slope selection `finishPMF`. -/
@[expose] noncomputable def finishPMF (n i : ℕ) (st : BoostState) : PMF (BoostState × ℕ) :=
  if st.2.2 then PMF.pure (st, 0)
  else
    (pmfSelectBest (S.invPrec n + 1) (S.slopeTrials n) fun slope =>
      (ProbComp.eval (S.pair.sample n)).bind fun xb =>
        (S.evalVotesPMF n i st.1 xb.1).bind fun votes =>
          (ProbComp.eval (clippedPredict (S.K n * S.invPrec n) (2 * slope) votes)).map
            fun b => b == xb.2).map fun best => (st, best)

/-- Exact `PMF` semantics of the complete boosting predictor on `((n, i), obs)`. -/
@[expose] noncomputable def boostPredictPMF (n i : ℕ) (obs : List Bool) : PMF Bool :=
  (S.trainPMF n i).bind fun st =>
    (S.finishPMF n i st).bind fun model => S.modelPredictPMF n i model obs

/-- Distribution expansion of `modelPredictPMF`. -/
theorem modelPredictPMF_eq (n i : ℕ) (model : BoostState × ℕ) (obs : List Bool) :
    S.modelPredictPMF n i model obs =
      (S.evalVotesPMF n i model.1.1 obs).bind fun votes =>
        if model.1.2.2 then PMF.pure (listStrictMajority votes)
        else ProbComp.eval (clippedPredict (S.K n * S.invPrec n) (2 * model.2) votes) := rfl

/-- Distribution expansion of `finishPMF`. -/
theorem finishPMF_eq (n i : ℕ) (st : BoostState) :
    S.finishPMF n i st =
      if st.2.2 then PMF.pure (st, 0)
      else
        (pmfSelectBest (S.invPrec n + 1) (S.slopeTrials n) fun slope =>
          (ProbComp.eval (S.pair.sample n)).bind fun xb =>
            (S.evalVotesPMF n i st.1 xb.1).bind fun votes =>
              (ProbComp.eval (clippedPredict (S.K n * S.invPrec n) (2 * slope) votes)).map
                fun b => b == xb.2).map fun best => (st, best) := rfl

/-- Distribution expansion of `boostPredictPMF`. -/
theorem boostPredictPMF_eq (n i : ℕ) (obs : List Bool) :
    S.boostPredictPMF n i obs =
      (S.trainPMF n i).bind fun st =>
        (S.finishPMF n i st).bind fun model => S.modelPredictPMF n i model obs := rfl

/-- Uniform `ClassicalQPT` selecting the final slope on `encPair encBits encBits (encNI (n, i),
encBoostState st)` and returning `encPair encBoostState encUnary (st, slope)`. -/
noncomputable def finishQPT : ClassicalQPT :=
  let decPairBB := Decoder.bits.pair Decoder.bits
  have hni := decNI.computableInPolyTime.comp
    ((ComputableInPolyTime.fst encBits encBits).comp decPairBB.computableInPolyTime)
  have hn := (ComputableInPolyTime.fst encUnary encUnary).comp hni
  have hst := decBoostState.computableInPolyTime.comp
    ((ComputableInPolyTime.snd encBits encBits).comp decPairBB.computableInPolyTime)
  have hstopped := (ComputableInPolyTime.snd encUnary encBool).comp
    ((ComputableInPolyTime.snd (encList encBoostCode) _).comp hst)
  -- Active branch: run `selectBestQPT` over `invPrec n + 1` slopes.
  let decTest := decPairBB.pair Decoder.unary
  let eEvalIn := encPair encNI (encPair (encList encBoostCode) encBits)
  let eMeta := encPair encUnary (encPair encUnary encBool)
  let decMeta := Decoder.unary.pair (Decoder.unary.pair Decoder.bool)
  let slopeTrialQ : ClassicalQPT :=
    ((S.evalVotesQPT.bindProb
      (fun z => pure (decPairBB.decode z).1)
      ((ComputableInPolyTime.fst encBits encBits).comp
        decPairBB.computableInPolyTime).isPPTOn).postProb
      (fun p => do
        let m := decMeta.decode (decPairBB.decode p.1).2
        let b ← clippedPredict (S.K m.1 * S.invPrec m.1) (2 * m.2.1) p.2
        pure [b == m.2.2])
      (by
        have hp1 := ComputableInPolyTime.fst encBits encBits
        have hp2 := ComputableInPolyTime.snd encBits encBits
        have hm := decMeta.computableInPolyTime.comp
          ((ComputableInPolyTime.snd encBits encBits).comp
            (decPairBB.computableInPolyTime.comp hp1))
        have hn' := (ComputableInPolyTime.fst encUnary (encPair encUnary encBool)).comp hm
        have hsr := (ComputableInPolyTime.snd encUnary (encPair encUnary encBool)).comp hm
        have hsl := (ComputableInPolyTime.fst encUnary encBool).comp hsr
        have htr := (ComputableInPolyTime.snd encUnary encBool).comp hsr
        have hcp := isPPTOn_clippedPredict
          ((S.polyTime_K.comp hn').unary_mul' (S.polyTime_invPrec.comp hn'))
          ((ComputableInPolyTime.const 2).unary_mul' hsl) hp2
        have hcmp := ComputableInPolyTime.beq
          (.snd (encPair encBits encBits) encBool)
          (htr.comp (.fst (encPair encBits encBits) encBool))
        have hsing := (ComputableInPolyTime.of_eq (f := fun b : Bool => [b]) (encIn := encBool)
          (encOut := encBits) fun b => by rw [encBits_apply, encBool_apply]).comp hcmp
        exact (hcp.bind_with
          (second := fun p b => pure [b == (decMeta.decode (decPairBB.decode p.1).2).2.2])
          (hsing.isPPTOn.congr fun _ => rfl)).congr fun p => by
            dsimp only [Function.comp_apply])).bindProb
      (fun u => do
        let (orig, slope) := decTest.decode u
        let (n, i) := decNI.decode orig.1
        let st := decBoostState.decode orig.2
        let xb ← S.pair.sample n
        pure (encPair encBits encBits (eEvalIn ((n, i), (st.1, xb.1)), eMeta (n, (slope, xb.2)))))
      (by
        have horig := (ComputableInPolyTime.fst (encPair encBits encBits) encUnary).comp
          decTest.computableInPolyTime
        have hsl := (ComputableInPolyTime.snd (encPair encBits encBits) encUnary).comp
          decTest.computableInPolyTime
        have hni' := decNI.computableInPolyTime.comp
          ((ComputableInPolyTime.fst encBits encBits).comp horig)
        have hn' := (ComputableInPolyTime.fst encUnary encUnary).comp hni'
        have hst' := decBoostState.computableInPolyTime.comp
          ((ComputableInPolyTime.snd encBits encBits).comp horig)
        have hcodes' := (ComputableInPolyTime.fst (encList encBoostCode) _).comp hst'
        have hsamp := S.pair.efficient.preprocess hn'
        have hp1 := ComputableInPolyTime.fst encBits encSample
        have hp2 := ComputableInPolyTime.snd encBits encSample
        have hobs := (ComputableInPolyTime.fst encBits encBool).comp hp2
        have htruth := (ComputableInPolyTime.snd encBits encBool).comp hp2
        have he1 := (ComputableInPolyTime.of_eq (f := eEvalIn) (encOut := encBits)
          fun _ => encBits_apply _).comp
          ((hni'.comp hp1).prod ((hcodes'.comp hp1).prod hobs))
        have he2 := (ComputableInPolyTime.of_eq (f := eMeta) (encOut := encBits)
          fun _ => encBits_apply _).comp
          ((hn'.comp hp1).prod ((hsl.comp hp1).prod htruth))
        exact hsamp.bind_with ((ComputableInPolyTime.of_eq (f := encPair encBits encBits)
          (encOut := encBits) fun _ => encBits_apply _).comp (he1.prod he2)).isPPTOn)
  let activeQ : ClassicalQPT :=
    (slopeTrialQ.selectBestQPT
      (fun w => S.invPrec (decNI.decode (decPairBB.decode w).1).1 + 1)
      (fun w => S.slopeTrials (decNI.decode (decPairBB.decode w).1).1)
      ((S.polyTime_invPrec.comp hn).unary_add' (.const 1))
      (S.polyTime_slopeTrials.comp hn)).postProb
      (fun p =>
        let st := decBoostState.decode (decPairBB.decode p.1).2
        let best := Decoder.unary.decode p.2
        pure (encPair encBoostState encUnary (st, best)))
      (by
        have hst' := hst.comp (ComputableInPolyTime.fst encBits encBits)
        have hb := Decoder.unary.computableInPolyTime.comp
          (ComputableInPolyTime.snd encBits encBits)
        exact ((ComputableInPolyTime.of_eq (f := encPair encBoostState encUnary)
          (encOut := encBits) fun _ => encBits_apply _).comp (hst'.prod hb)).isPPTOn)
  let stoppedQ : ClassicalQPT := ClassicalQPT.ofProbComp
    (fun w => pure (encPair encBoostState encUnary
      (decBoostState.decode (decPairBB.decode w).2, 0)))
    ((ComputableInPolyTime.of_eq (f := encPair encBoostState encUnary) (encOut := encBits)
      fun _ => encBits_apply _).comp (hst.prod (.const 0))).isPPTOn
  ClassicalQPT.condQPT (fun w => (decBoostState.decode (decPairBB.decode w).2).2.2)
    hstopped stoppedQ activeQ

/-- Exact output distribution of `finishQPT`. -/
theorem eval_finishQPT (n i : ℕ) (st : BoostState) :
    S.finishQPT.eval (encPair encBits encBits (encNI (n, i), encBoostState st)) =
      (S.finishPMF n i st).map (encPair encBoostState encUnary) := by
  dsimp only [finishQPT, finishPMF]
  have hdb := (Decoder.bits.pair Decoder.bits).decode_enc (encNI (n, i), encBoostState st)
  rw [ClassicalQPT.eval_condQPT]
  simp only [hdb, decBoostState.decode_enc]
  cases hstop : st.2.2
  · simp only [Bool.false_eq_true, ↓reduceIte, ClassicalQPT.eval_postProb,
      ClassicalQPT.eval_selectBestQPT, hdb, decNI.decode_enc, PMF.bind_map, PMF.map_comp]
    rw [PMF.map]
    congr 1
    · congr 1; funext slope
      rw [ClassicalQPT.evalBit_eq, ClassicalQPT.eval_bindProb, PMF.map_bind,
        encPair_left_comp (encPair encBits encBits) encUnary]
      have hdt := ((Decoder.bits.pair Decoder.bits).pair Decoder.unary).decode_enc
        ((encNI (n, i), encBoostState st), slope)
      simp only [hdt, decNI.decode_enc, decBoostState.decode_enc, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      congr 1; funext xb
      rw [ClassicalQPT.eval_postProb, ClassicalQPT.eval_bindProb, ProbComp.eval_pure, PMF.pure_bind]
      have hdb2 := (Decoder.bits.pair Decoder.bits).decode_enc
        (encPair encNI (encPair (encList encBoostCode) encBits) ((n, i), (st.1, xb.1)),
          encPair encUnary (encPair encUnary encBool) (n, (slope, xb.2)))
      have hdm := (Decoder.unary.pair (Decoder.unary.pair Decoder.bool)).decode_enc
        (n, (slope, xb.2))
      simp only [hdb2, hdm, S.eval_evalVotesQPT, PMF.map_bind]
      apply congrArg (PMF.bind (S.evalVotesPMF n i st.1 xb.1))
      funext votes
      rw [ProbComp.eval_bind, PMF.map_bind]
      simp only [ProbComp.eval_pure, PMF.map, PMF.pure_bind]
      rfl
    · funext best
      simp only [Function.comp_apply, decBoostState.decode_enc, Decoder.unary.decode_enc,
        ProbComp.eval_pure]
  · simp only [↓reduceIte, ClassicalQPT.eval_ofProbComp, hdb, decBoostState.decode_enc,
      ProbComp.eval_pure, PMF.pure_map]

/-- Complete uniform `ClassicalQPT` boosting predictor on `encPair encNI encBits ((n, i), obs)`. -/
noncomputable def predictQPT : ClassicalQPT :=
  let decIn := decNI.pair Decoder.bits
  have hni := (ComputableInPolyTime.fst encNI encBits).comp decIn.computableInPolyTime
  have hn := (ComputableInPolyTime.fst encUnary encUnary).comp hni
  have hobs := (ComputableInPolyTime.snd encNI encBits).comp decIn.computableInPolyTime
  -- Step 1: train + finish on `(n, i)`.
  let trainAndFinishQ : ClassicalQPT :=
    (S.trainQPT.bindQPT S.finishQPT).bindProb
      (fun w => pure (encNI (decIn.decode w).1))
      ((ComputableInPolyTime.of_eq (f := encNI) (encOut := encBits)
        fun _ => encBits_apply _).comp hni).isPPTOn
  -- Step 2: evaluate votes and predict from the trained `(st, slope)` model on `obs`.
  let decPairBB := Decoder.bits.pair Decoder.bits
  let decModel := decBoostState.pair Decoder.unary
  let evalModelQ : ClassicalQPT :=
    (S.evalVotesQPT.bindProb
      (fun u =>
        let (w, modelRaw) := decPairBB.decode u
        let ((n, i), obs) := decIn.decode w
        let ((codes, _, _), _) := decModel.decode modelRaw
        pure (encPair encNI (encPair (encList encBoostCode) encBits) ((n, i), (codes, obs))))
      (by
        have hw := (ComputableInPolyTime.fst encBits encBits).comp decPairBB.computableInPolyTime
        have hm := decModel.computableInPolyTime.comp
          ((ComputableInPolyTime.snd encBits encBits).comp decPairBB.computableInPolyTime)
        have hcodes := (ComputableInPolyTime.fst (encList encBoostCode) _).comp
          ((ComputableInPolyTime.fst encBoostState encUnary).comp hm)
        exact ((ComputableInPolyTime.of_eq
          (f := encPair encNI (encPair (encList encBoostCode) encBits)) (encOut := encBits)
          fun _ => encBits_apply _).comp
          ((hni.comp hw).prod (hcodes.prod (hobs.comp hw)))).isPPTOn)).postProb
      (fun p =>
        let (w, modelRaw) := decPairBB.decode p.1
        let n := (decIn.decode w).1.1
        let ((_, _, stopped), slope) := decModel.decode modelRaw
        if stopped then pure [listStrictMajority p.2]
        else do
          let b ← clippedPredict (S.K n * S.invPrec n) (2 * slope) p.2
          pure [b])
      (by
        have hp1 := ComputableInPolyTime.fst encBits encBits
        have hp2 := ComputableInPolyTime.snd encBits encBits
        have hwm := decPairBB.computableInPolyTime.comp hp1
        have hw := (ComputableInPolyTime.fst encBits encBits).comp hwm
        have hn' := hn.comp hw
        have hm := decModel.computableInPolyTime.comp
          ((ComputableInPolyTime.snd encBits encBits).comp hwm)
        have hst' := (ComputableInPolyTime.fst encBoostState encUnary).comp hm
        have hstopped := (ComputableInPolyTime.snd encUnary encBool).comp
          ((ComputableInPolyTime.snd (encList encBoostCode) _).comp hst')
        have hsl := (ComputableInPolyTime.snd encBoostState encUnary).comp hm
        have hyes : IsPPTOn (encPair encBits encBits) encBits
            (fun p : List Bool × List Bool => pure [listStrictMajority p.2]) :=
          ((ComputableInPolyTime.of_eq (f := fun b : Bool => [b]) (encIn := encBool)
            (encOut := encBits) fun b => by rw [encBits_apply, encBool_apply]).comp
            (ComputableInPolyTime.bitsStrictMajority.comp hp2)).isPPTOn
        have hno : IsPPTOn (encPair encBits encBits) encBits
            (fun p : List Bool × List Bool => do
              let (w, modelRaw) := decPairBB.decode p.1
              let n := (decIn.decode w).1.1
              let (_, slope) := decModel.decode modelRaw
              let b ← clippedPredict (S.K n * S.invPrec n) (2 * slope) p.2
              pure [b]) := by
          have hcp := isPPTOn_clippedPredict
            ((S.polyTime_K.comp hn').unary_mul' (S.polyTime_invPrec.comp hn'))
            ((ComputableInPolyTime.const 2).unary_mul' hsl) hp2
          exact (hcp.map (ComputableInPolyTime.of_eq (f := fun b : Bool => [b])
            (encIn := encBool) (encOut :=
              encBits) fun b => by rw [encBits_apply, encBool_apply])).congr
            fun _ => by simp [ProbComp.eval_map]
        exact (IsPPTOn.cond hstopped hyes hno).congr fun _ => by simp)
  trainAndFinishQ.bindQPT evalModelQ

/-- Exact bit output distribution of `predictQPT`. -/
theorem evalBit_predictQPT (n i : ℕ) (obs : List Bool) :
    S.predictQPT.evalBit (encPair encNI encBits ((n, i), obs)) = S.boostPredictPMF n i obs := by
  dsimp only [predictQPT, boostPredictPMF, modelPredictPMF]
  have hdec := (decNI.pair Decoder.bits).decode_enc ((n, i), obs)
  rw [ClassicalQPT.evalBit_eq, ClassicalQPT.eval_bindQPT, ClassicalQPT.eval_bindProb]
  simp only [hdec, ProbComp.eval_pure, PMF.pure_bind, ClassicalQPT.eval_bindQPT, S.eval_trainQPT,
    PMF.bind_map, PMF.bind_bind, PMF.map_bind]
  congr 1; funext st
  dsimp only [Function.comp_apply]
  rw [S.eval_finishQPT, PMF.bind_map]
  congr 1; funext model
  dsimp only [Function.comp_apply]
  rw [ClassicalQPT.eval_postProb, ClassicalQPT.eval_bindProb, ProbComp.eval_pure, PMF.pure_bind]
  have hdb := (Decoder.bits.pair Decoder.bits).decode_enc (encPair encNI encBits ((n, i), obs),
    encPair encBoostState encUnary model)
  have hdm := (decBoostState.pair Decoder.unary).decode_enc model
  simp only [hdb, hdec, hdm, S.eval_evalVotesQPT, PMF.map_bind]
  congr 1; funext votes
  cases hsp : model.1.2.2
  · simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map]
    exact PMF.bind_pure _
  · simp only [↓reduceIte, ProbComp.eval_pure, PMF.pure_map]
    rfl

end BoostSpec

end Papers.arxiv_2506_19542

