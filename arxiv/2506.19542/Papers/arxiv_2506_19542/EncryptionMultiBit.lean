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

public import Papers.arxiv_2506_19542.EncryptionReductions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Multi-Bit IND-CPA Security for QCCC SKE and QCCC PKE

This module establishes polynomial-length multi-bit IND-CPA security for `QCCCSKE` and `QCCCPKE`
by hybrid reduction to single-challenge adaptive IND-CPA security:

## Main results

* `QCCCSKE.indCpa_multiBit`: multi-bit encryption indistinguishability for `QCCCSKE`.
* `QCCCPKE.indCpa_multiBit`: multi-bit encryption indistinguishability for `QCCCPKE`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Matrix Turing.MultiTapeTM
open scoped NNReal ComplexOrder

/-! ### Multi-Bit IND-CPA Security for `QCCCSKE` and `QCCCPKE` -/

/-- Multi-bit IND-CPA security for `QCCCSKE`: bit-by-bit encryption of a uniform `K(λ)`-bit string
is computationally indistinguishable from `K(λ)` encryptions of `[false]`. -/
theorem QCCCSKE.indCpa_multiBit (S : QCCCSKE) (K : ℕ → ℕ)
    (hK_pt : ComputableInPolyTime K encUnary encUnary) (hK_ge : ∀ lam, 2 ≤ K lam)
    (A : ClassicalQPT) :
    Negligible fun lam =>
      Real.toNNReal
        |(((S.gen.eval (encUnary lam)).bind fun sk =>
            (BitString.uniformList (K lam)).bind fun m =>
              (encBitList S.enc sk m).bind fun cts =>
                A.evalBit (encPair encUnary (encPair encBits (encList encBits))
                  (lam, (m, cts)))) true).toReal -
         (((S.gen.eval (encUnary lam)).bind fun sk =>
            (BitString.uniformList (K lam)).bind fun m =>
              (encBitList S.enc sk (List.replicate (K lam) false)).bind fun cts =>
                A.evalBit (encPair encUnary (encPair encBits (encList encBits))
                  (lam, (m, cts)))) true).toReal| := by
  let encSt := encPair encUnary (encPair encUnary (encPair encBits (encList encBits)))
  let decSt := Decoder.pair Decoder.unary
    (Decoder.pair Decoder.unary (Decoder.pair Decoder.bits (Decoder.list Decoder.bits)))
  let queryProg (x : List Bool) : ProbComp (List Bool) :=
    if x.all id then
      let lam := x.length
      do
        let j? ← ProbComp.sampleUniformInterval (K lam) (lam + 2)
        let j := j?.getD 0
        let m ← BitString.sampleList (K lam)
        let b := if 0 < j then false else m.getD 1 false
        pure (encPair encBits encBits ([b], encSt (lam, (j, (m, [])))))
    else
      let ctPrev := unframe x
      let (lam, (j, (m, ctsPrev))) := decSt.decode (dropFrame x)
      let cts := ctsPrev ++ [ctPrev]
      let r := cts.length
      let idx := if r < j then r else r + 1
      let b := if idx < j then false else m.getD idx false
      pure (encPair encBits encBits ([b], encSt (lam, (j, (m, cts)))))
  have hquery_ppt : IsPPTOn encBits encBits queryProg := by
    have hall : ComputableInPolyTime (fun x : List Bool => x.all id) encBits encBool :=
      ComputableInPolyTime.bitsAllWithInput (ComputableInPolyTime.id' (encIn := encBits))
        (ComputableInPolyTime.snd encBits encBool)
    have hlam := ComputableInPolyTime.length_bits
    have hKlam := hK_pt.comp hlam
    have htrue : IsPPTOn encBits encBits (fun x : List Bool =>
        let lam := x.length
        do
          let j? ← ProbComp.sampleUniformInterval (K lam) (lam + 2)
          let j := j?.getD 0
          let m ← BitString.sampleList (K lam)
          let b := if 0 < j then false else m.getD 1 false
          pure (encPair encBits encBits ([b], encSt (lam, (j, (m, [])))))) := by
      have hsampJ : IsPPTOn encBits (encOption encUnary)
          (fun x => ProbComp.sampleUniformInterval (K x.length) (x.length + 2)) :=
        isPPTOn_sampleUniformInterval hKlam (hlam.unary_add' (.const 2))
      have hcont1 : IsPPTOn (encPair encBits (encOption encUnary)) encBits
          (fun p : List Bool × Option ℕ => do
            let m ← BitString.sampleList (K p.1.length)
            let j := p.2.getD 0
            let b := if 0 < j then false else m.getD 1 false
            pure (encPair encBits encBits ([b], encSt (p.1.length, (j, (m, [])))))) := by
        have hp1 := ComputableInPolyTime.fst encBits (encOption encUnary)
        have hp2 := ComputableInPolyTime.snd encBits (encOption encUnary)
        have hsampM := (hKlam.comp hp1).sampleList
        have hfin : ComputableInPolyTime
            (fun q : (List Bool × Option ℕ) × List Bool =>
              let j := q.1.2.getD 0
              let b := if 0 < j then false else q.2.getD 1 false
              encPair encBits encBits ([b], encSt (q.1.1.length, (j, (q.2, [])))))
            (encPair (encPair encBits (encOption encUnary)) encBits) encBits := by
          have hq1 := ComputableInPolyTime.fst (encPair encBits (encOption encUnary)) encBits
          have hm := ComputableInPolyTime.snd (encPair encBits (encOption encUnary)) encBits
          have hlam' := hlam.comp (hp1.comp hq1)
          have hj : ComputableInPolyTime
              (fun q : (List Bool × Option ℕ) × List Bool => q.1.2.getD 0)
              (encPair (encPair encBits (encOption encUnary)) encBits) encUnary :=
            (ComputableInPolyTime.optionGetD encUnary).comp ((hp2.comp hq1).prod (.const 0))
          have hlt0 : ComputableInPolyTime
              (fun q : (List Bool × Option ℕ) × List Bool => decide (0 < q.1.2.getD 0))
              (encPair (encPair encBits (encOption encUnary)) encBits) encBool :=
            ComputableInPolyTime.of_enc_eq
              (ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 0).prod hj))
              fun _ => by simp
          have hm1 := ComputableInPolyTime.bitsGetDWithInput hm (.const 1) false
          have hb : ComputableInPolyTime
              (fun q : (List Bool × Option ℕ) × List Bool =>
                if 0 < q.1.2.getD 0 then false else q.2.getD 1 false)
              (encPair (encPair encBits (encOption encUnary)) encBits) encBool :=
            ComputableInPolyTime.of_enc_eq
              (ComputableInPolyTime.ite' hlt0 (.const false) hm1) fun q => by
                by_cases h : 0 < q.1.2.getD 0 <;> simp [h]
          have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by fun_prop
          have hst := ComputableInPolyTime.encoding_comp
            (hlam'.prod (hj.prod (hm.prod
              (ComputableInPolyTime.const (encOut := encList encBits) ([] : List (List Bool))))))
          exact ComputableInPolyTime.encoding_comp ((hsing.comp hb).prod hst)
        exact hsampM.bind_with hfin.isPPTOn
      exact hsampJ.bind_with hcont1
    have hfalse_pt : ComputableInPolyTime
        (fun x : List Bool =>
          let ctPrev := unframe x
          let (lam, (j, (m, ctsPrev))) := decSt.decode (dropFrame x)
          let cts := ctsPrev ++ [ctPrev]
          let r := cts.length
          let idx := if r < j then r else r + 1
          let b := if idx < j then false else m.getD idx false
          encPair encBits encBits ([b], encSt (lam, (j, (m, cts)))))
        encBits encBits := by
      have hctPrev := ComputableInPolyTime.unframe
      have hst := decSt.computableInPolyTime.comp ComputableInPolyTime.dropFrame
      have hlam' := (ComputableInPolyTime.fst encUnary _).comp hst
      have hrest1 := (ComputableInPolyTime.snd encUnary _).comp hst
      have hj := (ComputableInPolyTime.fst encUnary _).comp hrest1
      have hrest2 := (ComputableInPolyTime.snd encUnary _).comp hrest1
      have hm := (ComputableInPolyTime.fst encBits (encList encBits)).comp hrest2
      have hctsPrev := (ComputableInPolyTime.snd encBits (encList encBits)).comp hrest2
      have hsingL : ComputableInPolyTime (fun w : List Bool => [w]) encBits (encList encBits) :=
        (ComputableInPolyTime.cons encBits).comp
          ((ComputableInPolyTime.id' (encIn := encBits)).prod (.const []))
      have hcts := (ComputableInPolyTime.listAppend encBits).comp
        (hctsPrev.prod (hsingL.comp hctPrev))
      have hr := list_length_polyTime.comp hcts
      have hlt_rj : ComputableInPolyTime
          (fun x : List Bool =>
            decide (((decSt.decode (dropFrame x)).2.2.2 ++ [unframe x]).length <
              (decSt.decode (dropFrame x)).2.1))
          encBits encBool :=
        ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.unary_lt.comp (hr.prod hj))
          fun _ => by simp
      have hidx : ComputableInPolyTime
          (fun x : List Bool =>
            let cts := (decSt.decode (dropFrame x)).2.2.2 ++ [unframe x]
            let j := (decSt.decode (dropFrame x)).2.1
            if cts.length < j then cts.length else cts.length + 1)
          encBits encUnary :=
        ComputableInPolyTime.of_enc_eq
          (ComputableInPolyTime.ite' hlt_rj hr (hr.unary_add' (.const 1))) fun x => by
            simp
      have hlt_ij : ComputableInPolyTime
          (fun x : List Bool =>
            let cts := (decSt.decode (dropFrame x)).2.2.2 ++ [unframe x]
            let j := (decSt.decode (dropFrame x)).2.1
            let idx := if cts.length < j then cts.length else cts.length + 1
            decide (idx < j))
          encBits encBool :=
        ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.unary_lt.comp (hidx.prod hj))
          fun _ => by simp
      have hmi := ComputableInPolyTime.bitsGetDWithInput hm hidx false
      have hb : ComputableInPolyTime
          (fun x : List Bool =>
            let cts := (decSt.decode (dropFrame x)).2.2.2 ++ [unframe x]
            let j := (decSt.decode (dropFrame x)).2.1
            let idx := if cts.length < j then cts.length else cts.length + 1
            if idx < j then false else (decSt.decode (dropFrame x)).2.2.1.getD idx false)
          encBits encBool :=
        ComputableInPolyTime.of_enc_eq
          (ComputableInPolyTime.ite' hlt_ij (.const false) hmi) fun x => by
            simp
      have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by fun_prop
      have hstOut := ComputableInPolyTime.encoding_comp (hlam'.prod (hj.prod (hm.prod hcts)))
      exact ComputableInPolyTime.encoding_comp ((hsing.comp hb).prod hstOut)
    exact IsPPTOn.cond hall htrue hfalse_pt.isPPTOn
  let chooseFn (x : List Bool) : List Bool :=
    let ctLast := unframe x
    let (lam, (j, (m, ctsPrev))) := decSt.decode (dropFrame x)
    let cts := ctsPrev ++ [ctLast]
    encPair encBits (encPair encBits encBits)
      ([m.getD j false], ([false], encSt (lam, (j, (m, cts)))))
  have hchoose_pt : ComputableInPolyTime chooseFn encBits encBits := by
    have hctLast := ComputableInPolyTime.unframe
    have hst := decSt.computableInPolyTime.comp ComputableInPolyTime.dropFrame
    have hlam' := (ComputableInPolyTime.fst encUnary _).comp hst
    have hrest1 := (ComputableInPolyTime.snd encUnary _).comp hst
    have hj := (ComputableInPolyTime.fst encUnary _).comp hrest1
    have hrest2 := (ComputableInPolyTime.snd encUnary _).comp hrest1
    have hm := (ComputableInPolyTime.fst encBits (encList encBits)).comp hrest2
    have hctsPrev := (ComputableInPolyTime.snd encBits (encList encBits)).comp hrest2
    have hsingL : ComputableInPolyTime (fun w : List Bool => [w]) encBits (encList encBits) :=
      (ComputableInPolyTime.cons encBits).comp
        ((ComputableInPolyTime.id' (encIn := encBits)).prod (.const []))
    have hcts := (ComputableInPolyTime.listAppend encBits).comp
      (hctsPrev.prod (hsingL.comp hctLast))
    have hmj := ComputableInPolyTime.bitsGetDWithInput hm hj false
    have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by fun_prop
    have hstOut := ComputableInPolyTime.encoding_comp (hlam'.prod (hj.prod (hm.prod hcts)))
    exact ComputableInPolyTime.encoding_comp
      ((hsing.comp hmj).prod (ComputableInPolyTime.encoding_comp
        ((ComputableInPolyTime.const (encOut := encBits) [false]).prod hstOut)))
  let finishMap (x : List Bool) : List Bool :=
    let ctStar := unframe x
    let (lam, (j, (m, cts))) := decSt.decode (dropFrame x)
    let fullCts := (cts.take j ++ [ctStar]) ++ cts.drop j
    encPair encUnary (encPair encBits (encList encBits)) (lam, (m, fullCts))
  have hfinish_pt : ComputableInPolyTime finishMap encBits encBits := by
    have hctStar := ComputableInPolyTime.unframe
    have hst := decSt.computableInPolyTime.comp ComputableInPolyTime.dropFrame
    have hlam' := (ComputableInPolyTime.fst encUnary _).comp hst
    have hrest1 := (ComputableInPolyTime.snd encUnary _).comp hst
    have hj := (ComputableInPolyTime.fst encUnary _).comp hrest1
    have hrest2 := (ComputableInPolyTime.snd encUnary _).comp hrest1
    have hm := (ComputableInPolyTime.fst encBits (encList encBits)).comp hrest2
    have hcts := (ComputableInPolyTime.snd encBits (encList encBits)).comp hrest2
    have htake := ComputableInPolyTime.listTakeWithInput hcts hj
    have hdrop := ComputableInPolyTime.listDropWithInput hcts hj
    have hsingL : ComputableInPolyTime (fun w : List Bool => [w]) encBits (encList encBits) :=
      (ComputableInPolyTime.cons encBits).comp
        ((ComputableInPolyTime.id' (encIn := encBits)).prod (.const []))
    have hfull := (ComputableInPolyTime.listAppend encBits).comp
      (((ComputableInPolyTime.listAppend encBits).comp (htake.prod (hsingL.comp hctStar))).prod
        hdrop)
    exact ComputableInPolyTime.encoding_comp (hlam'.prod (hm.prod hfull))
  let B : QSKEIndCpaAdversary :=
    { q₁ := fun lam => K lam - 1
      q₂ := fun _ => 0
      polyTime_q₁ := hK_pt.unary_sub' (.const 1)
      polyTime_q₂ := ComputableInPolyTime.const 0
      queryStep := QuantumChannelQPT.ofProbComp queryProg hquery_ppt
      chooseChallenge := QuantumChannelQPT.ofProbComp (fun x => pure (chooseFn x))
        hchoose_pt.isPPTOn
      finish := QuantumInputQPT.ofClassicalQPT (A.preprocess finishMap hfinish_pt) }
  let H (lam r : ℕ) : ℝ :=
    (((S.gen.eval (encUnary lam)).bind fun sk =>
      (BitString.uniformList (K lam)).bind fun m =>
        (encBitList S.enc sk (List.replicate r false ++ m.drop r)).bind fun cts =>
          A.evalBit (encPair encUnary (encPair encBits (encList encBits))
            (lam, (m, cts)))) true).toReal
  have hH0 (lam : ℕ) :
      H lam 0 = (((S.gen.eval (encUnary lam)).bind fun sk =>
        (BitString.uniformList (K lam)).bind fun m =>
          (encBitList S.enc sk m).bind fun cts =>
            A.evalBit (encPair encUnary (encPair encBits (encList encBits))
              (lam, (m, cts)))) true).toReal := by
    simp [H]
  have hHK (lam : ℕ) :
      H lam (K lam) = (((S.gen.eval (encUnary lam)).bind fun sk =>
        (BitString.uniformList (K lam)).bind fun m =>
          (encBitList S.enc sk (List.replicate (K lam) false)).bind fun cts =>
            A.evalBit (encPair encUnary (encPair encBits (encList encBits))
              (lam, (m, cts)))) true).toReal := by
    dsimp only [H]
    congr 2; congr 1; funext sk
    refine pmf_bind_congr_support _ _ _ fun m hm => ?_
    have hmlen : m.length = K lam := by
      rw [BitString.uniformList, PMF.mem_support_map_iff] at hm
      obtain ⟨v, -, rfl⟩ := hm; simp
    simp [List.drop_of_length_le hmlen.le]
  let F (lam : ℕ) (b : Bool) (j : ℕ) : PMF Bool :=
    (S.gen.eval (encUnary lam)).bind fun sk =>
      (BitString.uniformList (K lam)).bind fun m =>
        (encBitList S.enc sk (List.replicate j false ++
            (if b then false else m.getD j false) :: m.drop (j + 1))).bind fun cts =>
          A.evalBit (encPair encUnary (encPair encBits (encList encBits)) (lam, (m, cts)))
  have hgame (lam : ℕ) (b : Bool) :
      S.indCpaGame B lam b =
        (ProbComp.eval (ProbComp.sampleUniformInterval (K lam) (lam + 2))).bind fun j? =>
          F lam b (j?.getD 0) := by
    have hK2 : 2 ≤ K lam := hK_ge lam
    set q1 := K lam - 1
    have hiter_after (sk : List Bool) (j : ℕ) (hj : j < K lam) (m : List Bool)
        (hm : m.length = K lam) (ct0 : List Bool) :
        ∀ t (ht : t ≤ q1 - 1),
          bindIterate t (S.oracleStep B.queryStep sk)
            (encPair encBits encBits (ct0, encSt (lam, (j, (m, [])))), ⟨0, QuantumState.zero 0⟩) =
          (encBitList S.enc sk ((List.replicate j false ++ m.drop (j + 1)).drop 1 |>.take t)).map
            fun rest =>
              let all := ct0 :: rest
              (encPair encBits encBits (all.getLast (List.cons_ne_nil _ _),
                encSt (lam, (j, (m, all.dropLast)))), ⟨0, QuantumState.zero 0⟩) := by
      intro t
      induction t with
      | zero =>
        intro _
        simp [bindIterate_zero, encBitList_nil]
      | succ t ih =>
        intro ht
        rw [bindIterate_succ, ih (by omega), PMF.bind_map]
        set plain := List.replicate j false ++ m.drop (j + 1)
        have hplain_len : plain.length = q1 := by
          simp only [plain, List.length_append, List.length_replicate, List.length_drop, hm]
          omega
        have htake_succ : (plain.drop 1).take (t + 1) =
            (plain.drop 1).take t ++ [plain[t + 1]'(by omega)] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hplain_len]; omega)]
          simp
        rw [htake_succ, encBitList_append, PMF.map_bind]
        refine pmf_bind_congr_support _ _ _ fun rest hrest => ?_
        have hlen_rest : rest.length = t := by
          have h1 := length_of_mem_support_encBitList S.enc sk _ rest hrest
          rw [List.length_take_of_le (by simp [hplain_len]; omega)] at h1
          exact h1
        dsimp only [Function.comp_apply, QCCCSKEScheme.oracleStep_eq, B]
        have hstep_eval :
            ((QuantumChannelQPT.ofProbComp queryProg hquery_ppt).eval
              (encPair encBits encBits ((ct0 :: rest).getLast (List.cons_ne_nil _ _),
                encSt (lam, (j, (m, (ct0 :: rest).dropLast)))))
              (QuantumState.zero 0)).bind (fun x =>
                (S.enc.eval (encPair encBits encBits (sk, unframe x.1))).map fun ct =>
                  (encPair encBits encBits (ct, dropFrame x.1), (⟨_,
                    x.2⟩ : (n : ℕ) × QuantumState n))) =
            (ProbComp.eval (queryProg (encPair encBits encBits
              ((ct0 :: rest).getLast (List.cons_ne_nil _ _),
                encSt (lam, (j, (m, (ct0 :: rest).dropLast))))))).bind (fun out =>
                (S.enc.eval (encPair encBits encBits (sk, unframe out))).map fun ct =>
                  (encPair encBits encBits (ct, dropFrame out),
                    (⟨0, QuantumState.zero 0⟩ : (n : ℕ) × QuantumState n))) := by
          have h := congrArg (fun μ => μ.bind fun p : List Bool × (n : ℕ) × QuantumState n =>
              (S.enc.eval (encPair encBits encBits (sk, unframe p.1))).map fun ct =>
                (encPair encBits encBits (ct, dropFrame p.1), p.2))
            (QuantumChannelQPT.eval_ofProbComp_sigma queryProg hquery_ppt
              (encPair encBits encBits ((ct0 :: rest).getLast (List.cons_ne_nil _ _),
                encSt (lam, (j, (m, (ct0 :: rest).dropLast)))))
              (QuantumState.zero 0))
          simpa only [PMF.bind_map, Function.comp_def] using h
        rw [hstep_eval]
        dsimp only [queryProg]
        rw [all_id_encPair, ite_eq_right Bool.false_ne_true, ProbComp.eval_pure, PMF.pure_bind]
        simp only [unframe_encPair_encBits, dropFrame_encPair_encBits, encSt, decSt.decode_enc]
        have hall_re : (ct0 :: rest).dropLast ++ [(ct0 :: rest).getLast (List.cons_ne_nil _ _)] =
            ct0 :: rest := List.dropLast_append_getLast (List.cons_ne_nil _ _)
        rw [hall_re]
        have hlen_all : (ct0 :: rest).length = t + 1 := by simp [hlen_rest]
        rw [hlen_all]
        have hbit_eq :
            (if (if t + 1 < j then t + 1 else t + 1 + 1) < j then false
              else m.getD (if t + 1 < j then t + 1 else t + 1 + 1) false) =
            plain[t + 1]'(by omega) := by
          by_cases hlt : t + 1 < j
          · simp [plain, hlt, List.getElem_append_left]
          · simp only [hlt, ↓reduceIte, show ¬ (t + 1 + 1 < j) by omega]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
            rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_replicate, List.getElem_drop]
            congr 1; omega
        rw [hbit_eq]
        simp only [encBitList_cons, encBitList_nil, PMF.map_bind, pmf_map_pure]
        congr 1; funext ctNew
        have hlast : (ct0 :: (rest ++ [ctNew])).getLast (List.cons_ne_nil _ _) = ctNew := by
          change ((ct0 :: rest) ++ [ctNew]).getLast _ = ctNew
          exact List.getLast_append_singleton (ct0 :: rest)
        have hdrop : (ct0 :: (rest ++ [ctNew])).dropLast = ct0 :: rest := by
          change ((ct0 :: rest) ++ [ctNew]).dropLast = ct0 :: rest
          exact List.dropLast_concat
        simp [hlast, hdrop]
    have hbindIter_succ_left : ∀ (t : ℕ) (f : (List Bool × (q : ℕ) × QuantumState q) →
        PMF (List Bool × (q : ℕ) × QuantumState q)) a,
        bindIterate (t + 1) f a = (f a).bind (bindIterate t f) := by
      intro t f; induction t with
      | zero =>
        intro a
        rw [bindIterate_succ, bindIterate_zero, PMF.pure_bind,
          show bindIterate 0 f = PMF.pure from funext (bindIterate_zero f), PMF.bind_pure]
      | succ t ih =>
        intro a
        rw [bindIterate_succ, ih a, PMF.bind_bind]
        rfl
    dsimp only [QCCCSKEScheme.indCpaGame_eq, B, F]
    rw [PMF.bind_comm]
    refine pmf_bind_congr_support _ _ _ fun sk _ => ?_
    have hq1_eq : K lam - 1 = (q1 - 1) + 1 := by omega
    rw [hq1_eq, hbindIter_succ_left]
    dsimp only [QCCCSKEScheme.oracleStep_eq]
    have hstep0 :
        ((QuantumChannelQPT.ofProbComp queryProg hquery_ppt).eval (encUnary lam)
          (QuantumState.zero 0)).bind (fun x =>
            (S.enc.eval (encPair encBits encBits (sk, unframe x.1))).map fun ct =>
              (encPair encBits encBits (ct, dropFrame x.1), (⟨_,
                x.2⟩ : (n : ℕ) × QuantumState n))) =
        (ProbComp.eval (queryProg (encUnary lam))).bind (fun out =>
            (S.enc.eval (encPair encBits encBits (sk, unframe out))).map fun ct =>
              (encPair encBits encBits (ct, dropFrame out),
                (⟨0, QuantumState.zero 0⟩ : (n : ℕ) × QuantumState n))) := by
      have h := congrArg (fun μ => μ.bind fun p : List Bool × (n : ℕ) × QuantumState n =>
          (S.enc.eval (encPair encBits encBits (sk, unframe p.1))).map fun ct =>
            (encPair encBits encBits (ct, dropFrame p.1), p.2))
        (QuantumChannelQPT.eval_ofProbComp_sigma queryProg hquery_ppt (encUnary lam)
          (QuantumState.zero 0))
      simpa only [PMF.bind_map, Function.comp_def] using h
    rw [hstep0]
    dsimp only [queryProg]
    rw [all_id_encUnary, ite_eq_left rfl, encUnary_apply, List.length_replicate,
      ProbComp.eval_bind]
    simp only [PMF.bind_bind]
    refine pmf_bind_congr_support _ _ _ fun j? hj? => ?_
    have hj_lt : j?.getD 0 < K lam := by
      cases j? with
      | none => simp; omega
      | some j =>
        simp only [Option.getD_some]
        by_contra hge
        have : NeZero (K lam) := ⟨by omega⟩
        have h0 := ProbComp.eval_sampleUniformInterval_some_eq (K lam) (lam + 2) j
        have hν0 : ((PMF.uniformOfFintype (Fin (K lam))).map Fin.val) j = 0 := by
          rw [PMF.map_apply, tsum_eq_zero_iff]; intro i; rw [ite_eq_right]; intro h; omega
        rw [hν0, mul_zero] at h0
        exact (PMF.mem_support_iff _ _).mp hj? h0
    rw [ProbComp.eval_bind, BitString.eval_sampleList]
    simp only [PMF.bind_bind]
    refine pmf_bind_congr_support _ _ _ fun m hm => ?_
    have hmlen : m.length = K lam := by
      rw [BitString.uniformList, PMF.mem_support_map_iff] at hm
      obtain ⟨v, -, rfl⟩ := hm; simp
    rw [ProbComp.eval_pure, PMF.pure_bind,
      unframe_encPair_encBits, dropFrame_encPair_encBits, PMF.bind_map]
    set j := j?.getD 0
    set plain := List.replicate j false ++ m.drop (j + 1)
    have hplain_len : plain.length = q1 := by
      simp only [plain, List.length_append, List.length_replicate, List.length_drop, hmlen]
      omega
    have hb0_eq : (if 0 < j then false else m.getD 1 false) = plain[0]'(by omega) := by
      by_cases h0 : 0 < j
      · simp [plain, h0, List.getElem_append_left]
      · have hj0 : j = 0 := by omega
        rw [hj0]
        simp [plain, hj0, List.getD_eq_getElem?_getD, show 1 < m.length by omega]
    have hplain_cons : plain = plain[0]'(by omega) :: (plain.drop 1).take (q1 - 1) := by
      rw [List.take_of_length_le (by simp [hplain_len]), List.cons_getElem_drop_succ]
      simp
    rw [hb0_eq]
    conv_rhs =>
      rw [encBitList_insert S.enc sk (List.replicate j false) (m.drop (j + 1))
        (if b then false else m.getD j false)]
    change _ = ((encBitList S.enc sk plain).bind fun cts =>
      (S.enc.eval (encPair encBits encBits (sk, [if b then false else m.getD j false]))).map
        fun ctStar => cts.take (List.replicate j false).length ++ [ctStar] ++
          cts.drop (List.replicate j false).length).bind _
    conv_rhs => rw [hplain_cons, encBitList_cons]
    rw [PMF.bind_bind, PMF.bind_bind]
    congr 1; funext ct0
    dsimp only [Function.comp_apply]
    have hiter0 := hiter_after sk j hj_lt m hmlen ct0 (q1 - 1) le_rfl
    dsimp only [B, queryProg] at hiter0
    rw [hiter0, PMF.bind_map, PMF.bind_map]
    congr 1; funext rest
    dsimp only [Function.comp_apply]
    have hch_eval := congrArg
      (fun μ => μ.bind fun p : List Bool × (n : ℕ) × QuantumState n =>
        let m₀ := unframe p.1
        let rest' := dropFrame p.1
        let m₁ := unframe rest'
        let cls' := dropFrame rest'
        if m₀.length = m₁.length then
          (S.enc.eval (encPair encBits encBits (sk, if b then m₁ else m₀))).bind fun ctStar =>
            (bindIterate 0 (S.oracleStep (QuantumChannelQPT.ofProbComp queryProg hquery_ppt) sk)
              (encPair encBits encBits (ctStar, cls'), p.2)).bind fun st2 =>
                (QuantumInputQPT.ofClassicalQPT (A.preprocess finishMap hfinish_pt)).evalBit
                  st2.1 st2.2.2
        else PMF.pure false)
      (QuantumChannelQPT.eval_ofProbComp_sigma (fun x => pure (chooseFn x)) hchoose_pt.isPPTOn
        (encPair encBits encBits ((ct0 :: rest).getLast (List.cons_ne_nil _ _),
          encSt (lam, (j, (m, (ct0 :: rest).dropLast)))))
        (QuantumState.zero 0))
    simp only [PMF.bind_map, ProbComp.eval_pure, PMF.pure_bind, Function.comp_def] at hch_eval
    dsimp only [queryProg] at hch_eval
    have hch_val : chooseFn (encPair encBits encBits ((ct0 :: rest).getLast (List.cons_ne_nil _ _),
        encSt (lam, (j, (m, (ct0 :: rest).dropLast))))) =
      encPair encBits (encPair encBits encBits)
        ([m.getD j false], ([false], encSt (lam, (j, (m, ct0 :: rest))))) := by
      dsimp only [chooseFn]
      simp only [unframe_encPair_encBits, dropFrame_encPair_encBits, encSt, decSt.decode_enc,
        List.dropLast_append_getLast (List.cons_ne_nil _ _)]
    rw [hch_eval, hch_val]
    simp only [unframe_encPair_encBits, dropFrame_encPair,
      List.length_singleton, ↓reduceIte, bindIterate_zero, PMF.pure_bind,
      QuantumInputQPT.evalBit_ofClassicalQPT_zero, ClassicalQPT.evalBit_eq,
      ClassicalQPT.eval_preprocess]
    have hbm : (if b then [false] else [m.getD j false]) =
        [if b then false else m.getD j false] := by cases b <;> rfl
    rw [hbm, PMF.bind_map]
    congr 1; funext ctStar
    dsimp only [finishMap]
    simp only [unframe_encPair_encBits, dropFrame_encPair_encBits, encBits_apply, encSt,
      decSt.decode_enc, List.length_replicate, Function.comp_apply]
  have hF_false (lam : ℕ) (i : Fin (K lam)) : (F lam false i.val true).toReal = H lam i.val := by
    dsimp only [F, H]
    congr 2; congr 1; funext sk
    refine pmf_bind_congr_support _ _ _ fun m hm => ?_
    have hmlen : m.length = K lam := by
      rw [BitString.uniformList, PMF.mem_support_map_iff] at hm
      obtain ⟨v, -, rfl⟩ := hm; simp
    have hdrop : m.getD i.val false :: m.drop (i.val + 1) = m.drop i.val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.cons_getElem_drop_succ]
    rw [ite_eq_right Bool.false_ne_true, hdrop]
  have hF_true (lam : ℕ) (i : Fin (K lam)) :
      (F lam true i.val true).toReal = H lam (i.val + 1) := by
    dsimp only [F, H]
    congr 2; congr 1; funext sk
    congr 1; funext m
    have hrep : List.replicate i.val false ++ false :: m.drop (i.val + 1) =
        List.replicate (i.val + 1) false ++ m.drop (i.val + 1) := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    simp [hrep]
  have hB_res : B.HasPolyResource true := by
    obtain ⟨cK, dK, hK_pb⟩ := polynomiallyBounded_iff_le.mp hK_pt.polynomiallyBounded
    let pK : Polynomial ℕ := Polynomial.C cK * (Polynomial.X + Polynomial.C 1) ^ dK
    let pCls : Polynomial ℕ :=
      Polynomial.C 4 * Polynomial.X + Polynomial.C 4 * pK +
        pK * (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) + Polynomial.C 16
    refine QSKEIndCpaAdversary.hasPolyResource_of_q₂_zero (fun _ => rfl)
      (Polynomial.C 1) pCls 0 ?_ ?_
    · intro lam Lc Wq t ht cls q hr
      have hK_le : K lam ≤ pK.eval (lam + Lc + Wq) := by
        have h1 := hK_pb lam
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X, pK]
        exact h1.trans (Nat.mul_le_mul_left cK (Nat.pow_le_pow_left (by omega) dK))
      have hinv : ∀ k ≤ K lam - 1, ∀ c q',
          IndCpaReachPre true B.queryStep lam Lc Wq k c q' →
            q' = 0 ∧ (k = 0 ∧ c = encUnary lam ∨
              ∃ ct j m cts, c = encPair encBits encBits (ct, encSt (lam, (j, (m, cts)))) ∧
                ct.length ≤ Lc ∧ j < K lam ∧ m.length = K lam ∧ cts.length + 1 = k ∧
                ∀ u ∈ cts, u.length ≤ Lc) := by
        intro k
        induction k with
        | zero =>
          intro _ c q' h0
          cases h0
          exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
        | succ k ih =>
          intro hk c q' hstep
          cases hstep with
          | @step _ cls0 q0 out0 ρ0 ρ0' hprev hmem ct wct hct =>
            simp only [↓reduceIte] at hct ⊢
            obtain ⟨hq0, h0⟩ := ih (by omega) cls0 q0 hprev
            subst hq0
            have hq' : B.queryStep.outWidth cls0.length 0 = 0 :=
              QuantumChannelQPT.outWidth_ofProbComp _ _ _ _
            have hout := QuantumChannelQPT.mem_support_ofProbComp hmem
            rcases h0 with ⟨hk0, rfl⟩ | ⟨ct0, j, m, cts, rfl, hct0, hj, hm, hcts, hall⟩
            · subst hk0
              dsimp only [queryProg] at hout
              rw [all_id_encUnary, ite_eq_left rfl, encUnary_apply, List.length_replicate,
                ProbComp.eval_bind, PMF.mem_support_bind_iff] at hout
              obtain ⟨j?, hj?, hout⟩ := hout
              rw [ProbComp.eval_bind, BitString.eval_sampleList, PMF.mem_support_bind_iff] at hout
              obtain ⟨m, hm_mem, hout⟩ := hout
              rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
              subst hout
              have hj_lt : j?.getD 0 < K lam := by
                cases j? with
                | none => have := hK_ge lam; simp; omega
                | some j =>
                  simp only [Option.getD_some]
                  by_contra hge
                  have : NeZero (K lam) := ⟨by have := hK_ge lam; omega⟩
                  have h0 := ProbComp.eval_sampleUniformInterval_some_eq (K lam) (lam + 2) j
                  have hν0 : ((PMF.uniformOfFintype (Fin (K lam))).map Fin.val) j = 0 := by
                    rw [PMF.map_apply, tsum_eq_zero_iff]; intro i; rw [ite_eq_right]; intro h; omega
                  rw [hν0, mul_zero] at h0
                  exact (PMF.mem_support_iff _ _).mp hj? h0
              have hm_len : m.length = K lam := BitString.length_of_mem_support_uniformList hm_mem
              refine ⟨hq', Or.inr ⟨ct, j?.getD 0, m, [], ?_, hct, hj_lt, hm_len, rfl,
                fun _ h => by cases h⟩⟩
              rw [dropFrame_encPair_encBits]
            · dsimp only [queryProg] at hout
              rw [all_id_encPair, ite_eq_right Bool.false_ne_true, ProbComp.eval_pure,
                PMF.mem_support_pure_iff] at hout
              simp only [unframe_encPair_encBits, dropFrame_encPair_encBits, encSt,
                decSt.decode_enc] at hout
              subst hout
              refine ⟨hq', Or.inr ⟨ct, j, m, cts ++ [ct0], ?_, hct, hj, hm, by simp [hcts],
                fun u hu => ?_⟩⟩
              · rw [dropFrame_encPair_encBits]
              · simp only [List.mem_append, List.mem_singleton] at hu
                rcases hu with hu | rfl
                · exact hall u hu
                · exact hct0
      have hq1 : B.q₁ lam = K lam - 1 := rfl
      obtain ⟨hq0, hshape⟩ := hinv t (by omega) cls q hr
      refine ⟨?_, by simp [hq0], fun hlt ρ out ρ' hmem => ?_⟩
      · rcases hshape with ⟨_, rfl⟩ | ⟨ct, j, m, cts, rfl, hct, hj, hm, hcts, hall⟩
        · simp only [encUnary_apply, List.length_replicate, pCls, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          omega
        · have hlist := length_encList_bits_le_mul cts Lc hall
          have hst_len : (encPair encBits encBits (ct, encSt (lam, (j, (m, cts))))).length ≤
              2 * Lc + 1 + (2 * lam + 1 + (2 * j + 1 + (2 * m.length + 1 +
                cts.length * (2 * Lc + 1)))) := by
            simp only [encSt, length_encPair, encBits_apply, encUnary_apply, List.length_replicate]
            omega
          have hmul_le : cts.length * (2 * Lc + 1) ≤
              pK.eval (lam + Lc + Wq) * (2 * (lam + Lc + Wq) + 1) :=
            Nat.mul_le_mul (by omega) (by omega)
          simp only [pCls, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          omega
      · have hout := QuantumChannelQPT.mem_support_ofProbComp hmem
        rcases hshape with ⟨_, rfl⟩ | ⟨ct, j, m, cts, rfl, _, _, _, _, _⟩
        · dsimp only [queryProg] at hout
          rw [all_id_encUnary, ite_eq_left rfl, ProbComp.eval_bind,
            PMF.mem_support_bind_iff] at hout
          obtain ⟨j?, _, hout⟩ := hout
          rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hout
          obtain ⟨m, _, hout⟩ := hout
          rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
          subst hout
          rw [unframe_encPair_encBits]; simp
        · dsimp only [queryProg] at hout
          rw [all_id_encPair, ite_eq_right Bool.false_ne_true, ProbComp.eval_pure,
            PMF.mem_support_pure_iff] at hout
          subst hout
          rw [unframe_encPair_encBits]; simp
    · intro lam Lc Wq cls q _ ρ chOut ρc hmem _
      have hout := QuantumChannelQPT.mem_support_ofProbComp hmem
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
      subst hout
      dsimp only [chooseFn]
      rw [unframe_encPair_encBits]; simp
  have hmain := negligible_hybrid_gap hK_pt hK_ge hgame hF_false hF_true (S.indCpa B hB_res)
  simpa only [hH0, hHK] using hmain

/-- Multi-bit IND-CPA security for `QCCCPKE`: bit-by-bit encryption of a uniform `K(λ)`-bit string
under `pk` is computationally indistinguishable from `K(λ)` encryptions of `[false]`. -/
theorem QCCCPKE.indCpa_multiBit (S : QCCCPKE) (K : ℕ → ℕ)
    (hK_pt : ComputableInPolyTime K encUnary encUnary) (hK_ge : ∀ lam, 2 ≤ K lam)
    (A : ClassicalQPT) :
    Negligible fun lam =>
      Real.toNNReal
        |(((S.gen.eval (encUnary lam)).bind fun pksk =>
            let pk := unframe pksk
            (BitString.uniformList (K lam)).bind fun m =>
              (encBitList S.enc pk m).bind fun cts =>
                A.evalBit (encPair encUnary (encPair encBits (encList encBits))
                  (lam, (m, cts)))) true).toReal -
         (((S.gen.eval (encUnary lam)).bind fun pksk =>
            let pk := unframe pksk
            (BitString.uniformList (K lam)).bind fun m =>
              (encBitList S.enc pk (List.replicate (K lam) false)).bind fun cts =>
                A.evalBit (encPair encUnary (encPair encBits (encList encBits))
                  (lam, (m, cts)))) true).toReal| := by
  obtain ⟨Qenc, hQenc⟩ := exists_encBitListQPT S.enc
  let encSt := encPair encUnary (encPair encUnary (encPair encBits (encList encBits)))
  let decSt := Decoder.pair Decoder.unary
    (Decoder.pair Decoder.unary (Decoder.pair Decoder.bits (Decoder.list Decoder.bits)))
  obtain ⟨cK, dK, hpbK⟩ := exists_poly_bound hK_pt
  obtain ⟨cW, dW, hpbW⟩ := exists_poly_bound Qenc.polyTime_width
  let Wch (n : ℕ) : ℕ := cW * (2 * n + 1 + cK * (n + 1) ^ dK + 1) ^ dW
  have hWch_pt : ComputableInPolyTime Wch encUnary encUnary := by
    have hn := ComputableInPolyTime.id' (encIn := encUnary)
    have hKB := (ComputableInPolyTime.const cK).unary_mul'
      ((ComputableInPolyTime.unary_pow dK).comp (hn.unary_add' (.const 1)))
    have harg :=
      ((((ComputableInPolyTime.const 2).unary_mul' hn).unary_add' (.const 1)).unary_add'
        hKB).unary_add' (.const 1)
    exact (ComputableInPolyTime.const cW).unary_mul' ((ComputableInPolyTime.unary_pow dW).comp harg)
  let chooseProg (p : ℕ × List Bool) : WordOracleComp DeviceOp (List Bool) := do
    let j? ← ProbOracleComp.sample (ProbComp.sampleUniformInterval (K p.1) (p.1 + 2))
    let j := j?.getD 0
    let m ← ProbOracleComp.sample (BitString.sampleList (K p.1))
    let plain := List.replicate j false ++ m.drop (j + 1)
    let inp := encPair encBits encBits (p.2, plain)
    (fun ctsRaw => encPair encBits (encPair encBits encBits)
      ([m.getD j false], ([false], encPair encUnary (encPair encUnary (encPair encBits encBits))
        (p.1, (j, (m, ctsRaw)))))) <$>
      shiftProgram 0 (Qenc.width inp.length) (Qenc.program inp)
  have hchoose_pt : IsOraclePPTOn (Operation := DeviceOp) (encPair encUnary encBits) encBits
      chooseProg := by
    have hlam := ComputableInPolyTime.fst encUnary encBits
    have hpk := ComputableInPolyTime.snd encUnary encBits
    have hs1 : IsOraclePPTOn (Operation := DeviceOp) (encPair encUnary encBits) (encOption encUnary)
        (fun p => ProbOracleComp.sample (ProbComp.sampleUniformInterval (K p.1) (p.1 + 2))) :=
      (isPPTOn_sampleUniformInterval (hK_pt.comp hlam) (hlam.unary_add' (.const 2))).isOraclePPTOn
    have hs2 : IsOraclePPTOn (Operation := DeviceOp)
        (encPair (encPair encUnary encBits) (encOption encUnary)) encBits
        (fun q : (ℕ × List Bool) × Option ℕ =>
          ProbOracleComp.sample (BitString.sampleList (K q.1.1))) :=
      ((hK_pt.comp (hlam.comp (ComputableInPolyTime.fst (encPair encUnary encBits)
        (encOption encUnary)))).sampleList).isOraclePPTOn
    have hs3 : IsOraclePPTOn (Operation := DeviceOp)
        (encPair (encPair (encPair encUnary encBits) (encOption encUnary)) encBits) encBits
        (fun r : ((ℕ × List Bool) × Option ℕ) × List Bool =>
          let j := r.1.2.getD 0
          let plain := List.replicate j false ++ r.2.drop (j + 1)
          let inp := encPair encBits encBits (r.1.1.2, plain)
          (fun ctsRaw => encPair encBits (encPair encBits encBits)
            ([r.2.getD j false], ([false],
              encPair encUnary (encPair encUnary (encPair encBits encBits))
                (r.1.1.1, (j, (r.2, ctsRaw)))))) <$>
            shiftProgram 0 (Qenc.width inp.length) (Qenc.program inp)) := by
      have hr1 := ComputableInPolyTime.fst (encPair (encPair encUnary encBits) (encOption encUnary))
        encBits
      have hm := ComputableInPolyTime.snd (encPair (encPair encUnary encBits) (encOption encUnary))
        encBits
      have hp := (ComputableInPolyTime.fst (encPair encUnary encBits) (encOption encUnary)).comp hr1
      have ho := (ComputableInPolyTime.snd (encPair encUnary encBits) (encOption encUnary)).comp hr1
      have hlam' := hlam.comp hp
      have hpk' := hpk.comp hp
      have hj := (ComputableInPolyTime.optionGetD encUnary).comp (ho.prod (.const 0))
      have hrep := (ComputableInPolyTime.bitsReplicate false).comp hj
      have hdrop := ComputableInPolyTime.bitsDropWithInput hm (hj.unary_add' (.const 1))
      have hplain := ComputableInPolyTime.bitsAppend hrep hdrop
      have hinp := ComputableInPolyTime.encoding_comp (hpk'.prod hplain)
      have hsh := isOraclePPTOn_shiftProgram Qenc.oraclePPT hinp (.const 0)
        (Qenc.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hinp))
      have hpost : ComputableInPolyTime
          (fun q : (((ℕ × List Bool) × Option ℕ) × List Bool) × List Bool =>
            let j := q.1.1.2.getD 0
            encPair encBits (encPair encBits encBits)
              ([q.1.2.getD j false], ([false],
                encPair encUnary (encPair encUnary (encPair encBits encBits))
                  (q.1.1.1.1, (j, (q.1.2, q.2))))))
          (encPair (encPair (encPair (encPair encUnary encBits) (encOption encUnary)) encBits)
            encBits) encBits := by
        have hq1 := ComputableInPolyTime.fst
          (encPair (encPair (encPair encUnary encBits) (encOption encUnary)) encBits) encBits
        have hcts := ComputableInPolyTime.snd
          (encPair (encPair (encPair encUnary encBits) (encOption encUnary)) encBits) encBits
        have hmj := ComputableInPolyTime.bitsGetDWithInput (hm.comp hq1) (hj.comp hq1) false
        have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by fun_prop
        have hst := ComputableInPolyTime.encoding_comp
          ((hlam'.comp hq1).prod ((hj.comp hq1).prod ((hm.comp hq1).prod hcts)))
        exact ComputableInPolyTime.encoding_comp
          ((hsing.comp hmj).prod (ComputableInPolyTime.encoding_comp
            ((ComputableInPolyTime.const (encOut := encBits) [false]).prod hst)))
      exact hsh.map_with hpost
    exact hs1.bind_with (hs2.bind_with hs3)
  obtain ⟨Qch, hQch⟩ := exists_classicalQPT_ofOraclePPTOn Wch hWch_pt chooseProg hchoose_pt
  let finishMap (x : List Bool) : List Bool :=
    let ctStar := unframe x
    let (lam, (j, (m, cts))) := decSt.decode (dropFrame x)
    let fullCts := (cts.take j ++ [ctStar]) ++ cts.drop j
    encPair encUnary (encPair encBits (encList encBits)) (lam, (m, fullCts))
  have hfinish_pt : ComputableInPolyTime finishMap encBits encBits := by
    have hctStar := ComputableInPolyTime.unframe
    have hst := decSt.computableInPolyTime.comp ComputableInPolyTime.dropFrame
    have hlam' := (ComputableInPolyTime.fst encUnary _).comp hst
    have hrest1 := (ComputableInPolyTime.snd encUnary _).comp hst
    have hj := (ComputableInPolyTime.fst encUnary _).comp hrest1
    have hrest2 := (ComputableInPolyTime.snd encUnary _).comp hrest1
    have hm := (ComputableInPolyTime.fst encBits (encList encBits)).comp hrest2
    have hcts := (ComputableInPolyTime.snd encBits (encList encBits)).comp hrest2
    have htake := ComputableInPolyTime.listTakeWithInput hcts hj
    have hdrop := ComputableInPolyTime.listDropWithInput hcts hj
    have hsingL : ComputableInPolyTime (fun w : List Bool => [w]) encBits (encList encBits) :=
      (ComputableInPolyTime.cons encBits).comp
        ((ComputableInPolyTime.id' (encIn := encBits)).prod (.const []))
    have hfull := (ComputableInPolyTime.listAppend encBits).comp
      (((ComputableInPolyTime.listAppend encBits).comp (htake.prod (hsingL.comp hctStar))).prod
        hdrop)
    exact ComputableInPolyTime.encoding_comp (hlam'.prod (hm.prod hfull))
  let B : PKEIndCpaAdversary :=
    { chooseChallenge := QuantumChannelQPT.ofClassicalQPT Qch
      finish := QuantumInputQPT.ofClassicalQPT (A.preprocess finishMap hfinish_pt) }
  let H (lam r : ℕ) : ℝ :=
    (((S.gen.eval (encUnary lam)).bind fun pksk =>
      let pk := unframe pksk
      (BitString.uniformList (K lam)).bind fun m =>
        (encBitList S.enc pk (List.replicate r false ++ m.drop r)).bind fun cts =>
          A.evalBit (encPair encUnary (encPair encBits (encList encBits))
            (lam, (m, cts)))) true).toReal
  let F (lam : ℕ) (b : Bool) (j : ℕ) : PMF Bool :=
    (S.gen.eval (encUnary lam)).bind fun pksk =>
      let pk := unframe pksk
      (BitString.uniformList (K lam)).bind fun m =>
        (encBitList S.enc pk (List.replicate j false ++
            (if b then false else m.getD j false) :: m.drop (j + 1))).bind fun cts =>
          A.evalBit (encPair encUnary (encPair encBits (encList encBits)) (lam, (m, cts)))
  have hgame (lam : ℕ) (b : Bool) :
      S.indCpaGame B lam b =
        (ProbComp.eval (ProbComp.sampleUniformInterval (K lam) (lam + 2))).bind fun j? =>
          F lam b (j?.getD 0) := by
    dsimp only [QCCCPKEScheme.indCpaGame_eq, B, F]
    rw [PMF.bind_comm]
    refine pmf_bind_congr_support _ _ _ fun pksk _ => ?_
    set pk := unframe pksk
    have hch_pke := congrArg
      (fun μ => μ.bind fun x : List Bool × QuantumState 0 =>
        let m₀ := unframe x.1
        let rest := dropFrame x.1
        let m₁ := unframe rest
        let cls' := dropFrame rest
        if m₀.length = m₁.length then
          (S.enc.eval (encPair encBits encBits (pk, if b then m₁ else m₀))).bind fun ctStar =>
            (QuantumInputQPT.ofClassicalQPT (A.preprocess finishMap hfinish_pt)).evalBit
              (encPair encBits encBits (ctStar, cls')) x.2
        else PMF.pure false)
      (QuantumChannelQPT.eval_ofClassicalQPT_zero_cast Qch (encPair encUnary encBits (lam, pk)))
    have hch_lhs :
        ((QuantumChannelQPT.ofClassicalQPT Qch).eval (encPair encUnary encBits (lam, pk))
          (QuantumState.zero 0)).bind (fun x =>
            let m₀ := unframe x.1
            let rest := dropFrame x.1
            let m₁ := unframe rest
            let cls' := dropFrame rest
            if m₀.length = m₁.length then
              (S.enc.eval (encPair encBits encBits (pk, if b then m₁ else m₀))).bind fun ctStar =>
                (QuantumInputQPT.ofClassicalQPT (A.preprocess finishMap hfinish_pt)).evalBit
                  (encPair encBits encBits (ctStar, cls')) x.2
            else PMF.pure false) =
        (Qch.eval (encPair encUnary encBits (lam, pk))).bind fun chOut =>
          let m₀ := unframe chOut
          let rest := dropFrame chOut
          let m₁ := unframe rest
          let cls' := dropFrame rest
          if m₀.length = m₁.length then
            (S.enc.eval (encPair encBits encBits (pk, if b then m₁ else m₀))).bind fun ctStar =>
              (QuantumInputQPT.ofClassicalQPT (A.preprocess finishMap hfinish_pt)).evalBit
                (encPair encBits encBits (ctStar, cls')) (QuantumState.zero 0)
          else PMF.pure false := by
      simp only [PMF.bind_map] at hch_pke
      refine (pmf_bind_congr_support _ _ _ fun x _ => ?_).trans hch_pke
      dsimp only [Function.comp_apply, Prod.map, id_eq]
      by_cases hlen : (unframe x.1).length = (unframe (dropFrame x.1)).length
      · simp only [hlen, ↓reduceIte]
        congr 1; funext ctStar
        exact (QuantumInputQPT.evalBit_cast _ _ _ _).symm
      · simp only [hlen, ↓reduceIte]
    rw [hch_lhs, hQch (lam, pk)]
    dsimp only [chooseProg]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.map_bind, PMF.bind_map,
      PMF.bind_bind]
    refine pmf_bind_congr_support _ _ _ fun j? hj? => ?_
    have hj_lt : j?.getD 0 < K lam := by
      cases j? with
      | none => have := hK_ge lam; simp; omega
      | some j =>
        simp only [Option.getD_some]
        by_contra hge
        have : NeZero (K lam) := ⟨by have := hK_ge lam; omega⟩
        have h0 := ProbComp.eval_sampleUniformInterval_some_eq (K lam) (lam + 2) j
        have hν0 : ((PMF.uniformOfFintype (Fin (K lam))).map Fin.val) j = 0 := by
          rw [PMF.map_apply, tsum_eq_zero_iff]; intro i; rw [ite_eq_right]; intro h; omega
        rw [hν0, mul_zero] at h0
        exact (PMF.mem_support_iff _ _).mp hj? h0
    set j := j?.getD 0
    dsimp only [Function.comp_apply]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, BitString.eval_sampleList,
      PMF.map_bind, PMF.bind_map, PMF.bind_bind]
    refine pmf_bind_congr_support _ _ _ fun m hm => ?_
    have hmlen : m.length = K lam := by
      rw [BitString.uniformList, PMF.mem_support_map_iff] at hm
      obtain ⟨v, -, rfl⟩ := hm; simp
    set plain := List.replicate j false ++ m.drop (j + 1)
    have hplain_len : plain.length ≤ K lam := by
      simp only [plain, List.length_append, List.length_replicate, List.length_drop, hmlen]; omega
    have hw_le : Qenc.width (encPair encBits encBits (pk, plain)).length ≤
        Wch (encPair encUnary encBits (lam, pk)).length := by
      have h1 := hpbW (encPair encBits encBits (pk, plain)).length
      rw [encUnary_apply, List.length_replicate] at h1
      have hK_b := hpbK lam
      rw [encUnary_apply, List.length_replicate] at hK_b
      have hlam_le : lam ≤ (encPair encUnary encBits (lam, pk)).length := by
        simp [encUnary_apply]; omega
      have hpk_le : pk.length ≤ (encPair encUnary encBits (lam, pk)).length := by
        simp [encUnary_apply]
      have hpair_len : (encPair encBits encBits (pk, plain)).length =
          2 * pk.length + 1 + plain.length := by
        simp
      have hlen_le : (encPair encBits encBits (pk, plain)).length + 1 ≤
          2 * (encPair encUnary encBits (lam, pk)).length + 1 +
            cK * ((encPair encUnary encBits (lam, pk)).length + 1) ^ dK + 1 := by
        have hKb' : cK * (lam + 1) ^ dK ≤
            cK * ((encPair encUnary encBits (lam, pk)).length + 1) ^ dK :=
          Nat.mul_le_mul_left cK (Nat.pow_le_pow_left (by omega) dK)
        omega
      exact le_trans h1 (Nat.mul_le_mul_left cW (Nat.pow_le_pow_left hlen_le dW))
    dsimp only [Function.comp_apply]
    rw [ProbOracleComp.runWith_map, PMF.map_comp]
    have hcomp_eq :
        (Prod.fst ∘ Prod.map (fun ctsRaw => encPair encBits (encPair encBits encBits)
            ([m.getD j false], ([false],
              encPair encUnary (encPair encUnary (encPair encBits encBits))
                (lam, (j, (m, ctsRaw))))))
            (id : DeviceState (Wch (encPair encUnary encBits (lam, pk)).length) Unit Unit → _)) =
        (fun ctsRaw => encPair encBits (encPair encBits encBits)
          ([m.getD j false], ([false],
            encPair encUnary (encPair encUnary (encPair encBits encBits))
              (lam, (j, (m, ctsRaw)))))) ∘ Prod.fst := rfl
    rw [hcomp_eq, ← PMF.map_comp, runWith_shiftProgram_zero_classical_eval Qenc _ hw_le,
      hQenc pk plain, PMF.map_comp, PMF.bind_map]
    conv_rhs =>
      rw [encBitList_insert S.enc pk (List.replicate j false) (m.drop (j + 1))
        (if b then false else m.getD j false)]
    rw [PMF.bind_bind]
    congr 1; funext cts
    simp only [Function.comp_apply, unframe_encPair_encBits, dropFrame_encPair,
      List.length_singleton, ↓reduceIte,
      QuantumInputQPT.evalBit_ofClassicalQPT_zero,
      ClassicalQPT.evalBit_eq, ClassicalQPT.eval_preprocess]
    have hbm : (if b then [false] else [m.getD j false]) =
        [if b then false else m.getD j false] := by cases b <;> rfl
    rw [hbm, PMF.bind_map]
    congr 1; funext ctStar
    dsimp only [finishMap]
    have hst_eq : encPair encUnary (encPair encUnary (encPair encBits encBits))
        (lam, (j, (m, encList encBits cts))) = encSt (lam, (j, (m, cts))) := by
      simp [encSt, encPair_apply]
    simp only [unframe_encPair_encBits, dropFrame_encPair_encBits, encBits_apply, hst_eq,
      encSt, decSt.decode_enc, List.length_replicate, Function.comp_apply]
  have hH0 (lam : ℕ) :
      H lam 0 = (((S.gen.eval (encUnary lam)).bind fun pksk =>
        let pk := unframe pksk
        (BitString.uniformList (K lam)).bind fun m =>
          (encBitList S.enc pk m).bind fun cts =>
            A.evalBit (encPair encUnary (encPair encBits (encList encBits))
              (lam, (m, cts)))) true).toReal := by
    simp [H]
  have hHK (lam : ℕ) :
      H lam (K lam) = (((S.gen.eval (encUnary lam)).bind fun pksk =>
        let pk := unframe pksk
        (BitString.uniformList (K lam)).bind fun m =>
          (encBitList S.enc pk (List.replicate (K lam) false)).bind fun cts =>
            A.evalBit (encPair encUnary (encPair encBits (encList encBits))
              (lam, (m, cts)))) true).toReal := by
    dsimp only [H]
    congr 2; congr 1; funext pksk
    refine pmf_bind_congr_support _ _ _ fun m hm => ?_
    have hmlen : m.length = K lam := by
      rw [BitString.uniformList, PMF.mem_support_map_iff] at hm
      obtain ⟨v, -, rfl⟩ := hm; simp
    simp [List.drop_of_length_le hmlen.le]
  have hF_false (lam : ℕ) (i : Fin (K lam)) : (F lam false i.val true).toReal = H lam i.val := by
    dsimp only [F, H]
    congr 2; congr 1; funext pksk
    refine pmf_bind_congr_support _ _ _ fun m hm => ?_
    have hmlen : m.length = K lam := by
      rw [BitString.uniformList, PMF.mem_support_map_iff] at hm
      obtain ⟨v, -, rfl⟩ := hm; simp
    have hdrop : m.getD i.val false :: m.drop (i.val + 1) = m.drop i.val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.cons_getElem_drop_succ]
    rw [ite_eq_right Bool.false_ne_true, hdrop]
  have hF_true (lam : ℕ) (i : Fin (K lam)) :
      (F lam true i.val true).toReal = H lam (i.val + 1) := by
    dsimp only [F, H]
    congr 2; congr 1; funext pksk
    congr 1; funext m
    have hrep : List.replicate i.val false ++ false :: m.drop (i.val + 1) =
        List.replicate (i.val + 1) false ++ m.drop (i.val + 1) := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    simp [hrep]
  have hmain := negligible_hybrid_gap hK_pt hK_ge hgame hF_false hF_true (S.indCpa B)
  simpa only [hH0, hHK] using hmain

end Papers.arxiv_2506_19542
