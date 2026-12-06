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

public import Papers.arxiv_2506_19542.PrimitiveReductionsQuantum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Probability.PMF.Bind

/-!
# Mixed-State One-Way State Generators from `QCCCSKE` and `QCCCPKE`

This module proves that both `QCCCSKE` and `QCCCPKE` imply mixed-state one-way state generators
(`MixedOWSG`), completing the `MixedOWSG` implications of Corollaries `cor:QQC_EVOWPuzz` and
`cor:QCC_EVOWPuzz`.

## Main results

* `Papers.arxiv_2506_19542.QCCCSKE.exists_mixedOWSG`: every `QCCCSKE` implies a `MixedOWSG`.
* `Papers.arxiv_2506_19542.QCCCPKE.exists_mixedOWSG`: every `QCCCPKE` implies a `MixedOWSG`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Matrix Turing.MultiTapeTM
open scoped NNReal ComplexOrder

/-! ### `QCCCSKE → MixedOWSG` and `QCCCPKE → MixedOWSG` -/

/-- Every IND-CPA secure `QCCCSKE` implies a mixed-state one-way state generator (`MixedOWSG`). -/
theorem QCCCSKE.exists_mixedOWSG (S : QCCCSKE) : Nonempty MixedOWSG := by
  obtain ⟨B⟩ := exists_classicalOWSGBundle S.gen S.enc S.dec id id
    (ComputableInPolyTime.id' (encIn := encBits)) (ComputableInPolyTime.id' (encIn := encBits))
    S.correct
  refine ⟨{
    keyGen := B.keyGen
    stateGen := B.stateGen
    ver := B.ver
    correct := B.correct
    oneWay := ?_ }⟩
  intro t A
  let encSt := encPair encUnary (encPair encBits (encList (encPair encBits encBits)))
  let decSt := Decoder.pair Decoder.unary
    (Decoder.pair Decoder.bits (Decoder.list (Decoder.pair Decoder.bits Decoder.bits)))
  let encCh := encPair encUnary (encPair (encList (encPair encBits encBits)) encBits)
  let n_in (lam : ℕ) : ℕ := 2 * lam + 1 + (2 * B.L_key lam + 1)
  obtain ⟨fin, hfin⟩ := exists_owsgFinishQPT S.gen S.enc S.dec id id
    (ComputableInPolyTime.id' (encIn := encBits)) B t A
  -- Pre-challenge oracle step: sample `m ← {0,1}^λ`, send `m`, archive `(mPrev, ctPrev)`.
  let queryProg (x : List Bool) : ProbComp (List Bool) :=
    if x.all id then do
      let lam := x.length
      let m ← BitString.sampleList lam
      pure (encPair encBits encBits (m, encSt (lam, (m, []))))
    else do
      let ctPrev := unframe x
      let (lam, (mPrev, pairsPrev)) := decSt.decode (dropFrame x)
      let pairs := pairsPrev ++ [(mPrev, ctPrev)]
      let m ← BitString.sampleList lam
      pure (encPair encBits encBits (m, encSt (lam, (m, pairs))))
  have hquery_ppt : IsPPTOn encBits encBits queryProg := by
    have hall : ComputableInPolyTime (fun x : List Bool => x.all id) encBits encBool :=
      ComputableInPolyTime.bitsAllWithInput (ComputableInPolyTime.id' (encIn := encBits))
        (ComputableInPolyTime.snd encBits encBool)
    have htrue : IsPPTOn encBits encBits
        (fun x : List Bool => do
          let m ← BitString.sampleList x.length
          pure (encPair encBits encBits (m, encSt (x.length, (m, []))))) := by
      have hs := ComputableInPolyTime.length_bits.sampleList
      have hpost : ComputableInPolyTime
          (fun p : List Bool × List Bool =>
            encPair encBits encBits (p.2, encSt (p.1.length, (p.2, []))))
          (encPair encBits encBits) encBits := by
        have hlam :=
          ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encBits encBits)
        have hm := ComputableInPolyTime.snd encBits encBits
        have hst := ComputableInPolyTime.encoding_comp
          (hlam.prod (hm.prod (ComputableInPolyTime.const
            (encOut := encList (encPair encBits encBits)) ([] : List (List Bool × List Bool)))))
        exact ComputableInPolyTime.encoding_comp (hm.prod hst)
      exact hs.bind_with hpost.isPPTOn
    have hfalse : IsPPTOn encBits encBits
        (fun x : List Bool => do
          let ctPrev := unframe x
          let (lam, (mPrev, pairsPrev)) := decSt.decode (dropFrame x)
          let pairs := pairsPrev ++ [(mPrev, ctPrev)]
          let m ← BitString.sampleList lam
          pure (encPair encBits encBits (m, encSt (lam, (m, pairs))))) := by
      have hst := decSt.computableInPolyTime.comp ComputableInPolyTime.dropFrame
      have hlam := (ComputableInPolyTime.fst encUnary _).comp hst
      have hs := hlam.sampleList
      have hpost : ComputableInPolyTime
          (fun p : List Bool × List Bool =>
            let ctPrev := unframe p.1
            let (lam, (mPrev, pairsPrev)) := decSt.decode (dropFrame p.1)
            let pairs := pairsPrev ++ [(mPrev, ctPrev)]
            encPair encBits encBits (p.2, encSt (lam, (p.2, pairs))))
          (encPair encBits encBits) encBits := by
        have hx := ComputableInPolyTime.fst encBits encBits
        have hm := ComputableInPolyTime.snd encBits encBits
        have hctPrev := ComputableInPolyTime.unframe.comp hx
        have hst' := hst.comp hx
        have hlam' := (ComputableInPolyTime.fst encUnary _).comp hst'
        have hrest := (ComputableInPolyTime.snd encUnary _).comp hst'
        have hmPrev := (ComputableInPolyTime.fst encBits _).comp hrest
        have hpPrev := (ComputableInPolyTime.snd encBits _).comp hrest
        have hsing : ComputableInPolyTime
            (fun q : List Bool × List Bool => [q]) (encPair encBits encBits)
            (encList (encPair encBits encBits)) :=
          (ComputableInPolyTime.cons (encPair encBits encBits)).comp
            ((ComputableInPolyTime.id' (encIn := encPair encBits encBits)).prod (.const []))
        have hpairs := (ComputableInPolyTime.listAppend (encPair encBits encBits)).comp
          (hpPrev.prod (hsing.comp (hmPrev.prod hctPrev)))
        have hstOut := ComputableInPolyTime.encoding_comp (hlam'.prod (hm.prod hpairs))
        exact ComputableInPolyTime.encoding_comp (hm.prod hstOut)
      exact hs.bind_with hpost.isPPTOn
    exact IsPPTOn.cond hall htrue hfalse
  -- Challenge stage: finalize `pairs`, sample `mStar ← {0,1}^λ`, challenge `(mStar, 0^λ)`.
  let chooseProg (x : List Bool) : ProbComp (List Bool) :=
    if x.all id then do
      let lam := x.length
      let mStar ← BitString.sampleList lam
      pure (encPair encBits (encPair encBits encBits)
        (mStar, (List.replicate lam false, encCh (lam, ([], mStar)))))
    else do
      let ctLast := unframe x
      let (lam, (mLast, pairsPrev)) := decSt.decode (dropFrame x)
      let pairs := pairsPrev ++ [(mLast, ctLast)]
      let mStar ← BitString.sampleList lam
      pure (encPair encBits (encPair encBits encBits)
        (mStar, (List.replicate lam false, encCh (lam, (pairs, mStar)))))
  have hchoose_ppt : IsPPTOn encBits encBits chooseProg := by
    have hall : ComputableInPolyTime (fun x : List Bool => x.all id) encBits encBool :=
      ComputableInPolyTime.bitsAllWithInput (ComputableInPolyTime.id' (encIn := encBits))
        (ComputableInPolyTime.snd encBits encBool)
    have htrue : IsPPTOn encBits encBits
        (fun x : List Bool => do
          let mStar ← BitString.sampleList x.length
          pure (encPair encBits (encPair encBits encBits)
            (mStar, (List.replicate x.length false, encCh (x.length, ([], mStar)))))) := by
      have hs := ComputableInPolyTime.length_bits.sampleList
      have hpost : ComputableInPolyTime
          (fun p : List Bool × List Bool =>
            encPair encBits (encPair encBits encBits)
              (p.2, (List.replicate p.1.length false, encCh (p.1.length, ([], p.2)))))
          (encPair encBits encBits) encBits := by
        have hlam :=
          ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encBits encBits)
        have hm := ComputableInPolyTime.snd encBits encBits
        have hrep := (ComputableInPolyTime.bitsReplicate false).comp hlam
        have hch := ComputableInPolyTime.encoding_comp
          (hlam.prod ((ComputableInPolyTime.const
            (encOut := encList (encPair encBits encBits)) ([] : List (List Bool × List Bool))).prod
            hm))
        exact ComputableInPolyTime.encoding_comp
          (hm.prod (ComputableInPolyTime.encoding_comp (hrep.prod hch)))
      exact hs.bind_with hpost.isPPTOn
    have hfalse : IsPPTOn encBits encBits
        (fun x : List Bool => do
          let ctLast := unframe x
          let (lam, (mLast, pairsPrev)) := decSt.decode (dropFrame x)
          let pairs := pairsPrev ++ [(mLast, ctLast)]
          let mStar ← BitString.sampleList lam
          pure (encPair encBits (encPair encBits encBits)
            (mStar, (List.replicate lam false, encCh (lam, (pairs, mStar)))))) := by
      have hst := decSt.computableInPolyTime.comp ComputableInPolyTime.dropFrame
      have hlam := (ComputableInPolyTime.fst encUnary _).comp hst
      have hs := hlam.sampleList
      have hpost : ComputableInPolyTime
          (fun p : List Bool × List Bool =>
            let ctLast := unframe p.1
            let (lam, (mLast, pairsPrev)) := decSt.decode (dropFrame p.1)
            let pairs := pairsPrev ++ [(mLast, ctLast)]
            encPair encBits (encPair encBits encBits)
              (p.2, (List.replicate lam false, encCh (lam, (pairs, p.2)))))
          (encPair encBits encBits) encBits := by
        have hx := ComputableInPolyTime.fst encBits encBits
        have hm := ComputableInPolyTime.snd encBits encBits
        have hctLast := ComputableInPolyTime.unframe.comp hx
        have hst' := hst.comp hx
        have hlam' := (ComputableInPolyTime.fst encUnary _).comp hst'
        have hrest := (ComputableInPolyTime.snd encUnary _).comp hst'
        have hmLast := (ComputableInPolyTime.fst encBits _).comp hrest
        have hpPrev := (ComputableInPolyTime.snd encBits _).comp hrest
        have hsing : ComputableInPolyTime
            (fun q : List Bool × List Bool => [q]) (encPair encBits encBits)
            (encList (encPair encBits encBits)) :=
          (ComputableInPolyTime.cons (encPair encBits encBits)).comp
            ((ComputableInPolyTime.id' (encIn := encPair encBits encBits)).prod (.const []))
        have hpairs := (ComputableInPolyTime.listAppend (encPair encBits encBits)).comp
          (hpPrev.prod (hsing.comp (hmLast.prod hctLast)))
        have hrep := (ComputableInPolyTime.bitsReplicate false).comp hlam'
        have hch := ComputableInPolyTime.encoding_comp (hlam'.prod (hpairs.prod hm))
        exact ComputableInPolyTime.encoding_comp
          (hm.prod (ComputableInPolyTime.encoding_comp (hrep.prod hch)))
      exact hs.bind_with hpost.isPPTOn
    exact IsPPTOn.cond hall htrue hfalse
  let Adv : QSKEIndCpaAdversary :=
    { q₁ := fun lam => t.eval lam
      q₂ := fun _ => 0
      polyTime_q₁ := computableInPolyTime_poly_eval t
      polyTime_q₂ := ComputableInPolyTime.const 0
      queryStep := QuantumChannelQPT.ofProbComp queryProg hquery_ppt
      chooseChallenge := QuantumChannelQPT.ofProbComp chooseProg hchoose_ppt
      finish := fin }
  have hgame_eq (lam : ℕ) (b : Bool) :
      S.indCpaGame Adv lam b =
        (S.gen.eval (encUnary lam)).bind fun sk =>
          let pairDist : PMF (List Bool × List Bool) :=
            (BitString.uniformList lam).bind fun m =>
              (S.enc.eval (encPair encBits encBits (sk, m))).map fun ct => (m, ct)
          (PMF.iid pairDist (t.eval lam)).bind fun pairs =>
            (BitString.uniformList lam).bind fun mStar =>
              (S.enc.eval (encPair encBits encBits
                (sk, if b then List.replicate lam false else mStar))).bind fun ctStar =>
                let flat := ((List.ofFn pairs).map fun p => BitString.padWord (B.L_pair (n_in lam))
                  (encPair encBits encBits p)).flatten
                (A.eval (encUnary lam) (QuantumState.ofBits flat)).bind fun k' =>
                  (S.dec.eval (encPair encBits encBits (unframe k', ctStar))).map fun m' =>
                    decide (m' = mStar) := by
    dsimp only [QCCCSKEScheme.indCpaGame_eq, Adv]
    refine pmf_bind_congr_support _ _ _ fun sk hsk => ?_
    set pairDist : PMF (List Bool × List Bool) :=
      (BitString.uniformList lam).bind fun m =>
        (S.enc.eval (encPair encBits encBits (sk, m))).map fun ct => (m, ct)
    have hiter : ∀ k0 : ℕ,
        (bindIterate k0 (S.oracleStep (QuantumChannelQPT.ofProbComp queryProg hquery_ppt) sk)
          (encUnary lam, ⟨0, QuantumState.zero 0⟩)).bind (fun st1 =>
            ((QuantumChannelQPT.ofProbComp chooseProg hchoose_ppt).eval st1.1 st1.2.2).bind
              fun ⟨chOut, ρc⟩ =>
                let m₀ := unframe chOut
                let rest := dropFrame chOut
                let m₁ := unframe rest
                let cls' := dropFrame rest
                if m₀.length = m₁.length then
                  (S.enc.eval (encPair encBits encBits (sk, if b then m₁ else m₀))).bind
                    fun ctStar =>
                      (bindIterate 0
                        (S.oracleStep (QuantumChannelQPT.ofProbComp queryProg hquery_ppt) sk)
                        (encPair encBits encBits (ctStar, cls'), ⟨_, ρc⟩)).bind fun st2 =>
                        fin.evalBit st2.1 st2.2.2
                else PMF.pure false) =
        (PMF.iid pairDist k0).bind fun pairs =>
          (BitString.uniformList lam).bind fun mStar =>
            (S.enc.eval (encPair encBits encBits
              (sk, if b then List.replicate lam false else mStar))).bind fun ctStar =>
              fin.evalBit (encPair encBits encBits (ctStar, encCh (lam, (List.ofFn pairs, mStar))))
                (QuantumState.zero 0) := by
      -- First characterize `bindIterate` for `k0 ≥ 1`.
      have hiter_pos : ∀ (r : ℕ),
          bindIterate (r + 1) (S.oracleStep (QuantumChannelQPT.ofProbComp queryProg hquery_ppt) sk)
            (encUnary lam, ⟨0, QuantumState.zero 0⟩) =
          (PMF.iid pairDist (r + 1)).map fun pairs =>
            let lst := List.ofFn pairs
            let last := lst.getLast (by simp [lst])
            (encPair encBits encBits (last.2, encSt (lam, (last.1, lst.dropLast))),
              ⟨0, QuantumState.zero 0⟩) := by
        intro r
        induction r with
        | zero =>
          simp only [bindIterate_succ, bindIterate_zero, PMF.pure_bind, QCCCSKEScheme.oracleStep_eq]
          have hst0 := congrArg
            (fun μ => μ.bind fun p : List Bool × (n : ℕ) × QuantumState n =>
              (S.enc.eval (encPair encBits encBits (sk, unframe p.1))).map fun ct =>
                (encPair encBits encBits (ct, dropFrame p.1), p.2))
            (QuantumChannelQPT.eval_ofProbComp_sigma queryProg hquery_ppt (encUnary lam)
              (QuantumState.zero 0))
          simp only [PMF.bind_map, Function.comp_def] at hst0
          rw [hst0]
          dsimp only [queryProg]
          rw [all_id_encUnary, ite_eq_left rfl, encUnary_apply, List.length_replicate,
            ProbComp.eval_bind, BitString.eval_sampleList, PMF.bind_bind]
          have hiid1 : PMF.iid pairDist 1 = pairDist.map fun p (_ : Fin 1) => p := by
            ext v
            rw [PMF.iid_apply, PMF.map_apply, Fin.prod_univ_one]
            rw [tsum_eq_single (v 0)]
            · simp [funext_iff, Fin.forall_fin_one]
            · intro a ha; rw [ite_eq_right]; intro heq; exact ha (congrFun heq 0).symm
          rw [hiid1, PMF.map_comp]
          dsimp only [pairDist]
          rw [PMF.map_bind]
          congr 1; funext m
          rw [ProbComp.eval_pure, PMF.pure_bind, unframe_encPair_encBits,
            dropFrame_encPair_encBits, PMF.map_comp]
          congr 1
        | succ r ih =>
          rw [bindIterate_succ, ih, PMF.bind_map]
          have hiid_s : PMF.iid pairDist (r + 1 + 1) =
              (PMF.iid pairDist (r + 1)).bind fun v =>
                pairDist.map fun y => Fin.snoc (α := fun _ => List Bool × List Bool) v y := by
            ext w
            rw [PMF.iid_apply, PMF.bind_apply, Fin.prod_univ_castSucc]
            have hinner (v : Fin (r + 1) → List Bool × List Bool) :
                (pairDist.map fun y => Fin.snoc (α := fun _ => List Bool × List Bool) v y) w =
                if v = (fun i : Fin (r + 1) => w i.castSucc) then pairDist (w (Fin.last (r + 1)))
                else 0 := by
              rw [PMF.map_apply]
              by_cases hv : v = fun i : Fin (r + 1) => w i.castSucc
              · subst hv
                have hsnoc : Fin.snoc (α := fun _ => List Bool × List Bool)
                    (fun i : Fin (r + 1) => w i.castSucc) (w (Fin.last (r + 1))) = w := by
                  funext i; refine Fin.lastCases ?_ ?_ i <;> simp
                rw [ite_eq_left rfl, tsum_eq_single (w (Fin.last (r + 1)))]
                · rw [hsnoc, ite_eq_left rfl]
                · intro y hy; rw [ite_eq_right]; intro heq
                  have := congrFun heq (Fin.last (r + 1)); simp at this; exact hy this.symm
              · rw [ite_eq_right hv, tsum_eq_zero_iff]; intro y; rw [ite_eq_right]; intro heq
                apply hv; funext i
                have := congrFun heq i.castSucc; simpa using this.symm
            simp_rw [hinner]
            rw [tsum_eq_single (fun i : Fin (r + 1) => w i.castSucc)]
            · simp [PMF.iid_apply]
            · intro b hb; rw [ite_eq_right hb, mul_zero]
          rw [hiid_s, PMF.map_bind]
          congr 1; funext v
          dsimp only [Function.comp_apply, QCCCSKEScheme.oracleStep_eq]
          set lst := List.ofFn v
          have hst_s := congrArg
            (fun μ => μ.bind fun p : List Bool × (n : ℕ) × QuantumState n =>
              (S.enc.eval (encPair encBits encBits (sk, unframe p.1))).map fun ct =>
                (encPair encBits encBits (ct, dropFrame p.1), p.2))
            (QuantumChannelQPT.eval_ofProbComp_sigma queryProg hquery_ppt
              (encPair encBits encBits ((lst.getLast (by simp [lst])).2,
                encSt (lam, ((lst.getLast (by simp [lst])).1, lst.dropLast))))
              (QuantumState.zero 0))
          simp only [PMF.bind_map, Function.comp_def] at hst_s
          rw [hst_s]
          dsimp only [queryProg]
          rw [all_id_encPair, ite_eq_right Bool.false_ne_true]
          simp only [unframe_encPair_encBits, dropFrame_encPair_encBits, encSt, decSt.decode_enc]
          have hre : lst.dropLast ++ [lst.getLast (by simp [lst])] = lst :=
            List.dropLast_append_getLast (by simp [lst])
          rw [hre, ProbComp.eval_bind, BitString.eval_sampleList, PMF.bind_bind]
          dsimp only [pairDist]
          rw [PMF.map_comp, PMF.map_bind]
          congr 1; funext m
          rw [ProbComp.eval_pure, PMF.pure_bind, unframe_encPair_encBits,
            dropFrame_encPair_encBits, PMF.map_comp]
          congr 1; funext ct
          have hof_snoc : List.ofFn (Fin.snoc (α := fun _ => List Bool × List Bool) v (m, ct)) =
              lst ++ [(m, ct)] := by
            apply List.ext_getElem (by simp [lst])
            intro i hi _
            simp only [List.getElem_ofFn]
            by_cases hlt : i < r + 1
            · rw [List.getElem_append_left (by simp [lst, hlt])]
              have : (⟨i, by omega⟩ : Fin (r + 1 + 1)) = (⟨i, hlt⟩ : Fin (r + 1)).castSucc := rfl
              rw [this, Fin.snoc_castSucc]; simp only [lst, List.getElem_ofFn]
            · have hi_eq : i = r + 1 := by simp at hi; omega
              subst hi_eq
              rw [List.getElem_append_right (by simp [lst])]
              have : (⟨r + 1, by omega⟩ : Fin (r + 1 + 1)) = Fin.last (r + 1) := rfl
              rw [this, Fin.snoc_last]; simp [lst]
          have hlast_s : (List.ofFn (Fin.snoc (α :=
            fun _ => List Bool × List Bool) v (m, ct))).getLast
              (by simp) = (m, ct) := by
            simpa only [hof_snoc] using List.getLast_append_singleton lst
          have hdrop_s : (List.ofFn (Fin.snoc (α :=
            fun _ => List Bool × List Bool) v (m, ct))).dropLast
              = lst := by
            rw [hof_snoc]; exact List.dropLast_concat
          dsimp only [Function.comp_apply]
          rw [hlast_s, hdrop_s]
      -- Now evaluate `chooseChallenge` for `k0 = 0` and `k0 = r + 1`.
      intro k0
      have hch_eval (x : List Bool) :
          ((QuantumChannelQPT.ofProbComp chooseProg hchoose_ppt).eval x (QuantumState.zero 0)).bind
            (fun ⟨chOut, ρc⟩ =>
              let m₀ := unframe chOut
              let rest := dropFrame chOut
              let m₁ := unframe rest
              let cls' := dropFrame rest
              if m₀.length = m₁.length then
                (S.enc.eval (encPair encBits encBits (sk, if b then m₁ else m₀))).bind fun ctStar =>
                  (bindIterate 0
                    (S.oracleStep (QuantumChannelQPT.ofProbComp queryProg hquery_ppt) sk)
                    (encPair encBits encBits (ctStar, cls'), ⟨_, ρc⟩)).bind fun st2 =>
                    fin.evalBit st2.1 st2.2.2
              else PMF.pure false) =
          (ProbComp.eval (chooseProg x)).bind fun chOut =>
            let m₀ := unframe chOut
            let rest := dropFrame chOut
            let m₁ := unframe rest
            let cls' := dropFrame rest
            if m₀.length = m₁.length then
              (S.enc.eval (encPair encBits encBits (sk, if b then m₁ else m₀))).bind fun ctStar =>
                fin.evalBit (encPair encBits encBits (ctStar, cls')) (QuantumState.zero 0)
            else PMF.pure false := by
        have h := congrArg
          (fun μ => μ.bind fun p : List Bool × (n : ℕ) × QuantumState n =>
            let m₀ := unframe p.1
            let rest := dropFrame p.1
            let m₁ := unframe rest
            let cls' := dropFrame rest
            if m₀.length = m₁.length then
              (S.enc.eval (encPair encBits encBits (sk, if b then m₁ else m₀))).bind fun ctStar =>
                (bindIterate 0 (S.oracleStep (QuantumChannelQPT.ofProbComp queryProg hquery_ppt) sk)
                  (encPair encBits encBits (ctStar, cls'), p.2)).bind fun st2 =>
                  fin.evalBit st2.1 st2.2.2
            else PMF.pure false)
          (QuantumChannelQPT.eval_ofProbComp_sigma chooseProg hchoose_ppt x (QuantumState.zero 0))
        simp only [PMF.bind_map, Function.comp_def, bindIterate_zero, PMF.pure_bind] at h ⊢
        exact h
      cases k0 with
      | zero =>
        rw [bindIterate_zero, PMF.pure_bind, hch_eval]
        dsimp only [chooseProg]
        rw [all_id_encUnary, ite_eq_left rfl, encUnary_apply, List.length_replicate,
          ProbComp.eval_bind, BitString.eval_sampleList, PMF.bind_bind]
        have hiid0 : PMF.iid pairDist 0 = PMF.pure Fin.elim0 := by
          ext v
          rw [PMF.iid_apply, PMF.pure_apply, Finset.univ_eq_empty, Finset.prod_empty]
          have : v = Fin.elim0 := funext fun i => Fin.elim0 i
          simp [this]
        rw [hiid0, PMF.pure_bind]
        refine pmf_bind_congr_support _ _ _ fun mStar hmStar => ?_
        have hmlen : mStar.length = lam := by
          rw [BitString.uniformList, PMF.mem_support_map_iff] at hmStar
          obtain ⟨v, -, rfl⟩ := hmStar; exact List.length_ofFn
        rw [ProbComp.eval_pure, PMF.pure_bind]
        simp only [unframe_encPair_encBits, dropFrame_encPair, encBits_apply, List.length_replicate,
          hmlen, ↓reduceIte, List.ofFn_zero]
      | succ r =>
        rw [hiter_pos r, PMF.bind_map]
        congr 1; funext pairs
        dsimp only [Function.comp_apply]
        rw [hch_eval]
        dsimp only [chooseProg]
        set lst := List.ofFn pairs
        rw [all_id_encPair, ite_eq_right Bool.false_ne_true]
        simp only [unframe_encPair_encBits, dropFrame_encPair_encBits, encSt, decSt.decode_enc]
        have hre : lst.dropLast ++ [lst.getLast (by simp [lst])] = lst :=
          List.dropLast_append_getLast (by simp [lst])
        rw [hre, ProbComp.eval_bind, BitString.eval_sampleList, PMF.bind_bind]
        refine pmf_bind_congr_support _ _ _ fun mStar hmStar => ?_
        have hmlen : mStar.length = lam := by
          rw [BitString.uniformList, PMF.mem_support_map_iff] at hmStar
          obtain ⟨v, -, rfl⟩ := hmStar; exact List.length_ofFn
        rw [ProbComp.eval_pure, PMF.pure_bind]
        simp only [unframe_encPair_encBits, dropFrame_encPair, encBits_apply, List.length_replicate,
          hmlen, ↓reduceIte]
        rfl
    rw [hiter (t.eval lam)]
    refine pmf_bind_congr_support _ _ _ fun pairs hpairs => ?_
    have hp_b : ∀ p ∈ List.ofFn pairs, (encPair encBits encBits p).length ≤
      B.L_pair (n_in lam) := by
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      have hm : pairs i ∈ pairDist.support := by
        rw [PMF.mem_support_iff, PMF.iid_apply] at hpairs
        rw [PMF.mem_support_iff]
        intro h0; exact hpairs (Finset.prod_eq_zero (Finset.mem_univ i) h0)
      simp only [pairDist, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hm
      obtain ⟨m, hm_supp, ct, hct_supp, hpeq⟩ := hm
      have hmlen : m.length = lam := by
        rw [BitString.uniformList, PMF.mem_support_map_iff] at hm_supp
        obtain ⟨v, -, rfl⟩ := hm_supp; exact List.length_ofFn
      rw [← hpeq]
      exact le_trans (B.pair_bound lam sk m ct hsk hmlen hct_supp)
        (B.mono_L_pair (by dsimp [n_in]; omega))
    congr 1; funext mStar; congr 1; funext ctStar
    exact hfin lam (List.ofFn pairs) mStar ctStar (List.length_ofFn) hp_b
  -- Match `b = false` to `MixedOWSG.oneWay` and bound `b = true` by `2^{-lam}`.
  have hfalse_eq (lam : ℕ) :
      ((B.keyGen.eval (encUnary lam)).bind fun k =>
        (PMF.iid (B.stateGen.eval (encPair encUnary encBits (lam, k))) (t.eval lam)).bind
          fun copies =>
            (A.eval (encUnary lam) (QuantumState.tensorTuple copies)).bind fun k' =>
              (B.stateGen.eval (encPair encUnary encBits (lam, k))).bind fun ϕ =>
                B.ver.evalBit (encPair encUnary encBits (lam, k')) ϕ) =
      S.indCpaGame Adv lam false := by
    rw [hgame_eq lam false, B.eval_keyGen lam, PMF.bind_map]
    refine pmf_bind_congr_support _ _ _ fun sk hsk => ?_
    dsimp only [Function.comp_apply]
    rw [← PMF.bind_bind, iid_stateGen_tensorTuple_eq S.gen S.enc S.dec id id B lam (t.eval lam) sk
      hsk A, PMF.bind_bind]
    congr 1; funext pairs
    rw [PMF.bind_comm, B.eval_stateGen lam (BitString.padWord (B.L_key lam) sk), unframe_padWord,
      PMF.bind_bind]
    refine pmf_bind_congr_support _ _ _ fun mStar hmStar => ?_
    have hmlen : mStar.length = lam := by
      rw [BitString.uniformList, PMF.mem_support_map_iff] at hmStar
      obtain ⟨v, -, rfl⟩ := hmStar; exact List.length_ofFn
    rw [PMF.bind_map]
    refine pmf_bind_congr_support _ _ _ fun ctStar hctStar => ?_
    dsimp only [Function.comp_apply, Bool.false_eq_true, ↓reduceIte]
    have hraw_len : (BitString.padWord
        (B.L_pair (encPair encUnary encBits (lam, BitString.padWord (B.L_key lam) sk)).length)
        (encPair encBits encBits (mStar, ctStar))).length =
        2 * B.L_pair (encPair encUnary encBits (lam, BitString.padWord (B.L_key lam) sk)).length
          + 1 := by
      apply BitString.length_padWord
      exact le_trans (B.pair_bound lam sk mStar ctStar hsk hmlen hctStar)
        (B.mono_L_pair (by simp [encUnary_apply]; omega))
    congr 1; funext k'
    rw [dite_eq_left hraw_len, B.evalBit_ver_ofBits lam k']
    dsimp only
    rw [unframe_padWord, unframe_encPair_encBits, dropFrame_encPair_encBits]
    rfl
  have htrue_le (lam : ℕ) : (S.indCpaGame Adv lam true true).toReal ≤ (1 / 2 : ℝ) ^ lam := by
    rw [hgame_eq lam true]
    have hinner (sk : List Bool) (pairs : Fin (t.eval lam) → List Bool × List Bool) :
        (((BitString.uniformList lam).bind fun mStar =>
          (S.enc.eval (encPair encBits encBits (sk, List.replicate lam false))).bind fun ctStar =>
            let flat := ((List.ofFn pairs).map fun p => BitString.padWord (B.L_pair (n_in lam))
              (encPair encBits encBits p)).flatten
            (A.eval (encUnary lam) (QuantumState.ofBits flat)).bind fun k' =>
              (S.dec.eval (encPair encBits encBits (unframe k', ctStar))).map fun m' =>
                decide (m' = mStar)) true).toReal ≤ (1 / 2 : ℝ) ^ lam := by
      let flat := ((List.ofFn pairs).map fun p => BitString.padWord (B.L_pair (n_in lam))
        (encPair encBits encBits p)).flatten
      let μ : PMF (List Bool) :=
        (S.enc.eval (encPair encBits encBits (sk, List.replicate lam false))).bind fun ctStar =>
          (A.eval (encUnary lam) (QuantumState.ofBits flat)).bind fun k' =>
            S.dec.eval (encPair encBits encBits (unframe k', ctStar))
      have heq :
          ((BitString.uniformList lam).bind fun mStar =>
            (S.enc.eval (encPair encBits encBits (sk, List.replicate lam false))).bind fun ctStar =>
              (A.eval (encUnary lam) (QuantumState.ofBits flat)).bind fun k' =>
                (S.dec.eval (encPair encBits encBits (unframe k', ctStar))).map fun m' =>
                  decide (m' = mStar)) =
          (BitString.uniformList lam).bind fun mStar =>
            μ.map fun m' => decide (m' = mStar) := by
        congr 1; funext mStar
        simp only [μ, PMF.map_bind]
      rw [heq]
      exact prob_eq_uniform_le_inv_two_pow lam μ
    have hall : S.indCpaGame Adv lam true true ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ lam) := by
      rw [hgame_eq lam true, PMF.bind_apply]
      calc ∑' sk, S.gen.eval (encUnary lam) sk * _
          ≤ ∑' sk, S.gen.eval (encUnary lam) sk * ENNReal.ofReal ((1 / 2 : ℝ) ^ lam) := by
            refine tsum_le_tsum fun sk => mul_le_mul_of_nonneg_left ?_ zero_le
            rw [PMF.bind_apply]
            calc ∑' pairs, _ * _ ≤ ∑' pairs, _ * ENNReal.ofReal ((1 / 2 : ℝ) ^ lam) := by
                  refine tsum_le_tsum fun pairs => mul_le_mul_of_nonneg_left ?_ zero_le
                  exact (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _)
                    (by positivity)).mpr (hinner sk pairs)
              _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ lam) := by
                  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ lam) := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (by rwa [hgame_eq lam true] at hall)
  have hAdv_res : Adv.HasPolyResource true := by
    let pCls : Polynomial ℕ :=
      Polynomial.C 4 * Polynomial.X + Polynomial.C 4 +
        (t + Polynomial.C 1) * (Polynomial.C 6 * Polynomial.X + Polynomial.C 3) + Polynomial.C 10
    refine QSKEIndCpaAdversary.hasPolyResource_of_q₂_zero (fun _ => rfl)
      Polynomial.X pCls 0 ?_ ?_
    · intro lam Lc Wq k hk cls q hr
      have ht_le : t.eval lam ≤ t.eval (lam + Lc + Wq) := by
        rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
        exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) i)
      have hinv : ∀ r ≤ t.eval lam, ∀ c q',
          IndCpaReachPre true Adv.queryStep lam Lc Wq r c q' →
            q' = 0 ∧ (r = 0 ∧ c = encUnary lam ∨
              ∃ ct mPrev pairs, c = encPair encBits encBits (ct, encSt (lam, (mPrev, pairs))) ∧
                ct.length ≤ Lc ∧ mPrev.length = lam ∧ pairs.length + 1 = r ∧
                ∀ p ∈ pairs, p.1.length = lam ∧ p.2.length ≤ Lc) := by
        intro r
        induction r with
        | zero =>
          intro _ c q' h0; cases h0; exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
        | succ r ih =>
          intro hr' c q' hstep
          cases hstep with
          | @step _ cls0 q0 out0 ρ0 ρ0' hprev hmem ct wct hct =>
            simp only [↓reduceIte] at hct ⊢
            obtain ⟨hq0, h0⟩ := ih (by omega) cls0 q0 hprev
            subst hq0
            have hq' : Adv.queryStep.outWidth cls0.length 0 = 0 :=
              QuantumChannelQPT.outWidth_ofProbComp _ _ _ _
            have hout := QuantumChannelQPT.mem_support_ofProbComp hmem
            rcases h0 with ⟨hr0, rfl⟩ | ⟨ct0, mPrev, pairs, rfl, hct0, hmPrev, hpairs, hall⟩
            · subst hr0
              dsimp only [queryProg] at hout
              rw [all_id_encUnary, ite_eq_left rfl, encUnary_apply, List.length_replicate,
                ProbComp.eval_bind, BitString.eval_sampleList, PMF.mem_support_bind_iff] at hout
              obtain ⟨m, hm_mem, hout⟩ := hout
              rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
              subst hout
              refine ⟨hq', Or.inr ⟨ct, m, [], by rw [dropFrame_encPair_encBits], hct,
                BitString.length_of_mem_support_uniformList hm_mem, rfl,
                fun _ h => by cases h⟩⟩
            · dsimp only [queryProg] at hout
              rw [all_id_encPair, ite_eq_right Bool.false_ne_true] at hout
              simp only [unframe_encPair_encBits, dropFrame_encPair_encBits, encSt,
                decSt.decode_enc] at hout
              rw [ProbComp.eval_bind, BitString.eval_sampleList, PMF.mem_support_bind_iff] at hout
              obtain ⟨m, hm_mem, hout⟩ := hout
              rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
              subst hout
              refine ⟨hq', Or.inr ⟨ct, m, pairs ++ [(mPrev, ct0)],
                by rw [dropFrame_encPair_encBits], hct,
                BitString.length_of_mem_support_uniformList hm_mem, by simp [hpairs],
                fun p hp => ?_⟩⟩
              simp only [List.mem_append, List.mem_singleton] at hp
              rcases hp with hp | rfl
              · exact hall p hp
              · exact ⟨hmPrev, hct0⟩
      have hq1 : Adv.q₁ lam = t.eval lam := rfl
      obtain ⟨hq0, hshape⟩ := hinv k (by omega) cls q hr
      refine ⟨?_, by simp [hq0], fun hlt ρ out ρ' hmem => ?_⟩
      · rcases hshape with ⟨_, rfl⟩ | ⟨ct, mPrev, pairs, rfl, hct, hmPrev, hpairs, hall⟩
        · simp only [encUnary_apply, List.length_replicate, pCls, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          omega
        · have hlist := length_encList_pairBits_le_mul pairs lam Lc
            (fun p hp => ⟨(hall p hp).1.le, (hall p hp).2⟩)
          have hst_len : (encPair encBits encBits (ct, encSt (lam, (mPrev, pairs)))).length ≤
              2 * Lc + 1 + (2 * lam + 1 + (2 * mPrev.length + 1 +
                pairs.length * (4 * lam + 2 * Lc + 3))) := by
            simp only [encSt, length_encPair, encBits_apply, encUnary_apply, List.length_replicate]
            omega
          have hmul_le : pairs.length * (4 * lam + 2 * Lc + 3) ≤
              (t.eval (lam + Lc + Wq) + 1) * (6 * (lam + Lc + Wq) + 3) :=
            Nat.mul_le_mul (by omega) (by omega)
          simp only [pCls, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          omega
      · have hout := QuantumChannelQPT.mem_support_ofProbComp hmem
        rcases hshape with ⟨_, rfl⟩ | ⟨ct, mPrev, pairs, rfl, _, _, _, _⟩
        · dsimp only [queryProg] at hout
          rw [all_id_encUnary, ite_eq_left rfl, encUnary_apply, List.length_replicate,
            ProbComp.eval_bind, BitString.eval_sampleList, PMF.mem_support_bind_iff] at hout
          obtain ⟨m, hm_mem, hout⟩ := hout
          rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
          subst hout
          rw [unframe_encPair_encBits, BitString.length_of_mem_support_uniformList hm_mem]; simp
        · dsimp only [queryProg] at hout
          rw [all_id_encPair, ite_eq_right Bool.false_ne_true] at hout
          simp only [dropFrame_encPair_encBits, encSt, decSt.decode_enc] at hout
          rw [ProbComp.eval_bind, BitString.eval_sampleList, PMF.mem_support_bind_iff] at hout
          obtain ⟨m, hm_mem, hout⟩ := hout
          rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
          subst hout
          rw [unframe_encPair_encBits, BitString.length_of_mem_support_uniformList hm_mem]; simp
    · intro lam Lc Wq cls q hr ρ chOut ρc hmem _
      have hout := QuantumChannelQPT.mem_support_ofProbComp hmem
      have hshape_lam : cls = encUnary lam ∨
          ∃ ct mPrev pairs, cls = encPair encBits encBits (ct, encSt (lam, (mPrev, pairs))) := by
        have hinv0 : ∀ r c q', IndCpaReachPre true Adv.queryStep lam Lc Wq r c q' →
            c = encUnary lam ∨
              ∃ ct mPrev pairs, c = encPair encBits encBits (ct, encSt (lam, (mPrev, pairs))) := by
          intro r; induction r with
          | zero => intro c q' h0; cases h0; exact Or.inl rfl
          | succ r ih =>
            intro c q' hstep
            cases hstep with
            | @step _ cls0 q0 out0 ρ0 ρ0' hprev hmem0 ct wct hct =>
              have ho := QuantumChannelQPT.mem_support_ofProbComp hmem0
              rcases ih cls0 q0 hprev with rfl | ⟨ct0, mPrev, pairs, rfl⟩
              · dsimp only [queryProg] at ho
                rw [all_id_encUnary, ite_eq_left rfl, encUnary_apply, List.length_replicate,
                  ProbComp.eval_bind, PMF.mem_support_bind_iff] at ho
                obtain ⟨m, _, ho⟩ := ho
                rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at ho
                subst ho
                exact Or.inr ⟨ct, m, [], by simp only [↓reduceIte, dropFrame_encPair_encBits]⟩
              · dsimp only [queryProg] at ho
                rw [all_id_encPair, ite_eq_right Bool.false_ne_true] at ho
                simp only [unframe_encPair_encBits, dropFrame_encPair_encBits, encSt,
                  decSt.decode_enc] at ho
                rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at ho
                obtain ⟨m, _, ho⟩ := ho
                rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at ho
                subst ho
                exact Or.inr ⟨ct, m, pairs ++ [(mPrev, ct0)],
                  by simp only [↓reduceIte, dropFrame_encPair_encBits]; rfl⟩
        exact hinv0 (t.eval lam) cls q hr
      rcases hshape_lam with rfl | ⟨ct, mPrev, pairs, rfl⟩
      · dsimp only [chooseProg] at hout
        rw [all_id_encUnary, ite_eq_left rfl, encUnary_apply, List.length_replicate,
          ProbComp.eval_bind, BitString.eval_sampleList, PMF.mem_support_bind_iff] at hout
        obtain ⟨mStar, hm, hout⟩ := hout
        rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
        subst hout
        rw [unframe_encPair_encBits, BitString.length_of_mem_support_uniformList hm]; simp
      · dsimp only [chooseProg] at hout
        rw [all_id_encPair, ite_eq_right Bool.false_ne_true] at hout
        simp only [dropFrame_encPair_encBits, encSt, decSt.decode_enc] at hout
        rw [ProbComp.eval_bind, BitString.eval_sampleList, PMF.mem_support_bind_iff] at hout
        obtain ⟨mStar, hm, hout⟩ := hout
        rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
        subst hout
        rw [unframe_encPair_encBits, BitString.length_of_mem_support_uniformList hm]; simp
  have hsum_negl := (S.indCpa Adv hAdv_res).add
    (negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1))
  intro deg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hsum_negl deg)
    (Filter.Eventually.of_forall fun _ => zero_le)
    (Filter.Eventually.of_forall fun lam => mul_le_mul_of_nonneg_left ?_ zero_le)
  dsimp only [Pi.add_apply]
  rw [hfalse_eq lam, ← NNReal.coe_le_coe]
  have htoR : ∀ a : ENNReal, (a.toNNReal : ℝ) = a.toReal := fun _ => rfl
  simp only [NNReal.coe_add, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    htoR, Real.coe_toNNReal _ (abs_nonneg _)]
  linarith [neg_le_abs ((S.indCpaGame Adv lam true true).toReal -
    (S.indCpaGame Adv lam false true).toReal), htrue_le lam]

/-- Helper QPT sampler producing `t(λ)` independent `(m_i, ct_i)` pairs with `m_i ← {0,1}^λ` and
`ct_i ← enc(pk, m_i)`. -/
private theorem exists_pairSampleListQPT (enc : ClassicalQPT) (t : Polynomial ℕ) :
    ∃ Q : ClassicalQPT, ∀ (lam : ℕ) (pk : List Bool),
      Q.eval (encPair encUnary encBits (lam, pk)) =
        (PMF.iid ((BitString.uniformList lam).bind fun m =>
          (enc.eval (encPair encBits encBits (pk, m))).map fun ct => (m, ct)) (t.eval lam)).map
          fun pairs => encList (encPair encBits encBits) (List.ofFn pairs) := by
  obtain ⟨cw, dw, hpbW⟩ := exists_poly_bound enc.polyTime_width
  let W (n : ℕ) : ℕ := cw * (2 * n + 1 + n + 1) ^ dw
  have hW_pt : ComputableInPolyTime W encUnary encUnary := by
    have hn := ComputableInPolyTime.id' (encIn := encUnary)
    have harg :=
      ((((ComputableInPolyTime.const 2).unary_mul' hn).unary_add' (.const 1)).unary_add'
        hn).unary_add' (.const 1)
    exact (ComputableInPolyTime.const cw).unary_mul' ((ComputableInPolyTime.unary_pow dw).comp harg)
  let stepProg (p : ℕ × List Bool) (acc : List (List Bool × List Bool)) :
      WordOracleComp DeviceOp (List (List Bool × List Bool)) := do
    let m ← ProbOracleComp.sample (BitString.sampleList p.1)
    let inp := encPair encBits encBits (p.2, m)
    let ct ← shiftProgram 0 (enc.width inp.length) (enc.program inp)
    resetRange 0 (W (encPair encUnary encBits p).length)
    pure (acc ++ [(m, ct)])
  let prog (p : ℕ × List Bool) : WordOracleComp DeviceOp (List Bool) :=
    (encList (encPair encBits encBits)) <$> OracleComp.iterate (t.eval p.1) (stepProg p) []
  have hprog_pt : IsOraclePPTOn (Operation :=
    DeviceOp) (encPair encUnary encBits) encBits prog := by
    have hstep_pt : IsOraclePPTOn (Operation := DeviceOp)
        (encPair (encPair encUnary encBits) (encList (encPair encBits encBits)))
        (encList (encPair encBits encBits)) (fun q => stepProg q.1 q.2) := by
      have hp := ComputableInPolyTime.fst (encPair encUnary encBits)
        (encList (encPair encBits encBits))
      have hlam := (ComputableInPolyTime.fst encUnary encBits).comp hp
      have hs1 : IsOraclePPTOn (Operation := DeviceOp)
          (encPair (encPair encUnary encBits) (encList (encPair encBits encBits))) encBits
          (fun q => ProbOracleComp.sample (BitString.sampleList q.1.1)) :=
        hlam.sampleList.isOraclePPTOn
      have hs2 : IsOraclePPTOn (Operation := DeviceOp)
          (encPair (encPair (encPair encUnary encBits) (encList (encPair encBits encBits))) encBits)
          encBits (fun r =>
            let inp := encPair encBits encBits (r.1.1.2, r.2)
            shiftProgram 0 (enc.width inp.length) (enc.program inp)) := by
        have hr1 := ComputableInPolyTime.fst
          (encPair (encPair encUnary encBits) (encList (encPair encBits encBits))) encBits
        have hpk := (ComputableInPolyTime.snd encUnary encBits).comp (hp.comp hr1)
        have hm := ComputableInPolyTime.snd
          (encPair (encPair encUnary encBits) (encList (encPair encBits encBits))) encBits
        have hinp := ComputableInPolyTime.encoding_comp (hpk.prod hm)
        exact isOraclePPTOn_shiftProgram enc.oraclePPT hinp (.const 0)
          (enc.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hinp))
      let e0 := encPair (encPair encUnary encBits) (encList (encPair encBits encBits))
      let e1 := encPair e0 encBits
      let e2 := encPair e1 encBits
      let e3 := encPair e2 encUnit
      have hs3 : IsOraclePPTOn (Operation := DeviceOp) e2 encUnit
          (fun s => resetRange 0 (W (encPair encUnary encBits s.1.1.1).length)) := by
        have hp' := hp.comp ((ComputableInPolyTime.fst e0 encBits).comp
          (ComputableInPolyTime.fst e1 encBits))
        exact isOraclePPTOn_resetRange (.const 0)
          (hW_pt.comp (ComputableInPolyTime.length_bits.comp
            (ComputableInPolyTime.encoding_comp hp')))
      have hs4 : IsOraclePPTOn (Operation := DeviceOp) e3 (encList (encPair encBits encBits))
          (fun u => pure (u.1.1.1.2 ++ [(u.1.1.2, u.1.2)])) := by
        have hu1 := ComputableInPolyTime.fst e2 encUnit
        have hct := (ComputableInPolyTime.snd e1 encBits).comp hu1
        have hu2 := (ComputableInPolyTime.fst e1 encBits).comp hu1
        have hm := (ComputableInPolyTime.snd e0 encBits).comp hu2
        have hacc := (ComputableInPolyTime.snd (encPair encUnary encBits)
          (encList (encPair encBits encBits))).comp ((ComputableInPolyTime.fst e0 encBits).comp hu2)
        have hsing : ComputableInPolyTime (fun q : List Bool × List Bool => [q])
            (encPair encBits encBits) (encList (encPair encBits encBits)) :=
          (ComputableInPolyTime.cons (encPair encBits encBits)).comp
            ((ComputableInPolyTime.id' (encIn := encPair encBits encBits)).prod (.const []))
        exact ((ComputableInPolyTime.listAppend (encPair encBits encBits)).comp
          (hacc.prod (hsing.comp (hm.prod hct)))).isOraclePPTOn
      exact hs1.bind_with (hs2.bind_with (hs3.bind_with hs4))
    obtain ⟨ce, de, hce⟩ := enc.oraclePPT.length_le
    let gStep (p : ℕ × List Bool) : ℕ :=
      let n := (encPair encUnary encBits p).length
      2 * (2 * n + 1 + ce * (3 * n + 2) ^ de) + 3
    have hg_pb : PolyBounded (fun p : ℕ × List Bool => (encPair encUnary encBits p).length)
        gStep := by
      refine ⟨fun n => 2 * (2 * n + 1 + ce * (3 * n + 2) ^ de) + 3, ?_, fun _ => le_rfl⟩
      rw [polynomiallyBounded_iff_le]
      refine ⟨4 + 5 + ce * 3 ^ de * 2, de + 1, fun n => ?_⟩
      have h1 : 1 ≤ (n + 1) ^ (de + 1) := one_le_pow₀ (by omega)
      have h2 : n ≤ (n + 1) ^ (de + 1) :=
        le_trans (Nat.le_succ n) (Nat.le_self_pow (by omega) _)
      have h3 : (3 * n + 2) ^ de ≤ 3 ^ de * (n + 1) ^ (de + 1) := by
        calc (3 * n + 2) ^ de ≤ (3 * (n + 1)) ^ de := Nat.pow_le_pow_left (by omega) de
          _ = 3 ^ de * (n + 1) ^ de := Nat.mul_pow _ _ _
          _ ≤ 3 ^ de * (n + 1) ^ (de + 1) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      have h4 : 2 * ce * (3 * n + 2) ^ de ≤ 2 * ce * (3 ^ de * (n + 1) ^ (de + 1)) :=
        Nat.mul_le_mul_left (2 * ce) h3
      linarith
    have hiter := IsOraclePPTOn.iterateWith_of_bounded_growth
      (Operation := DeviceOp) (input := encPair encUnary encBits)
      (stateEncoding := encList (encPair encBits encBits))
      (count := fun p : ℕ × List Bool => t.eval p.1)
      (initial := fun _ : ℕ × List Bool => ([] : List (List Bool × List Bool)))
      (step := stepProg)
      ((computableInPolyTime_poly_eval t).comp (ComputableInPolyTime.fst encUnary encBits))
      (ComputableInPolyTime.const (encOut := encList (encPair encBits encBits)) [])
      hstep_pt hg_pb
      (fun p acc next hnext => by
        obtain ⟨m, hm, hnext1⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        obtain ⟨ct, hct, hnext2⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext1
        obtain ⟨_, -, hnext3⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext2
        have hnext_eq := OracleComp.eq_of_mem_supportWith_pure hnext3
        subst hnext_eq
        have hmlen : m.length = p.1 := by
          change m ∈ OracleComp.support (ProbOracleComp.sample (BitString.sampleList p.1)) at hm
          rw [ProbOracleComp.support_sample, BitString.eval_sampleList,
            BitString.uniformList, PMF.mem_support_map_iff] at hm
          obtain ⟨v, -, rfl⟩ := hm; exact List.length_ofFn
        obtain ⟨State, oracle, s0, s1, hrun⟩ := ProbOracleComp.mem_support_iff_exists.mp hct
        rw [← ProbOracleComp.runWith_eq_run_interpret] at hrun
        have hct_len : ct.length ≤ ce * ((encPair encBits encBits (p.2, m)).length + 1) ^ de := by
          rw [shiftProgram_eq, ProbOracleComp.runWith_interpret_sumHandler] at hrun
          exact hce (encPair encBits encBits (p.2, m)) State _ s0 s1 ct hrun
        have hlen_app (l : List (List Bool × List Bool)) (a : List Bool × List Bool) :
            (encList (encPair encBits encBits) (l ++ [a])).length ≤
              (encList (encPair encBits encBits) l).length +
                2 * (encPair encBits encBits a).length + 3 := by
          rw [encList_append, encList_cons, encList_nil, List.append_nil, List.length_append,
            length_frame]
          omega
        have hlam_le : p.1 ≤ (encPair encUnary encBits p).length := by simp [encUnary_apply]; omega
        have hpk_le : p.2.length ≤ (encPair encUnary encBits p).length := by simp
        have harg : (encPair encBits encBits (p.2, m)).length + 1 ≤
            3 * (encPair encUnary encBits p).length + 2 := by
          rw [length_encPair, encBits_apply, encBits_apply]; dsimp only; omega
        have hct_b : ct.length ≤ ce * (3 * (encPair encUnary encBits p).length + 2) ^ de :=
          le_trans hct_len (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left harg de))
        have hpair_b : (encPair encBits encBits (m, ct)).length ≤
            2 * (encPair encUnary encBits p).length + 1 +
              ce * (3 * (encPair encUnary encBits p).length + 2) ^ de := by
          rw [length_encPair, encBits_apply, encBits_apply]; dsimp only; omega
        have := hlen_app acc (m, ct)
        dsimp only [gStep]; omega)
    exact hiter.map_with (ComputableInPolyTime.encoding_comp
      (ComputableInPolyTime.snd (encPair encUnary encBits) (encList (encPair encBits encBits))))
  obtain ⟨Q, hQ⟩ := exists_classicalQPT_ofOraclePPTOn W hW_pt prog hprog_pt
  refine ⟨Q, fun lam pk => ?_⟩
  rw [hQ (lam, pk)]
  dsimp only [prog]
  set pairDist : PMF (List Bool × List Bool) :=
    (BitString.uniformList lam).bind fun m =>
      (enc.eval (encPair encBits encBits (pk, m))).map fun ct => (m, ct)
  have hiter_eval : ∀ k0 : ℕ,
      ProbOracleComp.runWith (qHandler (W (encPair encUnary encBits (lam, pk)).length))
        (OracleComp.iterate k0 (stepProg (lam, pk)) [])
        (zeroDevice (W (encPair encUnary encBits (lam, pk)).length)) =
      (PMF.iid pairDist k0).map fun pairs =>
        (List.ofFn pairs, zeroDevice (W (encPair encUnary encBits (lam, pk)).length)) := by
    intro k0
    induction k0 with
    | zero =>
      simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure]
      have hiid0 : PMF.iid pairDist 0 = PMF.pure Fin.elim0 := by
        ext v
        rw [PMF.iid_apply, PMF.pure_apply, Finset.univ_eq_empty, Finset.prod_empty]
        have : v = Fin.elim0 := funext fun i => Fin.elim0 i
        simp [this]
      rw [hiid0, pmf_map_pure]; simp
    | succ k0 ih =>
      rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, ih, PMF.bind_map]
      have hiid_s : PMF.iid pairDist (k0 + 1) =
          (PMF.iid pairDist k0).bind fun v =>
            pairDist.map fun y => Fin.snoc (α := fun _ => List Bool × List Bool) v y := by
        ext w
        rw [PMF.iid_apply, PMF.bind_apply, Fin.prod_univ_castSucc]
        have hinner (v : Fin k0 → List Bool × List Bool) :
            (pairDist.map fun y => Fin.snoc (α := fun _ => List Bool × List Bool) v y) w =
            if v = (fun i : Fin k0 => w i.castSucc) then pairDist (w (Fin.last k0)) else 0 := by
          rw [PMF.map_apply]
          by_cases hv : v = fun i : Fin k0 => w i.castSucc
          · subst hv
            have hsnoc : Fin.snoc (α := fun _ => List Bool × List Bool)
                (fun i : Fin k0 => w i.castSucc) (w (Fin.last k0)) = w := by
              funext i; refine Fin.lastCases ?_ ?_ i <;> simp
            rw [ite_eq_left rfl, tsum_eq_single (w (Fin.last k0))]
            · rw [hsnoc, ite_eq_left rfl]
            · intro y hy; rw [ite_eq_right]; intro heq
              have := congrFun heq (Fin.last k0); simp at this; exact hy this.symm
          · rw [ite_eq_right hv, tsum_eq_zero_iff]; intro y; rw [ite_eq_right]; intro heq
            apply hv; funext i
            have := congrFun heq i.castSucc; simpa using this.symm
        simp_rw [hinner]
        rw [tsum_eq_single (fun i : Fin k0 => w i.castSucc)]
        · simp [PMF.iid_apply]
        · intro b hb; rw [ite_eq_right hb, mul_zero]
      rw [hiid_s, PMF.map_bind]
      congr 1; funext v
      dsimp only [Function.comp_apply, stepProg]
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, BitString.eval_sampleList,
        PMF.bind_map, PMF.map_comp]
      dsimp only [pairDist]
      rw [PMF.map_bind]
      refine pmf_bind_congr_support _ _ _ fun m hm => ?_
      have hmlen : m.length = lam := by
        rw [BitString.uniformList, PMF.mem_support_map_iff] at hm
        obtain ⟨u, -, rfl⟩ := hm; exact List.length_ofFn
      dsimp only [Function.comp_apply]
      have hlam_le : lam ≤ (encPair encUnary encBits (lam, pk)).length := by
        simp [encUnary_apply]; omega
      have hpk_le : pk.length ≤ (encPair encUnary encBits (lam, pk)).length := by simp
      have hw_le : enc.width (encPair encBits encBits (pk, m)).length ≤
          W (encPair encUnary encBits (lam, pk)).length := by
        have h1 := hpbW (encPair encBits encBits (pk, m)).length
        rw [encUnary_apply, List.length_replicate] at h1
        have harg : (encPair encBits encBits (pk, m)).length + 1 ≤
            2 * (encPair encUnary encBits (lam, pk)).length + 1 +
              (encPair encUnary encBits (lam, pk)).length + 1 := by
          simp; omega
        exact le_trans h1 (Nat.mul_le_mul_left cw (Nat.pow_le_pow_left harg dw))
      have hdw : 0 + enc.width (encPair encBits encBits (pk, m)).length ≤
          W (encPair encUnary encBits (lam, pk)).length := by omega
      conv_lhs => rw [ProbOracleComp.runWith_bind, ← productDevice_zero hdw,
        runWith_shiftProgram_product hdw, PMF.bind_map]
      rw [ClassicalQPT.eval_eq, PMF.map_comp, PMF.map_comp, ← PMF.bind_pure_comp]
      congr 1; funext p
      dsimp only [Function.comp_apply]
      rw [ProbOracleComp.runWith_bind, runWith_resetRange_eq_zeroDevice, PMF.pure_bind,
        ProbOracleComp.runWith_pure]
      have hof_snoc : List.ofFn (Fin.snoc (α := fun _ => List Bool × List Bool) v (m, p.1)) =
          List.ofFn v ++ [(m, p.1)] := by
        apply List.ext_getElem (by simp)
        intro i hi _
        simp only [List.getElem_ofFn]
        by_cases hlt : i < k0
        · rw [List.getElem_append_left (by simp [hlt])]
          have : (⟨i, by omega⟩ : Fin (k0 + 1)) = (⟨i, hlt⟩ : Fin k0).castSucc := rfl
          rw [this, Fin.snoc_castSucc]; simp only [List.getElem_ofFn]
        · have hi_eq : i = k0 := by simp at hi; omega
          rcases hi_eq with rfl
          rw [List.getElem_append_right (by simp)]
          have : (⟨i, by omega⟩ : Fin (i + 1)) = Fin.last i := rfl
          rw [this, Fin.snoc_last]; simp
      rw [hof_snoc]
  rw [ProbOracleComp.runWith_map, hiter_eval (t.eval lam), PMF.map_comp, PMF.map_comp]
  rfl

/-- Every IND-CPA secure `QCCCPKE` implies a mixed-state one-way state generator (`MixedOWSG`). -/
theorem QCCCPKE.exists_mixedOWSG (S : QCCCPKE) : Nonempty MixedOWSG := by
  obtain ⟨B⟩ := exists_classicalOWSGBundle S.gen S.enc S.dec unframe dropFrame
    ComputableInPolyTime.unframe ComputableInPolyTime.dropFrame S.correct
  refine ⟨{
    keyGen := B.keyGen
    stateGen := B.stateGen
    ver := B.ver
    correct := B.correct
    oneWay := ?_ }⟩
  intro t A
  let encCh := encPair encUnary (encPair (encList (encPair encBits encBits)) encBits)
  let n_in (lam : ℕ) : ℕ := 2 * lam + 1 + (2 * B.L_key lam + 1)
  obtain ⟨fin, hfin⟩ := exists_owsgFinishQPT S.gen S.enc S.dec unframe dropFrame
    ComputableInPolyTime.dropFrame B t A
  obtain ⟨Qcopies, hQcopies⟩ := exists_pairSampleListQPT S.enc t
  obtain ⟨cw, dw, hpbW⟩ := exists_poly_bound Qcopies.polyTime_width
  let Wch (n : ℕ) : ℕ := cw * (n + 1) ^ dw
  have hWch_pt : ComputableInPolyTime Wch encUnary encUnary :=
    (ComputableInPolyTime.const cw).unary_mul'
      ((ComputableInPolyTime.unary_pow dw).comp
        ((ComputableInPolyTime.id' (encIn := encUnary)).unary_add' (.const 1)))
  let chooseProg (p : ℕ × List Bool) : WordOracleComp DeviceOp (List Bool) := do
    let inp := encPair encUnary encBits p
    let pairsRaw ← shiftProgram 0 (Qcopies.width inp.length) (Qcopies.program inp)
    let mStar ← ProbOracleComp.sample (BitString.sampleList p.1)
    pure (encPair encBits (encPair encBits encBits)
      (mStar, (List.replicate p.1 false,
        encPair encUnary (encPair encBits encBits) (p.1, (pairsRaw, mStar)))))
  have hchoose_pt : IsOraclePPTOn (Operation := DeviceOp) (encPair encUnary encBits) encBits
      chooseProg := by
    have hinp := ComputableInPolyTime.encoding_comp
      (ComputableInPolyTime.id' (encIn := encPair encUnary encBits))
    have hs1 := isOraclePPTOn_shiftProgram Qcopies.oraclePPT hinp (.const 0)
      (Qcopies.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hinp))
    have hs2 : IsOraclePPTOn (Operation := DeviceOp)
        (encPair (encPair encUnary encBits) encBits) encBits
        (fun q : (ℕ × List Bool) × List Bool => ProbOracleComp.sample (BitString.sampleList q.1.1))
        :=
      ((ComputableInPolyTime.fst encUnary encBits).comp
        (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)).sampleList.isOraclePPTOn
    have hs3 : IsOraclePPTOn (Operation := DeviceOp)
        (encPair (encPair (encPair encUnary encBits) encBits) encBits) encBits
        (fun r : ((ℕ × List Bool) × List Bool) × List Bool =>
          pure (encPair encBits (encPair encBits encBits)
            (r.2, (List.replicate r.1.1.1 false,
              encPair encUnary (encPair encBits encBits) (r.1.1.1, (r.1.2, r.2)))))) := by
      have hr1 := ComputableInPolyTime.fst (encPair (encPair encUnary encBits) encBits) encBits
      have hlam := (ComputableInPolyTime.fst encUnary encBits).comp
        ((ComputableInPolyTime.fst (encPair encUnary encBits) encBits).comp hr1)
      have hpairs := (ComputableInPolyTime.snd (encPair encUnary encBits) encBits).comp hr1
      have hm := ComputableInPolyTime.snd (encPair (encPair encUnary encBits) encBits) encBits
      have hrep := (ComputableInPolyTime.bitsReplicate false).comp hlam
      have hch := ComputableInPolyTime.encoding_comp
        (hlam.prod (ComputableInPolyTime.encoding_comp (hpairs.prod hm)))
      exact (ComputableInPolyTime.encoding_comp
        (hm.prod (ComputableInPolyTime.encoding_comp (hrep.prod hch)))).isOraclePPTOn
    exact hs1.bind_with (hs2.bind_with hs3)
  obtain ⟨Qch, hQch⟩ := exists_classicalQPT_ofOraclePPTOn Wch hWch_pt chooseProg hchoose_pt
  let Adv : PKEIndCpaAdversary :=
    { chooseChallenge := QuantumChannelQPT.ofClassicalQPT Qch
      finish := fin }
  have hgame_eq (lam : ℕ) (b : Bool) :
      S.indCpaGame Adv lam b =
        (S.gen.eval (encUnary lam)).bind fun pksk =>
          let pk := unframe pksk
          let sk := dropFrame pksk
          let pairDist : PMF (List Bool × List Bool) :=
            (BitString.uniformList lam).bind fun m =>
              (S.enc.eval (encPair encBits encBits (pk, m))).map fun ct => (m, ct)
          (PMF.iid pairDist (t.eval lam)).bind fun pairs =>
            (BitString.uniformList lam).bind fun mStar =>
              (S.enc.eval (encPair encBits encBits
                (pk, if b then List.replicate lam false else mStar))).bind fun ctStar =>
                let flat := ((List.ofFn pairs).map fun p => BitString.padWord (B.L_pair (n_in lam))
                  (encPair encBits encBits p)).flatten
                (A.eval (encUnary lam) (QuantumState.ofBits flat)).bind fun k' =>
                  (S.dec.eval (encPair encBits encBits (dropFrame (unframe k'), ctStar))).map
                    fun m' => decide (m' = mStar) := by
    dsimp only [QCCCPKEScheme.indCpaGame_eq, Adv]
    refine pmf_bind_congr_support _ _ _ fun pksk hpksk => ?_
    set pk := unframe pksk
    set pairDist : PMF (List Bool × List Bool) :=
      (BitString.uniformList lam).bind fun m =>
        (S.enc.eval (encPair encBits encBits (pk, m))).map fun ct => (m, ct)
    have hch_pke := congrArg
      (fun μ => μ.bind fun x : List Bool × QuantumState 0 =>
        let m₀ := unframe x.1
        let rest := dropFrame x.1
        let m₁ := unframe rest
        let cls' := dropFrame rest
        if m₀.length = m₁.length then
          (S.enc.eval (encPair encBits encBits (pk, if b then m₁ else m₀))).bind fun ctStar =>
            fin.evalBit (encPair encBits encBits (ctStar, cls')) x.2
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
                fin.evalBit (encPair encBits encBits (ctStar, cls')) x.2
            else PMF.pure false) =
        (Qch.eval (encPair encUnary encBits (lam, pk))).bind fun chOut =>
          let m₀ := unframe chOut
          let rest := dropFrame chOut
          let m₁ := unframe rest
          let cls' := dropFrame rest
          if m₀.length = m₁.length then
            (S.enc.eval (encPair encBits encBits (pk, if b then m₁ else m₀))).bind fun ctStar =>
              fin.evalBit (encPair encBits encBits (ctStar, cls')) (QuantumState.zero 0)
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
    have hw_le : Qcopies.width (encPair encUnary encBits (lam, pk)).length ≤
        Wch (encPair encUnary encBits (lam, pk)).length := by
      have h1 := hpbW (encPair encUnary encBits (lam, pk)).length
      rwa [encUnary_apply, List.length_replicate] at h1
    have hdw : 0 + Qcopies.width (encPair encUnary encBits (lam, pk)).length ≤
        Wch (encPair encUnary encBits (lam, pk)).length := by omega
    rw [ProbOracleComp.runWith_bind, ← productDevice_zero hdw, runWith_shiftProgram_product hdw,
      PMF.map_bind, PMF.bind_map, PMF.bind_bind]
    have hq_ev : (ProbOracleComp.runWith (qHandler (Qcopies.width (encPair encUnary encBits
        (lam, pk)).length)) (Qcopies.program (encPair encUnary encBits (lam, pk)))
        (zeroDevice (Qcopies.width (encPair encUnary encBits (lam, pk)).length))).map Prod.fst =
        (PMF.iid pairDist (t.eval lam)).map
          fun pairs => encList (encPair encBits encBits) (List.ofFn pairs) := by
      rw [← ClassicalQPT.eval_eq, hQcopies lam pk]
    have hstep1 :
        ((ProbOracleComp.runWith (qHandler (Qcopies.width (encPair encUnary encBits
            (lam, pk)).length)) (Qcopies.program (encPair encUnary encBits (lam, pk)))
            (zeroDevice (Qcopies.width (encPair encUnary encBits (lam, pk)).length))).bind
          fun p => (ProbOracleComp.runWith (qHandler (Wch (encPair encUnary encBits
            (lam, pk)).length))
              (do
                let mStar ← ProbOracleComp.sample (BitString.sampleList lam)
                pure (encPair encBits (encPair encBits encBits)
                  (mStar, (List.replicate lam false,
                    encPair encUnary (encPair encBits encBits) (lam, (p.1, mStar))))))
              (productDevice hdw p.2 (QuantumState.zero
                (Wch (encPair encUnary encBits (lam, pk)).length -
                  Qcopies.width (encPair encUnary encBits (lam, pk)).length)))).map Prod.fst) =
        (PMF.iid pairDist (t.eval lam)).bind fun pairs =>
          (BitString.uniformList lam).map fun mStar =>
            encPair encBits (encPair encBits encBits)
              (mStar, (List.replicate lam false, encCh (lam, (List.ofFn pairs, mStar)))) := by
      have hinner (p : List Bool × DeviceState (Qcopies.width (encPair encUnary encBits
          (lam, pk)).length) Unit Unit) :
          (ProbOracleComp.runWith (qHandler (Wch (encPair encUnary encBits (lam, pk)).length))
            (do
              let mStar ← ProbOracleComp.sample (BitString.sampleList lam)
              pure (encPair encBits (encPair encBits encBits)
                (mStar, (List.replicate lam false,
                  encPair encUnary (encPair encBits encBits) (lam, (p.1, mStar))))))
            (productDevice hdw p.2 (QuantumState.zero
              (Wch (encPair encUnary encBits (lam, pk)).length -
                Qcopies.width (encPair encUnary encBits (lam, pk)).length)))).map Prod.fst =
          (BitString.uniformList lam).map fun mStar =>
            encPair encBits (encPair encBits encBits)
              (mStar, (List.replicate lam false,
                encPair encUnary (encPair encBits encBits) (lam, (p.1, mStar)))) := by
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, BitString.eval_sampleList,
          PMF.map_bind, PMF.bind_map]
        rw [← PMF.bind_pure_comp]
        congr 1; funext mStar
        dsimp only [Function.comp_apply]
        rw [ProbOracleComp.runWith_pure, pmf_map_pure]
      simp_rw [hinner]
      let f (raw : List Bool) : PMF (List Bool) :=
        (BitString.uniformList lam).map fun mStar =>
          encPair encBits (encPair encBits encBits)
            (mStar, (List.replicate lam false,
              encPair encUnary (encPair encBits encBits) (lam, (raw, mStar))))
      change (ProbOracleComp.runWith (qHandler (Qcopies.width (encPair encUnary encBits
          (lam, pk)).length)) (Qcopies.program (encPair encUnary encBits (lam, pk)))
          (zeroDevice (Qcopies.width (encPair encUnary encBits (lam, pk)).length))).bind
        (f ∘ Prod.fst) = _
      rw [← PMF.bind_map, hq_ev, PMF.bind_map]
      congr 1
    simp only [Function.comp_apply]
    rw [← PMF.bind_bind]
    have hstep1' := congrArg (fun μ => μ.bind fun chOut =>
      let m₀ := unframe chOut
      let rest := dropFrame chOut
      let m₁ := unframe rest
      let cls' := dropFrame rest
      if m₀.length = m₁.length then
        (S.enc.eval (encPair encBits encBits (pk, if b then m₁ else m₀))).bind fun ctStar =>
          fin.evalBit (encPair encBits encBits (ctStar, cls')) (QuantumState.zero 0)
      else PMF.pure false) hstep1
    rw [hstep1', PMF.bind_bind]
    refine pmf_bind_congr_support _ _ _ fun pairs hpairs => ?_
    have hp_b : ∀ p ∈ List.ofFn pairs, (encPair encBits encBits p).length ≤
      B.L_pair (n_in lam) := by
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      have hm : pairs i ∈ pairDist.support := by
        rw [PMF.mem_support_iff, PMF.iid_apply] at hpairs
        rw [PMF.mem_support_iff]
        intro h0; exact hpairs (Finset.prod_eq_zero (Finset.mem_univ i) h0)
      simp only [pairDist, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hm
      obtain ⟨m, hm_supp, ct, hct_supp, hpeq⟩ := hm
      have hmlen : m.length = lam := by
        rw [BitString.uniformList, PMF.mem_support_map_iff] at hm_supp
        obtain ⟨v, -, rfl⟩ := hm_supp; exact List.length_ofFn
      rw [← hpeq]
      exact le_trans (B.pair_bound lam pksk m ct hpksk hmlen hct_supp)
        (B.mono_L_pair (by dsimp [n_in]; omega))
    rw [PMF.bind_map]
    refine pmf_bind_congr_support _ _ _ fun mStar hmStar => ?_
    have hmlen : mStar.length = lam := by
      rw [BitString.uniformList, PMF.mem_support_map_iff] at hmStar
      obtain ⟨v, -, rfl⟩ := hmStar; exact List.length_ofFn
    dsimp only [Function.comp_apply]
    simp only [unframe_encPair_encBits, dropFrame_encPair, List.length_replicate, hmlen, ↓reduceIte]
    congr 1; funext ctStar
    exact hfin lam (List.ofFn pairs) mStar ctStar (List.length_ofFn) hp_b
  -- Match `b = false` to `MixedOWSG.oneWay` and bound `b = true` by `2^{-lam}`.
  have hfalse_eq (lam : ℕ) :
      ((B.keyGen.eval (encUnary lam)).bind fun k =>
        (PMF.iid (B.stateGen.eval (encPair encUnary encBits (lam, k))) (t.eval lam)).bind
          fun copies =>
            (A.eval (encUnary lam) (QuantumState.tensorTuple copies)).bind fun k' =>
              (B.stateGen.eval (encPair encUnary encBits (lam, k))).bind fun ϕ =>
                B.ver.evalBit (encPair encUnary encBits (lam, k')) ϕ) =
      S.indCpaGame Adv lam false := by
    rw [hgame_eq lam false, B.eval_keyGen lam, PMF.bind_map]
    refine pmf_bind_congr_support _ _ _ fun pksk hpksk => ?_
    dsimp only [Function.comp_apply]
    rw [← PMF.bind_bind, iid_stateGen_tensorTuple_eq S.gen S.enc S.dec unframe dropFrame B lam
      (t.eval lam) pksk hpksk A, PMF.bind_bind]
    congr 1; funext pairs
    rw [PMF.bind_comm, B.eval_stateGen lam (BitString.padWord (B.L_key lam) pksk), unframe_padWord,
      PMF.bind_bind]
    refine pmf_bind_congr_support _ _ _ fun mStar hmStar => ?_
    have hmlen : mStar.length = lam := by
      rw [BitString.uniformList, PMF.mem_support_map_iff] at hmStar
      obtain ⟨v, -, rfl⟩ := hmStar; exact List.length_ofFn
    rw [PMF.bind_map]
    refine pmf_bind_congr_support _ _ _ fun ctStar hctStar => ?_
    dsimp only [Function.comp_apply, Bool.false_eq_true, ↓reduceIte]
    have hraw_len : (BitString.padWord
        (B.L_pair (encPair encUnary encBits (lam, BitString.padWord (B.L_key lam) pksk)).length)
        (encPair encBits encBits (mStar, ctStar))).length =
        2 * B.L_pair (encPair encUnary encBits (lam, BitString.padWord (B.L_key lam) pksk)).length
          + 1 := by
      apply BitString.length_padWord
      exact le_trans (B.pair_bound lam pksk mStar ctStar hpksk hmlen hctStar)
        (B.mono_L_pair (by simp [encUnary_apply]; omega))
    congr 1; funext k'
    rw [dite_eq_left hraw_len, B.evalBit_ver_ofBits lam k']
    dsimp only
    rw [unframe_padWord, unframe_encPair_encBits, dropFrame_encPair_encBits]
  have htrue_le (lam : ℕ) : (S.indCpaGame Adv lam true true).toReal ≤ (1 / 2 : ℝ) ^ lam := by
    have hinner (pksk : List Bool) (pairs : Fin (t.eval lam) → List Bool × List Bool) :
        (((BitString.uniformList lam).bind fun mStar =>
          (S.enc.eval (encPair encBits encBits
            (unframe pksk, List.replicate lam false))).bind fun ctStar =>
            let flat := ((List.ofFn pairs).map fun p => BitString.padWord (B.L_pair (n_in lam))
              (encPair encBits encBits p)).flatten
            (A.eval (encUnary lam) (QuantumState.ofBits flat)).bind fun k' =>
              (S.dec.eval (encPair encBits encBits (dropFrame (unframe k'), ctStar))).map fun m' =>
                decide (m' = mStar)) true).toReal ≤ (1 / 2 : ℝ) ^ lam := by
      let flat := ((List.ofFn pairs).map fun p => BitString.padWord (B.L_pair (n_in lam))
        (encPair encBits encBits p)).flatten
      let μ : PMF (List Bool) :=
        (S.enc.eval (encPair encBits encBits
          (unframe pksk, List.replicate lam false))).bind fun ctStar =>
          (A.eval (encUnary lam) (QuantumState.ofBits flat)).bind fun k' =>
            S.dec.eval (encPair encBits encBits (dropFrame (unframe k'), ctStar))
      have heq :
          ((BitString.uniformList lam).bind fun mStar =>
            (S.enc.eval (encPair encBits encBits
              (unframe pksk, List.replicate lam false))).bind fun ctStar =>
              (A.eval (encUnary lam) (QuantumState.ofBits flat)).bind fun k' =>
                (S.dec.eval (encPair encBits encBits (dropFrame (unframe k'),
                  ctStar))).map fun m' =>
                  decide (m' = mStar)) =
          (BitString.uniformList lam).bind fun mStar =>
            μ.map fun m' => decide (m' = mStar) := by
        congr 1; funext mStar
        simp only [μ, PMF.map_bind]
      rw [heq]
      exact prob_eq_uniform_le_inv_two_pow lam μ
    have hall : S.indCpaGame Adv lam true true ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ lam) := by
      rw [hgame_eq lam true, PMF.bind_apply]
      calc ∑' pksk, S.gen.eval (encUnary lam) pksk * _
          ≤ ∑' pksk, S.gen.eval (encUnary lam) pksk * ENNReal.ofReal ((1 / 2 : ℝ) ^ lam) := by
            refine tsum_le_tsum fun pksk => mul_le_mul_of_nonneg_left ?_ zero_le
            rw [PMF.bind_apply]
            calc ∑' pairs, _ * _ ≤ ∑' pairs, _ * ENNReal.ofReal ((1 / 2 : ℝ) ^ lam) := by
                  refine tsum_le_tsum fun pairs => mul_le_mul_of_nonneg_left ?_ zero_le
                  exact (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _)
                    (by positivity)).mpr (hinner pksk pairs)
              _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ lam) := by
                  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ lam) := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hall
  have hsum_negl := (S.indCpa Adv).add
    (negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1))
  intro deg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hsum_negl deg)
    (Filter.Eventually.of_forall fun _ => zero_le)
    (Filter.Eventually.of_forall fun lam => mul_le_mul_of_nonneg_left ?_ zero_le)
  dsimp only [Pi.add_apply]
  rw [hfalse_eq lam, ← NNReal.coe_le_coe]
  have htoR : ∀ a : ENNReal, (a.toNNReal : ℝ) = a.toReal := fun _ => rfl
  simp only [NNReal.coe_add, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    htoR, Real.coe_toNNReal _ (abs_nonneg _)]
  linarith [neg_le_abs ((S.indCpaGame Adv lam true true).toReal -
    (S.indCpaGame Adv lam false true).toReal), htrue_le lam]

end Papers.arxiv_2506_19542
