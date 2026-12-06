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

public import Papers.arxiv_2506_19542.QSKEToOWSGFinish
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.PMF.Bind

/-!
# Mixed-State One-Way State Generators from Quantum Symmetric-Key Encryption

This module completes the reduction from adaptive IND-CPA secure quantum symmetric-key encryption
(`QSKE`) to mixed-state one-way state generators (`MixedOWSG`), supplying the `MixedOWSG` component
of `cor:QQQ_OWSG_EFI` (`TQC:MorYam24`, Section 5 of `arXiv:2506.19542`).

## Main results

* `Papers.arxiv_2506_19542.QSKE.exists_mixedOWSG`: every adaptive IND-CPA secure `QSKE` yields a
  `MixedOWSG`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Matrix Turing.MultiTapeTM
open scoped NNReal ComplexOrder

private theorem dropFrame_encPair_encUnary (a : ℕ) (b : List Bool) :
    dropFrame (encPair encUnary encBits (a, b)) = b :=
  dropFrame_frame_append _ _

private theorem unframe_encPair_encUnary (a : ℕ) (b : List Bool) :
    unframe (encPair encUnary encBits (a, b)) = encUnary a :=
  unframe_frame_append _ _

private theorem computableInPolyTime_all_id :
    ComputableInPolyTime (fun x : List Bool => x.all id) encBits encBool :=
  ComputableInPolyTime.allWithEncoding (encA := encBool) (encL := encBits)
    (ComputableInPolyTime.snd encUnit encBool) (ComputableInPolyTime.const ())
    (ComputableInPolyTime.id' (encIn := encBits))

private theorem quantumInputQPT_eval_cast (Q : QuantumInputQPT) (x : List Bool) {q₁ q₂ : ℕ}
    (h : q₁ = q₂) (ρ : QuantumState q₁) :
    Q.eval x (ρ.cast h) = Q.eval x ρ := by
  subst h; rw [QuantumState.cast_rfl]

/-- Every adaptive IND-CPA secure quantum symmetric-key encryption scheme (`QSKE`) yields a
mixed-state one-way state generator (`MixedOWSG`, `TQC:MorYam24`, `cor:QQQ_OWSG_EFI`). -/
theorem QSKE.exists_mixedOWSG (S : QSKE) : Nonempty MixedOWSG := by
  obtain ⟨B⟩ := exists_qskeOWSGBundle S
  refine ⟨⟨B.keyGen, B.stateGen, B.ver, B.correct, fun t A => ?_⟩⟩
  let L_sk := B.L_sk
  let Q_cap := B.Q_cap
  let n_in (lam : ℕ) : ℕ := 2 * lam + 1 + (2 * L_sk lam + 1)
  let outW (n : ℕ) : ℕ := qskeOutW Q_cap n
  let stateOfCt := qskeStateOfCt Q_cap
  have hsk_bound := B.sk_bound
  have henc_out_le := B.enc_out_le
  have heval_keyGen := B.eval_keyGen
  have hevalBit_ver := B.evalBit_ver
  have hnin_eq (lam : ℕ) (sk : List Bool) (hsk : sk.length ≤ L_sk lam) :
      (encPair encUnary encBits (lam, BitString.padWord (L_sk lam) sk)).length = n_in lam := by
    rw [length_encPair, encUnary_apply, List.length_replicate, encBits_apply,
      BitString.length_padWord hsk]
  obtain ⟨fin, hfin_eval⟩ := exists_qskeOWSGFinishQPT S B A
  let encSt := encPair encUnary (encList encBits)
  let decSt := Decoder.unary.pair Decoder.bits.list
  let encCh := encPair encUnary (encPair (encList encBits) (encPair encBits encUnary))
  let decCh := Decoder.unary.pair (Decoder.bits.list.pair (Decoder.bits.pair Decoder.unary))
  -- Query step: sample `m ← {0,1}^λ`, record `m` in classical state, leave quantum state untouched.
  let queryProg (x : List Bool) : ProbComp (List Bool) :=
    if x.all id then do
      let lam := x.length
      let m ← BitString.sampleList lam
      pure (encPair encBits encBits (m, encSt (lam, [m])))
    else
      let st := decSt.decode x
      do
        let m ← BitString.sampleList st.1
        pure (encPair encBits encBits (m, encSt (st.1, st.2 ++ [m])))
  have hquery_ppt : IsPPTOn encBits encBits queryProg := by
    have hall : ComputableInPolyTime (fun x : List Bool => x.all id) encBits encBool :=
      computableInPolyTime_all_id
    have hbr1 : IsPPTOn encBits encBits
        (fun x => do
          let m ← BitString.sampleList x.length
          pure (encPair encBits encBits (m, encSt (x.length, [m])))) := by
      have hs := ComputableInPolyTime.length_bits.sampleList
      have hx := ComputableInPolyTime.fst encBits encBits
      have hm := ComputableInPolyTime.snd encBits encBits
      have hsing : ComputableInPolyTime (fun m : List Bool => [m]) encBits (encList encBits) :=
        (ComputableInPolyTime.cons encBits).comp
          ((ComputableInPolyTime.id' (encIn := encBits)).prod (.const []))
      have hout := ComputableInPolyTime.encoding_comp
        (hm.prod (ComputableInPolyTime.encoding_comp
          ((ComputableInPolyTime.length_bits.comp hx).prod (hsing.comp hm))))
      exact hs.bind_with hout.isPPTOn
    have hbr2 : IsPPTOn encBits encBits
        (fun x => do
          let m ← BitString.sampleList (decSt.decode x).1
          pure (encPair encBits encBits (m, encSt ((decSt.decode x).1, (decSt.decode x).2 ++ [m]))))
        := by
      have hdec := decSt.computableInPolyTime
      have hlam := (ComputableInPolyTime.fst encUnary (encList encBits)).comp hdec
      have hms := (ComputableInPolyTime.snd encUnary (encList encBits)).comp hdec
      have hs := hlam.sampleList
      have hx := ComputableInPolyTime.fst encBits encBits
      have hm := ComputableInPolyTime.snd encBits encBits
      have hsing : ComputableInPolyTime (fun m : List Bool => [m]) encBits (encList encBits) :=
        (ComputableInPolyTime.cons encBits).comp
          ((ComputableInPolyTime.id' (encIn := encBits)).prod (.const []))
      have happ := (ComputableInPolyTime.listAppend encBits).comp
        ((hms.comp hx).prod (hsing.comp hm))
      have hout := ComputableInPolyTime.encoding_comp
        (hm.prod (ComputableInPolyTime.encoding_comp ((hlam.comp hx).prod happ)))
      exact hs.bind_with hout.isPPTOn
    exact IsPPTOn.cond hall hbr1 hbr2
  -- Challenge step: sample `m* ← {0,1}^λ`, record `q_pre` so `finish` recovers `q_ct = q - q_pre`.
  let chooseProg (p : List Bool × ℕ) : ProbComp (List Bool) :=
    if p.1.all id then do
      let lam := p.1.length
      let mStar ← BitString.sampleList lam
      pure (encPair encBits (encPair encBits encBits)
        (mStar, (List.replicate lam false, encCh (lam, ([], (mStar, p.2))))))
    else
      let st := decSt.decode p.1
      do
        let mStar ← BitString.sampleList st.1
        pure (encPair encBits (encPair encBits encBits)
          (mStar, (List.replicate st.1 false, encCh (st.1, (st.2, (mStar, p.2))))))
  have hchoose_ppt : IsPPTOn (encPair encBits encUnary) encBits chooseProg := by
    have hx := ComputableInPolyTime.fst encBits encUnary
    have hq := ComputableInPolyTime.snd encBits encUnary
    have hall := computableInPolyTime_all_id.comp hx
    have hrep : ComputableInPolyTime (fun n : ℕ => List.replicate n false) encUnary encBits := by
      fun_prop
    have hbr1 : IsPPTOn (encPair encBits encUnary) encBits
        (fun p => do
          let mStar ← BitString.sampleList p.1.length
          pure (encPair encBits (encPair encBits encBits)
            (mStar, (List.replicate p.1.length false, encCh (p.1.length, ([], (mStar, p.2))))))) :=
      by
      have hs := (ComputableInPolyTime.length_bits.comp hx).sampleList
      have hp := ComputableInPolyTime.fst (encPair encBits encUnary) encBits
      have hm := ComputableInPolyTime.snd (encPair encBits encUnary) encBits
      have hlam := ComputableInPolyTime.length_bits.comp (hx.comp hp)
      have hch := ComputableInPolyTime.encoding_comp
        (hlam.prod ((ComputableInPolyTime.const (encOut := encList encBits)
          ([] : List (List Bool))).prod (hm.prod (hq.comp hp))))
      have hout := ComputableInPolyTime.encoding_comp
        (hm.prod (ComputableInPolyTime.encoding_comp ((hrep.comp hlam).prod hch)))
      exact hs.bind_with hout.isPPTOn
    have hbr2 : IsPPTOn (encPair encBits encUnary) encBits
        (fun p => do
          let mStar ← BitString.sampleList (decSt.decode p.1).1
          pure (encPair encBits (encPair encBits encBits)
            (mStar, (List.replicate (decSt.decode p.1).1 false,
              encCh ((decSt.decode p.1).1, ((decSt.decode p.1).2, (mStar, p.2))))))) := by
      have hdec := decSt.computableInPolyTime.comp hx
      have hlam0 := (ComputableInPolyTime.fst encUnary (encList encBits)).comp hdec
      have hms0 := (ComputableInPolyTime.snd encUnary (encList encBits)).comp hdec
      have hs := hlam0.sampleList
      have hp := ComputableInPolyTime.fst (encPair encBits encUnary) encBits
      have hm := ComputableInPolyTime.snd (encPair encBits encUnary) encBits
      have hlam := hlam0.comp hp
      have hch := ComputableInPolyTime.encoding_comp
        (hlam.prod ((hms0.comp hp).prod (hm.prod (hq.comp hp))))
      have hout := ComputableInPolyTime.encoding_comp
        (hm.prod (ComputableInPolyTime.encoding_comp ((hrep.comp hlam).prod hch)))
      exact hs.bind_with hout.isPPTOn
    exact IsPPTOn.cond hall hbr1 hbr2
  -- Finish stage: rearrange `ct_0 ⊗ … ⊗ ct_{t-1}` into `tensorTuple copies`, run `A`, run `S.dec`.
  let Adv : QSKEIndCpaAdversary :=
    { q₁ := fun lam => t.eval lam
      q₂ := fun _ => 0
      polyTime_q₁ := computableInPolyTime_poly_eval t
      polyTime_q₂ := ComputableInPolyTime.const 0
      queryStep := QuantumChannelQPT.ofProbComp queryProg hquery_ppt
      chooseChallenge := QuantumChannelQPT.ofProbCompWithQ chooseProg hchoose_ppt
      finish := fin }
  have hgame_eq (lam : ℕ) (b : Bool) :
      S.indCpaGame Adv lam b =
        (S.gen.eval (encUnary lam)).bind fun sk =>
          let q_ct := S.enc.outWidth (encPair encBits encBits (sk, List.replicate lam false)).length
          let pairDist : PMF (List Bool × QuantumState q_ct) :=
            (BitString.uniformList lam).bind fun m =>
              if hm : m.length = lam then
                (S.enc.eval (encPair encBits encBits (sk, m))).map fun ct =>
                  (m, ct.cast (by
                    simp only [q_ct, length_encPair, encBits_apply, hm, List.length_replicate]))
              else PMF.pure (m, QuantumState.zero q_ct)
          (PMF.iid pairDist (t.eval lam)).bind fun pairs =>
            (BitString.uniformList lam).bind fun mStar =>
              (S.enc.eval (encPair encBits encBits
                (sk, if b then List.replicate lam false else mStar))).bind fun ctStar =>
                if hmStar : mStar.length = lam then
                  (A.eval (encUnary lam)
                    (QuantumState.tensorTuple fun i =>
                      if hsk : sk.length ≤ L_sk lam ∧ (pairs i).1.length = lam then
                        stateOfCt (n_in lam) (pairs i).1
                          (by
                            have h1 := henc_out_le (encPair encUnary encBits
                              (lam, BitString.padWord (L_sk lam) sk)) (List.replicate lam false)
                              (by simp [encUnary_apply])
                            rw [dropFrame_encPair_encUnary, unframe_padWord,
                              hnin_eq lam sk hsk.1] at h1
                            exact h1)
                          (by
                            have := hsk.2; dsimp [n_in]; omega)
                          (pairs i).2
                      else QuantumState.zero (outW (n_in lam)))).bind fun k' =>
                    (S.dec.eval (unframe k') ctStar).map fun m' => decide (m' = mStar)
                else PMF.pure false := by
    rw [QSKEScheme.indCpaGame_eq]
    refine pmf_bind_congr_support _ _ _ fun sk hsk => ?_
    have hsk_le : sk.length ≤ L_sk lam := hsk_bound lam sk hsk
    set q_ct := S.enc.outWidth (encPair encBits encBits (sk, List.replicate lam false)).length
    have hq_eq (m : List Bool) (hm : m.length = lam) :
        S.enc.outWidth (encPair encBits encBits (sk, m)).length = q_ct := by
      simp only [q_ct, length_encPair, encBits_apply, hm, List.length_replicate]
    have hq_cap : q_ct ≤ Q_cap (n_in lam) := by
      have h1 := henc_out_le (encPair encUnary encBits (lam, BitString.padWord (L_sk lam) sk))
        (List.replicate lam false) (by simp [encUnary_apply])
      rwa [dropFrame_encPair_encUnary, unframe_padWord, hnin_eq lam sk hsk_le] at h1
    let pairDist : PMF (List Bool × QuantumState q_ct) :=
      (BitString.uniformList lam).bind fun m =>
        if hm : m.length = lam then
          (S.enc.eval (encPair encBits encBits (sk, m))).map fun ct => (m, ct.cast (hq_eq m hm))
        else PMF.pure (m, QuantumState.zero q_ct)
    have hiter_pos : ∀ r : ℕ,
        bindIterate (r + 1) (S.oracleStep Adv.queryStep sk)
            (encUnary lam, ⟨0, QuantumState.zero 0⟩) =
          (PMF.iid pairDist (r + 1)).map fun pairs =>
            (encSt (lam, List.ofFn (fun i => (pairs i).1)),
              ⟨(r + 1) * q_ct, QuantumState.tensorTuple (fun i => (pairs i).2)⟩) := by
      intro r
      induction r with
      | zero =>
        rw [bindIterate_succ, bindIterate_zero, PMF.pure_bind]
        dsimp only [QSKEScheme.oracleStep_eq, Adv]
        have hst := congrArg
          (fun μ => μ.bind fun p : List Bool × (n : ℕ) × QuantumState n =>
            (S.enc.eval (encPair encBits encBits (sk, unframe p.1))).map fun ct =>
              (dropFrame p.1, (⟨_, p.2.2.tensor ct⟩ : (n : ℕ) × QuantumState n)))
          (QuantumChannelQPT.eval_ofProbComp_sigma queryProg hquery_ppt (encUnary lam)
            (QuantumState.zero 0))
        simp only [PMF.bind_map, Function.comp_def] at hst
        rw [hst]
        dsimp only [queryProg]
        rw [all_id_encUnary, ite_eq_left rfl, encUnary_apply, List.length_replicate,
          ProbComp.eval_bind, BitString.eval_sampleList, PMF.bind_bind]
        have hiid1 : PMF.iid pairDist 1 = pairDist.map fun p (_ : Fin 1) => p := by
          ext v; rw [PMF.iid_apply, PMF.map_apply, Fin.prod_univ_one, tsum_eq_single (v 0)]
          · simp [funext_iff, Fin.forall_fin_one]
          · intro a ha; rw [ite_eq_right]; intro heq; exact ha (congrFun heq 0).symm
        rw [hiid1, PMF.map_comp]
        dsimp only [pairDist]
        rw [PMF.map_bind]
        refine pmf_bind_congr_support _ _ _ fun m hm_supp => ?_
        have hm : m.length = lam := by
          rw [BitString.uniformList, PMF.mem_support_map_iff] at hm_supp
          obtain ⟨v, -, rfl⟩ := hm_supp; exact List.length_ofFn
        rw [dite_eq_left hm, ProbComp.eval_pure, PMF.pure_bind, unframe_encPair_encBits,
          dropFrame_encPair_encBits, PMF.map_comp]
        congr 1; funext ct
        dsimp only [Function.comp_apply]
        refine Prod.ext (by simp [List.ofFn_succ]) ?_
        have h1 : (QuantumState.zero 0).tensor (ct.cast (hq_eq m hm)) =
            ((QuantumState.zero 0).tensor ct).cast (by rw [hq_eq m hm]) := by
          apply QuantumState.ext; ext u v
          rw [QuantumState.cast_density, QuantumState.tensor_density, QuantumState.tensor_density,
            Matrix.reindex_apply, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
            Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply,
            QuantumState.cast_density]
          have h0 (z : Fin 0 → Bool) : z = fun _ => false := funext fun j => Fin.elim0 j
          simp only [QuantumState.zero_density, pureState_apply, ket_apply, h0, ↓reduceIte,
            star_one, mul_one, one_mul]
          congr 1
        have h2 : QuantumState.tensorTuple (fun _ : Fin 1 => ct.cast (hq_eq m hm)) =
            ((QuantumState.zero 0).tensor (ct.cast (hq_eq m hm))).cast (by simp) := by
          apply QuantumState.ext; ext u v
          rw [tensorTuple_density, QuantumState.cast_density, QuantumState.tensor_density,
            Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
              Matrix.kroneckerMap_apply,
            QuantumState.zero_density, pureState_apply, ket_apply, ket_apply, Fin.prod_univ_one]
          have h0 (z : Fin 0 → Bool) : z = fun _ => false := funext fun j => Fin.elim0 j
          simp only [h0, ↓reduceIte, star_one, mul_one, one_mul]
          congr 1 <;> funext j <;> simp only [QuantumState.splitAdd_apply,
            Function.comp_apply] <;> exact congrArg _ (Fin.ext (by simp))
        rw [h2, h1, sigma_mk_cast, sigma_mk_cast]
      | succ r ih =>
        rw [bindIterate_succ, ih, PMF.bind_map]
        have hiid_s : PMF.iid pairDist (r + 1 + 1) =
            (PMF.iid pairDist (r + 1)).bind fun v =>
              pairDist.map fun y => Fin.snoc (α := fun _ => List Bool × QuantumState q_ct) v y := by
          classical
          ext w; rw [PMF.iid_apply, PMF.bind_apply, Fin.prod_univ_castSucc]
          have hinner (v : Fin (r + 1) → List Bool × QuantumState q_ct) :
              (pairDist.map fun y => Fin.snoc (α := fun _ => List Bool × QuantumState q_ct) v y) w =
              if v = (fun i : Fin (r + 1) => w i.castSucc) then pairDist (w (Fin.last (r + 1)))
              else 0 := by
            rw [PMF.map_apply]
            by_cases hv : v = fun i : Fin (r + 1) => w i.castSucc
            · subst hv
              have hsnoc : Fin.snoc (α := fun _ => List Bool × QuantumState q_ct)
                  (fun i : Fin (r + 1) => w i.castSucc) (w (Fin.last (r + 1))) = w := by
                funext i; refine Fin.lastCases ?_ ?_ i <;> simp
              rw [ite_eq_left rfl, tsum_eq_single (w (Fin.last (r + 1)))]
              · rw [hsnoc, ite_eq_left rfl]
              · intro y hy; rw [ite_eq_right]; intro heq
                have := congrFun heq (Fin.last (r + 1)); simp at this; exact hy this.symm
            · rw [ite_eq_right hv, tsum_eq_zero_iff]; intro y; rw [ite_eq_right]; intro heq
              apply hv; funext i; have := congrFun heq i.castSucc; simpa using this.symm
          simp_rw [hinner]
          rw [tsum_eq_single (fun i : Fin (r + 1) => w i.castSucc)]
          · simp [PMF.iid_apply]
          · intro b hb; rw [ite_eq_right hb, mul_zero]
        rw [hiid_s, PMF.map_bind]
        congr 1; funext v
        dsimp only [Function.comp_apply, QSKEScheme.oracleStep_eq, Adv]
        have hst := congrArg
          (fun μ => μ.bind fun p : List Bool × (n : ℕ) × QuantumState n =>
            (S.enc.eval (encPair encBits encBits (sk, unframe p.1))).map fun ct =>
              (dropFrame p.1, (⟨_, p.2.2.tensor ct⟩ : (n : ℕ) × QuantumState n)))
          (QuantumChannelQPT.eval_ofProbComp_sigma queryProg hquery_ppt
            (encSt (lam, List.ofFn (fun i => (v i).1)))
            (QuantumState.tensorTuple (fun i => (v i).2)))
        simp only [PMF.bind_map, Function.comp_def] at hst
        rw [hst]
        dsimp only [queryProg, encSt]
        rw [all_id_encPair, ite_eq_right Bool.false_ne_true, decSt.decode_enc,
          ProbComp.eval_bind, BitString.eval_sampleList, PMF.bind_bind]
        dsimp only [pairDist]
        rw [PMF.map_comp, PMF.map_bind]
        refine pmf_bind_congr_support _ _ _ fun m hm_supp => ?_
        have hm : m.length = lam := by
          rw [BitString.uniformList, PMF.mem_support_map_iff] at hm_supp
          obtain ⟨v', -, rfl⟩ := hm_supp; exact List.length_ofFn
        rw [dite_eq_left hm, ProbComp.eval_pure, PMF.pure_bind, unframe_encPair_encBits,
          dropFrame_encPair_encBits, PMF.map_comp]
        congr 1; funext ct
        dsimp only [Function.comp_apply]
        have hof_snoc :
            List.ofFn (fun i : Fin (r + 1 + 1) =>
              (Fin.snoc (α :=
                fun _ => List Bool × QuantumState q_ct) v (m, ct.cast (hq_eq m hm)) i).1) =
            List.ofFn (fun i => (v i).1) ++ [m] := by
          apply List.ext_getElem (by simp)
          intro i hi _
          simp only [List.getElem_ofFn]
          by_cases hlt : i < r + 1
          · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
            have : (⟨i, by omega⟩ : Fin (r + 1 + 1)) = (⟨i, hlt⟩ : Fin (r + 1)).castSucc := rfl
            rw [this, Fin.snoc_castSucc]
          · have hi_eq : i = r + 1 := by simp at hi; omega
            subst hi_eq
            rw [List.getElem_append_right (by simp)]
            have : (⟨r + 1, by omega⟩ : Fin (r + 1 + 1)) = Fin.last (r + 1) := rfl
            rw [this, Fin.snoc_last]; simp
        refine Prod.ext (by rw [hof_snoc]) ?_
        have hsnoc_tensor :
            QuantumState.tensorTuple (fun i : Fin (r + 1 + 1) =>
              (Fin.snoc (α := fun _ => List Bool × QuantumState q_ct) v
                (m, ct.cast (hq_eq m hm)) i).2) =
            ((QuantumState.tensorTuple (fun i => (v i).2)).tensor ct).cast
              (by rw [hq_eq m hm]; ring) := by
          apply QuantumState.ext; ext u v'
          rw [tensorTuple_density, QuantumState.cast_density, QuantumState.tensor_density,
            Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
              Matrix.kroneckerMap_apply,
            tensorTuple_density, Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun i _ => ?_
            rw [Fin.snoc_castSucc]
            congr 1
          · rw [Fin.snoc_last, QuantumState.cast_density]
            congr 1
        rw [hsnoc_tensor, sigma_mk_cast]
    -- Evaluate `chooseChallenge` + `finish` for `k0 = t.eval lam`.
    have hch_eval (x : List Bool) {q : ℕ} (ρ : QuantumState q) :
        ((QuantumChannelQPT.ofProbCompWithQ chooseProg hchoose_ppt).eval x ρ).bind
          (fun ⟨chOut, ρc⟩ =>
            let m₀ := unframe chOut; let rest := dropFrame chOut
            let m₁ := unframe rest; let cls' := dropFrame rest
            if m₀.length = m₁.length then
              (S.enc.eval (encPair encBits encBits (sk, if b then m₁ else m₀))).bind fun ctStar =>
                (bindIterate 0 (S.oracleStep Adv.queryStep sk) (cls', ⟨_, ρc.tensor ctStar⟩)).bind
                  fun st2 => fin.evalBit st2.1 st2.2.2
            else PMF.pure false) =
        (ProbComp.eval (chooseProg (x, q))).bind fun chOut =>
          let m₀ := unframe chOut; let rest := dropFrame chOut
          let m₁ := unframe rest; let cls' := dropFrame rest
          if m₀.length = m₁.length then
            (S.enc.eval (encPair encBits encBits (sk, if b then m₁ else m₀))).bind fun ctStar =>
              fin.evalBit cls' (ρ.tensor ctStar)
          else PMF.pure false := by
      have h := congrArg
        (fun μ => μ.bind fun p : List Bool × (n : ℕ) × QuantumState n =>
          let m₀ := unframe p.1; let rest := dropFrame p.1
          let m₁ := unframe rest; let cls' := dropFrame rest
          if m₀.length = m₁.length then
            (S.enc.eval (encPair encBits encBits (sk, if b then m₁ else m₀))).bind fun ctStar =>
              (bindIterate 0 (S.oracleStep Adv.queryStep sk)
                (cls', ⟨_, p.2.2.tensor ctStar⟩)).bind fun st2 => fin.evalBit st2.1 st2.2.2
          else PMF.pure false)
        (QuantumChannelQPT.eval_ofProbCompWithQ_sigma chooseProg hchoose_ppt x ρ)
      simp only [PMF.bind_map, Function.comp_def, bindIterate_zero, PMF.pure_bind] at h ⊢
      exact h
    have hch_rw {q : ℕ} (ρ : QuantumState q) (mStar c m₀ m₁ cls' : List Bool)
        (hmlen : mStar.length = lam)
        (h0 : m₀ = mStar) (h1 : m₁ = List.replicate lam false) (hc : cls' = c) :
        (if m₀.length = m₁.length then
          (S.enc.eval (encPair encBits encBits (sk, if b then m₁ else m₀))).bind fun ctStar =>
            fin.evalBit cls' (ρ.tensor ctStar)
        else PMF.pure false) =
        (S.enc.eval (encPair encBits encBits
          (sk, if b then List.replicate lam false else mStar))).bind fun ctStar =>
          fin.evalBit c (ρ.tensor ctStar) := by
      subst h0 h1 hc
      rw [ite_eq_left (by rw [hmlen, List.length_replicate])]
    have hmain : ∀ k0 : ℕ,
        ((bindIterate k0 (S.oracleStep Adv.queryStep sk)
            (encUnary lam, ⟨0, QuantumState.zero 0⟩)).bind fun st1 =>
          (Adv.chooseChallenge.eval st1.1 st1.2.2).bind fun ⟨chOut, ρc⟩ =>
            let m₀ := unframe chOut; let rest := dropFrame chOut
            let m₁ := unframe rest; let cls' := dropFrame rest
            if m₀.length = m₁.length then
              (S.enc.eval (encPair encBits encBits (sk, if b then m₁ else m₀))).bind fun ctStar =>
                (bindIterate 0 (S.oracleStep Adv.queryStep sk)
                  (cls', ⟨_, ρc.tensor ctStar⟩)).bind fun st2 => fin.evalBit st2.1 st2.2.2
            else PMF.pure false) =
        (PMF.iid pairDist k0).bind fun pairs =>
          (BitString.uniformList lam).bind fun mStar =>
            (S.enc.eval (encPair encBits encBits
              (sk, if b then List.replicate lam false else mStar))).bind fun ctStar =>
              if hmStar : mStar.length = lam then
                (A.eval (encUnary lam)
                  (QuantumState.tensorTuple fun i =>
                    if hsk' : sk.length ≤ L_sk lam ∧ (pairs i).1.length = lam then
                      stateOfCt (n_in lam) (pairs i).1
                        (by
                          have h1 := henc_out_le (encPair encUnary encBits
                            (lam, BitString.padWord (L_sk lam) sk)) (List.replicate lam false)
                            (by simp [encUnary_apply])
                          rw [dropFrame_encPair_encUnary, unframe_padWord,
                            hnin_eq lam sk hsk'.1] at h1
                          exact h1)
                        (by have := hsk'.2; dsimp [n_in]; omega) (pairs i).2
                    else QuantumState.zero (outW (n_in lam)))).bind fun k' =>
                  (S.dec.eval (unframe k') ctStar).map fun m' => decide (m' = mStar)
              else PMF.pure false := by
      intro k0
      cases k0 with
      | zero =>
        rw [bindIterate_zero, PMF.pure_bind, hch_eval]
        dsimp only [chooseProg]
        have hlen_u : (encUnary lam).length = lam := by simp [encUnary_apply]
        rw [all_id_encUnary, ite_eq_left rfl, hlen_u, ProbComp.eval_bind, BitString.eval_sampleList,
          PMF.bind_bind]
        have hiid0 : PMF.iid pairDist 0 = PMF.pure Fin.elim0 := by
          ext v; rw [PMF.iid_apply, PMF.pure_apply, Finset.univ_eq_empty, Finset.prod_empty]
          have : v = Fin.elim0 := funext fun i => Fin.elim0 i; simp [this]
        rw [hiid0, PMF.pure_bind]
        refine pmf_bind_congr_support _ _ _ fun mStar hmStar => ?_
        have hmlen : mStar.length = lam := by
          rw [BitString.uniformList, PMF.mem_support_map_iff] at hmStar
          obtain ⟨v, -, rfl⟩ := hmStar; exact List.length_ofFn
        rw [ProbComp.eval_pure, PMF.pure_bind]
        rw [hch_rw (QuantumState.zero 0) mStar (encCh (lam, ([], (mStar, 0)))) _ _ _ hmlen
          (by simp only [encPair_apply, encBits_apply]; exact unframe_frame_append _ _)
          (by simp only [encPair_apply, encBits_apply]; rw [dropFrame_frame_append];
              exact unframe_frame_append _ _)
          (by simp only [encPair_apply, encBits_apply]; rw [dropFrame_frame_append];
              exact dropFrame_frame_append _ _)]
        congr 1; funext ctStar
        rw [dite_eq_left hmlen]
        have hct_w : S.enc.outWidth (encPair encBits encBits
            (sk, if b then List.replicate lam false else mStar)).length = q_ct := by
          cases b <;> dsimp only [q_ct] <;>
            simp [encBits_apply, hmlen, List.length_replicate]
        have hcast_eq :
            fin.evalBit (encCh (lam, ([], (mStar, 0)))) ((QuantumState.zero 0).tensor ctStar) =
            fin.evalBit (encCh (lam, (List.ofFn (fun i : Fin 0 => (Fin.elim0 i : List Bool)),
              (mStar, 0 * q_ct))))
              ((QuantumState.tensorTuple
                  (fun i : Fin 0 => (Fin.elim0 i : QuantumState q_ct))).tensor
                (ctStar.cast hct_w)) := by
          simp only [List.ofFn_zero, zero_mul]
          have h1 : ((QuantumState.tensorTuple
              (fun i : Fin 0 => (Fin.elim0 i : QuantumState q_ct))).tensor (ctStar.cast hct_w)) =
              ((QuantumState.zero 0).tensor ctStar).cast (by rw [hct_w]; simp) := by
            apply QuantumState.ext; ext u v
            rw [QuantumState.cast_density, QuantumState.tensor_density, QuantumState.tensor_density,
              Matrix.reindex_apply, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
              Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply,
              tensorTuple_density, QuantumState.zero_density, pureState_apply, ket_apply, ket_apply,
              QuantumState.cast_density, Finset.univ_eq_empty, Finset.prod_empty]
            have h0 (z : Fin 0 → Bool) : z = fun _ => false := funext fun j => Fin.elim0 j
            simp only [h0, ↓reduceIte, star_one, mul_one]
            congr 2 <;> funext j <;>
              (simp only [QuantumState.splitAdd_apply,
                Function.comp_apply];
               exact congrArg _ (Fin.ext (by dsimp [Fin.cast, Fin.natAdd]; omega)))
          rw [h1, QuantumInputQPT.evalBit_cast]
        rw [hcast_eq, hfin_eval lam 0 q_ct (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
          mStar (ctStar.cast hct_w) hq_cap (fun i => Fin.elim0 i)]
        congr 1; · congr 2; funext i; exact Fin.elim0 i
        · funext k'; congr 1
          exact quantumInputQPT_eval_cast S.dec (unframe k') hct_w ctStar
      | succ r =>
        rw [hiter_pos r, PMF.bind_map]
        refine pmf_bind_congr_support _ _ _ fun pairs hpairs => ?_
        have hms_len (i : Fin (r + 1)) : (pairs i).1.length = lam := by
          have hm : pairs i ∈ pairDist.support := by
            rw [PMF.mem_support_iff, PMF.iid_apply] at hpairs
            rw [PMF.mem_support_iff]
            intro h0; exact hpairs (Finset.prod_eq_zero (Finset.mem_univ i) h0)
          simp only [pairDist, PMF.mem_support_bind_iff] at hm
          obtain ⟨m, hm_supp, h2⟩ := hm
          have hml : m.length = lam := by
            rw [BitString.uniformList, PMF.mem_support_map_iff] at hm_supp
            obtain ⟨v, -, rfl⟩ := hm_supp; exact List.length_ofFn
          rw [dite_eq_left hml, PMF.mem_support_map_iff] at h2
          obtain ⟨_, -, heq⟩ := h2; rw [← heq]; exact hml
        dsimp only [Function.comp_apply]
        rw [hch_eval]
        dsimp only [chooseProg, encSt]
        rw [all_id_encPair, ite_eq_right Bool.false_ne_true, decSt.decode_enc,
          ProbComp.eval_bind, BitString.eval_sampleList, PMF.bind_bind]
        refine pmf_bind_congr_support _ _ _ fun mStar hmStar => ?_
        have hmlen : mStar.length = lam := by
          rw [BitString.uniformList, PMF.mem_support_map_iff] at hmStar
          obtain ⟨v, -, rfl⟩ := hmStar; exact List.length_ofFn
        rw [ProbComp.eval_pure, PMF.pure_bind]
        rw [hch_rw (QuantumState.tensorTuple fun i => (pairs i).2) mStar
          (encCh (lam, (List.ofFn (fun i => (pairs i).1), (mStar, (r + 1) * q_ct)))) _ _ _ hmlen
          (by simp only [encPair_apply, encBits_apply]; exact unframe_frame_append _ _)
          (by simp only [encPair_apply, encBits_apply]; rw [dropFrame_frame_append];
              exact unframe_frame_append _ _)
          (by simp only [encPair_apply, encBits_apply]; rw [dropFrame_frame_append];
              exact dropFrame_frame_append _ _)]
        congr 1; funext ctStar
        rw [dite_eq_left hmlen]
        have hct_w : S.enc.outWidth (encPair encBits encBits
            (sk, if b then List.replicate lam false else mStar)).length = q_ct := by
          cases b <;> dsimp only [q_ct] <;>
            simp [encBits_apply, hmlen, List.length_replicate]
        have hcast_eq :
            fin.evalBit (encCh (lam, (List.ofFn (fun i => (pairs i).1), (mStar, (r + 1) * q_ct))))
              ((QuantumState.tensorTuple (fun i => (pairs i).2)).tensor ctStar) =
            fin.evalBit (encCh (lam, (List.ofFn (fun i => (pairs i).1), (mStar, (r + 1) * q_ct))))
              ((QuantumState.tensorTuple (fun i => (pairs i).2)).tensor (ctStar.cast hct_w)) := by
          have h1 : (QuantumState.tensorTuple (fun i => (pairs i).2)).tensor (ctStar.cast hct_w) =
              ((QuantumState.tensorTuple (fun i => (pairs i).2)).tensor ctStar).cast
                (by rw [hct_w]) := by
            apply QuantumState.ext; ext u v
            rw [QuantumState.cast_density, QuantumState.tensor_density, QuantumState.tensor_density,
              Matrix.reindex_apply, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
              Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply,
              QuantumState.cast_density]
            congr 1
          rw [h1, QuantumInputQPT.evalBit_cast]
        rw [hcast_eq, hfin_eval lam (r + 1) q_ct (fun i => (pairs i).1) (fun i => (pairs i).2)
          mStar (ctStar.cast hct_w) hq_cap hms_len]
        congr 1
        · congr 2; funext i; rw [dite_eq_left ⟨hsk_le, hms_len i⟩]
        · funext k'; congr 1
          exact quantumInputQPT_eval_cast S.dec (unframe k') hct_w ctStar
    exact hmain (t.eval lam)
  -- Match `b = false` to `MixedOWSG.oneWay` and bound `b = true` by `2^{-lam}`.
  have hfalse_eq (lam : ℕ) :
      ((B.keyGen.eval (encUnary lam)).bind fun k =>
        (PMF.iid (B.stateGen.eval (encPair encUnary encBits (lam, k))) (t.eval lam)).bind
          fun copies =>
            (A.eval (encUnary lam) (QuantumState.tensorTuple copies)).bind fun k' =>
              (B.stateGen.eval (encPair encUnary encBits (lam, k))).bind fun ϕ =>
                B.ver.evalBit (encPair encUnary encBits (lam, k')) ϕ) =
      S.indCpaGame Adv lam false := by
    rw [hgame_eq lam false, heval_keyGen lam, PMF.bind_map]
    refine pmf_bind_congr_support _ _ _ fun sk hsk => ?_
    have hsk_le : sk.length ≤ L_sk lam := hsk_bound lam sk hsk
    set k := BitString.padWord (L_sk lam) sk
    set x := encPair encUnary encBits (lam, k)
    have hlen_x : x.length = n_in lam := hnin_eq lam sk hsk_le
    set q_ct := S.enc.outWidth (encPair encBits encBits (sk, List.replicate lam false)).length
    have hq_cap : q_ct ≤ Q_cap (n_in lam) := by
      have h1 := henc_out_le x (List.replicate lam false) (by simp [x, encUnary_apply])
      rwa [dropFrame_encPair_encUnary, unframe_padWord, hlen_x] at h1
    let pairDist : PMF (List Bool × QuantumState q_ct) :=
      (BitString.uniformList lam).bind fun m =>
        if hm : m.length = lam then
          (S.enc.eval (encPair encBits encBits (sk, m))).map fun ct =>
            (m, ct.cast (by
              simp only [q_ct, length_encPair, encBits_apply, hm, List.length_replicate]))
        else PMF.pure (m, QuantumState.zero q_ct)
    have hsg_w : B.stateGen.outWidth x.length = outW x.length := B.outWidth_stateGen x.length
    have hstate_cast : ∀ {a b : ℕ} (hab : a = b) (m : List Bool) {q1 q2 : ℕ} (hq12 : q1 = q2)
        (hq1 : q1 ≤ Q_cap a) (hq2 : q2 ≤ Q_cap b) (hm1 : m.length ≤ a) (hm2 : m.length ≤ b)
        (ct : QuantumState q1),
        (stateOfCt a m hq1 hm1 ct).cast (congrArg outW hab) =
          stateOfCt b m hq2 hm2 (ct.cast hq12) := by
      rintro a _ rfl m q1 _ rfl hq1 hq2 hm1 hm2 ct
      simp [QuantumState.cast_rfl]
    let liftPair (p : List Bool × QuantumState q_ct) :
        QuantumState (B.stateGen.outWidth x.length) :=
      if hm : p.1.length = lam then
        (stateOfCt (n_in lam) p.1 hq_cap (by rw [hm]; dsimp [n_in]; omega) p.2).cast
          ((congrArg outW hlen_x.symm).trans hsg_w.symm)
      else QuantumState.zero (B.stateGen.outWidth x.length)
    have hsg_raw :
        (B.stateGen.eval x).map (QuantumState.cast hsg_w) =
        (BitString.uniformList lam).bind fun m =>
          (S.enc.eval (encPair encBits encBits (sk, m))).map fun ct =>
            if hm : m.length = lam then
              stateOfCt x.length m
                (by
                  have h1 := henc_out_le x m (by
                    rw [unframe_encPair_encUnary, encUnary_apply, List.length_replicate]; exact hm)
                  rwa [dropFrame_encPair_encUnary, unframe_padWord] at h1)
                (by simp [x, encUnary_apply, hm]; omega) ct
            else QuantumState.zero (outW x.length) := by
      have hup : unframe k = sk := unframe_padWord (L_sk lam) sk
      have hstep : ∀ (sk' : List Bool) (hsk' : sk' = sk),
          ((B.stateGen.eval x).map (QuantumState.cast hsg_w) =
            (BitString.uniformList lam).bind fun m =>
              (S.enc.eval (encPair encBits encBits (sk', m))).map fun ct =>
                if hm : m.length = lam then
                  stateOfCt x.length m
                    (by
                      have h1 := henc_out_le x m (by
                        rw [unframe_encPair_encUnary, encUnary_apply, List.length_replicate]
                        exact hm)
                      rw [dropFrame_encPair_encUnary] at h1
                      rwa [hsk', ← hup])
                    (by simp [x, encUnary_apply, hm]; omega) ct
                else QuantumState.zero (outW x.length)) →
          ((B.stateGen.eval x).map (QuantumState.cast hsg_w) =
            (BitString.uniformList lam).bind fun m =>
              (S.enc.eval (encPair encBits encBits (sk, m))).map fun ct =>
                if hm : m.length = lam then
                  stateOfCt x.length m
                    (by
                      have h1 := henc_out_le x m (by
                        rw [unframe_encPair_encUnary, encUnary_apply, List.length_replicate]
                        exact hm)
                      rwa [dropFrame_encPair_encUnary, unframe_padWord] at h1)
                    (by simp [x, encUnary_apply, hm]; omega) ct
                else QuantumState.zero (outW x.length)) := by
        rintro _ rfl h0; exact h0
      exact hstep (unframe k) hup (B.eval_stateGen lam k)
    have hcast_id (ρ : QuantumState (B.stateGen.outWidth x.length)) :
        (ρ.cast hsg_w).cast hsg_w.symm = ρ := by
      apply QuantumState.ext; ext u v
      simp only [QuantumState.cast_density]
      congr 1
    have hsg_eq : B.stateGen.eval x = pairDist.map liftPair := by
      have hinv := congrArg (PMF.map (QuantumState.cast hsg_w.symm)) hsg_raw
      rw [PMF.map_comp] at hinv
      have hid : (QuantumState.cast hsg_w.symm ∘ QuantumState.cast hsg_w) = id :=
        funext hcast_id
      rw [hid, PMF.map_id] at hinv
      rw [hinv]
      dsimp only [pairDist]
      rw [PMF.map_bind, PMF.map_bind]
      refine pmf_bind_congr_support _ _ _ fun m hm_supp => ?_
      have hm : m.length = lam := by
        rw [BitString.uniformList, PMF.mem_support_map_iff] at hm_supp
        obtain ⟨v, -, rfl⟩ := hm_supp; exact List.length_ofFn
      rw [dite_eq_left hm, PMF.map_comp, PMF.map_comp]
      congr 1; funext ct
      dsimp only [Function.comp_apply, liftPair]
      rw [dite_eq_left hm, dite_eq_left hm]
      have hct_w : S.enc.outWidth (encPair encBits encBits (sk, m)).length = q_ct := by
        simp only [q_ct, length_encPair, encBits_apply, hm, List.length_replicate]
      have hsc := hstate_cast hlen_x m hct_w
        (by
          have h1 := henc_out_le x m (by
            rw [unframe_encPair_encUnary, encUnary_apply, List.length_replicate]; exact hm)
          rwa [dropFrame_encPair_encUnary, unframe_padWord] at h1)
        hq_cap (by simp [x, encUnary_apply, hm]; omega) (by rw [hm]; dsimp [n_in]; omega) ct
      rw [← hsc]
      apply QuantumState.ext; ext u v
      simp only [QuantumState.cast_density]
      congr 1
    have hiid_map :
        PMF.iid (B.stateGen.eval x) (t.eval lam) =
          (PMF.iid pairDist (t.eval lam)).map (fun pairs i => liftPair (pairs i)) := by
      rw [hsg_eq]
      have h1 : ∀ n : ℕ, PMF.iid (pairDist.map liftPair) n =
          (PMF.iid pairDist n).map (fun pairs i => liftPair (pairs i)) := by
        intro n
        induction n with
        | zero =>
          ext v; rw [PMF.iid_apply, PMF.map_apply, Finset.univ_eq_empty, Finset.prod_empty,
            tsum_eq_single Fin.elim0]
          · have hv : v = fun i => liftPair (Fin.elim0 i) := funext fun i => Fin.elim0 i
            rw [hv, ite_eq_left rfl, PMF.iid_apply, Finset.univ_eq_empty, Finset.prod_empty]
          · intro a ha; exfalso; exact ha (funext fun i => Fin.elim0 i)
        | succ n ih =>
          have hsnoc_iid {α : Type} (μ : PMF α) :
              PMF.iid μ (n + 1) = (PMF.iid μ n).bind fun v => μ.map fun y =>
                Fin.snoc (α := fun _ => α) v y := by
            classical
            ext w; rw [PMF.iid_apply, PMF.bind_apply, Fin.prod_univ_castSucc]
            have hinner (v : Fin n → α) :
                (μ.map fun y => Fin.snoc (α := fun _ => α) v y) w =
                if v = (fun i : Fin n => w i.castSucc) then μ (w (Fin.last n)) else 0 := by
              rw [PMF.map_apply]
              by_cases hv : v = fun i : Fin n => w i.castSucc
              · subst hv
                have hs : Fin.snoc (α := fun _ => α) (fun i : Fin n => w i.castSucc)
                    (w (Fin.last n)) = w := by funext i; refine Fin.lastCases ?_ ?_ i <;> simp
                rw [ite_eq_left rfl, tsum_eq_single (w (Fin.last n))]
                · rw [hs, ite_eq_left rfl]
                · intro y hy; rw [ite_eq_right]; intro heq
                  have := congrFun heq (Fin.last n); simp at this; exact hy this.symm
              · rw [ite_eq_right hv, tsum_eq_zero_iff]; intro y; rw [ite_eq_right]; intro heq
                apply hv; funext i; have := congrFun heq i.castSucc; simpa using this.symm
            simp_rw [hinner]
            rw [tsum_eq_single (fun i : Fin n => w i.castSucc)]
            · simp [PMF.iid_apply]
            · intro b hb; rw [ite_eq_right hb, mul_zero]
          conv_lhs => rw [hsnoc_iid (pairDist.map liftPair), ih, PMF.bind_map]
          conv_rhs => rw [hsnoc_iid pairDist, PMF.map_bind]
          congr 1; funext v
          dsimp only [Function.comp_apply]
          rw [PMF.map_comp, PMF.map_comp]
          congr 1; funext y
          dsimp only [Function.comp_apply]
          funext i; refine Fin.lastCases ?_ ?_ i <;> simp
      exact h1 (t.eval lam)
    dsimp only [Function.comp_apply]
    rw [hiid_map, PMF.bind_map]
    refine pmf_bind_congr_support _ _ _ fun pairs hpairs => ?_
    have hms_len (i : Fin (t.eval lam)) : (pairs i).1.length = lam := by
      have hm : pairs i ∈ pairDist.support := by
        rw [PMF.mem_support_iff, PMF.iid_apply] at hpairs
        rw [PMF.mem_support_iff]
        intro h0; exact hpairs (Finset.prod_eq_zero (Finset.mem_univ i) h0)
      simp only [pairDist, PMF.mem_support_bind_iff] at hm
      obtain ⟨m, hm_supp, h2⟩ := hm
      have hml : m.length = lam := by
        rw [BitString.uniformList, PMF.mem_support_map_iff] at hm_supp
        obtain ⟨v, -, rfl⟩ := hm_supp; exact List.length_ofFn
      rw [dite_eq_left hml, PMF.mem_support_map_iff] at h2
      obtain ⟨_, -, heq⟩ := h2; rw [← heq]; exact hml
    have htw : t.eval lam * outW (n_in lam) = t.eval lam * B.stateGen.outWidth x.length := by
      rw [hsg_w, hlen_x]
    have htensor_cast :
        QuantumState.tensorTuple (fun i : Fin (t.eval lam) => liftPair (pairs i)) =
        (QuantumState.tensorTuple (fun i : Fin (t.eval lam) =>
          if hsk' : sk.length ≤ L_sk lam ∧ (pairs i).1.length = lam then
            stateOfCt (n_in lam) (pairs i).1
              (by
                have h1 := henc_out_le (encPair encUnary encBits
                  (lam, BitString.padWord (L_sk lam) sk)) (List.replicate lam false)
                  (by simp [encUnary_apply])
                rw [dropFrame_encPair_encUnary, unframe_padWord, hnin_eq lam sk hsk'.1] at h1
                exact h1)
              (by have := hsk'.2; dsimp [n_in]; omega) (pairs i).2
          else QuantumState.zero (outW (n_in lam)))).cast htw := by
      apply QuantumState.ext; ext u v
      rw [tensorTuple_density, QuantumState.cast_density, tensorTuple_density]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [liftPair]
      rw [dite_eq_left (hms_len i), dite_eq_left ⟨hsk_le, hms_len i⟩, QuantumState.cast_density]
      have hsg_w' : B.stateGen.outWidth x.length = qskeOutW Q_cap (n_in lam) := by
        rw [hsg_w, hlen_x]
      congr 1
      · funext j; exact congrArg u (Fin.ext (by simp [hsg_w']))
      · funext j; exact congrArg v (Fin.ext (by simp [hsg_w']))
    have hA_eq :
        A.eval (encUnary lam) (QuantumState.tensorTuple fun i => liftPair (pairs i)) =
        A.eval (encUnary lam) (QuantumState.tensorTuple fun i =>
          if hsk' : sk.length ≤ L_sk lam ∧ (pairs i).1.length = lam then
            stateOfCt (n_in lam) (pairs i).1
              (by
                have h1 := henc_out_le (encPair encUnary encBits
                  (lam, BitString.padWord (L_sk lam) sk)) (List.replicate lam false)
                  (by simp [encUnary_apply])
                rw [dropFrame_encPair_encUnary, unframe_padWord, hnin_eq lam sk hsk'.1] at h1
                exact h1)
              (by have := hsk'.2; dsimp [n_in]; omega) (pairs i).2
          else QuantumState.zero (outW (n_in lam))) := by
      rw [htensor_cast, quantumInputQPT_eval_cast]
    dsimp only [Function.comp_apply]
    have hsg_eval_eq : B.stateGen.eval x =
        ((BitString.uniformList lam).bind fun m =>
          (S.enc.eval (encPair encBits encBits (sk, m))).map fun ct =>
            if hm : m.length = lam then
              (stateOfCt x.length m
                (by
                  have h1 := henc_out_le x m (by
                    rw [unframe_encPair_encUnary, encUnary_apply, List.length_replicate]; exact hm)
                  rwa [dropFrame_encPair_encUnary, unframe_padWord] at h1)
                (by simp [x, encUnary_apply, hm]; omega) ct).cast hsg_w.symm
            else QuantumState.zero (B.stateGen.outWidth x.length)) := by
      have hinv := congrArg (PMF.map (QuantumState.cast hsg_w.symm)) hsg_raw
      rw [PMF.map_comp] at hinv
      have hid : (QuantumState.cast hsg_w.symm ∘ QuantumState.cast hsg_w) = id :=
        funext hcast_id
      rw [hid, PMF.map_id] at hinv
      rw [hinv, PMF.map_bind]
      refine pmf_bind_congr_support _ _ _ fun m hm_supp => ?_
      have hm : m.length = lam := by
        rw [BitString.uniformList, PMF.mem_support_map_iff] at hm_supp
        obtain ⟨v, -, rfl⟩ := hm_supp; exact List.length_ofFn
      rw [PMF.map_comp]
      congr 1; funext ct
      dsimp only [Function.comp_apply]
      rw [dite_eq_left hm, dite_eq_left hm]
    rw [hA_eq, PMF.bind_comm, hsg_eval_eq, PMF.bind_bind]
    refine pmf_bind_congr_support _ _ _ fun mStar hmStar => ?_
    have hmlen : mStar.length = lam := by
      rw [BitString.uniformList, PMF.mem_support_map_iff] at hmStar
      obtain ⟨v, -, rfl⟩ := hmStar; exact List.length_ofFn
    rw [PMF.bind_map]
    refine pmf_bind_congr_support _ _ _ fun ctStar _ => ?_
    dsimp only [Function.comp_apply, Bool.false_eq_true, ↓reduceIte]
    rw [dite_eq_left hmlen, dite_eq_left hmlen]
    congr 1; funext k'
    have hst_eq :
        (stateOfCt x.length mStar
          (by
            have h1 := henc_out_le x mStar
              (by rw [unframe_encPair_encUnary, encUnary_apply, List.length_replicate]; exact hmlen)
            rwa [dropFrame_encPair_encUnary, unframe_padWord] at h1)
          (by simp [x, encUnary_apply, hmlen]; omega) ctStar).cast hsg_w.symm =
        (stateOfCt (n_in lam) mStar
          (by
            rw [← hlen_x]
            have h1 := henc_out_le x mStar
              (by rw [unframe_encPair_encUnary, encUnary_apply, List.length_replicate]; exact hmlen)
            rwa [dropFrame_encPair_encUnary, unframe_padWord] at h1)
          (by dsimp [n_in]; omega) ctStar).cast ((congrArg outW hlen_x.symm).trans hsg_w.symm) := by
      have hsc := hstate_cast hlen_x mStar rfl
        (by
          have h1 := henc_out_le x mStar
            (by rw [unframe_encPair_encUnary, encUnary_apply, List.length_replicate]; exact hmlen)
          rwa [dropFrame_encPair_encUnary, unframe_padWord] at h1)
        (by
          rw [← hlen_x]
          have h1 := henc_out_le x mStar
            (by rw [unframe_encPair_encUnary, encUnary_apply, List.length_replicate]; exact hmlen)
          rwa [dropFrame_encPair_encUnary, unframe_padWord] at h1)
        (by simp [x, encUnary_apply, hmlen]; omega) (by dsimp [n_in]; omega) ctStar
      rw [QuantumState.cast_rfl] at hsc
      rw [← hsc]
      apply QuantumState.ext; ext u v
      simp only [QuantumState.cast_density]
      congr 1
    rw [hst_eq, QuantumInputQPT.evalBit_cast, hevalBit_ver]
  have htrue_le (lam : ℕ) : (S.indCpaGame Adv lam true true).toReal ≤ (1 / 2 : ℝ) ^ lam := by
    have hall : S.indCpaGame Adv lam true true ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ lam) := by
      rw [hgame_eq lam true, PMF.bind_apply]
      calc ∑' sk, S.gen.eval (encUnary lam) sk * _
          ≤ ∑' sk, S.gen.eval (encUnary lam) sk * ENNReal.ofReal ((1 / 2 : ℝ) ^ lam) := by
            refine tsum_le_tsum fun sk => mul_le_mul_of_nonneg_left ?_ zero_le
            rw [PMF.bind_apply]
            calc ∑' pairs, _ * _ ≤ ∑' pairs, _ * ENNReal.ofReal ((1 / 2 : ℝ) ^ lam) := by
                  refine tsum_le_tsum fun pairs => mul_le_mul_of_nonneg_left ?_ zero_le
                  let q_ct := S.enc.outWidth
                    (encPair encBits encBits (sk, List.replicate lam false)).length
                  let copiesState : QuantumState (t.eval lam * outW (n_in lam)) :=
                    QuantumState.tensorTuple fun i =>
                      if hsk' : sk.length ≤ L_sk lam ∧ (pairs i).1.length = lam then
                        stateOfCt (n_in lam) (pairs i).1
                          (by
                            have h1 := henc_out_le (encPair encUnary encBits
                              (lam, BitString.padWord (L_sk lam) sk)) (List.replicate lam false)
                              (by simp [encUnary_apply])
                            rw [dropFrame_encPair_encUnary, unframe_padWord,
                              hnin_eq lam sk hsk'.1] at h1
                            exact h1)
                          (by have := hsk'.2; dsimp [n_in]; omega) (pairs i).2
                      else QuantumState.zero (outW (n_in lam))
                  let μ : PMF (List Bool) :=
                    (S.enc.eval (encPair encBits encBits
                      (sk, List.replicate lam false))).bind fun ctStar =>
                      (A.eval (encUnary lam) copiesState).bind fun k' =>
                        S.dec.eval (unframe k') ctStar
                  have hmu_eq :
                      ((BitString.uniformList lam).bind fun mStar =>
                        (S.enc.eval (encPair encBits encBits
                          (sk, List.replicate lam false))).bind fun ctStar =>
                          if hmStar : mStar.length = lam then
                            (A.eval (encUnary lam) copiesState).bind fun k' =>
                              (S.dec.eval (unframe k') ctStar).map fun m' => decide (m' = mStar)
                          else PMF.pure false) =
                      (BitString.uniformList lam).bind fun mStar =>
                        μ.map fun m' => decide (m' = mStar) := by
                    refine pmf_bind_congr_support _ _ _ fun mStar hmStar => ?_
                    have hmlen : mStar.length = lam := by
                      rw [BitString.uniformList, PMF.mem_support_map_iff] at hmStar
                      obtain ⟨v, -, rfl⟩ := hmStar; exact List.length_ofFn
                    dsimp only [μ]
                    rw [PMF.map_bind]
                    congr 1; funext ctStar
                    rw [dite_eq_left hmlen, PMF.map_bind]
                  have hbound := prob_eq_uniform_le_inv_two_pow lam μ
                  rw [← hmu_eq] at hbound
                  exact (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _)
                    (by positivity)).mpr hbound
              _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ lam) := by
                  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ lam) := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hall
  have hAdv_res : Adv.HasPolyResource false := by
    let pCls : Polynomial ℕ :=
      Polynomial.C 2 * Polynomial.X + Polynomial.C 1 +
        (t + Polynomial.C 1) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) + Polynomial.C 4
    let pQ : Polynomial ℕ := t * Polynomial.X
    refine QSKEIndCpaAdversary.hasPolyResource_of_q₂_zero (fun _ => rfl)
      Polynomial.X pCls pQ ?_ ?_
    · intro lam Lc Wq k hk cls q hr
      have ht_le : t.eval lam ≤ t.eval (lam + Lc + Wq) := by
        rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
        exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) i)
      have hinv : ∀ r ≤ t.eval lam, ∀ c q',
          IndCpaReachPre false Adv.queryStep lam Lc Wq r c q' →
            q' ≤ r * Wq ∧ (r = 0 ∧ c = encUnary lam ∨
              ∃ ms, c = encSt (lam, ms) ∧ ms.length = r ∧ ∀ m ∈ ms, m.length = lam) := by
        intro r
        induction r with
        | zero =>
          intro _ c q' h0; cases h0; exact ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩
        | succ r ih =>
          intro hr' c q' hstep
          cases hstep with
          | @step _ cls0 q0 out0 ρ0 ρ0' hprev hmem ct wct hct =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hct ⊢
            obtain ⟨hq0, h0⟩ := ih (by omega) cls0 q0 hprev
            have hq' : Adv.queryStep.outWidth cls0.length q0 = q0 :=
              QuantumChannelQPT.outWidth_ofProbComp _ _ _ _
            have hout := QuantumChannelQPT.mem_support_ofProbComp hmem
            rcases h0 with ⟨hr0, rfl⟩ | ⟨ms, rfl, hms, hall⟩
            · subst hr0
              dsimp only [queryProg] at hout
              rw [all_id_encUnary, ite_eq_left rfl, encUnary_apply, List.length_replicate,
                ProbComp.eval_bind, BitString.eval_sampleList, PMF.mem_support_bind_iff] at hout
              obtain ⟨m, hm_mem, hout⟩ := hout
              rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
              subst hout
              refine ⟨by rw [hq']; nlinarith, Or.inr ⟨[m], by rw [dropFrame_encPair_encBits], rfl,
                fun u hu => by
                  simp only [List.mem_singleton] at hu; subst hu
                  exact BitString.length_of_mem_support_uniformList hm_mem⟩⟩
            · dsimp only [queryProg] at hout
              rw [all_id_encPair, ite_eq_right Bool.false_ne_true] at hout
              simp only [encSt, decSt.decode_enc] at hout
              rw [ProbComp.eval_bind, BitString.eval_sampleList, PMF.mem_support_bind_iff] at hout
              obtain ⟨m, hm_mem, hout⟩ := hout
              rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
              subst hout
              refine ⟨by rw [hq']; nlinarith, Or.inr ⟨ms ++ [m],
                by rw [dropFrame_encPair_encBits], by simp [hms], fun u hu => ?_⟩⟩
              simp only [List.mem_append, List.mem_singleton] at hu
              rcases hu with hu | rfl
              · exact hall u hu
              · exact BitString.length_of_mem_support_uniformList hm_mem
      have hq1 : Adv.q₁ lam = t.eval lam := rfl
      obtain ⟨hq0, hshape⟩ := hinv k (by omega) cls q hr
      refine ⟨?_, ?_, fun hlt ρ out ρ' hmem => ?_⟩
      · rcases hshape with ⟨_, rfl⟩ | ⟨ms, rfl, hms, hall⟩
        · simp only [encUnary_apply, List.length_replicate, pCls, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          omega
        · have hlist := length_encList_bits_le_mul ms lam (fun u hu => (hall u hu).le)
          have hst_len : (encSt (lam, ms)).length ≤ 2 * lam + 1 + ms.length * (2 * lam + 1) := by
            simp only [encSt, length_encPair, encUnary_apply, List.length_replicate]
            omega
          have hmul_le : ms.length * (2 * lam + 1) ≤
              (t.eval (lam + Lc + Wq) + 1) * (2 * (lam + Lc + Wq) + 1) :=
            Nat.mul_le_mul (by omega) (by omega)
          simp only [pCls, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          omega
      · simp only [pQ, Polynomial.eval_mul, Polynomial.eval_X]
        exact hq0.trans (Nat.mul_le_mul ((show k ≤ t.eval lam by omega).trans ht_le) (by omega))
      · have hout := QuantumChannelQPT.mem_support_ofProbComp hmem
        rcases hshape with ⟨_, rfl⟩ | ⟨ms, rfl, _, _⟩
        · dsimp only [queryProg] at hout
          rw [all_id_encUnary, ite_eq_left rfl, encUnary_apply, List.length_replicate,
            ProbComp.eval_bind, BitString.eval_sampleList, PMF.mem_support_bind_iff] at hout
          obtain ⟨m, hm_mem, hout⟩ := hout
          rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
          subst hout
          rw [unframe_encPair_encBits, BitString.length_of_mem_support_uniformList hm_mem]; simp
        · dsimp only [queryProg] at hout
          rw [all_id_encPair, ite_eq_right Bool.false_ne_true] at hout
          simp only [encSt, decSt.decode_enc] at hout
          rw [ProbComp.eval_bind, BitString.eval_sampleList, PMF.mem_support_bind_iff] at hout
          obtain ⟨m, hm_mem, hout⟩ := hout
          rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
          subst hout
          rw [unframe_encPair_encBits, BitString.length_of_mem_support_uniformList hm_mem]; simp
    · intro lam Lc Wq cls q hr ρ chOut ρc hmem _
      have hout := QuantumChannelQPT.mem_support_ofProbCompWithQ hmem
      have hshape_lam : cls = encUnary lam ∨ ∃ ms, cls = encSt (lam, ms) := by
        have hinv0 : ∀ r c q', IndCpaReachPre false Adv.queryStep lam Lc Wq r c q' →
            c = encUnary lam ∨ ∃ ms, c = encSt (lam, ms) := by
          intro r; induction r with
          | zero => intro c q' h0; cases h0; exact Or.inl rfl
          | succ r ih =>
            intro c q' hstep
            cases hstep with
            | @step _ cls0 q0 out0 ρ0 ρ0' hprev hmem0 ct wct hct =>
              have ho := QuantumChannelQPT.mem_support_ofProbComp hmem0
              rcases ih cls0 q0 hprev with rfl | ⟨ms, rfl⟩
              · dsimp only [queryProg] at ho
                rw [all_id_encUnary, ite_eq_left rfl, encUnary_apply, List.length_replicate,
                  ProbComp.eval_bind, PMF.mem_support_bind_iff] at ho
                obtain ⟨m, _, ho⟩ := ho
                rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at ho
                subst ho
                exact Or.inr ⟨[m],
                  by simp only [Bool.false_eq_true, ↓reduceIte, dropFrame_encPair_encBits]⟩
              · dsimp only [queryProg] at ho
                rw [all_id_encPair, ite_eq_right Bool.false_ne_true] at ho
                simp only [encSt, decSt.decode_enc] at ho
                rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at ho
                obtain ⟨m, _, ho⟩ := ho
                rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at ho
                subst ho
                exact Or.inr ⟨ms ++ [m],
                  by simp only [Bool.false_eq_true, ↓reduceIte, dropFrame_encPair_encBits]; rfl⟩
        exact hinv0 (t.eval lam) cls q hr
      rcases hshape_lam with rfl | ⟨ms, rfl⟩
      · dsimp only [chooseProg] at hout
        rw [all_id_encUnary, ite_eq_left rfl, encUnary_apply, List.length_replicate,
          ProbComp.eval_bind, BitString.eval_sampleList, PMF.mem_support_bind_iff] at hout
        obtain ⟨mStar, hm, hout⟩ := hout
        rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
        subst hout
        rw [unframe_encPair_encBits, BitString.length_of_mem_support_uniformList hm]; simp
      · dsimp only [chooseProg] at hout
        rw [all_id_encPair, ite_eq_right Bool.false_ne_true] at hout
        simp only [encSt, decSt.decode_enc] at hout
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

end Papers.arxiv_2506_19542
