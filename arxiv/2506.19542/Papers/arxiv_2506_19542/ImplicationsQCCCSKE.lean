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

public import Papers.arxiv_2506_19542.MainTheorem
public import Papers.arxiv_2506_19542.EncryptionConsequences
public import Papers.arxiv_2506_19542.QCCCToOWSG
import Papers.arxiv_2506_19542.ClassicalQPTLoop
import Papers.arxiv_2506_19542.ImplicationsHelpers
import Papers.arxiv_2506_19542.ImplicationsQCCCSKESim
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind

/-!
# Implications of `(Q, Q, C)`-iO (`thm:QQC_QCCC_SKE` and `cor:QQC_EVOWPuzz`)

This module proves Section 5.2 (`implication.tex:100-119`) of Morimae, Shirakawa, and Yamakawa
(`arXiv:2506.19542`): assuming `NP ⊈ i.o.BQP` and the existence of `(Q, Q, C)`-iO for classical
circuits, there exists an adaptive IND-CPA secure QCCC symmetric-key encryption scheme (`QCCCSKE`),
and consequently `EVOWPuzz`, `OWPuzz`, `MixedOWSG`, `QEFIDPair`, and `EFIPair`.

## Main results

* `thm_QQC_QCCC_SKE` (Theorem `thm:QQC_QCCC_SKE`): `NP ⊈ i.o.BQP` and `(Q, Q, C)`-iO imply
  `Nonempty QCCCSKE`.
* `cor_QQC_EVOWPuzz` (Corollary `cor:QQC_EVOWPuzz`): `NP ⊈ i.o.BQP` and `(Q, Q, C)`-iO imply
  `EVOWPuzz`, `OWPuzz`, `MixedOWSG`, `QEFIDPair`, and `EFIPair`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Quantum
open Cslib.Probability Cslib.Crypto Matrix Turing.MultiTapeTM
open scoped NNReal ComplexOrder

/-! ### Bit-by-Bit Point/Zero Obfuscation Encryption and Decryption -/

/-- Build the `QCCCSKEScheme` encryption `ClassicalQPT` obfuscating `P_{k, s(lam)}` on `true`
bits and `Z_{m(lam), s(lam)}` on `false` bits. -/
private theorem exists_qcccSkeEncQPT {X Y : Mode} (O : ClassicalEncObf X Y)
    (m s : ℕ → ℕ)
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (hs_pt : ComputableInPolyTime s encUnary encUnary) :
    ∃ enc : ClassicalQPT, ∀ (lam : ℕ) (k : BitString (m lam)) (msg : List Bool),
      enc.eval (encPair encBits encBits (encPair encUnary encBits (lam, List.ofFn k), msg)) =
        (encObfBitList
          (O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩)
          (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩) msg).map (encList encBits) := by
  let decSk : Decoder (encPair encUnary encBits) := Decoder.unary.pair Decoder.bits
  let circOf (lam : ℕ) (k : List Bool) (b : Bool) : BoolCircuit :=
    if b then ⟨k.length, pointCircuit k (s lam)⟩ else ⟨m lam, zeroCircuit (m lam) (s lam)⟩
  have hcirc_pt : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Bool => circOf p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encBool) (Boolean.encCircuit 1) := by
    have hp1 := ComputableInPolyTime.fst (encPair encUnary encBits) encBool
    have hlam := (ComputableInPolyTime.fst encUnary encBits).comp hp1
    have hk := (ComputableInPolyTime.snd encUnary encBits).comp hp1
    have hb := ComputableInPolyTime.snd (encPair encUnary encBits) encBool
    have hpt := computableInPolyTime_pointCircuit.comp (hk.prod (hs_pt.comp hlam))
    have hzr := computableInPolyTime_zeroCircuit.comp ((hm_pt.comp hlam).prod (hs_pt.comp hlam))
    exact ComputableInPolyTime.ite' hb hpt hzr
  have hcircX_pt : ComputableInPolyTime
      (fun q : List Bool × ℕ =>
        let sk := decSk.decode (unframe q.1)
        circOf sk.1 sk.2 ((dropFrame q.1).getD q.2 false))
      (encPair encBits encUnary) (Boolean.encCircuit 1) := by
    have hx := ComputableInPolyTime.fst encBits encUnary
    have hidx := ComputableInPolyTime.snd encBits encUnary
    have hsk := decSk.computableInPolyTime.comp (ComputableInPolyTime.unframe.comp hx)
    have hb := ComputableInPolyTime.bitsGetDWithInput (ComputableInPolyTime.dropFrame.comp hx)
      hidx false
    exact hcirc_pt.comp (hsk.prod hb)
  have hlamX_pt : ComputableInPolyTime
      (fun q : List Bool × ℕ => (decSk.decode (unframe q.1)).1)
      (encPair encBits encUnary) encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp
      (decSk.computableInPolyTime.comp
        (ComputableInPolyTime.unframe.comp (ComputableInPolyTime.fst encBits encUnary)))
  have hwStep_pt : ComputableInPolyTime
      (fun q : List Bool × ℕ =>
        let sk := decSk.decode (unframe q.1)
        let C := circOf sk.1 sk.2 ((dropFrame q.1).getD q.2 false)
        O.obfWidth sk.1 C.1 C.2.size)
      (encPair encBits encUnary) encUnary :=
    O.polyTime_obfWidth.comp
      ((hlamX_pt.prod (computableInPolyTime_circuit_inLen.comp hcircX_pt)).prod
        (computableInPolyTime_circuit_size.comp hcircX_pt))
  obtain ⟨cw, dw, hpbW⟩ := exists_poly_bound hwStep_pt
  let W (n : ℕ) : ℕ := cw * (3 * n + 2) ^ dw
  have hW_pt : ComputableInPolyTime W encUnary encUnary :=
    (ComputableInPolyTime.const cw).unary_mul'
      ((ComputableInPolyTime.unary_pow dw).comp
        (((ComputableInPolyTime.const 3).unary_mul'
          (ComputableInPolyTime.id' (encIn := encUnary))).unary_add' (.const 2)))
  have hobfArg_pt : ComputableInPolyTime
      (fun q : List Bool × ℕ =>
        let sk := decSk.decode (unframe q.1)
        (sk.1, circOf sk.1 sk.2 ((dropFrame q.1).getD q.2 false)))
      (encPair encBits encUnary) (encPair encUnary (Boolean.encCircuit 1)) :=
    hlamX_pt.prod hcircX_pt
  have hshiftO_pt : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits encUnary) encBits
      (fun q : List Bool × ℕ =>
        let sk := decSk.decode (unframe q.1)
        let C := circOf sk.1 sk.2 ((dropFrame q.1).getD q.2 false)
        shiftProgram 0 (O.obfWidth sk.1 C.1 C.2.size) (O.obfProgram (sk.1, C))) :=
    isOraclePPTOn_shiftProgram O.obfOraclePPT hobfArg_pt (.const 0) hwStep_pt
  obtain ⟨co, do_, hlenO⟩ := hshiftO_pt.length_le
  have hlen_encList_mul : ∀ (l : List (List Bool)) (B : ℕ),
      (∀ o ∈ l, o.length ≤ B) → (encList encBits l).length ≤ l.length * (2 * B + 1) := by
    intro l B hB
    induction l with
    | nil => simp [encList_nil]
    | cons x xs ih =>
      simp only [encList_cons, List.length_append, length_frame, encBits_apply, List.length_cons]
      have hx := hB x (List.mem_cons_self ..)
      have hxs := ih (fun o ho => hB o (List.mem_cons_of_mem _ ho))
      nlinarith
  let stepProg (x : List Bool) (st : ℕ × List (List Bool)) :
      WordOracleComp DeviceOp (ℕ × List (List Bool)) := do
    let sk := decSk.decode (unframe x)
    let C := circOf sk.1 sk.2 ((dropFrame x).getD st.1 false)
    let obf ← shiftProgram 0 (O.obfWidth sk.1 C.1 C.2.size) (O.obfProgram (sk.1, C))
    resetRange 0 (W x.length)
    pure (st.1 + 1, st.2 ++ [obf])
  let prog (x : List Bool) : WordOracleComp DeviceOp (List Bool) :=
    (fun st => encList encBits st.2) <$> OracleComp.iterate (dropFrame x).length (stepProg x) (0,
      [])
  have hprog_pt : IsOraclePPTOn (Operation := DeviceOp) encBits encBits prog := by
    let eSt := encPair encUnary (encList encBits)
    have hstep_pt : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits eSt) eSt
        (fun p : List Bool × (ℕ × List (List Bool)) => stepProg p.1 p.2) := by
      have hx := ComputableInPolyTime.fst encBits eSt
      have hst := ComputableInPolyTime.snd encBits eSt
      have hidx := (ComputableInPolyTime.fst encUnary (encList encBits)).comp hst
      have hxidx := hx.prod hidx
      have h1 : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits eSt) encBits
          (fun p =>
            let sk := decSk.decode (unframe p.1)
            let C := circOf sk.1 sk.2 ((dropFrame p.1).getD p.2.1 false)
            shiftProgram 0 (O.obfWidth sk.1 C.1 C.2.size) (O.obfProgram (sk.1, C))) :=
        hshiftO_pt.preprocess hxidx
      have h2 : IsOraclePPTOn (Operation := DeviceOp) (encPair (encPair encBits eSt) encBits)
          encUnit (fun q => resetRange 0 (W q.1.1.length)) :=
        isOraclePPTOn_resetRange (.const 0)
          (hW_pt.comp (ComputableInPolyTime.length_bits.comp
            (hx.comp (ComputableInPolyTime.fst (encPair encBits eSt) encBits))))
      have h3 : IsOraclePPTOn (Operation := DeviceOp)
          (encPair (encPair (encPair encBits eSt) encBits) encUnit) eSt
          (fun r => pure (r.1.1.2.1 + 1, r.1.1.2.2 ++ [r.1.2])) := by
        have hr1 := ComputableInPolyTime.fst (encPair (encPair encBits eSt) encBits) encUnit
        have hobf := (ComputableInPolyTime.snd (encPair encBits eSt) encBits).comp hr1
        have hst' := hst.comp ((ComputableInPolyTime.fst (encPair encBits eSt) encBits).comp hr1)
        have hidx' := ((ComputableInPolyTime.fst encUnary (encList encBits)).comp hst').unary_add'
          (.const 1)
        have hacc' := (ComputableInPolyTime.snd encUnary (encList encBits)).comp hst'
        have hsing : ComputableInPolyTime (fun w : List Bool => [w]) encBits (encList encBits) :=
          (ComputableInPolyTime.cons encBits).comp
            ((ComputableInPolyTime.id' (encIn := encBits)).prod (.const []))
        exact (hidx'.prod ((ComputableInPolyTime.listAppend encBits).comp
          (hacc'.prod (hsing.comp hobf)))).isOraclePPTOn
      exact h1.bind_with (h2.bind_with h3)
    let obfBound (n : ℕ) : ℕ := co * (3 * n + 2) ^ do_
    let inv (x : List Bool) (i : ℕ) (st : ℕ × List (List Bool)) : Prop :=
      st.1 = i ∧ st.2.length = i ∧ ∀ o ∈ st.2, o.length ≤ obfBound x.length
    have hinv_step : ∀ x i st, i < (dropFrame x).length → inv x i st →
        ∀ next ∈ OracleComp.support (stepProg x st), inv x (i + 1) next := by
      intro x i st hi ⟨h1, h2, h3⟩ next hnext
      obtain ⟨obf, hobf, hnext⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
      obtain ⟨_, -, hnext⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
      have heq := OracleComp.eq_of_mem_supportWith_pure hnext; subst heq
      refine ⟨by omega, by simp [h2], fun u hu => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact h3 u hu
      · have hi_le : st.1 ≤ x.length := by have := length_dropFrame_le x; omega
        obtain ⟨State, oracle, s0, s1, hrun⟩ := ProbOracleComp.mem_support_iff_exists.mp hobf
        rw [← ProbOracleComp.runWith_eq_run_interpret] at hrun
        have hlo := hlenO (x, st.1) State oracle s0 s1 u hrun
        simp only [length_encPair, encBits_apply, encUnary_apply, List.length_replicate] at hlo
        exact hlo.trans (Nat.mul_le_mul_left co (Nat.pow_le_pow_left (by omega) do_))
    let szBound (x : List Bool) : ℕ := 2 * x.length + 1 + x.length * (2 * obfBound x.length + 1)
    have hsz_pb : PolyBounded (fun x : List Bool => x.length) szBound := by
      have hobf_pt : ComputableInPolyTime (fun x : List Bool => obfBound x.length)
          encBits encUnary :=
        (ComputableInPolyTime.const co).unary_mul'
          ((ComputableInPolyTime.unary_pow do_).comp
            (((ComputableInPolyTime.const 3).unary_mul'
              ComputableInPolyTime.length_bits).unary_add' (.const 2)))
      have hsz_pt : ComputableInPolyTime szBound encBits encUnary :=
        ((((ComputableInPolyTime.const 2).unary_mul' ComputableInPolyTime.length_bits).unary_add'
          (.const 1)).unary_add'
          (ComputableInPolyTime.length_bits.unary_mul'
            (((ComputableInPolyTime.const 2).unary_mul' hobf_pt).unary_add' (.const 1))))
      exact hsz_pt.polyBounded
    have hiter := (IsOraclePPTOn.iterateWith_spec (Operation := DeviceOp)
      (input := encBits) (stateEncoding := eSt)
      (count := fun x => (dropFrame x).length) (initial := fun _ => (0, []))
      (step := stepProg) (ComputableInPolyTime.length_bits.comp ComputableInPolyTime.dropFrame)
      (.const (0, [])) hstep_pt inv (fun _ => ⟨rfl, rfl, fun _ h => by cases h⟩) hinv_step
      hsz_pb (fun x i st hi ⟨h1, h2, h3⟩ => by
        have hxlen : i ≤ x.length := le_trans hi (length_dropFrame_le x)
        have hl := hlen_encList_mul st.2 (obfBound x.length) h3
        simp only [eSt, length_encPair, encUnary_apply, List.length_replicate, szBound]
        have hmul : st.2.length * (2 * obfBound x.length + 1) ≤
            x.length * (2 * obfBound x.length + 1) := Nat.mul_le_mul_right _ (by omega)
        omega)).1
    exact hiter.map (ComputableInPolyTime.encoding_comp
      (ComputableInPolyTime.snd encUnary (encList encBits)))
  refine ⟨⟨W, prog, hW_pt, hprog_pt⟩, fun lam k msg => ?_⟩
  set x := encPair encBits encBits (encPair encUnary encBits (lam, List.ofFn k), msg)
  have hsk_dec : decSk.decode (unframe x) = (lam, List.ofFn k) := by
    rw [unframe_encPair_encBits]; exact decSk.decode_enc _
  have hmsg_dec : dropFrame x = msg := dropFrame_encPair encBits encBits _ _
  have hloop : ∀ r (hr : r ≤ msg.length),
      ProbOracleComp.runWith (qHandler (W x.length))
        (OracleComp.iterate r (stepProg x) (0, [])) (zeroDevice (W x.length)) =
      (encObfBitList (O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩)
        (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩) (msg.take r)).map
        fun os => ((r, os), zeroDevice (W x.length)) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, encObfBitList_nil]
    | succ r ih =>
      intro hr
      rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, ih (by omega), PMF.bind_map]
      have htake : msg.take (r + 1) = msg.take r ++ [msg[r]'(by omega)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp
      rw [htake, encObfBitList_append, PMF.map_bind]
      congr 1; funext os
      dsimp only [Function.comp_apply, stepProg]
      have hget : msg.getD r false = msg[r]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rw [hsk_dec, hmsg_dec, hget]
      set C := circOf lam (List.ofFn k) (msg[r]'(by omega))
      have hw_le : O.obfWidth lam C.1 C.2.size ≤ W x.length := by
        have hr_le : r ≤ x.length := by have := length_dropFrame_le x; rw [hmsg_dec] at this; omega
        have hp := hpbW (x, r)
        rw [length_encPair, encBits_apply, encUnary_apply, List.length_replicate] at hp
        dsimp only at hp
        rw [hsk_dec, hmsg_dec, hget] at hp
        dsimp only [W]
        exact hp.trans (Nat.mul_le_mul_left cw (Nat.pow_le_pow_left (by omega) dw))
      have h0w : 0 + O.obfWidth lam C.1 C.2.size ≤ W x.length := by simpa using hw_le
      have hC_eq : C = if msg[r]'(by omega) then ⟨m lam, pointCircuitBit k (s lam)⟩
          else ⟨m lam, zeroCircuit (m lam) (s lam)⟩ := by
        dsimp only [C, circOf]
        cases msg[r]'(by omega)
        · rfl
        · exact (boolCircuit_pointCircuitBit k (s lam)).symm
      rw [ProbOracleComp.runWith_bind, ← productDevice_zero h0w,
        runWith_shiftProgram_product (off := 0) h0w, PMF.bind_map]
      simp only [Function.comp_def]
      have hstep_r :
          ((ProbOracleComp.runWith (qHandler (O.obfWidth lam C.1 C.2.size))
            (O.obfProgram (lam, C)) (zeroDevice (O.obfWidth lam C.1 C.2.size))).bind fun p =>
              ProbOracleComp.runWith (qHandler (W x.length))
                (resetRange 0 (W x.length) >>= fun _ => pure (r + 1, os ++ [p.1]))
                (productDevice (off := 0) h0w p.2
                  (QuantumState.zero (W x.length - O.obfWidth lam C.1 C.2.size)))) =
          (O.obfEval lam C).map fun o => ((r + 1, os ++ [o]), zeroDevice (W x.length)) := by
        rw [ClassicalEncObf.obfEval_eq, PMF.map_comp, ← PMF.bind_pure_comp]
        congr 1; funext ⟨o, s'⟩
        rw [ProbOracleComp.runWith_bind, runWith_resetRange_eq_zeroDevice, PMF.pure_bind,
          ProbOracleComp.runWith_pure]
        rfl
      rw [hstep_r, productDevice_zero h0w, hC_eq]
      simp only [encObfBitList_cons, encObfBitList_nil, PMF.map_bind, pmf_map_pure]
      cases msg[r]'(by omega) <;> rfl
  rw [ClassicalQPT.eval_eq]
  change (ProbOracleComp.runWith (qHandler (W x.length)) (prog x)
    (zeroDevice (W x.length))).map Prod.fst = _
  dsimp only [prog]
  rw [hmsg_dec, ProbOracleComp.runWith_map, hloop msg.length le_rfl, List.take_length,
    PMF.map_comp, PMF.map_comp]
  rfl

/-- Build the `QCCCSKEScheme` decryption `ClassicalQPT` evaluating each obfuscated circuit in
`ct = encList encBits obfs` on `k`. -/
private theorem exists_qcccSkeDecQPT {X Y : Mode} (O : ClassicalEncObf X Y) :
    ∃ dec : ClassicalQPT, ∀ (lam : ℕ) (k : List Bool) (obfs : List (List Bool)),
      dec.eval (encPair encBits encBits (encPair encUnary encBits (lam, k), encList encBits obfs)) =
        decObfBitList O k obfs := by
  let decSk : Decoder (encPair encUnary encBits) := Decoder.unary.pair Decoder.bits
  let countFn (x : List Bool) : ℕ := (Decoder.bits.list.decode (dropFrame x)).length
  have hcount_pt : ComputableInPolyTime countFn encBits encUnary :=
    list_length_polyTime.comp (Decoder.bits.list.computableInPolyTime.comp
      ComputableInPolyTime.dropFrame)
  obtain ⟨cL, dL, hpbL⟩ := exists_poly_bound hcount_pt
  let eSt := encPair encBits encBits
  let initFn (x : List Bool) : List Bool × List Bool := (dropFrame x, [])
  have hinit_pt : ComputableInPolyTime initFn encBits eSt :=
    ComputableInPolyTime.dropFrame.prod (.const [])
  let prepQ (p : List Bool × (List Bool × List Bool)) :
      ProbComp (List Bool × (List Bool × List Bool)) :=
    let k := (decSk.decode (unframe p.1)).2
    pure (encPair encBits encBits (unframe p.2.1, k), (dropFrame p.2.1, p.2.2))
  have hprep_ppt : IsPPTOn (encPair encBits eSt) (encPair encBits eSt) prepQ := by
    have hx := ComputableInPolyTime.fst encBits eSt
    have hst := ComputableInPolyTime.snd encBits eSt
    have hrem := (ComputableInPolyTime.fst encBits encBits).comp hst
    have hacc := (ComputableInPolyTime.snd encBits encBits).comp hst
    have hk := (ComputableInPolyTime.snd encUnary encBits).comp
      (decSk.computableInPolyTime.comp (ComputableInPolyTime.unframe.comp hx))
    have hq := ComputableInPolyTime.encoding_comp ((ComputableInPolyTime.unframe.comp hrem).prod hk)
    exact (hq.prod ((ComputableInPolyTime.dropFrame.comp hrem).prod hacc)).isPPTOn
  let updFn (q : (List Bool × (List Bool × List Bool)) × List Bool) :
      ProbComp (List Bool × List Bool) :=
    pure (q.1.2.1, q.1.2.2 ++ [q.2.headD false])
  have hupd_ppt : IsPPTOn (encPair (encPair encBits eSt) encBits) eSt updFn := by
    have h1 := ComputableInPolyTime.fst (encPair encBits eSt) encBits
    have hans := ComputableInPolyTime.snd (encPair encBits eSt) encBits
    have hst := (ComputableInPolyTime.snd encBits eSt).comp h1
    have hrem := (ComputableInPolyTime.fst encBits encBits).comp hst
    have hacc := (ComputableInPolyTime.snd encBits encBits).comp hst
    have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by fun_prop
    have hbit := hsing.comp (ComputableInPolyTime.headD false |>.comp hans)
    exact (hrem.prod (ComputableInPolyTime.bitsAppend hacc hbit)).isPPTOn
  let finFn (p : List Bool × (List Bool × List Bool)) : List Bool := p.2.2
  have hfin_pt : ComputableInPolyTime finFn (encPair encBits eSt) encBits :=
    (ComputableInPolyTime.snd encBits encBits).comp (ComputableInPolyTime.snd encBits eSt)
  let inv (x : List Bool) (i : ℕ) (st : List Bool × List Bool) : Prop :=
    st.1.length ≤ x.length ∧ st.2.length = i
  let dec := O.eval.evalLoop countFn hcount_pt initFn hinit_pt prepQ hprep_ppt updFn hupd_ppt
    finFn hfin_pt inv
    (fun x => ⟨length_dropFrame_le x, rfl⟩)
    (fun x i st _ ⟨h1, h2⟩ q aux hqa ans st' hst' => by
      dsimp only [prepQ] at hqa; rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hqa
      have haux := congrArg Prod.snd hqa; subst haux
      dsimp only [updFn] at hst'; rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hst'
      subst hst'
      exact ⟨le_trans (length_dropFrame_le st.1) h1, by simp [h2]⟩)
    (cL + 3) (dL + 1)
    (fun x i st hi ⟨h1, h2⟩ => by
      have hc := hpbL x
      simp only [encBits_apply] at hc
      have hpow1 : 1 ≤ (x.length + 1) ^ (dL + 1) := one_le_pow₀ (by omega)
      have hpow2 : (x.length + 1) ^ dL ≤ (x.length + 1) ^ (dL + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hx_le : x.length ≤ (x.length + 1) ^ (dL + 1) :=
        le_trans (Nat.le_succ _) (Nat.le_self_pow (by omega) _)
      have hci : i ≤ cL * (x.length + 1) ^ (dL + 1) :=
        hi.trans (hc.trans (Nat.mul_le_mul_left cL hpow2))
      simp only [eSt, length_encPair, encBits_apply]
      nlinarith)
  refine ⟨dec, fun lam k obfs => ?_⟩
  set x := encPair encBits encBits (encPair encUnary encBits (lam, k), encList encBits obfs)
  have hsk_dec : decSk.decode (unframe x) = (lam, k) := by
    rw [unframe_encPair_encBits]; exact decSk.decode_enc _
  have hct_dec : dropFrame x = encList encBits obfs := dropFrame_encPair encBits encBits _ _
  have hcnt : countFn x = obfs.length := by
    dsimp only [countFn]; rw [hct_dec, Decoder.bits.list.decode_enc]
  rw [ClassicalQPT.eval_evalLoop, hcnt]
  let stepPMF (st : List Bool × List Bool) : PMF (List Bool × List Bool) :=
    (ProbComp.eval (prepQ (x, st))).bind fun qa =>
      (O.eval.eval qa.1).bind fun ans =>
        ProbComp.eval (updFn ((x, qa.2), ans))
  have hiter : ∀ (l₁ l₂ : List (List Bool)) (acc : List Bool),
      bindIterate l₁.length stepPMF (encList encBits (l₁ ++ l₂), acc) =
        (decObfBitList O k l₁).map fun bs => (encList encBits l₂, acc ++ bs) := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ acc
      simp [bindIterate_zero, decObfBitList_nil]
    | cons o os ih =>
      intro l₂ acc
      have hsplit_iter : ∀ n (a : List Bool × List Bool),
          bindIterate (n + 1) stepPMF a = (stepPMF a).bind (bindIterate n stepPMF) := by
        intro n
        induction n with
        | zero =>
          intro a
          rw [bindIterate_succ, bindIterate_zero, PMF.pure_bind]
          exact (PMF.bind_pure _).symm
        | succ n ihn =>
          intro a; rw [bindIterate_succ, ihn a, PMF.bind_bind]; rfl
      rw [List.length_cons, hsplit_iter]
      have hst1 : stepPMF (encList encBits ((o :: os) ++ l₂), acc) =
          (O.eval.eval (encPair encBits encBits (o, k))).map fun ans =>
            (encList encBits (os ++ l₂), acc ++ [ans.headD false]) := by
        dsimp only [stepPMF, prepQ, updFn]
        rw [hsk_dec, List.cons_append, unframe_encList_cons, dropFrame_encList_cons,
          ProbComp.eval_pure, PMF.pure_bind]
        simp only [ProbComp.eval_pure]
        exact PMF.bind_pure_comp _ _
      rw [hst1, PMF.bind_map, decObfBitList_cons, ClassicalEncObf.evalBit_eq,
        ClassicalQPT.evalBit_eq,
        PMF.map_bind, PMF.bind_map]
      congr 1; funext ans
      dsimp only [Function.comp_apply]
      rw [ih l₂ (acc ++ [ans.headD false]), PMF.map_comp]
      congr 1; funext bs
      simp [List.append_assoc]
  have hres := hiter obfs [] []
  simp only [List.append_nil, List.nil_append, encList_nil] at hres
  change ((bindIterate obfs.length stepPMF (dropFrame x, [])).map fun st => st.2) = _
  rw [hct_dec, hres, PMF.map_comp]
  have hid : ((fun st : List Bool × List Bool => st.2) ∘ fun bs => ([], bs)) = id := rfl
  rw [hid, PMF.map_id]

/-! ### Main Theorems (`thm:QQC_QCCC_SKE` and `cor:QQC_EVOWPuzz`) -/

/-- **Theorem `thm:QQC_QCCC_SKE`** (`implication.tex:104-113`): assuming `NP ⊈ i.o.BQP` and the
existence of `(Q, Q, C)`-iO for classical circuits, there exists an IND-CPA secure QCCC SKE
scheme. -/
theorem thm_QQC_QCCC_SKE {O : ClassicalEncObf .Q .Q} (hO : O.IsIO)
    (hNP : ¬ ∀ L ∈ Cslib.Complexity.NP encBits, PromiseProblem.ofSet L ∈ ioBQP) :
    Nonempty QCCCSKE := by
  classical
  obtain ⟨m, s, hm_pt, hs_pt, hs_ge, hmain⟩ := thm_main_classical hO hNP
  have hm_pb : PolynomiallyBounded m := by
    obtain ⟨c, d, hcd⟩ := exists_poly_bound hm_pt
    rw [polynomiallyBounded_iff_le]
    exact ⟨c, d, fun lam => by simpa [encUnary_apply] using hcd lam⟩
  have hs_pb : PolynomiallyBounded s := by
    obtain ⟨c, d, hcd⟩ := exists_poly_bound hs_pt
    rw [polynomiallyBounded_iff_le]
    exact ⟨c, d, fun lam => by simpa [encUnary_apply] using hcd lam⟩
  have hs_pos (lam : ℕ) : 1 ≤ s lam := by
    have h1 : 1 ≤ sMin (m lam) := by
      by_contra h
      have h0 : sMin (m lam) = 0 := by omega
      set c := pointCircuit (List.replicate (m lam) false) (sMin (m lam))
      have hsz : c.size = 0 := by rw [size_pointCircuit (by simp [h0]), h0]
      have hev : c.eval Boolean.interpretation (fun _ => false) 0 = true := by
        rw [eval_pointCircuit]; simp
      cases hwire : c.outputs 0 with
      | input i =>
        have hfalse : c.eval Boolean.interpretation (fun _ => false) 0 = false := by
          simp [Circuits.Circuit.eval, Program.trace_input, hwire]
        exact Bool.noConfusion (hev.symm.trans hfalse)
      | gate j => exact absurd j.isLt (by omega)
    exact le_trans h1 (hs_ge lam)
  -- Key generation `gen(1^lam) → encPair encUnary encBits (lam, k)`.
  let genProg (x : List Bool) : ProbComp (List Bool) :=
    (fun k => encPair encUnary encBits (x.length, k)) <$> BitString.sampleList (m x.length)
  have hgen_ppt : IsPPTOn encBits encBits genProg := by
    have hlam := ComputableInPolyTime.length_bits
    have h1 := (hm_pt.comp hlam).sampleList
    have h2 : ComputableInPolyTime (fun p : List Bool × List Bool =>
        encPair encUnary encBits (p.1.length, p.2)) (encPair encBits encBits) encBits :=
      ComputableInPolyTime.encoding_comp
        ((hlam.comp (ComputableInPolyTime.fst encBits encBits)).prod
          (ComputableInPolyTime.snd encBits encBits))
    exact h1.map_with h2
  let gen := ClassicalQPT.ofProbComp genProg hgen_ppt
  have hgen_eval (lam : ℕ) :
      gen.eval (encUnary lam) =
        (PMF.uniformOfFintype (BitString (m lam))).map
          fun k => encPair encUnary encBits (lam, List.ofFn k) := by
    rw [ClassicalQPT.eval_ofProbComp]
    dsimp only [genProg]
    rw [ProbComp.eval_map, encUnary_apply, List.length_replicate, BitString.eval_sampleList,
      BitString.uniformList, PMF.map_comp]
    rfl
  obtain ⟨enc, henc⟩ := exists_qcccSkeEncQPT O m s hm_pt hs_pt
  obtain ⟨dec, hdec⟩ := exists_qcccSkeDecQPT O
  let S : QCCCSKEScheme := { gen := gen, enc := enc, dec := dec }
  -- Step 1: Correctness `S.IsCorrect`.
  have hS_corr : S.IsCorrect := by
    intro msg hmsg_pb
    let errBit (lam : ℕ) (k : BitString (m lam)) (b : Bool) : ℝ :=
      (((O.obfEval lam (if b then ⟨m lam, pointCircuitBit k (s lam)⟩
          else ⟨m lam, zeroCircuit (m lam) (s lam)⟩)).bind fun obf =>
        (O.evalBit obf (List.ofFn k)).map fun b' => decide (b' ≠ b)) true).toReal
    -- Pick worst-case keys `k1*(lam)` for bit `true` and `k0*(lam)` for bit `false`.
    have hex1 (lam : ℕ) : ∃ k1 : BitString (m lam),
        ∀ k : BitString (m lam), errBit lam k true ≤ errBit lam k1 true :=
      Finset.exists_max_image Finset.univ (fun k => errBit lam k true) Finset.univ_nonempty |>
        fun ⟨k1, _, hk1⟩ => ⟨k1, fun k => hk1 k (Finset.mem_univ k)⟩
    have hex0 (lam : ℕ) : ∃ k0 : BitString (m lam),
        ∀ k : BitString (m lam), errBit lam k false ≤ errBit lam k0 false :=
      Finset.exists_max_image Finset.univ (fun k => errBit lam k false) Finset.univ_nonempty |>
        fun ⟨k0, _, hk0⟩ => ⟨k0, fun k => hk0 k (Finset.mem_univ k)⟩
    let k1 (lam : ℕ) : BitString (m lam) := (hex1 lam).choose
    let k0 (lam : ℕ) : BitString (m lam) := (hex0 lam).choose
    have hk1_max (lam : ℕ) (k : BitString (m lam)) : errBit lam k true ≤ errBit lam (k1 lam) true :=
      (hex1 lam).choose_spec k
    have hk0_max (lam : ℕ) (k : BitString (m lam)) : errBit lam k false ≤
      errBit lam (k0 lam) false :=
      (hex0 lam).choose_spec k
    obtain ⟨cm, dm, hmsg_le⟩ := polynomiallyBounded_iff_le.mp hmsg_pb
    -- Show total error is negligible by checking arbitrary degree `deg`.
    rw [negligible_iff_coe]
    intro deg
    let pBig : Polynomial ℕ :=
      Polynomial.C (4 * (cm + 1)) * (Polynomial.X + Polynomial.C 1) ^ (dm + deg + 1)
    obtain ⟨N1, hN1⟩ := single_eval_err_le_of_isCorrect hO.1 m
      (fun lam => pointCircuitBit (k1 lam) (s lam)) hm_pb
      (by simpa only [fun lam => size_pointCircuitBit (k1 lam) (hs_ge lam)] using hs_pb) pBig
    obtain ⟨N0, hN0⟩ := single_eval_err_le_of_isCorrect hO.1 m
      (fun lam => zeroCircuit (m lam) (s lam)) hm_pb
      (by simpa only [fun lam => size_zeroCircuit (hs_pos lam)] using hs_pb) pBig
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      (Filter.Eventually.of_forall fun _ => by positivity) ?_
    rw [Filter.eventually_atTop]
    refine ⟨max 1 (max N1 N0), fun lam hlam => ?_⟩
    have hlam1 : 1 ≤ lam := le_trans (le_max_left _ _) hlam
    have hlamN1 : N1 ≤ lam := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlam
    have hlamN0 : N0 ≤ lam := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlam
    have herr1 : errBit lam (k1 lam) true ≤ 2 / (((pBig.eval lam : ℕ) : ℝ) + 1) := by
      have h := hN1 lam hlamN1 (k1 lam)
      simpa only [errBit, ↓reduceIte, eval_pointCircuitBit, decide_true] using h
    have herr0 : errBit lam (k0 lam) false ≤ 2 / (((pBig.eval lam : ℕ) : ℝ) + 1) := by
      have h := hN0 lam hlamN0 (k0 lam)
      simpa only [errBit, Bool.false_eq_true, ↓reduceIte, eval_zeroCircuit] using h
    have herr_all (k : BitString (m lam)) (b : Bool) :
        errBit lam k b ≤ 2 / (((pBig.eval lam : ℕ) : ℝ) + 1) := by
      cases b
      · exact (hk0_max lam k).trans herr0
      · exact (hk1_max lam k).trans herr1
    have hper_k (k : BitString (m lam)) :
        (((S.enc.eval (encPair encBits encBits (encPair encUnary encBits (lam, List.ofFn k),
            msg lam))).bind fun ct =>
          (S.dec.eval (encPair encBits encBits (encPair encUnary encBits (lam, List.ofFn k),
            ct))).map fun msg' => decide (msg' ≠ msg lam)) true).toReal ≤
        ((msg lam).length : ℝ) * (2 / (((pBig.eval lam : ℕ) : ℝ) + 1)) := by
      change (((enc.eval _).bind fun ct => (dec.eval _).map _) true).toReal ≤ _
      rw [henc lam k (msg lam), PMF.bind_map]
      simp only [Function.comp_def, hdec lam (List.ofFn k)]
      have hub := decObfBitList_err_le O
        (O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩)
        (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩) (List.ofFn k) (msg lam)
      refine hub.trans ?_
      calc ∑ i : Fin (msg lam).length, _
          ≤ ∑ _i : Fin (msg lam).length, (2 / (((pBig.eval lam : ℕ) : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h := herr_all k (msg lam)[i]
            cases hb : (msg lam)[i] <;> simpa [errBit, hb] using h
        _ = ((msg lam).length : ℝ) * (2 / (((pBig.eval lam : ℕ) : ℝ) + 1)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hbound_R : ((msg lam).length : ℝ) * (2 / (((pBig.eval lam : ℕ) : ℝ) + 1)) ≤
        1 / ((lam : ℝ) ^ (deg + 1)) := by
      have hml : (msg lam).length ≤ cm * (lam + 1) ^ dm := hmsg_le lam
      have hp_val : pBig.eval lam = 4 * (cm + 1) * (lam + 1) ^ (dm + deg + 1) := by
        simp [pBig, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_X]
      have hpow_le : (lam : ℝ) ^ (deg + 1) ≤ ((lam + 1 : ℕ) : ℝ) ^ (deg + 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith) (deg + 1)
      have hml_R : ((msg lam).length : ℝ) ≤ (cm : ℝ) * ((lam + 1 : ℕ) : ℝ) ^ dm := by
        exact_mod_cast hml
      have hdenom_pos : (0 : ℝ) < ((pBig.eval lam : ℕ) : ℝ) + 1 := by positivity
      have hlam_pos : (0 : ℝ) < (lam : ℝ) ^ (deg + 1) := by
        have : (0 : ℝ) < lam := by exact_mod_cast (show 0 < lam by omega)
        positivity
      rw [mul_div_assoc', div_le_div_iff₀ hdenom_pos hlam_pos, one_mul, hp_val]
      have hpow_split : ((lam + 1 : ℕ) : ℝ) ^ (dm + deg + 1) =
          ((lam + 1 : ℕ) : ℝ) ^ dm * ((lam + 1 : ℕ) : ℝ) ^ (deg + 1) := by
        rw [show dm + deg + 1 = dm + (deg + 1) by omega, pow_add]
      have h1 : ((msg lam).length : ℝ) * 2 * (lam : ℝ) ^ (deg + 1) ≤
          (2 * (cm : ℝ)) * (((lam + 1 : ℕ) : ℝ) ^ dm * ((lam + 1 : ℕ) : ℝ) ^ (deg + 1)) := by
        calc ((msg lam).length : ℝ) * 2 * (lam : ℝ) ^ (deg + 1)
            ≤ ((cm : ℝ) * ((lam + 1 : ℕ) : ℝ) ^ dm) * 2 * ((lam + 1 : ℕ) : ℝ) ^ (deg + 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hml_R (by norm_num)) hpow_le
                (by positivity) (by positivity)
          _ = (2 * (cm : ℝ)) * (((lam + 1 : ℕ) : ℝ) ^ dm * ((lam + 1 : ℕ) : ℝ) ^ (deg + 1)) := by
              ring
      have hnn : (0 : ℝ) ≤ ((lam + 1 : ℕ) : ℝ) ^ dm * ((lam + 1 : ℕ) : ℝ) ^ (deg + 1) := by
        positivity
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_pow,
        hpow_split]
      nlinarith
    have hall_enn :
        (((S.gen.eval (encUnary lam)).bind fun sk =>
          (S.enc.eval (encPair encBits encBits (sk, msg lam))).bind fun ct =>
            (S.dec.eval (encPair encBits encBits (sk, ct))).map fun msg' =>
              decide (msg' ≠ msg lam)) true) ≤ ENNReal.ofReal (1 / ((lam : ℝ) ^ (deg + 1))) := by
      change (((gen.eval (encUnary lam)).bind _) true) ≤ _
      rw [hgen_eval lam, PMF.bind_map, PMF.bind_apply]
      calc ∑' k, (PMF.uniformOfFintype (BitString (m lam))) k * _
          ≤ ∑' k, (PMF.uniformOfFintype (BitString (m lam))) k *
              ENNReal.ofReal (1 / ((lam : ℝ) ^ (deg + 1))) := by
            refine tsum_le_tsum fun k => mul_le_mul_of_nonneg_left ?_ zero_le
            rw [ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (by positivity)]
            exact (hper_k k).trans hbound_R
        _ = ENNReal.ofReal (1 / ((lam : ℝ) ^ (deg + 1))) := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    have htoR : ∀ a : ENNReal, (a.toNNReal : ℝ) = a.toReal := fun _ => rfl
    have hle_deg1 := ENNReal.toReal_le_of_le_ofReal (by positivity) hall_enn
    dsimp only [Function.comp_apply]
    rw [htoR]
    have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast (show 0 < lam by omega)
    calc (lam : ℝ) ^ deg * _
        ≤ (lam : ℝ) ^ deg * (1 / ((lam : ℝ) ^ (deg + 1))) :=
          mul_le_mul_of_nonneg_left hle_deg1 (by positivity)
      _ = (lam : ℝ)⁻¹ := by rw [pow_succ]; field_simp
  -- Step 2: Adaptive IND-CPA security `S.IsIndCpaSecure`.
  have hS_ind : S.IsIndCpaSecure := by
    intro A hA
    obtain ⟨pMsg, pCls, pQ, hres⟩ := hA
    -- Polynomial length bound `pB_obf` on obfuscations of `P_{k, s(lam)}` and `Z_{m(lam), s(lam)}`.
    obtain ⟨co, do_, hlenO⟩ := O.obfOraclePPT.length_le
    obtain ⟨cp, dp, hlenP⟩ := exists_poly_bound (ComputableInPolyTime.length_bits.comp
      (ComputableInPolyTime.encoding_comp computableInPolyTime_pointCircuit))
    obtain ⟨cz, dz, hlenZ⟩ := exists_poly_bound (ComputableInPolyTime.length_bits.comp
      (ComputableInPolyTime.encoding_comp computableInPolyTime_zeroCircuit))
    obtain ⟨cm_k, dm_k, hm_le⟩ := polynomiallyBounded_iff_le.mp hm_pb
    obtain ⟨cs_k, ds_k, hs_le⟩ := polynomiallyBounded_iff_le.mp hs_pb
    let D0 := max dm_k ds_k
    let pMS : Polynomial ℕ :=
      Polynomial.C (2 * cm_k + cs_k + 4) * (Polynomial.X + Polynomial.C 1) ^ D0
    let pC : Polynomial ℕ :=
      Polynomial.C cp * pMS ^ dp + Polynomial.C cz * pMS ^ dz + Polynomial.C 2 * Polynomial.X +
        Polynomial.C 4
    let pB_obf : Polynomial ℕ := Polynomial.C co * pC ^ do_
    have hMS_le (lam : ℕ) : 2 * m lam + 1 + s lam + 1 ≤ pMS.eval lam := by
      have hm1 := (hm_le lam).trans (Nat.mul_le_mul_left cm_k
        (Nat.pow_le_pow_right (by omega) (le_max_left dm_k ds_k)))
      have hs1 := (hs_le lam).trans (Nat.mul_le_mul_left cs_k
        (Nat.pow_le_pow_right (by omega) (le_max_right dm_k ds_k)))
      have h1p : 1 ≤ (lam + 1) ^ D0 := one_le_pow₀ (by omega)
      simp only [pMS, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X]
      nlinarith
    have hB_pt (lam : ℕ) (k : BitString (m lam)) :
        ∀ o ∈ (O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩).support,
          o.length ≤ pB_obf.eval lam := by
      intro o ho
      rw [ClassicalEncObf.obfEval_eq, PMF.mem_support_map_iff] at ho
      obtain ⟨⟨o', s'⟩, hs', heq⟩ := ho; dsimp only at heq; subst heq
      have hlo := hlenO (lam, ⟨m lam, pointCircuitBit k (s lam)⟩) _ (qHandler _) (zeroDevice _)
        s' o' hs'
      have hpc := hlenP (List.ofFn k, s lam)
      simp only [Function.comp_apply, encUnary_apply, List.length_replicate, length_encPair,
        encBits_apply, List.length_ofFn] at hpc
      have harg_le : (encPair encUnary (Boolean.encCircuit 1)
          (lam, ⟨m lam, pointCircuitBit k (s lam)⟩)).length + 1 ≤ pC.eval lam := by
        rw [boolCircuit_pointCircuitBit, length_encPair, encUnary_apply, List.length_replicate]
        have hms := hMS_le lam
        have hpc' : (Boolean.encCircuit 1 ⟨(List.ofFn k).length,
            pointCircuit (List.ofFn k) (s lam)⟩).length ≤ cp * (pMS.eval lam) ^ dp :=
          hpc.trans (Nat.mul_le_mul_left cp (Nat.pow_le_pow_left (by omega) dp))
        simp only [pC, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
        omega
      simp only [pB_obf, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
      exact hlo.trans (Nat.mul_le_mul_left co (Nat.pow_le_pow_left harg_le do_))
    have hB_zr (lam : ℕ) :
        ∀ o ∈ (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩).support,
          o.length ≤ pB_obf.eval lam := by
      intro o ho
      rw [ClassicalEncObf.obfEval_eq, PMF.mem_support_map_iff] at ho
      obtain ⟨⟨o', s'⟩, hs', heq⟩ := ho; dsimp only at heq; subst heq
      have hlo := hlenO (lam, ⟨m lam, zeroCircuit (m lam) (s lam)⟩) _ (qHandler _) (zeroDevice _)
        s' o' hs'
      have hzc := hlenZ (m lam, s lam)
      simp only [Function.comp_apply, encUnary_apply, List.length_replicate, length_encPair] at hzc
      have harg_le : (encPair encUnary (Boolean.encCircuit 1)
          (lam, ⟨m lam, zeroCircuit (m lam) (s lam)⟩)).length + 1 ≤ pC.eval lam := by
        rw [length_encPair, encUnary_apply, List.length_replicate]
        have hms := hMS_le lam
        have hzc' : (Boolean.encCircuit 1 ⟨m lam, zeroCircuit (m lam) (s lam)⟩).length ≤
            cz * (pMS.eval lam) ^ dz :=
          hzc.trans (Nat.mul_le_mul_left cz (Nat.pow_le_pow_left (by omega) dz))
        simp only [pC, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
        omega
      simp only [pB_obf, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
      exact hlo.trans (Nat.mul_le_mul_left co (Nat.pow_le_pow_left harg_le do_))
    -- Total copy count polynomial `ℓ(lam) ≥ (q₁(lam) + 1 + q₂(lam)) * pMsg(lam)`.
    obtain ⟨cq1, dq1, hq1_le⟩ := exists_poly_bound A.polyTime_q₁
    obtain ⟨cq2, dq2, hq2_le⟩ := exists_poly_bound A.polyTime_q₂
    let pQ1 : Polynomial ℕ := Polynomial.C cq1 * (Polynomial.X + Polynomial.C 1) ^ dq1
    let pQ2 : Polynomial ℕ := Polynomial.C cq2 * (Polynomial.X + Polynomial.C 1) ^ dq2
    let ℓ : Polynomial ℕ := (pQ1 + Polynomial.C 1 + pQ2) * pMsg
    have hℓ_ge (lam : ℕ) : (A.q₁ lam + 1 + A.q₂ lam) * pMsg.eval lam ≤ ℓ.eval lam := by
      have h1 : A.q₁ lam ≤ pQ1.eval lam := by
        simpa [pQ1, encUnary_apply, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X] using hq1_le lam
      have h2 : A.q₂ lam ≤ pQ2.eval lam := by
        simpa [pQ2, encUnary_apply, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X] using hq2_le lam
      simp only [ℓ, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
      exact Nat.mul_le_mul_right _ (by omega)
    obtain ⟨B_t, hB_t⟩ := exists_qcccSkeSimulator O m s hm_pt hs_pt A pMsg pCls pQ hres
      pB_obf ℓ hℓ_ge true
    obtain ⟨B_f, hB_f⟩ := exists_qcccSkeSimulator O m s hm_pt hs_pt A pMsg pCls pQ hres
      pB_obf ℓ hℓ_ge false
    -- Match `B_b` on `P_{k, s}` with `S.indCpaGame A lam b`.
    have hreal_eq (b : Bool) (lam : ℕ) :
        ((PMF.uniformOfFintype (BitString (m lam))).bind fun k =>
          (PMF.iid (O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩) (ℓ.eval lam)).bind fun v =>
            (if b then B_t else B_f).evalBit (encPair encUnary (encList encBits)
              (lam, List.ofFn v))) = S.indCpaGame A lam b := by
      dsimp only [QCCCSKEScheme.indCpaGame_eq, S]
      rw [hgen_eval lam, PMF.bind_map]
      congr 1; funext k
      have hstep_eq : S.oracleStep A.queryStep (encPair encUnary encBits (lam, List.ofFn k)) =
          fun st => (A.queryStep.eval st.1 st.2.2).bind fun ⟨out, ρ'⟩ =>
            ((encObfBitList (O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩)
              (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩) (unframe out)).map
              (encList encBits)).map fun ct =>
                (encPair encBits encBits (ct, dropFrame out), ⟨_, ρ'⟩) := by
        funext st
        dsimp only [QCCCSKEScheme.oracleStep_eq, S]
        congr 1; funext ⟨out, ρ'⟩
        rw [henc lam k (unframe out)]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hB_f lam _ (hB_pt lam k) (hB_zr lam)]
        dsimp only [Function.comp_apply]
        rw [hstep_eq]
        congr 1; funext st1; congr 1; funext ⟨chOut, ρc⟩
        by_cases hlen : (unframe chOut).length = (unframe (dropFrame chOut)).length
        · simp only [hlen, ↓reduceIte, Bool.false_eq_true, henc lam k]
        · simp [hlen]
      · simp only [↓reduceIte]
        rw [hB_t lam _ (hB_pt lam k) (hB_zr lam)]
        dsimp only [Function.comp_apply]
        rw [hstep_eq]
        congr 1; funext st1; congr 1; funext ⟨chOut, ρc⟩
        by_cases hlen : (unframe chOut).length = (unframe (dropFrame chOut)).length
        · simp only [hlen, ↓reduceIte, henc lam k]
        · simp [hlen]
    -- On `Z_{m, s}`, `B_t` and `B_f` have IDENTICAL output distributions!
    have hideal_eq (lam : ℕ) :
        ((PMF.iid (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩) (ℓ.eval lam)).bind fun v =>
          B_t.evalBit (encPair encUnary (encList encBits) (lam, List.ofFn v))) =
        ((PMF.iid (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩) (ℓ.eval lam)).bind fun v =>
          B_f.evalBit (encPair encUnary (encList encBits) (lam, List.ofFn v))) := by
      rw [hB_t lam _ (hB_zr lam) (hB_zr lam), hB_f lam _ (hB_zr lam) (hB_zr lam)]
      dsimp only
      congr 1; funext st1; congr 1; funext ⟨chOut, ρc⟩
      by_cases hlen : (unframe chOut).length = (unframe (dropFrame chOut)).length
      · simp only [hlen, ↓reduceIte, Bool.false_eq_true, encObfBitList_same]
      · simp [hlen]
    -- Triangle inequality + two applications of `hmain`.
    have hsum_neg := (hmain ℓ B_t).add (hmain ℓ B_f)
    intro deg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hsum_neg deg)
      (Filter.Eventually.of_forall fun _ => zero_le)
      (Filter.Eventually.of_forall fun lam => mul_le_mul_of_nonneg_left ?_ zero_le)
    dsimp only [Pi.add_apply]
    rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_add, Real.coe_toNNReal _ (abs_nonneg _)]
    have ht := hreal_eq true lam
    have hf := hreal_eq false lam
    simp only [↓reduceIte, Bool.false_eq_true] at ht hf
    have hi : (((PMF.iid (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩)
        (ℓ.eval lam)).bind fun v => B_t.evalBit (encPair encUnary (encList encBits)
          (lam, List.ofFn v))) true).toReal =
      (((PMF.iid (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩)
        (ℓ.eval lam)).bind fun v => B_f.evalBit (encPair encUnary (encList encBits)
          (lam, List.ofFn v))) true).toReal :=
      congrArg (fun μ => (μ true).toReal) (hideal_eq lam)
    rw [← ht, ← hf]
    have htri := abs_sub_le
      (((PMF.uniformOfFintype (BitString (m lam))).bind fun k =>
        (PMF.iid (O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩) (ℓ.eval lam)).bind fun v =>
          B_t.evalBit (encPair encUnary (encList encBits) (lam, List.ofFn v))) true).toReal
      (((PMF.iid (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩) (ℓ.eval lam)).bind fun v =>
          B_t.evalBit (encPair encUnary (encList encBits) (lam, List.ofFn v))) true).toReal
      (((PMF.uniformOfFintype (BitString (m lam))).bind fun k =>
        (PMF.iid (O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩) (ℓ.eval lam)).bind fun v =>
          B_f.evalBit (encPair encUnary (encList encBits) (lam, List.ofFn v))) true).toReal
    rw [abs_sub_comm (((PMF.iid _ _).bind fun v => B_t.evalBit _) true).toReal] at htri
    have h2 : |(((PMF.uniformOfFintype (BitString (m lam))).bind fun k =>
          (PMF.iid (O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩) (ℓ.eval lam)).bind fun v =>
            B_f.evalBit (encPair encUnary (encList encBits) (lam, List.ofFn v))) true).toReal -
        (((PMF.iid (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩) (ℓ.eval lam)).bind fun v =>
            B_t.evalBit (encPair encUnary (encList encBits) (lam, List.ofFn v))) true).toReal| =
      |(((PMF.uniformOfFintype (BitString (m lam))).bind fun k =>
          (PMF.iid (O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩) (ℓ.eval lam)).bind fun v =>
            B_f.evalBit (encPair encUnary (encList encBits) (lam, List.ofFn v))) true).toReal -
        (((PMF.iid (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩) (ℓ.eval lam)).bind fun v =>
            B_f.evalBit (encPair encUnary (encList encBits) (lam, List.ofFn v))) true).toReal| := by
      rw [hi]
    linarith [htri, h2]
  exact ⟨{ toQCCCSKEScheme := S, correct := hS_corr, indCpa := hS_ind }⟩

/-- **Corollary `cor:QQC_EVOWPuzz`** (`implication.tex:117-119`): assuming `NP ⊈ i.o.BQP` and the
existence of `(Q, Q, C)`-iO for classical circuits, there exist `EVOWPuzz`, `OWPuzz`, `MixedOWSG`,
`QEFIDPair`, and `EFIPair`. -/
theorem cor_QQC_EVOWPuzz {O : ClassicalEncObf .Q .Q} (hO : O.IsIO)
    (hNP : ¬ ∀ L ∈ Cslib.Complexity.NP encBits, PromiseProblem.ofSet L ∈ ioBQP) :
    Nonempty EVOWPuzz ∧ Nonempty OWPuzz ∧ Nonempty MixedOWSG ∧
      Nonempty QEFIDPair ∧ Nonempty EFIPair := by
  obtain ⟨S⟩ := thm_QQC_QCCC_SKE hO hNP
  obtain ⟨E⟩ := S.exists_evowPuzz
  obtain ⟨Q⟩ := S.exists_qefidPair
  exact ⟨⟨E⟩, ⟨E.toOWPuzz⟩, S.exists_mixedOWSG, ⟨Q⟩, Q.exists_efiPair⟩

end Papers.arxiv_2506_19542
