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

public import Papers.arxiv_2506_19542.ImplicationsHelpers
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind

/-!
# Adaptive IND-CPA Simulator for `(Q, Q, C)`-iO QCCC SKE

This module builds the single-shot uniform `ClassicalQPT` simulator `exists_qcccSkeSimulator` used
in `Papers.arxiv_2506_19542.ImplicationsQCCCSKE` (`thm:QQC_QCCC_SKE`): given `ℓ(λ)` independent
classical obfuscations sampled from a distribution `μ` (`O.obf(P_{k, s})` or `O.obf(Z_{m, s})`),
it faithfully simulates the entire adaptive `QCCCSKEScheme.indCpaGame` of any polynomial-resource
adversary `A` by consuming fresh copies from `μ` on `true` message bits and generating fresh
`O.obf(Z_{m, s})` on disjoint scratch wires for `false` message bits.

## Main results

* `exists_qcccSkeSimulator`: constructs the single-shot adaptive IND-CPA simulator and proves its
  exact `PMF` semantics on `PMF.iid μ (ℓ.eval lam)`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Quantum
open Cslib.Probability Cslib.Crypto Matrix Turing.MultiTapeTM
open scoped NNReal ComplexOrder

private theorem length_unframe_le : ∀ w : List Bool, (unframe w).length ≤ w.length
  | true :: _ :: v => by simp only [unframe, List.length_cons]; have := length_unframe_le v; omega
  | [] | [false] | [true] | false :: _ :: _ => by simp [unframe]

/-- Single-shot simulator `ClassicalQPT` for `thm_QQC_QCCC_SKE`: given `(lam, obfs)` with
`ℓ(lam)` classical obfuscations, simulates the full adaptive `QCCCSKEScheme.indCpaGame A lam b`
by feeding fresh elements of `obfs` on `true` bits and locally generated `O.obf(lam, Z_{m, s})` on
`false` bits. -/
theorem exists_qcccSkeSimulator {X Y : Mode} (O : ClassicalEncObf X Y)
    (m s : ℕ → ℕ)
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (hs_pt : ComputableInPolyTime s encUnary encUnary)
    (A : QSKEIndCpaAdversary)
    (pMsg pCls pQ : Polynomial ℕ)
    (hres : ∀ (lam Lc Wq : ℕ),
      (∀ t ≤ A.q₁ lam, ∀ cls q,
        IndCpaReachPre true A.queryStep lam Lc Wq t cls q →
          cls.length ≤ pCls.eval (lam + Lc + Wq) ∧ q ≤ pQ.eval (lam + Lc + Wq) ∧
          (t < A.q₁ lam → ∀ (ρ : QuantumState q) out ρ',
            (out, ρ') ∈ (A.queryStep.eval cls ρ).support →
              (unframe out).length ≤ pMsg.eval lam)) ∧
      (∀ cls q, IndCpaReachPre true A.queryStep lam Lc Wq (A.q₁ lam) cls q →
        ∀ (ρ : QuantumState q) chOut ρc,
          (chOut, ρc) ∈ (A.chooseChallenge.eval cls ρ).support →
          (unframe chOut).length = (unframe (dropFrame chOut)).length →
          (unframe chOut).length ≤ pMsg.eval lam) ∧
      (∀ t ≤ A.q₂ lam, ∀ cls q,
        IndCpaReachPost true A.q₁ A.queryStep A.chooseChallenge lam Lc Wq t cls q →
          cls.length ≤ pCls.eval (lam + Lc + Wq) ∧ q ≤ pQ.eval (lam + Lc + Wq) ∧
          (t < A.q₂ lam → ∀ (ρ : QuantumState q) out ρ',
            (out, ρ') ∈ (A.queryStep.eval cls ρ).support →
              (unframe out).length ≤ pMsg.eval lam)))
    (pB_obf : Polynomial ℕ)
    (ℓ : Polynomial ℕ)
    (hℓ : ∀ lam, (A.q₁ lam + 1 + A.q₂ lam) * pMsg.eval lam ≤ ℓ.eval lam)
    (b : Bool) :
    ∃ B : ClassicalQPT, ∀ (lam : ℕ) (μ : PMF (List Bool)),
      (∀ o ∈ μ.support, o.length ≤ pB_obf.eval lam) →
      (∀ o ∈ (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩).support,
        o.length ≤ pB_obf.eval lam) →
      ((PMF.iid μ (ℓ.eval lam)).bind fun v =>
        B.evalBit (encPair encUnary (encList encBits) (lam, List.ofFn v))) =
      let μZ := O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩
      let encSim (msg : List Bool) : PMF (List Bool) :=
        (encObfBitList μ μZ msg).map (encList encBits)
      let stepSim (st : List Bool × (q : ℕ) × QuantumState q) :
          PMF (List Bool × (q : ℕ) × QuantumState q) :=
        (A.queryStep.eval st.1 st.2.2).bind fun ⟨out, ρ'⟩ =>
          (encSim (unframe out)).map fun ct => (encPair encBits encBits (ct, dropFrame out), ⟨_,
            ρ'⟩)
      (bindIterate (A.q₁ lam) stepSim (encUnary lam, ⟨0, QuantumState.zero 0⟩)).bind fun st1 =>
        (A.chooseChallenge.eval st1.1 st1.2.2).bind fun ⟨chOut, ρc⟩ =>
          let m₀ := unframe chOut
          let rest := dropFrame chOut
          let m₁ := unframe rest
          let cls' := dropFrame rest
          if m₀.length = m₁.length then
            (encSim (if b then m₁ else m₀)).bind fun ctStar =>
              (bindIterate (A.q₂ lam) stepSim
                (encPair encBits encBits (ctStar, cls'), ⟨_, ρc⟩)).bind fun st2 =>
                A.finish.evalBit st2.1 st2.2.2
          else PMF.pure false := by
  let decIn : Decoder (encPair encUnary (encList encBits)) := Decoder.unary.pair Decoder.bits.list
  let Lc (n : ℕ) : ℕ := pMsg.eval n * (2 * pB_obf.eval n + 1)
  let clsB (n : ℕ) : ℕ := pCls.eval (n + Lc n)
  let qB (n : ℕ) : ℕ := pQ.eval (n + Lc n)
  have hLc_pt : ComputableInPolyTime Lc encUnary encUnary :=
    (computableInPolyTime_poly_eval pMsg).unary_mul'
      (((ComputableInPolyTime.const 2).unary_mul'
        (computableInPolyTime_poly_eval pB_obf)).unary_add' (.const 1))
  have hclsB_pt : ComputableInPolyTime clsB encUnary encUnary :=
    (computableInPolyTime_poly_eval pCls).comp
      ((ComputableInPolyTime.id' (encIn := encUnary)).unary_add' hLc_pt)
  have hqB_pt : ComputableInPolyTime qB encUnary encUnary :=
    (computableInPolyTime_poly_eval pQ).comp
      ((ComputableInPolyTime.id' (encIn := encUnary)).unary_add' hLc_pt)
  obtain ⟨c1, d1, hpb1⟩ := exists_poly_bound A.queryStep.polyTime_width
  obtain ⟨c2, d2, hpb2⟩ := exists_poly_bound A.chooseChallenge.polyTime_width
  obtain ⟨c3, d3, hpb3⟩ := exists_poly_bound A.finish.polyTime_width
  have hzr_pt : ComputableInPolyTime
      (fun lam : ℕ => (⟨m lam, zeroCircuit (m lam) (s lam)⟩ : BoolCircuit))
      encUnary (Boolean.encCircuit 1) :=
    computableInPolyTime_zeroCircuit.comp (hm_pt.prod hs_pt)
  have hWobf_base : ComputableInPolyTime
      (fun lam => O.obfWidth lam (m lam) (zeroCircuit (m lam) (s lam)).size)
      encUnary encUnary :=
    O.polyTime_obfWidth.comp
      (((ComputableInPolyTime.id' (encIn := encUnary)).prod hm_pt).prod
        (computableInPolyTime_circuit_size.comp hzr_pt))
  obtain ⟨cO, dO, hpbO⟩ := exists_poly_bound hWobf_base
  let argAdv (n : ℕ) : ℕ := 2 * clsB n + 1 + qB n + 1
  let W_adv (n : ℕ) : ℕ :=
    max (qB n) (c1 * (argAdv n) ^ d1 + c2 * (argAdv n) ^ d2 + c3 * (argAdv n) ^ d3)
  let W_obf (n : ℕ) : ℕ := cO * (n + 1) ^ dO
  let W_tot (n : ℕ) : ℕ := W_adv n + W_obf n
  have hargAdv_pt : ComputableInPolyTime argAdv encUnary encUnary :=
    ((((ComputableInPolyTime.const 2).unary_mul' hclsB_pt).unary_add' (.const 1)).unary_add'
      hqB_pt).unary_add' (.const 1)
  have hWadv_pt : ComputableInPolyTime W_adv encUnary encUnary :=
    ComputableInPolyTime.unary_max.comp
      (hqB_pt.prod
        ((((ComputableInPolyTime.const c1).unary_mul'
            ((ComputableInPolyTime.unary_pow d1).comp hargAdv_pt)).unary_add'
          ((ComputableInPolyTime.const c2).unary_mul'
            ((ComputableInPolyTime.unary_pow d2).comp hargAdv_pt))).unary_add'
          ((ComputableInPolyTime.const c3).unary_mul'
            ((ComputableInPolyTime.unary_pow d3).comp hargAdv_pt))))
  have hWobf_pt : ComputableInPolyTime W_obf encUnary encUnary :=
    (ComputableInPolyTime.const cO).unary_mul'
      ((ComputableInPolyTime.unary_pow dO).comp
        ((ComputableInPolyTime.id' (encIn := encUnary)).unary_add' (.const 1)))
  have hWtot_pt : ComputableInPolyTime W_tot encUnary encUnary := hWadv_pt.unary_add' hWobf_pt
  have hLc_mono : ∀ {a c : ℕ}, a ≤ c → Lc a ≤ Lc c := fun h =>
    Nat.mul_le_mul (natPoly_eval_mono pMsg h)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (natPoly_eval_mono pB_obf h)) 1)
  have hclsB_mono : ∀ {a c : ℕ}, a ≤ c → clsB a ≤ clsB c := fun h =>
    natPoly_eval_mono pCls (Nat.add_le_add h (hLc_mono h))
  have hqB_mono : ∀ {a c : ℕ}, a ≤ c → qB a ≤ qB c := fun h =>
    natPoly_eval_mono pQ (Nat.add_le_add h (hLc_mono h))
  have hWtot_mono : ∀ {a c : ℕ}, a ≤ c → W_tot a ≤ W_tot c := fun {a c} h => by
    have h1 := hclsB_mono h
    have h2 := hqB_mono h
    have ha : argAdv a ≤ argAdv c := by dsimp only [argAdv]; omega
    have hadv : W_adv a ≤ W_adv c := by
      dsimp only [W_adv]
      exact max_le_max h2 (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left c1 (Nat.pow_le_pow_left ha d1))
        (Nat.mul_le_mul_left c2 (Nat.pow_le_pow_left ha d2)))
        (Nat.mul_le_mul_left c3 (Nat.pow_le_pow_left ha d3)))
    have hobf : W_obf a ≤ W_obf c := Nat.mul_le_mul_left cO (Nat.pow_le_pow_left (by omega) dO)
    exact Nat.add_le_add hadv hobf
  have hw_qs_le (lam clsLen q : ℕ) (hcls : clsLen ≤ clsB lam) (hq : q ≤ qB lam) :
      A.queryStep.width clsLen q ≤ W_adv lam := by
    have hp := hpb1 (clsLen, q)
    simp only [encUnary_apply, List.length_replicate, length_encPair] at hp
    have ha : 2 * clsLen + 1 + q + 1 ≤ argAdv lam := by dsimp only [argAdv]; omega
    have h1 := hp.trans (Nat.mul_le_mul_left c1 (Nat.pow_le_pow_left ha d1))
    dsimp only [W_adv]; omega
  have hw_ch_le (lam clsLen q : ℕ) (hcls : clsLen ≤ clsB lam) (hq : q ≤ qB lam) :
      A.chooseChallenge.width clsLen q ≤ W_adv lam := by
    have hp := hpb2 (clsLen, q)
    simp only [encUnary_apply, List.length_replicate, length_encPair] at hp
    have ha : 2 * clsLen + 1 + q + 1 ≤ argAdv lam := by dsimp only [argAdv]; omega
    have h1 := hp.trans (Nat.mul_le_mul_left c2 (Nat.pow_le_pow_left ha d2))
    dsimp only [W_adv]; omega
  have hw_fin_le (lam clsLen q : ℕ) (hcls : clsLen ≤ clsB lam) (hq : q ≤ qB lam) :
      A.finish.width clsLen q ≤ W_adv lam := by
    have hp := hpb3 (clsLen, q)
    simp only [encUnary_apply, List.length_replicate, length_encPair] at hp
    have ha : 2 * clsLen + 1 + q + 1 ≤ argAdv lam := by dsimp only [argAdv]; omega
    have h1 := hp.trans (Nat.mul_le_mul_left c3 (Nat.pow_le_pow_left ha d3))
    dsimp only [W_adv]; omega
  have hw_obf_le (lam : ℕ) :
      O.obfWidth lam (m lam) (zeroCircuit (m lam) (s lam)).size ≤ W_obf lam := by
    have hp := hpbO lam
    simpa only [encUnary_apply, List.length_replicate] using hp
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
  -- Encryption sub-program running strictly inside `W_tot lam` qubits.
  let eEncSt := encPair encUnary (encPair (encList encBits) encBits)
  let encBitStep (lam : ℕ) (msg : List Bool)
      (st : ℕ × (List (List Bool) × List Bool)) :
      WordOracleComp DeviceOp (ℕ × (List (List Bool) × List Bool)) :=
    (if msg.getD st.1 false then
      pure (unframe st.2.2)
    else do
      let C : BoolCircuit := ⟨m lam, zeroCircuit (m lam) (s lam)⟩
      let o ← shiftProgram (W_adv lam) (O.obfWidth lam C.1 C.2.size) (O.obfProgram (lam, C))
      resetRange (W_adv lam) (W_tot lam - W_adv lam)
      pure o) >>= fun obf =>
    pure (st.1 + 1, (st.2.1 ++ [obf], dropFrame st.2.2))
  let encMsgProg (lam : ℕ) (msg remRaw : List Bool) :
      WordOracleComp DeviceOp (List Bool × List Bool) :=
    (fun st => (encList encBits st.2.1, st.2.2)) <$>
      OracleComp.iterate (min msg.length (pMsg.eval lam))
        (encBitStep lam msg) (0, ([], remRaw))
  have hshiftO_pt : IsOraclePPTOn (Operation := DeviceOp) encUnary encBits
      (fun lam : ℕ =>
        let C : BoolCircuit := ⟨m lam, zeroCircuit (m lam) (s lam)⟩
        shiftProgram (W_adv lam) (O.obfWidth lam C.1 C.2.size) (O.obfProgram (lam, C))) :=
    isOraclePPTOn_shiftProgram O.obfOraclePPT
      ((ComputableInPolyTime.id' (encIn := encUnary)).prod hzr_pt) hWadv_pt hWobf_base
  obtain ⟨co, do_, hlenO⟩ := hshiftO_pt.length_le
  let zObfBound (n : ℕ) : ℕ := co * (n + 1) ^ do_
  have hzObfBound_pt : ComputableInPolyTime zObfBound encUnary encUnary :=
    (ComputableInPolyTime.const co).unary_mul'
      ((ComputableInPolyTime.unary_pow do_).comp
        ((ComputableInPolyTime.id' (encIn := encUnary)).unary_add' (.const 1)))
  have hzObf_support : ∀ lam o,
      o ∈ OracleComp.support (shiftProgram (W_adv lam)
        (O.obfWidth lam (m lam) (zeroCircuit (m lam) (s lam)).size)
        (O.obfProgram (lam, ⟨m lam, zeroCircuit (m lam) (s lam)⟩))) →
      o.length ≤ zObfBound lam := by
    intro lam o ho
    obtain ⟨State, oracle, s0, s1, hrun⟩ := ProbOracleComp.mem_support_iff_exists.mp ho
    rw [← ProbOracleComp.runWith_eq_run_interpret] at hrun
    have hlo := hlenO lam State oracle s0 s1 o hrun
    simpa only [encBits_apply, encUnary_apply, List.length_replicate, zObfBound] using hlo
  have hencMsg_pt : IsOraclePPTOn (Operation := DeviceOp)
      (encPair encUnary (encPair encBits encBits)) (encPair encBits encBits)
      (fun p : ℕ × (List Bool × List Bool) => encMsgProg p.1 p.2.1 p.2.2) := by
    let eIn := encPair encUnary (encPair encBits encBits)
    have hlam : ComputableInPolyTime (fun p : ℕ × (List Bool × List Bool) => p.1)
        eIn encUnary := ComputableInPolyTime.fst encUnary (encPair encBits encBits)
    have hmsg : ComputableInPolyTime (fun p : ℕ × (List Bool × List Bool) => p.2.1)
        eIn encBits :=
      (ComputableInPolyTime.fst encBits encBits).comp
        (ComputableInPolyTime.snd encUnary (encPair encBits encBits))
    have hrem : ComputableInPolyTime (fun p : ℕ × (List Bool × List Bool) => p.2.2)
        eIn encBits :=
      (ComputableInPolyTime.snd encBits encBits).comp
        (ComputableInPolyTime.snd encUnary (encPair encBits encBits))
    have hcount : ComputableInPolyTime
        (fun p : ℕ × (List Bool × List Bool) => min p.2.1.length (pMsg.eval p.1))
        eIn encUnary := by
      have h1 := ComputableInPolyTime.length_bits.comp hmsg
      have h2 := (computableInPolyTime_poly_eval pMsg).comp hlam
      exact poly_congr (ComputableInPolyTime.ite' (h1.unary_le' h2) h1 h2) fun p => by
        by_cases h : p.2.1.length ≤ pMsg.eval p.1
        · simp [h]
        · simp [h, Nat.min_eq_right (Nat.le_of_not_le h)]
    have hstep_pt : IsOraclePPTOn (Operation := DeviceOp) (encPair eIn eEncSt) eEncSt
        (fun q => encBitStep q.1.1 q.1.2.1 q.2) := by
      have hp := ComputableInPolyTime.fst eIn eEncSt
      have hst := ComputableInPolyTime.snd eIn eEncSt
      have hidx := (ComputableInPolyTime.fst encUnary (encPair (encList encBits) encBits)).comp hst
      have hst2 := (ComputableInPolyTime.snd encUnary (encPair (encList encBits) encBits)).comp hst
      have hremS := (ComputableInPolyTime.snd (encList encBits) encBits).comp hst2
      have hcond := ComputableInPolyTime.bitsGetDWithInput (hmsg.comp hp) hidx false
      have hbranchT : IsOraclePPTOn (Operation := DeviceOp) (encPair eIn eEncSt) encBits
          (fun q => pure (unframe q.2.2.2)) :=
        (ComputableInPolyTime.unframe.comp hremS).isOraclePPTOn
      have hbranchF : IsOraclePPTOn (Operation := DeviceOp) (encPair eIn eEncSt) encBits
          (fun q => do
            let C : BoolCircuit := ⟨m q.1.1, zeroCircuit (m q.1.1) (s q.1.1)⟩
            let o ← shiftProgram (W_adv q.1.1) (O.obfWidth q.1.1 C.1 C.2.size)
              (O.obfProgram (q.1.1, C))
            resetRange (W_adv q.1.1) (W_tot q.1.1 - W_adv q.1.1)
            pure o) := by
        have hlamQ := hlam.comp hp
        have h1 := isOraclePPTOn_shiftProgram O.obfOraclePPT
          (hlamQ.prod (hzr_pt.comp hlamQ)) (hWadv_pt.comp hlamQ) (hWobf_base.comp hlamQ)
        have h2 : IsOraclePPTOn (Operation := DeviceOp) (encPair (encPair eIn eEncSt) encBits)
            encUnit (fun r => resetRange (W_adv r.1.1.1) (W_tot r.1.1.1 - W_adv r.1.1.1)) :=
          isOraclePPTOn_resetRange
            (hWadv_pt.comp (hlamQ.comp (ComputableInPolyTime.fst _ _)))
            ((hWtot_pt.comp (hlamQ.comp (ComputableInPolyTime.fst _ _))).unary_sub'
              (hWadv_pt.comp (hlamQ.comp (ComputableInPolyTime.fst _ _))))
        have h3 : IsOraclePPTOn (Operation := DeviceOp)
            (encPair (encPair (encPair eIn eEncSt) encBits) encUnit) encBits
            (fun r => pure r.1.2) :=
          ((ComputableInPolyTime.snd _ encBits).comp
            (ComputableInPolyTime.fst _ encUnit)).isOraclePPTOn
        exact h1.bind_with (h2.bind_with h3)
      have hobf_pt := IsOraclePPTOn.cond hcond hbranchT hbranchF
      have hfin_step : ComputableInPolyTime
          (fun r : ((ℕ × (List Bool × List Bool)) ×
            (ℕ × (List (List Bool) × List Bool))) × List Bool =>
            (r.1.2.1 + 1, (r.1.2.2.1 ++ [r.2], dropFrame r.1.2.2.2)))
          (encPair (encPair eIn eEncSt) encBits) eEncSt := by
        have hr1 := ComputableInPolyTime.fst (encPair eIn eEncSt) encBits
        have hobf := ComputableInPolyTime.snd (encPair eIn eEncSt) encBits
        have hst' := hst.comp hr1
        have hidx' := ((ComputableInPolyTime.fst encUnary _).comp hst').unary_add' (.const 1)
        have hst2' := (ComputableInPolyTime.snd encUnary _).comp hst'
        have hacc' := (ComputableInPolyTime.fst (encList encBits) encBits).comp hst2'
        have hrem' := (ComputableInPolyTime.snd (encList encBits) encBits).comp hst2'
        have hsing : ComputableInPolyTime (fun w : List Bool => [w]) encBits (encList encBits) :=
          (ComputableInPolyTime.cons encBits).comp
            ((ComputableInPolyTime.id' (encIn := encBits)).prod (.const []))
        exact hidx'.prod (((ComputableInPolyTime.listAppend encBits).comp
          (hacc'.prod (hsing.comp hobf))).prod (ComputableInPolyTime.dropFrame.comp hrem'))
      exact hobf_pt.bind_with hfin_step.isOraclePPTOn
    let invE (p : ℕ × (List Bool × List Bool)) (i : ℕ)
        (st : ℕ × (List (List Bool) × List Bool)) : Prop :=
      st.1 = i ∧ st.2.1.length = i ∧ st.2.2.length ≤ p.2.2.length ∧
        ∀ o ∈ st.2.1, o.length ≤ p.2.2.length + zObfBound p.1
    have hinvE_step : ∀ p i st, i < min p.2.1.length (pMsg.eval p.1) → invE p i st →
        ∀ next ∈ OracleComp.support (encBitStep p.1 p.2.1 st), invE p (i + 1) next := by
      intro p i st _ ⟨h1, h2, h3, h4⟩ next hnext
      obtain ⟨obf, hobf, hnext⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
      have heq := OracleComp.eq_of_mem_supportWith_pure hnext; subst heq
      refine ⟨by omega, by simp [h2], le_trans (length_dropFrame_le st.2.2) h3, fun u hu => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact h4 u hu
      · by_cases hb : p.2.1.getD st.1 false = true
        · simp only [hb, ↓reduceIte] at hobf
          have heq := OracleComp.eq_of_mem_supportWith_pure hobf; subst heq
          exact le_trans (length_unframe_le st.2.2) (by omega)
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hobf
          obtain ⟨o, ho, hrest⟩ := OracleComp.mem_supportWith_bind_iff.mp hobf
          obtain ⟨_, -, hrest⟩ := OracleComp.mem_supportWith_bind_iff.mp hrest
          have hlo := hzObf_support p.1 o ho
          have heq := OracleComp.eq_of_mem_supportWith_pure hrest; subst heq; omega
    let szE (p : ℕ × (List Bool × List Bool)) : ℕ :=
      2 * p.2.1.length + 1 +
        (2 * (p.2.1.length * (2 * (p.2.2.length + zObfBound p.1) + 1)) + 1 + p.2.2.length)
    have hszE_pb : PolyBounded (fun p => (eIn p).length) szE := by
      have h1 := ComputableInPolyTime.length_bits.comp hmsg
      have h2 := ComputableInPolyTime.length_bits.comp hrem
      have h3 := hzObfBound_pt.comp hlam
      have hsz_pt : ComputableInPolyTime szE eIn encUnary :=
        (((ComputableInPolyTime.const 2).unary_mul' h1).unary_add' (.const 1)).unary_add'
          ((((ComputableInPolyTime.const 2).unary_mul'
            (h1.unary_mul' (((ComputableInPolyTime.const 2).unary_mul'
              (h2.unary_add' h3)).unary_add' (.const 1)))).unary_add' (.const 1)).unary_add' h2)
      exact hsz_pt.polyBounded
    have hiter := (IsOraclePPTOn.iterateWith_spec (Operation := DeviceOp)
      (input := eIn) (stateEncoding := eEncSt)
      (count := fun p => min p.2.1.length (pMsg.eval p.1))
      (initial := fun p => (0, ([], p.2.2)))
      (step := fun p st => encBitStep p.1 p.2.1 st)
      hcount ((ComputableInPolyTime.const 0).prod ((ComputableInPolyTime.const []).prod hrem))
      hstep_pt invE (fun _ => ⟨rfl, rfl, le_rfl, fun _ h => by cases h⟩) hinvE_step
      hszE_pb (fun p i st hi ⟨h1, h2, h3, h4⟩ => by
        have him : i ≤ p.2.1.length := le_trans hi (Nat.min_le_left _ _)
        have hl := hlen_encList_mul st.2.1 (p.2.2.length + zObfBound p.1) h4
        have hmul : st.2.1.length * (2 * (p.2.2.length + zObfBound p.1) + 1) ≤
            p.2.1.length * (2 * (p.2.2.length + zObfBound p.1) + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        simp only [eEncSt, length_encPair, encUnary_apply, encBits_apply, List.length_replicate,
          szE]
        omega)).1
    exact hiter.map
      ((ComputableInPolyTime.encoding_comp
          ((ComputableInPolyTime.fst (encList encBits) encBits).comp
            (ComputableInPolyTime.snd encUnary _))).prod
        ((ComputableInPolyTime.snd (encList encBits) encBits).comp
          (ComputableInPolyTime.snd encUnary _)))
  -- Exact execution semantics of `encMsgProg` on `iidList μ (msg.length + remLen)`.
  have hencMsg_eval : ∀ {β : Type} (lam q remLen : ℕ) (hq : q ≤ W_adv lam)
      (ρ : QuantumState q) (msg : List Bool) (hmsg : msg.length ≤ pMsg.eval lam)
      (μ : PMF (List Bool)) (cont : List Bool → List Bool → WordOracleComp DeviceOp β),
      ((iidList μ (msg.length + remLen)).bind fun remL =>
        (ProbOracleComp.runWith (qHandler (W_tot lam))
          (do let res ← encMsgProg lam msg (encList encBits remL); cont res.1 res.2)
          (ρ.toDevice (le_trans hq (Nat.le_add_right _ _)))).map Prod.fst) =
      ((encObfBitList μ (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩) msg).map
        (encList encBits)).bind fun ct =>
        (iidList μ remLen).bind fun remL' =>
          (ProbOracleComp.runWith (qHandler (W_tot lam)) (cont ct (encList encBits remL'))
            (ρ.toDevice (le_trans hq (Nat.le_add_right _ _)))).map Prod.fst := by
    intro β lam q remLen hq ρ msg hmsg μ cont
    set μZ := O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩
    have hfront : ∀ k idx (hk : idx + k ≤ msg.length) (acc : List (List Bool))
        (kcont : List (List Bool) → List Bool → WordOracleComp DeviceOp β),
        ((iidList μ (k + remLen)).bind fun remL =>
          (ProbOracleComp.runWith (qHandler (W_tot lam))
            (do
              let st ← OracleComp.iterate k (encBitStep lam msg)
                (idx, (acc, encList encBits remL))
              kcont st.2.1 st.2.2)
            (ρ.toDevice (le_trans hq (Nat.le_add_right _ _)))).map Prod.fst) =
        (encObfBitList μ μZ ((msg.drop idx).take k)).bind fun os =>
          (iidList μ remLen).bind fun remL' =>
            (ProbOracleComp.runWith (qHandler (W_tot lam))
              (kcont (acc ++ os) (encList encBits remL'))
              (ρ.toDevice (le_trans hq (Nat.le_add_right _ _)))).map Prod.fst := by
      intro k
      induction k with
      | zero =>
        intro idx _ acc kcont
        simp only [Nat.zero_add, OracleComp.iterate_zero, pure_bind, List.take_zero,
          encObfBitList_nil, PMF.pure_bind, List.append_nil]
      | succ k ih =>
        intro idx hk acc kcont
        have hiter_front : ∀ n (a : ℕ × (List (List Bool) × List Bool)),
            OracleComp.iterate (n + 1) (encBitStep lam msg) a =
              encBitStep lam msg a >>= OracleComp.iterate n (encBitStep lam msg) := by
          intro n
          induction n with
          | zero =>
            intro a
            rw [OracleComp.iterate_succ, OracleComp.iterate_zero, pure_bind]
            exact (bind_pure _).symm
          | succ n ihn =>
            intro a; rw [OracleComp.iterate_succ, ihn a, bind_assoc]; rfl
        rw [Nat.succ_add, iidList_succ, PMF.bind_bind]
        have hdrop_take : (msg.drop idx).take (k + 1) =
            msg.getD idx false :: (msg.drop (idx + 1)).take k := by
          have hlt : idx < msg.length := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          simp only [Option.getD_some]
          rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons]
        rw [hdrop_take, encObfBitList_cons]
        have hstep1 (hd : List Bool) (tl : List (List Bool)) :
            (ProbOracleComp.runWith (qHandler (W_tot lam))
              (do
                let st ← OracleComp.iterate (k + 1) (encBitStep lam msg)
                  (idx, (acc, encList encBits (hd :: tl)))
                kcont st.2.1 st.2.2)
              (ρ.toDevice (le_trans hq (Nat.le_add_right _ _)))).map Prod.fst =
            (if msg.getD idx false then PMF.pure hd else μZ).bind fun obf =>
              (ProbOracleComp.runWith (qHandler (W_tot lam))
                (do
                  let st ← OracleComp.iterate k (encBitStep lam msg)
                    (idx + 1, (acc ++ [obf], encList encBits tl))
                  kcont st.2.1 st.2.2)
                (ρ.toDevice (le_trans hq (Nat.le_add_right _ _)))).map Prod.fst := by
          rw [hiter_front k]
          dsimp only [encBitStep]
          simp only [bind_assoc, unframe_encList_cons, dropFrame_encList_cons]
          by_cases hb : msg.getD idx false = true
          · simp only [hb, ↓reduceIte, pure_bind, PMF.pure_bind]
          · simp only [hb, Bool.false_eq_true, ↓reduceIte, bind_assoc]
            have hfit : W_adv lam + O.obfWidth lam (m lam) (zeroCircuit (m lam) (s lam)).size ≤
                W_tot lam := by
              have := hw_obf_le lam; dsimp only [W_tot]; omega
            have hr := runWith_shiftProgram_right_reset_bind (q := q) (off := W_adv lam)
              (w := O.obfWidth lam (m lam) (zeroCircuit (m lam) (s lam)).size) (M := W_tot lam)
              hq hfit (O.obfProgram (lam, ⟨m lam, zeroCircuit (m lam) (s lam)⟩))
              (fun o => do
                let st ← OracleComp.iterate k (encBitStep lam msg)
                  (idx + 1, (acc ++ [o], encList encBits tl))
                kcont st.2.1 st.2.2) ρ
            rw [show μZ = O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩ from rfl,
              ClassicalEncObf.obfEval_eq]
            simpa only [pure_bind] using hr
        simp only [PMF.bind_map, Function.comp_def]
        simp_rw [hstep1]
        by_cases hb : msg.getD idx false = true
        · simp only [hb, ↓reduceIte, PMF.pure_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def]
          congr 1; funext hd
          simpa only [List.append_assoc, List.singleton_append] using
            ih (idx + 1) (by omega) (acc ++ [hd]) kcont
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, PMF.bind_const]
          rw [PMF.bind_comm]
          simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
          congr 1; funext obf
          simpa only [List.append_assoc, List.singleton_append] using
            ih (idx + 1) (by omega) (acc ++ [obf]) kcont
    dsimp only [encMsgProg]
    rw [Nat.min_eq_left hmsg]
    have h1 := hfront msg.length 0 (by omega) [] (fun os r => cont (encList encBits os) r)
    simp only [List.drop_zero, List.take_length, List.nil_append] at h1
    simpa only [bind_map_left, PMF.bind_map, Function.comp_def] using h1
  -- Core simulator program running strictly inside `W_tot lam` qubits.
  let eLoopSt := encPair encBits (encPair encUnary encBits)
  let simOracleStep (lam : ℕ) (st : List Bool × (ℕ × List Bool)) :
      WordOracleComp DeviceOp (List Bool × (ℕ × List Bool)) :=
    if st.1.length ≤ clsB lam ∧ st.2.1 ≤ qB lam then do
      let out ← shiftProgram 0 (A.queryStep.width st.1.length st.2.1)
        (A.queryStep.program (st.1, st.2.1))
      let q' := A.queryStep.outWidth st.1.length st.2.1
      resetRange q' (W_tot lam - q')
      let res ← encMsgProg lam (unframe out) st.2.2
      pure (encPair encBits encBits (res.1, dropFrame out), (q', res.2))
    else
      pure st
  let simProgCore (lam : ℕ) (rem0 : List Bool) : WordOracleComp DeviceOp (List Bool) := do
    let st1 ← OracleComp.iterate (A.q₁ lam) (simOracleStep lam) (encUnary lam, (0, rem0))
    if st1.1.length ≤ clsB lam ∧ st1.2.1 ≤ qB lam then do
      let chOut ← shiftProgram 0 (A.chooseChallenge.width st1.1.length st1.2.1)
        (A.chooseChallenge.program (st1.1, st1.2.1))
      let qc := A.chooseChallenge.outWidth st1.1.length st1.2.1
      resetRange qc (W_tot lam - qc)
      let m₀ := unframe chOut
      let rest := dropFrame chOut
      let m₁ := unframe rest
      let cls' := dropFrame rest
      if m₀.length = m₁.length then do
        let msg := if b then m₁ else m₀
        let res ← encMsgProg lam msg st1.2.2
        let st2 ← OracleComp.iterate (A.q₂ lam) (simOracleStep lam)
          (encPair encBits encBits (res.1, cls'), (qc, res.2))
        if st2.1.length ≤ clsB lam ∧ st2.2.1 ≤ qB lam then
          shiftProgram 0 (A.finish.width st2.1.length st2.2.1) (A.finish.program (st2.1, st2.2.1))
        else pure [false]
      else pure [false]
    else pure [false]
  let simProg (x : List Bool) : WordOracleComp DeviceOp (List Bool) :=
    let lam := (decIn.decode x).1
    if lam ≤ x.length then
      shiftProgram 0 (W_tot lam) (simProgCore lam (dropFrame x))
    else pure [false]
  have hshiftQs_pt : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits encUnary) encBits
      (fun p : List Bool × ℕ =>
        shiftProgram 0 (A.queryStep.width p.1.length p.2) (A.queryStep.program p)) :=
    isOraclePPTOn_shiftProgram A.queryStep.oraclePPT
      (ComputableInPolyTime.id' (encIn := encPair encBits encUnary)) (.const 0)
      (A.queryStep.polyTime_width.comp
        ((ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encBits encUnary)).prod
          (ComputableInPolyTime.snd encBits encUnary)))
  obtain ⟨cqs, dqs, hlenQs⟩ := hshiftQs_pt.length_le
  obtain ⟨cqw, dqw, hpbQw⟩ := exists_poly_bound A.queryStep.polyTime_outWidth
  have hsimOracleStep_pt : IsOraclePPTOn (Operation := DeviceOp)
      (encPair encUnary eLoopSt) eLoopSt (fun p => simOracleStep p.1 p.2) := by
    have hlam := ComputableInPolyTime.fst encUnary eLoopSt
    have hst := ComputableInPolyTime.snd encUnary eLoopSt
    have hcls := (ComputableInPolyTime.fst encBits (encPair encUnary encBits)).comp hst
    have hst2 := (ComputableInPolyTime.snd encBits (encPair encUnary encBits)).comp hst
    have hq := (ComputableInPolyTime.fst encUnary encBits).comp hst2
    have hrem := (ComputableInPolyTime.snd encUnary encBits).comp hst2
    have hcond : ComputableInPolyTime
        (fun p : ℕ × (List Bool × (ℕ × List Bool)) =>
          decide (p.2.1.length ≤ clsB p.1 ∧ p.2.2.1 ≤ qB p.1))
        (encPair encUnary eLoopSt) encBool :=
      ((ComputableInPolyTime.length_bits.comp hcls).unary_le' (hclsB_pt.comp hlam)).bool_and'
        (hq.unary_le' (hqB_pt.comp hlam))
    have hthen : IsOraclePPTOn (Operation := DeviceOp) (encPair encUnary eLoopSt) eLoopSt
        (fun p => do
          let out ← shiftProgram 0 (A.queryStep.width p.2.1.length p.2.2.1)
            (A.queryStep.program (p.2.1, p.2.2.1))
          let q' := A.queryStep.outWidth p.2.1.length p.2.2.1
          resetRange q' (W_tot p.1 - q')
          let res ← encMsgProg p.1 (unframe out) p.2.2.2
          pure (encPair encBits encBits (res.1, dropFrame out), (q', res.2))) := by
      have h1 := isOraclePPTOn_shiftProgram A.queryStep.oraclePPT (hcls.prod hq) (.const 0)
        (A.queryStep.polyTime_width.comp ((ComputableInPolyTime.length_bits.comp hcls).prod hq))
      let e1 := encPair (encPair encUnary eLoopSt) encBits
      have h1p := ComputableInPolyTime.fst (encPair encUnary eLoopSt) encBits
      have hq'1 : ComputableInPolyTime
          (fun r : (ℕ × (List Bool × (ℕ × List Bool))) × List Bool =>
            A.queryStep.outWidth r.1.2.1.length r.1.2.2.1) e1 encUnary :=
        A.queryStep.polyTime_outWidth.comp
          ((ComputableInPolyTime.length_bits.comp (hcls.comp h1p)).prod (hq.comp h1p))
      have h2 : IsOraclePPTOn (Operation := DeviceOp) e1 encUnit
          (fun r => resetRange (A.queryStep.outWidth r.1.2.1.length r.1.2.2.1)
            (W_tot r.1.1 - A.queryStep.outWidth r.1.2.1.length r.1.2.2.1)) :=
        isOraclePPTOn_resetRange hq'1 ((hWtot_pt.comp (hlam.comp h1p)).unary_sub' hq'1)
      let e2 := encPair e1 encUnit
      have h2p := ComputableInPolyTime.fst e1 encUnit
      have hout2 := (ComputableInPolyTime.snd (encPair encUnary eLoopSt) encBits).comp h2p
      have h3 : IsOraclePPTOn (Operation := DeviceOp) e2 (encPair encBits encBits)
          (fun r => encMsgProg r.1.1.1 (unframe r.1.2) r.1.1.2.2.2) :=
        hencMsg_pt.preprocess
          ((hlam.comp (h1p.comp h2p)).prod
            ((ComputableInPolyTime.unframe.comp hout2).prod (hrem.comp (h1p.comp h2p))))
      have h4 : ComputableInPolyTime
          (fun r : (((ℕ × (List Bool × (ℕ × List Bool))) × List Bool) × Unit) ×
              (List Bool × List Bool) =>
            (encPair encBits encBits (r.2.1, dropFrame r.1.1.2),
              (A.queryStep.outWidth r.1.1.1.2.1.length r.1.1.1.2.2.1, r.2.2)))
          (encPair e2 (encPair encBits encBits)) eLoopSt := by
        have hr1 := ComputableInPolyTime.fst e2 (encPair encBits encBits)
        have hres := ComputableInPolyTime.snd e2 (encPair encBits encBits)
        have hct := (ComputableInPolyTime.fst encBits encBits).comp hres
        have hrem' := (ComputableInPolyTime.snd encBits encBits).comp hres
        have hcls' := ComputableInPolyTime.dropFrame.comp (hout2.comp hr1)
        exact (ComputableInPolyTime.encoding_comp (hct.prod hcls')).prod
          ((hq'1.comp (h2p.comp hr1)).prod hrem')
      exact h1.bind_with (h2.bind_with (h3.bind_with h4.isOraclePPTOn))
    exact (IsOraclePPTOn.cond hcond hthen hst.isOraclePPTOn).congr fun a => by
      dsimp only [simOracleStep]; simp
  have hiter_sim_pt : ∀ {α : Type} {encA : α ↪ List Bool}
      (lamOf : α → ℕ) (hlamOf : ComputableInPolyTime lamOf encA encUnary)
      (cnt : α → ℕ) (hcnt : ComputableInPolyTime cnt encA encUnary)
      (initS : α → List Bool × (ℕ × List Bool))
      (hinitS : ComputableInPolyTime initS encA eLoopSt),
      IsOraclePPTOn (Operation := DeviceOp) encA eLoopSt
        (fun a => OracleComp.iterate (cnt a) (simOracleStep (lamOf a)) (initS a)) := by
    intro α encA lamOf hlamOf cnt hcnt initS hinitS
    let outB (lam : ℕ) : ℕ := cqs * (2 * clsB lam + 1 + qB lam + 1) ^ dqs
    let ctB (lam r0 : ℕ) : ℕ := pMsg.eval lam * (2 * (r0 + zObfBound lam) + 1)
    let qNextB (lam : ℕ) : ℕ := cqw * (2 * clsB lam + 1 + qB lam + 1) ^ dqw
    let clsStepB (a : α) : ℕ :=
      max (initS a).1.length (2 * ctB (lamOf a) (initS a).2.2.length + 1 + outB (lamOf a))
    let qStepB (a : α) : ℕ := max (initS a).2.1 (qNextB (lamOf a))
    let invL (a : α) (_ : ℕ) (st : List Bool × (ℕ × List Bool)) : Prop :=
      st.1.length ≤ clsStepB a ∧ st.2.1 ≤ qStepB a ∧ st.2.2.length ≤ (initS a).2.2.length
    have hinvL_step : ∀ a i st, i < cnt a → invL a i st →
        ∀ next ∈ OracleComp.support (simOracleStep (lamOf a) st), invL a (i + 1) next := by
      intro a _ st _ ⟨h1, h2, h3⟩ next hnext
      dsimp only [simOracleStep] at hnext
      by_cases hcond : st.1.length ≤ clsB (lamOf a) ∧ st.2.1 ≤ qB (lamOf a)
      · rw [ite_eq_left hcond] at hnext
        obtain ⟨out, hout, hnext⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        obtain ⟨_, -, hnext⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        obtain ⟨res, hres_m, hnext⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        have heq := OracleComp.eq_of_mem_supportWith_pure hnext; subst heq
        have hout_len : out.length ≤ outB (lamOf a) := by
          obtain ⟨State, oracle, s0, s1, hrun⟩ := ProbOracleComp.mem_support_iff_exists.mp hout
          rw [← ProbOracleComp.runWith_eq_run_interpret] at hrun
          have hlo := hlenQs (st.1, st.2.1) State oracle s0 s1 out hrun
          simp only [length_encPair, encBits_apply, encUnary_apply, List.length_replicate] at hlo
          exact hlo.trans (Nat.mul_le_mul_left cqs (Nat.pow_le_pow_left (by omega) dqs))
        have hq'_le : A.queryStep.outWidth st.1.length st.2.1 ≤ qNextB (lamOf a) := by
          have hp := hpbQw (st.1.length, st.2.1)
          simp only [length_encPair, encUnary_apply, List.length_replicate] at hp
          exact hp.trans (Nat.mul_le_mul_left cqw (Nat.pow_le_pow_left (by omega) dqw))
        have hres_bnd : res.1.length ≤ ctB (lamOf a) (initS a).2.2.length ∧
            res.2.length ≤ (initS a).2.2.length := by
          dsimp only [encMsgProg] at hres_m
          obtain ⟨stE, hstE, heq⟩ := OracleComp.mem_supportWith_map_iff.mp hres_m; subst heq
          have hloop_inv : ∀ k (stE' : ℕ × (List (List Bool) × List Bool)),
              stE' ∈ OracleComp.support (OracleComp.iterate k
                (encBitStep (lamOf a) (unframe out)) (0, ([], st.2.2))) →
              stE'.2.1.length = k ∧ stE'.2.2.length ≤ st.2.2.length ∧
                ∀ o ∈ stE'.2.1, o.length ≤ (initS a).2.2.length + zObfBound (lamOf a) := by
            intro k
            induction k with
            | zero =>
              intro stE' h0
              rw [OracleComp.iterate_zero] at h0
              have heq := OracleComp.eq_of_mem_supportWith_pure h0; subst heq
              exact ⟨rfl, le_rfl, fun _ h => by cases h⟩
            | succ k ih =>
              intro stE' hk
              rw [OracleComp.iterate_succ, OracleComp.mem_supportWith_bind_iff] at hk
              obtain ⟨prev, hprev, hst'⟩ := hk
              obtain ⟨h1p, h2p, h3p⟩ := ih prev hprev
              obtain ⟨obf, hobf, hst'⟩ := OracleComp.mem_supportWith_bind_iff.mp hst'
              have heq := OracleComp.eq_of_mem_supportWith_pure hst'; subst heq
              refine ⟨by simp [h1p], le_trans (length_dropFrame_le _) h2p, fun u hu => ?_⟩
              simp only [List.mem_append, List.mem_singleton] at hu
              rcases hu with hu | rfl
              · exact h3p u hu
              · by_cases hb : (unframe out).getD prev.1 false = true
                · simp only [hb, ↓reduceIte] at hobf
                  have heq := OracleComp.eq_of_mem_supportWith_pure hobf; subst heq
                  have := length_unframe_le prev.2.2; omega
                · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hobf
                  obtain ⟨o, ho, hrest⟩ := OracleComp.mem_supportWith_bind_iff.mp hobf
                  obtain ⟨_, -, hrest⟩ := OracleComp.mem_supportWith_bind_iff.mp hrest
                  have hlo := hzObf_support (lamOf a) o ho
                  have heq := OracleComp.eq_of_mem_supportWith_pure hrest; subst heq; omega
          obtain ⟨h1e, h2e, h3e⟩ := hloop_inv _ stE hstE
          refine ⟨?_, le_trans h2e h3⟩
          have hl := hlen_encList_mul stE.2.1
            ((initS a).2.2.length + zObfBound (lamOf a)) h3e
          have hmin : stE.2.1.length ≤ pMsg.eval (lamOf a) := by
            rw [h1e]; exact Nat.min_le_right _ _
          exact hl.trans (Nat.mul_le_mul_right _ hmin)
        refine ⟨?_, le_trans hq'_le (le_max_right _ _), hres_bnd.2⟩
        simp only [length_encPair, encBits_apply]
        have hd := length_dropFrame_le out
        exact (show 2 * res.1.length + 1 + (dropFrame out).length ≤
          2 * ctB (lamOf a) (initS a).2.2.length + 1 + outB (lamOf a) by omega).trans
          (le_max_right _ _)
      · rw [ite_eq_right hcond] at hnext
        have heq := OracleComp.eq_of_mem_supportWith_pure hnext; subst heq
        exact ⟨h1, h2, h3⟩
    let szL (a : α) : ℕ := 2 * clsStepB a + 1 + (2 * qStepB a + 1 + (initS a).2.2.length)
    have hszL_pb : PolyBounded (fun a => (encA a).length) szL := by
      have hinit_cls := ComputableInPolyTime.length_bits.comp
        ((ComputableInPolyTime.fst encBits (encPair encUnary encBits)).comp hinitS)
      have hinit_q := (ComputableInPolyTime.fst encUnary encBits).comp
        ((ComputableInPolyTime.snd encBits (encPair encUnary encBits)).comp hinitS)
      have hinit_rem := ComputableInPolyTime.length_bits.comp
        ((ComputableInPolyTime.snd encUnary encBits).comp
          ((ComputableInPolyTime.snd encBits (encPair encUnary encBits)).comp hinitS))
      have hargL := ((((ComputableInPolyTime.const 2).unary_mul'
          (hclsB_pt.comp hlamOf)).unary_add' (.const 1)).unary_add'
        (hqB_pt.comp hlamOf)).unary_add' (.const 1)
      have houtB_pt := (ComputableInPolyTime.const cqs).unary_mul'
        ((ComputableInPolyTime.unary_pow dqs).comp hargL)
      have hctB_pt := ((computableInPolyTime_poly_eval pMsg).comp hlamOf).unary_mul'
        (((ComputableInPolyTime.const 2).unary_mul'
          (hinit_rem.unary_add' (hzObfBound_pt.comp hlamOf))).unary_add' (.const 1))
      have hqNB_pt := (ComputableInPolyTime.const cqw).unary_mul'
        ((ComputableInPolyTime.unary_pow dqw).comp hargL)
      have hclsSB_pt := ComputableInPolyTime.unary_max.comp
        (hinit_cls.prod ((((ComputableInPolyTime.const 2).unary_mul' hctB_pt).unary_add'
          (.const 1)).unary_add' houtB_pt))
      have hqSB_pt := ComputableInPolyTime.unary_max.comp (hinit_q.prod hqNB_pt)
      have hsz_pt : ComputableInPolyTime szL encA encUnary :=
        (((ComputableInPolyTime.const 2).unary_mul' hclsSB_pt).unary_add' (.const 1)).unary_add'
          ((((ComputableInPolyTime.const 2).unary_mul' hqSB_pt).unary_add' (.const 1)).unary_add'
            hinit_rem)
      exact hsz_pt.polyBounded
    have hstep_in : IsOraclePPTOn (Operation := DeviceOp) (encPair encA eLoopSt) eLoopSt
        (fun p => simOracleStep (lamOf p.1) p.2) :=
      hsimOracleStep_pt.preprocess
        ((hlamOf.comp (ComputableInPolyTime.fst encA eLoopSt)).prod
          (ComputableInPolyTime.snd encA eLoopSt))
    exact (IsOraclePPTOn.iterateWith_spec (Operation := DeviceOp)
      (input := encA) (stateEncoding := eLoopSt)
      (count := cnt) (initial := initS)
      (step := fun a st => simOracleStep (lamOf a) st)
      hcnt hinitS hstep_in invL
      (fun _ => ⟨le_max_left _ _, le_max_left _ _, le_rfl⟩) hinvL_step hszL_pb
      (fun a _ st _ ⟨h1, h2, h3⟩ => by
        simp only [eLoopSt, length_encPair, encBits_apply, encUnary_apply, List.length_replicate,
          szL]
        omega)).1
  have hsimProgCore_pt : IsOraclePPTOn (Operation := DeviceOp) (encPair encUnary encBits) encBits
      (fun p => simProgCore p.1 p.2) := by
    let e0 := encPair encUnary encBits
    have hlam0 := ComputableInPolyTime.fst encUnary encBits
    have hrem0 := ComputableInPolyTime.snd encUnary encBits
    have h1 := hiter_sim_pt (encA := e0) (fun p => p.1) hlam0
      (fun p => A.q₁ p.1) (A.polyTime_q₁.comp hlam0)
      (fun p => (encUnary p.1, (0, p.2)))
      ((ComputableInPolyTime.encoding_comp hlam0).prod ((ComputableInPolyTime.const 0).prod hrem0))
    let e1 := encPair e0 eLoopSt
    have hp1 := ComputableInPolyTime.fst e0 eLoopSt
    have hst1 := ComputableInPolyTime.snd e0 eLoopSt
    have hlam1 := hlam0.comp hp1
    have hcls1 := (ComputableInPolyTime.fst encBits (encPair encUnary encBits)).comp hst1
    have hst12 := (ComputableInPolyTime.snd encBits (encPair encUnary encBits)).comp hst1
    have hq1 := (ComputableInPolyTime.fst encUnary encBits).comp hst12
    have hrem1 := (ComputableInPolyTime.snd encUnary encBits).comp hst12
    have hcond1 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (List Bool × (ℕ × List Bool)) =>
          decide (p.2.1.length ≤ clsB p.1.1 ∧ p.2.2.1 ≤ qB p.1.1)) e1 encBool :=
      ((ComputableInPolyTime.length_bits.comp hcls1).unary_le' (hclsB_pt.comp hlam1)).bool_and'
        (hq1.unary_le' (hqB_pt.comp hlam1))
    have hch_step : IsOraclePPTOn (Operation := DeviceOp) e1 encBits
        (fun p => shiftProgram 0 (A.chooseChallenge.width p.2.1.length p.2.2.1)
          (A.chooseChallenge.program (p.2.1, p.2.2.1))) :=
      isOraclePPTOn_shiftProgram A.chooseChallenge.oraclePPT (hcls1.prod hq1) (.const 0)
        (A.chooseChallenge.polyTime_width.comp
          ((ComputableInPolyTime.length_bits.comp hcls1).prod hq1))
    let e2 := encPair e1 encBits
    have h21 := ComputableInPolyTime.fst e1 encBits
    have hchOut := ComputableInPolyTime.snd e1 encBits
    have hqc2 : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × (List Bool × (ℕ × List Bool))) × List Bool =>
          A.chooseChallenge.outWidth p.1.2.1.length p.1.2.2.1) e2 encUnary :=
      A.chooseChallenge.polyTime_outWidth.comp
        ((ComputableInPolyTime.length_bits.comp (hcls1.comp h21)).prod (hq1.comp h21))
    have hreset_ch : IsOraclePPTOn (Operation := DeviceOp) e2 encUnit
        (fun p => resetRange (A.chooseChallenge.outWidth p.1.2.1.length p.1.2.2.1)
          (W_tot p.1.1.1 - A.chooseChallenge.outWidth p.1.2.1.length p.1.2.2.1)) :=
      isOraclePPTOn_resetRange hqc2 ((hWtot_pt.comp (hlam1.comp h21)).unary_sub' hqc2)
    let e3 := encPair e2 encUnit
    have h31 := ComputableInPolyTime.fst e2 encUnit
    have hch3 := hchOut.comp h31
    have hm0_3 := ComputableInPolyTime.unframe.comp hch3
    have hrest3 := ComputableInPolyTime.dropFrame.comp hch3
    have hm1_3 := ComputableInPolyTime.unframe.comp hrest3
    have hcls'3 := ComputableInPolyTime.dropFrame.comp hrest3
    have hcond_eq : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × (List Bool × (ℕ × List Bool))) × List Bool) × Unit =>
          decide ((unframe p.1.2).length = (unframe (dropFrame p.1.2)).length)) e3 encBool :=
      ComputableInPolyTime.beq
        (ComputableInPolyTime.length_bits.comp hm0_3)
        (ComputableInPolyTime.length_bits.comp hm1_3)
    have hmsg3 : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × (List Bool × (ℕ × List Bool))) × List Bool) × Unit =>
          if b then unframe (dropFrame p.1.2) else unframe p.1.2) e3 encBits := by
      cases b <;> [exact hm0_3; exact hm1_3]
    have henc_ch : IsOraclePPTOn (Operation := DeviceOp) e3 (encPair encBits encBits)
        (fun p => encMsgProg p.1.1.1.1
          (if b then unframe (dropFrame p.1.2) else unframe p.1.2) p.1.1.2.2.2) :=
      hencMsg_pt.preprocess
        ((hlam1.comp (h21.comp h31)).prod (hmsg3.prod (hrem1.comp (h21.comp h31))))
    let e4 := encPair e3 (encPair encBits encBits)
    have h41 := ComputableInPolyTime.fst e3 (encPair encBits encBits)
    have hres4 := ComputableInPolyTime.snd e3 (encPair encBits encBits)
    have hlam4 := hlam1.comp (h21.comp (h31.comp h41))
    have hq2_loop := hiter_sim_pt (encA := e4)
      (fun p => p.1.1.1.1.1) hlam4
      (fun p => A.q₂ p.1.1.1.1.1) (A.polyTime_q₂.comp hlam4)
      (fun p => (encPair encBits encBits (p.2.1, dropFrame (dropFrame p.1.1.2)),
        (A.chooseChallenge.outWidth p.1.1.1.2.1.length p.1.1.1.2.2.1, p.2.2)))
      ((ComputableInPolyTime.encoding_comp
          (((ComputableInPolyTime.fst encBits encBits).comp hres4).prod
            (hcls'3.comp h41))).prod
        ((hqc2.comp (h31.comp h41)).prod ((ComputableInPolyTime.snd encBits encBits).comp hres4)))
    let e5 := encPair e4 eLoopSt
    have h51 := ComputableInPolyTime.fst e4 eLoopSt
    have hst2 := ComputableInPolyTime.snd e4 eLoopSt
    have hcls2 := (ComputableInPolyTime.fst encBits (encPair encUnary encBits)).comp hst2
    have hq2 := (ComputableInPolyTime.fst encUnary encBits).comp
      ((ComputableInPolyTime.snd encBits (encPair encUnary encBits)).comp hst2)
    have hlam5 := hlam4.comp h51
    have hcond2 : ComputableInPolyTime
        (fun p : _ => decide (p.2.1.length ≤ clsB p.1.1.1.1.1.1 ∧
          p.2.2.1 ≤ qB p.1.1.1.1.1.1)) e5 encBool :=
      ((ComputableInPolyTime.length_bits.comp hcls2).unary_le' (hclsB_pt.comp hlam5)).bool_and'
        (hq2.unary_le' (hqB_pt.comp hlam5))
    have hfin_prog : IsOraclePPTOn (Operation := DeviceOp) e5 encBits
        (fun p => if p.2.1.length ≤ clsB p.1.1.1.1.1.1 ∧ p.2.2.1 ≤ qB p.1.1.1.1.1.1 then
          shiftProgram 0 (A.finish.width p.2.1.length p.2.2.1) (A.finish.program (p.2.1, p.2.2.1))
        else pure [false]) :=
      (IsOraclePPTOn.cond hcond2
        (isOraclePPTOn_shiftProgram A.finish.oraclePPT (hcls2.prod hq2) (.const 0)
          (A.finish.polyTime_width.comp ((ComputableInPolyTime.length_bits.comp hcls2).prod hq2)))
        (ComputableInPolyTime.const [false]).isOraclePPTOn).congr fun p => by simp
    have hq2_fin : IsOraclePPTOn (Operation := DeviceOp) e4 encBits
        (fun p => do
          let st2 ← OracleComp.iterate (A.q₂ p.1.1.1.1.1) (simOracleStep p.1.1.1.1.1)
            (encPair encBits encBits (p.2.1, dropFrame (dropFrame p.1.1.2)),
              (A.chooseChallenge.outWidth p.1.1.1.2.1.length p.1.1.1.2.2.1, p.2.2))
          if st2.1.length ≤ clsB p.1.1.1.1.1 ∧ st2.2.1 ≤ qB p.1.1.1.1.1 then
            shiftProgram 0 (A.finish.width st2.1.length st2.2.1) (A.finish.program (st2.1, st2.2.1))
          else pure [false]) :=
      hq2_loop.bind_with hfin_prog
    have heq_branch := IsOraclePPTOn.cond hcond_eq
      (henc_ch.bind_with (second := fun p res => do
        let st2 ← OracleComp.iterate (A.q₂ p.1.1.1.1) (simOracleStep p.1.1.1.1)
          (encPair encBits encBits (res.1, dropFrame (dropFrame p.1.2)),
            (A.chooseChallenge.outWidth p.1.1.2.1.length p.1.1.2.2.1, res.2))
        if st2.1.length ≤ clsB p.1.1.1.1 ∧ st2.2.1 ≤ qB p.1.1.1.1 then
          shiftProgram 0 (A.finish.width st2.1.length st2.2.1) (A.finish.program (st2.1, st2.2.1))
        else pure [false]) hq2_fin)
      (ComputableInPolyTime.const [false]).isOraclePPTOn
    have hreset_eq : IsOraclePPTOn (Operation := DeviceOp) e2 encBits
        (fun p => do
          let qc := A.chooseChallenge.outWidth p.1.2.1.length p.1.2.2.1
          resetRange qc (W_tot p.1.1.1 - qc)
          if decide ((unframe p.2).length = (unframe (dropFrame p.2)).length) = true then do
            let msg := if b then unframe (dropFrame p.2) else unframe p.2
            let res ← encMsgProg p.1.1.1 msg p.1.2.2.2
            let st2 ← OracleComp.iterate (A.q₂ p.1.1.1) (simOracleStep p.1.1.1)
              (encPair encBits encBits (res.1, dropFrame (dropFrame p.2)), (qc, res.2))
            if st2.1.length ≤ clsB p.1.1.1 ∧ st2.2.1 ≤ qB p.1.1.1 then
              shiftProgram 0 (A.finish.width st2.1.length st2.2.1)
                (A.finish.program (st2.1, st2.2.1))
            else pure [false]
          else pure [false]) :=
      hreset_ch.bind_with heq_branch
    have hch_branch := IsOraclePPTOn.cond hcond1
      (hch_step.bind_with (second := fun p chOut => do
        let qc := A.chooseChallenge.outWidth p.2.1.length p.2.2.1
        resetRange qc (W_tot p.1.1 - qc)
        if decide ((unframe chOut).length = (unframe (dropFrame chOut)).length) = true then do
          let msg := if b then unframe (dropFrame chOut) else unframe chOut
          let res ← encMsgProg p.1.1 msg p.2.2.2
          let st2 ← OracleComp.iterate (A.q₂ p.1.1) (simOracleStep p.1.1)
            (encPair encBits encBits (res.1, dropFrame (dropFrame chOut)), (qc, res.2))
          if st2.1.length ≤ clsB p.1.1 ∧ st2.2.1 ≤ qB p.1.1 then
            shiftProgram 0 (A.finish.width st2.1.length st2.2.1)
              (A.finish.program (st2.1, st2.2.1))
          else pure [false]
        else pure [false]) hreset_eq)
      (ComputableInPolyTime.const [false]).isOraclePPTOn
    exact (h1.bind_with (second := fun p st1 =>
      if decide (st1.1.length ≤ clsB p.1 ∧ st1.2.1 ≤ qB p.1) = true then do
        let chOut ← shiftProgram 0 (A.chooseChallenge.width st1.1.length st1.2.1)
          (A.chooseChallenge.program (st1.1, st1.2.1))
        let qc := A.chooseChallenge.outWidth st1.1.length st1.2.1
        resetRange qc (W_tot p.1 - qc)
        if decide ((unframe chOut).length = (unframe (dropFrame chOut)).length) = true then do
          let msg := if b then unframe (dropFrame chOut) else unframe chOut
          let res ← encMsgProg p.1 msg st1.2.2
          let st2 ← OracleComp.iterate (A.q₂ p.1) (simOracleStep p.1)
            (encPair encBits encBits (res.1, dropFrame (dropFrame chOut)), (qc, res.2))
          if st2.1.length ≤ clsB p.1 ∧ st2.2.1 ≤ qB p.1 then
            shiftProgram 0 (A.finish.width st2.1.length st2.2.1)
              (A.finish.program (st2.1, st2.2.1))
          else pure [false]
        else pure [false]
      else pure [false]) hch_branch).congr fun p => by dsimp only [simProgCore]; simp
  have hsimProg_pt : IsOraclePPTOn (Operation := DeviceOp) encBits encBits simProg := by
    have hlamX : ComputableInPolyTime (fun x => (decIn.decode x).1) encBits encUnary :=
      (ComputableInPolyTime.fst encUnary (encList encBits)).comp decIn.computableInPolyTime
    have hcond : ComputableInPolyTime (fun x : List Bool => decide ((decIn.decode x).1 ≤ x.length))
        encBits encBool := hlamX.unary_le' ComputableInPolyTime.length_bits
    exact (IsOraclePPTOn.cond hcond
      (isOraclePPTOn_shiftProgram hsimProgCore_pt
        (hlamX.prod ComputableInPolyTime.dropFrame) (.const 0) (hWtot_pt.comp hlamX))
      (ComputableInPolyTime.const [false]).isOraclePPTOn).congr fun x => by
      dsimp only [simProg]; simp
  refine ⟨⟨W_tot, simProg, hWtot_pt, hsimProg_pt⟩, fun lam μ hμ_len hμZ_len => ?_⟩
  set μZ := O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩
  let encSim (msg : List Bool) : PMF (List Bool) := (encObfBitList μ μZ msg).map (encList encBits)
  let stepSim (st : List Bool × (q : ℕ) × QuantumState q) :
      PMF (List Bool × (q : ℕ) × QuantumState q) :=
    (A.queryStep.eval st.1 st.2.2).bind fun ⟨out, ρ'⟩ =>
      (encSim (unframe out)).map fun ct => (encPair encBits encBits (ct, dropFrame out), ⟨_, ρ'⟩)
  have hencSim_len : ∀ msg, msg.length ≤ pMsg.eval lam →
      ∀ ct ∈ (encSim msg).support, ct.length ≤ Lc lam := by
    intro msg hmsg ct hct
    rw [PMF.mem_support_map_iff] at hct
    obtain ⟨os, hos, rfl⟩ := hct
    obtain ⟨hlen, hall⟩ := mem_support_encObfBitList hos
    have hl := hlen_encList_mul os (pB_obf.eval lam) fun o ho => by
      rcases hall o ho with h1 | h2
      · exact hμ_len o h1
      · exact hμZ_len o h2
    exact hl.trans (Nat.mul_le_mul_right _ (by omega))
  have hcore_eq (obfs : List (List Bool)) :
      ({ width := W_tot, program := simProg, polyTime_width := hWtot_pt,
         oraclePPT := hsimProg_pt } : ClassicalQPT).evalBit
        (encPair encUnary (encList encBits) (lam, obfs)) =
      ((ProbOracleComp.runWith (qHandler (W_tot lam))
        (simProgCore lam (encList encBits obfs))
        (zeroDevice (W_tot lam))).map Prod.fst).map (fun w => w.headD false) := by
    rw [ClassicalQPT.evalBit_eq, ClassicalQPT.eval_eq]
    congr 1
    set x := encPair encUnary (encList encBits) (lam, obfs)
    have hdec : decIn.decode x = (lam, obfs) := decIn.decode_enc _
    have hdrop : dropFrame x = encList encBits obfs :=
      dropFrame_encPair encUnary (encList encBits) _ _
    have hlam_le : lam ≤ x.length := by
      simp only [x, length_encPair, encUnary_apply, List.length_replicate]; omega
    have hw_le : 0 + W_tot lam ≤ W_tot x.length := by
      rw [Nat.zero_add]; exact hWtot_mono hlam_le
    dsimp only [simProg]
    rw [hdec, ite_eq_left hlam_le, hdrop, ← productDevice_zero hw_le,
      runWith_shiftProgram_product (off := 0) hw_le, PMF.map_comp]
    rfl
  have hlhs : ((PMF.iid μ (ℓ.eval lam)).bind fun v =>
        ({ width := W_tot, program := simProg, polyTime_width := hWtot_pt,
           oraclePPT := hsimProg_pt } : ClassicalQPT).evalBit
          (encPair encUnary (encList encBits) (lam, List.ofFn v))) =
      ((iidList μ (ℓ.eval lam)).bind fun obfs =>
        ((ProbOracleComp.runWith (qHandler (W_tot lam))
          (simProgCore lam (encList encBits obfs))
          (zeroDevice (W_tot lam))).map Prod.fst).map (fun w => w.headD false)) := by
    rw [← map_ofFn_iid_eq_iidList, PMF.bind_map]
    congr 1; funext v; exact hcore_eq (List.ofFn v)
  rw [hlhs, ← PMF.map_bind]
  -- Loop induction with explicit step ceiling `tMax` so `hstep0` only needs `t < tMax`.
  have hloop_sim : ∀ {β : Type} (tMax : ℕ) (invR : ℕ → List Bool → ℕ → Prop)
      (hinv_bound : ∀ t ≤ tMax, ∀ cls q, invR t cls q →
        cls.length ≤ clsB lam ∧ q ≤ qB lam ∧
        (t < tMax → ∀ (ρ : QuantumState q) out ρ', (out, ρ') ∈ (A.queryStep.eval cls ρ).support →
          (unframe out).length ≤ pMsg.eval lam ∧
          ∀ ct, ct.length ≤ Lc lam →
            invR (t + 1) (encPair encBits encBits (ct, dropFrame out))
              (A.queryStep.outWidth cls.length q)))
      (k t0 remMin remLen : ℕ) (htk : t0 + k ≤ tMax)
      (hrem : k * pMsg.eval lam + remMin ≤ remLen)
      (cls0 : List Bool) {q0 : ℕ} (ρ0 : QuantumState q0) (h0 : invR t0 cls0 q0)
      (cont : List Bool → (q : ℕ) → QuantumState q → PMF β)
      (progCont : List Bool × (ℕ × List Bool) → WordOracleComp DeviceOp β)
      (hcont : ∀ cls q (ρ : QuantumState q) remLen', remMin ≤ remLen' →
        (hinv : invR (t0 + k) cls q) →
        ((iidList μ remLen').bind fun remL' =>
          (ProbOracleComp.runWith (qHandler (W_tot lam))
            (progCont (cls, (q, encList encBits remL')))
            (ρ.toDevice (by
              have hq_le := (hinv_bound (t0 + k) htk cls q hinv).2.1
              dsimp only [W_tot, W_adv]; omega))).map Prod.fst) = cont cls q ρ),
      ((iidList μ remLen).bind fun remL =>
        (ProbOracleComp.runWith (qHandler (W_tot lam))
          (do
            let st ← OracleComp.iterate k (simOracleStep lam) (cls0, (q0, encList encBits remL))
            progCont st)
          (ρ0.toDevice (by
            have hq_le := (hinv_bound t0 (by omega) cls0 q0 h0).2.1
            dsimp only [W_tot, W_adv]; omega))).map Prod.fst) =
      (bindIterate k stepSim (cls0, ⟨q0, ρ0⟩)).bind fun st => cont st.1 st.2.1 st.2.2 := by
    intro β tMax invR hinv_bound k
    induction k with
    | zero =>
      intro t0 remMin remLen _ hrem cls0 q0 ρ0 h0 cont progCont hcont
      simp only [OracleComp.iterate_zero, pure_bind, bindIterate_zero, PMF.pure_bind]
      exact hcont cls0 q0 ρ0 remLen (by simpa using hrem) h0
    | succ k ih =>
      intro t0 remMin remLen htk hrem cls0 q0 ρ0 h0 cont progCont hcont
      have hiter_front : ∀ n (a : List Bool × (ℕ × List Bool)),
          OracleComp.iterate (n + 1) (simOracleStep lam) a =
            simOracleStep lam a >>= OracleComp.iterate n (simOracleStep lam) := by
        intro n
        induction n with
        | zero =>
          intro a
          rw [OracleComp.iterate_succ, OracleComp.iterate_zero, pure_bind]
          exact (bind_pure _).symm
        | succ n ihn =>
          intro a; rw [OracleComp.iterate_succ, ihn a, bind_assoc]; rfl
      have hbind_front : ∀ n (a : List Bool × (q : ℕ) × QuantumState q),
          bindIterate (n + 1) stepSim a = (stepSim a).bind (bindIterate n stepSim) := by
        intro n
        induction n with
        | zero =>
          intro a
          rw [bindIterate_succ, bindIterate_zero, PMF.pure_bind]
          exact (PMF.bind_pure _).symm
        | succ n ihn =>
          intro a; rw [bindIterate_succ, ihn a, PMF.bind_bind]; rfl
      obtain ⟨hcls0, hq0, hstep0⟩ := hinv_bound t0 (by omega) cls0 q0 h0
      have hw0 : A.queryStep.width cls0.length q0 ≤ W_tot lam := by
        have := hw_qs_le lam cls0.length q0 hcls0 hq0; dsimp only [W_tot]; omega
      rw [hbind_front k]
      have hstep_run (remL : List (List Bool)) :
          (ProbOracleComp.runWith (qHandler (W_tot lam))
            (do
              let st ← OracleComp.iterate (k + 1) (simOracleStep lam)
                (cls0, (q0, encList encBits remL))
              progCont st)
            (ρ0.toDevice (le_trans (A.queryStep.inWidth_le cls0.length q0) hw0))).map Prod.fst =
          (A.queryStep.eval cls0 ρ0).bind fun ⟨out, ρ'⟩ =>
            (ProbOracleComp.runWith (qHandler (W_tot lam))
              (do
                let res ← encMsgProg lam (unframe out) (encList encBits remL)
                let st ← OracleComp.iterate k (simOracleStep lam)
                  (encPair encBits encBits (res.1, dropFrame out),
                    (A.queryStep.outWidth cls0.length q0, res.2))
                progCont st)
              (ρ'.toDevice (le_trans (A.queryStep.outWidth_le cls0.length q0) hw0))).map
                Prod.fst := by
        rw [hiter_front k]
        dsimp only [simOracleStep]
        rw [ite_eq_left ⟨hcls0, hq0⟩]
        simp only [bind_assoc]
        exact runWith_channel_reset_bind A.queryStep cls0 hw0 _ ρ0
      simp_rw [hstep_run]
      rw [PMF.bind_comm]
      dsimp only [stepSim]
      conv_rhs => rw [PMF.bind_bind, PMF.bind_bind]
      refine pmf_bind_congr_support _ _ _ fun ⟨out, ρ'⟩ hmem => ?_
      obtain ⟨hmsg_le, hnext_inv⟩ := hstep0 (by omega) ρ0 out ρ' hmem
      have hq'_le_Wadv : A.queryStep.outWidth cls0.length q0 ≤ W_adv lam :=
        le_trans (A.queryStep.outWidth_le cls0.length q0) (hw_qs_le lam cls0.length q0 hcls0 hq0)
      have hrem_split : remLen = (unframe out).length + (remLen - (unframe out).length) := by
        rw [Nat.succ_mul] at hrem; omega
      have hrem_next : k * pMsg.eval lam + remMin ≤ remLen - (unframe out).length := by
        rw [Nat.succ_mul] at hrem; omega
      rw [hrem_split]
      rw [hencMsg_eval lam (A.queryStep.outWidth cls0.length q0) (remLen - (unframe out).length)
        hq'_le_Wadv ρ' (unframe out) hmsg_le μ
        (fun ct rem' => do
          let st ← OracleComp.iterate k (simOracleStep lam)
            (encPair encBits encBits (ct, dropFrame out),
              (A.queryStep.outWidth cls0.length q0, rem'))
          progCont st)]
      conv_rhs => rw [PMF.bind_map]
      refine pmf_bind_congr_support _ _ _ fun ct hct => ?_
      have hct_len : ct.length ≤ Lc lam := hencSim_len (unframe out) hmsg_le ct hct
      have hnext := hnext_inv ct hct_len
      exact ih (t0 + 1) remMin (remLen - (unframe out).length) (by omega) hrem_next
        (encPair encBits encBits (ct, dropFrame out)) ρ' hnext cont progCont
        (fun cls q ρ remLen' hmin hinv' =>
          hcont cls q ρ remLen' hmin (by rwa [show t0 + (k + 1) = t0 + 1 + k by omega]))
  -- Instantiate `hloop_sim` on pre-challenge (`IndCpaReachPre`) and post-challenge
  -- (`IndCpaReachPost`).
  obtain ⟨hpre_res, hch_res, hpost_res⟩ := hres lam (Lc lam) 0
  simp only [Nat.add_zero] at hpre_res hch_res hpost_res
  have hpre_bnd : ∀ t ≤ A.q₁ lam, ∀ cls q,
      IndCpaReachPre true A.queryStep lam (Lc lam) 0 t cls q →
      cls.length ≤ clsB lam ∧ q ≤ qB lam ∧
      (t < A.q₁ lam → ∀ (ρ : QuantumState q) out ρ', (out, ρ') ∈ (A.queryStep.eval cls ρ).support →
        (unframe out).length ≤ pMsg.eval lam ∧
        ∀ ct, ct.length ≤ Lc lam →
          IndCpaReachPre true A.queryStep lam (Lc lam) 0 (t + 1)
            (encPair encBits encBits (ct, dropFrame out)) (A.queryStep.outWidth cls.length q)) := by
    intro t ht cls q hr
    obtain ⟨h1, h2, h3⟩ := hpre_res t ht cls q hr
    exact ⟨h1, h2, fun hlt ρ out ρ' hmem =>
      ⟨h3 hlt ρ out ρ' hmem, fun ct hct => by
        simpa using IndCpaReachPre.step (isCls := true) hr hmem ct 0 (by simpa using hct)⟩⟩
  have hpost_bnd : ∀ t ≤ A.q₂ lam, ∀ cls q,
      IndCpaReachPost true A.q₁ A.queryStep A.chooseChallenge lam (Lc lam) 0 t cls q →
      cls.length ≤ clsB lam ∧ q ≤ qB lam ∧
      (t < A.q₂ lam → ∀ (ρ : QuantumState q) out ρ', (out, ρ') ∈ (A.queryStep.eval cls ρ).support →
        (unframe out).length ≤ pMsg.eval lam ∧
        ∀ ct, ct.length ≤ Lc lam →
          IndCpaReachPost true A.q₁ A.queryStep A.chooseChallenge lam (Lc lam) 0 (t + 1)
            (encPair encBits encBits (ct, dropFrame out)) (A.queryStep.outWidth cls.length q)) := by
    intro t ht cls q hr
    obtain ⟨h1, h2, h3⟩ := hpost_res t ht cls q hr
    exact ⟨h1, h2, fun hlt ρ out ρ' hmem =>
      ⟨h3 hlt ρ out ρ' hmem, fun ct hct => by
        simpa using IndCpaReachPost.step (isCls := true) hr hmem ct 0 (by simpa using hct)⟩⟩
  have hzero_dev : (QuantumState.zero 0).toDevice (by omega : 0 ≤ W_tot lam) =
      zeroDevice (W_tot lam) := by
    apply DeviceState.ext
    · ext u v
      rw [QuantumState.toDevice_density, zeroDevice_density, QuantumState.embedPrefix_zero]
    · exact Subsingleton.elim _ _
  -- Wrap `simProgCore` output with `.headD false` by mapping `PMF.map` inside `hloop_sim`.
  have hmain_raw :
      ((iidList μ (ℓ.eval lam)).bind fun remL =>
        (ProbOracleComp.runWith (qHandler (W_tot lam))
          (simProgCore lam (encList encBits remL)) (zeroDevice (W_tot lam))).map Prod.fst) =
      (bindIterate (A.q₁ lam) stepSim (encUnary lam, ⟨0, QuantumState.zero 0⟩)).bind fun st1 =>
        (A.chooseChallenge.eval st1.1 st1.2.2).bind fun ⟨chOut, ρc⟩ =>
          let m₀ := unframe chOut
          let rest := dropFrame chOut
          let m₁ := unframe rest
          let cls' := dropFrame rest
          if m₀.length = m₁.length then
            (encSim (if b then m₁ else m₀)).bind fun ctStar =>
              (bindIterate (A.q₂ lam) stepSim
                (encPair encBits encBits (ctStar, cls'), ⟨_, ρc⟩)).bind fun st2 =>
                A.finish.eval st2.1 st2.2.2
          else PMF.pure [false] := by
    rw [← hzero_dev]
    refine hloop_sim (A.q₁ lam) (IndCpaReachPre true A.queryStep lam (Lc lam) 0) hpre_bnd
      (A.q₁ lam) 0 (pMsg.eval lam + A.q₂ lam * pMsg.eval lam) (ℓ.eval lam) (by omega)
      (by have := hℓ lam; nlinarith) (encUnary lam) (QuantumState.zero 0) IndCpaReachPre.zero
      (fun cls1 q1 ρ1 =>
        (A.chooseChallenge.eval cls1 ρ1).bind fun ⟨chOut, ρc⟩ =>
          let m₀ := unframe chOut
          let rest := dropFrame chOut
          let m₁ := unframe rest
          let cls' := dropFrame rest
          if m₀.length = m₁.length then
            (encSim (if b then m₁ else m₀)).bind fun ctStar =>
              (bindIterate (A.q₂ lam) stepSim
                (encPair encBits encBits (ctStar, cls'), ⟨_, ρc⟩)).bind fun st2 =>
                A.finish.eval st2.1 st2.2.2
          else PMF.pure [false])
      (fun st1 =>
        if st1.1.length ≤ clsB lam ∧ st1.2.1 ≤ qB lam then do
          let chOut ← shiftProgram 0 (A.chooseChallenge.width st1.1.length st1.2.1)
            (A.chooseChallenge.program (st1.1, st1.2.1))
          let qc := A.chooseChallenge.outWidth st1.1.length st1.2.1
          resetRange qc (W_tot lam - qc)
          let m₀ := unframe chOut
          let rest := dropFrame chOut
          let m₁ := unframe rest
          let cls' := dropFrame rest
          if m₀.length = m₁.length then do
            let msg := if b then m₁ else m₀
            let res ← encMsgProg lam msg st1.2.2
            let st2 ← OracleComp.iterate (A.q₂ lam) (simOracleStep lam)
              (encPair encBits encBits (res.1, cls'), (qc, res.2))
            if st2.1.length ≤ clsB lam ∧ st2.2.1 ≤ qB lam then
              shiftProgram 0 (A.finish.width st2.1.length st2.2.1) (A.finish.program (st2.1,
                st2.2.1))
            else pure [false]
          else pure [false]
        else pure [false]) ?_
    intro cls1 q1 ρ1 remLen1 hmin1 hreach1
    simp only [Nat.zero_add] at hreach1
    obtain ⟨hcls1, hq1, _⟩ := hpre_res (A.q₁ lam) le_rfl cls1 q1 hreach1
    have hw_ch : A.chooseChallenge.width cls1.length q1 ≤ W_tot lam := by
      have := hw_ch_le lam cls1.length q1 hcls1 hq1; dsimp only [W_tot]; omega
    have hch_step_eq (remL1 : List (List Bool)) :
        (ProbOracleComp.runWith (qHandler (W_tot lam))
          (if cls1.length ≤ clsB lam ∧ q1 ≤ qB lam then do
            let chOut ← shiftProgram 0 (A.chooseChallenge.width cls1.length q1)
              (A.chooseChallenge.program (cls1, q1))
            let qc := A.chooseChallenge.outWidth cls1.length q1
            resetRange qc (W_tot lam - qc)
            if (unframe chOut).length = (unframe (dropFrame chOut)).length then do
              let msg := if b then unframe (dropFrame chOut) else unframe chOut
              let res ← encMsgProg lam msg (encList encBits remL1)
              let st2 ← OracleComp.iterate (A.q₂ lam) (simOracleStep lam)
                (encPair encBits encBits (res.1, dropFrame (dropFrame chOut)), (qc, res.2))
              if st2.1.length ≤ clsB lam ∧ st2.2.1 ≤ qB lam then
                shiftProgram 0 (A.finish.width st2.1.length st2.2.1)
                  (A.finish.program (st2.1, st2.2.1))
              else pure [false]
            else pure [false]
          else pure [false])
          (ρ1.toDevice (le_trans (A.chooseChallenge.inWidth_le cls1.length q1) hw_ch))).map
            Prod.fst =
        (A.chooseChallenge.eval cls1 ρ1).bind fun ⟨chOut, ρc⟩ =>
          (ProbOracleComp.runWith (qHandler (W_tot lam))
            (if (unframe chOut).length = (unframe (dropFrame chOut)).length then do
              let msg := if b then unframe (dropFrame chOut) else unframe chOut
              let res ← encMsgProg lam msg (encList encBits remL1)
              let st2 ← OracleComp.iterate (A.q₂ lam) (simOracleStep lam)
                (encPair encBits encBits (res.1, dropFrame (dropFrame chOut)),
                  (A.chooseChallenge.outWidth cls1.length q1, res.2))
              if st2.1.length ≤ clsB lam ∧ st2.2.1 ≤ qB lam then
                shiftProgram 0 (A.finish.width st2.1.length st2.2.1)
                  (A.finish.program (st2.1, st2.2.1))
              else pure [false]
            else pure [false])
            (ρc.toDevice (le_trans (A.chooseChallenge.outWidth_le cls1.length q1) hw_ch))).map
              Prod.fst := by
      rw [ite_eq_left ⟨hcls1, hq1⟩]
      exact runWith_channel_reset_bind A.chooseChallenge cls1 hw_ch _ ρ1
    simp_rw [hch_step_eq]
    rw [PMF.bind_comm]
    refine pmf_bind_congr_support _ _ _ fun ⟨chOut, ρc⟩ hch_mem => ?_
    by_cases heq_len : (unframe chOut).length = (unframe (dropFrame chOut)).length
    · simp only [heq_len, ↓reduceIte]
      have hm0_le : (unframe chOut).length ≤ pMsg.eval lam :=
        hch_res cls1 q1 hreach1 ρ1 chOut ρc hch_mem heq_len
      set msg := if b then unframe (dropFrame chOut) else unframe chOut
      have hmsg_le : msg.length ≤ pMsg.eval lam := by
        dsimp only [msg]; cases b <;> simp [← heq_len, hm0_le]
      have hqc_le_Wadv : A.chooseChallenge.outWidth cls1.length q1 ≤ W_adv lam :=
        le_trans (A.chooseChallenge.outWidth_le cls1.length q1)
          (hw_ch_le lam cls1.length q1 hcls1 hq1)
      have hrem1_split : remLen1 = msg.length + (remLen1 - msg.length) := by omega
      rw [hrem1_split]
      rw [hencMsg_eval lam (A.chooseChallenge.outWidth cls1.length q1) (remLen1 - msg.length)
        hqc_le_Wadv ρc msg hmsg_le μ (fun ct rem' => do
          let st2 ← OracleComp.iterate (A.q₂ lam) (simOracleStep lam)
            (encPair encBits encBits (ct, dropFrame (dropFrame chOut)),
              (A.chooseChallenge.outWidth cls1.length q1, rem'))
          if st2.1.length ≤ clsB lam ∧ st2.2.1 ≤ qB lam then
            shiftProgram 0 (A.finish.width st2.1.length st2.2.1) (A.finish.program (st2.1, st2.2.1))
          else pure [false])]
      refine pmf_bind_congr_support _ _ _ fun ctStar hctStar => ?_
      have hctStar_len : ctStar.length ≤ Lc lam := hencSim_len msg hmsg_le ctStar hctStar
      have hpost0 : IndCpaReachPost true A.q₁ A.queryStep A.chooseChallenge lam (Lc lam) 0 0
          (encPair encBits encBits (ctStar, dropFrame (dropFrame chOut)))
          (A.chooseChallenge.outWidth cls1.length q1) := by
        simpa using IndCpaReachPost.challenge (isCls := true) hreach1 hch_mem heq_len ctStar 0
          (by simpa using hctStar_len)
      refine hloop_sim (A.q₂ lam)
        (IndCpaReachPost true A.q₁ A.queryStep A.chooseChallenge lam (Lc lam) 0) hpost_bnd
        (A.q₂ lam) 0 0 (remLen1 - msg.length) (by omega) (by omega)
        (encPair encBits encBits (ctStar, dropFrame (dropFrame chOut))) ρc hpost0
        (fun cls2 _ ρ2 => A.finish.eval cls2 ρ2)
        (fun st2 =>
          if st2.1.length ≤ clsB lam ∧ st2.2.1 ≤ qB lam then
            shiftProgram 0 (A.finish.width st2.1.length st2.2.1) (A.finish.program (st2.1, st2.2.1))
          else pure [false]) ?_
      intro cls2 q2 ρ2 remLen2 _ hreach2
      simp only [Nat.zero_add] at hreach2
      obtain ⟨hcls2, hq2, _⟩ := hpost_res (A.q₂ lam) le_rfl cls2 q2 hreach2
      have hw_fin : A.finish.width cls2.length q2 ≤ W_tot lam := by
        have := hw_fin_le lam cls2.length q2 hcls2 hq2; dsimp only [W_tot]; omega
      have hq2_tot : q2 ≤ W_tot lam := le_trans (A.finish.inWidth_le cls2.length q2) hw_fin
      refine (pmf_bind_congr_support _ _ (fun _ => A.finish.eval cls2 ρ2) fun _ _ => ?_).trans
        (PMF.bind_const _ _)
      rw [ite_eq_left ⟨hcls2, hq2⟩]
      exact runWith_shiftProgram_zero_quantumInput A.finish cls2 hq2_tot hw_fin ρ2
    · simp only [heq_len, ↓reduceIte, ProbOracleComp.runWith_pure, pmf_map_pure]
      exact PMF.bind_const _ _
  rw [hmain_raw, PMF.map_bind]
  congr 1; funext st1
  rw [PMF.map_bind]
  congr 1; funext ⟨chOut, ρc⟩
  by_cases heq_len : (unframe chOut).length = (unframe (dropFrame chOut)).length
  · simp only [heq_len, ↓reduceIte, PMF.map_bind]
    congr 1; funext ctStar
    congr 1; funext st2
    exact (QuantumInputQPT.evalBit_eq A.finish st2.1 st2.2.2).symm
  · simp only [heq_len, ↓reduceIte, pmf_map_pure, List.headD_cons]

end Papers.arxiv_2506_19542
