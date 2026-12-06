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

public import Papers.arxiv_2506_19542.Complexity
public import Papers.arxiv_2506_19542.Obfuscation
public import Papers.arxiv_2506_19542.Primitives
import Papers.arxiv_2506_19542.ClassicalQPTLoop
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Negligible.Basic

/-!
# Non-Vacuity Witnesses and Formalization-Notes Counterexamples

This module provides unconditional, non-degenerate witnesses under standard Lean axioms verifying
that the paper's core definitions and standing structures (`ClassicalEncObf.IsCorrect`,
`QCCCPKEScheme.IsCorrect`, `QCCCSKEScheme.IsCorrect`, `QSKEIndCpaAdversary.HasPolyResource`,
`PromiseUP`) are inhabited on genuine intended-domain objects, together with compiling witnesses
supporting `## Formalization Notes` in `Papers/arxiv_2506_19542/README.md`:

* `swapCounterexamplePKE_literal_sk_indCpa` & `swapCounterexamplePKE_not_indCpa`: demonstrates
  that the clerical `sk`-for-`pk` typo in step 3 of the IND-CPA game of `def:QCCC_PKE`
  (`preliminaries.tex:133`) would render a plaintext-in-the-clear correct `QCCCPKEScheme`
  trivially "IND-CPA secure" (advantage `0`), whereas under the intended `Enc(pk, m_b)` game
  it is broken with advantage `1`.
* `boolCircuit_padDiO_size_gt`: demonstrates that Boyle–Chung–Pass hybrid circuits exceed the
  original circuit size (`|C| < 2|C| + 4n + 8`), motivating the padding wrapper `O.pad` in
  `lem_diO`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Quantum Cslib.Probability
open Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal

/-! ### Non-Vacuity Witness for `ClassicalEncObf.IsCorrect` (All Modes `X Y : Mode`) -/

private def witnessOpOfNat : ℕ → Boolean.Op
  | 0 => .const false
  | 1 => .const true
  | 2 => .not
  | 3 => .and
  | _ => .or

private theorem witnessOpOfNat_toNat (op : Boolean.Op) : witnessOpOfNat op.toNat = op := by
  cases op with
  | const b => cases b <;> rfl
  | _ => rfl

private theorem toNat_witnessOpOfNat (n : ℕ) : (witnessOpOfNat n).toNat = min n 4 := by
  rcases n with _ | _ | _ | _ | n <;> simp only [witnessOpOfNat, Boolean.Op.toNat] <;> omega

private def witnessDecOp : Decoder Boolean.encOp where
  decode w := witnessOpOfNat w.length
  decode_enc op := by
    simp only [Boolean.encOp, Function.Embedding.coeFn_mk, encUnary_apply, List.length_replicate,
      witnessOpOfNat_toNat]
  computable := by
    have hmin : ComputableInPolyTime (fun w : List Bool => min w.length 4) encBits encUnary :=
      ComputableInPolyTime.unary_min.comp
        (ComputableInPolyTime.length_bits.prod (.const 4))
    exact (hmin.of_enc_eq (encD := Boolean.encOp)
      (g := fun w : List Bool => witnessOpOfNat w.length) fun w => by
        simp only [Boolean.encOp, Function.Embedding.coeFn_mk, toNat_witnessOpOfNat]).exists_degree

private def witnessDecCode : Decoder (Circuit.encCode Boolean.encOp) :=
  Decoder.pair (Decoder.list (Decoder.pair witnessDecOp (Decoder.list Decoder.nat)))
    (Decoder.list Decoder.nat)

/-- Transparent circuit-code evaluator inhabiting `ClassicalEncObf X Y` for every mode pair
`(X, Y) ∈ {Q, C}^2`: `obf` emits `Circuit.encCode Boolean.encOp C.2.code`, and `eval` decodes and
evaluates the circuit deterministically in polynomial time. -/
def identityClassicalObf (X Y : Mode) : ClassicalEncObf X Y where
  obfWidth _ _ _ := 0
  obfProgram p := pure (Circuit.encCode Boolean.encOp p.2.2.code)
  polyTime_obfWidth := ComputableInPolyTime.const 0
  obfOraclePPT := by
    have hcode := (ComputableInPolyTime.snd encUnary (Circuit.encCode Boolean.encOp)).comp
      ((Boolean.computableInPolyTime_arity_code 1).comp
        (ComputableInPolyTime.snd encUnary (Boolean.encCircuit 1)))
    exact (ComputableInPolyTime.encoding_comp hcode).isOraclePPTOn
  eval := ClassicalQPT.ofPolyTime
    (fun raw => evalCircuitOutputs (witnessDecCode.decode (unframe raw)) (dropFrame raw))
    (computableInPolyTime_evalCircuitOutputs
      (witnessDecCode.computableInPolyTime.comp ComputableInPolyTime.unframe)
      ComputableInPolyTime.dropFrame)
  obfPPT _ := by
    have hcode := (ComputableInPolyTime.snd encUnary (Circuit.encCode Boolean.encOp)).comp
      ((Boolean.computableInPolyTime_arity_code 1).comp
        (ComputableInPolyTime.snd encUnary (Boolean.encCircuit 1)))
    refine ⟨fun p => pure (Circuit.encCode Boolean.encOp p.2.2.code),
      (ComputableInPolyTime.encoding_comp hcode).isPPTOn, fun lam C => ?_⟩
    simp [ProbOracleComp.runWith_pure, ProbComp.eval_pure]
  evalPPT _ := by
    have hf : ComputableInPolyTime
        (fun p : List Bool × List Bool => evalCircuitOutputs (witnessDecCode.decode p.1) p.2)
        (encPair encBits encBits) encBits :=
      computableInPolyTime_evalCircuitOutputs
        (witnessDecCode.computableInPolyTime.comp (ComputableInPolyTime.fst encBits encBits))
        (ComputableInPolyTime.snd encBits encBits)
    refine ⟨fun p => pure (evalCircuitOutputs (witnessDecCode.decode p.1) p.2), hf.isPPTOn,
      fun obfC x => ?_⟩
    rw [ClassicalQPT.eval_ofPolyTime, unframe_encPair_encBits, dropFrame_encPair_encBits,
      ProbComp.eval_pure]

/-- Non-vacuity witness: `identityClassicalObf X Y` satisfies exact all-inputs correctness
(`ClassicalEncObf.IsCorrect`) for every `(X, Y) ∈ {Q, C}^2`. -/
theorem identityClassicalObf_isCorrect (X Y : Mode) :
    (identityClassicalObf X Y).IsCorrect := by
  intro n C _ _ p
  refine ⟨0, fun lam _ => ?_⟩
  have hobf : (identityClassicalObf X Y).obfEval lam ⟨n lam, C lam⟩ =
      PMF.pure (Circuit.encCode Boolean.encOp (C lam).code) := by
    rw [ClassicalEncObf.obfEval_eq]
    dsimp only [identityClassicalObf]
    simp [ProbOracleComp.runWith_pure]
  have heval (x : BitString (n lam)) :
      (identityClassicalObf X Y).evalBit (Circuit.encCode Boolean.encOp (C lam).code)
        (List.ofFn x) = PMF.pure ((C lam).eval Boolean.interpretation x 0) := by
    rw [ClassicalEncObf.evalBit_eq, ClassicalQPT.evalBit_eq]
    dsimp only [identityClassicalObf]
    rw [ClassicalQPT.eval_ofPolyTime, unframe_encPair_encBits, dropFrame_encPair_encBits,
      witnessDecCode.decode_enc, evalCircuitOutputs_code, pmf_map_pure]
    simp
  rw [hobf, PMF.toOuterMeasure_apply, tsum_eq_single (Circuit.encCode Boolean.encOp (C lam).code)]
  · have hmem : Circuit.encCode Boolean.encOp (C lam).code ∈
        { obfC | ∀ x : BitString (n lam),
          1 - 1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
            ((identityClassicalObf X Y).evalBit obfC (List.ofFn x)
              ((C lam).eval Boolean.interpretation x 0)).toReal } := by
      intro x
      rw [heval x, PMF.pure_apply_self, ENNReal.toReal_one]
      have hpos : (0 : ℝ) ≤ 1 / (((p.eval lam : ℕ) : ℝ) + 1) := by positivity
      linarith
    simp only [Set.indicator_of_mem hmem, PMF.pure_apply_self, ENNReal.toReal_one]
    have hpos : (0 : ℝ) ≤ 1 / (((p.eval lam : ℕ) : ℝ) + 1) := by positivity
    linarith
  · intro w hw
    rw [Set.indicator_apply]
    split_ifs
    · rw [PMF.pure_apply, ite_eq_right hw]
    · rfl

/-- The identically zero function is negligible. -/
private theorem negligible_const_zero : Negligible (fun _ : ℕ => (0 : ℝ≥0)) := by
  rw [negligible_iff_coe]
  intro deg
  simp only [NNReal.coe_zero, mul_zero]
  exact tendsto_const_nhds

/-! ### Formalization-Notes Counterexample for `def:QCCC_PKE` (`preliminaries.tex:133`) -/

/-- A 100%-correct `QCCCPKEScheme` whose public key is `[false]` and secret key is `[true]`, where
`Enc(key, m)` outputs `m` in the clear if `key.headD false = false` and `[]` if
`key.headD false = true`, and `Dec(sk, ct) = ct`. -/
def swapCounterexamplePKE : QCCCPKEScheme where
  gen := ClassicalQPT.ofPolyTime
    (fun _ => encPair encBits encBits ([false], [true]))
    (ComputableInPolyTime.const (encOut := encBits) (encPair encBits encBits ([false], [true])))
  enc := ClassicalQPT.ofPolyTime
    (fun raw => if (unframe raw).headD false then [] else dropFrame raw)
    (((ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
        ComputableInPolyTime.unframe).ite
      (ComputableInPolyTime.const (encOut := encBits) [])
      ComputableInPolyTime.dropFrame)
  dec := ClassicalQPT.ofPolyTime
    (fun raw => dropFrame raw)
    ComputableInPolyTime.dropFrame

/-- Non-vacuity witness: `swapCounterexamplePKE` satisfies exact probability-1 correctness under
`def:QCCC_PKE` (`preliminaries.tex:120-127`). -/
theorem swapCounterexamplePKE_isCorrect : swapCounterexamplePKE.IsCorrect := by
  intro msg _
  refine negligible_const_zero.congr fun lam => ?_
  dsimp only [swapCounterexamplePKE]
  rw [ClassicalQPT.eval_ofPolyTime, PMF.pure_bind, unframe_encPair_encBits,
    dropFrame_encPair_encBits, ClassicalQPT.eval_ofPolyTime, unframe_encPair_encBits,
    dropFrame_encPair_encBits]
  simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind,
    ClassicalQPT.eval_ofPolyTime, dropFrame_encPair_encBits, pmf_map_pure, ne_eq,
    not_true_eq_false, decide_false, PMF.pure_apply, Bool.true_eq_false, ENNReal.toNNReal_zero]

/-- Under the literal `sk`-for-`pk` formula `Enc(sk, m_b)` written in step 3 of `def:QCCC_PKE`
(`preliminaries.tex:133`), `swapCounterexamplePKE` gives EVERY quantum-stateful adversary
distinguishing advantage identically `0` (trivially negligible). -/
theorem swapCounterexamplePKE_literal_sk_indCpa (A : PKEIndCpaAdversary) :
    let literalSkGame (lam : ℕ) (b : Bool) : PMF Bool :=
      (swapCounterexamplePKE.gen.eval (encUnary lam)).bind fun pksk =>
        let pk := unframe pksk
        let sk := dropFrame pksk
        (A.chooseChallenge.eval (encPair encUnary encBits (lam, pk)) (QuantumState.zero 0)).bind
          fun ⟨chOut, ρc⟩ =>
            let m₀ := unframe chOut
            let rest := dropFrame chOut
            let m₁ := unframe rest
            let cls' := dropFrame rest
            if m₀.length = m₁.length then
              (swapCounterexamplePKE.enc.eval
                (encPair encBits encBits (sk, if b then m₁ else m₀))).bind fun ctStar =>
                  A.finish.evalBit (encPair encBits encBits (ctStar, cls')) ρc
            else PMF.pure false
    Negligible fun lam =>
      Real.toNNReal
        |(literalSkGame lam true true).toReal - (literalSkGame lam false true).toReal| := by
  intro literalSkGame
  refine negligible_const_zero.congr fun lam => ?_
  have heq : literalSkGame lam true = literalSkGame lam false := by
    dsimp only [literalSkGame, swapCounterexamplePKE]
    simp only [ClassicalQPT.eval_ofPolyTime, PMF.pure_bind, unframe_encPair_encBits,
      dropFrame_encPair_encBits, List.headD_cons, ↓reduceIte]
  rw [heq, sub_self, abs_zero, Real.toNNReal_zero]

/-- Under the intended `Enc(pk, m_b)` IND-CPA definition (`QCCCPKEScheme.IsIndCpaSecure`),
`swapCounterexamplePKE` is completely broken with advantage `1` by a 0-qubit adversary choosing
`m₀ = [false]` and `m₁ = [true]`. -/
theorem swapCounterexamplePKE_not_indCpa : ¬ swapCounterexamplePKE.IsIndCpaSecure := by
  intro hsec
  let A : PKEIndCpaAdversary :=
    { chooseChallenge :=
        { width := fun _ q => q
          outWidth := fun _ q => q
          program := fun _ => pure (encPair encBits (encPair encBits encBits)
            ([false], ([true], [])))
          polyTime_width := ComputableInPolyTime.snd encUnary encUnary
          polyTime_outWidth := ComputableInPolyTime.snd encUnary encUnary
          inWidth_le := fun _ _ => le_rfl
          outWidth_le := fun _ _ => le_rfl
          oraclePPT := (ComputableInPolyTime.const (encIn := encPair encBits encUnary)
            (encOut := encBits)
            (encPair encBits (encPair encBits encBits) ([false], ([true], [])))).isOraclePPTOn }
      finish :=
        { width := fun _ q => q
          program := fun p => pure [((unframe p.1).headD false)]
          polyTime_width := ComputableInPolyTime.snd encUnary encUnary
          inWidth_le := fun _ _ => le_rfl
          oraclePPT := by
            have hbit := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits)
              false).comp (ComputableInPolyTime.unframe.comp
                (ComputableInPolyTime.fst encBits encUnary))
            exact (ComputableInPolyTime.encoding_comp hbit).isOraclePPTOn } }
  have hneg := hsec A
  have hone : ∀ lam : ℕ,
      Real.toNNReal
        |(swapCounterexamplePKE.indCpaGame A lam true true).toReal -
          (swapCounterexamplePKE.indCpaGame A lam false true).toReal| = 1 := fun lam => by
    have hgame (b : Bool) : swapCounterexamplePKE.indCpaGame A lam b = PMF.pure b := by
      dsimp only [QCCCPKEScheme.indCpaGame_eq, swapCounterexamplePKE, A]
      rw [ClassicalQPT.eval_ofPolyTime, PMF.pure_bind, unframe_encPair_encBits,
        QuantumChannelQPT.eval_eq, ProbOracleComp.runWith_pure, pmf_map_pure, PMF.pure_bind]
      simp only [unframe_encPair_encBits, dropFrame_encPair_encBits, List.length_singleton,
        ↓reduceIte, ClassicalQPT.eval_ofPolyTime, List.headD_cons, Bool.false_eq_true,
        PMF.pure_bind, QuantumInputQPT.evalBit_eq, QuantumInputQPT.eval_eq,
        ProbOracleComp.runWith_pure, pmf_map_pure]
      cases b <;> rfl
    rw [hgame true, hgame false, PMF.pure_apply_self, PMF.pure_apply]
    simp
  have hconst : Negligible (fun _ : ℕ => (1 : ℝ≥0)) := hneg.congr hone
  exact not_negligible_const one_ne_zero hconst

/-! ### Additional Non-Vacuity Witnesses (`QCCCSKEScheme`, `QSKEIndCpaAdversary`, `PromiseUP`) -/

/-- Non-vacuity witness: a concrete bit-complement `QCCCSKEScheme` satisfying exact probability-1
correctness (`QCCCSKEScheme.IsCorrect`). -/
theorem exists_correct_qcccSkeScheme : ∃ S : QCCCSKEScheme, S.IsCorrect := by
  have hnot_map : ComputableInPolyTime (fun raw : List Bool => (dropFrame raw).map Bool.not)
      encBits encBits :=
    ComputableInPolyTime.listToBits.comp
      ((ComputableInPolyTime.map (encA := encBool) (encB := encBool)
        ComputableInPolyTime.bool_not).comp
        (ComputableInPolyTime.bitsToList.comp ComputableInPolyTime.dropFrame))
  let S : QCCCSKEScheme :=
    { gen := ClassicalQPT.ofPolyTime (fun x => x) (ComputableInPolyTime.id' (encIn := encBits))
      enc := ClassicalQPT.ofPolyTime (fun raw => (dropFrame raw).map Bool.not) hnot_map
      dec := ClassicalQPT.ofPolyTime (fun raw => (dropFrame raw).map Bool.not) hnot_map }
  refine ⟨S, fun msg _ => negligible_const_zero.congr fun lam => ?_⟩
  dsimp only [S]
  simp [ClassicalQPT.eval_ofPolyTime, List.map_map,
    show Bool.not ∘ Bool.not = id from funext fun b => by cases b <;> rfl]

/-- Non-vacuity witness: `QSKEIndCpaAdversary.HasPolyResource` is jointly inhabited for both
classical (`classicalCt = true`) and quantum (`classicalCt = false`) ciphertexts with positive
query counts `q₁ = q₂ = 1`. -/
theorem exists_qskeIndCpaAdversary_hasPolyResource :
    ∃ A : QSKEIndCpaAdversary, A.HasPolyResource true ∧ A.HasPolyResource false := by
  let noopCh : QuantumChannelQPT :=
    { width := fun _ q => q
      outWidth := fun _ q => q
      program := fun _ => pure []
      polyTime_width := ComputableInPolyTime.snd encUnary encUnary
      polyTime_outWidth := ComputableInPolyTime.snd encUnary encUnary
      inWidth_le := fun _ _ => le_rfl
      outWidth_le := fun _ _ => le_rfl
      oraclePPT := (ComputableInPolyTime.const (encIn := encPair encBits encUnary)
        (encOut := encBits) []).isOraclePPTOn }
  have hnoop_out (cls : List Bool) (q : ℕ) (ρ : QuantumState q) (out : List Bool)
      (ρ' : QuantumState (noopCh.outWidth cls.length q))
      (h : (out, ρ') ∈ (noopCh.eval cls ρ).support) : out = [] := by
    rw [QuantumChannelQPT.eval_eq] at h
    dsimp only [noopCh] at h
    rw [ProbOracleComp.runWith_pure, pmf_map_pure, PMF.mem_support_pure_iff] at h
    exact (Prod.mk.inj h).1
  let A : QSKEIndCpaAdversary :=
    { q₁ := fun _ => 1
      q₂ := fun _ => 1
      polyTime_q₁ := ComputableInPolyTime.const 1
      polyTime_q₂ := ComputableInPolyTime.const 1
      queryStep := noopCh
      chooseChallenge := noopCh
      finish :=
        { width := fun _ q => q
          program := fun _ => pure [false]
          polyTime_width := ComputableInPolyTime.snd encUnary encUnary
          inWidth_le := fun _ _ => le_rfl
          oraclePPT := (ComputableInPolyTime.const (encIn := encPair encBits encUnary)
            (encOut := encBits) [false]).isOraclePPTOn } }
  have hboth (isCls : Bool) : A.HasPolyResource isCls := by
    refine ⟨Polynomial.C 0, Polynomial.C 2 * Polynomial.X + Polynomial.C 2,
      Polynomial.C 3 * Polynomial.X + Polynomial.C 3, fun lam Lc Wq => ?_⟩
    have hpre : ∀ t ≤ 1, ∀ cls q,
        IndCpaReachPre isCls noopCh lam Lc Wq t cls q →
          cls.length ≤ 2 * (lam + Lc + Wq) + 2 ∧ q ≤ (if isCls then 0 else t * Wq) := by
      intro t ht cls q hr
      cases hr with
      | zero =>
        simp [encUnary_apply]
        omega
      | step hprev hstep ct wct hct =>
        have hout := hnoop_out _ _ _ _ _ hstep
        subst hout
        cases hprev with
        | zero =>
          cases isCls <;> simp only [↓reduceIte, Bool.false_eq_true, noopCh] at hct ⊢
          · simp [dropFrame]; omega
          · simp [dropFrame, encBits_apply]; omega
        | step => omega
    have hpost : ∀ t ≤ 1, ∀ cls q,
        IndCpaReachPost isCls (fun _ => 1) noopCh noopCh lam Lc Wq t cls q →
          cls.length ≤ 2 * (lam + Lc + Wq) + 2 ∧
            q ≤ (if isCls then 0 else (t + 2) * Wq) := by
      intro t ht cls q hr
      cases hr with
      | challenge hpre1 hch _ ct wct hct =>
        have hout := hnoop_out _ _ _ _ _ hch
        subst hout
        have hp := hpre 1 le_rfl _ _ hpre1
        cases isCls <;> simp only [↓reduceIte, Bool.false_eq_true, noopCh] at hct hp ⊢
        · simp [dropFrame]; omega
        · simp [dropFrame, encBits_apply]; omega
      | step hprev hstep ct wct hct =>
        have hout := hnoop_out _ _ _ _ _ hstep
        subst hout
        cases hprev with
        | challenge hpre1 hch _ ct0 wct0 hct0 =>
          have hout0 := hnoop_out _ _ _ _ _ hch
          subst hout0
          have hp := hpre 1 le_rfl _ _ hpre1
          cases isCls <;> simp only [↓reduceIte, Bool.false_eq_true, noopCh] at hct hct0 hp ⊢
          · simp [dropFrame]; omega
          · simp [dropFrame, encBits_apply]; omega
        | step => omega
    refine ⟨fun t ht cls q hr => ?_, fun cls q _ ρ chOut ρc hch _ => ?_, fun t ht cls q hr => ?_⟩
    · obtain ⟨h1, h2⟩ := hpre t ht cls q hr
      refine ⟨by simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X] using h1,
        ?_, fun _ ρ out ρ' hs => ?_⟩
      · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        dsimp only [A] at ht
        cases isCls <;> simp only [↓reduceIte, Bool.false_eq_true] at h2
        · nlinarith
        · omega
      · rw [hnoop_out _ _ _ _ _ hs]; simp [unframe]
    · rw [hnoop_out _ _ _ _ _ hch]; simp [unframe]
    · obtain ⟨h1, h2⟩ := hpost t ht cls q hr
      refine ⟨by simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X] using h1,
        ?_, fun _ ρ out ρ' hs => ?_⟩
      · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        dsimp only [A] at ht
        cases isCls <;> simp only [↓reduceIte, Bool.false_eq_true] at h2
        · nlinarith
        · omega
      · rw [hnoop_out _ _ _ _ _ hs]; simp [unframe]
  exact ⟨A, hboth true, hboth false⟩

/-- Non-vacuity witness: `{ x : List Bool | x.headD false = true }` is a non-trivial language
(`∅ ≠ L ≠ Set.univ`) whose promise problem belongs to `PromiseUP`. -/
theorem exists_nontrivial_promiseUP :
    ∃ L : Set (List Bool), ([true] ∈ L ∧ [false] ∉ L) ∧ PromiseProblem.ofSet L ∈ PromiseUP := by
  let L : Set (List Bool) := { x | x.headD false = true }
  refine ⟨L, ⟨rfl, by simp [L]⟩, Polynomial.C 0,
    fun p => p.1.headD false,
    (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
      (ComputableInPolyTime.fst encBits encBits),
    fun x hx => ⟨fun i => absurd i.isLt (by simp), hx,
      fun w _ => funext fun i => absurd i.isLt (by simp)⟩,
    fun x hx w => by
      have h : x.headD false ≠ true := hx
      cases hb : x.headD false <;> simp_all⟩

/-- Formalization-Notes witness for `lem_diO`: every Boolean circuit `C` has strictly smaller size
than its Boyle–Chung–Pass padded circuit `C.padDiO` (`|C| < 2|C| + 4n + 8`), explaining why
exact-size iO (`|C₀| = |C₁|`) yields single-point diO via `O.pad`. -/
theorem boolCircuit_padDiO_size_gt (C : BoolCircuit) : C.2.size < C.padDiO.2.size := by
  rw [C.size_padDiO]
  omega

end Papers.arxiv_2506_19542
