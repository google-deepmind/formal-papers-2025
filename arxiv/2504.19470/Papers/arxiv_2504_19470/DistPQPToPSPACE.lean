module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avantika Agarwal, Srijita Kundu,
   "Non-Standard Oracles for Bounded-Error Complexity Classes", arXiv:2504.19470,
   https://arxiv.org/abs/2504.19470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19470.Defs
public import Papers.arxiv_2504_19470.DistDefs

import CslibFrontier.Computability.Complexity.Classes.BQP.Counting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.PolyTime
import Papers.arxiv_2504_19470.ClassicalPathMachine
import Papers.arxiv_2504_19470.OraclePathSum

/-!
# Classical and Distributional `PQP ⊆ PSPACE` (Lemma 5.1)

This module proves Lemma 5.1 of Agarwal and Kundu,
*Non-Standard Oracles for Bounded-Error Complexity Classes* (`arXiv:2504.19470`), in all three
forms: classical oracles, per-draw distributional oracles, and averaged distributional oracles.

## Main results

* `Papers.arxiv_2504_19470.PromisePQPWithOracle_classical_subset_PromisePSPACEWithOracle`
* `PromisePQPPerDrawWithDistOracle_subset_PromisePSPACEPerDrawWithDistOracle`
* `Papers.arxiv_2504_19470.PromisePQPWithDistOracle_subset_PromisePSPACEWithDistOracle`
-/

public section

namespace Papers.arxiv_2504_19470

open Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM Finset

/-! ### Lemma 5.1 (Part 1 & Part 2): Classical and Per-Draw Distributional `PQP ⊆ PSPACE` -/

/-- Monotonicity of `(pos, neg)` along `execPathEval`. -/
private theorem execPathEval_mono (O : ClassicalOracle) (rgs : List RealOracleGateCode)
    (initReg : List Bool) (h : ℕ) (t : ℕ) :
    ∀ (st : PathEvalState) (pF nF : ℕ),
      execPathEval O rgs initReg h t st = Sum.inr (pF, nF) →
      st.2.2.2.2.1 ≤ pF ∧ st.2.2.2.2.2 ≤ nF := by
  induction t with
  | zero => intro _ _ _ hc; simp [execPathEval_zero] at hc
  | succ t ih =>
    intro st pF nF hrun
    simp only [execPathEval_succ] at hrun
    by_cases hlt : st.2.1.2 < rgs.length
    · simp only [pathEvalStep_eq, hlt, ↓reduceIte] at hrun
      cases hget : rgs.getD st.2.1.2 (.gate (false, 0, [])) with
      | gate gc =>
        rw [hget] at hrun; dsimp only at hrun
        have h' := ih _ pF nF hrun; exact h'
      | oracle ctrl targets =>
        rw [hget] at hrun; dsimp only at hrun
        by_cases hact : (ctrl.elim true fun c => st.2.2.1.1.getD c false) = true
        · rw [ite_eq_left hact] at hrun
          dsimp only at hrun
          split_ifs at hrun <;> (have h' := ih _ pF nF hrun; exact h')
        · rw [ite_eq_right hact] at hrun
          dsimp only at hrun
          have h' := ih _ pF nF hrun; exact h'
    · simp only [pathEvalStep_eq, hlt, ↓reduceIte] at hrun
      by_cases hph : (!st.2.1.1) = true
      · rw [ite_eq_left hph] at hrun
        dsimp only at hrun
        have h' := ih _ pF nF hrun; exact h'
      · rw [ite_eq_right hph] at hrun
        by_cases h2 : st.1.2 + 1 < 2 ^ h
        · rw [ite_eq_left h2] at hrun
          dsimp only at hrun
          have := ih _ pF nF hrun
          dsimp only at this; split_ifs at this <;> omega
        · rw [ite_eq_right h2] at hrun
          by_cases h1 : st.1.1 + 1 < 2 ^ h
          · rw [ite_eq_left h1] at hrun
            dsimp only at hrun
            have := ih _ pF nF hrun
            dsimp only at this; split_ifs at this <;> omega
          · rw [ite_eq_right h1] at hrun
            dsimp only at hrun
            obtain ⟨rfl, rfl⟩ := Sum.inr.inj hrun
            split_ifs <;> omega

/-- Build a single classical polynomial-space oracle machine deciding `V.acceptProb (O) x > 1/2`
for any uniform quantum oracle circuit family `V` and every classical oracle `O`. -/
private theorem exists_pspace_machine_of_pqp_circuit (V : UniformUnitaryOracleCircuitFamily) :
    ∃ M : OracleSpaceMachine, ∀ (O : ClassicalOracle) (x : List Bool),
      M.run O x = some (decide ((1 : ℝ) / 2 < V.acceptProb (classicalPhaseOracle O) x)) := by
  let rgs (n : ℕ) : List RealOracleGateCode := realifyOracleCodes (V.width n) (V.gates n)
  let h (n : ℕ) : ℕ := realOracleHadamardCount (rgs n)
  let initReg (x : List Bool) : List Bool := List.ofFn (inputState (V.width x.length + 1) x)
  let maxPosBits (n : ℕ) : ℕ := 2 * h n + 2
  let space (n : ℕ) : ℕ :=
    pathEvalSpaceBound (V.width n + 1) (rgs n).length (h n) (maxPosBits n) +
      2 * h n + (rgs n).length + 4
  have hrgs_pt : ComputableInPolyTime rgs encUnary (encList RealOracleGateCode.enc) :=
    computableInPolyTime_realifyOracleCodes
      V.computableInPolyTime_width V.computableInPolyTime_gates
  have hh_pt : ComputableInPolyTime h encUnary encUnary :=
    computableInPolyTime_realOracleHadamardCount hrgs_pt
  have hlen_rgs_pt : ComputableInPolyTime (fun n => (rgs n).length) encUnary encUnary := by
    fun_prop
  have hspace_pt : ComputableInPolyTime space encUnary encUnary := by
    have hw := V.computableInPolyTime_width
    have hadd {f g : ℕ → ℕ} (hf : ComputableInPolyTime f encUnary encUnary)
        (hg : ComputableInPolyTime g encUnary encUnary) :
        ComputableInPolyTime (fun n => f n + g n) encUnary encUnary :=
      ComputableInPolyTime.unary_add.comp (hf.prod hg)
    have hmul {f g : ℕ → ℕ} (hf : ComputableInPolyTime f encUnary encUnary)
        (hg : ComputableInPolyTime g encUnary encUnary) :
        ComputableInPolyTime (fun n => f n * g n) encUnary encUnary :=
      ComputableInPolyTime.unary_mul.comp (hf.prod hg)
    have hc (k : ℕ) : ComputableInPolyTime (fun _ : ℕ => k) encUnary encUnary :=
      ComputableInPolyTime.const k
    have h2h := hmul (hc 2) hh_pt
    have hmp := hadd h2h (hc 2)
    have hpe : ComputableInPolyTime
        (fun n => pathEvalSpaceBound (V.width n + 1) (rgs n).length (h n) (maxPosBits n))
        encUnary encUnary := by
      simp only [pathEvalSpaceBound_eq]
      exact hadd (hmul (hc 64) (hadd (hadd (hadd (hadd (hadd hw (hc 1)) hlen_rgs_pt) hh_pt)
        hmp) (hc 8))) (hc 0) |>.of_enc_eq fun _ => by simp [maxPosBits, add_assoc]
    exact hadd (hadd (hadd hpe h2h) hlen_rgs_pt) (hc 4)
  have hpolySpace : ∃ p : Polynomial ℕ, ∀ n, space n ≤ p.eval n := by
    obtain ⟨c1, d1, h1⟩ := V.exists_width_polyBound
    obtain ⟨c2, d2, h2⟩ := V.exists_gateCount_polyBound
    let d := max d1 d2
    let C := 64 * (c1 + 16 * c2 + 12) + 16 * c2 + 10
    obtain ⟨p, hp⟩ := poly_bound_of_c_d C d
    refine ⟨p, fun n => (le_trans ?_ (hp n))⟩
    have hw : V.width n ≤ c1 * (n + 1) ^ d :=
      (h1 n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    have hg : (rgs n).length ≤ 4 * c2 * (n + 1) ^ d := by
      have hlen := length_realifyOracleCodes_le (V.width n) (V.gates n)
      have h2' : (V.gates n).length ≤ c2 * (n + 1) ^ d :=
        (h2 n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
      nlinarith
    have hh_le : h n ≤ (rgs n).length := realOracleHadamardCount_le_length (rgs n)
    have hpow1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (by omega)
    simp only [space, pathEvalSpaceBound_eq, maxPosBits, C]
    nlinarith
  let initSt (x : List Bool) : PathEvalState := initPathEvalState (initReg x) (h x.length) 0 0
  have hinitReg_pt : ComputableInPolyTime initReg encBits encBits :=
    computableInPolyTime_inputBits
      (ComputableInPolyTime.unary_add.comp
        ((V.computableInPolyTime_width.comp ComputableInPolyTime.length_bits).prod
          (ComputableInPolyTime.const 1)))
      ComputableInPolyTime.id'
  have hinit_pt : ComputableInPolyTime initSt encBits encPathEvalState := by
    have hhx : ComputableInPolyTime (fun x : List Bool => h x.length) encBits encUnary :=
      hh_pt.comp ComputableInPolyTime.length_bits
    have hbits0 := computableInPolyTime_bitsOfNat.comp
      (hhx.prod (ComputableInPolyTime.const 0))
    exact (ComputableInPolyTime.const (0, 0)).prod
      ((ComputableInPolyTime.const (false, 0)).prod
        ((hinitReg_pt.prod (hbits0.prod (ComputableInPolyTime.const false))).prod
          ((ComputableInPolyTime.const ([], false)).prod (ComputableInPolyTime.const (0, 0)))))
  have hinit_len : ∀ x, (encPathEvalState (initSt x)).length ≤ space x.length := fun x => by
    have hle := length_encPathEvalState_le (st := initSt x)
      (regLen := V.width x.length + 1) (gsLen := (rgs x.length).length)
      (h := h x.length) (maxPosBits := maxPosBits x.length)
      (by positivity) (by positivity) (Nat.zero_le _)
      (by simp [initSt, initPathEvalState_eq, initReg])
      (by simp [initSt, initPathEvalState_eq, length_bitsOfNat])
      (by simp [initSt, initPathEvalState_eq])
      (by simp [initSt, initPathEvalState_eq])
      (by simp [initSt, initPathEvalState_eq])
    dsimp only [space]; omega
  let rawStep (p : List Bool × PathEvalState) : StructuredAction PathEvalState :=
    match pathEvalStep (rgs p.1.length) (initReg p.1) (h p.1.length) p.2 with
    | .cont st' => .next st'
    | .query q s0 s1 => .query q s0 s1
    | .done pos neg => .halt (decide (2 ^ h p.1.length + 2 * neg < 2 * pos))
  have hstep_pt : ComputableInPolyTime (fun p => (rawStep p).toRaw encPathEvalState)
      (encPair encBits encPathEvalState) encOracleSpaceAction := by
    have h1 := ComputableInPolyTime.fst encBits encPathEvalState
    have h2 := ComputableInPolyTime.snd encBits encPathEvalState
    have hres : ComputableInPolyTime
        (fun p : List Bool × PathEvalState =>
          pathEvalStep (rgs p.1.length) (initReg p.1) (h p.1.length) p.2)
        (encPair encBits encPathEvalState) encPathStepResult :=
      computableInPolyTime_pathEvalStep.comp
        ((((hrgs_pt.comp (ComputableInPolyTime.length_bits.comp h1)).prod
            (hinitReg_pt.comp h1)).prod
          (hh_pt.comp (ComputableInPolyTime.length_bits.comp h1))).prod h2)
    have hconv_st : ComputableInPolyTime (fun s : PathEvalState => encPathEvalState s)
        encPathEvalState encBits :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have hcont := computableInPolyTime_oracleSpaceAction_next
      (hconv_st.comp (ComputableInPolyTime.snd encUnary encPathEvalState))
    let encQ := encPair encBits (encPair encPathEvalState encPathEvalState)
    have hqry := computableInPolyTime_oracleSpaceAction_query
      (ComputableInPolyTime.snd encUnary encQ).fst'
      (hconv_st.comp (ComputableInPolyTime.snd encUnary encQ).snd'.fst')
      (hconv_st.comp (ComputableInPolyTime.snd encUnary encQ).snd'.snd')
    have hdone : ComputableInPolyTime
        (fun p : ℕ × (ℕ × ℕ) =>
          OracleSpaceAction.halt (decide (2 ^ p.1 + 2 * p.2.2 < 2 * p.2.1)))
        (encPair encUnary (encPair encNat encNat)) encOracleSpaceAction := by
      have hpow : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => 2 ^ p.1)
          (encPair encUnary (encPair encNat encNat)) encNat :=
        ComputableInPolyTime.binary_two_pow.comp (ComputableInPolyTime.fst _ _)
      have h2n := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.snd encUnary (encPair encNat encNat)).snd'
      have h2p := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.snd encUnary (encPair encNat encNat)).fst'
      exact computableInPolyTime_oracleSpaceAction_halt
        (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.binary_add' hpow h2n) h2p)
    have hright := ComputableInPolyTime.sumElimSnd (ea := encQ) (eb := encPair encNat encNat)
      (eg := encUnary) (ed := encOracleSpaceAction)
      (left := fun _ q => OracleSpaceAction.query q.1 (encPathEvalState q.2.1)
        (encPathEvalState q.2.2))
      (right := fun hh pn => OracleSpaceAction.halt (decide (2 ^ hh + 2 * pn.2 < 2 * pn.1)))
      hqry hdone
    have hall := ComputableInPolyTime.sumElimSnd (ea := encPathEvalState)
      (eb := encSum encQ (encPair encNat encNat)) (eg := encUnary) (ed := encOracleSpaceAction)
      (left := fun _ st => OracleSpaceAction.next (encPathEvalState st))
      (right := fun hh s => s.elim
        (fun q => OracleSpaceAction.query q.1 (encPathEvalState q.2.1) (encPathEvalState q.2.2))
        (fun pn => OracleSpaceAction.halt (decide (2 ^ hh + 2 * pn.2 < 2 * pn.1))))
      hcont hright
    have hpair_in : ComputableInPolyTime
        (fun p : List Bool × PathEvalState =>
          (h p.1.length,
            match pathEvalStep (rgs p.1.length) (initReg p.1) (h p.1.length) p.2 with
            | .cont st' => Sum.inl st'
            | .query q s0 s1 => Sum.inr (Sum.inl (q, s0, s1))
            | .done pos neg => Sum.inr (Sum.inr (pos, neg))))
        (encPair encBits encPathEvalState)
        (encPair encUnary (encSum encPathEvalState (encSum encQ (encPair encNat encNat)))) :=
      (hh_pt.comp (ComputableInPolyTime.length_bits.comp h1)).prod
        (hres.of_enc_eq fun p => by
          cases pathEvalStep (rgs p.1.length) (initReg p.1) (h p.1.length) p.2 <;>
            simp [
              encOfEquiv_apply, encQ])
    refine (hall.comp hpair_in).of_enc_eq fun p => ?_
    dsimp only [Function.comp_def, rawStep]
    cases pathEvalStep (rgs p.1.length) (initReg p.1) (h p.1.length) p.2 <;> rfl
  let M := mkStructuredOracleSpaceMachine encPathEvalState decPathEvalState space hspace_pt
    hpolySpace initSt hinit_pt hinit_len rawStep hstep_pt
  refine ⟨M, fun O x => ?_⟩
  let n := x.length
  have hq_b : ∀ g ∈ rgs n, match g with
      | .oracle _ targets => targets.length ≤ V.width n
      | _ => True :=
    realifyOracleCodes_query_le (V.wellFormed n)
  obtain ⟨pos, neg, hexec, hdiff, hcard⟩ :=
    execPathEval_full_spec O (rgs n) (initReg x) (h n) rfl 0 0
  have hT_le : 2 ^ (2 * h n) * (2 * (rgs n).length + 2) + 1 ≤ M.maxSteps n := by
    have h2 : 2 * (rgs n).length + 2 + 1 ≤ 2 ^ ((rgs n).length + 3) := by
      have hlin (k : ℕ) : 2 * k + 3 ≤ 2 ^ (k + 3) := by
        induction k with
        | zero => norm_num
        | succ k ih => rw [pow_succ]; omega
      exact hlin (rgs n).length
    calc 2 ^ (2 * h n) * (2 * (rgs n).length + 2) + 1
        ≤ 2 ^ (2 * h n) * (2 * (rgs n).length + 3) := by
          have : 1 ≤ 2 ^ (2 * h n) := Nat.one_le_two_pow
          nlinarith
      _ ≤ 2 ^ (2 * h n) * 2 ^ ((rgs n).length + 3) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (2 * h n + (rgs n).length + 3) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (space n + 1) := Nat.pow_le_pow_right (by omega) (by dsimp only [space]; omega)
  have hinit_inv : PathEvalInv (rgs n) (initReg x).length (h n) (maxPosBits n) (V.width n)
      (initSt x) :=
    ⟨by positivity, by positivity, Nat.zero_le _, rfl, by simp [initSt, initPathEvalState_eq,
      length_bitsOfNat, n], Or.inl rfl,
      length_encNat_le_of_lt_two_pow
        (by simp only [initSt, initPathEvalState_eq]; exact Nat.two_pow_pos _),
      length_encNat_le_of_lt_two_pow
        (by simp only [initSt, initPathEvalState_eq]; exact Nat.two_pow_pos _)⟩
  -- Note: `pos` and `neg` only increment once per pair (at most `2 ^ (2 * h n)` times).
  have hsim_exact : M.runSteps O x (2 ^ (2 * h n) * (2 * (rgs n).length + 2) + 1)
      (encPathEvalState (initSt x)) = some (decide (2 ^ h n + 2 * neg < 2 * pos)) := by
    have hstep_run : ∀ (t : ℕ) (st : PathEvalState),
        PathEvalInv (rgs n) (initReg x).length (h n) (maxPosBits n) (V.width n) st →
        (∀ t' ≤ t, match execPathEval O (rgs n) (initReg x) (h n) t' st with
          | Sum.inl s' => s'.2.2.2.2.1 + 1 < 2 ^ maxPosBits n ∧
              s'.2.2.2.2.2 + 1 < 2 ^ maxPosBits n
          | Sum.inr _ => True) →
        execPathEval O (rgs n) (initReg x) (h n) t st = Sum.inr (pos, neg) →
        M.runSteps O x (t + 1) (encPathEvalState st) =
          some (decide (2 ^ h n + 2 * neg < 2 * pos)) := by
      intro t
      induction t with
      | zero => intro _ _ _ hc; simp [execPathEval_zero] at hc
      | succ t ih =>
        intro st hinv hall hexec
        have h0 := hall 0 (Nat.zero_le _)
        simp only [execPathEval_zero] at h0
        have hpres := pathEvalStep_preserves_inv hq_b hinv h0.1 h0.2
        have hbound : match (rawStep (x, st)).toRaw encPathEvalState with
            | .next m => m.length ≤ space n
            | .query q m0 m1 =>
              q.length ≤ space n ∧ m0.length ≤ space n ∧ m1.length ≤ space n
            | .halt _ => True := by
          dsimp only [rawStep]
          cases hstep : pathEvalStep (rgs n) (initReg x) (h n) st with
          | done _ _ => trivial
          | cont st' =>
            rw [hstep] at hpres
            rcases hpres.1 with ⟨c1, c2, pc, rl, pi, sr, pl, nl⟩
            have hrl : (initReg x).length = V.width n + 1 := by simp [initReg, n]
            have hle := length_encPathEvalState_le c1 c2 pc (rl.trans hrl).le pi
              (sr.elim (fun hsr => by rw [hsr]; exact Nat.zero_le _)
                (fun hsr => (hsr.trans hrl).le)) pl nl
            simp only [StructuredAction.toRaw_next,
              space]; omega
          | query q s0 s1 =>
            rw [hstep] at hpres
            rcases hpres with ⟨hq, h0', h1', _⟩
            have hrl : (initReg x).length = V.width n + 1 := by simp [initReg, n]
            have hle0 := length_encPathEvalState_le h0'.1 h0'.2.1 h0'.2.2.1
              (h0'.2.2.2.1.trans hrl).le h0'.2.2.2.2.1
              (h0'.2.2.2.2.2.1.elim (fun hsr => by rw [hsr]; exact Nat.zero_le _)
                (fun hsr => (hsr.trans hrl).le))
              h0'.2.2.2.2.2.2.1 h0'.2.2.2.2.2.2.2
            have hle1 := length_encPathEvalState_le h1'.1 h1'.2.1 h1'.2.2.1
              (h1'.2.2.2.1.trans hrl).le h1'.2.2.2.2.1
              (h1'.2.2.2.2.2.1.elim (fun hsr => by rw [hsr]; exact Nat.zero_le _)
                (fun hsr => (hsr.trans hrl).le))
              h1'.2.2.2.2.2.2.1 h1'.2.2.2.2.2.2.2
            simp only [StructuredAction.toRaw_query,
              space, pathEvalSpaceBound_eq] at hle0 hle1 ⊢
            exact ⟨by omega, by omega, by omega⟩
        have hMstep := mkStructured_step_eq encPathEvalState decPathEvalState space hspace_pt
          hpolySpace initSt hinit_pt hinit_len rawStep hstep_pt x st hbound
        simp only [OracleSpaceMachine.runSteps_succ]
        rw [show M.step (x, encPathEvalState st) = (rawStep (x, st)).toRaw encPathEvalState from
          hMstep]
        simp only [execPathEval_succ] at hexec
        dsimp only [rawStep]
        cases hstep : pathEvalStep (rgs n) (initReg x) (h n) st with
        | done pos' neg' =>
          rw [hstep] at hexec
          obtain ⟨rfl, rfl⟩ := Sum.inr.inj hexec
          rfl
        | cont st' =>
          rw [hstep] at hexec hpres
          simp only [StructuredAction.toRaw_next]
          dsimp only at hexec
          refine ih st' hpres.1 (fun t' ht' => ?_) hexec
          have h' := hall (t' + 1) (by omega)
          simp only [execPathEval_succ, hstep] at h'
          exact h'
        | query q s0 s1 =>
          rw [hstep] at hexec hpres
          simp only [StructuredAction.toRaw_query]
          dsimp only at hexec
          cases hO : O q
          · rw [hO] at hexec
            simp only [Bool.false_eq_true, ↓reduceIte] at hexec ⊢
            refine ih s0 hpres.2.1 (fun t' ht' => ?_) hexec
            have h' := hall (t' + 1) (by omega)
            simp only [execPathEval_succ, hstep, hO, Bool.false_eq_true,
              ↓reduceIte] at h'
            exact h'
          · rw [hO] at hexec
            simp only [↓reduceIte] at hexec ⊢
            refine ih s1 hpres.2.2.1 (fun t' ht' => ?_) hexec
            have h' := hall (t' + 1) (by omega)
            simp only [execPathEval_succ, hstep, hO, ↓reduceIte] at h'
            exact h'
    refine hstep_run _ _ hinit_inv (fun t' ht' => ?_) hexec
    cases hst' : execPathEval O (rgs n) (initReg x) (h n) t' (initSt x) with
    | inr _ => trivial
    | inl s' =>
      have hrem : execPathEval O (rgs n) (initReg x) (h n)
          (2 ^ (2 * h n) * (2 * (rgs n).length + 2) - t') s' = Sum.inr (pos, neg) := by
        have hadd := execPathEval_add O (rgs n) (initReg x) (h n) t'
          (2 ^ (2 * h n) * (2 * (rgs n).length + 2) - t') (initSt x) s' hst'
        rw [Nat.add_sub_cancel' ht', hexec] at hadd
        exact hadd.symm
      have hle := execPathEval_mono O (rgs n) (initReg x) (h n) _ s' pos neg hrem
      have h2m : 2 ^ (2 * h n) + 1 < 2 ^ maxPosBits n := by
        dsimp only [maxPosBits]
        rw [pow_add]
        have : 1 ≤ 2 ^ (2 * h n) := Nat.one_le_two_pow
        nlinarith
      omega
  have hrun := M.runSteps_mono O x hT_le hsim_exact
  have hprob := oracleAcceptProb_eq_realOracleAcceptGap (V.width_pos n) O (V.wellFormed n)
    (V.le_width n)
  have hacc : V.acceptProb (classicalPhaseOracle O) x =
      ((pos : ℝ) - (neg : ℝ)) / (2 ^ h n : ℝ) := by
    rw [UniformUnitaryOracleCircuitFamily.acceptProb_eq, hprob]
    have hdiff' : (realOracleAcceptGap O (rgs n) (initReg x) : ℝ) = (pos : ℝ) - (neg : ℝ) := by
      have : (realOracleAcceptGap O (rgs n) (initReg x) : ℤ) = (pos : ℤ) - (neg : ℤ) := by
        linarith
      exact_mod_cast this
    simpa [rgs, h, initReg, n] using congrArg (fun z : ℝ => z / (2 ^ h n : ℝ)) hdiff'
  have hdec_eq : decide (2 ^ h n + 2 * neg < 2 * pos) =
      decide ((1 : ℝ) / 2 < V.acceptProb (classicalPhaseOracle O) x) := by
    rw [hacc]
    have hpos2 : (0 : ℝ) < (2 ^ h n : ℝ) := by positivity
    apply decide_eq_decide.mpr
    constructor
    · intro hlt
      have hR : (2 ^ h n : ℝ) + 2 * (neg : ℝ) < 2 * (pos : ℝ) := by exact_mod_cast hlt
      rw [div_lt_div_iff₀ two_pos hpos2]
      linarith
    · intro hlt
      rw [div_lt_div_iff₀ two_pos hpos2] at hlt
      have hR : (2 ^ h n : ℝ) + 2 * (neg : ℝ) < 2 * (pos : ℝ) := by linarith
      exact_mod_cast hR
  rw [← hdec_eq]
  exact hrun

/-- **Lemma 5.1 (classical oracle)**: For every classical oracle `O`, `PQP^O ⊆ PSPACE^O`. -/
theorem PromisePQPWithOracle_classical_subset_PromisePSPACEWithOracle (O : ClassicalOracle) :
    PromisePQPWithOracle (classicalPhaseOracle O) ⊆ PromisePSPACEWithOracle O := by
  intro L ⟨q, V, hyes, hno⟩
  obtain ⟨M, hM⟩ := exists_pspace_machine_of_pqp_circuit V
  refine ⟨M, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hM O x]
    have hgt : (1 : ℝ) / 2 < V.acceptProb (classicalPhaseOracle O) x := by
      have hpos : (0 : ℝ) < 1 / 2 ^ q.eval x.length := by positivity
      linarith [hyes x hx]
    rw [decide_eq_true hgt]
  · rw [hM O x]
    have hle : ¬((1 : ℝ) / 2 < V.acceptProb (classicalPhaseOracle O) x) := not_lt.mpr (hno x hx)
    rw [decide_eq_false hle]

/-- **Lemma 5.1 (per-draw distributional oracle)**: For every distributional oracle `D`,
per-draw `PQP^D ⊆ PSPACE^D`. -/
theorem PromisePQPPerDrawWithDistOracle_subset_PromisePSPACEPerDrawWithDistOracle
    (D : DistributionalOracle) :
    PromisePQPPerDrawWithDistOracle D ⊆ PromisePSPACEPerDrawWithDistOracle D := by
  intro L ⟨q, V, hdraw⟩
  obtain ⟨M, hM⟩ := exists_pspace_machine_of_pqp_circuit V
  refine ⟨M, fun r => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · rw [hM (D.oracle r) x]
    have hgt : (1 : ℝ) / 2 < V.acceptProb (classicalPhaseOracle (D.oracle r)) x := by
      have hpos : (0 : ℝ) < 1 / 2 ^ q.eval x.length := by positivity
      linarith [(hdraw r).1 x hx]
    rw [decide_eq_true hgt]
  · rw [hM (D.oracle r) x]
    have hle : ¬((1 : ℝ) / 2 < V.acceptProb (classicalPhaseOracle (D.oracle r)) x) :=
      not_lt.mpr ((hdraw r).2 x hx)
    rw [decide_eq_false hle]

/-- Per-draw `PSPACE^D` is contained in single-draw bounded-error `PSPACE^D`. -/
theorem PromisePSPACEPerDrawWithDistOracle_subset_PromisePSPACESingleDrawAvgWithDistOracle
    (D : DistributionalOracle) :
    PromisePSPACEPerDrawWithDistOracle D ⊆ PromisePSPACESingleDrawAvgWithDistOracle D := by
  rintro L ⟨M, hM⟩
  refine ⟨M, fun x hx r => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rcases hx with hxy | hxn
    · simp [(hM r).left x hxy]
    · simp [(hM r).right x hxn]
  · have hsum : ∀ r, (if M.run (D.oracle r) x = some true then (1 : ℝ) else 0) = 1 := fun r => by
      simp [(hM r).left x hx]
    simp_rw [hsum]
    have hpos : (0 : ℝ) <
        (Fintype.card (∀ m : Fin (M.space x.length + 1), Fin (D.indexBits m) → Bool) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    rw [DistributionalOracle.expectUpTo_eq_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, div_self hpos.ne']
    norm_num
  · have hsum : ∀ r, (if M.run (D.oracle r) x = some true then (1 : ℝ) else 0) = 0 := fun r => by
      simp [(hM r).right x hx]
    simp_rw [hsum]
    rw [DistributionalOracle.expectUpTo_eq_div, Finset.sum_const_zero, zero_div]
    norm_num

/-! ### Lemma 5.1 (Part 3): Averaged Distributional `PQP^D ⊆ PSPACE^D` -/

/-- Slice a flat bit-list of `(M + 1) * B` bits into `M + 1` blocks of length `B`. -/
private def blocksOfNat (M B rIdx : ℕ) : List (List Bool) :=
  let flat := bitsOfNat ((M + 1) * B) rIdx
  (List.range (M + 1)).map fun m => (flat.drop (m * B)).take B

private theorem length_blocksOfNat (M B rIdx : ℕ) :
    (blocksOfNat M B rIdx).length = M + 1 := by
  simp [blocksOfNat]

private theorem blocksOfNat_getD (M B rIdx : ℕ) (m : ℕ) (hm : m ≤ M) (i : ℕ) (hi : i < B) :
    ((blocksOfNat M B rIdx).getD m []).getD i false = rIdx.testBit (m * B + i) := by
  have hm' : m < M + 1 := Nat.lt_succ_of_le hm
  have hget : (blocksOfNat M B rIdx).getD m [] =
      ((bitsOfNat ((M + 1) * B) rIdx).drop (m * B)).take B := by
    simp [blocksOfNat, List.getD_eq_getElem?_getD, hm']
  rw [hget]
  have hlt : m * B + i < (M + 1) * B := by
    calc m * B + i < m * B + B := Nat.add_lt_add_left hi _
      _ = (m + 1) * B := by ring
      _ ≤ (M + 1) * B := Nat.mul_le_mul_right B (by omega)
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, List.getElem?_drop,
    bitsOfNat_eq_map, hlt]

private theorem computableInPolyTime_blocksOfNat :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => blocksOfNat p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encNat) (encList encBits) := by
  have hM : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1)
      (encPair (encPair encUnary encUnary) encNat) encUnary := by fun_prop
  have hB : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2)
      (encPair (encPair encUnary encUnary) encNat) encUnary := by fun_prop
  have hr : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2)
      (encPair (encPair encUnary encUnary) encNat) encNat := by fun_prop
  have htot : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (p.1.1 + 1) * p.1.2)
      (encPair (encPair encUnary encUnary) encNat) encUnary := by fun_prop
  have hflat : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => bitsOfNat ((p.1.1 + 1) * p.1.2) p.2)
      (encPair (encPair encUnary encUnary) encNat) encBits :=
    computableInPolyTime_bitsOfNat.comp (htot.prod hr)
  have hslice : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × ℕ => (q.1.1.drop (q.2 * q.1.2)).take q.1.2)
      (encPair (encPair encBits encUnary) encUnary) encBits := by
    have hmul : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => q.2 * q.1.2)
        (encPair (encPair encBits encUnary) encUnary) encUnary := by fun_prop
    exact ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput (by fun_prop) hmul) (by fun_prop)
  exact ComputableInPolyTime.mapWith hslice (hflat.prod hB)
    (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add.comp (hM.prod (ComputableInPolyTime.const 1))))

private theorem computableInPolyTime_encIndexedDistQuery :
    ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List Bool => encIndexedDistQuery p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encBits)) encBits) encBits := by
  have hM : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × List Bool => p.1.1)
      (encPair (encPair encUnary (encList encBits)) encBits) encUnary := by fun_prop
  have hbl : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × List Bool => p.1.2)
      (encPair (encPair encUnary (encList encBits)) encBits) (encList encBits) := by fun_prop
  have hq : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × List Bool => p.2)
      (encPair (encPair encUnary (encList encBits)) encBits) encBits := by fun_prop
  have hrepM : ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List Bool => List.replicate p.1.1 true)
      (encPair (encPair encUnary (encList encBits)) encBits) encBits :=
    (ComputableInPolyTime.of_eq (encIn := encUnary) (encOut := encBits)
      (f := fun k => List.replicate k true) fun _ => rfl).comp hM
  have hblk_enc : ComputableInPolyTime
      (fun b : List Bool => List.replicate b.length true ++ false :: b) encBits encBits :=
    ComputableInPolyTime.bitsAppend
      ((ComputableInPolyTime.of_eq (encIn := encUnary) (encOut := encBits)
        (f := fun k => List.replicate k true) fun _ => rfl).comp ComputableInPolyTime.length_bits)
      (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false) ComputableInPolyTime.id')
  have hflat : ComputableInPolyTime
      (fun l : List (List Bool) => l.flatMap fun b => List.replicate b.length true ++ false :: b)
      (encList encBits) encBits := by
    have hmap : ComputableInPolyTime
        (fun l : List (List Bool) => l.map fun b => List.replicate b.length true ++ false :: b)
        (encList encBits) (encList encBits) :=
      ComputableInPolyTime.map hblk_enc
    have hjoin : ComputableInPolyTime (fun l : List (List Bool) => l.flatten)
        (encList encBits) encBits := by
      have h1 := (bits_encList_polyTime encBool).1
      have h2 := ComputableInPolyTime.map h1
      have h3 := ComputableInPolyTime.flatten encBool
      have h4 := (bits_encList_polyTime encBool).2
      exact (h4.comp (h3.comp h2)).of_enc_eq fun l => by simp
    exact (hjoin.comp hmap).of_enc_eq fun l => by simp [List.flatMap_def]
  exact (ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.bitsAppend hrepM
      (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false) (hflat.comp hbl)))
    hq).of_enc_eq fun p => by simp [encIndexedDistQuery_eq_append, List.append_assoc]

/-- Average over padded `B`-bit blocks equals `D.expectUpTo M` whenever `D.indexBits m ≤ B` for
all `m ≤ M`. -/
private theorem sum_padded_blocks_eq_expectUpTo (D : DistributionalOracle) (M B : ℕ)
    (hB : ∀ m ≤ M, D.indexBits m ≤ B)
    (f : (∀ n, Fin (D.indexBits n) → Bool) → ℝ)
    (hf_loc : ∀ r₁ r₂, (∀ m ≤ M, r₁ m = r₂ m) → f r₁ = f r₂) :
    (∑ rIdx ∈ Finset.range (2 ^ ((M + 1) * B)),
        f (fun n i => ((blocksOfNat M B rIdx).getD n []).getD i.1 false)) /
      (2 ^ ((M + 1) * B) : ℝ) = D.expectUpTo M f := by
  let ext (rIdx : ℕ) : ∀ n, Fin (D.indexBits n) → Bool :=
    fun n i => ((blocksOfNat M B rIdx).getD n []).getD i.1 false
  let proj : (Fin (M + 1) → Fin B → Bool) → (∀ m : Fin (M + 1), Fin (D.indexBits m) → Bool) :=
    fun g m i => g m ⟨i.1, lt_of_lt_of_le i.2 (hB m.1 (Nat.lt_succ_iff.mp m.2))⟩
  have hsum_eq : ∑ rIdx ∈ Finset.range (2 ^ ((M + 1) * B)), f (ext rIdx) =
      ∑ g : Fin (M + 1) → Fin B → Bool, f (D.extendPrefix M (proj g)) := by
    let e : Fin ((M + 1) * B) ≃ Fin (M + 1) × Fin B := finProdFinEquiv.symm
    have hbits := sum_range_two_pow_bitsOfNat ((M + 1) * B)
      (fun bits => f (fun n i => if hnm : n ≤ M then
        bits.getD (n * B + i.1) false else false))
    have hlhs : ∑ rIdx ∈ Finset.range (2 ^ ((M + 1) * B)), f (ext rIdx) =
        ∑ rIdx ∈ Finset.range (2 ^ ((M + 1) * B)),
          f (fun n i => if hnm : n ≤ M then
            (bitsOfNat ((M + 1) * B) rIdx).getD (n * B + i.1) false else false) := by
      refine Finset.sum_congr rfl fun rIdx _ => hf_loc _ _ fun m hm => ?_
      funext i
      have hiB : i.1 < B := lt_of_lt_of_le i.2 (hB m hm)
      have hlt : m * B + i.1 < (M + 1) * B := by
        calc m * B + i.1 < m * B + B := Nat.add_lt_add_left hiB _
          _ = (m + 1) * B := by ring
          _ ≤ (M + 1) * B := Nat.mul_le_mul_right B (by omega)
      change ((blocksOfNat M B rIdx).getD m []).getD i.1 false = _
      rw [blocksOfNat_getD M B rIdx m hm i.1 hiB]
      simp only [hm, ↓reduceDIte, bitsOfNat_eq_map, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hlt, Option.map_some, Option.getD_some]
    rw [hlhs, hbits]
    refine Finset.sum_nbij'
      (fun π m j => π ⟨m.1 * B + j.1, by
        calc m.1 * B + j.1 < m.1 * B + B := Nat.add_lt_add_left j.2 _
          _ = (m.1 + 1) * B := by ring
          _ ≤ (M + 1) * B := Nat.mul_le_mul_right B m.2⟩)
      (fun g idx => g (e idx).1 (e idx).2)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ => Finset.mem_univ _)
      (fun π _ => by
        funext idx
        have heq : ((e idx).1 : ℕ) * B + ((e idx).2 : ℕ) = idx.1 := by
          have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply idx)
          simp only [e, finProdFinEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] at h ⊢
          linarith
        exact congrArg π (Fin.ext heq))
      (fun g _ => by
        funext m j
        have heq : e ⟨m.1 * B + j.1, by
            calc m.1 * B + j.1 < m.1 * B + B := Nat.add_lt_add_left j.2 _
              _ = (m.1 + 1) * B := by ring
              _ ≤ (M + 1) * B := Nat.mul_le_mul_right B m.2⟩ = (m, j) := by
          apply finProdFinEquiv.injective
          apply Fin.ext
          simp only [e, Equiv.apply_symm_apply, finProdFinEquiv, Equiv.coe_fn_mk]
          ring
        dsimp only
        rw [heq])
      (fun π _ => hf_loc _ _ fun m hm => by
        funext i
        have hiB : i.1 < B := lt_of_lt_of_le i.2 (hB m hm)
        have hlt : m * B + i.1 < (M + 1) * B := by
          calc m * B + i.1 < m * B + B := Nat.add_lt_add_left hiB _
            _ = (m + 1) * B := by ring
            _ ≤ (M + 1) * B := Nat.mul_le_mul_right B (by omega)
        simp [DistributionalOracle.extendPrefix_of_le, hm,
          proj, List.getD_eq_getElem?_getD, hlt])
  rw [hsum_eq, DistributionalOracle.expectUpTo_eq_div]
  -- Every fiber of `proj` has identical cardinality `F = ∏ m, 2 ^ (B - D.indexBits m)`.
  let F : ℕ := ∏ m : Fin (M + 1), 2 ^ (B - D.indexBits m)
  have hfiber (r : ∀ m : Fin (M + 1), Fin (D.indexBits m) → Bool) :
      (Finset.univ.filter fun g : Fin (M + 1) → Fin B → Bool => proj g = r).card = F := by
    let tailTy := ∀ m : Fin (M + 1), Fin (B - D.indexBits m) → Bool
    have hcard_tail : Fintype.card tailTy = F := by
      simp [tailTy, F, Fintype.card_pi]
    rw [← hcard_tail, ← Finset.card_univ]
    refine Finset.card_bij
      (fun g _ m j => g m ⟨D.indexBits m + j.1, by
        have := hB m.1 (Nat.lt_succ_iff.mp m.2); omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun g₁ hg₁ g₂ hg₂ htail => by
        have hp1 := (Finset.mem_filter.mp hg₁).2
        have hp2 := (Finset.mem_filter.mp hg₂).2
        funext m j
        by_cases hj : j.1 < D.indexBits m
        · have := congrFun (congrFun (hp1.trans hp2.symm) m) ⟨j.1, hj⟩
          simpa [proj] using this
        · have hj' : j.1 - D.indexBits m < B - D.indexBits m := by
            have := hB m.1 (Nat.lt_succ_iff.mp m.2); omega
          have := congrFun (congrFun htail m) ⟨j.1 - D.indexBits m, hj'⟩
          simpa [show D.indexBits m + (j.1 - D.indexBits m) = j.1 by omega] using this)
      (fun t _ => by
        refine ⟨fun m j => if hj : j.1 < D.indexBits m then r m ⟨j.1, hj⟩ else
            t m ⟨j.1 - D.indexBits m, by have := hB m.1 (Nat.lt_succ_iff.mp m.2); omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · funext m i; simp [proj, i.2]
        · funext m j
          have hnot : ¬(D.indexBits m + j.1 < D.indexBits m) := by omega
          simp [hnot])
  have hgroup : ∑ g : Fin (M + 1) → Fin B → Bool, f (D.extendPrefix M (proj g)) =
      (F : ℝ) * ∑ r : ∀ m : Fin (M + 1), Fin (D.indexBits m) → Bool, f (D.extendPrefix M r) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hcongr : ∑ g ∈ Finset.univ.filter (fun g => proj g = r),
        f (D.extendPrefix M (proj g)) =
        ∑ _g ∈ Finset.univ.filter (fun g => proj g = r), f (D.extendPrefix M r) :=
      Finset.sum_congr rfl fun g hg => by rw [(Finset.mem_filter.mp hg).2]
    rw [hcongr, Finset.sum_const, hfiber r, nsmul_eq_mul]
  have hcard_prod : (2 ^ ((M + 1) * B) : ℝ) =
      (F : ℝ) * (Fintype.card (∀ m : Fin (M + 1), Fin (D.indexBits m) → Bool) : ℝ) := by
    have hnat : 2 ^ ((M + 1) * B) =
        F * Fintype.card (∀ m : Fin (M + 1), Fin (D.indexBits m) → Bool) := by
      simp only [F, Fintype.card_pi, Fintype.card_bool, ← Finset.prod_mul_distrib]
      have hpow_m (m : Fin (M + 1)) : 2 ^ (B - D.indexBits m) * 2 ^ D.indexBits m = 2 ^ B := by
        rw [← pow_add, Nat.sub_add_cancel (hB m.1 (Nat.lt_succ_iff.mp m.2))]
      simp only [hpow_m, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
        mul_comm B (M + 1)]
    exact_mod_cast hnat
  have hFpos : (0 : ℝ) < (F : ℝ) := by
    have : 0 < F := Finset.prod_pos fun _ _ => by positivity
    exact_mod_cast this
  rw [hgroup, hcard_prod, mul_div_mul_left _ _ hFpos.ne']

/-- **Lemma 5.1 (averaged distributional oracle)**: For every distributional oracle `D`,
`PromisePQPWithDistOracle D ⊆ PromisePSPACEWithDistOracle D`. -/
theorem PromisePQPWithDistOracle_subset_PromisePSPACEWithDistOracle (D : DistributionalOracle) :
    PromisePQPWithDistOracle D ⊆ PromisePSPACEWithDistOracle D := by
  intro L ⟨q, V, hyes, hno⟩
  obtain ⟨pIdx, hpIdx⟩ := D.polyIndexBits
  -- Monotone polynomial bounding `D.indexBits m` for all `m ≤ M`.
  let Bfn (M : ℕ) : ℕ := pIdx.eval M + 1
  have hB_ge (M : ℕ) : ∀ m ≤ M, D.indexBits m ≤ Bfn M := fun m hm => by
    have hmono : pIdx.eval m ≤ pIdx.eval M := by
      rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
      exact Finset.sum_le_sum fun k _ =>
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm k)
    exact (hpIdx m).trans (hmono.trans (Nat.le_succ _))
  let Mfn (n : ℕ) : ℕ := V.width n
  let rgs (n : ℕ) : List RealOracleGateCode := realifyOracleCodes (V.width n) (V.gates n)
  let h (n : ℕ) : ℕ := realOracleHadamardCount (rgs n)
  let initReg (x : List Bool) : List Bool := List.ofFn (inputState (V.width x.length + 1) x)
  let totR (n : ℕ) : ℕ := (Mfn n + 1) * Bfn (Mfn n)
  let maxPosBits (n : ℕ) : ℕ := totR n + 2 * h n + 2
  -- State: `(rIdx, pathState)`.
  let encS : ℕ × PathEvalState ↪ List Bool := encPair encNat encPathEvalState
  let decS : Decoder encS := Decoder.pair Decoder.nat decPathEvalState
  let space (n : ℕ) : ℕ :=
    4 * (totR n + pathEvalSpaceBound (V.width n + 1) (rgs n).length (h n) (maxPosBits n) +
      (Mfn n + 1) * (Bfn (Mfn n) + 2) + V.width n + (rgs n).length + 16)
  have hrgs_pt : ComputableInPolyTime rgs encUnary (encList RealOracleGateCode.enc) :=
    computableInPolyTime_realifyOracleCodes
      V.computableInPolyTime_width V.computableInPolyTime_gates
  have hh_pt : ComputableInPolyTime h encUnary encUnary :=
    computableInPolyTime_realOracleHadamardCount hrgs_pt
  have hM_pt : ComputableInPolyTime Mfn encUnary encUnary := V.computableInPolyTime_width
  have hB_pt : ComputableInPolyTime (fun n => Bfn (Mfn n)) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp
      (((ComputableInPolyTime.unary_eval pIdx).comp hM_pt).prod (ComputableInPolyTime.const 1))
  have htotR_pt : ComputableInPolyTime totR encUnary encUnary := by
    dsimp only [totR]; fun_prop
  have hlen_rgs_pt : ComputableInPolyTime (fun n => (rgs n).length) encUnary encUnary := by
    fun_prop
  have hspace_pt : ComputableInPolyTime space encUnary encUnary := by
    have hadd {f g : ℕ → ℕ} (hf : ComputableInPolyTime f encUnary encUnary)
        (hg : ComputableInPolyTime g encUnary encUnary) :
        ComputableInPolyTime (fun n => f n + g n) encUnary encUnary :=
      ComputableInPolyTime.unary_add.comp (hf.prod hg)
    have hmul {f g : ℕ → ℕ} (hf : ComputableInPolyTime f encUnary encUnary)
        (hg : ComputableInPolyTime g encUnary encUnary) :
        ComputableInPolyTime (fun n => f n * g n) encUnary encUnary :=
      ComputableInPolyTime.unary_mul.comp (hf.prod hg)
    have hc (k : ℕ) : ComputableInPolyTime (fun _ : ℕ => k) encUnary encUnary :=
      ComputableInPolyTime.const k
    have hmp := hadd (hadd htotR_pt (hmul (hc 2) hh_pt)) (hc 2)
    have hpe : ComputableInPolyTime
        (fun n => pathEvalSpaceBound (V.width n + 1) (rgs n).length (h n) (maxPosBits n))
        encUnary encUnary := by
      simp only [pathEvalSpaceBound_eq]
      exact hmul (hc 64) (hadd (hadd (hadd (hadd (hadd hM_pt (hc 1)) hlen_rgs_pt) hh_pt)
        hmp) (hc 8)) |>.of_enc_eq fun _ => by simp [Mfn, maxPosBits, add_assoc]
    have hblk := hmul (hadd hM_pt (hc 1)) (hadd hB_pt (hc 2))
    exact hmul (hc 4) (hadd (hadd (hadd (hadd (hadd htotR_pt hpe) hblk) hM_pt) hlen_rgs_pt) (hc 16))
  have hpolySpace : ∃ p : Polynomial ℕ, ∀ n, space n ≤ p.eval n := by
    obtain ⟨c, d, hcd⟩ := hspace_pt.polyBounded_length.exists_le
    obtain ⟨p, hp⟩ := poly_bound_of_c_d c d
    refine ⟨p, fun n => ?_⟩
    have h1 := hcd n
    simp only [encUnary_apply, List.length_replicate] at h1
    exact h1.trans (hp n)
  let initSt (x : List Bool) : ℕ × PathEvalState :=
    (0, initPathEvalState (initReg x) (h x.length) 0 0)
  have hinitReg_pt : ComputableInPolyTime initReg encBits encBits :=
    computableInPolyTime_inputBits
      (ComputableInPolyTime.unary_add.comp
        ((hM_pt.comp ComputableInPolyTime.length_bits).prod (ComputableInPolyTime.const 1)))
      ComputableInPolyTime.id'
  have hinit_pt : ComputableInPolyTime initSt encBits encS := by
    have hhx : ComputableInPolyTime (fun x : List Bool => h x.length) encBits encUnary :=
      hh_pt.comp ComputableInPolyTime.length_bits
    have hbits0 := computableInPolyTime_bitsOfNat.comp (hhx.prod (ComputableInPolyTime.const 0))
    exact (ComputableInPolyTime.const 0).prod
      ((ComputableInPolyTime.const (0, 0)).prod
        ((ComputableInPolyTime.const (false, 0)).prod
          ((hinitReg_pt.prod (hbits0.prod (ComputableInPolyTime.const false))).prod
            ((ComputableInPolyTime.const ([], false)).prod (ComputableInPolyTime.const (0, 0))))))
  have hinit_len : ∀ x, (encS (initSt x)).length ≤ space x.length := fun x => by
    have hle := length_encPathEvalState_le (st := initPathEvalState (initReg x) (h x.length) 0 0)
      (regLen := V.width x.length + 1) (gsLen := (rgs x.length).length)
      (h := h x.length) (maxPosBits := maxPosBits x.length)
      (by positivity) (by positivity) (Nat.zero_le _)
      (by simp [initPathEvalState_eq, initReg])
      (by simp [initPathEvalState_eq, length_bitsOfNat])
      (by simp [initPathEvalState_eq])
      (length_encNat_le_of_lt_two_pow (by positivity))
      (length_encNat_le_of_lt_two_pow (by positivity))
    have h0len : (encNat 0).length ≤ 0 := length_encNat_le_of_lt_two_pow (by norm_num)
    rw [show encS (initSt x) = encPair encNat encPathEvalState
        (0, initPathEvalState (initReg x) (h x.length) 0 0) from rfl, length_encPair]
    dsimp only [space]; nlinarith
  let rawStep (p : List Bool × (ℕ × PathEvalState)) : StructuredAction (ℕ × PathEvalState) :=
    let n := p.1.length
    let rIdx := p.2.1
    match pathEvalStep (rgs n) (initReg p.1) (h n) p.2.2 with
    | .cont st' => .next (rIdx, st')
    | .query q s0 s1 =>
      let q' := encIndexedDistQuery (Mfn n) (blocksOfNat (Mfn n) (Bfn (Mfn n)) rIdx) q
      .query q' (rIdx, s0) (rIdx, s1)
    | .done pos neg =>
      if rIdx + 1 < 2 ^ totR n then
        .next (rIdx + 1, initPathEvalState (initReg p.1) (h n) pos neg)
      else
        .halt (decide (2 ^ (totR n + h n) + 2 * neg < 2 * pos))
  have hstep_pt : ComputableInPolyTime (fun p => (rawStep p).toRaw encS)
      (encPair encBits encS) encOracleSpaceAction := by
    let InTy := List Bool × (ℕ × PathEvalState)
    let encIn := encPair encBits encS
    have h1 := ComputableInPolyTime.fst encBits encS
    have h2 := ComputableInPolyTime.snd encBits encS
    have hlen_x : ComputableInPolyTime (fun p : InTy => p.1.length) encIn encUnary :=
      ComputableInPolyTime.length_bits.comp h1
    have hres : ComputableInPolyTime
        (fun p : InTy => pathEvalStep (rgs p.1.length) (initReg p.1) (h p.1.length) p.2.2)
        encIn encPathStepResult :=
      computableInPolyTime_pathEvalStep.comp
        ((((hrgs_pt.comp hlen_x).prod (hinitReg_pt.comp h1)).prod (hh_pt.comp hlen_x)).prod h2.snd')
    have hconv_s : ComputableInPolyTime (fun s : ℕ × PathEvalState => encS s) encS encBits :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have hcont := computableInPolyTime_oracleSpaceAction_next
      (hconv_s.comp (((ComputableInPolyTime.fst encIn encPathEvalState).snd'.fst').prod
        (ComputableInPolyTime.snd encIn encPathEvalState)))
    let encQ := encPair encBits (encPair encPathEvalState encPathEvalState)
    have hqry : ComputableInPolyTime
        (fun q : InTy × (List Bool × PathEvalState × PathEvalState) =>
          OracleSpaceAction.query
            (encIndexedDistQuery (Mfn q.1.1.length)
              (blocksOfNat (Mfn q.1.1.length) (Bfn (Mfn q.1.1.length)) q.1.2.1) q.2.1)
            (encS (q.1.2.1, q.2.2.1)) (encS (q.1.2.1, q.2.2.2)))
        (encPair encIn encQ) encOracleSpaceAction := by
      have ha := ComputableInPolyTime.fst encIn encQ
      have hb := ComputableInPolyTime.snd encIn encQ
      have hMx := hM_pt.comp (hlen_x.comp ha)
      have hBx := hB_pt.comp (hlen_x.comp ha)
      have hblx := computableInPolyTime_blocksOfNat.comp ((hMx.prod hBx).prod (h2.fst'.comp ha))
      have hq' := computableInPolyTime_encIndexedDistQuery.comp ((hMx.prod hblx).prod hb.fst')
      exact computableInPolyTime_oracleSpaceAction_query hq'
        (hconv_s.comp ((h2.fst'.comp ha).prod hb.snd'.fst'))
        (hconv_s.comp ((h2.fst'.comp ha).prod hb.snd'.snd'))
    have hdone : ComputableInPolyTime
        (fun q : InTy × (ℕ × ℕ) =>
          if q.1.2.1 + 1 < 2 ^ totR q.1.1.length then
            OracleSpaceAction.next
              (encS (q.1.2.1 + 1, initPathEvalState (initReg q.1.1) (h q.1.1.length) q.2.1 q.2.2))
          else
            OracleSpaceAction.halt
              (decide (2 ^ (totR q.1.1.length + h q.1.1.length) + 2 * q.2.2 < 2 * q.2.1)))
        (encPair encIn (encPair encNat encNat)) encOracleSpaceAction := by
      have ha := ComputableInPolyTime.fst encIn (encPair encNat encNat)
      have hb := ComputableInPolyTime.snd encIn (encPair encNat encNat)
      have hrx := h2.fst'.comp ha
      have hrxp := ComputableInPolyTime.binary_add' hrx (ComputableInPolyTime.const 1)
      have htotx := htotR_pt.comp (hlen_x.comp ha)
      have hhx := hh_pt.comp (hlen_x.comp ha)
      have hcond := ComputableInPolyTime.binary_lt' hrxp
        (ComputableInPolyTime.binary_two_pow.comp htotx)
      have hbits0 := computableInPolyTime_bitsOfNat.comp (hhx.prod (ComputableInPolyTime.const 0))
      have hnextSt : ComputableInPolyTime
          (fun q : InTy × (ℕ × ℕ) =>
            (q.1.2.1 + 1, initPathEvalState (initReg q.1.1) (h q.1.1.length) q.2.1 q.2.2))
          (encPair encIn (encPair encNat encNat)) encS :=
        hrxp.prod ((ComputableInPolyTime.const (0, 0)).prod
          ((ComputableInPolyTime.const (false, 0)).prod
            (((hinitReg_pt.comp (h1.comp ha)).prod
                (hbits0.prod (ComputableInPolyTime.const false))).prod
              ((ComputableInPolyTime.const ([], false)).prod hb))))
      have hpow := ComputableInPolyTime.binary_two_pow.comp
        (ComputableInPolyTime.unary_add.comp (htotx.prod hhx))
      have h2n := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hb.snd'
      have h2p := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hb.fst'
      have hhalt := computableInPolyTime_oracleSpaceAction_halt
        (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.binary_add' hpow h2n) h2p)
      exact (hcond.ite' (computableInPolyTime_oracleSpaceAction_next (hconv_s.comp hnextSt))
        hhalt).of_enc_eq fun q => by simp
    have hright := ComputableInPolyTime.sumElimSnd (ea := encQ) (eb := encPair encNat encNat)
      (eg := encIn) (ed := encOracleSpaceAction)
      (left := fun p q => OracleSpaceAction.query
        (encIndexedDistQuery (Mfn p.1.length)
          (blocksOfNat (Mfn p.1.length) (Bfn (Mfn p.1.length)) p.2.1) q.1)
        (encS (p.2.1, q.2.1)) (encS (p.2.1, q.2.2)))
      (right := fun p pn =>
        if p.2.1 + 1 < 2 ^ totR p.1.length then
          OracleSpaceAction.next
            (encS (p.2.1 + 1, initPathEvalState (initReg p.1) (h p.1.length) pn.1 pn.2))
        else
          OracleSpaceAction.halt
            (decide (2 ^ (totR p.1.length + h p.1.length) + 2 * pn.2 < 2 * pn.1)))
      hqry hdone
    have hall := ComputableInPolyTime.sumElimSnd (ea := encPathEvalState)
      (eb := encSum encQ (encPair encNat encNat)) (eg := encIn) (ed := encOracleSpaceAction)
      (left := fun p st' => OracleSpaceAction.next (encS (p.2.1, st')))
      (right := fun p s => s.elim
        (fun q => OracleSpaceAction.query
          (encIndexedDistQuery (Mfn p.1.length)
            (blocksOfNat (Mfn p.1.length) (Bfn (Mfn p.1.length)) p.2.1) q.1)
          (encS (p.2.1, q.2.1)) (encS (p.2.1, q.2.2)))
        (fun pn =>
          if p.2.1 + 1 < 2 ^ totR p.1.length then
            OracleSpaceAction.next
              (encS (p.2.1 + 1, initPathEvalState (initReg p.1) (h p.1.length) pn.1 pn.2))
          else
            OracleSpaceAction.halt
              (decide (2 ^ (totR p.1.length + h p.1.length) + 2 * pn.2 < 2 * pn.1))))
      hcont hright
    have hpair_in : ComputableInPolyTime
        (fun p : InTy =>
          (p, match pathEvalStep (rgs p.1.length) (initReg p.1) (h p.1.length) p.2.2 with
            | .cont st' => Sum.inl st'
            | .query q s0 s1 => Sum.inr (Sum.inl (q, s0, s1))
            | .done pos neg => Sum.inr (Sum.inr (pos, neg))))
        encIn (encPair encIn (encSum encPathEvalState (encSum encQ (encPair encNat encNat)))) :=
      (ComputableInPolyTime.id' (encIn := encIn)).prod
        (hres.of_enc_eq fun p => by
          cases pathEvalStep (rgs p.1.length) (initReg p.1) (h p.1.length) p.2.2 <;>
            simp [
              encOfEquiv_apply, encQ])
    refine (hall.comp hpair_in).of_enc_eq fun p => ?_
    dsimp only [Function.comp_def, rawStep]
    cases pathEvalStep (rgs p.1.length) (initReg p.1) (h p.1.length) p.2.2 with
    | cont _ => rfl
    | query _ _ _ => rfl
    | done pos neg => split_ifs <;> rfl
  let M := mkStructuredOracleSpaceMachine encS decS space hspace_pt hpolySpace initSt hinit_pt
    hinit_len rawStep hstep_pt
  -- Main simulation lemma for one `rIdx` sweep and then the full outer loop.
  have hM_spec : ∀ x : List Bool,
      M.run (indexedDistOracle D) x = some (decide ((1 : ℝ) / 2 < D.circuitAcceptProb V x)) := by
    intro x
    let n := x.length
    have hq_b : ∀ g ∈ rgs n, match g with
        | .oracle _ targets => targets.length ≤ V.width n
        | _ => True := realifyOracleCodes_query_le (V.wellFormed n)
    let O_of (rIdx : ℕ) : ClassicalOracle :=
      D.oracle (fun m i => ((blocksOfNat (Mfn n) (Bfn (Mfn n)) rIdx).getD m []).getD i.1 false)
    have hq_len_bound (rIdx : ℕ) (q : List Bool) (hq : q.length ≤ V.width n) :
        (encIndexedDistQuery (Mfn n) (blocksOfNat (Mfn n) (Bfn (Mfn n)) rIdx) q).length ≤
          space n := by
      have hflat_le : ((blocksOfNat (Mfn n) (Bfn (Mfn n)) rIdx).flatMap
          fun b => List.replicate b.length true ++ false :: b).length ≤
          (Mfn n + 1) * (2 * Bfn (Mfn n) + 1) := by
        have hlen_each : ∀ b ∈ blocksOfNat (Mfn n) (Bfn (Mfn n)) rIdx,
            (List.replicate b.length true ++ false :: b).length ≤ 2 * Bfn (Mfn n) + 1 := by
          intro b hb
          obtain ⟨m, _, rfl⟩ := List.mem_map.mp hb
          simp only [List.length_append, List.length_replicate, List.length_cons, List.length_take]
          omega
        have h1 : ∀ (l : List (List Bool)),
            (∀ b ∈ l, (List.replicate b.length true ++ false :: b).length ≤ 2 * Bfn (Mfn n) + 1) →
            (l.flatMap fun b => List.replicate b.length true ++ false :: b).length ≤
              l.length * (2 * Bfn (Mfn n) + 1) := by
          intro l hl
          induction l with
          | nil => simp
          | cons b bs ih =>
            rw [List.flatMap_cons, List.length_append, List.length_cons]
            have hb := hl b List.mem_cons_self
            have hbs := ih fun b' hb' => hl b' (List.mem_cons_of_mem _ hb')
            nlinarith
        simpa [length_blocksOfNat] using h1 _ hlen_each
      simp only [encIndexedDistQuery_eq_append, List.length_append, List.length_replicate,
        List.length_cons]
      dsimp only [space, totR, Mfn] at hflat_le ⊢
      nlinarith
    -- Step-by-step correspondence inside a single `rIdx` iteration.
    have hinner : ∀ (rIdx : ℕ) (hrIdx : rIdx < 2 ^ totR n) (t : ℕ) (st : PathEvalState)
        (posF negF : ℕ),
        PathEvalInv (rgs n) (initReg x).length (h n) (maxPosBits n) (V.width n) st →
        posF + 1 < 2 ^ maxPosBits n → negF + 1 < 2 ^ maxPosBits n →
        execPathEval (O_of rIdx) (rgs n) (initReg x) (h n) t st = Sum.inr (posF, negF) →
        ∀ (k : ℕ) (b : Bool),
        (if hr : rIdx + 1 < 2 ^ totR n then
          M.runSteps (indexedDistOracle D) x k
            (encS (rIdx + 1, initPathEvalState (initReg x) (h n) posF negF)) = some b
         else decide (2 ^ (totR n + h n) + 2 * negF < 2 * posF) = b) →
        M.runSteps (indexedDistOracle D) x (t + k) (encS (rIdx, st)) = some b := by
      intro rIdx hrIdx t
      induction t with
      | zero => intro _ _ _ _ _ _ hc; simp [execPathEval_zero] at hc
      | succ t ih =>
        intro st posF negF hinv hpF hnF hexec k b hcont_k
        have hcur := execPathEval_mono (O_of rIdx) (rgs n) (initReg x) (h n) (t + 1) st posF negF
          hexec
        have hpres := pathEvalStep_preserves_inv hq_b hinv (by omega) (by omega)
        have henc_r : (encNat rIdx).length ≤ totR n := length_encNat_le_of_lt_two_pow hrIdx
        simp only [execPathEval_succ] at hexec
        have hbound : match (rawStep (x, (rIdx, st))).toRaw encS with
            | .next m => m.length ≤ space n
            | .query q m0 m1 =>
              q.length ≤ space n ∧ m0.length ≤ space n ∧ m1.length ≤ space n
            | .halt _ => True := by
          dsimp only [rawStep]
          cases hstep : pathEvalStep (rgs n) (initReg x) (h n) st with
          | cont st' =>
            rw [hstep] at hpres
            rcases hpres.1 with ⟨c1, c2, pc, rl, pi, sr, pl, nl⟩
            have hrl : (initReg x).length = V.width n + 1 := by simp [initReg, n]
            have hle := length_encPathEvalState_le c1 c2 pc (rl.trans hrl).le pi
              (sr.elim (fun hsr => by rw [hsr]; exact Nat.zero_le _)
                (fun hsr => (hsr.trans hrl).le)) pl nl
            simp only [StructuredAction.toRaw_next]
            rw [show encS (rIdx, st') = encPair encNat encPathEvalState (rIdx, st') from rfl,
              length_encPair]
            dsimp only [space]; omega
          | query q s0 s1 =>
            rw [hstep] at hpres
            rcases hpres with ⟨hq, h0', h1', _⟩
            have hrl : (initReg x).length = V.width n + 1 := by simp [initReg, n]
            rcases h0' with ⟨c10, c20, pc0, rl0, pi0, sr0, pl0, nl0⟩
            rcases h1' with ⟨c11, c21, pc1, rl1, pi1, sr1, pl1, nl1⟩
            have hle0 := length_encPathEvalState_le c10 c20 pc0 (rl0.trans hrl).le pi0
              (sr0.elim (fun hsr => by rw [hsr]; exact Nat.zero_le _)
                (fun hsr => (hsr.trans hrl).le))
              pl0 nl0
            have hle1 := length_encPathEvalState_le c11 c21 pc1 (rl1.trans hrl).le pi1
              (sr1.elim (fun hsr => by rw [hsr]; exact Nat.zero_le _)
                (fun hsr => (hsr.trans hrl).le))
              pl1 nl1
            refine ⟨hq_len_bound rIdx q hq, ?_, ?_⟩
            · rw [show encS (rIdx, s0) = encPair encNat encPathEvalState (rIdx, s0) from rfl,
                length_encPair]
              dsimp only [space]; omega
            · rw [show encS (rIdx, s1) = encPair encNat encPathEvalState (rIdx, s1) from rfl,
                length_encPair]
              dsimp only [space]; omega
          | done pos' neg' =>
            rw [hstep] at hexec
            obtain ⟨rfl, rfl⟩ := Sum.inr.inj hexec
            split_ifs with hr'
            · have henc_r' : (encNat (rIdx + 1)).length ≤ totR n :=
                length_encNat_le_of_lt_two_pow hr'
              have hle := length_encPathEvalState_le
                (st := initPathEvalState (initReg x) (h n) posF negF)
                (regLen := V.width n + 1) (gsLen := (rgs n).length)
                (h := h n) (maxPosBits := maxPosBits n)
                (by positivity) (by positivity) (Nat.zero_le _)
                (by simp [initPathEvalState_eq, initReg, n])
                (by simp [initPathEvalState_eq, length_bitsOfNat])
                (by simp [initPathEvalState_eq])
                (length_encNat_le_of_lt_two_pow (by simp only [initPathEvalState_eq]; omega))
                (length_encNat_le_of_lt_two_pow (by simp only [initPathEvalState_eq]; omega))
              simp only [StructuredAction.toRaw_next]
              rw [show encS (rIdx + 1, initPathEvalState (initReg x) (h n) posF negF) =
                  encPair encNat encPathEvalState
                    (rIdx + 1, initPathEvalState (initReg x) (h n) posF negF) from rfl,
                length_encPair]
              dsimp only [space]; omega
            · trivial
        have hMstep := mkStructured_step_eq encS decS space hspace_pt hpolySpace initSt hinit_pt
          hinit_len rawStep hstep_pt x (rIdx, st) hbound
        rw [Nat.succ_add]
        simp only [OracleSpaceMachine.runSteps_succ]
        rw [show M.step (x, encS (rIdx, st)) = (rawStep (x, (rIdx, st))).toRaw encS from hMstep]
        dsimp only [rawStep]
        cases hstep : pathEvalStep (rgs n) (initReg x) (h n) st with
        | done pos' neg' =>
          rw [hstep] at hexec
          obtain ⟨rfl, rfl⟩ := Sum.inr.inj hexec
          dsimp only
          by_cases hr' : rIdx + 1 < 2 ^ totR n
          · have hr'' : rIdx + 1 < 2 ^ totR x.length := hr'
            rw [ite_eq_left hr'']
            simp only [StructuredAction.toRaw_next]
            rw [dite_eq_left_of_eq_true (eq_true hr')] at hcont_k
            exact M.runSteps_mono _ _ (by omega : k ≤ t + k) hcont_k
          · have hr'' : ¬(rIdx + 1 < 2 ^ totR x.length) := hr'
            rw [ite_eq_right hr'']
            simp only [
              StructuredAction.toRaw_halt]
            rw [dite_eq_right_of_eq_false (eq_false hr')] at hcont_k
            exact congrArg some hcont_k
        | cont st' =>
          rw [hstep] at hexec hpres
          simp only [StructuredAction.toRaw_next]
          dsimp only at hexec
          exact ih st' posF negF hpres.1 hpF hnF hexec k b hcont_k
        | query q s0 s1 =>
          rw [hstep] at hexec hpres
          simp only [StructuredAction.toRaw_query]
          dsimp only at hexec
          have hidx_O : indexedDistOracle D
              (encIndexedDistQuery (Mfn n) (blocksOfNat (Mfn n) (Bfn (Mfn n)) rIdx) q) =
              O_of rIdx q :=
            indexedDistOracle_enc D (Mfn n) _ (length_blocksOfNat _ _ _) q
          rw [hidx_O]
          cases hO : O_of rIdx q
          · rw [hO] at hexec
            simp only [Bool.false_eq_true, ↓reduceIte] at hexec ⊢
            exact ih s0 posF negF hpres.2.1 hpF hnF hexec k b hcont_k
          · rw [hO] at hexec
            simp only [↓reduceIte] at hexec ⊢
            exact ih s1 posF negF hpres.2.2.1 hpF hnF hexec k b hcont_k
    -- Outer induction over remaining `rIdx` values.
    let stepPerR := 2 ^ (2 * h n) * (2 * (rgs n).length + 2)
    have houter : ∀ (rem rIdx pos₀ neg₀ : ℕ), rIdx + rem = 2 ^ totR n → 0 < rem →
        pos₀ + neg₀ + rem * 2 ^ (2 * h n) + 1 < 2 ^ maxPosBits n →
        ∃ pos neg : ℕ,
          M.runSteps (indexedDistOracle D) x (rem * stepPerR + 1)
            (encS (rIdx, initPathEvalState (initReg x) (h n) pos₀ neg₀)) =
            some (decide (2 ^ (totR n + h n) + 2 * neg < 2 * pos)) ∧
          (pos : ℤ) - (neg : ℤ) = (pos₀ : ℤ) - (neg₀ : ℤ) +
            ∑ j ∈ Finset.Ico rIdx (2 ^ totR n),
              realOracleAcceptGap (O_of j) (rgs n) (initReg x) := by
      intro rem
      induction rem with
      | zero => intro _ _ _ _ h0 _; omega
      | succ rem ih =>
        intro rIdx pos₀ neg₀ hsum _ hlim
        obtain ⟨pos1, neg1, hexec, hdiff, hcard⟩ :=
          execPathEval_full_spec (O_of rIdx) (rgs n) (initReg x) (h n) rfl pos₀ neg₀
        have hrem_nn : 0 ≤ (rem + 1) * 2 ^ (2 * h n) := Nat.zero_le _
        have hinit_inv : PathEvalInv (rgs n) (initReg x).length (h n) (maxPosBits n) (V.width n)
            (initPathEvalState (initReg x) (h n) pos₀ neg₀) :=
          ⟨by positivity, by positivity, Nat.zero_le _, rfl,
            by simp [initPathEvalState_eq, length_bitsOfNat], Or.inl rfl,
            length_encNat_le_of_lt_two_pow (by simp only [initPathEvalState_eq]; omega),
            length_encNat_le_of_lt_two_pow (by simp only [initPathEvalState_eq]; omega)⟩
        have hp1_lt : pos1 + 1 < 2 ^ maxPosBits n := by
          have : 1 * 2 ^ (2 * h n) ≤ (rem + 1) * 2 ^ (2 * h n) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        have hn1_lt : neg1 + 1 < 2 ^ maxPosBits n := by
          have : 1 * 2 ^ (2 * h n) ≤ (rem + 1) * 2 ^ (2 * h n) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        cases rem with
        | zero =>
          have hlast : ¬(rIdx + 1 < 2 ^ totR n) := by omega
          refine ⟨pos1, neg1, ?_, ?_⟩
          · rw [Nat.zero_add, one_mul]
            refine hinner rIdx (by omega) stepPerR _ pos1 neg1 hinit_inv hp1_lt hn1_lt hexec 1 _ ?_
            simp [hlast]
          · have hIco : Finset.Ico rIdx (2 ^ totR n) = {rIdx} := by
              rw [show 2 ^ totR n = rIdx + 1 by omega, Nat.Ico_succ_singleton]
            rw [hIco, Finset.sum_singleton]
            exact hdiff
        | succ rem' =>
          have hlt : rIdx + 1 < 2 ^ totR n := by omega
          have hlim' : pos1 + neg1 + (rem' + 1) * 2 ^ (2 * h n) + 1 < 2 ^ maxPosBits n := by
            have heq : (rem' + 1 + 1) * 2 ^ (2 * h n) =
                2 ^ (2 * h n) + (rem' + 1) * 2 ^ (2 * h n) := by ring
            omega
          obtain ⟨pos, neg, hnext_run, hnext_diff⟩ :=
            ih (rIdx + 1) pos1 neg1 (by omega) (Nat.succ_pos _) hlim'
          refine ⟨pos, neg, ?_, ?_⟩
          · rw [show (rem' + 1 + 1) * stepPerR + 1 = stepPerR + ((rem' + 1) * stepPerR + 1) by
              ring]
            refine hinner rIdx (by omega) stepPerR _ pos1 neg1 hinit_inv hp1_lt hn1_lt hexec _ _ ?_
            simp only [hlt, ↓reduceDIte]
            exact hnext_run
          · have hIco : ∑ j ∈ Finset.Ico rIdx (2 ^ totR n),
                realOracleAcceptGap (O_of j) (rgs n) (initReg x) =
                realOracleAcceptGap (O_of rIdx) (rgs n) (initReg x) +
                ∑ j ∈ Finset.Ico (rIdx + 1) (2 ^ totR n),
                  realOracleAcceptGap (O_of j) (rgs n) (initReg x) :=
              Finset.sum_eq_sum_Ico_succ_bot (by omega : rIdx < 2 ^ totR n) _
            rw [hIco, hnext_diff, hdiff]; ring
    have hlim0 : 0 + 0 + 2 ^ totR n * 2 ^ (2 * h n) + 1 < 2 ^ maxPosBits n := by
      dsimp only [maxPosBits]
      rw [← pow_add, pow_add _ (totR n + 2 * h n) 2]
      have : 1 ≤ 2 ^ (totR n + 2 * h n) := Nat.one_le_two_pow
      nlinarith
    obtain ⟨pos, neg, hrun0, hdiff0⟩ := houter (2 ^ totR n) 0 0 0 (Nat.zero_add _) (by positivity)
      hlim0
    rw [Nat.Ico_zero_eq_range] at hdiff0
    have hT_le : 2 ^ totR n * stepPerR + 1 ≤ M.maxSteps n := by
      have h2 : 2 * (rgs n).length + 3 ≤ 2 ^ ((rgs n).length + 3) := by
        have hlin (k : ℕ) : 2 * k + 3 ≤ 2 ^ (k + 3) := by
          induction k with
          | zero => norm_num
          | succ k ih => rw [pow_succ]; omega
        exact hlin (rgs n).length
      calc 2 ^ totR n * stepPerR + 1
          ≤ 2 ^ (totR n + 2 * h n) * (2 * (rgs n).length + 3) := by
            dsimp only [stepPerR]
            rw [← mul_assoc, ← pow_add]
            have : 1 ≤ 2 ^ (totR n + 2 * h n) := Nat.one_le_two_pow
            nlinarith
        _ ≤ 2 ^ (totR n + 2 * h n) * 2 ^ ((rgs n).length + 3) := Nat.mul_le_mul_left _ h2
        _ = 2 ^ (totR n + 2 * h n + (rgs n).length + 3) := by rw [← pow_add]; ring_nf
        _ ≤ 2 ^ (space n + 1) := Nat.pow_le_pow_right (by omega) (by
            simp only [space, pathEvalSpaceBound_eq, maxPosBits]; omega)
    have hrun := M.runSteps_mono (indexedDistOracle D) x hT_le hrun0
    -- Relate `((pos : ℝ) - neg) / 2 ^ (totR n + h n)` to `D.circuitAcceptProb V x`.
    have hprob_each (rIdx : ℕ) :
        V.acceptProb (classicalPhaseOracle (O_of rIdx)) x =
          (realOracleAcceptGap (O_of rIdx) (rgs n) (initReg x) : ℝ) / (2 ^ h n : ℝ) := by
      rw [UniformUnitaryOracleCircuitFamily.acceptProb_eq,
        oracleAcceptProb_eq_realOracleAcceptGap (V.width_pos n) (O_of rIdx) (V.wellFormed n)
          (V.le_width n)]
    have hloc : ∀ r₁ r₂, (∀ m ≤ Mfn n, r₁ m = r₂ m) →
        V.acceptProb (classicalPhaseOracle (D.oracle r₁)) x =
          V.acceptProb (classicalPhaseOracle (D.oracle r₂)) x := by
      intro r₁ r₂ hagree
      simp only [UniformUnitaryOracleCircuitFamily.acceptProb_eq, oracleAcceptProb_eq]
      rw [ofOracleCodes_congr (V.gates n) fun k hk => ?_]
      have hkM : k ≤ Mfn n := hk.trans (V.maxOracleQueryWidth_le_width n)
      apply Subtype.ext; ext y z
      rw [classicalPhaseOracle_apply, classicalPhaseOracle_apply]
      have hOeq : D.oracle r₁ (List.ofFn z) = D.oracle r₂ (List.ofFn z) :=
        D.local_dep r₁ r₂ (List.ofFn z) fun m hm => hagree m (by simp at hm; omega)
      rw [hOeq]
    have havg := sum_padded_blocks_eq_expectUpTo D (Mfn n) (Bfn (Mfn n)) (hB_ge (Mfn n))
      (fun r => V.acceptProb (classicalPhaseOracle (D.oracle r)) x) hloc
    have hacc : D.circuitAcceptProb V x = ((pos : ℝ) - (neg : ℝ)) / (2 ^ (totR n + h n) : ℝ) := by
      rw [DistributionalOracle.circuitAcceptProb_eq_expectUpTo, ← havg]
      simp only [show ∀ rIdx, V.acceptProb (classicalPhaseOracle (D.oracle (fun m i =>
          ((blocksOfNat (Mfn n) (Bfn (Mfn n)) rIdx).getD m []).getD i.1 false))) x =
          (realOracleAcceptGap (O_of rIdx) (rgs n) (initReg x) : ℝ) / (2 ^ h n : ℝ) from
        hprob_each]
      rw [← Finset.sum_div, div_div, ← pow_add]
      have hdiff' : (∑ j ∈ Finset.range (2 ^ totR n),
          (realOracleAcceptGap (O_of j) (rgs n) (initReg x) : ℝ)) = (pos : ℝ) - (neg : ℝ) := by
        have hZ : (∑ j ∈ Finset.range (2 ^ totR n),
            realOracleAcceptGap (O_of j) (rgs n) (initReg x) : ℤ) = (pos : ℤ) - (neg : ℤ) := by
          linarith
        exact_mod_cast hZ
      rw [show (Mfn n + 1) * Bfn (Mfn n) = totR n from rfl, hdiff', add_comm (h n)]
    have hdec_eq : decide (2 ^ (totR n + h n) + 2 * neg < 2 * pos) =
        decide ((1 : ℝ) / 2 < D.circuitAcceptProb V x) := by
      rw [hacc]
      have hpos2 : (0 : ℝ) < (2 ^ (totR n + h n) : ℝ) := by positivity
      apply decide_eq_decide.mpr
      constructor
      · intro hlt
        have hR : (2 ^ (totR n + h n) : ℝ) + 2 * (neg : ℝ) < 2 * (pos : ℝ) := by exact_mod_cast hlt
        rw [div_lt_div_iff₀ two_pos hpos2]
        linarith
      · intro hlt
        rw [div_lt_div_iff₀ two_pos hpos2] at hlt
        have hR : (2 ^ (totR n + h n) : ℝ) + 2 * (neg : ℝ) < 2 * (pos : ℝ) := by linarith
        exact_mod_cast hR
    rw [← hdec_eq]
    exact hrun
  refine ⟨M, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hM_spec x]
    have hgt : (1 : ℝ) / 2 < D.circuitAcceptProb V x := by
      have hpos : (0 : ℝ) < 1 / 2 ^ q.eval x.length := by positivity
      linarith [hyes x hx]
    rw [decide_eq_true hgt]
  · rw [hM_spec x]
    have hle : ¬((1 : ℝ) / 2 < D.circuitAcceptProb V x) := not_lt.mpr (hno x hx)
    rw [decide_eq_false hle]


end Papers.arxiv_2504_19470
