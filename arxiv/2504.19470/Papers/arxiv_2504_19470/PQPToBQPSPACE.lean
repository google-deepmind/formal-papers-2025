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

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Tactic.PolyTime
import Papers.arxiv_2504_19470.ClassicalOracles
import Papers.arxiv_2504_19470.DistPQPToPSPACE
import Papers.arxiv_2504_19470.Prelims
import Papers.arxiv_2504_19470.QMAToPQP
import Papers.arxiv_2504_19470.QuantumSeparation

/-!
# `PQP^U ⊆ BQPSPACE^U` (Lemma 4.2) and Theorem 1.1

This module formalizes **Lemma 4.2** and the three-part headline **Theorem 1.1** of Agarwal and
Kundu (`arXiv:2504.19470`):

* **Lemma 4.2** (`PromisePQPWithOracle_subset_PromiseBQPSPACEWithOracle`): for every quantum oracle
  `U`, `PromisePQP^U ⊆ PromiseBQPSPACE^U`, proved by a polynomial-space `OracleQTM` repeating the
  `PQP^U` circuit `N(n) = 2^{2 q(n) + 4}` times with single-qubit measurement resets and applying
  the Chernoff/Hoeffding bound (`Prelims.chernoff_upper_pmf` / `Prelims.chernoff_lower_pmf`).
* **Theorem 1.1** (`theorem_1_1`): unrelativized `PromiseQMA ⊆ PromisePolyQCPH`, classical-oracle
  `∀ O, PromiseQMA^O ⊆ PromisePolyQCPH^O`, and quantum-oracle separation `∃ U, QMA^U ⊄ polyQCPH^U`.

## Main results

* `Papers.arxiv_2504_19470.PromisePQPWithOracle_subset_PromiseBQPSPACEWithOracle`: Lemma 4.2.
* `Papers.arxiv_2504_19470.theorem_1_1`: Theorem 1.1.
-/

public section

namespace Papers.arxiv_2504_19470

open Cslib.Quantum Cslib.Quantum.GateCode Cslib.Complexity Turing.MultiTapeTM Finset

/-! ### 2. Lemma 4.2: `PromisePQP^U ⊆ PromiseBQPSPACE^U` -/

section Lemma42

/-- Classical memory state of the `BQPSPACE^U` QTM repeating a `PQP^U` circuit `N = 2^{2q+4}`
times and counting accepting iterations in binary:
`(phase, idx, round, acc)`:
- `phase = 0`: load input bit `x[idx]` onto qubit `idx` (`idx < n`)
- `phase = 1`: apply `(V.gates n)[idx]` (`idx < (V.gates n).length`)
- `phase = 2`: measure qubit `0` (if `0` → phase `4, idx=1, acc`; if `1` → phase `3, idx=0, acc+1`)
- `phase = 3`: flip qubit `idx` via `X(idx)` and advance to phase `4, idx+1`
- `phase = 4`: reset qubit `idx` (`1 ≤ idx < m`): measure `idx` (`0` → `idx+1`, `1` → phase `3`)
  When `idx = m`, if `round + 1 < N` go to `(0, 0, round + 1, acc)`, else halt with `decide (T ≤
    acc)`. -/
private abbrev PQPQTMState := (ℕ × ℕ) × (ℕ × ℕ)

private def encPQPQTMState : PQPQTMState ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair encNat encNat)

private theorem length_encNat_le_of_lt_pow {k b : ℕ} (hk : k < 2 ^ b) :
    (encNat k).length ≤ b := by
  change k.bits.length ≤ b
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr hk

/-- Bernoulli PMF on `Bool` with parameter `p ∈ [0, 1]`. -/
private noncomputable def bernPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  ⟨fun b => ENNReal.ofReal (if b then p else 1 - p), by
    have hsum : ∑ b : Bool, ENNReal.ofReal (if b then p else 1 - p) = 1 := by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hp0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]
    exact hsum ▸ hasSum_fintype (fun b : Bool => ENNReal.ofReal (if b then p else 1 - p))⟩

private theorem bernPMF_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    (bernPMF p hp0 hp1 b).toReal = if b then p else 1 - p := by
  unfold bernPMF
  dsimp only [DFunLike.coe]
  exact ENNReal.toReal_ofReal (by cases b <;> simp <;> linarith)

/-- Exact exponential bound `exp (-8) ≤ 1 / 3` from `Real.add_one_le_exp`. -/
private theorem exp_neg_eight_le_one_third : Real.exp (-8) ≤ 1 / 3 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h8 : (16 : ℝ) ≤ Real.exp 8 := by
    have hp : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
    have he4 : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h48 : Real.exp 4 ≤ Real.exp 8 := Real.exp_le_exp.mpr (by norm_num)
    norm_num at hp
    linarith
  rw [Real.exp_neg]
  have hinv : (Real.exp 8)⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h8
  linarith

private def pqpDecSt : List Bool → PQPQTMState :=
  (Decoder.pair (Decoder.pair Decoder.unary Decoder.unary)
    (Decoder.pair Decoder.nat Decoder.nat)).decode

private theorem pqpDecSt_pt : ComputableInPolyTime pqpDecSt encBits encPQPQTMState :=
  (Decoder.pair (Decoder.pair Decoder.unary Decoder.unary)
    (Decoder.pair Decoder.nat Decoder.nat)).computableInPolyTime

private theorem pqpDecSt_enc (s : PQPQTMState) : pqpDecSt (encPQPQTMState s) = s :=
  (Decoder.pair (Decoder.pair Decoder.unary Decoder.unary)
    (Decoder.pair Decoder.nat Decoder.nat)).decode_enc s

private def pqpN (q : Polynomial ℕ) (n : ℕ) : ℕ := 2 ^ (2 * q.eval n + 4)

private def pqpThresh (q : Polynomial ℕ) (n : ℕ) : ℕ :=
  2 ^ (2 * q.eval n + 3) + 2 ^ (q.eval n + 3)

private def pqpMaxIdx (V : UniformUnitaryOracleCircuitFamily) (n : ℕ) : ℕ :=
  n + (V.gates n).length + V.width n + 1

private def pqpCSpace (q : Polynomial ℕ) (V : UniformUnitaryOracleCircuitFamily) (n : ℕ) : ℕ :=
  8 * (pqpMaxIdx V n + 2 * q.eval n + 16)

private def pqpStartOfRound (V : UniformUnitaryOracleCircuitFamily) (n rnd acc : ℕ) :
    PQPQTMState :=
  if 0 < n then ((0, 0), (rnd, acc))
  else if 0 < (V.gates n).length then ((1, 0), (rnd, acc))
  else ((2, 0), (rnd, acc))

private def pqpStepFn (q : Polynomial ℕ) (V : UniformUnitaryOracleCircuitFamily)
    (p : List Bool × PQPQTMState) : QTMOperation :=
  let x := p.1
  let n := x.length
  let m := V.width n
  let gLen := (V.gates n).length
  let phase := p.2.1.1
  let idx := p.2.1.2
  let rnd := p.2.2.1
  let acc := p.2.2.2
  let afterReset (nextIdx rnd' acc' : ℕ) : PQPQTMState :=
    if nextIdx < m then ((4, nextIdx), (rnd', acc'))
    else if rnd' + 1 < pqpN q n then pqpStartOfRound V n (rnd' + 1) acc'
    else ((5, 0), (rnd' + 1, acc'))
  if phase == 0 then
    if idx < n then
      let nxt :=
        if idx + 1 < n then ((0, idx + 1), (rnd, acc))
        else if 0 < gLen then ((1, 0), (rnd, acc))
        else ((2, 0), (rnd, acc))
      if x.getD idx false then
        .applyGate (.gate (false, false, idx, [])) (encPQPQTMState nxt)
      else
        .measure idx (encPQPQTMState nxt) (encPQPQTMState nxt)
    else .halt false
  else if phase == 1 then
    if idx < gLen then
      let nxt :=
        if idx + 1 < gLen then ((1, idx + 1), (rnd, acc))
        else ((2, 0), (rnd, acc))
      let g := (V.gates n).getD idx (.gate (false, false, 0, []))
      .applyGate g (encPQPQTMState nxt)
    else .halt false
  else if phase == 2 then
    .measure 0 (encPQPQTMState (afterReset 1 rnd acc))
      (encPQPQTMState ((3, 0), (rnd, acc + 1)))
  else if phase == 3 then
    if idx < m then
      .applyGate (.gate (false, false, idx, [])) (encPQPQTMState (afterReset (idx + 1) rnd acc))
    else .halt false
  else if phase == 4 then
    if idx < m then
      .measure idx (encPQPQTMState (afterReset (idx + 1) rnd acc))
        (encPQPQTMState ((3, idx), (rnd, acc)))
    else .halt false
  else
    .halt (decide (pqpThresh q n ≤ acc))

private def pqpGuardedStep (q : Polynomial ℕ) (V : UniformUnitaryOracleCircuitFamily)
    (p : List Bool × List Bool) : QTMOperation :=
  let op := pqpStepFn q V (p.1, pqpDecSt p.2)
  let lim := pqpCSpace q V p.1.length
  match op with
  | .applyGate g nextMem =>
    if nextMem.length ≤ lim then .applyGate g nextMem else .halt false
  | .measure w m0 m1 =>
    if m0.length ≤ lim && m1.length ≤ lim then .measure w m0 m1 else .halt false
  | .halt b => .halt b

private theorem pqpCSpace_pt (q : Polynomial ℕ) (V : UniformUnitaryOracleCircuitFamily) :
    ComputableInPolyTime (pqpCSpace q V) encUnary encUnary := by
  have hq_pt : ComputableInPolyTime (fun n => q.eval n) encUnary encUnary :=
    ComputableInPolyTime.unary_eval q
  have h2q_pt : ComputableInPolyTime (fun n => 2 * q.eval n) encUnary encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hq_pt)
  have hw := V.computableInPolyTime_width
  have hgl : ComputableInPolyTime (fun n => (V.gates n).length) encUnary encUnary :=
    (ComputableInPolyTime.length_list encUnitaryOracleGateCode).comp V.computableInPolyTime_gates
  have hmax : ComputableInPolyTime (pqpMaxIdx V) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_add.comp (ComputableInPolyTime.id'.prod hgl)).prod hw)).prod
        (ComputableInPolyTime.const 1))
  exact ComputableInPolyTime.unary_mul.comp
    ((ComputableInPolyTime.const 8).prod
      (ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_add.comp (hmax.prod h2q_pt)).prod
          (ComputableInPolyTime.const 16))))

private theorem pqpInitMem_pt (V : UniformUnitaryOracleCircuitFamily) :
    ComputableInPolyTime (fun x : List Bool => encPQPQTMState (pqpStartOfRound V x.length 0 0))
      encBits encBits := by
  have hlen : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
    ComputableInPolyTime.length_bits
  have hgl : ComputableInPolyTime (fun x : List Bool => (V.gates x.length).length)
      encBits encUnary :=
    ((ComputableInPolyTime.length_list encUnitaryOracleGateCode).comp
      V.computableInPolyTime_gates).comp hlen
  have hc1 : ComputableInPolyTime (fun x : List Bool => decide (0 < x.length)) encBits encBool :=
    ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 0).prod hlen)
  have hc2 : ComputableInPolyTime (fun x : List Bool => decide (0 < (V.gates x.length).length))
      encBits encBool :=
    ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 0).prod hgl)
  have hst : ComputableInPolyTime (fun x : List Bool => pqpStartOfRound V x.length 0 0)
      encBits encPQPQTMState :=
    (hc1.ite' (ComputableInPolyTime.const (encOut := encPQPQTMState) ((0, 0), (0, 0)))
      (hc2.ite' (ComputableInPolyTime.const (encOut := encPQPQTMState) ((1, 0), (0, 0)))
        (ComputableInPolyTime.const (encOut := encPQPQTMState) ((2, 0), (0, 0))))).of_enc_eq
      fun x => by
        dsimp only [pqpStartOfRound]
        simp only [decide_eq_true_eq]
  exact (ComputableInPolyTime.of_eq (encIn := encPQPQTMState) (encOut := encBits)
    (fun _ => rfl)).comp hst

private theorem pqpGuardedStep_pt (q : Polynomial ℕ) (V : UniformUnitaryOracleCircuitFamily) :
    ComputableInPolyTime (pqpGuardedStep q V) (encPair encBits encBits) encQTMOperation := by
  have hq_pt : ComputableInPolyTime (fun n => q.eval n) encUnary encUnary :=
    ComputableInPolyTime.unary_eval q
  have h2q_pt : ComputableInPolyTime (fun n => 2 * q.eval n) encUnary encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hq_pt)
  have hN_pt : ComputableInPolyTime (pqpN q) encUnary encNat :=
    ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.unary_add.comp (h2q_pt.prod (ComputableInPolyTime.const 4)))
  have hthresh_pt : ComputableInPolyTime (pqpThresh q) encUnary encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_two_pow.comp
        (ComputableInPolyTime.unary_add.comp (h2q_pt.prod (ComputableInPolyTime.const 3))))
      (ComputableInPolyTime.binary_two_pow.comp
        (ComputableInPolyTime.unary_add.comp (hq_pt.prod (ComputableInPolyTime.const 3))))
  let encIn := encPair encBits encPQPQTMState
  have hx := ComputableInPolyTime.fst encBits encPQPQTMState
  have hst := ComputableInPolyTime.snd encBits encPQPQTMState
  have hn : ComputableInPolyTime (fun p : List Bool × PQPQTMState => p.1.length) encIn encUnary :=
    ComputableInPolyTime.length_bits.comp hx
  have hm : ComputableInPolyTime (fun p : List Bool × PQPQTMState => V.width p.1.length)
      encIn encUnary := V.computableInPolyTime_width.comp hn
  have hgs : ComputableInPolyTime (fun p : List Bool × PQPQTMState => V.gates p.1.length)
      encIn (encList encUnitaryOracleGateCode) := V.computableInPolyTime_gates.comp hn
  have hgLen :
      ComputableInPolyTime (fun p : List Bool × PQPQTMState => (V.gates p.1.length).length)
      encIn encUnary := (ComputableInPolyTime.length encUnitaryOracleGateCode).comp hgs
  have hN : ComputableInPolyTime (fun p : List Bool × PQPQTMState => pqpN q p.1.length)
      encIn encNat := hN_pt.comp hn
  have hth : ComputableInPolyTime (fun p : List Bool × PQPQTMState => pqpThresh q p.1.length)
      encIn encNat := hthresh_pt.comp hn
  have hph : ComputableInPolyTime (fun p : List Bool × PQPQTMState => p.2.1.1) encIn encUnary :=
    hst.fst'.fst'
  have hidx : ComputableInPolyTime (fun p : List Bool × PQPQTMState => p.2.1.2) encIn encUnary :=
    hst.fst'.snd'
  have hrnd : ComputableInPolyTime (fun p : List Bool × PQPQTMState => p.2.2.1) encIn encNat :=
    hst.snd'.fst'
  have hacc : ComputableInPolyTime (fun p : List Bool × PQPQTMState => p.2.2.2) encIn encNat :=
    hst.snd'.snd'
  have hconv : ComputableInPolyTime (fun s : PQPQTMState => encPQPQTMState s)
      encPQPQTMState encBits := ComputableInPolyTime.of_eq fun _ => rfl
  have hmkApply {gF : List Bool × PQPQTMState → UnitaryOracleGateCode}
      {mF : List Bool × PQPQTMState → List Bool}
      (hgF : ComputableInPolyTime gF encIn encUnitaryOracleGateCode)
      (hmF : ComputableInPolyTime mF encIn encBits) :
      ComputableInPolyTime
        (fun p => QTMOperation.applyGate (gF p) (mF p)) encIn encQTMOperation :=
    ((ComputableInPolyTime.sumInl (encPair encUnitaryOracleGateCode encBits)
      (encSum (encPair encUnary (encPair encBits encBits)) encBool)).comp
        (hgF.prod hmF)).of_enc_eq fun _ => rfl
  have hmkMeas {wF : List Bool × PQPQTMState → ℕ}
      {m0F m1F : List Bool × PQPQTMState → List Bool}
      (hwF : ComputableInPolyTime wF encIn encUnary)
      (hm0F : ComputableInPolyTime m0F encIn encBits)
      (hm1F : ComputableInPolyTime m1F encIn encBits) :
      ComputableInPolyTime (fun p => QTMOperation.measure (wF p) (m0F p) (m1F p))
        encIn encQTMOperation :=
    ((ComputableInPolyTime.sumInr (encPair encUnitaryOracleGateCode encBits)
      (encSum (encPair encUnary (encPair encBits encBits)) encBool)).comp
      ((ComputableInPolyTime.sumInl (encPair encUnary (encPair encBits encBits)) encBool).comp
        (hwF.prod (hm0F.prod hm1F)))).of_enc_eq fun _ => rfl
  have hmkHalt {bF : List Bool × PQPQTMState → Bool}
      (hbF : ComputableInPolyTime bF encIn encBool) :
      ComputableInPolyTime (fun p => QTMOperation.halt (bF p)) encIn encQTMOperation :=
    ((ComputableInPolyTime.sumInr (encPair encUnitaryOracleGateCode encBits)
      (encSum (encPair encUnary (encPair encBits encBits)) encBool)).comp
      ((ComputableInPolyTime.sumInr (encPair encUnary (encPair encBits encBits)) encBool).comp
        hbF)).of_enc_eq fun _ => rfl
  have hstart (rF aF : List Bool × PQPQTMState → ℕ)
      (hrF : ComputableInPolyTime rF encIn encNat)
      (haF : ComputableInPolyTime aF encIn encNat) :
      ComputableInPolyTime (fun p => pqpStartOfRound V p.1.length (rF p) (aF p))
        encIn encPQPQTMState := by
    have hc1 : ComputableInPolyTime (fun p : List Bool × PQPQTMState => decide (0 < p.1.length))
        encIn encBool :=
      ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 0).prod hn)
    have hc2 : ComputableInPolyTime
        (fun p : List Bool × PQPQTMState => decide (0 < (V.gates p.1.length).length))
        encIn encBool :=
      ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 0).prod hgLen)
    have hs0 : ComputableInPolyTime (fun p => (((0, 0), (rF p, aF p)) : PQPQTMState))
        encIn encPQPQTMState := (ComputableInPolyTime.const (0, 0)).prod (hrF.prod haF)
    have hs1 : ComputableInPolyTime (fun p => (((1, 0), (rF p, aF p)) : PQPQTMState))
        encIn encPQPQTMState := (ComputableInPolyTime.const (1, 0)).prod (hrF.prod haF)
    have hs2 : ComputableInPolyTime (fun p => (((2, 0), (rF p, aF p)) : PQPQTMState))
        encIn encPQPQTMState := (ComputableInPolyTime.const (2, 0)).prod (hrF.prod haF)
    exact (hc1.ite' hs0 (hc2.ite' hs1 hs2)).of_enc_eq fun p => by
      dsimp only [pqpStartOfRound]; simp only [decide_eq_true_eq]
  have hafter (niF : List Bool × PQPQTMState → ℕ)
      (hniF : ComputableInPolyTime niF encIn encUnary) :
      ComputableInPolyTime (fun p =>
        if niF p < V.width p.1.length then ((4, niF p), (p.2.2.1, p.2.2.2))
        else if p.2.2.1 + 1 < pqpN q p.1.length then
          pqpStartOfRound V p.1.length (p.2.2.1 + 1) p.2.2.2
        else ((5, 0), (p.2.2.1 + 1, p.2.2.2))) encIn encPQPQTMState := by
    have hc1 : ComputableInPolyTime (fun p => decide (niF p < V.width p.1.length))
        encIn encBool := ComputableInPolyTime.unary_lt.comp (hniF.prod hm)
    have hrp : ComputableInPolyTime (fun p : List Bool × PQPQTMState => p.2.2.1 + 1)
        encIn encNat := ComputableInPolyTime.binary_add' hrnd (ComputableInPolyTime.const 1)
    have hc2 : ComputableInPolyTime (fun p => decide (p.2.2.1 + 1 < pqpN q p.1.length))
        encIn encBool := ComputableInPolyTime.binary_lt' hrp hN
    have hb1 : ComputableInPolyTime (fun p => (((4, niF p), (p.2.2.1, p.2.2.2)) : PQPQTMState))
        encIn encPQPQTMState := ((ComputableInPolyTime.const 4).prod hniF).prod (hrnd.prod hacc)
    have hb2 := hstart _ _ hrp hacc
    have hb3 : ComputableInPolyTime (fun p => (((5, 0), (p.2.2.1 + 1, p.2.2.2)) : PQPQTMState))
        encIn encPQPQTMState := (ComputableInPolyTime.const (5, 0)).prod (hrp.prod hacc)
    exact (hc1.ite' hb1 (hc2.ite' hb2 hb3)).of_enc_eq fun p => by
      simp only [decide_eq_true_eq]
  have hX_gate : ComputableInPolyTime
      (fun p : List Bool × PQPQTMState => UnitaryOracleGateCode.gate (false, false, p.2.1.2, []))
      encIn encUnitaryOracleGateCode :=
    computableInPolyTime_unitaryOracleGateCode_gate
      ((ComputableInPolyTime.const false).prod
        ((ComputableInPolyTime.const false).prod (hidx.prod (ComputableInPolyTime.const []))))
  have hb0 : ComputableInPolyTime (fun p : List Bool × PQPQTMState =>
      if p.2.1.2 < p.1.length then
        let nxt :=
          if p.2.1.2 + 1 < p.1.length then ((0, p.2.1.2 + 1), (p.2.2.1, p.2.2.2))
          else if 0 < (V.gates p.1.length).length then ((1, 0), (p.2.2.1, p.2.2.2))
          else ((2, 0), (p.2.2.1, p.2.2.2))
        if p.1.getD p.2.1.2 false then
          QTMOperation.applyGate (.gate (false, false, p.2.1.2, [])) (encPQPQTMState nxt)
        else QTMOperation.measure p.2.1.2 (encPQPQTMState nxt) (encPQPQTMState nxt)
      else QTMOperation.halt false) encIn encQTMOperation := by
    have hc0 :
        ComputableInPolyTime (fun p : List Bool × PQPQTMState => decide (p.2.1.2 < p.1.length))
        encIn encBool := ComputableInPolyTime.unary_lt.comp (hidx.prod hn)
    have hidx1 : ComputableInPolyTime (fun p : List Bool × PQPQTMState => p.2.1.2 + 1)
        encIn encUnary :=
      ComputableInPolyTime.unary_add.comp (hidx.prod (ComputableInPolyTime.const 1))
    have hc1 : ComputableInPolyTime
        (fun p : List Bool × PQPQTMState => decide (p.2.1.2 + 1 < p.1.length))
        encIn encBool := ComputableInPolyTime.unary_lt.comp (hidx1.prod hn)
    have hc2 : ComputableInPolyTime
        (fun p : List Bool × PQPQTMState => decide (0 < (V.gates p.1.length).length))
        encIn encBool :=
      ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 0).prod hgLen)
    have hnxt : ComputableInPolyTime (fun p : List Bool × PQPQTMState =>
        if p.2.1.2 + 1 < p.1.length then ((0, p.2.1.2 + 1), (p.2.2.1, p.2.2.2))
        else if 0 < (V.gates p.1.length).length then ((1, 0), (p.2.2.1, p.2.2.2))
        else ((2, 0), (p.2.2.1, p.2.2.2))) encIn encPQPQTMState :=
      (hc1.ite' (((ComputableInPolyTime.const (encOut := encUnary) 0).prod hidx1).prod
          (hrnd.prod hacc))
        (hc2.ite'
          ((ComputableInPolyTime.const (encOut := encPair encUnary encUnary) (1, 0)).prod
            (hrnd.prod hacc))
          ((ComputableInPolyTime.const (encOut := encPair encUnary encUnary) (2, 0)).prod
            (hrnd.prod hacc)))).of_enc_eq fun p => by
        simp only [decide_eq_true_eq]; rfl
    have hbit : ComputableInPolyTime (fun p : List Bool × PQPQTMState => p.1.getD p.2.1.2 false)
        encIn encBool := ComputableInPolyTime.bitsGetDWithInput hx hidx false
    have hinner := hbit.ite' (hmkApply hX_gate (hconv.comp hnxt))
      (hmkMeas hidx (hconv.comp hnxt) (hconv.comp hnxt))
    exact (hc0.ite' hinner (hmkHalt (ComputableInPolyTime.const false))).of_enc_eq fun p => by
      simp only [Function.comp_def, decide_eq_true_eq]
  have hb1 : ComputableInPolyTime (fun p : List Bool × PQPQTMState =>
      if p.2.1.2 < (V.gates p.1.length).length then
        let nxt :=
          if p.2.1.2 + 1 < (V.gates p.1.length).length then ((1, p.2.1.2 + 1), (p.2.2.1, p.2.2.2))
          else ((2, 0), (p.2.2.1, p.2.2.2))
        QTMOperation.applyGate ((V.gates p.1.length).getD p.2.1.2 (.gate (false, false, 0, [])))
          (encPQPQTMState nxt)
      else QTMOperation.halt false) encIn encQTMOperation := by
    have hc0 : ComputableInPolyTime
        (fun p : List Bool × PQPQTMState => decide (p.2.1.2 < (V.gates p.1.length).length))
        encIn encBool := ComputableInPolyTime.unary_lt.comp (hidx.prod hgLen)
    have hidx1 : ComputableInPolyTime (fun p : List Bool × PQPQTMState => p.2.1.2 + 1)
        encIn encUnary :=
      ComputableInPolyTime.unary_add.comp (hidx.prod (ComputableInPolyTime.const 1))
    have hc1 : ComputableInPolyTime
        (fun p : List Bool × PQPQTMState => decide (p.2.1.2 + 1 < (V.gates p.1.length).length))
        encIn encBool := ComputableInPolyTime.unary_lt.comp (hidx1.prod hgLen)
    have hnxt : ComputableInPolyTime (fun p : List Bool × PQPQTMState =>
        if p.2.1.2 + 1 < (V.gates p.1.length).length then ((1, p.2.1.2 + 1), (p.2.2.1, p.2.2.2))
        else ((2, 0), (p.2.2.1, p.2.2.2))) encIn encPQPQTMState :=
      (hc1.ite' (((ComputableInPolyTime.const (encOut := encUnary) 1).prod hidx1).prod
          (hrnd.prod hacc))
        ((ComputableInPolyTime.const (encOut := encPair encUnary encUnary) (2, 0)).prod
          (hrnd.prod hacc))).of_enc_eq fun p => by
        simp only [decide_eq_true_eq]; rfl
    have hget := ComputableInPolyTime.listGetDWithInput (encA := encUnitaryOracleGateCode)
      hgs hidx (.gate (false, false, 0, []))
    exact (hc0.ite' (hmkApply hget (hconv.comp hnxt))
      (hmkHalt (ComputableInPolyTime.const false))).of_enc_eq fun p => by
      simp only [Function.comp_def, decide_eq_true_eq]
  have hb2 : ComputableInPolyTime (fun p : List Bool × PQPQTMState =>
      QTMOperation.measure 0
        (encPQPQTMState (if 1 < V.width p.1.length then ((4, 1), (p.2.2.1, p.2.2.2))
          else if p.2.2.1 + 1 < pqpN q p.1.length then
            pqpStartOfRound V p.1.length (p.2.2.1 + 1) p.2.2.2
          else ((5, 0), (p.2.2.1 + 1, p.2.2.2))))
        (encPQPQTMState ((3, 0), (p.2.2.1, p.2.2.2 + 1)))) encIn encQTMOperation := by
    have ha1 := hafter (fun _ => 1) (ComputableInPolyTime.const 1)
    have hacc1 : ComputableInPolyTime (fun p : List Bool × PQPQTMState => p.2.2.2 + 1)
        encIn encNat := ComputableInPolyTime.binary_add' hacc (ComputableInPolyTime.const 1)
    have hm1 : ComputableInPolyTime
        (fun p : List Bool × PQPQTMState => (((3, 0), (p.2.2.1, p.2.2.2 + 1)) : PQPQTMState))
        encIn encPQPQTMState := (ComputableInPolyTime.const (3, 0)).prod (hrnd.prod hacc1)
    exact hmkMeas (ComputableInPolyTime.const 0) (hconv.comp ha1) (hconv.comp hm1)
  have hidx1 : ComputableInPolyTime (fun p : List Bool × PQPQTMState => p.2.1.2 + 1)
      encIn encUnary :=
    ComputableInPolyTime.unary_add.comp (hidx.prod (ComputableInPolyTime.const 1))
  have ha_next := hafter (fun p => p.2.1.2 + 1) hidx1
  have hidx_lt_m : ComputableInPolyTime
      (fun p : List Bool × PQPQTMState => decide (p.2.1.2 < V.width p.1.length))
      encIn encBool := ComputableInPolyTime.unary_lt.comp (hidx.prod hm)
  have hb3 : ComputableInPolyTime (fun p : List Bool × PQPQTMState =>
      if p.2.1.2 < V.width p.1.length then
        QTMOperation.applyGate (.gate (false, false, p.2.1.2, []))
          (encPQPQTMState (if p.2.1.2 + 1 < V.width p.1.length then
              ((4, p.2.1.2 + 1), (p.2.2.1, p.2.2.2))
            else if p.2.2.1 + 1 < pqpN q p.1.length then
              pqpStartOfRound V p.1.length (p.2.2.1 + 1) p.2.2.2
            else ((5, 0), (p.2.2.1 + 1, p.2.2.2))))
      else QTMOperation.halt false) encIn encQTMOperation :=
    (hidx_lt_m.ite' (hmkApply hX_gate (hconv.comp ha_next))
      (hmkHalt (ComputableInPolyTime.const false))).of_enc_eq fun p => by
      simp only [Function.comp_def, decide_eq_true_eq]
  have hb4 : ComputableInPolyTime (fun p : List Bool × PQPQTMState =>
      if p.2.1.2 < V.width p.1.length then
        QTMOperation.measure p.2.1.2
          (encPQPQTMState (if p.2.1.2 + 1 < V.width p.1.length then
              ((4, p.2.1.2 + 1), (p.2.2.1, p.2.2.2))
            else if p.2.2.1 + 1 < pqpN q p.1.length then
              pqpStartOfRound V p.1.length (p.2.2.1 + 1) p.2.2.2
            else ((5, 0), (p.2.2.1 + 1, p.2.2.2))))
          (encPQPQTMState ((3, p.2.1.2), (p.2.2.1, p.2.2.2)))
      else QTMOperation.halt false) encIn encQTMOperation := by
    have hm1 : ComputableInPolyTime
        (fun p : List Bool × PQPQTMState => (((3, p.2.1.2), (p.2.2.1, p.2.2.2)) : PQPQTMState))
        encIn encPQPQTMState :=
      ((ComputableInPolyTime.const 3).prod hidx).prod (hrnd.prod hacc)
    exact (hidx_lt_m.ite' (hmkMeas hidx (hconv.comp ha_next) (hconv.comp hm1))
      (hmkHalt (ComputableInPolyTime.const false))).of_enc_eq fun p => by
      simp only [Function.comp_def, decide_eq_true_eq]
  have hb5 : ComputableInPolyTime
      (fun p : List Bool × PQPQTMState => QTMOperation.halt (decide (pqpThresh q p.1.length ≤
        p.2.2.2)))
      encIn encQTMOperation := hmkHalt (ComputableInPolyTime.binary_le' hth hacc)
  have hpeq (k : ℕ) : ComputableInPolyTime (fun p : List Bool × PQPQTMState => p.2.1.1 == k)
      encIn encBool :=
    (hph.decide_eq' (ComputableInPolyTime.const k)).of_enc_eq fun p =>
      congrArg encBool (by by_cases h : p.2.1.1 = k <;> simp [h])
  have hstepFn_pt : ComputableInPolyTime (pqpStepFn q V) encIn encQTMOperation :=
    ((hpeq 0).ite' hb0 ((hpeq 1).ite' hb1 ((hpeq 2).ite' hb2 ((hpeq 3).ite' hb3
      ((hpeq 4).ite' hb4 hb5))))).of_enc_eq fun p => by
      dsimp only [pqpStepFn]
  let encRaw := encPair encBits encBits
  have hraw_x := ComputableInPolyTime.fst encBits encBits
  have hraw_m := ComputableInPolyTime.snd encBits encBits
  have hop_pt :
      ComputableInPolyTime (fun p : List Bool × List Bool => pqpStepFn q V (p.1, pqpDecSt p.2))
      encRaw encQTMOperation := hstepFn_pt.comp (hraw_x.prod (pqpDecSt_pt.comp hraw_m))
  have hlim_pt : ComputableInPolyTime (fun p : List Bool × List Bool => pqpCSpace q V p.1.length)
      encRaw encUnary :=
    (pqpCSpace_pt q V).comp (ComputableInPolyTime.length_bits.comp hraw_x)
  let encG := encPair encUnitaryOracleGateCode encBits
  let encM := encPair encUnary (encPair encBits encBits)
  let encOpSum := encSum encG (encSum encM encBool)
  have hop_sum : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        match pqpStepFn q V (p.1, pqpDecSt p.2) with
        | .applyGate g m => Sum.inl (g, m)
        | .measure w m0 m1 => Sum.inr (Sum.inl (w, m0, m1))
        | .halt b => Sum.inr (Sum.inr b))
      encRaw encOpSum :=
    hop_pt.of_enc_eq fun p => by
      cases pqpStepFn q V (p.1, pqpDecSt p.2) <;> rfl
  have hguard_apply : ComputableInPolyTime
      (fun r : ℕ × (UnitaryOracleGateCode × List Bool) =>
        if r.2.2.length ≤ r.1 then QTMOperation.applyGate r.2.1 r.2.2 else QTMOperation.halt false)
      (encPair encUnary encG) encQTMOperation := by
    have h1 := ComputableInPolyTime.fst encUnary encG
    have h2 := ComputableInPolyTime.snd encUnary encG
    have hle := ComputableInPolyTime.unary_le.comp
      ((ComputableInPolyTime.length_bits.comp h2.snd').prod h1)
    have ha : ComputableInPolyTime
        (fun r : ℕ × (UnitaryOracleGateCode × List Bool) => QTMOperation.applyGate r.2.1 r.2.2)
        (encPair encUnary encG) encQTMOperation :=
      ((ComputableInPolyTime.sumInl encG (encSum encM encBool)).comp h2).of_enc_eq fun _ => rfl
    exact (hle.ite' ha (ComputableInPolyTime.const (QTMOperation.halt false))).of_enc_eq
      fun _ => by simp
  have hguard_meas : ComputableInPolyTime
      (fun r : ℕ × (ℕ × List Bool × List Bool) =>
        if r.2.2.1.length ≤ r.1 && r.2.2.2.length ≤ r.1 then
          QTMOperation.measure r.2.1 r.2.2.1 r.2.2.2
        else QTMOperation.halt false)
      (encPair encUnary encM) encQTMOperation := by
    have h1 := ComputableInPolyTime.fst encUnary encM
    have h2 := ComputableInPolyTime.snd encUnary encM
    have hle0 := ComputableInPolyTime.unary_le.comp
      ((ComputableInPolyTime.length_bits.comp h2.snd'.fst').prod h1)
    have hle1 := ComputableInPolyTime.unary_le.comp
      ((ComputableInPolyTime.length_bits.comp h2.snd'.snd').prod h1)
    have hcond := ComputableInPolyTime.bool_and.comp (hle0.prod hle1)
    have hm' : ComputableInPolyTime
        (fun r : ℕ × (ℕ × List Bool × List Bool) => QTMOperation.measure r.2.1 r.2.2.1 r.2.2.2)
        (encPair encUnary encM) encQTMOperation :=
      ((ComputableInPolyTime.sumInr encG (encSum encM encBool)).comp
        ((ComputableInPolyTime.sumInl encM encBool).comp h2)).of_enc_eq fun _ => rfl
    exact (hcond.ite' hm' (ComputableInPolyTime.const (QTMOperation.halt false))).of_enc_eq
      fun _ => by simp
  have hguard_halt : ComputableInPolyTime
      (fun r : ℕ × Bool => QTMOperation.halt r.2)
      (encPair encUnary encBool) encQTMOperation :=
    ((ComputableInPolyTime.sumInr encG (encSum encM encBool)).comp
      ((ComputableInPolyTime.sumInr encM encBool).comp
        (ComputableInPolyTime.snd encUnary encBool))).of_enc_eq fun _ => rfl
  have helim1 := ComputableInPolyTime.sumElimSnd
    (left := fun (lim : ℕ) (m : ℕ × List Bool × List Bool) =>
      if m.2.1.length ≤ lim && m.2.2.length ≤ lim then QTMOperation.measure m.1 m.2.1 m.2.2
      else QTMOperation.halt false)
    (right := fun (_ : ℕ) (b : Bool) => QTMOperation.halt b)
    hguard_meas hguard_halt
  have helim2 := ComputableInPolyTime.sumElimSnd
    (left := fun (lim : ℕ) (g : UnitaryOracleGateCode × List Bool) =>
      if g.2.length ≤ lim then QTMOperation.applyGate g.1 g.2 else QTMOperation.halt false)
    (right := fun (lim : ℕ) (s : (ℕ × List Bool × List Bool) ⊕ Bool) =>
      s.elim (fun m => if m.2.1.length ≤ lim && m.2.2.length ≤ lim then
          QTMOperation.measure m.1 m.2.1 m.2.2 else QTMOperation.halt false)
        (fun b => QTMOperation.halt b))
    hguard_apply helim1
  exact (helim2.comp (hlim_pt.prod hop_sum)).of_enc_eq fun p => by
    dsimp only [Function.comp_def, pqpGuardedStep]
    cases pqpStepFn q V (p.1, pqpDecSt p.2) <;> simp

private theorem pqp_chernoff_exp_bound (m : ℕ) :
    Real.exp (-2 * ((2 : ℝ) ^ (m + 3)) ^ 2 / ((2 ^ (2 * m + 4) : ℕ) : ℝ)) ≤ 1 / 3 := by
  have hval : -2 * ((2 : ℝ) ^ (m + 3)) ^ 2 / ((2 ^ (2 * m + 4) : ℕ) : ℝ) = -8 := by
    have hN_eq : ((2 ^ (2 * m + 4) : ℕ) : ℝ) = (2 : ℝ) ^ (2 * m + 4) := by push_cast; rfl
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * m + 4) := by positivity
    rw [hN_eq, ← pow_mul]
    have h1 : (2 : ℝ) ^ ((m + 3) * 2) = 4 * (2 : ℝ) ^ (2 * m + 4) := by
      rw [show (m + 3) * 2 = (2 * m + 4) + 2 by omega, pow_add]; ring
    rw [h1]; field_simp [hpos.ne']; ring
  rw [hval]; exact exp_neg_eight_le_one_third

private theorem bernPMF_pi_filter_eq (N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : (Fin N → Bool) → Prop) [DecidablePred P] :
    ∑ ω : Fin N → Bool with P ω, ∏ j : Fin N, (if ω j then p else 1 - p) =
      ((Cslib.Probability.PMF.pi fun _ : Fin N => bernPMF p hp0 hp1).toOuterMeasure
        {ω | P ω}).toReal := by
  rw [PMF.toOuterMeasure_apply_fintype,
    ENNReal.toReal_sum fun _ _ => by
      simp only [Set.indicator]; split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Set.indicator, Set.mem_ofPred_eq]
  split_ifs with hω
  · rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun j _ => (bernPMF_toReal p hp0 hp1 (ω j)).symm
  · simp

private theorem pmf_pi_toOuterMeasure_ne_top {N : ℕ} (bp : PMF Bool) (S : Set (Fin N → Bool)) :
    (Cslib.Probability.PMF.pi fun _ : Fin N => bp).toOuterMeasure S ≠ ⊤ := by
  rw [PMF.toOuterMeasure_apply_fintype]
  exact ENNReal.sum_ne_top.mpr fun _ _ => by
    simp only [Set.indicator]; split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top

/-- **Lemma 4.2**: For every quantum oracle `U`, `PromisePQP^U ⊆ PromiseBQPSPACE^U`. -/
theorem PromisePQPWithOracle_subset_PromiseBQPSPACEWithOracle (U : QuantumOracle) :
    PromisePQPWithOracle U ⊆ PromiseBQPSPACEWithOracle U := by
  rintro L ⟨q, V, hyes, hno⟩
  let qn (n : ℕ) : ℕ := q.eval n
  let N (n : ℕ) : ℕ := pqpN q n
  let thresh (n : ℕ) : ℕ := pqpThresh q n
  let roundSteps (n : ℕ) : ℕ := n + (V.gates n).length + 2 * V.width n + 2
  let maxIdx (n : ℕ) : ℕ := pqpMaxIdx V n
  let cSpace (n : ℕ) : ℕ := pqpCSpace q V n
  let startOfRound (n rnd acc : ℕ) : PQPQTMState := pqpStartOfRound V n rnd acc
  let stepFn := pqpStepFn q V
  let guardedStep := pqpGuardedStep q V
  have hcSpace_poly : ∃ P : Polynomial ℕ, ∀ n, cSpace n ≤ P.eval n := by
    obtain ⟨c, d, hcd⟩ := (pqpCSpace_pt q V).polyBounded_length.exists_le
    refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ d, fun n => ?_⟩
    have h1 := hcd n; simp only [encUnary_apply, List.length_replicate] at h1
    simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X] using h1
  have hqSpace_poly : ∃ P : Polynomial ℕ, ∀ n, V.width n ≤ P.eval n := by
    obtain ⟨c, d, hcd⟩ := V.exists_width_polyBound
    refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ d, fun n => ?_⟩
    simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X] using hcd n
  obtain ⟨cg, dg, hcg⟩ := V.exists_gateCount_polyBound
  obtain ⟨cw, dw, hcw⟩ := V.exists_width_polyBound
  let P_round : Polynomial ℕ :=
    Polynomial.X + Polynomial.C cg * (Polynomial.X + 1) ^ dg +
      Polynomial.C (2 * cw) * (Polynomial.X + 1) ^ dw + Polynomial.C 3
  let timeExpPoly : Polynomial ℕ := Polynomial.C 2 * q + Polynomial.C 4 + P_round
  have hround_le (n : ℕ) : roundSteps n + 1 ≤ P_round.eval n := by
    have h1 := hcg n
    have h2 := hcw n
    dsimp only [roundSteps, P_round]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
    linarith
  have hsteps_le (n : ℕ) : N n * roundSteps n + 1 ≤ 2 ^ (timeExpPoly.eval n) := by
    have hN_pos : 1 ≤ N n := by dsimp only [N, pqpN]; exact Nat.one_le_two_pow
    have hr_pow : roundSteps n + 1 ≤ 2 ^ (P_round.eval n) :=
      (hround_le n).trans (Nat.lt_pow_self (by norm_num : 1 < 2)).le
    calc N n * roundSteps n + 1
        ≤ N n * roundSteps n + N n := Nat.add_le_add_left hN_pos _
      _ = N n * (roundSteps n + 1) := by ring
      _ ≤ 2 ^ (2 * q.eval n + 4) * 2 ^ (P_round.eval n) :=
          Nat.mul_le_mul_left _ hr_pow
      _ = 2 ^ (timeExpPoly.eval n) := by
          rw [← pow_add]
          congr 1
          dsimp only [timeExpPoly]
          simp [Polynomial.eval_add, Polynomial.eval_mul]
  have hstate_len (n phase idx rnd acc : ℕ) (hph : phase ≤ 5) (hidx : idx ≤ maxIdx n)
      (hrnd : rnd ≤ N n) (hacc : acc ≤ N n) :
      (encPQPQTMState ((phase, idx), (rnd, acc))).length ≤ cSpace n := by
    have hN_lt : N n < 2 ^ (2 * qn n + 5) := by
      dsimp only [N, pqpN, qn]
      exact Nat.pow_lt_pow_right (by omega) (by omega)
    have hlt_r : rnd < 2 ^ (2 * qn n + 5) := lt_of_le_of_lt hrnd hN_lt
    have hlt_a : acc < 2 ^ (2 * qn n + 5) := lt_of_le_of_lt hacc hN_lt
    have hr := length_encNat_le_of_lt_pow hlt_r
    have ha := length_encNat_le_of_lt_pow hlt_a
    have h1 : (encPQPQTMState ((phase, idx), (rnd, acc))).length =
        2 * (encPair encUnary encUnary (phase, idx)).length + 1 +
          (encPair encNat encNat (rnd, acc)).length := length_encPair _
    have h2 : (encPair encUnary encUnary (phase, idx)).length =
        2 * phase + 1 + idx := by
      rw [length_encPair]; simp [encUnary_apply]
    have h3 : (encPair encNat encNat (rnd, acc)).length =
        2 * (encNat rnd).length + 1 + (encNat acc).length := length_encPair _
    dsimp only [cSpace, pqpCSpace, maxIdx, qn] at *
    omega
  let M : OracleQTM :=
    { classicalSpace := cSpace
      quantumSpace := V.width
      initMem := fun x => encPQPQTMState (startOfRound x.length 0 0)
      step := guardedStep
      timeBoundExp := timeExpPoly
      computableInPolyTime_classicalSpace := pqpCSpace_pt q V
      computableInPolyTime_quantumSpace := V.computableInPolyTime_width
      computableInPolyTime_initMem := pqpInitMem_pt V
      computableInPolyTime_step := pqpGuardedStep_pt q V
      polyClassicalSpace := hcSpace_poly
      polyQuantumSpace := hqSpace_poly
      initMem_len := fun x => by
        dsimp only [startOfRound, pqpStartOfRound]
        split_ifs <;> exact hstate_len x.length _ 0 0 0 (by omega) (by omega)
          (Nat.zero_le _) (Nat.zero_le _)
      step_wf := fun x mem _ => by
        dsimp only [guardedStep, pqpGuardedStep]
        have hwf_raw : match pqpStepFn q V (x, pqpDecSt mem) with
            | .applyGate g _ => g.WellFormed (V.width x.length)
            | .measure w _ _ => w < V.width x.length
            | .halt _ => True := by
          have hm0 := V.width_pos x.length
          have hle := V.le_width x.length
          dsimp only [pqpStepFn]
          by_cases h0 : (pqpDecSt mem).1.1 = 0
          · simp only [h0, beq_self_eq_true, ↓reduceIte]
            by_cases hi : (pqpDecSt mem).1.2 < x.length
            · rw [ite_eq_left hi]
              cases x.getD (pqpDecSt mem).1.2 false
              · simp only [Bool.false_eq_true, ↓reduceIte]; omega
              · simp only [↓reduceIte]
                change GateCode.WellFormed (V.width x.length) (false, (pqpDecSt mem).1.2, [])
                simp [WellFormed]; omega
            · rw [ite_eq_right hi]; trivial
          · rw [ite_eq_right (by simpa [beq_iff_eq] using h0)]
            by_cases h1 : (pqpDecSt mem).1.1 = 1
            · simp only [h1, beq_self_eq_true, ↓reduceIte]
              by_cases hi : (pqpDecSt mem).1.2 < (V.gates x.length).length
              · rw [ite_eq_left hi, List.getD_eq_getElem _ _ hi]
                exact V.wellFormed x.length _ (List.getElem_mem hi)
              · rw [ite_eq_right hi]; trivial
            · rw [ite_eq_right (by simpa [beq_iff_eq] using h1)]
              by_cases h2 : (pqpDecSt mem).1.1 = 2
              · simp only [h2, beq_self_eq_true, ↓reduceIte]; exact hm0
              · rw [ite_eq_right (by simpa [beq_iff_eq] using h2)]
                by_cases h3 : (pqpDecSt mem).1.1 = 3
                · simp only [h3, beq_self_eq_true, ↓reduceIte]
                  by_cases hi : (pqpDecSt mem).1.2 < V.width x.length
                  · rw [ite_eq_left hi]
                    change GateCode.WellFormed (V.width x.length) (false, (pqpDecSt mem).1.2, [])
                    simp [WellFormed]; omega
                  · rw [ite_eq_right hi]; trivial
                · rw [ite_eq_right (by simpa [beq_iff_eq] using h3)]
                  by_cases h4 : (pqpDecSt mem).1.1 = 4
                  · simp only [h4, beq_self_eq_true, ↓reduceIte]
                    by_cases hi : (pqpDecSt mem).1.2 < V.width x.length
                    · rw [ite_eq_left hi]; exact hi
                    · rw [ite_eq_right hi]; trivial
                  · rw [ite_eq_right (by simpa [beq_iff_eq] using h4)]; trivial
        cases h : pqpStepFn q V (x, pqpDecSt mem) with
        | applyGate g nm =>
          rw [h] at hwf_raw
          dsimp only; split_ifs with hl
          · exact ⟨hwf_raw, hl⟩
          · trivial
        | measure w m0 m1 =>
          rw [h] at hwf_raw
          dsimp only; split_ifs with hl
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
            exact ⟨hwf_raw, hl.1, hl.2⟩
          · trivial
        | halt b => trivial }
  -- Exact acceptance probability of `M` on any input `x`:
  have hM_prob (x : List Bool) :
      let n := x.length
      let p := V.acceptProb U x
      M.acceptProb U x =
        ∑ ω : Fin (N n) → Bool with thresh n ≤ (univ.filter fun j => ω j = true).card,
          ∏ j : Fin (N n), if ω j then p else 1 - p := by
    intro n p
    set m := V.width n
    set gLen := (V.gates n).length
    have hm0 : 0 < m := V.width_pos n
    have hle : n ≤ m := V.le_width n
    -- Helper: unguarded step equals `stepFn` whenever encoded states fit in `cSpace n`.
    have hstep_eq (st : PQPQTMState)
        (hfit : match stepFn (x, st) with
          | .applyGate _ nm => nm.length ≤ cSpace n
          | .measure _ m0 m1 => m0.length ≤ cSpace n ∧ m1.length ≤ cSpace n
          | .halt _ => True) :
        M.step (x, encPQPQTMState st) = stepFn (x, st) := by
      change guardedStep (x, encPQPQTMState st) = stepFn (x, st)
      dsimp only [guardedStep, pqpGuardedStep, stepFn] at hfit ⊢
      rw [pqpDecSt_enc]
      cases h : pqpStepFn q V (x, st) with
      | applyGate g nm =>
        rw [h] at hfit
        exact ite_eq_left hfit
      | measure w m0 m1 =>
        rw [h] at hfit
        exact ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hfit)
      | halt b => rfl
    -- Helper: any state whose qubits are all `0` is a scalar multiple of `ket (fun _ => false)`.
    have heval_zero_state (fuel : ℕ) (mem : List Bool) (ψ : Qubits m)
        (hψ : ∀ y : Fin m → Bool, (∃ j : Fin m, y j = true) → ψ.ofLp y = 0) :
        M.evalProb U x fuel mem ψ =
          ‖ψ‖ ^ 2 * M.evalProb U x fuel mem (ket fun _ => false) := by
      have hEq : ψ = ψ.ofLp (fun _ => false) • ket (fun _ => false) := by
        ext y
        rw [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul]
        by_cases hy : y = fun _ => false
        · subst hy; simp
        · rw [ite_eq_right hy, mul_zero]
          have hex : ∃ j : Fin m, y j = true := by
            by_contra hall; push Not at hall
            exact hy (funext fun j => Bool.eq_false_iff.mpr (hall j))
          exact hψ y hex
      have hnorm : ‖ψ‖ ^ 2 = ‖ψ.ofLp (fun _ => false)‖ ^ 2 := by
        conv_lhs => rw [hEq, norm_smul, norm_ket, mul_one]
      rw [hnorm]
      conv_lhs => rw [hEq]
      exact M.evalProb_smul U x fuel mem (ψ.ofLp fun _ => false) (ket fun _ => false)
    -- Helper: applying `X(idx)` flips bit `idx` on `projWire idx true ψ`, zeroing bit `idx`
    -- while preserving zero bits on `< idx` and preserving squared norm.
    have hX_zero (idx : ℕ) (hidx : idx < m) (ψ : Qubits m)
        (hψ : ∀ y : Fin m → Bool, (∃ j : Fin m, j.1 < idx ∧ y j = true) → ψ.ofLp y = 0) :
        ∀ y : Fin m → Bool, (∃ j : Fin m, j.1 < idx + 1 ∧ y j = true) →
          (OracleQTM.evalGate U (.gate (false, false, idx, []))
            (projWire ⟨idx, hidx⟩ true ψ)).ofLp y = 0 := by
      have hclX : IsClassical m [(false, idx, [])] := by
        intro g hg; obtain rfl := List.mem_singleton.mp hg
        exact ⟨rfl, by simp [WellFormed, hidx]⟩
      have hevalX (φ : Qubits m) :
          OracleQTM.evalGate U (.gate (false, false, idx, [])) φ =
            (Circuit.ofCodes m [(false, idx, [])]).eval φ := by
        have hpg : GateCode.toPlacedGate? m (false, idx, []) =
            some ⟨1, Gate.not, ⟨![⟨idx, hidx⟩], fun i j _ => Subsingleton.elim i j⟩⟩ := by
          simp [GateCode.toPlacedGate?, hidx]
        simp only [OracleQTM.evalGate_eq, UnitaryOracleGateCode.toPlacedGate?_gate,
          PhaseGateCode.toPlacedGate?, Circuit.ofCodes, List.filterMap_cons, List.filterMap_nil,
          hpg, Circuit.eval_cons, Circuit.eval_nil]
      intro y ⟨j, hj1, hj2⟩
      rw [hevalX, Circuit.eval_ofCodes_apply hclX, projWire_apply]
      have hun : classicalUnrun [(false, idx, [])] y =
          Function.update y ⟨idx, hidx⟩ (!y ⟨idx, hidx⟩) := by
        refine funext_readBit fun q => ?_
        rw [classicalUnrun_cons, classicalUnrun_nil, readBit_classicalStep]
        simp only [target_mk, controls_mk, List.all_nil, Bool.and_true, hidx, and_true]
        by_cases hq : q = idx
        · subst hq
          rw [readBit_of_lt _ hidx, readBit_of_lt _ hidx, Function.update_self]
          simp
        · simp only [hq, decide_false, Bool.xor_false]
          by_cases hqm : q < m
          · rw [readBit_of_lt _ hqm, readBit_of_lt _ hqm,
              Function.update_of_ne fun h => hq (congrArg Fin.val h)]
          · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
      rw [hun]
      by_cases hji : j.1 = idx
      · have hje : j = ⟨idx, hidx⟩ := Fin.ext hji
        subst hje; simp [hj2]
      · split_ifs
        · exact hψ _ ⟨j, by omega, by
            rwa [Function.update_of_ne fun h => hji (congrArg Fin.val h)]⟩
        · rfl
    -- Continuation invariance under fuel for our reset loop (`∀ fuel ≥ 2 * k + fuelMin`).
    have hreset (rnd acc : ℕ) (hrnd : rnd < N n) (hacc : acc ≤ rnd + 1) (fuelMin : ℕ)
        (val : ℝ)
        (hcont : ∀ f ≥ fuelMin,
          M.evalProb U x f (encPQPQTMState (if rnd + 1 < N n then startOfRound n (rnd + 1) acc
            else ((5, 0), (rnd + 1, acc)))) (ket fun _ => false) = val) :
        let nextMem := encPQPQTMState
          (if rnd + 1 < N n then startOfRound n (rnd + 1) acc else ((5, 0), (rnd + 1, acc)))
        ∀ (k : ℕ) (hk : k ≤ m) (f : ℕ) (hf : 2 * k + fuelMin ≤ f) (ψ : Qubits m),
          (∀ y : Fin m → Bool, (∃ j : Fin m, j.1 < m - k ∧ y j = true) → ψ.ofLp y = 0) →
          M.evalProb U x f
            (if hk0 : k = 0 then nextMem else encPQPQTMState ((4, m - k), (rnd, acc))) ψ =
            ‖ψ‖ ^ 2 * val := by
      intro nextMem k
      induction k with
      | zero =>
        intro _ f hf ψ hψ
        simp only [↓reduceDIte]
        rw [heval_zero_state f nextMem ψ fun y ⟨j, hj⟩ => hψ y ⟨j, by omega, hj⟩,
          hcont f (by omega)]
      | succ k ih =>
        intro hk f hf ψ hψ
        have hidx_lt : m - (k + 1) < m := by omega
        rw [dite_eq_right (Nat.succ_ne_zero k)]
        set idx := m - (k + 1)
        have hidx1 : idx + 1 = m - k := by omega
        have hfit_next : (encPQPQTMState (if idx + 1 < m then ((4, idx + 1), (rnd, acc))
            else if rnd + 1 < N n then startOfRound n (rnd + 1) acc
            else ((5, 0), (rnd + 1, acc)))).length ≤ cSpace n := by
          split_ifs
          · exact hstate_len n 4 (idx + 1) rnd acc (by omega)
              (by dsimp only [maxIdx, pqpMaxIdx]; omega) hrnd.le (by omega)
          · dsimp only [startOfRound, pqpStartOfRound]; split_ifs <;>
              exact hstate_len n _ 0 (rnd + 1) acc (by omega) (by omega) (by omega) (by omega)
          · exact hstate_len n 5 0 (rnd + 1) acc (by omega) (by omega) (by omega) (by omega)
        have hstep4 : stepFn (x, ((4, idx), (rnd, acc))) =
            .measure idx (encPQPQTMState (if idx + 1 < m then ((4, idx + 1), (rnd, acc))
                else if rnd + 1 < N n then startOfRound n (rnd + 1) acc
                else ((5, 0), (rnd + 1, acc))))
              (encPQPQTMState ((3, idx), (rnd, acc))) := by
          dsimp only [stepFn, pqpStepFn]
          simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
            show idx < V.width x.length from hidx_lt]
          rfl
        have hstep3 : stepFn (x, ((3, idx), (rnd, acc))) =
            .applyGate (.gate (false, false, idx, []))
              (encPQPQTMState (if idx + 1 < m then ((4, idx + 1), (rnd, acc))
                else if rnd + 1 < N n then startOfRound n (rnd + 1) acc
                else ((5, 0), (rnd + 1, acc)))) := by
          dsimp only [stepFn, pqpStepFn]
          simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
            show idx < V.width x.length from hidx_lt]
          rfl
        have hnext_eq : encPQPQTMState (if idx + 1 < m then ((4, idx + 1), (rnd, acc))
            else if rnd + 1 < N n then startOfRound n (rnd + 1) acc
            else ((5, 0), (rnd + 1, acc))) =
            (if hk0 : k = 0 then nextMem else encPQPQTMState ((4, m - k), (rnd, acc))) := by
          by_cases hk0 : k = 0
          · subst hk0; rw [dite_eq_left rfl, ite_eq_right (by omega)]
          · rw [dite_eq_right hk0, ite_eq_left (by omega), hidx1]
        have hfit4 : M.step (x, encPQPQTMState ((4, idx), (rnd, acc))) =
            .measure idx (if hk0 : k = 0 then nextMem else encPQPQTMState ((4, m - k), (rnd, acc)))
              (encPQPQTMState ((3, idx), (rnd, acc))) := by
          rw [hstep_eq ((4, idx), (rnd, acc)) (by
            rw [hstep4]; exact ⟨hfit_next, hstate_len n 3 idx rnd acc (by omega)
              (by dsimp only [maxIdx, pqpMaxIdx]; omega) hrnd.le (by omega)⟩), hstep4, hnext_eq]
        have hfit3 : M.step (x, encPQPQTMState ((3, idx), (rnd, acc))) =
            .applyGate (.gate (false, false, idx, []))
              (if hk0 : k = 0 then nextMem else encPQPQTMState ((4, m - k), (rnd, acc))) := by
          rw [hstep_eq ((3, idx), (rnd, acc)) (by rw [hstep3]; exact hfit_next), hstep3, hnext_eq]
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 2 := ⟨f - 2, by omega⟩
        rw [OracleQTM.evalProb_succ, hfit4]
        dsimp only
        rw [dite_eq_left (hidx_lt : idx < M.quantumSpace x.length)]
        have hzero0 : ∀ y : Fin m → Bool, (∃ j : Fin m, j.1 < m - k ∧ y j = true) →
            (projWire ⟨idx, hidx_lt⟩ false ψ).ofLp y = 0 := by
          intro y ⟨j, hj1, hj2⟩
          rw [projWire_apply]
          by_cases hji : j.1 = idx
          · have hje : j = ⟨idx, hidx_lt⟩ := Fin.ext hji; subst hje; simp [hj2]
          · split_ifs
            · exact hψ y ⟨j, by omega, hj2⟩
            · rfl
        have hzero1 := hX_zero idx hidx_lt ψ hψ
        rw [ih (by omega) (f' + 1) (by omega) _ hzero0]
        rw [OracleQTM.evalProb_succ, hfit3]
        dsimp only
        rw [ih (by omega) f' (by omega) _ (by simpa [hidx1] using hzero1),
          OracleQTM.norm_evalGate, ← add_mul, norm_sq_projWire_add]
    -- Phase 2 + Phase 3/4 (measure qubit `0` and reset all `m` qubits):
    have hphase2 (rnd acc : ℕ) (hrnd : rnd < N n) (hacc : acc ≤ rnd) (fuelMin : ℕ)
        (v0 v1 : ℝ)
        (hc0 : ∀ f ≥ fuelMin,
          M.evalProb U x f (encPQPQTMState (if rnd + 1 < N n then startOfRound n (rnd + 1) acc
            else ((5, 0), (rnd + 1, acc)))) (ket fun _ => false) = v0)
        (hc1 : ∀ f ≥ fuelMin,
          M.evalProb U x f (encPQPQTMState (if rnd + 1 < N n then startOfRound n (rnd + 1) (acc + 1)
            else ((5, 0), (rnd + 1, acc + 1)))) (ket fun _ => false) = v1)
        (f : ℕ) (hf : 2 * m + fuelMin ≤ f) (ψ : Qubits m) (hψ : ‖ψ‖ = 1) :
        M.evalProb U x f (encPQPQTMState ((2, 0), (rnd, acc))) ψ =
          (1 - measureProb ψ (accepting m)) * v0 + measureProb ψ (accepting m) * v1 := by
      let next0 := encPQPQTMState
        (if rnd + 1 < N n then startOfRound n (rnd + 1) acc else ((5, 0), (rnd + 1, acc)))
      let next1 := encPQPQTMState
        (if rnd + 1 < N n then startOfRound n (rnd + 1) (acc + 1) else ((5, 0), (rnd + 1, acc + 1)))
      have hfit_n (a : ℕ) (ha : a ≤ rnd + 1) :
          (encPQPQTMState (if 1 < m then ((4, 1), (rnd, a))
            else if rnd + 1 < N n then startOfRound n (rnd + 1) a
            else ((5, 0), (rnd + 1, a)))).length ≤ cSpace n := by
        split_ifs
        · exact hstate_len n 4 1 rnd a (by omega)
            (by dsimp only [maxIdx, pqpMaxIdx]; omega) hrnd.le (by omega)
        · dsimp only [startOfRound, pqpStartOfRound]; split_ifs <;>
            exact hstate_len n _ 0 (rnd + 1) a (by omega) (by omega) (by omega) (by omega)
        · exact hstate_len n 5 0 (rnd + 1) a (by omega) (by omega) (by omega) (by omega)
      have hstep2 : stepFn (x, ((2, 0), (rnd, acc))) =
          .measure 0 (encPQPQTMState (if 1 < m then ((4, 1), (rnd, acc))
              else if rnd + 1 < N n then startOfRound n (rnd + 1) acc
              else ((5, 0), (rnd + 1, acc))))
            (encPQPQTMState ((3, 0), (rnd, acc + 1))) := by
        dsimp only [stepFn, pqpStepFn]
        simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rfl
      have hstep30 : stepFn (x, ((3, 0), (rnd, acc + 1))) =
          .applyGate (.gate (false, false, 0, []))
            (encPQPQTMState (if 1 < m then ((4, 1), (rnd, acc + 1))
              else if rnd + 1 < N n then startOfRound n (rnd + 1) (acc + 1)
              else ((5, 0), (rnd + 1, acc + 1)))) := by
        dsimp only [stepFn, pqpStepFn]
        simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
          show 0 < V.width x.length from hm0]; rfl
      have hfit2 : M.step (x, encPQPQTMState ((2, 0), (rnd, acc))) =
          .measure 0 (if hm1 : m - 1 = 0 then next0
            else encPQPQTMState ((4, m - (m - 1)), (rnd, acc)))
            (encPQPQTMState ((3, 0), (rnd, acc + 1))) := by
        rw [hstep_eq ((2, 0), (rnd, acc)) (by
          rw [hstep2]; exact ⟨hfit_n acc (by omega), hstate_len n 3 0 rnd (acc + 1) (by omega)
            (by dsimp only [maxIdx, pqpMaxIdx]; omega) hrnd.le (by omega)⟩), hstep2]
        congr 1
        by_cases hm1 : m - 1 = 0
        · rw [dite_eq_left hm1, ite_eq_right (by omega)]
        · rw [dite_eq_right hm1, ite_eq_left (by omega), show m - (m - 1) = 1 by omega]
      have hfit3 : M.step (x, encPQPQTMState ((3, 0), (rnd, acc + 1))) =
          .applyGate (.gate (false, false, 0, []))
            (if hm1 : m - 1 = 0 then next1
              else encPQPQTMState ((4, m - (m - 1)), (rnd, acc + 1))) := by
        rw [hstep_eq ((3, 0), (rnd, acc + 1)) (by rw [hstep30]; exact hfit_n (acc + 1) (by omega)),
          hstep30]
        congr 1
        by_cases hm1 : m - 1 = 0
        · rw [dite_eq_left hm1, ite_eq_right (by omega)]
        · rw [dite_eq_right hm1, ite_eq_left (by omega), show m - (m - 1) = 1 by omega]
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 2 := ⟨f - 2, by omega⟩
      rw [OracleQTM.evalProb_succ, hfit2]
      dsimp only
      rw [dite_eq_left (hm0 : 0 < M.quantumSpace x.length)]
      have hz0 : ∀ y : Fin m → Bool, (∃ j : Fin m, j.1 < m - (m - 1) ∧ y j = true) →
          (projWire ⟨0, hm0⟩ false ψ).ofLp y = 0 := by
        intro y ⟨j, hj1, hj2⟩
        have hj0 : j = ⟨0, hm0⟩ := Fin.ext (by dsimp only; omega)
        subst hj0; simp [projWire_apply, hj2]
      have hz1 : ∀ y : Fin m → Bool, (∃ j : Fin m, j.1 < m - (m - 1) ∧ y j = true) →
          (OracleQTM.evalGate U (.gate (false, false, 0, []))
            (projWire ⟨0, hm0⟩ true ψ)).ofLp y = 0 := by
        have := hX_zero 0 hm0 ψ (fun _ ⟨_, h, _⟩ => by omega)
        simpa [show m - (m - 1) = 1 by omega] using this
      rw [hreset rnd acc hrnd (by omega) fuelMin v0 hc0 (m - 1) (by omega) (f' +
        1) (by omega) _ hz0,
        OracleQTM.evalProb_succ, hfit3]
      dsimp only
      rw [hreset rnd (acc + 1) hrnd (by omega) fuelMin v1 hc1 (m - 1) (by omega) f' (by omega)
          _ hz1,
        OracleQTM.norm_evalGate]
      have hmp : ‖projWire ⟨0, hm0⟩ true ψ‖ ^ 2 = measureProb ψ (accepting m) := by
        rw [EuclideanSpace.norm_sq_eq, measureProb]
        have hf : (Finset.univ.filter fun y : Fin m → Bool => y ⟨0, hm0⟩ = true) = accepting m := by
          ext y; simp [mem_accepting hm0]
        rw [← hf, Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => by simp only [projWire_apply]; split_ifs <;> simp
      have hmp0 : ‖projWire ⟨0, hm0⟩ false ψ‖ ^ 2 = 1 - measureProb ψ (accepting m) := by
        have htot := norm_sq_projWire_add ⟨0, hm0⟩ ψ
        rw [hmp, hψ, one_pow] at htot; linarith
      rw [hmp, hmp0]
    -- Phase 1 (apply remaining `V.gates n` from index `k` to `gLen`):
    have hphase1 (rnd acc : ℕ) (hrnd : rnd < N n) (hacc : acc ≤ rnd) (fuelMin : ℕ)
        (v0 v1 : ℝ)
        (hc0 : ∀ f ≥ fuelMin,
          M.evalProb U x f (encPQPQTMState (if rnd + 1 < N n then startOfRound n (rnd + 1) acc
            else ((5, 0), (rnd + 1, acc)))) (ket fun _ => false) = v0)
        (hc1 : ∀ f ≥ fuelMin,
          M.evalProb U x f (encPQPQTMState (if rnd + 1 < N n then startOfRound n (rnd + 1) (acc + 1)
            else ((5, 0), (rnd + 1, acc + 1)))) (ket fun _ => false) = v1) :
        ∀ (rem : ℕ) (hrem : rem ≤ gLen) (f : ℕ) (hf : rem + 2 * m + fuelMin ≤ f) (ψ : Qubits m),
          ‖ψ‖ = 1 →
          M.evalProb U x f
            (if h0 : rem = 0 then encPQPQTMState ((2, 0), (rnd, acc))
             else encPQPQTMState ((1, gLen - rem), (rnd, acc))) ψ =
            let ψ' := (ofOracleCodes m U ((V.gates n).drop (gLen - rem))).eval ψ
            (1 - measureProb ψ' (accepting m)) * v0 + measureProb ψ' (accepting m) * v1 := by
      intro rem
      induction rem with
      | zero =>
        intro _ f hf ψ hψ
        simp only [↓reduceDIte, Nat.sub_zero, gLen, List.drop_length, ofOracleCodes_nil,
          Circuit.eval_nil]
        exact hphase2 rnd acc hrnd hacc fuelMin v0 v1 hc0 hc1 f (by omega) ψ hψ
      | succ rem ih =>
        intro hrem f hf ψ hψ
        rw [dite_eq_right (Nat.succ_ne_zero rem)]
        set idx := gLen - (rem + 1)
        have hidx_lt : idx < gLen := by omega
        have hidx1 : idx + 1 = gLen - rem := by omega
        have hstep1 : stepFn (x, ((1, idx), (rnd, acc))) =
            .applyGate ((V.gates n)[idx]'hidx_lt)
              (encPQPQTMState (if idx + 1 < gLen then ((1, idx + 1), (rnd, acc))
                else ((2, 0), (rnd, acc)))) := by
          dsimp only [stepFn, pqpStepFn]
          simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
            show idx < (V.gates x.length).length from hidx_lt,
            List.getD_eq_getElem _ _ (show idx < (V.gates x.length).length from hidx_lt)]
          rfl
        have hfit1 : M.step (x, encPQPQTMState ((1, idx), (rnd, acc))) =
            .applyGate ((V.gates n)[idx]'hidx_lt)
              (if h0 : rem = 0 then encPQPQTMState ((2, 0), (rnd, acc))
               else encPQPQTMState ((1, gLen - rem), (rnd, acc))) := by
          have hfn : (encPQPQTMState (if idx + 1 < gLen then ((1, idx + 1), (rnd, acc))
              else ((2, 0), (rnd, acc)))).length ≤ cSpace n := by
            split_ifs <;> exact hstate_len n _ _ rnd acc (by omega)
              (by dsimp only [maxIdx, pqpMaxIdx]; omega) hrnd.le (by omega)
          rw [hstep_eq ((1, idx), (rnd, acc)) (by rw [hstep1]; exact hfn), hstep1]
          congr 1
          by_cases h0 : rem = 0
          · subst h0; rw [dite_eq_left rfl, ite_eq_right (by omega)]
          · rw [dite_eq_right h0, ite_eq_left (by omega), hidx1]
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        rw [OracleQTM.evalProb_succ, hfit1]
        dsimp only
        rw [ih (by omega) f' (by omega) _ (by rw [OracleQTM.norm_evalGate, hψ])]
        have hdrop : (V.gates n).drop idx = (V.gates n)[idx] :: (V.gates n).drop (gLen - rem) := by
          rw [← hidx1, List.drop_eq_getElem_cons hidx_lt]
        have hgate_eq : (ofOracleCodes m U [(V.gates n)[idx]]).eval ψ =
            OracleQTM.evalGate U ((V.gates n)[idx]) ψ := by
          simp only [OracleQTM.evalGate_eq, ofOracleCodes_eq_filterMap]
          simp only [List.filterMap_cons, List.filterMap_nil]
          cases ((V.gates n)[idx]).toPlacedGate? m U <;> simp
        rw [hdrop, show (V.gates n)[idx] :: (V.gates n).drop (gLen - rem) =
            [(V.gates n)[idx]] ++ (V.gates n).drop (gLen - rem) from rfl,
          ofOracleCodes_append, Circuit.eval_append, hgate_eq]
    -- Phase 0 (load input `x` onto `ket (fun _ => false)`):
    have hround (rnd acc : ℕ) (hrnd : rnd < N n) (hacc : acc ≤ rnd) (fuelMin : ℕ)
        (v0 v1 : ℝ)
        (hc0 : ∀ f ≥ fuelMin,
          M.evalProb U x f (encPQPQTMState (if rnd + 1 < N n then startOfRound n (rnd + 1) acc
            else ((5, 0), (rnd + 1, acc)))) (ket fun _ => false) = v0)
        (hc1 : ∀ f ≥ fuelMin,
          M.evalProb U x f (encPQPQTMState (if rnd + 1 < N n then startOfRound n (rnd + 1) (acc + 1)
            else ((5, 0), (rnd + 1, acc + 1)))) (ket fun _ => false) = v1)
        (f : ℕ) (hf : roundSteps n + fuelMin ≤ f) :
        M.evalProb U x f (encPQPQTMState (startOfRound n rnd acc)) (ket fun _ => false) =
          (1 - p) * v0 + p * v1 := by
      have hafter_load (f' : ℕ) (hf' : gLen + 2 * m + fuelMin ≤ f') :
          M.evalProb U x f'
            (encPQPQTMState (if 0 < gLen then ((1, 0), (rnd, acc)) else ((2, 0), (rnd, acc))))
            (ket (inputState m x)) = (1 - p) * v0 + p * v1 := by
        have h1 := hphase1 rnd acc hrnd hacc fuelMin v0 v1 hc0 hc1 gLen le_rfl f' hf'
          (ket (inputState m x)) (norm_ket _)
        have heq_st : (if h0 : gLen = 0 then encPQPQTMState ((2, 0), (rnd, acc))
            else encPQPQTMState ((1, gLen - gLen), (rnd, acc))) =
            encPQPQTMState (if 0 < gLen then ((1, 0), (rnd, acc)) else ((2, 0), (rnd, acc))) := by
          by_cases h0 : gLen = 0
          · simp [h0]
          · simp [h0, show 0 < gLen by omega]
        rw [heq_st, Nat.sub_self, List.drop_zero] at h1
        exact h1
      -- Load `x` bit by bit for `idx = 0 .. n - 1`:
      have hload : ∀ (rem : ℕ) (hrem : rem ≤ n) (f' : ℕ)
          (hf' : rem + gLen + 2 * m + fuelMin ≤ f'),
          M.evalProb U x f'
            (if h0 : rem = 0 then
              encPQPQTMState (if 0 < gLen then ((1, 0), (rnd, acc)) else ((2, 0), (rnd, acc)))
             else encPQPQTMState ((0, n - rem), (rnd, acc)))
            (ket fun j : Fin m => if j.1 < n - rem then x.getD j.1 false else false) =
          (1 - p) * v0 + p * v1 := by
        intro rem
        induction rem with
        | zero =>
          intro _ f' hf'
          simp only [↓reduceDIte, Nat.sub_zero]
          have hst_eq : (fun j : Fin m => if j.1 < n then x.getD j.1 false else false) =
              inputState m x := by
            funext j; unfold inputState
            by_cases hj : j.1 < n
            · simp [hj]
            · simp only [hj, ↓reduceIte, List.getD_eq_getElem?_getD,
                List.getElem?_eq_none (by omega : x.length ≤ j.1), Option.getD_none]
          rw [hst_eq]
          exact hafter_load f' (by omega)
        | succ rem ih =>
          intro hrem f' hf'
          rw [dite_eq_right (Nat.succ_ne_zero rem)]
          set idx := n - (rem + 1)
          have hidx_lt : idx < n := by omega
          have hidx_m : idx < m := lt_of_lt_of_le hidx_lt hle
          have hidx1 : idx + 1 = n - rem := by omega
          let st0 : Fin m → Bool := fun j => if j.1 < idx then x.getD j.1 false else false
          let st1 : Fin m → Bool := fun j => if j.1 < n - rem then x.getD j.1 false else false
          have hstep0 : stepFn (x, ((0, idx), (rnd, acc))) =
              let nxt := encPQPQTMState (if idx + 1 < n then ((0, idx + 1), (rnd, acc))
                else if 0 < gLen then ((1, 0), (rnd, acc)) else ((2, 0), (rnd, acc)))
              if x.getD idx false then .applyGate (.gate (false, false, idx, [])) nxt
              else .measure idx nxt nxt := by
            dsimp only [stepFn, pqpStepFn]
            simp only [beq_self_eq_true, ↓reduceIte, show idx < x.length from hidx_lt]
            rfl
          have hfit0 : M.step (x, encPQPQTMState ((0, idx), (rnd, acc))) =
              let nxt := if h0 : rem = 0 then
                  encPQPQTMState (if 0 < gLen then ((1, 0), (rnd, acc)) else ((2, 0), (rnd, acc)))
                else encPQPQTMState ((0, n - rem), (rnd, acc))
              if x.getD idx false then .applyGate (.gate (false, false, idx, [])) nxt
              else .measure idx nxt nxt := by
            have hfn : (encPQPQTMState (if idx + 1 < n then ((0, idx + 1), (rnd, acc))
                else if 0 < gLen then ((1, 0), (rnd, acc)) else ((2, 0), (rnd, acc)))).length ≤
                cSpace n := by
              split_ifs <;> exact hstate_len n _ _ rnd acc (by omega)
                (by dsimp only [maxIdx, pqpMaxIdx]; omega) hrnd.le (by omega)
            rw [hstep_eq ((0, idx), (rnd, acc)) (by
              rw [hstep0]; dsimp only
              cases x.getD idx false
              · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hfn, hfn⟩
              · simp only [↓reduceIte]; exact hfn), hstep0]
            have hnxt_eq : encPQPQTMState (if idx + 1 < n then ((0, idx + 1), (rnd, acc))
                else if 0 < gLen then ((1, 0), (rnd, acc)) else ((2, 0), (rnd, acc))) =
                (if h0 : rem = 0 then
                  encPQPQTMState (if 0 < gLen then ((1, 0), (rnd, acc)) else ((2, 0), (rnd, acc)))
                else encPQPQTMState ((0, n - rem), (rnd, acc))) := by
              by_cases h0 : rem = 0
              · subst h0; rw [dite_eq_left rfl, ite_eq_right (by omega)]
              · rw [dite_eq_right h0, ite_eq_left (by omega), hidx1]
            dsimp only; rw [hnxt_eq]
          obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
          rw [OracleQTM.evalProb_succ, hfit0]
          cases hxb : x.getD idx false
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [dite_eq_left (hidx_m : idx < M.quantumSpace x.length)]
            have hp0 : projWire ⟨idx, hidx_m⟩ false (ket st0) = ket st1 := by
              ext y; rw [projWire_apply, ket_apply, ket_apply]
              have hst_eq : st0 = st1 := funext fun j => by
                dsimp only [st0, st1]
                by_cases hj : j.1 < idx
                · rw [ite_eq_left hj, ite_eq_left (by omega)]
                · by_cases hje : j.1 = idx
                  · rw [ite_eq_right hj, ite_eq_left (by omega), hje, hxb]
                  · rw [ite_eq_right hj, ite_eq_right (by omega)]
              rw [hst_eq]
              by_cases hy : y = st1
              · subst hy
                have hst1 : st1 ⟨idx, hidx_m⟩ = false := by
                  dsimp only [st1]; rw [ite_eq_left (by omega), hxb]
                simp [hst1]
              · simp [hy]
            have hp1 : projWire ⟨idx, hidx_m⟩ true (ket st0) = 0 := by
              ext y; rw [projWire_apply, ket_apply]
              by_cases hy : y = st0
              · subst hy; simp [st0]
              · simp [hy]
            have hz0 : M.evalProb U x f''
                (if h0 : rem = 0 then
                  encPQPQTMState (if 0 < gLen then ((1, 0), (rnd, acc)) else ((2, 0), (rnd, acc)))
                else encPQPQTMState ((0, n - rem), (rnd, acc))) (0 : Qubits m) = 0 := by
              have := M.evalProb_smul U x f''
                (if h0 : rem = 0 then
                  encPQPQTMState (if 0 < gLen then ((1, 0), (rnd, acc)) else ((2, 0), (rnd, acc)))
                else encPQPQTMState ((0, n - rem), (rnd, acc))) 0 (ket st0)
              simpa using this
            rw [hp0, hp1, hz0, add_zero]
            exact ih (by omega) f'' (by omega)
          · simp only [↓reduceIte]
            have hX_st : OracleQTM.evalGate U (.gate (false, false, idx, [])) (ket st0) =
                ket st1 := by
              have hpg : GateCode.toPlacedGate? m (false, idx, []) =
                  some ⟨1, Gate.not, ⟨![⟨idx, hidx_m⟩], fun i j _ => Subsingleton.elim i j⟩⟩ := by
                simp [GateCode.toPlacedGate?, hidx_m]
              have hclX : IsClassical m [(false, idx, [])] := by
                intro g hg; obtain rfl := List.mem_singleton.mp hg
                exact ⟨rfl, by simp [WellFormed, hidx_m]⟩
              have hev : OracleQTM.evalGate U (.gate (false, false, idx, [])) (ket st0) =
                  (Circuit.ofCodes m [(false, idx, [])]).eval (ket st0) := by
                simp only [OracleQTM.evalGate_eq, UnitaryOracleGateCode.toPlacedGate?_gate,
                  PhaseGateCode.toPlacedGate?, Circuit.ofCodes, List.filterMap_cons,
                  List.filterMap_nil, hpg, Circuit.eval_cons, Circuit.eval_nil]
              rw [hev, Circuit.eval_ofCodes_ket hclX]
              congr 1
              refine funext_readBit fun q => ?_
              rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep]
              simp only [target_mk, controls_mk, List.all_nil, Bool.and_true, hidx_m, and_true]
              by_cases hqm : q < m
              · rw [readBit_of_lt _ hqm, readBit_of_lt _ hqm]
                dsimp only [st0, st1]
                by_cases hq1 : q < idx
                · simp [hq1, show q ≠ idx by omega, show q < n - rem by omega]
                · by_cases hqe : q = idx
                  · subst hqe
                    rw [ite_eq_right (lt_irrefl _), ite_eq_left (by omega), hxb]
                    simp
                  · simp [hq1, hqe, show ¬(q < n - rem) by omega]
              · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
                simp [show q ≠ idx by omega]
            rw [hX_st]
            exact ih (by omega) f'' (by omega)
      have h0 := hload n le_rfl f (by dsimp only [roundSteps] at hf; omega)
      have heq0 : (if h : n = 0 then
          encPQPQTMState (if 0 < gLen then ((1, 0), (rnd, acc)) else ((2, 0), (rnd, acc)))
        else encPQPQTMState ((0, n - n), (rnd, acc))) =
          encPQPQTMState (startOfRound n rnd acc) := by
        dsimp only [startOfRound, pqpStartOfRound]
        by_cases hn0 : n = 0
        · rw [dite_eq_left hn0]
          dsimp only [gLen]
          simp [hn0]
        · simp [hn0, show 0 < n by omega]
      have hket0 : (fun j : Fin m => if j.1 < n - n then x.getD j.1 false else false) =
          (fun _ => false) := by funext j; simp
      rw [heq0, hket0] at h0
      exact h0
    -- Induction on remaining rounds `rem ≤ N n`!
    have hind : ∀ (rem : ℕ) (hrem : rem ≤ N n) (acc : ℕ) (hacc : acc ≤ N n - rem) (f : ℕ)
        (hf : rem * roundSteps n + 1 ≤ f),
        M.evalProb U x f
          (encPQPQTMState (if rem = 0 then ((5, 0), (N n, acc))
            else startOfRound n (N n - rem) acc)) (ket fun _ => false) =
        ∑ ω : Fin rem → Bool with thresh n ≤ acc + (univ.filter fun j => ω j = true).card,
          ∏ j : Fin rem, if ω j then p else 1 - p := by
      intro rem
      induction rem with
      | zero =>
        intro _ acc _ f hf
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        simp only [↓reduceIte]
        have hstep5 : stepFn (x, ((5, 0), (N n, acc))) = .halt (decide (thresh n ≤ acc)) := by
          dsimp only [stepFn, pqpStepFn]
          simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rfl
        have hfit5 : M.step (x, encPQPQTMState ((5, 0), (N n, acc))) =
            .halt (decide (thresh n ≤ acc)) := by
          rw [hstep_eq ((5, 0), (N n, acc)) (by rw [hstep5]; trivial), hstep5]
        rw [OracleQTM.evalProb_succ, hfit5]
        by_cases hth : thresh n ≤ acc
        · simp only [hth, decide_true, ↓reduceIte, norm_ket, one_pow]
          rw [Finset.sum_eq_single Fin.elim0]
          · simp
          · intro ω _ hne; exact absurd (Subsingleton.elim ω Fin.elim0) hne
          · intro hmem
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hth]⟩) hmem
        · simp only [hth, decide_false, Bool.false_eq_true, ↓reduceIte]
          symm; refine Finset.sum_eq_zero fun ω hω => ?_
          rw [Finset.mem_filter] at hω; simp [hth] at hω
      | succ rem ih =>
        intro hrem acc hacc f hf
        rw [ite_eq_right (Nat.succ_ne_zero rem)]
        set rnd := N n - (rem + 1)
        have hrnd_lt : rnd < N n := by omega
        have hrnd1 : rnd + 1 = N n - rem := by omega
        have hst_next (a : ℕ) :
            (if rnd + 1 < N n then startOfRound n (rnd + 1) a else ((5, 0), (rnd + 1, a))) =
            (if rem = 0 then ((5, 0), (N n, a)) else startOfRound n (N n - rem) a) := by
          by_cases h0 : rem = 0
          · subst h0
            rw [ite_eq_right (by omega), ite_eq_left rfl, show rnd + 1 = N n by omega]
          · rw [ite_eq_left (by omega), ite_eq_right h0, hrnd1]
        have hstep_r := hround rnd acc hrnd_lt hacc (rem * roundSteps n + 1)
          (∑ ω : Fin rem → Bool with thresh n ≤ acc + (univ.filter fun j => ω j = true).card,
            ∏ j : Fin rem, if ω j then p else 1 - p)
          (∑ ω : Fin rem → Bool with thresh n ≤ acc + 1 + (univ.filter fun j => ω j = true).card,
            ∏ j : Fin rem, if ω j then p else 1 - p)
          (fun f' hf' => by rw [hst_next]; exact ih (by omega) acc (by omega) f' hf')
          (fun f' hf' => by rw [hst_next]; exact ih (by omega) (acc + 1) (by omega) f' hf')
          f (by rw [Nat.succ_mul] at hf; omega)
        rw [hstep_r]
        -- Split `Fin (rem + 1) → Bool` by its first bit `ω 0`!
        let eCons : Bool × (Fin rem → Bool) ≃ (Fin (rem + 1) → Bool) :=
          { toFun := fun q => Fin.cons q.1 q.2
            invFun := fun ω => (ω 0, Fin.tail ω)
            left_inv := fun ⟨b, t⟩ => by ext <;> simp
            right_inv := fun ω => by funext i; cases i using Fin.cases <;> rfl }
        conv_rhs =>
          rw [Finset.sum_filter, ← Equiv.sum_comp eCons, Fintype.sum_prod_type, Fintype.sum_bool,
            add_comm]
        have hcard_cons (b : Bool) (t : Fin rem → Bool) :
            (univ.filter fun j : Fin (rem + 1) =>
              (Fin.cons b t : Fin (rem + 1) → Bool) j = true).card =
            (if b then 1 else 0) + (univ.filter fun j : Fin rem => t j = true).card := by
          rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]
          simp only [Fin.cons_zero, Fin.cons_succ]
        have hprod_cons (b : Bool) (t : Fin rem → Bool) :
            (∏ j : Fin (rem + 1), if (Fin.cons b t : Fin (rem + 1) → Bool) j then p else 1 - p) =
            (if b then p else 1 - p) * ∏ j : Fin rem, if t j then p else 1 - p := by
          rw [Fin.prod_univ_succ]; rfl
        simp only [eCons, Equiv.coe_fn_mk, hcard_cons, hprod_cons, Bool.false_eq_true, ↓reduceIte,
          zero_add, Finset.sum_filter, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
        · refine Finset.sum_congr rfl fun t _ => by
            have heq : (thresh n ≤ acc + 1 + (univ.filter fun j => t j = true).card) ↔
                (thresh n ≤ acc + (1 + (univ.filter fun j => t j = true).card)) := by omega
            simp only [heq]; split_ifs <;> ring
    have hN_pos : 0 < N n := by dsimp only [N, pqpN]; positivity
    have hfinal := hind (N n) le_rfl 0 (Nat.zero_le _) (2 ^ (M.timeBoundExp.eval n)) (hsteps_le n)
    simp only [hN_pos.ne', ↓reduceIte, Nat.sub_self, zero_add] at hfinal
    exact hfinal
  -- Conclude from `hM_prob` + `Prelims.chernoff_lower_pmf` / `chernoff_upper_pmf`!
  refine ⟨M, fun x hx => ?_, fun x hx => ?_⟩
  · set n := x.length
    set p := V.acceptProb U x
    have hp0 : 0 ≤ p := V.acceptProb_nonneg U x
    have hp1 : p ≤ 1 := V.acceptProb_le_one U x
    have hpyes : (1 : ℝ) / 2 + (1 : ℝ) / 2 ^ qn n ≤ p := hyes x hx
    rw [hM_prob x]
    let bp := bernPMF p hp0 hp1
    let X : Fin (N n) → Bool → ℝ := fun _ b => if b then 1 else 0
    have hX : ∀ i a, a ∈ bp.support → X i a ∈ Set.Icc 0 1 := fun _ a _ => by
      cases a <;> simp [X]
    have hmean : ∑ _i : Fin (N n), ∑ a : Bool, (bp a).toReal * X _i a = (N n : ℝ) * p := by
      simp [X, bp, bernPMF_toReal]
    have ht0 : (0 : ℝ) ≤ (2 : ℝ) ^ (qn n + 3) := by positivity
    have hch := chernoff_lower_pmf (fun _ : Fin (N n) => bp) X hX ht0
    rw [hmean] at hch
    have hmean_ge : (thresh n : ℝ) + (2 : ℝ) ^ (qn n + 3) ≤ (N n : ℝ) * p := by
      have hN_eq : (N n : ℝ) = (2 : ℝ) ^ (2 * qn n + 4) := by simp [N, pqpN, qn]
      have hth_eq : (thresh n : ℝ) = (2 : ℝ) ^ (2 * qn n + 3) + (2 : ℝ) ^ (qn n + 3) := by
        simp [thresh, pqpThresh, qn]
      have hmul : (N n : ℝ) * ((1 : ℝ) / 2 + (1 : ℝ) / 2 ^ qn n) =
          (2 : ℝ) ^ (2 * qn n + 3) + (2 : ℝ) ^ (qn n + 4) := by
        rw [hN_eq, mul_add]
        have h1 : (2 : ℝ) ^ (2 * qn n + 4) * ((1 : ℝ) / 2) = (2 : ℝ) ^ (2 * qn n + 3) := by
          rw [show 2 * qn n + 4 = (2 * qn n + 3) + 1 by omega, pow_succ]; ring
        have h2 : (2 : ℝ) ^ (2 * qn n + 4) * ((1 : ℝ) / 2 ^ qn n) = (2 : ℝ) ^ (qn n + 4) := by
          have hpos : (0 : ℝ) < (2 : ℝ) ^ qn n := by positivity
          rw [show 2 * qn n + 4 = qn n + (qn n + 4) by omega, pow_add]
          field_simp [hpos.ne']
        rw [h1, h2]
      have h2q : (2 : ℝ) ^ (qn n + 4) = 2 * (2 : ℝ) ^ (qn n + 3) := by
        rw [show qn n + 4 = (qn n + 3) + 1 by omega, pow_succ]; ring
      have hle_p : (N n : ℝ) * ((1 : ℝ) / 2 + (1 : ℝ) / 2 ^ qn n) ≤ (N n : ℝ) * p :=
        mul_le_mul_of_nonneg_left hpyes (Nat.cast_nonneg _)
      linarith
    have hexp : Real.exp (-2 * ((2 : ℝ) ^ (qn n + 3)) ^ 2 / (N n : ℝ)) ≤ 1 / 3 :=
      pqp_chernoff_exp_bound (qn n)
    have hbad_le : ∑ ω : Fin (N n) → Bool with ¬(thresh n ≤ (univ.filter fun j => ω j = true).card),
        ∏ j : Fin (N n), (if ω j then p else 1 - p) ≤ 1 / 3 := by
      let S := {ω : Fin (N n) →
        Bool | ∑ i : Fin (N n), X i (ω i) ≤ (N n : ℝ) * p - (2 : ℝ) ^ (qn n + 3)}
      have hsub : {ω : Fin (N n) →
        Bool | ¬(thresh n ≤ (univ.filter fun j => ω j = true).card)} ⊆ S := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, not_le] at hω
        have hsum_eq :
            ∑ i : Fin (N n), X i (ω i) = ((univ.filter fun j => ω j = true).card : ℝ) := by
          simp [X, Finset.sum_boole]
        simp only [S, Set.mem_ofPred_eq, hsum_eq]
        have hlt : ((univ.filter fun j => ω j = true).card : ℝ) < (thresh n : ℝ) := by
          exact_mod_cast hω
        linarith
      rw [bernPMF_pi_filter_eq (N n) p hp0 hp1
        (fun ω => ¬(thresh n ≤ (univ.filter fun j => ω j = true).card))]
      exact (ENNReal.toReal_mono (pmf_pi_toOuterMeasure_ne_top bp S)
        ((Cslib.Probability.PMF.pi fun _ : Fin (N n) => bp).toOuterMeasure.mono hsub)).trans
        (hch.trans hexp)
    have htotal : (∑ ω : Fin (N n) → Bool, ∏ j : Fin (N n), if ω j then p else 1 - p) = 1 := by
      have h := (Fintype.prod_sum (fun (_ : Fin (N n)) (b : Bool) => if b then p else 1 - p)).symm
      simpa using h
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ω : Fin (N n) → Bool => thresh n ≤ (univ.filter fun j => ω j = true).card)] at htotal
    linarith
  · set n := x.length
    set p := V.acceptProb U x
    have hp0 : 0 ≤ p := V.acceptProb_nonneg U x
    have hp1 : p ≤ 1 := V.acceptProb_le_one U x
    have hpno : p ≤ 1 / 2 := hno x hx
    rw [hM_prob x]
    let bp := bernPMF p hp0 hp1
    let X : Fin (N n) → Bool → ℝ := fun _ b => if b then 1 else 0
    have hX : ∀ i a, a ∈ bp.support → X i a ∈ Set.Icc 0 1 := fun _ a _ => by
      cases a <;> simp [X]
    have hmean : ∑ _i : Fin (N n), ∑ a : Bool, (bp a).toReal * X _i a = (N n : ℝ) * p := by
      simp [X, bp, bernPMF_toReal]
    have ht0 : (0 : ℝ) ≤ (2 : ℝ) ^ (qn n + 3) := by positivity
    have hch := chernoff_upper_pmf (fun _ : Fin (N n) => bp) X hX ht0
    rw [hmean] at hch
    have hmean_le : (N n : ℝ) * p + (2 : ℝ) ^ (qn n + 3) ≤ (thresh n : ℝ) := by
      have hN_eq : (N n : ℝ) = (2 : ℝ) ^ (2 * qn n + 4) := by simp [N, pqpN, qn]
      have hth_eq : (thresh n : ℝ) = (2 : ℝ) ^ (2 * qn n + 3) + (2 : ℝ) ^ (qn n + 3) := by
        simp [thresh, pqpThresh, qn]
      have h2N : (N n : ℝ) * (1 / 2) = (2 : ℝ) ^ (2 * qn n + 3) := by
        rw [hN_eq, show 2 * qn n + 4 = (2 * qn n + 3) + 1 by omega, pow_succ]; ring
      have hle_p : (N n : ℝ) * p ≤ (N n : ℝ) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hpno (Nat.cast_nonneg _)
      linarith
    have hexp : Real.exp (-2 * ((2 : ℝ) ^ (qn n + 3)) ^ 2 / (N n : ℝ)) ≤ 1 / 3 :=
      pqp_chernoff_exp_bound (qn n)
    let S := {ω : Fin (N n) →
      Bool | (N n : ℝ) * p + (2 : ℝ) ^ (qn n + 3) ≤ ∑ i : Fin (N n), X i (ω i)}
    have hsub : {ω : Fin (N n) → Bool | thresh n ≤ (univ.filter fun j => ω j = true).card} ⊆ S := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      have hsum_eq :
          ∑ i : Fin (N n), X i (ω i) = ((univ.filter fun j => ω j = true).card : ℝ) := by
        simp [X, Finset.sum_boole]
      simp only [S, Set.mem_ofPred_eq, hsum_eq]
      have hge : (thresh n : ℝ) ≤ ((univ.filter fun j => ω j = true).card : ℝ) := by
        exact_mod_cast hω
      linarith
    rw [bernPMF_pi_filter_eq (N n) p hp0 hp1
      (fun ω => thresh n ≤ (univ.filter fun j => ω j = true).card)]
    exact (ENNReal.toReal_mono (pmf_pi_toOuterMeasure_ne_top bp S)
      ((Cslib.Probability.PMF.pi fun _ : Fin (N n) => bp).toOuterMeasure.mono hsub)).trans
      (hch.trans hexp)

end Lemma42

/-! ### 3. Theorem 1.1: Unrelativized, Classical-Oracle, and Quantum-Oracle Results -/

/-- For the all-false classical oracle, `classicalPhaseOracle (fun _ => false)` equals the identity
quantum oracle `idQuantumOracle`. -/
theorem classicalPhaseOracle_false_eq_idQuantumOracle :
    classicalPhaseOracle (fun _ => false) = idQuantumOracle := by
  funext k
  apply Subtype.ext
  ext y x
  simp [classicalPhaseOracle_apply, idQuantumOracle_apply, Matrix.one_apply]

/-- **Theorem 1.1**:
1. Unrelativized: `PromiseQMA ⊆ PromisePolyQCPH`.
2. Classical oracles: for every classical oracle `O`, `PromiseQMA^O ⊆ PromisePolyQCPH^O`.
3. Quantum oracles: there exists a quantum oracle `U` such that `QMA^U ⊄ polyQCPH^U` (and hence
   `PromiseQMA^U ⊄ PromisePolyQCPH^U`). -/
theorem theorem_1_1 :
    (PromiseQMA ⊆ PromisePolyQCPH) ∧
    (∀ O : ClassicalOracle,
      PromiseQMAWithOracle (classicalPhaseOracle O) ⊆
        PromisePolyQCPHWithOracle (classicalPhaseOracle O)) ∧
    (∃ U : QuantumOracle,
      ¬(QMAWithOracle U ⊆ PolyQCPHWithOracle U) ∧
      ¬(PromiseQMAWithOracle U ⊆ PromisePolyQCPHWithOracle U)) := by
  have hclass : ∀ O : ClassicalOracle,
      PromiseQMAWithOracle (classicalPhaseOracle O) ⊆
        PromisePolyQCPHWithOracle (classicalPhaseOracle O) := fun O => by
    have h1 := PromiseQMAWithOracle_subset_PromisePQPWithOracle (classicalPhaseOracle O)
    have h2 := PromisePQPWithOracle_classical_subset_PromisePSPACEWithOracle O
    obtain ⟨h3a, h3b⟩ :=
      PromisePSPACEWithOracle_eq_PromisePolyPHWithOracle_eq_PromisePolyQCPHWithOracle O
    exact h1.trans (h2.trans (by rw [h3a, h3b]))
  refine ⟨?_, hclass, exists_quantumOracle_QMA_not_subset_polyQCPH⟩
  simpa only [PromiseQMA_eq, PromisePolyQCPH_eq,
    ← classicalPhaseOracle_false_eq_idQuantumOracle] using
    hclass (fun _ => false)

end Papers.arxiv_2504_19470
