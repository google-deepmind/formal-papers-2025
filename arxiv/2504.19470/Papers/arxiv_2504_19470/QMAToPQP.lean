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

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime
import Papers.arxiv_2504_19470.MarriottWatrous
import Papers.arxiv_2504_19470.MarriottWatrousAlgebra
import Papers.arxiv_2504_19470.ReversibleOracleGadgets

/-!
# `QMA^U ⊆ PQP^U` (Lemma 4.1)

This module formalizes **Lemma 4.1** (`[MW05]`, Theorem 3.4) of Agarwal and Kundu
(`arXiv:2504.19470`): for every quantum oracle `U`, `PromiseQMA^U ⊆ PromisePQP^U`, proved via
Marriott–Watrous strong witness-preserving amplification (`r(n) = p(n) + 2`) and a maximally mixed
witness prepared by `p(n)` EPR pairs mixed against a `1 - 2^{-(p(n) + 2)}` classical coin.
The same construction also yields the per-draw distributional containment of Section 5.1.

## Main results

* `Papers.arxiv_2504_19470.PromiseQMAWithOracle_subset_PromisePQPWithOracle`: Lemma 4.1.
* `PromiseQMAPerDrawWithDistOracle_subset_PromisePQPPerDrawWithDistOracle`:
  Section 5.1 per-draw `QMA^D ⊆ PQP^D`.
-/

public section

namespace Papers.arxiv_2504_19470

open Cslib.Quantum Cslib.Quantum.GateCode Cslib.Complexity Turing.MultiTapeTM Finset
  MarriottWatrous

/-! ### 1. Lemma 4.1: `PromiseQMA^U ⊆ PromisePQP^U` (and `PromiseQMA^D ⊆ PromisePQP^D`) -/

section Lemma41

/-- Cauchy–Schwarz upper bound: for any unit witness `ψ`, acceptance probability on `ψ` is at most
the sum of acceptance probabilities over all computational basis witnesses `|z⟩`. -/
private theorem acceptProb_le_sum_ket (W : UniformUnitaryOracleVerifierFamily)
    (U : QuantumOracle) (x : List Bool) {ψ : Qubits (W.witnessLength x.length)} (hψ : ‖ψ‖ = 1) :
    W.acceptProb U x ψ ≤
      ∑ z : Fin (W.witnessLength x.length) → Bool, W.acceptProb U x (ket z) := by
  let m := W.width x.length
  let p := W.witnessLength x.length
  let E := embedState (W.witnessQubits x.length) (inputState m x)
  let UV := (ofOracleCodes m U (W.gates x.length)).eval
  have hterm (y : Fin m → Bool) :
      ‖(UV (E ψ)).ofLp y‖ ^ 2 ≤ ∑ z : Fin p → Bool, ‖(UV (E (ket z))).ofLp y‖ ^ 2 := by
    have hexp : (UV (E ψ)).ofLp y = ∑ z : Fin p → Bool, ψ.ofLp z * (UV (E (ket z))).ofLp y := by
      conv_lhs => rw [← sum_smul_ket ψ]
      simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul]
      rfl
    rw [hexp]
    -- Use inner-product Cauchy–Schwarz directly on `EuclideanSpace ℂ (Fin p → Bool)`.
    let u : Qubits p := WithLp.toLp 2 fun z => star (ψ.ofLp z)
    let v : Qubits p := WithLp.toLp 2 fun z => (UV (E (ket z))).ofLp y
    have hinner : @inner ℂ _ _ u v = ∑ z : Fin p → Bool, ψ.ofLp z * (UV (E (ket z))).ofLp y := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp [u, v, mul_comm]
    have hnu : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : (∑ z : Fin p → Bool, ‖u.ofLp z‖ ^ 2) = ‖ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun z _ => by simp [u]
      rw [h1, hψ, one_pow]
    have hnv : ‖v‖ ^ 2 = ∑ z : Fin p → Bool, ‖(UV (E (ket z))).ofLp y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    have hbound := @norm_inner_le_norm ℂ _ _ _ _ u v
    rw [hinner] at hbound
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hbound 2
    rw [mul_pow, hnu, one_mul, hnv] at hsq
    exact hsq
  simp only [UniformUnitaryOracleVerifierFamily.acceptProb_eq, measureProb]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun y _ => hterm y

/-- Layout for the `PQP` circuit built from a strongly amplified verifier `W`:
- `0 .. m - 1`: verifier register (`0..n-1` input `x`, `n..n+p-1` witness)
- `m .. m + p - 1`: `p` EPR partner ancillas (untouched by `W`)
- `coinPos := m + p`: fair coin qubit `c`
- `hPos := m + p + 1 .. m + 2*p + 2`: `p + 2` Hadamard qubits `h_0 .. h_{p+1}`
- `andPos := m + 2*p + 3 .. m + 3*p + 5`: `p + 3` prefix-AND qubits (`andPos + p + 2 = all1`)
- `outPos := m + 3*p + 6`: multiplexer output qubit, swapped into qubit `0` at the end. -/
private def pqpWidth (m p : ℕ) : ℕ := m + 3 * p + 7

private def pqpHadamardCodes (n m p : ℕ) : List UnitaryOracleGateCode :=
  let witH := (List.range p).map fun j => UnitaryOracleGateCode.gate (false, true, n + j, [])
  let coinH := [UnitaryOracleGateCode.gate (false, true, m + p, [])]
  let hBlock := (List.range (p + 2)).map fun j =>
    UnitaryOracleGateCode.gate (false, true, m + p + 1 + j, [])
  witH ++ coinH ++ hBlock

private def pqpEprCnotCodes (n m p : ℕ) : List GateCode :=
  (List.range p).map fun j => (false, m + j, [n + j])

private def pqpPostCodes (m p : ℕ) : List GateCode :=
  let coin := m + p
  let hPos := m + p + 1
  let andPos := m + 2 * p + 3
  let all1 := andPos + (p + 2)
  let out := m + 3 * p + 6
  let prefAnd := (false, andPos, []) :: (List.range (p + 2)).map fun j =>
    (false, andPos + j + 1, [andPos + j, hPos + j])
  let mux : List GateCode :=
    [(false, out, [coin, all1]), (false, out, [coin]),
      (false, coin, []), (false, out, [coin, 0])]
  prefAnd ++ mux ++ swapCodes out

private def pqpFullCodes (n m p : ℕ) (gs : List UnitaryOracleGateCode) :
    List UnitaryOracleGateCode :=
  pqpHadamardCodes n m p ++
    embedClassicalCodes (pqpEprCnotCodes n m p) ++
    gs ++
    embedClassicalCodes (pqpPostCodes m p)

/-- Applying `H` on a list of distinct qubits `qs` initialized to `false` creates the uniform
superposition `2^{-qs.length / 2} ∑_s ket (writeBits qs s x)`. -/
private theorem eval_hadamard_list_ket {W : ℕ} (U : QuantumOracle) (qs : List ℕ)
    (hnd : qs.Nodup) (hlt : ∀ q ∈ qs, q < W) (x : Fin W → Bool)
    (hx : ∀ q ∈ qs, readBit x q = false) :
    (ofOracleCodes W U (qs.map fun q => UnitaryOracleGateCode.gate (false, true, q, []))).eval
        (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ qs.length •
        ∑ s : Fin qs.length → Bool,
          ket (fun j : Fin W =>
            if h : ∃ i : Fin qs.length, qs[i.1] = j.1 then s h.choose else x j) := by
  induction qs generalizing x with
  | nil =>
    simp only [List.map_nil, ofOracleCodes_nil, Circuit.eval_nil, List.length_nil, pow_zero,
      one_smul]
    rw [Finset.sum_eq_single Fin.elim0]
    · simp
    · intro s _ hs; exact absurd (Subsingleton.elim s Fin.elim0) hs
    · intro h; exact absurd (Finset.mem_univ _) h
  | cons q qs ih =>
    have hq_lt : q < W := hlt q List.mem_cons_self
    have hqs_lt : ∀ r ∈ qs, r < W := fun r hr => hlt r (List.mem_cons_of_mem _ hr)
    obtain ⟨hq_not, hqs_nd⟩ := List.nodup_cons.mp hnd
    have hxq : x ⟨q, hq_lt⟩ = false := by
      have := hx q List.mem_cons_self; rwa [readBit_of_lt _ hq_lt] at this
    have hH : GateCode.toPlacedGate? W (true, q, []) =
        some ⟨1, Gate.hadamard, ⟨![⟨q, hq_lt⟩], fun i j _ => Subsingleton.elim i j⟩⟩ := by
      simp [GateCode.toPlacedGate?, hq_lt]
    have hfirst : (ofOracleCodes W U [.gate (false, true, q, [])]).eval (ket x) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (ket (Function.update x ⟨q, hq_lt⟩ false) + ket (Function.update x ⟨q, hq_lt⟩ true)) := by
      simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
        UnitaryOracleGateCode.toPlacedGate?_gate,
          PhaseGateCode.toPlacedGate?, hH,
        Circuit.eval_cons, Circuit.eval_nil]
      rw [GateCode.eval_toPlacedGate_hadamard_ket hH hq_lt, Fintype.sum_bool, hxq]
      simp [smul_add, add_comm]
    rw [List.map_cons, show UnitaryOracleGateCode.gate (false, true, q, []) ::
        (qs.map fun r => UnitaryOracleGateCode.gate (false, true, r, [])) =
        [.gate (false, true, q, [])] ++
          (qs.map fun r => UnitaryOracleGateCode.gate (false, true, r, [])) from rfl,
      ofOracleCodes_append, Circuit.eval_append, hfirst, map_smul, map_add]
    have hx_upd (b : Bool) : ∀ r ∈ qs, readBit (Function.update x ⟨q, hq_lt⟩ b) r = false := by
      intro r hr
      have hr_lt := hqs_lt r hr
      have hne : (⟨r, hr_lt⟩ : Fin W) ≠ ⟨q, hq_lt⟩ := fun h =>
        hq_not (by have heq : r = q := congrArg Fin.val h; exact heq ▸ hr)
      rw [readBit_of_lt _ hr_lt, Function.update_of_ne hne, ← readBit_of_lt x hr_lt]
      exact hx r (List.mem_cons_of_mem _ hr)
    have hpow : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ qs.length =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (q :: qs).length := by
      rw [List.length_cons, pow_succ']
    rw [ih hqs_nd hqs_lt _ (hx_upd false), ih hqs_nd hqs_lt _ (hx_upd true), ← smul_add, smul_smul,
      hpow]
    congr 1
    let eCons : Bool × (Fin qs.length → Bool) ≃ (Fin (q :: qs).length → Bool) :=
      { toFun := fun p i =>
          if h : i.1 = 0 then p.1
          else p.2 ⟨i.1 - 1, by have := i.2; simp only [List.length_cons] at this; omega⟩
        invFun := fun s => (s ⟨0, by simp⟩, fun k => s ⟨k.1 + 1, by simp⟩)
        left_inv := fun ⟨b, t⟩ => by
          ext
          · simp
          · rename_i k; simp
        right_inv := fun s => by
          funext ⟨k, hk⟩
          cases k with
          | zero => simp
          | succ k => simp }
    conv_rhs => rw [← Equiv.sum_comp eCons, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    congr 1 <;>
    · refine Finset.sum_congr rfl fun t _ => congrArg ket (funext fun j => ?_)
      by_cases hjq : j.1 = q
      · have hex : ∃ i : Fin (q :: qs).length, (q :: qs)[i.1] = j.1 := ⟨⟨0, by simp⟩, hjq.symm⟩
        have hch0 : hex.choose = ⟨0, by simp⟩ := by
          have hs := hex.choose_spec
          cases hk : hex.choose.1 with
          | zero => exact Fin.ext hk
          | succ k =>
            have hk_lt : k < qs.length := by have := hex.choose.2; simp at this; omega
            have : qs[k] = q := by
              have hs' : (q :: qs)[k + 1]'(by simp; omega) = j.1 := by simpa [hk] using hs
              exact (List.getElem_cons_succ (a := q) (as := qs) (i := k) _).symm.trans
                (hs'.trans hjq)
            exact absurd (this ▸ List.getElem_mem hk_lt) hq_not
        have hnot : ¬∃ i : Fin qs.length, qs[i.1] = j.1 := by
          rintro ⟨i, hi⟩; exact hq_not ((hi.trans hjq) ▸ List.getElem_mem i.2)
        have hjeq : j = ⟨q, hq_lt⟩ := Fin.ext hjq
        rw [dite_eq_right hnot, dite_eq_left hex, hch0, hjeq, Function.update_self]
        rfl
      · by_cases hjqs : ∃ i : Fin qs.length, qs[i.1] = j.1
        · have hex : ∃ i : Fin (q :: qs).length, (q :: qs)[i.1] = j.1 :=
            ⟨⟨hjqs.choose.1 + 1, by simp⟩, hjqs.choose_spec⟩
          have hch : hex.choose = ⟨hjqs.choose.1 + 1, by simp⟩ := by
            have hs := hex.choose_spec
            cases hk : hex.choose.1 with
            | zero =>
              have hs' : q = j.1 := by simpa [hk] using hs
              exact absurd hs'.symm hjq
            | succ k =>
              have hk_lt : k < qs.length := by have := hex.choose.2; simp at this; omega
              have hqs_eq : qs[k] = j.1 := by
                have hs' : (q :: qs)[k + 1]'(by simp; omega) = j.1 := by simpa [hk] using hs
                exact (List.getElem_cons_succ (a := q) (as := qs) (i := k) _).symm.trans hs'
              have heq := (List.Nodup.getElem_inj_iff hqs_nd).mp
                (hqs_eq.trans hjqs.choose_spec.symm)
              exact Fin.ext (by simp [hk, heq])
          rw [dite_eq_left hjqs, dite_eq_left hex, hch]
          rfl
        · have hnot : ¬∃ i : Fin (q :: qs).length, (q :: qs)[i.1] = j.1 := by
            rintro ⟨⟨k, hk⟩, hi⟩
            cases k with
            | zero => exact hjq hi.symm
            | succ k => exact hjqs ⟨⟨k, by simp at hk; omega⟩, hi⟩
          rw [dite_eq_right hjqs, dite_eq_right hnot,
            Function.update_of_ne fun h => hjq (congrArg Fin.val h)]

/-- Exact acceptance probability of `pqpFullCodes` on input `x` of length `n`:
`(1 / 2) * (2^{-p} ∑_z W.acceptProb U x (ket z)) + (1 / 2) * (1 - 2^{-(p + 2)})`. -/
private theorem oracleAcceptProb_pqpFullCodes (W : UniformUnitaryOracleVerifierFamily)
    (U : QuantumOracle) (x : List Bool) :
    let n := x.length
    let m := W.width n
    let p := W.witnessLength n
    oracleAcceptProb (pqpWidth m p) U (pqpFullCodes n m p (W.gates n)) x =
      (1 / 2 : ℝ) * ((∑ z : Fin p → Bool, W.acceptProb U x (ket z)) / (2 : ℝ) ^ p) +
        (1 / 2 : ℝ) * (1 - ((2 : ℝ) ^ (p + 2))⁻¹) := by
  intro n m p
  set Wtot := pqpWidth m p
  have hnp : n + p ≤ m := W.add_witnessLength_le n
  have hm0 : 0 < m := W.width_pos n
  have hmW : m ≤ Wtot := by unfold Wtot pqpWidth; omega
  have hW_pos : 0 < Wtot := lt_of_lt_of_le hm0 hmW
  -- Combine all `H` gates into one list `qs` of length `2 * p + 3`.
  let qs : List ℕ :=
    (List.range p).map (fun j => n + j) ++ [m + p] ++ (List.range (p + 2)).map (fun j => m + p + 1 +
      j)
  have hqs_len : qs.length = p + 1 + (p + 2) := by simp [qs]; omega
  have hqs_map : pqpHadamardCodes n m p =
      qs.map fun q => UnitaryOracleGateCode.gate (false, true, q, []) := by
    simp [pqpHadamardCodes, qs, List.map_append, List.map_map, Function.comp_def]
  have hqs_nd : qs.Nodup := by
    rw [show qs = ((List.range p).map (fun j => n + j) ++ [m + p]) ++
        (List.range (p + 2)).map (fun j => m + p + 1 + j) from rfl, List.nodup_append]
    refine ⟨?_, List.nodup_range.map (fun _ _ h => by omega), ?_⟩
    · rw [List.nodup_append]
      refine ⟨List.nodup_range.map (fun _ _ h => by omega), List.nodup_singleton _, ?_⟩
      intro a ha b hb
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
      rw [List.mem_range] at hj
      obtain rfl := List.mem_singleton.mp hb
      omega
    · intro a ha b hb
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
      rw [List.mem_range] at hk
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha; rw [List.mem_range] at hj; omega
      · obtain rfl := List.mem_singleton.mp ha; omega
  have hqs_lt : ∀ q ∈ qs, q < Wtot := by
    intro q hq
    simp only [qs, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hq
    rcases hq with (⟨j, hj, rfl⟩ | rfl) | ⟨j, hj, rfl⟩ <;> (unfold Wtot pqpWidth; omega)
  have hqs_zero : ∀ q ∈ qs, readBit (inputState Wtot x) q = false := by
    intro q hq
    have hq_ge : n ≤ q := by
      simp only [qs, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hq
      rcases hq with (⟨j, hj, rfl⟩ | rfl) | ⟨j, hj, rfl⟩ <;> omega
    rw [readBit_of_lt _ (hqs_lt q hq), inputState, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega : x.length ≤ q)]
    rfl
  -- Index `s : Fin (p + 1 + (p + 2)) → Bool` as `(z : Fin p → Bool, c : Bool, h : Fin (p+2) →
  -- Bool)`.
  let auxOf (z : Fin p → Bool) (c : Bool) (h : Fin (p + 2) → Bool) : Fin Wtot → Bool := fun q =>
    if h1 : m ≤ q.1 ∧ q.1 < m + p then z ⟨q.1 - m, by omega⟩
    else if q.1 = m + p then c
    else if h2 : m + p + 1 ≤ q.1 ∧ q.1 < m + 2 * p + 3 then h ⟨q.1 - (m + p + 1), by omega⟩
    else false
  have hcl_epr : IsClassical Wtot (pqpEprCnotCodes n m p) := by
    intro g hg; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range] at hj
    exact ⟨rfl, by unfold Wtot pqpWidth; simp [WellFormed]; omega⟩
  have hcl_post : IsClassical Wtot (pqpPostCodes m p) := by
    unfold pqpPostCodes
    simp only [IsClassical.append]
    refine ⟨⟨?_, ?_⟩, isClassical_swapCodes (by omega) (by unfold Wtot pqpWidth; omega)⟩
    · rw [IsClassical.cons]
      refine ⟨⟨rfl, by unfold Wtot pqpWidth; simp [WellFormed]; omega⟩, fun g hg => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range] at hj
      exact ⟨rfl, by unfold Wtot pqpWidth; simp [WellFormed]; omega⟩
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, by unfold Wtot pqpWidth; simp [WellFormed]; omega⟩
  -- Check `postCodes` predicate on any `y` agreeing off `0..m-1` with `auxOf z c h`.
  have hpost_iff (z : Fin p → Bool) (c : Bool) (h : Fin (p + 2) → Bool) (y : Fin Wtot → Bool)
      (hag : AgreeOff (Fin.castLEEmb hmW) y (auxOf z c h)) :
      classicalRun (pqpPostCodes m p) y ∈ accepting Wtot ↔
        (if c then ¬(∀ j : Fin (p + 2), h j = true) else y ⟨0, hW_pos⟩ = true) := by
    have hy_off (q : ℕ) (hq1 : m ≤ q) (hq2 : q < Wtot) : readBit y q = auxOf z c h ⟨q, hq2⟩ := by
      rw [readBit_of_lt _ hq2]
      exact hag ⟨q, hq2⟩ (fun i hi => by
        have := congrArg Fin.val hi
        simp only [Fin.castLEEmb_apply, Fin.val_castLE] at this
        have := i.2; omega)
    let coin := m + p
    let hPos := m + p + 1
    let andPos := m + 2 * p + 3
    let all1 := andPos + (p + 2)
    let out := m + 3 * p + 6
    have hy_coin : readBit y coin = c := by
      rw [hy_off coin (by omega) (by unfold Wtot pqpWidth; omega)]
      simp [auxOf, coin]
    have hy_h (j : ℕ) (hj : j < p + 2) : readBit y (hPos + j) = h ⟨j, hj⟩ := by
      rw [hy_off (hPos + j) (by omega) (by unfold Wtot pqpWidth; omega)]
      have h1 : ¬(m ≤ hPos + j ∧ hPos + j < m + p) := by omega
      have h2 : hPos + j ≠ m + p := by omega
      have h3 : m + p + 1 ≤ hPos + j ∧ hPos + j < m + 2 * p + 3 := by omega
      simp only [auxOf, dite_eq_right h1, ite_eq_right h2, dite_eq_left h3]
      congr 1; ext; dsimp only [hPos]; omega
    have hy_zero (q : ℕ) (hq1 : andPos ≤ q) (hq2 : q < Wtot) : readBit y q = false := by
      rw [hy_off q (by omega) hq2]
      have h1 : ¬(m ≤ q ∧ q < m + p) := by omega
      have h2 : q ≠ m + p := by omega
      have h3 : ¬(m + p + 1 ≤ q ∧ q < m + 2 * p + 3) := by omega
      simp only [auxOf, dite_eq_right h1, ite_eq_right h2, dite_eq_right h3]
    -- Prefix AND computes `decide (∀ j : Fin (p + 2), h j = true)` into `all1`.
    set Y0 := classicalStep (false, andPos, []) y
    have hpref : ∀ k ≤ p + 2,
        let Z := classicalRun ((List.range k).map fun j =>
          (false, andPos + j + 1, [andPos + j, hPos + j])) Y0
        readBit Z (andPos + k) = decide (∀ j : Fin (p + 2), j.1 < k → h j = true) ∧
        (∀ q, (q < andPos + 1 ∨ andPos + k + 1 ≤ q) → readBit Z q = readBit Y0 q) := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨?_, fun _ _ => rfl⟩
        simp only [List.range_zero, List.map_nil, classicalRun_nil, add_zero, Y0,
          readBit_classicalStep, target_mk, controls_mk, List.all_nil, Bool.and_true,
          show andPos < Wtot by unfold Wtot pqpWidth; omega, and_true, decide_true,
          Nat.not_lt_zero, IsEmpty.forall_iff, implies_true]
        rw [hy_zero andPos le_rfl (by unfold Wtot pqpWidth; omega)]; rfl
      | succ k ih =>
        obtain ⟨ih1, ih2⟩ := ih (by omega)
        rw [List.range_succ, List.map_append, List.map_singleton, classicalRun_append,
          classicalRun_cons, classicalRun_nil]
        set Zp := classicalRun ((List.range k).map fun j =>
          (false, andPos + j + 1, [andPos + j, hPos + j])) Y0
        refine ⟨?_, fun q hq => ?_⟩
        · rw [readBit_classicalStep, ← add_assoc]
          simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true,
            show andPos + k + 1 < Wtot by unfold Wtot pqpWidth; omega, and_true, decide_true,
            Bool.true_and]
          have hcur : readBit Zp (andPos + k + 1) = false := by
            rw [ih2 (andPos + k + 1) (Or.inr (by omega)), readBit_classicalStep]
            simp only [target_mk, controls_mk, show andPos + k + 1 ≠ andPos by omega, false_and,
              decide_false, Bool.false_and, Bool.xor_false]
            exact hy_zero (andPos + k + 1) (by omega) (by unfold Wtot pqpWidth; omega)
          have hhk : readBit Zp (hPos + k) = h ⟨k, by omega⟩ := by
            rw [ih2 (hPos + k) (Or.inl (by omega)), readBit_classicalStep]
            simp only [target_mk, controls_mk, show hPos + k ≠ andPos by omega, false_and,
              decide_false, Bool.false_and, Bool.xor_false, hy_h k (by omega)]
          rw [hcur, Bool.false_xor, ih1, hhk]
          by_cases h1 : ∀ j : Fin (p + 2), j.1 < k → h j = true
          · by_cases h2 : h ⟨k, by omega⟩ = true
            · rw [decide_eq_true h1, h2, Bool.and_true, decide_eq_true]
              intro j hj
              rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with heq | hlt
              · convert h2 using 2; exact Fin.ext heq
              · exact h1 j hlt
            · rw [decide_eq_true h1, Bool.eq_false_iff.mpr h2, Bool.and_false, decide_eq_false]
              intro ha; exact h2 (ha ⟨k, by omega⟩ (Nat.lt_succ_self k))
          · rw [decide_eq_false h1, Bool.false_and, decide_eq_false]
            intro ha; exact h1 fun j hj => ha j (Nat.lt_succ_of_lt hj)
        · rw [readBit_classicalStep]
          simp only [target_mk, controls_mk, show q ≠ andPos + k + 1 by omega, false_and,
            decide_false, Bool.false_and, Bool.xor_false]
          exact ih2 q (by omega)
    obtain ⟨hP1, hP2⟩ := hpref (p + 2) le_rfl
    set Y1 := classicalRun ((false, andPos, []) :: (List.range (p + 2)).map fun j =>
      (false, andPos + j + 1, [andPos + j, hPos + j])) y
    have hY1_all1 : readBit Y1 all1 = decide (∀ j : Fin (p + 2), h j = true) := by
      have heq : Y1 = classicalRun ((List.range (p + 2)).map fun j =>
          (false, andPos + j + 1, [andPos + j, hPos + j])) Y0 := rfl
      rw [heq, hP1]
      exact decide_eq_decide.mpr ⟨fun ha j => ha j j.2, fun ha j _ => ha j⟩
    have hY1_coin : readBit Y1 coin = c := by
      have heq : Y1 = classicalRun ((List.range (p + 2)).map fun j =>
          (false, andPos + j + 1, [andPos + j, hPos + j])) Y0 := rfl
      rw [heq, hP2 coin (Or.inl (by omega)), readBit_classicalStep]
      simp [show coin ≠ andPos by omega, hy_coin]
    have hY1_0 : readBit Y1 0 = y ⟨0, hW_pos⟩ := by
      have heq : Y1 = classicalRun ((List.range (p + 2)).map fun j =>
          (false, andPos + j + 1, [andPos + j, hPos + j])) Y0 := rfl
      rw [heq, hP2 0 (Or.inl (by omega)), readBit_classicalStep]
      simp [show (0 : ℕ) ≠ andPos by omega, readBit_of_lt _ hW_pos]
    have hY1_out : readBit Y1 out = false := by
      have heq : Y1 = classicalRun ((List.range (p + 2)).map fun j =>
          (false, andPos + j + 1, [andPos + j, hPos + j])) Y0 := rfl
      rw [heq, hP2 out (Or.inr (by omega)), readBit_classicalStep]
      simp [show out ≠ andPos by omega, hy_zero out (by omega) (by unfold Wtot pqpWidth; omega)]
    rw [mem_accepting hW_pos, ← readBit_of_lt (classicalRun (pqpPostCodes m p) y) hW_pos]
    unfold pqpPostCodes
    dsimp only
    rw [classicalRun_append, classicalRun_append,
      readBit_classicalRun_swapCodes (by omega) (by unfold Wtot pqpWidth; omega)]
    change readBit (classicalRun
        [(false, out, [coin, all1]), (false, out, [coin]),
          (false, coin, []), (false, out, [coin, 0])] Y1) out = true ↔ _
    simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk, controls_mk,
      List.all_cons, List.all_nil, Bool.and_true,
      show out < Wtot by unfold Wtot pqpWidth; omega,
      show coin < Wtot by unfold Wtot pqpWidth; omega, and_true, decide_true, Bool.true_and,
      show (0 : ℕ) ≠ coin by omega, show (0 : ℕ) ≠ out by omega, show coin ≠ out by omega,
      show out ≠ coin by omega,
      decide_false, Bool.false_and, Bool.xor_false, hY1_out, hY1_coin, hY1_all1, hY1_0]
    cases c
    · simp
    · by_cases hall : ∀ j : Fin (p + 2), h j = true <;> simp [hall]
  -- Step 1+2: Evaluate `H` + `EPR CNOT` + `W.gates n` explicitly!
  have hprep :
      (ofOracleCodes Wtot U (pqpHadamardCodes n m p ++
          embedClassicalCodes (pqpEprCnotCodes n m p))).eval (ket (inputState Wtot x)) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (p + 1 + (p + 2)) •
          ∑ z : Fin p → Bool, ∑ c : Bool, ∑ h : Fin (p + 2) → Bool,
            embedState (Fin.castLEEmb hmW) (auxOf z c h)
              (embedState (W.witnessQubits n) (inputState m x) (ket z)) := by
    have hpow_qs : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ qs.length =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (p + 1 + (p + 2)) := by rw [hqs_len]
    rw [ofOracleCodes_append, Circuit.eval_append, hqs_map,
      eval_hadamard_list_ket U qs hqs_nd hqs_lt (inputState Wtot x) hqs_zero, hpow_qs,
      ofOracleCodes_embedClassicalCodes, map_smul, map_sum]
    congr 1
    let eIdx : (Fin p → Bool) × Bool × (Fin (p + 2) → Bool) ≃ (Fin qs.length → Bool) :=
      { toFun := fun ⟨z, c, h⟩ i =>
          if h1 : i.1 < p then z ⟨i.1, h1⟩
          else if i.1 = p then c
          else h ⟨i.1 - (p + 1), by omega⟩
        invFun := fun s =>
          (fun j => s ⟨j.1, by omega⟩, s ⟨p, by omega⟩, fun k => s ⟨p + 1 + k.1, by omega⟩)
        left_inv := fun ⟨z, c, h⟩ => by
          ext i
          · simp [i.2]
          · simp
          · simp only [show ¬(p + 1 + i.1 < p) by omega, ↓reduceDIte,
              show p + 1 + i.1 ≠ p by omega, ↓reduceIte]
            congr 1; ext; dsimp only; omega
        right_inv := fun s => by
          funext i
          dsimp only
          split_ifs with h1 h2
          · rfl
          · congr 1; ext; exact h2.symm
          · congr 1; ext; dsimp only; omega }
    conv_lhs => rw [← Equiv.sum_comp eIdx]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun h _ => ?_
    rw [Circuit.eval_ofCodes_ket hcl_epr, embedState_ket, embedState_ket]
    congr 1
    refine funext_readBit fun q => ?_
    have hcopy_eq : pqpEprCnotCodes n m p = copyRange n m p := rfl
    rw [hcopy_eq, readBit_classicalRun_copyRange (Or.inl hnp) (by omega)
      (by unfold Wtot pqpWidth; omega)]
    -- Helper: read a bit of the pre-CNOT state!
    let pre : Fin Wtot → Bool := fun j =>
      if h_ex : ∃ i : Fin qs.length, qs[i.1] = j.1 then
        eIdx (z, c, h) h_ex.choose
      else inputState Wtot x j
    have hpre_at (q : ℕ) (hq : q < Wtot) :
        readBit pre q =
          if h1 : q < n then x.getD q false
          else if h2 : n ≤ q ∧ q < n + p then z ⟨q - n, by omega⟩
          else if q = m + p then c
          else if h3 : m + p + 1 ≤ q ∧ q < m + 2 * p + 3 then h ⟨q - (m + p + 1), by omega⟩
          else false := by
      rw [readBit_of_lt _ hq]
      dsimp only [pre]
      by_cases h1 : q < n
      · rw [dite_eq_left h1, dite_eq_right]
        · rfl
        · rintro ⟨i, hi⟩
          have hmem : q ∈ qs := hi ▸ List.getElem_mem i.2
          simp only [qs, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hmem
          rcases hmem with (⟨j, hj, rfl⟩ | rfl) | ⟨j, hj, rfl⟩ <;> omega
      · rw [dite_eq_right h1]
        by_cases h2 : n ≤ q ∧ q < n + p
        · have hq_val : qs[q - n]'(by rw [hqs_len]; omega) = q := by
            simp only [qs]
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega)]
            simp; omega
          have hex : ∃ i : Fin qs.length, qs[i.1] = q :=
            ⟨⟨q - n, by rw [hqs_len]; omega⟩, hq_val⟩
          have hch : hex.choose.1 = q - n :=
            (List.Nodup.getElem_inj_iff hqs_nd).mp (hex.choose_spec.trans hq_val.symm)
          rw [dite_eq_left h2, dite_eq_left hex]
          simp only [eIdx, Equiv.coe_fn_mk, hch, show q - n < p by omega, ↓reduceDIte]
        · rw [dite_eq_right h2]
          by_cases h3 : q = m + p
          · have hq_val : qs[p]'(by rw [hqs_len]; omega) = q := by
              simp only [qs]
              rw [List.getElem_append_left (by simp),
                List.getElem_append_right (by simp)]
              simp [h3]
            have hex : ∃ i : Fin qs.length, qs[i.1] = q :=
              ⟨⟨p, by rw [hqs_len]; omega⟩, hq_val⟩
            have hch : hex.choose.1 = p :=
              (List.Nodup.getElem_inj_iff hqs_nd).mp (hex.choose_spec.trans hq_val.symm)
            rw [ite_eq_left h3, dite_eq_left hex]
            simp [eIdx, hch]
          · rw [ite_eq_right h3]
            by_cases h4 : m + p + 1 ≤ q ∧ q < m + 2 * p + 3
            · have hq_val : qs[p + 1 + (q - (m + p + 1))]'(by rw [hqs_len]; omega) = q := by
                simp only [qs]
                rw [List.getElem_append_right (by simp)]
                simp; omega
              have hex : ∃ i : Fin qs.length, qs[i.1] = q :=
                ⟨⟨p + 1 + (q - (m + p + 1)), by rw [hqs_len]; omega⟩, hq_val⟩
              have hch : hex.choose.1 = p + 1 + (q - (m + p + 1)) :=
                (List.Nodup.getElem_inj_iff hqs_nd).mp (hex.choose_spec.trans hq_val.symm)
              rw [dite_eq_left h4, dite_eq_left hex]
              simp only [eIdx, Equiv.coe_fn_mk, hch,
                show ¬(p + 1 + (q - (m + p + 1)) < p) by omega, ↓reduceDIte,
                show p + 1 + (q - (m + p + 1)) ≠ p by omega, ↓reduceIte]
              congr 1; ext; dsimp only; omega
            · rw [dite_eq_right h4, dite_eq_right]
              · simp [inputState, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_none (by omega : x.length ≤ q)]
              · rintro ⟨i, hi⟩
                have hmem : q ∈ qs := hi ▸ List.getElem_mem i.2
                simp only [qs, List.mem_append, List.mem_map, List.mem_range,
                  List.mem_singleton] at hmem
                rcases hmem with (⟨j, hj, rfl⟩ | rfl) | ⟨j, hj, rfl⟩ <;> omega
    -- Check equality at every position `q`!
    by_cases hqW : q < Wtot
    · by_cases hqm : q < m
      · rw [ite_eq_right (by omega), hpre_at q hqW, readBit_of_lt _ hqW]
        change _ = glue (Fin.castLEEmb hmW) (glue (W.witnessQubits n) z (inputState m x))
          (auxOf z c h) (Fin.castLEEmb hmW ⟨q, hqm⟩)
        rw [glue_apply_emb]
        by_cases h1 : q < n
        · rw [dite_eq_left h1, glue_of_not _ _ _ (fun i hi => by
            have hval : (i : ℕ) + n = q := congrArg Fin.val hi
            omega)]
          rfl
        · rw [dite_eq_right h1]
          by_cases h2 : n ≤ q ∧ q < n + p
          · rw [dite_eq_left h2]
            have hqemb : (⟨q, hqm⟩ : Fin m) = W.witnessQubits n ⟨q - n, by omega⟩ := by
              ext
              change q = (q - n) + n
              omega
            rw [hqemb, glue_apply_emb]
          · rw [dite_eq_right h2, ite_eq_right (by omega), dite_eq_right (by omega),
              glue_of_not _ _ _ (fun i hi => by
                have hval : (i : ℕ) + n = q := congrArg Fin.val hi
                have hi2 : i.1 < p := i.2
                omega)]
            simp [inputState, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (by omega : x.length ≤ q)]
      · rw [readBit_glue_of_forall_ne (Fin.castLEEmb hmW) _ _ (fun i => by
            have hi := i.2
            intro h
            simp only [Fin.castLEEmb_apply, Fin.val_castLE] at h
            omega)]
        by_cases hepr : m ≤ q ∧ q < m + p
        · rw [ite_eq_left hepr, hpre_at q hqW,
            hpre_at (n + (q - m)) (by omega), readBit_of_lt _ hqW]
          simp [auxOf, hepr, show ¬(q < n) by omega, show ¬(n ≤ q ∧ q < n + p) by omega,
            show q ≠ m + p by omega, show ¬(m + p < q ∧ q < m + 2 * p + 3) by omega,
            show ¬(n + (q - m) < n) by omega, show n ≤ n + (q - m) ∧ n + (q - m) < n + p by omega]
        · rw [ite_eq_right hepr, hpre_at q hqW, readBit_of_lt _ hqW]
          simp only [auxOf, dite_eq_right hepr, show ¬(q < n) by omega, ↓reduceDIte,
            show ¬(n ≤ q ∧ q < n + p) by omega]
    · rw [ite_eq_right (by unfold Wtot pqpWidth at hqW; omega),
        readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
  -- Apply `W.gates n` via `ofOracleCodes_mono` + `Circuit.eval_mapWires_embedState`,
  -- then `measureProb_eval_ofCodes` on `pqpPostCodes`!
  simp only [oracleAcceptProb_eq]
  change measureProb ((ofOracleCodes Wtot U (pqpFullCodes n m p (W.gates n))).eval
    (ket (inputState Wtot x))) (accepting Wtot) = _
  rw [pqpFullCodes, ofOracleCodes_append, ofOracleCodes_append, Circuit.eval_append,
    Circuit.eval_append, hprep, ofOracleCodes_mono hmW U (W.wellFormed n), map_smul, map_sum]
  simp only [map_sum, Circuit.eval_mapWires_embedState]
  rw [ofOracleCodes_embedClassicalCodes, Circuit.measureProb_eval_ofCodes hcl_post]
  -- Pairwise disjoint support on `(z, c, h)` off `0..m-1`:
  have huniq : ∀ (z₁ z₂ : Fin p → Bool) (c₁ c₂ : Bool) (h₁ h₂ : Fin (p + 2) → Bool)
      (y : Fin Wtot → Bool),
      AgreeOff (Fin.castLEEmb hmW) y (auxOf z₁ c₁ h₁) →
      AgreeOff (Fin.castLEEmb hmW) y (auxOf z₂ c₂ h₂) →
      z₁ = z₂ ∧ c₁ = c₂ ∧ h₁ = h₂ := by
    intro z₁ z₂ c₁ c₂ h₁ h₂ y ha1 ha2
    have hnot (q : ℕ) (hq1 : m ≤ q) (hq2 : q < Wtot) :
        ∀ i : Fin m, Fin.castLEEmb hmW i ≠ ⟨q, hq2⟩ := fun i hi => by
      have := congrArg Fin.val hi
      simp only [Fin.castLEEmb_apply, Fin.val_castLE] at this
      have := i.2; omega
    refine ⟨funext fun j => ?_, ?_, funext fun j => ?_⟩
    · have hq : m + j.1 < Wtot := by unfold Wtot pqpWidth; omega
      have e1 := ha1 ⟨m + j.1, hq⟩ (hnot _ (by omega) hq)
      have e2 := ha2 ⟨m + j.1, hq⟩ (hnot _ (by omega) hq)
      have hv (z : Fin p → Bool) (c : Bool) (h : Fin (p + 2) → Bool) :
          auxOf z c h ⟨m + j.1, hq⟩ = z j := by
        simp only [auxOf, dite_eq_left (show m ≤ m + j.1 ∧ m + j.1 < m + p by omega)]
        congr 1; ext; dsimp only; omega
      rw [hv] at e1 e2; exact e1.symm.trans e2
    · have hq : m + p < Wtot := by unfold Wtot pqpWidth; omega
      have e1 := ha1 ⟨m + p, hq⟩ (hnot _ (by omega) hq)
      have e2 := ha2 ⟨m + p, hq⟩ (hnot _ (by omega) hq)
      simp only [auxOf, dite_eq_right (show ¬(m ≤ m + p ∧ m + p < m + p) by omega)] at e1 e2
      exact e1.symm.trans e2
    · have hq : m + p + 1 + j.1 < Wtot := by unfold Wtot pqpWidth; omega
      have e1 := ha1 ⟨m + p + 1 + j.1, hq⟩ (hnot _ (by omega) hq)
      have e2 := ha2 ⟨m + p + 1 + j.1, hq⟩ (hnot _ (by omega) hq)
      have hv (z : Fin p → Bool) (c : Bool) (h : Fin (p + 2) → Bool) :
          auxOf z c h ⟨m + p + 1 + j.1, hq⟩ = h j := by
        simp only [auxOf,
          dite_eq_right (show ¬(m ≤ m + p + 1 + j.1 ∧ m + p + 1 + j.1 < m + p) by omega),
          ite_eq_right (show m + p + 1 + j.1 ≠ m + p by omega),
          dite_eq_left (show m + p + 1 ≤ m + p + 1 + j.1 ∧ m + p + 1 + j.1 < m + 2 * p + 3
            by omega)]
        congr 1; ext; dsimp only; omega
      rw [hv] at e1 e2; exact e1.symm.trans e2
  have hscale : ‖((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (p + 1 + (p + 2)))‖ ^ 2 =
      ((2 : ℝ) ^ (p + 1 + (p + 2)))⁻¹ := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      ← pow_mul, mul_comm _ 2, pow_mul, inv_pow, Real.sq_sqrt (by norm_num), inv_pow]
  -- Pull out the scalar `2^{-(2p+3)}` and collapse the sum over `y` and `(z, c, h)`.
  have hsum_y :
      (∑ y : Fin Wtot → Bool,
        if classicalRun (pqpPostCodes m p) y ∈ accepting Wtot then
          ‖((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (p + 1 + (p + 2)) •
            ∑ z : Fin p → Bool, ∑ c : Bool, ∑ h : Fin (p + 2) → Bool,
              embedState (Fin.castLEEmb hmW) (auxOf z c h)
                ((ofOracleCodes m U (W.gates n)).eval
                  (embedState (W.witnessQubits n) (inputState m x) (ket z)))).ofLp y‖ ^ 2
        else 0) =
      ((2 : ℝ) ^ (p + 1 + (p + 2)))⁻¹ *
        ∑ z : Fin p → Bool, ∑ c : Bool, ∑ h : Fin (p + 2) → Bool,
          if c then if ¬(∀ j : Fin (p + 2), h j = true) then (1 : ℝ) else 0
          else W.acceptProb U x (ket z) := by
    -- Compute pointwise squared amplitude at `y`.
    have hpt (y : Fin Wtot → Bool) :
        ‖((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (p + 1 + (p + 2)) •
          ∑ z : Fin p → Bool, ∑ c : Bool, ∑ h : Fin (p + 2) → Bool,
            embedState (Fin.castLEEmb hmW) (auxOf z c h)
              ((ofOracleCodes m U (W.gates n)).eval
                (embedState (W.witnessQubits n) (inputState m x) (ket z)))).ofLp y‖ ^ 2 =
        ((2 : ℝ) ^ (p + 1 + (p + 2)))⁻¹ *
          ∑ z : Fin p → Bool, ∑ c : Bool, ∑ h : Fin (p + 2) → Bool,
            if AgreeOff (Fin.castLEEmb hmW) y (auxOf z c h) then
              ‖((ofOracleCodes m U (W.gates n)).eval
                (embedState (W.witnessQubits n) (inputState m x) (ket z))).ofLp
                  (y ∘ Fin.castLEEmb hmW)‖ ^ 2
            else 0 := by
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, hscale]
      congr 1
      simp only [WithLp.ofLp_sum, Finset.sum_apply, embedState_apply]
      by_cases hex : ∃ t : (Fin p → Bool) × Bool × (Fin (p + 2) → Bool),
          AgreeOff (Fin.castLEEmb hmW) y (auxOf t.1 t.2.1 t.2.2)
      · obtain ⟨⟨z₀, c₀, h₀⟩, h0⟩ := hex
        have hsum_single {α : Type} [AddCommMonoid α]
            (f : (Fin p → Bool) → Bool → (Fin (p + 2) → Bool) → α)
            (hzero : ∀ z c h, (z ≠ z₀ ∨ c ≠ c₀ ∨ h ≠ h₀) → f z c h = 0) :
            ∑ z, ∑ c, ∑ h, f z c h = f z₀ c₀ h₀ := by
          rw [Finset.sum_eq_single z₀]
          · rw [Finset.sum_eq_single c₀]
            · rw [Finset.sum_eq_single h₀]
              · intro h _ hh; exact hzero z₀ c₀ h (Or.inr (Or.inr hh))
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro c _ hc
              exact Finset.sum_eq_zero fun h _ => hzero z₀ c h (Or.inr (Or.inl hc))
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro z _ hz
            exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun h _ =>
              hzero z c h (Or.inl hz)
          · intro h; exact absurd (Finset.mem_univ _) h
        have hlhs : (∑ z : Fin p → Bool, ∑ c : Bool, ∑ h : Fin (p + 2) → Bool,
            if AgreeOff (Fin.castLEEmb hmW) y (auxOf z c h) then
              ((ofOracleCodes m U (W.gates n)).eval
                (embedState (W.witnessQubits n) (inputState m x) (ket z))).ofLp
                  (y ∘ Fin.castLEEmb hmW)
            else (0 : ℂ)) =
            ((ofOracleCodes m U (W.gates n)).eval
              (embedState (W.witnessQubits n) (inputState m x) (ket z₀))).ofLp
                (y ∘ Fin.castLEEmb hmW) := by
          have h1 := hsum_single (α := ℂ) (fun z c h =>
            if AgreeOff (Fin.castLEEmb hmW) y (auxOf z c h) then
              ((ofOracleCodes m U (W.gates n)).eval
                (embedState (W.witnessQubits n) (inputState m x) (ket z))).ofLp
                  (y ∘ Fin.castLEEmb hmW)
            else (0 : ℂ))
            (fun z c h hne => ite_eq_right fun ha => by
              have := huniq z z₀ c c₀ h h₀ y ha h0; tauto)
          exact h1.trans (ite_eq_left h0)
        have hrhs : (∑ z : Fin p → Bool, ∑ c : Bool, ∑ h : Fin (p + 2) → Bool,
            if AgreeOff (Fin.castLEEmb hmW) y (auxOf z c h) then
              ‖((ofOracleCodes m U (W.gates n)).eval
                (embedState (W.witnessQubits n) (inputState m x) (ket z))).ofLp
                  (y ∘ Fin.castLEEmb hmW)‖ ^ 2
            else (0 : ℝ)) =
            ‖((ofOracleCodes m U (W.gates n)).eval
              (embedState (W.witnessQubits n) (inputState m x) (ket z₀))).ofLp
                (y ∘ Fin.castLEEmb hmW)‖ ^ 2 := by
          have h1 := hsum_single (α := ℝ) (fun z c h =>
            if AgreeOff (Fin.castLEEmb hmW) y (auxOf z c h) then
              ‖((ofOracleCodes m U (W.gates n)).eval
                (embedState (W.witnessQubits n) (inputState m x) (ket z))).ofLp
                  (y ∘ Fin.castLEEmb hmW)‖ ^ 2
            else (0 : ℝ))
            (fun z c h hne => ite_eq_right fun ha => by
              have := huniq z z₀ c c₀ h h₀ y ha h0; tauto)
          exact h1.trans (ite_eq_left h0)
        rw [hlhs, hrhs]
      · push Not at hex
        have hno (z : Fin p → Bool) (c : Bool) (h : Fin (p + 2) → Bool) :
            ¬AgreeOff (Fin.castLEEmb hmW) y (auxOf z c h) := hex (z, c, h)
        simp [hno]
    have hpull : (∑ y : Fin Wtot → Bool,
        if classicalRun (pqpPostCodes m p) y ∈ accepting Wtot then
          ‖((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (p + 1 + (p + 2)) •
            ∑ z : Fin p → Bool, ∑ c : Bool, ∑ h : Fin (p + 2) → Bool,
              embedState (Fin.castLEEmb hmW) (auxOf z c h)
                ((ofOracleCodes m U (W.gates n)).eval
                  (embedState (W.witnessQubits n) (inputState m x) (ket z)))).ofLp y‖ ^ 2
        else 0) =
      ((2 : ℝ) ^ (p + 1 + (p + 2)))⁻¹ *
        ∑ y : Fin Wtot → Bool,
          if classicalRun (pqpPostCodes m p) y ∈ accepting Wtot then
            ∑ z : Fin p → Bool, ∑ c : Bool, ∑ h : Fin (p + 2) → Bool,
              if AgreeOff (Fin.castLEEmb hmW) y (auxOf z c h) then
                ‖((ofOracleCodes m U (W.gates n)).eval
                  (embedState (W.witnessQubits n) (inputState m x) (ket z))).ofLp
                    (y ∘ Fin.castLEEmb hmW)‖ ^ 2
              else 0
          else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hpt y]
      split_ifs <;> simp
    rw [hpull]
    congr 1
    calc (∑ y : Fin Wtot → Bool,
          if classicalRun (pqpPostCodes m p) y ∈ accepting Wtot then
            ∑ z : Fin p → Bool, ∑ c : Bool, ∑ h : Fin (p + 2) → Bool,
              if AgreeOff (Fin.castLEEmb hmW) y (auxOf z c h) then
                ‖((ofOracleCodes m U (W.gates n)).eval
                  (embedState (W.witnessQubits n) (inputState m x) (ket z))).ofLp
                    (y ∘ Fin.castLEEmb hmW)‖ ^ 2
              else 0
          else 0)
        = ∑ z : Fin p → Bool, ∑ c : Bool, ∑ h : Fin (p + 2) → Bool, ∑ y : Fin Wtot → Bool,
            if classicalRun (pqpPostCodes m p) y ∈ accepting Wtot ∧
                AgreeOff (Fin.castLEEmb hmW) y (auxOf z c h) then
              ‖((ofOracleCodes m U (W.gates n)).eval
                (embedState (W.witnessQubits n) (inputState m x) (ket z))).ofLp
                  (y ∘ Fin.castLEEmb hmW)‖ ^ 2
            else 0 := by
          have hrw : ∀ y : Fin Wtot → Bool,
              (if classicalRun (pqpPostCodes m p) y ∈ accepting Wtot then
                ∑ z : Fin p → Bool, ∑ c : Bool, ∑ h : Fin (p + 2) → Bool,
                  if AgreeOff (Fin.castLEEmb hmW) y (auxOf z c h) then
                    ‖((ofOracleCodes m U (W.gates n)).eval
                      (embedState (W.witnessQubits n) (inputState m x) (ket z))).ofLp
                        (y ∘ Fin.castLEEmb hmW)‖ ^ 2
                  else 0
              else 0) =
              ∑ z : Fin p → Bool, ∑ c : Bool, ∑ h : Fin (p + 2) → Bool,
                if classicalRun (pqpPostCodes m p) y ∈ accepting Wtot ∧
                    AgreeOff (Fin.castLEEmb hmW) y (auxOf z c h) then
                  ‖((ofOracleCodes m U (W.gates n)).eval
                    (embedState (W.witnessQubits n) (inputState m x) (ket z))).ofLp
                      (y ∘ Fin.castLEEmb hmW)‖ ^ 2
                else 0 := by
            intro y
            by_cases hacc : classicalRun (pqpPostCodes m p) y ∈ accepting Wtot <;> simp [hacc]
          simp only [hrw]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ z : Fin p → Bool, ∑ c : Bool, ∑ h : Fin (p + 2) → Bool,
            if c then if ¬(∀ j : Fin (p + 2), h j = true) then (1 : ℝ) else 0
            else W.acceptProb U x (ket z) := by
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun c _ =>
            Finset.sum_congr rfl fun h _ => ?_
          set φ := (ofOracleCodes m U (W.gates n)).eval
            (embedState (W.witnessQubits n) (inputState m x) (ket z))
          have hnorm_φ : ∑ u : Fin m → Bool, ‖φ.ofLp u‖ ^ 2 = 1 := by
            rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map,
              LinearIsometry.norm_map, norm_ket, one_pow]
          cases c
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hstep : ∀ y : Fin Wtot → Bool,
                (if classicalRun (pqpPostCodes m p) y ∈ accepting Wtot ∧
                    AgreeOff (Fin.castLEEmb hmW) y (auxOf z false h) then
                  ‖φ.ofLp (y ∘ Fin.castLEEmb hmW)‖ ^ 2 else 0) =
                (if AgreeOff (Fin.castLEEmb hmW) y (auxOf z false h) then
                  (if (y ∘ Fin.castLEEmb hmW) ⟨0, hm0⟩ = true then
                    ‖φ.ofLp (y ∘ Fin.castLEEmb hmW)‖ ^ 2 else 0)
                else 0) := by
              intro y
              by_cases hag : AgreeOff (Fin.castLEEmb hmW) y (auxOf z false h)
              · rw [ite_eq_left hag]
                have hiff := hpost_iff z false h y hag
                simp only [Bool.false_eq_true, ↓reduceIte] at hiff
                have h0eq : (y ∘ Fin.castLEEmb hmW) ⟨0, hm0⟩ = y ⟨0, hW_pos⟩ := rfl
                rw [h0eq]
                by_cases hy0 : y ⟨0, hW_pos⟩ = true <;> simp [hag, hiff, hy0]
              · simp [hag]
            simp_rw [hstep]
            rw [sum_agreeOff_comp (Fin.castLEEmb hmW) (auxOf z false h)
                (fun u => if u ⟨0, hm0⟩ = true then ‖φ.ofLp u‖ ^ 2 else 0),
              ← Finset.sum_filter]
            have hfilt : (Finset.univ.filter fun u : Fin m → Bool => u ⟨0, hm0⟩ = true) =
                accepting m := by ext u; simp [mem_accepting hm0]
            rw [hfilt]; rfl
          · simp only [↓reduceIte]
            by_cases hall : ∀ j : Fin (p + 2), h j = true
            · rw [ite_eq_right (not_not.mpr hall)]
              refine Finset.sum_eq_zero fun y _ => ?_
              by_cases hag : AgreeOff (Fin.castLEEmb hmW) y (auxOf z true h)
              · have hiff := hpost_iff z true h y hag
                simp [hag, hiff, hall]
              · simp [hag]
            · simp only [hall, not_false_eq_true, ↓reduceIte]
              have hstep : ∀ y : Fin Wtot → Bool,
                  (if classicalRun (pqpPostCodes m p) y ∈ accepting Wtot ∧
                      AgreeOff (Fin.castLEEmb hmW) y (auxOf z true h) then
                    ‖φ.ofLp (y ∘ Fin.castLEEmb hmW)‖ ^ 2 else 0) =
                  (if AgreeOff (Fin.castLEEmb hmW) y (auxOf z true h) then
                    ‖φ.ofLp (y ∘ Fin.castLEEmb hmW)‖ ^ 2 else 0) := by
                intro y
                by_cases hag : AgreeOff (Fin.castLEEmb hmW) y (auxOf z true h)
                · have hiff := hpost_iff z true h y hag
                  simp [hag, hiff, hall]
                · simp [hag]
              simp_rw [hstep]
              rw [sum_agreeOff_comp (Fin.castLEEmb hmW) (auxOf z true h)
                (fun u => ‖φ.ofLp u‖ ^ 2)]
              exact hnorm_φ
  rw [hsum_y]
  -- Evaluate the elementary finite sum over `c : Bool` and `h : Fin (p + 2) → Bool`!
  have hsum_h_one : (∑ h : Fin (p + 2) → Bool,
      if ¬(∀ j : Fin (p + 2), h j = true) then (1 : ℝ) else 0) = (2 : ℝ) ^ (p + 2) - 1 := by
    have hsplit : (∑ h : Fin (p + 2) → Bool,
          if ¬(∀ j : Fin (p + 2), h j = true) then (1 : ℝ) else 0) +
        (∑ h : Fin (p + 2) → Bool,
          if ∀ j : Fin (p + 2), h j = true then (1 : ℝ) else 0) = (2 : ℝ) ^ (p + 2) := by
      rw [← Finset.sum_add_distrib]
      calc ∑ h : Fin (p + 2) → Bool,
            ((if ¬∀ j : Fin (p + 2), h j = true then (1 : ℝ) else 0) +
              if ∀ j : Fin (p + 2), h j = true then (1 : ℝ) else 0)
          = ∑ _h : Fin (p + 2) → Bool, (1 : ℝ) :=
            Finset.sum_congr rfl fun h _ => by by_cases ha : ∀ j, h j = true <;> simp [ha]
        _ = (2 : ℝ) ^ (p + 2) := by simp
    have hone : (∑ h : Fin (p + 2) → Bool,
        if ∀ j : Fin (p + 2), h j = true then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single (fun _ => true)]
      · simp
      · intro h _ hne
        rw [ite_eq_right fun ha => hne (funext ha)]
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith
  have hinner (z : Fin p → Bool) :
      (∑ c : Bool, ∑ h : Fin (p + 2) → Bool,
        if c then if ¬(∀ j : Fin (p + 2), h j = true) then (1 : ℝ) else 0
        else W.acceptProb U x (ket z)) =
      (2 : ℝ) ^ (p + 2) * W.acceptProb U x (ket z) + ((2 : ℝ) ^ (p + 2) - 1) := by
    rw [Fintype.sum_bool, add_comm]
    simp only [Bool.false_eq_true, ↓reduceIte, hsum_h_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
  simp only [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  have hp_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hp2_pos : (0 : ℝ) < (2 : ℝ) ^ (p + 2) := by positivity
  have hpow : (2 : ℝ) ^ (p + 1 + (p + 2)) = 2 * (2 : ℝ) ^ p * (2 : ℝ) ^ (p + 2) := by
    rw [pow_add, pow_add, pow_one]; ring
  rw [hpow]
  field_simp [hp_pos.ne', hp2_pos.ne']

/-- Build the `UniformUnitaryOracleCircuitFamily` implementing `pqpFullCodes` for any strongly
amplified verifier `W`. -/
private def mkPQPCircuitOfVerifier (W : UniformUnitaryOracleVerifierFamily) :
    UniformUnitaryOracleCircuitFamily where
  width n := pqpWidth (W.width n) (W.witnessLength n)
  gates n := pqpFullCodes n (W.width n) (W.witnessLength n) (W.gates n)
  computableInPolyTime_width := by
    have hw := W.computableInPolyTime_width
    have hp := W.computableInPolyTime_witnessLength
    unfold pqpWidth; fun_prop
  computableInPolyTime_gates := by
    have hw := W.computableInPolyTime_width
    have hp := W.computableInPolyTime_witnessLength
    have hgs := W.computableInPolyTime_gates
    have hH : ComputableInPolyTime
        (fun n => pqpHadamardCodes n (W.width n) (W.witnessLength n))
        encUnary (encList encUnitaryOracleGateCode) := by
      unfold pqpHadamardCodes
      have hf1 : ComputableInPolyTime
          (fun q : ℕ × ℕ => UnitaryOracleGateCode.gate (false, true, q.1 + q.2, []))
          (encPair encUnary encUnary) encUnitaryOracleGateCode :=
        computableInPolyTime_unitaryOracleGateCode_gate (by fun_prop)
      have h1 : ComputableInPolyTime
          (fun n => (List.range (W.witnessLength n)).map fun j =>
            UnitaryOracleGateCode.gate (false, true, n + j, []))
          encUnary (encList encUnitaryOracleGateCode) :=
        ComputableInPolyTime.mapWith hf1 ComputableInPolyTime.id'
          (by fun_prop : ComputableInPolyTime (fun n => List.range (W.witnessLength n))
            encUnary (encList encUnary))
      have h2 : ComputableInPolyTime
          (fun n => [UnitaryOracleGateCode.gate (false, true, W.width n + W.witnessLength n, [])])
          encUnary (encList encUnitaryOracleGateCode) :=
        (ComputableInPolyTime.cons encUnitaryOracleGateCode).comp
          ((computableInPolyTime_unitaryOracleGateCode_gate (by fun_prop)).prod
            (ComputableInPolyTime.const []))
      have h3 : ComputableInPolyTime
          (fun n => (List.range (W.witnessLength n + 2)).map fun j =>
            UnitaryOracleGateCode.gate (false, true, W.width n + W.witnessLength n + 1 + j, []))
          encUnary (encList encUnitaryOracleGateCode) :=
        ComputableInPolyTime.mapWith hf1
          (by fun_prop : ComputableInPolyTime (fun n => W.width n + W.witnessLength n + 1)
            encUnary encUnary)
          (by fun_prop : ComputableInPolyTime (fun n => List.range (W.witnessLength n + 2))
            encUnary (encList encUnary))
      have happ := ComputableInPolyTime.listAppend encUnitaryOracleGateCode
      exact happ.comp ((happ.comp (h1.prod h2)).prod h3)
    have hepr : ComputableInPolyTime
        (fun n => embedClassicalCodes (pqpEprCnotCodes n (W.width n) (W.witnessLength n)))
        encUnary (encList encUnitaryOracleGateCode) :=
      computableInPolyTime_embedClassicalCodes
        (computableInPolyTime_copyRange ComputableInPolyTime.id' hw hp)
    have hpost : ComputableInPolyTime
        (fun n => embedClassicalCodes (pqpPostCodes (W.width n) (W.witnessLength n)))
        encUnary (encList encUnitaryOracleGateCode) := by
      unfold pqpPostCodes
      have hpref : ComputableInPolyTime
          (fun n => ((false, W.width n + 2 * W.witnessLength n + 3, []) : GateCode) ::
            (List.range (W.witnessLength n + 2)).map fun j =>
              ((false, W.width n + 2 * W.witnessLength n + 3 + j + 1,
                [W.width n + 2 * W.witnessLength n + 3 + j,
                  W.width n + W.witnessLength n + 1 + j]) : GateCode))
          encUnary (encList encGateCode) := by fun_prop
      have hmux : ComputableInPolyTime
          (fun n => ([(false, W.width n + 3 * W.witnessLength n + 6,
              [W.width n + W.witnessLength n,
                W.width n + 2 * W.witnessLength n + 3 + (W.witnessLength n + 2)]),
            (false, W.width n + 3 * W.witnessLength n + 6, [W.width n + W.witnessLength n]),
            (false, W.width n + W.witnessLength n, []),
            (false, W.width n + 3 * W.witnessLength n + 6,
              [W.width n + W.witnessLength n, 0])] : List GateCode))
          encUnary (encList encGateCode) := by fun_prop
      have hsw : ComputableInPolyTime
          (fun n => swapCodes (W.width n + 3 * W.witnessLength n + 6))
          encUnary (encList encGateCode) := by
        simp only [swapCodes, swapWireCodes]; fun_prop
      have happ := ComputableInPolyTime.listAppend encGateCode
      exact computableInPolyTime_embedClassicalCodes
        (happ.comp ((happ.comp (hpref.prod hmux)).prod hsw))
    have happO := ComputableInPolyTime.listAppend encUnitaryOracleGateCode
    exact happO.comp ((happO.comp ((happO.comp (hH.prod hepr)).prod hgs)).prod hpost)
  le_width n := by have := W.le_width n; unfold pqpWidth; omega
  width_pos n := by unfold pqpWidth; omega
  wellFormed n g hg := by
    have hnp := W.add_witnessLength_le n
    have hm0 := W.width_pos n
    unfold pqpFullCodes at hg
    simp only [List.mem_append] at hg
    rcases hg with ((hg | hg) | hg) | hg
    · unfold pqpHadamardCodes at hg
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hg
      rcases hg with (⟨j, hj, rfl⟩ | rfl) | ⟨j, hj, rfl⟩ <;>
        exact ⟨by unfold pqpWidth; omega, rfl⟩
    · refine wellFormed_embedClassicalCodes ?_ g hg
      intro c hc; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hj
      exact ⟨rfl, by unfold pqpWidth; simp [WellFormed]; omega⟩
    · exact wellFormed_mono (by unfold pqpWidth; omega) (W.wellFormed n g hg)
    · refine wellFormed_embedClassicalCodes ?_ g hg
      unfold pqpPostCodes
      simp only [IsClassical.append]
      refine ⟨⟨?_, ?_⟩, isClassical_swapCodes (by omega) (by unfold pqpWidth; omega)⟩
      · rw [IsClassical.cons]
        refine ⟨⟨rfl, by unfold pqpWidth; simp [WellFormed]; omega⟩, fun c hc => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hj
        exact ⟨rfl, by unfold pqpWidth; simp [WellFormed]; omega⟩
      · intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl <;>
          exact ⟨rfl, by unfold pqpWidth; simp [WellFormed]; omega⟩

/-- **Lemma 4.1 (`[MW05]`, Theorem 3.4)**: For every quantum oracle `U`,
`PromiseQMA^U ⊆ PromisePQP^U`. -/
theorem PromiseQMAWithOracle_subset_PromisePQPWithOracle (U : QuantumOracle) :
    PromiseQMAWithOracle U ⊆ PromisePQPWithOracle U := by
  rintro L ⟨V, hyes, hno⟩
  have hr : ComputableInPolyTime (fun n => V.witnessLength n + 2) encUnary encUnary := by
    have := V.computableInPolyTime_witnessLength; fun_prop
  obtain ⟨W, hW_len, hW_yes, hW_no⟩ :=
    V.exists_strongAmplify_exp (fun n => V.witnessLength n + 2) hr
  -- Polynomial upper bound `q` on `W.witnessLength n + 2`.
  obtain ⟨c, d, hcd⟩ := hr.polyBounded_length.exists_le
  let q : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  have hle_q (n : ℕ) : W.witnessLength n + 2 ≤ q.eval n := by
    have h1 := hcd n
    simp only [encUnary_apply, List.length_replicate] at h1
    rw [hW_len]
    simpa [q] using h1
  refine ⟨q, mkPQPCircuitOfVerifier W, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨ψ, hψ, hacc⟩ := hyes x hx
    obtain ⟨φ, hφ, hWacc⟩ := hW_yes U x ψ hψ hacc
    set p := W.witnessLength x.length
    have hsum_ge : 1 - ((2 : ℝ) ^ (p + 2))⁻¹ ≤ ∑ z : Fin p → Bool, W.acceptProb U x (ket z) :=
      le_trans (by simpa [p, hW_len] using hWacc) (acceptProb_le_sum_ket W U x hφ)
    have hq_ge : ((2 : ℝ) ^ q.eval x.length)⁻¹ ≤ ((2 : ℝ) ^ (p + 2))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (hle_q x.length))
    have h14 : ((2 : ℝ) ^ (p + 2))⁻¹ ≤ 1 / 4 := by
      have : (4 : ℝ) ≤ (2 : ℝ) ^ (p + 2) := by
        rw [pow_add]; norm_num
        have : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
        linarith
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; simpa using this
    have hprob := oracleAcceptProb_pqpFullCodes W U x
    change (1 : ℝ) / 2 + (1 : ℝ) / 2 ^ q.eval x.length ≤
      oracleAcceptProb (pqpWidth (W.width x.length) p) U
        (pqpFullCodes x.length (W.width x.length) p (W.gates x.length)) x
    rw [hprob]
    have hdiv_ge : 3 * ((2 : ℝ) ^ (p + 2))⁻¹ ≤
        (∑ z : Fin p → Bool, W.acceptProb U x (ket z)) / (2 : ℝ) ^ p := by
      have hp_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
      rw [le_div_iff₀ hp_pos]
      have h34 : (3 : ℝ) / 4 ≤ 1 - ((2 : ℝ) ^ (p + 2))⁻¹ := by linarith
      have hlhs : 3 * ((2 : ℝ) ^ (p + 2))⁻¹ * (2 : ℝ) ^ p = 3 / 4 := by
        rw [pow_add]; field_simp [hp_pos.ne']; ring
      linarith
    rw [one_div ((2 : ℝ) ^ q.eval x.length)]
    linarith
  · set p := W.witnessLength x.length
    have hprob := oracleAcceptProb_pqpFullCodes W U x
    change oracleAcceptProb (pqpWidth (W.width x.length) p) U
      (pqpFullCodes x.length (W.width x.length) p (W.gates x.length)) x ≤ 1 / 2
    rw [hprob]
    have hsum_le : ∑ z : Fin p → Bool, W.acceptProb U x (ket z) ≤
        (2 : ℝ) ^ p * ((2 : ℝ) ^ (p + 2))⁻¹ := by
      calc ∑ z : Fin p → Bool, W.acceptProb U x (ket z)
          ≤ ∑ _z : Fin p → Bool, ((2 : ℝ) ^ (p + 2))⁻¹ :=
            Finset.sum_le_sum fun z _ => by
              simpa [p, hW_len] using hW_no U x (hno x hx) (ket z) (norm_ket z)
        _ = (2 : ℝ) ^ p * ((2 : ℝ) ^ (p + 2))⁻¹ := by simp
    have hdiv_le : (∑ z : Fin p → Bool, W.acceptProb U x (ket z)) / (2 : ℝ) ^ p ≤
        ((2 : ℝ) ^ (p + 2))⁻¹ := by
      have hp_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
      rw [div_le_iff₀ hp_pos]; linarith
    linarith

/-- Per-draw `QMA^D`: a single uniform verifier family satisfies `(2/3, 1/3)` completeness/soundness
for every realization `D.oracle r` of the distributional oracle `D`. -/
@[expose] def PromiseQMAPerDrawWithDistOracle (D : DistributionalOracle) :
    Set (PromiseProblem (List Bool)) :=
  {L | ∃ V : UniformUnitaryOracleVerifierFamily,
    ∀ r,
      (∀ x ∈ L.yes, ∃ ψ : Qubits (V.witnessLength x.length), ‖ψ‖ = 1 ∧
        (2 : ℝ) / 3 ≤ V.acceptProb (classicalPhaseOracle (D.oracle r)) x ψ) ∧
      (∀ x ∈ L.no, ∀ ψ : Qubits (V.witnessLength x.length), ‖ψ‖ = 1 →
        V.acceptProb (classicalPhaseOracle (D.oracle r)) x ψ ≤ 1 / 3)}

/-- **Section 5.1 (`QMA^D ⊆ PQP^D`, per-draw form)**: Applying Lemma 4.1 uniformly across all
realizations `D.oracle r` gives `PromiseQMAPerDrawWithDistOracle D ⊆`
`PromisePQPPerDrawWithDistOracle D` (and hence `⊆ PromisePQPWithDistOracle D`). -/
theorem PromiseQMAPerDrawWithDistOracle_subset_PromisePQPPerDrawWithDistOracle
    (D : DistributionalOracle) :
    PromiseQMAPerDrawWithDistOracle D ⊆ PromisePQPPerDrawWithDistOracle D := by
  rintro L ⟨V, hV⟩
  have hr : ComputableInPolyTime (fun n => V.witnessLength n + 2) encUnary encUnary := by
    have := V.computableInPolyTime_witnessLength; fun_prop
  obtain ⟨W, hW_len, hW_yes, hW_no⟩ :=
    V.exists_strongAmplify_exp (fun n => V.witnessLength n + 2) hr
  obtain ⟨c, d, hcd⟩ := hr.polyBounded_length.exists_le
  let q : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  have hle_q (n : ℕ) : W.witnessLength n + 2 ≤ q.eval n := by
    have h1 := hcd n
    simp only [encUnary_apply, List.length_replicate] at h1
    rw [hW_len]; simpa [q] using h1
  refine ⟨q, mkPQPCircuitOfVerifier W, fun r => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · obtain ⟨ψ, hψ, hacc⟩ := (hV r).1 x hx
    obtain ⟨φ, hφ, hWacc⟩ := hW_yes (classicalPhaseOracle (D.oracle r)) x ψ hψ hacc
    set p := W.witnessLength x.length
    have hsum_ge : 1 - ((2 : ℝ) ^ (p + 2))⁻¹ ≤
        ∑ z : Fin p → Bool, W.acceptProb (classicalPhaseOracle (D.oracle r)) x (ket z) :=
      le_trans (by simpa [p, hW_len] using hWacc)
        (acceptProb_le_sum_ket W (classicalPhaseOracle (D.oracle r)) x hφ)
    have hq_ge : ((2 : ℝ) ^ q.eval x.length)⁻¹ ≤ ((2 : ℝ) ^ (p + 2))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (hle_q x.length))
    have h14 : ((2 : ℝ) ^ (p + 2))⁻¹ ≤ 1 / 4 := by
      have : (4 : ℝ) ≤ (2 : ℝ) ^ (p + 2) := by
        rw [pow_add]; norm_num
        have : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
        linarith
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; simpa using this
    change (1 : ℝ) / 2 + (1 : ℝ) / 2 ^ q.eval x.length ≤
      oracleAcceptProb (pqpWidth (W.width x.length) p) (classicalPhaseOracle (D.oracle r))
        (pqpFullCodes x.length (W.width x.length) p (W.gates x.length)) x
    rw [oracleAcceptProb_pqpFullCodes]
    have hdiv_ge : 3 * ((2 : ℝ) ^ (p + 2))⁻¹ ≤
        (∑ z : Fin p → Bool, W.acceptProb (classicalPhaseOracle (D.oracle r)) x (ket z)) /
          (2 : ℝ) ^ p := by
      have hp_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
      rw [le_div_iff₀ hp_pos]
      have h34 : (3 : ℝ) / 4 ≤ 1 - ((2 : ℝ) ^ (p + 2))⁻¹ := by linarith
      have hlhs : 3 * ((2 : ℝ) ^ (p + 2))⁻¹ * (2 : ℝ) ^ p = 3 / 4 := by
        rw [pow_add]; field_simp [hp_pos.ne']; ring
      linarith
    rw [one_div ((2 : ℝ) ^ q.eval x.length)]; linarith
  · set p := W.witnessLength x.length
    change oracleAcceptProb (pqpWidth (W.width x.length) p) (classicalPhaseOracle (D.oracle r))
      (pqpFullCodes x.length (W.width x.length) p (W.gates x.length)) x ≤ 1 / 2
    rw [oracleAcceptProb_pqpFullCodes]
    have hsum_le : ∑ z : Fin p → Bool, W.acceptProb (classicalPhaseOracle (D.oracle r)) x (ket z) ≤
        (2 : ℝ) ^ p * ((2 : ℝ) ^ (p + 2))⁻¹ := by
      calc ∑ z : Fin p → Bool, W.acceptProb (classicalPhaseOracle (D.oracle r)) x (ket z)
          ≤ ∑ _z : Fin p → Bool, ((2 : ℝ) ^ (p + 2))⁻¹ :=
            Finset.sum_le_sum fun z _ => by
              simpa [p, hW_len] using
                hW_no (classicalPhaseOracle (D.oracle r)) x ((hV r).2 x hx) (ket z) (norm_ket z)
        _ = (2 : ℝ) ^ p * ((2 : ℝ) ^ (p + 2))⁻¹ := by simp
    have hdiv_le : (∑ z : Fin p → Bool,
        W.acceptProb (classicalPhaseOracle (D.oracle r)) x (ket z)) / (2 : ℝ) ^ p ≤
        ((2 : ℝ) ^ (p + 2))⁻¹ := by
      have hp_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
      rw [div_le_iff₀ hp_pos]; linarith
    linarith

/-- Shared-witness per-draw `QMA^D` embeds into per-draw `QMA^D`. -/
theorem PromiseQMASharedWitnessPerDrawWithDistOracle_subset_PromiseQMAPerDrawWithDistOracle
    (D : DistributionalOracle) :
    PromiseQMASharedWitnessPerDrawWithDistOracle D ⊆ PromiseQMAPerDrawWithDistOracle D := by
  rintro L ⟨V, hyes, hno⟩
  refine ⟨V, fun r => ⟨fun x hx => ?_, fun x hx ψ hψ => hno x hx ψ hψ r⟩⟩
  obtain ⟨ψ, hψ, hacc⟩ := hyes x hx
  exact ⟨ψ, hψ, hacc r⟩

/-- **Section 5.1 (`QMA^D ⊆ PQP^D`, shared-witness per-draw form)**: `r`-independent witness
per-draw `QMA^D` is contained in per-draw `PQP^D`. -/
theorem PromiseQMASharedWitnessPerDrawWithDistOracle_subset_PromisePQPPerDrawWithDistOracle
    (D : DistributionalOracle) :
    PromiseQMASharedWitnessPerDrawWithDistOracle D ⊆ PromisePQPPerDrawWithDistOracle D :=
  (PromiseQMASharedWitnessPerDrawWithDistOracle_subset_PromiseQMAPerDrawWithDistOracle D).trans
    (PromiseQMAPerDrawWithDistOracle_subset_PromisePQPPerDrawWithDistOracle D)

end Lemma41

end Papers.arxiv_2504_19470
