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

public import Papers.arxiv_2504_19470.LLPYOracleItem1EvalBase

import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Reversible

/-!
# Stages 3–8 State Evolution and Dual Poisson Summation (`llpyQMAVerifier`)

This module completes the exact state evolution of `llpyQMAVerifier` (Stages 3–8: `llpyStepHadE`,
`llpyStep4PrepDual`, `llpyStep5CopyCE`, `llpyStep6UncompC`, `llpyStepHadE`, `llpyStep8Check`) and
proves binary Poisson summation over `dualBitCode n = Submodule.euclideanDual (primalBitCode n)`.

## Main definitions

* `Papers.arxiv_2504_19470.LLPY.llpyBadSet`: error-word set `B` outside unique-decoding radius
  `13 / 25` from `0` or within `< 13 / 25` of a nonzero dual codeword.

## Main results

* `Papers.arxiv_2504_19470.LLPY.eval_llpyStepHadE_ket`, `eval_llpyStep4PrepDual_ket`,
  `eval_llpyStep5CopyCE_ket`, `eval_llpyStep6UncompC_ket_good`, `eval_llpyStep8Check_ket_accept`.
* `Papers.arxiv_2504_19470.LLPY.sum_sign_dualBitCode`: character-orthogonality identity for
  `dualBitCode n`.
-/

public section

namespace Papers.arxiv_2504_19470

namespace LLPY

open Cslib.Quantum Cslib.Quantum.GateCode Cslib.Circuits.Boolean Finset
open scoped BigOperators

/-- **Stage 3 & Stage 7**: `llpyStepHadE n` applies the exact `N`-qubit Walsh–Hadamard transform
to register `E`. -/
theorem eval_llpyStepHadE_ket (U : QuantumOracle) (n : ℕ) (x : List Bool)
    (e : Fin (llpyWordBits n) → Bool) (r : Fin n → Bool) (c : Fin (llpyWordBits n) → Bool) :
    (ofOracleCodes (llpyVerifierWidth n) U (llpyStepHadE n)).eval
        (ket (llpyWriteState n x e r c)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (llpyWordBits n) •
        ∑ e' : Fin (llpyWordBits n) → Bool,
          (-1 : ℂ) ^ bitDot e e' • ket (llpyWriteState n x e' r c) := by
  simp only [llpyStepHadE_eq]
  have hbm : llpyEPos n + llpyWordBits n ≤ llpyVerifierWidth n := by
    simp only [llpyVerifierWidth_eq, llpyScrPos_eq, llpyOutPos_eq, llpyCPos_eq, llpyInPos_eq,
      llpyMinusQ_eq, llpyDiffPos_eq, llpyHdrPos_eq, llpyRPos_eq, llpyEPos_eq]; omega
  rw [eval_hadamard_range_ket U hbm]
  congr 1
  refine Finset.sum_congr rfl fun e' _ => ?_
  have h1 : (fun k : Fin (llpyWordBits n) =>
      llpyWriteState n x e r c ⟨llpyEPos n + k.1, by omega⟩) = e := by
    funext k
    have hr := readBit_llpyWriteState n x e r c (llpyEPos n + k.1)
    rw [readBit_of_lt _ (by omega : llpyEPos n + k.1 < llpyVerifierWidth n)] at hr
    rw [hr]
    simp [show ¬(llpyEPos n + k.1 < n) by simp only [llpyEPos_eq]; omega,
      show llpyEPos n ≤ llpyEPos n + k.1 ∧ llpyEPos n + k.1 < llpyEPos n + llpyWordBits n by omega]
  have h2 : (fun p : Fin (llpyVerifierWidth n) =>
      if h : llpyEPos n ≤ p.1 ∧ p.1 < llpyEPos n + llpyWordBits n then
        e' ⟨p.1 - llpyEPos n, by omega⟩
      else llpyWriteState n x e r c p) = llpyWriteState n x e' r c := by
    funext p
    by_cases hp : llpyEPos n ≤ p.1 ∧ p.1 < llpyEPos n + llpyWordBits n
    · rw [dite_eq_left hp]
      have hr := readBit_llpyWriteState n x e' r c p.1
      rw [readBit_of_lt _ p.2] at hr; rw [hr]
      simp [show ¬(p.1 < n) by simp only [llpyEPos_eq] at hp; omega, hp]
    · rw [dite_eq_right hp]
      have hr1 := readBit_llpyWriteState n x e r c p.1
      have hr2 := readBit_llpyWriteState n x e' r c p.1
      rw [readBit_of_lt _ p.2] at hr1 hr2; rw [hr1, hr2]
      simp [hp]
  rw [h1, h2]

/-- **Stage 4**: for `n ≥ 1`, `llpyStep4PrepDual n` prepares the exact uniform superposition
`2^{-d/2} ∑_{c ∈ dualBitCode n} |c⟩_C` on register `C` starting from `|0^N⟩_C`. -/
theorem eval_llpyStep4PrepDual_ket (U : QuantumOracle) {n : ℕ} (hn : 1 ≤ n) (x : List Bool)
    (e : Fin (llpyWordBits n) → Bool) (r : Fin n → Bool) :
    (ofOracleCodes (llpyVerifierWidth n) U (llpyStep4PrepDual n)).eval
        (ket (llpyWriteState n x e r (fun _ => false))) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (llpyDualK n * llpyT n) •
        ∑ c ∈ @Finset.filter _ (fun c : Fin (llpyWordBits n) → ZMod 2 => c ∈ dualBitCode n)
            (fun _ => Classical.propDecidable _) Finset.univ,
          ket (llpyWriteState n x e r (boolOfZ2Vec n c)) := by
  classical
  let W := llpyVerifierWidth n
  let d := llpyDualK n * llpyT n
  let N := llpyWordBits n
  let cP := llpyCPos n
  let res := llpyDualGenRref n
  obtain ⟨hM_len, hP_len, hP_nd, hP_lt, hP_rref, hinj, hiff⟩ := llpyDualGenRref_spec hn
  -- Evaluate the `d` Hadamard gates on `cP + p` for `p ∈ res.2`!
  have hhad_list (qs : List ℕ) (hnd : qs.Nodup) (hlt : ∀ q ∈ qs, q < W) (X : Fin W → Bool)
      (hX : ∀ q ∈ qs, readBit X q = false) :
      (ofOracleCodes W U (qs.map fun q => UnitaryOracleGateCode.gate (false, true, q, []))).eval
          (ket X) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ qs.length •
          ∑ u : Fin qs.length → Bool,
            ket (fun p : Fin W =>
              if h : ∃ j : Fin qs.length, qs[j.1] = p.1 then u h.choose else X p) := by
    induction qs generalizing X with
    | nil =>
      simp only [List.map_nil, ofOracleCodes_nil, Circuit.eval_nil, List.length_nil, pow_zero,
        one_smul]
      rw [Finset.sum_eq_single Fin.elim0]
      · simp
      · intro s _ hs; exact absurd (Subsingleton.elim s Fin.elim0) hs
      · intro h; exact absurd (Finset.mem_univ _) h
    | cons q qs ih =>
      obtain ⟨hq_not, hqs_nd⟩ := List.nodup_cons.mp hnd
      have hq_lt := hlt q List.mem_cons_self
      have hqs_lt := fun q' hq' => hlt q' (List.mem_cons_of_mem _ hq')
      have hfirst : (ofOracleCodes W U [.gate (false, true, q, [])]).eval (ket X) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
            (ket (Function.update X ⟨q, hq_lt⟩ false) +
              ket (Function.update X ⟨q, hq_lt⟩ true)) := by
        have h1 := eval_hadamard_range_ket U (by omega : q + 1 ≤ W) X
        simp only [List.range_one, List.map_singleton, add_zero, pow_one] at h1
        rw [h1]; congr 1
        let e1 : Bool ≃ (Fin 1 → Bool) :=
          { toFun := fun b _ => b, invFun := fun s => s 0,
            left_inv := fun _ => rfl, right_inv := fun s => funext fun i => by fin_cases i; rfl }
        rw [← Equiv.sum_comp e1, Fintype.sum_bool, add_comm]
        have hXq : X ⟨q, hq_lt⟩ = false := by
          have := hX q List.mem_cons_self; rwa [readBit_of_lt _ hq_lt] at this
        have hupd (b : Bool) : (fun p : Fin W =>
            if h : q ≤ p.1 ∧ p.1 < q + 1 then b else X p) = Function.update X ⟨q, hq_lt⟩ b := by
          funext p; by_cases hp : p = ⟨q, hq_lt⟩
          · subst hp; simp
          · have hne : p.1 ≠ q := fun h' => hp (Fin.ext h')
            rw [dite_eq_right (by omega), Function.update_of_ne hp]
        simp only [e1, Equiv.coe_fn_mk, hupd]
        simp [bitDot_eq, hXq]
      rw [List.map_cons,
        show UnitaryOracleGateCode.gate (false, true, q, []) ::
            (qs.map fun q => UnitaryOracleGateCode.gate (false, true, q, [])) =
          [.gate (false, true, q, [])] ++
            (qs.map fun q => UnitaryOracleGateCode.gate (false, true, q, [])) from rfl,
        ofOracleCodes_append, Circuit.eval_append]
      rw [hfirst, map_smul, map_add]
      have hX_upd (b : Bool) (r' : ℕ) (hr' : r' ∈ qs) :
          readBit (Function.update X ⟨q, hq_lt⟩ b) r' = false := by
        have hr'_lt := hqs_lt r' hr'
        have hne : (⟨r', hr'_lt⟩ : Fin W) ≠ ⟨q, hq_lt⟩ := fun h =>
          hq_not (by have : r' = q := congrArg Fin.val h; exact this ▸ hr')
        rw [readBit_of_lt _ hr'_lt, Function.update_of_ne hne, ← readBit_of_lt X hr'_lt]
        exact hX r' (List.mem_cons_of_mem _ hr')
      rw [ih hqs_nd hqs_lt _ (hX_upd false), ih hqs_nd hqs_lt _ (hX_upd true), ← smul_add,
        smul_smul, show (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ qs.length =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (q :: qs).length from (pow_succ' _ _).symm]
      congr 1
      let eCons : Bool × (Fin qs.length → Bool) ≃ (Fin (q :: qs).length → Bool) :=
        { toFun := fun p i =>
            if h : i.1 = 0 then p.1
            else p.2 ⟨i.1 - 1, by have := i.2; simp only [List.length_cons] at this; omega⟩
          invFun := fun s => (s ⟨0, by simp⟩, fun k => s ⟨k.1 + 1, by simp⟩)
          left_inv := fun ⟨b, t⟩ => Prod.ext (by simp) (funext fun k => by simp)
          right_inv := fun s => by funext ⟨k, hk⟩; cases k <;> simp }
      conv_rhs => rw [← Equiv.sum_comp eCons, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      congr 1 <;>
      · refine Finset.sum_congr rfl fun t _ => congrArg ket (funext fun p => ?_)
        by_cases hpq : p.1 = q
        · have hex : ∃ j : Fin (q :: qs).length, (q :: qs)[j.1] = p.1 := ⟨⟨0, by simp⟩, hpq.symm⟩
          have hch : hex.choose = ⟨0, by simp⟩ := by
            have hs := hex.choose_spec
            cases hk : hex.choose.1 with
            | zero => exact Fin.ext hk
            | succ k =>
              have hk_lt : k < qs.length := by have := hex.choose.2; simp at this; omega
              have : qs[k] = q := by
                have hs' : (q :: qs)[k + 1]'(by simp; omega) = p.1 := by simpa [hk] using hs
                exact (List.getElem_cons_succ (a := q) (as := qs) (i := k) _).symm.trans
                  (hs'.trans hpq)
              exact absurd (this ▸ List.getElem_mem hk_lt) hq_not
          have hnot : ¬∃ j : Fin qs.length, qs[j.1] = p.1 := fun ⟨j, hj⟩ =>
            hq_not (hpq ▸ hj ▸ List.getElem_mem j.2)
          have hpeq : p = ⟨q, hq_lt⟩ := Fin.ext hpq
          rw [dite_eq_right hnot, dite_eq_left hex, hch, hpeq, Function.update_self]; rfl
        · by_cases hpqs : ∃ j : Fin qs.length, qs[j.1] = p.1
          · have hex : ∃ j : Fin (q :: qs).length, (q :: qs)[j.1] = p.1 :=
              ⟨⟨hpqs.choose.1 + 1, by simp⟩, hpqs.choose_spec⟩
            have hch : hex.choose = ⟨hpqs.choose.1 + 1, by simp⟩ := by
              have hs := hex.choose_spec
              cases hk : hex.choose.1 with
              | zero =>
                have hs' : q = p.1 := by simpa [hk] using hs
                exact absurd hs'.symm hpq
              | succ k =>
                have hk_lt : k < qs.length := by have := hex.choose.2; simp at this; omega
                have hqs_eq : qs[k] = p.1 := by
                  have hs' : (q :: qs)[k + 1]'(by simp; omega) = p.1 := by simpa [hk] using hs
                  exact (List.getElem_cons_succ (a := q) (as := qs) (i := k) _).symm.trans hs'
                have heq := (List.Nodup.getElem_inj_iff hqs_nd).mp
                  (hqs_eq.trans hpqs.choose_spec.symm)
                exact Fin.ext (by simp [hk, heq])
            rw [dite_eq_left hpqs, dite_eq_left hex, hch]; rfl
          · have hnot : ¬∃ j : Fin (q :: qs).length, (q :: qs)[j.1] = p.1 := by
              rintro ⟨⟨k, hk⟩, hi⟩
              cases k with
              | zero => exact hpq hi.symm
              | succ k => exact hpqs ⟨⟨k, by simp at hk; omega⟩, hi⟩
            rw [dite_eq_right hpqs, dite_eq_right hnot,
              Function.update_of_ne fun h => hpq (congrArg Fin.val h)]
  -- Unfold `llpyStep4PrepDual` and run `hads` followed by `cnots`!
  simp only [llpyStep4PrepDual_eq]
  rw [ite_eq_right (by omega : n ≠ 0)]
  let qs : List ℕ := res.2.map fun p => cP + p
  have hqs_len : qs.length = d := by simp only [qs, List.length_map]; exact hP_len
  have hqs_nd : qs.Nodup := hP_nd.map fun a b h => by omega
  have hqs_lt : ∀ q ∈ qs, q < W := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have hpN := hP_lt p hp
    unfold W cP; simp only [llpyVerifierWidth_eq, llpyScrPos_eq, llpyOutPos_eq]; omega
  have hqs_zero : ∀ q ∈ qs, readBit (llpyWriteState n x e r (fun _ => false)) q = false := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have hpN := hP_lt p hp
    rw [readBit_llpyWriteState]
    have hpos : llpyEPos n = n ∧ llpyRPos n = n + llpyWordBits n ∧
        llpyHdrPos n = llpyRPos n + n ∧ llpyDiffPos n = llpyHdrPos n + (n + 2) ∧
        llpyMinusQ n = llpyDiffPos n + llpyBlockBits n + 1 ∧
        llpyInPos n = llpyMinusQ n + 1 ∧ cP = llpyInPos n + (n + 1 + llpyWordBits n) ∧
        llpyCPos n = cP :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [ite_eq_right (by omega : ¬(cP + p < n)),
      dite_eq_right (by omega : ¬(llpyEPos n ≤ cP + p ∧ cP + p < llpyEPos n + llpyWordBits n)),
      dite_eq_right (by omega : ¬(llpyRPos n ≤ cP + p ∧ cP + p < llpyRPos n + n)),
      dite_eq_left (by omega : llpyCPos n ≤ cP + p ∧ cP + p < llpyCPos n + llpyWordBits n)]
  have hhads_eq : (res.2.map fun p => UnitaryOracleGateCode.gate (false, true, cP + p, [])) =
      qs.map fun q => UnitaryOracleGateCode.gate (false, true, q, []) := by
    simp [qs]
  let cnots : List GateCode :=
    (List.range d).flatMap fun row =>
      let p := res.2.getD row 0
      (List.range N).flatMap fun col =>
        if col ≠ p ∧ res.1.getD (row * N + col) false then [(false, cP + col, [cP + p])] else []
  have hcnots_cl : IsClassical W cnots := IsClassical.flatMap fun row hrow =>
    IsClassical.flatMap fun col hcol => by
      rw [List.mem_range] at hrow hcol
      split_ifs with hcond
      · intro c hc; obtain rfl := List.mem_singleton.mp hc
        have hrl : row < res.2.length := by rw [hP_len]; exact hrow
        have hpN : res.2.getD row 0 < N := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrl, Option.getD_some]
          exact hP_lt _ (List.getElem_mem hrl)
        rw [List.getD_eq_getElem?_getD] at hpN hcond
        refine ⟨rfl, ?_⟩
        dsimp only [W, cP, N] at hpN ⊢
        simp only [llpyVerifierWidth_eq, llpyScrPos_eq, llpyOutPos_eq]
        refine ⟨by simp, ?_, fun i hi => ?_⟩
        · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
            List.nodup_nil, and_true, List.getD_eq_getElem?_getD]
          omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false, List.getD_eq_getElem?_getD] at hi
          rcases hi with rfl | rfl <;> omega
      · intro c hc; simp at hc
  -- Crucially, no gate in `cnots` EVER targets a pivot column `cP + res.2[r']`!
  -- Because if `col = res.2[r']`, then by RREF `res.1.getD (row * N + col) = decide (row = r')`,
  -- which is `false` for `row ≠ r'` and fails `col ≠ p` for `row = r'`!
  have hcnots_read : ∀ g ∈ cnots, ∀ g' ∈ cnots, g.2.1 ∉ g'.2.2 := by
    intro g hg g' hg'
    obtain ⟨row, hrow, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨col, hcol, hg⟩ := List.mem_flatMap.mp hg
    rw [List.mem_range] at hrow hcol
    split_ifs at hg with hcond
    · obtain rfl := List.mem_singleton.mp hg
      obtain ⟨row', hrow', hg'⟩ := List.mem_flatMap.mp hg'
      obtain ⟨col', _, hg'⟩ := List.mem_flatMap.mp hg'
      rw [List.mem_range] at hrow'
      split_ifs at hg'
      · obtain rfl := List.mem_singleton.mp hg'
        simp only [List.mem_singleton]
        intro heq
        have hrl : row < res.2.length := by rw [hP_len]; exact hrow
        have hrl' : row' < res.2.length := by rw [hP_len]; exact hrow'
        have hcol_eq : col = res.2[row']'hrl' := by
          have : col = res.2.getD row' 0 := by omega
          rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrl', Option.getD_some] at this
        have hrref := hP_rref ⟨row, hrow⟩ ⟨row', hrow'⟩
        rw [← hcol_eq, hcond.2] at hrref
        have hrr' : row = row' := congrArg Fin.val (decide_eq_true_eq.mp hrref.symm)
        subst hrr'
        have hne := hcond.1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrl, Option.getD_some] at hne
        exact hne hcol_eq
      · simp at hg'
    · simp at hg
  rw [ofOracleCodes_append, Circuit.eval_append, hhads_eq,
    hhad_list qs hqs_nd hqs_lt _ hqs_zero, map_smul, map_sum]
  rw [show (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ qs.length = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ d from
    congrArg _ hqs_len]
  congr 1
  -- Re-index `u : Fin qs.length → Bool` as `uZ : Fin d → ZMod 2`, then map via `genMap` bijection!
  let genMap : (Fin d → ZMod 2) → (Fin N → ZMod 2) := fun u col =>
    ∑ row : Fin d, u row * bitToZ2 (res.1.getD (row.1 * N + col.1) false)
  let eU : (Fin d → ZMod 2) ≃ (Fin qs.length → Bool) :=
    { toFun := fun u j => z2ToBit (u ⟨j.1, by omega⟩)
      invFun := fun b row => bitToZ2 (b ⟨row.1, by omega⟩)
      left_inv := fun u => by funext row; simp
      right_inv := fun b => by funext j; simp }
  rw [← Equiv.sum_comp eU]
  refine Finset.sum_bij (fun u _ => genMap u)
    (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff (genMap u)).mpr ⟨u, rfl⟩⟩)
    (fun _ _ _ _ h => hinj h)
    (fun c hc => by
      obtain ⟨u, rfl⟩ := (hiff c).mp (Finset.mem_filter.mp hc).2
      exact ⟨u, Finset.mem_univ _, rfl⟩)
    fun u _ => ?_
  rw [eval_embedClassicalCodes_ket _ hcnots_cl]
  congr 1
  set Z0 : Fin W → Bool := fun p =>
    if h : ∃ j : Fin qs.length, qs[j.1] =
      p.1 then eU u h.choose else llpyWriteState n x e r (fun _ => false) p
  have hZ0_piv (row : Fin d) : readBit Z0 (cP + res.2.getD row.1 0) = z2ToBit (u row) := by
    have hrl : row.1 < res.2.length := by rw [hP_len]; exact row.2
    have hget : res.2.getD row.1 0 = res.2[row.1]'hrl := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrl, Option.getD_some]
    rw [hget]
    have hpN := hP_lt _ (List.getElem_mem hrl)
    have hltW : cP + res.2[row.1]'hrl < W := by
      unfold W cP; simp only [llpyVerifierWidth_eq, llpyScrPos_eq, llpyOutPos_eq]; omega
    rw [readBit_of_lt Z0 hltW]
    have hex : ∃ j : Fin qs.length, qs[j.1] = cP + res.2[row.1]'hrl :=
      ⟨⟨row.1, by omega⟩, by simp [qs]⟩
    have hch : hex.choose.1 = row.1 :=
      (List.Nodup.getElem_inj_iff hqs_nd).mp (hex.choose_spec.trans (by
        dsimp only [qs]; rw [List.getElem_map]; exact (by simp [hrl])))
    dsimp only [Z0]
    rw [dite_eq_left hex]
    simp [eU, hch]
  refine funext_readBit fun p => ?_
  rw [readBit_classicalRun_of_forall_notMem hcnots_cl hcnots_read]
  -- Evaluate the foldl over `cnots`!
  have hfold_val :
      bitToZ2 (cnots.foldl (fun b g => b ^^ (decide (p = g.2.1) && g.2.2.all (readBit Z0)))
        (readBit Z0 p)) =
      if h : cP ≤ p ∧ p < cP + N then genMap u ⟨p - cP, by omega⟩
      else bitToZ2 (readBit (llpyWriteState n x e r (fun _ => false)) p) := by
    have hfold_list : ∀ (gs : List GateCode) (acc : Bool),
        bitToZ2 (gs.foldl
            (fun b g => b ^^ (decide (p = g.2.1) && g.2.2.all (readBit Z0))) acc) =
          bitToZ2 acc +
            (gs.map fun g => bitToZ2 (decide (p = g.2.1) && g.2.2.all (readBit Z0))).sum := by
      intro gs
      induction gs with
      | nil => intro acc; simp
      | cons g gs ih =>
        intro acc
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, bitToZ2_xor]
        ring
    rw [hfold_list]
    by_cases hp : cP ≤ p ∧ p < cP + N
    · rw [dite_eq_left hp]
      have hpW : p < W := by
        dsimp only [W, cP, N]; simp only [llpyVerifierWidth_eq, llpyScrPos_eq, llpyOutPos_eq]; omega
      set col : Fin N := ⟨p - cP, by omega⟩
      have hp_eq : p = cP + col.1 := by dsimp only [col]; omega
      -- Compute the list sum over `row ∈ List.range d` and `col' ∈ List.range N`!
      have hsum_cnots :
          (cnots.map fun g => bitToZ2 (decide (p = g.2.1) && g.2.2.all (readBit Z0))).sum =
            ∑ row : Fin d,
              if col.1 ≠ res.2.getD row.1 0 ∧ res.1.getD (row.1 * N + col.1) false then
                u row
              else 0 := by
        have hflat : ∀ (α β : Type) (l : List α) (f : α → List β) (h : β → ZMod 2),
            ((l.flatMap f).map h).sum = (l.map fun a => ((f a).map h).sum).sum := by
          intro α β l f h
          induction l with
          | nil => simp
          | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
        have hrange_sum : ∀ (m : ℕ) (f : ℕ → ZMod 2),
            ((List.range m).map f).sum = ∑ k : Fin m, f k.1 := by
          intro m f
          induction m with
          | zero => simp
          | succ m ih =>
            rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
              List.sum_singleton, ih, Fin.sum_univ_castSucc]; rfl
        dsimp only [cnots]
        rw [hflat, hrange_sum]
        refine Finset.sum_congr rfl fun row _ => ?_
        rw [hflat, hrange_sum]
        rw [Finset.sum_eq_single col]
        · split_ifs with hc
          · simp only [List.map_singleton, List.sum_singleton, List.all_cons, List.all_nil,
              Bool.and_true, hp_eq, decide_true, Bool.true_and, hZ0_piv row, bitToZ2_z2ToBit]
          · simp
        · intro col' _ hne
          split_ifs
          · simp only [List.map_singleton, List.sum_singleton, show p ≠ cP + col'.1 by omega,
              decide_false, Bool.false_and, bitToZ2_eq, Bool.false_eq_true, ↓reduceIte]
          · simp
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum_cnots]
      -- Now check whether `col` is a pivot column or non-pivot column!
      by_cases hpiv : ∃ j : Fin qs.length, qs[j.1] = p
      · obtain ⟨j, hj⟩ := hpiv
        have hrl : j.1 < res.2.length := by rw [hP_len]; omega
        have hcol_piv : col.1 = res.2[j.1]'hrl := by
          simp only [qs, List.getElem_map] at hj; omega
        have hZ0_p : readBit Z0 p = z2ToBit (u ⟨j.1, by omega⟩) := by
          have h1 := hZ0_piv ⟨j.1, by omega⟩
          rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrl, Option.getD_some,
            ← hcol_piv, ← hp_eq] at h1
        rw [hZ0_p, bitToZ2_z2ToBit]
        -- Every term in the sum vanishes because `col` is pivot `j`!
        have hsum0 : (∑ row : Fin d,
            if col.1 ≠ res.2.getD row.1 0 ∧
              res.1.getD (row.1 * N + col.1) false then u row else 0) = 0 := by
          refine Finset.sum_eq_zero fun row _ => ?_
          split_ifs with hc
          · have hrref := hP_rref row ⟨j.1, by omega⟩
            rw [← hcol_piv, hc.2] at hrref
            have heq : row = ⟨j.1, by omega⟩ := decide_eq_true_eq.mp hrref.symm
            exfalso; apply hc.1
            rw [heq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrl, Option.getD_some,
              hcol_piv]
          · rfl
        rw [hsum0, add_zero]
        dsimp only [genMap]
        rw [Finset.sum_eq_single ⟨j.1, by omega⟩]
        · have hrref := hP_rref ⟨j.1, by omega⟩ ⟨j.1, by omega⟩
          rw [← hcol_piv] at hrref; rw [hrref]; simp [bitToZ2_eq]
        · intro row _ hne
          have hrref := hP_rref row ⟨j.1, by omega⟩
          rw [← hcol_piv] at hrref; rw [hrref, decide_eq_false hne]; simp [bitToZ2_eq]
        · intro h; exact absurd (Finset.mem_univ _) h
      · -- Non-pivot column: `Z0 p = false`, and `col ≠ res.2.getD row 0` for all `row`!
        have hZ0_p : readBit Z0 p = false := by
          rw [readBit_of_lt Z0 hpW]; dsimp only [Z0]
          rw [dite_eq_right hpiv, ← readBit_of_lt (llpyWriteState n x e r (fun _ => false)) hpW,
            readBit_llpyWriteState]
          have hpos : llpyEPos n = n ∧ llpyRPos n = n + N ∧ llpyHdrPos n = llpyRPos n + n ∧
              llpyDiffPos n = llpyHdrPos n + (n + 2) ∧
                llpyMinusQ n = llpyDiffPos n + llpyBlockBits n + 1 ∧
              llpyInPos n = llpyMinusQ n + 1 ∧ cP = llpyInPos n + (n + 1 + N) ∧
              llpyCPos n = cP ∧ llpyWordBits n = N :=
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          rw [ite_eq_right (by omega : ¬(p < n)),
            dite_eq_right (by omega : ¬(llpyEPos n ≤ p ∧ p < llpyEPos n + llpyWordBits n)),
            dite_eq_right (by omega : ¬(llpyRPos n ≤ p ∧ p < llpyRPos n + n)),
            dite_eq_left (by omega : llpyCPos n ≤ p ∧ p < llpyCPos n + llpyWordBits n)]
        rw [hZ0_p]; simp only [bitToZ2_eq, Bool.false_eq_true, ↓reduceIte, zero_add]
        dsimp only [genMap]
        refine Finset.sum_congr rfl fun row _ => ?_
        have hne_piv : col.1 ≠ res.2.getD row.1 0 := fun heq => by
          have hrl : row.1 < res.2.length := by rw [hP_len]; exact row.2
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrl, Option.getD_some] at heq
          exact hpiv ⟨⟨row.1, by omega⟩, by simp [qs, ← heq, hp_eq]⟩
        rw [List.getD_eq_getElem?_getD] at hne_piv
        cases hbit : res.1.getD (row.1 * N + col.1) false <;> simp [hne_piv, bitToZ2_eq]
    · -- Outside `[cP, cP + N)`: no gate in `cnots` targets `p` and `p ∉ qs`!
      rw [dite_eq_right hp]
      have hsum0 : (cnots.map fun g =>
          bitToZ2 (decide (p = g.2.1) && g.2.2.all (readBit Z0))).sum = 0 := by
        have hall0 : ∀ g ∈ cnots,
            bitToZ2 (decide (p = g.2.1) && g.2.2.all (readBit Z0)) = 0 := by
          intro g hg
          obtain ⟨row, _, hg⟩ := List.mem_flatMap.mp hg
          obtain ⟨col, hcol, hg⟩ := List.mem_flatMap.mp hg
          rw [List.mem_range] at hcol
          split_ifs at hg
          · obtain rfl := List.mem_singleton.mp hg
            simp [show p ≠ cP + col by omega, bitToZ2_eq]
          · simp at hg
        have hzero : ∀ gs : List GateCode,
            (∀ g ∈ gs, bitToZ2 (decide (p = g.2.1) && g.2.2.all (readBit Z0)) = 0) →
            (gs.map fun g => bitToZ2 (decide (p = g.2.1) && g.2.2.all (readBit Z0))).sum = 0 := by
          intro gs
          induction gs with
          | nil => intro _; simp
          | cons g gs ih =>
            intro h
            simp only [List.map_cons, List.sum_cons, h g List.mem_cons_self, zero_add]
            exact ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg')
        exact hzero cnots hall0
      rw [hsum0, add_zero]
      congr 1
      by_cases hpW : p < W
      · rw [readBit_of_lt Z0 hpW, readBit_of_lt _ hpW]
        dsimp only [Z0]
        rw [dite_eq_right]
        rintro ⟨j, hj⟩
        have hrl : j.1 < res.2.length := by rw [hP_len]; omega
        have hpN := hP_lt _ (List.getElem_mem hrl)
        simp only [qs, List.getElem_map] at hj; omega
      · rw [readBit_of_le Z0 (by omega), readBit_of_le _ (by omega)]
  have h1 := congrArg z2ToBit hfold_val
  rw [z2ToBit_bitToZ2] at h1
  rw [h1]
  by_cases hp : cP ≤ p ∧ p < cP + N
  · rw [dite_eq_left hp, readBit_llpyWriteState]
    have hpos : llpyEPos n = n ∧ llpyRPos n = n + N ∧ llpyHdrPos n = llpyRPos n + n ∧
        llpyDiffPos n = llpyHdrPos n + (n + 2) ∧
          llpyMinusQ n = llpyDiffPos n + llpyBlockBits n + 1 ∧
        llpyInPos n = llpyMinusQ n + 1 ∧ cP = llpyInPos n + (n + 1 + N) ∧
        llpyCPos n = cP ∧ llpyWordBits n = N :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [ite_eq_right (by omega : ¬(p < n)),
      dite_eq_right (by omega : ¬(llpyEPos n ≤ p ∧ p < llpyEPos n + llpyWordBits n)),
      dite_eq_right (by omega : ¬(llpyRPos n ≤ p ∧ p < llpyRPos n + n)),
      dite_eq_left (by omega : llpyCPos n ≤ p ∧ p < llpyCPos n + llpyWordBits n)]
    rfl
  · rw [dite_eq_right hp, z2ToBit_bitToZ2, readBit_llpyWriteState, readBit_llpyWriteState]
    have hnotc : ¬(llpyCPos n ≤ p ∧ p < llpyCPos n + llpyWordBits n) := hp
    simp [hnotc]

/-- **Stage 5**: `llpyStep5CopyCE n` maps `|e⟩_E |c⟩_C ↦ |e ⊕ c⟩_E |c⟩_C`. -/
theorem eval_llpyStep5CopyCE_ket (U : QuantumOracle) (n : ℕ) (x : List Bool)
    (e : Fin (llpyWordBits n) → Bool) (r : Fin n → Bool) (c : Fin (llpyWordBits n) → Bool) :
    (ofOracleCodes (llpyVerifierWidth n) U (llpyStep5CopyCE n)).eval
        (ket (llpyWriteState n x e r c)) =
      ket (llpyWriteState n x (fun k => e k ^^ c k) r c) := by
  let W := llpyVerifierWidth n
  let N := llpyWordBits n
  have hcl : IsClassical W (copyRange (llpyCPos n) (llpyEPos n) N) := fun g hg => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range] at hk
    refine ⟨rfl, ?_⟩
    dsimp only [W, N]
    simp only [llpyVerifierWidth_eq, llpyScrPos_eq, llpyOutPos_eq, llpyCPos_eq, llpyInPos_eq,
      llpyMinusQ_eq, llpyDiffPos_eq, llpyHdrPos_eq, llpyRPos_eq, llpyEPos_eq]
    refine ⟨by simp, by simp; omega, fun i hi => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> omega
  simp only [llpyStep5CopyCE_eq]
  rw [eval_embedClassicalCodes_ket _ hcl]
  congr 1
  refine funext_readBit fun p => ?_
  rw [readBit_classicalRun_copyRange
    (Or.inr (by
      simp only [llpyCPos_eq, llpyInPos_eq, llpyMinusQ_eq, llpyDiffPos_eq, llpyHdrPos_eq,
        llpyRPos_eq, llpyEPos_eq]; omega))
    (by dsimp only [W, N]; simp only [llpyVerifierWidth_eq, llpyScrPos_eq, llpyOutPos_eq,
      llpyCPos_eq]; omega)
    (by dsimp only [W, N]; simp only [llpyVerifierWidth_eq, llpyScrPos_eq, llpyOutPos_eq,
      llpyCPos_eq, llpyInPos_eq, llpyMinusQ_eq, llpyDiffPos_eq, llpyHdrPos_eq, llpyRPos_eq,
        llpyEPos_eq]; omega)]
  by_cases hp : llpyEPos n ≤ p ∧ p < llpyEPos n + llpyWordBits n
  · rw [ite_eq_left hp, readBit_llpyWriteState, readBit_llpyWriteState, readBit_llpyWriteState]
    have hpos : llpyEPos n = n ∧ llpyRPos n = n + llpyWordBits n ∧
        llpyHdrPos n = llpyRPos n + n ∧ llpyDiffPos n = llpyHdrPos n + (n + 2) ∧
        llpyMinusQ n = llpyDiffPos n + llpyBlockBits n + 1 ∧
        llpyInPos n = llpyMinusQ n + 1 ∧ llpyCPos n = llpyInPos n + (n + 1 + llpyWordBits n) :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [ite_eq_right (by omega : ¬(p < n)), dite_eq_left hp,
      ite_eq_right (by omega : ¬(llpyCPos n + (p - llpyEPos n) < n)),
      dite_eq_right (by omega : ¬(llpyEPos n ≤ llpyCPos n + (p - llpyEPos n) ∧
        llpyCPos n + (p - llpyEPos n) < llpyEPos n + llpyWordBits n)),
      dite_eq_right (by omega : ¬(llpyRPos n ≤ llpyCPos n + (p - llpyEPos n) ∧
        llpyCPos n + (p - llpyEPos n) < llpyRPos n + n)),
      dite_eq_left (by omega : llpyCPos n ≤ llpyCPos n + (p - llpyEPos n) ∧
        llpyCPos n + (p - llpyEPos n) < llpyCPos n + llpyWordBits n),
      ite_eq_right (by omega : ¬(p < n)), dite_eq_left hp]
    simp only [Nat.add_sub_cancel_left]
  · rw [ite_eq_right hp, readBit_llpyWriteState, readBit_llpyWriteState]
    simp [hp]

/-- The "bad" Fourier error set `B_n`: words `e` with block weight `≥ 13 n / 25` OR within block
distance `< 13 n / 25` of some nonzero dual codeword `c' ∈ dualBitCode n \ {0}`. -/
@[expose] noncomputable def llpyBadSet (n : ℕ) : Finset (Fin (llpyWordBits n) → Bool) :=
  @Finset.filter _ (fun e : Fin (llpyWordBits n) → Bool =>
    13 * n ≤ 25 * (Finset.univ.filter fun i : Fin n => llpyBlockOfWord n e i ≠
      fun _ => false).card ∨
    ∃ c' : Fin (llpyWordBits n) → ZMod 2, c' ∈ dualBitCode n ∧ c' ≠ 0 ∧
      25 * (Finset.univ.filter fun i : Fin n =>
        llpyBlockOfWord n e i ≠ llpyBlockOfWord n (boolOfZ2Vec n c') i).card < 13 * n)
    (fun _ => Classical.propDecidable _) Finset.univ

theorem mem_llpyBadSet_iff {n : ℕ} {e : Fin (llpyWordBits n) → Bool} :
    e ∈ llpyBadSet n ↔
      13 * n ≤ 25 * (Finset.univ.filter fun i : Fin n => llpyBlockOfWord n e i ≠
        fun _ => false).card ∨
      ∃ c' : Fin (llpyWordBits n) → ZMod 2, c' ∈ dualBitCode n ∧ c' ≠ 0 ∧
        25 * (Finset.univ.filter fun i : Fin n =>
          llpyBlockOfWord n e i ≠ llpyBlockOfWord n (boolOfZ2Vec n c') i).card < 13 * n := by
  simp [llpyBadSet]

/-- Exact dual decoding on `e ⊕ c` whenever `e ∉ llpyBadSet n` and `c ∈ dualBitCode n`. -/
private theorem llpyDualDecode_xor_eq_of_not_bad {n : ℕ} (hn : 1 ≤ n)
    {e : Fin (llpyWordBits n) → Bool} (he_good : e ∉ llpyBadSet n)
    {c : Fin (llpyWordBits n) → ZMod 2} (hc : c ∈ dualBitCode n) :
    llpyDualDecode n (List.ofFn (fun k => e k ^^ boolOfZ2Vec n c k)) = bitsOfVec c := by
  let N := llpyWordBits n
  let ec : Fin N → Bool := fun k => e k ^^ boolOfZ2Vec n c k
  have hnot_bad := he_good
  simp only [llpyBadSet, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_le,
    not_exists, not_and, not_lt] at hnot_bad
  have hdist_eq (c' : Fin N → ZMod 2) :
      llpyBlockDist n (bitsOfVec c') (List.ofFn ec) =
        (Finset.univ.filter fun i : Fin n =>
          llpyBlockOfWord n e i ≠ llpyBlockOfWord n (boolOfZ2Vec n (c' - c)) i).card := by
    rw [llpyBlockDist_eq_hammingDist (length_bitsOfVec c') List.length_ofFn]
    unfold hammingDist
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    have hblock_eq :
        (bitExpand n (llpyDualBasis n)).symm (vecOfBits (llpyWordBits n) (bitsOfVec c')) i =
          (bitExpand n (llpyDualBasis n)).symm (vecOfBits (llpyWordBits n) (List.ofFn ec)) i ↔
        ∀ j : Fin (llpyM n), ∀ a : Fin (llpyT n),
          (bitsOfVec c').getD (wordBitEquiv n (i, j, a)).1 false =
            (List.ofFn ec).getD (wordBitEquiv n (i, j, a)).1 false := by
      have hrepr : ∀ (w : List Bool) (j : Fin (llpyM n)) (a : Fin (llpyT n)),
          (llpyDualBasis n).repr
            ((bitExpand n (llpyDualBasis n)).symm (vecOfBits (llpyWordBits n) w) i j) a =
          bitToZ2 (w.getD (wordBitEquiv n (i, j, a)) false) := fun w j a => by
        have := congrFun ((bitExpand n (llpyDualBasis n)).apply_symm_apply
          (vecOfBits (llpyWordBits n) w)) (wordBitEquiv n (i, j, a))
        rwa [bitExpand_apply, vecOfBits_apply] at this
      constructor
      · intro h j a
        have h1 := congrArg (fun x => (llpyDualBasis n).repr (x j) a) h
        rw [hrepr, hrepr] at h1
        have h2 := congrArg z2ToBit h1
        simpa using h2
      · intro hall
        funext j
        apply (llpyDualBasis n).repr.injective
        ext a
        rw [hrepr, hrepr, hall j a]
    have hiff : (∀ j : Fin (llpyM n), ∀ a : Fin (llpyT n),
          (bitsOfVec c').getD (wordBitEquiv n (i, j, a)).1 false =
            (List.ofFn ec).getD (wordBitEquiv n (i, j, a)).1 false) ↔
        llpyBlockOfWord n e i = llpyBlockOfWord n (boolOfZ2Vec n (c' - c)) i := by
      have ht_pos : 0 < llpyT n := by have := eight_le_llpyT n; omega
      have hbits_get (p : Fin N) : (bitsOfVec c').getD p.1 false = z2ToBit (c' p) := by
        simp [bitsOfVec_eq, List.getD_eq_getElem?_getD, p.2]
      have hec_get (p : Fin N) : (List.ofFn ec).getD p.1 false = ec p := by
        simp [List.getD_eq_getElem?_getD, p.2]
      constructor
      · intro hall; funext k
        let j : Fin (llpyM n) := ⟨k.1 / llpyT n, Nat.div_lt_of_lt_mul (by
          rw [mul_comm]; exact k.2)⟩
        let a : Fin (llpyT n) := ⟨k.1 % llpyT n, Nat.mod_lt k.1 ht_pos⟩
        have hbe : wordBitEquiv n (i, j, a) = blockBitEquiv n (i, k) := by
          ext; rw [wordBitEquiv_val, blockBitEquiv_apply_val]
          change (i.1 * llpyM n + k.1 / llpyT n) * llpyT n + k.1 % llpyT n =
            i.1 * (llpyM n * llpyT n) + k.1
          rw [add_mul, mul_assoc, add_assoc, mul_comm (k.1 / llpyT n), Nat.div_add_mod]
        have h1 := hall j a
        rw [hbe, hbits_get, hec_get] at h1
        simp only [llpyBlockOfWord_apply, boolOfZ2Vec_apply, Pi.sub_apply]
        have hsub : c' (blockBitEquiv n (i, k)) - c (blockBitEquiv n (i, k)) =
            c' (blockBitEquiv n (i, k)) + c (blockBitEquiv n (i, k)) := by
          rw [sub_eq_add_neg, CharTwo.neg_eq]
        rw [hsub]
        have h1' : bitToZ2 (z2ToBit (c' (blockBitEquiv n (i, k)))) =
            bitToZ2 (ec (blockBitEquiv n (i, k))) := congrArg bitToZ2 h1
        rw [bitToZ2_z2ToBit, show ec (blockBitEquiv n (i, k)) =
            (e (blockBitEquiv n (i, k)) ^^ z2ToBit (c (blockBitEquiv n (i, k)))) from rfl,
          bitToZ2_xor, bitToZ2_z2ToBit] at h1'
        have h2' : bitToZ2 (e (blockBitEquiv n (i, k))) =
            c' (blockBitEquiv n (i, k)) + c (blockBitEquiv n (i, k)) := by
          rw [h1', add_assoc, CharTwo.add_self_eq_zero, add_zero]
        rw [← h2', z2ToBit_bitToZ2]
      · intro heq j a
        have hidx_lt : j.1 * llpyT n + a.1 < llpyBlockBits n := by
          simp only [llpyBlockBits_eq]
          calc j.1 * llpyT n + a.1 < j.1 * llpyT n + llpyT n := Nat.add_lt_add_left a.2 _
            _ = (j.1 + 1) * llpyT n := by ring
            _ ≤ llpyM n * llpyT n := Nat.mul_le_mul_right _ j.2
        let k : Fin (llpyBlockBits n) := ⟨j.1 * llpyT n + a.1, hidx_lt⟩
        have hbe : wordBitEquiv n (i, j, a) = blockBitEquiv n (i, k) := by
          ext; rw [wordBitEquiv_val, blockBitEquiv_apply_val]; simp only [llpyBlockBits_eq]
          dsimp only [k]; ring
        rw [hbe, hbits_get, hec_get]
        have h1 := congrFun heq k
        simp only [llpyBlockOfWord_apply, boolOfZ2Vec_apply, Pi.sub_apply] at h1
        simp only [ec, boolOfZ2Vec_apply]
        rw [h1]
        have hsub : c' (blockBitEquiv n (i, k)) - c (blockBitEquiv n (i, k)) =
            c' (blockBitEquiv n (i, k)) + c (blockBitEquiv n (i, k)) := by
          rw [sub_eq_add_neg, CharTwo.neg_eq]
        rw [hsub]
        have h2 := congrArg z2ToBit (show
          bitToZ2 (z2ToBit (c' (blockBitEquiv n (i, k)) + c (blockBitEquiv n (i, k))) ^^
            z2ToBit (c (blockBitEquiv n (i, k)))) = c' (blockBitEquiv n (i, k)) by
          rw [bitToZ2_xor, bitToZ2_z2ToBit, bitToZ2_z2ToBit, add_assoc,
            CharTwo.add_self_eq_zero, add_zero])
        simpa using h2.symm
    exact not_congr (hblock_eq.trans hiff)
  refine llpyDualDecode_eq_of_unique hn List.length_ofFn hc ?_ ?_
  · rw [hdist_eq c, sub_self]
    have hz : boolOfZ2Vec n (0 : Fin N → ZMod 2) = fun _ => false := by
      funext k; simp [boolOfZ2Vec_apply, z2ToBit_eq]
    have hz2 : ∀ i : Fin n, llpyBlockOfWord n (fun _ => false) i = (fun _ => false) := fun _ => rfl
    simpa [hz, hz2] using hnot_bad.1
  · intro c' hc' hd
    by_contra hne
    have hsub_mem : c' - c ∈ dualBitCode n := Submodule.sub_mem _ hc' hc
    have hsub_ne : c' - c ≠ 0 := sub_ne_zero.mpr hne
    rw [hdist_eq c'] at hd
    exact absurd hd (not_lt.mpr (hnot_bad.2 (c' - c) hsub_mem hsub_ne))

/-- **Stage 6 (exact uncomputation on `e ∉ llpyBadSet n`)**: for `n ≥ 1`, `e ∉ llpyBadSet n`,
and `c ∈ dualBitCode n`, `llpyStep6UncompC n` maps `|e ⊕ c⟩_E |c⟩_C ↦ |e ⊕ c⟩_E |0^N⟩_C`. -/
theorem eval_llpyStep6UncompC_ket_good (U : QuantumOracle) {n : ℕ} (hn : 1 ≤ n) (x : List Bool)
    {e : Fin (llpyWordBits n) → Bool} (he_good : e ∉ llpyBadSet n)
    (r : Fin n → Bool) {c : Fin (llpyWordBits n) → ZMod 2} (hc : c ∈ dualBitCode n) :
    (ofOracleCodes (llpyVerifierWidth n) U (llpyStep6UncompC n)).eval
        (ket (llpyWriteState n x (fun k => e k ^^ boolOfZ2Vec n c k) r (boolOfZ2Vec n c))) =
      ket (llpyWriteState n x (fun k => e k ^^ boolOfZ2Vec n c k) r (fun _ => false)) := by
  let W := llpyVerifierWidth n
  let N := llpyWordBits n
  let inP := llpyInPos n
  let eP := llpyEPos n
  let cP := llpyCPos n
  let sP := llpyScrPos n
  let ec : Fin N → Bool := fun k => e k ^^ boolOfZ2Vec n c k
  have hpos : eP = n ∧ llpyRPos n = n + N ∧ llpyHdrPos n = llpyRPos n + n ∧
      llpyDiffPos n = llpyHdrPos n + (n + 2) ∧
      llpyMinusQ n = llpyDiffPos n + llpyBlockBits n + 1 ∧
      inP = llpyMinusQ n + 1 ∧ cP = inP + (n + 1 + N) ∧
      llpyOutPos n = cP + N ∧ sP = llpyOutPos n + 1 ∧
      W = sP + (n + 1 + 2 * N + (llpyDecCode n).1.length + 1) ∧
      llpyEPos n = eP ∧ llpyCPos n = cP ∧ llpyWordBits n = N :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hdec_eq : llpyDualDecode n (List.ofFn ec) = bitsOfVec c :=
    llpyDualDecode_xor_eq_of_not_bad hn he_good hc
  -- Now evaluate `llpyStep6UncompC n` classically using
  -- `readBit_classicalRun_bitVecGadgetCodes_xor`!
  let setOnes : List GateCode := (List.range n).map fun k => (false, inP + k, [])
  let cpE : List GateCode := copyRange eP (inP + n + 1) N
  let decG : List GateCode := bitVecGadgetCodes inP cP sP (n + 1 + N) N (llpyDecCode n)
  have hones_cl : IsClassical W setOnes := fun g hg => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range] at hk
    exact ⟨rfl, by simp [WellFormed]; omega⟩
  have hcpE_cl : IsClassical W cpE := fun g hg => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range] at hk
    exact ⟨rfl, by simp [WellFormed]; omega⟩
  have hdec_cl : IsClassical W decG :=
    isClassical_bitVecGadgetCodes (by omega) (by omega) (by omega)
  have hall_cl : IsClassical W (setOnes ++ cpE ++ decG ++ cpE ++ setOnes) := by
    simp only [IsClassical.append]; exact ⟨⟨⟨⟨hones_cl, hcpE_cl⟩, hdec_cl⟩, hcpE_cl⟩, hones_cl⟩
  have hones_run (Z : Fin W → Bool) (p : ℕ) :
      readBit (classicalRun setOnes Z) p =
        if inP ≤ p ∧ p < inP + n then !readBit Z p else readBit Z p := by
    have hread : ∀ g ∈ setOnes, ∀ g' ∈ setOnes, g.2.1 ∉ g'.2.2 := fun _ _ g' hg' => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg'; simp
    rw [readBit_classicalRun_of_forall_notMem hones_cl hread, List.foldl_map]
    change (List.range n).foldl
      (fun b k => b ^^ (decide (p = inP + k) && [].all (readBit Z))) (readBit Z p) = _
    by_cases hp : inP ≤ p ∧ p < inP + n
    · rw [ite_eq_left hp]
      have hfold := foldl_xor_range n (p - inP)
        (fun k => decide (p = inP + k) && [].all (readBit Z)) (readBit Z p)
        (fun k _ hne => by simp [show p ≠ inP + k by omega])
      rw [hfold, decide_eq_true (by omega : p - inP < n),
        decide_eq_true (by omega : p = inP + (p - inP)), List.all_nil, Bool.and_true,
        Bool.true_and, Bool.xor_true]
    · rw [ite_eq_right hp]
      have hfold := foldl_xor_range n n
        (fun k => decide (p = inP + k) && [].all (readBit Z)) (readBit Z p)
        (fun k hk _ => by simp [show p ≠ inP + k by omega])
      rw [hfold, decide_eq_false (lt_irrefl n), Bool.false_and, Bool.xor_false]
  simp only [llpyStep6UncompC_eq]
  rw [eval_embedClassicalCodes_ket _ hall_cl]
  congr 1
  let Z0 : Fin W → Bool := llpyWriteState n x ec r (boolOfZ2Vec n c)
  let Z1 : Fin W → Bool := classicalRun setOnes Z0
  let Z2 : Fin W → Bool := classicalRun cpE Z1
  let Z3 : Fin W → Bool := classicalRun decG Z2
  have hZ2_read (p : ℕ) : readBit Z2 p =
      if inP ≤ p ∧ p < inP + n then true
      else if h : inP + n + 1 ≤ p ∧ p < inP + n + 1 + N then ec ⟨p - (inP + n + 1), by omega⟩
      else readBit Z0 p := by
    rw [show Z2 = classicalRun cpE Z1 from rfl,
      readBit_classicalRun_copyRange (Or.inl (by omega)) (by omega) (by omega), hones_run,
        hones_run]
    by_cases h1 : inP ≤ p ∧ p < inP + n
    · rw [ite_eq_right (by omega), ite_eq_left h1, ite_eq_left h1, readBit_llpyWriteState,
        ite_eq_right (by omega : ¬(p < n)),
        dite_eq_right (by omega : ¬(llpyEPos n ≤ p ∧ p < llpyEPos n + llpyWordBits n)),
        dite_eq_right (by omega : ¬(llpyRPos n ≤ p ∧ p < llpyRPos n + n)),
        dite_eq_right (by omega : ¬(llpyCPos n ≤ p ∧ p < llpyCPos n + llpyWordBits n)),
        Bool.not_false]
    · rw [ite_eq_right h1]
      by_cases h2 : inP + n + 1 ≤ p ∧ p < inP + n + 1 + N
      · rw [ite_eq_left h2, dite_eq_left h2, ite_eq_right (by omega), ite_eq_right (by omega),
          readBit_llpyWriteState, readBit_llpyWriteState,
          ite_eq_right (by omega : ¬(p < n)),
          dite_eq_right (by omega : ¬(llpyEPos n ≤ p ∧ p < llpyEPos n + llpyWordBits n)),
          dite_eq_right (by omega : ¬(llpyRPos n ≤ p ∧ p < llpyRPos n + n)),
          dite_eq_right (by omega : ¬(llpyCPos n ≤ p ∧ p < llpyCPos n + llpyWordBits n)),
          Bool.false_xor,
          ite_eq_right (by omega : ¬(eP + (p - (inP + n + 1)) < n)),
          dite_eq_left (by omega : llpyEPos n ≤ eP + (p - (inP + n + 1)) ∧
            eP + (p - (inP + n + 1)) < llpyEPos n + llpyWordBits n)]
        congr 1; ext; dsimp only; omega
      · rw [ite_eq_right h2, dite_eq_right h2, ite_eq_right h1]
  have hZ2_scr : ∀ j < (n + 1 + N) + N + (llpyDecCode n).1.length + 1, readBit Z2 (sP + j) =
    false := by
    intro j hj
    rw [hZ2_read, ite_eq_right (by omega), dite_eq_right (by omega), readBit_llpyWriteState,
      ite_eq_right (by omega : ¬(sP + j < n)),
      dite_eq_right (by omega : ¬(llpyEPos n ≤ sP + j ∧ sP + j < llpyEPos n + llpyWordBits n)),
      dite_eq_right (by omega : ¬(llpyRPos n ≤ sP + j ∧ sP + j < llpyRPos n + n)),
      dite_eq_right (by omega : ¬(llpyCPos n ≤ sP + j ∧ sP + j < llpyCPos n + llpyWordBits n))]
  obtain ⟨hdec1, hdec2⟩ := readBit_classicalRun_bitVecGadgetCodes_xor
    (inPos := inP) (outPos := cP) (scrPos := sP) (inLen := n + 1 + N) (outLen := N)
    (code := llpyDecCode n) (by omega) (by omega) (by omega) Z2 hZ2_scr
  have hxs_eq : ((List.range (n + 1 + N)).map fun j => readBit Z2 (inP + j)) =
      List.replicate n true ++ [false] ++ List.ofFn ec := by
    refine List.ext_getElem (by simp; omega) fun k hk1 hk2 => ?_
    simp only [List.length_map, List.length_range] at hk1
    simp only [List.getElem_map, List.getElem_range, hZ2_read]
    by_cases hkn : k < n
    · rw [ite_eq_left (by omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_replicate]
    · by_cases hkeq : k = n
      · rw [ite_eq_right (by omega), dite_eq_right (by omega), readBit_llpyWriteState,
          ite_eq_right (by omega : ¬(inP + k < n)),
          dite_eq_right (by omega : ¬(llpyEPos n ≤ inP + k ∧
            inP + k < llpyEPos n + llpyWordBits n)),
          dite_eq_right (by omega : ¬(llpyRPos n ≤ inP + k ∧ inP + k < llpyRPos n + n)),
          dite_eq_right (by omega : ¬(llpyCPos n ≤ inP + k ∧
            inP + k < llpyCPos n + llpyWordBits n)),
          List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp
      · rw [ite_eq_right (by omega), dite_eq_left (by omega),
          List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_replicate, List.length_singleton,
          List.getElem_ofFn]
        congr 1; ext; dsimp only; omega
  have hZ3_c (j : ℕ) (hj : j < N) : readBit Z3 (cP + j) = false := by
    rw [show Z3 = classicalRun decG Z2 from rfl, hdec1 j hj, hxs_eq,
      evalOutput_llpyDecCode List.length_ofFn hj, hdec_eq, hZ2_read, ite_eq_right (by omega),
      dite_eq_right (by omega), readBit_llpyWriteState,
      ite_eq_right (by omega : ¬(cP + j < n)),
      dite_eq_right (by omega : ¬(llpyEPos n ≤ cP + j ∧ cP + j < llpyEPos n + llpyWordBits n)),
      dite_eq_right (by omega : ¬(llpyRPos n ≤ cP + j ∧ cP + j < llpyRPos n + n)),
      dite_eq_left (by omega : llpyCPos n ≤ cP + j ∧ cP + j < llpyCPos n + llpyWordBits n)]
    have hsub : cP + j - llpyCPos n = j := by omega
    have hj' : j < llpyWordBits n := hj
    simp [boolOfZ2Vec_apply, bitsOfVec_eq, List.getD_eq_getElem?_getD, hj', hsub]
  refine funext_readBit fun p => ?_
  simp only [classicalRun_append]
  change readBit (classicalRun setOnes (classicalRun cpE Z3)) p = _
  rw [hones_run, readBit_classicalRun_copyRange (Or.inl (by omega)) (by omega) (by omega)]
  by_cases hcP : cP ≤ p ∧ p < cP + N
  · rw [ite_eq_right (by omega), ite_eq_right (by omega),
      show p = cP + (p - cP) by omega, hZ3_c (p - cP) (by omega), readBit_llpyWriteState,
      ite_eq_right (by omega : ¬(cP + (p - cP) < n)),
      dite_eq_right (by omega : ¬(llpyEPos n ≤ cP + (p - cP) ∧
        cP + (p - cP) < llpyEPos n + llpyWordBits n)),
      dite_eq_right (by omega : ¬(llpyRPos n ≤ cP + (p - cP) ∧ cP + (p - cP) < llpyRPos n + n)),
      dite_eq_left (by omega : llpyCPos n ≤ cP + (p - cP) ∧
        cP + (p - cP) < llpyCPos n + llpyWordBits n)]
  · have hZ3_p : readBit Z3 p = readBit Z2 p := hdec2 p (by omega)
    by_cases h1 : inP ≤ p ∧ p < inP + n
    · rw [ite_eq_left h1, ite_eq_right (by omega), hZ3_p, hZ2_read, ite_eq_left h1,
        Bool.not_true, readBit_llpyWriteState,
        ite_eq_right (by omega : ¬(p < n)),
        dite_eq_right (by omega : ¬(llpyEPos n ≤ p ∧ p < llpyEPos n + llpyWordBits n)),
        dite_eq_right (by omega : ¬(llpyRPos n ≤ p ∧ p < llpyRPos n + n)),
        dite_eq_right (by omega : ¬(llpyCPos n ≤ p ∧ p < llpyCPos n + llpyWordBits n))]
    · rw [ite_eq_right h1]
      by_cases h2 : inP + n + 1 ≤ p ∧ p < inP + n + 1 + N
      · rw [ite_eq_left h2, hZ3_p, hdec2 (eP + (p - (inP + n + 1))) (Or.inl (by omega)),
          hZ2_read, ite_eq_right h1, dite_eq_left h2, hZ2_read, ite_eq_right (by omega),
          dite_eq_right (by omega), readBit_llpyWriteState, readBit_llpyWriteState,
          ite_eq_right (by omega : ¬(eP + (p - (inP + n + 1)) < n)),
          dite_eq_left (by omega : llpyEPos n ≤ eP + (p - (inP + n + 1)) ∧
            eP + (p - (inP + n + 1)) < llpyEPos n + llpyWordBits n),
          ite_eq_right (by omega : ¬(p < n)),
          dite_eq_right (by omega : ¬(llpyEPos n ≤ p ∧ p < llpyEPos n + llpyWordBits n)),
          dite_eq_right (by omega : ¬(llpyRPos n ≤ p ∧ p < llpyRPos n + n)),
          dite_eq_right (by omega : ¬(llpyCPos n ≤ p ∧ p < llpyCPos n + llpyWordBits n))]
        have hidx : (⟨eP + (p - (inP + n + 1)) - llpyEPos n, by omega⟩ : Fin N) =
            ⟨p - (inP + n + 1), by omega⟩ := by ext; dsimp only; omega
        rw [hidx, Bool.xor_self]
      · rw [ite_eq_right h2, hZ3_p, hZ2_read, ite_eq_right h1, dite_eq_right h2,
          readBit_llpyWriteState, readBit_llpyWriteState]
        have hnotc : ¬(llpyCPos n ≤ p ∧ p < llpyCPos n + llpyWordBits n) := hcP
        simp [hnotc, ec]

/-- **Stage 8 (accepting on `O (type1Query n v) = true`)**: whenever
`O (type1Query n (List.ofFn v)) = true`, `llpyStep8Check n` maps `|v⟩_E |0^N⟩_C` to a computational
basis ket inside `accepting (llpyVerifierWidth n)`. -/
theorem eval_llpyStep8Check_ket_accept {O : ClassicalOracle} {n : ℕ} (x : List Bool)
    {v : Fin (llpyWordBits n) → Bool} (hO : O (type1Query n (List.ofFn v)) = true)
    (r : Fin n → Bool) :
    ∃ y ∈ accepting (llpyVerifierWidth n),
      (ofOracleCodes (llpyVerifierWidth n) (classicalPhaseOracle O) (llpyStep8Check n)).eval
          (ket (llpyWriteState n x v r (fun _ => false))) = ket y := by
  let W := llpyVerifierWidth n
  let N := llpyWordBits n
  let hP := llpyHdrPos n
  let eP := llpyEPos n
  let oP := llpyOutPos n
  have hpos : eP = n ∧ llpyRPos n = n + N ∧ hP = llpyRPos n + n ∧
      llpyDiffPos n = hP + (n + 2) ∧ llpyMinusQ n = llpyDiffPos n + llpyBlockBits n + 1 ∧
      llpyInPos n = llpyMinusQ n + 1 ∧ llpyCPos n = llpyInPos n + (n + 1 + N) ∧
      oP = llpyCPos n + N ∧ llpyScrPos n = oP + 1 ∧
      W = llpyScrPos n + (n + 1 + 2 * N + (llpyDecCode n).1.length + 1) ∧
      llpyEPos n = eP ∧ llpyWordBits n = N :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let setHdr : List GateCode := (List.range (n + 1)).map fun k => (false, hP + k, [])
  let qs : List ℕ :=
    (List.range (n + 2)).map (fun k => hP + k) ++ (List.range N).map (fun k => eP + k)
  have hsetHdr_cl : IsClassical W setHdr := fun c hc => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hk
    exact ⟨rfl, by simp [WellFormed]; omega⟩
  have hsw_cl : IsClassical W (swapCodes oP) := isClassical_swapCodes (by omega) (by omega)
  have hsetHdr_run (Z : Fin W → Bool) (p : ℕ) :
      readBit (classicalRun setHdr Z) p =
        if hP ≤ p ∧ p < hP + (n + 1) then !readBit Z p else readBit Z p := by
    have hread : ∀ g ∈ setHdr, ∀ g' ∈ setHdr, g.2.1 ∉ g'.2.2 := fun _ _ g' hg' => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg'; simp
    rw [readBit_classicalRun_of_forall_notMem hsetHdr_cl hread, List.foldl_map]
    change (List.range (n + 1)).foldl
      (fun b k => b ^^ (decide (p = hP + k) && [].all (readBit Z))) (readBit Z p) = _
    by_cases hp : hP ≤ p ∧ p < hP + (n + 1)
    · rw [ite_eq_left hp]
      have hfold := foldl_xor_range (n + 1) (p - hP)
        (fun k => decide (p = hP + k) && [].all (readBit Z)) (readBit Z p)
        (fun k _ hne => by simp [show p ≠ hP + k by omega])
      rw [hfold, decide_eq_true (by omega : p - hP < n + 1),
        decide_eq_true (by omega : p = hP + (p - hP)), List.all_nil, Bool.and_true,
        Bool.true_and, Bool.xor_true]
    · rw [ite_eq_right hp]
      have hfold := foldl_xor_range (n + 1) (n + 1)
        (fun k => decide (p = hP + k) && [].all (readBit Z)) (readBit Z p)
        (fun k hk _ => by simp [show p ≠ hP + k by omega])
      rw [hfold, decide_eq_false (lt_irrefl _), Bool.false_and, Bool.xor_false]
  let Z0 : Fin W → Bool := llpyWriteState n x v r (fun _ => false)
  let Z1 : Fin W → Bool := classicalRun setHdr Z0
  have hoP_lt : oP < W := by omega
  have hZ1_oP : Z1 ⟨oP, hoP_lt⟩ = false := by
    rw [← readBit_of_lt Z1 hoP_lt]
    dsimp only [Z1, Z0]
    rw [hsetHdr_run, ite_eq_right (by omega), readBit_llpyWriteState,
      ite_eq_right (by omega : ¬(oP < n)),
      dite_eq_right (by omega : ¬(llpyEPos n ≤ oP ∧ oP < llpyEPos n + llpyWordBits n)),
      dite_eq_right (by omega : ¬(llpyRPos n ≤ oP ∧ oP < llpyRPos n + n)),
      dite_eq_right (by omega : ¬(llpyCPos n ≤ oP ∧ oP < llpyCPos n + llpyWordBits n))]
  have hq_eq : qs.map (readBit Z1) = type1Query n (List.ofFn v) := by
    dsimp only [qs]
    rw [List.map_append, List.map_map, List.map_map]
    have h1 : ((List.range (n + 2)).map (readBit Z1 ∘ fun k => hP + k)) =
        true :: (List.replicate n true ++ [false]) := by
      refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
      simp only [List.length_map, List.length_range] at hk1
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
      dsimp only [Z1, Z0]
      rw [hsetHdr_run, readBit_llpyWriteState,
        ite_eq_right (by omega : ¬(hP + k < n)),
        dite_eq_right (by omega : ¬(llpyEPos n ≤ hP + k ∧ hP + k < llpyEPos n + llpyWordBits n)),
        dite_eq_right (by omega : ¬(llpyRPos n ≤ hP + k ∧ hP + k < llpyRPos n + n)),
        dite_eq_right (by omega : ¬(llpyCPos n ≤ hP + k ∧ hP + k < llpyCPos n + llpyWordBits n))]
      by_cases hkn : k < n + 1
      · rw [ite_eq_left (by omega), Bool.not_false]
        cases k with
        | zero => rfl
        | succ k' =>
          rw [List.getElem_cons_succ, List.getElem_append_left (by simp; omega),
            List.getElem_replicate]
      · have hkeq : k = n + 1 := by omega
        subst hkeq
        rw [ite_eq_right (by omega), List.getElem_cons_succ, List.getElem_append_right (by simp)]
        simp
    have h2 : ((List.range N).map (readBit Z1 ∘ fun k => eP + k)) = List.ofFn v := by
      refine List.ext_getElem (by simp [N]) fun k hk1 hk2 => ?_
      simp only [List.length_map, List.length_range] at hk1
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply, List.getElem_ofFn]
      dsimp only [Z1, Z0]
      rw [hsetHdr_run, ite_eq_right (by omega), readBit_llpyWriteState,
        ite_eq_right (by omega : ¬(eP + k < n)),
        dite_eq_left (by omega : llpyEPos n ≤ eP + k ∧ eP + k < llpyEPos n + llpyWordBits n)]
      congr 1; ext; dsimp only; omega
    rw [h1, h2]
    simp [type1Query_eq, List.append_assoc]
  have hkick := eval_oracleKickbackCodes_ket O (W := W) (a := oP) (qs := qs) hoP_lt
    (fun q hq => by
      simp only [qs, List.mem_append, List.mem_map, List.mem_range] at hq
      rcases hq with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> omega)
    (by
      rw [List.nodup_cons]
      refine ⟨?_, List.nodup_append.mpr ⟨(List.nodup_range).map fun a b h => by omega,
        (List.nodup_range).map fun a b h => by omega, ?_⟩⟩
      · intro hm
        simp only [qs, List.mem_append, List.mem_map, List.mem_range] at hm
        rcases hm with ⟨k, hk, heq⟩ | ⟨k, hk, heq⟩ <;> omega
      · intro a ha b hb
        obtain ⟨k1, hk1, rfl⟩ := List.mem_map.mp ha
        obtain ⟨k2, hk2, rfl⟩ := List.mem_map.mp hb
        rw [List.mem_range] at hk1 hk2; omega)
    Z1 hZ1_oP
  rw [hq_eq, hO] at hkick
  refine ⟨classicalRun (setHdr ++ swapCodes oP) (Function.update Z1 ⟨oP, hoP_lt⟩ true), ?_, ?_⟩
  · rw [mem_accepting (by omega : 0 < W),
      ← readBit_of_lt
        (classicalRun (setHdr ++ swapCodes oP) (Function.update Z1 ⟨oP, hoP_lt⟩ true))
        (by omega : 0 < W),
      classicalRun_append, readBit_classicalRun_swapCodes (by omega) hoP_lt,
      hsetHdr_run, ite_eq_right (by omega), readBit_of_lt _ hoP_lt, Function.update_self]
  · simp only [llpyStep8Check_eq]
    rw [ofOracleCodes_append, ofOracleCodes_append, Circuit.eval_append, Circuit.eval_append,
      eval_embedClassicalCodes_ket _ hsetHdr_cl]
    change (ofOracleCodes W (classicalPhaseOracle O)
      (embedClassicalCodes (setHdr ++ swapCodes oP))).eval
        ((ofOracleCodes W (classicalPhaseOracle O) (oracleKickbackCodes oP qs)).eval (ket Z1)) = _
    rw [hkick, eval_embedClassicalCodes_ket _ (IsClassical.append.mpr ⟨hsetHdr_cl, hsw_cl⟩)]

/-! ### 3. Binary Character Orthogonality / Poisson Summation over `dualBitCode n` -/

/-- Exact character-orthogonality / Poisson summation sum over `dualBitCode n`:
`∑_{c ∈ C^⊥} (-1)^{v · c} = |C^⊥|` if `v ∈ C`, and `0` otherwise. -/
theorem sum_sign_dualBitCode {n : ℕ} (hn : 1 ≤ n) (v : Fin (llpyWordBits n) → Bool) :
    (∑ c ∈ @Finset.filter _ (fun c : Fin (llpyWordBits n) → ZMod 2 => c ∈ dualBitCode n)
          (fun _ => Classical.propDecidable _) Finset.univ,
        (-1 : ℂ) ^ bitDot v (boolOfZ2Vec n c)) =
      @ite _ (z2VecOfBool n v ∈ primalBitCode n) (Classical.propDecidable _)
        ((2 : ℝ) ^ (llpyDualK n * llpyT n) : ℂ) 0 := by
  classical
  let d := llpyDualK n * llpyT n
  let N := llpyWordBits n
  have hdual_eq := dualBitCode_eq_euclideanDual hn
  -- Parametrize `dualBitCode n` by `Fin d → ZMod 2` via `llpyDualGenRref_spec`.
  obtain ⟨_, _, _, _, _, hinj, hiff⟩ := llpyDualGenRref_spec hn
  let genMap : (Fin d → ZMod 2) → (Fin N → ZMod 2) := fun u col =>
    ∑ row : Fin d, u row * bitToZ2 ((llpyDualGenRref n).1.getD (row.1 * N + col.1) false)
  have hcard :
      (@Finset.filter _ (fun c : Fin N → ZMod 2 => c ∈ dualBitCode n)
          (fun _ => Classical.propDecidable _) Finset.univ).card = 2 ^ d := by
    have hbij :
        (@Finset.filter _ (fun c : Fin N → ZMod 2 => c ∈ dualBitCode n)
            (fun _ => Classical.propDecidable _) Finset.univ).card =
          (Finset.univ : Finset (Fin d → ZMod 2)).card :=
      (Finset.card_bij (fun u _ => genMap u)
        (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff (genMap u)).mpr ⟨u, rfl⟩⟩)
        (fun _ _ _ _ h => hinj h)
        (fun c hc => by
          obtain ⟨u, rfl⟩ := (hiff c).mp (Finset.mem_filter.mp hc).2
          exact ⟨u, Finset.mem_univ _, rfl⟩)).symm
    rw [hbij]; simp
  by_cases hv : z2VecOfBool n v ∈ primalBitCode n
  · rw [ite_eq_left hv]
    have h1 :
        ∀ c ∈ @Finset.filter _ (fun c : Fin N → ZMod 2 => c ∈ dualBitCode n)
            (fun _ => Classical.propDecidable _) Finset.univ,
          (-1 : ℂ) ^ bitDot v (boolOfZ2Vec n c) = 1 := by
      intro c hc
      have hcm : c ∈ Submodule.euclideanDual (primalBitCode n) :=
        hdual_eq ▸ (Finset.mem_filter.mp hc).2
      have hdot : (fun k => bitToZ2 (v k)) ⬝ᵥ (fun k => bitToZ2 (boolOfZ2Vec n c k)) = 0 := by
        have h2 := Submodule.mem_euclideanDual.mp hcm (z2VecOfBool n v) hv
        have heq : (fun k => bitToZ2 (boolOfZ2Vec n c k)) = c := by
          funext k; simp [boolOfZ2Vec_apply]
        rwa [heq]
      rw [neg_one_pow_bitDot_zmod2, hdot, ite_eq_left rfl]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
    push_cast; rfl
  · rw [ite_eq_right hv]
    have hnot_dd : z2VecOfBool n v ∉ Submodule.euclideanDual (dualBitCode n) := by
      rw [hdual_eq, Submodule.euclideanDual_euclideanDual]; exact hv
    rw [Submodule.mem_euclideanDual] at hnot_dd
    push Not at hnot_dd
    obtain ⟨c₀, hc₀, hne0⟩ := hnot_dd
    have hdot1 : (fun k => bitToZ2 (v k)) ⬝ᵥ (fun k => bitToZ2 (boolOfZ2Vec n c₀ k)) ≠ 0 := by
      rw [dotProduct_comm] at hne0
      have heq : (fun k => bitToZ2 (boolOfZ2Vec n c₀ k)) = c₀ := by
        funext k; simp [boolOfZ2Vec_apply]
      rwa [heq]
    set S := @Finset.filter _ (fun c : Fin N → ZMod 2 => c ∈ dualBitCode n)
      (fun _ => Classical.propDecidable _) Finset.univ
    have hneg_sum : (∑ c ∈ S, (-1 : ℂ) ^ bitDot v (boolOfZ2Vec n c)) =
        -(∑ c ∈ S, (-1 : ℂ) ^ bitDot v (boolOfZ2Vec n c)) := by
      have hshift : (∑ c ∈ S, (-1 : ℂ) ^ bitDot v (boolOfZ2Vec n c)) =
          ∑ c ∈ S, (-1 : ℂ) ^ bitDot v (boolOfZ2Vec n (c + c₀)) :=
        (Finset.sum_bij (s := S) (t := S) (fun c _ => c + c₀)
          (fun c hc => Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Submodule.add_mem _ (Finset.mem_filter.mp hc).2 hc₀⟩)
          (fun c₁ _ c₂ _ h => add_right_cancel h)
          (fun c hc => ⟨c + c₀, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Submodule.add_mem _ (Finset.mem_filter.mp hc).2 hc₀⟩, by
            ext k; simp [add_assoc, CharTwo.add_self_eq_zero]⟩)
          (fun _ _ => rfl)).symm
      conv_lhs => rw [hshift]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [neg_one_pow_bitDot_zmod2, neg_one_pow_bitDot_zmod2]
      have hadd_dot : (fun k => bitToZ2 (v k)) ⬝ᵥ (fun k => bitToZ2 (boolOfZ2Vec n (c + c₀) k)) =
          ((fun k => bitToZ2 (v k)) ⬝ᵥ (fun k => bitToZ2 (boolOfZ2Vec n c k))) +
            ((fun k => bitToZ2 (v k)) ⬝ᵥ (fun k => bitToZ2 (boolOfZ2Vec n c₀ k))) := by
        simp only [boolOfZ2Vec_apply, bitToZ2_z2ToBit, dotProduct, Pi.add_apply, mul_add,
          Finset.sum_add_distrib]
      rw [hadd_dot]
      have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      have h1 : ((fun k => bitToZ2 (v k)) ⬝ᵥ (fun k => bitToZ2 (boolOfZ2Vec n c₀ k))) = 1 := by
        rcases hz2 ((fun k => bitToZ2 (v k)) ⬝ᵥ (fun k => bitToZ2 (boolOfZ2Vec n c₀ k))) with
          h | h
        · exact absurd h hdot1
        · exact h
      rw [h1]
      rcases hz2 ((fun k => bitToZ2 (v k)) ⬝ᵥ (fun k => bitToZ2 (boolOfZ2Vec n c k))) with
        h2 | h2
      · rw [h2]; simp
      · rw [h2]; simp [CharTwo.add_self_eq_zero]
    have h2 : (2 : ℂ) * (∑ c ∈ S, (-1 : ℂ) ^ bitDot v (boolOfZ2Vec n c)) = 0 := by
      linear_combination hneg_sum
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

end LLPY

end Papers.arxiv_2504_19470
