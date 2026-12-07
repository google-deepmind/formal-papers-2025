module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Husted Kjelstrøm, Andreas
   Pavlogiannis, Jaco van de Pol, "Exact Quantum Circuit Optimization is co-NQP-hard",
   arXiv:2510.16420v1, https://arxiv.org/abs/2510.16420. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16420.CNFReduction
import CslibFrontier.Computability.Circuit.Quantum.Classical
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full Pure `{H, TOF}` Reduction Circuit

This module assembles the complete pure `{H, TOF}` reduction circuit `reductionCircuitHTOF φ` for
any CNF formula `φ : CNF ℕ`, proves exact all-inputs unitary equivalence to
`repairedSemanticCircuit (extPred φ)` padded with dirty ancillas, and derives the balanced vs.
unbalanced promise separation.
-/

public section

namespace Papers.arxiv_2510_16420

open Cslib.BitString Cslib.Complexity Cslib.Logic.PL Cslib.Quantum Finset Matrix
open scoped BigOperators

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by simp [List.getD_eq_getElem?_getD, hi]

/-! ### Section 1: Full Extended Phase Oracle (`extendedPhaseOracle`) -/

/-- Dirty ancillas reserved for clause-level `mcxDirty` calls, starting at `ancStart`. -/
@[expose] def oracleMcxAnc (φ : CNF ℕ) (ancStart : ℕ) : List ℕ :=
  (List.range φ.vars.length).map (ancStart + ·)

/-- Base wire index of the balanced binary AND tree (`treeBase + 0` is the phase target,
`treeBase + 1` is the tree root, and `treeBase + 1 .. treeBase + 2 * p2 - 1` are tree nodes). -/
@[expose] def oracleTreeBase (φ : CNF ℕ) (ancStart : ℕ) : ℕ :=
  ancStart + φ.vars.length

/-- Total number of dirty ancillas required by `extendedPhaseOracle` (also `≥ 6 + φ.vars.length`
and `≥ 4`, so the same pool serves `balPolyPhaseOracle` and block-level `mcxDirty`). -/
@[expose] def oracleAncWidth (φ : CNF ℕ) : ℕ :=
  φ.vars.length + 2 * pow2Unary φ.length + 4

/-- Flat balanced-binary-tree CNF toggler toggling `oracleTreeBase φ ancStart + 1`. -/
@[expose] def cnfToggleFlat (φ : CNF ℕ) (o ancStart : ℕ) : List HTOFGate :=
  let mcxAnc := oracleMcxAnc φ ancStart
  let treeBase := oracleTreeBase φ ancStart
  let leafFn (i tgt : ℕ) : List HTOFGate :=
    if i < φ.length then clauseToggle φ o mcxAnc (φ.getD i []) tgt
    else [HTOFGate.tof o (o + 1) tgt]
  treeFlat leafFn treeBase (ceilLog2 φ.length) (pow2Unary φ.length)

/-- Exact Boolean bit toggled onto the tree root by `cnfToggleFlat` on any basis state `X`. -/
@[expose] def cnfToggleVal {W : ℕ} (φ : CNF ℕ) (o : ℕ) (X : Fin W → Bool) : Bool :=
  (List.range (2 ^ ceilLog2 φ.length)).all fun i =>
    if i < φ.length then clauseToggleVal φ o (φ.getD i []) X
    else readBit X o && readBit X (o + 1)

theorem cnfToggleVal_of_top {W : ℕ} {φ : CNF ℕ} {o : ℕ} {X : Fin W → Bool}
    (hz0 : readBit X o = true) (hz1 : readBit X (o + 1) = true) :
    cnfToggleVal φ o X = φ.eval (fun v => readBit X (o + 6 + φ.vars.idxOf v)) := by
  unfold cnfToggleVal
  rw [Bool.eq_iff_iff, List.all_eq_true, CNF.eval_eq_true_iff]
  constructor
  · intro h c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hi_pow : i < 2 ^ ceilLog2 φ.length := lt_of_lt_of_le hi (le_two_pow_ceilLog2 φ.length)
    have h1 := h i (List.mem_range.mpr hi_pow)
    simp only [hi, ↓reduceIte, clauseToggleVal_of_top hz0 hz1] at h1
    rwa [list_getD_eq_getElem _ _ hi] at h1
  · intro h i hi
    rw [List.mem_range] at hi
    by_cases hlt : i < φ.length
    · simp only [hlt, ↓reduceIte, clauseToggleVal_of_top hz0 hz1]
      rw [list_getD_eq_getElem _ _ hlt]
      exact h φ[i] (List.getElem_mem hlt)
    · simp [hlt, hz0, hz1]

theorem cnfToggleVal_congr {W : ℕ} {φ : CNF ℕ} {o : ℕ} {X Y : Fin W → Bool}
    (hagree : ∀ q < o + 6 + φ.vars.length, readBit Y q = readBit X q) :
    cnfToggleVal φ o Y = cnfToggleVal φ o X := by
  unfold cnfToggleVal
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall₂_congr fun i _ => ?_
  by_cases hlt : i < φ.length
  · simp only [hlt, ↓reduceIte]
    have hmem : φ.getD i [] ∈ φ := by
      rw [list_getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
    rw [clauseToggleVal_congr hmem hagree]
  · simp only [hlt, ↓reduceIte, hagree o (by omega), hagree (o + 1) (by omega)]

/-- Pure `{H, TOF}` phase oracle applying `(-1)^(z₀ ∧ z₁ ∧ z₂ ∧ φ(x))` on ALL `2^W` basis states.
Uses wire `o + 2` (`z₂`) as phase target, `oracleTreeBase φ ancStart + 1` as the CNF tree root,
and `o + 3` as dirty ancilla for the 3-controlled NOT gating the root by `z₀ ∧ z₁`. -/
@[expose] def cnfPhaseOracle (φ : CNF ℕ) (o ancStart : ℕ) : List HTOFGate :=
  let root := oracleTreeBase φ ancStart + 1
  let body := cnfToggleFlat φ o ancStart
  let gate := mcxDirty [o, o + 1, root] (o + 2) [o + 3]
  [HTOFGate.h (o + 2)] ++ gate ++ body ++ gate ++ body ++ [HTOFGate.h (o + 2)]

/-- Pure `{H, TOF}` phase oracle for `extPred φ(z, x) = balPoly(z) ⊕ (z₀ ∧ z₁ ∧ z₂ ∧ φ(x))`. -/
@[expose] def extendedPhaseOracle (φ : CNF ℕ) (o ancStart : ℕ) : List HTOFGate :=
  balPolyPhaseOracle o [ancStart, ancStart + 1, ancStart + 2, ancStart + 3] ++
    cnfPhaseOracle φ o ancStart

theorem cnfToggleFlat_wf {W o ancStart : ℕ} {φ : CNF ℕ}
    (hanc_ge : o + 6 + φ.vars.length ≤ ancStart)
    (hW : ancStart + oracleAncWidth φ ≤ W) :
    ∀ g ∈ cnfToggleFlat φ o ancStart,
      g.WellFormed W ∧ ∃ c₁ c₂ tgt, g = HTOFGate.tof c₁ c₂ tgt := by
  unfold cnfToggleFlat
  rw [pow2Unary_eq, treeFlat_eq_treeRec]
  have hp2 : pow2Unary φ.length = 2 ^ ceilLog2 φ.length := pow2Unary_eq φ.length
  have htb_eq : oracleTreeBase φ ancStart = ancStart + φ.vars.length := rfl
  have haw_eq : oracleAncWidth φ = φ.vars.length + 2 * 2 ^ ceilLog2 φ.length + 4 := by
    rw [oracleAncWidth, hp2]
  have hmcx_nd : (oracleMcxAnc φ ancStart).Nodup :=
    List.nodup_range.map (fun _ _ h => by omega)
  have hmcx_len : φ.vars.length ≤ (oracleMcxAnc φ ancStart).length := by
    simp [oracleMcxAnc]
  have hW_tree : oracleTreeBase φ ancStart + 2 ^ ceilLog2 φ.length * (1 + 1) ≤ W := by omega
  refine treeRec_wf _ (ceilLog2 φ.length) 1 0 le_rfl hW_tree ?_
  intro i hi g hg
  simp only [mul_zero, zero_add, mul_one] at hg
  set t := oracleTreeBase φ ancStart + 2 ^ ceilLog2 φ.length + i
  have ht_eq : t = oracleTreeBase φ ancStart + 2 ^ ceilLog2 φ.length + i := rfl
  have ht_ge : o + 6 + φ.vars.length ≤ t := by omega
  have ht_lt : t < W := by omega
  by_cases hlt : i < φ.length
  · simp only [hlt, ↓reduceIte] at hg
    have hmem : φ.getD i [] ∈ φ := by
      rw [list_getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
    have hwf := clauseToggle_wf hmem (by omega) ht_ge ht_lt hmcx_len hmcx_nd
      (fun a ha => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
        rw [List.mem_range] at hj
        omega) g hg
    exact ⟨hwf.1, let ⟨c₁, c₂, tgt, hEq, _⟩ := hwf.2; ⟨c₁, c₂, tgt, hEq⟩⟩
  · simp only [hlt, ↓reduceIte] at hg
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨⟨by omega, by omega, ht_lt, by omega, by omega, by omega⟩, _, _, _, rfl⟩

theorem readBit_classicalRun_cnfToggleFlat {W o ancStart : ℕ} {φ : CNF ℕ}
    (hanc_ge : o + 6 + φ.vars.length ≤ ancStart)
    (hW : ancStart + oracleAncWidth φ ≤ W) (X : Fin W → Bool) (r : ℕ) :
    readBit (GateCode.classicalRun ((cnfToggleFlat φ o ancStart).map HTOFGate.toGateCode) X) r =
      if r = oracleTreeBase φ ancStart + 1 then
        readBit X (oracleTreeBase φ ancStart + 1) ^^ cnfToggleVal φ o X
      else readBit X r := by
  unfold cnfToggleFlat
  rw [pow2Unary_eq, treeFlat_eq_treeRec]
  have hp2 : pow2Unary φ.length = 2 ^ ceilLog2 φ.length := pow2Unary_eq φ.length
  have htb_eq : oracleTreeBase φ ancStart = ancStart + φ.vars.length := rfl
  have haw_eq : oracleAncWidth φ = φ.vars.length + 2 * 2 ^ ceilLog2 φ.length + 4 := by
    rw [oracleAncWidth, hp2]
  have hmcx_nd : (oracleMcxAnc φ ancStart).Nodup :=
    List.nodup_range.map (fun _ _ h => by omega)
  have hmcx_len : φ.vars.length ≤ (oracleMcxAnc φ ancStart).length := by
    simp [oracleMcxAnc]
  have hW_tree : oracleTreeBase φ ancStart + 2 ^ ceilLog2 φ.length * (1 + 1) ≤ W := by omega
  let P : ℕ → (Fin W → Bool) → Bool := fun i Z =>
    if i < φ.length then clauseToggleVal φ o (φ.getD i []) Z
    else readBit Z o && readBit Z (o + 1)
  have hrec := readBit_classicalRun_treeRec
    (leafFn := fun i tgt =>
      if i < φ.length then clauseToggle φ o (oracleMcxAnc φ ancStart) (φ.getD i []) tgt
      else [HTOFGate.tof o (o + 1) tgt])
    (ancBase := oracleTreeBase φ ancStart) P (ceilLog2 φ.length) X 1 0 le_rfl hW_tree
    (fun i hi Y hY q => by
      simp only [mul_zero, zero_add, mul_one]
      set t := oracleTreeBase φ ancStart + 2 ^ ceilLog2 φ.length + i
      have ht_eq : t = oracleTreeBase φ ancStart + 2 ^ ceilLog2 φ.length + i := rfl
      have ht_ge : o + 6 + φ.vars.length ≤ t := by omega
      have ht_lt : t < W := by omega
      have hY' : ∀ p < o + 6 + φ.vars.length, readBit Y p = readBit X p := fun p hp =>
        hY p (by omega)
      by_cases hlt : i < φ.length
      · simp only [hlt, ↓reduceIte, P]
        have hmem : φ.getD i [] ∈ φ := by
          rw [list_getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
        rw [readBit_classicalRun_clauseToggle_all hmem ht_ge ht_lt hmcx_len hmcx_nd
          (fun a ha => by
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
            rw [List.mem_range] at hj
            omega) Y q,
          clauseToggleVal_congr hmem hY']
      · simp only [hlt, ↓reduceIte, P, List.map_singleton, GateCode.classicalRun_cons,
          GateCode.classicalRun_nil, GateCode.readBit_classicalStep, HTOFGate.toGateCode_tof,
          GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true,
          ht_lt, and_true, hY' o (by omega), hY' (o + 1) (by omega)]
        by_cases hqt : q = t <;> simp [hqt])
    X (fun _ _ => rfl) r
  simpa only [mul_zero, zero_add, P, cnfToggleVal] using hrec

theorem cnfPhaseOracle_wellFormed {W o ancStart : ℕ} {φ : CNF ℕ}
    (hanc_ge : o + 6 + φ.vars.length ≤ ancStart)
    (hW : ancStart + oracleAncWidth φ ≤ W) :
    ∀ g ∈ cnfPhaseOracle φ o ancStart, g.WellFormed W := by
  have hp2_pos : 1 ≤ pow2Unary φ.length := by
    rw [pow2Unary_eq]; exact Nat.one_le_pow _ _ (by norm_num)
  have htb_eq : oracleTreeBase φ ancStart = ancStart + φ.vars.length := rfl
  have haw_eq : oracleAncWidth φ = φ.vars.length + 2 * pow2Unary φ.length + 4 := rfl
  have htb_ge : o + 6 + φ.vars.length ≤ oracleTreeBase φ ancStart := by omega
  have hroot_lt : oracleTreeBase φ ancStart + 1 < W := by omega
  have ho2_lt : o + 2 < W := by omega
  have ho3_lt : o + 3 < W := by omega
  have hnd : ([o, o + 1, oracleTreeBase φ ancStart + 1] ++ [o + 2] ++
      ([o + 3] : List ℕ).take (3 - 2)).Nodup := by
    simp only [Nat.reduceSub, List.take_succ_cons, List.take_zero, List.cons_append,
      List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
      ⟨by omega, by omega⟩, by omega⟩
  have hgate_wf := mcxDirty_wellFormed_and_tof (W := W)
    (cs := [o, o + 1, oracleTreeBase φ ancStart + 1]) (t := o + 2) (anc := [o + 3])
    (by simp) (by simp) hnd
    (fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> omega)
    ho2_lt (fun a ha => by have := List.mem_singleton.mp ha; subst this; omega)
  have hbody_wf := cnfToggleFlat_wf hanc_ge hW
  intro g hg
  simp only [cnfPhaseOracle, List.mem_append, List.mem_singleton] at hg
  rcases hg with ((((rfl | hg) | hg) | hg) | hg) | rfl
  · exact ho2_lt
  · exact (hgate_wf g hg).1
  · exact (hbody_wf g hg).1
  · exact (hgate_wf g hg).1
  · exact (hbody_wf g hg).1
  · exact ho2_lt

theorem eval_cnfPhaseOracle {W o ancStart : ℕ} {φ : CNF ℕ}
    (hanc_ge : o + 6 + φ.vars.length ≤ ancStart)
    (hW : ancStart + oracleAncWidth φ ≤ W) (ψ : Qubits W) (Y : Fin W → Bool) :
    (Circuit.eval (Circuit.ofCodes W ((cnfPhaseOracle φ o ancStart).map HTOFGate.toGateCode))
        ψ).ofLp Y =
      (if (readBit Y o && readBit Y (o + 1) && readBit Y (o + 2) &&
            φ.eval (fun v => readBit Y (o + 6 + φ.vars.idxOf v))) = true
       then (-1 : ℂ) else 1) * ψ.ofLp Y := by
  have hp2_pos : 1 ≤ pow2Unary φ.length := by
    rw [pow2Unary_eq]; exact Nat.one_le_pow _ _ (by norm_num)
  set root := oracleTreeBase φ ancStart + 1
  set body := cnfToggleFlat φ o ancStart
  set gate := mcxDirty [o, o + 1, root] (o + 2) [o + 3]
  have htb_eq : oracleTreeBase φ ancStart = ancStart + φ.vars.length := rfl
  have hroot_eq : root = oracleTreeBase φ ancStart + 1 := rfl
  have haw_eq : oracleAncWidth φ = φ.vars.length + 2 * pow2Unary φ.length + 4 := rfl
  have hroot_ge : o + 6 + φ.vars.length < root := by omega
  have hroot_lt : root < W := by omega
  have ho2_lt : o + 2 < W := by omega
  have ho3_lt : o + 3 < W := by omega
  have hnd : ([o, o + 1, root] ++ [o + 2] ++ ([o + 3] : List ℕ).take (3 - 2)).Nodup := by
    simp only [Nat.reduceSub, List.take_succ_cons, List.take_zero, List.cons_append,
      List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
      ⟨by omega, by omega⟩, by omega⟩
  have hgate_wf := mcxDirty_wellFormed_and_tof (W := W) (cs := [o, o + 1, root]) (t := o + 2)
    (anc := [o + 3]) (by simp) (by simp) hnd
    (fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> omega)
    ho2_lt (fun a ha => by have := List.mem_singleton.mp ha; subst this; omega)
  have hgate_cl : GateCode.IsClassical W (gate.map HTOFGate.toGateCode) := by
    intro g hg; obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hg
    obtain ⟨hwf, c₁, c₂, tgt, rfl⟩ := hgate_wf h hh; exact ⟨rfl, hwf.toGateCode_wellFormed⟩
  have hbody_cl : GateCode.IsClassical W (body.map HTOFGate.toGateCode) := by
    intro g hg; obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hg
    obtain ⟨hwf, c₁, c₂, tgt, rfl⟩ := cnfToggleFlat_wf hanc_ge hW h hh
    exact ⟨rfl, hwf.toGateCode_wellFormed⟩
  set inner := gate ++ body ++ gate ++ body
  have hinner_cl : GateCode.IsClassical W (inner.map HTOFGate.toGateCode) := by
    intro g hg; simp only [inner, List.map_append, List.mem_append] at hg
    rcases hg with ((hg | hg) | hg) | hg
    · exact hgate_cl g hg
    · exact hbody_cl g hg
    · exact hgate_cl g hg
    · exact hbody_cl g hg
  have hgate_run (Z : Fin W → Bool) (q : ℕ) :
      readBit (GateCode.classicalRun (gate.map HTOFGate.toGateCode) Z) q =
        if q = o + 2 then readBit Z (o + 2) ^^ (readBit Z o && readBit Z (o + 1) && readBit Z root)
        else readBit Z q := by
    have h := readBit_classicalRun_mcxDirty (W := W) (cs := [o, o + 1, root]) (t := o + 2)
      (anc := [o + 3]) (by simp) (by simp) hnd
      (fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> omega)
      ho2_lt (fun a ha => by have := List.mem_singleton.mp ha; subst this; omega) Z q
    simpa [gate, Bool.and_assoc] using h
  have hbody_run (Z : Fin W → Bool) (q : ℕ) :
      readBit (GateCode.classicalRun (body.map HTOFGate.toGateCode) Z) q =
        if q = root then readBit Z root ^^ cnfToggleVal φ o Z else readBit Z q :=
    readBit_classicalRun_cnfToggleFlat hanc_ge hW Z q
  let f : (Fin W → Bool) → Bool := fun Z =>
    readBit Z o && readBit Z (o + 1) && φ.eval (fun v => readBit Z (o + 6 + φ.vars.idxOf v))
  have hf_indep (Z : Fin W → Bool) (b : Bool) :
      f (Function.update Z ⟨o + 2, ho2_lt⟩ b) = f Z := by
    have hagree : ∀ q, q ≠ o + 2 →
        readBit (Function.update Z ⟨o + 2, ho2_lt⟩ b) q = readBit Z q := fun q hne => by
      by_cases hlt : q < W
      · simp [readBit, hlt, Function.update_of_ne (show (⟨q, hlt⟩ : Fin W) ≠ ⟨o + 2, ho2_lt⟩
          from fun h => hne (congrArg Fin.val h))]
      · simp [readBit, hlt]
    simp only [f, hagree o (by omega), hagree (o + 1) (by omega)]
    congr 1; exact CNF.eval_congr fun v _ => hagree (o + 6 + φ.vars.idxOf v) (by omega)
  have htoggle_indep (Z₁ Z₂ : Fin W → Bool)
      (h0 : readBit Z₁ o = readBit Z₂ o) (h1 : readBit Z₁ (o + 1) = readBit Z₂ (o + 1))
      (hx : ∀ j < φ.vars.length, readBit Z₁ (o + 6 + j) = readBit Z₂ (o + 6 + j)) :
      cnfToggleVal φ o Z₁ = cnfToggleVal φ o Z₂ := by
    unfold cnfToggleVal
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    refine forall₂_congr fun i _ => ?_
    by_cases hlt : i < φ.length
    · simp only [hlt, ↓reduceIte]
      have hmem : φ.getD i [] ∈ φ := by
        rw [list_getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
      rw [clauseToggleVal_def, clauseToggleVal_def]
      by_cases htaut : isTautClause (φ.getD i []) = true
      · simp only [htaut, ↓reduceIte, h0, h1]
      · have hnt : isTautClause (φ.getD i []) = false := Bool.eq_false_iff.mpr htaut
        simp only [hnt, Bool.false_eq_true, ↓reduceIte]
        set dc := dedupClause (φ.getD i [])
        by_cases h0len : dc.length = 0
        · simp only [h0len, ↓reduceIte]
        · by_cases h1len : dc.length = 1
          · simp only [h1len, ↓reduceIte]
            have hl0_mem : dc.getD 0 (0, false) ∈ φ.getD i [] := by
              have hget : dc.getD 0 (0, false) ∈ dc := by
                rw [list_getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
              exact dedupClause_subset hget
            have hv : φ.vars.idxOf (dc.getD 0 (0, false)).1 < φ.vars.length :=
              List.idxOf_lt_length_iff.mpr (CNF.mem_vars.mpr ⟨φ.getD i [], hmem, _, hl0_mem⟩)
            simp only [h0, h1, hx _ hv]
          · simp only [h0len, h1len, ↓reduceIte, h0, h1]
            by_cases htop : (readBit Z₂ o && readBit Z₂ (o + 1)) = true
            · simp only [htop, ↓reduceIte]
              have hce : Clause.eval (fun v => readBit Z₁ (o + 6 + φ.vars.idxOf v)) (φ.getD i []) =
                  Clause.eval (fun v => readBit Z₂ (o + 6 + φ.vars.idxOf v)) (φ.getD i []) := by
                rw [Bool.eq_iff_iff]
                simp only [Clause.eval, List.any_eq_true, Literal.eval]
                constructor <;> rintro ⟨l, hl, hle⟩ <;> refine ⟨l, hl, ?_⟩
                · have hv : φ.vars.idxOf l.1 < φ.vars.length :=
                    List.idxOf_lt_length_iff.mpr (CNF.mem_vars.mpr ⟨φ.getD i [], hmem, l.2, hl⟩)
                  rwa [← hx _ hv]
                · have hv : φ.vars.idxOf l.1 < φ.vars.length :=
                    List.idxOf_lt_length_iff.mpr (CNF.mem_vars.mpr ⟨φ.getD i [], hmem, l.2, hl⟩)
                  rwa [hx _ hv]
              rw [hce]
            · simp only [htop, Bool.false_eq_true, ↓reduceIte]
              rw [List.all_eq_true, List.all_eq_true]
              constructor <;> intro hall w hw <;> obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hw
              · have hv : φ.vars.idxOf l.1 < φ.vars.length :=
                  List.idxOf_lt_length_iff.mpr
                    (CNF.mem_vars.mpr ⟨φ.getD i [], hmem, l.2, dedupClause_subset hl⟩)
                rw [← hx _ hv]; exact hall _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
              · have hv : φ.vars.idxOf l.1 < φ.vars.length :=
                  List.idxOf_lt_length_iff.mpr
                    (CNF.mem_vars.mpr ⟨φ.getD i [], hmem, l.2, dedupClause_subset hl⟩)
                rw [hx _ hv]; exact hall _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
    · simp only [hlt, ↓reduceIte, h0, h1]
  have hinner_run (Z : Fin W → Bool) (q : ℕ) :
      readBit (GateCode.classicalRun (inner.map HTOFGate.toGateCode) Z) q =
        if q = o + 2 then readBit Z (o + 2) ^^ f Z else readBit Z q := by
    simp only [inner, List.map_append, GateCode.classicalRun_append]
    set Z1 := GateCode.classicalRun (gate.map HTOFGate.toGateCode) Z
    set Z2 := GateCode.classicalRun (body.map HTOFGate.toGateCode) Z1
    set Z3 := GateCode.classicalRun (gate.map HTOFGate.toGateCode) Z2
    have hne_o2_rt : o + 2 ≠ root := by omega
    have hZ1_ag (p : ℕ) (hp : p ≠ o + 2) : readBit Z1 p = readBit Z p := by
      rw [show Z1 = GateCode.classicalRun (gate.map HTOFGate.toGateCode) Z from rfl, hgate_run]
      simp [hp]
    have hZ2_ag (p : ℕ) (hp : p ≠ o + 2) (hpr : p ≠ root) : readBit Z2 p = readBit Z p := by
      rw [show Z2 = GateCode.classicalRun (body.map HTOFGate.toGateCode) Z1 from rfl, hbody_run]
      simp [hpr, hZ1_ag p hp]
    have hZ3_ag (p : ℕ) (hp : p ≠ o + 2) (hpr : p ≠ root) : readBit Z3 p = readBit Z p := by
      rw [show Z3 = GateCode.classicalRun (gate.map HTOFGate.toGateCode) Z2 from rfl, hgate_run]
      simp [hp, hZ2_ag p hp hpr]
    have hP1 : cnfToggleVal φ o Z1 = cnfToggleVal φ o Z :=
      htoggle_indep Z1 Z (hZ1_ag o (by omega)) (hZ1_ag (o + 1) (by omega))
        (fun j _ => hZ1_ag (o + 6 + j) (by omega))
    have hP3 : cnfToggleVal φ o Z3 = cnfToggleVal φ o Z :=
      htoggle_indep Z3 Z (hZ3_ag o (by omega) (by omega)) (hZ3_ag (o + 1) (by omega) (by omega))
        (fun j hj => hZ3_ag (o + 6 + j) (by omega) (by omega))
    have htoggle : (readBit Z o && readBit Z (o + 1) && cnfToggleVal φ o Z) = f Z := by
      by_cases htop : readBit Z o = true ∧ readBit Z (o + 1) = true
      · simp [f, htop.1, htop.2, cnfToggleVal_of_top htop.1 htop.2]
      · have hf0 : (readBit Z o && readBit Z (o + 1)) = false := by
          cases h0 : readBit Z o <;> cases h1 : readBit Z (o + 1) <;> simp_all
        simp [f, hf0]
    by_cases hq1 : q = o + 2
    · subst hq1
      simp only [hbody_run, hne_o2_rt, ↓reduceIte]
      simp only [Z3, hgate_run, ↓reduceIte, hZ2_ag o (by omega) (by omega),
        hZ2_ag (o + 1) (by omega) (by omega)]
      simp only [Z2, hbody_run, hne_o2_rt, ↓reduceIte, hP1]
      simp only [Z1, hgate_run, hne_o2_rt.symm, ↓reduceIte]
      rw [← htoggle]
      cases readBit Z (o + 2) <;> cases readBit Z o <;> cases readBit Z (o + 1) <;>
        cases readBit Z root <;> cases cnfToggleVal φ o Z <;> rfl
    · by_cases hq2 : q = root
      · subst hq2
        simp only [hbody_run, hne_o2_rt.symm, ↓reduceIte, hP3]
        simp only [Z3, hgate_run, hne_o2_rt.symm, ↓reduceIte]
        simp only [Z2, hbody_run, ↓reduceIte, hP1]
        simp only [Z1, hgate_run, hne_o2_rt.symm, ↓reduceIte, Bool.xor_assoc, Bool.xor_self,
          Bool.xor_false]
      · simp only [hbody_run, hq1, hq2, ↓reduceIte]
        simp only [Z3, hgate_run, hq1, ↓reduceIte]
        simp only [Z2, hbody_run, hq2, ↓reduceIte]
        simp only [Z1, hgate_run, hq1, ↓reduceIte]
  have hcode : (cnfPhaseOracle φ o ancStart).map HTOFGate.toGateCode =
      [(true, o + 2, [])] ++ inner.map HTOFGate.toGateCode ++ [(true, o + 2, [])] := by
    simp [cnfPhaseOracle, inner, body, gate, root, HTOFGate.toGateCode_h, List.append_assoc]
  rw [hcode, eval_hadamard_conj_toggle ho2_lt hinner_cl f hf_indep hinner_run ψ Y]
  have hY2 : readBit Y (o + 2) = Y ⟨o + 2, ho2_lt⟩ := by simp [readBit, ho2_lt]
  rw [hY2]
  have hb_eq : (Y ⟨o + 2, ho2_lt⟩ && f Y) =
      (readBit Y o && readBit Y (o + 1) && Y ⟨o + 2, ho2_lt⟩ &&
        φ.eval (fun v => readBit Y (o + 6 + φ.vars.idxOf v))) := by
    dsimp only [f]
    cases Y ⟨o + 2, ho2_lt⟩ <;> cases readBit Y o <;> cases readBit Y (o + 1) <;>
      cases φ.eval (fun v => readBit Y (o + 6 + φ.vars.idxOf v)) <;> rfl
  rw [hb_eq]

private theorem anc4_props {W o ancStart : ℕ} (ho : o + 6 ≤ ancStart) (hW : ancStart + 4 ≤ W) :
    (([ancStart, ancStart + 1, ancStart + 2, ancStart + 3].take 4).Nodup) ∧
      ∀ a ∈ [ancStart, ancStart + 1, ancStart + 2, ancStart + 3].take 4, o + 6 ≤ a ∧ a < W := by
  refine ⟨by
    simp only [List.take_succ_cons, List.take_zero, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩, fun a ha => by
    simp only [List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil,
      or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> omega⟩

theorem extendedPhaseOracle_wellFormed {W o ancStart : ℕ} {φ : CNF ℕ}
    (hanc_ge : o + 6 + φ.vars.length ≤ ancStart)
    (hW : ancStart + oracleAncWidth φ ≤ W) :
    ∀ g ∈ extendedPhaseOracle φ o ancStart, g.WellFormed W := by
  have haw_eq : oracleAncWidth φ = φ.vars.length + 2 * pow2Unary φ.length + 4 := rfl
  have h4 := anc4_props (W := W) (o := o) (ancStart := ancStart) (by omega) (by omega)
  have hbal_wf := balPolyPhaseOracle_wellFormed (W := W) (o := o)
    (anc := [ancStart, ancStart + 1, ancStart + 2, ancStart + 3]) (by omega) (by simp) h4.1 h4.2
  have hcnf_wf := cnfPhaseOracle_wellFormed hanc_ge hW
  intro g hg
  rw [extendedPhaseOracle, List.mem_append] at hg
  rcases hg with hg | hg
  · exact hbal_wf g hg
  · exact hcnf_wf g hg

/-- Exact diagonal phase evaluation of `extendedPhaseOracle` on ALL `2^W` basis states. -/
theorem eval_extendedPhaseOracle {W o ancStart : ℕ} {φ : CNF ℕ}
    (hanc_ge : o + 6 + φ.vars.length ≤ ancStart)
    (hW : ancStart + oracleAncWidth φ ≤ W) (ψ : Qubits W) (Y : Fin W → Bool) :
    (Circuit.eval (Circuit.ofCodes W ((extendedPhaseOracle φ o ancStart).map HTOFGate.toGateCode))
        ψ).ofLp Y =
      ((signVal (extPred φ (fun i : Fin (6 + φ.vars.length) => readBit Y (o + i.1))) : ℝ) : ℂ) *
        ψ.ofLp Y := by
  have haw_eq : oracleAncWidth φ = φ.vars.length + 2 * pow2Unary φ.length + 4 := rfl
  have h4 := anc4_props (W := W) (o := o) (ancStart := ancStart) (by omega) (by omega)
  rw [extendedPhaseOracle, List.map_append, Circuit.ofCodes_append, Circuit.eval_append,
    eval_cnfPhaseOracle hanc_ge hW, eval_balPolyPhaseOracle (by omega) (by simp) h4.1 h4.2]
  rw [← mul_assoc]
  congr 1
  rw [extPred_def]
  have hcnf_eq :
      cnfPred φ (fun i : Fin φ.vars.length => readBit Y (o + (6 + i.1))) =
        φ.eval (fun v => readBit Y (o + 6 + φ.vars.idxOf v)) := by
    rw [cnfPred_def]
    refine CNF.eval_congr fun v hv => ?_
    have hlt : φ.vars.idxOf v < φ.vars.length := List.idxOf_lt_length_iff.mpr hv
    simp [hlt, Nat.add_assoc]
  rw [hcnf_eq]
  simp only [add_zero]
  cases balPoly (fun i : Fin 6 => readBit Y (o + i.1)) <;>
    cases readBit Y o <;> cases readBit Y (o + 1) <;> cases readBit Y (o + 2) <;>
    cases φ.eval (fun v => readBit Y (o + 6 + φ.vars.idxOf v)) <;>
    simp [signVal]

/-! ### Section 2: Full `{H, TOF}` Reduction Circuit (`reductionCircuitHTOF`) -/

/-- Extended variable count `n = 6 + φ.vars.length`. -/
abbrev nExt (φ : CNF ℕ) : ℕ := 6 + φ.vars.length

/-- Number of active qubits `(n + 3) + (n + 4)` matching `repairedSemanticCircuit (extPred φ)`. -/
abbrev reductionActiveWidth (φ : CNF ℕ) : ℕ :=
  (nExt φ + 3) + (nExt φ + 4)

/-- Total register width of `reductionCircuitHTOF φ` (active qubits + dirty ancillas). -/
abbrev reductionWidth (φ : CNF ℕ) : ℕ :=
  reductionActiveWidth φ + oracleAncWidth φ

/-- Layer of `k` Hadamard gates on consecutive qubits `o, …, o + k - 1`. -/
@[expose] def hadamardBlockHTOF (o k : ℕ) : List HTOFGate :=
  (List.range k).map fun j => HTOFGate.h (o + j)

/-- Pure `{H, TOF}` Deutsch–Jozsa operator `DJ_{extPred φ}` on qubits `o .. o + nExt φ - 1`. -/
@[expose] def djHTOF (φ : CNF ℕ) (o ancStart : ℕ) : List HTOFGate :=
  hadamardBlockHTOF o (nExt φ) ++ extendedPhaseOracle φ o ancStart ++ hadamardBlockHTOF o (nExt φ)

/-- Pure `{H, TOF}` Deutsch–Jozsa gadget `Q(G, extPred φ)`. -/
@[expose] def djGadgetHTOF (φ : CNF ℕ) (o ancStart : ℕ) (mcG : List HTOFGate) : List HTOFGate :=
  djHTOF φ o ancStart ++ mcG ++ djHTOF φ o ancStart

/-- Pure `{H, TOF}` commutator gadget `R(G, K, extPred φ)`.
Gate list order is `mcK ++ Q ++ mcK ++ Q` so `Circuit.matrix` equals `Q · M_K · Q · M_K`. -/
@[expose] def commutatorHTOF (φ : CNF ℕ) (o ancStart : ℕ) (mcG mcK : List HTOFGate) :
    List HTOFGate :=
  mcK ++ djGadgetHTOF φ o ancStart mcG ++ mcK ++ djGadgetHTOF φ o ancStart mcG

/-- Dirty-ancilla pool of length `nExt φ` starting at `reductionActiveWidth φ`. -/
@[expose] def blockMcxAnc (φ : CNF ℕ) : List ℕ :=
  (List.range (nExt φ)).map (reductionActiveWidth φ + ·)

/-- Superposition commutator block `R(G_sup, K_sup, extPred φ)` on qubits `0 .. nExt φ + 2`. -/
@[expose] def supBlockHTOF (φ : CNF ℕ) : List HTOFGate :=
  let n := nExt φ
  let anc := blockMcxAnc φ
  let ctrls := List.range n
  let mcG := [HTOFGate.h n] ++ mcxDirty (ctrls ++ [n]) (n + 1) anc ++ [HTOFGate.h n]
  let mcK := mcxDirty (ctrls ++ [n + 1]) (n + 2) anc
  commutatorHTOF φ 0 (reductionActiveWidth φ) mcG mcK

/-- Non-affine commutator block `R(G_na, K_na, extPred φ)` on qubits `n + 3 .. 2n + 6`. -/
@[expose] def naBlockHTOF (φ : CNF ℕ) : List HTOFGate :=
  let n := nExt φ
  let o := n + 3
  let anc := blockMcxAnc φ
  let ctrls := (List.range n).map (o + ·)
  let mcG := mcxDirty (ctrls ++ [o + n, o + n + 1]) (o + n + 2) anc
  let mcK := mcxDirty (ctrls ++ [o + n + 2]) (o + n + 3) anc
  commutatorHTOF φ o (reductionActiveWidth φ) mcG mcK

/-- Complete pure `{H, TOF}` reduction circuit compiling `φ : CNF ℕ` in polynomial time. -/
@[expose] def reductionCircuitHTOF (φ : CNF ℕ) : HTOFCircuit :=
  ⟨reductionWidth φ, supBlockHTOF φ ++ naBlockHTOF φ⟩

theorem nExt_le_oracleAncWidth (φ : CNF ℕ) : nExt φ ≤ oracleAncWidth φ := by
  have hp2 : 1 ≤ pow2Unary φ.length := by
    rw [pow2Unary_eq]; exact Nat.one_le_pow _ _ (by norm_num)
  unfold nExt oracleAncWidth; omega

private theorem mcxDirty_block_wf {W : ℕ} {cs anc : List ℕ} {t : ℕ}
    (hcs2 : 2 ≤ cs.length) (hanc : cs.length - 2 ≤ anc.length)
    (hcs_nd : cs.Nodup) (hanc_nd : anc.Nodup)
    (hcs_lt : ∀ c ∈ cs, c < t) (ht_lt : t < W)
    (hanc_range : ∀ a ∈ anc, t < a ∧ a < W) :
    ∀ g ∈ mcxDirty cs t anc, g.WellFormed W := by
  have hnd : (cs ++ [t] ++ anc.take (cs.length - 2)).Nodup := by
    have h1 : (cs ++ [t]).Nodup :=
      List.nodup_append.mpr ⟨hcs_nd, List.nodup_singleton _, fun c hc b hb => by
        obtain rfl := List.mem_singleton.mp hb; have := hcs_lt c hc; omega⟩
    refine List.nodup_append.mpr ⟨h1, hanc_nd.sublist (List.take_sublist _ _), fun a ha b hb => ?_⟩
    have hb' := hanc_range b (List.mem_of_mem_take hb)
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · have := hcs_lt a ha; omega
    · omega
  intro g hg
  exact (mcxDirty_wellFormed_and_tof hcs2 hanc hnd
    (fun c hc => by have := hcs_lt c hc; omega) ht_lt
    (fun a ha => (hanc_range a (List.mem_of_mem_take ha)).2) g hg).1

theorem reductionCircuitHTOF_wellFormed (φ : CNF ℕ) : (reductionCircuitHTOF φ).WellFormed := by
  set W := reductionWidth φ
  set n := nExt φ
  set A := reductionActiveWidth φ
  have hW_eq : W = A + oracleAncWidth φ := rfl
  have hA_eq : A = (n + 3) + (n + 4) := rfl
  have hn_eq : n = 6 + φ.vars.length := rfl
  have hanc_le : n ≤ oracleAncWidth φ := nExt_le_oracleAncWidth φ
  have hanc_nd : (blockMcxAnc φ).Nodup := List.nodup_range.map (fun _ _ h => by omega)
  have hanc_len : (blockMcxAnc φ).length = n := by simp [blockMcxAnc, n]
  have hanc_rng : ∀ a ∈ blockMcxAnc φ, A ≤ a ∧ a < W := fun a ha => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    rw [List.mem_range] at hj
    change A ≤ A + j ∧ A + j < W
    omega
  have hdj_wf (o : ℕ) (ho : o + n ≤ A) :
      ∀ g ∈ djHTOF φ o A, g.WellFormed W := by
    intro g hg
    simp only [djHTOF, List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      rw [List.mem_range] at hj
      change o + j < W; omega
    · exact extendedPhaseOracle_wellFormed (by omega) (by omega) g hg
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      rw [List.mem_range] at hj
      change o + j < W; omega
  have hsupG : ∀ g ∈ ([HTOFGate.h n] ++ mcxDirty (List.range n ++ [n]) (n + 1) (blockMcxAnc φ) ++
      [HTOFGate.h n]), g.WellFormed W := by
    intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with (rfl | hg) | rfl
    · change n < W; omega
    · refine mcxDirty_block_wf (by simp; omega) (by simp [hanc_len])
        (List.nodup_append.mpr ⟨List.nodup_range, List.nodup_singleton _, fun c hc b hb => by
          rw [List.mem_range] at hc; obtain rfl := List.mem_singleton.mp hb; omega⟩)
        hanc_nd
        (fun c hc => by
          simp only [List.mem_append, List.mem_range, List.mem_singleton] at hc
          rcases hc with hc | rfl <;> omega)
        (by omega)
        (fun a ha => by have := hanc_rng a ha; omega) g hg
    · change n < W; omega
  have hsupK : ∀ g ∈ mcxDirty (List.range n ++ [n + 1]) (n + 2) (blockMcxAnc φ),
      g.WellFormed W :=
    mcxDirty_block_wf (by simp; omega) (by simp [hanc_len])
      (List.nodup_append.mpr ⟨List.nodup_range, List.nodup_singleton _, fun c hc b hb => by
        rw [List.mem_range] at hc; obtain rfl := List.mem_singleton.mp hb; omega⟩)
      hanc_nd
      (fun c hc => by
        simp only [List.mem_append, List.mem_range, List.mem_singleton] at hc
        rcases hc with hc | rfl <;> omega)
      (by omega)
      (fun a ha => by have := hanc_rng a ha; omega)
  set o2 := n + 3
  have ho2_eq : o2 = n + 3 := rfl
  have hnaG : ∀ g ∈ mcxDirty ((List.range n).map (o2 + ·) ++ [o2 + n, o2 + n + 1])
      (o2 + n + 2) (blockMcxAnc φ), g.WellFormed W :=
    mcxDirty_block_wf (by simp) (by simp [hanc_len])
      (List.nodup_append.mpr ⟨List.nodup_range.map (fun _ _ h => by omega),
        by simp,
        fun c hc b hb => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hj
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl <;> omega⟩)
      hanc_nd
      (fun c hc => by
        simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false] at hc
        rcases hc with ⟨j, hj, rfl⟩ | rfl | rfl <;> omega)
      (by omega)
      (fun a ha => by have := hanc_rng a ha; omega)
  have hnaK : ∀ g ∈ mcxDirty ((List.range n).map (o2 + ·) ++ [o2 + n + 2])
      (o2 + n + 3) (blockMcxAnc φ), g.WellFormed W :=
    mcxDirty_block_wf (by simp; omega) (by simp [hanc_len])
      (List.nodup_append.mpr ⟨List.nodup_range.map (fun _ _ h => by omega),
        List.nodup_singleton _, fun c hc b hb => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hj
          obtain rfl := List.mem_singleton.mp hb; omega⟩)
      hanc_nd
      (fun c hc => by
        simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hc
        rcases hc with ⟨j, hj, rfl⟩ | rfl <;> omega)
      (by omega)
      (fun a ha => by have := hanc_rng a ha; omega)
  intro g hg
  simp only [reductionCircuitHTOF, supBlockHTOF, naBlockHTOF, commutatorHTOF, djGadgetHTOF,
    List.mem_append] at hg
  rcases hg with (((hg | ((hg | hg) | hg)) | hg) | ((hg | hg) | hg)) |
      (((hg | ((hg | hg) | hg)) | hg) | ((hg | hg) | hg))
  · exact hsupK g hg
  · exact hdj_wf 0 (by omega) g hg
  · exact hsupG g (by simpa [List.mem_append, or_assoc] using hg)
  · exact hdj_wf 0 (by omega) g hg
  · exact hsupK g hg
  · exact hdj_wf 0 (by omega) g hg
  · exact hsupG g (by simpa [List.mem_append, or_assoc] using hg)
  · exact hdj_wf 0 (by omega) g hg
  · exact hnaK g hg
  · exact hdj_wf o2 (by omega) g hg
  · exact hnaG g hg
  · exact hdj_wf o2 (by omega) g hg
  · exact hnaK g hg
  · exact hdj_wf o2 (by omega) g hg
  · exact hnaG g hg
  · exact hdj_wf o2 (by omega) g hg

/-! ### Section 3: Exact Matrix Equivalence & Promise Separation -/

/-- Composition of `place` along embedded wire maps: `place g (place f U) = place (f.trans g) U`. -/
theorem place_trans {k m n : ℕ} (f : Fin k ↪ Fin m) (g : Fin m ↪ Fin n) (U : Gate k) :
    place g (place f U) = place (f.trans g) U := by
  apply Subtype.ext; ext y x
  simp only [place_apply]
  by_cases hg : ∀ j : Fin n, (¬ ∃ i : Fin m, g i = j) → y j = x j
  · rw [ite_eq_left hg]
    by_cases hf : ∀ i : Fin m, (¬ ∃ a : Fin k, f a = i) → (y ∘ g) i = (x ∘ g) i
    · have hfg : ∀ j : Fin n, (¬ ∃ a : Fin k, (f.trans g) a = j) → y j = x j := fun j hj => by
        by_cases hmem : ∃ i : Fin m, g i = j
        · obtain ⟨i, rfl⟩ := hmem
          exact hf i fun ⟨a, ha⟩ => hj ⟨a, congrArg g ha⟩
        · exact hg j hmem
      rw [ite_eq_left hf, ite_eq_left hfg]; rfl
    · have hfg : ¬ ∀ j : Fin n, (¬ ∃ a : Fin k, (f.trans g) a = j) → y j = x j := by
        intro h; apply hf; intro i hi
        exact h (g i) fun ⟨a, ha⟩ => hi ⟨a, g.injective ha⟩
      rw [ite_eq_right hf, ite_eq_right hfg]
  · have hfg : ¬ ∀ j : Fin n, (¬ ∃ a : Fin k, (f.trans g) a = j) → y j = x j := by
      intro h; apply hg; intro j hj
      exact h j fun ⟨a, ha⟩ => hj ⟨f a, ha⟩
    rw [ite_eq_right hg, ite_eq_right hfg]

/-- Contiguous wire embedding `Fin k ↪ Fin W` mapping `i ↦ o + i`. -/
@[expose] def offsetEmb {W : ℕ} (o k : ℕ) (h : o + k ≤ W) : Fin k ↪ Fin W :=
  ⟨fun i => ⟨o + i.1, by omega⟩, fun a b hab => Fin.ext (by
    have := congrArg Fin.val hab; dsimp at this; omega)⟩

private theorem offsetEmb_val {W o k : ℕ} (h : o + k ≤ W) (i : Fin k) :
    (offsetEmb o k h i).1 = o + i.1 := rfl

/-- Embedding of the active qubits `Fin (reductionActiveWidth φ)` into `Fin (reductionWidth φ)`. -/
@[expose] def activeBlockEmb (φ : CNF ℕ) :
    Fin (reductionActiveWidth φ) ↪ Fin (reductionWidth φ) :=
  leftEmb (reductionActiveWidth φ) (oracleAncWidth φ)

private theorem matrix_ofCodes_eq_of_eval_ket {W : ℕ} {gs : List GateCode} {U : Gate W}
    (h : ∀ x y : Fin W → Bool,
      (Circuit.eval (Circuit.ofCodes W gs) (ket x)).ofLp y = (U : Matrix _ _ ℂ) y x) :
    (Circuit.ofCodes W gs).matrix = U := by
  apply Subtype.ext; ext y x; rw [← Circuit.eval_ket_apply, h x y]

private theorem matrix_ofCodes_hadamard {W t : ℕ} (h : t + 1 ≤ W) :
    (Circuit.ofCodes W [(true, t, [])]).matrix = place (offsetEmb t 1 h) Gate.hadamard := by
  have ht : t < W := by omega
  obtain ⟨g, hg⟩ : ∃ g, GateCode.toPlacedGate? W (true, t, []) = some g :=
    Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr ⟨ht, rfl⟩)
  refine matrix_ofCodes_eq_of_eval_ket fun x y => ?_
  have hev : Circuit.eval (Circuit.ofCodes W [(true, t, [])]) (ket x) = g.eval (ket x) := by
    simp [Circuit.ofCodes, hg, Circuit.eval, PlacedGate.eval]
  rw [hev, GateCode.eval_toPlacedGate_hadamard_ket hg ht]
  simp only [Fintype.sum_bool, place_apply, Gate.hadamard_apply, Function.comp_apply,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, one_mul]
  let qt : Fin W := ⟨t, ht⟩
  have hqt : offsetEmb t 1 h 0 = qt := Fin.ext (by simp [offsetEmb_val, qt])
  have hout : (∀ j : Fin W, (¬ ∃ i : Fin 1, offsetEmb t 1 h i = j) → y j = x j) ↔
      (∀ j : Fin W, j ≠ qt → y j = x j) :=
    ⟨fun h1 j hj => h1 j fun ⟨i, hi⟩ => hj (by fin_cases i; exact hi.symm.trans hqt),
     fun h1 j hj => h1 j fun hEq => hj ⟨0, hqt.trans hEq.symm⟩⟩
  rw [if_congr hout rfl rfl]
  simp only [hqt, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ket_apply]
  by_cases h1 : ∀ j : Fin W, j ≠ qt → y j = x j
  · rw [ite_eq_left h1]
    have hyb (b : Bool) : (y = Function.update x qt b) ↔ y qt = b :=
      ⟨fun hEq => by rw [hEq, Function.update_self], fun hb => funext fun j => by
        by_cases hj : j = qt
        · subst hj; simpa [Function.update_self] using hb
        · rw [Function.update_of_ne hj]; exact h1 j hj⟩
    rw [if_congr (hyb false) rfl rfl, if_congr (hyb true) rfl rfl]
    cases y qt <;> cases x qt <;> simp
  · have hne0 : y ≠ Function.update x qt false := fun hEq =>
      h1 fun j hj => by rw [hEq, Function.update_of_ne hj]
    have hne1 : y ≠ Function.update x qt true := fun hEq =>
      h1 fun j hj => by rw [hEq, Function.update_of_ne hj]
    rw [ite_eq_right h1, ite_eq_right hne0, ite_eq_right hne1]; simp

/-- Exact matrix of `hadamardBlockHTOF o k` equals `place (offsetEmb o k h) (hadamardNGate k)`. -/
theorem matrix_hadamardBlockHTOF {W o k : ℕ} (h : o + k ≤ W) :
    (Circuit.ofCodes W ((hadamardBlockHTOF o k).map HTOFGate.toGateCode)).matrix =
      place (offsetEmb o k h) (hadamardNGate k) := by
  induction k with
  | zero =>
    apply Subtype.ext; ext y x
    simp only [hadamardBlockHTOF, List.range_zero, List.map_nil, Circuit.ofCodes,
      List.filterMap_nil, Circuit.matrix_nil, OneMemClass.coe_one, Matrix.one_apply,
      place_apply, hadamardNGate_apply, pow_zero, Real.sqrt_one, inv_one, Complex.ofReal_one,
      one_mul]
    have hdot : (y ∘ offsetEmb o 0 h) ⬝ᵥ (x ∘ offsetEmb o 0 h) = false := rfl
    have hall : (∀ j : Fin W, (¬ ∃ i : Fin 0, offsetEmb o 0 h i = j) → y j = x j) ↔ y = x :=
      ⟨fun h' => funext fun j => h' j fun ⟨i, _⟩ => Fin.elim0 i, fun h' j _ => by rw [h']⟩
    rw [if_congr hall rfl rfl]
    simp only [hdot, signVal, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_one]
  | succ k ih =>
    have hk : o + k ≤ W := by omega
    have hlt : o + k < W := by omega
    have hstep : (hadamardBlockHTOF o (k + 1)).map HTOFGate.toGateCode =
        (hadamardBlockHTOF o k).map HTOFGate.toGateCode ++ [(true, o + k, [])] := by
      simp [hadamardBlockHTOF, List.range_succ, HTOFGate.toGateCode_h]
    rw [hstep, Circuit.ofCodes_append, Circuit.matrix_append, ih hk,
      matrix_ofCodes_hadamard (by omega)]
    apply Subtype.ext; ext y x
    simp only [Submonoid.coe_mul, Matrix.mul_apply, place_apply]
    let qk : Fin W := ⟨o + k, hlt⟩
    let z₀ : Fin W → Bool := Function.update y qk (x qk)
    have hterm_zero : ∀ z : Fin W → Bool, z ≠ z₀ →
        (if ∀ j : Fin W, (¬ ∃ i : Fin 1, offsetEmb (o + k) 1 (by omega) i = j) → y j = z j
         then (Gate.hadamard : Matrix _ _ ℂ) (y ∘ offsetEmb (o + k) 1 (by omega))
            (z ∘ offsetEmb (o + k) 1 (by omega)) else 0) *
        (if ∀ j : Fin W, (¬ ∃ i : Fin k, offsetEmb o k hk i = j) → z j = x j
         then (hadamardNGate k : Matrix _ _ ℂ) (z ∘ offsetEmb o k hk)
            (x ∘ offsetEmb o k hk) else 0) = 0 := by
      intro z hz
      by_cases h1 : ∀ j : Fin W, (¬ ∃ i : Fin 1, offsetEmb (o + k) 1 (by omega) i = j) →
          y j = z j
      · by_cases h2 : ∀ j : Fin W, (¬ ∃ i : Fin k, offsetEmb o k hk i = j) → z j = x j
        · exfalso; apply hz; funext j
          by_cases hj : j = qk
          · subst hj
            have hnot : ¬ ∃ i : Fin k, offsetEmb o k hk i = qk := fun ⟨i, hi⟩ => by
              have hval := congrArg Fin.val hi; rw [offsetEmb_val] at hval
              change o + i.1 = o + k at hval; omega
            simp [z₀, h2 qk hnot]
          · have hnot : ¬ ∃ i : Fin 1, offsetEmb (o + k) 1 (by omega) i = j := fun ⟨i, hi⟩ => by
              fin_cases i
              exact hj (hi.symm.trans (Fin.ext (by rw [offsetEmb_val]; rfl)))
            simp [z₀, Function.update_of_ne hj, (h1 j hnot).symm]
        · rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    rw [Finset.sum_eq_single z₀ (fun z _ hz => hterm_zero z hz) (by simp)]
    have h1_z0 : ∀ j : Fin W, (¬ ∃ i : Fin 1, offsetEmb (o + k) 1 (by omega) i = j) →
        y j = z₀ j := fun j hj => by
      have hne : j ≠ qk := fun hEq =>
        hj ⟨0, Fin.ext (by rw [offsetEmb_val, hEq]; rfl)⟩
      simp [z₀, Function.update_of_ne hne]
    have h2_iff : (∀ j : Fin W, (¬ ∃ i : Fin k, offsetEmb o k hk i = j) → z₀ j = x j) ↔
        (∀ j : Fin W, (¬ ∃ i : Fin (k + 1), offsetEmb o (k + 1) h i = j) → y j = x j) := by
      constructor
      · intro h' j hj
        have hne_qk : j ≠ qk :=
          fun hEq => hj ⟨⟨k, by omega⟩, Fin.ext (by rw [offsetEmb_val, hEq])⟩
        have hnot_k : ¬ ∃ i : Fin k, offsetEmb o k hk i = j := fun ⟨i, hi⟩ =>
          hj ⟨Fin.castSucc i, Fin.ext (by
            have hval := congrArg Fin.val hi; rw [offsetEmb_val] at hval ⊢; exact hval)⟩
        simpa [z₀, Function.update_of_ne hne_qk] using h' j hnot_k
      · intro h' j hj
        by_cases hjqk : j = qk
        · subst hjqk; simp [z₀]
        · have hnot : ¬ ∃ i : Fin (k + 1), offsetEmb o (k + 1) h i = j := fun ⟨i, hi⟩ => by
            by_cases hik : i.1 < k
            · exact hj ⟨⟨i.1, hik⟩, Fin.ext (by
                have hval := congrArg Fin.val hi; rw [offsetEmb_val] at hval ⊢; exact hval)⟩
            · have hi_eq : i.1 = k := by omega
              exact hjqk (Fin.ext (by
                have hval := congrArg Fin.val hi; rw [offsetEmb_val] at hval
                change j.1 = o + k; omega))
          simpa [z₀, Function.update_of_ne hjqk] using h' j hnot
    rw [ite_eq_left h1_z0, if_congr h2_iff rfl rfl]
    by_cases hcond : ∀ j : Fin W, (¬ ∃ i : Fin (k + 1), offsetEmb o (k + 1) h i = j) → y j = x j
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      simp only [Gate.hadamard_apply, hadamardNGate_apply, Function.comp_apply]
      have hsqrt : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) =
          (((Real.sqrt (2 ^ (k + 1)))⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← mul_inv, ← Real.sqrt_mul (by norm_num), pow_succ, mul_comm]
      have hz0_k : ∀ i : Fin k, z₀ (offsetEmb o k hk i) = y (offsetEmb o k hk i) := fun i => by
        have hne : offsetEmb o k hk i ≠ qk := fun hEq => by
          have hval := congrArg Fin.val hEq; rw [offsetEmb_val] at hval
          change o + i.1 = o + k at hval; omega
        simp [z₀, Function.update_of_ne hne]
      have hz0_qk : z₀ (offsetEmb (o + k) 1 (by omega) 0) = x qk := by
        have hEq : offsetEmb (o + k) 1 (by omega) 0 = qk :=
          Fin.ext (by rw [offsetEmb_val]; rfl)
        rw [hEq]; simp [z₀]
      have hy_qk : y (offsetEmb (o + k) 1 (by omega) 0) = y qk :=
        congrArg y (Fin.ext (by rw [offsetEmb_val]; rfl))
      have hdot : (y ∘ offsetEmb o (k + 1) h) ⬝ᵥ (x ∘ offsetEmb o (k + 1) h) =
          ((z₀ ∘ offsetEmb o k hk) ⬝ᵥ (x ∘ offsetEmb o k hk) ^^ (y qk && x qk)) := by
        unfold dotProduct
        rw [Fin.sum_univ_castSucc]
        have hsum_eq : (∑ i : Fin k, (y ∘ offsetEmb o (k + 1) h) i.castSucc *
            (x ∘ offsetEmb o (k + 1) h) i.castSucc) =
            ∑ i : Fin k, (z₀ ∘ offsetEmb o k hk) i * (x ∘ offsetEmb o k hk) i :=
          Finset.sum_congr rfl fun i _ => by
            have heq : offsetEmb o (k + 1) h i.castSucc = offsetEmb o k hk i :=
              Fin.ext (by rw [offsetEmb_val, offsetEmb_val]; rfl)
            simp [heq, hz0_k i]
        have hlast : offsetEmb o (k + 1) h (Fin.last k) = qk :=
          Fin.ext (by rw [offsetEmb_val]; rfl)
        rw [hsum_eq, Function.comp_apply, Function.comp_apply, hlast]; rfl
      simp only [hz0_qk, hy_qk]
      rw [hdot, signVal_xor, Complex.ofReal_mul, ← hsqrt]
      cases y qk <;> cases x qk <;> simp [signVal] <;> ring
    · rw [ite_eq_right hcond, ite_eq_right hcond, mul_zero]

/-- Exact matrix of `extendedPhaseOracle φ o ancStart` equals
`place (offsetEmb o (nExt φ) h) (phaseOracleGate (extPred φ))`. -/
theorem matrix_extendedPhaseOracle {W o ancStart : ℕ} {φ : CNF ℕ}
    (hanc_ge : o + 6 + φ.vars.length ≤ ancStart)
    (hW : ancStart + oracleAncWidth φ ≤ W) (h : o + nExt φ ≤ W) :
    (Circuit.ofCodes W ((extendedPhaseOracle φ o ancStart).map HTOFGate.toGateCode)).matrix =
      place (offsetEmb o (nExt φ) h) (phaseOracleGate (extPred φ)) := by
  refine matrix_ofCodes_eq_of_eval_ket fun x y => ?_
  rw [eval_extendedPhaseOracle hanc_ge hW, ket_apply, place_apply, phaseOracleGate_apply]
  by_cases hyx : y = x
  · subst hyx
    have hcomp : (fun i : Fin (nExt φ) => readBit y (o + i.1)) = y ∘ offsetEmb o (nExt φ) h := by
      funext i
      simp only [Function.comp_apply, readBit, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
        dite_eq_left (show o + i.1 < W by omega), Option.getD_some]
      exact congrArg y (Fin.ext (by rw [offsetEmb_val]))
    simp [hcomp]
  · have hnot : ¬ ((∀ j : Fin W, (¬ ∃ i : Fin (nExt φ), offsetEmb o (nExt φ) h i = j) →
        y j = x j) ∧ y ∘ offsetEmb o (nExt φ) h = x ∘ offsetEmb o (nExt φ) h) := by
      rintro ⟨h1, h2⟩; apply hyx; funext j
      by_cases hmem : ∃ i : Fin (nExt φ), offsetEmb o (nExt φ) h i = j
      · obtain ⟨i, rfl⟩ := hmem; exact congrFun h2 i
      · exact h1 j hmem
    by_cases h1 : ∀ j : Fin W, (¬ ∃ i : Fin (nExt φ), offsetEmb o (nExt φ) h i = j) → y j = x j
    · have h2 : y ∘ offsetEmb o (nExt φ) h ≠ x ∘ offsetEmb o (nExt φ) h := fun h2 => hnot ⟨h1, h2⟩
      rw [ite_eq_right hyx, ite_eq_left h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right hyx, ite_eq_right h1, mul_zero]

/-- Exact matrix of `djHTOF φ o ancStart` equals
`place (offsetEmb o (nExt φ) h) (djGate (extPred φ))`. -/
theorem matrix_djHTOF {W o ancStart : ℕ} {φ : CNF ℕ}
    (hanc_ge : o + 6 + φ.vars.length ≤ ancStart)
    (hW : ancStart + oracleAncWidth φ ≤ W) (h : o + nExt φ ≤ W) :
    (Circuit.ofCodes W ((djHTOF φ o ancStart).map HTOFGate.toGateCode)).matrix =
      place (offsetEmb o (nExt φ) h) (djGate (extPred φ)) := by
  simp only [djHTOF, List.map_append, Circuit.ofCodes_append, Circuit.matrix_append,
    matrix_hadamardBlockHTOF h, matrix_extendedPhaseOracle hanc_ge hW h, djGate_eq, map_mul,
    mul_assoc]

/-- General matrix bridge from a classical `mcxDirty` call to `place (offsetEmb o (n + m) h)
(multiControlled n G)` for a single-target classical gate `G : Gate m` toggling local wire `tIdx`
iff all local controls in `localCtrls` hold. -/
private theorem matrix_mcxDirty_eq_place_multiControlled {W o n m : ℕ} {anc : List ℕ}
    (h : o + (n + m) ≤ W) (localCtrls : List (Fin m)) (tIdx : Fin m)
    (G : Gate m)
    (hG : ∀ x : Fin m → Bool, unitaryEquiv G (ket x) =
      ket (Function.update x tIdx (x tIdx ^^ localCtrls.all x)))
    (hcs_nd : localCtrls.Nodup) (ht_not_mem : tIdx ∉ localCtrls)
    (hcs_len : 2 ≤ n + localCtrls.length)
    (hanc_len : (n + localCtrls.length) - 2 ≤ anc.length)
    (hanc_nd : anc.Nodup)
    (hanc_rng : ∀ a ∈ anc, o + (n + m) ≤ a ∧ a < W) :
    (Circuit.ofCodes W ((mcxDirty
      ((List.range n).map (o + ·) ++ localCtrls.map fun j => o + n + j.1)
      (o + n + tIdx.1) anc).map HTOFGate.toGateCode)).matrix =
      place (offsetEmb o (n + m) h) (multiControlled n G) := by
  set cs := (List.range n).map (o + ·) ++ localCtrls.map fun j => o + n + j.1
  set t := o + n + tIdx.1
  have ht_lt : t < W := by omega
  have hcs_len' : cs.length = n + localCtrls.length := by simp [cs]
  have hcs_nd' : cs.Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_range.map (fun _ _ he => by omega),
      hcs_nd.map (fun a b he => Fin.ext (by omega)), fun a ha b hb => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha; rw [List.mem_range] at hj
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb; omega
  have hcs_ne_t : ∀ c ∈ cs, c ≠ t ∧ c < W := fun c hc => by
    simp only [cs, List.mem_append, List.mem_map, List.mem_range] at hc
    rcases hc with ⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩
    · omega
    · exact ⟨fun he => ht_not_mem (by rwa [show tIdx = k from Fin.ext (by omega)]), by omega⟩
  have hcs_lt_anc : ∀ c ∈ cs, c < o + (n + m) := fun c hc => by
    simp only [cs, List.mem_append, List.mem_map, List.mem_range] at hc
    rcases hc with ⟨j, hj, rfl⟩ | ⟨k, _, rfl⟩ <;> omega
  have hnd_all : (cs ++ [t] ++ anc.take (cs.length - 2)).Nodup := by
    have h1 : (cs ++ [t]).Nodup :=
      List.nodup_append.mpr ⟨hcs_nd', List.nodup_singleton _, fun c hc b hb => by
        obtain rfl := List.mem_singleton.mp hb; exact (hcs_ne_t c hc).1⟩
    refine List.nodup_append.mpr ⟨h1, hanc_nd.sublist (List.take_sublist _ _), fun a ha b hb => ?_⟩
    have hb' := hanc_rng b (List.mem_of_mem_take hb)
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · have := hcs_lt_anc a ha; omega
    · omega
  have hcl : GateCode.IsClassical W ((mcxDirty cs t anc).map HTOFGate.toGateCode) :=
    isClassical_mcxDirty (by omega) (by omega) hnd_all (fun c hc => (hcs_ne_t c hc).2) ht_lt
      (fun a ha => (hanc_rng a (List.mem_of_mem_take ha)).2)
  refine matrix_ofCodes_eq_of_eval_ket fun x y => ?_
  rw [Circuit.eval_ofCodes_ket hcl, ket_apply, place_apply, multiControlled_apply]
  have hrun : GateCode.classicalRun ((mcxDirty cs t anc).map HTOFGate.toGateCode) x =
      Function.update x ⟨t, ht_lt⟩ (x ⟨t, ht_lt⟩ ^^
        ((∀ i : Fin n, x (offsetEmb o (n + m) h (Fin.castAdd m i)) = true) &&
          localCtrls.all fun j => x (offsetEmb o (n + m) h (Fin.natAdd n j)))) := by
    refine funext_readBit fun q => ?_
    rw [readBit_classicalRun_mcxDirty (by omega) (by omega) hnd_all
      (fun c hc => (hcs_ne_t c hc).2) ht_lt
      (fun a ha => (hanc_rng a (List.mem_of_mem_take ha)).2) x q]
    have hall_cs : cs.all (readBit x) =
        (decide (∀ i : Fin n, x (offsetEmb o (n + m) h (Fin.castAdd m i)) = true) &&
          localCtrls.all fun j => x (offsetEmb o (n + m) h (Fin.natAdd n j))) := by
      simp only [cs, List.all_append, List.all_map]
      congr 1
      · rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
        constructor
        · intro h1 i
          have hmem := h1 i.1 (List.mem_range.mpr i.2)
          have hfi : offsetEmb o (n + m) h (Fin.castAdd m i) = ⟨o + i.1, by omega⟩ :=
            Fin.ext (by rw [offsetEmb_val]; rfl)
          rw [hfi]
          simpa [readBit, show o + i.1 < W by omega] using hmem
        · intro h1 j hj
          rw [List.mem_range] at hj
          have hfi : offsetEmb o (n + m) h (Fin.castAdd m ⟨j, hj⟩) = ⟨o + j, by omega⟩ :=
            Fin.ext (by rw [offsetEmb_val]; rfl)
          have h2 := h1 ⟨j, hj⟩
          rw [hfi] at h2
          simpa [readBit, show o + j < W by omega] using h2
      · rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        refine forall₂_congr fun j _ => ?_
        have hjlt : j.1 < m := j.isLt
        have hfj : offsetEmb o (n + m) h (Fin.natAdd n j) = ⟨o + n + j.1, by omega⟩ :=
          Fin.ext (by rw [offsetEmb_val, Fin.val_natAdd]; change o + (n + j.1) = o + n + j.1; omega)
        rw [hfj]; simp [readBit, show o + n + j.1 < W by omega]
    rw [hall_cs]
    by_cases hqt : q = t
    · subst hqt; simp [readBit, ht_lt]
    · simp only [hqt, ↓reduceIte]
      by_cases hlt : q < W
      · simp [readBit, hlt, Function.update_of_ne (show (⟨q, hlt⟩ : Fin W) ≠ ⟨t, ht_lt⟩
          from fun hEq => hqt (congrArg Fin.val hEq))]
      · simp [readBit, hlt]
  rw [hrun]
  have hG_entry (u v : Fin m → Bool) :
      (G : Matrix _ _ ℂ) u v =
        if u = Function.update v tIdx (v tIdx ^^ localCtrls.all v) then 1 else 0 := by
    have h1 := congrArg (fun w : Qubits m => w.ofLp u) (hG v)
    simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using h1
  rw [hG_entry]
  have hiff_eq :
      (y = Function.update x ⟨t, ht_lt⟩ (x ⟨t, ht_lt⟩ ^^
        (decide (∀ i : Fin n, x (offsetEmb o (n + m) h (Fin.castAdd m i)) = true) &&
          localCtrls.all fun j => x (offsetEmb o (n + m) h (Fin.natAdd n j))))) ↔
      ((∀ j : Fin W, (¬ ∃ i : Fin (n + m), offsetEmb o (n + m) h i = j) → y j = x j) ∧
       (fun i : Fin n => y (offsetEmb o (n + m) h (Fin.castAdd m i))) =
         (fun i : Fin n => x (offsetEmb o (n + m) h (Fin.castAdd m i))) ∧
       (if ∀ i : Fin n, x (offsetEmb o (n + m) h (Fin.castAdd m i)) = true then
          (fun j : Fin m => y (offsetEmb o (n + m) h (Fin.natAdd n j))) =
            Function.update (fun j : Fin m => x (offsetEmb o (n + m) h (Fin.natAdd n j))) tIdx
              (x (offsetEmb o (n + m) h (Fin.natAdd n tIdx)) ^^
                localCtrls.all fun j => x (offsetEmb o (n + m) h (Fin.natAdd n j)))
        else
          (fun j : Fin m => y (offsetEmb o (n + m) h (Fin.natAdd n j))) =
            (fun j : Fin m => x (offsetEmb o (n + m) h (Fin.natAdd n j))))) := by
    have ht_eq : offsetEmb o (n + m) h (Fin.natAdd n tIdx) = ⟨t, ht_lt⟩ :=
      Fin.ext (by rw [offsetEmb_val, Fin.val_natAdd]; change o + (n + tIdx.1) =
        o + n + tIdx.1; omega)
    constructor
    · intro hy; subst hy
      refine ⟨fun j hj => ?_, funext fun i => ?_, ?_⟩
      · have hne : j ≠ ⟨t, ht_lt⟩ := fun he => hj ⟨Fin.natAdd n tIdx, ht_eq.trans he.symm⟩
        simp [Function.update_of_ne hne]
      · have hne : offsetEmb o (n + m) h (Fin.castAdd m i) ≠ ⟨t, ht_lt⟩ := fun he => by
          have hval := congrArg Fin.val he; rw [offsetEmb_val] at hval
          change o + i.1 = o + n + tIdx.1 at hval; omega
        simp [Function.update_of_ne hne]
      · split_ifs with hall
        · funext j
          by_cases hjt : j = tIdx
          · subst hjt; rw [ht_eq]; simp [hall]
          · have hne : offsetEmb o (n + m) h (Fin.natAdd n j) ≠ ⟨t, ht_lt⟩ := fun he => by
              have hval := congrArg Fin.val he; rw [offsetEmb_val, Fin.val_natAdd] at hval
              change o + (n + j.1) = o + n + tIdx.1 at hval; exact hjt (Fin.ext (by omega))
            simp [Function.update_of_ne hne, Function.update_of_ne hjt]
        · funext j
          by_cases hjt : j = tIdx
          · subst hjt; rw [ht_eq]; simp [hall]
          · have hne : offsetEmb o (n + m) h (Fin.natAdd n j) ≠ ⟨t, ht_lt⟩ := fun he => by
              have hval := congrArg Fin.val he; rw [offsetEmb_val, Fin.val_natAdd] at hval
              change o + (n + j.1) = o + n + tIdx.1 at hval; exact hjt (Fin.ext (by omega))
            simp [Function.update_of_ne hne]
    · rintro ⟨hout, hctrl, htgt⟩
      funext j
      by_cases hmem : ∃ i : Fin (n + m), offsetEmb o (n + m) h i = j
      · obtain ⟨i, rfl⟩ := hmem
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · have hne : offsetEmb o (n + m) h (Fin.castAdd m a) ≠ ⟨t, ht_lt⟩ := fun he => by
            have hval := congrArg Fin.val he; rw [offsetEmb_val] at hval
            change o + a.1 = o + n + tIdx.1 at hval; omega
          rw [Function.update_of_ne hne]; exact congrFun hctrl a
        · by_cases hbt : b = tIdx
          · rw [hbt, ht_eq, Function.update_self]
            split_ifs at htgt with hall
            · simpa [ht_eq, hall] using congrFun htgt tIdx
            · simpa [ht_eq, hall] using congrFun htgt tIdx
          · have hne : offsetEmb o (n + m) h (Fin.natAdd n b) ≠ ⟨t, ht_lt⟩ := fun he => by
              have hval := congrArg Fin.val he; rw [offsetEmb_val, Fin.val_natAdd] at hval
              change o + (n + b.1) = o + n + tIdx.1 at hval; exact hbt (Fin.ext (by omega))
            rw [Function.update_of_ne hne]
            split_ifs at htgt with hall
            · simpa [Function.update_of_ne hbt] using congrFun htgt b
            · exact congrFun htgt b
      · have hne : j ≠ ⟨t, ht_lt⟩ := fun he => hmem ⟨Fin.natAdd n tIdx, ht_eq.trans he.symm⟩
        rw [Function.update_of_ne hne]; exact hout j hmem
  by_cases hy : y = Function.update x ⟨t, ht_lt⟩ (x ⟨t, ht_lt⟩ ^^
      (decide (∀ i : Fin n, x (offsetEmb o (n + m) h (Fin.castAdd m i)) = true) &&
        localCtrls.all fun j => x (offsetEmb o (n + m) h (Fin.natAdd n j))))
  · obtain ⟨hout, hctrl, htgt⟩ := hiff_eq.mp hy
    rw [ite_eq_left hy, ite_eq_left hout]
    simp only [Function.comp_apply]
    rw [ite_eq_left hctrl]
    split_ifs at htgt with hall
    · rw [ite_eq_left hall, ite_eq_left htgt]
    · rw [ite_eq_right hall, ite_eq_left htgt]
  · rw [ite_eq_right hy]
    by_cases hout : ∀ j : Fin W, (¬ ∃ i : Fin (n + m), offsetEmb o (n + m) h i = j) → y j = x j
    · rw [ite_eq_left hout]; simp only [Function.comp_apply]
      by_cases hctrl : (fun i : Fin n => y (offsetEmb o (n + m) h (Fin.castAdd m i))) =
          (fun i : Fin n => x (offsetEmb o (n + m) h (Fin.castAdd m i)))
      · rw [ite_eq_left hctrl]
        by_cases hall : ∀ i : Fin n, x (offsetEmb o (n + m) h (Fin.castAdd m i)) = true
        · have hne : (fun j : Fin m => y (offsetEmb o (n + m) h (Fin.natAdd n j))) ≠
              Function.update (fun j : Fin m => x (offsetEmb o (n + m) h (Fin.natAdd n j))) tIdx
                (x (offsetEmb o (n + m) h (Fin.natAdd n tIdx)) ^^
                  localCtrls.all fun j => x (offsetEmb o (n + m) h (Fin.natAdd n j))) := fun htgt =>
            hy (hiff_eq.mpr ⟨hout, hctrl, by simpa [hall] using htgt⟩)
          rw [ite_eq_left hall, ite_eq_right hne]
        · have hne : (fun j : Fin m => y (offsetEmb o (n + m) h (Fin.natAdd n j))) ≠
              (fun j : Fin m => x (offsetEmb o (n + m) h (Fin.natAdd n j))) := fun htgt =>
            hy (hiff_eq.mpr ⟨hout, hctrl, by simpa [hall] using htgt⟩)
          rw [ite_eq_right hall, ite_eq_right hne]
      · rw [ite_eq_right hctrl]
    · rw [ite_eq_right hout]

/-- Exact unitary equivalence between `reductionCircuitHTOF φ` and
`place (activeBlockEmb φ) (repairedSemanticCircuit (extPred φ)).matrix`. -/
theorem reductionCircuitHTOF_matrix_eq (φ : CNF ℕ) :
    (reductionCircuitHTOF φ).toCircuit.matrix =
      place (activeBlockEmb φ) (repairedSemanticCircuit (extPred φ)).matrix := by
  set n := nExt φ
  set A := reductionActiveWidth φ
  set W := reductionWidth φ
  have hW_eq : W = A + oracleAncWidth φ := rfl
  have hA_eq : A = (n + 3) + (n + 4) := rfl
  have hn_eq : n = 6 + φ.vars.length := rfl
  have hanc_le : n ≤ oracleAncWidth φ := nExt_le_oracleAncWidth φ
  have hanc_nd : (blockMcxAnc φ).Nodup := List.nodup_range.map (fun _ _ h => by omega)
  have hanc_len : (blockMcxAnc φ).length = n := by simp [blockMcxAnc, n]
  have hanc_rng (k : ℕ) (hk : k ≤ A) : ∀ a ∈ blockMcxAnc φ, k ≤ a ∧ a < W := fun a ha => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha; rw [List.mem_range] at hj
    change k ≤ A + j ∧ A + j < W; omega
  have hup_le : 0 + (n + 3) ≤ W := by omega
  have hlo_le : (n + 3) + (n + 4) ≤ W := by omega
  have hup_emb : (upperEmb n).trans (activeBlockEmb φ) = offsetEmb 0 (n + 3) hup_le := by
    ext i; simp [upperEmb_apply, activeBlockEmb, leftEmb_apply, offsetEmb_val]
  have hlo_emb : (lowerEmb n).trans (activeBlockEmb φ) = offsetEmb (n + 3) (n + 4) hlo_le := by
    ext i; simp [lowerEmb_apply, activeBlockEmb, leftEmb_apply, offsetEmb_val]
  have hmc_conj {m : ℕ} (U B : Gate m) (hU : U * U = 1) :
      multiControlled n (U * B * U) =
        place ⟨Fin.natAdd n, Fin.natAdd_injective m n⟩ U * multiControlled n B *
          place ⟨Fin.natAdd n, Fin.natAdd_injective m n⟩ U := by
    let rEmb : Fin m ↪ Fin (n + m) := ⟨Fin.natAdd n, Fin.natAdd_injective m n⟩
    have hsplit (X : Gate m) (w₁ w₂ : Fin n → Bool) (t₁ t₂ : Fin m → Bool) :
        (place rEmb X : Matrix _ _ ℂ) (Fin.append w₂ t₂) (Fin.append w₁ t₁) =
          if w₂ = w₁ then (X : Matrix _ _ ℂ) t₂ t₁ else 0 := by
      rw [place_apply]
      have hiff : (∀ j : Fin (n + m), (¬ ∃ i : Fin m, rEmb i = j) →
          Fin.append w₂ t₂ j = Fin.append w₁ t₁ j) ↔ w₂ = w₁ := by
        constructor
        · intro h1; funext a
          have := h1 (Fin.castAdd m a) fun ⟨i, hi⟩ => by
            have := congrArg Fin.val hi; simp [rEmb] at this; omega
          simpa using this
        · intro h1 j hj; revert hj
          refine Fin.addCases (fun a _ => by simp [h1]) (fun b hj => absurd ⟨b, rfl⟩ hj) j
      rw [if_congr hiff rfl rfl]
      have hc (w : Fin n → Bool) (t : Fin m → Bool) : Fin.append w t ∘ rEmb = t :=
        funext fun j => Fin.append_right w t j
      rw [hc, hc]
    apply Subtype.ext; ext y x
    let w₂ : Fin n → Bool := fun i => y (Fin.castAdd m i)
    let t₂ : Fin m → Bool := fun j => y (Fin.natAdd n j)
    let w₁ : Fin n → Bool := fun i => x (Fin.castAdd m i)
    let t₁ : Fin m → Bool := fun j => x (Fin.natAdd n j)
    have hy : y = Fin.append w₂ t₂ := funext fun i =>
      Fin.addCases (fun _ => by simp [w₂]) (fun _ => by simp [t₂]) i
    have hx : x = Fin.append w₁ t₁ := funext fun i =>
      Fin.addCases (fun _ => by simp [w₁]) (fun _ => by simp [t₁]) i
    rw [hy, hx]
    let e := ctrlSplitEquiv n m
    have hsum_eq (F : (Fin (n + m) → Bool) → ℂ) :
        ∑ z : Fin (n + m) → Bool, F z = ∑ w : Fin n → Bool, ∑ t : Fin m → Bool,
          F (Fin.append w t) := by
      rw [Fintype.sum_equiv e _ (fun p => F (Fin.append p.1 p.2)) (fun z => by
        simp only [e, ctrlSplitEquiv_apply]
        have hre : Fin.append (fun i => z (Fin.castAdd m i))
            (fun j => z (Fin.natAdd n j)) = z :=
          funext fun i => Fin.addCases (fun _ => by simp) (fun _ => by simp) i
        rw [hre]), Fintype.sum_prod_type]
    have hmc_app (w' w'' : Fin n → Bool) (t' t'' : Fin m → Bool) :
        (multiControlled n B : Matrix _ _ ℂ) (Fin.append w' t') (Fin.append w'' t'') =
          if w' = w'' then
            if ∀ i : Fin n, w'' i = true then (B : Matrix _ _ ℂ) t' t''
            else if t' = t'' then 1 else 0
          else 0 := by
      rw [multiControlled_apply]
      have ht1 : (fun j => Fin.append w' t' (Fin.natAdd n j)) = t' := funext fun _ => by simp
      have ht2 : (fun j => Fin.append w'' t'' (Fin.natAdd n j)) = t'' := funext fun _ => by simp
      simp only [ht1, ht2, Fin.append_left]
    symm
    calc ((place rEmb U * multiControlled n B * place rEmb U : Gate (n + m)) : Matrix _ _ ℂ)
            (Fin.append w₂ t₂) (Fin.append w₁ t₁)
        = ∑ w : Fin n → Bool, ∑ t : Fin m → Bool,
            (∑ w' : Fin n → Bool, ∑ t' : Fin m → Bool,
              (if w₂ = w' then (U : Matrix _ _ ℂ) t₂ t' else 0) *
              (multiControlled n B : Matrix _ _ ℂ) (Fin.append w' t') (Fin.append w t)) *
            (if w = w₁ then (U : Matrix _ _ ℂ) t t₁ else 0) := by
          simp only [Submonoid.coe_mul, Matrix.mul_apply]
          rw [hsum_eq]
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => ?_
          rw [hsplit U w₁ w t₁ t]; congr 1
          rw [hsum_eq]
          refine Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun t' _ => ?_
          rw [hsplit U w' w₂ t' t₂]
      _ = ∑ t : Fin m → Bool,
            (∑ t' : Fin m → Bool, (U : Matrix _ _ ℂ) t₂ t' *
              (multiControlled n B : Matrix _ _ ℂ) (Fin.append w₂ t') (Fin.append w₁ t)) *
            (U : Matrix _ _ ℂ) t t₁ := by
          rw [Finset.sum_eq_single w₁ (fun w _ hw => Finset.sum_eq_zero fun _ _ => by simp [hw])
            (by simp)]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [↓reduceIte]; congr 1
          rw [Finset.sum_eq_single w₂ (fun w' _ hw' => Finset.sum_eq_zero fun _ _ =>
            by simp [hw'.symm]) (by simp)]
          simp
      _ = (multiControlled n (U * B * U) : Matrix _ _ ℂ) (Fin.append w₂ t₂) (Fin.append w₁ t₁) := by
          simp_rw [hmc_app]
          rw [multiControlled_apply]
          have ht1 : (fun j => Fin.append w₂ t₂ (Fin.natAdd n j)) = t₂ := funext fun _ => by simp
          have ht2 : (fun j => Fin.append w₁ t₁ (Fin.natAdd n j)) = t₁ := funext fun _ => by simp
          simp only [ht1, ht2, Fin.append_left]
          by_cases hw : w₂ = w₁
          · simp only [hw, ↓reduceIte]
            by_cases hall : ∀ i : Fin n, w₁ i = true
            · simp only [hall, forall_const, ↓reduceIte, Submonoid.coe_mul, Matrix.mul_apply]
            · simp only [hall, ↓reduceIte]
              have hUU : (U.1 * U.1) t₂ t₁ = if t₂ = t₁ then 1 else 0 := by
                simpa [Matrix.one_apply] using
                  congrArg (fun M : Gate m => (M : Matrix _ _ ℂ) t₂ t₁) hU
              rw [← hUU, Matrix.mul_apply]
              refine Finset.sum_congr rfl fun t _ => ?_
              congr 1; rw [Finset.sum_eq_single t (fun t' _ ht' => by simp [ht']) (by simp)]; simp
          · simp [hw]
  let cx01 : Gate 3 :=
    place ⟨![0, 1], fun a b he => by fin_cases a <;> fin_cases b <;> simp_all⟩ Gate.cnot
  have hcx01_ket (x : Fin 3 → Bool) :
      unitaryEquiv cx01 (ket x) = ket (Function.update x 1 (x 1 ^^ [(0 : Fin 3)].all x)) := by
    let w : Fin 2 ↪ Fin 3 := ⟨![0, 1], fun a b he => by fin_cases a <;> fin_cases b <;> simp_all⟩
    have hw0 : w 0 = 0 := rfl; have hw1 : w 1 = 1 := rfl
    have h := PlacedGate.eval_ofPerm_ket_of_update (m := 3)
      (Function.Involutive.toPerm (fun z : Fin 2 → Bool => Function.update z 1 (z 1 ^^ z 0))
        (fun z => by funext i; fin_cases i <;> simp))
      w 1 (fun z => z 1 ^^ z 0) (fun _ => rfl) x
    change (PlacedGate.mk 2 Gate.cnot w).eval (ket x) = _
    exact h.trans (by congr 1; funext i; fin_cases i <;> simp [hw0, hw1])
  have hsupK_ket (x : Fin 3 → Bool) :
      unitaryEquiv supGateK (ket x) = ket (Function.update x 2 (x 2 ^^ [(1 : Fin 3)].all x)) := by
    rw [supGateK_eq]
    let w : Fin 2 ↪ Fin 3 := ⟨![1, 2], fun a b he => by fin_cases a <;> fin_cases b <;> simp_all⟩
    have hw0 : w 0 = 1 := rfl; have hw1 : w 1 = 2 := rfl
    have h := PlacedGate.eval_ofPerm_ket_of_update (m := 3)
      (Function.Involutive.toPerm (fun z : Fin 2 → Bool => Function.update z 1 (z 1 ^^ z 0))
        (fun z => by funext i; fin_cases i <;> simp))
      w 1 (fun z => z 1 ^^ z 0) (fun _ => rfl) x
    change (PlacedGate.mk 2 Gate.cnot w).eval (ket x) = _
    exact h.trans (by congr 1; funext i; fin_cases i <;> simp [hw0, hw1])
  have hnaG_ket (x : Fin 4 → Bool) :
      unitaryEquiv naGateG (ket x) =
        ket (Function.update x 2 (x 2 ^^ [(0 : Fin 4), 1].all x)) := by
    rw [naGateG_eq]
    let w : Fin 3 ↪ Fin 4 :=
      ⟨![0, 1, 2], fun a b he => by fin_cases a <;> fin_cases b <;> simp_all⟩
    have hw0 : w 0 = 0 := rfl; have hw1 : w 1 = 1 := rfl; have hw2 : w 2 = 2 := rfl
    have h := PlacedGate.eval_ofPerm_ket_of_update (m := 4)
      (Function.Involutive.toPerm (fun z : Fin 3 → Bool =>
        Function.update z 2 (z 2 ^^ (z 0 && z 1)))
        (fun z => by funext i; fin_cases i <;> simp))
      w 2 (fun z => z 2 ^^ (z 0 && z 1)) (fun _ => rfl) x
    change (PlacedGate.mk 3 Gate.toffoli w).eval (ket x) = _
    exact h.trans (by congr 1; funext i; fin_cases i <;> simp [hw0, hw1, hw2])
  have hnaK_ket (x : Fin 4 → Bool) :
      unitaryEquiv naGateK (ket x) = ket (Function.update x 3 (x 3 ^^ [(2 : Fin 4)].all x)) := by
    rw [naGateK_eq]
    let w : Fin 2 ↪ Fin 4 := ⟨![2, 3], fun a b he => by fin_cases a <;> fin_cases b <;> simp_all⟩
    have hw0 : w 0 = 2 := rfl; have hw1 : w 1 = 3 := rfl
    have h := PlacedGate.eval_ofPerm_ket_of_update (m := 4)
      (Function.Involutive.toPerm (fun z : Fin 2 → Bool => Function.update z 1 (z 1 ^^ z 0))
        (fun z => by funext i; fin_cases i <;> simp))
      w 1 (fun z => z 1 ^^ z 0) (fun _ => rfl) x
    change (PlacedGate.mk 2 Gate.cnot w).eval (ket x) = _
    exact h.trans (by congr 1; funext i; fin_cases i <;> simp [hw0, hw1])
  have hmat_supG :
      (Circuit.ofCodes W (([HTOFGate.h n] ++
          mcxDirty (List.range n ++ [n]) (n + 1) (blockMcxAnc φ) ++ [HTOFGate.h n]).map
        HTOFGate.toGateCode)).matrix =
      place (offsetEmb 0 (n + 3) hup_le) (multiControlled n supGateG) := by
    have hm1 := matrix_mcxDirty_eq_place_multiControlled (W := W) (o := 0) (n := n) (m := 3)
      hup_le [0] 1 cx01 hcx01_ket (by simp) (by decide) (by simp; omega) (by simp [hanc_len])
      hanc_nd (hanc_rng _ (by omega))
    have hcs_eq : ((List.range n).map (0 + ·) ++ ([0] : List (Fin 3)).map fun j => 0 + n + j.1) =
        List.range n ++ [n] := by simp
    have ht_eq : 0 + n + (1 : Fin 3).1 = n + 1 := by simp
    rw [hcs_eq, ht_eq] at hm1
    have hh0 : (Circuit.ofCodes W [(HTOFGate.h n).toGateCode]).matrix =
        place (offsetEmb 0 (n + 3) hup_le)
          (place ⟨Fin.natAdd n, Fin.natAdd_injective 3 n⟩
            (place ⟨![0], fun a b _ => Subsingleton.elim a b⟩ Gate.hadamard)) := by
      rw [place_trans, place_trans]
      have hemb : (⟨![0], fun a b _ => Subsingleton.elim a b⟩ : Fin 1 ↪ Fin 3).trans
          ((⟨Fin.natAdd n, Fin.natAdd_injective 3 n⟩ : Fin 3 ↪ Fin (n + 3)).trans
            (offsetEmb 0 (n + 3) hup_le)) = offsetEmb n 1 (by omega) := by
        ext i; fin_cases i; simp [offsetEmb_val]; rfl
      rw [hemb]; exact matrix_ofCodes_hadamard (by omega)
    have hh0_sq : (place (⟨![0],
      fun a b _ => Subsingleton.elim a b⟩ : Fin 1 ↪ Fin 3) Gate.hadamard) *
        place ⟨![0], fun a b _ => Subsingleton.elim a b⟩ Gate.hadamard = 1 := by
      rw [← map_mul, Gate.hadamard_mul_self, map_one]
    simp only [List.map_append, List.map_singleton, Circuit.ofCodes_append, Circuit.matrix_append,
      hh0, hm1]
    rw [supGateG_eq, hmc_conj _ cx01 hh0_sq, map_mul, map_mul, mul_assoc]
  have hmat_supK :
      (Circuit.ofCodes W ((mcxDirty (List.range n ++ [n + 1]) (n + 2) (blockMcxAnc φ)).map
        HTOFGate.toGateCode)).matrix =
      place (offsetEmb 0 (n + 3) hup_le) (multiControlled n supGateK) := by
    simpa using matrix_mcxDirty_eq_place_multiControlled (W := W) (o := 0) (n := n) (m := 3)
      hup_le [1] 2 supGateK hsupK_ket (by simp) (by decide) (by simp; omega) (by simp [hanc_len])
      hanc_nd (hanc_rng _ (by omega))
  have hmat_naG :
      (Circuit.ofCodes W ((mcxDirty ((List.range n).map ((n + 3) + ·) ++
          [(n + 3) + n, (n + 3) + n + 1]) ((n + 3) + n + 2) (blockMcxAnc φ)).map
        HTOFGate.toGateCode)).matrix =
      place (offsetEmb (n + 3) (n + 4) hlo_le) (multiControlled n naGateG) := by
    simpa [Nat.add_assoc] using matrix_mcxDirty_eq_place_multiControlled (W := W) (o := n + 3)
      (n := n) (m := 4) hlo_le [0, 1] 2 naGateG hnaG_ket (by decide) (by decide) (by simp)
      (by simp [hanc_len]) hanc_nd (hanc_rng _ (by omega))
  have hmat_naK :
      (Circuit.ofCodes W ((mcxDirty ((List.range n).map ((n + 3) + ·) ++ [(n + 3) + n + 2])
          ((n + 3) + n + 3) (blockMcxAnc φ)).map HTOFGate.toGateCode)).matrix =
      place (offsetEmb (n + 3) (n + 4) hlo_le) (multiControlled n naGateK) := by
    simpa [Nat.add_assoc] using matrix_mcxDirty_eq_place_multiControlled (W := W) (o := n + 3)
      (n := n) (m := 4) hlo_le [2] 3 naGateK hnaK_ket (by simp) (by decide) (by simp; omega)
      (by simp [hanc_len]) hanc_nd (hanc_rng _ (by omega))
  have hdj_up : (Circuit.ofCodes W ((djHTOF φ 0 A).map HTOFGate.toGateCode)).matrix =
      place (offsetEmb 0 (n + 3) hup_le) (place (leftEmb n 3) (djGate (extPred φ))) := by
    rw [matrix_djHTOF (by omega) (by omega) (by omega), place_trans]; congr 1
  have hdj_lo : (Circuit.ofCodes W ((djHTOF φ (n + 3) A).map HTOFGate.toGateCode)).matrix =
      place (offsetEmb (n + 3) (n + 4) hlo_le) (place (leftEmb n 4) (djGate (extPred φ))) := by
    rw [matrix_djHTOF (by omega) (by omega) (by omega), place_trans]; congr 1
  have hsup_block : (Circuit.ofCodes W ((supBlockHTOF φ).map HTOFGate.toGateCode)).matrix =
      place (activeBlockEmb φ) (place (upperEmb n)
        (commutatorGadgetGate (extPred φ) supGateG supGateK)) := by
    rw [place_trans, hup_emb]
    set supG := [HTOFGate.h n] ++ mcxDirty (List.range n ++ [n]) (n + 1) (blockMcxAnc φ) ++
      [HTOFGate.h n]
    change (Circuit.ofCodes W ((commutatorHTOF φ 0 A supG
      (mcxDirty (List.range n ++ [n + 1]) (n + 2) (blockMcxAnc φ))).map
        HTOFGate.toGateCode)).matrix = _
    simp only [commutatorHTOF, djGadgetHTOF, List.map_append, Circuit.ofCodes_append,
      Circuit.matrix_append, hdj_up, hmat_supG, hmat_supK, commutatorGadgetGate_eq, djGadgetGate_eq,
      map_mul, mul_assoc]
  have hna_block : (Circuit.ofCodes W ((naBlockHTOF φ).map HTOFGate.toGateCode)).matrix =
      place (activeBlockEmb φ) (place (lowerEmb n)
        (commutatorGadgetGate (extPred φ) naGateG naGateK)) := by
    rw [place_trans, hlo_emb]
    change (Circuit.ofCodes W ((commutatorHTOF φ (n + 3) A
      (mcxDirty ((List.range n).map ((n + 3) + ·) ++ [(n + 3) + n, (n + 3) + n + 1])
        ((n + 3) + n + 2) (blockMcxAnc φ))
      (mcxDirty ((List.range n).map ((n + 3) + ·) ++ [(n + 3) + n + 2])
        ((n + 3) + n + 3) (blockMcxAnc φ))).map HTOFGate.toGateCode)).matrix = _
    simp only [commutatorHTOF, djGadgetHTOF, List.map_append, Circuit.ofCodes_append,
      Circuit.matrix_append, hdj_lo, hmat_naG, hmat_naK, commutatorGadgetGate_eq, djGadgetGate_eq,
      map_mul, mul_assoc]
  change (Circuit.ofCodes W ((supBlockHTOF φ ++ naBlockHTOF φ).map HTOFGate.toGateCode)).matrix = _
  rw [List.map_append, Circuit.ofCodes_append, Circuit.matrix_append, hsup_block, hna_block,
    ← map_mul, repairedSemanticCircuit_matrix_eq]

/-- When `φ ∈ IsBalancedCNF`, `reductionCircuitHTOF φ` computes the exact identity on all qubits. -/
theorem reductionCircuitHTOF_isIdentity_of_balanced {φ : CNF ℕ} (hbal : φ ∈ IsBalancedCNF) :
    IsIdentityCircuit (reductionCircuitHTOF φ).toCircuit := by
  apply CircuitEquiv.of_matrix_eq
  rw [reductionCircuitHTOF_matrix_eq,
    repairedSemanticCircuit_matrix_eq_one_of_balanced ((isBalancedPred_extPred_iff φ).mpr hbal),
    map_one, Circuit.matrix_nil]
  rfl

/-- When `φ ∉ IsBalancedCNF`, `reductionCircuitHTOF φ` generates both superposition and
non-affine measurement correlation. -/
theorem reductionCircuitHTOF_resources_of_not_balanced {φ : CNF ℕ} (hunbal : φ ∉ IsBalancedCNF) :
    CircuitGeneratesSuperposition (reductionCircuitHTOF φ).toCircuit ∧
      CircuitGeneratesNonAffineCorrelation (reductionCircuitHTOF φ).toCircuit := by
  have hunbal' : ¬ IsBalancedPred (extPred φ) :=
    mt (isBalancedPred_extPred_iff φ).mp hunbal
  obtain ⟨⟨x₀, hsup₀⟩, ⟨s₀, hna₀⟩⟩ := repairedSemanticCircuit_promise_no_of_not_balanced hunbal'
  set A := reductionActiveWidth φ
  set B := oracleAncWidth φ
  set C₀ := repairedSemanticCircuit (extPred φ)
  let C : Circuit (A + B) := (reductionCircuitHTOF φ).toCircuit
  change CircuitGeneratesSuperposition C ∧ CircuitGeneratesNonAffineCorrelation C
  have hmat : C.matrix = place (leftEmb A B) C₀.matrix := reductionCircuitHTOF_matrix_eq φ
  have hpad_entry (u₂ u₁ : Fin A → Bool) (v₂ v₁ : Fin B → Bool) :
      (C.matrix : Matrix _ _ ℂ) (Fin.append u₂ v₂) (Fin.append u₁ v₁) =
        if v₂ = v₁ then (C₀.matrix : Matrix _ _ ℂ) u₂ u₁ else 0 := by
    rw [hmat, place_apply]
    have hiff : (∀ j : Fin (A + B), (¬ ∃ i : Fin A, leftEmb A B i = j) →
        Fin.append u₂ v₂ j = Fin.append u₁ v₁ j) ↔ v₂ = v₁ := by
      constructor
      · intro h1; funext b
        have := h1 (Fin.natAdd A b) fun ⟨i, hi⟩ => by
          have := congrArg Fin.val hi; simp [leftEmb_apply] at this; omega
        simpa using this
      · intro h1 j hj; revert hj
        refine Fin.addCases (fun a hj => absurd ⟨a, rfl⟩ hj) (fun b _ => by simp [h1]) j
    rw [if_congr hiff rfl rfl]
    have hc (u : Fin A → Bool) (v : Fin B → Bool) : Fin.append u v ∘ leftEmb A B = u :=
      funext fun i => Fin.append_left u v i
    rw [hc, hc]
  constructor
  · let zB : Fin B → Bool := fun _ => false
    refine ⟨Fin.append x₀ zB, ?_⟩
    have hinj : Function.Injective (fun u : Fin A → Bool => Fin.append u zB) := fun u₁ u₂ hEq =>
      funext fun i => by simpa using congrFun hEq (Fin.castAdd B i)
    let S₀ := Finset.univ.filter fun u : Fin A → Bool => (C₀.run x₀).ofLp u ≠ 0
    have hsub : S₀.image (fun u => Fin.append u zB) ⊆
        Finset.univ.filter fun y => (C.run (Fin.append x₀ zB)).ofLp y ≠ 0 := by
      intro y hy; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₀] at hu ⊢
      rw [Circuit.run, Circuit.eval_ket_apply] at hu ⊢
      rw [hpad_entry]; simpa using hu
    rw [isSuperpositionState_iff] at hsup₀ ⊢
    calc 2 ≤ S₀.card := hsup₀
      _ = (S₀.image (fun u => Fin.append u zB)).card :=
        (Finset.card_image_of_injective S₀ hinj).symm
      _ ≤ (Finset.univ.filter fun y => (C.run (Fin.append x₀ zB)).ofLp y ≠ 0).card :=
        Finset.card_le_card hsub
  · let zB : Fin B → Bool := fun _ => false
    let s : Fin (A + B) → Fin 3 := Fin.append s₀ (fun _ => (0 : Fin 3))
    refine ⟨s, fun haff => hna₀ ?_⟩
    have hprod_eval (u : Fin A → Bool) :
        (C.eval (cliffordProductVec s)).ofLp (Fin.append u zB) =
          (C₀.eval (cliffordProductVec s₀)).ofLp u := by
      simp only [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct]
      let e := ctrlSplitEquiv A B
      rw [Fintype.sum_equiv e _
        (fun p => (C.matrix : Matrix _ _ ℂ) (Fin.append u zB) (Fin.append p.1 p.2) *
          (cliffordProductVec s).ofLp (Fin.append p.1 p.2))
        (fun z => by
          simp only [e, ctrlSplitEquiv_apply]
          have hre : Fin.append (fun i => z (Fin.castAdd B i))
              (fun j => z (Fin.natAdd A j)) = z :=
            funext fun i => Fin.addCases (fun _ => by simp) (fun _ => by simp) i
          rw [hre]), Fintype.sum_prod_type]
      simp_rw [hpad_entry]
      have hvec_pad (u₁ : Fin A → Bool) :
          (cliffordProductVec s).ofLp (Fin.append u₁ zB) = (cliffordProductVec s₀).ofLp u₁ := by
        simp only [cliffordProductVec_apply, s, zB]
        rw [Fin.prod_univ_add]
        simp only [Fin.append_left, Fin.append_right, ↓reduceIte, Finset.prod_const_one, mul_one]
        rfl
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [Finset.sum_eq_single zB (fun v₁ _ hv₁ => by simp [hv₁.symm]) (by simp)]
      simp [hvec_pad u₁]
    refine ⟨?_, fun y₁ h1 y₂ h2 y₃ h3 => ?_⟩
    · obtain ⟨y, hy⟩ := haff.1
      let u : Fin A → Bool := fun i => y (Fin.castAdd B i)
      let v : Fin B → Bool := fun j => y (Fin.natAdd A j)
      have hy_eq : y = Fin.append u v := funext fun i =>
        Fin.addCases (fun _ => by simp [u]) (fun _ => by simp [v]) i
      rw [hy_eq] at hy
      have hv_eq : v = zB := by
        by_contra hne; apply hy
        simp only [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct]
        refine Finset.sum_eq_zero fun z _ => ?_
        let u₁ : Fin A → Bool := fun i => z (Fin.castAdd B i)
        let v₁ : Fin B → Bool := fun j => z (Fin.natAdd A j)
        have hz_eq : z = Fin.append u₁ v₁ := funext fun i =>
          Fin.addCases (fun _ => by simp [u₁]) (fun _ => by simp [v₁]) i
        rw [hz_eq, hpad_entry]
        by_cases hv1 : v = v₁
        · rw [← hv1]
          obtain ⟨j, hj⟩ : ∃ j : Fin B, v j ≠ false := by
            by_contra hall; push Not at hall; exact hne (funext hall)
          have h0 : (cliffordProductVec s).ofLp (Fin.append u₁ v) = 0 := by
            simp only [cliffordProductVec_apply, Fin.prod_univ_add, s, Fin.append_left,
              Fin.append_right]
            exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]))
          simp [h0]
        · simp [hv1]
      rw [hv_eq] at hy
      exact ⟨u, by simpa [hprod_eval u] using hy⟩
    · have h1' : (C.eval (cliffordProductVec s)).ofLp (Fin.append y₁ zB) ≠ 0 := by rwa [hprod_eval]
      have h2' : (C.eval (cliffordProductVec s)).ofLp (Fin.append y₂ zB) ≠ 0 := by rwa [hprod_eval]
      have h3' : (C.eval (cliffordProductVec s)).ofLp (Fin.append y₃ zB) ≠ 0 := by rwa [hprod_eval]
      have hxor : (C.eval (cliffordProductVec s)).ofLp
          (fun i => Fin.append y₁ zB i ^^ Fin.append y₂ zB i ^^ Fin.append y₃ zB i) ≠ 0 :=
        haff.2 _ h1' _ h2' _ h3'
      have hpad_xor : (fun i => Fin.append y₁ zB i ^^ Fin.append y₂ zB i ^^ Fin.append y₃ zB i) =
          Fin.append (fun i => y₁ i ^^ y₂ i ^^ y₃ i) zB := funext fun i =>
        Fin.addCases (fun _ => by simp) (fun _ => by simp [zB]) i
      rw [hpad_xor, hprod_eval] at hxor; exact hxor

end Papers.arxiv_2510_16420
